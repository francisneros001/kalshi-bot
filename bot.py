#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Banco de pruebas EN PAPEL - Kalshi BTC 15 min (KXBTC15M).
Modo papel por defecto. El modo REAL (real.py) esta APAGADO salvo que lo actives en config.json.
Solo usa la libreria estandar de Python (no hay que instalar nada con pip).

Reglas de salida (todas las estrategias): meta de ganancia configurable (por defecto +10%),
stop opcional; si no se alcanza la meta, se espera el resultado. La venta a la meta se anota
al precio real del libro en el segundo en que el bid alcanza la meta (v2.2.0: recorre el libro
como cualquier venta a mercado), nunca al precio meta teorico con decimales.
"""
import csv
import datetime as dt
import json
import math
import os
import sys
import threading
import time
import traceback
import urllib.error
import urllib.request
import webbrowser
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from real import RealTrader, niveles_salida  # noqa: E402
from updater import Updater, CODIGO_REINICIO  # noqa: E402

BASE = os.path.dirname(os.path.abspath(__file__))
CFG_PATH = os.path.join(BASE, "config.json")
DATA = os.path.join(BASE, "datos")
os.makedirs(DATA, exist_ok=True)
STATE_PATH = os.path.join(DATA, "estado.json")
TRADES_CSV = os.path.join(DATA, "operaciones.csv")
# Prueba realista de E11 (Francisco, 15 dic 2026): libro de ordenes real, varios montos y retraso de la orden
REAL_PRUEBA_JSON = os.path.join(DATA, "prueba_realista.json")
REAL_PRUEBA_CSV = os.path.join(DATA, "prueba_realista.csv")
TAMANOS = [10, 25, 50, 100]
RETRASOS = [0, 1, 2]
RLOCK = threading.Lock()
# Antes de esta hora (UTC) el papel usaba la lista /markets atrasada: esos resultados NO son reales.
# Se mueven a datos/archivo_precios_atrasados.json y no se muestran (Francisco, 15 dic 2026).
CORTE_PRECIOS_REALES = "2026-12-15T21:08:00"
ARCHIVO_VIEJO = os.path.join(DATA, "archivo_precios_atrasados.json")


def archivar_viejas(items, clave):
    reales = [c for c in items if (c.get(clave) or "") >= CORTE_PRECIOS_REALES]
    viejas = [c for c in items if (c.get(clave) or "") < CORTE_PRECIOS_REALES]
    if viejas:
        try:
            prev = []
            if os.path.exists(ARCHIVO_VIEJO):
                with open(ARCHIVO_VIEJO, encoding="utf-8") as f:
                    prev = json.load(f)
            guardar_seguro(ARCHIVO_VIEJO, json.dumps(prev + viejas))
            log(f"Archivadas {len(viejas)} operaciones con precios atrasados (no reales)")
        except Exception as e:
            log(f"No pude archivar operaciones viejas ({e})")
            return items
    return reales

KALSHI = "https://api.elections.kalshi.com/trade-api/v2"
# v2.2.1 (orden de Francisco, 18 dic 2026): la referencia de BTC ya NO es Coinbase.
# Kalshi liquida KXBTC15M con el indice RTI de CF Benchmarks (multi-bolsa, calculado cada
# segundo); ese indice en vivo es un producto de pago y ni Kalshi ni CF Benchmarks lo dan
# gratis por API. El bot lo aproxima con la MEDIANA del ultimo precio de varias bolsas
# publicas a la vez (las mismas familias que componen el RTI); Coinbase queda solo como
# UN componente mas, nunca como la referencia unica.
def _px(clave):
    return lambda d: float(d[clave])

FUENTES_INDICE_BTC = [
    ("kraken", "https://api.kraken.com/0/public/Ticker?pair=XBTUSD",
     lambda d: float(d["result"]["XXBTZUSD"]["c"][0])),
    ("bitstamp", "https://www.bitstamp.net/api/v2/ticker/btcusd/", _px("last")),
    ("gemini", "https://api.gemini.com/v1/pubticker/btcusd", _px("last")),
    ("binance_us", "https://api.binance.us/api/v3/ticker/price?symbol=BTCUSD", _px("price")),
    ("coinbase", "https://api.exchange.coinbase.com/products/BTC-USD/ticker", _px("price")),
]
HEADERS = {"User-Agent": "kalshi-paper-bot/1.0", "Accept": "application/json"}
try:
    from zoneinfo import ZoneInfo
    ET = ZoneInfo("America/New_York")   # v2.2.0: Nueva York con horario de verano (antes era UTC-5 fijo)
except Exception:                       # p. ej. Windows sin la base de datos de zonas (paquete tzdata)
    class _EsteEEUU(dt.tzinfo):
        """Respaldo de America/New_York con las reglas de EE. UU. (desde 2007):
        EDT (UTC-4) del 2.º domingo de marzo al 1.er domingo de noviembre; el resto EST (UTC-5)."""

        @staticmethod
        def _domingo(y, m, n):
            d = dt.date(y, m, 1)
            return d + dt.timedelta(days=(6 - d.weekday()) % 7 + 7 * (n - 1))

        def _en_dst(self, f):
            if f is None:
                return False
            ini = dt.datetime(f.year, 3, self._domingo(f.year, 3, 2).day, 2)
            fin = dt.datetime(f.year, 11, self._domingo(f.year, 11, 1).day, 2)
            return ini <= f.replace(tzinfo=None) < fin

        def utcoffset(self, f):
            return dt.timedelta(hours=-4) if self._en_dst(f) else dt.timedelta(hours=-5)

        def dst(self, f):
            return dt.timedelta(hours=1) if self._en_dst(f) else dt.timedelta(0)

        def tzname(self, f):
            return "EDT" if self._en_dst(f) else "EST"

    ET = _EsteEEUU()

LOCK = threading.Lock()

# Mercados de 15 min que se pueden probar (Francisco, 15 dic 2026). "spot" = par de referencia
# para los mercados que lo usan (None = no hay precio gratis cada segundo: ahi solo corren las
# estrategias que miran solo a Kalshi, como E2). En BTC el par ya no manda: desde la v2.2.1 la
# referencia de BTC es el indice multibolsa (ver FUENTES_INDICE_BTC arriba).
# "real" = si ese mercado puede usar dinero real (por defecto solo Bitcoin).
MERCADOS_DEF = [
    {"id": "btc", "nombre": "Bitcoin", "serie": "KXBTC15M", "spot": "BTC-USD", "activo": True, "real": True},
    {"id": "oro", "nombre": "Oro", "serie": "KXGOLD15M", "spot": "PAXG-USD", "proxy": True, "activo": False, "real": False},
    {"id": "plata", "nombre": "Plata", "serie": "KXSILVER15M", "spot": None, "activo": False, "real": False},
    {"id": "sp500", "nombre": "S&P 500", "serie": "KXINX15M", "spot": None, "activo": False, "real": False},
    {"id": "eth", "nombre": "Ethereum", "serie": "KXETH15M", "spot": "ETH-USD", "activo": False, "real": False},
    {"id": "sol", "nombre": "Solana", "serie": "KXSOL15M", "spot": "SOL-USD", "activo": False, "real": False},
    {"id": "xrp", "nombre": "XRP", "serie": "KXXRP15M", "spot": "XRP-USD", "activo": False, "real": False},
]
SIGMA_DEF = {"btc": 0.00008}

# Estrategias nuevas que se agregan solas a config.json (sin tocar tus ajustes de las demas)
NUEVAS = [
    {"id": "casaguire2_25", "nombre": "E7 \u00b7 Casaguire2",
     "descripcion": "Toda la ventana (desde que faltan 15 min hasta 1 min): si un lado cae o sube mas de 25c en 2 min, compra en contra del movimiento. Stop escalonado cada 2.5c: al subir 2.5c pone el stop en la entrada y lo sube 2.5c cada vez; si se devuelve, vende. 25c fue el mejor punto del historial de un mes.",
     "tipo": "rebote", "activa": True, "precio_min": 3, "precio_max": 90, "seg_min": 60, "seg_max": 900,
     "caida_min": 25, "ventana_seg": 120, "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None,
     "trailing": {"inicio_c": 2.5, "paso_c": 2.5, "distancia_c": 2.5}},
    {"id": "casaguire2", "nombre": "E7 \u00b7 Casaguire2 (10c)",
     "descripcion": "Toda la ventana (desde que faltan 15 min hasta 1 min): si un lado cae mas de 10c en 2 min (o el otro sube 10c), compra el lado que cayo, en contra del movimiento. Stop escalonado cada 2.5c: al subir 2.5c pone el stop en la entrada y lo sube 2.5c cada vez; si se devuelve, vende.",
     "tipo": "rebote", "activa": True, "precio_min": 3, "precio_max": 90, "seg_min": 60, "seg_max": 900,
     "caida_min": 10, "ventana_seg": 120, "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None,
     "trailing": {"inicio_c": 2.5, "paso_c": 2.5, "distancia_c": 2.5}},
    {"id": "fav_sube5_max30", "nombre": "E6 \u00b7 E1 + stop a -30c del precio mas alto",
     "descripcion": "Igual que E3, pero el stop de 30c se mide desde el precio mas alto que alcanzo (si nunca subio, desde la entrada). Compra a 75, sube a 78: ese stop pasa a 48. Ademas tiene el stop que sube cada 5c de E1.",
     "tipo": "favorito", "activa": True, "precio_min": 75, "precio_max": 85, "seg_min": 540, "seg_max": 660,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None, "stop_desde_max_c": 30,
     "trailing": {"inicio_c": 5, "paso_c": 5, "distancia_c": 5}},
    {"id": "f85_68_stop30", "nombre": "E4 \u00b7 Favorito 85-89c (faltan 6-8 min) + stop -30c",
     "descripcion": "Mejor escenario del historial de un mes (14 nov-15 dic): compra el favorito a 85-89c cuando faltan 6-8 min; vende si baja 30c; si no, espera el resultado. Historico: +$0.09 por operacion de $10.",
     "tipo": "favorito", "activa": True, "precio_min": 85, "precio_max": 89, "seg_min": 360, "seg_max": 480,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None, "stop_c": 30},
    {"id": "f85_12_meta5", "nombre": "E5 \u00b7 Favorito 85-89c (faltan 1-2 min) + meta +5c",
     "descripcion": "Segundo mejor escenario del historial: compra el favorito a 85-89c cuando faltan 1-2 min y pone venta a +5c; si no llega, espera el resultado. Historico: +$0.29 por operacion de $10 (pocas operaciones).",
     "tipo": "favorito", "activa": True, "precio_min": 85, "precio_max": 89, "seg_min": 60, "seg_max": 120,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None, "meta_c": 5},
    {"id": "fav_sube5", "nombre": "E1 \u00b7 E2 + stop que sube cada 5c",
     "descripcion": "Misma entrada que E2 (75-85c, faltan 9-11 min). Cuando sube 5c sobre la entrada pone el stop en la entrada (compra a 75: llega a 80, stop 75) y lo sube 5c cada vez que sube 5c (85: stop 80; 90: stop 85...). Si baja al stop vende; si no, espera el resultado.",
     "tipo": "favorito", "activa": True, "precio_min": 75, "precio_max": 85, "seg_min": 540, "seg_max": 660,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None,
     "trailing": {"inicio_c": 5, "paso_c": 5, "distancia_c": 5}},
    {"id": "fav_sube5_stop30", "nombre": "E3 \u00b7 E1 + stop a -30c",
     "descripcion": "Igual que E1, y ademas vende si el precio baja 30c desde la entrada (compra a 75: vende en 45).",
     "tipo": "favorito", "activa": True, "precio_min": 75, "precio_max": 85, "seg_min": 540, "seg_max": 660,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None, "stop_c": 30,
     "trailing": {"inicio_c": 5, "paso_c": 5, "distancia_c": 5}},
    {"id": "favorito_espera_horario", "nombre": "Favorito 75-85c esperando, sin 9am-3pm",
     "tipo": "favorito", "activa": True, "precio_min": 75, "precio_max": 85, "seg_min": 540, "seg_max": 660,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None, "horas_excluidas": [[9, 15]]},
    {"id": "escalon_90_95", "nombre": "E7 \u00b7 Hasta el final + stop escalonado 85/95",
     "tipo": "favorito", "activa": True, "precio_min": 75, "precio_max": 85, "seg_min": 540, "seg_max": 660,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None, "escalones": [85, 95]},
    {"id": "escalon_90_95_stop50", "nombre": "E8 \u00b7 Como E7 + stop a -50%",
     "tipo": "favorito", "activa": True, "precio_min": 75, "precio_max": 85, "seg_min": 540, "seg_max": 660,
     "meta_pct": None, "stop_pct": 50, "monto": 10, "max_por_dia": None, "escalones": [85, 95]},
    {"id": "modelo_trailing", "nombre": "E9 \u00b7 E3 + stop desde +20c que sube cada 5c", "copiar_de": "modelo",
     "tipo": "modelo", "activa": True, "precio_min": 30, "precio_max": 80, "ventaja_min": 0.05,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None,
     "trailing": {"inicio_c": 20, "paso_c": 5}},
    {"id": "modelo_trailing_stop30", "nombre": "E10 \u00b7 E9 + stop a -30c", "copiar_de": "modelo",
     "tipo": "modelo", "activa": True, "precio_min": 30, "precio_max": 80, "ventaja_min": 0.05,
     "meta_pct": None, "stop_pct": None, "stop_c": 30, "monto": 10, "max_por_dia": None,
     "trailing": {"inicio_c": 20, "paso_c": 5}},
    {"id": "adelanto", "nombre": "E11 \u00b7 Adelanto: BTC se mueve antes que Kalshi",
     "tipo": "adelanto", "activa": True, "precio_min": 30, "precio_max": 80, "seg_min": 120, "seg_max": 780,
     "ventaja_min": 0.05, "ventana_seg": 15, "mov_min": 0.06, "salida_seg": 10, "giro_min": 0.04,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None},
    # Banco de ideas (Francisco, 16 dic 2026): las ideas I6-I9 y sus referencias F1 y C5 corren aqui, en papel,
    # con el libro de ordenes en vivo (igual que el bot real), para que las pruebas sean reales. Sin dinero real.
    # Entrada de todas: favorito 75-85c cuando faltan de 10 a 1 min, $10.
    {"id": "banco_f1", "nombre": "Banco F1 · Favorito + meta +10%",
     "descripcion": "Referencia del banco de ideas: favorito 75-85c (faltan 10 a 1 min), vende a +10%; si no llega, espera el resultado.",
     "tipo": "favorito", "activa": True, "precio_min": 75, "precio_max": 85, "seg_min": 60, "seg_max": 600,
     "meta_pct": 10, "stop_pct": None, "monto": 10, "max_por_dia": None},
    {"id": "banco_c5", "nombre": "Banco C5 · Favorito sin meta ni stop",
     "descripcion": "Referencia del banco de ideas: favorito 75-85c (faltan 10 a 1 min) y espera el resultado.",
     "tipo": "favorito", "activa": True, "precio_min": 75, "precio_max": 85, "seg_min": 60, "seg_max": 600,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None},
    {"id": "banco_i6", "nombre": "Banco I6 · Stop por tiempo",
     "descripcion": "Entrada de C5. Sin stop con mas de 5 min; de 5 a 2 min vende todo si cae a 50c o menos; ultimos 2 min vende todo si cae a 60c o menos.",
     "tipo": "favorito", "activa": True, "precio_min": 75, "precio_max": 85, "seg_min": 60, "seg_max": 600,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None, "salida_tiempo": True},
    {"id": "banco_i6b", "nombre": "Banco I6b · Stop por tiempo, vende la mitad",
     "descripcion": "Igual que I6, pero al saltar el stop vende solo la mitad y la otra mitad espera el resultado.",
     "tipo": "favorito", "activa": True, "precio_min": 75, "precio_max": 85, "seg_min": 60, "seg_max": 600,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None, "salida_tiempo": True, "vender_mitad": True},
    {"id": "banco_i7", "nombre": "Banco I7 · I6 + emergencia -50%",
     "descripcion": "Igual que I6, y ademas vende todo si cae 50% desde la compra.",
     "tipo": "favorito", "activa": True, "precio_min": 75, "precio_max": 85, "seg_min": 60, "seg_max": 600,
     "meta_pct": None, "stop_pct": 50, "monto": 10, "max_por_dia": None, "salida_tiempo": True},
    {"id": "banco_i8d", "nombre": "Banco I8d · I6 + asegura 92c -> compra",
     "descripcion": "Igual que I6; si el favorito llega a 92c y vuelve al precio de compra, vende todo.",
     "tipo": "favorito", "activa": True, "precio_min": 75, "precio_max": 85, "seg_min": 60, "seg_max": 600,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None, "salida_tiempo": True, "candado": 92},
    {"id": "banco_i8a", "nombre": "Banco I8a · I6 + asegura 95c -> 85c",
     "descripcion": "Igual que I6; si el favorito llega a 95c y vuelve a 85c, vende todo.",
     "tipo": "favorito", "activa": True, "precio_min": 75, "precio_max": 85, "seg_min": 60, "seg_max": 600,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None, "salida_tiempo": True,
     "candado": 95, "candado_piso": 85},
    {"id": "banco_i9", "nombre": "Banco I9 · I6 + escalera 85/90/95",
     "descripcion": "Idea de Francisco. Igual que I6; llega a 85c: piso 85c; llega a 90c: piso 90c; llega a 95c: piso 95c. Vende todo si toca el piso (el piso nunca baja y solo cuenta sobre el precio de compra).",
     "tipo": "favorito", "activa": True, "precio_min": 75, "precio_max": 85, "seg_min": 60, "seg_max": 600,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None, "salida_tiempo": True,
     "escalera": [[85, 85], [90, 90], [95, 95]]},
    {"id": "banco_i9b", "nombre": "Banco I9b · I6 + escalera con aire",
     "descripcion": "Igual que I6; llega a 90c: piso 85c; llega a 95c: piso 90c. Vende todo si toca el piso.",
     "tipo": "favorito", "activa": True, "precio_min": 75, "precio_max": 85, "seg_min": 60, "seg_max": 600,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None, "salida_tiempo": True,
     "escalera": [[90, 85], [95, 90]]},
    # I4 (Francisco, 16 dic 2026): aprobada tras las pruebas de robustez del 11-15 dic (segundo a segundo).
    {"id": "banco_i4", "nombre": "Banco I4 · Favorito solo de 10 a 7 min, sin meta ni stop",
     "descripcion": "Favorito 75-85c, entra solo cuando faltan de 10 a 7 min; no vende: espera el resultado. Pruebas 11-15 dic en BTC: +$167.76 en 347 ops, 5 de 5 dias positivos, aguanta precio 1-2c peor. En Oro no gano.",
     "tipo": "favorito", "activa": True, "precio_min": 75, "precio_max": 85, "seg_min": 420, "seg_max": 600,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None},
    # M- (Muse, 18 dic 2026, v2.2.0): disenadas con la muestra 12-15 dic y validadas FUERA de
    # muestra contra los ticks del 16-17 dic con el motor del bot (ver ESTRATEGIAS-M.md). Solo papel:
    # no estan en ningun modelo real. La familia adelanto no produjo ninguna M-: su madre perdio
    # -$336.72 fuera de muestra y las 11 variantes tambien.
    {"id": "m_fav_candado", "nombre": "M-001 · Favorito 75-85c con candado en 92c",
     "descripcion": "Favorito_espera (75-85c, faltan 9-11 min) + candado: si el bid llega a 92c y vuelve al precio de entrada, vende todo. Mineria 12-15 dic: el favorito toca +15c antes que -30c en el 72.0% de las ops (MFE mediana +21.2c), pero sin proteccion sus perdidas a resultado promedian -$9.81. Fuera de muestra 16-17 dic: +$71.23 (127 ops) vs +$44.41 de la madre, con perdida promedio -$3.94 vs -$9.83.",
     "tipo": "favorito", "activa": True, "precio_min": 75, "precio_max": 85, "seg_min": 540, "seg_max": 660,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None, "candado": 92, "candado_piso": None},
    {"id": "m_mod_banda_ventaja", "nombre": "M-002 · Modelo solo 50-64c y ventaja >= 0.10",
     "descripcion": "Modelo restringido a la banda que concentro el P&L en la muestra 12-15 dic (50-64c: +$139.70 en 131 ops, 90.8% gan.; 30-49c: -$6.30; 65-74c: -$13.83) y a ventaja >= 0.10 (ventaja 0.10-0.20 en diseno: 86.5% gan.; ventaja < 0.05: -$177.70 en el total). Sin meta ni stop: espera el resultado. Fuera de muestra 16-17 dic: +$59.15 (105 ops) vs -$89.21 de la madre; ojo: el 17 dic fue negativo (-$39.22).",
     "tipo": "modelo", "activa": True, "precio_min": 50, "precio_max": 64, "seg_min": 0, "seg_max": 900,
     "ventaja_min": 0.10, "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None},
    {"id": "m_mod_banda", "nombre": "M-003 · Modelo solo 50-64c",
     "descripcion": "Igual que M-002 pero con la ventaja minima de la madre (0.05): aisla el efecto de la banda 50-64c, la unica positiva de modelo en la muestra de diseno. Fuera de muestra 16-17 dic: +$23.16 (142 ops) vs -$89.21 de la madre; ojo: el 17 dic fue negativo (-$72.41).",
     "tipo": "modelo", "activa": True, "precio_min": 50, "precio_max": 64, "seg_min": 0, "seg_max": 900,
     "ventaja_min": 0.05, "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None},
    # M-005 (Muse, 18 dic 2026, v2.2.2): M-001 con entrada LIMITE a bid+1c y ventana de 30 s,
    # la unica candidata que el estudio de ejecucion sostuvo en AMBAS muestras (diseno
    # +$131.98 vs +$97.36 taker; fuera de muestra +$81.08 vs +$71.23). La regla de fill es la
    # del motor del estudio (entrada_modo "maker_bid1", maker_ventana_seg 30). Solo papel:
    # su camino de entrada nunca toca la ruta de dinero real.
    {"id": "m_fav_candado_limite", "nombre": "M-005 · M-001 con entrada limite a bid+1c (30 s)",
     "descripcion": "Igual que M-001 (favorito 75-85c, faltan 9-11 min, candado en 92c), pero NO compra al precio de venta: deja una orden limite 1c sobre el precio de compra (bid+1) y espera hasta 30 s a que el mercado baje hasta ella; si no se llena, la orden se cancela y no persigue el precio. Estudio de ejecucion 18-dic: diseno +$131.98 vs +$97.36 de M-001 y fuera de muestra +$81.08 vs +$71.23. Candidata en validacion con datos frescos; solo papel.",
     "tipo": "favorito", "activa": True, "precio_min": 75, "precio_max": 85, "seg_min": 540, "seg_max": 660,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None, "candado": 92, "candado_piso": None,
     "entrada_modo": "maker_bid1", "maker_ventana_seg": 30},
    # M-007 (Muse, 18 dic 2026, v2.2.5): la madre favorito_espera SIN candado y con trailing
    # de zona — la unica hipotesis que el estudio de reversa final vio ganar en diseno Y fuera
    # de muestra sobre su base (trail5 · 92c · <=180 s: delta +$1.95 / +$38.61; totales OOS de
    # la madre con trailing +$83.02 contra +$71.23 de M-001 con candado). Parametros CONGELADOS
    # del estudio: no se re-ajustan. Entra en papel EN PARALELO a M-001 (control) para acumular
    # el cabeza a cabeza EN VIVO con dias frescos. Solo papel: nunca entra en una ruta real.
    {"id": "m_fav_zona", "nombre": "M-007 · Favorito con trailing de zona",
     "descripcion": "La madre de M-001 (favorito 75-85c, faltan 9-11 min) SIN candado: aguanta a resultado, salvo que al final de la ventana el precio llegue a 92c faltando 3 min o menos: ahi se arma un stop que sigue al precio mas alto y vende si cae 5c bajo ese pico. Tras esa venta no vuelve a entrar en la misma ventana. Estudio de reversa final 18-dic: sobre la madre gano en diseno (+$1.95) y fuera de muestra (+$38.61); la madre con trailing hizo +$83.02 fuera de muestra contra +$71.23 de M-001 con candado. Parametros congelados del estudio; candidata en validacion EN VIVO con dias frescos, en paralelo a M-001 como control; solo papel.",
     "tipo": "favorito", "activa": True, "precio_min": 75, "precio_max": 85, "seg_min": 540, "seg_max": 660,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None,
     "zona_precio_c": 92, "zona_segundos": 180, "zona_distancia_c": 5},
    # SEGURO DE RESIEMBRA (v2.2.29, 27 dic 2026): M-009 nace APAGADA al sembrarse.
    # Es el estado que Francisco decidio el 26-dic-2026 (apagada, historial intacto).
    # Antes nacia encendida por fabrica: tras la reversion de config.json que Dropbox
    # hizo el 27-dic-2026 a las 19:07:42 EST (volvio un config de ~23/24-dic y M-009,
    # M-010 y M-013 desaparecieron del bot), un reinicio la habria resucitado ENCENDIDA
    # contra la decision del dueno. M-010 y M-013 nacen encendidas, como se decidio.
    # M-009 (Muse, 24 dic 2026, v2.2.26): clon EXACTO de M-001 restringido a las horas
    # fuertes del estudio de horas de Diana (23 dic 2026, 940 operaciones cerradas del
    # historial completo): picos a las 00-02h y a las 19h; huecos a las 06h (-$42.88
    # combinadas entre M-001 y M-007) y 21h debil. Por orden de Francisco (24 dic 2026)
    # corre EN PARALELO a M-001 como su control, pero solo puede ENTRAR de 00:00 a 02:59
    # y de 19:00 a 19:59 (hora de Nueva York): horas_excluidas [[3, 19], [20, 24]]. El
    # bloqueo de horario del motor (en_horario_excluido) solo cierra entradas; las
    # salidas de posiciones abiertas NO se bloquean. Solo papel.
    {"id": "m_fav_candado_horas", "nombre": "M-009 · M-001 solo horas fuertes (12-3 AM y 7 PM)",
     "descripcion": "Clon exacto de M-001 (favorito 75-85c, faltan 9-11 min, candado en 92c) que solo puede entrar en las horas fuertes del estudio de horas del 23-dic (940 operaciones cerradas): de 12:00 a 2:59 AM y de 7:00 a 7:59 PM (hora de Nueva York). Las peores horas conocidas quedan fuera por construccion: las 6 AM (-$42.88 combinadas) y las 9 PM (debil). Creada el 24-dic-2026 por orden de Francisco; corre en papel en paralelo a M-001, que sigue intacta como control. Solo papel.",
     "tipo": "favorito", "activa": False, "precio_min": 75, "precio_max": 85, "seg_min": 540, "seg_max": 660,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None, "candado": 92, "candado_piso": None,
     "horas_excluidas": [[3, 19], [20, 24]]},
    # M-010 (Muse, 24 dic 2026, v2.2.26): clon EXACTO de M-007 con la misma ventana de
    # horas fuertes de M-009 (ver arriba): solo puede ENTRAR de 00:00 a 02:59 y de 19:00
    # a 19:59 (hora de Nueva York). M-007 queda intacta y el cabeza a cabeza M-007 vs
    # M-001 del 26-dic sigue sin cambios; M-010 corre en papel en paralelo como su
    # version con filtro de horas. Solo papel.
    {"id": "m_fav_zona_horas", "nombre": "M-010 · M-007 solo horas fuertes (12-3 AM y 7 PM)",
     "descripcion": "Clon exacto de M-007 (favorito 75-85c, faltan 9-11 min, sin candado, trailing de zona 92c/180 s/5c) que solo puede entrar en las horas fuertes del estudio de horas del 23-dic (940 operaciones cerradas): de 12:00 a 2:59 AM y de 7:00 a 7:59 PM (hora de Nueva York). Las peores horas conocidas quedan fuera por construccion: las 6 AM (-$42.88 combinadas) y las 9 PM (debil). Creada el 24-dic-2026 por orden de Francisco; corre en papel en paralelo a M-007, que sigue intacta como control, y el cabeza a cabeza del 26-dic no cambia. Solo papel.",
     "tipo": "favorito", "activa": True, "precio_min": 75, "precio_max": 85, "seg_min": 540, "seg_max": 660,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None,
     "zona_precio_c": 92, "zona_segundos": 180, "zona_distancia_c": 5,
     "horas_excluidas": [[3, 19], [20, 24]]},
    # M-013 (Muse, 26 dic 2026, v2.2.27): SOMBRA de validacion de la combinacion
    # ganadora del estudio de combinaciones de Diana del 26-dic (ventana 19-25 dic,
    # historial vivo + liquidaciones oficiales de Kalshi): primera entrada + SIN
    # reentrada + AGUANTAR a resultado. En esa ventana, la combinacion sobre la
    # entrada de M-001 habria dado +$53.94 (301 ops, 80.4% aciertos, +$0.179/op)
    # contra -$26.65 de M-001 tal cual: sus 57 reentradas tras el candado perdieron
    # -$44.62 (ganaron 32 y perdieron 25, pero la perdida promedio -$4.55 duplica
    # la ganancia promedio +$2.16, con perdidas casi completas repetidas) y las
    # salidas por proteccion restaron mas de lo que salvaron (aguantar todo:
    # +$50.87 en M-001 y +$8.47 en M-007). OJO: el estudio NO es fuera de muestra
    # (la combinacion se eligio sobre los mismos dias que la juzgan); esta
    # estrategia existe para validarla con DIAS FRESCOS en papel antes de tocar
    # ninguna estrategia viva. Entrada EXACTA de M-001 (favorito 75-85c, faltan
    # 9-11 min, monto $10) y NINGUNA salida anticipada: sin candado, sin trailing
    # de zona, sin meta ni stop, sin salida por tiempo y con la venta automatica
    # en el tope APAGADA (vender_en_c None: real.niveles_salida devuelve
    # vender=None y la posicion solo cierra con la liquidacion oficial de
    # Kalshi). La reentrada queda en False y, sin salidas anticipadas, la
    # posicion solo puede cerrar al vencimiento del mercado: maximo UNA entrada
    # por ticker por construccion. Nace el mismo dia en que Francisco apago
    # M-001, M-005 y M-009 (26-dic-2026, flags activa=false desde el panel: ya no
    # abren, sus posiciones abiertas siguen su curso y liquidan normal); M-007,
    # M-010 y M-001 Manual quedan intactas como controles. Solo papel: nunca
    # entra en una ruta de dinero real.
    {"id": "m_fav_sin_reentrada", "nombre": "M-013 · Sombra combinación: sin reentrada + aguantar",
     "descripcion": "Sombra de validacion de la combinacion ganadora del estudio de combinaciones del 26-dic: entrada exacta de M-001 (favorito 75-85c, faltan 9-11 min, $10), UNA sola entrada por ticker (sin reentrada) y aguantar hasta la liquidacion oficial de Kalshi, sin ninguna salida anticipada (sin candado, sin trailing de zona, sin meta/stop, sin salida por tiempo, sin venta en el tope de 99c). En la ventana 19-25 dic esa combinacion habria dado +$53.94 contra -$26.65 de M-001 tal cual, pero el estudio no es fuera de muestra: esta estrategia corre en papel con dias frescos para validarla antes de tocar ninguna viva. Creada el 26-dic-2026 por orden de Francisco, el mismo dia que apago M-001, M-005 y M-009. Solo papel.",
     "tipo": "favorito", "activa": True, "precio_min": 75, "precio_max": 85, "seg_min": 540, "seg_max": 660,
     "meta_pct": None, "stop_pct": None, "monto": 10, "max_por_dia": None,
     "meta_c": None, "stop_c": None, "candado": None, "candado_piso": None,
     "vender_en_c": None, "vender_pct": None,
     "reentrada": False, "salida_tiempo": False},
    # M-001 Manual (Francisco, 19 dic 2026, v2.2.8): variante MANUAL de M-001, pedida por
    # Francisco tras el estudio semiautomatico del 19-dic: la discrecion solo tuvo valor en
    # la familia favorito, y el candado automatico saldria antes de que su criterio aplique.
    # Entradas EXACTAS de M-001 (copiar_de hereda de la config viva: favorito 75-85c, faltan
    # 9-11 min, monto $10, reentrada como M-001) pero SIN candado y sin ningun stop
    # automatico: la unica salida automatica que conserva es la venta en el tope de 99c,
    # prepuesta como en todas las estrategias. El resto de salidas las hace Francisco a
    # mano desde el panel. Nace APAGADA: el la enciende al empezar su sesion manual y la
    # apaga al terminar. El motor ya limita a UNA posicion abierta por estrategia (chequeo
    # en _entries), asi que nunca abre una segunda mientras la primera siga abierta.
    # Solo papel: no entra en ninguna ruta de dinero real.
    {"id": "m_fav_manual", "nombre": "M-001 Manual (sin candado)", "copiar_de": "m_fav_candado",
     "descripcion": "Variante manual de M-001: mismas entradas (favorito 75-85c, faltan 9-11 min), SIN candado en 92c y sin stops automaticos; solo conserva la venta automatica en el tope de 99c. Las demas salidas las decide Francisco a mano desde el panel. Nace apagada: se enciende solo durante sus sesiones manuales. Maximo una posicion abierta a la vez (limite del motor por estrategia). Solo papel.",
     "activa": False, "vender_en_c": 99, "vender_pct": None,
     "meta_pct": None, "stop_pct": None, "meta_c": None, "stop_c": None,
     "candado": None, "candado_pct": None, "candado_piso": None, "candado_piso_pct": None,
     "stop_desde_max_c": None, "stop_desde_max_pct": None,
     "reentrada": True, "reentrada_seg_min": 60, "salida_tiempo": False},
    # M-003 Manual (Francisco, 19 dic 2026, v2.2.20): el mismo patron de la M-001 Manual
    # aplicado a M-003, pedido por Francisco («crea la M-003 Manual y lo medimos» + «creale
    # el atlas»). Entradas EXACTAS de M-003 (copiar_de hereda de la config viva: modelo en
    # banda 50-64c con la ventaja minima de la M-003 pura, 0.05 — SIN el filtro de ventaja
    # >= 0.10 de M-002), pero sin NINGUNA salida automatica (sin meta, sin stops, sin
    # trailing, sin salida por tiempo ni por zona): la unica que conserva es la venta en el
    # tope de 99c, como en la M-001 Manual. El resto lo vende Francisco a mano desde el
    # panel. Nace APAGADA. Maximo una posicion abierta a la vez (limite del motor por
    # estrategia). Su tarjeta en el panel lleva el medidor AGUANTA/VENDE con el atlas de la
    # familia MODELO (la M-003 automatica NO lleva medidor: Francisco lo rechazo para la
    # automatica). MEDICION: cada venta A MANO de esta estrategia (boton «Cerrar ahora» o
    # stop manual) queda registrada y, al liquidarse la ventana, el bot anota el
    # contrafactual de aguantar hasta el vencimiento (cf_* en la operacion cerrada) para
    # comparar su mano contra aguantar sin hojas manuales. Solo papel: no entra en
    # ninguna ruta de dinero real.
    {"id": "m_mod_manual", "nombre": "M-003 Manual", "copiar_de": "m_mod_banda",
     "descripcion": "Variante manual de M-003: mismas entradas (modelo en banda 50-64c, ventaja minima 0.05, la M-003 pura sin el filtro de M-002), SIN ninguna salida automatica; solo conserva la venta automatica en el tope de 99c. Las demas salidas las decide Francisco a mano desde el panel, y cada venta a mano se mide contra aguantar hasta el vencimiento (contrafactual en la operacion cerrada). Su tarjeta lleva el medidor del atlas de la familia modelo. Nace apagada: se enciende solo durante sus sesiones manuales. Maximo una posicion abierta a la vez (limite del motor por estrategia). Solo papel.",
     "activa": False, "vender_en_c": 99, "vender_pct": None,
     "meta_pct": None, "stop_pct": None, "meta_c": None, "stop_c": None,
     "candado": None, "candado_pct": None, "candado_piso": None, "candado_piso_pct": None,
     "stop_desde_max_c": None, "stop_desde_max_pct": None,
     "reentrada": True, "reentrada_seg_min": 60, "salida_tiempo": False},
]

# Estrategias retiradas: se quitan solas de config.json (su historial se queda)
RETIRAR = ["favorito", "stop_tiempo", "stop_tiempo_candado", "escalon_stop50_trailing",
           "escalon_90_95", "escalon_90_95_stop50",
           # 15 dic 2026: con precios reales perdieron; Francisco las borra
           "modelo", "favorito_espera_horario", "modelo_trailing", "modelo_trailing_stop30", "adelanto",
           # 19 dic 2026 (v2.2.7): auditoria de viabilidad de Diana por orden de Francisco
           # («ve eliminando estrategias que ya no son viables»). Las tres heredadas E-/F- ya
           # estaban apagadas en el panel y su record completo en papel es negativo con
           # muestra significativa (operaciones.csv del bot): f85_12_meta5 (E-4 Final)
           # 59 ops, neto -$57.79 · e7_1797419327 (E-5 Full) 165 ops, neto -$57.26 ·
           # e6_1797558833 (E-6) 75 ops, neto -$34.12. Se retiran de config.json; su
           # historial se queda y sus definiciones quedan archivadas en CAMBIOS-2.2.7.md
           # (reversible: quitar el id de esta lista y de estrategias_retiradas).
           "f85_12_meta5", "e7_1797419327", "e6_1797558833"]

# Nombre (con su numero, en orden) y explicacion de cada prueba. Se aplican solos a config.json.
NOMBRES = {
    "favorito_espera": ("E2 \u00b7 Favorito hasta el final",
                        "Compra el lado que cuesta 75-85c cuando faltan 9-11 min y no vende: espera el resultado (gana $1 o $0 por contrato)."),
    "modelo": ("E3 \u00b7 Modelo con ventaja",
               "Compra entre 30-80c cuando el modelo de BTC ve 5 puntos o mas de ventaja sobre el precio; sin meta: espera el resultado."),
    "favorito_espera_horario": ("E4 \u00b7 Favorito hasta el final, sin 9am-3pm",
                                "Igual que E2, pero no opera de 9 a.m. a 3 p.m. (hora de Nueva York)."),
    "escalon_90_95": ("E7 \u00b7 Hasta el final + stop escalonado 85/95",
                      "Entrada de E2 y espera el resultado, pero si el precio llega a 85c pone un stop en 85c "
                      "(vende si baja de 85c); si llega a 95c sube el stop a 95c (vende si baja de 95c)."),
    "escalon_90_95_stop50": ("E8 \u00b7 Como E7 + stop a -50%",
                             "Igual que E7, y ademas vende si el precio cae a la mitad de lo que pagaste (perdida de 50%)."),
    "modelo_trailing": ("E9 \u00b7 E3 + stop desde +20c que sube cada 5c",
                        "Misma entrada que E3 y sin meta. Cuando el precio sube 20c sobre la entrada pone un stop ahi "
                        "(compra a 50c: stop en 70c) y lo sube cada 5c (75c, 80c...). Vende si baja del stop; si no, espera el resultado."),
    "modelo_trailing_stop30": ("E10 \u00b7 E9 + stop a -30c",
                               "Igual que E9, y ademas vende si el precio baja 30c desde la entrada "
                               "(compra a 50c: vende en 20c; compra a 60c: vende en 30c)."),
    "adelanto": ("E11 \u00b7 Adelanto: BTC se mueve antes que Kalshi",
                 "Mira cada segundo el precio real de BTC y el de Kalshi. Si BTC se mueve (en 15 s el modelo cambia 6 puntos o mas) "
                 "y Kalshi todavia no lo refleja (se movio menos de la mitad), entra a favor del movimiento con 5c+ de ventaja "
                 "(30-80c). Sale cuando BTC se voltea (en 10 s el modelo cae 4 puntos en su contra); si no, espera el resultado."),
    "m_fav_candado": ("M-001 · Favorito 75-85c con candado en 92c",
                      "Favorito_espera con candado: si el precio llega a 92c y vuelve a la entrada, vende todo en vez de "
                      "esperar el resultado. Disenada con datos 12-15 dic; validada fuera de muestra 16-17 dic: +$71.23 "
                      "contra +$44.41 de E2, con la perdida promedio recortada de -$9.83 a -$3.94."),
    "m_mod_banda_ventaja": ("M-002 · Modelo solo 50-64c y ventaja >= 0.10",
                            "Modelo solo en la banda 50-64c y con ventaja de 10 puntos o mas, que es donde la muestra "
                            "12-15 dic gano. Fuera de muestra 16-17 dic: +$59.15 contra -$89.21 de E3 sin restringir."),
    "m_mod_banda": ("M-003 · Modelo solo 50-64c",
                    "Modelo solo en la banda 50-64c con la ventaja minima de siempre (0.05). Fuera de muestra "
                    "16-17 dic: +$23.16 contra -$89.21 de E3 sin restringir."),
    "m_fav_candado_limite": ("M-005 · M-001 con entrada limite a bid+1c (30 s)",
                             "Igual que M-001 (favorito 75-85c, faltan 9-11 min, candado en 92c), pero no compra "
                             "al precio de venta: deja una orden limite 1c sobre el precio de compra (bid+1) y "
                             "espera hasta 30 s a que el mercado baje hasta ella; si no se llena, se cancela y "
                             "no persigue el precio. Estudio de ejecucion 18-dic: mejoro a M-001 en diseno "
                             "(+$131.98 vs +$97.36) y fuera de muestra (+$81.08 vs +$71.23). Candidata en "
                             "validacion con datos frescos; solo papel."),
    "m_fav_zona": ("M-007 · Favorito con trailing de zona",
                   "La madre de M-001 sin candado: aguanta a resultado, pero si faltando 3 min o menos "
                   "el precio llega a 92c, se arma un stop que sigue al pico y vende si cae 5c bajo el; "
                   "tras esa venta no reentra en la ventana. Parametros congelados del estudio de reversa "
                   "final (trail5 · 92c · <=180 s): fuera de muestra la madre con trailing hizo +$83.02 "
                   "contra +$71.23 de M-001. Corre en papel en paralelo a M-001 para el cabeza a cabeza en vivo."),
    "m_fav_candado_horas": ("M-009 · M-001 solo horas fuertes (12-3 AM y 7 PM)",
                            "Clon exacto de M-001 (favorito 75-85c, faltan 9-11 min, candado en 92c) que solo "
                            "puede entrar de 12:00 a 2:59 AM y de 7:00 a 7:59 PM (hora de Nueva York), las "
                            "horas fuertes del estudio de horas del 23-dic (940 operaciones cerradas; fuera "
                            "quedan las 6 AM, -$42.88 combinadas, y las 9 PM debil). Creada el 24-dic-2026 "
                            "por orden de Francisco; corre en papel en paralelo a M-001, que sigue intacta "
                            "como control. Solo papel."),
    "m_fav_zona_horas": ("M-010 · M-007 solo horas fuertes (12-3 AM y 7 PM)",
                         "Clon exacto de M-007 (favorito 75-85c, faltan 9-11 min, sin candado, trailing de "
                         "zona 92c/180 s/5c) que solo puede entrar de 12:00 a 2:59 AM y de 7:00 a 7:59 PM "
                         "(hora de Nueva York), las horas fuertes del estudio de horas del 23-dic (940 "
                         "operaciones cerradas; fuera quedan las 6 AM, -$42.88 combinadas, y las 9 PM "
                         "debil). Creada el 24-dic-2026 por orden de Francisco; corre en papel en paralelo "
                         "a M-007, que sigue intacta como control, y el cabeza a cabeza del 26-dic no "
                         "cambia. Solo papel."),
    "m_fav_sin_reentrada": ("M-013 · Sombra combinación: sin reentrada + aguantar",
                            "Entrada exacta de M-001 (favorito 75-85c, faltan 9-11 min, $10), una sola "
                            "entrada por ticker y aguantar hasta la liquidacion oficial de Kalshi, sin "
                            "ninguna salida anticipada (ni candado, ni trailing de zona, ni venta en el "
                            "tope de 99c). Sombra de validacion con dias frescos de la combinacion "
                            "ganadora del estudio de combinaciones del 26-dic (en la ventana 19-25 dic "
                            "habria dado +$53.94 contra -$26.65 de M-001 tal cual; el estudio no es "
                            "fuera de muestra). Creada el 26-dic-2026 por orden de Francisco, el mismo "
                            "dia que apago M-001, M-005 y M-009. Solo papel."),
    "m_fav_manual": ("M-001 Manual (sin candado)",
                     "Variante manual de M-001: mismas entradas (favorito 75-85c, faltan 9-11 min), SIN candado en 92c y sin stops automaticos; solo conserva la venta automatica en el tope de 99c. Las demas salidas las decide Francisco a mano desde el panel. Nace apagada: se enciende solo durante sus sesiones manuales. Maximo una posicion abierta a la vez (limite del motor por estrategia). Solo papel."),
    "m_mod_manual": ("M-003 Manual",
                     "Variante manual de M-003: mismas entradas (modelo en banda 50-64c, ventaja minima 0.05, la M-003 pura sin el filtro de M-002), SIN ninguna salida automatica; solo conserva la venta automatica en el tope de 99c. Las demas salidas las decide Francisco a mano desde el panel, y cada venta a mano se mide contra aguantar hasta el vencimiento (contrafactual en la operacion cerrada). Su tarjeta lleva el medidor del atlas de la familia modelo. Nace apagada: se enciende solo durante sus sesiones manuales. Maximo una posicion abierta a la vez (limite del motor por estrategia). Solo papel."),
}


# ----------------------------------------------------------------- utilidades
def guardar_seguro(path, texto):
    """Escribe un archivo aunque Dropbox o el antivirus lo bloqueen un momento."""
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(texto)
    for _ in range(20):
        try:
            os.replace(tmp, path)
            return
        except PermissionError:
            time.sleep(0.25)
    with open(path, "w", encoding="utf-8") as f:
        f.write(texto)
    try:
        os.remove(tmp)
    except OSError:
        pass


def anexar_csv(path, cabecera, filas):
    """Agrega filas a un CSV; si el archivo esta bloqueado, reintenta y nunca detiene el bot."""
    for _ in range(20):
        try:
            new = not os.path.exists(path)
            with open(path, "a", newline="", encoding="utf-8") as f:
                w = csv.writer(f)
                if new:
                    w.writerow(cabecera)
                w.writerows(filas)
            return True
        except PermissionError:
            time.sleep(0.25)
    return False


def mantener_despierta():
    """Evita que Windows se suspenda mientras el bot corre (la pantalla si puede apagarse)."""
    if os.name == "nt":
        try:
            import ctypes
            ctypes.windll.kernel32.SetThreadExecutionState(0x80000000 | 0x00000001)
            log("Windows no se suspendera mientras el bot este abierto.")
        except Exception:
            pass


def asegurar_arranque_windows():
    """v2.2.32 (pedido de Francisco, 30 dic 2026): el bot arranca solo con Windows.

    Deja creado (o corregido) el acceso directo "Bot Kalshi.lnk" en la carpeta
    Inicio del usuario, apuntando a INICIAR-Windows.bat de ESTA carpeta y con
    esta carpeta como directorio de trabajo: al iniciar sesion en Windows se
    lanza exactamente lo mismo que Francisco abre hoy a mano (mismo lanzador,
    mismo proceso, misma carpeta). Si el acceso ya existe y apunta bien, no
    toca nada. Se revisa en cada arranque y se repara solo si la carpeta se
    mueve: al pasar el bot a otra PC basta abrirlo una vez a mano y el
    arranque automatico queda instalado en esa PC. Solo Windows; cualquier
    fallo se anota en el registro y NUNCA detiene al bot. Sin duplicados: la
    entrada es una sola, el Inicio de Windows corre una vez por inicio de
    sesion, y una segunda copia del bot no podria abrir el panel (el puerto
    ya esta ocupado) y muere sin operar.
    """
    if os.name != "nt":
        return
    try:
        import subprocess
        destino = os.path.join(BASE, "INICIAR-Windows.bat")
        if not os.path.exists(destino):
            log("ARRANQUE AUTOMATICO: no esta INICIAR-Windows.bat en esta carpeta; no se instala.")
            return
        inicio = os.path.join(os.environ.get("APPDATA", ""), "Microsoft", "Windows",
                              "Start Menu", "Programs", "Startup")
        if not os.path.isdir(inicio):
            log("ARRANQUE AUTOMATICO: no encontre la carpeta Inicio de Windows; no se instala.")
            return
        acceso = os.path.join(inicio, "Bot Kalshi.lnk")

        def psq(s):
            return "'" + s.replace("'", "''") + "'"

        script = (
            "$ErrorActionPreference='Stop';"
            "$w=New-Object -ComObject WScript.Shell;"
            f"$p={psq(acceso)};$t={psq(destino)};$d={psq(BASE)};"
            "if(Test-Path $p){$a=$w.CreateShortcut($p);"
            "if($a.TargetPath -eq $t -and $a.WorkingDirectory -eq $d){'OK';exit}}"
            "$s=$w.CreateShortcut($p);$s.TargetPath=$t;$s.WorkingDirectory=$d;"
            "$s.Description='Bot Kalshi - arranque automatico al iniciar sesion';$s.Save();'CREADO'"
        )
        r = subprocess.run(
            ["powershell", "-NoProfile", "-NonInteractive", "-Command", script],
            capture_output=True, text=True, timeout=30,
            creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
        salida = (r.stdout or "").strip()
        if "CREADO" in salida:
            log("ARRANQUE AUTOMATICO: acceso 'Bot Kalshi' instalado en la carpeta Inicio "
                "de Windows; desde el proximo inicio de sesion el bot arrancara solo.")
        elif "OK" not in salida:
            detalle = (r.stderr or salida or "sin detalle").strip()[:200]
            log(f"ARRANQUE AUTOMATICO: no se pudo instalar el acceso de Inicio ({detalle}).")
    except Exception as e:
        log(f"ARRANQUE AUTOMATICO: no se pudo revisar el arranque con Windows ({e}).")


def log(msg):
    stamp = dt.datetime.now().strftime("%H:%M:%S")
    try:
        print(f"[{stamp}] {msg}", flush=True)
    except UnicodeEncodeError:
        print(f"[{stamp}] " + msg.encode("ascii", "replace").decode(), flush=True)


def load_cfg():
    with open(CFG_PATH, encoding="utf-8") as f:
        return json.load(f)


def get_json(url, timeout=5):
    req = urllib.request.Request(url, headers=HEADERS)
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read().decode("utf-8"))


def parse_time(s):
    if not s:
        return None
    return dt.datetime.fromisoformat(s.replace("Z", "+00:00"))


def now_utc():
    return dt.datetime.now(dt.timezone.utc)


def today_et():
    return now_utc().astimezone(ET).strftime("%Y-%m-%d")


def cents(m, key):
    """Precio en centavos. Acepta el formato viejo (entero) y el nuevo (*_dollars)."""
    v = m.get(key)
    if isinstance(v, (int, float)) and v > 0:
        return float(v)
    d = m.get(key + "_dollars")
    try:
        d = float(d)
        if d > 0:
            return d * 100.0
    except (TypeError, ValueError):
        pass
    return None


def quotes(m):
    yb, ya = cents(m, "yes_bid"), cents(m, "yes_ask")
    nb, na = cents(m, "no_bid"), cents(m, "no_ask")
    if nb is None and ya is not None:
        nb = 100.0 - ya
    if na is None and yb is not None:
        na = 100.0 - yb
    return {"yes_bid": yb, "yes_ask": ya, "no_bid": nb, "no_ask": na}


def fee(contracts, price_c):
    """Comision de Kalshi (taker): redondeo hacia arriba de 0.07 * C * P * (1-P), en dolares."""
    p = price_c / 100.0
    return math.ceil(0.07 * contracts * p * (1 - p) * 100 - 1e-9) / 100.0


def libro(tk):
    """Libro de ordenes de Kalshi: ofertas de compra (bids) de SI y de NO, en centavos, de menor a mayor."""
    d = get_json(f"{KALSHI}/markets/{tk}/orderbook", timeout=4)
    o = d.get("orderbook_fp") or d.get("orderbook") or {}

    def lv(side):
        arr = o.get(side + "_dollars")
        if arr is not None:
            return [(float(p) * 100.0, float(n)) for p, n in arr]
        return [(float(p), float(n)) for p, n in (o.get(side) or [])]
    return {"yes": lv("yes"), "no": lv("no")}


def _caminar(niveles, qty):
    falta, costo, n = qty, 0.0, 0
    for p, c in niveles:
        t = min(falta, int(c))
        if t <= 0:
            continue
        costo += t * p
        falta -= t
        n += t
        if falta <= 0:
            break
    return {"qty": n, "px": round(costo / n, 3) if n else None, "pedido": qty}


def llenar_compra(book, lado, monto):
    """Compra `lado` por `monto` dolares recorriendo el libro (el precio de venta de SI = 100 - compra de NO)."""
    otro = "no" if lado == "yes" else "yes"
    niveles = [(100.0 - p, n) for p, n in sorted(book[otro], key=lambda x: -x[0])]
    if not niveles or niveles[0][0] <= 0:
        return None
    qty = int(float(monto) // (niveles[0][0] / 100.0))
    return _caminar(niveles, qty) if qty >= 1 else None


def llenar_venta(book, lado, qty):
    niveles = sorted(book[lado], key=lambda x: -x[0])
    return _caminar(niveles, qty) if niveles else None


def asegurar_estrategias():
    """Agrega a config.json las estrategias nuevas que todavia no esten."""
    try:
        cfg = load_cfg()
        ests = cfg.setdefault("estrategias", [])
        ids = {e["id"] for e in ests}
        ret = cfg.setdefault("estrategias_retiradas", [])
        cambio = False
        for r in RETIRAR:
            if r not in ret:
                ret.append(r)
                cambio = True
        if any(e["id"] in RETIRAR for e in ests):
            ests[:] = [e for e in ests if e["id"] not in RETIRAR]
            log("Estrategias retiradas: " + ", ".join(RETIRAR))
            cambio = True
        hechos = cfg.setdefault("cambios_aplicados", [])
        if "mercados_15dic" not in hechos:
            if not cfg.get("mercados"):
                ms = [dict(m) for m in MERCADOS_DEF]
                ms[0]["serie"] = cfg.get("serie", "KXBTC15M")
                cfg["mercados"] = ms
            hechos.append("mercados_15dic")
            log("Mercados: Bitcoin encendido; Oro, Plata, S&P 500, ETH, SOL y XRP listos para encender desde el panel")
            cambio = True
        if "e3_sin_meta" not in hechos:
            for e in ests:
                if e["id"] == "modelo":
                    e["meta_pct"] = None
            hechos.append("e3_sin_meta")
            log("E3 ahora sin meta: espera el resultado")
            cambio = True
        if "e9_centavos" not in hechos:
            for e in ests:
                if e["id"] == "modelo_trailing":
                    e["trailing"] = {"inicio_c": 20, "paso_c": 5}
            hechos.append("e9_centavos")
            log("E9: stop desde +20c sobre la entrada, sube cada 5c")
            cambio = True
        if "solo_e3_15dic" not in hechos:
            for e in ests:
                e["activa"] = e["id"] == "modelo"
            hechos.append("solo_e3_15dic")
            log("Banco de pruebas: solo E3 activa; las demas quedan apagadas (su historial se queda)")
            cambio = True
        if "real_e3_15dic" not in hechos:
            rc = cfg.setdefault("real", {})
            rc["estrategias"] = ["modelo"]
            hechos.append("real_e3_15dic")
            log("Dinero real: E3 queda como estrategia por defecto")
            cambio = True
        if "real_e10_15dic" not in hechos:
            rc = cfg.setdefault("real", {})
            rc["estrategias"] = ["modelo_trailing_stop30"]
            for e in ests:
                if e["id"] == "modelo_trailing_stop30":
                    e["activa"] = True
            hechos.append("real_e10_15dic")
            log("Dinero real: E10 queda como estrategia por defecto")
            cambio = True
        if "real_e11_15dic" not in hechos:
            rc = cfg.setdefault("real", {})
            rc["estrategias"] = ["adelanto"]
            for e in ests:
                if e["id"] == "adelanto":
                    e["activa"] = True
            hechos.append("real_e11_15dic")
            log("Dinero real: E11 (Adelanto) queda como estrategia por defecto; sale cuando BTC se voltea")
            cambio = True
        if "banco_ideas_16dic" not in hechos:
            for mk in cfg.get("mercados") or []:
                if mk.get("id") == "oro":
                    mk["activo"] = True      # solo papel: el dinero real de cada mercado no se toca
            hechos.append("banco_ideas_16dic")
            log("Banco de ideas: I6-I9, F1 y C5 corren en papel con el libro en vivo en Bitcoin y Oro")
            cambio = True
        if "escalon_85" not in hechos:
            for e in ests:
                if e["id"] in ("escalon_90_95", "escalon_90_95_stop50"):
                    e["escalones"] = [85, 95]
            hechos.append("escalon_85")
            log("E7 y E8: primer escalon ahora en 85c")
            cambio = True
        if "restaurar_m_19dic" not in hechos:
            # 19 dic 2026 (v2.2.23), por orden expresa de Francisco («Si, restaura
            # M-001, M-002, M-005 y M-007 hoy»): las cuatro desaparecieron de la
            # config viva entre las verificaciones de la 2.2.18 y la 2.2.19
            # (borrado desde el panel: su id quedo en estrategias_retiradas, que
            # es lo que impide que NUEVAS las vuelva a sembrar). Se sacan SOLO
            # esos cuatro ids de la lista de retiradas y el bucle de NUEVAS de
            # abajo las resiembra con sus definiciones canonicas, activas en
            # papel como estaban. favorito_espera NO se restaura (no estaba en
            # su lista) y el resto de retiradas sigue retirada. Es de una sola
            # vez: si Francisco vuelve a borrar alguna desde el panel, se respeta.
            for rid in ("m_fav_candado", "m_mod_banda_ventaja",
                        "m_fav_candado_limite", "m_fav_zona"):
                if rid in ret:
                    ret.remove(rid)
            hechos.append("restaurar_m_19dic")
            log("Restauradas por orden de Francisco (19-dic): M-001, M-002, M-005 y M-007 vuelven a papel con sus definiciones canonicas")
            cambio = True
        ids = {e["id"] for e in ests}
        nuevas = []
        for n in NUEVAS:
            if n["id"] in ids or n["id"] in ret:
                continue
            base = next((dict(e) for e in ests if e["id"] == n.get("copiar_de")), {})
            for k in ("nombre", "descripcion", "escalones", "horas_excluidas", "candado", "salida_tiempo"):
                base.pop(k, None)
            nueva = {k: v for k, v in n.items() if k != "copiar_de"}
            if base:  # usa tus ajustes de entrada de la estrategia original (monto, precios, ventaja, horario)
                for k in ("tipo", "precio_min", "precio_max", "ventaja_min", "seg_min", "seg_max", "monto", "max_por_dia"):
                    if k in base:
                        nueva[k] = base[k]
            nuevas.append(nueva)
        cambio = cambio or bool(nuevas)
        if nuevas:
            ests.extend(nuevas)
            log("Estrategia nueva agregada: " + ", ".join(n["nombre"] for n in nuevas))
        orden = list(NOMBRES)
        for e in ests:
            if e["id"] in NOMBRES and not e.get("nombre_propio"):   # si lo renombraste en el panel, se respeta
                nom, desc = NOMBRES[e["id"]]
                if e.get("nombre") != nom or e.get("descripcion") != desc:
                    e["nombre"], e["descripcion"] = nom, desc
                    cambio = True
        ordenadas = sorted(ests, key=lambda e: orden.index(e["id"]) if e["id"] in orden else len(orden))
        if [e["id"] for e in ordenadas] != [e["id"] for e in ests]:
            ests[:] = ordenadas
            cambio = True
        if cambio:
            guardar_seguro(CFG_PATH, json.dumps(cfg, indent=2, ensure_ascii=False))
    except Exception as e:
        log(f"No pude agregar estrategias nuevas: {e}")


def niveles_stop(s, entrada):
    """Precios donde se pone (o sube) el stop: escalones fijos y, si hay, el stop que sube.
    v2.2.4: la conversion vive en real.niveles_salida (una sola para papel y real,
    con la precedencia unica % > centavos); esta funcion conserva el nombre de
    siempre y devuelve la misma lista que devolvia."""
    return niveles_salida(s, entrada)["niveles"]


def salidas_posicion(s, entrada):
    """v2.2.4: los niveles de salida de una posicion, ya en centavos, calculados UNA
    vez desde su precio de entrada real con real.niveles_salida — la misma
    conversion que usa el dinero real. La posicion guarda estos numeros: son los
    que dibuja la grafica del panel y los que usa el motor, ni uno mas ni uno menos.
    stop_c se guarda solo cuando la forma que mando fue la de centavos, para que el
    motivo del cierre siga diciendo «stop -Xc» o «stop -X%» segun corresponda."""
    niv = niveles_salida(s, entrada)
    return {
        "meta": niv["meta"], "stop": niv["stop"],
        "stop_c": s.get("stop_c") if niv["stop_fuente"] == "c" else None,
        "vender": niv["vender"], "stop_max_c": niv["stop_max_c"],
        "candado": niv["candado"], "candado_piso": niv["candado_piso"],
        "niveles": niv["niveles"], "dist": niv["dist"],
    }


def zona_posicion(s):
    """v2.2.5: parametros del trailing de zona de la estrategia, tal cual: son
    absolutos (precio en centavos, segundos para el cierre y distancia en
    centavos bajo el pico) y NO dependen del precio de entrada, por eso no
    pasan por real.niveles_salida. {} si la estrategia no usa trailing de zona.
    La posicion guarda estos numeros al abrir, igual que los demas niveles."""
    if not s.get("zona_precio_c"):
        return {}
    return {"zona_precio": float(s["zona_precio_c"]),
            "zona_segundos": float(s.get("zona_segundos") or 180),
            "zona_distancia": float(s.get("zona_distancia_c") or 0)}


def en_horario_excluido(s):
    excl = s.get("horas_excluidas")
    if not excl:
        return False
    h = now_utc().astimezone(ET).hour
    return any(a <= h < b for a, b in excl)


def norm_cdf(x):
    return 0.5 * (1 + math.erf(x / math.sqrt(2)))


# ------------------------------------------------------------------- el bot
# ----------------------------------------------------------------- atlas vivo
# v2.2.22 (Francisco, 19 dic 2026: «El atlas debe seguir alimentandose con
# todos los datos que sigan entrando»): los atlas del medidor (favorito y
# modelo) dejan de ser la foto fija del estudio semiautomatico (12-17 dic) y
# se alimentan EN VIVO de los mismos ticks que el bot ya graba cada segundo.
#
# Como funciona:
# - ATLAS_BASE: los agregados EXACTOS del estudio (12-17 dic), por celda
#   [ticks, ticks ganadores, posiciones], calculados desde trayectorias.json
#   y verificados celda a celda contra atlas.json (305 trayectorias del
#   favorito y 824 del modelo: M-002+M-003). Es la semilla y el respaldo.
# - Un seguidor (_atlas_observar) mira cada fila de ticks del ciclo (la misma
#   que se escribe a datos/ticks_*.csv) y simula, SOLO para el atlas, las
#   entradas de cada familia con las reglas del motor del estudio: favorito
#   M-001 (ask 75-85c, faltan 9-11 min, candado 92c, tope 99c, pausa de 15 s
#   y reentrada desde 60 s tras una salida) y modelo M-003 (ventaja >= 0.05)
#   y M-002 (ventaja >= 0.10), ambas en banda 50-64c con tope 99c. De cada
#   entrada acumula el histograma de celdas (banda del bid de 5c x banda de
#   segundos restantes) de su trayectoria completa hasta el vencimiento —
#   la trayectoria NO se corta en la salida simulada: es el camino de
#   aguantar, igual que en el estudio.
# - Al cerrarse la ventana, el resultado se deriva del ultimo tick (BTC
#   contra el strike, el mismo criterio del estudio) y la trayectoria se
#   anexa a datos/atlas_tray.jsonl y se suma al atlas en memoria. El panel
#   recibe el atlas vigente en /api/estado («atlas») y el medidor lo lee de
#   ahi; si el bot no trae atlas, el panel usa sus constantes del estudio.
# - Cadencia: continua, ventana a ventana, sin intervencion. Si el bot se
#   reinicia a mitad de una ventana, esa ventana no aporta trayectorias (se
#   documenta; no se inventan datos). Si algo del atlas falla, el ciclo lo
#   atrapa y sigue con el atlas anterior: el atlas nunca tumba al bot.
ATLAS_BASE_HASTA = "2026-12-17"
ATLAS_BASE = {"fav":{"celdas":{"0,2":[318,3,7],"0,3":[778,26,13],"0,4":[1532,105,51],"1,1":[32,0,1],"1,2":[132,26,9],"1,3":[223,30,10],"1,4":[550,83,33],"2,1":[56,0,1],"2,2":[278,26,13],"2,3":[341,76,17],"2,4":[268,52,29],"3,1":[83,7,3],"3,2":[514,156,21],"3,3":[417,103,23],"3,4":[185,6,25],"4,1":[23,4,4],"4,2":[473,229,21],"4,3":[242,174,21],"4,4":[319,135,31],"5,1":[76,51,7],"5,2":[612,305,22],"5,3":[224,112,22],"5,4":[148,19,23],"6,1":[222,146,13],"6,2":[710,428,29],"6,3":[358,247,28],"6,4":[239,179,25],"7,1":[239,136,16],"7,2":[762,423,36],"7,3":[393,186,33],"7,4":[282,121,24],"8,1":[204,147,17],"8,2":[934,571,44],"8,3":[515,227,36],"8,4":[119,51,21],"9,0":[4,0,1],"9,1":[629,423,30],"9,2":[862,520,45],"9,3":[390,229,39],"9,4":[179,136,20],"10,1":[1013,589,38],"10,2":[1380,839,60],"10,3":[425,151,38],"10,4":[183,135,20],"11,0":[74,18,5],"11,1":[1239,798,48],"11,2":[1324,778,66],"11,3":[485,294,34],"11,4":[226,82,23],"12,0":[59,42,6],"12,1":[2440,1939,73],"12,2":[1566,1116,70],"12,3":[480,307,39],"12,4":[186,122,26],"13,0":[485,304,34],"13,1":[3794,2721,107],"13,2":[2234,1440,74],"13,3":[586,377,50],"13,4":[161,137,28],"14,0":[1627,1319,88],"14,1":[5235,4308,154],"14,2":[2666,1937,89],"14,3":[669,519,56],"14,4":[251,139,30],"15,0":[3096,2732,133],"15,1":[8201,6914,200],"15,2":[3420,2844,108],"15,3":[979,671,60],"15,4":[426,356,44],"16,0":[2055,1699,95],"16,1":[8456,7200,189],"16,2":[4256,3762,121],"16,3":[1530,1069,81],"16,4":[343,168,35],"17,0":[789,703,42],"17,1":[8491,7443,171],"17,2":[6436,5706,156],"17,3":[1638,1231,80],"17,4":[474,400,48],"18,0":[169,145,10],"18,1":[6203,5654,128],"18,2":[8805,7898,163],"18,3":[2484,2221,99],"18,4":[772,592,56],"19,0":[20,20,1],"19,1":[3616,3601,49],"19,2":[17540,17107,157],"19,3":[15918,15641,198],"19,4":[22139,21791,247]},"n":305},"mod":{"celdas":{"0,0":[132,0,2],"0,1":[938,11,16],"0,2":[6476,61,83],"0,3":[9757,73,154],"0,4":[12347,618,271],"1,0":[35,0,3],"1,1":[1380,151,42],"1,2":[4140,355,102],"1,3":[3115,163,133],"1,4":[2118,283,119],"2,0":[368,129,13],"2,1":[3297,400,76],"2,2":[5157,617,143],"2,3":[2532,486,127],"2,4":[1277,346,98],"3,0":[726,234,19],"3,1":[3386,625,86],"3,2":[5252,836,164],"3,3":[2236,763,128],"3,4":[934,221,83],"4,0":[1455,347,44],"4,1":[4311,844,124],"4,2":[5587,1142,183],"4,3":[2039,686,111],"4,4":[768,296,83],"5,0":[1613,415,56],"5,1":[4927,1229,151],"5,2":[4740,1430,171],"5,3":[1757,636,123],"5,4":[682,255,73],"6,0":[3301,907,94],"6,1":[5661,1936,161],"6,2":[5241,2534,190],"6,3":[2222,820,133],"6,4":[1163,570,87],"7,0":[4422,1573,140],"7,1":[6765,2625,194],"7,2":[5482,2192,188],"7,3":[1568,713,120],"7,4":[682,307,72],"8,0":[7412,3006,194],"8,1":[6899,3286,225],"8,2":[5023,2545,203],"8,3":[1933,927,129],"8,4":[740,407,76],"9,0":[12508,6524,318],"9,1":[8108,4047,270],"9,2":[5778,3263,231],"9,3":[2145,1099,149],"9,4":[595,375,67],"10,0":[18083,10802,459],"10,1":[9573,5872,292],"10,2":[6437,3784,235],"10,3":[1942,1028,144],"10,4":[744,405,68],"11,0":[21334,13476,468],"11,1":[9260,6163,283],"11,2":[6657,4020,232],"11,3":[2129,1484,123],"11,4":[785,362,75],"12,0":[20475,14285,446],"12,1":[10854,7082,302],"12,2":[6205,3963,214],"12,3":[2513,1573,136],"12,4":[737,531,75],"13,0":[17534,13523,367],"13,1":[13479,9481,331],"13,2":[6523,4467,226],"13,3":[2541,1718,140],"13,4":[878,583,76],"14,0":[11765,9141,259],"14,1":[11519,9081,312],"14,2":[8210,6205,241],"14,3":[2384,1784,133],"14,4":[1206,811,84],"15,0":[7549,6394,186],"15,1":[12149,10193,271],"15,2":[7989,5771,233],"15,3":[2565,1909,130],"15,4":[820,654,93],"16,0":[4533,4061,121],"16,1":[9898,8739,242],"16,2":[8938,7306,242],"16,3":[3048,2475,137],"16,4":[1140,955,95],"17,0":[3082,2965,71],"17,1":[9301,8358,203],"17,2":[13191,11423,282],"17,3":[3228,2890,124],"17,4":[1501,1314,108],"18,0":[2226,2226,29],"18,1":[8959,8461,163],"18,2":[13233,12414,262],"18,3":[4223,3883,161],"18,4":[2700,2487,134],"19,0":[590,590,9],"19,1":[6156,6152,70],"19,2":[27663,27372,250],"19,3":[27250,27121,327],"19,4":[42276,41464,531]},"n":824}}
ATLAS_TRAY_PATH = os.path.join(DATA, "atlas_tray.jsonl")
ATLAS_ESTADO_PATH = os.path.join(DATA, "atlas_estado.json")
_ATLAS_MESES = {"JAN": 1, "FEB": 2, "MAR": 3, "APR": 4, "MAY": 5, "JUN": 6,
                "JUL": 7, "AUG": 8, "SEP": 9, "OCT": 10, "NOV": 11, "DEC": 12}
_ATLAS_CFGS = (
    ("fav", {"tipo": "favorito", "precio_min": 75, "precio_max": 85,
             "seg_min": 540, "seg_max": 660, "candado": 92}),
    ("mod", {"tipo": "modelo", "precio_min": 50, "precio_max": 64,
             "seg_min": 0, "seg_max": 900, "ventaja_min": 0.05}),
    ("mod", {"tipo": "modelo", "precio_min": 50, "precio_max": 64,
             "seg_min": 0, "seg_max": 900, "ventaja_min": 0.10}),
)


def _atlas_dia_ticker(tk):
    """KXBTC15M-26DEC191530-30 -> '2026-12-19' (formato: ano, mes, dia, hora)."""
    try:
        p = tk.split("-")[1]
        return f"20{p[0:2]}-{_ATLAS_MESES[p[2:5].upper()]:02d}-{int(p[5:7]):02d}"
    except Exception:
        return today_et()


def _atlas_bt(seg):
    return 0 if seg > 600 else 1 if seg > 400 else 2 if seg > 200 else 3 if seg > 100 else 4


def _atlas_bb(bid):
    return min(int(bid // 5), 19)


# ------------------------------------------------------- contador de riesgo
# v2.2.28 (Francisco, 27 dic 2026: «un counter de riesgo basado en la
# entrada, tiempo que le queda e historia promedio de comportamiento,
# agregarlo al que ya tenemos de aguanta o vende», «que se mueva», «que se
# siga alimentando» — esto ultimo, lo mas importante): junto al medidor del
# atlas, la tarjeta de posicion lleva un CONTADOR DE RIESGO: el % historico
# de PERDER aguantando hasta el vencimiento en situaciones comparables a
# la de la posicion abierta (misma banda de precio de entrada, misma banda
# de tiempo restante y misma banda de caida desde la entrada).
#
# Como se alimenta (continuo, nunca una foto fija):
# - El MISMO seguidor del atlas (_atlas_observar) anota en cada trayectoria
#   simulada su precio de entrada y el conjunto de ESTADOS DE RIESGO que
#   visita: clave "eb,bt,db" con eb = banda de 5c de la entrada (como
#   _atlas_bb), bt = banda de tiempo restante (la misma _atlas_bt del
#   atlas) y db = banda de la caida desde la entrada en escalones de 5c
#   (db = floor((entrada - bid)/5): 0 = en la entrada o hasta 4c abajo;
#   negativo = el bid va POR ENCIMA de la entrada; 3 = caida de 15-19c).
# - Al cerrarse la ventana, _atlas_finalizar anexa la trayectoria a
#   datos/riesgo_tray.jsonl y la suma al acumulado en memoria
#   (riesgo_vivo: celda -> [posiciones que pasaron por el estado,
#   posiciones que terminaron PERDIENDO]; cada trayectoria cuenta UNA vez
#   por estado visitado). El acumulado se recarga al arrancar desde ese
#   mismo archivo, igual que el atlas.
# - snapshot() sirve el acumulado CORRIENTE en cada refresco («riesgo»):
#   el panel calcula el % siempre sobre la base completa y actualizada, y
#   la tarjeta muestra el n de casos detras del numero y la fecha «datos
#   hasta», que crecen solos ventana a ventana.
# - LIMITE DOCUMENTADO: las trayectorias del estudio (12-17 dic) que
#   siembran el atlas NO guardaron el precio de entrada por trayectoria ni
#   los estados de caida, asi que el contador NO puede heredarlas: su base
#   arranca vacia con esta version y crece desde su primer dia (la tarjeta
#   lo dice con su n y su fecha; bajo el minimo, el panel muestra el
#   estado gris «sin datos fuertes», nunca un numero inventado).
# - Si algo del contador falla, el bot sigue con el ultimo payload bueno
#   (_riesgo_payload) y el atlas no se entera: el contador nunca tumba al
#   bot ni toca estrategias, salidas ni el dinero real (sigue apagado).
#
# v2.2.30 (Francisco, 28 dic 2026: «quiero que le pongas el medidor de
# atlas a todas las estrategias»): el medidor (atlas + contador) cubre
# TODAS las estrategias, en la tarjeta y en la alimentacion:
# - Tarjeta: el medidor del atlas se elige por la FAMILIA (tipo) de la
#   estrategia (panel.html): favorito -> atlas favorito, modelo -> atlas
#   modelo. Antes solo lo llevaban M-001, M-005 y M-001 Manual; M-007,
#   M-010, M-013 y M-009 no mostraban medidor.
# - Alimentacion: ademas de las trayectorias simuladas del seguidor del
#   atlas, el contador suma la trayectoria REAL de cada posicion de papel
#   que se cierra, de CUALQUIER estrategia y mercado: los estados de
#   riesgo que la posicion vivio (desde su propia ruta de bids) con el
#   resultado de AGUANTAR hasta el vencimiento — el propio si cerro por
#   resultado; si cerro temprano (candado, trailing, meta, stop, manual),
#   _resolver_riesgo lo suma al liquidarse la ventana en Kalshi, con el
#   resultado verdadero. Cada trayectoria lleva fam = id de la estrategia
#   y el payload expone el conteo por fuente («fams»).
# - El % sigue siendo GLOBAL (todas las trayectorias juntas): la situacion
#   comparable la definen entrada/tiempo/caida, no la regla de salida de
#   cada estrategia — aguantar hasta el vencimiento es lo mismo para
#   todas — y por estrategia las celdas casi nunca juntarian los 30 casos
#   minimos (M-010 lleva ~26 operaciones en total): el medidor mostraria
#   «sin datos fuertes» casi siempre. Juntas, la base crece mas rapido y
#   el n visible es el de la base completa, como pidio Francisco.
RIESGO_TRAY_PATH = os.path.join(DATA, "riesgo_tray.jsonl")
RIESGO_ESTADO_PATH = os.path.join(DATA, "riesgo_estado.json")


def _riesgo_eb(entrada):
    """Banda del precio de entrada: bandas de 5c como las del atlas."""
    return min(int(entrada // 5), 19)


def _riesgo_db(entrada, bid):
    """Banda de la caida desde la entrada, en escalones de 5c. Se acota a
    [-10, 17]: el rango posible con entradas de 50-99c y bids de 0-99c."""
    return max(-10, min(17, int((entrada - bid) // 5)))


class PaperBot:
    def __init__(self):
        asegurar_estrategias()
        migrar_modelo_real()
        self.cfg = load_cfg()
        self.btc = None
        self.btc_hist = deque()          # (epoch, precio) ultimos 15 min
        self.spot = {}                   # mercado -> precio de referencia
        self.indice = {"fuente": "indice multibolsa (aprox. del RTI de CF Benchmarks que usa Kalshi)",
                       "componentes": 0, "bolsas": [], "ultima_buena": None, "respaldo": False}
        self.spot_hist = {"btc": self.btc_hist}
        self.basis = {}                  # mercado -> objetivo / precio de referencia al abrir la ventana (ajusta PAXG al oro)
        self.markets = {}                # ticker -> info para el panel
        self.graf = {}                   # mercado -> [[ms, precio, kalshi_mitad_si, prob, ticker]] ultimos 20 min (graficas)
        self.strike_seen = {}            # ticker -> BTC al abrir (si Kalshi no da strike)
        self.positions = {}              # id -> posicion abierta
        self.ordenes = {}                # "estrategia|ticker" -> orden limite de papel esperando fill (solo M-005; jamas dinero real)
        self.closed = []                 # operaciones cerradas
        self.traded = set()              # (estrategia, ticker) ya operados
        self.zona_bloqueados = set()     # v2.2.5: (estrategia, ticker) que salieron por el trailing de zona: sin reentrada en esa ventana
        self.errors = deque(maxlen=20)
        self.last_ok = None
        self.started = now_utc().isoformat()
        self.next_id = 1
        self._last_settle_check = {}
        self._pending_real = []
        self._last_real_manage = 0
        self._quotes = {}
        self.lag_hist = {}               # ticker -> deque((t, btc, prob_modelo, mitad_kalshi)) ultimos 2 min (E11)
        self.hist_q = {}                 # ticker -> deque((t, yes_bid, no_bid)) ultimos 5 min
        self.realista_pend = {}          # prueba realista: operaciones de E11 abiertas que se estan midiendo
        self.realista_cerradas = []
        try:
            if os.path.exists(REAL_PRUEBA_JSON):
                with open(REAL_PRUEBA_JSON, encoding="utf-8") as f:
                    _todas = json.load(f)
                self.realista_cerradas = archivar_viejas(_todas, "abierta")
                if len(self.realista_cerradas) != len(_todas):
                    guardar_seguro(REAL_PRUEBA_JSON, json.dumps(self.realista_cerradas))
        except Exception as e:
            log(f"No pude leer prueba_realista.json ({e})")
        self._load_state()
        # v2.2.22: atlas vivo — base del estudio + trayectorias acumuladas
        self._atlas_lock = threading.Lock()
        self._atlas_track = {}
        self.atlas_vivo = {}
        self.atlas_meta = {"generado": None, "hasta": ATLAS_BASE_HASTA}
        try:
            self._atlas_cargar()
        except Exception as e:
            log(f"Atlas vivo: no pude cargar el acumulado ({e}); sigo con la base del estudio")
            self.atlas_vivo = {fam: {"celdas": {k: list(v) for k, v in b["celdas"].items()},
                                     "n": b["n"]}
                               for fam, b in ATLAS_BASE.items()}
        # v2.2.28: contador de riesgo — acumulado propio que se alimenta del
        # mismo seguidor del atlas; arranca vacio y crece ventana a ventana
        self.riesgo_vivo = {"celdas": {}, "n": 0}
        self.riesgo_meta = {"generado": None, "hasta": None}
        self._riesgo_cache = None
        try:
            self._riesgo_cargar()
        except Exception as e:
            log(f"Contador de riesgo: no pude cargar el acumulado ({e}); arranco vacio")
            self.riesgo_vivo = {"celdas": {}, "n": 0}
        self._save_state()
        self.real = RealTrader(BASE, DATA, log, today_et, now_utc, parse_time)
        self.real.update_cfg(self.cfg)
        self.upd = Updater(BASE, log)
        self.upd.update_cfg(self.cfg)
        self._reset_unico("reset_500_16dic")

    def _reset_unico(self, marca):
        """Reinicia las cuentas en papel a $500 una sola vez por marca (pedido desde el chat). El dinero real no se toca."""
        try:
            cfg = load_cfg()
            hechos = cfg.setdefault("cambios_aplicados", [])
            if marca in hechos:
                return
            cfg["bankroll"] = 500
            hechos.append(marca)
            guardar_seguro(CFG_PATH, json.dumps(cfg, indent=2, ensure_ascii=False))
            self.cfg = cfg
            r = self.reset("todo")
            log(f"Cuentas en papel reiniciadas a $500 ({r.get('archivadas', 0)} operaciones archivadas en datos/archivo_resets.json)")
        except Exception as e:
            log(f"No pude reiniciar las cuentas en papel: {e}")

    # ---------- persistencia
    def _load_state(self):
        if not os.path.exists(STATE_PATH):
            return
        try:
            with open(STATE_PATH, encoding="utf-8") as f:
                st = json.load(f)
            self.positions = st.get("positions", {})
            self.ordenes = st.get("ordenes", {}) or {}
            self.closed = archivar_viejas(st.get("closed", []), "abierta")
            self.traded = set(tuple(x) for x in st.get("traded", []))
            self.zona_bloqueados = set(tuple(x) for x in st.get("zona_bloqueados", []))
            self.next_id = st.get("next_id", 1)
            log(f"Estado recuperado: {len(self.positions)} abiertas, {len(self.closed)} cerradas")
        except Exception as e:
            log(f"No pude leer estado.json ({e}); empiezo de cero")

    def _save_state(self):
        st = {"positions": self.positions, "ordenes": self.ordenes, "closed": self.closed,
              "traded": [list(x) for x in self.traded],
              "zona_bloqueados": [list(x) for x in self.zona_bloqueados], "next_id": self.next_id}
        guardar_seguro(STATE_PATH, json.dumps(st))

    # ---------- datos de mercado
    def _fetch_indice_btc(self):
        """v2.2.1: precio de referencia de BTC = MEDIANA de varias bolsas publicas a la vez
        (aproximacion del RTI de CF Benchmarks con el que Kalshi liquida KXBTC15M).
        Lectura valida: >= 3 precios y >= 2 que NO sean de Coinbase. Si no se logra, se
        conserva la ultima lectura buena, se marca respaldo=True en el estado y se lanza
        error para que quede en el registro (nunca se vuelve en silencio a Coinbase solo)."""
        def una(f):
            nombre, url, sacar = f
            try:
                return nombre, sacar(get_json(url, timeout=3))
            except Exception:
                return nombre, None
        with ThreadPoolExecutor(len(FUENTES_INDICE_BTC)) as ex:
            res = dict(ex.map(una, FUENTES_INDICE_BTC))
        buenos = {k: v for k, v in res.items() if v and v > 0}
        no_cb = [v for k, v in buenos.items() if k != "coinbase"]
        if len(buenos) >= 3 and len(no_cb) >= 2:
            vals = sorted(buenos.values())
            n = len(vals)
            px = vals[n // 2] if n % 2 else (vals[n // 2 - 1] + vals[n // 2]) / 2.0
            t = time.time()
            h = self.spot_hist.setdefault("btc", deque())
            h.append((t, px))
            while h and t - h[0][0] > 900:
                h.popleft()
            self.spot["btc"] = px
            self.btc = px
            self.indice = {"fuente": "indice multibolsa (aprox. del RTI de CF Benchmarks que usa Kalshi)",
                           "componentes": len(buenos), "bolsas": sorted(buenos),
                           "ultima_buena": t, "respaldo": False}
            return px
        self.indice = {**self.indice, "componentes": len(buenos), "bolsas": sorted(buenos),
                       "respaldo": True}
        raise RuntimeError(f"indice BTC sin lectura valida ({len(buenos)} bolsas, "
                           f"{len(no_cb)} sin Coinbase); se conserva la ultima buena")

    def fetch_spot(self, mk):
        if mk["id"] == "btc":
            return self._fetch_indice_btc()
        prod = mk.get("spot")
        if not prod:
            return None
        d = get_json(f"https://api.exchange.coinbase.com/products/{prod}/ticker")
        px = float(d["price"])
        t = time.time()
        mid = mk["id"]
        h = self.spot_hist.setdefault(mid, deque())
        h.append((t, px))
        while h and t - h[0][0] > 900:
            h.popleft()
        self.spot[mid] = px
        if mid == "btc":
            self.btc = px
        return px

    def sigma_per_sec(self, mid="btc"):
        h = list(self.spot_hist.get(mid, ()))
        acc, n = 0.0, 0
        for (t0, p0), (t1, p1) in zip(h, h[1:]):
            d = t1 - t0
            if d <= 0 or p0 <= 0:
                continue
            r = math.log(p1 / p0)
            acc += r * r / d
            n += 1
        if n < 30:
            return SIGMA_DEF.get(mid, 0.00005)  # valor por defecto mientras junta precios
        return max(math.sqrt(acc / n), 0.000005)

    def model_prob(self, strike, secs_left, mid="btc"):
        """Probabilidad de que el precio de referencia cierre >= strike (lado SI)."""
        px = self.spot.get(mid)
        if not px or not strike or secs_left <= 0:
            return None
        b = self.basis.get(mid)
        if b:
            px *= b
        elif (lambda m: m.get("proxy") or m.get("spot") == "PAXG-USD")(next((m for m in self.mercados_cfg() if m["id"] == mid), {})):
            return None  # precio aproximado (PAXG): espera a calibrarlo con la apertura de la ventana
        s = self.sigma_per_sec(mid) * math.sqrt(secs_left)
        return norm_cdf(math.log(px / strike) / s)

    def fetch_markets(self, serie=None):
        serie = serie or self.cfg.get("serie", "KXBTC15M")
        d = get_json(f"{KALSHI}/markets?series_ticker={serie}&status=open&limit=20")
        return d.get("markets", [])

    def mercados_cfg(self):
        return self.cfg.get("mercados") or [dict(MERCADOS_DEF[0], serie=self.cfg.get("serie", "KXBTC15M"))]

    def mercado_de(self, tk):
        for mk in self.mercados_cfg():
            if tk and tk.startswith(mk["serie"] + "-"):
                return mk
        return {"id": "btc", "nombre": "Bitcoin", "real": True}

    # ---------- ciclo principal (cada segundo)
    def tick(self):
        self.cfg = load_cfg()
        self.real.update_cfg(self.cfg)
        con_pos = {self.mercado_de(p["ticker"])["id"] for p in self.positions.values()}
        con_pos |= {self.mercado_de(p["ticker"])["id"] for p in self.real.positions.values()}
        lista = [mk for mk in self.mercados_cfg() if mk.get("activo") or mk["id"] in con_pos]

        def carga(mk):
            try:
                self.fetch_spot(mk)
            except Exception as e:
                self.errors.append(f"{dt.datetime.now():%H:%M:%S} {mk['nombre']} precio: {e}")
            return mk, self.fetch_markets(mk["serie"])

        res = []
        if lista:
            with ThreadPoolExecutor(min(8, len(lista))) as ex:
                futs = [ex.submit(carga, mk) for mk in lista]
                for f in futs:
                    try:
                        res.append(f.result())
                    except urllib.error.HTTPError:
                        raise
                    except Exception as e:
                        self.errors.append(f"{dt.datetime.now():%H:%M:%S} Kalshi: {e}")
        self.last_ok = now_utc().isoformat()
        now = now_utc()
        # Precios en vivo del libro de ordenes (15 dic 2026): la lista /markets de Kalshi llega con hasta ~30-60 s
        # de atraso; el libro es el precio real. Todas las estrategias (papel y real) usan el libro.
        libros = {}
        if self.cfg.get("precios_libro", True):
            tks = [m.get("ticker") for _, ms in res for m in ms
                   if m.get("ticker") and parse_time(m.get("close_time")) and parse_time(m.get("close_time")) > now]
            if tks:
                def _lb(t):
                    try:
                        return t, libro(t)
                    except Exception as e:
                        self.errors.append(f"{dt.datetime.now():%H:%M:%S} libro {t}: {e}")
                        return t, None
                with ThreadPoolExecutor(min(8, len(tks))) as ex:
                    libros = dict(ex.map(_lb, tks))
        seen = {}
        tick_rows = []
        for mk, m in ((mk, m) for mk, ms in res for m in ms):
            mid = mk["id"]
            px = self.spot.get(mid)
            tk = m.get("ticker")
            close = parse_time(m.get("close_time"))
            opent = parse_time(m.get("open_time"))
            if not tk or not close:
                continue
            secs_left = (close - now).total_seconds()
            if secs_left <= 0:
                continue
            q = quotes(m)
            bk = libros.get(tk)
            if self.cfg.get("precios_libro", True) and bk is None:
                continue                     # sin libro en vivo este segundo: no se opera con la lista atrasada
            if bk is not None:
                yb = max((p for p, n in bk["yes"] if n >= 1), default=None)
                nb = max((p for p, n in bk["no"] if n >= 1), default=None)
                q = {"yes_bid": yb, "no_bid": nb, "yes_ask": 100.0 - nb if nb is not None else None,
                     "no_ask": 100.0 - yb if yb is not None else None}
            strike = m.get("floor_strike") or m.get("cap_strike")
            if not strike:
                if tk not in self.strike_seen and opent and 0 <= (now - opent).total_seconds() <= 10 and px:
                    self.strike_seen[tk] = px
                strike = self.strike_seen.get(tk)
            try:
                strike = float(strike) if strike else None
            except (TypeError, ValueError):
                strike = None
            if strike and px and opent and 0 <= (now - opent).total_seconds() <= 30:
                self.basis[mid] = strike / px   # el objetivo es el precio real al abrir: calibra la referencia
            p = self.model_prob(strike, secs_left, mid)
            seen[tk] = {"ticker": tk, "titulo": m.get("title") or m.get("yes_sub_title") or tk,
                        "seg_restantes": int(secs_left), "cierre": close.isoformat(),
                        "strike": strike, "prob_modelo": p, "mercado": mid, "mercado_nombre": mk["nombre"],
                        "spot": px, **q}
            tick_rows.append([now.isoformat(), tk, int(secs_left), q["yes_bid"], q["yes_ask"],
                              q["no_bid"], q["no_ask"], px, strike,
                              round(p, 4) if p is not None else ""])
            self._quotes[tk] = q
            hq = self.hist_q.setdefault(tk, deque())     # historia corta de precios para E7 (Casaguire2)
            hq.append((time.time(), q["yes_bid"], q["no_bid"]))
            while hq and time.time() - hq[0][0] > 300:
                hq.popleft()
            if p is not None and q["yes_bid"] is not None and q["yes_ask"] is not None:
                h = self.lag_hist.setdefault(tk, deque())
                ts = time.time()
                h.append((ts, px, p, (q["yes_bid"] + q["yes_ask"]) / 200.0))
                while h and ts - h[0][0] > 120:
                    h.popleft()
            with LOCK:
                self._manage_positions(tk, q, now)
                self._manage_ordenes(tk, q, secs_left)
                if mk.get("activo"):
                    self._entries(tk, q, secs_left, p, close, mk)
        for tk in list(self.lag_hist):
            if tk not in seen:
                del self.lag_hist[tk]
        with LOCK:
            self.markets = seen
            self._barrer_ordenes(now)
            self._settle(now)
            self._resolver_cf(now)   # v2.2.20: contrafactual de la M-003 Manual
            self._resolver_riesgo(now)   # v2.2.30: trayectorias de posiciones de TODAS las estrategias al contador de riesgo
        try:
            self._atlas_observar(tick_rows, now)   # v2.2.22: el atlas se alimenta en vivo
        except Exception as e:
            self.errors.append(f"{dt.datetime.now():%H:%M:%S} atlas vivo: {e}")
        self._write_ticks(tick_rows)
        # dinero real: fuera del candado para no frenar el panel
        pend, self._pending_real = self._pending_real, []
        try:
            self._graf_muestra()
        except Exception as e:
            self.errors.append(f"{dt.datetime.now():%H:%M:%S} graficas: {e}")
        for args in pend:
            try:
                self.real.entrar(*args)
            except Exception as e:
                self.real._err(f"entrada: {e}")
        try:
            self.real.refrescar_saldo()
        except Exception as e:
            self.real._err(f"saldo: {e}")
        if self.real.positions:
            try:
                self.real.vigilar(self._quotes)
            except Exception as e:
                self.real._err(f"stop: {e}")
            try:
                self._giro_real()
            except Exception as e:
                self.real._err(f"giro E11: {e}")
        if self.real.positions and time.time() - self._last_real_manage >= 3:
            self._last_real_manage = time.time()
            try:
                self.real.gestionar()
            except Exception as e:
                self.real._err(f"gestion: {e}")

    def _graf_muestra(self):
        """Guarda la historia de las graficas (20 min por mercado) para que no se borren al recargar el panel (16 dic 2026)."""
        ahora = int(time.time() * 1000)
        mejor = {}
        for m in list(self.markets.values()):
            if (m.get("seg_restantes") or 0) <= 0:
                continue
            mid = m.get("mercado") or "btc"
            if mid not in mejor or m["seg_restantes"] < mejor[mid]["seg_restantes"]:
                mejor[mid] = m
        for mid, w in mejor.items():
            h = self.graf.setdefault(mid, deque())
            if h and ahora - h[-1][0] < 900:
                continue
            spot = w.get("spot")
            if spot is None and mid == "btc":
                spot = self.btc
            yb, ya = w.get("yes_bid"), w.get("yes_ask")
            h.append([ahora, spot, (yb + ya) / 200.0 if yb is not None and ya is not None else None,
                      w.get("prob_modelo"), w.get("ticker")])
            while h and h[0][0] < ahora - 20 * 60000:
                h.popleft()

    def _write_ticks(self, rows):
        if not rows:
            return
        path = os.path.join(DATA, f"ticks_{today_et()}.csv")
        anexar_csv(path, ["hora_utc", "ticker", "seg_restantes", "si_bid", "si_ask", "no_bid",
                          "no_ask", "btc", "strike", "prob_modelo"], rows)

    # ---------- entradas
    # ---------- E11: BTC (precio real) contra Kalshi, segundo a segundo
    def _hace(self, tk, seg):
        """Fila de hace `seg` segundos (o None si todavia no hay tanta historia)."""
        h = self.lag_hist.get(tk)
        if not h or len(h) < 2:
            return None
        lim = h[-1][0] - seg
        old = None
        for row in h:
            if row[0] <= lim:
                old = row
            else:
                break
        return old

    def _senal_adelanto(self, s, tk, q, lo, hi):
        h = self.lag_hist.get(tk)
        old = self._hace(tk, s.get("ventana_seg", 15))
        if not h or old is None:
            return None
        p1, m1 = h[-1][2], h[-1][3]
        dp, dk = p1 - old[2], m1 - old[3]
        if abs(dp) < s.get("mov_min", 0.06):
            return None                      # BTC no se movio lo suficiente
        sg = 1 if dp > 0 else -1
        if dk * sg >= 0.5 * abs(dp):
            return None                      # Kalshi ya lo reflejo: no hay adelanto
        r = self._hace(tk, 5)
        if r is None or (p1 - r[2]) * sg < 0:
            return None                      # el movimiento ya se freno
        sd = "yes" if sg > 0 else "no"
        a = q[f"{sd}_ask"]
        if a is None or not (lo <= a <= hi):
            return None
        pw = p1 if sd == "yes" else 1 - p1
        if pw - a / 100.0 < s.get("ventaja_min", 0.05):
            return None
        return sd

    def _senal_rebote(self, s, tk, q, lo, hi):
        """E7 Casaguire2: si un lado cae mas de caida_min centavos (o sea, el otro sube) dentro de ventana_seg,
        compra el lado que cayo (en contra del movimiento)."""
        h = self.hist_q.get(tk)
        if not h:
            return None
        corte = max(time.time() - s.get("ventana_seg", 120),
                    getattr(self, "_rebote_corte", {}).get((s["id"], tk), 0))
        for sd in ("yes", "no"):
            vals = [r[1 if sd == "yes" else 2] for r in h if r[0] >= corte and r[1 if sd == "yes" else 2] is not None]
            b, a = q[f"{sd}_bid"], q[f"{sd}_ask"]
            if len(vals) < 2 or b is None or a is None:
                continue
            if max(vals) - b > s.get("caida_min", 10) and lo <= a <= hi:
                return sd
        return None

    def _giro_adelanto(self, s, tk, lado):
        h = self.lag_hist.get(tk)
        r = self._hace(tk, s.get("salida_seg", 10))
        if not h or r is None:
            return False
        sg = 1 if lado == "yes" else -1
        return (h[-1][2] - r[2]) * sg <= -s.get("giro_min", 0.04)

    def _giro_real(self):
        """E11 con dinero real: vende cuando BTC se voltea (la misma salida que en papel)."""
        for pid, rp in list(self.real.positions.items()):
            s = next((e for e in self.cfg.get("estrategias", []) if e["id"] == rp["estrategia"]), {})
            if s.get("tipo") != "adelanto":
                continue
            bid = self.real.bids.get(rp["ticker"], {}).get(rp["lado"])
            if bid is None or not self._giro_adelanto(s, rp["ticker"], rp["lado"]):
                continue
            if time.time() - self.real._last_sell_try.get(pid, 0) < 3:
                continue
            self.real._last_sell_try[pid] = time.time()
            self.real.vender_ya(pid, bid, "BTC se volteo (giro de tendencia)")

    def _count_today(self, sid):
        d = today_et()
        n = sum(1 for c in self.closed if c["estrategia"] == sid and c["dia"] == d)
        n += sum(1 for p in self.positions.values() if p["estrategia"] == sid and p["dia"] == d)
        return n

    def _entries(self, tk, q, secs_left, p, close, mk=None):
        mk = mk or self.mercado_de(tk)
        mid = mk["id"]
        for s in self.cfg.get("estrategias", []):
            if not s.get("activa", True):
                continue
            sid = s["id"]
            if (sid, tk) in self.zona_bloqueados:
                continue                     # v2.2.5: salio por el trailing de zona en esta ventana: no reentra (regla del estudio)
            # puede volver a entrar en la misma ventana, pero solo una operacion activa por modelo a la vez
            if any(x["estrategia"] == sid and x.get("mercado", "btc") == mid for x in self.positions.values()):
                continue
            if any(o["estrategia"] == sid and o.get("mercado", "btc") == mid for o in self.ordenes.values()):
                continue                     # ya tiene una orden limite esperando fill: mientras vive no genera otra senal
            if time.time() - getattr(self, "_ultimo_cierre", {}).get((sid, mid), 0) < 15:
                continue                     # pausa de 15 s despues de cerrar, para no comprar y vender en el mismo segundo
            if not (s.get("seg_min", 0) <= secs_left <= s.get("seg_max", 900)):
                # re-entrada (15 dic 2026): si ya entro en esta ventana y cerro, puede volver a entrar
                # con una senal nueva aunque ya haya pasado su horario, hasta que falte reentrada_seg_min
                ya = (sid, tk) in self.traded
                if not (ya and s.get("reentrada", True)
                        and s.get("reentrada_seg_min", 60) <= secs_left <= s.get("seg_max", 900)):
                    continue
            lim = s.get("max_por_dia")
            if lim and self._count_today(sid) >= lim:
                continue
            if en_horario_excluido(s):
                continue
            lo, hi = s.get("precio_min", 1), s.get("precio_max", 99)
            side = None
            if s["tipo"] == "favorito":
                for sd in ("yes", "no"):
                    a = q[f"{sd}_ask"]
                    if a is not None and lo <= a <= hi:
                        side = sd
                        break
            elif s["tipo"] == "adelanto":
                side = self._senal_adelanto(s, tk, q, lo, hi)
            elif s["tipo"] == "rebote":
                side = self._senal_rebote(s, tk, q, lo, hi)
            elif s["tipo"] == "modelo":
                if p is None:
                    continue
                best = 0
                for sd, prob in (("yes", p), ("no", 1 - p)):
                    a = q[f"{sd}_ask"]
                    if a is None or not (lo <= a <= hi):
                        continue
                    edge = prob - a / 100.0
                    if edge >= s.get("ventaja_min", 0.05) and edge > best:
                        best, side = edge, sd
            if side:
                if s.get("entrada_modo") == "maker_bid1":
                    self._colocar_orden_limite(s, tk, side, q, close, p, mk)
                else:
                    self._open(s, tk, side, q[f"{side}_ask"], close, p, mk)

    def _open(self, s, tk, side, ask, close, p, mk=None):
        mk = mk or self.mercado_de(tk)
        stake = s.get("monto")
        if not stake:
            stake = self.cfg.get("bankroll", 500) * self.cfg.get("tamano_pct", 2) / 100.0
        ask_cot = ask
        qty = int(float(stake) // (ask / 100.0))
        # Precio realista para TODAS las estrategias (Francisco, 16 dic 2026): la compra en papel se llena
        # recorriendo el libro de ordenes real de Kalshi en ese momento, como una orden de verdad.
        try:
            f = llenar_compra(libro(tk), side, stake)
            if not f or not f["qty"] or f["px"] is None:
                log(f"Sin contratos a la venta en {tk} {side.upper()}: no entra")
                return
            ask, qty = f["px"], f["qty"]
        except Exception as e:
            self.errors.append(f"{dt.datetime.now():%H:%M:%S} libro de entrada {tk}: {e} (uso el precio cotizado)")
        if qty < 1:
            return
        sal = salidas_posicion(s, ask)   # v2.2.4: salidas resueltas una sola vez (real.niveles_salida)
        target, stop = sal["meta"], sal["stop"]
        pid = str(self.next_id)
        self.next_id += 1
        self.positions[pid] = {
            "id": pid, "estrategia": s["id"], "nombre": s.get("nombre", s["id"]), "ticker": tk,
            "mercado": mk["id"], "mercado_nombre": mk.get("nombre", mk["id"]),
            "lado": side, "entrada": ask, "entrada_cotizada": ask_cot, "contratos": qty, "comision_entrada": fee(qty, ask),
            "meta": target, "stop": stop, "stop_c": sal["stop_c"],
            "vender": sal["vender"], "stop_max_c": sal["stop_max_c"],
            "candado": sal["candado"], "candado_piso": sal["candado_piso"],
            "niveles": sal["niveles"], "dist": sal["dist"],
            **zona_posicion(s),   # v2.2.5: trailing de zona, si la estrategia lo usa
            "abierta": now_utc().isoformat(), "cierre_mercado": close.isoformat(),
            "dia": today_et(), "prob_modelo": p, "ruta": [], "bid": None, "esperando_resultado": False,
        }
        self.traded.add((s["id"], tk))
        self._realista_inicio(pid, tk, side, ask, s["id"])   # prueba de retraso y montos: todas las estrategias
        if self.real.activado and mk.get("real") and s["id"] in modelos_real(mk):
            self._pending_real.append((s, tk, side, ask_cot, close))
        log(f"ABRE #{pid} {s['id']} {tk} {side.upper()} {qty} @ {ask:.0f}c meta {target and round(target)} stop {stop and round(stop)}")
        self._save_state()

    # ---------- ordenes limite de papel (M-005): entrada a bid+1c con ventana de 30 s
    # Regla de fill = la del estudio de ejecucion (estudio-ejecucion/trabajo/motor_estudio.py,
    # modo "maker_bid1"): al aparecer la senal NO se compra; se deja una orden limite de compra
    # al BID del lado + 1c. Se llena solo si en un tick posterior (el chequeo empieza el tick
    # siguiente, ~1 s despues, igual que en el motor) el ask del lado baja hasta el limite
    # (ask <= limite) dentro de la ventana de 30 s. Precio de llenado = el limite, sin mejora
    # de precio. Cantidad = monto // limite; la comision es la misma fee() de cualquier fill.
    # La orden muere si pasa la ventana, si los segundos restantes salen del rango de entrada
    # de la estrategia o si el mercado cierra. Nunca cruza al ask ni sube su limite: si al
    # expirar la senal sigue viva, la siguiente evaluacion de _entries puede colocar una orden
    # NUEVA al bid+1 de ese momento (el motor del estudio hizo lo mismo: repuso la orden al
    # expirar mientras la senal persistia). Solo papel: este camino jamas agrega a
    # _pending_real ni pasa por modelos_real.
    def _colocar_orden_limite(self, s, tk, side, q, close, p, mk=None):
        mk = mk or self.mercado_de(tk)
        bid = q.get(f"{side}_bid")
        if bid is None:
            return
        limite = float(bid) + 1.0
        if limite < 1 or limite > 99:
            return
        stake = s.get("monto")
        if not stake:
            stake = self.cfg.get("bankroll", 500) * self.cfg.get("tamano_pct", 2) / 100.0
        self.ordenes[f"{s['id']}|{tk}"] = {
            "estrategia": s["id"], "nombre": s.get("nombre", s["id"]), "ticker": tk,
            "mercado": mk["id"], "mercado_nombre": mk.get("nombre", mk["id"]),
            "lado": side, "limite": limite, "monto": stake, "ask_senal": q.get(f"{side}_ask"),
            "prob_modelo": p, "cierre_mercado": close.isoformat(), "dia": today_et(),
            "colocada": time.time(),
        }
        log(f"ORDEN LIMITE {s['id']} {tk} {side.upper()} a {limite:.0f}c (bid+1) por {s.get('maker_ventana_seg', 30):.0f} s: espera fill")
        self._save_state()

    def _manage_ordenes(self, tk, q, secs_left):
        for clave, o in list(self.ordenes.items()):
            if o["ticker"] != tk:
                continue
            s = next((e for e in self.cfg.get("estrategias", []) if e["id"] == o["estrategia"]), None)
            if s is None or not s.get("activa", True):
                del self.ordenes[clave]
                log(f"ORDEN LIMITE {o['estrategia']} {tk}: cancelada (estrategia apagada o borrada)")
                self._save_state()
                continue
            ventana = s.get("maker_ventana_seg", 30)
            expirada = (time.time() - o["colocada"]) > ventana or \
                not (s.get("seg_min", 0) <= secs_left <= s.get("seg_max", 900))
            ask = q.get(f"{o['lado']}_ask")
            if ask is not None and ask <= o["limite"] and not expirada:
                del self.ordenes[clave]
                self._abrir_desde_orden(s, o)
            elif expirada:
                del self.ordenes[clave]
                log(f"ORDEN LIMITE {o['estrategia']} {tk}: expiro sin fill en {ventana:.0f} s; no se persigue el precio")
                self._save_state()

    def _abrir_desde_orden(self, s, o):
        """Fill de una orden limite de papel: entra AL LIMITE (sin recorrer el libro), con la
        misma fee() y los mismos campos que _open; de ahi en adelante la posicion se gestiona
        igual que cualquier otra (candado, meta, stop, resultado). No se registra en la prueba
        realista (esa mide entradas taker recorriendo el libro) y NUNCA pasa por la ruta real."""
        limite = o["limite"]
        qty = int(float(o["monto"]) // (limite / 100.0))
        if qty < 1:
            log(f"ORDEN LIMITE {s['id']} {o['ticker']}: fill sin cantidad (monto ${o['monto']})")
            return
        sal = salidas_posicion(s, limite)   # v2.2.4: salidas resueltas una sola vez (real.niveles_salida)
        target, stop = sal["meta"], sal["stop"]
        pid = str(self.next_id)
        self.next_id += 1
        self.positions[pid] = {
            "id": pid, "estrategia": s["id"], "nombre": s.get("nombre", s["id"]), "ticker": o["ticker"],
            "mercado": o["mercado"], "mercado_nombre": o["mercado_nombre"],
            "lado": o["lado"], "entrada": limite, "entrada_cotizada": o.get("ask_senal"), "contratos": qty,
            "comision_entrada": fee(qty, limite),
            "meta": target, "stop": stop, "stop_c": sal["stop_c"],
            "vender": sal["vender"], "stop_max_c": sal["stop_max_c"],
            "candado": sal["candado"], "candado_piso": sal["candado_piso"],
            "niveles": sal["niveles"], "dist": sal["dist"],
            **zona_posicion(s),   # v2.2.5: trailing de zona, si la estrategia lo usa
            "abierta": now_utc().isoformat(),
            "cierre_mercado": o["cierre_mercado"],
            "dia": today_et(), "prob_modelo": o.get("prob_modelo"), "ruta": [], "bid": None,
            "esperando_resultado": False, "entrada_modo": "limite_bid1", "limite": limite,
        }
        self.traded.add((s["id"], o["ticker"]))
        log(f"ABRE #{pid} {s['id']} {o['ticker']} {o['lado'].upper()} {qty} @ {limite:.0f}c (fill de orden limite bid+1) meta {target and round(target)} stop {stop and round(stop)}")
        self._save_state()

    def _barrer_ordenes(self, now):
        """Ordenes limite cuyo mercado ya cerro o cuya ventana paso sin que su ticker volviera a aparecer."""
        cambio = False
        for clave, o in list(self.ordenes.items()):
            s = next((e for e in self.cfg.get("estrategias", []) if e["id"] == o["estrategia"]), None)
            ventana = (s or {}).get("maker_ventana_seg", 30)
            cierre = parse_time(o["cierre_mercado"])
            if (cierre and now >= cierre) or (time.time() - o["colocada"]) > ventana:
                del self.ordenes[clave]
                cambio = True
        if cambio:
            self._save_state()

    # ---------- gestion de posiciones
    def _manage_positions(self, tk, q, now):
        for pid, pos in list(self.positions.items()):
            if pos["ticker"] != tk or pos["esperando_resultado"]:
                continue
            bid = q[f"{pos['lado']}_bid"]
            pos["bid"] = bid
            if bid is not None:
                t = int(now.timestamp())
                if not pos["ruta"] or pos["ruta"][-1][0] != t:
                    pos["ruta"].append([t, bid])
                    if len(pos["ruta"]) > 1000:
                        pos["ruta"] = pos["ruta"][-1000:]
            esc_s = next((e for e in self.cfg.get("estrategias", []) if e["id"] == pos["estrategia"]), {})
            # v2.2.4: el nivel de venta es el resuelto al abrir la posicion (pos["vender"]);
            # las posiciones abiertas con versiones anteriores no lo traen y usan la
            # estrategia en vivo, como hasta 2.2.3.
            venta = pos["vender"] if "vender" in pos else esc_s.get("vender_en_c", 99)   # regla para todas (15 dic 2026): si llega al tope, vende ya
            if venta and bid is not None and bid >= venta:
                self._close(pid, bid, f"llego a {bid:.0f}c: vende en el tope", fee(pos["contratos"], bid))
                continue
            sm = pos.get("stop_manual")   # stop puesto a mano desde el panel (Francisco, 17 dic 2026)
            if sm and bid is not None and bid <= sm:
                self._close(pid, bid, f"stop manual en {sm:.0f}c", fee(pos["contratos"], bid))
                continue
            if esc_s.get("tipo") == "adelanto" and bid is not None and self._giro_adelanto(esc_s, tk, pos["lado"]):
                self._close(pid, bid, "BTC se volteo (giro de tendencia)", fee(pos["contratos"], bid))
                continue
            # v2.2.5: trailing de zona (M-007; estudio de reversa final, mismas reglas que
            # su motor: se arma SOLO en un tick con bid >= zona_precio Y <= zona_segundos
            # para el cierre; desde ahi el piso sigue al bid mas alto alcanzado menos
            # zona_distancia, y si el bid toca el piso vende AL BID de ese tick). Tras
            # salir por esta regla, la estrategia no reentra en esta ventana
            # (zona_bloqueados, persistido en el estado). La posicion trae los parametros
            # guardados al abrir; las abiertas con versiones anteriores caen a la
            # estrategia en vivo, como el candado.
            zp = pos.get("zona_precio") or esc_s.get("zona_precio_c")
            if zp and bid is not None:
                quedan = (parse_time(pos["cierre_mercado"]) - now).total_seconds()
                zseg = float(pos.get("zona_segundos") or esc_s.get("zona_segundos") or 180)
                zdist = float(pos["zona_distancia"] if pos.get("zona_distancia") is not None
                              else (esc_s.get("zona_distancia_c") or 0))
                if not pos.get("zona_armada") and bid >= zp and 0 < quedan <= zseg:
                    pos["zona_armada"] = True
                    pos["zona_max"] = bid
                if pos.get("zona_armada"):
                    pos["zona_max"] = max(pos.get("zona_max") or 0, bid)
                    pos["piso_zona"] = pos["zona_max"] - zdist
                    if bid <= pos["piso_zona"]:
                        self.zona_bloqueados.add((pos["estrategia"], tk))
                        self._close(pid, bid, f"trailing de zona (pico {pos['zona_max']:.0f}c, piso {pos['piso_zona']:.0f}c)",
                                    fee(pos["contratos"], bid))
                        continue
            smx = pos["stop_max_c"] if "stop_max_c" in pos else esc_s.get("stop_desde_max_c")
            if smx and bid is not None:
                pos["max_bid"] = max(pos.get("max_bid") or pos["entrada"], bid)
                st = max(pos["max_bid"], pos["entrada"]) - smx
                if bid <= st:
                    self._close(pid, bid, f"stop -{smx:.0f}c del maximo ({pos['max_bid']:.0f}c)", fee(pos["contratos"], bid))
                    continue
            if "niveles" in pos:   # v2.2.4: niveles y distancia resueltos al abrir
                niveles, dist = pos["niveles"], float(pos.get("dist") or 0)
            else:   # posicion de una version anterior: se calcula en vivo, como hasta 2.2.3
                niveles = niveles_stop(esc_s, pos["entrada"])
                dist = float((esc_s.get("trailing") or {}).get("distancia_c") or 0)
            if niveles and bid is not None:
                piso = pos.get("piso")
                if piso and (bid <= piso - dist if dist else bid < piso):
                    self._close(pid, bid, f"stop que sube (llego a {piso:.0f}c, stop en {piso - dist:.0f}c)" if dist
                                else f"stop escalonado (llego a {piso:.1f}c y bajo)", fee(pos["contratos"], bid))
                    continue
                for nivel in niveles:
                    if bid >= nivel and (piso or 0) < nivel:
                        pos["piso"] = piso = float(nivel)
            if pos["meta"] and bid is not None and bid >= pos["meta"]:
                # v2.2.0 (auditoria): la venta a la meta se anota al precio REAL alcanzable en el
                # libro de ese segundo (_close lo recorre como cualquier venta a mercado), nunca
                # al precio meta teorico con decimales, que el libro puede no haber cotizado jamas.
                self._close(pid, bid, "meta", fee(pos["contratos"], bid))
            elif pos.get("stop") and bid is not None and bid <= pos["stop"]:
                self._close(pid, bid, "stop -%dc" % round(pos["entrada"] - pos["stop"]) if pos.get("stop_c")
                            else "stop -%d%%" % round(100 - 100 * pos["stop"] / pos["entrada"]), fee(pos["contratos"], bid))
            elif bid is not None:
                s = next((e for e in self.cfg.get("estrategias", []) if e["id"] == pos["estrategia"]), {})
                if s.get("salida_tiempo") and not pos.get("mitad_vendida"):
                    quedan = (parse_time(pos["cierre_mercado"]) - now).total_seconds()
                    motivo_t = None
                    if 120 < quedan <= 300 and bid <= 50:
                        motivo_t = "stop por tiempo (<=50c, 5-2 min)"
                    elif 0 < quedan <= 120 and bid <= 60:
                        motivo_t = "stop por tiempo (<=60c, ultimos 2 min)"
                    if motivo_t:
                        if s.get("vender_mitad") and pos["contratos"] > 1:
                            self._vender_parte(pid, max(1, int(round(pos["contratos"] * 0.5))), bid, motivo_t + ", vende la mitad")
                        else:
                            self._close(pid, bid, motivo_t, fee(pos["contratos"], bid))
                        continue
                tope = pos["candado"] if "candado" in pos else s.get("candado")
                if tope:
                    pos["max_bid"] = max(pos.get("max_bid") or 0, bid)
                    piso_c = (pos["candado_piso"] if "candado_piso" in pos else s.get("candado_piso")) or pos["entrada"]
                    if pos["max_bid"] >= tope and bid <= piso_c:
                        self._close(pid, bid, f"candado (llego a {tope:.0f}c y volvio a {piso_c:.0f}c)",
                                    fee(pos["contratos"], bid))
                        continue
                esc = s.get("escalera")
                if esc:
                    pe = pos.get("piso_escalera")
                    for trig, fl in esc:
                        if bid >= trig and fl > pos["entrada"] and (pe is None or fl > pe):
                            pe = float(fl)
                    pos["piso_escalera"] = pe
                    if pe is not None and bid <= pe:
                        self._close(pid, bid, f"escalera (piso {pe:.0f}c)", fee(pos["contratos"], bid))
                        continue

    def _vender_parte(self, pid, k, px, motivo):
        """Vende k contratos de una posicion de papel; el resto sigue abierto y espera el resultado."""
        pos = self.positions[pid]
        c = pos["contratos"]
        if k >= c:
            self._close(pid, px, motivo, fee(c, px))
            return
        nid = str(self.next_id)
        self.next_id += 1
        parte = dict(pos)
        parte.update({"id": nid, "contratos": k, "ruta": list(pos.get("ruta") or []),
                      "comision_entrada": round(pos["comision_entrada"] * k / c, 2)})
        pos["contratos"] = c - k
        pos["comision_entrada"] = round(pos["comision_entrada"] - parte["comision_entrada"], 2)
        pos["mitad_vendida"] = True
        self.positions[nid] = parte
        self._close(nid, px, motivo, fee(k, px))

    def poner_stop(self, pid, valor):
        """Stop manual desde el panel: vende si el precio de venta baja a ese nivel. None = quitarlo."""
        with LOCK:
            pos = self.positions.get(pid)
            if not pos:
                return {"ok": False, "error": "esa posicion ya no esta abierta"}
            if pos.get("esperando_resultado"):
                return {"ok": False, "error": "la ventana ya cerro; espera el resultado"}
            if valor in (None, "", 0):
                pos.pop("stop_manual", None)
            else:
                try:
                    v = float(valor)
                except (TypeError, ValueError):
                    return {"ok": False, "error": "stop invalido"}
                if not 1 <= v <= 99:
                    return {"ok": False, "error": "el stop va de 1 a 99c"}
                pos["stop_manual"] = round(v, 1)
            self._save_state()
            return {"ok": True, "stop": pos.get("stop_manual")}

    def cerrar_manual(self, pid):
        with LOCK:
            pos = self.positions.get(pid)
            if not pos:
                return {"ok": False, "error": "esa posicion ya no esta abierta"}
            if pos["esperando_resultado"] or pos.get("bid") is None:
                return {"ok": False, "error": "no hay precio de compra ahora; espera el resultado"}
            self._close(pid, pos["bid"], "manual", fee(pos["contratos"], pos["bid"]))
            return {"ok": True}

    def _settle(self, now):
        for pid, pos in list(self.positions.items()):
            close = parse_time(pos["cierre_mercado"])
            if now < close:
                continue
            pos["esperando_resultado"] = True
            last = self._last_settle_check.get(pid, 0)
            if time.time() - last < 10:
                continue
            self._last_settle_check[pid] = time.time()
            try:
                m = get_json(f"{KALSHI}/markets/{pos['ticker']}").get("market", {})
            except Exception as e:
                self.errors.append(f"{dt.datetime.now():%H:%M:%S} resultado {pos['ticker']}: {e}")
                continue
            res = (m.get("result") or "").lower()
            if res in ("yes", "no"):
                px = 100.0 if res == pos["lado"] else 0.0
                self._close(pid, px, f"resultado {'SI' if res == 'yes' else 'NO'}", 0.0)

    def _resolver_cf(self, now):
        """v2.2.20: contrafactual de la M-003 Manual. Cuando la ventana de una
        posicion vendida a mano se liquida en Kalshi, anota en su operacion
        cerrada lo que habria dado AGUANTAR hasta el vencimiento (mismo criterio
        que un cierre por resultado: valor 100/0 y sin comision de salida), para
        que el comparativo «su mano vs. aguantar» salga de los datos, sin hojas
        manuales. Solo toca operaciones de m_mod_manual marcadas pendientes."""
        pend = [c for c in self.closed if c.get("cf_estado") == "pendiente"]
        if not pend:
            return
        if not hasattr(self, "_cf_check"):
            self._cf_check = {}
        cambio = False
        for rec in pend:
            cierre = parse_time(rec["cf_cierre"]) if rec.get("cf_cierre") else None
            if cierre is None or now < cierre:
                continue
            tk = rec["ticker"]
            if time.time() - self._cf_check.get(tk, 0) < 10:
                continue
            self._cf_check[tk] = time.time()
            try:
                m = get_json(f"{KALSHI}/markets/{tk}").get("market", {})
            except Exception:
                continue
            res = (m.get("result") or "").lower()
            if res not in ("yes", "no"):
                continue
            valor = 100.0 if res == rec["lado"] else 0.0
            cf_pnl = rec["contratos"] * (valor - rec["entrada"]) / 100.0 - rec.get("cf_fee_entrada", 0.0)
            rec["cf_resultado"] = "SI" if res == "yes" else "NO"
            rec["cf_valor"] = valor
            rec["cf_pnl"] = round(cf_pnl, 2)
            rec["cf_dif"] = round(cf_pnl - rec["pnl"], 2)
            rec["cf_estado"] = "listo"
            cambio = True
            log(f"CF #{rec['id']} M-003 Manual: aguantar habria dado ${cf_pnl:+.2f} vs vendido ${rec['pnl']:+.2f} (dif ${rec['cf_dif']:+.2f})")
        if cambio:
            self._save_state()


    # ---------- atlas vivo (v2.2.22): se alimenta de los ticks del ciclo ----------
    def _atlas_sumar(self, rec):
        c = self.atlas_vivo.setdefault(rec["fam"], {"celdas": {}, "n": 0})
        c["n"] += 1
        for k, ticks in rec["celdas"].items():
            cel = c["celdas"].setdefault(k, [0, 0, 0])
            cel[0] += ticks
            cel[1] += ticks if rec["gano"] else 0
            cel[2] += 1

    def _atlas_cargar(self):
        self.atlas_vivo = {fam: {"celdas": {k: list(v) for k, v in b["celdas"].items()},
                                 "n": b["n"]}
                           for fam, b in ATLAS_BASE.items()}
        if os.path.exists(ATLAS_ESTADO_PATH):
            with open(ATLAS_ESTADO_PATH, encoding="utf-8") as f:
                self.atlas_meta.update(json.load(f))
        if os.path.exists(ATLAS_TRAY_PATH):
            with open(ATLAS_TRAY_PATH, encoding="utf-8") as f:
                for linea in f:
                    linea = linea.strip()
                    if linea:
                        self._atlas_sumar(json.loads(linea))

    def _atlas_payload(self):
        out = {"generado": self.atlas_meta.get("generado"),
               "hasta": self.atlas_meta.get("hasta")}
        for fam in ("fav", "mod"):
            c = self.atlas_vivo.get(fam)
            if not c:
                continue
            out[fam] = {"celdas": {k: [round(w / t, 4) if t else 0, npos]
                                   for k, (t, w, npos) in c["celdas"].items() if t},
                        "n": c["n"], "hasta": self.atlas_meta.get("hasta")}
        return out

    # ---------- contador de riesgo (v2.2.28): se alimenta del mismo seguidor ----------
    def _riesgo_sumar(self, rec):
        c = self.riesgo_vivo
        c["n"] += 1
        fam = rec.get("fam")   # v2.2.30: conteo por fuente (fav/mod simuladas o el id de la estrategia duena de la posicion)
        if fam:
            fams = c.setdefault("fams", {})
            fams[fam] = fams.get(fam, 0) + 1
        for k in rec.get("estados") or []:
            cel = c["celdas"].setdefault(k, [0, 0])
            cel[0] += 1
            if not rec.get("gano"):
                cel[1] += 1

    def _riesgo_cargar(self):
        self.riesgo_vivo = {"celdas": {}, "n": 0}
        if os.path.exists(RIESGO_ESTADO_PATH):
            with open(RIESGO_ESTADO_PATH, encoding="utf-8") as f:
                self.riesgo_meta.update(json.load(f))
        if os.path.exists(RIESGO_TRAY_PATH):
            with open(RIESGO_TRAY_PATH, encoding="utf-8") as f:
                for linea in f:
                    linea = linea.strip()
                    if linea:
                        self._riesgo_sumar(json.loads(linea))

    def _riesgo_payload(self):
        # Se construye FRESCO en cada snapshot desde el acumulado corriente
        # en memoria: el panel siempre lee la base completa y actualizada,
        # nunca una foto del dia de la instalacion. Si algo falla, se sirve
        # el ultimo payload bueno (nunca un numero inventado).
        try:
            celdas = dict(self.riesgo_vivo.get("celdas", {}))
            out = {"generado": self.riesgo_meta.get("generado"),
                   "hasta": self.riesgo_meta.get("hasta"),
                   "n": self.riesgo_vivo.get("n", 0),
                   "fams": dict(self.riesgo_vivo.get("fams", {})),
                   "celdas": {k: [v[0], v[1]] for k, v in celdas.items()}}
            self._riesgo_cache = out
            return out
        except Exception:
            if self._riesgo_cache is not None:
                return self._riesgo_cache
            return {"generado": None, "hasta": None, "n": 0, "celdas": {}}

    # ---------- v2.2.30: el contador tambien se alimenta de las posiciones del bot ----------
    def _riesgo_estados_pos(self, pos):
        """Estados de riesgo (eb,bt,db) que la posicion VIVIO mientras estuvo
        abierta, desde su propia ruta de bids (la misma que pinta su grafica):
        para cada punto, seg = segundos que faltaban para el cierre de su
        ventana en ese instante."""
        ent = pos.get("entrada")
        cierre = parse_time(pos.get("cierre_mercado") or "")
        if ent is None or cierre is None:
            return []
        cts = cierre.timestamp()
        estados = {}
        for t, bid in pos.get("ruta") or []:
            if bid is None:
                continue
            estados[f"{_riesgo_eb(ent)},{_atlas_bt(cts - t)},{_riesgo_db(ent, bid)}"] = True
        return sorted(estados)

    def _riesgo_anotar(self, rec):
        """Anexa una trayectoria al archivo del contador, la suma al acumulado
        vivo y actualiza su meta: el mismo formato y la misma persistencia
        que las trayectorias del seguidor del atlas."""
        with open(RIESGO_TRAY_PATH, "a", encoding="utf-8") as f:
            f.write(json.dumps(rec, ensure_ascii=False) + "\n")
        self._riesgo_sumar(rec)
        self.riesgo_meta["generado"] = now_utc().isoformat()
        dia = rec.get("dia")
        if dia and dia > (self.riesgo_meta.get("hasta") or ""):
            self.riesgo_meta["hasta"] = dia
        guardar_seguro(RIESGO_ESTADO_PATH, json.dumps(self.riesgo_meta, ensure_ascii=False))

    def _riesgo_desde_posicion(self, pos, rec, px, motivo):
        """Al cerrarse una posicion de papel de CUALQUIER estrategia, su
        trayectoria alimenta el contador con el resultado de AGUANTAR hasta
        el vencimiento: si cerro por resultado, ese resultado ES el de
        aguantar y se suma en el acto; si cerro temprano (candado, trailing,
        meta, stop, manual), la operacion queda rk_estado='pendiente' y
        _resolver_riesgo la suma cuando Kalshi liquide la ventana, con el
        resultado verdadero. Los estados son solo los que la posicion vivio
        abierta (su ruta se corta al cerrar): no se inventa el tramo que no
        vivio. El llamador lo envuelve en try/except: si algo falla, el
        cierre sigue intacto. Solo papel: real.py no se toca y la tarjeta
        real lee la misma base global."""
        estados = self._riesgo_estados_pos(pos)
        if not estados:
            return
        if motivo.startswith("resultado"):
            self._riesgo_anotar({"dia": _atlas_dia_ticker(pos["ticker"]), "tk": pos["ticker"],
                                  "fam": pos["estrategia"], "lado": pos["lado"],
                                  "gano": px >= 100, "entrada": pos.get("entrada"),
                                  "estados": estados, "fuente": "posicion"})
        else:
            rec["rk_estado"] = "pendiente"
            rec["rk_estados"] = estados
            rec["rk_cierre"] = pos.get("cierre_mercado")

    def _resolver_riesgo(self, now):
        """Liquida las trayectorias de posiciones cerradas temprano
        (rk_estado='pendiente') cuando Kalshi publica el resultado de su
        ventana: el patron de _resolver_cf de la M-003 Manual, extendido a
        TODAS las estrategias."""
        pend = [c for c in self.closed if c.get("rk_estado") == "pendiente"]
        if not pend:
            return
        if not hasattr(self, "_rk_check"):
            self._rk_check = {}
        cambio = False
        for rec in pend:
            cierre = parse_time(rec["rk_cierre"]) if rec.get("rk_cierre") else None
            if cierre is None or now < cierre:
                continue
            tk = rec["ticker"]
            if time.time() - self._rk_check.get(tk, 0) < 10:
                continue
            self._rk_check[tk] = time.time()
            try:
                m = get_json(f"{KALSHI}/markets/{tk}").get("market", {})
            except Exception:
                continue
            res = (m.get("result") or "").lower()
            if res not in ("yes", "no"):
                continue
            try:
                self._riesgo_anotar({"dia": _atlas_dia_ticker(tk), "tk": tk,
                                      "fam": rec["estrategia"], "lado": rec["lado"],
                                      "gano": res == rec["lado"],
                                      "entrada": rec.get("entrada"),
                                      "estados": rec.get("rk_estados") or [],
                                      "fuente": "posicion"})
            except Exception as e:
                log(f"Contador de riesgo: no pude sumar la posicion #{rec.get('id')} de {rec.get('estrategia')} ({e}); queda pendiente")
                continue
            rec["rk_estado"] = "listo"
            cambio = True
        if cambio:
            self._save_state()

    def _atlas_observar(self, rows, now):
        """Sigue los ticks del ciclo (las mismas filas que van a
        datos/ticks_*.csv) y simula las entradas de las familias del atlas.
        No opera: solo mide. El ciclo lo llama dentro de un try/except."""
        ahora = now.timestamp()
        for clave in list(self._atlas_track):
            st = self._atlas_track[clave]
            if ahora - st["last_t"] > 45 and ahora - st["last_t"] >= (st["last_seg"] or 0) - 5:
                self._atlas_finalizar(clave)
        for row in rows:
            tk = row[1]
            if not tk.startswith("KXBTC15M"):
                continue
            t = dt.datetime.fromisoformat(row[0]).timestamp()
            seg, yb, ya, nb, na = row[2], row[3], row[4], row[5], row[6]
            btc, strike = row[7], row[8]
            prob = row[9] if len(row) > 9 and row[9] != "" else None
            for ci, (fam, cfg) in enumerate(_ATLAS_CFGS):
                st = self._atlas_track.setdefault(
                    (ci, tk), {"pos": None, "trays": [], "traded": False,
                               "ultimo_cierre": None, "last_t": t, "last_seg": seg,
                               "last_btc": btc, "last_strike": strike})
                st["last_t"], st["last_seg"] = t, seg
                st["last_btc"], st["last_strike"] = btc, strike
                # (1) las trayectorias abiertas acumulan el estado de este tick
                # (la trayectoria es el camino de AGUANTAR: no se corta en la
                # salida simulada, igual que en el estudio)
                for tr in st["trays"]:
                    if t <= tr["t0"]:
                        continue
                    bid = yb if tr["lado"] == "yes" else nb
                    if bid is None or seg is None:
                        continue
                    k = f"{_atlas_bb(bid)},{_atlas_bt(seg)}"
                    tr["celdas"][k] = tr["celdas"].get(k, 0) + 1
                    # v2.2.28: la misma trayectoria anota sus estados de
                    # riesgo (banda de entrada, banda de tiempo, banda de
                    # caida desde la entrada) para el contador de riesgo
                    ent = tr.get("entrada")
                    if ent is not None:
                        tr["riesgo"][f"{_riesgo_eb(ent)},{_atlas_bt(seg)},{_riesgo_db(ent, bid)}"] = True
                # (2) gestion de la posicion simulada: tope 99c (todas) y el
                # candado de M-001 (favorito); la salida solo habilita la
                # reentrada, no corta la trayectoria
                pos = st["pos"]
                if pos is not None:
                    bid = yb if pos["lado"] == "yes" else nb
                    if bid is not None:
                        pos["max_bid"] = max(pos.get("max_bid") or 0, bid)
                        if bid >= 99 or (cfg.get("candado")
                                         and pos["max_bid"] >= cfg["candado"]
                                         and bid <= pos["entrada"]):
                            st["pos"] = None
                            st["ultimo_cierre"] = t
                # (3) entradas (reglas del motor del estudio: senal, pausa de
                # 15 s tras una salida y reentrada desde 60 s en la banda)
                if st["pos"] is None and seg is not None:
                    if st["ultimo_cierre"] is not None and t - st["ultimo_cierre"] < 15:
                        continue
                    smin, smax = cfg["seg_min"], cfg["seg_max"]
                    if not (smin <= seg <= smax or (st["traded"] and 60 <= seg <= smax)):
                        continue
                    lado = None
                    if cfg["tipo"] == "favorito":
                        for sd, ask in (("yes", ya), ("no", na)):
                            if ask is not None and cfg["precio_min"] <= ask <= cfg["precio_max"]:
                                lado = sd
                                break
                    else:
                        if prob is None:
                            continue
                        best = 0.0
                        for sd, pr, ask in (("yes", prob, ya), ("no", 1 - prob, na)):
                            if ask is None or not (cfg["precio_min"] <= ask <= cfg["precio_max"]):
                                continue
                            edge = pr - ask / 100.0
                            if edge >= cfg["ventaja_min"] and edge > best:
                                best, lado = edge, sd
                    if lado is None:
                        continue
                    ask = ya if lado == "yes" else na
                    st["pos"] = {"lado": lado, "entrada": ask, "max_bid": None}
                    st["traded"] = True
                    st["trays"].append({"lado": lado, "t0": t, "celdas": {},
                                        "entrada": ask, "riesgo": {}})

    def _atlas_finalizar(self, clave):
        st = self._atlas_track.pop(clave, None)
        if not st or not st["trays"]:
            return
        if st["last_btc"] is None or st["last_strike"] is None:
            return   # sin el dato del cierre no se inventa el resultado
        fam = _ATLAS_CFGS[clave[0]][0]
        gano_yes = st["last_btc"] >= st["last_strike"]
        dia = _atlas_dia_ticker(clave[1])
        with self._atlas_lock:
            for tr in st["trays"]:
                if not tr["celdas"]:
                    continue
                rec = {"dia": dia, "tk": clave[1], "fam": fam, "lado": tr["lado"],
                       "gano": (tr["lado"] == "yes") == gano_yes, "celdas": tr["celdas"]}
                with open(ATLAS_TRAY_PATH, "a", encoding="utf-8") as f:
                    f.write(json.dumps(rec, ensure_ascii=False) + "\n")
                self._atlas_sumar(rec)
            self.atlas_meta["generado"] = now_utc().isoformat()
            if dia > (self.atlas_meta.get("hasta") or ""):
                self.atlas_meta["hasta"] = dia
            guardar_seguro(ATLAS_ESTADO_PATH, json.dumps(self.atlas_meta, ensure_ascii=False))
        # v2.2.28: el contador de riesgo suma las MISMAS trayectorias, cada
        # una con sus estados de riesgo y su resultado, a su propio
        # acumulado persistente. Va en su propio try/except DESPUES de que
        # el atlas ya quedo guardado: si esta parte falla, el bot sigue con
        # el acumulado anterior del contador y no se inventa ningun dato.
        try:
            with self._atlas_lock:
                sume = False
                for tr in st["trays"]:
                    estados = tr.get("riesgo") or {}
                    if not estados:
                        continue
                    rec = {"dia": dia, "tk": clave[1], "fam": fam, "lado": tr["lado"],
                           "gano": (tr["lado"] == "yes") == gano_yes,
                           "entrada": tr.get("entrada"), "estados": sorted(estados)}
                    with open(RIESGO_TRAY_PATH, "a", encoding="utf-8") as f:
                        f.write(json.dumps(rec, ensure_ascii=False) + "\n")
                    self._riesgo_sumar(rec)
                    sume = True
                if sume:
                    self.riesgo_meta["generado"] = now_utc().isoformat()
                    if dia > (self.riesgo_meta.get("hasta") or ""):
                        self.riesgo_meta["hasta"] = dia
                    guardar_seguro(RIESGO_ESTADO_PATH, json.dumps(self.riesgo_meta, ensure_ascii=False))
        except Exception as e:
            log(f"Contador de riesgo: no pude sumar la ventana {clave[1]} ({e}); sigo con el acumulado anterior")

    def _close(self, pid, px, motivo, fee_out):
        if pid in self.positions:
            if not hasattr(self, "_ultimo_cierre"):
                self._ultimo_cierre = {}
            pp = self.positions[pid]
            self._ultimo_cierre[(pp["estrategia"], pp.get("mercado", "btc"))] = time.time()
            if not hasattr(self, "_rebote_corte"):
                self._rebote_corte = {}
            self._rebote_corte[(pp["estrategia"], pp["ticker"])] = time.time()   # E7: el mismo movimiento no vuelve a disparar
        pos = self.positions.pop(pid)
        qty = pos["contratos"]
        px_cot = px
        # Venta realista (16 dic 2026): las ventas a mercado recorren el libro real. El resultado final
        # (0 o 100) no cambia. Desde v2.2.0 la meta tampoco es excepcion: recorre el libro igual.
        # Si el libro no alcanza, lo que falta se cuenta a 1c.
        if not motivo.startswith("resultado"):
            try:
                f = llenar_venta(libro(pos["ticker"]), pos["lado"], qty)
                if f and f["qty"] and f["px"] is not None:
                    px = round((f["qty"] * f["px"] + (qty - f["qty"]) * 1.0) / qty, 3)
                else:
                    px = 1.0
                fee_out = fee(qty, px)
            except Exception as e:
                self.errors.append(f"{dt.datetime.now():%H:%M:%S} libro de salida {pos['ticker']}: {e} (uso el precio cotizado)")
        pnl = qty * (px - pos["entrada"]) / 100.0 - pos["comision_entrada"] - fee_out
        rec = {k: pos.get(k) for k in ("id", "estrategia", "nombre", "ticker", "lado", "entrada",
                                       "contratos", "meta", "stop", "abierta", "dia", "prob_modelo",
                                       "mercado", "mercado_nombre")}
        rec.update({"salida": px, "salida_cotizada": px_cot, "entrada_cotizada": pos.get("entrada_cotizada"),
                    "precio": "realista", "motivo": motivo, "cerrada": now_utc().isoformat(),
                    "comisiones": round(pos["comision_entrada"] + fee_out, 2),
                    "pnl": round(pnl, 2), "gano": pnl > 0, "version": self.upd.version})
        # v2.2.20: medicion de la M-003 Manual — si Francisco vendio A MANO (boton
        # «Cerrar ahora» o su stop manual), la operacion queda pendiente del
        # contrafactual: al liquidarse la ventana, _resolver_cf anota lo que habria
        # dado aguantar hasta el vencimiento. Solo esta estrategia lleva estos
        # campos; el formato de las demas operaciones no cambia.
        if pos["estrategia"] == "m_mod_manual" and (motivo == "manual" or motivo.startswith("stop manual")):
            rec["cf_estado"] = "pendiente"
            rec["cf_cierre"] = pos.get("cierre_mercado")
            rec["cf_fee_entrada"] = pos.get("comision_entrada", 0.0)
        self.closed.append(rec)
        # v2.2.30: la trayectoria de ESTA posicion (cualquier estrategia)
        # alimenta el contador de riesgo; si esta parte falla, el cierre
        # sigue intacto y no se inventa ningun dato.
        try:
            self._riesgo_desde_posicion(pos, rec, px, motivo)
        except Exception as e:
            log(f"Contador de riesgo: no pude anotar la posicion #{pid} de {pos.get('estrategia')} ({e}); el cierre sigue")
        if pid in self.realista_pend:
            cierre = {"motivo": motivo, "px": px, "pnl_papel": round(pnl, 2), "contratos_papel": qty}
            if motivo.startswith("resultado"):
                threading.Thread(target=self._realista_resultado, args=(pid, cierre), daemon=True).start()
            else:
                threading.Thread(target=self._realista_muestras, args=(pid, "salida", cierre), daemon=True).start()
        log(f"CIERRA #{pid} {pos['estrategia']} {motivo} @ {px:.0f}c  P&L ${pnl:+.2f}")
        cols = ["dia", "id", "estrategia", "ticker", "lado", "entrada", "salida", "contratos",
                "meta", "stop", "motivo", "comisiones", "pnl", "abierta", "cerrada", "prob_modelo"]
        anexar_csv(TRADES_CSV, cols, [[rec.get(c) for c in cols]])
        self._save_state()

    # ---------- prueba realista (todas las estrategias): libro de ordenes, montos y retraso de la orden
    def _realista_inicio(self, pid, tk, lado, entrada_papel, sid=None):
        with RLOCK:
            self.realista_pend[pid] = {"ticker": tk, "lado": lado, "entrada_papel": entrada_papel, "estrategia": sid,
                                       "abierta": now_utc().isoformat(), "dia": today_et(),
                                       "entrada": None, "listo": threading.Event()}
        threading.Thread(target=self._realista_muestras, args=(pid, "entrada"), daemon=True).start()

    def _realista_muestras(self, pid, fase, cierre=None):
        try:
            rec = self.realista_pend.get(pid)
            if rec is None:
                return
            if fase == "salida":
                rec["listo"].wait(8)
                if not rec.get("entrada"):
                    with RLOCK:
                        self.realista_pend.pop(pid, None)
                    return
            t0 = time.time()
            res = {}
            for r in RETRASOS:
                espera = t0 + r - time.time()
                if espera > 0:
                    time.sleep(espera)
                try:
                    book = libro(rec["ticker"])
                except Exception as e:
                    self.errors.append(f"{dt.datetime.now():%H:%M:%S} prueba realista (libro): {e}")
                    book = None
                fills = {}
                for m in TAMANOS:
                    if book is None:
                        fills[m] = None
                    elif fase == "entrada":
                        fills[m] = llenar_compra(book, rec["lado"], m)
                    else:
                        e = (rec["entrada"].get(r) or {}).get(m)
                        fills[m] = llenar_venta(book, rec["lado"], e["qty"]) if e and e["qty"] else None
                res[r] = fills
            if fase == "entrada":
                rec["entrada"] = res
                rec["listo"].set()
            else:
                self._realista_cerrar(pid, res, cierre)
        except Exception as e:
            self.errors.append(f"{dt.datetime.now():%H:%M:%S} prueba realista: {e}")

    def _realista_resultado(self, pid, cierre):
        rec = self.realista_pend.get(pid)
        if rec is None:
            return
        rec["listo"].wait(8)
        self._realista_cerrar(pid, None, cierre)

    def _realista_cerrar(self, pid, salida, cierre):
        with RLOCK:
            rec = self.realista_pend.pop(pid, None)
        if not rec or not rec.get("entrada"):
            return
        resultados = {}
        for r in RETRASOS:
            for m in TAMANOS:
                e = (rec["entrada"].get(r) or {}).get(m)
                if not e or not e["qty"]:
                    continue
                q = e["qty"]
                if salida is None:
                    px_out, fee_out = cierre["px"], 0.0
                else:
                    s = (salida.get(r) or {}).get(m)
                    if not s or s["px"] is None:
                        continue
                    px_out, fee_out = s["px"], fee(q, s["px"])
                pnl = q * (px_out - e["px"]) / 100.0 - fee(q, e["px"]) - fee_out
                resultados[f"{m}|{r}"] = {"pnl": round(pnl, 2), "entrada": e["px"], "salida": px_out, "qty": q,
                                          "completo": q >= e["pedido"]}
        out = {"id": pid, "estrategia": rec.get("estrategia"), "dia": rec["dia"], "ticker": rec["ticker"], "lado": rec["lado"], "abierta": rec["abierta"],
               "cerrada": now_utc().isoformat(), "motivo": cierre["motivo"], "entrada_papel": rec["entrada_papel"],
               "salida_papel": cierre["px"], "pnl_papel": cierre["pnl_papel"], "resultados": resultados}
        with RLOCK:
            self.realista_cerradas.append(out)
            self.realista_cerradas = self.realista_cerradas[-5000:]
            datos = json.dumps(self.realista_cerradas)
        try:
            guardar_seguro(REAL_PRUEBA_JSON, datos)
            cols = ["dia", "id", "ticker", "lado", "motivo", "entrada_papel", "salida_papel", "pnl_papel"] + \
                   [f"pnl_{m}_{r}s" for m in TAMANOS for r in RETRASOS]
            anexar_csv(REAL_PRUEBA_CSV, cols, [[out[c] for c in cols[:8]] +
                                               [(resultados.get(f"{m}|{r}") or {}).get("pnl") for m in TAMANOS for r in RETRASOS]])
        except Exception as e:
            self.errors.append(f"{dt.datetime.now():%H:%M:%S} prueba realista (guardar): {e}")

    def reset(self, alcance, sid=None):
        """Empezar de cero las cuentas en papel (todo o una estrategia). Nada se borra: se archiva en datos/archivo_resets.json."""
        ruta = os.path.join(DATA, "archivo_resets.json")
        with LOCK:
            if alcance == "estrategia":
                ids = {s["id"] for s in self.cfg.get("estrategias", [])}
                if sid not in ids:
                    return {"ok": False, "error": "esa estrategia no existe"}
                quitar = [c for c in self.closed if c["estrategia"] == sid]
                self.closed = [c for c in self.closed if c["estrategia"] != sid]
                rz = []
            elif alcance == "todo":
                quitar, self.closed = self.closed, []
                with RLOCK:
                    rz, self.realista_cerradas = self.realista_cerradas, []
                self.started = now_utc().isoformat()
            else:
                return {"ok": False, "error": "opcion no valida"}
            try:
                prev = []
                if os.path.exists(ruta):
                    with open(ruta, encoding="utf-8") as f:
                        prev = json.load(f)
                prev.append({"cuando": now_utc().isoformat(), "alcance": alcance, "estrategia": sid,
                             "operaciones": quitar, "prueba_realista": rz})
                guardar_seguro(ruta, json.dumps(prev))
            except Exception as e:
                return {"ok": False, "error": f"no pude archivar: {e}"}
            if rz:
                guardar_seguro(REAL_PRUEBA_JSON, "[]")
            self._save_state()
        log(f"Reset de cuentas ({alcance}{' ' + sid if sid else ''}): {len(quitar)} operaciones archivadas")
        return {"ok": True, "archivadas": len(quitar)}

    def realista_stats(self):
        d = today_et()
        with RLOCK:
            items = list(self.realista_cerradas)
        out = {"tamanos": TAMANOS, "retrasos": RETRASOS, "midiendo": len(self.realista_pend)}
        for label, its in (("hoy", [c for c in items if c["dia"] == d]), ("total", items)):
            horas = None
            if its:
                horas = max((now_utc() - parse_time(its[0]["abierta"])).total_seconds() / 3600.0, 0.25)
            tab = {}
            for m in TAMANOS:
                for r in RETRASOS:
                    k = f"{m}|{r}"
                    rs = [(c, c["resultados"][k]) for c in its if c["resultados"].get(k)]
                    if not rs:
                        tab[k] = {"ops": 0}
                        continue
                    pnl = sum(x["pnl"] for _, x in rs)
                    tab[k] = {"ops": len(rs), "pnl": round(pnl, 2),
                              "aciertos_pct": round(100 * sum(1 for _, x in rs if x["pnl"] > 0) / len(rs)),
                              "completo_pct": round(100 * sum(1 for _, x in rs if x["completo"]) / len(rs)),
                              "desliz_c": round(sum(x["entrada"] - c["entrada_papel"] for c, x in rs) / len(rs), 2),
                              "proy24": round(pnl / horas * 24, 2) if horas and label == "hoy" else None}
            out[label] = {"ops": len(its), "pnl_papel": round(sum(c["pnl_papel"] for c in its), 2), "tabla": tab}
        if items:
            out["desde"] = items[0]["abierta"]
        return out

    # ---------- estadisticas
    def stats(self):
        out = []
        d = today_et()
        for s in self.cfg.get("estrategias", []):
            row = {"id": s["id"], "nombre": s.get("nombre", s["id"]), "descripcion": s.get("descripcion", ""),
                   "activa": s.get("activa", True)}
            for label, items in (("hoy", [c for c in self.closed if c["estrategia"] == s["id"] and c["dia"] == d]),
                                 ("total", [c for c in self.closed if c["estrategia"] == s["id"]])):
                wins = [c["pnl"] for c in items if c["pnl"] > 0]
                losses = [c["pnl"] for c in items if c["pnl"] <= 0]
                row[label] = {
                    "operaciones": len(items),
                    "aciertos_pct": round(100 * len(wins) / len(items)) if items else None,
                    "pnl": round(sum(c["pnl"] for c in items), 2),
                    # v2.2.25: sumas ganado/perdido de las MISMAS listas wins/losses
                    # de este renglon (el cuadro por estrategia del panel las lee de
                    # aqui: cuadran con pnl por construccion, sin recalculo aparte)
                    "ganado": round(sum(wins), 2),
                    "perdido": round(sum(losses), 2),
                    "ganancia_media": round(sum(wins) / len(wins), 2) if wins else None,
                    "perdida_media": round(sum(losses) / len(losses), 2) if losses else None,
                }
            days = {}
            for c in self.closed:
                if c["estrategia"] == s["id"]:
                    days[c["dia"]] = days.get(c["dia"], 0) + c["pnl"]
            row["dias_positivos"] = f"{sum(1 for v in days.values() if v > 0)} de {len(days)}"
            lim = s.get("max_por_dia")
            if not s.get("activa", True):
                row["estado"] = "apagada"
            elif lim and self._count_today(s["id"]) >= lim:
                row["estado"] = f"llego al maximo del dia ({int(lim)}); vuelve a las 12:00 a.m."
            elif any(p["estrategia"] == s["id"] for p in self.positions.values()):
                row["estado"] = "en una operacion"
            elif en_horario_excluido(s):
                row["estado"] = "en pausa por horario (" + ", ".join(f"{a}:00-{b}:00" for a, b in s["horas_excluidas"]) + " hora de Nueva York)"
            else:
                row["estado"] = "buscando entrada"
            out.append(row)
        return out

    def lista_mercados(self):
        d = today_et()
        out = []
        for mk in self.mercados_cfg():
            mid = mk["id"]
            hoy = [c for c in self.closed if c.get("mercado", "btc") == mid and c["dia"] == d]
            out.append({"id": mid, "nombre": mk.get("nombre", mid), "serie": mk.get("serie"), "spot": mk.get("spot"),
                        "activo": bool(mk.get("activo")), "real": bool(mk.get("real")), "modelo_real": mk.get("modelo_real"),
                        "modelos_real": modelos_real(mk),
                        "precio": self.spot.get(mid),
                        "ventanas": sum(1 for v in self.markets.values() if v.get("mercado") == mid),
                        "abiertas": sum(1 for p in self.positions.values() if p.get("mercado", "btc") == mid),
                        "hoy_operaciones": len(hoy), "hoy_pnl": round(sum(c["pnl"] for c in hoy), 2),
                        "hoy_aciertos_pct": round(100 * sum(1 for c in hoy if c["pnl"] > 0) / len(hoy)) if hoy else None})
        return out

    def _sesion(self):
        items = [c for c in self.closed if c.get("cerrada", "") >= self.started]
        g = sum(c["pnl"] for c in items if c["pnl"] > 0)
        l = sum(c["pnl"] for c in items if c["pnl"] <= 0)
        bank = self.cfg.get("bankroll", 500)
        total = sum(c["pnl"] for c in self.closed)
        abierto = sum(p["contratos"] * ((p.get("bid") or p["entrada"]) - p["entrada"]) / 100.0
                      for p in self.positions.values())
        return {"operaciones": len(items), "ganado": round(g, 2), "perdido": round(l, 2), "neto": round(g + l, 2),
                "cuenta_papel": round(bank + total, 2), "abierto": round(abierto, 2), "bankroll": bank}

    def snapshot(self):
        with LOCK:
            return {
                "ahora": now_utc().isoformat(), "inicio": self.started, "ultimo_ok": self.last_ok,
                "btc": self.btc, "sigma": self.sigma_per_sec(), "mercados": list(self.markets.values()),
                "indice": {"fuente": self.indice.get("fuente"), "componentes": self.indice.get("componentes", 0),
                           "bolsas": self.indice.get("bolsas", []), "respaldo": self.indice.get("respaldo", False),
                           "hace_seg": (round(time.time() - self.indice["ultima_buena"], 1)
                                        if self.indice.get("ultima_buena") else None)},
                "lista_mercados": self.lista_mercados(),
                "abiertas": list(self.positions.values()), "cerradas": self.closed[-50:][::-1],
                "estadisticas": self.stats(), "errores": list(self.errors)[-5:],
                "serie": self.cfg.get("serie", "KXBTC15M"),
                "real": self.real.snapshot(),
                "actualizacion": self.upd.snapshot(),
                "atlas": self._atlas_payload(),
                "riesgo": self._riesgo_payload(),
                "sesion": self._sesion(),
                "realista": self.realista_stats(),
                "ajustes": {"estrategias": [{k: s.get(k) for k in ("id", "nombre", "descripcion", "activa", "monto", "meta_pct", "stop_pct", "max_por_dia", "escalones", "trailing", "stop_c", "tipo",
                                                                     "precio_min", "precio_max", "seg_min", "seg_max", "candado", "candado_pct", "candado_piso", "candado_piso_pct", "zona_precio_c", "zona_segundos", "zona_distancia_c", "caida_min", "meta_c", "vender_en_c", "vender_pct", "stop_desde_max_c", "stop_desde_max_pct", "reentrada", "reentrada_seg_min", "ventaja_min", "salida_tiempo", "horas_excluidas",
                                                                     "ventana_seg", "mov_min", "salida_seg", "giro_min", "aviso_sonido", "aviso_vibracion")}   # v2.2.24: aviso_sonido SI viaja en el estado (sin esto el panel nunca veia el interruptor guardado: la casilla siempre salia desmarcada y avisarEntradas nunca sonaba) · v2.2.33: aviso_vibracion viaja igual, por la misma razon
                                            for s in self.cfg.get("estrategias", [])]},
            }

    def run(self):
        log(f"Bot iniciado (version {self.upd.version}).")
        while True:
            t0 = time.time()
            try:
                self.tick()
            except urllib.error.HTTPError as e:
                self.errors.append(f"{dt.datetime.now():%H:%M:%S} Kalshi HTTP {e.code}")
                if e.code == 429:
                    time.sleep(5)
            except Exception as e:
                self.errors.append(f"{dt.datetime.now():%H:%M:%S} {type(e).__name__}: {e}")
                traceback.print_exc()
            try:
                self.upd.update_cfg(self.cfg)
                self.upd.tick()
            except Exception as e:
                self.errors.append(f"{dt.datetime.now():%H:%M:%S} actualizador: {e}")
            if self.upd.reiniciar:
                with LOCK:
                    self._save_state()
                os._exit(CODIGO_REINICIO)
            time.sleep(max(0.0, self.cfg.get("intervalo_seg", 1) - (time.time() - t0)))


# ------------------------------------------------------------------- panel
BOT = None
SAVE_LOCK = threading.Lock()


def _num(v, lo, hi, allow_none=False):
    if v in (None, "", "sin", "no"):
        if allow_none:
            return None
        raise ValueError("falta un numero")
    x = float(v)
    if not (lo <= x <= hi):
        raise ValueError(f"{x:g} fuera del rango {lo:g}-{hi:g}")
    return round(x, 2)


# Parametros que se pueden cambiar desde el panel: clave -> (tipo, minimo, maximo)
PARAMS = {
    "precio_min": ("num", 1, 99), "precio_max": ("num", 1, 99),
    "seg_min": ("num", 0, 900), "seg_max": ("num", 0, 900),
    "stop_c": ("num", 0, 99), "meta_c": ("num", 0, 99), "vender_en_c": ("num", 0, 99), "stop_desde_max_c": ("num", 0, 99), "candado": ("num", 0, 99),
    "vender_pct": ("num", 0, 500), "stop_desde_max_pct": ("num", 0, 99),   # v2.2.4: gemelos en % (mandan sobre los centavos)
    "candado_pct": ("num", 0, 500), "candado_piso": ("num", 0, 99), "candado_piso_pct": ("num", -99, 500),
    "zona_precio_c": ("num", 0, 99), "zona_segundos": ("num", 0, 900), "zona_distancia_c": ("num", 0, 99),   # v2.2.5: trailing de zona
    "ventaja_min": ("num", 0, 1), "salida_tiempo": ("bool", 0, 1),
    "reentrada": ("bool", 0, 1), "reentrada_seg_min": ("num", 0, 900),
    "aviso_sonido": ("bool", 0, 1),   # v2.2.17: aviso sonoro de entrada por estrategia (lo usa el panel; el motor no lo lee)
    "aviso_vibracion": ("bool", 0, 1),   # v2.2.33: aviso con vibracion de entrada por estrategia (lo usa el panel via la Vibration API; el motor no lo lee)
    "escalones": ("lista", 1, 99), "horas_excluidas": ("horas", 0, 24),
    "trailing_inicio_c": ("num", 0, 99), "trailing_paso_c": ("num", 0, 99), "trailing_dist_c": ("num", 0, 99),
    "trailing_inicio_pct": ("num", 0, 500), "trailing_paso_pct": ("num", 0, 500), "trailing_dist_pct": ("num", 0, 99),
    "ventana_seg": ("num", 1, 300), "caida_min": ("num", 1, 99), "mov_min": ("num", 0, 1), "salida_seg": ("num", 1, 120), "giro_min": ("num", 0, 1),
}


def _param(clave, v):
    tipo, lo, hi = PARAMS[clave]
    if tipo == "bool":
        return bool(v)
    if v in (None, "", "-"):
        return None
    if tipo == "num":
        x = _num(v, lo, hi)
        return round(float(v), 4) if hi <= 1 else x
    if tipo == "lista":
        xs = [_num(x.strip(), lo, hi) for x in str(v).replace(";", ",").split(",") if x.strip()]
        return sorted(xs) or None
    if tipo == "horas":   # "9-15, 20-22"
        out = []
        for par in str(v).split(","):
            if not par.strip():
                continue
            a, b = par.split("-")
            out.append([int(_num(a.strip(), 0, 24)), int(_num(b.strip(), 0, 24))])
        return out or None


def aplicar_a_abiertas(s):
    """Las salidas nuevas tambien se aplican a las operaciones de papel ya abiertas
    de esa estrategia: se recalculan desde el precio de entrada de cada posicion
    con la misma conversion de siempre (real.niveles_salida, v2.2.4). Esto ademas
    le pone los niveles resueltos a las posiciones abiertas con versiones
    anteriores la primera vez que se guardan ajustes."""
    if BOT is None:
        return 0
    n = 0
    with LOCK:
        for pos in BOT.positions.values():
            if pos["estrategia"] != s["id"] or pos.get("esperando_resultado"):
                continue
            sal = salidas_posicion(s, pos["entrada"])
            pos["meta"], pos["stop"], pos["stop_c"] = sal["meta"], sal["stop"], sal["stop_c"]
            pos["vender"], pos["stop_max_c"] = sal["vender"], sal["stop_max_c"]
            pos["candado"], pos["candado_piso"] = sal["candado"], sal["candado_piso"]
            pos["niveles"], pos["dist"] = sal["niveles"], sal["dist"]
            zp = zona_posicion(s)   # v2.2.5: el trailing de zona tambien se refresca al guardar
            for k in ("zona_precio", "zona_segundos", "zona_distancia"):
                if k in zp:
                    pos[k] = zp[k]
                else:
                    pos.pop(k, None)
            n += 1
        if n:
            BOT._save_state()
    return n


def modelos_real(mk):
    """Estrategias con dinero real en un mercado (varias a la vez desde 16 dic 2026)."""
    ls = mk.get("modelos_real")
    if ls is None:
        ls = [mk["modelo_real"]] if mk.get("modelo_real") else []
    return [x for x in ls if x]


def sincronizar_real(cfg):
    """Dinero real por mercado: cada mercado elige uno o varios modelos (o ninguno). La lista global sale de ahi."""
    ms = cfg.get("mercados") or []
    ids = {s["id"] for s in cfg.get("estrategias", [])}
    for mk in ms:
        ls = list(dict.fromkeys(x for x in modelos_real(mk) if x in ids))
        mk["modelos_real"] = ls
        mk["modelo_real"] = ls[0] if ls else None     # el primero, para lo que todavia mira uno solo
        mk["real"] = bool(ls)
    rc = cfg.setdefault("real", {})
    rc["estrategias"] = list(dict.fromkeys(x for mk in ms for x in mk["modelos_real"]))


def migrar_modelo_real():
    try:
        cfg = load_cfg()
        hechos = cfg.setdefault("cambios_aplicados", [])
        if "modelo_por_mercado" in hechos or not cfg.get("mercados"):
            if cfg.get("mercados"):
                antes = json.dumps(cfg, sort_keys=True)
                sincronizar_real(cfg)       # si se borro el modelo de un mercado, ese mercado queda sin dinero real
                if json.dumps(cfg, sort_keys=True) != antes:
                    guardar_seguro(CFG_PATH, json.dumps(cfg, indent=2, ensure_ascii=False))
            return
        prev = (cfg.get("real") or {}).get("estrategias") or []
        for mk in cfg["mercados"]:
            mk["modelo_real"] = prev[0] if (mk["id"] == "btc" and prev) else None
        sincronizar_real(cfg)
        hechos.append("modelo_por_mercado")
        guardar_seguro(CFG_PATH, json.dumps(cfg, indent=2, ensure_ascii=False))
        log("Dinero real: ahora cada mercado elige su propio modelo")
    except Exception as e:
        log(f"No pude migrar el modelo por mercado ({e})")


def gestionar_estrategias(body):
    """Crear (copiando una existente) o borrar estrategias desde el panel."""
    import re
    with SAVE_LOCK:
        try:
            cfg = load_cfg()
            ests = cfg.setdefault("estrategias", [])
            acc = body.get("accion")
            if acc == "crear":
                base = next((e for e in ests if e["id"] == body.get("base")), None)
                if not base:
                    raise ValueError("elige la estrategia que quieres copiar")
                nums = [int(m.group(1)) for e in ests for m in [re.match(r"E-?(\d+)", e.get("nombre", ""))] if m]
                n = max(nums or [0]) + 1
                corto = base.get("nombre", base["id"]).split(" \u00b7 ")[0]
                txt = str(body.get("nombre") or "").strip()[:60] or ("copia de " + corto)
                nueva = json.loads(json.dumps(base))
                nueva.update({"id": "e%d_%d" % (n, int(time.time())), "nombre": "E-%d %s" % (n, txt),
                              "descripcion": "Creada desde el panel copiando " + corto + ". Cambia sus parametros en Mas parametros.",
                              "activa": True})
                ests.append(nueva)
                msg = f"{nueva['nombre']} creada (encendida en papel)"
            elif acc == "borrar":
                sid = str(body.get("id") or "")
                s = next((e for e in ests if e["id"] == sid), None)
                if not s:
                    raise ValueError("esa estrategia no existe")
                if BOT and (any(p["estrategia"] == sid for p in BOT.positions.values())
                            or any(p["estrategia"] == sid for p in BOT.real.positions.values())):
                    raise ValueError("tiene una operacion abierta; espera a que cierre")
                ests[:] = [e for e in ests if e["id"] != sid]
                ret = cfg.setdefault("estrategias_retiradas", [])
                if sid not in ret:
                    ret.append(sid)   # para que no vuelva sola
                sincronizar_real(cfg)
                msg = f"{s.get('nombre', sid)} borrada (su historial se queda)"
            else:
                raise ValueError("accion no valida")
            guardar_seguro(CFG_PATH, json.dumps(cfg, indent=2, ensure_ascii=False))
            if BOT:
                BOT.cfg = cfg
                BOT.real.update_cfg(cfg)
            log("Estrategias: " + msg)
            return {"ok": True, "mensaje": msg}
        except (ValueError, TypeError) as e:
            return {"ok": False, "error": str(e)}


def guardar_ajustes(body):
    """Guarda en config.json lo que se cambia desde el panel."""
    with SAVE_LOCK:
        try:
            cfg = load_cfg()
            by_id = {s["id"]: s for s in cfg.get("estrategias", [])}
            for e in body.get("estrategias", []):
                s = by_id.get(e.get("id"))
                if not s:
                    continue
                s["activa"] = bool(e.get("activa"))
                nom = str(e.get("nombre") or "").strip()[:80]
                if nom and nom != s.get("nombre"):
                    s["nombre"], s["nombre_propio"] = nom, True
                s["monto"] = _num(e.get("monto"), 1, 10000, allow_none=True) or s.get("monto") or 10
                # 0 o vacio = sin meta / sin stop
                s["meta_pct"] = _num(e.get("meta_pct"), 0, 500, allow_none=True) or None
                s["stop_pct"] = _num(e.get("stop_pct"), 0, 99, allow_none=True) or None
                if "max_por_dia" in e:
                    s["max_por_dia"] = _num(e.get("max_por_dia"), 1, 100000, allow_none=True)
                pr = e.get("params")
                if isinstance(pr, dict):
                    for k, val in pr.items():
                        if k not in PARAMS:
                            continue
                        try:
                            x = _param(k, val)
                        except (ValueError, TypeError) as err:
                            raise ValueError(f"{s.get('nombre', s['id']).split(' · ')[0]}: {k} {err}")
                        if k.startswith("trailing_"):
                            tr = dict(s.get("trailing") or {})
                            tr[{"trailing_inicio_c": "inicio_c", "trailing_paso_c": "paso_c", "trailing_dist_c": "distancia_c",
                                "trailing_inicio_pct": "inicio_pct", "trailing_paso_pct": "paso_pct", "trailing_dist_pct": "distancia_pct"}[k]] = x
                            tr = {a: b for a, b in tr.items() if b is not None}
                            s["trailing"] = tr if (tr.get("inicio_c") or tr.get("inicio_pct")) else None
                        elif x is None:
                            s.pop(k, None)
                        else:
                            s[k] = x
                    if s.get("precio_min") and s.get("precio_max") and s["precio_min"] > s["precio_max"]:
                        raise ValueError(f"{s['id']}: precio mínimo mayor que el máximo")
                    if s.get("seg_min") is not None and s.get("seg_max") is not None and s["seg_min"] > s["seg_max"]:
                        raise ValueError(f"{s['id']}: segundos mínimos mayores que los máximos")
            if "bankroll" in body:   # cuenta simulada de papel, se cambia desde el panel (Francisco, 17 dic 2026)
                cfg["bankroll"] = _num(body.get("bankroll"), 1, 100000000, allow_none=True) or cfg.get("bankroll", 500)
            ub = body.get("actualizaciones")
            if isinstance(ub, dict):
                uc = cfg.setdefault("actualizaciones", {})
                uc["activado"] = bool(ub.get("activado", True))
                tok = str(ub.get("token") or "").strip()
                if tok == "-":
                    uc["token"] = ""
                elif tok:
                    uc["token"] = tok
                BOT.upd.update_cfg(cfg)
            rb = body.get("real")
            if isinstance(rb, dict):
                rc = cfg.setdefault("real", {})
                sincronizar_real(cfg)   # el modelo de dinero real se elige en cada mercado
                # vacio = deja el valor que ya tenia (asi un campo vacio no impide apagar nada)
                rc["monto_por_operacion"] = _num(rb.get("monto_por_operacion"), 1, 10000, allow_none=True) or rc.get("monto_por_operacion") or 5
                # 0 = sin limite (Francisco, 15 dic 2026); vacio = deja el valor que ya tenia
                mx = rb.get("max_operaciones_dia")
                if str(mx).strip() in ("0", "0.0"):
                    rc["max_operaciones_dia"] = 0
                else:
                    rc["max_operaciones_dia"] = int(_num(mx, 1, 100000, allow_none=True) or rc.get("max_operaciones_dia") or 6)
                pd = rb.get("perdida_max_dia")
                if str(pd).strip() in ("0", "0.0"):
                    rc["perdida_max_dia"] = 0
                else:
                    rc["perdida_max_dia"] = _num(pd, 1, 1000000, allow_none=True) or rc.get("perdida_max_dia") or 20
                rc["activado"] = bool(rb.get("activado"))
                if rb.get("llave_id"):
                    rc["llave_id"] = str(rb["llave_id"]).strip()
                pem = (rb.get("llave_pem") or "").strip()
                if pem:
                    if "-----BEGIN" not in pem or "PRIVATE KEY-----" not in pem:
                        raise ValueError("la llave privada no tiene el formato correcto (-----BEGIN ... PRIVATE KEY-----)")
                    with open(os.path.join(BASE, rc.get("archivo_llave", "kalshi_llave.pem")), "w", encoding="utf-8") as f:
                        f.write(pem + "\n")
                    BOT.real.key = None
                if rc["activado"] and not (rc.get("llave_id") and os.path.exists(
                        os.path.join(BASE, rc.get("archivo_llave", "kalshi_llave.pem")))):
                    raise ValueError("para encender el modo real primero pon tu Key ID y tu llave privada")
            guardar_seguro(CFG_PATH, json.dumps(cfg, indent=2, ensure_ascii=False))
            BOT.real.update_cfg(cfg)
            BOT.cfg = cfg
            abiertas = sum(aplicar_a_abiertas(s) for s in cfg.get("estrategias", []))
            log("Ajustes guardados desde el panel")
            return {"ok": True, "abiertas_actualizadas": abiertas}
        except (ValueError, TypeError) as e:
            return {"ok": False, "error": str(e)}


def guardar_mercados(body):
    """Encender, apagar, agregar o quitar mercados de prueba desde el panel."""
    import re
    with SAVE_LOCK:
        try:
            cfg = load_cfg()
            ms = cfg.get("mercados") or [dict(m) for m in MERCADOS_DEF]
            cfg["mercados"] = ms
            acc = body.get("accion")
            ids = [str(x) for x in (body.get("ids") or [])]
            if acc in ("encender", "apagar"):
                n = 0
                for mk in ms:
                    if mk["id"] in ids:
                        mk["activo"] = acc == "encender"
                        n += 1
                if not n:
                    raise ValueError("no elegiste ningun mercado")
                msg = f"{n} mercado(s) {'encendido(s)' if acc == 'encender' else 'apagado(s)'}"
            elif acc == "agregar":
                m = body.get("mercado") or {}
                nombre = str(m.get("nombre") or "").strip()[:24]
                serie = str(m.get("serie") or "").strip().upper()
                spot = str(m.get("spot") or "").strip().upper() or None
                if not nombre:
                    raise ValueError("ponle un nombre")
                if not re.fullmatch(r"KX[A-Z0-9]{2,30}", serie):
                    raise ValueError("la serie de Kalshi va como KXGOLD15M")
                if spot and not re.fullmatch(r"[A-Z0-9]{2,10}-[A-Z]{2,5}", spot):
                    raise ValueError("el par de referencia va como ETH-USD (o dejalo vacio)")
                if any(x["serie"] == serie for x in ms):
                    raise ValueError("ese mercado ya esta en la lista")
                base = re.sub(r"[^a-z0-9]", "", serie.lower().replace("kx", "").replace("15m", "")) or "m"
                mid, k = base, 2
                while any(x["id"] == mid for x in ms):
                    mid, k = f"{base}{k}", k + 1
                ms.append({"id": mid, "nombre": nombre, "serie": serie, "spot": spot, "activo": False, "real": False})
                msg = f"{nombre} agregado (apagado)"
            elif acc == "modelo_real":
                mid = str(body.get("id") or "")
                mk = next((x for x in ms if x["id"] == mid), None)
                if not mk:
                    raise ValueError("ese mercado no existe")
                est = {s["id"]: s for s in cfg.get("estrategias", [])}
                if isinstance(body.get("modelos"), list):      # varias estrategias a la vez (16 dic 2026)
                    mods = [str(x) for x in body["modelos"] if x]
                else:
                    mods = [str(body.get("modelo"))] if body.get("modelo") else []
                mods = list(dict.fromkeys(mods))
                for mod in mods:
                    if mod not in est:
                        raise ValueError("ese modelo no existe")
                quitados = set(modelos_real(mk)) - set(mods)
                if BOT and any(p.get("ticker", "").split("-")[0] == mk["serie"] and p.get("estrategia") in quitados
                               for p in BOT.real.positions.values()):
                    raise ValueError(f"{mk['nombre']}: esa estrategia tiene una operacion REAL abierta; espera a que cierre para quitarla")
                mk["modelos_real"] = mods
                for mod in mods:
                    est[mod]["activa"] = True     # el modelo tiene que estar corriendo para dar senales
                sincronizar_real(cfg)
                BOT.real.update_cfg(cfg)
                nms = ", ".join(est[m].get("nombre", m).split(" \u00b7 ")[0] for m in mods)
                msg = f"{mk['nombre']}: dinero real con {nms}" if mods else f"{mk['nombre']}: sin dinero real"
            elif acc == "quitar":
                if "btc" in ids:
                    raise ValueError("Bitcoin no se puede quitar")
                if any(p.get("mercado") in ids for p in BOT.positions.values()):
                    raise ValueError("ese mercado tiene una operacion abierta; espera a que cierre")
                antes = len(ms)
                ms[:] = [x for x in ms if x["id"] not in ids]
                msg = f"{antes - len(ms)} mercado(s) quitado(s)"
            else:
                raise ValueError("accion no valida")
            guardar_seguro(CFG_PATH, json.dumps(cfg, indent=2, ensure_ascii=False))
            log("Mercados: " + msg)
            return {"ok": True, "mensaje": msg}
        except (ValueError, TypeError) as e:
            return {"ok": False, "error": str(e)}


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def _send(self, code, body, ctype):
        data = body.encode("utf-8") if isinstance(body, str) else body
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def do_GET(self):
        if self.path.startswith("/api/historial"):
            with LOCK:
                data = json.dumps([{k: v for k, v in c.items() if k != "ruta"} for c in BOT.closed])
            self._send(200, data, "application/json; charset=utf-8")
        elif self.path.startswith("/api/archivo"):
            try:
                with open(ARCHIVO_VIEJO, encoding="utf-8") as f:
                    data = f.read()
            except Exception:
                data = "[]"
            self._send(200, data, "application/json; charset=utf-8")
        elif self.path.startswith("/api/graficas"):
            with LOCK:
                data = json.dumps({k: list(v) for k, v in BOT.graf.items()})
            self._send(200, data, "application/json; charset=utf-8")
        elif self.path.startswith("/api/estado"):
            self._send(200, json.dumps(BOT.snapshot()), "application/json; charset=utf-8")
        elif self.path in ("/", "/index.html"):
            with open(os.path.join(BASE, "panel.html"), encoding="utf-8") as f:
                self._send(200, f.read(), "text/html; charset=utf-8")
        else:
            self._send(404, "no encontrado", "text/plain; charset=utf-8")

    def do_POST(self):
        r = BOT.real
        if self.path == "/api/parar":
            r.parar()
            out = {"ok": True}
        elif self.path == "/api/reanudar":
            r.reanudar()
            out = {"ok": True}
        elif self.path == "/api/probar":
            out = r.probar_conexion()
        elif self.path == "/api/actualizar":
            out = BOT.upd.revisar(instalar=True)
        elif self.path in ("/api/ajustes", "/api/cerrar", "/api/mercados", "/api/reset", "/api/estrategias", "/api/stop"):
            try:
                n = int(self.headers.get("Content-Length") or 0)
                body = json.loads(self.rfile.read(n).decode("utf-8") or "{}")
            except Exception:
                body = None
            if not isinstance(body, dict):
                out = {"ok": False, "error": "datos invalidos"}
            elif self.path == "/api/ajustes":
                out = guardar_ajustes(body)
            elif self.path == "/api/mercados":
                out = guardar_mercados(body)
            elif self.path == "/api/estrategias":
                out = gestionar_estrategias(body)
            elif self.path == "/api/stop":
                out = (r.poner_stop if body.get("tipo") == "real" else BOT.poner_stop)(str(body.get("id")), body.get("stop"))
            elif self.path == "/api/reset":
                out = BOT.reset(str(body.get("alcance") or ""), body.get("id"))
            elif body.get("tipo") == "real":
                out = r.cerrar_manual(str(body.get("id")))
            else:
                out = BOT.cerrar_manual(str(body.get("id")))
        else:
            self._send(404, "no encontrado", "text/plain; charset=utf-8")
            return
        self._send(200, json.dumps(out), "application/json; charset=utf-8")


def main():
    global BOT
    BOT = PaperBot()
    threading.Thread(target=BOT.run, daemon=True).start()
    cfg = BOT.cfg
    host, port = cfg.get("host", "127.0.0.1"), int(cfg.get("puerto", 8080))
    srv = ThreadingHTTPServer((host, port), Handler)
    mantener_despierta()
    threading.Thread(target=asegurar_arranque_windows, daemon=True).start()
    url = f"http://localhost:{port}"
    log(f"Panel en {url}  (cierra esta ventana para detener el bot)")
    if host in ("127.0.0.1", "localhost") and "--sin-navegador" not in sys.argv:
        threading.Timer(1.5, lambda: webbrowser.open(url)).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        log("Detenido.")


if __name__ == "__main__":
    main()
