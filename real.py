# -*- coding: utf-8 -*-
"""
Modo REAL (dinero de verdad) para el bot Kalshi BTC 15 min.
APAGADO por defecto. Solo opera si en config.json:  "real": {"activado": true, ...}
y existen tus llaves de API de Kalshi.

Que hace cuando esta encendido:
  1. Cuando una estrategia elegida da senal, compra al precio de venta (orden limite
     "immediate_or_cancel": si no se llena al instante, se cancela y no compra nada).
  2. En cuanto se llena, deja puesta en Kalshi una orden de VENTA a la meta (+10%).
     Esa orden queda en Kalshi: se ejecuta sola aunque tu PC se apague.
  3. Sin stop loss: si no llega a la meta, se espera el resultado de la ventana.
Limites: monto por operacion, maximo de operaciones al dia, perdida maxima del dia
y el boton PARAR TODO del panel (detiene compras nuevas; las ventas a la meta siguen puestas).

v2.2.0 (auditoria + ruta real preparada, sin activar):
  - El P&L real descuenta SIEMPRE las comisiones de Kalshi (misma formula que el papel).
  - El estado se guarda con candado entre hilos (tmp + os.replace con reintentos): el archivo
    nunca queda corrupto aunque el panel y el bucle escriban a la vez.
  - Al arrancar, la primera lectura buena de saldo dispara una RECONCILIACION contra Kalshi:
    posiciones y ordenes vivas de Kalshi mandan sobre el estado local; cada diferencia queda
    en el log, en el estado y en snapshot()["reconciliacion"].
  - Si una posicion con meta se queda sin su orden de venta en Kalshi, el bot la detecta:
    adopta la orden si ya existe, la repone si falta, y deja la alerta visible
    (sin_venta_meta en la posicion y en snapshot()["alertas"]; el panel ya la muestra).
  - RIESGO de los stops: se vigilan LOCALMENTE cada segundo, asi que solo protegen con la PC
    encendida y el bot corriendo. La venta a la meta si descansa en Kalshi y se ejecuta aunque
    la PC se apague.
"""
import base64
import csv
import datetime as dt
import json
import math
import os
import threading
import time
import urllib.error
import urllib.request
import uuid

HOST = "https://api.elections.kalshi.com"
PREFIX = "/trade-api/v2"


def fee_kalshi(contratos, precio_c):
    """Comision de Kalshi por un llenado, en dolares: redondeo hacia arriba de
    0.07 * C * P * (1-P), con P = precio/100. La MISMA formula que fee() en bot.py (v2.2.0)."""
    p = precio_c / 100.0
    return math.ceil(0.07 * contratos * p * (1 - p) * 100 - 1e-9) / 100.0


def niveles_salida(s, entrada):
    """v2.2.4 — resuelve TODAS las salidas de una estrategia a centavos, UNA sola vez,
    desde el precio de entrada real de la posicion. Es la UNICA conversion %->centavos
    del bot: la usa el camino de papel (bot.py la importa) y el de dinero real (este
    archivo), asi que papel y real ven exactamente los mismos niveles — la grafica
    del panel dibuja estos numeros y el motor vende con estos numeros.

    Semantica del % (la misma que meta_pct y stop_pct tienen desde siempre):
    % DEL PRECIO DE ENTRADA. Entrada 80c y +10% = nivel 88c; -25% = nivel 60c.
    No es % del monto ni de los contratos: es el precio movido ese % desde la entrada.

    Precedencia UNICA en cada salida con dos formas: si el campo % tiene valor,
    manda el %; si esta vacio, manda el campo en centavos; si ambos estan vacios,
    esa salida no existe. (Hasta 2.2.3, en la meta y el stop fijo mandaban los
    centavos cuando estaban las dos formas; ninguna estrategia guardada trae las
    dos formas de una misma salida, asi que el cambio no mueve ninguna estrategia.)

    Devuelve un dict:
      meta / stop: nivel en centavos (float) o None. meta_fuente / stop_fuente:
        "pct", "c" o None — de que forma salio el nivel (real.py conserva su
        redondeo entero historico cuando la forma que manda es la de centavos).
      vender: nivel de la venta automatica; 99 si la estrategia no trae ninguna
        de las dos claves (la regla de siempre: vender solo en el tope), None si
        la clave en centavos esta puesta en None (venta automatica apagada).
      stop_max_c: distancia en centavos bajo el maximo alcanzado, o None.
      candado / candado_piso: nivel tope y nivel de vuelta del candado, o None;
        el piso resuelto es la entrada misma si el candado no trae piso.
      niveles: precios del stop que sube (escalones + trailing), ya en centavos.
      dist: distancia en centavos bajo el nivel alcanzado (0 si no hay).
    Los escalones NO tienen forma en %: son una escalera de precios absolutos."""
    e = entrada
    out = {"meta": None, "meta_fuente": None, "stop": None, "stop_fuente": None,
           "vender": None, "stop_max_c": None, "candado": None, "candado_piso": None,
           "niveles": [], "dist": 0.0}
    mp = s.get("meta_pct")
    if mp:
        out["meta"], out["meta_fuente"] = min(e * (1 + mp / 100.0), 99.0), "pct"
    elif s.get("meta_c"):
        out["meta"], out["meta_fuente"] = min(e + s["meta_c"], 99.0), "c"
    sp = s.get("stop_pct")
    if sp:
        out["stop"], out["stop_fuente"] = max(e * (1 - sp / 100.0), 1.0), "pct"
    elif s.get("stop_c"):
        out["stop"], out["stop_fuente"] = max(e - s["stop_c"], 1.0), "c"
    if s.get("vender_pct"):
        out["vender"] = min(e * (1 + s["vender_pct"] / 100.0), 99.0)
    elif "vender_en_c" in s:
        vc = s.get("vender_en_c")
        out["vender"] = vc if vc else None
    else:
        out["vender"] = 99
    if s.get("stop_desde_max_pct"):
        out["stop_max_c"] = e * float(s["stop_desde_max_pct"]) / 100.0
    elif s.get("stop_desde_max_c"):
        out["stop_max_c"] = float(s["stop_desde_max_c"])
    if s.get("candado_pct"):
        out["candado"] = min(e * (1 + s["candado_pct"] / 100.0), 99.0)
    elif s.get("candado"):
        out["candado"] = s["candado"]
    if out["candado"] is not None:
        if s.get("candado_piso_pct") is not None:
            out["candado_piso"] = e * (1 + s["candado_piso_pct"] / 100.0)
        elif s.get("candado_piso"):
            out["candado_piso"] = s["candado_piso"]
        else:
            out["candado_piso"] = e
    niv = [float(x) for x in (s.get("escalones") or [])]
    tr = s.get("trailing") or {}
    if tr.get("inicio_pct") is not None:
        ini, paso = tr["inicio_pct"], tr.get("paso_pct", 5)
        k = 0
        while k < 100:
            v = e * (1 + (ini + k * paso) / 100.0)
            if v > 99:
                break
            niv.append(round(v, 2))
            k += 1
    elif tr.get("inicio_c") is not None:
        k = 0
        while k < 100:
            v = e + tr["inicio_c"] + k * tr.get("paso_c", 5)
            if v > 99:
                break
            niv.append(round(v, 2))
            k += 1
    elif tr:
        # trailing sin nivel de inicio (solo distancia, p.ej.): el comportamiento
        # de siempre (niveles_stop en bot.py <=2.2.3) era la rama en % con 20/5.
        ini, paso = tr.get("inicio_pct", 20), tr.get("paso_pct", 5)
        k = 0
        while k < 100:
            v = e * (1 + (ini + k * paso) / 100.0)
            if v > 99:
                break
            niv.append(round(v, 2))
            k += 1
    out["niveles"] = sorted(set(niv))
    if tr.get("distancia_pct") is not None:
        out["dist"] = e * float(tr["distancia_pct"]) / 100.0
    elif tr.get("distancia_c"):
        out["dist"] = float(tr["distancia_c"])
    return out


class RealTrader:
    def __init__(self, base, data, log, today_et, now_utc, parse_time):
        self.base, self.data, self.log = base, data, log
        self.today_et, self.now_utc, self.parse_time = today_et, now_utc, parse_time
        self.state_path = os.path.join(data, "real_estado.json")
        self.stop_path = os.path.join(data, "PARADO.txt")
        self.csv_path = os.path.join(data, "operaciones_reales.csv")
        self.cfg = {}
        self.key = None
        self.key_error = None
        self.balance = None
        self.valor_posiciones = None
        self.last_check = None
        self.errors = []
        self.positions = {}
        self.closed = []
        self.saldo_inicio = None          # saldo al arrancar esta sesion
        self.sesion_inicio = now_utc().isoformat()
        self._last_balance = 0
        self._last_sell_try = {}
        self.bids = {}                    # ticker -> {"yes": bid, "no": bid}
        self._save_lock = threading.Lock()        # v2.2.0: _save() atomico entre hilos
        self._last_meta_retry = {}                # v2.2.0: reposicion de ventas a la meta (1/min)
        self._reconciliado = False                # v2.2.0: reconciliacion al arrancar, una vez
        self.ultima_reconciliacion = None         # v2.2.0: {"cuando": ..., "diferencias": [...]}
        self._migrar_archivos_legado()
        self._load()

    def _migrar_archivos_legado(self):
        """v2.2.0 (auditoria): los archivos del lado real viven DENTRO de datos/. Si una version
        anterior los dejo en la carpeta base del bot, se mueven aqui para que la reconciliacion
        y las copias de datos/ los incluyan siempre."""
        for nombre, destino in (("real_estado.json", self.state_path),
                                ("operaciones_reales.csv", self.csv_path)):
            viejo = os.path.join(self.base, nombre)
            if not os.path.exists(viejo) or os.path.abspath(viejo) == os.path.abspath(destino):
                continue
            try:
                if not os.path.exists(destino):
                    os.replace(viejo, destino)
                elif nombre.endswith(".csv"):
                    with open(viejo, encoding="utf-8") as f:
                        lineas = f.read().splitlines()
                    with open(destino, "a", encoding="utf-8") as f:
                        f.write("\n".join(lineas[1:]) + ("\n" if len(lineas) > 1 else ""))
                    os.remove(viejo)
                self.log(f"REAL: movi {nombre} de la carpeta base a datos/ (v2.2.0)")
            except Exception as e:
                self.log(f"REAL: no pude mover {nombre} a datos/: {e}")

    # ---------------------------------------------------------------- config
    def update_cfg(self, full_cfg):
        self.cfg = full_cfg.get("real", {}) or {}

    @property
    def activado(self):
        return bool(self.cfg.get("activado"))

    @property
    def parado(self):
        return os.path.exists(self.stop_path)

    def parar(self):
        with open(self.stop_path, "w", encoding="utf-8") as f:
            f.write(f"Parado desde el panel {dt.datetime.now():%Y-%m-%d %H:%M:%S}\n")
        self.log("REAL: PARAR TODO activado. No habra compras nuevas.")

    def reanudar(self):
        if os.path.exists(self.stop_path):
            os.remove(self.stop_path)
        self.log("REAL: reanudado.")

    def _err(self, msg):
        self.errors = (self.errors + [f"{dt.datetime.now():%H:%M:%S} {msg}"])[-8:]
        self.log("REAL: " + msg)

    # ---------------------------------------------------------------- llaves
    def _load_key(self):
        if self.key is not None:
            return True
        path = os.path.join(self.base, self.cfg.get("archivo_llave", "kalshi_llave.pem"))
        if not self.cfg.get("llave_id"):
            self.key_error = "Falta llave_id en config.json"
            return False
        if not os.path.exists(path):
            self.key_error = f"No encuentro el archivo de llave: {os.path.basename(path)}"
            return False
        try:
            from cryptography.hazmat.primitives import serialization
            with open(path, "rb") as f:
                self.key = serialization.load_pem_private_key(f.read(), password=None)
            self.key_error = None
            return True
        except ImportError:
            self.key_error = "Falta el paquete 'cryptography' (el instalador lo pone solo)"
        except Exception as e:
            self.key_error = f"Llave invalida: {e}"
        return False

    def _headers(self, method, path):
        from cryptography.hazmat.primitives import hashes
        from cryptography.hazmat.primitives.asymmetric import padding
        ts = str(int(time.time() * 1000))
        msg = (ts + method + path.split("?")[0]).encode()
        try:
            from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
        except ImportError:
            Ed25519PrivateKey = None
        if Ed25519PrivateKey is not None and isinstance(self.key, Ed25519PrivateKey):
            sig = self.key.sign(msg)  # llave Ed25519 de Kalshi: firma directa, sin hash aparte
        else:
            sig = self.key.sign(msg, padding.PSS(mgf=padding.MGF1(hashes.SHA256()),
                                                 salt_length=padding.PSS.DIGEST_LENGTH), hashes.SHA256())
        return {"KALSHI-ACCESS-KEY": self.cfg["llave_id"], "KALSHI-ACCESS-TIMESTAMP": ts,
                "KALSHI-ACCESS-SIGNATURE": base64.b64encode(sig).decode(),
                "Content-Type": "application/json", "Accept": "application/json",
                "User-Agent": "kalshi-bot-francisco/1.0"}

    def api(self, method, endpoint, body=None):
        if not self._load_key():
            raise RuntimeError(self.key_error)
        path = PREFIX + endpoint
        data = json.dumps(body).encode() if body is not None else None
        req = urllib.request.Request(HOST + path, data=data, method=method, headers=self._headers(method, path))
        try:
            with urllib.request.urlopen(req, timeout=8) as r:
                txt = r.read().decode("utf-8")
                return json.loads(txt) if txt else {}
        except urllib.error.HTTPError as e:
            detail = e.read().decode("utf-8", "replace")[:300]
            raise RuntimeError(f"Kalshi HTTP {e.code}: {detail}")

    # ------------------------------------------------------- prueba conexion
    def refrescar_saldo(self, cada=15):
        """Lee el saldo de Kalshi cada 'cada' segundos si las llaves estan puestas."""
        if time.time() - self._last_balance < cada:
            return
        self._last_balance = time.time()
        if not self.cfg.get("llave_id"):
            return
        try:
            d = self.api("GET", "/portfolio/balance")
            self.balance = d.get("balance", 0) / 100.0
            pv = d.get("portfolio_value")
            self.valor_posiciones = pv / 100.0 if isinstance(pv, (int, float)) else None
            self.last_check = self.now_utc().isoformat()
            if self.saldo_inicio is None:
                self.saldo_inicio = self.balance + (self.valor_posiciones or 0)
            if not self._reconciliado:      # v2.2.0: reconciliacion al arrancar, una vez por sesion
                self._reconciliado = True
                try:
                    self.reconciliar()
                except Exception as e:
                    self._err(f"reconciliacion: {e}")
        except Exception as e:
            self._err(f"saldo: {e}")

    def probar_conexion(self):
        """Solo lee el saldo. No compra nada."""
        try:
            d = self.api("GET", "/portfolio/balance")
            self.balance = d.get("balance", 0) / 100.0
            self.last_check = self.now_utc().isoformat()
            self._last_balance = time.time()
            if self.saldo_inicio is None:
                self.saldo_inicio = self.balance
            return {"ok": True, "saldo": self.balance}
        except Exception as e:
            self._err(f"Prueba de conexion fallo: {e}")
            return {"ok": False, "error": str(e)}

    # ---------------------------------------------------------------- reglas
    def _today_closed(self):
        d = self.today_et()
        return [c for c in self.closed if c["dia"] == d]

    def puede_operar(self, estrategia_id):
        if not self.activado:
            return False, "modo real apagado"
        if self.parado:
            return False, "PARAR TODO activo"
        if estrategia_id not in self.cfg.get("estrategias", []):
            return False, "estrategia no elegida para dinero real"
        d = self.today_et()
        n = len(self._today_closed()) + sum(1 for p in self.positions.values() if p["dia"] == d)
        lim = self.cfg.get("max_operaciones_dia", 6)
        if lim and n >= lim:  # 0 = sin limite
            return False, "llego al maximo de operaciones del dia"
        pnl = sum(c["pnl"] for c in self._today_closed())
        riesgo_abierto = sum(p["costo"] for p in self.positions.values())
        perd = self.cfg.get("perdida_max_dia", 20)
        if perd and pnl - riesgo_abierto <= -abs(perd):  # 0 = sin limite
            return False, "llego a la perdida maxima del dia"
        return True, ""

    # ---------------------------------------------------------------- entrar
    def entrar(self, estrategia, ticker, side, ask_c, close_time):
        ok, why = self.puede_operar(estrategia["id"])
        if not ok:
            return
        serie = ticker.split("-")[0]
        if any(p["estrategia"] == estrategia["id"] and p["ticker"].split("-")[0] == serie for p in self.positions.values()):
            return  # una operacion real activa por modelo y por mercado a la vez
        price = int(round(ask_c))
        monto = float(self.cfg.get("monto_por_operacion", 5))
        count = int(monto // (price / 100.0))
        if count < 1 or not (1 <= price <= 99):
            return
        body = {"ticker": ticker, "action": "buy", "side": side, "count": count, "type": "limit",
                "time_in_force": "immediate_or_cancel", "client_order_id": str(uuid.uuid4()),
                f"{side}_price": price}
        try:
            order = self.api("POST", "/portfolio/orders", body).get("order", {})
        except Exception as e:
            self._err(f"Compra fallo {ticker}: {e}")
            return
        filled = self._filled(order, count)
        if filled <= 0:
            self.log(f"REAL: compra {ticker} no se lleno al instante; no se compro nada")
            return
        pos = {"id": order.get("order_id", str(uuid.uuid4())), "estrategia": estrategia["id"],
               "nombre": estrategia.get("nombre", estrategia["id"]), "ticker": ticker, "ruta": [], "bid": None,
               "lado": side, "entrada": price, "contratos": filled, "costo": round(filled * price / 100.0, 2),
               "meta": None, "stop": None, "orden_venta": None, "vendidos_meta": 0, "ventas": [],
               "dia": self.today_et(),
               "abierta": self.now_utc().isoformat(), "cierre_mercado": close_time.isoformat()}
        self.log(f"REAL: COMPRA {ticker} {side.upper()} {filled} @ {price}c")
        # v2.2.4: TODAS las salidas salen de niveles_salida() — la misma conversion
        # que usa el papel (vive en este archivo y bot.py la importa) — calculadas
        # una sola vez desde el precio de entrada real. Cuando la forma que manda
        # es la de centavos se conserva el redondeo entero historico de este camino
        # (int() sobre el campo en centavos), identico a <=2.2.3; cuando manda el
        # %, el nivel resuelto se redondea como siempre se hizo con meta_pct/stop_pct.
        niv = niveles_salida(estrategia, price)
        if niv["stop"] is not None:
            if niv["stop_fuente"] == "c":  # E10: stop a X centavos bajo la entrada
                pos["stop"] = max(price - int(estrategia["stop_c"]), 1)
            else:
                pos["stop"] = max(int(math.floor(niv["stop"] + 1e-9)), 1)
        pos["vender_en"] = niv["vender"]   # regla para todas: si llega al tope, vende
        if niv["stop_max_c"] is not None:
            pos["stop_max_c"] = float(niv["stop_max_c"])   # E6: stop bajo el precio mas alto
        if niv["niveles"]:
            pos["niveles"] = niv["niveles"]
            pos["dist"] = float(niv["dist"] or 0)   # E1/E3: el stop queda bajo el nivel alcanzado
        if niv["meta"] is not None:
            if niv["meta_fuente"] == "c":
                target = min(price + int(estrategia["meta_c"]), 99)
            else:
                target = min(int(math.ceil(niv["meta"] - 1e-9)), 99)
            pos["meta"] = target
            sell = {"ticker": ticker, "action": "sell", "side": side, "count": filled, "type": "limit",
                    "client_order_id": str(uuid.uuid4()), f"{side}_price": target}
            try:
                so = self.api("POST", "/portfolio/orders", sell).get("order", {})
                pos["orden_venta"] = so.get("order_id")
                self.log(f"REAL: venta puesta a la meta {target}c ({filled} contratos)")
            except Exception as e:
                pos["sin_venta_meta"] = True   # v2.2.0: alerta visible; gestionar() la repone sola
                self._err(f"No pude poner la venta a la meta en {ticker}: {e}. El bot la reintenta solo; si no, ponla a mano en Kalshi.")
        self.positions[pos["id"]] = pos
        self._save()

    @staticmethod
    def _filled(order, count):
        if isinstance(order.get("fill_count"), int):
            return order["fill_count"]
        if isinstance(order.get("remaining_count"), int):
            return max(0, count - order["remaining_count"])
        return count if order.get("status") == "executed" else 0

    # --------------------------------------------------------------- gestion
    def _vendidos(self, p):
        return p.get("vendidos_meta", 0) + sum(c for c, _ in p.get("ventas", []))

    def gestionar(self):
        if not self.positions:
            return
        now = self.now_utc()
        for pid, p in list(self.positions.items()):
            if p.get("orden_venta"):
                try:
                    o = self.api("GET", f"/portfolio/orders/{p['orden_venta']}").get("order", {})
                    p["vendidos_meta"] = min(self._filled(o, p["contratos"]), p["contratos"])
                    if o.get("status") in ("canceled", "cancelled") and p["vendidos_meta"] < p["contratos"]:
                        # v2.2.0: la orden de la meta murio en Kalshi (cancelada): se marca para reponerla
                        p["orden_venta"] = None
                        p["sin_venta_meta"] = True
                        self._err(f"La venta a la meta de {p['ticker']} esta cancelada en Kalshi; la repongo")
                except Exception as e:
                    self._err(f"Revisando venta {p['ticker']}: {e}")
            if p.get("meta") and not p.get("orden_venta") and self._vendidos(p) < p["contratos"]:
                self._reponer_venta_meta(pid, p)   # v2.2.0: ninguna posicion con meta se queda sin su venta
            if self._vendidos(p) >= p["contratos"]:
                self._cerrar(pid, None, "meta (vendido en Kalshi)" if not p["ventas"] else p.get("motivo_venta", "vendido"))
                continue
            if now >= self.parse_time(p["cierre_mercado"]) + dt.timedelta(seconds=20):
                try:
                    m = self.api("GET", f"/markets/{p['ticker']}").get("market", {})
                except Exception as e:
                    self._err(f"Resultado {p['ticker']}: {e}")
                    continue
                res = (m.get("result") or "").lower()
                if res in ("yes", "no"):
                    px = 100 if res == p["lado"] else 0
                    self._cerrar(pid, px, f"resultado {'SI' if res == 'yes' else 'NO'}")
        self._save()

    # ------------------------------------------- v2.2.0: venta a la meta y reconciliacion
    @staticmethod
    def _precio_orden(o, lado):
        """Precio de una orden de Kalshi en centavos, tolerando los formatos de la API v2."""
        v = o.get(f"{lado}_price")
        if isinstance(v, (int, float)):
            return int(v)
        d = o.get(f"{lado}_price_dollars")
        try:
            return int(round(float(d) * 100)) if d is not None else None
        except (TypeError, ValueError):
            return None

    def _buscar_venta_descansando(self, ticker, lado):
        """Orden de venta abierta en Kalshi para este ticker y lado, o None."""
        d = self.api("GET", f"/portfolio/orders?status=resting&ticker={ticker}")
        for o in d.get("orders", []):
            if o.get("action") == "sell" and o.get("side") == lado:
                return o
        return None

    def _reponer_venta_meta(self, pid, p):
        """v2.2.0: posicion con meta pero sin orden de venta en Kalshi. Primero ADOPTA la orden
        si ya existe una descansando (nunca duplica); si no existe, la pone. Reintenta como
        mucho una vez por minuto por posicion y deja la alerta sin_venta_meta mientras falte."""
        if time.time() - self._last_meta_retry.get(pid, 0) < 60:
            return
        self._last_meta_retry[pid] = time.time()
        try:
            o = self._buscar_venta_descansando(p["ticker"], p["lado"])
        except Exception as e:
            p["sin_venta_meta"] = True
            self._err(f"Buscando la venta a la meta de {p['ticker']} en Kalshi: {e}")
            return
        if o:
            p["orden_venta"] = o.get("order_id")
            pr = self._precio_orden(o, p["lado"])
            if pr:
                p["meta"] = pr
            p.pop("sin_venta_meta", None)
            self.log(f"REAL: adopte la venta a la meta que ya estaba en Kalshi para {p['ticker']}")
            return
        resto = p["contratos"] - self._vendidos(p)
        if resto <= 0:
            return
        sell = {"ticker": p["ticker"], "action": "sell", "side": p["lado"], "count": resto,
                "type": "limit", "client_order_id": str(uuid.uuid4()), f"{p['lado']}_price": int(p["meta"])}
        try:
            so = self.api("POST", "/portfolio/orders", sell).get("order", {})
            p["orden_venta"] = so.get("order_id")
            p.pop("sin_venta_meta", None)
            self.log(f"REAL: repuse la venta a la meta {p['meta']}c ({resto} contratos) en {p['ticker']}")
        except Exception as e:
            p["sin_venta_meta"] = True
            self._err(f"No pude reponer la venta a la meta en {p['ticker']}: {e}. Ponla a mano en Kalshi.")

    def reconciliar(self):
        """v2.2.0: al arrancar, Kalshi manda sobre el estado local. Compara posiciones y ordenes
        vivas de Kalshi con las del bot: ajusta cantidades, adopta lo que el bot no conoce,
        cierra localmente lo que Kalshi ya no muestra y verifica que cada posicion con meta
        tenga su orden de venta descansando. Todo queda en el log y en ultima_reconciliacion."""
        difs = []

        def nota(msg):
            difs.append(msg)
            self._err("reconciliacion: " + msg)

        mps = self.api("GET", "/portfolio/positions").get("market_positions") or []
        kalshi, exposicion = {}, {}
        for mp in mps:
            tk = mp.get("ticker")
            raw = mp.get("position_fp", mp.get("position"))
            try:
                n = float(raw)
            except (TypeError, ValueError):
                continue
            if not tk or n == 0:
                continue
            kalshi[tk] = ("yes" if n > 0 else "no", int(abs(n)))
            exp = mp.get("market_exposure_fp", mp.get("market_exposure"))
            try:
                exposicion[tk] = abs(float(exp))
            except (TypeError, ValueError):
                pass
        try:
            resting = self.api("GET", "/portfolio/orders?status=resting").get("orders", [])
        except Exception as e:
            resting = []
            self._err(f"reconciliacion (ordenes vivas): {e}")

        def venta_descansando(ticker, lado):
            for o in resting:
                if o.get("ticker") == ticker and o.get("action") == "sell" and o.get("side") == lado:
                    return o
            return None

        # 1) posiciones locales contra Kalshi
        cerrar = []
        for pid, p in list(self.positions.items()):
            vivos = p["contratos"] - self._vendidos(p)
            k = kalshi.get(p["ticker"])
            if not k:
                nota(f"{p['ticker']}: el bot la tenia abierta ({vivos} contratos) y Kalshi no muestra "
                     "posicion; la cierro localmente sin inventar P&L (el dinero, si lo hay, esta en Kalshi)")
                cerrar.append(pid)
                continue
            lado_k, n_k = k
            if lado_k != p["lado"]:
                nota(f"{p['ticker']}: el lado local es {p['lado']} y Kalshi dice {lado_k}; revisala a mano, no la toco")
                continue
            if n_k != vivos:
                nota(f"{p['ticker']}: contratos vivos local {vivos} vs Kalshi {n_k}; manda Kalshi y ajusto")
                p["contratos"] = self._vendidos(p) + n_k
            if p.get("meta"):
                o = venta_descansando(p["ticker"], p["lado"])
                if o:
                    if p.get("orden_venta") != o.get("order_id"):
                        p["orden_venta"] = o.get("order_id")
                        nota(f"{p['ticker']}: adopte la orden de venta a la meta que ya estaba en Kalshi")
                    p.pop("sin_venta_meta", None)
                elif not p.get("orden_venta"):
                    p["sin_venta_meta"] = True
                    nota(f"{p['ticker']}: posicion SIN orden de venta a la meta en Kalshi; gestionar() la repone")
        for pid in cerrar:
            if pid in self.positions:
                self._cerrar(pid, None, "reconciliacion: Kalshi no muestra la posicion")

        # 2) posiciones de Kalshi que el bot no conoce: se adoptan para vigilarlas y poder venderlas
        conocidos = {p["ticker"] for p in self.positions.values()}
        for tk, (lado_k, n_k) in kalshi.items():
            if tk in conocidos:
                continue
            entrada = int(round(exposicion[tk] / n_k)) if exposicion.get(tk) else 0
            pos = {"id": str(uuid.uuid4()), "estrategia": "adoptada", "nombre": "Adoptada de Kalshi",
                   "ticker": tk, "ruta": [], "bid": None, "lado": lado_k,
                   "entrada": entrada, "contratos": n_k, "costo": round(n_k * entrada / 100.0, 2),
                   "meta": None, "stop": None, "orden_venta": None, "vendidos_meta": 0, "ventas": [],
                   "dia": self.today_et(), "abierta": self.now_utc().isoformat(),
                   "cierre_mercado": self.now_utc().isoformat(), "adoptada": True}
            o = venta_descansando(tk, lado_k)
            if o:
                pos["orden_venta"] = o.get("order_id")
                pos["meta"] = self._precio_orden(o, lado_k)
            self.positions[pos["id"]] = pos
            nota(f"{tk}: Kalshi tiene {n_k} contratos {lado_k.upper()} que el bot no conocia; "
                 "posicion adoptada para vigilarla (sin estrategia ni stop; vendela desde el panel si quieres)")

        self.ultima_reconciliacion = {"cuando": self.now_utc().isoformat(), "diferencias": difs}
        self.log(f"REAL: reconciliacion al arrancar completa: {len(difs)} diferencia(s)")
        self._save()

    def vigilar(self, quotes):
        """Cada segundo: guarda el precio de compra (bid) y dispara el stop si toca."""
        for tk, q in quotes.items():
            self.bids[tk] = {"yes": q.get("yes_bid"), "no": q.get("no_bid")}
        for pid, p in list(self.positions.items()):
            bid = self.bids.get(p["ticker"], {}).get(p["lado"])
            p["bid"] = bid
            if bid is not None:
                t = int(time.time())
                ruta = p.setdefault("ruta", [])
                if not ruta or ruta[-1][0] != t:
                    ruta.append([t, bid])
                    if len(ruta) > 1000:
                        del ruta[:-1000]
            if bid is None:
                continue
            p["max_bid"] = max(p.get("max_bid") or p["entrada"], bid)
            motivo = None
            piso = p.get("piso")
            if p.get("stop_manual") and bid <= p["stop_manual"]:   # stop puesto a mano desde el panel
                motivo = f"stop manual en {p['stop_manual']:.0f}c"
            dist = float(p.get("dist") or 0)
            if motivo:
                pass
            elif piso and (bid <= piso - dist if dist else bid < piso):
                motivo = f"stop que sube (llego a {piso:.0f}c, stop en {piso - dist:.0f}c)"
            elif p.get("stop") and bid <= p["stop"]:
                motivo = "stop"
            elif p.get("vender_en", 99) and bid >= p.get("vender_en", 99):
                motivo = f"llego a {bid:.0f}c: vende en el tope"
            elif p.get("stop_max_c") and bid <= max(p.get("max_bid") or p["entrada"], p["entrada"]) - p["stop_max_c"]:
                motivo = f"stop -{p['stop_max_c']:.0f}c del maximo"
            else:
                for n in p.get("niveles") or []:
                    if bid >= n and (piso or 0) < n:
                        p["piso"] = piso = n
            if motivo and time.time() - self._last_sell_try.get(pid, 0) >= 3:
                self._last_sell_try[pid] = time.time()
                self.vender_ya(pid, bid, motivo)

    def poner_stop(self, pid, valor):
        """Stop manual desde el panel para una posicion real. None = quitarlo."""
        p = self.positions.get(pid)
        if not p:
            return {"ok": False, "error": "esa posicion real ya no esta abierta"}
        if valor in (None, "", 0):
            p.pop("stop_manual", None)
        else:
            try:
                v = float(valor)
            except (TypeError, ValueError):
                return {"ok": False, "error": "stop invalido"}
            if not 1 <= v <= 99:
                return {"ok": False, "error": "el stop va de 1 a 99c"}
            p["stop_manual"] = round(v, 1)
        self._save()
        self.log(f"REAL: stop manual {p.get('stop_manual')} en {p['ticker']}")
        return {"ok": True, "stop": p.get("stop_manual")}

    def cerrar_manual(self, pid):
        p = self.positions.get(pid)
        if not p:
            return {"ok": False, "error": "esa posicion real ya no esta abierta"}
        bid = self.bids.get(p["ticker"], {}).get(p["lado"])
        if bid is None:
            return {"ok": False, "error": "no hay comprador en este momento; intenta de nuevo"}
        return self.vender_ya(pid, bid, "manual")

    def vender_ya(self, pid, bid_c, motivo):
        """Cancela la venta a la meta y vende lo que quede al precio de compra actual."""
        p = self.positions.get(pid)
        if not p:
            return {"ok": False, "error": "posicion no encontrada"}
        if p.get("orden_venta"):
            try:
                o = self.api("GET", f"/portfolio/orders/{p['orden_venta']}").get("order", {})
                p["vendidos_meta"] = min(self._filled(o, p["contratos"]), p["contratos"])
                self.api("DELETE", f"/portfolio/orders/{p['orden_venta']}")
            except Exception as e:
                if "404" not in str(e):
                    self._err(f"No pude cancelar la venta a la meta de {p['ticker']}: {e}")
                    return {"ok": False, "error": str(e)}
            p["orden_venta"] = None
        resto = p["contratos"] - self._vendidos(p)
        if resto <= 0:
            self._cerrar(pid, None, "meta (vendido en Kalshi)")
            self._save()
            return {"ok": True}
        price = max(int(bid_c), 1)
        body = {"ticker": p["ticker"], "action": "sell", "side": p["lado"], "count": resto, "type": "limit",
                "time_in_force": "immediate_or_cancel", "client_order_id": str(uuid.uuid4()),
                f"{p['lado']}_price": price}
        try:
            o = self.api("POST", "/portfolio/orders", body).get("order", {})
        except Exception as e:
            self._err(f"Venta {motivo} fallo en {p['ticker']}: {e}")
            return {"ok": False, "error": str(e)}
        got = self._filled(o, resto)
        if got > 0:
            p["ventas"].append([got, price])
            p["motivo_venta"] = motivo
        self.log(f"REAL: venta {motivo} {p['ticker']} {got}/{resto} @ {price}c")
        if self._vendidos(p) >= p["contratos"]:
            self._cerrar(pid, None, motivo)
        self._save()
        if got <= 0:
            return {"ok": False, "error": "no se lleno la venta a ese precio; se reintenta"}
        return {"ok": True}

    def _cerrar(self, pid, px, motivo):
        p = self.positions.pop(pid)
        e = p["entrada"]
        vm = min(p.get("vendidos_meta", 0), p["contratos"])
        bruto = vm * ((p["meta"] or e) - e) / 100.0
        for c, pr in p.get("ventas", []):
            bruto += c * (pr - e) / 100.0
        resto = p["contratos"] - self._vendidos(p)
        if resto > 0 and px is not None:
            bruto += resto * (px - e) / 100.0
        # v2.2.0 (auditoria): el P&L real descuenta SIEMPRE las comisiones de Kalshi, con la misma
        # formula del papel: compra de entrada, ventas a la meta y ventas a mercado. La liquidacion
        # por resultado no lleva comision de salida (se cobra al operar, no al liquidar).
        comisiones = fee_kalshi(p["contratos"], e)
        if vm and p.get("meta"):
            comisiones += fee_kalshi(vm, p["meta"])
        for c, pr in p.get("ventas", []):
            comisiones += fee_kalshi(c, pr)
        pnl = bruto - comisiones
        salida = px if px is not None else (p["ventas"][-1][1] if p.get("ventas") else p["meta"])
        rec = dict(p, salida=salida, motivo=motivo, cerrada=self.now_utc().isoformat(),
                   pnl=round(pnl, 2), comisiones=round(comisiones, 2))
        self.closed.append(rec)
        self.log(f"REAL: CIERRA {p['ticker']} {motivo}  P&L ${pnl:+.2f} (comisiones ${comisiones:.2f} ya descontadas)")
        new = not os.path.exists(self.csv_path)
        cols = ["dia", "estrategia", "ticker", "lado", "entrada", "meta", "stop", "salida", "contratos", "motivo",
                "pnl", "abierta", "cerrada", "comisiones"]
        with open(self.csv_path, "a", newline="", encoding="utf-8") as f:
            w = csv.writer(f)
            if new:
                w.writerow(cols)
            w.writerow([rec.get(c) for c in cols])

    # ----------------------------------------------------------- persistencia
    def _load(self):
        if os.path.exists(self.state_path):
            try:
                with open(self.state_path, encoding="utf-8") as f:
                    st = json.load(f)
                self.positions, self.closed = st.get("positions", {}), st.get("closed", [])
                self.ultima_reconciliacion = st.get("reconciliacion")
            except Exception:
                pass

    def _save(self):
        """v2.2.0: escritura atomica CON CANDADO. El bucle principal y los hilos del panel pueden
        guardar a la vez; sin candado compartian el mismo .tmp y el estado podia quedar corrupto
        (el bot «olvidaba» posiciones reales). Ademas reintenta si Windows bloquea el reemplazo."""
        datos = {"positions": self.positions, "closed": self.closed,
                 "reconciliacion": self.ultima_reconciliacion}
        with self._save_lock:
            tmp = self.state_path + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(datos, f)
            for _ in range(20):
                try:
                    os.replace(tmp, self.state_path)
                    return
                except PermissionError:
                    time.sleep(0.25)
            with open(self.state_path, "w", encoding="utf-8") as f:   # ultimo recurso
                json.dump(datos, f)

    def _sesion(self):
        items = [c for c in self.closed if c.get("cerrada", "") >= self.sesion_inicio]
        g = sum(c["pnl"] for c in items if c["pnl"] > 0)
        l = sum(c["pnl"] for c in items if c["pnl"] <= 0)
        return {"operaciones": len(items), "ganado": round(g, 2), "perdido": round(l, 2), "neto": round(g + l, 2)}

    def _stats(self):
        out = []
        d = self.today_et()
        ids = list(dict.fromkeys([c["estrategia"] for c in self.closed] + list(self.cfg.get("estrategias", []))))
        for sid in ids:
            row = {"id": sid}
            for label, items in (("hoy", [c for c in self.closed if c["estrategia"] == sid and c["dia"] == d]),
                                 ("total", [c for c in self.closed if c["estrategia"] == sid])):
                wins = [c["pnl"] for c in items if c["pnl"] > 0]
                losses = [c["pnl"] for c in items if c["pnl"] <= 0]
                row[label] = {"operaciones": len(items),
                              "aciertos_pct": round(100 * len(wins) / len(items)) if items else None,
                              "pnl": round(sum(c["pnl"] for c in items), 2),
                              # v2.2.25: sumas ganado/perdido de las MISMAS listas
                              # wins/losses (paridad con bot.py: el cuadro por
                              # estrategia de las tarjetas reales las lee de aqui)
                              "ganado": round(sum(wins), 2),
                              "perdido": round(sum(losses), 2),
                              "ganancia_media": round(sum(wins) / len(wins), 2) if wins else None,
                              "perdida_media": round(sum(losses) / len(losses), 2) if losses else None}
            days = {}
            for c in self.closed:
                if c["estrategia"] == sid:
                    days[c["dia"]] = days.get(c["dia"], 0) + c["pnl"]
            row["dias_positivos"] = f"{sum(1 for v in days.values() if v > 0)} de {len(days)}"
            out.append(row)
        return out

    def snapshot(self):
        hoy = self._today_closed()
        return {
            "activado": self.activado, "parado": self.parado,
            "estrategias": self.cfg.get("estrategias", []),
            "monto_por_operacion": self.cfg.get("monto_por_operacion"),
            "max_operaciones_dia": self.cfg.get("max_operaciones_dia"),
            "perdida_max_dia": self.cfg.get("perdida_max_dia"),
            "llave_lista": bool(self.cfg.get("llave_id")) and os.path.exists(
                os.path.join(self.base, self.cfg.get("archivo_llave", "kalshi_llave.pem"))),
            "llave_id": self.cfg.get("llave_id", ""),
            "llave_error": self.key_error, "saldo": self.balance, "ultima_prueba": self.last_check,
            "valor_posiciones": getattr(self, "valor_posiciones", None), "saldo_inicio": self.saldo_inicio,
            "sesion": self._sesion(),
            "abiertas": [dict(p, pnl_abierto=round((p["contratos"] - self._vendidos(p)) * ((p.get("bid") or p["entrada"]) - p["entrada"]) / 100.0, 2))
                         for p in self.positions.values()],
            "cerradas": [{k: v for k, v in c.items() if k != "ruta"} for c in self.closed[-50:][::-1]],
            "estadisticas": self._stats(),
            "hoy_operaciones": len(hoy), "hoy_pnl": round(sum(c["pnl"] for c in hoy), 2),
            "total_pnl": round(sum(c["pnl"] for c in self.closed), 2), "errores": self.errors[-5:],
            # v2.2.0: alertas visibles y ultima reconciliacion contra Kalshi
            "alertas": [f"{p['ticker']}: posicion sin orden de venta a la meta en Kalshi"
                        for p in self.positions.values() if p.get("sin_venta_meta")]
                       + [f"{p['ticker']}: posicion adoptada de Kalshi en la reconciliacion"
                          for p in self.positions.values() if p.get("adoptada")],
            "reconciliacion": self.ultima_reconciliacion,
        }
