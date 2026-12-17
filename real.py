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
"""
import base64
import csv
import datetime as dt
import json
import math
import os
import time
import urllib.error
import urllib.request
import uuid

HOST = "https://api.elections.kalshi.com"
PREFIX = "/trade-api/v2"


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
        self._load()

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
        meta_pct = estrategia.get("meta_pct")
        pos = {"id": order.get("order_id", str(uuid.uuid4())), "estrategia": estrategia["id"],
               "nombre": estrategia.get("nombre", estrategia["id"]), "ticker": ticker, "ruta": [], "bid": None,
               "lado": side, "entrada": price, "contratos": filled, "costo": round(filled * price / 100.0, 2),
               "meta": None, "stop": None, "orden_venta": None, "vendidos_meta": 0, "ventas": [],
               "dia": self.today_et(),
               "abierta": self.now_utc().isoformat(), "cierre_mercado": close_time.isoformat()}
        self.log(f"REAL: COMPRA {ticker} {side.upper()} {filled} @ {price}c")
        stop_pct = estrategia.get("stop_pct")
        if stop_pct:
            pos["stop"] = max(int(math.floor(price * (1 - stop_pct / 100.0) + 1e-9)), 1)
        if estrategia.get("stop_c"):  # E10: stop a X centavos bajo la entrada
            pos["stop"] = max(price - int(estrategia["stop_c"]), 1)
        niv = [float(x) for x in (estrategia.get("escalones") or [])]
        tr = estrategia.get("trailing")
        if tr and "inicio_c" in tr:  # E9/E10: stop desde +X c sobre la entrada que sube cada Y c
            v = price + tr["inicio_c"]
            while v <= 99:
                niv.append(float(v))
                v += tr.get("paso_c", 5)
        pos["vender_en"] = estrategia.get("vender_en_c", 99)   # regla para todas: si llega al tope, vende
        if estrategia.get("stop_desde_max_c"):
            pos["stop_max_c"] = float(estrategia["stop_desde_max_c"])   # E6: stop X c bajo el precio mas alto
        if niv:
            pos["niveles"] = sorted(set(niv))
            pos["dist"] = float((tr or {}).get("distancia_c") or 0)   # E1/E3: el stop queda X c bajo el nivel alcanzado
        if meta_pct or estrategia.get("meta_c"):
            target = min(int(math.ceil(price * (1 + (meta_pct or 0) / 100.0) - 1e-9)), 99)
            if estrategia.get("meta_c"):
                target = min(price + int(estrategia["meta_c"]), 99)
            pos["meta"] = target
            sell = {"ticker": ticker, "action": "sell", "side": side, "count": filled, "type": "limit",
                    "client_order_id": str(uuid.uuid4()), f"{side}_price": target}
            try:
                so = self.api("POST", "/portfolio/orders", sell).get("order", {})
                pos["orden_venta"] = so.get("order_id")
                self.log(f"REAL: venta puesta a la meta {target}c ({filled} contratos)")
            except Exception as e:
                self._err(f"No pude poner la venta a la meta en {ticker}: {e}. Ponla a mano en Kalshi.")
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
                except Exception as e:
                    self._err(f"Revisando venta {p['ticker']}: {e}")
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
        salida = px if px is not None else (p["ventas"][-1][1] if p.get("ventas") else p["meta"])
        rec = dict(p, salida=salida, motivo=motivo, cerrada=self.now_utc().isoformat(), pnl=round(bruto, 2))
        self.closed.append(rec)
        self.log(f"REAL: CIERRA {p['ticker']} {motivo}  P&L aprox ${bruto:+.2f} (sin comisiones; ver Kalshi)")
        new = not os.path.exists(self.csv_path)
        cols = ["dia", "estrategia", "ticker", "lado", "entrada", "meta", "stop", "salida", "contratos", "motivo",
                "pnl", "abierta", "cerrada"]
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
            except Exception:
                pass

    def _save(self):
        tmp = self.state_path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump({"positions": self.positions, "closed": self.closed}, f)
        os.replace(tmp, self.state_path)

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
        }
