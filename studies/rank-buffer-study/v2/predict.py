"""Signal-time features and the fixed, date-weighted ridge forecasting rule."""
from dataclasses import asdict, dataclass
from math import floor

import numpy as np

from engine import stock_rates

FEATURES = ["ey_gap", "rank_gap", "new_lot_share", "old_lot_share", "residual_gap", "projected_unaffordable"]


def signal_features(old, new, rank_field, capital):
    """Uses only signal closes, their ranks and ratios, and the applicable fee schedule."""
    q = capital / 10
    op, np_ = float(old["signal_close"]), float(new["signal_close"])
    old_qty = 100 * floor(q / (100 * op) + 1e-12)
    initial_cash = q - old_qty * op
    stamp, transfer = stock_rates(old["signal_date"])
    sold = old_qty * op * .9995
    sell_cost = (old_qty * op - sold + max(5., .00025 * sold) + sold * (transfer + stamp)) if old_qty else 0.
    buying_power = q - sell_cost
    limit = floor(100 * np_ * 1.02 + 1e-9) / 100
    lot_value = 100 * limit
    n_lots = max(0, floor(min((buying_power - 5) / (lot_value * (1 + transfer)),
                              buying_power / (lot_value * (1 + transfer + .00025))) + 1e-12))
    quantity = 100 * n_lots
    paid = quantity * np_ * 1.0005
    buy_cost = paid - quantity * np_ + max(5., paid * .00025) + paid * transfer if quantity else 0.
    residual_cash = buying_power - quantity * np_ - buy_cost
    return dict(ey_gap=float(old["earnings_yield"]) - float(new["earnings_yield"]),
                rank_gap=int(old[rank_field]) - int(new[rank_field]), new_lot_share=100*np_/q,
                old_lot_share=100*op/q, residual_gap=(residual_cash-initial_cash)/q,
                projected_unaffordable=int(quantity == 0), offset_bp=10000*(sell_cost + buy_cost)/q)


@dataclass
class Forecast:
    low: list
    high: list
    mean: list
    sd: list
    coefficients: list
    intercept: float
    penalty: float

    def predict(self, frame):
        x = np.clip(frame[FEATURES].to_numpy(float), self.low, self.high)
        return frame["offset_bp"].to_numpy() + self.intercept + ((x-self.mean)/self.sd) @ self.coefficients

    def export(self):
        return dict(features=FEATURES, **asdict(self))


def fit(train, penalty=.1):
    dates = train.groupby("date")["pair"].transform("nunique")
    budgets = train.groupby(["date", "pair"])["capital"].transform("count")
    weight = (1 / (dates * budgets)).to_numpy()
    weight = weight / weight.sum()
    x = train[FEATURES].to_numpy(float)
    center = weight @ x
    sd = np.sqrt(weight @ ((x-center)**2))
    sd = np.where(sd > 1e-12, sd, 1.)
    z = (x-center)/sd
    y = (train.hold_advantage_bp - train.offset_bp).to_numpy()
    intercept = float(weight @ y)
    beta = np.linalg.solve(z.T @ (weight[:, None]*z) + penalty*np.eye(len(FEATURES)),
                           z.T @ (weight*(y-intercept)))
    return Forecast(x.min(axis=0).tolist(), x.max(axis=0).tolist(), center.tolist(), sd.tolist(),
                    beta.tolist(), intercept, penalty)
