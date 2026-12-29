"""Render all data cells from replication outputs. Run as python -m v2.paper.tables."""
from pathlib import Path

import pandas as pd

ROOT = Path(__file__).resolve().parents[1]


def num(x, decimals=1):
    return f"{x:,.{decimals}f}"


def interval(point, lo, hi):
    return f"{num(point)} [{num(lo)}, {num(hi)}]"


def make(results, paper):
    def table(name):
        return pd.read_csv(results/(name+".csv"))

    def save(name, rows):
        body = "\n".join(" & ".join(map(str, row)) + r" \\" for row in rows)
        (paper/(name+".tex")).write_text(body+"\n",encoding="utf8")

    p=table("policy_value").query("block == 6 and subset == 'all'").set_index(["pool","capital","reference"])
    score=table("forecast_scores").query("subset == 'all'").set_index(["pool","capital"])
    def effect(pool,cap,ref):
        r=p.loc[(pool,cap,ref)]
        return interval(r.point_bp,r.low_bp,r.high_bp)
    rows=[]
    for pool in [500,300]:
        for capital in [20000,100000,500000]:
            s=score.loc[(pool,capital)]
            rows.append([pool,num(capital,0),int(s.events),int(s.represented_months),f"{100*s.hold_fraction:.0f}",
                         effect(pool,capital,"hold"),effect(pool,capital,"switch")])
    save("policy_table",rows)
    groups=table("friction_groups").query("pool == 500 and scenario == 'base'").set_index("group")
    save("group_table",[[g.title(),int(groups.loc[g].events),int(groups.loc[g].months),
                         num(100*groups.loc[g].mean_lot_share),
                         interval(*groups.loc[g,["difference_bp","low_bp","high_bp"]])] for g in ["low","middle","high"]])
    cash=table("cash_forecast")
    save("cash_table",[[num(r.capital,0),num(r.mean_prediction_pct),num(r.mean_real_pct),num(r.mae_pp),
                        interval(r.mae_saving_pp,r.low_pp,r.high_pp)] for r in cash.itertuples()])
    disp=table("size_dispersion").set_index("scenario")
    save("dispersion_table",[[label,num(disp.loc[key].mean_abs_bp),
                              interval(*disp.loc[key,["reduction_bp","low_bp","high_bp"]])] for key,label in
                             [("base","Baseline"),("no_minimum","No minimum commission"),("unit_lot","One-share orders"),
                              ("no_minimum_unit_lot","Both changes"),("zero_cost","Zero explicit costs and spread")]])
    portfolio=table("portfolio_summary").set_index(["pool","capital","policy"])
    rows=[]
    for pool in ("500","300"):
        for cap in (20000,100000,500000):
            keys=[(pool,cap,x) for x in ("K10","K20","model")] + [("ETF",cap,"ETF_reinvest")]
            rows.append([pool,num(cap,0),*[num(100*portfolio.loc[k,"cagr"],2) for k in keys],
                         num(100*portfolio.loc[(pool,cap,"model"),"max_monthly_drawdown"],1)])
    save("portfolio_table",rows)
    t=table("transport_summary")
    save("transport_table",[[num(r.capital,0),r.events,r.months,r.predicted_holds,
                             interval(r.vs_hold,r.vs_hold_lo,r.vs_hold_hi),
                             interval(r.vs_switch,r.vs_switch_lo,r.vs_switch_hi)] for r in t.itertuples()])
    cal=table("calibration").query("pool == 500 and capital == 20000").set_index("group")
    contrast=table("mechanism_contrasts").query("pool == 500 and scenario == 'base' and block == 6").iloc[0]
    attr=table("paired_attribution").set_index("term")
    contrasts=table("portfolio_contrasts").query("pool == 500 and capital == 20000").set_index("comparator")
    robust=table("policy_value").query("pool==500 and capital==20000 and subset=='train_unseen_names' and block==6").set_index("reference")
    vals={"vhold":effect(500,20000,"hold"),"vswitch":effect(500,20000,"switch"),
          "mech":interval(contrast.high_minus_low_bp,contrast.low_bp,contrast.high_bp),
          "timingRsq":num(100*score.loc[(500,20000)].mse_oos_r2),
          "accuracy":num(100*score.loc[(500,20000)].direction_accuracy),
          "lowreal":num(cal.loc["low"].mean_actual_bp),"highreal":num(cal.loc["high"].mean_actual_bp),
          "lowpred":num(cal.loc["low"].mean_forecast_bp),"highpred":num(cal.loc["high"].mean_forecast_bp),
          "sizediff":interval(*attr.loc["hold_advantage_bp",["mean_bp","low_bp","high_bp"]]),
          "oldpart":num(attr.loc["old_gain_bp","mean_bp"]),"newpart":num(attr.loc["minus_new_gain_bp","mean_bp"]),
          "feepart":num(attr.loc["cost_bp","mean_bp"]),
          "unseenHold":interval(*robust.loc["hold",["point_bp","low_bp","high_bp"]]),
          "unseenSwitch":interval(*robust.loc["switch",["point_bp","low_bp","high_bp"]]),
          "fullbuffer":interval(*contrasts.loc["K20",["annual_log_diff_pp","low_pp","high_pp"]]),
          "fullfast":interval(*contrasts.loc["K10",["annual_log_diff_pp","low_pp","high_pp"]]),
          "fulletf":interval(*contrasts.loc["ETF_reinvest",["annual_log_diff_pp","low_pp","high_pp"]]),
          "Xcashmae":num(t.iloc[0].cash_mae_pp),"Xcashobs":num(t.iloc[0].actual_cash_pct),
          "Xunseen":str(int(t.iloc[0].no_primary_names))}
    (paper/"numbers.tex").write_text("\n".join("\\newcommand{\\"+key+"}{"+val+"}" for key,val in vals.items())+"\n",encoding="utf8")


if __name__ == "__main__":
    make(ROOT/"results",ROOT/"paper")
