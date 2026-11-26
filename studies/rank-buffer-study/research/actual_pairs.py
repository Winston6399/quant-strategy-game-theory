"""Match the literal 10-to-11 exits to both modeled orders in the tight policy."""

import argparse
import csv
from pathlib import Path


FIELDS = ("date", "capital", "old_rank11", "new_rank10", "sell_shares", "buy_shares",
          "sell_reference_cny", "buy_reference_cny", "sell_filled_cny", "buy_filled_cny",
          "sell_execution_cost_cny", "buy_execution_cost_cny", "sell_cost_bp", "buy_cost_bp",
          "switch_cost_bp", "gross_return_difference_bp", "gross_minus_switch_cost_bp")


def matched_switches(pairs, trades):
    """Condition on old prior rank 10 and both legs trading in this account in this month."""
    orders = {}
    capitals = set()
    for trade in trades:
        if (trade["split"], trade["scenario"], str(trade["policy"])) != ("test", "base", "10"):
            continue
        capital = int(trade["capital"])
        key = (capital, trade["date"], trade["symbol"], trade["side"])
        if key in orders:
            raise ValueError(f"Duplicate order needs trade aggregation: {key}")
        orders[key] = trade
        capitals.add(capital)

    matched = []
    for pair in pairs:
        if pair["split"] != "test" or not (int(pair["exact_10_to_11"]) and int(pair["new_tenth_enters"])):
            continue
        day, old, new = pair["date"], pair["incumbent"], pair["newcomer"]
        for capital in sorted(capitals):
            sell = orders.get((capital, day, old, "sell"))
            buy = orders.get((capital, day, new, "buy"))
            if not (sell and buy):
                continue
            result = dict(date=day, capital=capital, old_rank11=old, new_rank10=new)
            for side, ticket in (("sell", sell), ("buy", buy)):
                qty = int(ticket["shares"])
                reference = qty * float(ticket["reference_price"])
                cost = float(ticket["execution_cost"])
                result.update({f"{side}_shares": qty, f"{side}_reference_cny": reference,
                               f"{side}_filled_cny": float(ticket["value"]),
                               f"{side}_execution_cost_cny": cost, f"{side}_cost_bp": 10000 * cost / reference})
            # Normalize each side separately: the two executed notionals can differ.
            result["switch_cost_bp"] = result["sell_cost_bp"] + result["buy_cost_bp"]
            result["gross_return_difference_bp"] = float(pair["advantage_bp"])
            result["gross_minus_switch_cost_bp"] = result["gross_return_difference_bp"] - result["switch_cost_bp"]
            matched.append(result)
    return matched


def run(results_dir):
    with (results_dir / "rank_pairs.csv").open(encoding="utf-8", newline="") as pair_file:
        with (results_dir / "trades.csv").open(encoding="utf-8", newline="") as trade_file:
            rows = matched_switches(csv.DictReader(pair_file), csv.DictReader(trade_file))
    with (results_dir / "actual_switches.csv").open("w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=FIELDS)
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results", type=Path, default=Path(__file__).resolve().parents[1] / "results")
    run(parser.parse_args().results)
