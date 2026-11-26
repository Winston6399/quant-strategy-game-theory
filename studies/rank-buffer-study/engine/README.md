# Monthly execution ledger

Run `python -B -m unittest engine.test_backtest -v` from the repository root. The engine uses Python 3.10+ and the standard library. To run one portfolio from cash, import `run_backtest` and pass a panel CSV, account capital, exit rank, and `Costs`. Use `prepare_panel` once when comparing several portfolios on the same sample.

## Panel format

Each row describes one security in one calendar month. All rows of an asset class in a month share the execution date. Sort ties by identifier before assigning unique ranks. Record the entire top ten, every security that a policy could still hold, and the fund for the comparison. In particular, ranking ineligibility and inability to trade require separate fields. A sparse panel must still carry forward valuations for securities that a prior portfolio could own.

| Column | Unit and timing |
|---|---|
| `date`, `symbol` | Execution date (ISO), stable instrument identifier (string) |
| `asset_type` | `stock` (default) or `etf`, with exactly one fixed ETF |
| `rank` | Unique positive integer formed exclusively with information available before execution. An empty value denotes ineligibility. ETF ranks are ignored. |
| `open`, `close` | Unadjusted RMB per share at the execution reference and the end of the holding month. For a suspension provide a defensible valuation mark and set execution flags explicitly. |
| `can_buy`, `can_sell` | Required binary flags known at execution. Incorporate suspensions, direction-specific limit locks and board eligibility upstream. |
| `lot_size` | Quantity increment and minimum new buy, 100 by default. Use a main-board universe. This single increment does not encode the STAR Market's distinct rules. Sells liquidate the entire position including an odd residual. |
| `pre_open_cash`, `open_share_factor` | Optional distribution per old share and new/old share multiplier applied to previous close holders before portfolio orders. Defaults 0 and 1. |
| `post_open_cash`, `end_share_factor` | Equivalent cash distribution per starting share and share multiplier applied after the trades, before the end valuation. Both must be aggregated on the after-trade opening share base if the month has several events. Defaults 0 and 1. |
| `exit_cash` | If provided, redeem all *end-of-month* shares at this RMB amount per share after income and changes to share count. Zero represents a documented total loss. Empty denotes continued listing. Include an observation for the exit month even if open trading is impossible. |

Supply corporate-action and exit amounts net of any applicable withholding or administration charges if the research calls for after-tax investor returns. When the input uses gross dividends the output is before investor dividend tax. The engine rejects non-integral share entitlements and missing marks for held securities. Handling non-integral corporate entitlements requires security- and account-specific settlement data. No lookahead check can be inferred from a numeric rank alone. Signal timestamps and the underlying valuation data must be checked upstream.

## Orders and costs

The stock portfolio sells a held name whose rank is missing or strictly above the threshold, provided it is sellable. A blocked sell retains the stock and its slot. An order that requires a cash outlay to sell because the brokerage floor exceeds proceeds requires sufficient available cash. Remaining slots receive new positions in rank order, among buyable top-ten names. The per-slot cash budget is the smaller of opening account equity divided by ten and post-sale cash divided by empty slots. All-in purchase cost, including spread, fits within this budget. A 100-share order that exceeds the budget leaves its slot empty unless another qualifying top-ten name fits. Accumulated cash never triggers an increase in the size of an incumbent. At an exit the actual redemption cash remains in the account until a later rebalance.

Prices are continuous execution approximations around the input reference. A buy pays half the assumed full spread and a sell gives up the other half. Fractional fen are retained in prices and component-level fees to avoid dependence on a particular broker's rounding convention. The engine assumes the scheduled order can fill in full when its direction flag permits. It omits market impact, queue priority and unobserved partial fills. Cash earns zero. Terminal value uses the final closing marks.

The defaults specify a 2.5 bp proportional brokerage commission and RMB 5 minimum per executed ticket. This is assumed to include exchange handling and regulatory fees. Stock and ETF spreads are 10 bp and 2 bp, respectively. All these are configurable scenarios. For mainland Shanghai/Shenzhen A shares the fee schedule starts in August 2015. The per-side stock transfer fee falls from 0.2 to 0.1 bp on 2022-04-29. Stock sales incur 10 bp of stamp duty through 2023-08-27 and 5 bp thereafter. The domestic equity ETF benchmark buys once when first affordable, pays its own spread and commission, and holds distributions as cash. Management fees already reflected in market prices or NAV must not be charged again. [Transfer-fee notice](https://jrj.wuhan.gov.cn/ynzx_57/xwzx/202204/t20220429_1964160.shtml) · [Ministry of Finance tax guidance](https://www.chinatax.gov.cn/chinatax/c102414/c5216997/5216997/files/%E5%BB%B6%E7%BB%AD%E4%BC%98%E5%8C%96%E5%AE%8C%E5%96%84%E7%9A%84%E7%A8%8E%E8%B4%B9%E4%BC%98%E6%83%A0%E6%94%BF%E7%AD%96%E6%B1%87%E7%BC%96%EF%BC%882023%E5%B9%B4%E7%89%88%EF%BC%89-20231124113552902.pdf)

## Output

In the hypothetical unit-lot sensitivity the explicit option `fractional_entitlement="cash_in_lieu"` floors the share count following a corporate action and converts a fractional share into cash at the opening reference for pre-trade actions or the closing mark for later actions. The `fractional_cash` field reports this artificial settlement separately from dividends. The base historical model rejects fractional entitlements for explicit review.

The optional ETF argument `etf_reinvest_cash=True` spends all available cash at each subsequent monthly opening if a full lot and its costs fit and buys are allowed. It can deploy both dividends and residual opening cash after a price decline. The default holds distributions as cash. The `snapshots` table records each end-of-month position with its security identifier, share count, market value and fraction of total equity including cash.

The result has `trades` (per filled order), `actions` (mandatory exits), `path` (month-end data) and `summary`. Monetary columns use RMB. Commission, stock transfer fee, stamp duty and estimated spread cost sum to `execution_cost`. Spread cost is already included in trade consideration. `cash_flow` contains the signed all-in cash change. `turnover` is half of total buy and sell consideration divided by preceding month-end equity, with starting cash as the first denominator. It includes initial purchases. Annualized turnover is its mean times twelve. CAGR uses twelve holding months per year. Each block starts from cash. Maximum drawdown is zero or negative, based only on month-end valuations and starting capital. Comparison of a fee-free alternative portfolio with a net portfolio requires rerunning the corresponding ledgers because costs can change feasible orders.
