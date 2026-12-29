# 排名跌出前十后，换仓能赚回成本吗？

这项研究跟踪三个规模的模拟账户。每次比较从同一旧仓和现金出发，分别继续持有或按预定限价尝试买入新股。2016–2020 年沪深 300 的 57 个配对用于拟合，2021–2025 年中证 500 用于主要检验。中证 1000 及 2026 年 1–8 月的结果属于追加检验。[中文研究结果](研究结果.md) · [复算说明](REPLICATION.md)

**这组数据未能确定第十名跌到第几名就值得卖。** 在 2 万元账户，中证 500 的 65 个可比较配对占 42 个决策月。冻结模型相对始终持有每个日历月少 58.3 个基点，95% 区间为 −136.9 至 +28.5。相对始终尝试换仓少 43.3 个基点，区间为 −176.7 至 +73.7。单位是单个 2,000 元仓位的收益差。换仓后未投资现金的占比更容易预测，其预测平均绝对误差为 1.75 个百分点。[换仓检验](results/policy_value.csv) · [现金预测](results/cash_forecast.csv)

| 2021–2025 年中证 500 连续账户，五年复合年化收益 | 2 万元 | 10 万元 | 50 万元 |
|---|---:|---:|---:|
| 跌出前 10 名卖 | 4.75% | 5.66% | 5.73% |
| 跌出前 20 名卖 | 10.32% | 10.23% | 10.43% |
| 冻结模型 | 5.18% | 5.10% | 5.31% |
| 同指数 ETF（510500），分红复投 | 4.70% | 4.65% | 4.65% |
| 沪深 300 ETF（510300），分红复投 | −0.49% | −0.55% | −0.53% |

连续账户按实际模拟持仓、整手约束、佣金、成交偏差和当期税费记账。第 20 名的规则在这段路径上领先。2 万元账户的模型相对 510500 年化对数收益差为 +0.46 个百分点，95% 区间为 −14.62 至 +15.45。[完整账户与回撤](results/portfolio_summary.csv) · [两只 ETF 的条款与比较](STYLE_BENCHMARK.md)

## 阅读与复现

- [冻结研究设计](STUDY_PLAN.md)、[中证 1000 追加设计](EXTENSION_PLAN.md)与[后续八个月检验](TIME_EXTENSION.md)说明不同结果在何时确定、能回答什么问题。
- [执行规则](PORTFOLIO.md)、[逐股票价差检验](SPREAD_CHECK.md)与[第一手购买门槛检验](BOUNDARY.md)说明费用、现金与订单成交条件。
- [从原始数据开始复现](REPLICATION.md)列出数据获取、脚本、核验与图表生成步骤。[数据说明](data/README.md)与[公司行动更正](data/CORRECTIONS.md)记录数据来源、覆盖及检查。
- 开盘成交由日行情近似，训练配对少，不同指数共享市场冲击。本研究未使用真实券商订单。

## English

The study asks when a small A-share investor should retain a stock that drops outside the top ten by reported earnings yield. Matched portfolios start with identical holdings and cash. The proposed rule missed its two prespecified performance targets in the CNY 20,000 CSI 500 validation account. Its forecast of the uninvested cash share after an attempted replacement had a mean absolute error of 1.75 percentage points. The repository also compares fixed exit ranks with tradable CSI 300 and CSI 500 funds. Working paper · [Replication instructions](REPLICATION.md) · [Study protocol](STUDY_PLAN.md)


## 公开复算范围

从上层 rank-buffer-study 目录运行模块。这里提供方法、模拟结果及重建脚本。未附行情包、完整公司行动表和下载缓存。另附两条经公告核对的更正，出处见 [更正记录](data/CORRECTIONS.md)。重建外部输入后再运行相应实验。原工作稿的排版文件单独保存。主检验没有确定优于持有或尝试换仓的规则。历史模拟结果不构成操作建议。

These are AI-assisted research materials. OpenAI Codex contributed to derivations, code, checks and writing. The results are working claims for independent review. No peer review or priority is claimed.
