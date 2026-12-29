# 金融量化、交易策略与博弈论

这里收录交易策略的历史回测、投资与保险决策的数学模型，以及市场微观结构中的均衡推导。点击作品名可进入研究目录，查看假设、正文与相关材料。

## 后续研究与复算

- [在线投资组合的七组扩展](studies/cover-local-ons/extensions/)　随机曲率、确定性鞍点、低收益路径、结构化收益与后验抽样等。
- [小账户换仓研究第二版](studies/rank-buffer-study/v2/)　比较持有和尝试换仓，加入中证 500 与中证 1000 等检验，保留初版。
- [离线教学工具](studies/offline-tools/)　用人工数据演示基准比较与回测记账。

## 策略与回测

| 作品 | 研究问题与样本 | 直接阅读 |
| --- | --- | --- |
| [多等一天的收益从哪里来？](studies/csi300-timing-flexibility/) | 对沪深 300 调出的股票，收跌后推迟一天买入，收益有多少来自信号本身？在 25 批、465 个事件中，与同频率随机等待相比，每万元的平均增量为 3.81 元，按批次估计的 95% 区间跨过零。 | [中文论文](studies/csi300-timing-flexibility/多等一天的收益从哪里来.md) · [收益分解表](studies/csi300-timing-flexibility/results/timing_attribution.csv) · [独立仓库](https://github.com/Winston6399/csi300-timing-flexibility) |
| [小账户低估值选股，跌出第几名才换仓？](studies/rank-buffer-study/) | 旧股从第 10 名跌到第 11 名时，换仓能赚回交易成本吗？在 2021–2025 年样本中，符合条件的四次模拟换仓只有一次覆盖了双边成本。 | [中文解读](studies/rank-buffer-study/研究解读.md) · [四次换仓明细](studies/rank-buffer-study/results/actual_switches.csv) |

## 投资组合、交易执行与风险

| 作品 | 研究问题 | 直接阅读 |
| --- | --- | --- |
| [在线投资组合的历史压缩](studies/cover-local-ons/) | 投资者逐期分配资金时，怎样压缩历史计算，同时控制相对于事后最优固定权重组合的累计损失？两篇配套手稿分别处理一般收益序列和具有稀疏或低秩结构的序列。 | [一般序列 PDF](studies/cover-local-ons/unrestricted.pdf) · [稀疏与低秩序列 PDF](studies/cover-local-ons/portfolio-compression.pdf) |
| [从最优交易轨迹识别价格冲击](studies/kuno-execution-v2/) | 在有库存风险的固定买入任务中，哪些价格冲击模型会产生具有特定形状的最优交易轨迹？第二版涵盖离散和连续时间。 | [英文手稿 PDF](studies/kuno-execution-v2/main.pdf) · [算例核验脚本](studies/kuno-execution-v2/verify_certificates.py) |
| [给最终破产概率设上限后的最优分红](studies/ruin-constrained-dividends/) | 保险公司要把最终破产概率控制在给定水平，可以何时分红、支付多少？手稿给出指数赔款下的支付条件和一般赔款下的递推刻画。 | [英文手稿 PDF](studies/ruin-constrained-dividends/main.pdf) · [算例脚本](studies/ruin-constrained-dividends/check_examples.py) |

## 博弈论与市场微观结构

| 作品 | 研究问题 | 直接阅读 |
| --- | --- | --- |
| [Kyle 拍卖模型中的均衡约束](studies/kyle-two-auction/) | 在知情交易者与竞争性做市商的模型中，哪些信息和定价条件能约束交易策略的形状？研究笔记给出了带条件的结果，一般非线性均衡的唯一性仍是开放问题。 | [两轮模型推导](studies/kyle-two-auction/checkpoints.md) · [多轮模型的多项式策略分析](studies/kyle-two-auction/AUDIT.md) |

## 增加一项研究

在 `studies/` 下建立以研究主题命名的目录，在其中放入 `README.md` 和正文。涉及计算时，在该目录的 README 里写明数据来源、运行命令和预期生成的图表。最后在上面对应主题的表格里加一行，用相对路径链接到研究目录和最值得先读的文件。
