# 小账户低估值选股，跌出第几名才换仓？

用 2016–2025 年沪深 300 历史成分中的沪深主板股票，比较三种账户的五个卖出门槛与华泰柏瑞沪深 300 ETF（510300）。股票按当时已披露的归母净利润 TTM 除以当期总市值排序。最多持有十只股票，每月只从前十买入，旧股跌出给定门槛才卖。对每笔交易计佣金、最低收费、成交偏差和当期税费，按未复权成交价买整手。

**在后五年的四次实际模拟换仓中，第 10 名相对第 11 名的后续月内收益差，只有一次覆盖两笔成交成本。** 四次均符合“旧股从第十降至第十一、新股进入前十恰排第十、两腿均成交”。固定宽限至第 20 名减少了换手，并在后五年提高了净值。训练期最优门槛在三个账户中都是第 10 名。两段给出的不同结果，以及宽阔的配对区间，限制了对未来最优名次的判断。

| 初始资金 | 单仓替换门槛¹ | 2021–2025 年化，跌出前 10 卖 | 跌出前 20 卖 | 510300 持有、分红留现金 |
|---:|---:|---:|---:|---:|
| 2 万元 | 0.652% | 6.92% | 9.66% | −0.60% |
| 10 万元 | 0.252% | 9.87% | 10.77% | −0.62% |
| 50 万元 | 0.202% | 10.18% | 11.06% | −0.62% |

¹ 假设按初始资金的十分之一换一个等额仓位，含规费佣金每边万 2.5、单笔最低 5 元、完整买卖价差 10 bp，采用 2023-08-28 之后的税制。1 bp 等于 0.01%。历史回测按各笔实际成交额和当日税制计算。表中收益已扣模拟交易成本，个人股息税前。

[中文研究解读](研究解读.md) · [英文工作论文 PDF](paper/main.pdf) · [研究方案](PROTOCOL.md) · [逐项费率与文献依据](sources.md)

## 复现

在项目根目录使用 Python 3.13、curl 和下列固定版本。首次完整运行下载约 883 MB 的股票归档、ETF 分钟行情与分红记录，需访问 Hugging Face 和东方财富。历史行情与分红由发布方提供。可发布压缩包包含原始数据入口、生成脚本及汇总结果，原始供应商文件与两个行情面板在本地生成。

```bash
python -m pip install -r requirements.txt
python reproduce.py
```

上面命令复现了财报版本、交易账本、历史主结果、稳健性和论文表图，并验证行情面板的内容指纹。使用已有归档或已构建面板时，可执行以下命令。

```bash
python reproduce.py --archive PATH_TO_CN_DATA_ZIP --actions PATH_TO_ACTIONS_CSV
python reproduce.py --existing-panels --archive PATH_TO_CN_DATA_ZIP
```

单独重算核心结果只需标准库和两个月度输入。以下命令依次生成分组结果、真实双边订单诊断、逐年重置与 ETF 分红复投比较。持仓、逐笔成交以及逐月股票排名可据此在本地审计。

```bash
python analyze.py data_pipeline/generated/stock_panel.csv.gz benchmark/local/etf_monthly.csv
python -m research.actual_pairs
python -m research.robustness data_pipeline/generated/stock_panel.csv.gz benchmark/local/etf_monthly.csv
```

进入 `paper/` 连续运行两次 `pdflatex -halt-on-error main.tex` 可重新生成工作论文。论文表格与图形坐标已经随源码附入。完整运行使用固定股票快照及 ETF 分钟快照；若实时分红表发生修订，复现程序会报告输入指纹差异。[股票数据与公司行动审计](data_pipeline/README.md) · [ETF 数据与分红核对](benchmark/README.md) · [执行引擎和字段](engine/README.md)

## 结果文件

| 文件 | 含义 |
|---|---|
| [performance.csv](results/performance.csv) / [selection.csv](results/selection.csv) | 分训练、测试，三档资金、五个执行情景和六个策略，年化增长、最大月末回撤、现金、换手、分项成本及训练排名 |
| [monthly.csv](results/monthly.csv) | 各策略基准情景的逐月净值、收益、持仓数、现金、成交额和费用 |
| [contrasts.csv](results/contrasts.csv) / [scale_interaction.csv](results/scale_interaction.csv) | 同月配对的年化对数收益差及区间；后者为探索性跨账户差中之差 |
| [rank_pair_summary.csv](results/rank_pair_summary.csv) / [actual_switches.csv](results/actual_switches.csv) | 当月第十与第十一的后续收益差、降名子样本以及账本中两张订单的实际费用 |
| [hurdles.csv](results/hurdles.csv) / [conditional_ranks.csv](results/conditional_ranks.csv) | 不同佣金和价差的换仓门槛；假定收益随名次线性衰减时的临界名次 |
| [annual_resets.csv](results/annual_resets.csv) / [etf_cash_reinvestment.csv](results/etf_cash_reinvestment.csv) | 逐年从现金重启、ETF 月度整手复投的敏感性 |
| [cost_attribution.csv](results/cost_attribution.csv) / [concentration.csv](results/concentration.csv) | 保持订单不变、把费用返还现金后的财富差分解，及银行业权重和持仓集中度 |
| [block_sensitivity.csv](results/block_sensitivity.csv) / [run.json](results/run.json) | 配对区间的 3/6/12 个月块长，以及样本划分与面板 SHA-256 |

## 发布信息

这是对历史样本的工作论文与可复现代码。日期切分固定在本项目运行前，未经外部预注册。候选名次网格、经纪费率、成交偏差与 ETF 分红处理均在方案及论文中说明。对历史成分、公司行动、二手快照及个人股息税的限制见正文。

论文源文件预留作者行。公开发布时须由实际作者确认署名、版本和许可。数据各自沿用供应方条款。OpenAI Codex 辅助实现、分析与写作。
