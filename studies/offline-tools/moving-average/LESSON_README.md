# 配置实验入口

Python 3.10 及以上，只使用标准库。将 lesson_config.py 与 quant_demo.py 放在同一文件夹。

本入口始终生成同一组人工价格，不读取真实行情，不联网，不交易。

在本文件夹打开终端，逐条运行：

```powershell
python lesson_config.py --out lesson_base
python lesson_config.py --weight 0.15 --out lesson_half_weight
python lesson_config.py --slippage 0.002 --out lesson_high_cost
python lesson_config.py --fast 10 --slow 60 --out lesson_fast10
```

每次仅改一个条件，使用不同输出目录，保留实验记录。相同人工数据上的优胜不构成策略有效的证据。

可用参数：--out、--cash、--weight、--fast、--slow、--fee-rate、--slippage。

比例使用小数：0.15 表示 15%，0.0003 表示 0.03%。不要输入百分号。

输出：

- synthetic_prices.csv：人工输入价格。
- equity.csv：逐日现金、持仓、权益和收盘回撤。
- decisions.csv：收盘决策。
- trades.csv：假设次日开盘成交的记录。
- summary.json：汇总与限制。
- manifest.json：参数、Python 版本、运行目录、数据与代码 SHA-256 指纹。

仓位参数只决定入场预算，不持续控制持仓市值比例。模拟使用浮点数，缺少真实市场的交易限制、公司行为和个人税费；回撤触发后的次日开盘可能跳空。指纹帮助检查文件是否相同，不保证内容正确或收益可信。

重复使用相同输出目录会覆盖同名结果文件。lesson_verified 是已经运行的人工数据示例。
