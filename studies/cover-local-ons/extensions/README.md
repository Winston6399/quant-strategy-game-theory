# 在线投资组合的七组后续研究

每轮结束后才知道资产回报。与事后最优的固定比例组合相比，在保留多少历史、使用多少计算的条件下，能把累计对数财富损失控制在什么范围？下列工作稿从不同的假设出发。阅读每份结论时请保留其概率条件、收益模型与计算模型。

| 研究问题 | 稿件 | 复核入口 |
|---|---|---|
| 以指定的成功概率控制累积遗憾 | [随机曲率](random-curvature/random-curvature.pdf) | [说明](random-curvature/) |
| 确定性鞍点策略能保留哪些调仓方向 | [鞍点压缩](saddle-volume/main.pdf) | [算法与形式化范围](saddle-volume/) |
| 重复遇到低收益轮次时如何改进界 | [二次下界](hybrid-path/hybrid-path.pdf) | [数值检查](hybrid-path/check_hybrid_path.py) |
| 收益支持形成未知的嵌套层级 | [分层组合](laminar/hierarchy-portfolios.pdf) | [枚举检查](laminar/verify.py) |
| 收益位于未标记的多个平面 | [平面算法](planes/fast-universal-portfolios.pdf) | [复算](planes/REPRODUCE.md) |
| 后验变化如何影响所需样本量 | [后验抽样](posterior-barrier/posterior-sample-lower-bound.pdf) | [扰动核验](posterior-barrier/check_perturbation.py) |
| 只做一次不精确拟牛顿迭代 | [论文源码](one-step/main.tex) | [复算](one-step/REPRODUCE.md) |

在各子目录中用 Python 运行相应的检查程序。保留断言。外部市场数据需从原始来源另行取得。Lean 文件覆盖部分声明，完整算法的复杂度与数学推导仍需人工复核。以上为理论研究与演示，不能从遗憾界推出实际盈利。

These are AI-assisted research materials. OpenAI Codex contributed to derivations, code, checks and writing. The results are working claims for independent review. No peer review or priority is claimed.
