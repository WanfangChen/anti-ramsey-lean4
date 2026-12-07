# 外部定理与证明依赖

## 定理 2.3 与六点稳定性

原稿定理 2.3 来自 CHLZZ 定理 1.1 和 1.3。本项目从六点情形重证原稿需要的删边紧圈稳定性。CHLZZ 附录 A.2 的整数不等式在 15 位编码的六点补对图上穷举验证，并检查零松弛图恰好是奇二部模板。附录 A.3 的平均论证在 Lean 中给出显式有限和界，允许少量六点缺边圈。 [CHLZZ，定理 1.1、1.3、引理 3.7 及附录 A](https://arxiv.org/html/2606.22828v1)

由六点禁形的密度界、CHLZZ 引理 2.5 的吹胀嵌入、两页共用遗漏边的构造和定量奇偶重建，可推出任意相关长度的稳定性。证明入口为 `chlzzStability`、`denseTwoPageStability` 和 `antiRamsey_tightEvenCycle`。其中六点有限检查用 `decide +native`，依赖 `Lean.ofReduceBool`、`Lean.trustCompiler`。平均、重标号、吹胀和其余证明均用演绎证明完成。 [CHLZZ，引理 2.5 和 3.3](https://arxiv.org/html/2606.22828v1)

## 顶点链接

原稿引理 2.6 对应 CHLZZ 引理 4.10，Lean 中的 `chlzzLocalExtension` 对所有 $k\geq1$ 成立。原稿命题 2.7 对应 CHLZZ 命题 4.2，Lean 中的 `chlzzLinkStability` 用有限双计数、Cauchy–Schwarz 和删去点对上的较小颜色邻域来完成。 [CHLZZ，第 4 节](https://arxiv.org/html/2606.22828v1#S4)

## 定理 2.4 与引言定理 1.1

`AntiRamsey.partiteHypergraphRemoval r` 证明任意均匀度 $r$ 下各部大小相同的部式移除引理，`AntiRamsey.hypergraphRemoval r` 证明普通非诱导超图移除引理。证明沿用 Tao 的强正则与计数论证。`TaoRegularity` 给出按面阶数构造粗细分区的统一复杂度界。`TaoCountingComplete` 完成超图束上的好原子计数归纳。`TaoAtomCountingBridge` 将差异度估计和初始部式赋值接到该计数引理，再由 `TaoRemoval` 提升并删除坏面，最后通过 `PartiteRemoval` 得到普通移除。定理 2.4 取 $r=4$。 [Tao，Theorem 1.13、Corollary 1.14 与第 2–4 节](https://arxiv.org/pdf/math/0503572)

`AntiRamsey.erdosSimonovitsSos` 将一般移除引理代入 `erdosSimonovitsSos_of_removal`，得到引言的渐近式。证明逐一处理删边模式。固定遗漏边后，无彩虹 $F$ 染色的同一代表图中，具有该遗漏边的两页必在遗漏边之外相交，由此估计副本数并逐个移除。`turanDeletionFamily_le_antiRamsey` 给出对应下界。 [Erdős–Simonovits–Sós，定理 2](https://www.renyi.hu/~p_erdos/1975-05.pdf)

`Audit.lean` 对 `partiteHypergraphRemoval`、`hypergraphRemoval` 和 `erdosSimonovitsSos` 的公理检查均只列出 `propext`、`Classical.choice` 和 `Quot.sound`。主定理的审计额外列出六点证书计算使用的 `Lean.ofReduceBool` 和 `Lean.trustCompiler`。
