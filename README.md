# 四均匀紧偶圈的 anti-Ramsey 数 · Lean 4 形式化

本项目对应论文 *Anti-Ramsey numbers of 4-uniform tight even cycles* 中摘要末句使用 “may help solve” 的版本。用有限顶点集上的四元集合表示边，用单射的循环排列定义紧圈。

## 主定理

`AntiRamsey.antiRamsey_tightEvenCycle k hk` 是 Theorem 1.3 的证明。对每个 $k\geq1$，它给出充分大 $n$ 时的精确数值 $b(n)+3$ 和所有极值染色的等号刻画。`antiRamsey_tightEvenCycle_extremal` 将刻画推广到任意可判等的颜色类型。

证明由六点稳定性证书出发。若代表图中六点缺边圈的密度为正，则这些副本给出一个吹胀，其中有两页只沿同一遗漏边相交。由此得到任意 $k$ 的双页稳定性，再接论文的局部论证和最小度归约。主定理签名只要求 $k\geq1$。六点证书中的有限枚举用 `decide +native` 验证，公理审计相应列出 `Lean.ofReduceBool` 和 `Lean.trustCompiler`。

## 超图移除与引言渐近式

- `AntiRamsey.hypergraphRemoval r` 证明任意均匀度 $r$ 的非诱导超图移除引理。取 $r=4$ 即得定理 2.4。`AntiRamsey.partiteHypergraphRemoval r` 是各部大小相同的部式版本。
- `AntiRamsey.erdosSimonovitsSos` 证明定理 1.1。对 $r\geq2$ 且边集非空的固定 $r$ 均匀超图 $F$，它给出 $\operatorname{ar}(n,F)=\operatorname{ex}(n,F^{-})+o(n^r)$，其中 $F^{-}=\{F-e:e\in F\}$。

这两个证明的公理审计均只列出 `propext`、`Classical.choice` 和 `Quot.sound`。

## 证明对应关系

| 论文位置 | Lean 模块及证明 |
| --- | --- |
| 定义 1.2、引理 2.1 | `Basic`。奇二部模板、极值染色、代表图的存在与扩充、双页障碍的排除。 |
| 引理 2.2 | `Intersecting`。固定遗漏边及指定遗漏顶点集的带标号页计数。 |
| 定理 2.3、引理 2.5 | `CycleBlowup`、`DenseGrid`、`PageRotation`、`SixVertexParity`、`SixVertexStability`、`C6DensityCertificate`、`SixPageTransfer`、`Theorem`。从六点定量估计证明所有相关长度的删边紧圈稳定性和双页稳定性。 |
| 定理 2.4 | `TaoRegularity`、`TaoCountingComplete`、`TaoRemoval`、`PartiteRemoval`、`HypergraphRemoval`。分层强正则、好原子计数、部式删边和普通移除。 |
| 引理 2.6 | `LocalExtensionBase`、`EmbeddingCompletion`、`LocalExtension`。核对四种双色配置的六点证书，扩展到任意 $k\geq1$，并证明定量下界。 |
| 命题 2.7 | `ExternalLink`。完整的双色链接稳定性，含冲突点对的计数、删边和单色点对链接稳定性。 |
| 引理 3.1 | `Successor`。两种部型中的换点补全、缺边与颜色冲突计数，以及新集合所需的度数条件。 |
| 引理 3.2 | `Reachability`。四次换点后无序四元集合的同色例外上界。 |
| 引理 4.1 | `CyclicParity`、`LowerBound`。验证循环窗口奇偶性、模板计数和完整的 $b(n)+3$ 下界。 |
| 引理 4.2 | `ProgressiveInduction`、`Reduction`。逐点删除的盈余论证、最小度归约及等号情形。 |
| Claim 4.3 | `BestPartition`。最大交集划分的边差与平衡估计、链接密度下界。 |
| Claim 4.4 | `LinkStability`、`VertexDegree`。从双色配置到带标号页的双计数，以及顶点错误度数上界。 |
| Claim 4.5 | `Propagation`、`Finish`。每种部型的好偶四元集同色，代表图中每类至多保留一条好边。 |
| Claim 4.6 | `PairDegree`。同部和跨部两类坏点对的度数上界。 |
| Claims 4.7、4.8 和定理 1.3 | `Charging`、`Finish`、`Assemble`、`Theorem`。势函数计数、轻重分类、参数选择、上界和等号刻画。 |
| 定理 1.1 | `ErdosSimonovitsSos`、`HypergraphRemoval`。由一般非诱导超图移除推出引言引用的渐近式。 |

证明出处和计算信任的范围见 [DEPENDENCIES.md](DEPENDENCIES.md)。

## 构建和检查

工具链为 Lean 4.27.0-rc1，依赖同版本的 Mathlib。

```sh
lake build
lake env lean Audit.lean
```

也可在 Windows 上用同版本 Mathlib 的预编译依赖直接复验。将 `-MathlibPackages` 指向包含 `mathlib`、`batteries` 等目录的 Lake 包目录。若系统的默认 Lean 版本不同，用 `-Lean` 指定可执行文件。

```powershell
./verify.ps1 -MathlibPackages "path/to/.lake/packages"
```

`Audit.lean` 打印关键定理的公理依赖。主定理、超图移除和引言渐近式均可通过 `import AntiRamsey` 使用。
