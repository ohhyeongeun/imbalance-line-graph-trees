[한국어](DESIGN.md) · [English](DESIGN.en.md) · [简体中文](DESIGN.zh.md)

# Palomar 迁移设计方案——最小范围（仅线图）

日期：2026-12-11
目标：formal-conjectures PR #9689 的 `line_graph_of_tree`（KS23 猜想 5.2）
范围决定：仅注册这一个定理。不注册块图（block graph）的一般定理（猜想 5.1）和 Raoui 定理 1 的一般形式，证明内部也不引入一般的块（block）理论。

## 1. 目标与完成条件

在 Palomar Registry 中注册以下命题的完整 Lean 证明。

```lean
theorem line_graph_of_tree (G : SimpleGraph V) (hG : G.IsTree) :
    IsImbalanceGraphic G.lineGraph
```

完成条件：

- 公开 GitHub 仓库的固定提交（40 位 SHA）中包含 `Challenge.lean`、`Solution.lean`、`comparator.json`、`formalization.yaml`。
- `lake build` 和 `lake comparator` 通过。
- Solution 使用的公理仅有 `propext`、`Classical.choice`、`Quot.sound`（禁止 `sorry`、`native_decide`）。
- 提交前通过 Palomar preflight，且仅在本人的明确指示下注册。

## 2. 为什么最小范围可行

Raoui 的证明由定理 1（块正则（blockwise regular）图的边索引 realizer）→ 推论 3（块图）→ 推论 5（L(T)）构成。在最小范围内，将这条链特化到 L(T)，不借助一般的块概念，仅用树的结构复现 transition 构造。

两个关键观察：

1. **imbalance 的简化。** L(T) 的边对应长度为 2 的路径 u–v–w（u、w 是 v 的不同邻居），其 imbalance 为
   |deg_L(vu) − deg_L(vw)| = |(deg v + deg u − 2) − (deg v + deg w − 2)| = |deg u − deg w|
   即 realizer H 的顶点“角（corner）”c = (v; {u, w}) 的目标度数为 |deg u − deg w|。
2. **块是显式的。** L(T) 的块恰好是每个度数 deg v ≥ 2 的顶点 v 对应的团 K_v（内部度数为 deg v − 1）。block–cut forest 与 T 的细分相同，因此 Raoui 的投影论证可翻译为“T 中的非回溯（nonbacktracking）walk”。

## 3. 证明设计（特化到 L(T) 的 transition 构造）

### 3.1 对象

- **角（corner）**：c = (v; {u, w})，u ≠ w，vu, vw ∈ E(T)。与 E(L(T)) 等同。是 H 的顶点集。
- **桩（stub）**：附着在角 c 一侧（side）的半边。c = (v; {u, w}) 的 u 侧桩以 u 的邻居 x ≠ v 为索引，其个数为 deg u − 1。w 侧有 deg w − 1 个。（这是 Raoui 公式 |S_u(e)| = deg(u) − ρ(B) 的特化：deg_L(vu) − (deg v − 1) = deg u − 1。）
- **Q-边**：桩 (c, u 侧, x) 与角 c′ = (u; {v, x}) 的 v 侧桩配对。这是桩集上的无不动点对合（involution）σ。
- **配对（pairing）**：在每个角 c 处，将 u 侧桩与 w 侧桩任意配成 min(deg u − 1, deg w − 1) 对。记已配对桩上的对合为 τ。每个角处未配对（unpaired）桩的个数为 |deg u − deg w|，与目标度数相等。

### 3.2 交替路径（alternating path）与 realizer

考虑以桩为顶点、以 Q-边（σ）和配对边（τ）为边的图 A。所有顶点的度数为 1 或 2，度数为 1 的顶点恰好是未配对桩。

- **无环**：A 中的环给出 σ 与 τ 交替出现的闭 walk，将其投影到 T 得到非回溯闭 walk，而这在树中不可能。因此 A 的连通分支都是路径，两个端点均为未配对桩。
- **H 的定义**：若未配对桩 s、t 是 A 的同一路径分支的两个端点，则在 s 所附着的角与 t 所附着的角之间放置 H 的一条边。
- **无环路（loop）、无重边（parallel）**：在同一角起止的路径，或连接同一对角的两条路径，都会与到 T 的非回溯投影的唯一性相冲突（Raoui 投影引理的特化）。
- **度数计算**：与角 c 关联的 H-边与 c 的未配对桩一一对应，因此 deg_H(c) = |deg u − deg w|。imbalance 为 0 的情形原样保留为孤立顶点。

### 3.3 组装为 IsGraphic

将 H 的顶点（角）重标记（relabeling）为 `Fin |E(L(T))|` 后，度数多重集与 imbalanceMultiset (L(T)) 相等，从而满足 `IsGraphic` 的存在条件。小情形（|E(T)| ≤ 1）下 L(T) 没有边，多重集为空，单独处理。

## 4. Lean 模块构成

从 Palomar starter template 开始（Lean v4.35.0-rc2 或更高版本，即可使用 `lake comparator` 的版本）。

| 文件 | 内容 |
|---|---|
| `Challenge.lean` | 从 PR #9689 文件中仅摘取 3 个定义和定理命题。移除 formal-conjectures 专有属性（`@[category]`、AMS）。仅 import Mathlib。允许 `sorry`。 |
| `Solution.lean` | 与 Challenge 相同的声明，附完整证明。 |
| `Imbalance/Basic.lean` | 角类型、deg_L 公式、imbalance = \|deg u − deg w\|、imbalanceMultiset 的角重索引。 |
| `Imbalance/Stub.lean` | 桩类型、σ 对合、配对存在性引理（抽象的部分匹配对合）、未配对个数计算。 |
| `Imbalance/Alternating.lean` | A 的定义、非回溯投影、排除环、路径端点的刻画、排除环路与重边。**最大难点。** |
| `Imbalance/Realizer.lean` | H 的构造、度数计算、`Fin n` 重标记、最终组装。 |
| `comparator.json` | 比较对象声明：定理和 3 个定义。 |
| `formalization.yaml` | 来源（KS23、Raoui）、AI 使用披露、MSC 05C07/05C75、math.CO 等。 |

设计原则：

- 配对不抽象为显式函数，而是抽象为“满足性质的对合的存在性”，使任意选择的细节不泄漏到后续证明中。
- A 的连通分支分析直接建立在 Mathlib Walk API 之上。Mathlib 中没有“度数 ≤ 2 的图的分支是路径”这一一般理论，因此仅在本项目内证明所需的程度。
- 作为替代方案，也考虑用 σ∘τ（两个对合的复合）的轨道（orbit）定义端点对应，但路径式定义与 Raoui 原文的对应更明确，故优先采用。

## 5. 分阶段计划与中止标准

1. **骨架（半天）**：用 template 创建仓库，移植 Challenge，确认 comparator 能在 `sorry` 状态下运行。——结束标准：满足 preflight 的机械性要求。
2. **Basic + Stub（1–3 天）**：角、桩的定义，度数公式，配对引理。在小树（star、path、double star）上用 Python 模拟构造，数值验证配对选择是否可任意。——结束标准：形式化到“未配对个数 = 目标度数”。
3. **Alternating（核心，3–10 天）**：投影论证与环路、重边的排除。——**go/no-go 节点**：若在此受阻，则转而经由一般块理论（将 TauCeti `IsBlock` API 用作 Solution 依赖）或中止。
4. **组装与打包（1–2 天）**：realizer 度数、重标记、formalization.yaml、确认 `#print axioms`、preflight、提交。

时长是假定有 AI 辅助的粗略估计，第 3 阶段主导整体日程。

## 6. 风险

- **来源稳定性**：Raoui 稿件仅确认了 ResearchGate 版本。在 formalization.yaml 中注明其为非 arXiv 预印本，并在可能时于提交前重新确认更稳定的来源（是否已登载 arXiv）。
- **抢先注册**：形式化期间他人可能先行注册。提交前夕再次检索 registry。
- **注册的永久性**：Palomar 注册是 append-only 记录。提交前确定元数据（作者标注、AI 披露范围）。
- **#9689 的处理**：与本设计并行，用已准备的回复关闭 PR 并留下正在 Palomar 审查中的说明为宜。但避免承诺注册的表述。

## 7. 下一步行动

1. 决定仓库名称与是否公开（例：`ohhyeongeun/imbalance-line-graph-trees`）。
2. 创建 template 骨架并移植 Challenge。
3. 决定是否发布 #9689 的回复。
