[한국어](DESIGN.md) · [English](DESIGN.en.md) · [简体中文](DESIGN.zh.md)

# Palomar 이전 설계안 — 최소 범위 (line graph만)

작성일: 2026-12-11
대상: formal-conjectures PR #9689의 `line_graph_of_tree` (KS23 Conjecture 5.2)
범위 결정: 이 정리 하나만 등록한다. block graph 일반 정리(Conjecture 5.1)와 Raoui Theorem 1의 일반형은 등록하지 않으며, 증명 내부에서도 일반 block 이론을 도입하지 않는다.

## 1. 목표와 완료 조건

Palomar Registry에 다음 진술의 완성된 Lean 증명을 등록한다.

```lean
theorem line_graph_of_tree (G : SimpleGraph V) (hG : G.IsTree) :
    IsImbalanceGraphic G.lineGraph
```

완료 조건:

- 공개 GitHub 저장소의 고정 커밋(40자 SHA)에 `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`이 있다.
- `lake build`와 `lake comparator`가 통과한다.
- Solution의 공리는 `propext`, `Classical.choice`, `Quot.sound`뿐이다 (`sorry`, `native_decide` 금지).
- 제출 전 Palomar preflight를 통과하고, 등록은 본인의 명시적 지시로만 한다.

## 2. 왜 최소 범위가 가능한가

Raoui의 증명은 Theorem 1(blockwise regular 그래프의 edge-indexed realizer) → Corollary 3(block graph) → Corollary 5(L(T))로 이어진다. 최소 범위에서는 이 사슬을 L(T)에 특화해, 일반 block 개념 없이 트리 구조만으로 transition 구성을 재현한다.

핵심 관찰 두 가지:

1. **imbalance의 단순화.** L(T)의 간선은 길이 2 경로 u–v–w(u, w는 v의 서로 다른 이웃)에 대응하고, 그 imbalance는
   |deg_L(vu) − deg_L(vw)| = |(deg v + deg u − 2) − (deg v + deg w − 2)| = |deg u − deg w|
   이다. 즉 realizer H의 정점인 "코너" c = (v; {u, w})의 목표 차수는 |deg u − deg w|다.
2. **블록이 명시적이다.** L(T)의 블록은 deg v ≥ 2인 정점 v마다의 clique K_v(내부 차수 deg v − 1)뿐이다. block–cut forest는 T를 세분한 것과 같아서, Raoui의 projection 논증이 "T에서의 nonbacktracking walk"로 번역된다.

## 3. 증명 설계 (L(T) 특화 transition 구성)

### 3.1 객체

- **코너(corner)**: c = (v; {u, w}), u ≠ w, vu, vw ∈ E(T). E(L(T))와 동일시한다. H의 정점 집합이다.
- **스텁(stub)**: 코너 c의 한쪽 변(side)에 붙은 half-edge. c = (v; {u, w})의 u-쪽 스텁은 u의 이웃 x ≠ v로 색인되고, 그 개수는 deg u − 1이다. w-쪽은 deg w − 1개다. (Raoui의 |S_u(e)| = deg(u) − ρ(B) 공식의 특화: deg_L(vu) − (deg v − 1) = deg u − 1.)
- **Q-간선**: 스텁 (c, u-쪽, x)는 코너 c′ = (u; {v, x})의 v-쪽 스텁과 짝을 이룬다. 이는 스텁 집합 위의 고정점 없는 대합(involution) σ다.
- **pairing**: 각 코너 c에서 u-쪽 스텁과 w-쪽 스텁을 min(deg u − 1, deg w − 1)쌍만큼 임의로 짝짓는다. 짝지어진 스텁 위의 대합을 τ라 한다. 짝지어지지 않은(unpaired) 스텁 수는 코너마다 |deg u − deg w|로, 목표 차수와 같다.

### 3.2 alternating path와 realizer

스텁을 정점으로 하고 Q-간선(σ)과 pairing 간선(τ)을 간선으로 하는 그래프 A를 생각한다. 모든 정점의 차수가 1 또는 2이고, 차수 1인 정점은 정확히 unpaired 스텁이다.

- **사이클 없음**: A의 사이클은 σ와 τ가 번갈아 나타나는 닫힌 walk를 주고, 이를 T에 사영하면 nonbacktracking 닫힌 walk가 되어 트리에서 불가능하다. 따라서 A의 컴포넌트는 모두 path이고, 양 끝점은 unpaired 스텁이다.
- **H의 정의**: unpaired 스텁 s, t가 A의 같은 path 컴포넌트의 양 끝점이면, s가 붙은 코너와 t가 붙은 코너 사이에 H의 간선을 둔다.
- **loop·parallel 없음**: 같은 코너에서 시작·종료하는 path, 또는 같은 코너 쌍을 잇는 두 path는 T에서의 nonbacktracking 사영의 유일성과 충돌한다(Raoui의 projection lemma 특화).
- **차수 계산**: 코너 c에 incident한 H-간선은 c의 unpaired 스텁과 일대일 대응하므로 deg_H(c) = |deg u − deg w|다. 0인 imbalance는 고립 정점으로 그대로 남는다.

### 3.3 IsGraphic으로의 조립

H의 정점(코너)을 `Fin |E(L(T))|`로 relabeling하면 degree multiset이 imbalanceMultiset (L(T))와 같아져 `IsGraphic`의 존재 조건을 만족한다. 작은 경우(|E(T)| ≤ 1)는 L(T)에 간선이 없어 빈 multiset이 되며 따로 처리한다.

## 4. Lean 모듈 구성

Palomar starter template에서 시작한다(Lean v4.35.0-rc2 이상, `lake comparator` 사용 가능 버전).

| 파일 | 내용 |
|---|---|
| `Challenge.lean` | PR #9689 파일에서 정의 3개와 정리 진술만 발췌. formal-conjectures 전용 속성(`@[category]`, AMS)은 제거. Mathlib만 import. `sorry` 허용. |
| `Solution.lean` | Challenge와 같은 선언, 완성된 증명. |
| `Imbalance/Basic.lean` | 코너 타입, deg_L 공식, imbalance = \|deg u − deg w\|, imbalanceMultiset의 코너 재색인. |
| `Imbalance/Stub.lean` | 스텁 타입, σ 대합, pairing 존재 보조정리(추상적인 부분 매칭 대합), unpaired 개수 계산. |
| `Imbalance/Alternating.lean` | A의 정의, nonbacktracking 사영, 사이클 배제, path 끝점 특성화, loop·parallel 배제. **최대 난관.** |
| `Imbalance/Realizer.lean` | H의 구성, 차수 계산, `Fin n` relabeling, 최종 조립. |
| `comparator.json` | 비교 대상 선언: 정리와 정의 3개. |
| `formalization.yaml` | 출처(KS23, Raoui), AI 사용 공개, MSC 05C07/05C75, math.CO 등. |

설계 원칙:

- pairing은 명시적 함수가 아니라 "성질을 만족하는 대합의 존재"로 추상화해, 임의 선택의 세부사항이 이후 증명에 새지 않게 한다.
- A의 컴포넌트 분석은 Mathlib Walk API 위에 직접 쌓는다. 차수 ≤ 2 그래프의 컴포넌트가 path라는 일반론은 Mathlib에 없으므로, 이 프로젝트 안에서 필요한 만큼만 증명한다.
- 대안으로 σ∘τ의 orbit(대합 두 개의 합성)으로 끝점 대응을 정의하는 방식도 검토하되, path 기반 정의가 Raoui 원문과 대응이 명확해 우선한다.

## 5. 단계별 계획과 중단 기준

1. **골격 (반나절)**: template으로 저장소 생성, Challenge 이식, comparator가 `sorry` 상태로 도는지 확인. — 종료 기준: preflight의 기계적 요건 충족.
2. **Basic + Stub (1–3일)**: 코너·스텁 정의, 차수 공식, pairing 보조정리. 작은 트리(star, path, double star)에서 구성을 Python으로 흉내 내 pairing 선택이 임의여도 되는지 수치 검증. — 종료 기준: unpaired 개수 = 목표 차수까지 형식화.
3. **Alternating (핵심, 3–10일)**: 사영 논증과 loop·parallel 배제. — **go/no-go 지점**: 여기서 막히면 일반 block 이론(TauCeti `IsBlock` API를 Solution 의존성으로 사용) 경유로 전환하거나 중단한다.
4. **조립과 포장 (1–2일)**: realizer 차수, relabeling, formalization.yaml, `#print axioms` 확인, preflight, 제출.

기간은 AI 보조를 전제로 한 거친 추정치이며, 3단계가 전체 일정을 지배한다.

## 6. 리스크

- **출처 안정성**: Raoui 원고는 ResearchGate 버전만 확인했다. formalization.yaml에 비-arXiv preprint로 명시하고, 가능하면 더 안정적인 출처(arXiv 등재 여부)를 제출 전에 재확인한다.
- **선행 등록**: 형식화 기간 중 다른 사람이 먼저 등록할 수 있다. 제출 직전에 registry를 다시 검색한다.
- **등록의 영구성**: Palomar 등록은 append-only 기록이다. 메타데이터(저자 표기, AI 공개 범위)를 제출 전에 확정한다.
- **#9689 처리**: 이 설계와 병행해, 준비된 답글로 PR을 닫고 Palomar 검토 중임을 남기는 것이 좋다. 단, 등록을 약속하는 표현은 피한다.

## 7. 다음 행동

1. 저장소 이름과 공개 여부 결정 (예: `ohhyeongeun/imbalance-line-graph-trees`).
2. template 골격 생성과 Challenge 이식.
3. #9689 답글 게시 여부 결정.
