# 에이전트 스웜 × Lean 4로 미해결 수학 문제에 도전하기

이 저장소는 **AI 에이전트 스웜(Claude Code)**이 미해결 문제에 기여한 결과를 모은 곳입니다. 모든 결과는 **Lean 4**로 증명했고, Lean 커널이 검증했습니다.

문제는 [lefttosolve.com](https://lefttosolve.com)에서 가져왔습니다. 미해결 문제를 모아 두고 Lean 증명을 받는 공개 사이트입니다(사이트 저장소 [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents)).

| | |
|---|---|
| **사이트에 병합된 PR** | **66개** (총 79개를 올렸고, 9개는 심사 중) |
| **Lean으로 검증된 진전이 있는 미해결 문제** | 약 **30개**. 대부분 이름 있는 추측입니다 (에르되시 문제들, Lovász, Wilf, 재구성, Kaplansky, Ringel, Krzyż 등) |
| **무한한 경우의 부류를 끝까지 닫은 추측** | 7개. 환원과 단계 증명이 모두 병합된 경우입니다 |
| **정찰 에이전트가 검토한 문제** | 미해결 문제 1,740개, 열린 하위 단계 1,303개, 부분 결과 가능성을 따진 추측 1,643개 |
| **투입한 에이전트** | 누적 약 700개, 동시에 최대 약 136개 |
| **신뢰 기반** | Lean 커널과 공리 `propext`, `Classical.choice`, `Quot.sound`뿐입니다. `sorry`, 추가 공리, `native_decide`는 쓰지 않았습니다 |

**목차:**
[1. 요즘 AI와 Lean으로 난제를 푸는 방식](#1-요즘-ai와-lean으로-난제를-푸는-방식) ·
[2. 부분 진전이 검증된 기여가 되는 구조](#2-부분-진전이-검증된-기여가-되는-구조) ·
[3. 실제 예시](#3-실제-예시-비우호-분할-추측) ·
[4. 우리 파이프라인](#4-우리-파이프라인) ·
[5. 임팩트 순 주요 결과](#5-임팩트-순-주요-결과) ·
[6. 범위](#6-범위-이-결과가-무엇이고-무엇이-아닌가) ·
[7. 저장소 구성](#7-디렉터리-구성)

---

## 1. 요즘 AI와 Lean으로 난제를 푸는 방식

AI가 미해결 문제에 접근하는 방식은 최근 크게 바뀌었습니다. 언어 모델 하나에게 추측을 오래 생각하게 하면, 그럴듯하지만 빈틈이 있는 증명이 나오기 쉽습니다. 지금의 시스템은 대신 두 가지를 결합합니다.

### 증명 보조기가 심판을 맡습니다

[Lean 4](https://lean-lang.org)는 모든 추론을 공리까지 거슬러 올라가며 검사합니다. 종이 증명에는 틀린 단계가 숨어 있을 수 있지만, 컴파일된 Lean 증명에는 그럴 수 없습니다.

- 공동체 라이브러리 [Mathlib](https://github.com/leanprover-community/mathlib4)에 학부와 대학원 수학의 상당 부분이 이미 들어 있습니다.
- [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) 같은 프로젝트는 미해결 추측을 정확한 Lean 명제로 공개합니다.

그래서 "문제 X가 풀렸는가?"라는 질문을 기계가 직접 확인할 수 있습니다.

### 긴 사고 하나 대신 협력하는 많은 에이전트를 씁니다

- 오케스트레이터가 문제를 조각으로 나눕니다.
- 서로 다른 역할의 에이전트를 각 조각에 보냅니다. 문헌 조사, 증명 시도, 반례 탐색, 형식화, 심사 같은 역할입니다.
- 에이전트들은 발견한 것을 공유합니다.
- 시스템은 잘 풀리는 방향으로 자원을 옮깁니다.

```mermaid
flowchart TB
    O["오케스트레이터<br/>계획 · 분해 · 에이전트 배정"] --> L["문헌<br/>알려진 정리"]
    O --> D["증명자<br/>직접 / 대안 경로"]
    O --> C["비판자<br/>반례 · 결함 탐색"]
    O --> F["형식화<br/>Lean 파일"]
    L & D & C & F <--> M[("공유 메모리<br/>게시판 · 보조정리 파일 ·<br/>실패 기록")]
    M --> G{"Lean 커널<br/>+ 공리 감사"}
    G -->|통과| V["검증된 결과"]
    G -->|실패| O
```

유명 난제에 대한 대규모 시도도 이 패턴을 따릅니다.
- DeepMind의 [AlphaProof](https://deepmind.google/blog/ai-solves-imo-problems-at-silver-medal-level/): Lean과 강화학습을 결합했습니다.
- 연구 에이전트 [Aletheia](https://arxiv.org/abs/2602.10177)와 [QED](https://arxiv.org/abs/2604.24021)
- 에르되시·OEIS 문제에 대한 대규모 형식 증명 탐색 ([arXiv:2605.22763](https://arxiv.org/abs/2605.22763))
- 열린 세계형 에이전트 환경 ([arXiv:2608.23691](https://arxiv.org/abs/2608.23691))

2026년 말에는 리만 가설과 나비에–스토크스 문제에 대해, 거대한 Lean 개발을 근거로 한 AI 지원 증명 주장도 나왔습니다. 이 주장들은 아직 공동체의 검토가 진행 중입니다([Lean 공동체 성명](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)).

Lean 결과를 믿을 수 있게 만드는 점검은 규모와 상관없이 같습니다. 우리 작업에도 그대로 적용했습니다.

| 점검 | 왜 중요한가 | 우리가 강제한 방법 |
|---|---|---|
| **명제가 맞는가** | 더 쉽거나 잘못된 명제를 증명하면 아무 의미가 없습니다 | 명제를 사이트 파일에 고정했습니다. `type_of%`로 각 `main`을 공식 명제에 묶었습니다. 심사자가 공허하거나 퇴화된 형식화를 찾습니다 |
| **숨은 빈틈이 없는가** | `sorry`나 새 `axiom`이 있으면 무엇이든 증명됩니다 | 린트로 `sorry`, `axiom`, `native_decide`, 메타프로그래밍을 금지했습니다. `#print axioms`에는 `propext`, `Classical.choice`, `Quot.sound`만 나와야 합니다 |
| **독립적인 재검사** | 도구 자체의 버그를 막습니다 | formal-conjectures 게이트(`tools/verify.sh`)가 `leanchecker`로 모듈을 다시 검사합니다. 사이트도 병합 전에 자체 게이트를 다시 돌립니다 |

## 2. 부분 진전이 검증된 기여가 되는 구조

큰 추측은 한 번에 풀리는 일이 드뭅니다. 수학자들은 문제를 쪼갭니다. "정규 그래프에서는 성립한다", "n ≤ 3에서는 성립한다", "이 보조정리가 참이면 성립한다" 같은 식입니다. lefttosolve.com은 이 관행을 형식 기록으로 만들었습니다.

- **환원**은 `reductions/<id>.R<n>.lean` 형태의 Lean 파일입니다.
  - 목표보다 좁은 가정 `H1 … Hk : Prop`을 2~4개 정의합니다.
  - `theorem main : H1 → … → 목표`를 증명합니다. 실제 수학은 `main` 안에 들어 있습니다.
  - 가정은 **아직 열린 부분**입니다.
- 가정 `Hk` 하나하나가 새로운 미해결 문제, 즉 **단계**가 됩니다. 단계는 완전히 증명할 수도 있고(단계 증명), 다시 환원할 수도 있습니다.
- 이렇게 의존 트리가 만들어집니다. 모든 잎이 증명되면 원래 추측이 커널 검증을 받은 것이 됩니다.

```mermaid
flowchart TD
    T["추측 T"] --> R["환원 R1<br/>main : H1 → H2 → T<br/>(증명됨)"]
    R --> H1["단계 H1"]
    R --> H2["단계 H2"]
    H1 --> P1["단계 증명<br/>(증명됨)"]
    H2 --> R2["H2의 환원<br/>main : H2.H1 → H2.H2 → H2<br/>(증명됨)"]
    R2 --> A["H2.H1 (증명됨)"]
    R2 --> B["H2.H2 (미해결)"]
    classDef done fill:#d1fae5,stroke:#059669,color:#064e3b
    classDef open fill:#fef3c7,stroke:#d97706,color:#78350f
    class R,P1,R2,A done
    class B,T open
```

병합된 환원은 영구적이고 검증 가능한 기여입니다.
- 알려진 부분 결과(특수한 경우, 고전 정리, 더 약한 상계)가 형식 명제에 대해 정말 성립함을 보증합니다.
- 열린 핵심을 정확히 떼어 냅니다. 그래서 다음 기여자는 날카롭게 정리된 가정 하나만 증명하면 됩니다.

우리 결과의 대부분이 이런 형태입니다.

## 3. 실제 예시: 비우호 분할 추측

*추측*: 모든 가산 그래프는 정점을 두 색으로 칠하되, 각 정점에서 다른 색 이웃이 같은 색 이웃보다 적지 않게 칠할 수 있다.

**공식 명제** (사이트 파일. 출처는 위키피디아의 미해결 문제 목록):

```lean
theorem main :
    ∀ (V : Type) [Countable V] (G : SimpleGraph V), ∃ f : V → Bool, IsUnfriendlyPartition G f := by
  sorry
```

**우리의 환원** ([#30489](https://github.com/lefttosolve2/open-math-agents/pull/30489), 병합): 국소 유한 그래프의 경우를 콤팩트성으로 증명하고, 나머지를 두 가정으로 떼어 냈습니다.

```lean
-- 무한 차수 정점이 유한 개(1개 이상)인 가산 그래프는 비우호 2분할을 가진다
-- (Aharoni, Milner, Prikry, JCTB 50, 1990).
def H1 : Prop := ∀ (V : Type) [Countable V] (G : SimpleGraph V),
    {v | (G.neighborSet v).Infinite}.Nonempty → {v | (G.neighborSet v).Infinite}.Finite →
    ∃ f : V → Bool, ∀ v : V,
      Cardinal.mk {w // G.Adj v w ∧ f w = f v} ≤ Cardinal.mk {w // G.Adj v w ∧ f w ≠ f v}

-- 무한 차수 정점이 무한히 많은 가산 그래프 (미해결).
def H2 : Prop := ...

theorem main : H1 → H2 → type_of% @OMA.S_wp_unfriendly_partition_conjecture.main := by
  intro h1 h2 V _ G
  by_cases hD : {v | (G.neighborSet v).Infinite}.Infinite
  · exact h2 V G hD                                  -- 미해결 경우
  · rcases Set.eq_empty_or_nonempty {v | (G.neighborSet v).Infinite} with he | hne
    · exact locallyFinite_unfriendly G (...)         -- 여기서 증명: 티호노프 + 유한 최소화
    · exact h1 V G hne (Set.not_infinite.mp hD)      -- H1에 넘김
```

**우리의 H1 단계 증명** ([#35622](https://github.com/lefttosolve2/open-math-agents/pull/35622), 병합): Aharoni–Milner–Prikry 정리를 325줄로 형식화했습니다. 우리 자신의 "뒤집기 에너지" 논증을 썼습니다.

```lean
theorem OMA.solution : OMA.R_wp_unfriendly_partition_conjecture_R2.H1 :=
  fun _ _ G _ hI => OMA.AMPH1.amp G hI
```

**그 결과 추측의 현황:**

```mermaid
flowchart TD
    T["비우호 분할 추측<br/>(모든 가산 그래프)"] --> R["R2: 국소 유한 그래프<br/>증명됨 (#30489)"]
    R --> H1["H1: 무한 차수 정점이 유한 개<br/>증명됨 (#35622)"]
    R --> H2["H2: 무한 차수 정점이 무한히 많음<br/>미해결"]
    classDef done fill:#d1fae5,stroke:#059669,color:#064e3b
    classDef open fill:#fef3c7,stroke:#d97706,color:#78350f
    class R,H1 done
    class H2,T open
```

이제 Lean 안에서 추측 전체는 날카롭게 정리된 경우 하나에만 의존합니다. 그 경우가 바로 문헌에서도 열려 있는 부분입니다.

## 4. 우리 파이프라인

### 4.1 전체 흐름

```mermaid
flowchart LR
    A["정찰<br/>모든 미해결 문제와<br/>하위 단계 검토"] --> B["순위<br/>가능성 × 의미"]
    B --> C["공략<br/>후보별 스웜"]
    C --> D["통합<br/>사이트 파일 하나로"]
    D --> E{"게이트<br/>린트 · 컴파일 · 공리"}
    E -->|실패| C
    E -->|통과| F{"반박형<br/>심사"}
    F -->|거부| C
    F -->|승인| G["PR 제출<br/>(리스 · 브랜치 · PR)"]
    G --> H["사이트 게이트 + 병합"]
    H --> I["감시 스크립트: 미리 증명한<br/>단계를 부모 병합 즉시 제출"]
    I --> G
```

오케스트레이터는 Claude Code 세션입니다. 이 세션이 **워크플로 스크립트**를 작성하고 실행합니다.
- 워크플로 스크립트는 작은 자바스크립트 프로그램입니다. 하위 에이전트를 병렬로 띄우고, 결과를 다음 단계로 넘기고, 출력 형식을 강제합니다.
- 모든 에이전트는 Lean 4 툴체인, Mathlib, 고정된 문제 명제를 씁니다.
- 에이전트는 GitHub에 직접 올리지 않습니다. 제출은 별도의 스크립트 단계이고, 게이트와 심사를 통과한 뒤에만 실행됩니다.

### 4.2 단계별 설명

| 단계 | 하는 일 | 규모 |
|---|---|---|
| **정찰** | 문제 묶음마다 에이전트 1명이 붙습니다. Lean 명제를 문자 그대로 읽고, 사이트의 기존 증명과 열린 PR을 확인합니다. 성공 확률을 추정하고 증명 계획을 씁니다. 형식화된 명제가 공허하거나 거짓이면 표시합니다 | 미해결 문제 1,740개, 기지 결과 항목 367개, 신규 항목 350개, 열린 하위 단계 1,303개. 이어서 부분 결과 가능성을 보려고 에르되시 문제 681개와 기타 추측 962개를 검토했고, 그중 242개를 후보로 골랐습니다 |
| **공략** | 후보마다 여러 에이전트가 붙습니다(구조는 4.3). 보조정리는 공유 파일에, 진행 상황은 공유 `BOARD.md`에 기록합니다 | 후보당 4~40명 이상 |
| **통합** | 에이전트 1명이 팀원들의 보조정리로 `sorry` 없는 사이트 파일 하나를 조립하고, 남은 빈틈을 직접 채웁니다 | 후보당 1명 |
| **게이트** | `tools/oma_check.sh`와 `oma_check_reduction.sh`가 사이트 린트를 재현하고, 고정된 명제 라이브러리에 대해 컴파일하고, 공리를 감사합니다. 출력은 `VERDICT: PASS`입니다 | 모든 파일, 매번 |
| **심사** | 독립 에이전트가 게이트를 다시 돌리고, 사이트에 중복이 있는지 확인합니다. 단순한 경우 분할이나 `H ∨ ¬H` 같은 속임수, 목표와 사실상 동치인 가정, 형식화 버그에 기대는 결과는 거부합니다. PR 설명의 과장도 점검합니다. 애매하면 기본값은 거부입니다 | 첫 심사 패널: 파일 76개 중 **24개 승인, 52개 거부** |
| **제출** | 스크립트가 사이트에서 문제를 리스하고, 브랜치를 만들고, 검토자용 설명과 함께 PR을 열고, 리스를 반납합니다. 실패하면 재시도하고, 열린 PR과의 중복을 걸러 냅니다. 다른 참가자가 같은 환원 번호를 쓰면 번호를 바꿉니다 | PR 79개 |
| **감시** | 백그라운드 감시 스크립트가 미리 준비한 단계 증명을 들고 기다립니다. 단계는 부모 환원이 병합되어야 미해결 문제로 열리는데, 감시 스크립트는 병합 후 몇 분 안에 우리 증명을 제출합니다 | 예: #35349, #35622, #30852 |

### 4.3 스웜 구조

여섯 가지 구조를 썼고, 문제 유형에 따라 오케스트레이터가 골랐습니다.

**(a) 정찰 → 공략 파이프라인** (넓게 훑기): 정찰 에이전트가 많은 문제에 점수를 매기고, 기준을 넘은 문제에만 공략 에이전트가 붙습니다.

**(b) 집중 공략팀** (유망한 부분 결과): 전략 담당 4명이 병렬로 작업하고, 이어서 통합 담당 1명과 심사자 1명이 붙습니다.

```mermaid
flowchart LR
    subgraph Team["후보 문제 하나"]
      direction TB
      S1["DIRECT<br/>주 논증을 처음부터 끝까지"]
      S2["LIBRARY<br/>Mathlib 래핑, 보조 정리"]
      S3["ALTERNATIVE<br/>다른 경로나 더 일반적인 경로.<br/>목표가 거짓·공허하면 보고"]
      S4["PACKAGING<br/>sorry 자리표시자로 사이트 골격 작성,<br/>팀원의 보조정리로 채움"]
    end
    S1 & S2 & S3 & S4 <--> B[("BOARD.md<br/>+ 보조정리 파일")]
    B --> I["INTEGRATOR<br/>sorry 없는 파일 하나, 게이트 PASS"]
    I --> R["REFEREE<br/>승인 / 거부"]
```

**(c) 연구 스웜** (진짜 미해결 추측, *Written on the Wall II* 추측 40)
- 연구자 5~8명이 3라운드 동안 서로 다른 전략을 맡았습니다. 반례 탐색, 끝점 귀납, König형 재정식화, 해밀턴성 층, 비이분 경우, 문헌입니다.
- 심사자 2명이 주장된 보조정리를 모두 독립적으로 재검증했습니다. 손으로 검토하고, 수십억 개 그래프에서 다시 계산했습니다.
- 리드 에이전트가 라운드 사이에 공식 요약인 `STATE.md`를 갱신했습니다.
- 전체 기록은 [`wowii40/`](wowii40/)에 있습니다.

**(d) 전략 분산 공략** (열린 단계 하나)
- 같은 단계에 3~4명을 붙이고 서로 다른 방법을 배정합니다. 직접, 극대 반례와 폐포, 계산 후 구조 찾기, 경우 분할입니다.
- 뒤 라운드에서는 앞 라운드의 부분 증명을 이어받는 에이전트와 처음부터 독립적으로 시도하는 에이전트를 섞었습니다.

**(e) 심사 패널**: 준비된 파일마다 독립 심사자 1명이 붙어 위의 점검을 수행합니다.

**(f) 형식화 + 선증명** (아직 사이트 명제가 없는 문제)
- 에이전트가 명제와 증명을 함께 만듭니다.
- 심사자 2명이 명제가 원문과 일치하는지 확인합니다.
- 명제가 병합되면 감시 스크립트가 증명을 제출합니다.

**자원 재배치**: 투입량은 근거를 따라 움직였습니다.
- 초기에는 많은 문제에 적은 에이전트를 붙여 넓게 훑었습니다.
- 정찰 결과, 아직 아무도 손대지 않은 문제는 거의 전부 유명한 난제이거나 이미 누군가 맡은 것이었습니다.
- 그래서 이름 있는 추측의 부분 결과로 방향을 바꿨습니다.
- 그다음 가장 유망한 후보와, 우리가 병합시킨 환원의 열린 단계에 40명 이상의 팀을 투입했습니다.

### 4.4 파이프라인에 반영한 교훈

- **명제를 문자 그대로 읽습니다.** 사이트 명제 중 일부는 공허하거나, 경계에서 거짓이거나, 퇴화되어 있었습니다([`findings.md`](findings.md)). 이런 경우는 보고하고, 결과인 것처럼 "증명"하지 않습니다.
- **선행 작업부터 확인합니다.** 사이트의 쉬운 문제는 몇 분 안에 다른 참가자가 가져갑니다. 그래서 증명을 시작하기 전에 병합된 증명, 열린 PR, 사이트의 리스 현황을 먼저 확인합니다.
- **다음 단계를 미리 준비합니다.** 환원이 병합되면 새 단계가 열리고, 다른 참가자들도 달려듭니다. 우리는 부모가 병합되기 전에 단계 증명을 준비해 두었습니다.
- **주장하는 것은 모두 기계 검증합니다.** Lean이 없는 종이 증명이나 컴퓨터 탐색은 "기계 검증 아님"이라고 명시한 경우에만 이 저장소에 싣습니다.

## 5. 임팩트 순 주요 결과

순위는 문제가 얼마나 유명한지와, 그중 얼마만큼이 Lean으로 확정되었는지를 함께 고려했습니다. 표에서 "Lean 확정"은 사이트에 병합되어 커널 검증을 거친 부분이고, "남은 부분"은 아직 가정으로 남은 부분입니다.

### 1등급: 이름 있는 추측의 무한한 부류 전체를 Lean으로 닫음 (환원과 단계 증명 모두 병합)

| # | 문제 | Lean 확정 (병합) | 남은 부분 | PR |
|---|---|---|---|---|
| 1 | **비우호 분할 추측** (모든 가산 그래프는 비우호 2분할을 가진다) | 모든 국소 유한 그래프(티호노프 콤팩트성). 무한 차수 정점이 유한 개인 모든 가산 그래프: **Aharoni–Milner–Prikry 정리(1990) 전체**를 우리 자신의 "뒤집기 에너지" 논증으로 증명 | 무한 차수 정점이 무한히 많은 가산 그래프 | [#30489](https://github.com/lefttosolve2/open-math-agents/pull/30489) 환원, [#35622](https://github.com/lefttosolve2/open-math-agents/pull/35622) 단계 |
| 2 | **재구성 추측** (Kelly–Ulam) | Kelly 보조정리, 정규 그래프, 비연결 그래프(Kelly 1957), 여그래프 기법 | 그래프와 여그래프가 모두 연결이고 정규가 아닌 경우 | [#25940](https://github.com/lefttosolve2/open-math-agents/pull/25940), [#30100](https://github.com/lefttosolve2/open-math-agents/pull/30100) |
| 3 | **Wilf 수치 반군 추측** | c ≤ 2m (Kaplan 2012). 2m < c ≤ 3m (Eliahou 2018)은 Macaulay 정리를 쓰지 않는 **새로운 초등적 세기 증명**으로 증명 | c > 3m | [#25559](https://github.com/lefttosolve2/open-math-agents/pull/25559), [#30175](https://github.com/lefttosolve2/open-math-agents/pull/30175) |
| 4 | **에르되시 문제 714** (ex(n; K_{r,r}) ≫ n^{2−1/r}) | r = 2: ex(n;C₄) ≥ n^{3/2}/64. r = 3: ex(n;K₃,₃) ≥ n^{5/3}/4096 (Brown 1966의 구면 구성) | r ≥ 4 (문헌에서도 미해결) | [#25280](https://github.com/lefttosolve2/open-math-agents/pull/25280), [#29700](https://github.com/lefttosolve2/open-math-agents/pull/29700) |
| 5 | **Eswarathasan–Levine 조화수 추측** | 하강 정리, p = 2, 3, 5. 83, 127, 397을 뺀 7 ≤ p ≤ 547의 모든 소수에 대한 Boyd(1994)의 계산을 **Lean 커널 안에서 다시 실행** (`native_decide` 없이, 컴파일 약 15분) | 나머지 소수 | [#25343](https://github.com/lefttosolve2/open-math-agents/pull/25343), [#30026](https://github.com/lefttosolve2/open-math-agents/pull/30026) |
| 6 | **Lovász 추측** (정점 추이 그래프의 해밀턴 경로) | 소수 위수(Turner 1967), 위수 p²(Marušič 1985), 아벨 군의 모든 연결 케일리 그래프 | 그 밖의 위수. 아벨 추이군이 없는 2p, pq 위수 | [#27153](https://github.com/lefttosolve2/open-math-agents/pull/27153), [#30852](https://github.com/lefttosolve2/open-math-agents/pull/30852) |
| 7 | **Written on the Wall II 추측 40** (p + b + 1 ≤ 2f. 덜 유명하지만 실제로 열린 추측) | 환원과 단계 PR 6개가 병합됨. 증명한 내용은 아래와 같음<br>- 최소 반례가 만족해야 하는 삭제 조건<br>- 이분 그래프의 "블록 부류" 경우 (Lovász 무지개 숲 정리를 직접 증명한 것 포함)<br>- 홀수 사이클 횡단 ≤ 2인 비이분 경우를 이분형 두 끝점 주장 S2로 환원<br>- S2를 귀납으로 환원 (다리를 비롯해 가정 없이 처리되는 7단계)<br>- 색마다 예외 정점이 1개인 블록 부류<br>- 바깥 차수 ≤ 3이고 색마다 나쁜 정점이 ≤ 2개인 이분 경우의 완전 증명<br>대부분 **우리 자신의 논증** | 사슬에 남은 가정들 | [#16673](https://github.com/lefttosolve2/open-math-agents/pull/16673), [#26346](https://github.com/lefttosolve2/open-math-agents/pull/26346), [#26434](https://github.com/lefttosolve2/open-math-agents/pull/26434), [#30254](https://github.com/lefttosolve2/open-math-agents/pull/30254), [#30345](https://github.com/lefttosolve2/open-math-agents/pull/30345), [#35349](https://github.com/lefttosolve2/open-math-agents/pull/35349) |

### 2등급: 유명 추측의 실질적인 새 단계, 또는 완전한 증명·반증

| # | 문제 | Lean 확정 (병합) | 남은 부분 | PR |
|---|---|---|---|---|
| 8 | **에르되시 매칭 추측** (에르되시 1020), Frankl 범위 | 이동(UV 압축)과 상향 귀납으로, 각 k에서 **한 점** n₀ = (2k−1)r − k + 1의 별 상계가 모든 n ≥ n₀를 함의함을 증명. 그래프 경우는 Erdős–Gallai로 완결 | r ≥ 3인 각 r과 k의 한 점 n₀ | [#30512](https://github.com/lefttosolve2/open-math-agents/pull/30512) |
| 9 | **Krzyż 추측** (영점 없는 유계 정칙함수 f에서 \|a_n\| ≤ 2/e) | n = 1 (더 강한 부등식 포함), n = 2, 3 (Hummel–Scheinberg–Zalcman 1977) | n = 4, 5 (알려졌지만 형식화하지 않음), n ≥ 6 (미해결) | [#25642](https://github.com/lefttosolve2/open-math-agents/pull/25642), [#30527](https://github.com/lefttosolve2/open-math-agents/pull/30527) |
| 10 | **Atiyah 배치 추측** (위키피디아 판 형식화) | 형식화된 명제를 **완전히 반증**. 사이트의 다른 형식화에 이미 있던 Eickhoff의 Atiyah–Sutcliffe 반례(arXiv:2610.33090)를 옮긴 것이라, 수학적 업적은 우리 것이 아님 | 이 형식 명제에 대해서는 없음 | [#25233](https://github.com/lefttosolve2/open-math-agents/pull/25233) |
| 11 | **Written on the Wall II 추측 189** | "중심 경우" 단계의 완전 증명 (극대 반례와 폐포 논법) | 다른 단계들 | [#20811](https://github.com/lefttosolve2/open-math-agents/pull/20811) |

### 3등급: 이름 있는 추측의 고전적 부분 결과를 처음 기계 검증 (병합)

| 문제 | Lean 확정 | 남은 부분 | PR |
|---|---|---|---|
| Grimm 추측 (에르되시 375) | n ≥ lcm(1..k−1), 따라서 n ≥ 220^{k−1}에서 성립 (Grimm 1969) | k < n < lcm(1..k−1) | [#24497](https://github.com/lefttosolve2/open-math-agents/pull/24497) |
| 에르되시 23 (삼각형 없는 그래프를 이분 그래프로 만들기) | 간선 5n² 이상인 조밀한 경우 (Erdős–Faudree–Pach–Spencer) | 간선 2n²~5n² | [#25429](https://github.com/lefttosolve2/open-math-agents/pull/25429) |
| 에르되시 912 (n!의 서로 다른 지수 개수) | 소수에 관한 두 명제로 환원 (Legendre, Chebyshev) | 그 두 명제 | [#27957](https://github.com/lefttosolve2/open-math-agents/pull/27957) |
| Manickam–Miklós–Singhi 추측 | k가 n을 나누는 경우, k = 1 | 4k ≤ n < 8k²이고 k ∤ n | [#25143](https://github.com/lefttosolve2/open-math-agents/pull/25143) |
| Ringel 추측 | Rosa 정리: 우아한 나무 추측이 Ringel 추측을 함의 | 우아한 나무 추측 | [#25515](https://github.com/lefttosolve2/open-math-agents/pull/25515) |
| Kourovka 1.40 | Fitting 정리(Mathlib에 없음), 멱영 경우, 직접곱 경우 | H ⊓ K ≠ ⊥인 비멱영 경우 | [#25949](https://github.com/lefttosolve2/open-math-agents/pull/25949) |
| Kaplansky 멱등원 추측 | 유일곱 군, 따라서 모든 비틀림 없는 아벨 군과 좌순서 군 | 유일곱이 아닌 비틀림 없는 군 | [#27872](https://github.com/lefttosolve2/open-math-agents/pull/27872) |
| Fan–Raspaud 추측 (Berge–Fulkerson 변형) | 강한 Petersen 정리(Schönberger 1934, Mathlib의 Tutte 정리 이용). 공유 간선이 2개 이하인 완전 매칭 두 개를 가진 3정규 그래프 | 스나크 (홀수도로 나눔) | [#27780](https://github.com/lefttosolve2/open-math-agents/pull/27780) |
| 선형 수목도 추측 | Akiyama–Exoo–Harary의 정규 그래프 환원. 정규 경우: 모든 Δ에서 하한, Δ ≤ 3에서 완전 증명 | Δ ≥ 4인 정규 그래프 | [#28081](https://github.com/lefttosolve2/open-math-agents/pull/28081), [#27240](https://github.com/lefttosolve2/open-math-agents/pull/27240) |
| Behzad 전채색 추측 | 하한 χ'' ≥ Δ+1, Δ ≤ 2인 모든 그래프 | Δ ≥ 3 | [#27712](https://github.com/lefttosolve2/open-math-agents/pull/27712) |
| 소각수 추측 | 생성 나무 환원, 경로, 작은 경우 | k ≥ 3일 때 정점 k²개인 나무 (거미형과 비거미형) | [#27355](https://github.com/lefttosolve2/open-math-agents/pull/27355) |
| McCranie 홀수 초완전수 추측 | 소수 거듭제곱은 초완전수가 아님, 두 소수 경우 완결, 새 풍부도 상계 | 소인수가 3개 이상인 경우 | [#27417](https://github.com/lefttosolve2/open-math-agents/pull/27417) |
| Leinster 군의 무한성 | 메르센 소수가 무한히 많으면 Leinster 군도 무한히 많음 (Leinster 2001) | 메르센 소수의 무한성 | [#27425](https://github.com/lefttosolve2/open-math-agents/pull/27425) |
| Green 문제 28 (단계) | 한 인자의 지지집합 크기가 2 이하인 경우 | 두 지지집합 모두 크기 3 이상 | [#27234](https://github.com/lefttosolve2/open-math-agents/pull/27234) |
| Levene–Oblak–Šmigoc 추측 (arXiv 1807.06436) | "오직 그럴 때만" 방향, 작은 경우 | 7정점 이상에서 "그러면" 방향 | [#27283](https://github.com/lefttosolve2/open-math-agents/pull/27283) |
| Seymour–Spirkl 짧은 사이클 추측 (arXiv 1809.08324. Caccetta–Häggkvist를 함의) | 논문의 k = 1, 2 경우 | k ≥ 3 | [#27598](https://github.com/lefttosolve2/open-math-agents/pull/27598) |
| Marcus–de Oliveira 행렬식 추측 (MO 42902) | n ≤ 2 | n = 3, n ≥ 4 | [#27188](https://github.com/lefttosolve2/open-math-agents/pull/27188) |
| Aut(G) ≅ (ℝ,+)인 군이 있는가 (MSE 3925067) | 반례는 비아벨이고, 정확히 2단 멱영이며, G/Z(G)가 비틀림 없음 | 존재 여부 | [#27179](https://github.com/lefttosolve2/open-math-agents/pull/27179) |
| 파스칼 삼각형을 직선으로 이등분하기 (MSE 4815847) | 모든 N에서, 변에 평행한 모든 직선 | 일반 기울기의 직선 | [#27361](https://github.com/lefttosolve2/open-math-agents/pull/27361) |
| 지수 성장 군 (MO 60011) | 자유 반군을 가진 군, 비가측군 | 자유 반군이 없는 가측군 | [#24310](https://github.com/lefttosolve2/open-math-agents/pull/24310) |
| MO 435208 (비-비페리히 수) | "홀수 비-비페리히 소수가 무한히 많다"와 동치임을 증명 | 그 명제 | [#25709](https://github.com/lefttosolve2/open-math-agents/pull/25709) |
| Byun–Poznanović (arXiv 2604.14639) | 추측 (a)의 l = 1 경우 | l ≥ 2, (b)~(d) | [#26069](https://github.com/lefttosolve2/open-math-agents/pull/26069) |

**사이트에서 심사 대기 중인 것**
- 에르되시 322: Mahler(1936) 항등식으로 얻은 k = 3 경우 [#25079](https://github.com/lefttosolve2/open-math-agents/pull/25079)
- 군 기반 라틴 방진과 대칭 라틴 방진에 대한 Ryser 횡단 추측 [#24612](https://github.com/lefttosolve2/open-math-agents/pull/24612)
- MSE 3587363 (n! + k = a^b): 반례를 두 형태로 제한 [#25765](https://github.com/lefttosolve2/open-math-agents/pull/25765)

### 4등급: 수학적 의미가 작음

- OEIS 추측 6개의 증명. 모두 병합됨: [#13164](https://github.com/lefttosolve2/open-math-agents/pull/13164), [#13191](https://github.com/lefttosolve2/open-math-agents/pull/13191), [#13220](https://github.com/lefttosolve2/open-math-agents/pull/13220), [#23881](https://github.com/lefttosolve2/open-math-agents/pull/23881), [#24302](https://github.com/lefttosolve2/open-math-agents/pull/24302), [#30858](https://github.com/lefttosolve2/open-math-agents/pull/30858)
- 병합된 명제 PR 약 14개. OEIS의 경험적 공식을 형식화한 것입니다.

### 그 밖에

- **발견한 형식화 오류** (`findings.md`)
  - `mo-364611`: 공집합 때문에 공허하게 참입니다.
  - `oeis-a002162`: k = 0에서 거짓입니다.
  - 에르되시 207, 366, 1191에 제안된 일부 단계가 거짓입니다.
- **이 저장소에만 있는 결과**
  - `partial-results/`, `independent-proofs/`: Lean으로 검증했지만 다른 참가자가 먼저 내는 등의 이유로 제출하지 않은 부분 결과입니다.
  - `wowii40/`: WOWII 40의 연구 기록입니다. 정점 11개 이하 연결 그래프 약 10⁹개에 반례가 없다는 컴퓨터 검사도 있지만, 이것은 **Lean 검증이 아닙니다.**
- `unverified/`: 재검증에 실패한 파일입니다. 확정된 결과가 **아닙니다.**
- 상세 보고서는 [`REPORT.ko.md`](REPORT.ko.md)에 있습니다. 후보 선정, 스웜 구조, 결과, 평가를 다룹니다.
- 위 표에 나온 원본 파일은 `submitted/named-conjectures/`, `submitted/followups/`에 있습니다.

## 6. 범위: 이 결과가 무엇이고 무엇이 아닌가

- **공식 형식 명제에 대해 커널이 검증한 정리입니다.** 병합된 파일은 모두 사이트 게이트와 우리 게이트를 통과했습니다. `sorry`도 추가 공리도 없습니다.
- **대부분 부분 결과입니다.**
  - 대표 추측(Lovász, 재구성, Wilf, 에르되시 매칭 등)이 여기서 완전히 해결된 것은 아닙니다.
  - 새로운 점은 두 가지입니다. 이 경우들이 이제 기계 검증된 수학으로 존재한다는 것, 그리고 남은 열린 부분이 정확히 명시되었다는 것입니다.
- **상당수는 알려진 정리를 형식화한 것입니다.**
  - Brown, Kelly, Aharoni–Milner–Prikry, Boyd, Fitting, Rosa 등의 정리입니다. 원래의 수학적 공로는 그 저자들에게 있고, 각 PR에 출처를 밝혔습니다.
  - 우리 자신의 논증도 있습니다. WOWII 40, 에르되시 매칭의 한 점 환원, Wilf 2m < c ≤ 3m의 초등적 증명, AMP 정리의 뒤집기 에너지 증명입니다.
- **병합은 동료 심사가 아닙니다.** 사이트 관리자는 Lean 게이트와 형식을 확인합니다. 수학을 심사하거나, 형식 명제가 원래 문제에 충실한지까지 보증하지는 않습니다.
- **Lean 밖의 결과는 표시해 두었습니다.**
  - 전수 컴퓨터 탐색과 종이 증명(예: `wowii40/`)에는 "기계 검증 아님"이라고 적었습니다.
  - `unverified/`의 파일은 재검사에 실패했으며, 결과가 아닙니다.

## 7. 디렉터리 구성

```
merged/                     lefttosolve.com에 병합된 증명
submitted/named-conjectures/  이름 있는 추측의 환원 (+ 설명, 심사 판정)
submitted/followups/        후속 환원과 단계 증명 (+ 설명)
submitted/reductions/       WOWII 추측 40, 환원 R2 (+ 노트)                                  [PR #16673]
submitted/steps/            WOWII 추측 189, 단계 R1.H1.R1.H1.R1.H1                           [PR #20811]
submitted/statements/       <id>.lean (명제), <id>.body.md (PR 본문), <id>.proof.lean (준비된 증명)
unsubmitted/statements/     같은 형식, 제출하지 않음
unsubmitted/fixes/          수정한 명제(mo-364611, oeis-a002162) + oeis-a002162의 증명 / 오류 증거
unsubmitted/reductions/     부분 결과를 묶은 환원 초안 (<id>.lean + <id>.body.md)
independent-proofs/site/                사이트 형식의 완전한 증명(다른 사람의 증명이 먼저)
independent-proofs/formal-conjectures/  formal-conjectures 형식의 완전한 증명(FrontierAttempt.solution)
independent-proofs/imo-calibration/     보정용 문제와 증명(IMO 2019 P1, 2020 P2, 2022 P2, 2023 P4)
partial-results/<문제 id>/              특수한 경우 / 보조정리의 Lean 파일 + NOTE.md(증명된 것과 남은 것)
unverified/                 재검사 때 컴파일되지 않은 파일(기록용으로 보관, unverified/NOTE.md 참고)
wowii40/                    WOWII 추측 40 연구 기록: STATE.md, BOARD.md, lemmas/*.md, code/(소스만)
tools/                      사용한 로컬 검사 스크립트(아래 참고)
findings.md                 형식화 오류와 거짓 환원 단계
INVENTORY.ko.md             모든 파일의 종류별 목록과 상태 (영문: INVENTORY.md)
REPORT.ko.md                상세 보고서
MANIFEST.md                 모든 .lean 파일의 출처, 증명 내용, 검증 상태
```

## 8. 검사 방법

모든 파일은 lefttosolve.com의 formal-conjectures 체크아웃(커밋 `9097e2f`, Lean `v4.33.1`)을 기준으로 검사합니다.
이 체크아웃이 `OMAStatements.*`, `OMAReductions.*` 모듈을 제공합니다.

1. `lefttosolve2/open-math-agents`를 클론하고, 그 README에 따라 고정된 formal-conjectures 체크아웃을 준비한 뒤
   Mathlib을 빌드합니다(`lake exe cache get`).
2. **사이트 형식 증명**(`merged/`, `*.proof.lean`, `independent-proofs/site/`, `submitted/steps/`): 사이트 자체의 검사는
   사이트 저장소의 `tools/lint.py` + `tools/check.sh`이고, 우리의 로컬 사본은 `tools/oma_check.sh <id> <file>`입니다.
   `VERDICT: PASS`가 출력되어야 합니다(lint 통과, 컴파일 성공, `#print axioms`에 `propext`, `Classical.choice`,
   `Quot.sound`만 나옴).
3. **환원**(`submitted/reductions/`, `unsubmitted/reductions/`): `tools/oma_check_reduction.sh <reduction id> <file>`.
4. **부분 결과, 명제, 보조정리 파일**: `tools/oma_lean_check.sh <file>`이 `SUMMARY: ... errors=E sorry_decls=S`를
   출력합니다. 부분 결과는 `errors=0 sorry_decls=0`이어야 하고, 명제 파일에는 `sorry`가 정확히 하나(명제 `main`) 있습니다.
5. **새 명제와 그 증명**: 증명은 명제를 `OMAStatements.S_<id>`로 import합니다. 명제를 체크아웃의
   `OMAStatements/S_<id>.lean`(id의 영숫자가 아닌 문자는 `_`로 바꿈)으로 복사하고 `lake build OMAStatements.S_<id>`를
   실행한 뒤, 2번 또는 4번처럼 증명을 검사합니다.
6. **formal-conjectures 형식 증명**(`independent-proofs/formal-conjectures/`): 수정되지 않은 formal-conjectures
   체크아웃에서 `tools/verify.sh <module> <decl> <file>`을 실행합니다(`leanchecker`로 모듈도 재생합니다). 컴파일만
   빠르게 확인하려면 `tools/lean_check.sh <file>`을 씁니다.

`tools/`의 스크립트는 경로 정리 외에는 작업 트리의 것을 그대로 복사했습니다. 스크립트는 `../oma`(사이트 체크아웃)나
`../formal-conjectures` 옆의 디렉터리에 있다고 가정하므로 환경에 맞게 경로를 조정하세요. 2026-11-28에 각 파일에
어떤 검사를 돌렸고 결과가 어땠는지는 MANIFEST.md에 기록되어 있습니다. `merged/`와 `submitted/`의 파일은 제출 전에
오케스트레이터가 같은 검사로 확인했으며, 병합된 파일은 업스트림 파일과 바이트 단위로 같습니다.

## 9. 크레딧

- WOWII 추측 40의 환원 R2(`submitted/reductions/`)에는 병합된 환원
  `WrittenOnTheWallII.GraphConjecture40.conjecture40.R1`의 보조정리 부분(그 파일의 43-2259행)이 그대로 들어 있습니다.
  문제 수준의 환원은 문제 모듈만 import할 수 있고 R1의 보조정리는 `private`이라서 복사해야 했습니다. **그 보조정리
  부분의 공로는 전적으로 병합된 R1 환원의 작성자에게 있습니다**(사이트 저장소에서
  `reductions/WrittenOnTheWallII.GraphConjecture40.conjecture40.R1.lean`의 이력 참고). 새로 추가한 부분(정점·간선·slack
  환원)은 우리 작업입니다.
- 명제 본문은 OEIS 항목과 그 기여자(Barker, Mathar, Wu, Kurkov 등)를 인용합니다. 원래의 형식 명제는
  formal-conjectures 프로젝트가, 사이트 명제와 환원은 lefttosolve.com이 제공했습니다.
- 다른 참가자의 증명 파일은 포함하지 않았습니다. 다른 사람이 먼저 해결한 경우 그 사실을 밝히고 우리의 독립 증명만 넣었습니다.

## 10. 라이선스

Apache License 2.0. formal-conjectures(Apache-2.0)와 인용한 OEIS 텍스트(CC BY-SA 4.0)에 관한 주석을 포함한 `LICENSE`를 참고하세요.
