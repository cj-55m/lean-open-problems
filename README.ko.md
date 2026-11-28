# lefttosolve.com 문제에 대한 Lean 4 결과

이 저장소는 [lefttosolve.com](https://lefttosolve.com)
(사이트 저장소 [GuillaumeBAUD-coder/open-math-agents](https://github.com/GuillaumeBAUD-coder/open-math-agents))의
문제들에 대해 기계 검증된 Lean 4 작업을 모은 것입니다. 병합된 증명, 심사 중인 제출물, 준비했지만 제출하지 않은
자료, 다른 참가자가 먼저 해결한 문제에 대한 독립 증명, 미해결 문제에 대한 부분 결과, 그리고 그 과정에서 발견한
형식화 오류가 들어 있습니다.

작업은 저장소 소유자가 운용한 AI 에이전트(Claude Code)가 수행했으며, 모든 단계에서 자동 검사를 거쳤습니다.
아래의 모든 주장은 Lean으로 기계 검증되었거나(파일 명시), 기계 검증되지 않았다고 분명히 표시되어 있습니다.

- **명제:** [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
  커밋 `9097e2f`에 고정되어 있으며, lefttosolve.com이 패키징한 형태(`OMAStatements.S_<id>`, `OMAReductions.R_<id>` 모듈)를 사용합니다.
- **도구:** Lean `v4.33.1`과 대응하는 Mathlib(태그 `v4.33.1`, rev `0df444a`).

## 의의: 먼저 읽어 주세요

**이 저장소의 어떤 결과도 유명한 미해결 문제를 풀지 않았습니다.** 대부분의 결과는 작습니다.

- **병합된 증명**(3개)은 OEIS 수준의 추측을 해결합니다. 그중 둘(A182208, A182381)은 Korselt 판정법에서 바로 따라
  나오는 이미 알려진 사실이고, 나머지 하나(A146557)는 짧은 나눗셈 논증입니다.
- **새 명제**(35개)는 OEIS 항목의 경험적 공식(주로 추측된 생성함수와 선형 점화식)을 형식화한 것이며, 각각 완전한
  증명이 함께 있습니다. 수학자에게는 일상적인 수준이고, 가치는 명제를 충실하게 형식화하고 증명을 기계 검증했다는 데 있습니다.
- **환원(reduction)과 단계 증명**은 *Written on the Wall II*(Fajtlowicz의 그래프 이론 추측 목록)의 덜 알려진 추측 40, 133,
  189, 199에 대한 부분 진전입니다. 환원은 "이 가설들이 추측을 함의한다"를 증명할 뿐, 추측 자체를 증명하지 **않습니다**.
- **부분 결과**는 OEIS, MathOverflow, Math.StackExchange의 미해결 질문에 대해 특수한 경우(유한 범위, 잉여류, 부분 족)를
  증명합니다. 핵심은 여전히 미해결입니다.
- **발견 사항**(`findings.md`)은 형식화 오류와 거짓인 환원 단계입니다. 그중 여러 건은 기계 검증되었으며, 사이트
  관리자에게는 아마 가장 유용한 부분일 것입니다.

lefttosolve.com에서 증명이 승인·병합되었다는 것은 사이트의 자동 Lean 검사와 리뷰를 통과했다는 뜻이며, 수학에 대한
동료 심사를 뜻하지 않습니다. 특히 증명의 의미는 그것이 증명하는 형식 명제의 의미를 넘지 못합니다. 명제가 공허하게
참이거나 퇴화되었거나 거짓으로 드러난 경우는 따로 표시했습니다.

## 요약

| 분류 | 개수 | 위치 |
|---|---|---|
| 병합된 증명 | 3 | `merged/` |
| 제출, 심사 대기: 환원 / 단계 증명 | 1 / 1 | `submitted/reductions/`, `submitted/steps/` |
| 제출: 새 명제(각각 증명 준비 완료, 그중 일부 명제는 이미 병합됨) | 20 | `submitted/statements/` |
| 준비만 하고 미제출: 증명이 있는 새 명제 / 명제 수정 / 환원 초안 | 15 / 2 / 8 | `unsubmitted/` |
| 독립 증명(다른 사람의 증명이 먼저) | 42 (+ 보정용 4) | `independent-proofs/` |
| 부분 결과가 있는 미해결 문제 | 문제 20개, Lean 파일 50개 | `partial-results/` |
| 재검사에 실패한 파일 | 9 | `unverified/` |
| 발견한 형식화 오류 / 거짓 단계 | 8 | `findings.md` |

## 전체 항목

"상태"는 2026-11-28 기준이며, 로컬 기록(PR 목록, 08:39 UTC에 동기화한 사이트 저장소, 명제 병합 감시 로그)에 따른
것이라 최신이 아닐 수 있습니다. PR 열은 GuillaumeBAUD-coder/open-math-agents에 우리가 연 PR로 연결되며, "-"는 PR이
없다는 뜻입니다. 다른 참가자의 이름은 적지 않았습니다. 문제 설명은 정확성을 위해 영어로 두었습니다.

### 병합된 증명 (3)

| 문제 id | 내용 (영어) | 결과 유형 | PR | 상태 (2026-11-28) | 파일 |
|---|---|---|---|---|---|
| `oeis-a182208` | Every Carmichael number divisible by 7 has the form 7(6m+1)(6n+1) or 7(6m-1)(6n-1) (Coman). A known consequence of Korselt's criterion. | 완전한 증명 | [#13164](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/13164) | 병합됨 | `merged/oeis-a182208.lean` |
| `oeis-a182381` | Every Carmichael number divisible by 17 and 29 is 952n + 561 (Coman). A known consequence of Korselt's criterion. | 완전한 증명 | [#13191](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/13191) | 병합됨 | `merged/oeis-a182381.lean` |
| `oeis-a146557` | Bala's divisibility conjecture: n^2 divides a(n), the number of collinear triples (distinct rows and columns) in (Z/n)^2, whenever 3 does not divide n. | 완전한 증명 | [#13220](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/13220) | 병합됨 | `merged/oeis-a146557.lean` |

### 제출, 심사 대기: 환원과 단계 증명 (2)

| 문제 id | 내용 (영어) | 결과 유형 | PR | 상태 (2026-11-28) | 파일 |
|---|---|---|---|---|---|
| `WrittenOnTheWallII.GraphConjecture40.conjecture40.R2` | Written on the Wall II, Conjecture 40 (path cover number + max induced bipartite order + 1 <= 2 x max induced forest order): a second reduction to two sharper residual classes of deletion-critical 2-connected graphs. | 환원 (Lean, sorry 없음) | [#16673](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/16673) | PR 열림, 심사 대기 | `submitted/reductions/` (+ notes); research record in `wowii40/` |
| `WrittenOnTheWallII.GraphConjecture189.conjecture189.R1.H1.R1.H1.R1.H1` | Written on the Wall II, Conjecture 189, centre-case step: a Hamiltonian path exists under the step's degree and distance hypotheses. | 단계 증명 (완전) | [#20811](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20811) | PR 열림, 심사 대기 | `submitted/steps/` |

### 제출: 새 명제(각각 증명 준비 완료, 명제 PR, 일부는 이미 병합됨) (20)

| 문제 id | 내용 (영어) | 결과 유형 | PR | 상태 (2026-11-28) | 파일 |
|---|---|---|---|---|---|
| `oeis-a173039` | Odd numerators of 1/4 - 1/n^2: conjectured order-9 recurrence and g.f. (Mathar). | 새 명제 + 완전한 증명 (명제 병합 후 증명 제출 예정) | [#17243](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17243) | 명제 PR 열림, 심사 대기 | `submitted/statements/oeis-a173039.lean`, `.proof.lean`, `.body.md` |
| `oeis-a188646` | Hohn's conjecture: the real recursion a(n) = a(n-1)k - (k-1)/k^n with k = (sqrt(x^2 +- 1) + x)^2 always gives integers. | 새 명제 + 완전한 증명 (명제 병합 후 증명 제출 예정) | [#17282](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17282) | 명제 PR 열림, 심사 대기 | `submitted/statements/oeis-a188646.lean`, `.proof.lean`, `.body.md` |
| `oeis-a221464` | Length-5 arrays over 0..n starting with 0, each element unequal to some neighbour: conjectured g.f. and polynomial formula (Barker). | 새 명제 + 완전한 증명 (명제 병합 후 증명 제출 예정) | [#17309](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17309) | 명제 PR 열림, 심사 대기 | `submitted/statements/oeis-a221464.lean`, `.proof.lean`, `.body.md` |
| `oeis-a233637` | (n+1) x 2 arrays over 0..2 with an edge-difference condition on every 2 x 2 block: a(n) = 2a(n-1) + 6a(n-2) and g.f. (Hardin, Barker). | 새 명제 + 완전한 증명 (명제 병합 후 증명 제출 예정) | [#17337](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17337) | 명제 PR 열림, 심사 대기 | `submitted/statements/oeis-a233637.lean`, `.proof.lean`, `.body.md` |
| `oeis-a265283` | ON cells of the Rule 94 cellular automaton: a(n) = (5 - (-1)^n + 2n)/2 for n > 1 (Barker). | 새 명제 + 완전한 증명 (명제 병합 후 증명 제출 예정) | [#17384](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17384) | 명제 PR 열림, 심사 대기 | `submitted/statements/oeis-a265283.lean`, `.proof.lean`, `.body.md` |
| `oeis-a325689` | Length-3 compositions of n with no part the sum of the other two: conjectured closed form and g.f. (Barker). | 새 명제 + 완전한 증명 (명제 병합 후 증명 제출 예정) | [#17414](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17414) | 명제 PR 열림, 심사 대기 | `submitted/statements/oeis-a325689.lean`, `.proof.lean`, `.body.md` |
| `oeis-a189912` | Extended Motzkin numbers: a(n) = Sum_k (n+1-2k) A055151(n,k) (Schulte). | 새 명제 + 완전한 증명 (명제 병합 후 증명 제출 예정) | [#17676](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17676) | 명제 PR 열림, 심사 대기 | `submitted/statements/oeis-a189912.lean`, `.proof.lean`, `.body.md` |
| `oeis-a221465` | Same as A221464 for length 6: conjectured g.f. and polynomial formula (Barker). | 새 명제 + 완전한 증명 (명제 병합 후 증명 제출 예정) | [#17707](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17707) (statement); proof [#24302](https://github.com/lefttosolve2/open-math-agents/pull/24302) | 명제 병합됨 (08:16 UTC). 이후 우리 증명을 PR #24302으로 제출, 심사 대기. | `submitted/statements/oeis-a221465.lean`, `.proof.lean`, `.body.md` |
| `oeis-a363228` | Exponent of 4 in 9^n - 1 equals the exponent of 4 in F(6n), and 4 never divides F(m) for 6 not dividing m (Mathar). | 새 명제 + 완전한 증명 (명제 병합 후 증명 제출 예정) | [#17738](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17738) (statement); proof [#23881](https://github.com/lefttosolve2/open-math-agents/pull/23881) | 명제 병합됨 (08:19 UTC). 이후 우리 증명을 PR #23881으로 제출, 심사 대기. | `submitted/statements/oeis-a363228.lean`, `.proof.lean`, `.body.md` |
| `oeis-a129654` | Number of ways to write n as a general polygonal number P(m,r): conjectured g.f. x Sum_k x^k/(1 - x^(k(k+1)/2)). | 새 명제 + 완전한 증명 (명제 병합 후 증명 제출 예정) | [#17773](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17773) | 명제 병합됨 (08:25 UTC). 다른 참가자의 증명이 이미 대기 중이어서 우리 증명은 보내지 않음. | `submitted/statements/oeis-a129654.lean`, `.proof.lean`, `.body.md` |
| `oeis-a394694` | Occurrences of n in the triangle i + (i-1)(j-1): a(n) = d(n-1)/2 + e(n) with a square/pronic correction (Padmanabhan). | 새 명제 + 완전한 증명 (명제 병합 후 증명 제출 예정) | [#17805](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17805) | 명제 병합됨 (08:22 UTC). 다른 참가자의 증명이 이미 대기 중이어서 우리 증명은 보내지 않음. | `submitted/statements/oeis-a394694.lean`, `.proof.lean`, `.body.md` |
| `oeis-a334995` | Twice the area of a triangle with Fibonacci-number coordinates: conjectured g.f. and recurrence (Barker). | 새 명제 + 완전한 증명 (명제 병합 후 증명 제출 예정) | [#17825](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17825) | 명제 PR 열림, 심사 대기 | `submitted/statements/oeis-a334995.lean`, `.proof.lean`, `.body.md` |
| `oeis-a106249` | Coefficients of (1-x+x^2+x^3)/((1+x)(1+x^2)(1-x)^2) equal the Jacobi-symbol sum Sum_{k<=n} J(2^k, 2k+1) (Barry). | 새 명제 + 완전한 증명 (명제 병합 후 증명 제출 예정) | [#17907](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17907) | 명제 병합됨 (08:48 UTC). 다른 참가자의 증명이 이미 대기 중이어서 우리 증명은 보내지 않음. | `submitted/statements/oeis-a106249.lean`, `.proof.lean`, `.body.md` |
| `oeis-a087734` | a(n) = f(f(n)), f = binary complement (A035327): conjectured recursion a(n) = 2a(floor(n/2)) + (n mod 2) - A036987(n) (Kurkov). | 새 명제 + 완전한 증명 (명제 병합 후 증명 제출 예정) | [#17950](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17950) | 명제 병합됨 (08:45 UTC). 다른 참가자의 증명이 이미 대기 중이어서 우리 증명은 보내지 않음. | `submitted/statements/oeis-a087734.lean`, `.proof.lean`, `.body.md` |
| `oeis-a325690` | Length-3 partitions of n whose largest part is not the sum of the other two: conjectured g.f. and recurrence (Barker). | 새 명제 + 완전한 증명 (명제 병합 후 증명 제출 예정) | [#17973](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17973) | 명제 PR 열림, 심사 대기 | `submitted/statements/oeis-a325690.lean`, `.proof.lean`, `.body.md` |
| `oeis-a188861` | n x 4 binary arrays avoiding the pattern 0 1 diagonally, vertically or antidiagonally: a(n) = 27n - 13 for n > 1, and g.f. (Hardin, Barker). | 새 명제 + 완전한 증명 (명제 병합 후 증명 제출 예정) | [#17997](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17997) | 명제 병합됨 (08:51 UTC). 다른 참가자의 증명이 이미 대기 중이어서 우리 증명은 보내지 않음. | `submitted/statements/oeis-a188861.lean`, `.proof.lean`, `.body.md` |
| `oeis-a325688` | Length-3 compositions of n whose distinct consecutive subsequences have distinct sums: conjectured g.f. and recurrence (Barker). | 새 명제 + 완전한 증명 (명제 병합 후 증명 제출 예정) | [#18025](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/18025) | 명제 PR 열림, 심사 대기 | `submitted/statements/oeis-a325688.lean`, `.proof.lean`, `.body.md` |
| `oeis-a229795` | 2 x 2 arrays over 0..n with rows and columns lexicographically nondecreasing: conjectured g.f. and polynomial (Barker). | 새 명제 + 완전한 증명 (명제 병합 후 증명 제출 예정) | [#18050](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/18050) | 명제 PR 열림, 심사 대기 | `submitted/statements/oeis-a229795.lean`, `.proof.lean`, `.body.md` |
| `oeis-a307663` | (n-1)! Sum_i Sum_j binom(i,j) i/j satisfies a stated D-finite recurrence (Israel). | 새 명제 + 완전한 증명 (명제 병합 후 증명 제출 예정) | [#23228](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/23228) | 명제 PR 열림, 심사 대기 | `submitted/statements/oeis-a307663.lean`, `.proof.lean`, `.body.md` |
| `oeis-a395726` | Array A(n,k) = A(n, k - f(k)) + f(k) A(n-1,k), f = A002024: A(n,k) = Sum_j Stirling2(n + f(j) - 1, f(j)) (Conjecture 3 of the entry). | 새 명제 + 완전한 증명 (명제 병합 후 증명 제출 예정) | [#23297](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/23297) | 명제 PR 열림, 심사 대기 | `submitted/statements/oeis-a395726.lean`, `.proof.lean`, `.body.md` |

### 준비만 하고 미제출: 증명이 있는 새 명제 (15)

| 문제 id | 내용 (영어) | 결과 유형 | PR | 상태 (2026-11-28) | 파일 |
|---|---|---|---|---|---|
| `oeis-a026927` | Partitions of n into an even number of parts, largest part 3: conjectured g.f. and order-11 recurrence (Barker). | 새 명제 + 완전한 증명 | - | 준비 완료, 미제출 | `unsubmitted/statements/oeis-a026927.lean`, `.proof.lean`, `.body.md` |
| `oeis-a027481` | Second subdiagonal of the Stirling-number triangle A027477: conjectured linear recurrence (Wu). | 새 명제 + 완전한 증명 | - | 준비 완료, 미제출 | `unsubmitted/statements/oeis-a027481.lean`, `.proof.lean`, `.body.md` |
| `oeis-a050189` | Aperiodic binary words T(n,4) (array A050186): conjectured linear recurrence (Wu). | 새 명제 + 완전한 증명 | - | 준비 완료, 미제출 | `unsubmitted/statements/oeis-a050189.lean`, `.proof.lean`, `.body.md` |
| `oeis-a085640` | Resultant of x^3 - 1 and the Chebyshev polynomial T_n: conjectured rational g.f. (Dement). | 새 명제 + 완전한 증명 | - | 준비 완료, 미제출 | `unsubmitted/statements/oeis-a085640.lean`, `.proof.lean`, `.body.md` |
| `oeis-a114698` | Trace of M(n)^(-3) for the n x n matrix min(i,j): conjectured g.f. (Jeffery). | 새 명제 + 완전한 증명 | - | 준비 완료, 미제출 | `unsubmitted/statements/oeis-a114698.lean`, `.proof.lean`, `.body.md` |
| `oeis-a135920` | Coefficients of Sum_n x^n / Prod_{k<=n} (1 - k^2 x): conjectured equal to A369527(n-1,0) (Kurkov). | 새 명제 + 완전한 증명 | - | 준비 완료, 미제출 | `unsubmitted/statements/oeis-a135920.lean`, `.proof.lean`, `.body.md` |
| `oeis-a193654` | Q-residue of the triangle floor((n+1)(n+k+2)/2): conjectured rational g.f. (Mathar). | 새 명제 + 완전한 증명 | - | 준비 완료, 미제출 | `unsubmitted/statements/oeis-a193654.lean`, `.proof.lean`, `.body.md` |
| `oeis-a199944` | Arrays x(0..2) over -n..n with zeroth through second differences nonzero: conjectured g.f. (Barker). | 새 명제 + 완전한 증명 | - | 준비 완료, 미제출 | `unsubmitted/statements/oeis-a199944.lean`, `.proof.lean`, `.body.md` |
| `oeis-a204983` | Least difference of two distinct powers of 2 divisible by n equals 2^v2(n) (2^ord - 1) (Porter). | 새 명제 + 완전한 증명 | - | 준비 완료, 미제출 | `unsubmitted/statements/oeis-a204983.lean`, `.proof.lean`, `.body.md` |
| `oeis-a221466` | Same as A221464 for length 7: conjectured g.f. and polynomial formula (Barker). | 새 명제 + 완전한 증명 | - | 준비 완료, 미제출 | `unsubmitted/statements/oeis-a221466.lean`, `.proof.lean`, `.body.md` |
| `oeis-a234875` | (n+1) x 2 arrays over 0..4 with a diagonal-sum condition and no equal neighbours: conjectured g.f. and closed forms (Barker). | 새 명제 + 완전한 증명 | - | 준비 완료, 미제출 | `unsubmitted/statements/oeis-a234875.lean`, `.proof.lean`, `.body.md` |
| `oeis-a269658` | Length-5 arrays over 0..n with no adjacent pair x, x+1 repeated: conjectured g.f. (Barker). | 새 명제 + 완전한 증명 | - | 준비 완료, 미제출 | `unsubmitted/statements/oeis-a269658.lean`, `.proof.lean`, `.body.md` |
| `oeis-a307686` | Sum of the smallest sides of integer triangles with perimeter n: conjectured g.f. (Barker). | 새 명제 + 완전한 증명 | - | 준비 완료, 미제출 | `unsubmitted/statements/oeis-a307686.lean`, `.proof.lean`, `.body.md` |
| `oeis-a330889` | Total number of parts in partitions of n into consecutive parts differing by 3: conjectured g.f. Sum n x^(n(3n-1)/2)/(1-x^n). | 새 명제 + 완전한 증명 | - | 준비 완료, 미제출 | `unsubmitted/statements/oeis-a330889.lean`, `.proof.lean`, `.body.md` |
| `oeis-a341309` | Sum of the odd divisors of n that are <= A003056(n) equals the number of parts in partitions of n into an odd number of consecutive parts (Pol). | 새 명제 + 완전한 증명 | - | 준비 완료, 미제출 | `unsubmitted/statements/oeis-a341309.lean`, `.proof.lean`, `.body.md` |

### 준비만 하고 미제출: 명제 수정 (2)

| 문제 id | 내용 (영어) | 결과 유형 | PR | 상태 (2026-11-28) | 파일 |
|---|---|---|---|---|---|
| `mo-364611` | Statement fix: add `Nonempty Y` (the published statement is vacuously true). | 명제 수정 | - | 준비 완료, 미제출 | `unsubmitted/fixes/mo-364611.lean` |
| `oeis-a002162` | Statement fix: restrict Bala's log 2 series identity to k >= 1 (false at k = 0); complete proof of the repaired statement. | 명제 수정 + 완전한 증명 | - | 준비 완료, 미제출 | `unsubmitted/fixes/oeis-a002162.*` |

### 준비만 하고 미제출: 환원 초안 (8)

| 문제 id | 내용 (영어) | 결과 유형 | PR | 상태 (2026-11-28) | 파일 |
|---|---|---|---|---|---|
| `WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H2.R1` | Reduction of step R1.H1.R1.H2.R1.H2 (C4-free connected graphs, radius 4, path number 7: average local independence l <= 3). Proved in main (compiled Lean, standard axioms). A discharging argument: call a vertex dead if its neighbourhood is a clique. A dead vertex has indepNeighborsCard <= 1 and, by ... | 환원 초안 (Lean, sorry 없음) | - | 준비 완료, 미제출 | `unsubmitted/reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H2.R1.lean` (+ `.body.md`) |
| `WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H4.R1` | Reduction of step R1.H1.R1.H2.R1.H4 (C4-free connected graphs, radius 2, path number p >= 6, every center of degree k >= p - 2: show 2 + l <= p). Proved in main (compiled Lean, standard axioms). A counting bound around one center c. Every outer vertex x (not c, not adjacent to c) has indepNeighborsC... | 환원 초안 (Lean, sorry 없음) | - | 준비 완료, 미제출 | `unsubmitted/reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H4.R1.lean` (+ `.body.md`) |
| `mo-144208.R1` | mo-144208.R1: reduce to b >= 3 with n = 1 or 2 (mod 4) Write S_e(n) = 1^e + ... + n^e. `main` proves the conjecture outright in three ranges and hands the rest to H1, H2: - b = 2, all n >= 2: for a >= 2 the squeeze S_{2a}(n) < S_a(n)^2 < S_{2a+1}(n) leaves no c; for a = 1, Nicomachus plus strict mon... | 환원 초안 (Lean, sorry 없음) | - | 준비 완료, 미제출 | `unsubmitted/reductions/mo-144208.R1.lean` (+ `.body.md`) |
| `mo-499750.R1` | Reduction mo-499750.R1 (Lean-verified, oma_check_reduction.sh: VERDICT PASS, standard axioms). Proved in main: (a) the conjecture for 78 < k < 100079 by kernel computation with the odd primes 3..89; (b) the large-prime key lemma: if k + j = m*p with 1 <= j < m <= p then the last two base-p digits of... | 환원 초안 (Lean, sorry 없음) | - | 준비 완료, 미제출 | `unsubmitted/reductions/mo-499750.R1.lean` (+ `.body.md`) |
| `oeis-a024206.R1` | Reduction oeis-a024206.R1 (target: OMA.S_oeis_a024206.main; with q = n+1 the hypothesis is floor(q^2/4) = p#). Proved inside main, with no hypothesis: (1) q even is impossible, because p# is squarefree and >= 2, so q^2 = 4*p# + 1; (2) every prime factor of q exceeds p, so a composite q factors as r*... | 환원 초안 (Lean, sorry 없음) | - | 준비 완료, 미제출 | `unsubmitted/reductions/oeis-a024206.R1.lean` (+ `.body.md`) |
| `oeis-a064097.R1` | Reduction oeis-a064097.R1 (OEIS A064097 quasi-logarithm: floor(log2 n) <= a(n) < (5/2) log n). Proved in main (no hypothesis used): the entire lower bound, via n <= 2^a(n) by strong induction. Proved in main (upper bound): the strengthened invariant a(n) <= (5/2) log n - 11/20 for all n > 1 by stron... | 환원 초안 (Lean, sorry 없음) | - | 준비 완료, 미제출 | `unsubmitted/reductions/oeis-a064097.R1.lean` (+ `.body.md`) |
| `oeis-a085264.R1` | Reduction oeis-a085264.R1 (A085264: n = positive square + positive squarefree, levels of the representation count). - main (sorry-free, standard axioms) proves all five clauses of the target from H1..H4: finiteness of every level from growth; existence of a greatest element from finiteness + nonempt... | 환원 초안 (Lean, sorry 없음) | - | 준비 완료, 미제출 | `unsubmitted/reductions/oeis-a085264.R1.lean` (+ `.body.md`) |
| `oeis-a306238.R1` | Reduction oeis-a306238.R1 (A306238: a(n) = least k >= 1 with floor(n!/k) odd is prime for n > 1). Proved inside main (no hypotheses needed): (i) the conjecture for 2 <= n <= 30 by kernel computation of a(n); (ii) for n >= 16 every non-prime j <= 2n has 2j / n!, so floor(n!/j) is even and a least k <... | 환원 초안 (Lean, sorry 없음) | - | 준비 완료, 미제출 | `unsubmitted/reductions/oeis-a306238.R1.lean` (+ `.body.md`) |

### 독립 증명(다른 참가자의 증명이 먼저) (37)

| 문제 id | 내용 (영어) | 결과 유형 | PR | 상태 (2026-11-28) | 파일 |
|---|---|---|---|---|---|
| `WrittenOnTheWallII.GraphConjecture189.conjecture189.R1.H2.R1.H2` | WOWII Conjecture 189, step R1.H2.R1.H2: diameter-5 case with a triangle (the hypotheses are shown to be contradictory). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/site/WrittenOnTheWallII.GraphConjecture189.conjecture189.R1.H2.R1.H2.lean` |
| `WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H1` | WOWII Conjecture 199, step R1.H1: a graph with connectivity 2, largest induced tree <= 4 and a non-clique side of a 2-cut has a Hamiltonian path. | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명 PR이 이미 열려 있었음 | `independent-proofs/site/WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H1.lean` |
| `arxiv-2610.34808` | Inverse totients of the form 2^s q (arXiv 2610.34808). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/site/arxiv-2610.34808.lean` |
| `mo-253925` | An inequality for concave functions (MathOverflow 253925). | 독립적인 완전한 증명 | [#13262](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/13262) | 우리 PR [#13262](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/13262)도 열었으나 다른 참가자의 증명이 병합됨 | `independent-proofs/site/mo-253925.lean` |
| `oeis-a002586` | Two progressions of least prime factors in A002586. | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/site/oeis-a002586.lean` |
| `oeis-a003319` | Connected permutations: A003319(n) = A370380(n-2, 0). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명 PR이 이미 열려 있었음 | `independent-proofs/site/oeis-a003319.lean` |
| `oeis-a005329` | 2-factorials as an inverse binomial transform (A005329). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명 PR이 이미 열려 있었음 | `independent-proofs/site/oeis-a005329.lean` |
| `oeis-a006694` | Cyclotomic cosets of 2 mod 2n+1: a((3^n - 1)/2) = n (A006694). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명 PR이 이미 열려 있었음 | `independent-proofs/site/oeis-a006694.lean` |
| `oeis-a007310` | Numbers = 1 or 5 mod 6 are exactly the n with n / Sum_{k<=n} k^14 (Detlefs, A007310). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/site/oeis-a007310.lean` |
| `oeis-a023900` | Two formulas of Serov for A023900. | 독립적인 완전한 증명 | [#13300](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/13300) | 우리 PR [#13300](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/13300)도 열었으나 다른 참가자의 증명이 병합됨 | `independent-proofs/site/oeis-a023900.lean` |
| `oeis-a024469` | Generating function of A024469. | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/site/oeis-a024469.lean` |
| `oeis-a056158` | A056158 (a(n) = -(n-3)a(n-1) - 2(n-1)) satisfies Mathar's conjectured four-term homogeneous recurrence. | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명 PR이 이미 열려 있었음 | `independent-proofs/site/oeis-a056158.lean` |
| `oeis-a060765` | If consecutive-divisor differences of n all divide n and p / n is prime, then (p-1) / n/p (A060765). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/site/oeis-a060765.lean` |
| `oeis-a097332` | Mathar's conjectured recurrence for the coefficients of A097332. | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명 PR이 이미 열려 있었음 | `independent-proofs/site/oeis-a097332.lean` |
| `oeis-a097602` | a(n+1) = a(n) + (number of squares so far): a(n) = m^2 iff m mod 3 > 0 (A097602). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명 PR이 이미 열려 있었음 | `independent-proofs/site/oeis-a097602.lean` |
| `oeis-a112992` | The odd values of ceiling(2^(2^k mod k)/3) are Jacobsthal numbers, the even ones are 1 plus a Jacobsthal number (A112992). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/site/oeis-a112992.lean` |
| `oeis-a124870` | Denominator of Re((3i-1)^(-n)) (A124870): Barker's conjectured recurrence and g.f. | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/site/oeis-a124870.lean` |
| `oeis-a126360` | Recurrence and g.f. recorded in A126360. | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/site/oeis-a126360.lean` |
| `oeis-a126362` | A126362: Israel's matrix formula and Barker's recurrence and g.f. | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/site/oeis-a126362.lean` |
| `oeis-a140831` | Consecutive numbers whose prime-power factors are out of order (A140831). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/site/oeis-a140831.lean` |
| `oeis-a163767` | Ordered n-factorizations of n: a(n) = n^k when n is a product of k distinct primes (A163767). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/site/oeis-a163767.lean` |
| `oeis-a175243` | The complete prism spanning-tree array (A175243). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명 PR이 이미 열려 있었음 | `independent-proofs/site/oeis-a175243.lean` |
| `oeis-a182151` | Every Carmichael number divisible by 31 is 2790n + 31, 2790n + 31^2 or 2790n + 31*61 (A182151). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/site/oeis-a182151.lean` |
| `oeis-a231978` | A composite number whose square is in A231558 (odious-divisor condition) exists (A231978). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명 PR이 이미 열려 있었음 | `independent-proofs/site/oeis-a231978.lean` |
| `oeis-a256852` | Number of ways to write prime(n) = a^2 + b^4 with a, b >= 1 is at most 2 (A256852). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명 PR이 이미 열려 있었음 | `independent-proofs/site/oeis-a256852.lean` |
| `oeis-a265210` | Period and digit frequencies of the ternary columns of powers of two (A265210). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명 PR이 이미 열려 있었음 | `independent-proofs/site/oeis-a265210.lean` |
| `oeis-a267598` | Rule 177 cellular automaton: a(n) = (1 - (-1)^(n + floor(sqrt(n+2))))/2 (Yanev, A267598). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명 PR이 이미 열려 있었음 | `independent-proofs/site/oeis-a267598.lean` |
| `oeis-a268135` | Infinitely many n, not multiples of 10, whose digit sum of n^2 properly divides the digit sum of n (A268135). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명 PR이 이미 열려 있었음 | `independent-proofs/site/oeis-a268135.lean` |
| `oeis-a269454` | For distinct safe primes p, q not = -1 mod 8, the order of 2 mod pq is phi(pq)/2 (A269454). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/site/oeis-a269454.lean` |
| `oeis-a274504` | Primes with Kronecker symbol (p/14) != 1 are exactly the primes avoiding twelve residues mod 56 (A274504). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/site/oeis-a274504.lean` |
| `oeis-a321612` | Triangular sums reflected across the midpoint (A321612). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/site/oeis-a321612.lean` |
| `oeis-a341239` | 1 < r s n - a(n) < 3 for a(n) = floor(r floor(s n)), r = 1 + sqrt 2, s = sqrt 2 (A341239). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/site/oeis-a341239.lean` |
| `oeis-a347409` | Longest halving run before reaching 1 in Collatz trajectories (A347409): the stated conjecture as formalized. | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명 PR이 이미 열려 있었음 | `independent-proofs/site/oeis-a347409.lean` |
| `oeis-a357315` | Finiteness of the set of m with the stated neighbouring-squarefree property at multiples of m (A357315). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명 PR이 이미 열려 있었음 | `independent-proofs/site/oeis-a357315.lean` |
| `oeis-a366871` | a(0) = 0, a(n) = n - a(floor(a(n-1)/5)): the stated asymptotic a(n) ~ c n with c = (3 sqrt 5 - 5)/2 (A366871). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/site/oeis-a366871.lean` |
| `oeis-a373308` | Cube of the signed Thue-Morse generating function (A373308). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/site/oeis-a373308.lean` |
| `oeis-a373561` | A gcd-grouped sum of a quadratic expression (A373561). | 독립적인 완전한 증명 | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/site/oeis-a373561.lean` |

### formal-conjectures 형식의 독립 증명(다른 참가자의 증명이 먼저) (5)

| 문제 id | 내용 (영어) | 결과 유형 | PR | 상태 (2026-11-28) | 파일 |
|---|---|---|---|---|---|
| `OeisA212334.conjecture_1` | OEIS A212334, conjecture 1 (a supercongruence), formal-conjectures statement. | 독립적인 완전한 증명 (formal-conjectures 형식) | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/formal-conjectures/OeisA212334.conjecture_1.lean` |
| `WrittenOnTheWallII.GraphConjecture372.variants.two_paths` | WOWII Conjecture 372, variant two_paths (formal-conjectures). | 독립적인 완전한 증명 (formal-conjectures 형식) | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/formal-conjectures/WrittenOnTheWallII.GraphConjecture372.variants.two_paths.lean` |
| `WrittenOnTheWallII.GraphConjecture372.variants.regularized` | WOWII Conjecture 372, variant regularized (formal-conjectures). | 독립적인 완전한 증명 (formal-conjectures 형식) | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/formal-conjectures/WrittenOnTheWallII.GraphConjecture372.variants.regularized.lean` |
| `WrittenOnTheWallII.GraphConjecture372.conjecture372` | WOWII Conjecture 372 (formal-conjectures). | 독립적인 완전한 증명 (formal-conjectures 형식) | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/formal-conjectures/WrittenOnTheWallII.GraphConjecture372.conjecture372.lean` |
| `OeisA92243.conjecture1` | OEIS A92243, question 1 (is the prime-gap score a(n) > 0 for some n > 250000?): answered yes by the explicit witness n = 261150, certified by a kernel computation. | 독립적인 완전한 증명 (formal-conjectures 형식) | - | 미제출: 다른 참가자의 증명이 먼저 병합됨 | `independent-proofs/formal-conjectures/OeisA92243.conjecture1.lean` |

### 보정 (1)

| 문제 id | 내용 (영어) | 결과 유형 | PR | 상태 (2026-11-28) | 파일 |
|---|---|---|---|---|---|
| `IMO 2019 P1, 2020 P2, 2022 P2, 2023 P4` | Calibration runs on solved olympiad problems (not research). | 보정용 증명 | - | 해당 없음 | `independent-proofs/imo-calibration/` |

### 미해결 문제에 대한 부분 결과 (20)

| 문제 id | 내용 (영어) | 결과 유형 | PR | 상태 (2026-11-28) | 파일 |
|---|---|---|---|---|---|
| `WrittenOnTheWallII.GraphConjecture133` | Written on the Wall II, Conjecture 133 (C4-free graphs, path number vs. radius): open reduction steps. | 부분 결과 (특수한 경우 / 보조정리) | - | 미해결 문제, 미제출. (영문) Proved: several special cases (dominating five-cycle alternative, minimum-degree case of H3, light-outer case of H4, a key-lemma reduction). Open: the residual steps. Draft reductions are in unsubmitted/reductions/. | `partial-results/WrittenOnTheWallII.GraphConjecture133/` (see NOTE.md) |
| `WrittenOnTheWallII.GraphConjecture189` | Written on the Wall II, Conjecture 189 (Hamiltonian paths under an even-distance degree bound): open reduction steps. | 부분 결과 (특수한 경우 / 보조정리) | - | 미해결 문제, 미제출. (영문) Proved: the order-2s+2 slice of R1.H1.R1.H1.R1.H2 and a 3-way split of it; small-order and pendant cases of R1.H2.R1.H1; structural lemmas for R1.H1.R1.H2 and R2.H2. Open: the residual cases. | `partial-results/WrittenOnTheWallII.GraphConjecture189/` (see NOTE.md) |
| `mo-144208` | If (1^a + ... + n^a)^b = 1^c + ... + n^c for some n >= 2, must (a,b,c) = (1,2,3)? | 부분 결과 (특수한 경우 / 보조정리) | - | 미해결 문제, 미제출. (영문) Proved: n <= 4 (all a, b, c); b = 2 (all n); n = 0, 3 (mod 4) (all b); further residue classes mod 36. Open: b >= 3 with n = 1, 2 (mod 4), n >= 5. | `partial-results/mo-144208/` (see NOTE.md) |
| `mo-181683` | If r > s >= 1 are coprime and 4 r^2 s divides (r-s)^4 - 1, then r - s = 1 or 3s < 2r. | 부분 결과 (특수한 경우 / 보조정리) | - | 미해결 문제, 미제출. (영문) Proved: all cases with r - s <= 400. Open: general case. | `partial-results/mo-181683/` (see NOTE.md) |
| `mo-211283` | For n > 0 not a power of 10, the digit sum of n^(k+1) is smaller than that of n^k for infinitely many k. | 부분 결과 (특수한 경우 / 보조정리) | - | 미해결 문제, 미제출. (영문) Proved: n = 2 only. Open: general n. | `partial-results/mo-211283/` (see NOTE.md) |
| `mo-364611` | Is there a Frechet-Urysohn Tychonoff quotient of a second countable locally compact Hausdorff space that is first countable nowhere? | 오류 증거 | - | 미해결 문제, 미제출. (영문) Bug witness only: the published statement is vacuously true (empty space). See findings.md #1; no mathematical progress. | `partial-results/mo-364611/` (see NOTE.md) |
| `mo-435208` | Non-Wieferich numbers if the set of non-Wieferich primes is finite. | 부분 결과 (특수한 경우 / 보조정리) | - | 미해결 문제, 미제출. (영문) Proved: main <-> infinitely many odd non-Wieferich primes; the conclusion set is unconditionally infinite. The formalization is degenerate (findings.md #8). | `partial-results/mo-435208/` (see NOTE.md) |
| `mo-499750` | Some odd prime p has the last two base-p digits of k summing to at least p (all k > 78). | 부분 결과 (특수한 경우 / 보조정리) | - | 미해결 문제, 미제출. (영문) Proved: 78 < k < 100079, a large-prime key lemma, residue classes for p = 3, 5, 7. Open: general k. A draft reduction (R1) is in unsubmitted/reductions/. | `partial-results/mo-499750/` (see NOTE.md) |
| `mse-3534503` | For k >= 1, sigma((2k+1)^2) divides no power of (2k+1)^2. | 부분 결과 (특수한 경우 / 보조정리) | - | 미해결 문제, 미제출. (영문) Proved: prime-power case n = p^(2a) and a coprime case, plus a prime-witness reformulation. Open: general case. | `partial-results/mse-3534503/` (see NOTE.md) |
| `mse-437110` | Is there an odd x > 1 whose square has only decimal digits 0 and 1? (main asserts such x exists.) | 부분 결과 (특수한 경우 / 보조정리) | - | 미해결 문제, 미제출. (영문) Proved: necessary conditions on a witness (x^2 ends in 001; x mod 500 is 1, 249, 251 or 499). No witness below 10^23 (computer search). The statement is very likely false, but neither direction is in reach. | `partial-results/mse-437110/` (see NOTE.md) |
| `oeis-a024206` | A024206: if a(n) + 1 = p# (a primorial), then n + 1 is prime. | 부분 결과 (특수한 경우 / 보조정리) | - | 미해결 문제, 미제출. (영문) Proved: reduction to "4 p# + 1 = q^2 implies q prime", the even case, a prime-factor bound, and all primes p < 300. Open: general p. | `partial-results/oeis-a024206/` (see NOTE.md) |
| `oeis-a064097` | A064097 (a quasi-logarithm): log2 n <= a(n) < (5/2) log n. | 부분 결과 (특수한 경우 / 보조정리) | - | 미해결 문제, 미제출. (영문) Proved: the lower bound; the upper bound for all n except safe primes (a strengthened inductive form). Open: the safe-prime case. | `partial-results/oeis-a064097/` (see NOTE.md) |
| `oeis-a073918` | A073918: for each m, the primorial of the m-th prime divides a(k) - 1 for all large k. | 부분 결과 (특수한 경우 / 보조정리) | - | 미해결 문제, 미제출. (영문) Proved: the case m = 1. Open: m >= 2. | `partial-results/oeis-a073918/` (see NOTE.md) |
| `oeis-a085044` | A085044: tau(n) + tau(k) = tau(n + k) is always solvable. | 부분 결과 (특수한 경우 / 보조정리) | - | 미해결 문제, 미제출. (영문) Proved: odd n and three even sub-families. Open: the general even case. | `partial-results/oeis-a085044/` (see NOTE.md) |
| `oeis-a085264` | A085264: the sets of n with a given number of representations as positive square + positive squarefree number are finite, have maxima, and match the OEIS tables. | 부분 결과 (특수한 경우 / 보조정리) | - | 미해결 문제, 미제출. (영문) Proved: growth of representation counts implies finiteness of every level (main reduced to six precise hypotheses). Open: those hypotheses (effective analytic bounds plus a large computation). A draft reduction (R1) is in unsubmitted/reductions/. | `partial-results/oeis-a085264/` (see NOTE.md) |
| `oeis-a144743` | A144743 (a(n) = a(n-1)^2 - a(n-1) - 1, a(0) = 3): no k with 1 < k < a(n) - 1 makes (a(n)^2 - 1)(k^2 - 1) + 1 a square. | 부분 결과 (특수한 경우 / 보조정리) | - | 미해결 문제, 미제출. (영문) Proved: a Pell-type descent lemma and a Markov-surface reformulation. Open: the disjointness. | `partial-results/oeis-a144743/` (see NOTE.md) |
| `oeis-a162657` | A162657: every positive integer is the denominator of sigma(m)/m for some m. | 부분 결과 (특수한 경우 / 보조정리) | - | 미해결 문제, 미제출. (영문) Proved: four special cases and one infinite family (n = 2p). Open: the general statement. | `partial-results/oeis-a162657/` (see NOTE.md) |
| `oeis-a279884` | A279884: for n >= 1, if (n-1)^(n+1) + 1 is prime then n is prime. | 부분 결과 (특수한 경우 / 보조정리) | - | 미해결 문제, 미제출. (영문) Claimed, NOT re-verified: the conjecture except possibly for n = 2^k - 1 with k >= 13 (via a Fermat-witness chain that certifies compositeness). The Lean file timed out (30 min) when re-checked on a loaded machine and is in unverified/. Open: those Mersenne-type n. | `partial-results/oeis-a279884/` (see NOTE.md) |
| `oeis-a286885` | A286885: every 6n + 1 is x^2 + 3y^2 + 54z^2 with x, y, z natural numbers. | 부분 결과 (특수한 경우 / 보조정리) | - | 미해결 문제, 미제출. (영문) Proved: all n < 300 and a reduction lemma. Open: general n. | `partial-results/oeis-a286885/` (see NOTE.md) |
| `oeis-a306238` | A306238: for n > 1, the least k with floor(n!/k) odd is prime. | 부분 결과 (특수한 경우 / 보조정리) | - | 미해결 문제, 미제출. (영문) Proved: n < a(n) for n >= 4, non-vacuity, main for 2 <= n <= 30, and a sufficient condition (an odd quotient at j <= 2n forces a(n) prime). Open: general n. | `partial-results/oeis-a306238/` (see NOTE.md) |

## 디렉터리 구성

```
merged/                     lefttosolve.com에 병합된 증명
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
MANIFEST.md                 모든 .lean 파일의 출처, 증명 내용, 검증 상태
```

## 검사 방법

모든 파일은 lefttosolve.com의 formal-conjectures 체크아웃(커밋 `9097e2f`, Lean `v4.33.1`)을 기준으로 검사합니다.
이 체크아웃이 `OMAStatements.*`, `OMAReductions.*` 모듈을 제공합니다.

1. `GuillaumeBAUD-coder/open-math-agents`를 클론하고, 그 README에 따라 고정된 formal-conjectures 체크아웃을 준비한 뒤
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

## 크레딧

- WOWII 추측 40의 환원 R2(`submitted/reductions/`)에는 병합된 환원
  `WrittenOnTheWallII.GraphConjecture40.conjecture40.R1`의 보조정리 부분(그 파일의 43-2259행)이 그대로 들어 있습니다.
  문제 수준의 환원은 문제 모듈만 import할 수 있고 R1의 보조정리는 `private`이라서 복사해야 했습니다. **그 보조정리
  부분의 공로는 전적으로 병합된 R1 환원의 작성자에게 있습니다**(사이트 저장소에서
  `reductions/WrittenOnTheWallII.GraphConjecture40.conjecture40.R1.lean`의 이력 참고). 새로 추가한 부분(정점·간선·slack
  환원)은 우리 작업입니다.
- 명제 본문은 OEIS 항목과 그 기여자(Barker, Mathar, Wu, Kurkov 등)를 인용합니다. 원래의 형식 명제는
  formal-conjectures 프로젝트가, 사이트 명제와 환원은 lefttosolve.com이 제공했습니다.
- 다른 참가자의 증명 파일은 포함하지 않았습니다. 다른 사람이 먼저 해결한 경우 그 사실을 밝히고 우리의 독립 증명만 넣었습니다.

## 라이선스

Apache License 2.0. formal-conjectures(Apache-2.0)와 인용한 OEIS 텍스트(CC BY-SA 4.0)에 관한 주석을 포함한 `LICENSE`를 참고하세요.

## 2026-11-28 추가: 미해결 추측의 부분 결과 (`submitted/reductions-2026-11-28/`)

Lean으로 검증한 부분 결과를 사이트의 *환원* 형식(`main : H1 → … → 원래 문제`)으로 정리했습니다. 증명된 부분은 `main` 안에 있고, 가정 H_i는 여전히 **열린 부분**입니다. 모든 파일은 사이트 린트·컴파일·표준 공리 검사를 통과했고 독립 AI 심사(`REFEREE_NOTES.md`)를 거쳤습니다. 추측 자체를 푼 것이 아니라, 알려진 부분 결과를 처음으로 기계 검증하고 남은 핵심을 정확히 분리한 것입니다.
