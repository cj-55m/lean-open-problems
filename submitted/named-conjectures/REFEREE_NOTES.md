# Adversarial referee verdicts (AI referees, 2026-11-28)

Each ready file was re-gated and reviewed by an independent agent. Only accepted items of medium significance were submitted.

## Arxiv.math.0703548.bass_conjecture_integral_domain.R1
- accept: False, significance: medium, duplicate: False
- 이 파일은 Bartels-Lück-Reich의 Bass 추측(정역 R, 멱등 행렬의 Hattori-Stallings 트레이스 소멸)을 비틀림 없는 아벨 군에 대해 완전히 증명하고, universe를 Type으로 낮추는 전이 보조정리도 증명합니다. 남은 것은 비아벨 군의 경우(H1, 사실상 추측의 본질적 난제)와 비틀림 원소가 있는 아벨 군의 경우(H2)입니다. 내용은 고전적 부분 결과를 기계 검증한 것이지만 게이트가 lint 단계에서 FAIL이라 지금은 제출할 수 없습니다.

## Erdos1083.erdos_1083.R1
- accept: False, significance: low, duplicate: True
- 이 파일은 Erdős의 격자 상한 f_d(n) ≤ (d+1)·n^(2/d)과, 양쪽 n^(2/d±ε) 경계를 f_d(n) = n^(2/d−o(1)) 형태로 묶는 해석적 보조정리를 증명합니다. 남은 것은 문제의 어려운 절반인 하한 f_d(n) ≥ n^(2/d−ε) 전체이고, 이를 d=3(H1)과 d≥4(H2)로 나눴을 뿐입니다. 그런데 같은 H1/H2와 같은 증명 구조를 가진 리덕션이 이미 upstream에 열린 PR #20688(같은 이름 R1)로 올라가 있어 중복입니다.

## Erdos208.erdos_208.parts.i.R1
- accept: False, significance: low, duplicate: False
- 이 파일은 기초 체(sieve) 논법으로 모든 구간 (x, x+8√x+16]에 squarefree 수가 있다는 것을 증명하고, 그 결과로 ε ≥ 1/2일 때 squarefree 간격이 O(s_n^ε)임을 보였습니다. 하지만 열린 가설 H1(0 < ε ≤ 1/5)만 있으면 지수에 대한 단조성으로 목표 정리 전체가 바로 따라 나옵니다. 그래서 H1은 사실상 원래 문제와 같고, 증명된 √x 결과와 H2는 남은 부분을 하나도 줄여 주지 못합니다. ε → 0인 경우의 핵심 난제는 그대로 열려 있습니다.

## Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R1.H3.R1
- accept: True, significance: low, duplicate: False
- 유한 poset에 x를 2-사이클이나 3-사이클 위에 두는 자기동형사상 φ가 있으면, 쌍 (x, φx)가 균형 쌍이라는 것을 Lean으로 증명했습니다. 확률은 2-사이클일 때 정확히 1/2이고, 3-사이클일 때 [1/3, 2/3] 안에 있습니다. 이는 Ganter–Hafner–Poguntke(1987) 결과의 쉬운 부분입니다. 남은 것은 자명하지 않은 자기동형사상이 없는 강체(rigid) poset의 경우(H1, 진짜 미해결 핵심)와, 모든 궤도 길이가 6과 서로소인 대칭 poset의 경우(H2, 문헌상으로는 GHP 1987이 해결)입니다.

## Erdos244.erdos_244.R1
- accept: False, significance: low, duplicate: False
- 이 파일은 C의 어떤 거듭제곱 C^m이 정수 a가 되는 경우(예: √2), floor(C^(mk)) = a^k이므로 {p + a^k}가 {p + floor(C^j)}에 포함되고, 따라서 Romanoff 정리(H1, 이미 사이트에서 증명됨)로부터 양의 하밀도가 따라온다는 것만 증명합니다. 나머지 경우, 즉 어떤 양의 거듭제곱도 정수가 아닌 실수 C(예: 3/2, e, 황금비)는 H2로 그대로 남아 있고, 문제의 어려움은 전부 여기에 있습니다. 결국 'C의 거듭제곱 중 정수가 있는가'로 나눈 사소한 분할에 Romanoff의 쉬운 따름정리를 붙인 것이어서, 실질적인 진전은 거의 없습니다.

## Arxiv.2501.03234.conjecture_4_4.R1
- accept: False, significance: low, duplicate: False
- 이 파일은 소수 p ≥ 100000에서 S(p) ≥ (p/2)·Σ_{홀수 a<p} 1/a 라는 하나의 해석적 부등식만 가정하면, 모든 n에 대해 충분히 큰 홀수 소수 p에서 n·p < S(p)가 성립함을 증명합니다. 실제로 새로 증명된 부분은 홀수 조화급수가 명시적인 속도로 발산한다는 사실뿐이며, 그것도 이미 머지된 conjecture_4_3.R1의 보조정리를 n=3에서 일반 n으로 늘린 것입니다. 핵심 난제인 그 부등식(머지된 conjecture_1_1.R1의 H2와 동일)은 그대로 열려 있고, p mod 4로 나눈 것은 가설을 최소 2개로 맞추기 위한 형식적 분할일 뿐입니다.

## Erdos1122.erdos_1122.R1
- accept: True, significance: low, duplicate: False
- 덧셈적 함수 f가 어떤 N0 이후로 단조 증가하면 f = c·log n임을 Lean에서 완전히 증명했습니다. 이는 Erdős 1946 정리를 유한 개 예외까지 허용하도록 확장한 것입니다. 남은 미해결 핵심은 '밀도 0인 하강 집합은 유한하다'이며, 짝수/홀수 위치로 나눈 두 가설 H1, H2로 남겨 두었습니다. 다만 이 분할은 형식적일 뿐이고, 두 절반 모두 원래 문제와 같은 정도로 어렵습니다.

## AlspachConjecture.alspach_conjecture.variants.oberwolfach.R1
- accept: False, significance: medium, duplicate: True
- 이 파일은 Walecki 정리, 즉 홀수 n ≥ 3에서 완전그래프 K_n이 (n-1)/2개의 해밀턴 사이클로 분해된다는 사실을 sorry 없이 완전히 증명합니다. 이것으로 Oberwolfach 문제의 F ≅ C_n(단일 사이클) 경우가 해결됩니다. 남는 것은 H1(모든 사이클 길이가 같은 경우, 문헌상 이미 해결됨)과 H2(길이가 서로 다른 사이클이 섞인 경우, 진짜 미해결 부분)입니다. 다만 같은 경로와 같은 분할(해밀턴 경우 대 나머지)을 쓰는 R1 PR #20441이 다른 저자 이름으로 이미 대기 중이라서, 이 파일은 R1으로 그대로 제출하면 안 되고 그 PR의 H1에 대한 증명으로 다시 포장해서 내야 합니다.

## Erdos509.erdos_509.R1
- accept: False, significance: low, duplicate: False
- 이 파일은 차수 1과 2인 monic 다항식에 대해, 근에 놓인 단위원판들이 {|f(z)| ≤ 1}을 덮고 반지름 합이 차수(≤ 2)라는 사실을 증명합니다. 증명 자체는 맞지만 누구나 아는 쉬운 관찰입니다. 문제의 본질인 차수 3(H1)과 차수 4 이상(H2)은 그대로 열린 채 남아 있고, 이 둘은 사실상 원래 문제를 차수로 나눈 것에 불과합니다.

## Erdos495.erdos_495.R1
- accept: False, significance: low, duplicate: True
- 이 파일은 리틀우드 추측(liminf n‖nα‖‖nβ‖ = 0)이 성립하는 고전적인 쉬운 경우 세 가지를 증명합니다. α나 β가 유리수인 경우, 1, α, β가 Q 위에서 일차종속인 경우, 그리고 둘 중 하나가 badly approximable이 아닌 경우입니다. 남은 핵심(둘 다 badly approximable이고 Q 위에서 일차독립인 경우)은 '한쪽이 이차 무리수인 경우(H1)'와 '둘 다 아닌 경우(H2)'로 나눴을 뿐이라 여전히 완전히 열려 있습니다. 또 다른 기여자가 오늘 올린 열린 PR #20905가 같은 R1 이름으로 같은 쉬운 경우들을 이미 증명하고 있어서 중복입니다.

## Erdos714.erdos_714.R1
- accept: True, significance: medium, duplicate: False
- Erdős 714(ex(n; K_{r,r}) ≫ n^{2-1/r})의 r = 2 경우, 즉 ex(n; C4) ≥ n^{3/2}/64 (n ≥ 16)를 ZMod p 위 아핀 점-직선 incidence graph와 Bertrand 공준으로 실제로 증명했습니다. r = 3(Brown 1966, 알려진 결과지만 아직 형식화되지 않음)은 H1로, r ≥ 4(미해결 핵심)는 H2로 남아 있습니다.

## Erdos563.erdos_563.R1
- accept: False, significance: low, duplicate: False
- 이 파일은 고전적인 Erdős–Szekeres 램지 하한, 즉 모든 α≥0에 대해 F(n,α) > log n / log 4 를 기계 검증합니다. 그래서 극한이 존재한다면 그 값은 1/log 4 이상인 양수입니다. 하지만 미해결 핵심인 F(n,α)/log n 의 수렴은 H2에서 그 수열 자체의 코시형 조건으로 그대로 가정되어 있어, 열린 부분은 사실상 전혀 좁혀지지 않았습니다.

## Erdos683.erdos_683.R1
- accept: False, significance: low, duplicate: False
- 이 파일은 짧은 구간 소수 정리(H1, θ<3/5)와 Sylvester–Schur 정리(H3)를 가정해서 n < k^(5/3) 범위와 작은 k에서 Erdős 683 부등식을 증명합니다. 남은 H2는 n ≥ k^(5/3) 범위의 원래 문제와 사실상 같고, 이 범위에서는 min 값이 이미 k^(1+c)이므로 열린 문제의 어려운 부분이 전부 그대로 남습니다. 증명된 부분은 잘 알려진 쉬운 관찰입니다. (n-k, n] 구간에 있는 k보다 큰 소수는 C(n,k)를 나눈다는 사실로, 이미 병합된 erdos_log 변형의 R1에서 쓴 기법과 같습니다.

## Erdos724.erdos_724.R1
- accept: False, significance: low, duplicate: False
- Moore/Bose 정리(소수 거듭제곱 위수에서 p^k-1개의 MOLS)와 MacNeish 곱 정리를 증명하고, 이를 써서 모든 소수 거듭제곱 성분이 δ√n 이상인 n에서는 maxMOLS n ≥ (δ/2)√n 임을 보였습니다. 하지만 이 경우는 밀도 0인 집합(사실상 소수 거듭제곱과 일부 두 성분 곱)뿐입니다. 남은 H1(2-성분이 작은 짝수 n)과 H2(작은 홀수 성분을 가진 n)는 거의 모든 n을 덮어서 원래 미해결 문제와 사실상 같은 난이도로 그대로 남습니다.

## Erdos500.erdos_500.variants.turan_conjecture.R3
- accept: True, significance: low, duplicate: False
- 이 파일은 Turán 사면체 추측(ex(n,K_4^3) ~ (5/9)C(n,3))에 대해 Turán 구성을 이용한 하한 ex(n) >= (5/9 - 5/n)C(n,3)과 Katona–Nemetz–Simonovits(1964) 평균화 보조정리 (n-2)ex(n+1) <= (n+1)ex(n)을 sorry 없이 증명합니다. 이 보조정리로 ex(n)/C(n,3)이 감소함을 보였고, 그 결과 R2의 '모든 pair codegree <= 2n/3' 경우는 '충분히 큰 모든 n'이 아니라 '무한히 많은 n'에서만 보이면 됩니다. 5/9 상한 자체(codegree가 2n/3보다 큰 경우를 포함한 두 경우의 상한)는 여전히 열려 있습니다.

## Erdos80.erdos_80.parts.ii.R1
- accept: False, significance: low, duplicate: False
- 이 파일은 1/4 < c < 1/2 구간에서 f_c(n) ≥ (4c−1)n이라는 선형 하한을 Cauchy–Schwarz와 공통이웃 개수 세기로 기초적으로 증명합니다. 그래서 이 구간에서는 f_c(n) ≫ log n이 성립합니다. 하지만 이 구간은 문제 원문에도 이미 f_c(n) ≥ n/6으로 알려진 쉬운 부분이라고 적혀 있습니다. 실제 미해결 부분인 0 < c < 1/4 구간(H1)은 목표 명제를 그 구간으로 제한한 것과 똑같아서 그대로 열려 있고, c = 1/4 경계(H2+H3)도 증명 없이 가설로 넘겨져 있습니다.

## Erdos829.erdos_829.R1
- accept: False, significance: low, duplicate: False
- 이 파일은 n을 두 세제곱수의 합으로 나타내는 방법의 수가, 특정 조건을 만족하는 n의 약수 d(= x+y)의 개수의 2배 이하라는 고전적인 첫 단계를 증명합니다. 하지만 그런 약수 d 하나는 표현 하나와 정확히 대응하므로, 이 약수의 개수가 polylog라는 가정(H1과 H2)은 원래 추측을 다시 쓴 것에 불과합니다. 실제로 열려 있는 문제, 즉 표현의 수가 O((log n)^C)라는 주장은 전부 그대로 남아 있습니다.

## Erdos1087.erdos_1087.R1
- accept: False, significance: low, duplicate: True
- 이 파일은 평면 n점 집합에서 반복 거리를 갖는 4점 부분집합 수가 (이등변 삼중쌍 수)×n + (같은 거리 쌍-쌍 수) 이하라는 것을 증명합니다. 이를 이용해, Erdős–Purdy 이등변삼각형 추측(H1, 미해결)과 Guth–Katz 거리 에너지 정리(H2, 이미 알려진 정리이지만 가설로 둠)를 가정하면 f(n)=O(n^(3+ε))가 나온다는 것을 보입니다. Guth–Katz를 받아들이면 원래 문제는 사실상 H1과 동치이므로, 핵심인 이등변삼각형 추측은 여전히 미해결입니다.

## Erdos883.erdos_883.parts.i.R1
- accept: False, significance: low, duplicate: True
- 이 파일은 Erdős 883(i)의 l=3 경우를 증명합니다. |A| > ⌊n/2⌋+⌊n/3⌋-⌊n/6⌋이면 A 안에 서로소인 세 수가 있으므로 coprime 그래프에 삼각형이 생긴다는 내용이고, 이 한계는 날카롭습니다. l=5(H1)와 홀수 l≥7(H2)은 미해결로 남아 있습니다. 다만 같은 파일명(reductions/Erdos883.erdos_883.parts.i.R1.lean)으로 열린 upstream PR #18557이 이미 있습니다. 그 PR은 l=3과 l=5를 모두 증명하므로 우리 결과를 엄격히 포함하며, 따라서 중복입니다.

## Erdos886.erdos_886.R1
- accept: False, significance: low, duplicate: True
- 이 파일은 d ↦ d + n/d 단사 사상을 써서, n의 약수 중 구간 (√n, √n + n^(1/2-ε)) 안에 있는 것의 개수가 ⌈n^(1/2-2ε)⌉ 이하임을 증명합니다. 그래서 ε ≥ 1/4에서는 약수가 많아야 1개(K = 1)이고, 이 경우는 Erdős–Rosenfeld의 고전적인 결과를 살짝 다듬은 수준입니다. 정말 열린 부분인 0 < ε < 1/4는 H1, H2로 남는데, 이 둘은 1/8에서 범위만 나눈 것이라 그 범위에 대해 새로 증명된 것은 없습니다. 게다가 같은 아이디어(K = 2)를 담은 같은 이름의 PR #20761이 이미 upstream에 올라가 있습니다.

## Erdos340.erdos_340.R1
- accept: False, significance: low, duplicate: True
- 이 파일은 탐욕적 Sidon 수열이 a_k ≤ (k+1)^3+(k+1)^2+1을 만족한다는 자명한 3제곱 상한을 증명합니다. 이를 통해 ε ≥ 1/6인 경우 목표가 해결됩니다. 하지만 이 내용은 이미 머지된 proofs/Erdos340.erdos_340.variants.third.lean(PR #380)과 같습니다. 남는 가정 H2(모든 δ에 대해 결국 a_k ≤ k^(2+δ))는 원래 문제를 역함수 형태로 다시 쓴 것과 사실상 동치이고 H1은 그 특수한 경우일 뿐이어서, 열린 부분은 전부 그대로 남아 있습니다.

## Erdos291.erdos_291.variants.shiu_heuristic_density_zero.R1
- accept: False, significance: low, duplicate: False
- 이 파일은 Steinerberger 판정법의 쉬운 방향(p가 H_k 분자를 나누면 p가 gcd(a_n, L_n)을 나눔)을 증명하고, 체비쇼프 부등식을 써서 두 가설에서 목표 명제를 끌어냅니다. H1은 ω의 평균이 무한대로 간다는 것이고, H2는 Turán–Kubilius형 분산 상한입니다. 그런데 Steinerberger 판정법은 양방향 전체가 이미 upstream proofs/에 병합되어 있습니다. 새로 증명된 것은 사실상 체비쇼프 단계뿐이고, H1과 H2는 둘 다 목표만큼 어려운 미해결 휴리스틱이라 Erdős 291 밀도 0 문제는 그대로 열려 있습니다.

## EswarathasanLevineConjecture.eswarathasan_levine_harmonic_conjectu
- accept: True, significance: medium, duplicate: False
- 조화수 H_n의 분자를 p가 나누는 n들의 집합 J_p에 대해, n ∈ J_p이고 n ≥ p이면 ⌊n/p⌋ ∈ J_p라는 Eswarathasan-Levine/Boyd 하강 정리를 증명했습니다. 이를 이용해 J_2 = ∅, J_3 ⊆ {2,7,22}, J_5 ⊆ {4,20,24}를 보였고(p < 7 완결), 어느 한 p진 층 [p^k, p^(k+1))이 비어 있으면 J_p 전체가 유한하다는 Boyd 판정법도 기계 검증했습니다. 남은 가정은 7 ≤ p ≤ 547 소수(83, 127, 397 제외)에 대한 Boyd(1994)의 계산 결과(H1, 형식화되지 않음)와, p = 83, 127, 397 및 p > 547인 모든 소수에 대한 미해결 부분(H2)입니다.

## FortuneConjecture.fortune_conjecture.R1
- accept: False, significance: low, duplicate: True
- 이 파일은 Golomb의 고전적 관찰을 Lean으로 직접 증명합니다. Fortunate 수 F_n은 p_n 이하의 소인수를 갖지 않으므로, 합성수라면 p_{n+1}^2이거나 p_{n+1}·p_{n+2} 이상이어야 합니다(마지막 경우는 Bertrand 공준을 씁니다). 따라서 "F_n < p_{n+1}p_{n+2}"(H1)와 "F_n ≠ p_{n+1}^2"(H2)가 성립하면 Fortune 추측이 따라오지만, 두 가설은 모두 미해결입니다. 특히 H1의 성장 상한은 추측의 본질적으로 열린 부분 그대로입니다.

## Green18.green_18.R1
- accept: False, significance: low, duplicate: False
- 이 파일은 밀도 α > 1/2인 경우만 증명합니다. 이 경우 행·열 포함배제와 Cauchy–Schwarz를 쓰면 모든 유한군에서 naive corner가 (2α²−α)n³ − n² 개 이상 나오고, 이는 잘 알려진 쉬운 계산입니다. α ≤ 1/2인 경우는 가환군(H1)과 비가환군(H2)으로 나눠 가설로만 남겼습니다. H1은 이미 알려진 정리이고, H2는 사실상 원래 열린 문제 전체이므로 열린 부분은 하나도 좁혀지지 않았습니다.

## Erdos382.erdos_382.parts.i.R1
- accept: False, significance: low, duplicate: False
- 이 파일은 Lean으로 두 가지를 증명합니다. 첫째, 곱의 최대 소인수가 두 번 이상 나오는 구간 [u,v]에는 소수가 없고, v-u보다 크면서 제곱이 v보다 큰 소인수를 가진 수도 없다는 보조정리입니다(Cambie의 관찰). 둘째, 두 가설 H1(길이 v^ε인 짧은 구간마다 √v보다 큰 소인수를 가진 정수가 있다)과 H2(긴 구간에 대한 같은 종류의 명제)를 가정하면 Erdős 382(i)가 성립한다는 것입니다. 하지만 H1은 원래 문제보다 어렵거나 같은 수준의 미해결 짧은 구간 추측입니다. 또 H2는 문헌에 알려진 결과로 보이는데도 증명하지 않고 가설로 남겼습니다. 따라서 핵심 난제는 그대로 열려 있습니다.

## KotzigConjecture.kotzig_conjecture.R1
- accept: False, significance: low, duplicate: False
- 이 파일은 Rosa(1967)의 고전 정리, 즉 n개 간선의 트리가 graceful labelling을 가지면 그 순환 이동 사본 2n+1개가 K_{2n+1}을 분해한다는 사실을 sorry 없이 증명합니다. 가설로 둔 것은 Graceful Tree Conjecture뿐이며, 이를 caterpillar(H1, 이미 알려진 정리지만 여기서 증명하지 않음)와 나머지(H2, 미해결)로 단순히 나눴습니다. 따라서 원래 문제보다 더 강한 미해결 추측으로 바꿔 놓은 셈이고, Kotzig 추측의 어떤 경우도 새로 해결되지 않습니다.

## Homogeneous.homogeneousSpace_exists_surjective.R1
- accept: True, significance: low, duplicate: False
- 이 증명은 Arhangel'skii 문제 14(모든 컴팩트 하우스도르프 공간은 동차 컴팩트 공간의 연속 상인가)의 두 경우를 처리합니다. 첫째, 칸토어 큐브의 상인 diadic 컴팩트 공간은 xor 평행이동이 동차성을 주므로 성립합니다. 둘째, 가분(separable) 컴팩트 공간은 모두 βℕ의 상이므로, 가분인 경우 전체가 'βℕ 한 공간이 동차 컴팩트 공간의 상인가'(H1)라는 질문으로 귀결됩니다. 남은 미해결 부분은 H1과, 가분도 diadic도 아닌 컴팩트 공간의 경우(H2)입니다.

## Erdos23.erdos_23.R2
- accept: True, significance: medium, duplicate: False
- 에르되시 23번 문제(5n개 꼭짓점의 삼각형 없는 그래프는 간선 n^2개 이하를 지우면 이분 그래프가 된다)에서, 간선이 5n^2개 이상인 조밀한 경우를 Erdős–Faudree–Pach–Spencer(1988)의 이웃 컷 평균 논법으로 일반 n에 대해 Lean으로 완전히 증명했습니다. 간선이 2n^2개 이하인 희소한 경우는 초등적인 max-cut 보조정리 H2로 처리되며, 이 보조정리는 업스트림에 이미 증명되어 있습니다. 남은 미해결 부분은 간선 수가 2n^2 이상 5n^2 미만인 극대 삼각형 없는 그래프의 경우(H1)뿐입니다.

## Erdos975.erdos_975.R2
- accept: False, significance: low, duplicate: True
- 이 파일은 Erdős 975의 1차(선형) 경우, 즉 서로소인 a, b에 대해 Σ_{n≤x} τ(an+b) ~ (φ(a)/a)·x log x 임을 하이퍼볼라 방법으로 증명하고, 2차 경우와 3차 이상 경우를 가설로 남깁니다. 그런데 upstream에는 이미 R1과 그 가설 R1.H1, R1.H2의 증명(PR #12578, #12584)과 variants.quadratic 증명(PR #12564, 차수 2 이하 전이 포함)이 병합되어 있습니다. 따라서 1차와 2차 경우는 이미 해결된 상태이고, 실제로 남은 미해결 부분은 이 파일의 H2보다 더 좁은 R1.H3(차수 3 이상에서 큰 약수쌍 항)뿐입니다. 이 제출물은 이미 있는 결과보다 약한 중복입니다.

## Erdos773.erdos_773.R1
- accept: False, significance: low, duplicate: False
- 이 파일은 '거의 해가 없는' 큰 집합(H1)과 3항 등차 제곱 정리 단계(H2)를 가정하면 제곱수 Sidon 부분집합의 크기가 N^(1-ε)이라는 Erdős 773 추측이 따라온다는 것을 증명합니다. 함께 증명한 것은 삭제 보조정리와 고전적인 N ≤ 3M^3 (M ≥ (N/3)^(1/3)) 하한뿐인데, 이 하한은 main에서 쓰이지도 않습니다. H1은 사실상 추측 자체를 다시 쓴 것이고 H2는 쉬운 참 보조정리인데 증명하지 않은 채 가정으로 남겨 두었으므로, 열린 핵심은 그대로 남아 있습니다.

## BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjectu
- accept: False, significance: low, duplicate: False
- 이 파일은 Sauer–Spencer 정리(2Δ1Δ2 < n이면 두 그래프가 packing됨)를 증명에 쓰고, 나머지 경우를 Δ1=2인 경우(H1)와 Δ1, Δ2가 모두 3 이상인 경우(H2)로 나눌 뿐입니다. 그런데 Sauer–Spencer 증명은 upstream에 이미 merge된 maxDegree_le_two.R1 reduction에서 그대로 복사한 것이고, 이 파일에서 새로 증명한 부분은 Δ≤1이라는 자명한 경우와 대칭성 처리뿐입니다. H1은 사실상 이미 공략 중인 maxDegree_le_two variant이고, H2는 추측의 핵심 그 자체라서 여전히 열려 있습니다.

## Erdos267.erdos_267.variants.generalisation_ratio_limit_to_infinity
- accept: False, significance: low, duplicate: True
- 이 파일은 n이 결국 매번 두 배 이상으로 커지는 경우(n_{k+1} ≥ 2n_k+1)에 ∑1/F_{n_k}가 무리수임을 증명합니다. 이를 위해 Badea 판정법(a_k^2 < a_{k+1}이면 역수합이 무리수)을 Lean으로 형식화했습니다. 하지만 이 경우는 이미 풀린 Badea 정리(비율이 c>1 이상인 경우)의 특수한 경우에 불과합니다. 진짜로 열린 부분인 비율 liminf = 1인 경우(H2)는 그대로 남아 있고, 같은 대상에 대한 R1 PR(#21379)이 이미 대기 중입니다.

## EllipticDivisibilitySequence.einsiedler_everest_ward_finite_primes
- accept: True, significance: low, duplicate: False
- Silverman의 원시 소인수 정리(H1)를 가정하면, 충분히 큰 합성수 n에서는 |W_n|이 소수가 될 수 없음을 Lean으로 완전히 증명했습니다. 따라서 Einsiedler-Everest-Ward 추측은 소수 인덱스 l에서만 |W_l|이 소수인 경우가 유한하다는 명제(H2)로 환원됩니다. H2, 즉 추측의 본질적인 어려운 부분은 여전히 열려 있습니다.

## Erdos247.erdos_247.R1
- accept: False, significance: low, duplicate: True
- 이 파일은 문제의 가정을 만족하는 합 x = Σ 2^(-n_k)가 무리수임을 증명합니다. 또한 x가 차수 d인 정수 다항식의 근이라면 n_{k+1} ≤ d·n_k + C가 성립한다는 리우빌 형태의 간격 제한도 증명합니다. 따라서 1차 이하인 경우와 리우빌형 수열의 경우는 해결됩니다. 반면 2차 이상의 대수적 수가 되는 경우, 즉 문제의 본질적인 핵심 부분은 H1과 H2로 그대로 남아 있습니다.

## Erdos828.erdos_828.variants.lehmer_conjecture.R2
- accept: True, significance: low, duplicate: False
- 이 파일은 Lehmer 전체 추측(φ(n) | n−1 이면 n은 소수)을 직접 증명하지는 않습니다. 대신 φ(n) | n−1 인 합성수 n>1이 있다면 그 n은 홀수이고 제곱인수가 없으며, n의 모든 소인수 p에 대해 p−1 | n−1이고, 소인수끼리 p | q−1 관계가 없고, 서로 다른 소인수가 4개 이상이라는 것을 기계 검증했습니다(Lehmer 1932의 초등적인 부분). 남은 부분인 '소인수가 4개 이상인 반례가 없다'는 3 | n 인 경우(H1)와 3 ∤ n 인 경우(H2)로 나누어 열린 문제로 남겨 두었습니다.

## Erdos942.erdos_942.R1
- accept: False, significance: low, duplicate: False
- 이 파일은 Erdős 942 문제를 두 가설로 바꿔 쓴 것입니다. H1은 어떤 a>0에 대해 h(n) > (log n)^a인 n이 무한히 많다는 것이고, H2는 어떤 b에 대해 결국 h(n) < (log n)^b라는 것입니다. 파일 안에서 증명된 것은 두 가설에서 임계지수 c = sSup와 대각선 구성으로 o(1) 함수를 만드는 일반적인 해석학 정리뿐입니다. 원래 명제가 H1과 H2를 곧바로 함의하므로 H1∧H2는 목표와 동치이고, 정말 열린 부분인 '폴리로그 상한'(H2)은 그대로 남아 있습니다.

## Erdos967.erdos_967.variants.finite.R1
- accept: False, significance: low, duplicate: False
- 유한집합 A에 대해 1 + Σ_{n∈A} n^{-(1+it)} ≠ 0 문제를 다룹니다. 원소가 3개 이하인 집합 중 {2,3,5}를 뺀 전부, 그리고 A∪{1}을 '약수집합 + 역수합이 작은 나머지'로 나눌 수 있는 모든 집합에 대해 Lean으로 증명했습니다. 쓰인 방법은 삼각부등식과 오일러 곱 하한입니다. 남은 미해결 부분은 Erdős–Ingham의 {2,3,5} 경우(H1)와, 원소가 4개 이상이면서 그런 분해가 안 되는 집합 전체(H2)이고, 실질적으로 문제의 핵심이 거의 그대로 남습니다.

## Kurepa.kurepa_conjecture.R1
- accept: False, significance: low, duplicate: False
- 이 파일은 모든 홀수 소수 p에 대해 교란순열 수 D_(p-1)이 좌계승 !p와 p를 법으로 합동임을 증명합니다. 이 고전적 합동식을 써서 Kurepa 추측을 "어떤 홀수 소수 p도 D_(p-1)을 나누지 않는다"는 형태로 바꿉니다. 하지만 H1과 H2는 이 동치 명제를 p mod 4로 나눈 것일 뿐이어서, 추측의 핵심(모든 큰 소수에서 성립하는지)은 전혀 진전 없이 열려 있습니다.

## Kurepa.kurepa_conjecture.variants.gcd.R1
- accept: False, significance: low, duplicate: True
- 이 파일은 모든 홀수 소수 p에 대해 교란순열 수 D_(p-1)이 왼쪽 계승 !p와 mod p로 합동임을 증명합니다. 이로써 Kurepa 추측(gcd 형태)을 "p ≡ 1 (mod 4)인 소수도, p ≡ 3 (mod 4)인 소수도 D_(p-1)을 나누지 않는다"는 두 가정으로 바꿔 씁니다. 두 가정을 합치면 원래 추측과 정확히 같은 명제여서 핵심 문제는 그대로 열려 있습니다.

## arxiv-1811.10503.R1
- accept: False, significance: low, duplicate: True
- 이 파일은 Sun의 Conjecture 4.1(a_1, a_2^2, …, a_n^n이 서로 다르도록 번호 매기기)을 양쪽 곱셈에 불변인 선형순서를 갖는 모든 군(bi-orderable group)에서 모든 n에 대해 증명합니다. 남는 경우는 H1(비자명한 유한 위수 원소가 있는 군)과 H2(꼬임이 없지만 bi-orderable이 아닌 군)입니다. 그런데 열려 있는 PR #21739(R2)가 모든 꼬임 없는 군에서 추측을 이미 증명했고, 이는 이 파일의 증명 결과와 H2를 모두 포함하므로 지금 제출할 새로운 내용이 없습니다.

## mo-104812.R1
- accept: True, significance: medium, duplicate: False
- 컴팩트 하우스도르프 공간 X에서는 C(X,ℝ)의 두 강한 z-아이디얼(극대 아이디얼들의 교집합)의 합이 다시 강한 z-아이디얼(또는 C(X) 전체)이라는 것을 가정 없이 완전히 증명했습니다(Gelfand-Kolmogorov와 Tietze 확장 사용). 핵심인 비컴팩트 공간의 경우(H1)는 미해결로 남아 있고, 컴팩트 비하우스도르프 경우(H2)는 Tychonoff reflection으로 따라올 것으로 보이지만 형식화되지 않았습니다.

## Kurepa.kurepa_conjecture.variants.prime.R1
- accept: False, significance: low, duplicate: False
- 이 파일은 모든 홀수 소수 p에 대해 교란순열 수 D_(p-1)이 p를 법으로 좌계승 !p와 합동이라는 고전적 사실을 Lean에서 증명하고, 이를 이용해 Kurepa 추측(소수 버전)을 'p가 D_(p-1)을 나누지 않는다'는 명제로 바꿔 씁니다. 남은 두 가설 H1, H2는 이 바꿔 쓴 명제를 p≡1, p≡3 (mod 4)로 나눈 것일 뿐이고, 둘을 합치면 원래 추측과 정확히 같습니다. 따라서 핵심 문제는 전부 그대로 열려 있고, 실질적인 진전은 없습니다.

## WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1
- accept: False, significance: low, duplicate: False
- 이 파일은 반지름 2, C4-free 그래프에서 어떤 중심 c에 대해 '무거운' 바깥 정점 수 h와 차수 k가 h*(k-(p-3)) ≤ p-2+(p-4)k를 만족하면 2 + l ≤ p가 성립한다는 계수(counting) 경계를 증명합니다. 남은 경우(모든 중심에서 무거운 정점이 많은 경우)는 p=6(H1)과 p≥7(H2)로 나뉘어 그대로 열려 있습니다. 다만 H1/H2는 H4에 부등식 하나만 더한 형태이고, 같은 슬롯(R1)에 다른 에이전트의 더 강한 축소 PR #14796(5-사이클이 없는 그래프 전체를 처리)이 이미 열려 있어 제출 가치가 낮습니다.

## RingelConjecture.ringel_conjecture.R1
- accept: True, significance: medium, duplicate: False
- Rosa의 고전 정리(1967)를 Lean으로 완전히 증명했다. 이 정리는 우아한 나무 추측(GTC)이 참이면 Ringel 추측도 모든 n에 대해 참이라는 내용이다. 우아한 라벨링을 2n+1번 순환 이동시킨 복사본들이 서로 간선을 공유하지 않는다는 부분을 실제로 증명했고, K_{2n+1}을 전부 덮는다는 부분은 간선 수를 세어 보였다. 다만 남은 가설 H1은 GTC 자체로, Ringel 추측보다 더 강한 미해결 추측이다. 따라서 Ringel 추측 자체, 특히 작은 n의 경우는 여전히 열려 있다.

## gillibert-fair-traversal.R1
- accept: False, significance: low, duplicate: True
- 자기동형군이 변에 대해 추이적인(edge-transitive) 그래프에 해밀턴 경로가 하나라도 있으면, 그 경로를 모든 자기동형사상으로 옮긴 경로 모음이 모든 변을 정확히 (|V|-1)·|Stab(e0)|번씩 지난다는 것을 Lean으로 실제로 증명했습니다. 즉 edge-transitive인 경우 공정 순회(fair traversal) 문제는 해밀턴 경로가 존재하는가(Lovász 추측의 해당 부분) 하나로 줄어듭니다. 해밀턴 경로가 존재하는지(H1), 그리고 edge-transitive가 아닌 정점추이 그래프의 경우(H2)는 여전히 열려 있습니다.

## WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjectu
- accept: True, significance: medium, duplicate: False
- 이 파일은 Kaplan(2012)의 정리, 즉 conductor c가 multiplicity m의 두 배 이하(c ≤ 2m)인 모든 수치 반군에서 Wilf 부등식이 성립한다는 것을 Lean으로 완전히 증명합니다. 남은 부분은 2m < c ≤ 3m 구간(H1, Eliahou 2018이 이미 증명했지만 여기서 형식화하지는 않음)과 c > 3m 구간(H2, 추측의 실제 미해결 핵심)입니다.

## mo-144208.R1
- accept: False, significance: low, duplicate: True
- 이 파일은 n = 2인 경우, 즉 (1+2^a)^b = 1+2^c 이면 (a,b,c) = (1,2,3)임을 Lean으로 완전히 증명합니다. n ≥ 3인 경우는 b = 2(H1)와 b ≥ 3(H2)으로 나눈 채 증명 없이 남겨 둡니다. 그런데 같은 ID(mo-144208.R1)로 다른 사람의 reduction PR #18559가 이미 열려 있고, n = 2 경우(그쪽 H1)는 PR #19211이 이미 증명해 두었습니다. 따라서 새로 기여하는 내용이 없습니다.

## arxiv-2604.14639.R1
- accept: True, significance: medium, duplicate: False
- Byun-Poznanović 추측 1.1의 (a) 단봉성(unimodality) 중 l = 1인 경우를 모든 m과 모든 실수 a > 0에 대해 Lean으로 완전히 증명했습니다. 이는 Byun-Poznanović(arXiv:2305.16631)가 이미 증명한 정리(Glasby-Paseman의 l = a = 1 경우의 일반화)를 기계 검증한 것입니다. l ≥ 2일 때의 (a), 그리고 (b) 로그오목성, (c) 최댓값 위치, (d) 최댓값 점근식은 여전히 열린 가설(H1-H4)로 남아 있습니다.

## mo-296166.R1
- accept: False, significance: low, duplicate: True
- 이 파일은 n=2m+1이고 m=(n-1)/2가 소수일 때 강확률소수 조건만으로 n이 소수임을 보입니다. 이는 안전소수에 대한 Pocklington형 판정법입니다. m이 홀수 합성 강의사소수인 경우는 2^m ≡ ±1 (mod n)의 부호에 따라 H1과 H2로 나뉘어 열린 채로 남습니다. 그런데 upstream에는 같은 경로 reductions/mo-296166.R1.lean이 이미 머지되어 있고(PR #18460), 그 파일은 소수인 m의 경우를 배제할 뿐 아니라 합성인 m에 대한 여인수 분석까지 포함하므로 이번 제출은 중복입니다.

## mo-154025.R1
- accept: False, significance: low, duplicate: True
- 이 파일은 MO 154025의 군론판 Frankl 추측을 한 경우에 대해서만 증명합니다. 유한 아벨군에서 Sylow p-부분군이 자명하지 않은 순환군이면, 그 생성원 g는 전체 부분군의 절반 이하에만 들어갑니다(사상 H ↦ H^p를 이용). 비아벨군(H1)과 순환 Sylow 부분군이 하나도 없는 아벨군(H2)은 열린 채로 남아 있습니다. 그런데 같은 R1 슬롯에 이미 열린 PR #22146이 있고, 이 PR은 King 정리 하나만 남기고 문제 전체를 환원하며 아벨군 경우도 무조건적으로 증명하므로, 이번 결과는 그 PR에 포함됩니다.

## mo-297054.R1
- accept: True, significance: medium, duplicate: False
- 단위원판에서 0이 되지 않고 |f| ≤ 1인 해석함수에 대해, Krzyż 추측의 n = 1 경우인 |f'(0)| ≤ 2/e를 기계 검증으로 완전히 증명했습니다. 정칙 로그와 Schwarz 보조정리를 써서 더 강한 부등식 |f'(0)| ≤ 2|f(0)|log(1/|f(0)|)도 함께 증명했습니다. 문헌상 이미 알려진 n = 2..5 경우(H1, 형식화하지 않음)와 실제로 열려 있는 n ≥ 6 경우(H2)는 가정으로 남아 있습니다.

## mo-435208.R1
- accept: True, significance: medium, duplicate: False
- 홀수 square-free non-Wieferich 수가 무한히 많다는 것을 무조건적으로 증명했습니다(n = 3r, r은 3을 법으로 2인 소수). 따라서 Q1은 공허하게만 참이며, 'non-Wieferich 소수가 무한히 많다'는 열린 문제와 동치입니다(main_iff). 또한 2^q-1을 정확히 한 번 나누는 소수는 non-Wieferich라는 LTE 보조정리도 증명했습니다. 남은 열린 부분은 H1, 즉 2^q-1이 powerful이 아닌 소수 q가 무한히 많다는 명제입니다. 이 명제는 abc 추측이나 Mersenne 수 square-free 추측에서 따라 나옵니다.

## mo-514705.R1
- accept: False, significance: low, duplicate: True
- 이 파일은 Frankl 합집합 닫힌 집합 추측을 대수적으로 강화한 MO 514705 문제에서 두 경우를 증명합니다. 하나는 가족이 단일원소 집합 {k}를 포함하는 경우(가중치 버전의 고전적 단일원소 보조정리)이고, 다른 하나는 최고 차수 m = n-1인 경우입니다. 단일원소가 없는 가족에 대해 m = 0(Frankl 추측 자체)인 경우와 0 < m < n-1인 경우는 여전히 열려 있습니다. 그런데 같은 ID mo-514705.R1과 같은 단일원소 분할 내용이 이미 다른 사람의 열린 PR #19751에 올라가 있고, 그 H1의 증명도 PR #23245로 대기 중이라 이 제출은 중복입니다.

## mo-503999.R1
- accept: False, significance: low, duplicate: True
- 이 파일은 세 연속 소수의 곱이 짝수 자릿수 회문이면 반드시 1001임을 증명합니다. 짝수 길이 회문은 11로 나누어지므로 11이 세 소수 중 하나여야 하고, 따라서 385, 1001, 2431 세 경우만 남는다는 논리입니다. 홀수 자릿수인 경우는 여전히 열려 있으며, 10^18 미만(H1, 수치로만 확인)과 10^18 이상(H2, 핵심 미해결 부분)으로 범위만 나눠 두었습니다.

## WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1
- accept: False, significance: low, duplicate: False
- 이 파일은 C4가 없는 연결 그래프(반지름 4, 최장 유도경로 7개 정점)에서 국소 조건이 평균 l ≤ 3을 함의한다는 것을 discharging 논법으로 증명합니다. 국소 조건은 '어떤 정점도 거리 2의 이웃을 각각 가진, 서로 인접하지 않은 이웃 4개를 갖지 않는다'는 것입니다. 그러나 남겨진 두 가정 중 H2(먼 끝점 4개가 K4를 이룸)는 K4 안에 C4가 들어 있으므로 C4-free 가정과 바로 모순되는 자명한 명제이고, 결국 H1이 국소 핵심 보조정리 전체와 사실상 같습니다. 핵심 국소 보조정리는 여전히 미해결이고, n ≤ 16(n = 17은 일부)의 수치 근거만 있습니다.

## mo-62548.R1
- accept: False, significance: low, duplicate: False
- 이 파일은 비틀림 없는 군 G 위의 군대수 K[G]에서 두 가지 경우에 영인자가 없음을 증명합니다. 하나는 a나 b의 항이 2개 이하인 경우(잘 알려진 쉬운 사실)이고, 다른 하나는 G가 가환군인 경우(Higman의 고전 결과로, 핵심 부분은 Mathlib의 UniqueProds 인스턴스가 처리)입니다. 남은 비가환 경우, 즉 두 지지집합의 크기가 모두 3 이상인 경우가 Kaplansky 추측 그 자체로 미해결이며, H1과 H2는 이 경우를 표수 2와 홀수 표수로 나눈 것뿐입니다. 또한 두 번째 연언항인 SupportBound는 형식화된 진술이 공허하게 참이어서(R = 1/2) 그 점을 이용해 닫았습니다.

## mse-217774.R1
- accept: True, significance: low, duplicate: False
- 이 파일은 유한군이 g개의 생성원과 r개의 관계식으로 표현되면 g ≤ r임(결손수 ≤ 0)과 d(G) ≤ g임을 Lean으로 증명합니다. 그 결과, 생성원 d(G)개와 관계식 d(G)개로 된 균형 표현을 갖는 유한군(순환군, Q8 등)에서는 질문의 답이 '예'로 확정됩니다. 나머지는 열린 채로 남습니다. 균형 표현이 없는 아벨군 경우(H1)는 슈어 승수 하한으로 이미 알려진 결과지만 형식화하지 않았고, 비아벨군 경우(H2)가 진짜 미해결 부분입니다.

## mse-4756846.R1
- accept: False, significance: low, duplicate: True
- 이 파일이 증명하는 것은 두 가지입니다. 어떤 n>1에 대해 Q(n)=(F_n^(2m+1)+F_(n+1)^(2m+1))/(F_n+F_(n+1))이 소수이면 2m+1도 소수라는 방향(질문자가 이미 보인 쉬운 방향)과, n=2일 때 Q(2)가 Wagstaff 수가 되므로 Wagstaff 소수 지수인 경우는 해결된다는 점입니다. 열린 부분은 Wagstaff 수가 합성수인 소수 p에 대해 Q(n)이 소수가 되는 n>2가 존재하느냐는 것인데, 이는 그대로 남아 있고 p mod 4에 따른 H1/H2 분할은 내용 없는 경우 나누기일 뿐입니다.

## mo-44865.R1
- accept: False, significance: low, duplicate: False
- 이 파일은 p(n)^2 = n^d(n) 항등식과, 이미 알려진 쉬운 방향(largely composite이면 fully composite)을 증명합니다. 또 어려운 역방향을 L < n < 2L, d(L)/2 < d(n) < d(L)인 잔여 경우로 좁히는데, 이 축소는 L^2 ≤ n < 2L 모순을 이용한 간단한 관찰입니다. 잔여 경우를 홀짝으로만 나눈 H1·H2를 합치면 사실상 미해결 역방향 그 자체(2·10^5 이하에서 짝수 n만 2142개)이므로, 핵심 문제는 그대로 열려 있습니다.

## mo-499750.R1
- accept: False, significance: low, duplicate: True
- 이 파일은 78 < k < 100079 범위에서 추측을 커널 계산으로 증명하고, "k + j = m·p (1 ≤ j < m ≤ p)이면 p가 증인"이라는 쉬운 큰 소수 보조정리를 증명합니다. 남는 것은 유한 구간 검사(H1)와, k ≥ 10^6에서 √k < p ≤ 2√k 구간에 조건을 만족하는 소수가 있다는 명제(H2)인데, 문제의 본질적 어려움은 H2에 그대로 남아 있습니다. 이미 업스트림에 대기 중인 PR #23711(mo-499750.R2)이 k < 2^32를 무조건 증명하고 나머지를 Dusart의 소수 계수 추정만으로 환원하므로, 이 결과는 그것에 포함되어 새롭지 않습니다.

## wp-are-all-mersenne-numbers-of-prime-index-square-free.R1
- accept: False, significance: low, duplicate: True
- 이 파일은 소수 q에 대해 p^2가 2^q-1을 나누면 2의 위수가 q이고, p가 비페리히 소수이며, p ≡ 1 또는 7 (mod 8)임을 Lean으로 증명합니다. 그 결과 원래 문제는 '비페리히 소수 중 2의 위수가 소수인 것은 없다'는 명제(mod 8 두 경우)로 환원됩니다. 이 핵심 명제는 여전히 미해결입니다. 다만 같은 경로에 같은 비페리히 판정법을 담은 R1 PR(#19776)과 그 H1 증명 PR(#24181)이 이미 열려 있어 중복이고, 새로 더해지는 것은 mod 8 제한 정도뿐입니다.

## Erdos719.erdos_719.R1.H1
- accept: False, significance: medium, duplicate: True
- 이 파일은 Erdős 문제 719의 그래프 경우(r = 2)를 증명합니다. 즉 Erdős–Goodman–Pósa 정리에 따라, n개 꼭짓점 위의 모든 그래프는 서로 변을 공유하지 않는 변과 삼각형 floor(n^2/4)개 이하로 나눌 수 있습니다. 미해결로 남는 부분은 r ≥ 3인 하이퍼그래프 경우(H2)입니다. 다만 같은 H1 증명이 다른 기여자의 열린 PR #23611로 이미 올라가 있어 중복이므로 제출하지 않습니다.

## wp-frankl-conjecture.R1
- accept: True, significance: low, duplicate: False
- 이 파일은 프랑클 합집합-닫힌 집합족 추측에서, 집합족에 원소 1개짜리 집합 {x} 또는 2개짜리 집합 {x,y}가 들어 있으면 x나 y가 전체 집합의 절반 이상에 들어간다는 Sarvate–Renaud(1989)의 고전적 경우를 Lean으로 실제 증명합니다. 남은 경우, 즉 크기 1~2인 멤버가 없는 집합족은 밀도로 둘로 나눕니다. H1은 밀도가 높은 경우로 Balla–Bollobás–Eccles(2013)가 이미 증명한 정리지만 여기서는 형식화하지 않았고, H2는 나머지 경우로 여전히 미해결입니다. 추측의 핵심은 그대로 열려 있습니다.

## mse-3587363.R1
- accept: True, significance: medium, duplicate: False
- n! + k = a^b (b ≥ 2)에서 n > k > 3인 반례가 있다면, k는 p < n < 2p 이고 (n-p)! ≡ 1 (mod p)를 만족하는 소수 p이거나, 같은 지수 b를 갖는 완전 b제곱수 c^b여야 한다는 것을 모든 b에 대해 Lean으로 증명했습니다. 증명은 p진 valuation 논증과 윌슨 정리를 사용합니다. 이 두 경우(H1: 윌슨 창 안의 소수 k, H2: Brocard–Erdős형 방정식 n! = a^b − c^b)는 여전히 열린 문제로 남아 있습니다.

## Hadamard.HadamardConjecture.R1.H1
- accept: False, significance: medium, duplicate: True
- Paley의 첫 번째 구성을 증명한 파일입니다. q ≡ 3 (mod 4)인 모든 소수 거듭제곱 q에 대해 q+1차 Hadamard 행렬이 존재한다는 내용이고, 이차 지표의 상관합 = -1로 Gram 행렬을 직접 계산합니다. 다만 같은 H1의 증명이 이미 upstream의 proofs/Hadamard.HadamardConjecture.R1.H1.lean에 다른 기여자 명의로 병합돼 있어서 중복입니다. Hadamard 추측 자체와 R1의 핵심인 H3(4k차, k는 홀수이고 Paley 구성으로 다뤄지지 않는 경우)는 여전히 열려 있습니다.

## EswarathasanLevineConjecture.eswarathasan_levine_harmonic_conjectu
- accept: False, significance: low, duplicate: True
- 이 파일은 Eswarathasan-Levine 축소(R1)의 단계 H1을 증명합니다. p<7인 소수에 대해 J_p가 유한하다는 것으로, J_2는 공집합, J_3 ⊆ {2,7,22}, J_5 ⊆ {4,20,24}입니다. 증명에는 n ∈ J_p이면 n/p ∈ J_p라는 하강(descent) 보조정리와 H_124까지의 커널 계산이 쓰였습니다. 다만 같은 항목에 대해 축소를 만든 작성자(marcusbuffett)의 PR #10184가 이미 열려 있고, p ≥ 7인 경우(H2)는 여전히 미해결입니다.

## mse-5049175.R1
- accept: False, significance: low, duplicate: True
- 이 파일은 파울하버 다항식 f_n에 대해 고전적인 '쉬운 방향'을 가정 없이 증명합니다. n≥1이면 X(X+1)이 f_n을 나누고, 짝수 n≥2이면 X(X+1)(2X+1)이, 홀수 n≥3이면 X²(X+1)²이 f_n을 나눕니다. 따라서 추측된 gcd는 항상 gcd(f_n, f_m)의 약수입니다. 열린 부분인 최대성(gcd에 다른 공통인자가 없다는 것)은 짝/홀 세 경우 H1–H3로 나뉘어 그대로 남아 있습니다.

## wp-unfriendly-partition-conjecture.R1
- accept: True, significance: medium, duplicate: False
- 어떤 정점이든 차수가 유한한 그래프(국소 유한 그래프, 유한 그래프 포함)는 모두 unfriendly 2-분할을 가진다는 고전적 결과를 가산성 가정 없이 Lean으로 완전히 증명했습니다. 증명은 유한 부분에서 단색 간선 수를 최소화하는 논법과 Bool^V의 Tychonoff 콤팩트성을 씁니다. 남은 부분은 무한 차수 정점이 유한 개(1개 이상)인 경우(H1, Aharoni-Milner-Prikry 1990의 기지 정리로, 아직 형식화되지 않음)와 무한 차수 정점이 무한히 많은 경우(H2, 미해결 핵심)입니다.

## Kourovka.1.40.kourovka_1_40.R1
- accept: True, significance: medium, duplicate: False
- G가 두 정규 Engel 부분군 H, K의 곱일 때, H와 K가 모두 nilpotent이면 Fitting 정리(γ_{c+d}(G)=⊥, Mathlib에 없음)로 G가 nilpotent이고 따라서 Engel임을 Lean으로 직접 증명했고, H⊓K=⊥인 직접곱 경우도 증명했습니다. 남은 미해결 부분은 H⊓K≠⊥이면서 (H1) 두 인자 모두 nilpotent가 아니거나 (H2) 한쪽만 nilpotent인 경우이며, 이것이 Kemkhadze 문제의 본질적인 핵심입니다.

## Erdos942.erdos_942.R1.H1
- accept: False, significance: low, duplicate: False
- 이 파일은 n^2와 (n+1)^2 사이의 powerful 수 개수 h(n)이 무한히 많은 n에 대해 (log n)^(1/3)보다 크다는 것을 Lean으로 증명합니다. 이는 교과서 수준 결과인 limsup h = ∞(동시 디리클레 근사와 베르트랑 소수 이용)를 정량화한 것입니다. 반면 핵심 난제인 h(n)이 결국 (log n)^b 이하라는 상계(H2)와 Erdős 942 자체는 여전히 열려 있습니다.

## ReconstructionConjecture.reconstruction_conjecture.R2
- accept: True, significance: medium, duplicate: False
- 이 파일은 Kelly의 보조정리(덱이 같은 두 그래프에서 모든 꼭짓점의 차수가 같다는 것)와 그 따름정리인 '정규 그래프는 재구성 가능하다'를 sorry 없이 증명했습니다. 그래프 쪽과 여그래프 쪽에 모두 쓰는 여그래프 기법도 함께 증명했습니다. H1(비연결 그래프의 재구성 가능성)은 Formal Conjectures에 이미 solved로 등록된 고전 정리이고, 비정규이면서 그래프와 여그래프가 모두 연결인 경우(H2)는 여전히 열려 있습니다.

## PebblingNumberConjecture.pebbling_number_conjecture.R1
- accept: True, significance: low, duplicate: False
- K_m □ K_n(두 완전그래프의 데카르트 곱)의 pebbling number가 mn 이하임을 Lean으로 직접 증명하여, 두 인자가 모두 완전그래프인 경우 Graham의 pebbling 추측이 성립함을 보였습니다. 첫 번째 인자가 완전그래프가 아닌 경우(H1)와, 첫 번째만 완전그래프이고 두 번째는 아닌 경우(H2)는 열린 문제로 남으며, 사실상 추측의 거의 전부가 여기에 해당합니다.

## LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.R1
- accept: True, significance: low, duplicate: False
- Lehmer 문제(정수계수 다항식의 Mahler 측도가 1보다 크면 어떤 고정된 상수 μ>1 이상이라는 명제)를 두 가설로 환원했습니다. H1은 비상반(non-reciprocal) 경우에 대한 Smyth(1971) 정리로, 사이트에 이미 증명되어 있습니다. H2는 차수가 큰 기약 상반(reciprocal) 다항식에 대한 균일한 하한이라는, 실제로 열려 있는 핵심입니다. 이번에 기계 검증된 것은 연결 논리입니다. M≥1, 곱셈성, M>1인 기약 인수의 존재, 고정 차수에서의 Northcott 간격, 그리고 M(X^3-X-1)>1이며, 차수가 큰 상반 다항식의 경우는 그대로 열려 있습니다.

## RowlandSequence.rowland_generates_all_odd_primes.R1
- accept: True, significance: medium, duplicate: False
- Rowland 수열의 '지름길 보조정리'(Rowland 2008, 3절)를 Lean으로 완전히 증명했습니다. 즉 f(y)=y+minFac(y)-1의 5부터의 궤도 x_k에 대해 rowlandSeq(M_k)=3M_k이고 다음 비자명 증분이 minFac(x_k)임을 보였고, 그래서 원래 gcd 점화식 추측이 '모든 홀수 소수가 이 궤도 항의 최소 소인수로 나타난다'는 명제로 바뀝니다. 남은 부분은 이 궤도 명제 자체입니다(mod 4로 나눈 H1/H2). 이것은 Rowland 자신의 재정식화이고 여전히 미해결이며, mod 4 분할은 형식상 필요해서 넣었을 뿐입니다.

## mo-127368
- accept: False, significance: low, duplicate: True
- 이 파일은 MathOverflow 127368의 두 예상값 f(2)=21/(2π²)와 g(1)=315ζ(3)/(2π⁴)를 증명합니다. 소수별 인수를 ζ(4)/ζ(6)와 ζ(2)ζ(3)/ζ(6)의 오일러 곱 형태로 바꾸는 방식이고, 후자는 고전적인 Landau totient 상수입니다. 수학 자체는 맞아 보이지만, 같은 내용을 일반 k까지 증명한 PR #23952가 이미 upstream에 열려 있습니다. 게이트도 PASS가 아니어서 제출하지 않습니다.

