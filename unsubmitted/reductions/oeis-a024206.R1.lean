import OMAStatements.S_oeis_a024206
import Mathlib

/-! # A024206: reduction to two statements about squares of the form 4 p# + 1

With q = n + 1 the hypothesis of the problem reads floor(q^2 / 4) = p#.
Proved here (inside `main`, no hypotheses used):
* q even is impossible (p# is squarefree and at least 2), hence q^2 = 4 p# + 1;
* every prime factor of q exceeds p, so a composite q is a product r * s with r, s > p;
* the problem for every prime p < 300 (4 p# + 1 is a square only for p = 2, 3, 5, 7, 17,
  with q = 3, 5, 11, 29, 1429, all prime; certified by explicit integer square roots).
What remains: H1 is a finite check (primes in [300, 10000)), H2 is the residual open core in
purely multiplicative form (no floor division, no primality in the conclusion). -/

namespace OMA.R_oeis_a024206_R1
open OMA.S_oeis_a024206

/-- For primes 300 ≤ p < 10000 the number 4 p# + 1 is not a perfect square. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 300 ≤ p → p < 10000 → ¬ IsSquare (4 * primorial p + 1)

/-- For primes p ≥ 10000 the number 4 p# + 1 is not the square of a product of two
integers that both exceed p. -/
def H2 : Prop := ∀ p r s : ℕ, p.Prime → 10000 ≤ p → p < r → p < s →
  (r * s) ^ 2 ≠ 4 * primorial p + 1

theorem sqfree_primorial (n : ℕ) : Squarefree (primorial n) := by
  induction n with
  | zero => simp [primorial, Finset.filter_singleton, Nat.not_prime_zero]
  | succ n ih =>
    unfold primorial at ih ⊢
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.prod_insert (by simp)]
      rw [Nat.squarefree_mul_iff]
      refine ⟨?_, h.squarefree, ih⟩
      rw [Nat.Prime.coprime_iff_not_dvd h]
      intro hd
      have := (Nat.Prime.dvd_primorial_iff (n := n) h).1 (by simpa [primorial] using hd)
      omega
    · exact ih

theorem two_le_primorial {p : ℕ} (hp : p.Prime) : 2 ≤ primorial p := by
  have h2 : 2 ∣ primorial p := (Nat.Prime.dvd_primorial_iff Nat.prime_two).2 hp.two_le
  exact Nat.le_of_dvd (primorial_pos p) h2

/-- Unfolding: the hypothesis is `(n+1)^2/4 = p#`. -/
theorem hyp_iff {n p : ℕ} (hn : 1 ≤ n) : a n + 1 = primorial p ↔ (n + 1) ^ 2 / 4 = primorial p := by
  unfold a
  have : 1 ≤ (n + 1) ^ 2 / 4 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith
  omega

/-- q even is impossible. -/
theorem even_case {m p : ℕ} (hp : p.Prime) (h : (2 * m) ^ 2 / 4 = primorial p) : False := by
  have h1 : (2 * m) ^ 2 / 4 = m * m := by
    rw [show (2 * m) ^ 2 = 4 * (m * m) by ring]; exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [h1] at h
  have hs := sqfree_primorial p
  rw [← h] at hs
  have hu := hs m (dvd_refl _)
  have hm : m = 1 := Nat.isUnit_iff.1 hu
  have := two_le_primorial hp
  rw [← h, hm] at this
  omega

/-- So q = n+1 is odd and q^2 = 4 p# + 1. -/
theorem sq_eq {n p : ℕ} (hp : p.Prime) (h : (n + 1) ^ 2 / 4 = primorial p) :
    (n + 1) ^ 2 = 4 * primorial p + 1 := by
  rcases Nat.even_or_odd' (n + 1) with ⟨m, hm | hm⟩
  · rw [hm] at h; exact (even_case hp h).elim
  · rw [hm] at h ⊢
    have : (2 * m + 1) ^ 2 = 4 * (m * m + m) + 1 := by ring
    rw [this] at h ⊢
    omega

/-- Every prime factor of q exceeds p. -/
theorem factor_gt {q p r : ℕ} (h : q ^ 2 = 4 * primorial p + 1)
    (hr : r.Prime) (hd : r ∣ q) : p < r := by
  by_contra hle
  have h1 : r ∣ primorial p := (Nat.Prime.dvd_primorial_iff hr).2 (by omega)
  have h2 : r ∣ q ^ 2 := dvd_pow hd (by norm_num)
  rw [h] at h2
  have h3 : r ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_left h1 4)).1 h2
  exact hr.one_lt.ne' (Nat.dvd_one.1 h3)

/-- A composite q with q^2 = 4 p# + 1 is a product of two integers exceeding p. -/
theorem composite_split {q p : ℕ} (hq : 2 ≤ q) (h : q ^ 2 = 4 * primorial p + 1)
    (hnp : ¬ q.Prime) : ∃ r s : ℕ, p < r ∧ p < s ∧ q = r * s := by
  have hmf := Nat.minFac_prime (show q ≠ 1 by omega)
  have h1 := factor_gt h hmf (Nat.minFac_dvd _)
  obtain ⟨k, hk⟩ := Nat.minFac_dvd q
  have hk1 : k ≠ 1 := by
    rintro rfl
    rw [mul_one] at hk
    exact hnp (hk ▸ hmf)
  have hkf := Nat.minFac_prime hk1
  have h2 := factor_gt h hkf ((Nat.minFac_dvd k).trans (Dvd.intro_left _ hk.symm))
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · omega
    · exact h0
  have h3 : k.minFac ≤ k := Nat.minFac_le hk0
  exact ⟨q.minFac, k, h1, by omega, hk⟩

theorem nosq (N s q : ℕ) (h1 : s ^ 2 < N) (h2 : N < (s + 1) ^ 2) : q ^ 2 ≠ N := by
  intro h
  rw [← h] at h1 h2
  have a1 : s < q := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h1
  have a2 : q < s + 1 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h2
  omega

/-- Integer square root certificates: s^2 < 4 p# + 1 < (s+1)^2. -/
theorem cert : ∀ x ∈ ([(13, 346),
    (19, 6228),
    (23, 29872),
    (29, 160868),
    (31, 895679),
    (37, 5448206),
    (41, 34885542),
    (43, 228759798),
    (47, 1568298163),
    (53, 11417382971),
    (59, 87698582660),
    (61, 684947826799),
    (67, 5606539592682),
    (71, 47241542317189),
    (73, 403631914492642),
    (79, 3587558929043910),
    (83, 32684217334320603),
    (89, 308342289648017959),
    (97, 3036819365023555973),
    (101, 30519656902298057184),
    (103, 309740688505241288215),
    (107, 3203982595205535391317),
    (109, 33450560343160467671602),
    (113, 355584333965474962616588),
    (127, 4007231932061350595712661),
    (131, 45864865814809825551328183),
    (137, 536834490807772150863682302),
    (139, 6329185303212156725741540676),
    (149, 77257552405943571156935699844),
    (151, 949356697963059988498757281884),
    (157, 11895405330415184274446690517693),
    (163, 151870368669809340909248231268074),
    (167, 1962597687490723532322948080196383),
    (173, 25813942262841235337824261546145638),
    (179, 345367009298405421792392477933736363),
    (181, 4646437901362956893174361032355909096),
    (191, 64215049386443985152602545664317726561),
    (193, 892103976880926098341719651433083340500),
    (197, 12521275997143921015896863508729026372892),
    (199, 176634334620236974506617982549746444846931),
    (211, 2565761914749854874176770891419448750705289),
    (223, 38314996115220051864085773500249502839157086),
    (227, 577273623595619844209899390035788395118529479),
    (229, 8735735089751793752845243441490645232620196325),
    (233, 133345208916888880296289853798799825382741082934),
    (239, 2061466903231824694455463569085282026386981739561),
    (241, 32002572336329003854678329731768285197910616053651),
    (251, 507016098039928688307376229267654584445710541580703),
    (257, 8128086378946159238999457622948361124854035780131521),
    (263, 131815409919665511247164386089730979433766771946855671),
    (269, 2161933467206117057835020073160702145460820590869190687),
    (271, 35589916574861605373559051312927850618639583086874193240),
    (277, 592334262743726183233986145854892033824036163383150759780),
    (281, 9929331596258792184749537750433614851847970808764823308842),
    (283, 167037211852374614089824194894397561583342494495348438164039),
    (293, 2859216506671122645753771141304343469537964807534125345929176)] : List (ℕ × ℕ)),
    x.2 ^ 2 < 4 * primorial x.1 + 1 ∧ 4 * primorial x.1 + 1 < (x.2 + 1) ^ 2 := by
  decide +kernel

theorem primes_lt_300 : ∀ k : ℕ, k < 300 → k.Prime → k < 13 ∨ k = 17 ∨
    k ∈ ([(13, 346),
    (19, 6228),
    (23, 29872),
    (29, 160868),
    (31, 895679),
    (37, 5448206),
    (41, 34885542),
    (43, 228759798),
    (47, 1568298163),
    (53, 11417382971),
    (59, 87698582660),
    (61, 684947826799),
    (67, 5606539592682),
    (71, 47241542317189),
    (73, 403631914492642),
    (79, 3587558929043910),
    (83, 32684217334320603),
    (89, 308342289648017959),
    (97, 3036819365023555973),
    (101, 30519656902298057184),
    (103, 309740688505241288215),
    (107, 3203982595205535391317),
    (109, 33450560343160467671602),
    (113, 355584333965474962616588),
    (127, 4007231932061350595712661),
    (131, 45864865814809825551328183),
    (137, 536834490807772150863682302),
    (139, 6329185303212156725741540676),
    (149, 77257552405943571156935699844),
    (151, 949356697963059988498757281884),
    (157, 11895405330415184274446690517693),
    (163, 151870368669809340909248231268074),
    (167, 1962597687490723532322948080196383),
    (173, 25813942262841235337824261546145638),
    (179, 345367009298405421792392477933736363),
    (181, 4646437901362956893174361032355909096),
    (191, 64215049386443985152602545664317726561),
    (193, 892103976880926098341719651433083340500),
    (197, 12521275997143921015896863508729026372892),
    (199, 176634334620236974506617982549746444846931),
    (211, 2565761914749854874176770891419448750705289),
    (223, 38314996115220051864085773500249502839157086),
    (227, 577273623595619844209899390035788395118529479),
    (229, 8735735089751793752845243441490645232620196325),
    (233, 133345208916888880296289853798799825382741082934),
    (239, 2061466903231824694455463569085282026386981739561),
    (241, 32002572336329003854678329731768285197910616053651),
    (251, 507016098039928688307376229267654584445710541580703),
    (257, 8128086378946159238999457622948361124854035780131521),
    (263, 131815409919665511247164386089730979433766771946855671),
    (269, 2161933467206117057835020073160702145460820590869190687),
    (271, 35589916574861605373559051312927850618639583086874193240),
    (277, 592334262743726183233986145854892033824036163383150759780),
    (281, 9929331596258792184749537750433614851847970808764823308842),
    (283, 167037211852374614089824194894397561583342494495348438164039),
    (293, 2859216506671122645753771141304343469537964807534125345929176)] : List (ℕ × ℕ)).map Prod.fst := by
  decide +kernel

theorem small_bound : ∀ k : ℕ, k < 13 → 1 ≤ k → 4 * primorial k + 1 < ((k + 1) ^ 2) ^ 2 := by
  decide +kernel

theorem prim_17 : primorial 17 = 510510 := by decide +kernel

/-- The problem for all primes p < 300. -/
theorem lt_300 {q p : ℕ} (hq : 2 ≤ q) (hp : p.Prime) (hlt : p < 300)
    (hsq : q ^ 2 = 4 * primorial p + 1) : q.Prime := by
  rcases primes_lt_300 p hlt hp with h13 | rfl | hmem
  · by_contra hnp
    obtain ⟨r, s, hr, hs, rfl⟩ := composite_split hq hsq hnp
    have hk := small_bound p h13 hp.one_lt.le
    have h1 : (p + 1) * (p + 1) ≤ r * s := Nat.mul_le_mul (by omega) (by omega)
    have h2 := Nat.pow_le_pow_left h1 2
    rw [hsq, ← pow_two] at h2
    omega
  · rw [prim_17] at hsq
    have a1 : q < 1430 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by rw [hsq]; norm_num)
    have a2 : 1428 < q := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by rw [hsq]; norm_num)
    have : q = 1429 := by omega
    rw [this]; norm_num
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hmem
    obtain ⟨c1, c2⟩ := cert x hx
    exact (nosq _ x.2 q c1 c2 hsq).elim

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a024206.main := by
  intro h1 h2 n p hn hp h
  rw [hyp_iff hn] at h
  have hsq := sq_eq hp h
  by_cases h300 : p < 300
  · exact lt_300 (by omega) hp h300 hsq
  by_cases hB : p < 10000
  · exact (h1 p hp (by omega) hB ⟨n + 1, by rw [← hsq]; ring⟩).elim
  by_contra hnp
  obtain ⟨r, s, hr, hs, hrs⟩ := composite_split (by omega) hsq hnp
  exact h2 p r s hp (by omega) hr hs (by rw [← hrs]; exact hsq)

end OMA.R_oeis_a024206_R1
