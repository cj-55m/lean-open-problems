import OMAStatements.S_oeis_a321612
import Mathlib

/-!
# OEIS A321612: the list 2, 4, 6, 7, 9, 13, 16, 21, 31 is complete

Write T_j = j(j+1)/2. The statement says: k is a term iff some triangular t with
k/2 <= t < k exists, and for every such t the difference k - t is triangular.

Proof idea.
* Everything is restated in doubled, division-free form (`inTerms_iff`):
  k is a term iff some j has k <= j(j+1) < 2k, and for every such j there is c
  with c(c+1) + j(j+1) = 2k.
* Large k (k > 1596 = T_56) is never a term (`no_large_index`, `large_case`).
  Let i be largest with T_i < k, so T_i < k <= T_{i+1} and i >= 56, and put s = i/4.
  For each of the s+1 indices j = i-m (0 <= m <= s) we have k <= 2 T_j
  (`range_ineq`), so k - T_{i-m} = T_{d m} for some d m. From
  T_{d(m+1)} - T_{d m} = i-m one gets that d is strictly increasing and that its
  successive differences strictly decrease (`gap_strict`): the differences e, f satisfy
  e(d m + d(m+1) + 1) = 2(i-m) > 2(i-m-1) = f(d(m+1) + d(m+2) + 1).
  So the s differences are distinct positive integers in decreasing order, hence
  the first one is at least s (`gap_sum`) and d 1 >= s+1. But
  T_{d 1} = k - T_{i-1} <= T_{i+1} - T_{i-1} = 2i+1, while T_{s+1} > 2i+1 once
  i >= 56 (`final_ineq`). Contradiction.
* Small k (k <= 1596): a Boolean checker `chk` (j below 57, c below 40) is shown
  equivalent to the index form, and evaluated by the kernel on all k below 1597
  (`chk_table`), which leaves exactly the nine listed values; each of them passes.
-/

namespace OMA.A321612

open OMA.S_oeis_a321612


/-- G1. Division-free form of `tri`. -/
lemma two_tri (i : ℕ) : 2 * tri i = i * (i + 1) := by
  unfold tri
  exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self i)

/-- G1. `triangular` without `Fin` and without division. -/
lemma triangular_iff (v : ℕ) : triangular v ↔ ∃ c : ℕ, c * (c + 1) = 2 * v := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.val, by rw [← two_tri, hi]⟩
  · rintro ⟨c, hc⟩
    have hcv : c ≤ v := by nlinarith
    refine ⟨⟨c, by omega⟩, ?_⟩
    have h2 := two_tri c
    show tri c = v
    linarith

/-- G1. `inTerms` in index form: t = T_j, k - t = T_c. -/
lemma inTerms_iff (k : ℕ) :
    inTerms k ↔ (∃ j : ℕ, k ≤ j * (j + 1) ∧ j * (j + 1) < 2 * k) ∧
      ∀ j : ℕ, k ≤ j * (j + 1) → j * (j + 1) < 2 * k →
        ∃ c : ℕ, c * (c + 1) + j * (j + 1) = 2 * k := by
  unfold inTerms
  constructor
  · rintro ⟨⟨t, ht, htri⟩, hall⟩
    constructor
    · obtain ⟨j, hj⟩ := (triangular_iff _).1 htri
      have := t.isLt
      exact ⟨j, by omega, by omega⟩
    · intro j hj1 hj2
      have h2 := two_tri j
      have hlt : tri j < k := by omega
      have htr : triangular (tri j) := (triangular_iff _).2 ⟨j, h2.symm⟩
      obtain ⟨c, hc⟩ := (triangular_iff _).1 (hall ⟨tri j, hlt⟩ (by show k ≤ 2 * tri j; omega) htr)
      refine ⟨c, ?_⟩
      have hc' : c * (c + 1) = 2 * (k - tri j) := hc
      omega
  · rintro ⟨⟨j, hj1, hj2⟩, hall⟩
    constructor
    · have h2 := two_tri j
      have hlt : tri j < k := by omega
      refine ⟨⟨tri j, hlt⟩, ?_, ?_⟩
      · show k ≤ 2 * tri j
        omega
      · exact (triangular_iff _).2 ⟨j, h2.symm⟩
    · intro t ht htri
      obtain ⟨j, hj⟩ := (triangular_iff _).1 htri
      have := t.isLt
      obtain ⟨c, hc⟩ := hall j (by omega) (by omega)
      exact (triangular_iff _).2 ⟨c, by omega⟩

/-- G1. Index of the largest triangular number below k. -/
lemma exists_index (k : ℕ) (hk : 1 ≤ k) :
    ∃ i : ℕ, i * (i + 1) < 2 * k ∧ 2 * k ≤ (i + 1) * (i + 2) := by
  have hex : ∃ i : ℕ, 2 * k ≤ (i + 1) * (i + 2) := ⟨k, by nlinarith⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; omega
  · obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin := Nat.find_min hex (m := m) (by omega)
    rw [hm]
    have hmin' : (m + 1) * (m + 2) < 2 * k := by omega
    exact hmin'

/-- G3. (A1) Range inequality: T_{i+1} ≤ 2 T_j for i - i/4 ≤ j. -/
lemma range_ineq (i j : ℕ) (hi : 16 ≤ i) (hj : i ≤ j + i / 4) :
    (i + 1) * (i + 2) ≤ 2 * (j * (j + 1)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = i / 4 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = i % 4 := ⟨_, rfl⟩
  have hi4 : i = 4 * q + r := by omega
  have hr4 : r < 4 := by omega
  have hq4 : 4 ≤ q := by omega
  have hj' : 3 * q + r ≤ j := by omega
  have hmul : (3 * q + r) * (3 * q + r + 1) ≤ j * (j + 1) :=
    Nat.mul_le_mul hj' (by omega)
  subst hi4
  have h2 : (4 * q + r + 1) * (4 * q + r + 2) ≤ 2 * ((3 * q + r) * (3 * q + r + 1)) := by
    nlinarith [Nat.mul_le_mul hq4 hq4, Nat.zero_le (q * r), Nat.zero_le (r * r),
      Nat.mul_le_mul_left q hq4]
  omega

/-- G3. (A6) numeric contradiction. -/
lemma final_ineq (i : ℕ) (hi : 56 ≤ i) : 4 * i + 2 < (i / 4 + 1) * (i / 4 + 2) := by
  obtain ⟨q, hq⟩ : ∃ q, q = i / 4 := ⟨_, rfl⟩
  rw [← hq]
  have hq14 : 14 ≤ q := by omega
  have hiq : i ≤ 4 * q + 3 := by omega
  nlinarith [Nat.mul_le_mul_left q hq14]

/-- helper: x(x+1) < y(y+1) implies x < y. -/
lemma lt_of_pronic_lt (x y : ℕ) (h : x * (x + 1) < y * (y + 1)) : x < y := by
  by_contra hc
  have hyx : y ≤ x := by omega
  have : y * (y + 1) ≤ x * (x + 1) := Nat.mul_le_mul hyx (Nat.succ_le_succ hyx)
  omega

/-- G3. (A2-A4) d m = c_{i-m}: strictly increasing with strictly decreasing gaps. -/
lemma gap_strict (d : ℕ → ℕ) (i K s : ℕ) (hs : s ≤ i)
    (h : ∀ m, m ≤ s → d m * (d m + 1) + (i - m) * (i - m + 1) = K) :
    (∀ m, m + 1 ≤ s → d m < d (m + 1)) ∧
    (∀ m, m + 2 ≤ s → d (m + 2) + d m < 2 * d (m + 1)) := by
  have mono : ∀ m, m + 1 ≤ s → d m < d (m + 1) := by
    intro m hm
    obtain ⟨a, ha⟩ : ∃ a, i = m + 1 + a := Nat.exists_eq_add_of_le (by omega)
    have e0 := h m (by omega)
    have e1 := h (m + 1) hm
    have s0 : i - m = a + 1 := by omega
    have s1 : i - (m + 1) = a := by omega
    rw [s0] at e0
    rw [s1] at e1
    apply lt_of_pronic_lt
    nlinarith
  refine ⟨mono, ?_⟩
  intro m hm
  obtain ⟨a, ha⟩ : ∃ a, i = m + 2 + a := Nat.exists_eq_add_of_le (by omega)
  have e0 := h m (by omega)
  have e1 := h (m + 1) (by omega)
  have e2 := h (m + 2) hm
  have s0 : i - m = a + 2 := by omega
  have s1 : i - (m + 1) = a + 1 := by omega
  have s2 : i - (m + 2) = a := by omega
  rw [s0] at e0
  rw [s1] at e1
  rw [s2] at e2
  have hxy := mono m (by omega)
  have hyz := mono (m + 1) (by omega)
  have eq2 : m + 1 + 1 = m + 2 := rfl
  rw [eq2] at hyz
  by_contra hc
  obtain ⟨e, he⟩ : ∃ e, d (m + 1) = d m + e := Nat.exists_eq_add_of_le (by omega)
  obtain ⟨f, hf⟩ : ∃ f, d (m + 2) = d (m + 1) + f := Nat.exists_eq_add_of_le (by omega)
  have hef : e ≤ f := by omega
  have he1 : 1 ≤ e := by omega
  generalize d m = x at *
  generalize d (m + 1) = y at *
  generalize d (m + 2) = z at *
  subst he
  subst hf
  -- e*(2x+e+1) = 2a+4 ; f*(2(x+e)+f+1) = 2a+2
  have k1 : e * (2 * x + e + 1) = 2 * a + 4 := by nlinarith
  have k2 : f * (2 * (x + e) + f + 1) = 2 * a + 2 := by nlinarith
  have k3 : e * (2 * (x + e) + e + 1) ≤ f * (2 * (x + e) + f + 1) :=
    Nat.mul_le_mul hef (by omega)
  have k4 : e * (2 * (x + e) + e + 1) = e * (2 * x + e + 1) + 2 * (e * e) := by ring
  have k5 : 1 ≤ e * e := Nat.mul_le_mul he1 he1
  omega

/-- helper for gap_sum. -/
lemma gap_sum_aux (d : ℕ → ℕ) (s : ℕ)
    (h1 : ∀ m, m + 1 ≤ s → d m < d (m + 1))
    (h2 : ∀ m, m + 2 ≤ s → d (m + 2) + d m < 2 * d (m + 1)) :
    ∀ n m, m + n + 1 ≤ s → d m + (n + 1) ≤ d (m + 1) := by
  intro n
  induction n with
  | zero =>
    intro m hm
    have := h1 m (by omega)
    omega
  | succ n ih =>
    intro m hm
    have a1 := ih (m + 1) (by omega)
    have a2 := h2 m (by omega)
    have eq2 : m + 1 + 1 = m + 2 := rfl
    rw [eq2] at a1
    omega

/-- G3. (A5) s strictly decreasing positive gaps: the first is at least s. -/
lemma gap_sum (d : ℕ → ℕ) (s : ℕ) (hs : 1 ≤ s)
    (h1 : ∀ m, m + 1 ≤ s → d m < d (m + 1))
    (h2 : ∀ m, m + 2 ≤ s → d (m + 2) + d m < 2 * d (m + 1)) :
    d 0 + s ≤ d 1 := by
  have := gap_sum_aux d s h1 h2 (s - 1) 0 (by omega)
  have e : s - 1 + 1 = s := by omega
  rw [e] at this
  exact this

/-- G3. Part A in index form. -/
lemma no_large_index (k i : ℕ) (hi : 56 ≤ i) (h1 : i * (i + 1) < 2 * k)
    (h2 : 2 * k ≤ (i + 1) * (i + 2))
    (hall : ∀ j : ℕ, k ≤ j * (j + 1) → j * (j + 1) < 2 * k →
        ∃ c : ℕ, c * (c + 1) + j * (j + 1) = 2 * k) : False := by
  obtain ⟨s, hsdef⟩ : ∃ s, s = i / 4 := ⟨_, rfl⟩
  have hs14 : 14 ≤ s := by omega
  have hsi : s ≤ i := by omega
  have hex : ∀ m, m ≤ s → ∃ c : ℕ, c * (c + 1) + (i - m) * (i - m + 1) = 2 * k := by
    intro m hm
    have r := range_ineq i (i - m) (by omega) (by omega)
    have le : (i - m) * (i - m + 1) ≤ i * (i + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact hall (i - m) (by omega) (by omega)
  choose! d hd using hex
  obtain ⟨g1, g2⟩ := gap_strict d i (2 * k) s hsi hd
  have gs := gap_sum d s (by omega) g1 g2
  have e0 := hd 0 (by omega)
  have e1 := hd 1 (by omega)
  have s0 : i - 0 = i := by omega
  rw [s0] at e0
  obtain ⟨a, ha⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  have s1 : i - 1 = a := by omega
  rw [s1] at e1
  have hd0 : 1 ≤ d 0 := by
    by_contra hc
    have z : d 0 = 0 := by omega
    rw [z] at e0
    omega
  have hd1 : s + 1 ≤ d 1 := by omega
  have p := Nat.mul_le_mul hd1 (Nat.succ_le_succ hd1)
  have fin := final_ineq i hi
  rw [← hsdef] at fin
  have q : d 1 * (d 1 + 1) ≤ 4 * i + 2 := by
    subst ha
    nlinarith
  have p' : (s + 1) * (s + 2) ≤ d 1 * (d 1 + 1) := p
  omega

/-- G1. Part A. -/
lemma large_case (k : ℕ) (hk : 1596 < k) : ¬ inTerms k := by
  intro h
  rw [inTerms_iff] at h
  obtain ⟨i, h1, h2⟩ := exists_index k (by omega)
  have hi : 56 ≤ i := by
    by_contra hlt
    have hb : (i + 1) * (i + 2) ≤ 56 * 57 := Nat.mul_le_mul (by omega) (by omega)
    omega
  exact no_large_index k i hi h1 h2 h.2

/-- Bool checker, valid for k ≤ 1596 (then j ≤ 56 and c ≤ 39). -/
def chk (k : ℕ) : Bool :=
  ((List.range 57).any fun j => decide (k ≤ j * (j + 1)) && decide (j * (j + 1) < 2 * k)) &&
  ((List.range 57).all fun j =>
    !(decide (k ≤ j * (j + 1)) && decide (j * (j + 1) < 2 * k)) ||
      (List.range 40).any fun c => c * (c + 1) + j * (j + 1) == 2 * k)

/-- Helper: Prop form of the checker. -/
lemma chk_iff (k : ℕ) : chk k = true ↔
    (∃ j : ℕ, j < 57 ∧ k ≤ j * (j + 1) ∧ j * (j + 1) < 2 * k) ∧
      ∀ j : ℕ, j < 57 → k ≤ j * (j + 1) → j * (j + 1) < 2 * k →
        ∃ c : ℕ, c < 40 ∧ c * (c + 1) + j * (j + 1) = 2 * k := by
  simp only [chk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    List.any_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    decide_eq_false_iff_not, beq_iff_eq]
  refine and_congr Iff.rfl (forall_congr' fun j => imp_congr Iff.rfl ?_)
  tauto

/-- Helper: j(j+1) < 3193 forces j < 57. -/
lemma lt_57 (j : ℕ) (h : j * (j + 1) < 3193) : j < 57 := by
  by_contra hc
  have h1 : 57 ≤ j := by omega
  have := Nat.mul_le_mul h1 (Nat.add_le_add_right h1 1)
  omega

/-- Helper: c(c+1) < 1640 forces c < 40. -/
lemma lt_40 (c : ℕ) (h : c * (c + 1) < 1640) : c < 40 := by
  by_contra hc
  have h1 : 40 ≤ c := by omega
  have := Nat.mul_le_mul h1 (Nat.add_le_add_right h1 1)
  omega

/-- G2. Soundness of the checker (only this direction is needed). -/
lemma chk_of_inTerms (k : ℕ) (hk : k ≤ 1596) (h : inTerms k) : chk k = true := by
  rw [inTerms_iff] at h
  rw [chk_iff]
  obtain ⟨⟨j, hj1, hj2⟩, hall⟩ := h
  refine ⟨⟨j, lt_57 j (by omega), hj1, hj2⟩, ?_⟩
  intro j _ h1 h2
  obtain ⟨c, hc⟩ := hall j h1 h2
  exact ⟨c, lt_40 c (by omega), hc⟩

/-- G2. Completeness of the checker, with the bound k ≤ 1596. -/
lemma inTerms_of_chk_le (k : ℕ) (hk : k ≤ 1596) (h : chk k = true) : inTerms k := by
  rw [chk_iff] at h
  rw [inTerms_iff]
  obtain ⟨⟨j, _, hj1, hj2⟩, hall⟩ := h
  refine ⟨⟨j, hj1, hj2⟩, ?_⟩
  intro j h1 h2
  obtain ⟨c, _, hc⟩ := hall j (lt_57 j (by omega)) h1 h2
  exact ⟨c, hc⟩

/-- The kernel computation for Part B: all k below 1597. -/
lemma chk_table :
    (List.range 1597).all (fun k => !chk k || decide (k ∈ [2, 4, 6, 7, 9, 13, 16, 21, 31])) = true := by
  decide +kernel

/-- G2. Part B. -/
lemma small_case (k : ℕ) (hk : k ≤ 1596) (h : inTerms k) :
    k ∈ ({2, 4, 6, 7, 9, 13, 16, 21, 31} : Set ℕ) := by
  have := chk_table
  rw [List.all_eq_true] at this
  have := this k (List.mem_range.2 (by omega))
  simpa [chk_of_inTerms k hk h] using this

/-- G2. Part C. -/
lemma listed_inTerms (k : ℕ) (hk : k ∈ ({2, 4, 6, 7, 9, 13, 16, 21, 31} : Set ℕ)) :
    inTerms k := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact inTerms_of_chk_le _ (by norm_num) (by decide +kernel)

end OMA.A321612

theorem OMA.solution : type_of% @OMA.S_oeis_a321612.main := by
  ext k
  simp only [Set.mem_setOf_eq]
  constructor
  · intro h
    by_cases hk : k ≤ 1596
    · exact OMA.A321612.small_case k hk h
    · exact absurd h (OMA.A321612.large_case k (by omega))
  · intro h
    exact OMA.A321612.listed_inTerms k h
