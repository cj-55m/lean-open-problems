import OMAStatements.S_oeis_a050189
import Mathlib

namespace OMA.A050189Proof

open Finset

/-- Binary words of length `n` with exactly `k` letters `true`. -/
def W : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | n + 1, 0 => (W n 0).image (List.cons false)
  | n + 1, k + 1 => (W n k).image (List.cons true) ∪ (W n (k + 1)).image (List.cons false)

theorem mem_W : ∀ (n k : ℕ) (w : List Bool), w ∈ W n k ↔ w.length = n ∧ w.count true = k
  | 0, 0, w => by
    simp only [W, mem_singleton]
    constructor
    · rintro rfl
      simp
    · rintro ⟨h, _⟩
      exact List.length_eq_zero_iff.mp h
  | 0, k + 1, w => by
    simp only [W, notMem_empty, false_iff]
    rintro ⟨h, h2⟩
    have := List.length_eq_zero_iff.mp h
    subst this
    simp at h2
  | n + 1, 0, w => by
    simp only [W, mem_image, mem_W n 0]
    constructor
    · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
      simp [h1, h2]
    · rintro ⟨h1, h2⟩
      rcases w with _ | ⟨b, t⟩
      · simp at h1
      · rcases b with _ | _
        · refine ⟨t, ⟨by simpa using h1, by simpa using h2⟩, rfl⟩
        · simp at h2
  | n + 1, k + 1, w => by
    simp only [W, mem_union, mem_image, mem_W n k, mem_W n (k + 1)]
    constructor
    · rintro (⟨v, ⟨h1, h2⟩, rfl⟩ | ⟨v, ⟨h1, h2⟩, rfl⟩)
      · simp [h1, h2]
      · simp [h1, h2]
    · rintro ⟨h1, h2⟩
      rcases w with _ | ⟨b, t⟩
      · simp at h1
      · rcases b with _ | _
        · right
          refine ⟨t, ⟨by simpa using h1, by simpa using h2⟩, rfl⟩
        · left
          refine ⟨t, ⟨by simpa using h1, by simpa using h2⟩, rfl⟩

theorem card_W : ∀ (n k : ℕ), (W n k).card = n.choose k
  | 0, 0 => by simp [W]
  | 0, k + 1 => by simp [W]
  | n + 1, 0 => by
    simp only [W]
    rw [Finset.card_image_of_injective _ (List.cons_injective), card_W n 0]
    simp
  | n + 1, k + 1 => by
    simp only [W]
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (List.cons_injective),
      Finset.card_image_of_injective _ (List.cons_injective), card_W n k, card_W n (k + 1),
      Nat.choose_succ_succ']
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [mem_image] at h1 h2
    obtain ⟨v, _, rfl⟩ := h1
    obtain ⟨v', _, h⟩ := h2
    simp at h

theorem flat_count (u : List Bool) (d : ℕ) :
    ((List.replicate d u).flatten).count true = d * u.count true := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.count_append, ih]
    ring

theorem power_iff (w : List Bool) (h4 : w.count true = 4) :
    OMA.S_oeis_a050189.IsJuxtaposition w ↔ ∃ v : List Bool, w = v ++ v := by
  constructor
  · rintro ⟨u, d, hd, rfl⟩
    rw [flat_count] at h4
    have hd4 : d ≤ 4 := Nat.le_of_dvd (by norm_num) ⟨_, h4.symm⟩
    interval_cases d
    · exact ⟨u, by simp [List.replicate]⟩
    · omega
    · exact ⟨u ++ u, by simp [List.replicate]⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v, 2, le_refl 2, by simp [List.replicate]⟩

/-- The squares `v ++ v` among the words of length `n` with four letters `true`. -/
def Sq (n : ℕ) : Finset (List Bool) :=
  if n % 2 = 0 then (W (n / 2) 2).image (fun v => v ++ v) else ∅

theorem mem_Sq (n : ℕ) (w : List Bool) :
    w ∈ Sq n ↔ w.length = n ∧ w.count true = 4 ∧ ∃ v : List Bool, w = v ++ v := by
  unfold Sq
  split_ifs with hn
  · simp only [mem_image, mem_W]
    constructor
    · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
      refine ⟨?_, ?_, v, rfl⟩
      · rw [List.length_append]
        omega
      · rw [List.count_append]
        omega
    · rintro ⟨h1, h2, v, rfl⟩
      rw [List.length_append] at h1
      rw [List.count_append] at h2
      exact ⟨v, ⟨by omega, by omega⟩, rfl⟩
  · simp only [notMem_empty, false_iff]
    rintro ⟨h1, _, v, rfl⟩
    rw [List.length_append] at h1
    omega

theorem card_Sq (n : ℕ) : (Sq n).card = if n % 2 = 0 then (n / 2).choose 2 else 0 := by
  unfold Sq
  split_ifs with hn
  · rw [Finset.card_image_of_injective, card_W]
    intro v v' h
    have hl := congrArg List.length h
    simp only [List.length_append] at hl
    exact List.append_inj_left h (by omega)
  · simp

theorem a_eq (n : ℕ) : OMA.S_oeis_a050189.a n + (Sq n).card = n.choose 4 := by
  have hs : {w : List Bool | w.length = n ∧ w.count true = 4 ∧
      ¬ OMA.S_oeis_a050189.IsJuxtaposition w} = ↑(W n 4 \ Sq n) := by
    ext w
    simp only [Set.mem_ofPred_eq, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, mem_W, mem_Sq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, fun h => h3 ((power_iff w h2).mpr h.2.2)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, fun h => h3 ⟨h1, h2, (power_iff w h2).mp h⟩⟩
  have hsub : Sq n ⊆ W n 4 := by
    intro w hw
    rw [mem_Sq] at hw
    rw [mem_W]
    exact ⟨hw.1, hw.2.1⟩
  unfold OMA.S_oeis_a050189.a
  rw [hs, Set.ncard_coe_finset, ← card_W n 4]
  exact Finset.card_sdiff_add_card_eq_card hsub

theorem ch (n : ℕ) : ((n.choose 2 : ℕ) : ℤ) * 2 = n * (n - 1) ∧
    ((n.choose 3 : ℕ) : ℤ) * 6 = n * (n - 1) * (n - 2) ∧
    ((n.choose 4 : ℕ) : ℤ) * 24 = n * (n - 1) * (n - 2) * (n - 3) := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨h2, h3, h4⟩ := ih
    have e2 : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ' k 1
    have e3 : (k + 1).choose 3 = k.choose 2 + k.choose 3 := Nat.choose_succ_succ' k 2
    have e4 : (k + 1).choose 4 = k.choose 3 + k.choose 4 := Nat.choose_succ_succ' k 3
    rw [e2, e3, e4, Nat.choose_one_right]
    push_cast
    refine ⟨by linarith, by linarith, by linarith⟩

/-- Closed form at even arguments. -/
theorem ce (n j : ℕ) (h : n = 2 * j) : (OMA.S_oeis_a050189.a n : ℤ) * 24 =
    2 * j * (2 * j - 1) * (2 * j - 2) * (2 * j - 3) - 12 * (j * (j - 1)) := by
  subst h
  have h1 := a_eq (2 * j)
  rw [card_Sq, if_pos (by omega), show 2 * j / 2 = j by omega] at h1
  have h2 := (ch j).1
  have h4 := (ch (2 * j)).2.2
  have hz := congrArg (Nat.cast : ℕ → ℤ) h1
  push_cast at hz h4
  linarith

/-- Closed form at odd arguments. -/
theorem co (n j : ℕ) (h : n = 2 * j + 1) : (OMA.S_oeis_a050189.a n : ℤ) * 24 =
    (2 * j + 1) * (2 * j) * (2 * j - 1) * (2 * j - 2) := by
  subst h
  have h1 := a_eq (2 * j + 1)
  rw [card_Sq, if_neg (by omega)] at h1
  have h4 := (ch (2 * j + 1)).2.2
  have hz := congrArg (Nat.cast : ℕ → ℤ) h1
  push_cast at hz h4
  linarith

theorem recur (m : ℕ) :
    (OMA.S_oeis_a050189.a (m + 8) : ℤ) = 2 * OMA.S_oeis_a050189.a (m + 7) +
      2 * OMA.S_oeis_a050189.a (m + 6) - 6 * OMA.S_oeis_a050189.a (m + 5) +
      6 * OMA.S_oeis_a050189.a (m + 3) - 2 * OMA.S_oeis_a050189.a (m + 2) -
      2 * OMA.S_oeis_a050189.a (m + 1) + OMA.S_oeis_a050189.a m := by
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · have f8 := ce (2 * j + 8) (j + 4) (by ring)
    have f7 := co (2 * j + 7) (j + 3) (by ring)
    have f6 := ce (2 * j + 6) (j + 3) (by ring)
    have f5 := co (2 * j + 5) (j + 2) (by ring)
    have f3 := co (2 * j + 3) (j + 1) (by ring)
    have f2 := ce (2 * j + 2) (j + 1) (by ring)
    have f1 := co (2 * j + 1) j (by ring)
    have f0 := ce (2 * j) j (by ring)
    push_cast at f8 f7 f6 f5 f3 f2 f1 f0
    linarith
  · have f8 := co (2 * j + 1 + 8) (j + 4) (by ring)
    have f7 := ce (2 * j + 1 + 7) (j + 4) (by ring)
    have f6 := co (2 * j + 1 + 6) (j + 3) (by ring)
    have f5 := ce (2 * j + 1 + 5) (j + 3) (by ring)
    have f3 := ce (2 * j + 1 + 3) (j + 2) (by ring)
    have f2 := co (2 * j + 1 + 2) (j + 1) (by ring)
    have f1 := ce (2 * j + 1 + 1) (j + 1) (by ring)
    have f0 := co (2 * j + 1) j (by ring)
    push_cast at f8 f7 f6 f5 f3 f2 f1 f0
    linarith

theorem small (n : ℕ) (h : n < 8) :
    (OMA.S_oeis_a050189.a n : ℤ) =
      if n = 5 then 5 else if n = 6 then 12 else if n = 7 then 35 else 0 := by
  interval_cases n
  · have := ce 0 0 (by norm_num); simp at this ⊢; omega
  · have := co 1 0 (by norm_num); simp at this ⊢; omega
  · have := ce 2 1 (by norm_num); simp at this ⊢; omega
  · have := co 3 1 (by norm_num); simp at this ⊢; omega
  · have := ce 4 2 (by norm_num); norm_num at this ⊢; omega
  · have := co 5 2 (by norm_num); norm_num at this ⊢; omega
  · have := ce 6 3 (by norm_num); norm_num at this ⊢; omega
  · have := co 7 3 (by norm_num); norm_num at this ⊢; omega

end OMA.A050189Proof

open OMA.A050189Proof PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a050189.main := by
  have hrec : ∀ n : ℕ, 7 < n →
      (OMA.S_oeis_a050189.a n : ℤ) = 2 * OMA.S_oeis_a050189.a (n - 1) +
        2 * OMA.S_oeis_a050189.a (n - 2) - 6 * OMA.S_oeis_a050189.a (n - 3) +
        6 * OMA.S_oeis_a050189.a (n - 5) - 2 * OMA.S_oeis_a050189.a (n - 6) -
        2 * OMA.S_oeis_a050189.a (n - 7) + OMA.S_oeis_a050189.a (n - 8) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    exact recur m
  refine ⟨?_, fun n hn => hrec n (by omega)⟩
  have hD : ((1 - X) ^ 5 * (1 + X) ^ 3 : PowerSeries ℤ) =
      1 - C 2 * X ^ 1 - C 2 * X ^ 2 + C 6 * X ^ 3 - C 6 * X ^ 5 + C 2 * X ^ 6 + C 2 * X ^ 7
        - X ^ 8 := by
    simp only [map_ofNat]
    ring
  have hN : ((X : PowerSeries ℤ) ^ 5 * (5 + 2 * X + X ^ 2)) =
      C 5 * X ^ 5 + C 2 * X ^ 6 + X ^ 7 := by
    simp only [map_ofNat]
    ring
  rw [hD, hN]
  ext n
  have hl : ∀ (c : ℤ) (k : ℕ), coeff n (mk (fun n => (OMA.S_oeis_a050189.a n : ℤ)) *
      (C c * X ^ k)) = if k ≤ n then c * OMA.S_oeis_a050189.a (n - k) else 0 := by
    intro c k
    rw [mul_comm, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_mk]
    split_ifs <;> simp
  have hl1 : ∀ k : ℕ, coeff n (mk (fun n => (OMA.S_oeis_a050189.a n : ℤ)) * X ^ k) =
      if k ≤ n then (OMA.S_oeis_a050189.a (n - k) : ℤ) else 0 := by
    intro k
    rw [coeff_mul_X_pow', coeff_mk]
  have hr : ∀ (c : ℤ) (k : ℕ), coeff n (C c * (X : PowerSeries ℤ) ^ k) =
      if n = k then c else 0 := by
    intro c k
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs <;> simp
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, hl, hl1, hr, coeff_mk, coeff_X_pow]
  by_cases hn : n < 8
  · have s0 := small n hn
    have s1 := small (n - 1) (by omega)
    have s2 := small (n - 2) (by omega)
    have s3 := small (n - 3) (by omega)
    have s5 := small (n - 5) (by omega)
    have s6 := small (n - 6) (by omega)
    have s7 := small (n - 7) (by omega)
    interval_cases n <;> simp_all
  · rw [not_lt] at hn
    have := hrec n (by omega)
    have h1 : n ≠ 5 := by omega
    have h2 : n ≠ 6 := by omega
    have h3 : n ≠ 7 := by omega
    simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show 5 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega, show 8 ≤ n by omega,
      h1, h2, h3, if_true, if_false]
    linarith
