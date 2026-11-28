import OMAStatements.S_oeis_a026927
import Mathlib

namespace OMA.A026927P

open PowerSeries OMA.S_oeis_a026927

/-- Explicit count: `c + 1` is the number of threes, the summand counts the admissible numbers of
twos. -/
def F (n : ℕ) : ℕ := ∑ c ∈ Finset.range (n / 3), ((n - 3 * (c + 1)) / 2 + 2 - n % 2) / 2

/-- Index set: `⟨c, b⟩` stands for the partition with `c + 1` threes and `b` twos. -/
def T (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range (n / 3)).sigma fun c =>
    (Finset.range ((n - 3 * (c + 1)) / 2 + 1)).filter fun b => b % 2 = n % 2

theorem cnt (k p : ℕ) (hp : p < 2) :
    ((Finset.range k).filter fun b => b % 2 = p).card = (k + 1 - p) / 2 := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]; omega
    · rw [ih]; omega

theorem card_T (n : ℕ) : (T n).card = F n := by
  unfold T F
  rw [Finset.card_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [cnt _ _ (Nat.mod_lt _ (by norm_num))]

theorem key (s : Multiset ℕ) (h : ∀ i ∈ s, 0 < i ∧ i ≤ 3) :
    s.sum = s.count 1 + 2 * s.count 2 + 3 * s.count 3 ∧
      s.card = s.count 1 + s.count 2 + s.count 3 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := h x (Multiset.mem_cons_self x s)
    obtain ⟨h1, h2⟩ := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
    have hx' : x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases hx' with rfl | rfl | rfl <;> simp [h1, h2] <;> omega

theorem a_eq_card (n : ℕ) : a n = (T n).card := by
  unfold a
  refine Finset.card_bij (fun p _ => ⟨p.parts.count 3 - 1, p.parts.count 2⟩) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨-, hev, h3, hle⟩ := hp
    obtain ⟨k1, k2⟩ := key p.parts (fun i hi => ⟨p.parts_pos hi, hle i hi⟩)
    have hs := p.parts_sum
    have hc : 1 ≤ p.parts.count 3 := Multiset.one_le_count_iff_mem.mpr h3
    obtain ⟨k, hk⟩ := hev
    unfold T
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
    dsimp only
    refine ⟨by omega, by omega, by omega⟩
  · intro p hp q hq hpq
    rw [Finset.mem_filter] at hp hq
    obtain ⟨-, -, hp3, hple⟩ := hp
    obtain ⟨-, -, hq3, hqle⟩ := hq
    obtain ⟨kp, -⟩ := key p.parts (fun i hi => ⟨p.parts_pos hi, hple i hi⟩)
    obtain ⟨kq, -⟩ := key q.parts (fun i hi => ⟨q.parts_pos hi, hqle i hi⟩)
    have hsp := p.parts_sum
    have hsq := q.parts_sum
    have hcp : 1 ≤ p.parts.count 3 := Multiset.one_le_count_iff_mem.mpr hp3
    have hcq : 1 ≤ q.parts.count 3 := Multiset.one_le_count_iff_mem.mpr hq3
    simp only [Sigma.mk.injEq, heq_eq_eq] at hpq
    obtain ⟨e3, e2⟩ := hpq
    apply Nat.Partition.ext
    ext i
    by_cases hi : i = 1 ∨ i = 2 ∨ i = 3
    · rcases hi with rfl | rfl | rfl <;> omega
    · rw [Multiset.count_eq_zero_of_notMem, Multiset.count_eq_zero_of_notMem]
      · intro hm
        have := q.parts_pos hm
        have := hqle i hm
        omega
      · intro hm
        have := p.parts_pos hm
        have := hple i hm
        omega
  · rintro ⟨c, b⟩ hcb
    unfold T at hcb
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hcb
    obtain ⟨hc, hb, hpar⟩ := hcb
    simp only at hc hb hpar
    refine ⟨⟨Multiset.replicate (n - 2 * b - 3 * (c + 1)) 1 + Multiset.replicate b 2
      + Multiset.replicate (c + 1) 3, ?_, ?_⟩, ?_, ?_⟩
    · intro i hi
      simp only [Multiset.mem_add, Multiset.mem_replicate] at hi
      omega
    · simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      omega
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · simp only [Multiset.card_add, Multiset.card_replicate]
        rw [Nat.even_iff]
        omega
      · simp [Multiset.mem_add, Multiset.mem_replicate]
      · intro i hi
        simp only [Multiset.mem_add, Multiset.mem_replicate] at hi
        omega
    · simp [Multiset.count_add, Multiset.count_replicate]

theorem a_eq (n : ℕ) : a n = F n := by rw [a_eq_card, card_T]

theorem F_step (n : ℕ) :
    F (n + 6) = F n + ((n + 3) / 2 + 2 - n % 2) / 2 + (n / 2 + 2 - n % 2) / 2 := by
  unfold F
  have h : (n + 6) / 3 = n / 3 + 1 + 1 := by omega
  rw [h, Finset.sum_range_succ', Finset.sum_range_succ']
  have e : ∀ c ∈ Finset.range (n / 3),
      ((n + 6 - 3 * (c + 1 + 1 + 1)) / 2 + 2 - (n + 6) % 2) / 2 =
        ((n - 3 * (c + 1)) / 2 + 2 - n % 2) / 2 := by
    intro c _
    have h1 : n + 6 - 3 * (c + 1 + 1 + 1) = n - 3 * (c + 1) := by omega
    have h2 : (n + 6) % 2 = n % 2 := by omega
    rw [h1, h2]
  rw [Finset.sum_congr rfl e]
  have h3 : (n + 6 - 3 * (0 + 1 + 1)) = n := by omega
  have h4 : (n + 6 - 3 * (0 + 1)) = n + 3 := by omega
  have h5 : (n + 6) % 2 = n % 2 := by omega
  rw [h3, h4, h5]
  omega

theorem F_rec (m : ℕ) :
    (F (m + 12) : ℤ) = F (m + 11) + F (m + 8) - F (m + 7) + F (m + 6) - F (m + 5) - F (m + 2)
      + F (m + 1) := by
  have h6 := F_step (m + 6)
  have h5 := F_step (m + 5)
  have h2 := F_step (m + 2)
  have h1 := F_step (m + 1)
  have e6 : m + 6 + 6 = m + 12 := by ring
  have e5 : m + 5 + 6 = m + 11 := by ring
  have e2 : m + 2 + 6 = m + 8 := by ring
  have e1 : m + 1 + 6 = m + 7 := by ring
  rw [e6] at h6
  rw [e5] at h5
  rw [e2] at h2
  rw [e1] at h1
  omega

theorem a_rec (n : ℕ) (hn : 11 < n) :
    (a n : ℤ) = a (n - 1) + a (n - 4) - a (n - 5) + a (n - 6) - a (n - 7) - a (n - 10)
      + a (n - 11) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
  simp only [a_eq]
  have := F_rec m
  have e1 : m + 12 - 1 = m + 11 := by omega
  have e4 : m + 12 - 4 = m + 8 := by omega
  have e5 : m + 12 - 5 = m + 7 := by omega
  have e6 : m + 12 - 6 = m + 6 := by omega
  have e7 : m + 12 - 7 = m + 5 := by omega
  have e10 : m + 12 - 10 = m + 2 := by omega
  have e11 : m + 12 - 11 = m + 1 := by omega
  rw [e1, e4, e5, e6, e7, e10, e11]
  exact this

theorem F0 : F 0 = 0 := by decide
theorem F1 : F 1 = 0 := by decide
theorem F2 : F 2 = 0 := by decide
theorem F3 : F 3 = 0 := by decide
theorem F4 : F 4 = 1 := by decide
theorem F5 : F 5 = 1 := by decide
theorem F6 : F 6 = 2 := by decide
theorem F7 : F 7 = 1 := by decide
theorem F8 : F 8 = 3 := by decide
theorem F9 : F 9 = 3 := by decide
theorem F10 : F 10 = 5 := by decide
theorem F11 : F 11 = 4 := by decide

theorem den_eq : ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2) * (1 + X ^ 2) * (1 + X + X ^ 2) :
    ℤ⟦X⟧) = 1 - X ^ 1 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 + X ^ 10 - X ^ 11 := by
  ring

theorem num_eq : (X ^ 4 * (1 + X ^ 2 - X ^ 3 + X ^ 4) : ℤ⟦X⟧) = X ^ 4 + X ^ 6 - X ^ 7 + X ^ 8 := by
  ring

theorem gf :
    PowerSeries.mk (fun n => (a n : ℤ)) *
        ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2) * (1 + X ^ 2) * (1 + X + X ^ 2)) =
      X ^ 4 * (1 + X ^ 2 - X ^ 3 + X ^ 4) := by
  rw [den_eq, num_eq]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  by_cases hn : 11 < n
  · have := a_rec n hn
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
      if_pos (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    linarith
  · have hn' : n < 12 := by omega
    interval_cases n <;> simp only [a_eq] <;> decide

end OMA.A026927P

theorem OMA.solution : type_of% @OMA.S_oeis_a026927.main :=
  ⟨OMA.A026927P.gf, OMA.A026927P.a_rec⟩
