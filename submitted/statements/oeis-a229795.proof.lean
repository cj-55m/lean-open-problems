import OMAStatements.S_oeis_a229795
import Mathlib

namespace OMA.A229795Proof

open OMA.S_oeis_a229795 Finset

def e4 (α : Type) : (Fin 2 → Fin 2 → α) ≃ α × α × α × α where
  toFun x := (x 0 0, x 0 1, x 1 0, x 1 1)
  invFun p := ![![p.1, p.2.1], ![p.2.2.1, p.2.2.2]]
  left_inv x := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv p := rfl

theorem e4_symm {α : Type} (p : α × α × α × α) :
    (e4 α).symm p = ![![p.1, p.2.1], ![p.2.2.1, p.2.2.2]] := rfl

theorem pred_iff {n : ℕ} (a b c d : Fin (n + 1)) :
    (lexLE (fun j => (![![a, b], ![c, d]] : Fin 2 → Fin 2 → Fin (n + 1)) 0 j)
        (fun j => (![![a, b], ![c, d]] : Fin 2 → Fin 2 → Fin (n + 1)) 1 j) ∧
      lexLE (fun i => (![![a, b], ![c, d]] : Fin 2 → Fin 2 → Fin (n + 1)) i 0)
        (fun i => (![![a, b], ![c, d]] : Fin 2 → Fin 2 → Fin (n + 1)) i 1)) ↔
      ((a < c ∨ a = c ∧ b ≤ d) ∧ (a < b ∨ a = b ∧ c ≤ d)) := by
  simp [lexLE]

/-- count of `d ≥ k` in `Fin N`. -/
theorem sum_ge {N : ℕ} (k : Fin N) :
    (∑ d : Fin N, if k ≤ d then (1 : ℚ) else 0) = (N : ℚ) - k := by
  rw [Finset.sum_boole, Finset.filter_le_eq_Ici, Fin.card_Ici]
  have := k.isLt
  push_cast [Nat.cast_sub this.le]
  ring

theorem sum_gt {N : ℕ} (k : Fin N) :
    (∑ d : Fin N, if k < d then (1 : ℚ) else 0) = (N : ℚ) - 1 - k := by
  rw [Finset.sum_boole, Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
  have := k.isLt
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

theorem range_cnt (N k : ℕ) (hk : k < N) :
    (∑ c ∈ range N, if k < c then (1 : ℚ) else 0) = (N : ℚ) - 1 - k := by
  rw [← Fin.sum_univ_eq_sum_range (fun c => if k < c then (1 : ℚ) else 0) N]
  have := sum_gt (⟨k, hk⟩ : Fin N)
  simp only [Fin.lt_def] at this
  exact this

theorem range_zero (N k : ℕ) (hk : N ≤ k + 1) (f : ℕ → ℚ) :
    (∑ c ∈ range N, if k < c then f c else 0) = 0 :=
  Finset.sum_eq_zero fun c hc => if_neg (by simp at hc; omega)

theorem range_gt (N k : ℕ) (hk : k ≤ N) :
    (∑ c ∈ range N, if k < c then ((N : ℚ) - c) else 0) = ((N : ℚ) - 1 - k) * (N - k) / 2 := by
  induction N with
  | zero =>
    have : k = 0 := by omega
    subst this
    simp
  | succ m ih =>
    rcases Nat.lt_or_ge k m with h | h
    · rw [Finset.sum_range_succ, if_pos (by omega)]
      have e : (∑ c ∈ range m, if k < c then (((m + 1 : ℕ) : ℚ) - c) else 0) =
          (∑ c ∈ range m, if k < c then ((m : ℚ) - c) else 0) +
            ∑ c ∈ range m, if k < c then (1 : ℚ) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs <;> push_cast <;> ring
      rw [e, ih (by omega), range_cnt m k (by omega)]
      push_cast
      ring
    · rw [range_zero (m + 1) k (by omega)]
      rcases Nat.eq_or_lt_of_le hk with h' | h'
      · have : (k : ℚ) = m + 1 := by exact_mod_cast (by omega : k = m + 1)
        rw [this]; push_cast; ring
      · have : (k : ℚ) = m := by exact_mod_cast (by omega : k = m)
        rw [this]; push_cast; ring

theorem range_ge (N k : ℕ) (hk : k < N) :
    (∑ c ∈ range N, if k ≤ c then (1 : ℚ) else 0) = (N : ℚ) - k := by
  rw [← Fin.sum_univ_eq_sum_range (fun c => if k ≤ c then (1 : ℚ) else 0) N]
  have := sum_ge (⟨k, hk⟩ : Fin N)
  simp only [Fin.le_def] at this
  exact this

theorem range_sum_id (N : ℕ) : (∑ a ∈ range N, (a : ℚ)) = (N : ℚ) * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem range_sum_sq (N : ℕ) :
    (∑ a ∈ range N, (a : ℚ) ^ 2) = (N : ℚ) * (N - 1) * (2 * N - 1) / 6 := by
  induction N with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Level `d`. -/
theorem level_d (N a b c : ℕ) (hb : b < N) (hc : c < N) :
    (∑ d ∈ range N, if (a < c ∨ a = c ∧ b ≤ d) ∧ (a < b ∨ a = b ∧ c ≤ d) then (1 : ℚ) else 0) =
      (if a < c ∧ a < b then (1 : ℚ) else 0) * N + (if a < c ∧ a = b then (1 : ℚ) else 0) * (N - c)
        + (if a = c ∧ a ≤ b then (1 : ℚ) else 0) * (N - b) := by
  have e : ∀ d ∈ range N,
      (if (a < c ∨ a = c ∧ b ≤ d) ∧ (a < b ∨ a = b ∧ c ≤ d) then (1 : ℚ) else 0) =
        (if a < c ∧ a < b then (1 : ℚ) else 0)
        + (if a < c ∧ a = b then (1 : ℚ) else 0) * (if c ≤ d then (1 : ℚ) else 0)
        + (if a = c ∧ a ≤ b then (1 : ℚ) else 0) * (if b ≤ d then (1 : ℚ) else 0) := by
    intro d _
    split_ifs <;> first | omega | norm_num
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, range_ge N c hc, range_ge N b hb, Finset.sum_const, Finset.card_range]
  simp only [nsmul_eq_mul]
  ring

/-- Level `c`. -/
theorem level_c (N a b : ℕ) (ha : a < N) (_hb : b < N) :
    (∑ c ∈ range N, ((if a < c ∧ a < b then (1 : ℚ) else 0) * N
        + (if a < c ∧ a = b then (1 : ℚ) else 0) * (N - c)
        + (if a = c ∧ a ≤ b then (1 : ℚ) else 0) * (N - b))) =
      (if a < b then (1 : ℚ) else 0) * N * (N - 1 - a)
        + (if a = b then (1 : ℚ) else 0) * ((N - 1 - a) * (N - a) / 2)
        + (if a ≤ b then (1 : ℚ) else 0) * (N - b) := by
  have e : ∀ c ∈ range N,
      ((if a < c ∧ a < b then (1 : ℚ) else 0) * N
        + (if a < c ∧ a = b then (1 : ℚ) else 0) * (N - c)
        + (if a = c ∧ a ≤ b then (1 : ℚ) else 0) * (N - b)) =
      (if a < b then (1 : ℚ) else 0) * N * (if a < c then (1 : ℚ) else 0)
        + (if a = b then (1 : ℚ) else 0) * (if a < c then ((N : ℚ) - c) else 0)
        + (if a ≤ b then (1 : ℚ) else 0) * (N - b) * (if a = c then (1 : ℚ) else 0) := by
    intro c _
    split_ifs <;> first | omega | norm_num
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, range_cnt N a ha, range_gt N a ha.le,
    Finset.sum_ite_eq, if_pos (Finset.mem_range.2 ha)]
  ring

/-- Level `b`. -/
theorem level_b (N a : ℕ) (ha : a < N) :
    (∑ b ∈ range N, ((if a < b then (1 : ℚ) else 0) * N * (N - 1 - a)
        + (if a = b then (1 : ℚ) else 0) * ((N - 1 - a) * (N - a) / 2)
        + (if a ≤ b then (1 : ℚ) else 0) * (N - b))) =
      N * (N - 1 - a) ^ 2 + (N - a) ^ 2 := by
  have e : ∀ b ∈ range N,
      ((if a < b then (1 : ℚ) else 0) * N * (N - 1 - a)
        + (if a = b then (1 : ℚ) else 0) * ((N - 1 - a) * (N - a) / 2)
        + (if a ≤ b then (1 : ℚ) else 0) * (N - b)) =
      N * (N - 1 - a) * (if a < b then (1 : ℚ) else 0)
        + ((N - 1 - a) * (N - a) / 2 + (N - a)) * (if a = b then (1 : ℚ) else 0)
        + (if a < b then ((N : ℚ) - b) else 0) := by
    intro b _
    split_ifs <;> first | omega | (subst_vars; ring)
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, range_cnt N a ha, range_gt N a ha.le,
    Finset.sum_ite_eq, if_pos (Finset.mem_range.2 ha)]
  ring

theorem a_eq_q (n : ℕ) :
    (a n : ℚ) = (2 * n ^ 4 + 7 * n ^ 3 + 13 * n ^ 2 + 14 * n + 6) / 6 := by
  unfold a
  rw [Finset.card_filter, ← (e4 (Fin (n + 1))).symm.sum_comp]
  simp only [e4_symm, pred_iff, Fintype.sum_prod_type]
  push_cast
  simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff]
  have hd : ∀ x x1 x2 : Fin (n + 1),
      (∑ x3 : Fin (n + 1), if ((x : ℕ) < x2 ∨ (x : ℕ) = x2 ∧ (x1 : ℕ) ≤ x3) ∧
          ((x : ℕ) < x1 ∨ (x : ℕ) = x1 ∧ (x2 : ℕ) ≤ x3) then (1 : ℚ) else 0) =
        (if (x : ℕ) < x2 ∧ (x : ℕ) < x1 then (1 : ℚ) else 0) * ((n + 1 : ℕ) : ℚ)
        + (if (x : ℕ) < x2 ∧ (x : ℕ) = x1 then (1 : ℚ) else 0) * (((n + 1 : ℕ) : ℚ) - (x2 : ℕ))
        + (if (x : ℕ) = x2 ∧ (x : ℕ) ≤ x1 then (1 : ℚ) else 0) * (((n + 1 : ℕ) : ℚ) - (x1 : ℕ)) :=
    fun x x1 x2 => (Fin.sum_univ_eq_sum_range (fun d => if ((x : ℕ) < x2 ∨ (x : ℕ) = x2 ∧
      (x1 : ℕ) ≤ d) ∧ ((x : ℕ) < x1 ∨ (x : ℕ) = x1 ∧ (x2 : ℕ) ≤ d) then (1 : ℚ) else 0) _).trans
      (level_d (n + 1) x x1 x2 x1.isLt x2.isLt)
  have hc : ∀ x x1 : Fin (n + 1),
      (∑ x2 : Fin (n + 1), ((if (x : ℕ) < x2 ∧ (x : ℕ) < x1 then (1 : ℚ) else 0) * ((n + 1 : ℕ) : ℚ)
        + (if (x : ℕ) < x2 ∧ (x : ℕ) = x1 then (1 : ℚ) else 0) * (((n + 1 : ℕ) : ℚ) - (x2 : ℕ))
        + (if (x : ℕ) = x2 ∧ (x : ℕ) ≤ x1 then (1 : ℚ) else 0) * (((n + 1 : ℕ) : ℚ) - (x1 : ℕ)))) =
      (if (x : ℕ) < x1 then (1 : ℚ) else 0) * ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1 - (x : ℕ))
        + (if (x : ℕ) = x1 then (1 : ℚ) else 0) *
          ((((n + 1 : ℕ) : ℚ) - 1 - (x : ℕ)) * (((n + 1 : ℕ) : ℚ) - (x : ℕ)) / 2)
        + (if (x : ℕ) ≤ x1 then (1 : ℚ) else 0) * (((n + 1 : ℕ) : ℚ) - (x1 : ℕ)) :=
    fun x x1 => (Fin.sum_univ_eq_sum_range (fun c =>
      (if (x : ℕ) < c ∧ (x : ℕ) < x1 then (1 : ℚ) else 0) * ((n + 1 : ℕ) : ℚ)
        + (if (x : ℕ) < c ∧ (x : ℕ) = x1 then (1 : ℚ) else 0) * (((n + 1 : ℕ) : ℚ) - c)
        + (if (x : ℕ) = c ∧ (x : ℕ) ≤ x1 then (1 : ℚ) else 0) * (((n + 1 : ℕ) : ℚ) - (x1 : ℕ))) _).trans
      (level_c (n + 1) x x1 x.isLt x1.isLt)
  have hb : ∀ x : Fin (n + 1),
      (∑ x1 : Fin (n + 1),
        ((if (x : ℕ) < x1 then (1 : ℚ) else 0) * ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1 - (x : ℕ))
        + (if (x : ℕ) = x1 then (1 : ℚ) else 0) *
          ((((n + 1 : ℕ) : ℚ) - 1 - (x : ℕ)) * (((n + 1 : ℕ) : ℚ) - (x : ℕ)) / 2)
        + (if (x : ℕ) ≤ x1 then (1 : ℚ) else 0) * (((n + 1 : ℕ) : ℚ) - (x1 : ℕ)))) =
      ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1 - (x : ℕ)) ^ 2 + (((n + 1 : ℕ) : ℚ) - (x : ℕ)) ^ 2 :=
    fun x => (Fin.sum_univ_eq_sum_range (fun b =>
        (if (x : ℕ) < b then (1 : ℚ) else 0) * ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1 - (x : ℕ))
        + (if (x : ℕ) = b then (1 : ℚ) else 0) *
          ((((n + 1 : ℕ) : ℚ) - 1 - (x : ℕ)) * (((n + 1 : ℕ) : ℚ) - (x : ℕ)) / 2)
        + (if (x : ℕ) ≤ b then (1 : ℚ) else 0) * (((n + 1 : ℕ) : ℚ) - b)) _).trans
      (level_b (n + 1) x x.isLt)
  simp only [hd, hc, hb]
  rw [Fin.sum_univ_eq_sum_range (fun a => ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1 - a) ^ 2
    + (((n + 1 : ℕ) : ℚ) - a) ^ 2) (n + 1)]
  have e : ∀ a ∈ range (n + 1), ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1 - a) ^ 2
      + (((n + 1 : ℕ) : ℚ) - a) ^ 2 =
      ((n + 1) * n ^ 2 + (n + 1) ^ 2) - (2 * n * (n + 1) + 2 * (n + 1)) * (a : ℚ)
        + (n + 2) * (a : ℚ) ^ 2 := by
    intro a _; push_cast; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, range_sum_id, range_sum_sq, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  push_cast
  ring

theorem a_eq_z (m : ℕ) :
    6 * (a m : ℤ) = 2 * m ^ 4 + 7 * m ^ 3 + 13 * m ^ 2 + 14 * m + 6 := by
  have h := a_eq_q m
  have h' : ((6 * (a m : ℤ) : ℤ) : ℚ) = ((2 * m ^ 4 + 7 * m ^ 3 + 13 * m ^ 2 + 14 * m + 6 : ℤ) : ℚ) := by
    push_cast; rw [h]; ring
  exact_mod_cast h'

theorem recur (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4)
        + a (n - 5) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  simp only [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
    show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega,
    show m + 6 - 5 = m + 1 by omega]
  have h0 := a_eq_z (m + 6)
  have h1 := a_eq_z (m + 5)
  have h2 := a_eq_z (m + 4)
  have h3 := a_eq_z (m + 3)
  have h4 := a_eq_z (m + 2)
  have h5 := a_eq_z (m + 1)
  push_cast at h0 h1 h2 h3 h4 h5
  have : (6 : ℤ) * a (m + 6) = 6 * (5 * a (m + 5) - 10 * a (m + 4) + 10 * a (m + 3)
      - 5 * a (m + 2) + a (m + 1)) := by
    linear_combination h0 - 5 * h1 + 10 * h2 - 10 * h3 + 5 * h4 - h5
  linarith

theorem gf : (1 - PowerSeries.X) ^ 5 * PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) =
      PowerSeries.X * (7 - 6 * PowerSeries.X + 11 * PowerSeries.X ^ 2
        - 5 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) := by
  have h : (1 - PowerSeries.X : PowerSeries ℤ) ^ 5 =
      1 - PowerSeries.C 5 * PowerSeries.X ^ 1 + PowerSeries.C 10 * PowerSeries.X ^ 2
        - PowerSeries.C 10 * PowerSeries.X ^ 3 + PowerSeries.C 5 * PowerSeries.X ^ 4
        - PowerSeries.X ^ 5 := by
    simp only [map_ofNat]
    ring
  have h2 : (PowerSeries.X * (7 - 6 * PowerSeries.X + 11 * PowerSeries.X ^ 2
        - 5 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) : PowerSeries ℤ) =
      PowerSeries.C 7 * PowerSeries.X ^ 1 - PowerSeries.C 6 * PowerSeries.X ^ 2
        + PowerSeries.C 11 * PowerSeries.X ^ 3 - PowerSeries.C 5 * PowerSeries.X ^ 4
        + PowerSeries.X ^ 5 := by
    simp only [map_ofNat]
    ring
  rw [h, h2]
  ext k
  simp only [sub_mul, add_mul, mul_assoc, one_mul, map_sub, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow,
    PowerSeries.coeff_mk]
  have v1 := a_eq_z 1
  have v2 := a_eq_z 2
  have v3 := a_eq_z 3
  have v4 := a_eq_z 4
  have v5 := a_eq_z 5
  norm_num at v1 v2 v3 v4 v5
  rcases k with _ | _ | _ | _ | _ | _ | k
  · norm_num
  · norm_num; omega
  · norm_num; omega
  · norm_num; omega
  · norm_num; omega
  · norm_num; omega
  · have e1 : ¬ (k + 1 + 1 + 1 + 1 + 1 + 1 = 1) := by omega
    have e2 : ¬ (k + 1 + 1 + 1 + 1 + 1 + 1 = 2) := by omega
    have e3 : ¬ (k + 1 + 1 + 1 + 1 + 1 + 1 = 3) := by omega
    have e4' : ¬ (k + 1 + 1 + 1 + 1 + 1 + 1 = 4) := by omega
    have e5 : ¬ (k + 1 + 1 + 1 + 1 + 1 + 1 = 5) := by omega
    simp only [e1, e2, e3, e4', e5, if_false, show 1 ≤ k + 1 + 1 + 1 + 1 + 1 + 1 by omega,
      show 2 ≤ k + 1 + 1 + 1 + 1 + 1 + 1 by omega, show 3 ≤ k + 1 + 1 + 1 + 1 + 1 + 1 by omega,
      show 4 ≤ k + 1 + 1 + 1 + 1 + 1 + 1 by omega, show 5 ≤ k + 1 + 1 + 1 + 1 + 1 + 1 by omega,
      if_true]
    have r := recur (k + 6) (by omega)
    simp only [show k + 6 - 1 = k + 5 by omega, show k + 6 - 2 = k + 4 by omega,
      show k + 6 - 3 = k + 3 by omega, show k + 6 - 4 = k + 2 by omega,
      show k + 6 - 5 = k + 1 by omega] at r
    simp only [show k + 1 + 1 + 1 + 1 + 1 + 1 - 1 = k + 5 by omega,
      show k + 1 + 1 + 1 + 1 + 1 + 1 - 2 = k + 4 by omega,
      show k + 1 + 1 + 1 + 1 + 1 + 1 - 3 = k + 3 by omega,
      show k + 1 + 1 + 1 + 1 + 1 + 1 - 4 = k + 2 by omega,
      show k + 1 + 1 + 1 + 1 + 1 + 1 - 5 = k + 1 by omega,
      show k + 1 + 1 + 1 + 1 + 1 + 1 = k + 6 by omega]
    simp only [show k + 6 ≠ 0 by omega, show k + 5 ≠ 0 by omega, show k + 4 ≠ 0 by omega,
      show k + 3 ≠ 0 by omega, show k + 2 ≠ 0 by omega, show k + 1 ≠ 0 by omega, if_false]
    linarith

end OMA.A229795Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a229795.main :=
  ⟨OMA.A229795Proof.recur, OMA.A229795Proof.gf⟩
