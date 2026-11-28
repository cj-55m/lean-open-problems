import OMAStatements.S_oeis_a234875
import Mathlib

namespace OMA.A234875

open OMA.S_oeis_a234875

abbrev R := Fin 5 × Fin 5

def Adj (d e : R) : Prop :=
  d.1 ≠ e.1 ∧ d.2 ≠ e.2 ∧
    |((d.1.val : ℤ) + (e.2.val : ℤ)) - ((d.2.val : ℤ) + (e.1.val : ℤ))| = 1

instance (d e : R) : Decidable (Adj d e) := by unfold Adj; infer_instance

/-- transfer matrix -/
def T (d e : R) : ℤ := if d.1 ≠ d.2 ∧ Adj d e then 1 else 0

open Classical in
/-- number of valid arrays with `n + 1` rows and first row `d` -/
noncomputable def W (n : ℕ) (d : R) : ℤ :=
  ∑ g : Fin n → R, if Valid (Fin.cons d g : Fin (n + 1) → R) then 1 else 0

theorem valid_cons_cons {n : ℕ} (d e : R) (g : Fin n → R) :
    Valid (Fin.cons d (Fin.cons e g : Fin (n + 1) → R) : Fin (n + 2) → R) ↔
      d.1 ≠ d.2 ∧ Adj d e ∧ Valid (Fin.cons e g : Fin (n + 1) → R) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1 0, ?_, ?_, ?_⟩
    · have := h2 0 1 (by simp)
      simpa [Adj] using this
    · intro i
      simpa using h1 i.succ
    · intro i j hij
      have := h2 i.succ j.succ (by simp [hij])
      simpa using this
  · rintro ⟨hd, ha, h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => simpa using hd
      | succ i => simpa using h1 i
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => simp at hij
        | succ j =>
          have hj : j = 0 := by
            ext
            simpa using hij
          subst hj
          simpa [Adj] using ha
      | succ i =>
        induction j using Fin.cases with
        | zero => simp at hij
        | succ j => simpa using h2 i j (by simpa using hij)

theorem valid_one (d : R) (g : Fin 0 → R) :
    Valid (Fin.cons d g : Fin 1 → R) ↔ d.1 ≠ d.2 := by
  constructor
  · rintro ⟨h1, -⟩
    simpa using h1 0
  · intro hd
    refine ⟨?_, ?_⟩
    · intro i
      have : i = 0 := Fin.fin_one_eq_zero i
      subst this
      simpa using hd
    · intro i j hij
      omega

theorem W_zero (d : R) : W 0 d = if d.1 ≠ d.2 then 1 else 0 := by
  classical
  unfold W
  simp only [valid_one]
  simp

theorem W_succ (n : ℕ) (d : R) : W (n + 1) d = ∑ e, T d e * W n e := by
  classical
  unfold W
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => R)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hc : (Fin.consEquiv (fun _ : Fin (n + 1) => R)) (e, g) = (Fin.cons e g : Fin (n + 1) → R) := rfl
  rw [hc]
  simp only [valid_cons_cons, T]
  by_cases h1 : d.1 ≠ d.2 ∧ Adj d e
  · by_cases h2 : Valid (Fin.cons e g : Fin (n + 1) → R)
    · rw [if_pos ⟨h1.1, h1.2, h2⟩, if_pos h1, if_pos h2]; norm_num
    · rw [if_neg (fun h => h2 h.2.2), if_neg h2]; norm_num
  · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg h1]; norm_num

theorem a_eq (n : ℕ) : (a n : ℤ) = ∑ d, W n d := by
  classical
  unfold a W
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => R)), Fintype.sum_prod_type]
  rfl

def p1 (d : R) : ℤ :=
  (!![0, 0, 1, 0, 0; 0, 0, 0, -2, 0; 1, 0, 0, 0, 1; 0, -2, 0, 0, 0; 0, 0, 1, 0, 0] :
    Matrix (Fin 5) (Fin 5) ℤ) d.1 d.2

def q1 (d : R) : ℤ :=
  (!![0, 6, 8, 3, 0; 6, 0, 3, 8, 3; 8, 3, 0, 3, 8; 3, 8, 3, 0, 6; 0, 3, 8, 6, 0] :
    Matrix (Fin 5) (Fin 5) ℤ) d.1 d.2

def p2 (d : R) : ℤ :=
  (!![0, -1, 0, 1, 0; -1, 0, 1, 0, 1; 0, 1, 0, 1, 0; 1, 0, 1, 0, -1; 0, 1, 0, -1, 0] :
    Matrix (Fin 5) (Fin 5) ℤ) d.1 d.2

def q2 (d : R) : ℤ :=
  (!![0, 16, 12, 8, 0; 16, 0, 8, 12, 8; 12, 8, 0, 8, 12; 8, 12, 8, 0, 16; 0, 8, 12, 16, 0] :
    Matrix (Fin 5) (Fin 5) ℤ) d.1 d.2

theorem f0 : ∀ d : R, ∑ e : R, T d e * (if e.1 ≠ e.2 then 3 else 0) = p1 d + q1 d := by
  decide +kernel

theorem f1p : ∀ d : R, ∑ e : R, T d e * p1 e = p2 d := by decide +kernel

theorem f1q : ∀ d : R, ∑ e : R, T d e * q1 e = q2 d := by decide +kernel

theorem f2p : ∀ d : R, ∑ e : R, T d e * p2 e = p1 d := by decide +kernel

theorem f2q : ∀ d : R, ∑ e : R, T d e * q2 e = 4 * q1 d := by decide +kernel

theorem s1 : ∑ d : R, p1 d = 0 ∧ ∑ d : R, q1 d = 96 ∧ ∑ d : R, p2 d = 4 ∧ ∑ d : R, q2 d = 200 := by
  decide +kernel

theorem step (n : ℕ) (p q p' q' : R → ℤ) (t : ℤ)
    (h : ∀ e, 3 * W n e = p e + q e * t)
    (hp : ∀ d, ∑ e : R, T d e * p e = p' d) (hq : ∀ d, ∑ e : R, T d e * q e = q' d) :
    ∀ d, 3 * W (n + 1) d = p' d + q' d * t := by
  intro d
  rw [W_succ, Finset.mul_sum, ← hp d, ← hq d, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have := h e
  linear_combination T d e * this

theorem closed (k : ℕ) :
    (∀ d, 3 * W (2 * k + 1) d = p1 d + q1 d * 4 ^ k) ∧
    (∀ d, 3 * W (2 * k + 2) d = p2 d + q2 d * 4 ^ k) := by
  induction k with
  | zero =>
    have h1 : ∀ d, 3 * W (2 * 0 + 1) d = p1 d + q1 d * 4 ^ 0 := by
      intro d
      rw [show 2 * 0 + 1 = 0 + 1 from rfl, W_succ, Finset.mul_sum, pow_zero, mul_one, ← f0 d]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [W_zero]
      split_ifs <;> ring
    exact ⟨h1, step _ p1 q1 p2 q2 _ h1 f1p f1q⟩
  | succ k ih =>
    have h1 : ∀ d, 3 * W (2 * (k + 1) + 1) d = p1 d + q1 d * 4 ^ (k + 1) := by
      intro d
      have := step _ p2 q2 p1 (fun d => 4 * q1 d) _ ih.2 f2p f2q d
      rw [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 from by ring, this]
      ring
    exact ⟨h1, step _ p1 q1 p2 q2 _ h1 f1p f1q⟩

theorem sum_form (n : ℕ) (p q : R → ℤ) (t : ℤ) (h : ∀ d, 3 * W n d = p d + q d * t) :
    3 * (a n : ℤ) = ∑ d, p d + (∑ d, q d) * t := by
  rw [a_eq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => h d

end OMA.A234875

open OMA.A234875 in
theorem OMA.solution : type_of% @OMA.S_oeis_a234875.main := by
  intro n hn
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h := sum_form _ p2 q2 _ (closed k).2
    rw [s1.2.2.1, s1.2.2.2] at h
    rw [show 2 * k + 2 = k + 1 + (k + 1) from by ring] at h
    subst hm
    have e1 : ((-2 : ℤ)) ^ (k + 1 + (k + 1)) = 4 * 4 ^ k := by
      rw [← two_mul, pow_mul]; norm_num; ring
    have e2 : ((2 : ℤ)) ^ (k + 1 + (k + 1)) = 4 * 4 ^ k := by
      rw [← two_mul, pow_mul]; norm_num; ring
    rw [e1, e2]
    generalize (4 : ℤ) ^ k = t at h ⊢
    omega
  · rintro ⟨k, rfl⟩
    have h := sum_form _ p1 q1 _ (closed k).1
    rw [s1.1, s1.2.1] at h
    have e1 : ((-2 : ℤ)) ^ (2 * k + 1) = -2 * 4 ^ k := by
      rw [pow_succ, pow_mul]; norm_num; ring
    have e2 : ((2 : ℤ)) ^ (2 * k + 1) = 2 * 4 ^ k := by
      rw [pow_succ, pow_mul]; norm_num; ring
    rw [e1, e2]
    generalize (4 : ℤ) ^ k = t at h ⊢
    omega
