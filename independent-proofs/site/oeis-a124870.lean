import OMAStatements.S_oeis_a124870
import Mathlib

namespace OMA.A124870

open OMA.S_oeis_a124870 QuadraticAlgebra PowerSeries

lemma step (n : ℕ) :
    (base ^ (n + 4)).re = (7 * (base ^ n).re + 24 * (base ^ n).im) / 2500 ∧
    (base ^ (n + 4)).im = (7 * (base ^ n).im - 24 * (base ^ n).re) / 2500 := by
  have h4 : base ^ 4 = (⟨7 / 2500, -24 / 2500⟩ : QI) := by
    ext <;> simp [base, pow_succ] <;> norm_num
  rw [pow_add, h4]
  constructor <;> simp <;> ring

lemma orbit (n0 : ℕ) (A0 B0 : ℤ) (D0 : ℕ)
    (hre : (base ^ n0).re = (A0 : ℚ) / D0) (him : (base ^ n0).im = (B0 : ℚ) / D0) :
    ∀ k : ℕ, ∃ A B : ℤ, (base ^ (n0 + 4 * k)).re = (A : ℚ) / ((D0 : ℚ) * 2500 ^ k) ∧
      (base ^ (n0 + 4 * k)).im = (B : ℚ) / ((D0 : ℚ) * 2500 ^ k) ∧
      (A0 % 2 = 1 → A % 2 = 1) ∧
      (A0 % 8 = 4 ∧ B0 % 2 = 1 → A % 8 = 4 ∧ B % 2 = 1) ∧
      ((A0 - 2 * B0) % 5 = 0 ∧ B0 % 5 ≠ 0 → (A - 2 * B) % 5 = 0 ∧ B % 5 ≠ 0) := by
  intro k
  induction k with
  | zero => exact ⟨A0, B0, by simpa using hre, by simpa using him, id, id, id⟩
  | succ k ih =>
    obtain ⟨A, B, h1, h2, h3, h4, h5⟩ := ih
    refine ⟨7 * A + 24 * B, 7 * B - 24 * A, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show n0 + 4 * (k + 1) = (n0 + 4 * k) + 4 by ring, (step _).1, h1, h2]
      push_cast; ring
    · rw [show n0 + 4 * (k + 1) = (n0 + 4 * k) + 4 by ring, (step _).2, h1, h2]
      push_cast; ring
    · intro h; have := h3 h; omega
    · intro h; have := h4 h; omega
    · intro h; have := h5 h; omega

lemma den1 (A : ℤ) (m D : ℕ) (hD : D ∣ 10 ^ m) (hpos : 0 < D) (h2 : A % 2 = 1)
    (h5 : A % 5 ≠ 0) : ((A : ℚ) / (D : ℚ)).den = D := by
  have c2 : Nat.Coprime A.natAbs 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two, ← Int.natCast_dvd]
    omega
  have c5 : Nat.Coprime A.natAbs 5 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num), ← Int.natCast_dvd]
    omega
  have c10 : Nat.Coprime A.natAbs 10 := Nat.Coprime.mul_right c2 c5
  have cD : Nat.Coprime A.natAbs D := Nat.Coprime.coprime_dvd_right hD (c10.pow_right m)
  have := Rat.den_div_eq_of_coprime (a := A) (b := (D : ℤ)) (by exact_mod_cast hpos)
    (by simpa using cD)
  exact_mod_cast this

lemma dvdpow (D0 k : ℕ) (h : D0 ∣ 10 ^ 6) : D0 * 2500 ^ k ∣ 10 ^ (6 + 4 * k) := by
  rw [pow_add, pow_mul]
  exact mul_dvd_mul h (pow_dvd_pow_of_dvd (by norm_num) k)

lemma classA (n0 : ℕ) (A0 B0 : ℤ) (D0 : ℕ) (hD : D0 ∣ 10 ^ 6) (hpos : 0 < D0)
    (hre : (base ^ n0).re = (A0 : ℚ) / D0) (him : (base ^ n0).im = (B0 : ℚ) / D0)
    (h2 : A0 % 2 = 1) (h5 : (A0 - 2 * B0) % 5 = 0 ∧ B0 % 5 ≠ 0) (k : ℕ) :
    a (n0 + 4 * k) = D0 * 2500 ^ k := by
  obtain ⟨A, B, h1, -, h3, -, h6⟩ := orbit n0 A0 B0 D0 hre him k
  have h3 := h3 h2
  have h6 := h6 h5
  unfold a
  rw [h1]
  have := den1 A (6 + 4 * k) (D0 * 2500 ^ k) (dvdpow D0 k hD) (by positivity) h3 (by omega)
  push_cast at this
  exact this

lemma classB (n0 : ℕ) (A0 B0 : ℤ) (D1 : ℕ) (hD : D1 ∣ 10 ^ 6) (hpos : 0 < D1)
    (hre : (base ^ n0).re = (A0 : ℚ) / ((4 * D1 : ℕ) : ℚ))
    (him : (base ^ n0).im = (B0 : ℚ) / ((4 * D1 : ℕ) : ℚ))
    (h2 : A0 % 8 = 4 ∧ B0 % 2 = 1) (h5 : (A0 - 2 * B0) % 5 = 0 ∧ B0 % 5 ≠ 0) (k : ℕ) :
    a (n0 + 4 * k) = D1 * 2500 ^ k := by
  obtain ⟨A, B, h1, -, -, h4, h6⟩ := orbit n0 A0 B0 (4 * D1) hre him k
  have h4 := h4 h2
  have h6 := h6 h5
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, A = 4 * m := ⟨A / 4, by omega⟩
  unfold a
  rw [h1]
  have := den1 m (6 + 4 * k) (D1 * 2500 ^ k) (dvdpow D1 k hD) (by positivity) (by omega)
    (by omega)
  push_cast at this
  rw [← this]
  congr 1
  push_cast
  have : (D1 : ℚ) ≠ 0 := by positivity
  field_simp

lemma c4 (k : ℕ) : a (4 + 4 * k) = 2500 * 2500 ^ k :=
  classA 4 7 (-24) 2500 (by norm_num) (by norm_num)
    (by simp [base, pow_succ]; norm_num) (by simp [base, pow_succ]; norm_num)
    (by norm_num) (by norm_num) k

lemma c1 (k : ℕ) : a (1 + 4 * k) = 10 * 2500 ^ k :=
  classA 1 (-1) (-3) 10 (by norm_num) (by norm_num)
    (by simp [base]) (by simp [base])
    (by norm_num) (by norm_num) k

lemma c3 (k : ℕ) : a (3 + 4 * k) = 500 * 2500 ^ k :=
  classA 3 13 9 500 (by norm_num) (by norm_num)
    (by simp [base, pow_succ]; norm_num) (by simp [base, pow_succ]; norm_num)
    (by norm_num) (by norm_num) k

lemma c6 (k : ℕ) : a (6 + 4 * k) = 31250 * 2500 ^ k :=
  classB 6 44 117 31250 (by norm_num) (by norm_num)
    (by simp [base, pow_succ]; norm_num) (by simp [base, pow_succ]; norm_num)
    (by norm_num) (by norm_num) k

lemma a0 : a 0 = 1 := by simp [a]

lemma a2 : a 2 = 25 := by
  have h : (base ^ 2).re = ((-2 : ℤ) : ℚ) / ((25 : ℤ) : ℚ) := by
    simp [base, pow_succ]; norm_num
  have := Rat.den_div_eq_of_coprime (a := -2) (b := 25) (by norm_num) (by decide)
  unfold a
  rw [h]
  exact_mod_cast this

lemma key (n0 D : ℕ) (H : ∀ k, a (n0 + 4 * k) = D * 2500 ^ k) (k : ℕ) :
    a (n0 + 4 * (k + 1)) = 2500 * a (n0 + 4 * (k + 1) - 4) := by
  rw [show n0 + 4 * (k + 1) - 4 = n0 + 4 * k by omega, H, H]; ring

lemma rec (n : ℕ) (hn : 6 < n) : a n = 2500 * a (n - 4) := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 + 4 * (k + 1) := ⟨(n - 8) / 4, by omega⟩
    exact key 4 2500 c4 k
  · obtain ⟨k, rfl⟩ : ∃ k, n = 1 + 4 * (k + 1) := ⟨(n - 5) / 4, by omega⟩
    exact key 1 10 c1 k
  · obtain ⟨k, rfl⟩ : ∃ k, n = 6 + 4 * (k + 1) := ⟨(n - 10) / 4, by omega⟩
    exact key 6 31250 c6 k
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 + 4 * (k + 1) := ⟨(n - 7) / 4, by omega⟩
    exact key 3 500 c3 k

end OMA.A124870

open OMA.S_oeis_a124870 OMA.A124870 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a124870.main := by
  refine ⟨rec, ?_⟩
  have e : (1 - C 50 * X ^ 2) * (1 + C 50 * X ^ 2) = (1 : PowerSeries ℚ) - C 2500 * X ^ 4 := by
    rw [show (2500 : ℚ) = 50 * 50 by norm_num, map_mul]; ring
  have v1 : a 1 = 10 := by simpa using c1 0
  have v3 : a 3 = 500 := by simpa using c3 0
  have v4 : a 4 = 2500 := by simpa using c4 0
  have v5 : a 5 = 25000 := by simpa using c1 1
  have v6 : a 6 = 31250 := by simpa using c6 0
  rw [e, sub_mul, one_mul, mul_assoc]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', series, coeff_mk, coeff_one,
    coeff_X, coeff_X_pow]
  rcases lt_or_ge n 7 with h | h
  · interval_cases n <;> simp [a0, v1, a2, v3, v4, v5, v6] <;> norm_num
  · rw [rec n (by omega)]
    simp [show 4 ≤ n by omega, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
      show n ≠ 3 by omega, show n ≠ 6 by omega]
