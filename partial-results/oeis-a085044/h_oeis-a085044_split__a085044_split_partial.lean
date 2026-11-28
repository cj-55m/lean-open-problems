import Mathlib

namespace OMA.A085044Split

def Good (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

/-- generic: n = A*m, k = B*m, n+k = C*m with m coprime to A, B, C and tau A + tau B = tau C -/
theorem good_of (A B C m : ℕ) (hm : 1 ≤ m) (hB : 1 ≤ B) (hABC : A + B = C)
    (hA : Nat.Coprime A m) (hB' : Nat.Coprime B m) (hC : Nat.Coprime C m)
    (ht : A.divisors.card + B.divisors.card = C.divisors.card) : Good (A * m) := by
  refine ⟨B * m, Nat.mul_pos hB hm, ?_⟩
  have e : A * m + B * m = C * m := by rw [← hABC]; ring
  rw [e, hA.card_divisors_mul, hB'.card_divisors_mul, hC.card_divisors_mul, ← ht]
  ring

/-- odd n: k = n -/
theorem good_odd (n : ℕ) (hn : 1 ≤ n) (h : Nat.Coprime 2 n) : Good n := by
  have := good_of 1 1 2 n hn le_rfl rfl (Nat.coprime_one_left n) (Nat.coprime_one_left n) h
    (by decide)
  simpa using this

/-- n = 2m, gcd(m,30)=1: k = 5n -/
theorem good_two (m : ℕ) (hm : 1 ≤ m) (h : Nat.Coprime 30 m) : Good (2 * m) :=
  good_of 2 10 12 m hm (by norm_num) rfl
    (Nat.Coprime.coprime_dvd_left (by norm_num) (h.pow_left 5)) (Nat.Coprime.coprime_dvd_left (by norm_num) (h.pow_left 5))
    (Nat.Coprime.coprime_dvd_left (by norm_num) (h.pow_left 5)) (by decide)

/-- n = 2m, gcd(m,182)=1: k = 13n -/
theorem good_two' (m : ℕ) (hm : 1 ≤ m) (h : Nat.Coprime 182 m) : Good (2 * m) :=
  good_of 2 26 28 m hm (by norm_num) rfl
    (Nat.Coprime.coprime_dvd_left (by norm_num) (h.pow_left 5)) (Nat.Coprime.coprime_dvd_left (by norm_num) (h.pow_left 5))
    (Nat.Coprime.coprime_dvd_left (by norm_num) (h.pow_left 5)) (by decide)

/-- n = 4m, gcd(m,6)=1: k = 8n -/
theorem good_four (m : ℕ) (hm : 1 ≤ m) (h : Nat.Coprime 6 m) : Good (4 * m) :=
  good_of 4 32 36 m hm (by norm_num) rfl
    (Nat.Coprime.coprime_dvd_left (by norm_num) (h.pow_left 5)) (Nat.Coprime.coprime_dvd_left (by norm_num) (h.pow_left 5))
    (Nat.Coprime.coprime_dvd_left (by norm_num) (h.pow_left 5)) (by decide)

/-- n = 8m, gcd(m,66)=1: k = 11n -/
theorem good_eight (m : ℕ) (hm : 1 ≤ m) (h : Nat.Coprime 66 m) : Good (8 * m) :=
  good_of 8 88 96 m hm (by norm_num) rfl
    (Nat.Coprime.coprime_dvd_left (by norm_num) (h.pow_left 5)) (Nat.Coprime.coprime_dvd_left (by norm_num) (h.pow_left 5))
    (Nat.Coprime.coprime_dvd_left (by norm_num) (h.pow_left 5)) (by decide)

end OMA.A085044Split
