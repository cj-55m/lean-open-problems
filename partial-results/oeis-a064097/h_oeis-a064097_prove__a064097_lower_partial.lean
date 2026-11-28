import Mathlib

namespace OMA.A064097Partial

theorem le_two_pow (a : ℕ → ℕ) (h1 : a 1 = 0)
    (hp : ∀ p : ℕ, p.Prime → a p = 1 + a (p - 1))
    (hm : ∀ n m : ℕ, 1 < n → 1 < m → a (n * m) = a n + a m) :
    ∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge 1 n with h | h
    · by_cases hpr : n.Prime
      · have h2 := ih (n - 1) (by omega) (by omega)
        rw [hp n hpr, pow_add]
        omega
      · have hd : n.minFac ∣ n := Nat.minFac_dvd n
        obtain ⟨k, hk⟩ := hd
        have hmf : 1 < n.minFac := (Nat.minFac_prime (by omega)).one_lt
        have hlt : n.minFac < n := (Nat.not_prime_iff_minFac_lt (by omega)).mp hpr
        have hk1 : 1 < k := by
          by_contra hc
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl <;> simp at hk <;> omega
        have hkn : k < n := by
          rw [hk]; exact lt_mul_of_one_lt_left (by omega) hmf
        have e1 := ih n.minFac hlt (by omega)
        have e2 := ih k hkn (by omega)
        have e3 : a n = a n.minFac + a k := by
          conv_lhs => rw [hk]
          exact hm _ _ hmf hk1
        rw [e3, pow_add]
        calc n = n.minFac * k := hk
          _ ≤ _ := Nat.mul_le_mul e1 e2
    · have : n = 1 := by omega
      subst this; exact Nat.one_le_two_pow

theorem lower (a : ℕ → ℕ) (h1 : a 1 = 0)
    (hp : ∀ p : ℕ, p.Prime → a p = 1 + a (p - 1))
    (hm : ∀ n m : ℕ, 1 < n → 1 < m → a (n * m) = a n + a m)
    (n : ℕ) (hn : 1 < n) : Nat.log 2 n ≤ a n := by
  have h := le_two_pow a h1 hp hm n (by omega)
  calc Nat.log 2 n ≤ Nat.log 2 (2 ^ a n) := Nat.log_mono_right h
    _ = a n := Nat.log_pow (by norm_num) _

end OMA.A064097Partial
