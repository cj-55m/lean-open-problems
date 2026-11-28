import OMAStatements.S_mo_181683
import Mathlib

namespace OMA.Mo181683Split

/-- Boolean search: no d in [2, B+2) and s in [2d, 4d) with 4 (s+d)^2 s ∣ d^4 - 1. -/
def chk (B : ℕ) : Bool :=
  (List.range B).all fun i => (List.range (2 * (i + 2))).all fun j =>
    ((i + 2) ^ 4 - 1) % (4 * ((2 * (i + 2) + j) + (i + 2)) ^ 2 * (2 * (i + 2) + j)) != 0

theorem chk_ok : chk 399 = true := by decide +kernel

/-- Natural-number core: a counterexample (d ≥ 2, s ≥ 2d) needs d ≥ 401. -/
theorem core (d s : ℕ) (hd : 2 ≤ d) (hs : 2 * d ≤ s)
    (hdiv : 4 * (s + d) ^ 2 * s ∣ d ^ 4 - 1) : 401 ≤ d := by
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < d ^ 4 - 1 := by
    have : 2 ^ 4 ≤ d ^ 4 := Nat.pow_le_pow_left hd 4
    omega
  have hle : 4 * (s + d) ^ 2 * s ≤ d ^ 4 - 1 := Nat.le_of_dvd hpos hdiv
  have hs4 : s < 4 * d := by
    by_contra h
    push_neg at h
    have h1 : 4 * (5 * d) ^ 2 * (4 * d) ≤ 4 * (s + d) ^ 2 * s := by
      have : 5 * d ≤ s + d := by omega
      gcongr
    have h2 : d ^ 4 ≤ 4 * (5 * d) ^ 2 * (4 * d) := by
      have : d ^ 4 = d * d ^ 3 := by ring
      have h3 : 4 * (5 * d) ^ 2 * (4 * d) = 400 * d ^ 3 := by ring
      rw [this, h3]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have h := chk_ok
  unfold chk at h
  rw [List.all_eq_true] at h
  have h1 := h (d - 2) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have e : d - 2 + 2 = d := by omega
  rw [e] at h1
  have h2 := h1 (s - 2 * d) (List.mem_range.mpr (by omega))
  have e2 : 2 * d + (s - 2 * d) = s := by omega
  rw [e2] at h2
  simp only [bne_iff_ne, ne_eq] at h2
  exact h2 (Nat.mod_eq_zero_of_dvd hdiv)

/-- Partial result: the conjecture holds whenever r - s ≤ 400; i.e. any counterexample
has r - s ≥ 401 (and automatically s ≥ 2 (r - s)). -/
theorem partial_main (r s : ℕ) (_hs : 1 ≤ s) (hlt : s < r)
    (hdiv : 4 * (r : ℤ) ^ 2 * s ∣ ((r : ℤ) - s) ^ 4 - 1) (hsmall : r - s ≤ 400) :
    r - s = 1 ∨ 3 * s < 2 * r := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hne, hge⟩ := hcon
  obtain ⟨d, rfl⟩ : ∃ d, r = s + d := ⟨r - s, by omega⟩
  have hd : 2 ≤ d := by omega
  have h1 : 1 ≤ d ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hdivN : 4 * (s + d) ^ 2 * s ∣ d ^ 4 - 1 := by
    have : ((4 * (s + d) ^ 2 * s : ℕ) : ℤ) ∣ ((d ^ 4 - 1 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h1]
      have e : ((s : ℤ) + d - s) = d := by ring
      have := hdiv
      push_cast at this
      rw [e] at this
      exact this
    exact Int.natCast_dvd_natCast.mp this
  have := core d s hd (by omega) hdivN
  omega

end OMA.Mo181683Split
