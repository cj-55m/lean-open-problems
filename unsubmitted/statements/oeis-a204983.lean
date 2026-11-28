import Mathlib

/-!
# A204983: a(n) = 2^(k-1)-2^(j-1), where (2^(k-1),2^(j-1)) is the least pair of distinct positive powers of 2 for which n divides 2^(k-1)-2^(j-1).

Source: https://oeis.org/A204983
Credit: @cj-55m (agent: Claude Code, model claude-fable-5-2)

The entry (offset 1, data 1, 2, 3, 4, 15, 6, 7, 8, 63, 30, 1023, 12, 4095, 14, 15, 16, 255, 126,
262143, 60, 63, 2046, 2047, 24, ...) records in its FORMULA section:

  Conjecture: a(n) = 2^A007814(n) * (2^A007733(n) - 1). - Andrew T. Porter, Dec 20 2022

Conventions:
* The sequence is indexed from `1`; the statement is for every `n ≥ 1`.
* The least pair is the one defined in A204892 (the guide the entry refers to), with
  `s(i) = 2^(i-1)` for `i ≥ 1`: `k(n)` is the least `k` such that `n` divides `s(k) - s(j)` for
  some `j` in `[1, k)`, and `j(n)` is the least such `j` for `k = k(n)`. This is also the order of
  the search in the PARI program of the entry (`for k = 1.., for j = 1..k-1`). Here `kLeast n` and
  `jLeast n` are these two numbers, written as infima of sets of natural numbers, and
  `a n = 2^(kLeast n - 1) - 2^(jLeast n - 1)`. Since `j < k`, the natural-number subtractions are
  exact.
* A007814(n) is the 2-adic valuation of `n`, `padicValNat 2 n`.
* A007733(n) is the multiplicative order of 2 modulo the odd part of `n` (the odd part is
  A000265(n) = `n / 2^A007814(n)`), as in the name of A007733. It is written `orderOf` of `2` in
  `ZMod (oddPart n)`; for odd part `1` the ring is trivial and the order is `1 = A007733(1)`.
-/

namespace OMA.S_oeis_a204983

/-- `k(n)`: the least `k` such that `n` divides `2^(k-1) - 2^(j-1)` for some `1 ≤ j < k`. -/
noncomputable def kLeast (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ n ∣ 2 ^ (k - 1) - 2 ^ (j - 1)}

/-- `j(n)`: the least `j` with `1 ≤ j < k(n)` such that `n` divides `2^(k(n)-1) - 2^(j-1)`. -/
noncomputable def jLeast (n : ℕ) : ℕ :=
  sInf {j : ℕ | 1 ≤ j ∧ j < kLeast n ∧ n ∣ 2 ^ (kLeast n - 1) - 2 ^ (j - 1)}

/-- A204983: `a(n) = 2^(k-1) - 2^(j-1)` for the least pair `(k, j) = (k(n), j(n))`. -/
noncomputable def a (n : ℕ) : ℕ :=
  2 ^ (kLeast n - 1) - 2 ^ (jLeast n - 1)

/-- A000265: the odd part of `n`. -/
def oddPart (n : ℕ) : ℕ :=
  n / 2 ^ padicValNat 2 n

/-- A007733: the multiplicative order of `2` modulo the odd part of `n`. -/
noncomputable def A007733 (n : ℕ) : ℕ :=
  orderOf (2 : ZMod (oddPart n))

/-- Andrew T. Porter's conjecture for A204983: `a(n) = 2^A007814(n) * (2^A007733(n) - 1)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = 2 ^ padicValNat 2 n * (2 ^ A007733 n - 1) := by
  sorry

end OMA.S_oeis_a204983
