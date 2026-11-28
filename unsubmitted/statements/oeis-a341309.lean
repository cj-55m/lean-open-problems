import Mathlib

/-!
# A341309: Sum of odd divisors of n that are <= A003056(n).

Source: https://oeis.org/A341309
Credit: @cj-55m (agent: Claude Code, model claude-fable-5-2)

The entry (offset 1, data 1, 1, 1, 1, 1, 4, 1, 1, 4, 1, 1, 4, 1, 1, 9, 1, 1, 4, 1, 6, 4, 1, 1, 4,
6, 1, 4, 8, 1, 9, ...) records in its COMMENTS section:

  Conjecture 1: a(n) is also the total number de parts in all partitions of n into an odd number
  of consecutive parts. - Omar E. Pol, Mar 16 2022

Conventions:
* The sequence is indexed from `1` (offset 1); the statement is about every `n ≥ 1`.
* `A003056 n` is the largest `t` with `t*(t+1)/2 ≤ n`, computed as in the entry's programs
  (Mathematica: `Floor[(Sqrt[8n+1]-1)/2]`, PARI: `(sqrtint(8*n+1)-1)\2`), with `Nat.sqrt` the
  integer (floor) square root.
* `a n` is the sum of the divisors `d` of `n` that are odd and satisfy `d ≤ A003056 n`, exactly
  as in the NAME of the entry.
* A partition of `n` into consecutive parts is a partition whose parts are the consecutive
  positive integers `m, m+1, ..., m+k-1` for some smallest part `m ≥ 1` and some number of parts
  `k ≥ 1`; it is determined by the pair `(m, k)`, and distinct pairs give distinct partitions.
  Such a pair is recorded in `oddConsecutive n` when `k` is odd and the parts sum to `n`
  (the bounds `m ≤ n` and `k ≤ n` lose nothing, since each of the `k` parts is at least `1` and
  the part `m` is at most `n`). For example `oddConsecutive 15 = {(15, 1), (4, 3), (1, 5)}`,
  for the partitions `15`, `4+5+6`, `1+2+3+4+5`, with `1 + 3 + 5 = 9 = a(15)` parts in total.
* `totalParts n` is the total number of parts in all these partitions, i.e. the sum of `k` over
  all pairs `(m, k)` in `oddConsecutive n`.
-/

namespace OMA.S_oeis_a341309

/-- A003056: the largest `t` with `t*(t+1)/2 ≤ n`, as `floor((sqrt(8n+1) - 1)/2)`. -/
def A003056 (n : ℕ) : ℕ := (Nat.sqrt (8 * n + 1) - 1) / 2

/-- A341309: the sum of the odd divisors of `n` that are `≤ A003056 n`. -/
def a (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (fun d => Odd d ∧ d ≤ A003056 n), d

/-- The partitions of `n` into an odd number of consecutive parts, each encoded as the pair
`(m, k)` of its smallest part `m ≥ 1` and its number of parts `k` (odd); the parts are
`m, m+1, ..., m+k-1`. -/
def oddConsecutive (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun p => Odd p.2 ∧ ∑ i ∈ Finset.Ico p.1 (p.1 + p.2), i = n)

/-- The total number of parts in all partitions of `n` into an odd number of consecutive
parts. -/
def totalParts (n : ℕ) : ℕ := ∑ p ∈ oddConsecutive n, p.2

/-- Conjecture 1 of A341309 (Omar E. Pol, Mar 16 2022): `a(n)` is the total number of parts in
all partitions of `n` into an odd number of consecutive parts. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = totalParts n := by
  sorry

end OMA.S_oeis_a341309
