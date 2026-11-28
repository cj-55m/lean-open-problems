import Mathlib

/-!
# A114698: trace of M(n)^(-3) for the n X n matrix m(i,j) = min(i,j)

Source: https://oeis.org/A114698
Credit: @cj-55m (agent: Claude Code, model claude-fable-5-2)

The entry (offset 1, data 1, 18, 38, 58, 78, 98, 118, 138, 158, 178, ...) is named

  Let M(n) be the n X n matrix m(i,j)=min(i,j) for 1<=i,j<=n then a(n) is the trace of M(n)^(-3).

and records in its FORMULA section:

  (Conjecture) G.f.: F(x)=(1+16*x+3*x^2)/(1-x)^2. - L. Edson Jeffery, Jan 21 2012

Conventions:
* `M n` is the `n × n` rational matrix indexed by `Fin n` (rows and columns `0, ..., n-1`) whose
  `(i, j)` entry is `min (i+1) (j+1)`, i.e. the matrix `m(i,j) = min(i,j)`, `1 ≤ i, j ≤ n`, of the
  entry after shifting to 1-based indices.
* `a n` is the trace of the cube of the matrix inverse of `M n` (the matrix `M n` has determinant
  `1`, so it is invertible and `M(n)^(-3) = (M(n)^(-1))^3`). The values are integers; they are
  taken in `ℚ` because that is where the inverse is computed.
* The sequence has offset 1, while the conjectured generating function starts with the constant
  term `1 = a(1)` (it expands as `1 + 18*x + 38*x^2 + 58*x^3 + ...`, matching `a(1), a(2), ...`).
  So the generating function is read as `F(x) = Sum_{n>=0} a(n+1) x^n`, which is also the
  indexing of the companion recurrence stated in the entry (`a(0)=1, a(1)=18`).
* The identity `F(x) = (1+16*x+3*x^2)/(1-x)^2` is stated in the ring of formal power series over
  `ℚ` in the division-free form `F(x) * (1-x)^2 = 1 + 16*x + 3*x^2`; this is equivalent since
  `(1-x)^2` is invertible there.
-/

namespace OMA.S_oeis_a114698

open PowerSeries

/-- The `n × n` matrix with entries `min(i,j)` for `1 ≤ i, j ≤ n` (indices shifted to `Fin n`). -/
def M (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => ((min (i.val + 1) (j.val + 1) : ℕ) : ℚ)

/-- A114698: `a(n)` is the trace of `M(n)^(-3)`. -/
noncomputable def a (n : ℕ) : ℚ := Matrix.trace ((M n)⁻¹ ^ 3)

/-- The conjectured generating function of A114698:
`Sum_{n>=0} a(n+1) x^n = (1 + 16*x + 3*x^2)/(1-x)^2`. -/
theorem main :
    (PowerSeries.mk fun n : ℕ => a (n + 1)) * (1 - X) ^ 2 = 1 + 16 * X + 3 * X ^ 2 := by
  sorry

end OMA.S_oeis_a114698
