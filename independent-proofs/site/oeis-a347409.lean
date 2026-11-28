import OMAStatements.S_oeis_a347409
import Mathlib

/-!
OEIS A347409 (longest run of halvings in the Collatz trajectory of n): every k >= 4 occurs
for infinitely many n.

Proof idea: walk backwards from 1. Call (x, s) good if x is odd, x > 1, 3 does not divide x,
s is the trace of x, s starts with an odd step, and the longest halving run of s is exactly k.
Step: for a good x choose j in 1..4 (by x mod 9) with 2^j * x = 4 or 7 mod 9; then
y = (2^j * x - 1) / 3 is odd, > 1, not divisible by 3, and its trace is one odd step, j halvings,
then the trace of x, so the longest run is max j k = k and the trace is strictly longer.
Seed: choose u in {1, 5, 13, 11} by k mod 6 with 2^k * u = 4 or 7 mod 9; the traces of these u
have longest run at most 4, so y = (2^k * u - 1) / 3 is good with longest run exactly k.
Infinitude: traces are unique and good traces get arbitrarily long, so the set of n cannot
be finite.
-/

namespace OMA.Work

open OMA.S_oeis_a347409

/-- Backward-walk invariant: x odd, > 1, not a multiple of 3, with a finite trace whose
leading halving run is 0 and whose longest halving run is exactly k. -/
def Good (k x : ℕ) (s : List Bool) : Prop :=
  x % 2 = 1 ∧ 1 < x ∧ x % 3 ≠ 0 ∧ Trace x s ∧ (runStats s).1 = 0 ∧ (runStats s).2 = k

/-! Group A : Trace bookkeeping -/

/-- Helper: halving step with the quotient named explicitly. -/
lemma trace_half' {n m : ℕ} {s : List Bool} (hn : 1 < n) (hm : n = 2 * m)
    (h : Trace m s) : Trace n (true :: s) := by
  have h2 : n / 2 = m := by omega
  exact Trace.half hn (by omega) (h2 ▸ h)

/-- Helper: odd step with the image named explicitly. -/
lemma trace_triple' {n m : ℕ} {s : List Bool} (hn : 1 < n) (ho : n % 2 = 1)
    (hm : 3 * n + 1 = m) (h : Trace m s) : Trace n (false :: s) :=
  Trace.triple hn ho (hm ▸ h)

/-- A1. A number with a trace is positive. -/
lemma trace_pos {n : ℕ} {s : List Bool} (h : Trace n s) : 1 ≤ n := by
  cases h <;> omega

/-- A2 (F4). Traces are unique. -/
lemma trace_det {n : ℕ} {s s' : List Bool} (h : Trace n s) (h' : Trace n s') : s = s' := by
  induction h generalizing s' with
  | stop =>
    cases h' with
    | stop => rfl
    | half hn he next => omega
    | triple hn ho next => omega
  | half hn he next ih =>
    cases h' with
    | stop => omega
    | half hn' he' next' => rw [ih next']
    | triple hn' ho' next' => omega
  | triple hn ho next ih =>
    cases h' with
    | stop => omega
    | half hn' he' next' => omega
    | triple hn' ho' next' => rw [ih next']

/-- A3 (F1). Prepending j halvings. No parity hypothesis on x is needed (x = 1 allowed). -/
lemma trace_pow {x : ℕ} {s : List Bool} (h : Trace x s) (j : ℕ) :
    Trace (2 ^ j * x) (List.replicate j true ++ s) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have hx := trace_pos h
    have hp : 1 ≤ 2 ^ j * x := trace_pos ih
    have he : 2 ^ (j + 1) * x = 2 * (2 ^ j * x) := by ring
    rw [List.replicate_succ, List.cons_append]
    exact trace_half' (by omega) he ih

/-- A4 (F2). One backward odd step followed by j halvings. -/
lemma trace_back {x y j : ℕ} {s : List Bool} (hy : 1 < y) (hodd : y % 2 = 1)
    (hxy : 3 * y + 1 = 2 ^ j * x) (h : Trace x s) :
    Trace y (false :: (List.replicate j true ++ s)) :=
  trace_triple' hy hodd hxy (trace_pow h j)

/-- A5. Concrete traces of the four seed multipliers 1, 5, 13, 11. -/
lemma trace_small :
    Trace 1 [] ∧ Trace 5 [false, true, true, true, true] ∧
    Trace 13 [false, true, true, true, false, true, true, true, true] ∧
    Trace 11 [false, true, false, true, true, false, true, true, true,
      false, true, true, true, true] := by
  have t1 : Trace 1 [] := Trace.stop
  have t2 : Trace 2 [true] := trace_half' (by norm_num) (by norm_num) t1
  have t4 : Trace 4 [true, true] := trace_half' (by norm_num) (by norm_num) t2
  have t8 : Trace 8 [true, true, true] := trace_half' (by norm_num) (by norm_num) t4
  have t16 : Trace 16 [true, true, true, true] :=
    trace_half' (by norm_num) (by norm_num) t8
  have t5 : Trace 5 [false, true, true, true, true] :=
    trace_triple' (by norm_num) (by norm_num) (by norm_num) t16
  have t10 := trace_half' (n := 10) (by norm_num) (by norm_num) t5
  have t20 := trace_half' (n := 20) (by norm_num) (by norm_num) t10
  have t40 := trace_half' (n := 40) (by norm_num) (by norm_num) t20
  have t13 := trace_triple' (n := 13) (by norm_num) (by norm_num) (by norm_num) t40
  have t26 := trace_half' (n := 26) (by norm_num) (by norm_num) t13
  have t52 := trace_half' (n := 52) (by norm_num) (by norm_num) t26
  have t17 := trace_triple' (n := 17) (by norm_num) (by norm_num) (by norm_num) t52
  have t34 := trace_half' (n := 34) (by norm_num) (by norm_num) t17
  have t11 := trace_triple' (n := 11) (by norm_num) (by norm_num) (by norm_num) t34
  exact ⟨t1, t5, t13, t11⟩

/-! Group B : runStats and arithmetic -/

/-- B1 (F3). Stats after prepending j halvings to a list with leading run 0. -/
lemma runStats_replicate (s : List Bool) (h0 : (runStats s).1 = 0) (j : ℕ) :
    runStats (List.replicate j true ++ s) = (j, max j (runStats s).2) := by
  induction j with
  | zero =>
    rw [List.replicate_zero, List.nil_append]
    apply Prod.ext
    · exact h0
    · simp
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append]
    simp only [runStats]
    rw [ih]
    apply Prod.ext
    · rfl
    · simp only [Nat.max_def]
      split_ifs <;> omega

/-- B2 (F3'). Stats after one backward odd step followed by j halvings. -/
lemma runStats_back (s : List Bool) (h0 : (runStats s).1 = 0) (j : ℕ) :
    runStats (false :: (List.replicate j true ++ s)) = (0, max j (runStats s).2) := by
  simp only [runStats]
  rw [runStats_replicate s h0 j]

/-- B3. Choice of the number of halvings by x mod 9. -/
lemma exists_j (x : ℕ) (h3 : x % 3 ≠ 0) :
    ∃ j, 1 ≤ j ∧ j ≤ 4 ∧ ((2 ^ j * x) % 9 = 4 ∨ (2 ^ j * x) % 9 = 7) := by
  have h : x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
  rcases h with h | h | h | h | h | h
  · refine ⟨2, by norm_num, by norm_num, ?_⟩
    norm_num
    omega
  · refine ⟨1, by norm_num, by norm_num, ?_⟩
    norm_num
    omega
  · refine ⟨2, by norm_num, by norm_num, ?_⟩
    norm_num
    omega
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    norm_num
    omega
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    norm_num
    omega
  · refine ⟨1, by norm_num, by norm_num, ?_⟩
    norm_num
    omega

/-- B4. Solving 3y+1 = m for even m ≡ 4, 7 (mod 9), m ≥ 10. -/
lemma back_arith (m : ℕ) (he : m % 2 = 0) (h9 : m % 9 = 4 ∨ m % 9 = 7) (hm : 10 ≤ m) :
    ∃ y, 3 * y + 1 = m ∧ y % 2 = 1 ∧ 1 < y ∧ y % 3 ≠ 0 := by
  refine ⟨(m - 1) / 3, ?_, ?_, ?_, ?_⟩ <;> omega

/-- B5. 2^k mod 9 has period 6. -/
lemma pow_mod9 (k : ℕ) : 2 ^ k % 9 = 2 ^ (k % 6) % 9 := by
  conv_lhs => rw [← Nat.div_add_mod k 6]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- B6. Seed multiplier table by k mod 6 (u = 13, 11, 1, 5, 1, 5). -/
lemma seed_mult (k : ℕ) :
    ∃ u, (u = 1 ∨ u = 5 ∨ u = 13 ∨ u = 11) ∧
      ((2 ^ k * u) % 9 = 4 ∨ (2 ^ k * u) % 9 = 7) := by
  have h6 : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have hp := pow_mod9 k
  have key : ∀ u : ℕ, (2 ^ k * u) % 9 = (2 ^ (k % 6) % 9 * (u % 9)) % 9 := by
    intro u
    rw [Nat.mul_mod, hp]
  generalize k % 6 = r at h6 key
  interval_cases r
  · exact ⟨13, by norm_num, by rw [key]; norm_num⟩
  · exact ⟨11, by norm_num, by rw [key]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [key]; norm_num⟩
  · exact ⟨5, by norm_num, by rw [key]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [key]; norm_num⟩
  · exact ⟨5, by norm_num, by rw [key]; norm_num⟩

/-! Group C : assembly (PROVED by prover3) -/

/-- C1. Generic backward step (used with j ≤ 4 ≤ k in `step`, and with j = k,
u ∈ {1, 5, 13, 11} in `seed`): y = (2^j * u - 1) / 3 from `back_arith`, trace from
`trace_back`, stats from `runStats_back`. u need not be odd. -/
lemma back_step {u j : ℕ} {s : List Bool} (hu : Trace u s) (h0 : (runStats s).1 = 0)
    (hj : 1 ≤ j) (h9 : (2 ^ j * u) % 9 = 4 ∨ (2 ^ j * u) % 9 = 7) (hm : 10 ≤ 2 ^ j * u) :
    ∃ y, Good (max j (runStats s).2) y (false :: (List.replicate j true ++ s)) := by
  have he : (2 ^ j * u) % 2 = 0 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have : 2 ^ (1 + i) * u = 2 * (2 ^ i * u) := by ring
    rw [this]
    exact Nat.mul_mod_right 2 _
  obtain ⟨y, hy, hodd, h1, h3⟩ := back_arith _ he h9 hm
  refine ⟨y, hodd, h1, h3, trace_back h1 hodd hy hu, ?_, ?_⟩
  · rw [runStats_back s h0]
  · rw [runStats_back s h0]

/-- C2. Step lemma. -/
lemma step {k x : ℕ} {s : List Bool} (hk : 4 ≤ k) (h : Good k x s) :
    ∃ y s', Good k y s' ∧ s.length < s'.length := by
  obtain ⟨hodd, h1, h3, ht, h0, hmax⟩ := h
  have hx : 5 ≤ x := by omega
  obtain ⟨j, hj1, hj4, h9⟩ := exists_j x h3
  have h2 : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
  have hm : 10 ≤ 2 ^ j * x := by
    calc 10 = 2 * 5 := by norm_num
      _ ≤ 2 ^ j * x := Nat.mul_le_mul h2 hx
  obtain ⟨y, hg⟩ := back_step ht h0 hj1 h9 hm
  have hmx : max j (runStats s).2 = k := by
    rw [hmax]
    exact Nat.max_eq_right (le_trans hj4 hk)
  rw [hmx] at hg
  refine ⟨y, _, hg, ?_⟩
  simp only [List.length_cons, List.length_append, List.length_replicate]
  omega

/-- Helper for the seed: a traced multiplier u with leading run 0 and longest run ≤ 4. -/
lemma seed_aux {k u : ℕ} {s : List Bool} (hk : 4 ≤ k) (hu : Trace u s)
    (h0 : (runStats s).1 = 0) (h4 : (runStats s).2 ≤ 4)
    (h9 : (2 ^ k * u) % 9 = 4 ∨ (2 ^ k * u) % 9 = 7) : ∃ y s, Good k y s := by
  have h16 : 16 ≤ 2 ^ k := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hu1 : 1 ≤ u := trace_pos hu
  have hm : 10 ≤ 2 ^ k * u := by
    calc 10 ≤ 16 * 1 := by norm_num
      _ ≤ 2 ^ k * u := Nat.mul_le_mul h16 hu1
  obtain ⟨y, hg⟩ := back_step hu h0 (le_trans (by norm_num) hk) h9 hm
  have hmx : max k (runStats s).2 = k := Nat.max_eq_left (le_trans h4 hk)
  rw [hmx] at hg
  exact ⟨y, _, hg⟩

/-- C3. Seed lemma. -/
lemma seed {k : ℕ} (hk : 4 ≤ k) : ∃ y s, Good k y s := by
  obtain ⟨u, hu, h9⟩ := seed_mult k
  obtain ⟨t1, t5, t13, t11⟩ := trace_small
  rcases hu with rfl | rfl | rfl | rfl
  · exact seed_aux hk t1 (by decide) (by decide) h9
  · exact seed_aux hk t5 (by decide) (by decide) h9
  · exact seed_aux hk t13 (by decide) (by decide) h9
  · exact seed_aux hk t11 (by decide) (by decide) h9

/-- C4. Arbitrarily long good traces. -/
lemma good_long {k : ℕ} (hk : 4 ≤ k) (L : ℕ) : ∃ y s, Good k y s ∧ L ≤ s.length := by
  induction L with
  | zero =>
    obtain ⟨y, s, hg⟩ := seed hk
    exact ⟨y, s, hg, Nat.zero_le _⟩
  | succ L ih =>
    obtain ⟨y, s, hg, hL⟩ := ih
    obtain ⟨y', s', hg', hlt⟩ := step hk hg
    exact ⟨y', s', hg', by omega⟩

/-- C5. A deterministic relation with arbitrarily long witnesses has infinite domain. -/
lemma infinite_of_long (P : ℕ → List Bool → Prop)
    (hdet : ∀ n s s', P n s → P n s' → s = s')
    (hlong : ∀ L : ℕ, ∃ n s, P n s ∧ L ≤ s.length) :
    Set.Infinite {n : ℕ | ∃ s : List Bool, P n s} := by
  classical
  intro hfin
  let f : ℕ → ℕ := fun n => if h : ∃ s, P n s then h.choose.length else 0
  obtain ⟨B, hB⟩ := (hfin.image f).bddAbove
  obtain ⟨n, s, hP, hL⟩ := hlong (B + 1)
  have hex : ∃ s, P n s := ⟨s, hP⟩
  have hfn : f n ≤ B := hB ⟨n, hex, rfl⟩
  have hfe : f n = hex.choose.length := dif_pos hex
  have hs : hex.choose = s := hdet n _ _ hex.choose_spec hP
  rw [hfe, hs] at hfn
  omega

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_oeis_a347409.main := by
  intro k hk
  apply OMA.Work.infinite_of_long (fun n s => OMA.S_oeis_a347409.Trace n s ∧
    (OMA.S_oeis_a347409.runStats s).2 = k)
  · intro n s s' h h'
    exact OMA.Work.trace_det h.1 h'.1
  · intro L
    obtain ⟨y, s, hg, hL⟩ := OMA.Work.good_long hk L
    exact ⟨y, s, ⟨hg.2.2.2.1, hg.2.2.2.2.2⟩, hL⟩
