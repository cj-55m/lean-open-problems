import OMAStatements.S_oeis_a097602
import Mathlib

namespace OMA.A097602

open OMA.S_oeis_a097602

/-- number of squares among a(1..n) -/
def s (a : ℕ → ℕ) (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter fun i => IsSquare (a i)).card

lemma s_succ (a : ℕ → ℕ) (n : ℕ) :
    s a (n + 1) = s a n + if IsSquare (a (n + 1)) then 1 else 0 := by
  have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp; omega
  unfold s
  rw [hI, Finset.filter_insert]
  split_ifs with hq
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma between {k m : ℕ} (h1 : k ^ 2 < m ^ 2) (h2 : m ^ 2 < (k + 1) ^ 2) : False := by
  rcases Nat.lt_or_ge k m with h | h
  · have := Nat.pow_le_pow_left (show k + 1 ≤ m from h) 2
    omega
  · have := Nat.pow_le_pow_left h 2
    omega

lemma recS {a : ℕ → ℕ} (h : IsA097602 a) (n m : ℕ) {v c : ℕ} (hm : m = n + 1) (hn : 1 ≤ n)
    (ha : a n = v) (hs : s a n = c) : a m = v + c := by
  subst hm
  rw [h.2 n hn, ha]
  exact congrArg _ hs

lemma sSq {a : ℕ → ℕ} (n m : ℕ) {c : ℕ} (r : ℕ) (hm : m = n + 1) (hs : s a n = c)
    (hq : a m = r ^ 2) : s a m = c + 1 := by
  subst hm
  rw [s_succ, hs, if_pos ⟨r, by rw [hq]; ring⟩]

lemma sNs {a : ℕ → ℕ} (n m : ℕ) {c : ℕ} (k : ℕ) (hm : m = n + 1) (hs : s a n = c)
    (h1 : k ^ 2 < a m) (h2 : a m < (k + 1) ^ 2) : s a m = c := by
  subst hm
  rw [s_succ, hs, if_neg, add_zero]
  rintro ⟨r, hr⟩
  have e : r * r = r ^ 2 := by ring
  rw [hr, e] at h1 h2
  exact between h1 h2

/-- local description of a term: a good square, or strictly between consecutive squares -/
def P (a : ℕ → ℕ) (n : ℕ) : Prop :=
  (∃ m, 0 < m % 3 ∧ a n = m ^ 2) ∨ (∃ k, k ^ 2 < a n ∧ a n < (k + 1) ^ 2)

set_option maxHeartbeats 1000000 in
lemma block {a : ℕ → ℕ} (h : IsA097602 a) (j : ℕ) (h1 : a (9 * j + 1) = (3 * j + 1) ^ 2)
    (h0 : s a (9 * j) = 2 * j) :
    a (9 * j + 4) = (3 * j + 2) ^ 2 ∧ a (9 * j + 10) = (3 * j + 4) ^ 2 ∧
    s a (9 * j + 9) = 2 * j + 2 ∧ ∀ i, i < 9 → P a (9 * j + 1 + i) := by
  have s1 : s a (9 * j + 1) = 2 * j + 1 := sSq (9 * j) (9 * j + 1) (3 * j + 1) (by omega) h0 h1
  have a2 : a (9 * j + 2) = (3 * j + 1) ^ 2 + (2 * j + 1) :=
    recS h (9 * j + 1) (9 * j + 2) (by omega) (by omega) h1 s1
  have b2 : (3 * j + 1) ^ 2 < a (9 * j + 2) ∧ a (9 * j + 2) < (3 * j + 1 + 1) ^ 2 := by
    rw [a2]; constructor <;> linarith
  have s2 : s a (9 * j + 2) = 2 * j + 1 := sNs (9 * j + 1) (9 * j + 2) (3 * j + 1) (by omega) s1 b2.1 b2.2
  have a3 : a (9 * j + 3) = (3 * j + 1) ^ 2 + (2 * j + 1) + (2 * j + 1) :=
    recS h (9 * j + 2) (9 * j + 3) (by omega) (by omega) a2 s2
  have b3 : (3 * j + 1) ^ 2 < a (9 * j + 3) ∧ a (9 * j + 3) < (3 * j + 1 + 1) ^ 2 := by
    rw [a3]; constructor <;> linarith
  have s3 : s a (9 * j + 3) = 2 * j + 1 := sNs (9 * j + 2) (9 * j + 3) (3 * j + 1) (by omega) s2 b3.1 b3.2
  have a4 : a (9 * j + 4) = (3 * j + 2) ^ 2 := by
    rw [recS h (9 * j + 3) (9 * j + 4) (by omega) (by omega) a3 s3]; ring
  have s4 : s a (9 * j + 4) = 2 * j + 1 + 1 := sSq (9 * j + 3) (9 * j + 4) (3 * j + 2) (by omega) s3 a4
  have a5 : a (9 * j + 5) = (3 * j + 2) ^ 2 + (2 * j + 1 + 1) :=
    recS h (9 * j + 4) (9 * j + 5) (by omega) (by omega) a4 s4
  have b5 : (3 * j + 2) ^ 2 < a (9 * j + 5) ∧ a (9 * j + 5) < (3 * j + 2 + 1) ^ 2 := by
    rw [a5]; constructor <;> linarith
  have s5 : s a (9 * j + 5) = 2 * j + 1 + 1 := sNs (9 * j + 4) (9 * j + 5) (3 * j + 2) (by omega) s4 b5.1 b5.2
  have a6 : a (9 * j + 6) = (3 * j + 2) ^ 2 + (2 * j + 1 + 1) + (2 * j + 1 + 1) :=
    recS h (9 * j + 5) (9 * j + 6) (by omega) (by omega) a5 s5
  have b6 : (3 * j + 2) ^ 2 < a (9 * j + 6) ∧ a (9 * j + 6) < (3 * j + 2 + 1) ^ 2 := by
    rw [a6]; constructor <;> linarith
  have s6 : s a (9 * j + 6) = 2 * j + 1 + 1 := sNs (9 * j + 5) (9 * j + 6) (3 * j + 2) (by omega) s5 b6.1 b6.2
  have a7 : a (9 * j + 7) = (3 * j + 2) ^ 2 + (2 * j + 1 + 1) + (2 * j + 1 + 1) + (2 * j + 1 + 1) :=
    recS h (9 * j + 6) (9 * j + 7) (by omega) (by omega) a6 s6
  have b7 : (3 * j + 3) ^ 2 < a (9 * j + 7) ∧ a (9 * j + 7) < (3 * j + 3 + 1) ^ 2 := by
    rw [a7]; constructor <;> linarith
  have s7 : s a (9 * j + 7) = 2 * j + 1 + 1 := sNs (9 * j + 6) (9 * j + 7) (3 * j + 3) (by omega) s6 b7.1 b7.2
  have a8 : a (9 * j + 8) = (3 * j + 2) ^ 2 + (2 * j + 1 + 1) + (2 * j + 1 + 1) + (2 * j + 1 + 1)
      + (2 * j + 1 + 1) :=
    recS h (9 * j + 7) (9 * j + 8) (by omega) (by omega) a7 s7
  have b8 : (3 * j + 3) ^ 2 < a (9 * j + 8) ∧ a (9 * j + 8) < (3 * j + 3 + 1) ^ 2 := by
    rw [a8]; constructor <;> linarith
  have s8 : s a (9 * j + 8) = 2 * j + 1 + 1 := sNs (9 * j + 7) (9 * j + 8) (3 * j + 3) (by omega) s7 b8.1 b8.2
  have a9 : a (9 * j + 9) = (3 * j + 2) ^ 2 + (2 * j + 1 + 1) + (2 * j + 1 + 1) + (2 * j + 1 + 1)
      + (2 * j + 1 + 1) + (2 * j + 1 + 1) :=
    recS h (9 * j + 8) (9 * j + 9) (by omega) (by omega) a8 s8
  have b9 : (3 * j + 3) ^ 2 < a (9 * j + 9) ∧ a (9 * j + 9) < (3 * j + 3 + 1) ^ 2 := by
    rw [a9]; constructor <;> linarith
  have s9 : s a (9 * j + 9) = 2 * j + 1 + 1 := sNs (9 * j + 8) (9 * j + 9) (3 * j + 3) (by omega) s8 b9.1 b9.2
  have a10 : a (9 * j + 10) = (3 * j + 4) ^ 2 := by
    rw [recS h (9 * j + 9) (9 * j + 10) (by omega) (by omega) a9 s9]; ring
  refine ⟨a4, a10, s9, ?_⟩
  intro i hi
  interval_cases i
  · exact Or.inl ⟨3 * j + 1, by omega, h1⟩
  · exact Or.inr ⟨_, b2⟩
  · exact Or.inr ⟨_, b3⟩
  · exact Or.inl ⟨3 * j + 2, by omega, a4⟩
  · exact Or.inr ⟨_, b5⟩
  · exact Or.inr ⟨_, b6⟩
  · exact Or.inr ⟨_, b7⟩
  · exact Or.inr ⟨_, b8⟩
  · exact Or.inr ⟨_, b9⟩

lemma inv {a : ℕ → ℕ} (h : IsA097602 a) (j : ℕ) :
    a (9 * j + 1) = (3 * j + 1) ^ 2 ∧ s a (9 * j) = 2 * j := by
  induction j with
  | zero => exact ⟨by simpa using h.1, by simp [s]⟩
  | succ j ih =>
    obtain ⟨-, h10, h9, -⟩ := block h j ih.1 ih.2
    refine ⟨?_, ?_⟩
    · have e : 9 * (j + 1) + 1 = 9 * j + 10 := by ring
      rw [e, h10]; ring
    · have e : 9 * (j + 1) = 9 * j + 9 := by ring
      rw [e, h9]; ring

end OMA.A097602

open OMA.A097602 in
theorem OMA.solution : type_of% @OMA.S_oeis_a097602.main := by
  intro a h m
  constructor
  · rintro ⟨n, hn, hnm⟩
    obtain ⟨j, i, hi, rfl⟩ : ∃ j i, i < 9 ∧ n = 9 * j + 1 + i :=
      ⟨(n - 1) / 9, (n - 1) % 9, Nat.mod_lt _ (by norm_num), by omega⟩
    obtain ⟨h1, h0⟩ := inv h j
    rcases (block h j h1 h0).2.2.2 i hi with ⟨m', hm', e⟩ | ⟨k, k1, k2⟩
    · rw [hnm] at e
      have : m = m' := Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) e
      rw [this]; exact hm'
    · rw [hnm] at k1 k2
      exact (between k1 k2).elim
  · intro hm
    obtain ⟨h1, h0⟩ := inv h (m / 3)
    have h4 := (block h (m / 3) h1 h0).1
    have : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases this with r | r
    · refine ⟨9 * (m / 3) + 1, by omega, ?_⟩
      rw [h1]; congr 1; omega
    · refine ⟨9 * (m / 3) + 4, by omega, ?_⟩
      rw [h4]; congr 1; omega
