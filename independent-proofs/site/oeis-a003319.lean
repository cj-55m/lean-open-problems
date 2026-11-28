import OMAStatements.S_oeis_a003319
import Mathlib

open Nat Finset OMA.S_oeis_a003319

namespace OMA.A003319

/-- Forward array: weighted number of walks from state 0 to state k in m steps. -/
def D : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | m + 1, j => (if j = 0 then 0 else (j + 1) * D m (j - 1)) +
      ∑ k ∈ Finset.range (m + 1), if j ≤ k then D m k else 0

lemma D_eq_zero : ∀ m k, m < k → D m k = 0 := by
  intro m
  induction m with
  | zero => intro k hk; simp [D]; omega
  | succ m ih =>
    intro k hk
    rw [D, if_neg (by omega), ih (k - 1) (by omega)]
    simp only [mul_zero, zero_add]
    apply Finset.sum_eq_zero
    intro g hg
    rw [Finset.mem_range] at hg
    rw [if_neg (by omega)]

lemma D_succ (m j B : ℕ) (hB : m + 1 ≤ B) : D (m + 1) j =
    (if j = 0 then 0 else (j + 1) * D m (j - 1)) +
      ∑ k ∈ Finset.range B, if j ≤ k then D m k else 0 := by
  rw [D]
  congr 1
  apply Finset.sum_subset
  · intro x; simp only [Finset.mem_range]; omega
  · intro x hx hx'
    simp only [Finset.mem_range] at hx hx'
    rw [D_eq_zero m x (by omega)]; simp

lemma duality : ∀ n m, ∑ k ∈ range (m + 1), D m k * A n k =
    ∑ k ∈ range (m + n + 1), D (m + n) k := by
  intro n
  induction n with
  | zero => intro m; simp [A]
  | succ n ih =>
    intro m
    have h := ih (m + 1)
    rw [show m + (n + 1) = m + 1 + n by ring, ← h]
    have e1 : ∑ j ∈ range (m + 1 + 1), (if j = 0 then 0 else (j + 1) * D m (j - 1)) * A n j =
        ∑ k ∈ range (m + 1), D m k * ((k + 2) * A n (k + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [if_true, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      rw [if_neg (by omega), Nat.add_sub_cancel]
      ring
    have e2 : ∑ j ∈ range (m + 1 + 1),
        (∑ k ∈ range (m + 1), if j ≤ k then D m k else 0) * A n j =
        ∑ k ∈ range (m + 1), D m k * ∑ j ∈ range (k + 1), A n j := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext j; simp only [mem_filter, mem_range]; omega
    have e3 : ∀ j, D (m + 1) j * A n j =
        (if j = 0 then 0 else (j + 1) * D m (j - 1)) * A n j +
        (∑ k ∈ range (m + 1), if j ≤ k then D m k else 0) * A n j := fun j => by
      rw [D, add_mul]
    simp_rw [e3]
    rw [Finset.sum_add_distrib, e1, e2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [A, mul_add]

lemma conv : ∀ M k, k ≤ M → ∑ i ∈ range (M + 1), D i k * (M - i)! = (M + 1)! := by
  intro M
  induction M with
  | zero => intro k hk; obtain rfl : k = 0 := by omega
            simp [D]
  | succ M ih =>
    intro k hk
    rw [Finset.sum_range_succ']
    have step : ∀ i ∈ range (M + 1), D (i + 1) k * (M + 1 - (i + 1))! =
        (if k = 0 then 0 else (k + 1) * (D i (k - 1) * (M - i)!)) +
        ∑ g ∈ range (M + 1), if k ≤ g then D i g * (M - i)! else 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [D_succ i k (M + 1) (by omega), Nat.add_sub_add_right, add_mul, Finset.sum_mul]
      congr 1
      · split_ifs <;> ring
      · apply Finset.sum_congr rfl
        intro g _
        split_ifs <;> simp
    rw [Finset.sum_congr rfl step, Finset.sum_add_distrib, Finset.sum_comm]
    have h2 : ∀ g ∈ range (M + 1),
        ∑ i ∈ range (M + 1), (if k ≤ g then D i g * (M - i)! else 0) =
        if k ≤ g then (M + 1)! else 0 := by
      intro g hg
      rw [Finset.mem_range] at hg
      split_ifs with h
      · exact ih g (by omega)
      · simp
    have hs : ∑ g ∈ range (M + 1), (if k ≤ g then (M + 1)! else 0) = (M + 1 - k) * (M + 1)! := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      have : filter (fun g => k ≤ g) (range (M + 1)) = Finset.Ico k (M + 1) := by
        ext g; simp only [mem_filter, mem_range, Finset.mem_Ico]; omega
      rw [this, Nat.card_Ico]
    rw [Finset.sum_congr rfl h2, hs, Nat.factorial_succ (M + 1), Nat.sub_zero]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [if_true, Finset.sum_const_zero, D, Nat.sub_zero]
      ring
    · have h1 := ih (k - 1) (by omega)
      have hk' : k ≠ 0 := by omega
      simp only [if_neg hk']
      rw [← Finset.mul_sum, h1]
      have hD : D 0 k = 0 := by simp [D, hk']
      rw [hD]
      have e : k + 1 + (M + 1 - k) = M + 1 + 1 := by omega
      rw [← e]
      ring

lemma conv_total (M : ℕ) :
    ∑ i ∈ range (M + 1), A i 0 * (M - i)! = (M + 1) * (M + 1)! := by
  have hA : ∀ i ∈ range (M + 1),
      A i 0 * (M - i)! = ∑ k ∈ range (M + 1), D i k * (M - i)! := by
    intro i hi
    rw [mem_range] at hi
    have h := duality i 0
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, D, if_true, one_mul] at h
    rw [h, Finset.sum_mul]
    apply Finset.sum_subset
    · intro x; simp only [Finset.mem_range]; omega
    · intro x hx hx'
      simp only [Finset.mem_range] at hx hx'
      rw [D_eq_zero i x (by omega)]; simp
  rw [sum_congr rfl hA, sum_comm,
    sum_congr rfl (fun k hk => conv M k (by rw [mem_range] at hk; omega))]
  simp

lemma key (a' : ℕ → ℕ)
    (h : ∀ M, ∑ i ∈ range (M + 1), a' i * (M - i)! = (M + 1) * (M + 1)!) :
    ∀ M, a' M = A M 0 := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    have h1 := h M
    have h2 := conv_total M
    rw [sum_range_succ] at h1 h2
    have h3 : ∑ i ∈ range M, a' i * (M - i)! = ∑ i ∈ range M, A i 0 * (M - i)! :=
      sum_congr rfl (fun i hi => by rw [ih i (mem_range.mp hi)])
    rw [h3] at h1
    rw [Nat.sub_self, Nat.factorial_zero, mul_one] at h1 h2
    linarith

/-- The prefix `{0, …, j-1}` is invariant under `σ`. -/
def Inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : ℕ) : Prop :=
  ∀ i : Fin n, (i : ℕ) < j → ((σ i : Fin n) : ℕ) < j

def glue {m r : ℕ} (τ : Equiv.Perm (Fin m)) (ρ : Equiv.Perm (Fin r)) :
    Equiv.Perm (Fin (m + r)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr τ ρ)

lemma glue_castAdd {m r : ℕ} (τ : Equiv.Perm (Fin m)) (ρ : Equiv.Perm (Fin r)) (i : Fin m) :
    glue τ ρ (Fin.castAdd r i) = Fin.castAdd r (τ i) := by
  simp [glue, Equiv.permCongr_apply]

lemma glue_natAdd {m r : ℕ} (τ : Equiv.Perm (Fin m)) (ρ : Equiv.Perm (Fin r)) (i : Fin r) :
    glue τ ρ (Fin.natAdd m i) = Fin.natAdd m (ρ i) := by
  simp [glue, Equiv.permCongr_apply]

lemma fiber_card (m r : ℕ) :
    Nat.card {σ : Equiv.Perm (Fin (m + r)) // Inv σ m ∧ ∀ j, 0 < j → j < m → ¬ Inv σ j} =
      a m * r ! := by
  have hinv : ∀ (τ : Equiv.Perm (Fin m)) (ρ : Equiv.Perm (Fin r)) (j : ℕ), j ≤ m →
      (Inv (glue τ ρ) j ↔ Inv τ j) := by
    intro τ ρ j hj
    constructor
    · intro h i hi
      have := h (Fin.castAdd r i) (by simpa using hi)
      rw [glue_castAdd] at this
      simpa using this
    · intro h i hi
      have hi' : (i : ℕ) < m := by omega
      have e : i = Fin.castAdd r ⟨i, hi'⟩ := by ext; simp
      rw [e, glue_castAdd]
      simpa using h ⟨i, hi'⟩ hi
  let f : {τ : Equiv.Perm (Fin m) // IsConnected τ} × Equiv.Perm (Fin r) →
      {σ : Equiv.Perm (Fin (m + r)) // Inv σ m ∧ ∀ j, 0 < j → j < m → ¬ Inv σ j} :=
    fun p => ⟨glue p.1.1 p.2, (hinv _ _ m le_rfl).2 (fun i _ => (p.1.1 i).isLt),
      fun j hj hjm h => p.1.2 j hj hjm ((hinv _ _ j hjm.le).1 h)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨τ, hτ⟩, ρ⟩ ⟨⟨τ', hτ'⟩, ρ'⟩ h
      have h' : glue τ ρ = glue τ' ρ' := congrArg Subtype.val h
      have h1 : τ = τ' := by
        ext i
        have := congrArg Fin.val (show Fin.castAdd r (τ i) = Fin.castAdd r (τ' i) by
          rw [← glue_castAdd τ ρ, h', glue_castAdd])
        simpa using this
      have h2 : ρ = ρ' := by
        ext i
        have := congrArg Fin.val (show Fin.natAdd m (ρ i) = Fin.natAdd m (ρ' i) by
          rw [← glue_natAdd τ ρ, h', glue_natAdd])
        simpa using this
      subst h1; subst h2; rfl
    · rintro ⟨σ, hσ, hmin⟩
      have hm : Set.MapsTo (finSumFinEquiv.symm.permCongr σ)
          (Set.range (Sum.inl : Fin m → Fin m ⊕ Fin r)) (Set.range Sum.inl) := by
        rintro _ ⟨i, rfl⟩
        have hlt := hσ (Fin.castAdd r i) (by simp)
        refine ⟨⟨σ (Fin.castAdd r i), hlt⟩, ?_⟩
        apply finSumFinEquiv.injective
        simp [Equiv.permCongr_apply]
      obtain ⟨⟨τ, ρ⟩, hτρ⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hm
      have hτρ' : Equiv.Perm.sumCongr τ ρ = finSumFinEquiv.symm.permCongr σ := hτρ
      have hg : glue τ ρ = σ := by
        unfold glue
        rw [hτρ']
        ext x
        simp [Equiv.permCongr_apply]
      have hc : IsConnected τ := fun j hj hjm h =>
        hmin j hj hjm (hg ▸ (hinv τ ρ j hjm.le).2 h)
      exact ⟨⟨⟨τ, hc⟩, ρ⟩, Subtype.ext hg⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_prod, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin r)),
    Fintype.card_perm, Fintype.card_fin]
  rfl

lemma fiber_card' (n m r : ℕ) (h : n = m + r) :
    Nat.card {σ : Equiv.Perm (Fin n) // Inv σ m ∧ ∀ j, 0 < j → j < m → ¬ Inv σ j} =
      a m * r ! := by
  subst h
  exact fiber_card m r

lemma perm_count (N : ℕ) : ∑ j ∈ range (N + 1), a (j + 1) * (N - j)! = (N + 1)! := by
  classical
  have hf : ∀ j ∈ range (N + 1), a (j + 1) * (N - j)! =
      (univ.filter (fun σ : Equiv.Perm (Fin (N + 1)) =>
        Inv σ (j + 1) ∧ ∀ j', 0 < j' → j' < j + 1 → ¬ Inv σ j')).card := by
    intro j hj
    rw [mem_range] at hj
    rw [← fiber_card' (N + 1) (j + 1) (N - j) (by omega), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [sum_congr rfl hf, ← Finset.card_biUnion]
  · have hu : (range (N + 1)).biUnion (fun j => univ.filter (fun σ : Equiv.Perm (Fin (N + 1)) =>
        Inv σ (j + 1) ∧ ∀ j', 0 < j' → j' < j + 1 → ¬ Inv σ j')) = univ := by
      ext σ
      simp only [mem_biUnion, mem_filter, mem_univ, true_and, iff_true, mem_range]
      have hex : ∃ j, 0 < j ∧ Inv σ j := ⟨N + 1, by omega, fun i _ => (σ i).isLt⟩
      have hs := Nat.find_spec hex
      have hle : Nat.find hex ≤ N + 1 := Nat.find_min' hex ⟨by omega, fun i _ => (σ i).isLt⟩
      obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
      rw [hj] at hs hle
      refine ⟨j, by omega, hs.2, fun j' hj' hlt hI => ?_⟩
      exact Nat.find_min hex (by omega) ⟨hj', hI⟩
    rw [hu, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  · intro x _ y _ hxy
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro σ hx hy
    simp only [mem_filter, mem_univ, true_and] at hx hy
    rcases lt_or_gt_of_ne hxy with h | h
    · exact hy.2 (x + 1) (by omega) (by omega) hx.1
    · exact hx.2 (y + 1) (by omega) (by omega) hy.1

end OMA.A003319

open OMA.A003319 in
theorem OMA.solution : type_of% @OMA.S_oeis_a003319.main := by
  intro n hn
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 2 := ⟨n - 2, by omega⟩
  have a1 : a 1 = 1 := by
    have := perm_count 0
    simpa using this
  have h := key (fun i => a (i + 2)) (fun M => by
    have h := perm_count (M + 1)
    rw [sum_range_succ'] at h
    simp only [Nat.add_sub_add_right, zero_add, a1, Nat.sub_zero, one_mul] at h
    rw [Nat.factorial_succ (M + 1)] at h
    show ∑ i ∈ range (M + 1), a (i + 1 + 1) * (M - i)! = (M + 1) * (M + 1)!
    linarith) M
  simpa using h
