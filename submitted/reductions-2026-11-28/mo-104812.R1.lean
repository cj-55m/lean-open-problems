import OMAStatements.S_mo_104812
import Mathlib

/-!
# Sums of strongly z-ideals: the compact Hausdorff case

For compact Hausdorff `X`, every maximal ideal of `C(X, ℝ)` is closed, hence so is any
intersection `I` of maximal ideals, and `I` is the ideal of functions vanishing on the closed
set `Uᶜ`, where `U = setOfIdeal I` (Gelfand-Kolmogorov, Mathlib `idealOfSet_ofIdeal_isClosed`).
For open `U`, `V` the sum of the corresponding ideals is the ideal of `U ∪ V`: a function
vanishing on `Uᶜ ∩ Vᶜ` splits as `g + (f - g)`, where `g` is a Tietze extension of the function
equal to `0` on `Uᶜ` and to `f` on `Vᶜ`. Finally the ideal of any set `W` is the intersection of
the maximal ideals of the points outside `W`. H1 is the non-compact case, H2 the compact non-Hausdorff case.
-/

namespace OMA.R_mo_104812_R1

open OMA.S_mo_104812

def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X], ¬ CompactSpace X →
    ∀ I J : Ideal C(X, ℝ), IsInfOfMaximal I → IsInfOfMaximal J → IsInfOfMaximal (I ⊔ J)

def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X], CompactSpace X → ¬ T2Space X →
    ∀ I J : Ideal C(X, ℝ), IsInfOfMaximal I → IsInfOfMaximal J → IsInfOfMaximal (I ⊔ J)

open ContinuousMap

theorem idealOfSet_isInfOfMaximal {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (W : Set X) : IsInfOfMaximal (idealOfSet ℝ W) := by
  refine ⟨{M | ∃ x ∈ Wᶜ, M = idealOfSet ℝ ({x}ᶜ : Set X)}, ?_, ?_⟩
  · rintro M ⟨x, -, rfl⟩
    exact idealOf_compl_singleton_isMaximal ℝ x
  · ext f
    rw [Submodule.mem_sInf]
    constructor
    · rintro h M ⟨x, hx, rfl⟩
      exact (mem_idealOfSet_compl_singleton x f).2 (mem_idealOfSet.1 h hx)
    · intro h
      exact mem_idealOfSet.2 fun x hx => (mem_idealOfSet_compl_singleton x f).1 (h _ ⟨x, hx, rfl⟩)

theorem idealOfSet_sup {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) :
    idealOfSet ℝ U ⊔ idealOfSet ℝ V = idealOfSet ℝ (U ∪ V) := by
  classical
  apply le_antisymm
  · exact sup_le ((ideal_gc X ℝ).monotone_u Set.subset_union_left)
      ((ideal_gc X ℝ).monotone_u Set.subset_union_right)
  · intro f hf
    have hf0 : ∀ x, x ∉ U → x ∉ V → f x = 0 := fun x h1 h2 =>
      mem_idealOfSet.1 hf (by simp [h1, h2])
    let g0 : X → ℝ := fun x => if x ∈ Uᶜ then 0 else f x
    have hA : ContinuousOn g0 Uᶜ :=
      (continuousOn_const (c := (0 : ℝ))).congr fun x hx => if_pos hx
    have hB : ContinuousOn g0 Vᶜ := by
      refine f.continuous.continuousOn.congr fun x hx => ?_
      by_cases h : x ∈ Uᶜ
      · simp only [g0, if_pos h]
        exact (hf0 x h hx).symm
      · exact if_neg h
    have hK : IsClosed (Uᶜ ∪ Vᶜ) := hU.isClosed_compl.union hV.isClosed_compl
    have hc := hA.union_of_isClosed hB hU.isClosed_compl hV.isClosed_compl
    obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK
      (⟨(Uᶜ ∪ Vᶜ).domRestrict g0, hc.domRestrict⟩ : C((Uᶜ ∪ Vᶜ : Set X), ℝ))
    have hgx : ∀ x (hx : x ∈ Uᶜ ∪ Vᶜ), g x = g0 x := fun x hx =>
      congrArg (fun h : C((Uᶜ ∪ Vᶜ : Set X), ℝ) => h ⟨x, hx⟩) hg
    have h1 : g ∈ idealOfSet ℝ U := mem_idealOfSet.2 fun x hx => by
      rw [hgx x (Or.inl hx)]
      exact if_pos hx
    have h2 : f - g ∈ idealOfSet ℝ V := mem_idealOfSet.2 fun x hx => by
      rw [ContinuousMap.sub_apply, hgx x (Or.inr hx)]
      by_cases h : x ∈ Uᶜ
      · simp only [g0, if_pos h]
        rw [hf0 x h hx, sub_zero]
      · rw [show g0 x = f x from if_neg h, sub_self]
    have := Submodule.add_mem_sup h1 h2
    rwa [add_sub_cancel] at this

theorem compact_case (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (I J : Ideal C(X, ℝ)) (hI : IsInfOfMaximal I) (hJ : IsInfOfMaximal J) :
    IsInfOfMaximal (I ⊔ J) := by
  have closed : ∀ K : Ideal C(X, ℝ), IsInfOfMaximal K → IsClosed (K : Set C(X, ℝ)) := by
    rintro K ⟨S, hS, rfl⟩
    rw [Submodule.coe_sInf]
    exact isClosed_biInter fun M hM => haveI := hS M hM; Ideal.IsMaximal.isClosed
  rw [← idealOfSet_ofIdeal_isClosed (closed I hI), ← idealOfSet_ofIdeal_isClosed (closed J hJ),
    idealOfSet_sup _ _ (setOfIdeal_open I) (setOfIdeal_open J)]
  exact idealOfSet_isInfOfMaximal _

theorem main : H1 → H2 → type_of% @OMA.S_mo_104812.main := by
  intro hyp1 hyp2 X _ I J hI hJ
  by_cases hc : CompactSpace X
  · by_cases ht : T2Space X
    · exact compact_case X I J hI hJ
    · exact hyp2 X hc ht I J hI hJ
  · exact hyp1 X hc I J hI hJ

end OMA.R_mo_104812_R1
