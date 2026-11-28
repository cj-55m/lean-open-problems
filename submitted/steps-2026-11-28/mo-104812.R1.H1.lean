import OMAReductions.R_mo_104812_R1
import Mathlib

/-!
# Sums of strongly z-ideals in C(X) for compact X

Step `mo-104812.R1.H1`: for every compact space `X`, the sum of two intersections of maximal
ideals of `C(X, ℝ)` is again an intersection of maximal ideals.

Compact Hausdorff case: maximal ideals are closed, so `I = I(U)` and `J = I(V)` for open sets
(Gelfand-Kolmogorov, Mathlib `idealOfSet_ofIdeal_isClosed`), `I(U) + I(V) = I(U ∪ V)` by a
Tietze extension, and `I(W)` is the intersection of the maximal ideals of the points off `W`.

General compact case: every real-valued continuous function factors through the largest
Hausdorff quotient `T2Quotient X`, which is compact and Hausdorff, so precomposition with the
quotient map is a ring isomorphism `C(T2Quotient X, ℝ) ≃+* C(X, ℝ)`. Ring isomorphisms preserve
intersections of maximal ideals and sums of ideals.
-/

namespace OMA.P_mo_104812_R1_H1

open OMA.S_mo_104812 ContinuousMap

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

theorem isInfOfMaximal_comap {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    (K : Ideal S) (hK : IsInfOfMaximal K) : IsInfOfMaximal (K.comap e) := by
  obtain ⟨T, hT, rfl⟩ := hK
  refine ⟨(fun M => M.comap e) '' T, ?_, ?_⟩
  · rintro _ ⟨M, hM, rfl⟩
    have := hT M hM
    exact Ideal.comap_isMaximal_of_surjective e e.surjective
  · ext x
    simp only [Ideal.mem_comap, Submodule.mem_sInf, Set.mem_image]
    constructor
    · rintro h _ ⟨M, hM, rfl⟩
      exact h M hM
    · intro h M hM
      exact h _ ⟨M, hM, rfl⟩

/-- Precomposition with the quotient map to the largest Hausdorff quotient. -/
def pre (X : Type) [TopologicalSpace X] : C(T2Quotient X, ℝ) →+* C(X, ℝ) where
  toFun g := g.comp ⟨T2Quotient.mk, T2Quotient.continuous_mk X⟩
  map_zero' := ext fun _ => rfl
  map_add' _ _ := ext fun _ => rfl
  map_one' := ext fun _ => rfl
  map_mul' _ _ := ext fun _ => rfl

theorem pre_bijective (X : Type) [TopologicalSpace X] : Function.Bijective (pre X) := by
  constructor
  · intro g h hgh
    ext q
    obtain ⟨x, rfl⟩ := T2Quotient.surjective_mk X q
    exact congrArg (fun k : C(X, ℝ) => k x) hgh
  · intro f
    refine ⟨⟨T2Quotient.lift f.continuous, T2Quotient.continuous_lift f.continuous⟩, ?_⟩
    ext x
    exact T2Quotient.lift_mk f.continuous x

theorem compact_general (X : Type) [TopologicalSpace X] [CompactSpace X]
    (I J : Ideal C(X, ℝ)) (hI : IsInfOfMaximal I) (hJ : IsInfOfMaximal J) :
    IsInfOfMaximal (I ⊔ J) := by
  have : CompactSpace (T2Quotient X) :=
    Function.Surjective.compactSpace (T2Quotient.continuous_mk X) (T2Quotient.surjective_mk X)
  let e : C(T2Quotient X, ℝ) ≃+* C(X, ℝ) := RingEquiv.ofBijective (pre X) (pre_bijective X)
  have h := compact_case (T2Quotient X) (I.comap e) (J.comap e)
    (isInfOfMaximal_comap e I hI) (isInfOfMaximal_comap e J hJ)
  have h2 := isInfOfMaximal_comap e.symm _ h
  rwa [Ideal.comap_symm, Ideal.map_sup, Ideal.map_comap_of_surjective e e.surjective,
    Ideal.map_comap_of_surjective e e.surjective] at h2

end OMA.P_mo_104812_R1_H1

theorem OMA.solution : OMA.R_mo_104812_R1.H1 := by
  intro X _ _ I J hI hJ
  exact OMA.P_mo_104812_R1_H1.compact_general X I J hI hJ
