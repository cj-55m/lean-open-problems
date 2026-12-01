import Std

namespace Wowii40

variable {Vertex : Type} [DecidableEq Vertex]

/-- A list of vertex lists represents an indexed family. Each list occurrence is
counted separately. The ground list determines which vertices are counted. -/
def outside (ground arc removed : List Vertex) : List Vertex :=
  ground.filter fun v => decide (v ∈ arc ∧ v ∉ removed)

/-- The HP hypothesis on subsets of a finite, duplicate-free ground list. -/
def HP (ground : List Vertex) (family : List (List Vertex)) : Prop :=
  ∀ removed : List Vertex, removed.Nodup → removed ⊆ ground →
    (family.filter fun arc => decide ((outside ground arc removed).length ≤ 1)).length ≤
      removed.length

/-- The union, in ground order, of the sets in an indexed subfamily. -/
def union (ground : List Vertex) (group : List (List Vertex)) : List Vertex :=
  ground.filter fun v => group.any fun arc => decide (v ∈ arc)

private theorem arc_mem_union {ground : List Vertex} {group : List (List Vertex)}
    {v : Vertex} {arc : List Vertex} (hv : v ∈ ground) (harc : arc ∈ group)
    (ha : v ∈ arc) : v ∈ union ground group := by
  exact List.mem_filter.mpr ⟨hv, List.any_eq_true.mpr ⟨arc, harc, by simpa using ha⟩⟩

omit [DecidableEq Vertex] in
private theorem filter_length_bound {group family : List (List Vertex)}
    {p : List Vertex → Bool} (hgroup : List.Sublist group family)
    (hall : ∀ arc ∈ group, p arc = true) : group.length ≤ (family.filter p).length := by
  have h := (hgroup.filter p).length_le
  rwa [List.filter_eq_self.mpr hall] at h

private theorem mem_outside {ground arc removed : List Vertex} {v : Vertex}
    (h : v ∈ outside ground arc removed) : v ∈ ground ∧ v ∈ arc ∧ v ∉ removed := by
  simpa [outside] using h

private theorem outside_nodup {ground arc removed : List Vertex} (h : ground.Nodup) :
    (outside ground arc removed).Nodup :=
  List.filter_sublist.nodup h

/-- HP yields the strict union bound for every nonempty indexed subfamily.
A sublist selects occurrences, so the result permits repeated sets. -/
theorem strict_union_bound {ground : List Vertex} {family group : List (List Vertex)}
    (hground : ground.Nodup) (hp : HP ground family)
    (hgroup : List.Sublist group family) (hnonempty : group ≠ []) :
    group.length + 1 ≤ (union ground group).length := by
  let covered := union ground group
  have hs : covered ⊆ ground := List.filter_sublist.subset
  have hd : covered.Nodup := List.filter_sublist.nodup hground
  have hpositive : 0 < group.length := List.length_pos_iff.mpr hnonempty
  cases hcovered : covered with
  | nil =>
    have hall : ∀ arc ∈ group, (outside ground arc covered).length ≤ 1 := by
      intro arc harc
      have hsubset : outside ground arc covered ⊆ covered := by
        intro v hv
        obtain ⟨hvg, hva, _⟩ := mem_outside hv
        exact arc_mem_union hvg harc hva
      have hlen := (outside_nodup hground).length_le_of_subset hsubset
      exact Nat.le_trans hlen (by simp [hcovered])
    have hcount := filter_length_bound hgroup (fun arc ha => decide_eq_true (hall arc ha))
    have hlength : covered.length = 0 := by simp [hcovered]
    have hcountZero := Nat.le_trans hcount (hp covered hd hs)
    omega
  | cons v rest =>
    have hv : v ∈ covered := by simp [hcovered]
    let removed := covered.erase v
    have hall : ∀ arc ∈ group, (outside ground arc removed).length ≤ 1 := by
      intro arc harc
      have hsubset : outside ground arc removed ⊆ [v] := by
        intro w hw
        obtain ⟨hwg, hwa, hwr⟩ := mem_outside hw
        have hwc : w ∈ covered := arc_mem_union hwg harc hwa
        by_cases hwv : w = v
        · simp [hwv]
        · exact False.elim (hwr (List.mem_erase_of_ne hwv |>.mpr hwc))
      simpa using (outside_nodup hground).length_le_of_subset hsubset
    have hcount := filter_length_bound hgroup (fun arc ha => decide_eq_true (hall arc ha))
    have hhp := hp removed (hd.erase v) (fun _ hw => hs (List.mem_of_mem_erase hw))
    have hlength : removed.length = covered.length - 1 := List.length_erase_of_mem hv
    change group.length + 1 ≤ covered.length
    omega

/-- If the family is tight on the ground, every pair of ground vertices occurs
together in one of its sets. -/
theorem pair_coverage {ground : List Vertex} {family : List (List Vertex)}
    (hground : ground.Nodup) (hp : HP ground family)
    (htight : family.length + 1 = ground.length)
    {r s : Vertex} (hr : r ∈ ground) (hs : s ∈ ground) (hrs : r ≠ s) :
    ∃ arc ∈ family, r ∈ arc ∧ s ∈ arc := by
  apply Classical.byContradiction
  intro hpair
  let removed := (ground.erase r).erase s
  have hs' : s ∈ ground.erase r := (List.mem_erase_of_ne (Ne.symm hrs)).mpr hs
  have hlength : removed.length = ground.length - 2 := by
    simp [removed, List.length_erase_of_mem hr, List.length_erase_of_mem hs']
    omega
  have hpos : 0 < (ground.erase r).length := List.length_pos_of_mem hs'
  have hfirst : (ground.erase r).length = ground.length - 1 := List.length_erase_of_mem hr
  have hall : ∀ arc ∈ family, (outside ground arc removed).length ≤ 1 := by
    intro arc harc
    have hmiss : ∀ v ∈ outside ground arc removed, (v = r ∨ v = s) ∧ v ∈ arc := by
      intro v hv
      obtain ⟨hvg, hva, hvr⟩ := mem_outside hv
      refine ⟨?_, hva⟩
      by_cases hvr' : v = r
      · exact Or.inl hvr'
      by_cases hvs' : v = s
      · exact Or.inr hvs'
      exact False.elim (hvr ((List.mem_erase_of_ne hvs').mpr
        ((List.mem_erase_of_ne hvr').mpr hvg)))
    by_cases hra : r ∈ arc
    · have hsa : s ∉ arc := fun h => hpair ⟨arc, harc, hra, h⟩
      have hsubset : outside ground arc removed ⊆ [r] := by
        intro v hv
        rcases hmiss v hv with ⟨hvr | hvs, hva⟩
        · simp [hvr]
        · exact False.elim (hsa (hvs ▸ hva))
      simpa using (outside_nodup hground).length_le_of_subset hsubset
    · have hsubset : outside ground arc removed ⊆ [s] := by
        intro v hv
        rcases hmiss v hv with ⟨hvr | hvs, hva⟩
        · exact False.elim (hra (hvr ▸ hva))
        · simp [hvs]
      simpa using (outside_nodup hground).length_le_of_subset hsubset
  have hcount := filter_length_bound (List.Sublist.refl family)
    (fun arc ha => decide_eq_true (hall arc ha))
  have hhp := hp removed ((hground.erase r).erase s)
    (fun _ hv => List.mem_of_mem_erase (List.mem_of_mem_erase hv))
  omega

#print axioms strict_union_bound
#print axioms pair_coverage

end Wowii40
