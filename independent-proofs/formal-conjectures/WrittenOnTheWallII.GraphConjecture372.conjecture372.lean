import FormalConjectures.WrittenOnTheWallII.GraphConjecture372

/-!
# Verified shared lemmas for WOWII conjecture 372 (merged by the integrator)

Group A (index model, prover1), group B (paths in acyclic graphs, prover2),
group C (graph <-> index transfer, counting, definitions, prover3).
Everything here compiles sorry-free.
-/

open SimpleGraph

namespace FrontierAttempt

/-! ## Group A: pure index model (no graphs) -/

/-- `i` has a neighbour (index `i-1` or `i+1`) in `I`. -/
def idom (I : Finset ℕ) (i : ℕ) : Prop := i + 1 ∈ I ∨ ∃ k ∈ I, k + 1 = i

/-- number of indices in `[0,L]` of parity `a`. -/
def cnt (L a : ℕ) : ℕ := ((Finset.range (L + 1)).filter (fun i => i % 2 = a)).card

/-- helper: recursion for `cnt`. -/
lemma cnt_succ (L a : ℕ) : cnt (L + 1) a = cnt L a + if (L + 1) % 2 = a then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

lemma cnt_one (L : ℕ) : cnt L 1 = (L + 1) / 2 := by
  induction L with
  | zero => simp [cnt]
  | succ n ih =>
    rw [cnt_succ, ih]
    split_ifs <;> omega

lemma cnt_zero (L : ℕ) : cnt L 0 = L / 2 + 1 := by
  induction L with
  | zero => simp [cnt, Finset.filter_singleton]
  | succ n ih =>
    rw [cnt_succ, ih]
    split_ifs <;> omega

/-- helper: a dominated index lies in the union of the two shifted images. -/
lemma idom_mem_images {I : Finset ℕ} {i : ℕ} (h : idom I i) :
    i ∈ I.image (· + 1) ∪ I.image (· - 1) := by
  rcases h with h | ⟨k, hk, rfl⟩
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i + 1, h, by simp⟩)
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩)

/-- Double count: every index of `[0,L]` dominated ⇒ `L+1 ≤ 2|I|`. -/
lemma idx_count_all (L : ℕ) (I : Finset ℕ) (hI : ∀ i ∈ I, i ≤ L)
    (h : ∀ i ≤ L, idom I i) : L + 1 ≤ 2 * I.card := by
  have hsub : Finset.range (L + 1) ⊆ I.image (· + 1) ∪ I.image (· - 1) := by
    intro i hi
    exact idom_mem_images (h i (by have := Finset.mem_range.mp hi; omega))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (I.image (· + 1)) (I.image (· - 1))
  have h3 : (I.image (· + 1)).card ≤ I.card := Finset.card_image_le
  have h4 : (I.image (· - 1)).card ≤ I.card := Finset.card_image_le
  rw [Finset.card_range] at h1
  omega

/-- Double count with one exempt index. -/
lemma idx_count_except (L i0 : ℕ) (I : Finset ℕ) (hI : ∀ i ∈ I, i ≤ L)
    (h : ∀ i ≤ L, i ≠ i0 → idom I i) : L ≤ 2 * I.card := by
  have hsub : (Finset.range (L + 1)).erase i0 ⊆ I.image (· + 1) ∪ I.image (· - 1) := by
    intro i hi
    obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hi
    exact idom_mem_images (h i (by have := Finset.mem_range.mp hr; omega) hne)
  have h0 := Finset.pred_card_le_card_erase (s := Finset.range (L + 1)) (a := i0)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (I.image (· + 1)) (I.image (· - 1))
  have h3 : (I.image (· + 1)).card ≤ I.card := Finset.card_image_le
  have h4 : (I.image (· - 1)).card ≤ I.card := Finset.card_image_le
  rw [Finset.card_range] at h0
  omega

/-- helper: sharpened double count. If some `c ∈ I` is "wasted" as an upper neighbour (every
non-exempt index `j` with `j + 1 = c` is also dominated from below), then `L + 1 ≤ 2|I|`. -/
lemma idx_count_waste (L i0 c : ℕ) (I : Finset ℕ)
    (h : ∀ i ≤ L, i ≠ i0 → idom I i) (hc : c ∈ I)
    (hw : ∀ j, j ≠ i0 → j ≤ L → j + 1 = c → ∃ k ∈ I, k + 1 = j) : L + 1 ≤ 2 * I.card := by
  have hsub : (Finset.range (L + 1)).erase i0 ⊆ I.image (· + 1) ∪ (I.erase c).image (· - 1) := by
    intro i hi
    obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hi
    have hiL : i ≤ L := by have := Finset.mem_range.mp hr; omega
    have hlow : ∀ k ∈ I, k + 1 = i → i ∈ I.image (· + 1) ∪ (I.erase c).image (· - 1) :=
      fun k hk hki => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, hk, hki⟩)
    rcases h i hiL hne with h1 | ⟨k, hk, hki⟩
    · by_cases hic : i + 1 = c
      · obtain ⟨k, hk, hki⟩ := hw i hne hiL hic
        exact hlow k hk hki
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i + 1, Finset.mem_erase.mpr ⟨hic, h1⟩, by simp⟩)
    · exact hlow k hk hki
  have h0 := Finset.pred_card_le_card_erase (s := Finset.range (L + 1)) (a := i0)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (I.image (· + 1)) ((I.erase c).image (· - 1))
  have h3 : (I.image (· + 1)).card ≤ I.card := Finset.card_image_le
  have h4 : ((I.erase c).image (· - 1)).card ≤ (I.erase c).card := Finset.card_image_le
  have h5 := Finset.card_erase_of_mem hc
  have h6 : 0 < I.card := Finset.card_pos.mpr ⟨c, hc⟩
  rw [Finset.card_range] at h0
  omega

/-- Rigidity of the equality case: if `2|I| ≤ L`, then `0 ∉ I`, every `i ≠ i0` is dominated exactly
once, `i0` is not dominated; hence `i ∈ I ↔ i % 4 ∈ {1,2}` for `i < i0` and `i0 % 4 = 1`. -/
lemma idx_rigid (L i0 : ℕ) (I : Finset ℕ) (hI : ∀ i ∈ I, i ≤ L)
    (h : ∀ i ≤ L, i ≠ i0 → idom I i) (hi0 : i0 ∈ I) (hcard : 2 * I.card ≤ L) :
    i0 % 2 = 1 := by
  have hi0L : i0 ≤ L := hI i0 hi0
  -- (a) `0 ∉ I`
  have ha : 0 ∉ I := by
    intro h0
    have := idx_count_waste L i0 0 I h h0 (fun j _ _ hj => by omega)
    omega
  -- (b) no index is dominated from both sides
  have hb : ∀ k, k ∈ I → k + 2 ∈ I → False := by
    intro k hk hk2
    have := idx_count_waste L i0 (k + 2) I h hk2
      (fun j _ _ hj => ⟨k, hk, by omega⟩)
    omega
  -- (c) `i0` is not dominated
  have hc : ¬ idom I i0 := by
    intro hd
    have := idx_count_all L I hI (fun i hi => by
      by_cases hii : i = i0
      · rw [hii]; exact hd
      · exact h i hi hii)
    omega
  -- forced pattern below `i0`
  have hpat : ∀ i, i < i0 → (i ∈ I ↔ (i % 4 = 1 ∨ i % 4 = 2)) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hlt
      rcases Nat.lt_or_ge i 2 with h2 | h2
      · rcases Nat.lt_or_ge i 1 with h1 | h1
        · have hz : i = 0 := by omega
          subst hz
          constructor
          · intro h0; exact absurd h0 ha
          · intro hm; omega
        · have hone : i = 1 := by omega
          subst hone
          constructor
          · intro _; left; rfl
          · intro _
            rcases h 0 (by omega) (by omega) with h1 | ⟨k, _, hk⟩
            · exact h1
            · omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
        have ih' := ih j (by omega) (by omega)
        have hdom : j + 2 ∈ I ∨ j ∈ I := by
          rcases h (j + 1) (by omega) (by omega) with h1 | ⟨k, hk, hkj⟩
          · exact Or.inl h1
          · have hkj' : k = j := by omega
            subst hkj'
            exact Or.inr hk
        constructor
        · intro hj2
          have hnj : j ∉ I := fun hj => hb j hj hj2
          have := mt ih'.mpr hnj
          omega
        · intro hm
          rcases hdom with h1 | h1
          · exact h1
          · have := ih'.mp h1
            omega
  -- conclude
  have hpos : 1 ≤ i0 := by
    rcases Nat.eq_zero_or_pos i0 with hz | hp
    · rw [hz] at hi0; exact absurd hi0 ha
    · exact hp
  obtain ⟨m, rfl⟩ : ∃ m, i0 = m + 1 := ⟨i0 - 1, by omega⟩
  have hm : m ∉ I := fun hmI => hc (Or.inr ⟨m, hmI, rfl⟩)
  have hm' := mt (hpat m (by omega)).mpr hm
  rcases Nat.eq_zero_or_pos m with hz | hp
  · omega
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hn : n ∉ I := fun hnI => hb n hnI hi0
    have hn' := mt (hpat n (by omega)).mpr hn
    omega

/-- The two-path index model. -/
lemma model_two (L1 L2 i0 j0 : ℕ) (I J : Finset ℕ)
    (hI : ∀ i ∈ I, i ≤ L1) (hJ : ∀ j ∈ J, j ≤ L2) (hi0 : i0 ≤ L1) (hj0 : j0 ≤ L2)
    (domI : ∀ i ≤ L1, idom I i ∨ (i = i0 ∧ j0 ∈ J))
    (domJ : ∀ j ≤ L2, idom J j ∨ (j = j0 ∧ i0 ∈ I)) :
    ∃ a b, a < 2 ∧ b < 2 ∧ (a = i0 % 2 ∨ b = j0 % 2) ∧
      cnt L1 a + cnt L2 b ≤ I.card + J.card := by
  have exI : ∀ i ≤ L1, i ≠ i0 → idom I i := fun i hi hne =>
    (domI i hi).resolve_right (fun hh => hne hh.1)
  have exJ : ∀ j ≤ L2, j ≠ j0 → idom J j := fun j hj hne =>
    (domJ j hj).resolve_right (fun hh => hne hh.1)
  have cI := idx_count_except L1 i0 I hI exI
  have cJ := idx_count_except L2 j0 J hJ exJ
  have e1 := cnt_one L1
  have e2 := cnt_one L2
  have z1 := cnt_zero L1
  have z2 := cnt_zero L2
  by_cases hjJ : j0 ∈ J
  · by_cases hiI : i0 ∈ I
    · by_cases hodd : i0 % 2 = 1 ∨ j0 % 2 = 1
      · refine ⟨1, 1, by omega, by omega, ?_, ?_⟩
        · rcases hodd with ho | ho
          · exact Or.inl ho.symm
          · exact Or.inr ho.symm
        · omega
      · have hgt : L1 < 2 * I.card := by
          by_contra hle
          have := idx_rigid L1 i0 I hI exI hiI (by omega)
          omega
        refine ⟨0, 1, by omega, by omega, Or.inl (by omega), ?_⟩
        omega
    · have aJ := idx_count_all L2 J hJ (fun j hj =>
        (domJ j hj).resolve_right (fun hh => hiI hh.2))
      rcases Nat.mod_two_eq_zero_or_one j0 with hb | hb
      · refine ⟨1, 0, by omega, by omega, Or.inr hb.symm, ?_⟩
        omega
      · refine ⟨1, 1, by omega, by omega, Or.inr hb.symm, ?_⟩
        omega
  · have aI := idx_count_all L1 I hI (fun i hi =>
      (domI i hi).resolve_right (fun hh => hjJ hh.2))
    rcases Nat.mod_two_eq_zero_or_one i0 with hb | hb
    · refine ⟨0, 1, by omega, by omega, Or.inl hb.symm, ?_⟩
      omega
    · refine ⟨1, 1, by omega, by omega, Or.inl hb.symm, ?_⟩
      omega


variable {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α}

/-! ## Group B: paths in acyclic graphs -/

/-- Sub-path of a path between two of its vertices. -/
lemma exists_subpath {u v : α} {p : T.Walk u v} (hp : p.IsPath) {a b : α}
    (ha : a ∈ p.support) (hb : b ∈ p.support) :
    ∃ q : T.Walk a b, q.IsPath ∧ q.support ⊆ p.support ∧ q.edges ⊆ p.edges := by
  by_cases hb' : b ∈ (p.dropUntil a ha).support
  · refine ⟨(p.dropUntil a ha).takeUntil b hb', (hp.dropUntil ha).takeUntil hb', ?_, ?_⟩
    · exact fun x hx => p.support_dropUntil_subset_support ha
        ((p.dropUntil a ha).support_takeUntil_subset_support hb' hx)
    · exact fun x hx => p.edges_dropUntil_subset_edges ha
        ((p.dropUntil a ha).edges_takeUntil_subset_edges hb' hx)
  · have hb2 : b ∈ (p.takeUntil a ha).support := by
      have h := hb
      rw [← p.take_spec ha, Walk.mem_support_append_iff] at h
      exact h.resolve_right hb'
    refine ⟨((p.takeUntil a ha).dropUntil b hb2).reverse,
      ((hp.takeUntil ha).dropUntil hb2).reverse, ?_, ?_⟩
    · intro x hx
      rw [Walk.support_reverse, List.mem_reverse] at hx
      exact p.support_takeUntil_subset_support ha
        ((p.takeUntil a ha).support_dropUntil_subset_support hb2 hx)
    · intro x hx
      rw [Walk.edges_reverse, List.mem_reverse] at hx
      exact p.edges_takeUntil_subset_edges ha
        ((p.takeUntil a ha).edges_dropUntil_subset_edges hb2 hx)

/-- In an acyclic graph a path is induced. -/
lemma adj_mem_edges (hT : T.IsAcyclic) {u v : α} {p : T.Walk u v} (hp : p.IsPath) {a b : α}
    (ha : a ∈ p.support) (hb : b ∈ p.support) (hab : T.Adj a b) : s(a, b) ∈ p.edges := by
  obtain ⟨q, hq, -, hqe⟩ := exists_subpath hp ha hb
  have hr : (Walk.cons hab Walk.nil : T.Walk a b).IsPath := by
    simp [Walk.cons_isPath_iff, hab.ne]
  have h := Subtype.mk.inj ((hT.subsingleton_path a b).elim ⟨q, hq⟩ ⟨_, hr⟩)
  apply hqe
  rw [h]
  simp

/-- Helper: every edge of a walk joins two consecutive `getVert`s. -/
lemma edge_eq_getVert {u v : α} (p : T.Walk u v) {e : Sym2 α} (he : e ∈ p.edges) :
    ∃ k, k < p.length ∧ e = s(p.getVert k, p.getVert (k + 1)) := by
  induction p with
  | nil => simp at he
  | cons h q ih =>
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · exact ⟨0, by simp, by simp [he]⟩
    · obtain ⟨k, hk, hek⟩ := ih he
      exact ⟨k + 1, by simp [hk], by simp [hek, Walk.getVert_cons_succ]⟩

/-- Edges of a path join consecutive indices. -/
lemma path_edge_idx {u v : α} {p : T.Walk u v} (hp : p.IsPath) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length)
    (h : s(p.getVert i, p.getVert j) ∈ p.edges) : j = i + 1 ∨ i = j + 1 := by
  obtain ⟨k, hk, hek⟩ := edge_eq_getVert p h
  have inj := hp.getVert_injOn
  have hk0 : k ∈ {i | i ≤ p.length} := Nat.le_of_lt hk
  have hk1 : k + 1 ∈ {i | i ≤ p.length} := hk
  rcases Sym2.eq_iff.mp hek with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 := inj hi hk0 h1
    have e2 := inj hj hk1 h2
    omega
  · have e1 := inj hi hk1 h1
    have e2 := inj hj hk0 h2
    omega

lemma adj_getVert (hT : T.IsAcyclic) {u v : α} {p : T.Walk u v} (hp : p.IsPath) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length)
    (h : T.Adj (p.getVert i) (p.getVert j)) : j = i + 1 ∨ i = j + 1 :=
  path_edge_idx hp hi hj
    (adj_mem_edges hT hp (p.getVert_mem_support i) (p.getVert_mem_support j) h)

/-- A vertex off a path has at most one neighbour on it (acyclic). -/
lemma outside_unique (hT : T.IsAcyclic) {u v : α} {p : T.Walk u v} (hp : p.IsPath) {c a b : α}
    (hc : c ∉ p.support) (ha : a ∈ p.support) (hb : b ∈ p.support)
    (hca : T.Adj c a) (hcb : T.Adj c b) : a = b := by
  by_contra hne
  obtain ⟨q, hq, hqs, -⟩ := exists_subpath hp ha hb
  have hr : (Walk.cons hca.symm (Walk.cons hcb Walk.nil) : T.Walk a b).IsPath := by
    simp [Walk.cons_isPath_iff, hca.ne', hcb.ne, hne]
  have h := Subtype.mk.inj ((hT.subsingleton_path a b).elim ⟨q, hq⟩ ⟨_, hr⟩)
  apply hc
  apply hqs
  rw [h]
  simp

/-- At most one edge between two disjoint paths (acyclic). -/
lemma cross_unique (hT : T.IsAcyclic) {u1 v1 u2 v2 : α} {p1 : T.Walk u1 v1} {p2 : T.Walk u2 v2}
    (hp1 : p1.IsPath) (hp2 : p2.IsPath) (hdisj : ∀ w, w ∈ p1.support → w ∉ p2.support)
    {x x' y y' : α} (hx : x ∈ p1.support) (hx' : x' ∈ p1.support)
    (hy : y ∈ p2.support) (hy' : y' ∈ p2.support)
    (hxy : T.Adj x y) (hxy' : T.Adj x' y') : x = x' ∧ y = y' := by
  obtain ⟨q1, hq1, hq1s, -⟩ := exists_subpath hp1 hx hx'
  obtain ⟨q2, hq2, hq2s, -⟩ := exists_subpath hp2 hy' hy
  have hw : (q1.append (Walk.cons hxy' q2)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons,
      List.nodup_append]
    exact ⟨hq1.support_nodup, hq2.support_nodup,
      fun a ha b hb hab => hdisj a (hq1s ha) (hab ▸ hq2s hb)⟩
  have hr : (Walk.cons hxy Walk.nil : T.Walk x y).IsPath := by
    simp [Walk.cons_isPath_iff, hxy.ne]
  have h := Subtype.mk.inj ((hT.subsingleton_path x y).elim ⟨_, hw⟩ ⟨_, hr⟩)
  have hl := congrArg Walk.length h
  simp only [Walk.length_append, Walk.length_cons, Walk.length_nil] at hl
  exact ⟨Walk.eq_of_length_eq_zero (p := q1) (by omega),
    (Walk.eq_of_length_eq_zero (p := q2) (by omega)).symm⟩

/-- Some edge joins two paths that partition the vertices of a connected graph. -/
lemma cross_exists (hT : T.Connected) {u1 v1 u2 v2 : α} (p1 : T.Walk u1 v1) (p2 : T.Walk u2 v2)
    (hcov : ∀ w, w ∈ p1.support ∨ w ∈ p2.support)
    (hdisj : ∀ w, w ∈ p1.support → w ∉ p2.support) :
    ∃ x ∈ p1.support, ∃ y ∈ p2.support, T.Adj x y := by
  obtain ⟨w⟩ := hT.preconnected u1 u2
  obtain ⟨d, -, hd1, hd2⟩ := w.exists_boundary_dart {z | z ∈ p1.support} p1.start_mem_support
    (fun h => hdisj u2 h p2.start_mem_support)
  exact ⟨d.fst, hd1, d.snd, (hcov d.snd).resolve_left hd2, d.adj⟩

/-- A vertex has at most two neighbours on a path through it (acyclic). -/
lemma nbr_in_path_le_two (hT : T.IsAcyclic) {u v : α} {p : T.Walk u v} (hp : p.IsPath) {c : α}
    (hc : c ∈ p.support) (N : Finset α) (hN : ∀ w ∈ N, T.Adj c w)
    (hNs : ∀ w ∈ N, w ∈ p.support) : N.card ≤ 2 := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hc
  have hsub : N ⊆ {p.getVert (i + 1), p.getVert (i - 1)} := by
    intro w hw
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp (hNs w hw)
    rcases adj_getVert hT hp hi hj (hN _ hw) with h | h
    · simp [h]
    · have : j = i - 1 := by omega
      simp [this]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two


/-- A vertex off a path has at most one neighbour on it, finset form (acyclic). -/
lemma nbr_out_path_le_one (hT : T.IsAcyclic) {u v : α} {p : T.Walk u v} (hp : p.IsPath) {c : α}
    (hc : c ∉ p.support) (N : Finset α) (hN : ∀ w ∈ N, T.Adj c w)
    (hNs : ∀ w ∈ N, w ∈ p.support) : N.card ≤ 1 :=
  Finset.card_le_one.mpr fun a ha b hb =>
    outside_unique hT hp hc (hNs a ha) (hNs b hb) (hN a ha) (hN b hb)

/-! ## Group C: transfer between graph and index model, counting, definitions -/

/-- indices of `p` whose vertex lies in `D`. -/
def idx {u v : α} (p : T.Walk u v) (D : Finset α) : Finset ℕ :=
  (Finset.range (p.length + 1)).filter (fun i => p.getVert i ∈ D)

/-- vertices of `p` of index parity `a`. -/
def parSet {u v : α} (p : T.Walk u v) (a : ℕ) : Finset α :=
  ((Finset.range (p.length + 1)).filter (fun i => i % 2 = a)).image p.getVert

lemma mem_parSet {u v : α} (p : T.Walk u v) {i a : ℕ} (hi : i ≤ p.length) (ha : i % 2 = a) :
    p.getVert i ∈ parSet p a :=
  Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ha⟩, rfl⟩

lemma idx_le {u v : α} (p : T.Walk u v) (D : Finset α) : ∀ i ∈ idx p D, i ≤ p.length := by
  intro i hi
  have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  omega

/-- a dominator lying on the path sits at a neighbouring index. -/
lemma idx_dom (hT : T.IsAcyclic) {u v : α} {p : T.Walk u v} (hp : p.IsPath) (D : Finset α)
    {i : ℕ} (hi : i ≤ p.length) {w : α} (hwD : w ∈ D) (hws : w ∈ p.support)
    (hadj : T.Adj (p.getVert i) w) : idom (idx p D) i := by
  obtain ⟨j, hj, hjl⟩ := Walk.mem_support_iff_exists_getVert.mp hws
  subst hj
  have hjm : j ∈ idx p D :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hwD⟩
  rcases adj_getVert hT hp hi hjl hadj with h | h
  · subst h
    exact Or.inl hjm
  · exact Or.inr ⟨j, hjm, h.symm⟩

lemma idx_card {u v : α} {p : T.Walk u v} (hp : p.IsPath) (D : Finset α) :
    (idx p D).card ≤ (D.filter (fun w => w ∈ p.support)).card := by
  apply Finset.card_le_card_of_injOn p.getVert
  · intro i hi
    have hi' : i ∈ idx p D := hi
    have h2 := (Finset.mem_filter.mp hi').2
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨h2, p.getVert_mem_support i⟩)
  · intro i hi j hj h
    have hi' : i ≤ p.length := idx_le p D i hi
    have hj' : j ≤ p.length := idx_le p D j hj
    exact hp.getVert_injOn (by simpa using hi') (by simpa using hj') h

/-- Either parity class of a path covers all tree edges inside the path. -/
lemma parSet_cover (hT : T.IsAcyclic) {u v : α} {p : T.Walk u v} (hp : p.IsPath) {a : ℕ}
    (ha : a < 2) {x y : α} (hx : x ∈ p.support) (hy : y ∈ p.support) (hxy : T.Adj x y) :
    x ∈ parSet p a ∨ y ∈ parSet p a := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  have h := adj_getVert hT hp hi hj hxy
  by_cases hia : i % 2 = a
  · exact Or.inl (mem_parSet p hi hia)
  · exact Or.inr (mem_parSet p hj (by omega))

lemma vc_le (C : Finset α) (hC : T.IsVertexCover (C : Set α)) :
    T.vertexCoverNum.toNat ≤ C.card := by
  apply ENat.toNat_le_of_le_natCast
  have h := hC.vertexCoverNum_le
  rwa [Set.encard_coe_eq_coe_finsetCard] at h

lemma exists_tds (hT : T.IsTree) (hn : 2 ≤ Fintype.card α) :
    ∃ D : Finset α, T.IsTotalDominating (D : Set α) ∧ D.card = T.totalDominationNumber := by
  have hne : {n | ∃ D : Finset α, T.IsTotalNDominatingSet n D}.Nonempty := by
    refine ⟨_, Finset.univ, ⟨?_, rfl⟩⟩
    intro v
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
    obtain ⟨p⟩ := hT.1.preconnected v w
    cases p with
    | nil => exact absurd rfl hw
    | cons h q => exact ⟨_, by simp, h⟩
  obtain ⟨D, hD⟩ := Nat.sInf_mem hne
  exact ⟨D, hD.1, hD.2⟩

lemma exists_pathCover (T : SimpleGraph α) :
    ∃ P : Finset (Finset α), P.card = T.pathCoverNumber ∧ T.IsPathCover P := by
  have hne : {k | ∃ P : Finset (Finset α), P.card = k ∧ T.IsPathCover P}.Nonempty := by
    refine ⟨_, Finset.univ.image (fun v : α => ({v} : Finset α)), rfl, ?_, ?_, ?_⟩
    · intro s1 h1 s2 h2 hne
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp h2
      rw [Finset.disjoint_singleton]
      rintro rfl
      exact hne rfl
    · intro v _
      exact Finset.mem_biUnion.mpr
        ⟨{v}, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩, by simp⟩
    · intro s hs
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨a, a, Walk.nil, Walk.IsPath.nil, by simp⟩
  obtain ⟨P, hP⟩ := Nat.sInf_mem hne
  exact ⟨P, hP.1, hP.2⟩

lemma pathCover_le_two_cases [Nonempty α] {P : Finset (Finset α)} (hP : T.IsPathCover P)
    (hcard : P.card ≤ 2) :
    (∃ (u v : α) (p : T.Walk u v), p.IsPath ∧ ∀ w, w ∈ p.support) ∨
    (∃ (u1 v1 u2 v2 : α) (p1 : T.Walk u1 v1) (p2 : T.Walk u2 v2), p1.IsPath ∧ p2.IsPath ∧
      (∀ w, w ∈ p1.support ∨ w ∈ p2.support) ∧ (∀ w, w ∈ p1.support → w ∉ p2.support)) := by
  obtain ⟨hdis, hcov, hpath⟩ := hP
  have hcov' : ∀ w, ∃ s ∈ P, w ∈ s := fun w => by
    simpa using hcov (Finset.mem_univ w)
  have h0 : P.card ≠ 0 := by
    intro h
    rw [Finset.card_eq_zero] at h
    obtain ⟨w⟩ := ‹Nonempty α›
    obtain ⟨s, hs, -⟩ := hcov' w
    simp [h] at hs
  have h12 : P.card = 1 ∨ P.card = 2 := by omega
  rcases h12 with h | h
  · left
    obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp h
    obtain ⟨u, v, p, hp, hs⟩ := hpath s (Finset.mem_singleton_self s)
    refine ⟨u, v, p, hp, fun w => ?_⟩
    obtain ⟨s', hs', hw⟩ := hcov' w
    rw [Finset.mem_singleton] at hs'
    rw [hs', hs] at hw
    exact List.mem_toFinset.mp hw
  · right
    obtain ⟨s1, s2, hne, rfl⟩ := Finset.card_eq_two.mp h
    obtain ⟨u1, v1, p1, hp1, hs1⟩ := hpath s1 (by simp)
    obtain ⟨u2, v2, p2, hp2, hs2⟩ := hpath s2 (by simp)
    refine ⟨u1, v1, u2, v2, p1, p2, hp1, hp2, fun w => ?_, fun w h1 h2 => ?_⟩
    · obtain ⟨s', hs', hw⟩ := hcov' w
      rw [Finset.mem_insert, Finset.mem_singleton] at hs'
      rcases hs' with e | e
      · left
        rw [e, hs1] at hw
        exact List.mem_toFinset.mp hw
      · right
        rw [e, hs2] at hw
        exact List.mem_toFinset.mp hw
    · have hd := hdis s1 (by simp) s2 (by simp) hne
      refine Finset.disjoint_left.mp hd (?_ : w ∈ s1) ?_
      · rw [hs1]; exact List.mem_toFinset.mpr h1
      · rw [hs2]; exact List.mem_toFinset.mpr h2

/-- Max degree bound from a path cover: any set of neighbours of `c` has at most `|P|+1` elements. -/
lemma nbr_card_le (hT : T.IsAcyclic) {P : Finset (Finset α)} (hP : T.IsPathCover P) (c : α)
    (N : Finset α) (hN : ∀ w ∈ N, T.Adj c w) : N.card ≤ P.card + 1 := by
  obtain ⟨hdis, hcov, hpath⟩ := hP
  have hcov' : ∀ w, ∃ s ∈ P, w ∈ s := fun w => by
    simpa using hcov (Finset.mem_univ w)
  obtain ⟨sc, hsc, hcsc⟩ := hcov' c
  have hsub : N ⊆ P.biUnion (fun s => N.filter (fun w => w ∈ s)) := by
    intro w hw
    obtain ⟨s, hs, hws⟩ := hcov' w
    exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hw, hws⟩⟩
  have h1 : N.card ≤ ∑ s ∈ P, (N.filter (fun w => w ∈ s)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hin : (N.filter (fun w => w ∈ sc)).card ≤ 2 := by
    obtain ⟨u, v, p, hp, hs⟩ := hpath sc hsc
    have hc : c ∈ p.support := by
      rw [hs] at hcsc
      exact List.mem_toFinset.mp hcsc
    refine nbr_in_path_le_two hT hp hc _ ?_ ?_
    · intro w hw
      exact hN w (Finset.mem_filter.mp hw).1
    · intro w hw
      have h := (Finset.mem_filter.mp hw).2
      rw [hs] at h
      exact List.mem_toFinset.mp h
  have hout : ∀ s ∈ P.erase sc, (N.filter (fun w => w ∈ s)).card ≤ 1 := by
    intro s hs
    obtain ⟨hne, hsP⟩ := Finset.mem_erase.mp hs
    obtain ⟨u, v, p, hp, hs'⟩ := hpath s hsP
    have hc : c ∉ p.support := by
      intro h
      refine Finset.disjoint_left.mp (hdis s hsP sc hsc hne) ?_ hcsc
      rw [hs']
      exact List.mem_toFinset.mpr h
    refine nbr_out_path_le_one hT hp hc _ ?_ ?_
    · intro w hw
      exact hN w (Finset.mem_filter.mp hw).1
    · intro w hw
      have h := (Finset.mem_filter.mp hw).2
      rw [hs'] at h
      exact List.mem_toFinset.mp h
  have h4 : ∑ s ∈ P, (N.filter (fun w => w ∈ s)).card
      = (N.filter (fun w => w ∈ sc)).card
        + ∑ s ∈ P.erase sc, (N.filter (fun w => w ∈ s)).card :=
    (Finset.add_sum_erase P (fun s => (N.filter (fun w => w ∈ s)).card) hsc).symm
  have h2 : ∑ s ∈ P.erase sc, (N.filter (fun w => w ∈ s)).card ≤ (P.erase sc).card :=
    (Finset.sum_le_card_nsmul _ _ 1 hout).trans_eq (by simp)
  have h3 : (P.erase sc).card + 1 = P.card := Finset.card_erase_add_one hsc
  omega

/-- `n ≤ |D| · Δ` for a total dominating set. -/
lemma card_le_tds_mul (m : ℕ) (hdeg : ∀ (c : α) (N : Finset α), (∀ w ∈ N, T.Adj c w) → N.card ≤ m)
    (D : Finset α) (hD : T.IsTotalDominating (D : Set α)) :
    Fintype.card α ≤ D.card * m := by
  choose f hfD hf using hD
  have h := Finset.card_le_mul_card_image_of_maps_to (s := Finset.univ) (t := D) (f := f)
    (fun v _ => Finset.mem_coe.mp (hfD v)) m (by
      intro d _
      apply hdeg d
      intro w hw
      have h := (Finset.mem_filter.mp hw).2
      rw [← h]
      exact (hf w).symm)
  rw [Finset.card_univ] at h
  rw [mul_comm]
  exact h

/-- Bipartite bound `2τ ≤ n`. -/
lemma two_vc_le_card (hT : T.IsAcyclic) : 2 * T.vertexCoverNum.toNat ≤ Fintype.card α := by
  obtain ⟨c⟩ := hT.colorable_two
  have key : ∀ a b : Fin 2, a ≠ b → (a = 0 ∨ b = 0) ∧ (¬ a = 0 ∨ ¬ b = 0) := by decide
  have hA : T.IsVertexCover
      ((Finset.univ.filter (fun v => c v = 0) : Finset α) : Set α) := by
    intro x y hxy
    have h := (key _ _ (c.valid hxy)).1
    simpa using h
  have hB : T.IsVertexCover
      ((Finset.univ.filter (fun v => ¬ c v = 0) : Finset α) : Set α) := by
    intro x y hxy
    have h := (key _ _ (c.valid hxy)).2
    simpa using h
  have h1 := vc_le _ hA
  have h2 := vc_le _ hB
  have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
    (fun v => c v = 0)
  rw [Finset.card_univ] at h3
  omega


/-- The parity class `a` of a path has at most `cnt p.length a` vertices. -/
lemma parSet_card {u v : α} (p : T.Walk u v) (a : ℕ) : (parSet p a).card ≤ cnt p.length a :=
  Finset.card_image_le

/-! ## Assembly -/

lemma single_path_bound (hT : T.IsAcyclic) {u v : α} {p : T.Walk u v} (hp : p.IsPath)
    (hcov : ∀ w, w ∈ p.support) (D : Finset α) (hD : T.IsTotalDominating (D : Set α)) :
    T.vertexCoverNum.toNat ≤ D.card := by
  have hdom : ∀ i ≤ p.length, idom (idx p D) i := by
    intro i hi
    obtain ⟨w, hwD, hadj⟩ := hD (p.getVert i)
    exact idx_dom hT hp D hi hwD (hcov w) hadj
  have h1 := idx_count_all p.length (idx p D) (idx_le p D) hdom
  have h2 := idx_card hp D
  have h3 : (D.filter (fun w => w ∈ p.support)).card ≤ D.card := Finset.card_filter_le _ _
  have hC : T.IsVertexCover ((parSet p 1 : Finset α) : Set α) := by
    intro x y hxy
    exact_mod_cast parSet_cover hT hp (by norm_num) (hcov x) (hcov y) hxy
  have h4 := vc_le _ hC
  have h5 := parSet_card p 1
  rw [cnt_one] at h5
  omega

lemma two_path_bound (hT : T.IsTree) {u1 v1 u2 v2 : α} {p1 : T.Walk u1 v1} {p2 : T.Walk u2 v2}
    (hp1 : p1.IsPath) (hp2 : p2.IsPath) (hcov : ∀ w, w ∈ p1.support ∨ w ∈ p2.support)
    (hdisj : ∀ w, w ∈ p1.support → w ∉ p2.support)
    (D : Finset α) (hD : T.IsTotalDominating (D : Set α)) :
    T.vertexCoverNum.toNat ≤ D.card := by
  have hA := hT.2
  obtain ⟨x, hx, y, hy, hxy⟩ := cross_exists hT.1 p1 p2 hcov hdisj
  obtain ⟨i0, hi0x, hi0⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  obtain ⟨j0, hj0y, hj0⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  have hdisj' : ∀ w, w ∈ p2.support → w ∉ p1.support := fun w h2 h1 => hdisj w h1 h2
  have domI : ∀ i ≤ p1.length, idom (idx p1 D) i ∨ (i = i0 ∧ j0 ∈ idx p2 D) := by
    intro i hi
    obtain ⟨w, hwD, hadj⟩ := hD (p1.getVert i)
    rcases hcov w with hw | hw
    · exact Or.inl (idx_dom hA hp1 D hi hwD hw hadj)
    · obtain ⟨h1, h2⟩ := cross_unique hA hp1 hp2 hdisj (p1.getVert_mem_support i) hx hw hy hadj hxy
      refine Or.inr ⟨hp1.getVert_injOn (by simpa using hi) (by simpa using hi0) (h1.trans hi0x.symm), ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [hj0y, ← h2]; exact hwD
  have domJ : ∀ j ≤ p2.length, idom (idx p2 D) j ∨ (j = j0 ∧ i0 ∈ idx p1 D) := by
    intro j hj
    obtain ⟨w, hwD, hadj⟩ := hD (p2.getVert j)
    rcases hcov w with hw | hw
    · obtain ⟨h1, h2⟩ := cross_unique hA hp1 hp2 hdisj hw hx (p2.getVert_mem_support j) hy
        hadj.symm hxy
      refine Or.inr ⟨hp2.getVert_injOn (by simpa using hj) (by simpa using hj0) (h2.trans hj0y.symm), ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [hi0x, ← h1]; exact hwD
    · exact Or.inl (idx_dom hA hp2 D hj hwD hw hadj)
  obtain ⟨a, b, ha, hb, hor, hle⟩ := model_two p1.length p2.length i0 j0 (idx p1 D) (idx p2 D)
    (idx_le p1 D) (idx_le p2 D) hi0 hj0 domI domJ
  have hC : T.IsVertexCover ((parSet p1 a ∪ parSet p2 b : Finset α) : Set α) := by
    have key : ∀ s t : α, s ∈ p1.support → t ∈ p2.support → T.Adj s t →
        s ∈ parSet p1 a ∪ parSet p2 b ∨ t ∈ parSet p1 a ∪ parSet p2 b := by
      intro s t hs ht hst
      obtain ⟨h1, h2⟩ := cross_unique hA hp1 hp2 hdisj hs hx ht hy hst hxy
      rcases hor with h | h
      · left; rw [h1, ← hi0x]
        exact Finset.mem_union_left _ (mem_parSet p1 hi0 h.symm)
      · right; rw [h2, ← hj0y]
        exact Finset.mem_union_right _ (mem_parSet p2 hj0 h.symm)
    intro s t hst
    simp only [Finset.mem_coe]
    rcases hcov s with hs | hs <;> rcases hcov t with ht | ht
    · rcases parSet_cover hA hp1 ha hs ht hst with h | h
      · exact Or.inl (Finset.mem_union_left _ h)
      · exact Or.inr (Finset.mem_union_left _ h)
    · exact key s t hs ht hst
    · exact (key t s ht hs hst.symm).symm
    · rcases parSet_cover hA hp2 hb hs ht hst with h | h
      · exact Or.inl (Finset.mem_union_right _ h)
      · exact Or.inr (Finset.mem_union_right _ h)
  have h4 := vc_le _ hC
  have h5 : (parSet p1 a ∪ parSet p2 b).card ≤ cnt p1.length a + cnt p2.length b :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (parSet_card p1 a) (parSet_card p2 b))
  have h6 : (D.filter (fun w => w ∈ p1.support)).card + (D.filter (fun w => w ∈ p2.support)).card
      ≤ D.card := by
    rw [← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    · rw [Finset.disjoint_filter]
      exact fun w _ h1 => hdisj w h1
  have h7 := idx_card hp1 D
  have h8 := idx_card hp2 D
  omega

/-! ## Target 1: two_paths -/

theorem two_paths_bound {α : Type*} [Fintype α] [DecidableEq α] (T : SimpleGraph α) (hT : T.IsTree)
    (hn : 2 ≤ Fintype.card α) (hp : T.pathCoverNumber ≤ 2) :
    T.vertexCoverNum.toNat ≤ T.totalDominationNumber := by
  obtain ⟨D, hD, hDc⟩ := exists_tds hT hn
  obtain ⟨P, hPc, hP⟩ := exists_pathCover T
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  rw [← hDc]
  rcases pathCover_le_two_cases hP (by omega) with ⟨u, v, p, hp, hcov⟩ |
    ⟨u1, v1, u2, v2, p1, p2, hp1, hp2, hcov, hdisj⟩
  · exact single_path_bound hT.2 hp hcov D hD
  · exact two_path_bound hT hp1 hp2 hcov hdisj D hD

/-! ## Target 2: regularized -/

theorem regularized_bound {α : Type*} [Fintype α] [DecidableEq α] (T : SimpleGraph α) (hT : T.IsTree)
    (hn : 2 ≤ Fintype.card α) :
    T.vertexCoverNum.toNat ≤ T.totalDominationNumber * max 1 (T.pathCoverNumber - 1) := by
  by_cases hp : T.pathCoverNumber ≤ 2
  · have h1 := two_paths_bound T hT hn hp
    have h2 : 1 ≤ max 1 (T.pathCoverNumber - 1) := le_max_left _ _
    calc T.vertexCoverNum.toNat ≤ T.totalDominationNumber * 1 := by simpa using h1
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  · obtain ⟨D, hD, hDc⟩ := exists_tds hT hn
    obtain ⟨P, hPc, hP⟩ := exists_pathCover T
    have h1 := card_le_tds_mul (P.card + 1) (fun c N hN => nbr_card_le hT.2 hP c N hN) D hD
    have h2 := two_vc_le_card hT.2
    rw [hDc, hPc] at h1
    obtain ⟨k, hk⟩ : ∃ k, T.pathCoverNumber = k + 3 := ⟨T.pathCoverNumber - 3, by omega⟩
    rw [hk] at h1 ⊢
    have h3 : max 1 (k + 3 - 1) = k + 2 := by omega
    rw [h3]
    nlinarith [Nat.zero_le (T.totalDominationNumber * k)]

/-! ## Target 3: conjecture372 -/

theorem solution {α : Type*} [Fintype α] [DecidableEq α] (T : SimpleGraph α) (hT : T.IsTree)
    (hn : 2 < Fintype.card α) (hp : 2 ≤ T.pathCoverNumber) :
    (T.vertexCoverNum.toNat : ℝ) / ((T.pathCoverNumber : ℝ) - 1) ≤ T.totalDominationNumber := by
  have h := regularized_bound T hT (by omega)
  have h3 : max 1 (T.pathCoverNumber - 1) = T.pathCoverNumber - 1 := by omega
  rw [h3] at h
  have hpos : (0 : ℝ) < (T.pathCoverNumber : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (T.pathCoverNumber : ℝ) := by exact_mod_cast hp
    linarith
  rw [div_le_iff₀ hpos]
  have hc : ((T.pathCoverNumber - 1 : ℕ) : ℝ) = (T.pathCoverNumber : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [← hc]
  exact_mod_cast h

end FrontierAttempt
