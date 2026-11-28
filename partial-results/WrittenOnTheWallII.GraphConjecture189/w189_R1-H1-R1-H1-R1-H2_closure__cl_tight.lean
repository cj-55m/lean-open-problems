import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1_H1_R1
import Mathlib

open SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1_H1_R1

namespace OMA.Closure189

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma two_step (hc : G.Connected) {a c b : V} (h1 : G.Adj a c) (h2 : G.Adj c b) :
    G.dist a b ≤ 2 := by
  have htri := hc.dist_triangle (u := a) (v := c) (w := b)
  rw [dist_eq_one_iff_adj.mpr h1, dist_eq_one_iff_adj.mpr h2] at htri
  exact htri

lemma far_exists [DecidableRel G.Adj] {s : ℕ} (heven : ∀ x, distEven G x ≤ 1 + s)
    (hn : Fintype.card V = 2 * s + 2) {z : V} (hz : G.degree z = s) :
    ∃ y, 2 < G.dist z y := by
  by_contra h
  have h' : ∀ x, G.dist z x ≤ 2 := fun x => not_lt.mp (fun hx => h ⟨x, hx⟩)
  have h1 := order_from_center h'
  have h2 := heven z
  omega

lemma part [DecidableRel G.Adj] (hc : G.Connected) {s : ℕ}
    (hn : Fintype.card V = 2 * s + 2) {x y : V}
    (hx : G.degree x = s) (hy : G.degree y = s) (hfar : 2 < G.dist x y) (p : V) :
    p = x ∨ G.Adj x p ∨ p = y ∨ G.Adj y p := by
  classical
  let X := insert x (G.neighborFinset x)
  let Y := insert y (G.neighborFinset y)
  have hX : X.card = s + 1 := by
    rw [Finset.card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, hx]
  have hY : Y.card = s + 1 := by
    rw [Finset.card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, hy]
  have hdis : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [X, Y, Finset.mem_insert, mem_neighborFinset] at hq hq'
    rcases hq with hq | hq <;> rcases hq' with hq' | hq'
    · rw [← hq, ← hq'] at hfar
      simp at hfar
    · rw [hq] at hq'
      rw [dist_eq_one_iff_adj.mpr hq'.symm] at hfar
      omega
    · rw [hq'] at hq
      rw [dist_eq_one_iff_adj.mpr hq] at hfar
      omega
    · have := two_step hc hq hq'.symm
      omega
  have hU : X ∪ Y = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdis, hX, hY, hn]
    omega
  have hp : p ∈ X ∪ Y := hU ▸ Finset.mem_univ p
  simp only [X, Y, Finset.mem_union, Finset.mem_insert, mem_neighborFinset] at hp
  tauto

lemma regular_path [DecidableRel G.Adj] (hc : G.Connected) {s : ℕ}
    (heven : ∀ x, distEven G x ≤ 1 + s) (hn : Fintype.card V = 2 * s + 2)
    {v u w : V} (huw : u ≠ w) (neigh : ∀ x, G.Adj v x ↔ x = u ∨ x = w)
    (hreg : ∀ z, z ≠ v → G.degree z = s) (hs : 2 ≤ s) :
    ∃ l : List V, l.Nodup ∧ (∀ x, x ∈ l) ∧ l.IsChain G.Adj := by
  classical
  have hu : G.Adj v u := (neigh u).mpr (Or.inl rfl)
  have hw : G.Adj v w := (neigh w).mpr (Or.inr rfl)
  have claimA : ∀ u' w' : V, G.Adj v u' → (∀ x, G.Adj v x → x = u' ∨ x = w') →
      ∀ a, G.Adj u' a → a ≠ v → a ≠ w' → 2 < G.dist a w' := by
    intro u' w' hu' hnb a ha hav haw
    obtain ⟨y, hy⟩ := far_exists heven hn (hreg a hav)
    have hyv : y ≠ v := by
      intro h
      rw [h] at hy
      have := two_step hc ha.symm hu'.symm
      omega
    rcases part hc hn (hreg a hav) (hreg y hyv) hy v with h | h | h | h
    · exact (hav h.symm).elim
    · rcases hnb a h.symm with h' | h'
      · exact (ha.ne h'.symm).elim
      · exact (haw h').elim
    · exact (hyv h.symm).elim
    · rcases hnb y h.symm with h' | h'
      · rw [h', dist_eq_one_iff_adj.mpr ha.symm] at hy
        omega
      · rw [h'] at hy
        exact hy
  by_cases hadj : G.Adj u w
  · exfalso
    have closeU : ∀ a, G.Adj u a → a = v ∨ a = w := by
      intro a ha
      by_contra hcon
      obtain ⟨h1, h2⟩ := not_or.mp hcon
      have := claimA u w hu (fun x hx => (neigh x).mp hx) a ha h1 h2
      have := two_step hc ha.symm hadj
      omega
    have closeW : ∀ a, G.Adj w a → a = v ∨ a = u := by
      intro a ha
      by_contra hcon
      obtain ⟨h1, h2⟩ := not_or.mp hcon
      have := claimA w u hw (fun x hx => ((neigh x).mp hx).symm) a ha h1 h2
      have := two_step hc ha.symm hadj.symm
      omega
    obtain ⟨y, hy⟩ := far_exists heven hn (hreg u hu.ne.symm)
    obtain ⟨p⟩ := hc.preconnected u y
    have hyS : y ∉ ({u, v, w} : Set V) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (h | h | h)
      · rw [h] at hy
        simp at hy
      · rw [h, dist_eq_one_iff_adj.mpr hu.symm] at hy
        omega
      · rw [h, dist_eq_one_iff_adj.mpr hadj] at hy
        omega
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart ({u, v, w} : Set V) (by simp) hyS
    have had := d.adj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd1 hd2
    rcases hd1 with h | h | h
    · rw [h] at had
      have := closeU _ had
      tauto
    · rw [h] at had
      have := (neigh _).mp had
      tauto
    · rw [h] at had
      have := closeW _ had
      tauto
  · have hdu := hreg u hu.ne.symm
    have hdw := hreg w hw.ne.symm
    let A := (G.neighborFinset u).erase v
    let C := (G.neighborFinset w).erase v
    have memA (x : V) : x ∈ A ↔ x ≠ v ∧ G.Adj u x := by simp [A]
    have memC (x : V) : x ∈ C ↔ x ≠ v ∧ G.Adj w x := by simp [C]
    have hA : A.card = s - 1 := by
      simp [A, Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr hu.symm), hdu]
    have hC : C.card = s - 1 := by
      simp [C, Finset.card_erase_of_mem ((G.mem_neighborFinset w v).mpr hw.symm), hdw]
    have farA : ∀ a ∈ A, 2 < G.dist a w := by
      intro a ha
      obtain ⟨hav, hua⟩ := (memA a).mp ha
      exact claimA u w hu (fun x hx => (neigh x).mp hx) a hua hav (fun h => hadj (h ▸ hua))
    have farC : ∀ c ∈ C, 2 < G.dist c u := by
      intro c hc'
      obtain ⟨hcv, hwc⟩ := (memC c).mp hc'
      exact claimA w u hw (fun x hx => ((neigh x).mp hx).symm) c hwc hcv
        (fun h => hadj (h ▸ hwc).symm)
    have partA : ∀ a ∈ A, ∀ p, p = a ∨ G.Adj a p ∨ p = w ∨ G.Adj w p := fun a ha p =>
      part hc hn (hreg a ((memA a).mp ha).1) hdw (farA a ha) p
    have partC : ∀ c ∈ C, ∀ p, p = c ∨ G.Adj c p ∨ p = u ∨ G.Adj u p := fun c hc' p =>
      part hc hn (hreg c ((memC c).mp hc').1) hdu (farC c hc') p
    have nwA : ∀ a ∈ A, ¬ G.Adj w a := by
      intro a ha h
      have := farA a ha
      rw [dist_eq_one_iff_adj.mpr h.symm] at this
      omega
    have nuC : ∀ c ∈ C, ¬ G.Adj u c := by
      intro c hc' h
      have := farC c hc'
      rw [dist_eq_one_iff_adj.mpr h.symm] at this
      omega
    have exA : ∀ a ∈ A, a ≠ u ∧ a ≠ v ∧ a ≠ w ∧ a ∉ C := by
      intro a ha
      obtain ⟨hav, hua⟩ := (memA a).mp ha
      refine ⟨hua.ne.symm, hav, fun h => hadj (h ▸ hua), fun h => nwA a ha ((memC a).mp h).2⟩
    have exC : ∀ c ∈ C, c ≠ u ∧ c ≠ v ∧ c ≠ w := by
      intro c hc'
      obtain ⟨hcv, hwc⟩ := (memC c).mp hc'
      exact ⟨fun h => hadj (h ▸ hwc).symm, hcv, hwc.ne.symm⟩
    have cliqueA : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → G.Adj a a' := by
      intro a ha a' ha' hne
      rcases partA a ha a' with h | h | h | h
      · exact (hne h.symm).elim
      · exact h
      · exact ((exA a' ha').2.2.1 h).elim
      · exact (nwA a' ha' h).elim
    have cliqueC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → G.Adj c c' := by
      intro c hc' c' hc'' hne
      rcases partC c hc' c' with h | h | h | h
      · exact (hne h.symm).elim
      · exact h
      · exact ((exC c' hc'').1 h).elim
      · exact (nuC c' hc'' h).elim
    let S : Finset V := (A ∪ C) ∪ {u, v, w}
    have hdAC : Disjoint A C := Finset.disjoint_left.mpr (fun x hx hx' => (exA x hx).2.2.2 hx')
    have h3 : ({u, v, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hu.ne.symm, huw]), Finset.card_pair hw.ne]
    have hd3 : Disjoint (A ∪ C) {u, v, w} := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hx'
      rcases hx with hx | hx
      · obtain ⟨h1, h2, h4, -⟩ := exA x hx
        rcases hx' with h | h | h
        · exact h1 h
        · exact h2 h
        · exact h4 h
      · obtain ⟨h1, h2, h4⟩ := exC x hx
        rcases hx' with h | h | h
        · exact h1 h
        · exact h2 h
        · exact h4 h
    have hS : S.card = 2 * s + 1 := by
      rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hdAC, hA, hC, h3]
      omega
    have hcomp : Sᶜ.card = 1 := by
      rw [Finset.card_compl, hS, hn]
      omega
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcomp
    have hrS : r ∉ S := by
      have : r ∈ Sᶜ := by rw [hr]; simp
      exact Finset.mem_compl.mp this
    have hcovS : ∀ x, x ∈ S ∨ x = r := by
      intro x
      by_cases hx : x ∈ S
      · exact Or.inl hx
      · right
        have : x ∈ Sᶜ := Finset.mem_compl.mpr hx
        rw [hr] at this
        simpa using this
    have memS (x : V) : x ∈ S ↔ (x ∈ A ∨ x ∈ C) ∨ x = u ∨ x = v ∨ x = w := by
      simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    have hrn : r ∉ A ∧ r ∉ C ∧ r ≠ u ∧ r ≠ v ∧ r ≠ w :=
      ⟨fun h => hrS ((memS r).mpr (Or.inl (Or.inl h))),
        fun h => hrS ((memS r).mpr (Or.inl (Or.inr h))),
        fun h => hrS ((memS r).mpr (Or.inr (Or.inl h))),
        fun h => hrS ((memS r).mpr (Or.inr (Or.inr (Or.inl h)))),
        fun h => hrS ((memS r).mpr (Or.inr (Or.inr (Or.inr h))))⟩
    have radj : ∀ a ∈ A, G.Adj r a := by
      intro a ha
      rcases partA a ha r with h | h | h | h
      · exact (hrn.1 (h ▸ ha)).elim
      · exact h.symm
      · exact (hrn.2.2.2.2 h).elim
      · exact (hrn.2.1 ((memC r).mpr ⟨hrn.2.2.2.1, h⟩)).elim
    have chA : A.toList.IsChain G.Adj := by
      apply List.IsChain.imp_of_mem_imp _ (List.Pairwise.isChain (Finset.nodup_toList A))
      intro x y hx hy hxy
      exact cliqueA x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) hxy
    have chC : C.toList.IsChain G.Adj := by
      apply List.IsChain.imp_of_mem_imp _ (List.Pairwise.isChain (Finset.nodup_toList C))
      intro x y hx hy hxy
      exact cliqueC x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) hxy
    have hne : A.toList ≠ [] := by
      intro h
      have h0 : A.toList.length = 0 := by rw [h]; rfl
      rw [Finset.length_toList] at h0
      omega
    obtain ⟨a0, t, hl⟩ := List.exists_cons_of_ne_nil hne
    have ha0 : a0 ∈ A := Finset.mem_toList.mp (by rw [hl]; simp)
    have ndC : (u :: v :: w :: C.toList).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr
        ⟨?_, Finset.nodup_toList C⟩⟩⟩
      · simp only [List.mem_cons, Finset.mem_toList]
        rintro (h | h | h)
        · exact hu.ne h.symm
        · exact huw h
        · exact (exC u h).1 rfl
      · simp only [List.mem_cons, Finset.mem_toList]
        rintro (h | h)
        · exact hw.ne h
        · exact (exC v h).2.1 rfl
      · simp only [Finset.mem_toList]
        intro h
        exact (exC w h).2.2 rfl
    have ndAC : (A.toList ++ u :: v :: w :: C.toList).Nodup := by
      refine List.Nodup.append (Finset.nodup_toList A) ndC ?_
      intro x hx hx'
      have hxA := Finset.mem_toList.mp hx
      obtain ⟨h1, h2, h4, h5⟩ := exA x hxA
      simp only [List.mem_cons, Finset.mem_toList] at hx'
      rcases hx' with h | h | h | h
      · exact h1 h
      · exact h2 h
      · exact h4 h
      · exact h5 h
    refine ⟨r :: (A.toList ++ u :: v :: w :: C.toList), List.nodup_cons.mpr ⟨?_, ndAC⟩, ?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons, Finset.mem_toList]
      rintro (h | h | h | h | h)
      · exact hrn.1 h
      · exact hrn.2.2.1 h
      · exact hrn.2.2.2.1 h
      · exact hrn.2.2.2.2 h
      · exact hrn.2.1 h
    · intro x
      rcases hcovS x with h | h
      · rcases (memS x).mp h with (h | h) | h | h | h <;> simp [h]
      · simp [h]
    · refine List.isChain_cons.mpr ⟨?_, List.isChain_append.2 ⟨chA, ?_, ?_⟩⟩
      · intro y hy
        rw [hl] at hy
        have he : y = a0 := by simpa [eq_comm] using hy
        rw [he]
        exact radj a0 ha0
      · refine List.isChain_cons.mpr ⟨?_, List.isChain_cons.mpr ⟨?_, List.isChain_cons.mpr
          ⟨?_, chC⟩⟩⟩
        · intro y hy
          have he : y = v := by simpa [eq_comm] using hy
          rw [he]
          exact hu.symm
        · intro y hy
          have he : y = w := by simpa [eq_comm] using hy
          rw [he]
          exact hw
        · intro y hy
          exact ((memC y).mp (Finset.mem_toList.mp (List.mem_of_mem_head? hy))).2
      · intro x hx y hy
        have he : y = u := by simpa [eq_comm] using hy
        rw [he]
        exact ((memA x).mp (Finset.mem_toList.mp (List.mem_of_mem_getLast? hx))).2.symm

/-- The whole order-`2s+2` case: no diameter, Hall, triangle or eccentricity hypothesis needed. -/
theorem trace_tight [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hm2 : G.minDegree = 2)
    (heven : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    (hn : Fintype.card V = 2 * G.secondSmallestDegree + 2)
    (v u w : V) (huw : u ≠ w) (hnb : G.neighborFinset v = {u,w}) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  have neigh (x : V) : G.Adj v x ↔ x = u ∨ x = w := by
    rw [← G.mem_neighborFinset, hnb]
    simp
  have hu := (neigh u).mpr (Or.inl rfl)
  have hw := (neigh w).mpr (Or.inr rfl)
  have hdv : G.degree v = 2 := by
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_pair huw]
  have hv : G.degree v = G.minDegree := by rw [hm2, hdv]
  have hlow {x : V} (hx : x ≠ v) : G.secondSmallestDegree ≤ G.degree x :=
    high_off_minimum hv hx
  apply hamiltonian_of_spanning_path
  by_contra hno
  obtain ⟨H, hGH, hH, hsat⟩ := maximal_nontraceable hno
  have hGle (x : V) : G.degree x ≤ H.degree x := degree_le_of_le hGH
  have hback {z p : V} (hz : G.degree z = H.degree z) (hp : H.Adj z p) : G.Adj z p := by
    by_contra h
    have := degree_grows_of_new_edge hGH hp h
    omega
  have hbig {b : V} (hb : b ≠ v) (hdb : H.degree b ≠ G.secondSmallestDegree) {p : V}
      (hp : p ≠ v) (hpb : p ≠ b) : H.Adj b p := by
    by_contra h
    have h1 := hsat b p hpb.symm h
    have h2 := hlow hb
    have h3 := hlow hp
    have h4 := hGle b
    have h5 := hGle p
    omega
  have hreg : ∀ z, z ≠ v → H.degree z = G.secondSmallestDegree := by
    by_contra hcon
    obtain ⟨b, hbv, hdb⟩ : ∃ b, b ≠ v ∧ H.degree b ≠ G.secondSmallestDegree := by
      by_contra hne
      apply hcon
      intro z hz
      by_contra hz'
      exact hne ⟨z, hz, hz'⟩
    have hpair : ∃ x y, x ≠ v ∧ y ≠ v ∧ x ≠ y ∧ ¬ H.Adj x y := by
      by_contra hall
      apply hH (path_of_clique_off_vertex (hGH hu) ?_)
      intro x hx y hy hxy
      by_contra h
      exact hall ⟨x, y, hx, hy, hxy, h⟩
    obtain ⟨x0, y0, hx0, hy0, hxy0, hnadj⟩ := hpair
    have hdx0 : H.degree x0 = G.secondSmallestDegree := by
      have h1 := hsat x0 y0 hxy0 hnadj
      have h2 := hlow hx0
      have h3 := hlow hy0
      have h4 := hGle x0
      have h5 := hGle y0
      omega
    have tightfar : ∀ t, t ≠ v → H.degree t = G.secondSmallestDegree → 2 < G.dist t v := by
      intro t htv hdt
      have hGt : G.degree t = G.secondSmallestDegree :=
        le_antisymm ((hGle t).trans hdt.le) (hlow htv)
      obtain ⟨z, hz⟩ := far_exists heven hn hGt
      by_cases hzv : z = v
      · exact hzv ▸ hz
      exfalso
      have htb : t ≠ b := fun h => hdb (h ▸ hdt)
      have hGtb : G.Adj t b := hback (hGt.trans hdt.symm) (hbig hbv hdb htv htb).symm
      by_cases hzb : z = b
      · rw [hzb, dist_eq_one_iff_adj.mpr hGtb] at hz
        omega
      by_cases hdz : H.degree z = G.secondSmallestDegree
      · have hGz : G.degree z = G.secondSmallestDegree :=
          le_antisymm ((hGle z).trans hdz.le) (hlow hzv)
        have hGzb : G.Adj z b := hback (hGz.trans hdz.symm) (hbig hbv hdb hzv hzb).symm
        have := two_step hc hGtb hGzb.symm
        omega
      · have hzt : z ≠ t := fun h => hdz (h ▸ hdt)
        have hGtz : G.Adj t z := hback (hGt.trans hdt.symm) (hbig hzv hdz htv hzt.symm).symm
        rw [dist_eq_one_iff_adj.mpr hGtz] at hz
        omega
    have hx0far := tightfar x0 hx0 hdx0
    by_cases hdu : H.degree u = G.secondSmallestDegree
    · have h1 := tightfar u hu.ne.symm hdu
      rw [dist_eq_one_iff_adj.mpr hu.symm] at h1
      omega
    · have hx0u : x0 ≠ u := fun h => hdu (h ▸ hdx0)
      have hGx0 : G.degree x0 = G.secondSmallestDegree :=
        le_antisymm ((hGle x0).trans hdx0.le) (hlow hx0)
      have h1 : G.Adj x0 u := hback (hGx0.trans hdx0.symm) (hbig hu.ne.symm hdu hx0 hx0u).symm
      have h2 := two_step hc h1 hu.symm
      omega
  have hregG : ∀ z, z ≠ v → G.degree z = G.secondSmallestDegree := fun z hz =>
    le_antisymm ((hGle z).trans (hreg z hz).le) (hlow hz)
  have hs2 : 2 ≤ G.secondSmallestDegree := by
    have h1 := G.minDegree_le_degree u
    rw [hm2, hregG u hu.ne.symm] at h1
    exact h1
  exact hno (regular_path hc heven hn huw neigh hregG hs2)

/-- Residual: order at least `2s+3`. -/
def H2b : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.diam = 3 → G.minDegree = 2 →
    (∀ x, distEven G x ≤ 1 + G.secondSmallestDegree) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) →
      I.card ≤ (Finset.univ.filter (fun x => ∃ a ∈ I, G.Adj a x)).card) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) →
    2 * G.secondSmallestDegree + 3 ≤ Fintype.card V →
    Fintype.card V ≤ 3 * (G.secondSmallestDegree + 1) →
    ∀ v u w : V, u ≠ w → G.neighborFinset v = {u,w} →
      (∃ x, G.dist u x = 3) → (∃ x, G.dist w x = 3) →
      ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem reduce : H2b → H2 := by
  intro hb V _ _ _ G _ hc hd hm2 heven hhall htri hlo hhi v u w huw hn hfu hfw
  by_cases heq : Fintype.card V = 2 * G.secondSmallestDegree + 2
  · exact trace_tight hc hm2 heven heq v u w huw hn
  · exact hb G hc hd hm2 heven hhall htri (by omega) hhi v u w huw hn hfu hfw

end OMA.Closure189
