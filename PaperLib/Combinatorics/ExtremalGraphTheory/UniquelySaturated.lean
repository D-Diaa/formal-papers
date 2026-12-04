module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Saturated and Uniquely Saturated Graphs

This module develops the theory of $H$-saturated and uniquely $H$-saturated graphs on canonical
`Mathlib` `SimpleGraph` carriers, culminating in the Cooper–Lenz–LeSaulnier–Wenger–West (2012)
classification of nonempty uniquely $K_3$-saturated graphs as stars or Moore graphs of diameter
$2$.

## Main declarations

* `SimpleGraph.IsSaturated`: `G` is `H`-saturated if `H.Free G` and adding any missing edge
  creates a copy of `H` (`isSaturated_def`, `isSaturated_iff`, `Iso.isSaturated_iff`).
* `SimpleGraph.IsUniquelySaturated`: `G` is uniquely `H`-saturated if `H.Free G` and adding any
  missing edge creates a unique subgraph isomorphic to `H` (`isUniquelySaturated_def`,
  `isUniquelySaturated_iff`, `IsUniquelySaturated.isSaturated`, `Iso.isUniquelySaturated_iff`,
  `isUniquelySaturated_iff_copyCount_eq_one`, `isUniquelySaturated_completeGraph_iff`).
* `SimpleGraph.IsMooreGraph`: `G` is a Moore graph of diameter `d` if `G.diam = d` and
  `G.girth = 2 * d + 1` (`isMooreGraph_def`, `isMooreGraph_iff`, `Iso.isMooreGraph_iff`).
* `SimpleGraph.isUniquelySaturated_completeGraph_three_iff`: a nonempty simple graph `G`
  is uniquely `K_3`-saturated if and only if `G` is a star graph `starGraph r` or a Moore graph
  of diameter `2`.
* Positive and negative witnesses:
  `SimpleGraph.isUniquelySaturated_starGraph_completeGraph_three`,
  `SimpleGraph.isMooreGraph_cycleGraph_five`,
  `SimpleGraph.isUniquelySaturated_cycleGraph_five_completeGraph_three`,
  `SimpleGraph.not_isUniquelySaturated_bot_fin_two_completeGraph_three`.

## References

* J. Cooper, J. Lenz, T. D. LeSaulnier, P. S. Wenger, and D. B. West,
  *Uniquely $C_4$-saturated graphs*, 2012.
-/

@[expose] public section

open Finset

namespace SimpleGraph

section Helpers

private lemma sup_fromEdgeSet_singleton_adj {V : Type*} {G : SimpleGraph V}
    {u v x y : V} (huv : u ≠ v) :
    (G ⊔ fromEdgeSet {s(u, v)}).Adj x y ↔
      G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  simp only [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩

private def isoSupFromEdgeSet {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (u v : V) :
    (G ⊔ fromEdgeSet {s(u, v)}) ≃g (G' ⊔ fromEdgeSet {s(e u, e v)}) where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by
    simp only [RelIso.coe_fn_toEquiv, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff,
      Sym2.eq_iff, e.map_rel_iff, e.injective.eq_iff, e.injective.ne_iff]

private lemma iso_ediam_eq {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') : G.ediam = G'.ediam := by
  simp only [ediam_eq_iSup_iSup_edist]
  have h1 : ∀ u : V, (⨆ v : V, G.edist u v) = ⨆ v' : V', G'.edist (e u) v' := fun u ↦ by
    calc (⨆ v : V, G.edist u v)
        = ⨆ v : V, G'.edist (e u) (e v) := iSup_congr fun v ↦ (e.edist_eq u v).symm
      _ = ⨆ v' : V', G'.edist (e u) v' := e.toEquiv.surjective.iSup_comp _
  calc (⨆ u : V, ⨆ v : V, G.edist u v)
      = ⨆ u : V, ⨆ v' : V', G'.edist (e u) v' := iSup_congr h1
    _ = ⨆ u' : V', ⨆ v' : V', G'.edist u' v' :=
      e.toEquiv.surjective.iSup_comp (fun u' ↦ ⨆ v' : V', G'.edist u' v')

private lemma iso_diam_eq {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') : G.diam = G'.diam := by
  simp only [diam, iso_ediam_eq e]

private lemma existsUnique_subgraph_iso_completeGraph_iff {V : Type*}
    (K : SimpleGraph V) (r : ℕ) :
    (∃! G' : K.Subgraph, Nonempty ((⊤ : SimpleGraph (Fin r)) ≃g G'.coe)) ↔
      ∃! s : Finset V, s.card = r ∧ K.IsClique (s : Set V) := by
  classical
  have toClique :
      ∀ G' : K.Subgraph, Nonempty ((⊤ : SimpleGraph (Fin r)) ≃g G'.coe) →
        ∃ s : Finset V, (s : Set V) = G'.verts ∧ s.card = r ∧ K.IsClique (s : Set V) := by
    rintro G' ⟨φ⟩
    have hfin : G'.verts.Finite := Finite.of_equiv _ φ.toEquiv
    refine ⟨hfin.toFinset, hfin.coe_toFinset, ?_, ?_⟩
    · have hfin' : Fintype G'.verts := hfin.fintype
      calc hfin.toFinset.card
          = Fintype.card G'.verts := Set.Finite.card_toFinset hfin
        _ = Fintype.card (Fin r) := Fintype.card_congr φ.toEquiv.symm
        _ = r := Fintype.card_fin r
    · intro x hx y hy hxy
      rw [hfin.coe_toFinset] at hx hy
      have hne : (⟨x, hx⟩ : G'.verts) ≠ ⟨y, hy⟩ := fun h ↦ hxy (congrArg Subtype.val h)
      have hadj : (⊤ : SimpleGraph (Fin r)).Adj (φ.symm ⟨x, hx⟩) (φ.symm ⟨y, hy⟩) :=
        φ.symm.injective.ne hne
      have hcoe : G'.coe.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
        simpa using φ.map_adj_iff.mpr hadj
      exact G'.adj_sub hcoe
  have eq_induce :
      ∀ G' : K.Subgraph, Nonempty ((⊤ : SimpleGraph (Fin r)) ≃g G'.coe) →
        G' = (⊤ : K.Subgraph).induce G'.verts := by
    rintro G' ⟨φ⟩
    refine Subgraph.IsInduced.induce_top_verts ?_ |>.symm
    intro u hu v hv huv
    have hne : (⟨u, hu⟩ : G'.verts) ≠ ⟨v, hv⟩ := fun h ↦ huv.ne (congrArg Subtype.val h)
    have hadj : (⊤ : SimpleGraph (Fin r)).Adj (φ.symm ⟨u, hu⟩) (φ.symm ⟨v, hv⟩) :=
      φ.symm.injective.ne hne
    simpa using φ.map_adj_iff.mpr hadj
  have ofClique :
      ∀ s : Finset V, s.card = r → K.IsClique (s : Set V) →
        Nonempty ((⊤ : SimpleGraph (Fin r)) ≃g ((⊤ : K.Subgraph).induce (s : Set V)).coe) := by
    intro s hcard hcl
    have hcoe : ((⊤ : K.Subgraph).induce (s : Set V)).coe = ⊤ := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      simp only [Subgraph.coe_adj, Subgraph.induce_adj, Subgraph.top_adj, top_adj, ne_eq,
        Subtype.mk.injEq]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.ne, fun hne ↦ ⟨hx, hy, hcl hx hy hne⟩⟩
    let e : Fin r ≃ ((⊤ : K.Subgraph).induce (s : Set V)).verts :=
      (finCongr hcard).symm.trans s.equivFin.symm
    refine ⟨{ toEquiv := e, map_rel_iff' := fun {a b} ↦ ?_ }⟩
    rw [hcoe]
    simp [e.injective.eq_iff]
  constructor
  · rintro ⟨G', hG', huniq⟩
    obtain ⟨s, hs_eq, hs_card, hs_cl⟩ := toClique G' hG'
    refine ⟨s, ⟨hs_card, hs_cl⟩, fun t ⟨ht_card, ht_cl⟩ ↦ ?_⟩
    have ht_eq := huniq ((⊤ : K.Subgraph).induce (t : Set V)) (ofClique t ht_card ht_cl)
    have hverts : (t : Set V) = (s : Set V) := by
      rw [hs_eq, ← ht_eq]
      rfl
    exact Finset.coe_injective hverts
  · rintro ⟨s, ⟨hs_card, hs_cl⟩, huniq⟩
    refine ⟨(⊤ : K.Subgraph).induce (s : Set V), ofClique s hs_card hs_cl, fun G' hG' ↦ ?_⟩
    obtain ⟨t, ht_eq, ht_card, ht_cl⟩ := toClique G' hG'
    have hts : t = s := huniq t ⟨ht_card, ht_cl⟩
    rw [eq_induce G' hG', ← ht_eq, hts]

end Helpers

section Saturation

/-- A simple graph `G` is **`H`-saturated** if `G` contains no copy of `H` (`H.Free G`), and
adding any missing edge `s(u, v)` to `G` produces a graph containing a copy of `H`. -/
def IsSaturated {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  H.Free G ∧
    ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → H ⊑ (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)})

/-- Definitional expansion of `SimpleGraph.IsSaturated`. -/
theorem isSaturated_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsSaturated H =
      (H.Free G ∧
        ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → H ⊑ (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)})) :=
  rfl

/-- Characterization of `SimpleGraph.IsSaturated`. -/
@[simp, grind =]
theorem isSaturated_iff {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsSaturated H ↔
      H.Free G ∧
        ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → H ⊑ (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) :=
  Iff.rfl

/-- Graph isomorphisms preserve `SimpleGraph.IsSaturated`. -/
theorem Iso.isSaturated_iff {V V' W : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} (e : G ≃g G') : G.IsSaturated H ↔ G'.IsSaturated H := by
  simp only [SimpleGraph.isSaturated_iff, free_congr_right e]
  refine and_congr_right fun _ ↦ ⟨fun h u' v' hne hnadj ↦ ?_, fun h u v hne hnadj ↦ ?_⟩
  · have hne' : e.symm u' ≠ e.symm v' := e.symm.injective.ne hne
    have hnadj' : ¬ G.Adj (e.symm u') (e.symm v') := by
      simpa [e.symm.map_rel_iff] using hnadj
    have hcopy := h hne' hnadj'
    have hiso := (isoSupFromEdgeSet e (e.symm u') (e.symm v'))
    simp only [RelIso.apply_symm_apply] at hiso
    exact (isContained_congr_right hiso).mp hcopy
  · have hne' : e u ≠ e v := e.injective.ne hne
    have hnadj' : ¬ G'.Adj (e u) (e v) := by
      simpa [e.map_rel_iff] using hnadj
    exact (isContained_congr_right (isoSupFromEdgeSet e u v)).mpr (h hne' hnadj')

/-- A simple graph `G` is **uniquely `H`-saturated** if `G` is `H`-free and adding any missing
edge `s(u, v)` creates a unique subgraph isomorphic to `H`. -/
def IsUniquelySaturated {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  H.Free G ∧
    ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      ∃! G' : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Subgraph, Nonempty (H ≃g G'.coe)

/-- Definitional expansion of `SimpleGraph.IsUniquelySaturated`. -/
theorem isUniquelySaturated_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsUniquelySaturated H =
      (H.Free G ∧
        ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
          ∃! G' : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Subgraph, Nonempty (H ≃g G'.coe)) :=
  rfl

/-- Characterization of `SimpleGraph.IsUniquelySaturated`. -/
@[simp, grind =]
theorem isUniquelySaturated_iff {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsUniquelySaturated H ↔
      H.Free G ∧
        ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
          ∃! G' : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Subgraph, Nonempty (H ≃g G'.coe) :=
  Iff.rfl

/-- Every uniquely `H`-saturated graph is `H`-saturated. -/
theorem IsUniquelySaturated.isSaturated {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.IsUniquelySaturated H) : G.IsSaturated H := by
  refine ⟨h.1, fun u v hne hnadj ↦ ?_⟩
  obtain ⟨G', hG', _⟩ := h.2 hne hnadj
  exact isContained_iff_exists_iso_subgraph.mpr ⟨G', hG'⟩

private lemma existsUnique_subgraph_iso_congr {V V' W : Type*}
    {K : SimpleGraph V} {K' : SimpleGraph V'} {H : SimpleGraph W} (φ : K ≃g K') :
    (∃! A : K.Subgraph, Nonempty (H ≃g A.coe)) ↔
      (∃! B : K'.Subgraph, Nonempty (H ≃g B.coe)) := by
  have map_iso : ∀ A : K.Subgraph, Nonempty (H ≃g A.coe) →
      Nonempty (H ≃g (A.map φ.toHom).coe) := fun A ⟨e⟩ ↦
    ⟨(φ.toCopy.isoSubgraphMap A).comp e⟩
  have unmap_iso : ∀ B : K'.Subgraph, Nonempty (H ≃g B.coe) →
      Nonempty (H ≃g (B.map φ.symm.toHom).coe) := fun B ⟨e⟩ ↦
    ⟨(φ.symm.toCopy.isoSubgraphMap B).comp e⟩
  have map_unmap : ∀ A : K.Subgraph, (A.map φ.toHom).map φ.symm.toHom = A := by
    intro A
    rw [← Subgraph.map_comp]
    convert Subgraph.map_id A
    ext x
    simp
  have unmap_map : ∀ B : K'.Subgraph, (B.map φ.symm.toHom).map φ.toHom = B := by
    intro B
    rw [← Subgraph.map_comp]
    convert Subgraph.map_id B
    ext x
    simp
  constructor
  · rintro ⟨A, hA, huniq⟩
    refine ⟨A.map φ.toHom, map_iso A hA, fun B hB ↦ ?_⟩
    have hAB := huniq (B.map φ.symm.toHom) (unmap_iso B hB)
    rw [← unmap_map B, hAB]
  · rintro ⟨B, hB, huniq⟩
    refine ⟨B.map φ.symm.toHom, unmap_iso B hB, fun A hA ↦ ?_⟩
    have hBA := huniq (A.map φ.toHom) (map_iso A hA)
    rw [← map_unmap A, hBA]

/-- Graph isomorphisms preserve `SimpleGraph.IsUniquelySaturated`. -/
theorem Iso.isUniquelySaturated_iff {V V' W : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} (e : G ≃g G') :
    G.IsUniquelySaturated H ↔ G'.IsUniquelySaturated H := by
  simp only [SimpleGraph.isUniquelySaturated_iff, free_congr_right e]
  refine and_congr_right fun _ ↦ ⟨fun h u' v' hne hnadj ↦ ?_, fun h u v hne hnadj ↦ ?_⟩
  · have hne' : e.symm u' ≠ e.symm v' := e.symm.injective.ne hne
    have hnadj' : ¬ G.Adj (e.symm u') (e.symm v') := by
      simpa [e.symm.map_rel_iff] using hnadj
    have hiso := isoSupFromEdgeSet e (e.symm u') (e.symm v')
    simp only [RelIso.apply_symm_apply] at hiso
    exact (existsUnique_subgraph_iso_congr hiso).mp (h hne' hnadj')
  · have hne' : e u ≠ e v := e.injective.ne hne
    have hnadj' : ¬ G'.Adj (e u) (e v) := by
      simpa [e.map_rel_iff] using hnadj
    exact (existsUnique_subgraph_iso_congr (isoSupFromEdgeSet e u v)).mpr (h hne' hnadj')

/-- On finite graphs, unique `H`-saturation is equivalent to `H`-freeness together with
`copyCount H = 1` upon adding any missing edge. -/
theorem isUniquelySaturated_iff_copyCount_eq_one {V W : Type*} [Fintype V]
    {G : SimpleGraph V} {H : SimpleGraph W} :
    G.IsUniquelySaturated H ↔
      H.Free G ∧ ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
        (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).copyCount H = 1 := by
  classical
  simp only [isUniquelySaturated_iff, copyCount, Finset.card_eq_one,
    Finset.eq_singleton_iff_unique_mem, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Iff.rfl

/-- Characterization of unique `K_r`-saturation in terms of `CliqueFree r` and unique `r`-cliques
upon adding any missing edge. -/
theorem isUniquelySaturated_completeGraph_iff {V : Type*}
    {G : SimpleGraph V} {r : ℕ} :
    G.IsUniquelySaturated (⊤ : SimpleGraph (Fin r)) ↔
      G.CliqueFree r ∧ ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
        ∃! s : Finset V,
          s.card = r ∧ (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsClique (s : Set V) := by
  rw [isUniquelySaturated_iff, cliqueFree_iff_free_top_fin]
  refine and_congr_right fun _ ↦ forall₄_congr fun u v _ _ ↦ ?_
  exact existsUnique_subgraph_iso_completeGraph_iff (G ⊔ fromEdgeSet {s(u, v)}) r

end Saturation

section MooreGraph

/-- A simple graph `G` is a **Moore graph of diameter `d`** if `G.diam = d` and
`G.girth = 2 * d + 1`. -/
def IsMooreGraph {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  G.diam = d ∧ G.girth = 2 * d + 1

/-- Definitional expansion of `SimpleGraph.IsMooreGraph`. -/
theorem isMooreGraph_def {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    G.IsMooreGraph d = (G.diam = d ∧ G.girth = 2 * d + 1) :=
  rfl

/-- Characterization of `SimpleGraph.IsMooreGraph`. -/
@[simp, grind =]
theorem isMooreGraph_iff {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    G.IsMooreGraph d ↔ G.diam = d ∧ G.girth = 2 * d + 1 :=
  Iff.rfl

/-- Graph isomorphisms preserve `SimpleGraph.IsMooreGraph`. -/
theorem Iso.isMooreGraph_iff {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (d : ℕ) : G.IsMooreGraph d ↔ G'.IsMooreGraph d := by
  simp only [SimpleGraph.isMooreGraph_iff, iso_diam_eq e, e.girth_eq]

end MooreGraph

section CompleteGraphThree

private lemma commonNeighbor_unique_of_isUniquelySaturated_three {V : Type*}
    {G : SimpleGraph V} (h : G.IsUniquelySaturated (⊤ : SimpleGraph (Fin 3)))
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ∃! c : V, G.Adj u c ∧ G.Adj v c := by
  classical
  have hfree : G.CliqueFree 3 := cliqueFree_iff_free_top_fin.mpr h.1
  have hcl : ∃! s : Finset V, s.card = 3 ∧ (G ⊔ fromEdgeSet {s(u, v)}).IsClique (s : Set V) :=
    (existsUnique_subgraph_iso_completeGraph_iff _ 3).mp (h.2 huv hnadj)
  obtain ⟨s, ⟨hs_card, hs_cl⟩, huniq⟩ := hcl
  have hmem_uv : u ∈ s ∧ v ∈ s := by
    by_contra hnot
    refine hfree s ⟨fun x hx y hy hxy ↦ ?_, hs_card⟩
    have hadj := hs_cl hx hy hxy
    rw [sup_fromEdgeSet_singleton_adj huv] at hadj
    rcases hadj with hadj | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact (hnot ⟨hx, hy⟩).elim
    · exact (hnot ⟨hy, hx⟩).elim
  obtain ⟨c, hcs, hcne⟩ : ∃ c ∈ s, c ≠ u ∧ c ≠ v := by
    have hcard_lt : (s \ {u, v}).card > 0 := by
      have hsub : {u, v} ⊆ s := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> tauto
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair huv, hs_card]
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hcard_lt
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact ⟨c, hc.1, hc.2⟩
  have huc : G.Adj u c := by
    have hadj := hs_cl hmem_uv.1 hcs hcne.1.symm
    rw [sup_fromEdgeSet_singleton_adj huv] at hadj
    rcases hadj with hadj | ⟨_, hcv⟩ | ⟨huv', _⟩
    · exact hadj
    · exact (hcne.2 hcv).elim
    · exact (huv huv').elim
  have hvc : G.Adj v c := by
    have hadj := hs_cl hmem_uv.2 hcs hcne.2.symm
    rw [sup_fromEdgeSet_singleton_adj huv] at hadj
    rcases hadj with hadj | ⟨hvu, _⟩ | ⟨_, hcu⟩
    · exact hadj
    · exact (huv hvu.symm).elim
    · exact (hcne.1 hcu).elim
  refine ⟨c, ⟨huc, hvc⟩, fun c' ⟨huc', hvc'⟩ ↦ ?_⟩
  have hc'ne_u : c' ≠ u := huc'.ne.symm
  have hc'ne_v : c' ≠ v := hvc'.ne.symm
  have hs'_eq : ({u, v, c'} : Finset V) = s := by
    refine huniq {u, v, c'} ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_pair hc'ne_v.symm]
      simp [huv, hc'ne_u.symm]
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rw [sup_fromEdgeSet_singleton_adj huv]
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl huc'
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact (hxy rfl).elim
      · exact Or.inl hvc'
      · exact Or.inl huc'.symm
      · exact Or.inl hvc'.symm
      · exact (hxy rfl).elim
  have hs_eq : ({u, v, c} : Finset V) = s := by
    refine huniq {u, v, c} ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_pair hcne.2.symm]
      simp [huv, hcne.1.symm]
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rw [sup_fromEdgeSet_singleton_adj huv]
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl huc
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact (hxy rfl).elim
      · exact Or.inl hvc
      · exact Or.inl huc.symm
      · exact Or.inl hvc.symm
      · exact (hxy rfl).elim
  have hc'mem : c' ∈ ({u, v, c} : Finset V) := by
    rw [hs_eq, ← hs'_eq]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc'mem
  rcases hc'mem with rfl | rfl | rfl
  · exact (hc'ne_u rfl).elim
  · exact (hc'ne_v rfl).elim
  · rfl

private lemma isUniquelySaturated_three_of_commonNeighbor {V : Type*} {G : SimpleGraph V}
    (hfree : G.CliqueFree 3)
    (huniq : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ∃! c : V, G.Adj u c ∧ G.Adj v c) :
    G.IsUniquelySaturated (⊤ : SimpleGraph (Fin 3)) := by
  classical
  refine ⟨(cliqueFree_iff_free_top_fin (G := G) (n := 3)).mp hfree, fun u v huv hnadj ↦ ?_⟩
  rw [existsUnique_subgraph_iso_completeGraph_iff]
  obtain ⟨c, ⟨huc, hvc⟩, hcu⟩ := huniq huv hnadj
  have hcne_u : c ≠ u := huc.ne.symm
  have hcne_v : c ≠ v := hvc.ne.symm
  refine ⟨{u, v, c}, ⟨?_, ?_⟩, fun s ⟨hs_card, hs_cl⟩ ↦ ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_pair hcne_v.symm]
    simp [huv, hcne_u.symm]
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rw [sup_fromEdgeSet_singleton_adj huv]
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl huc
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact (hxy rfl).elim
    · exact Or.inl hvc
    · exact Or.inl huc.symm
    · exact Or.inl hvc.symm
    · exact (hxy rfl).elim
  · have hmem_uv : u ∈ s ∧ v ∈ s := by
      by_contra hnot
      refine hfree s ⟨fun x hx y hy hxy ↦ ?_, hs_card⟩
      have hadj := hs_cl hx hy hxy
      rw [sup_fromEdgeSet_singleton_adj huv] at hadj
      rcases hadj with hadj | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact (hnot ⟨hx, hy⟩).elim
      · exact (hnot ⟨hy, hx⟩).elim
    obtain ⟨w, hws, hwne⟩ : ∃ w ∈ s, w ≠ u ∧ w ≠ v := by
      have hcard_lt : (s \ {u, v}).card > 0 := by
        have hsub : {u, v} ⊆ s := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> tauto
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair huv, hs_card]
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_lt
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      exact ⟨w, hw.1, hw.2⟩
    have huw : G.Adj u w := by
      have hadj := hs_cl hmem_uv.1 hws hwne.1.symm
      rw [sup_fromEdgeSet_singleton_adj huv] at hadj
      rcases hadj with hadj | ⟨_, hwv⟩ | ⟨huv', _⟩
      · exact hadj
      · exact (hwne.2 hwv).elim
      · exact (huv huv').elim
    have hvw : G.Adj v w := by
      have hadj := hs_cl hmem_uv.2 hws hwne.2.symm
      rw [sup_fromEdgeSet_singleton_adj huv] at hadj
      rcases hadj with hadj | ⟨hvu, _⟩ | ⟨_, hwu⟩
      · exact hadj
      · exact (huv hvu.symm).elim
      · exact (hwne.1 hwu).elim
    have hwc : w = c := hcu w ⟨huw, hvw⟩
    subst hwc
    have hsub : ({u, v, w} : Finset V) ⊆ s := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hmem_uv.1
      · exact hmem_uv.2
      · exact hws
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [hs_card, Finset.card_insert_of_notMem, Finset.card_pair hwne.2.symm]
    simp [huv, hwne.1.symm]

/-- Every star graph `starGraph r` is uniquely `K_3`-saturated. -/
theorem isUniquelySaturated_starGraph_completeGraph_three {V : Type*} (r : V) :
    (starGraph r).IsUniquelySaturated (⊤ : SimpleGraph (Fin 3)) := by
  refine isUniquelySaturated_three_of_commonNeighbor (cliqueFree_starGraph_three r)
    fun u v huv hnadj ↦ ?_
  have hur : u ≠ r := fun h ↦ hnadj (h ▸ starGraph_center_adj (h ▸ huv))
  have hvr : v ≠ r := fun h ↦ hnadj (h ▸ starGraph_center_adj' (h ▸ huv.symm))
  refine ⟨r, ⟨starGraph_center_adj' hur.symm, starGraph_center_adj' hvr.symm⟩,
    fun c ⟨huc, hvc⟩ ↦ ?_⟩
  rw [starGraph_adj] at huc
  exact huc.2.resolve_left hur

private lemma isUniquelySaturated_three_of_isMooreGraph_two {V : Type*} {G : SimpleGraph V}
    (h : G.IsMooreGraph 2) : G.IsUniquelySaturated (⊤ : SimpleGraph (Fin 3)) := by
  classical
  obtain ⟨hdiam, hgirth⟩ := h
  have hne_acyc : ¬ G.IsAcyclic := by
    rw [← girth_eq_zero]
    omega
  have hegirth_le : G.egirth ≤ 5 := by
    obtain ⟨a, w, hw, hlen⟩ := exists_girth_eq_length.mpr hne_acyc
    have hw5 : w.length = 5 := by omega
    calc G.egirth ≤ (w.length : ℕ∞) := hw.egirth_le_length
      _ = 5 := by exact_mod_cast hw5
  have hegirth : G.egirth = 5 := by
    have hntop : G.egirth ≠ ⊤ := egirth_eq_top.not.mpr hne_acyc
    have htoNat : G.egirth = (G.girth : ℕ∞) := (ENat.natCast_toNat hntop).symm
    rw [htoNat, hgirth]
    rfl
  have hfree : G.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
    let w : G.Walk a a := .cons hab (.cons hbc (.cons hac.symm .nil))
    have hw_tail : w.tail.IsPath := by
      rw [Walk.isPath_def]
      simp [w, hbc.ne, hac.ne.symm, hab.ne.symm]
    have hw : w.IsCycle :=
      Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hw_tail, by simp [w]⟩
    have hle := hw.egirth_le_length
    rw [hegirth] at hle
    have hlen : w.length = 3 := by simp [w]
    rw [hlen] at hle
    exact absurd hle (by decide)
  have hediam_ntop : G.ediam ≠ ⊤ := ediam_ne_top_of_diam_ne_zero (by omega)
  have hediam : G.ediam = 2 := by
    rw [← natCast_diam_eq_ediam_iff.mpr hediam_ntop, hdiam]
    rfl
  refine isUniquelySaturated_three_of_commonNeighbor hfree fun u v huv hnadj ↦ ?_
  have hle2 : G.edist u v ≤ 2 := hediam ▸ edist_le_ediam
  have hgt1 : 1 < G.edist u v := by
    by_contra hle1
    have h1 := not_lt.mp hle1
    rw [edist_le_one_iff_adj_or_eq] at h1
    exact h1.elim hnadj huv
  have hge2 : 2 ≤ G.edist u v := Order.add_one_le_of_lt hgt1
  have heq2 : G.edist u v = 2 := le_antisymm hle2 hge2
  obtain ⟨c, hc⟩ := edist_eq_two_iff.mp heq2 |>.2.2
  rw [mem_commonNeighbors] at hc
  refine ⟨c, hc, fun c' hc' ↦ ?_⟩
  by_contra hcne
  have hcc' : c ≠ c' := Ne.symm hcne
  have huc : c ≠ u := hc.1.ne.symm
  have hvc : c ≠ v := hc.2.ne.symm
  have huc' : c' ≠ u := hc'.1.ne.symm
  have hvc' : c' ≠ v := hc'.2.ne.symm
  let w : G.Walk u u :=
    .cons hc.1 (.cons hc.2.symm (.cons hc'.2 (.cons hc'.1.symm .nil)))
  have hw_tail : w.tail.IsPath := by
    rw [Walk.isPath_def]
    simp [w, hvc, hcc', huc, hvc'.symm, huv.symm, huc']
  have hw : w.IsCycle :=
    Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hw_tail, by simp [w]⟩
  have hle := hw.egirth_le_length
  rw [hegirth] at hle
  have hlen : w.length = 4 := by simp [w]
  rw [hlen] at hle
  exact absurd hle (by decide)

/-- **Cooper–Lenz–LeSaulnier–Wenger–West (2012)**: a nonempty simple graph `G` is
uniquely `K_3`-saturated if and only if `G` is either a star graph `starGraph r` or a Moore graph
of diameter `2`. -/
theorem isUniquelySaturated_completeGraph_three_iff {V : Type*} [Nonempty V]
    {G : SimpleGraph V} :
    G.IsUniquelySaturated (⊤ : SimpleGraph (Fin 3)) ↔
      (∃ r : V, G = starGraph r) ∨ G.IsMooreGraph 2 := by
  constructor
  · intro h
    have hfree : G.CliqueFree 3 := cliqueFree_iff_free_top_fin.mpr h.1
    by_cases huniv : ∃ r : V, G.IsUniversal r
    · obtain ⟨r, hr⟩ := huniv
      exact Or.inl ⟨r, eq_starGraph_of_isUniversal_of_cliqueFree_three hr hfree⟩
    · right
      have hnonuniv : ∀ v : V, ∃ w : V, v ≠ w ∧ ¬ G.Adj v w := by
        intro v
        by_contra hnot
        push Not at hnot
        exact huniv ⟨v, fun w hvw ↦ hnot w hvw⟩
      have huniq : ∀ {u v : V}, u ≠ v → ¬ G.Adj u v → ∃! c : V, G.Adj u c ∧ G.Adj v c :=
        fun huv hnadj ↦ commonNeighbor_unique_of_isUniquelySaturated_three h huv hnadj
      have hdiam2 : G.diam = 2 := by
        have hediam_le : G.ediam ≤ 2 := by
          refine ediam_le_of_edist_le fun u v ↦ ?_
          by_cases huv : u = v
          · simp [huv]
          · by_cases hadj : G.Adj u v
            · exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
            · obtain ⟨c, hc, _⟩ := huniq huv hadj
              have heq2 : G.edist u v = 2 :=
                edist_eq_two_iff.mpr ⟨huv, hadj, ⟨c, (mem_commonNeighbors (G := G)).mpr hc⟩⟩
              exact heq2.le
        obtain ⟨u₀⟩ := ‹Nonempty V›
        obtain ⟨v₀, huv₀, hnadj₀⟩ := hnonuniv u₀
        obtain ⟨c₀, hc₀, _⟩ := huniq huv₀ hnadj₀
        have heq2 : G.edist u₀ v₀ = 2 :=
          edist_eq_two_iff.mpr ⟨huv₀, hnadj₀, ⟨c₀, (mem_commonNeighbors (G := G)).mpr hc₀⟩⟩
        have hediam_ge : 2 ≤ G.ediam := heq2 ▸ edist_le_ediam
        have hediam_eq : G.ediam = 2 := le_antisymm hediam_le hediam_ge
        simp [diam, hediam_eq]
      have hfive_le : 5 ≤ G.egirth := by
        rw [le_egirth]
        intro a w hw
        have hlen3 : 3 ≤ w.length := hw.three_le_length
        by_contra hlt
        have hlt5 : w.length < 5 := Nat.cast_lt.mp (not_le.mp hlt)
        have hcases : w.length = 3 ∨ w.length = 4 := by omega
        rcases hcases with hlen | hlen
        · have hne01 : w.getVert 0 ≠ w.getVert 1 := by
            intro heq
            have h01 := hw.getVert_injOn' (by simp [hlen]) (by simp [hlen]) heq
            omega
          have hne02 : w.getVert 0 ≠ w.getVert 2 := by
            intro heq
            have h02 := hw.getVert_injOn' (by simp [hlen]) (by simp [hlen]) heq
            omega
          have hne12 : w.getVert 1 ≠ w.getVert 2 := by
            intro heq
            have h12 := hw.getVert_injOn' (by simp [hlen]) (by simp [hlen]) heq
            omega
          have ha01 : G.Adj (w.getVert 0) (w.getVert 1) := w.adj_getVert_succ (by omega)
          have ha12 : G.Adj (w.getVert 1) (w.getVert 2) := w.adj_getVert_succ (by omega)
          have ha20 : G.Adj (w.getVert 2) (w.getVert 0) := by
            have := w.adj_getVert_succ (i := 2) (by omega)
            have h3 : w.getVert 3 = w.getVert 0 := by
              rw [← hlen, w.getVert_length, w.getVert_zero]
            simpa [h3] using this
          classical
          refine hfree {w.getVert 0, w.getVert 1, w.getVert 2} ?_
          exact is3Clique_triple_iff.mpr ⟨ha01, ha20.symm, ha12⟩
        · have hne02 : w.getVert 0 ≠ w.getVert 2 := by
            intro heq
            have h02 := hw.getVert_injOn' (by simp [hlen]) (by simp [hlen]) heq
            omega
          have hne13 : w.getVert 1 ≠ w.getVert 3 := by
            intro heq
            have h13 := hw.getVert_injOn' (by simp [hlen]) (by simp [hlen]) heq
            omega
          have ha01 : G.Adj (w.getVert 0) (w.getVert 1) := w.adj_getVert_succ (by omega)
          have ha12 : G.Adj (w.getVert 1) (w.getVert 2) := w.adj_getVert_succ (by omega)
          have ha23 : G.Adj (w.getVert 2) (w.getVert 3) := w.adj_getVert_succ (by omega)
          have ha30 : G.Adj (w.getVert 3) (w.getVert 0) := by
            have := w.adj_getVert_succ (i := 3) (by omega)
            have h4 : w.getVert 4 = w.getVert 0 := by
              rw [← hlen, w.getVert_length, w.getVert_zero]
            simpa [h4] using this
          have hnadj02 : ¬ G.Adj (w.getVert 0) (w.getVert 2) := by
            intro hadj
            classical
            refine hfree {w.getVert 0, w.getVert 1, w.getVert 2} ?_
            exact is3Clique_triple_iff.mpr ⟨ha01, hadj, ha12⟩
          obtain ⟨c, _, hc_uniq⟩ := huniq hne02 hnadj02
          have h1c : w.getVert 1 = c := hc_uniq (w.getVert 1) ⟨ha01, ha12.symm⟩
          have h3c : w.getVert 3 = c := hc_uniq (w.getVert 3) ⟨ha30.symm, ha23⟩
          exact hne13 (h1c.trans h3c.symm)
      obtain ⟨u₀⟩ := ‹Nonempty V›
      obtain ⟨t₀, hut₀, hnadj₀⟩ := hnonuniv u₀
      obtain ⟨v, ⟨huv, _⟩, _⟩ := huniq hut₀ hnadj₀
      have exists_other_nbr : ∀ a b : V, G.Adj a b → ∃ w : V, G.Adj a w ∧ w ≠ b := by
        intro a b hab
        by_contra hno
        push Not at hno
        refine huniv ⟨b, fun y hyb ↦ ?_⟩
        by_cases hya : y = a
        · exact hya ▸ hab.symm
        · have hnadj_ay : ¬ G.Adj a y := fun h ↦ hyb (hno y h).symm
          obtain ⟨c, ⟨hac, hyc⟩, _⟩ := huniq (Ne.symm hya) hnadj_ay
          have hcb : c = b := hno c hac
          exact hcb ▸ hyc.symm
      obtain ⟨w, huw, hwv⟩ := exists_other_nbr u₀ v huv
      obtain ⟨z, hvz, hzu⟩ := exists_other_nbr v u₀ huv.symm
      have hnadj_vw : ¬ G.Adj v w := by
        intro hvw
        classical
        exact hfree {u₀, v, w} (is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩)
      have hnadj_uz : ¬ G.Adj u₀ z := by
        intro huz
        classical
        exact hfree {u₀, v, z} (is3Clique_triple_iff.mpr ⟨huv, huz, hvz⟩)
      have hwz_ne : w ≠ z := fun heq ↦ hnadj_uz (heq ▸ huw)
      have hnadj_wz : ¬ G.Adj w z := by
        intro hwz
        have hvw_ne : v ≠ w := hwv.symm
        obtain ⟨c, _, hc_uniq⟩ := huniq hvw_ne hnadj_vw
        have huc : u₀ = c := hc_uniq u₀ ⟨huv.symm, huw.symm⟩
        have hzc : z = c := hc_uniq z ⟨hvz, hwz⟩
        exact hzu (hzc.trans huc.symm)
      obtain ⟨x, ⟨hwx, hzx⟩, _⟩ := huniq hwz_ne hnadj_wz
      have hx_ne_u : x ≠ u₀ := fun heq ↦ hnadj_uz (heq ▸ hzx.symm)
      have hx_ne_v : x ≠ v := fun heq ↦ hnadj_vw (heq ▸ hwx.symm)
      have hx_ne_w : x ≠ w := hwx.ne.symm
      have hx_ne_z : x ≠ z := hzx.ne.symm
      have hu_ne_v : u₀ ≠ v := huv.ne
      have hw_ne_u : w ≠ u₀ := huw.ne.symm
      have hz_ne_v : z ≠ v := hvz.ne.symm
      let c5 : G.Walk u₀ u₀ :=
        .cons huw (.cons hwx (.cons hzx.symm (.cons hvz.symm (.cons huv.symm .nil))))
      have hc5_tail : c5.tail.IsPath := by
        rw [Walk.isPath_def]
        simp [c5, hwz_ne, hx_ne_w.symm, hx_ne_z, hx_ne_v, hx_ne_u, hzu, hz_ne_v, hwv,
          hw_ne_u, hu_ne_v.symm]
      have hc5 : c5.IsCycle :=
        Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hc5_tail, by simp [c5]⟩
      have hegirth_le : G.egirth ≤ 5 := by
        simpa [c5] using hc5.egirth_le_length
      have hegirth_eq : G.egirth = 5 := le_antisymm hegirth_le hfive_le
      have hgirth5 : G.girth = 5 := by simp [girth, hegirth_eq]
      exact ⟨hdiam2, hgirth5⟩
  · rintro (⟨r, rfl⟩ | hmoore)
    · exact isUniquelySaturated_starGraph_completeGraph_three r
    · exact isUniquelySaturated_three_of_isMooreGraph_two hmoore

end CompleteGraphThree

section Witnesses

/-- `cycleGraph 5` is a Moore graph of diameter `2`. -/
theorem isMooreGraph_cycleGraph_five : (cycleGraph 5).IsMooreGraph 2 := by
  have hediam_le : (cycleGraph 5).ediam ≤ 2 := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    by_cases huv : u = v
    · simp [huv]
    · by_cases hadj : (cycleGraph 5).Adj u v
      · exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
      · have hcomm : ((cycleGraph 5).commonNeighbors u v).Nonempty := by
          have hne_uv : (u - v).val ≠ 0 := fun h ↦
            huv (sub_eq_zero.mp (Fin.ext (by simpa using h)))
          have hne_1 : (u - v).val ≠ 1 := fun h ↦
            hadj ((cycleGraph_adj' (n := 5)).mpr (Or.inl h))
          have hne_4 : (u - v).val ≠ 4 := fun h ↦ by
            have hv : (v - u).val = 1 := by
              rcases lt_or_gt_of_ne huv with hlt | hlt
              · have h1 := Fin.coe_sub_iff_lt.mpr hlt
                have h2 := Fin.sub_val_of_le hlt.le
                omega
              · have h1 := Fin.coe_sub_iff_lt.mpr hlt
                have h2 := Fin.sub_val_of_le hlt.le
                omega
            exact hadj ((cycleGraph_adj' (n := 5)).mpr (Or.inr hv))
          have hlt : (u - v).val < 5 := (u - v).isLt
          have h23 : (u - v).val = 2 ∨ (u - v).val = 3 := by omega
          rcases h23 with h2 | h3
          · refine ⟨v + 1, (mem_commonNeighbors (G := cycleGraph 5)).mpr ⟨?_, ?_⟩⟩
            · rw [cycleGraph_adj']
              left
              have hval : (u - (v + 1)).val = 1 := by
                rw [sub_add_eq_sub_sub]
                have hsub : (u - v).val - (1 : Fin 5).val = 1 := by simp [h2]
                simpa [Fin.sub_val_of_le (show (1 : Fin 5) ≤ u - v by simp [Fin.le_def, h2])]
                  using hsub
              exact hval
            · rw [cycleGraph_adj']
              right
              simp [add_sub_cancel_left]
          · refine ⟨u + 1, (mem_commonNeighbors (G := cycleGraph 5)).mpr ⟨?_, ?_⟩⟩
            · rw [cycleGraph_adj']
              right
              simp [add_sub_cancel_left]
            · rw [cycleGraph_adj']
              left
              have hv : (v - u).val = 2 := by
                rcases lt_or_gt_of_ne huv with hlt' | hlt'
                · have h1 := Fin.coe_sub_iff_lt.mpr hlt'
                  have h2 := Fin.sub_val_of_le hlt'.le
                  omega
                · have h1 := Fin.coe_sub_iff_lt.mpr hlt'
                  have h2 := Fin.sub_val_of_le hlt'.le
                  omega
              have hval : (v - (u + 1)).val = 1 := by
                rw [sub_add_eq_sub_sub]
                have hsub : (v - u).val - (1 : Fin 5).val = 1 := by simp [hv]
                simpa [Fin.sub_val_of_le (show (1 : Fin 5) ≤ v - u by simp [Fin.le_def, hv])]
                  using hsub
              exact hval
        exact (edist_eq_two_iff.mpr ⟨huv, hadj, hcomm⟩).le
  have hediam_ge : 2 ≤ (cycleGraph 5).ediam := by
    have hadj01 : (cycleGraph 5).Adj 0 1 := by decide
    have hadj12 : (cycleGraph 5).Adj 1 2 := by decide
    have hnadj02 : ¬ (cycleGraph 5).Adj 0 2 := by decide
    have hmem : (1 : Fin 5) ∈ (cycleGraph 5).commonNeighbors 0 2 :=
      (mem_commonNeighbors (G := cycleGraph 5)).mpr ⟨hadj01, hadj12.symm⟩
    have heq2 : (cycleGraph 5).edist 0 2 = 2 :=
      edist_eq_two_iff.mpr ⟨by decide, hnadj02, ⟨1, hmem⟩⟩
    exact heq2 ▸ edist_le_ediam
  have hdiam : (cycleGraph 5).diam = 2 := by
    have hediam : (cycleGraph 5).ediam = 2 := le_antisymm hediam_le hediam_ge
    simp [diam, hediam]
  have hegirth_le : (cycleGraph 5).egirth ≤ 5 := by
    have hc : (cycleGraph.cycle 2).IsCycle := cycleGraph.isCycle_cycle
    simpa using hc.egirth_le_length
  have hfive_le : 5 ≤ (cycleGraph 5).egirth := by
    rw [le_egirth]
    intro a w hw
    have hlen3 : 3 ≤ w.length := hw.three_le_length
    by_contra hlt
    have hlt5 : w.length < 5 := Nat.cast_lt.mp (not_le.mp hlt)
    have hcases : w.length = 3 ∨ w.length = 4 := by omega
    rcases hcases with hlen | hlen
    · have ha01 : (cycleGraph 5).Adj (w.getVert 0) (w.getVert 1) := w.adj_getVert_succ (by omega)
      have ha12 : (cycleGraph 5).Adj (w.getVert 1) (w.getVert 2) := w.adj_getVert_succ (by omega)
      have ha20 : (cycleGraph 5).Adj (w.getVert 2) (w.getVert 0) := by
        have := w.adj_getVert_succ (i := 2) (by omega)
        have h3 : w.getVert 3 = w.getVert 0 := by
          rw [← hlen, w.getVert_length, w.getVert_zero]
        simpa [h3] using this
      have hno3 : ∀ x y z : Fin 5,
          ¬ ((cycleGraph 5).Adj x y ∧ (cycleGraph 5).Adj y z ∧ (cycleGraph 5).Adj z x) := by
        decide
      exact hno3 _ _ _ ⟨ha01, ha12, ha20⟩
    · have hne02 : w.getVert 0 ≠ w.getVert 2 := by
        intro heq
        have h02 := hw.getVert_injOn' (by simp [hlen]) (by simp [hlen]) heq
        omega
      have hne13 : w.getVert 1 ≠ w.getVert 3 := by
        intro heq
        have h13 := hw.getVert_injOn' (by simp [hlen]) (by simp [hlen]) heq
        omega
      have ha01 : (cycleGraph 5).Adj (w.getVert 0) (w.getVert 1) := w.adj_getVert_succ (by omega)
      have ha12 : (cycleGraph 5).Adj (w.getVert 1) (w.getVert 2) := w.adj_getVert_succ (by omega)
      have ha23 : (cycleGraph 5).Adj (w.getVert 2) (w.getVert 3) := w.adj_getVert_succ (by omega)
      have ha30 : (cycleGraph 5).Adj (w.getVert 3) (w.getVert 0) := by
        have := w.adj_getVert_succ (i := 3) (by omega)
        have h4 : w.getVert 4 = w.getVert 0 := by
          rw [← hlen, w.getVert_length, w.getVert_zero]
        simpa [h4] using this
      have hno4 : ∀ x y z t : Fin 5, x ≠ z → y ≠ t →
          ¬ ((cycleGraph 5).Adj x y ∧ (cycleGraph 5).Adj y z ∧
             (cycleGraph 5).Adj z t ∧ (cycleGraph 5).Adj t x) := by
        decide
      exact hno4 _ _ _ _ hne02 hne13 ⟨ha01, ha12, ha23, ha30⟩
  have hgirth : (cycleGraph 5).girth = 5 := by
    have hegirth : (cycleGraph 5).egirth = 5 := le_antisymm hegirth_le hfive_le
    simp [girth, hegirth]
  exact ⟨hdiam, hgirth⟩

/-- Positive witness: `cycleGraph 5` is uniquely `K_3`-saturated. -/
theorem isUniquelySaturated_cycleGraph_five_completeGraph_three :
    (cycleGraph 5).IsUniquelySaturated (⊤ : SimpleGraph (Fin 3)) :=
  isUniquelySaturated_completeGraph_three_iff.mpr (.inr isMooreGraph_cycleGraph_five)

/-- Negative witness: the edgeless graph on `Fin 2` is not uniquely `K_3`-saturated. -/
theorem not_isUniquelySaturated_bot_fin_two_completeGraph_three :
    ¬ (⊥ : SimpleGraph (Fin 2)).IsUniquelySaturated (⊤ : SimpleGraph (Fin 3)) := by
  intro h
  have hcopy := h.isSaturated.2 (u := (0 : Fin 2)) (v := 1) (by decide) (by simp)
  obtain ⟨f⟩ := hcopy
  have hle := Fintype.card_le_of_embedding f.toEmbedding
  simp at hle

end Witnesses

end SimpleGraph
