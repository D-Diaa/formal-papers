module

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralGraph

import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree

/-!
# Triangle-Free Potential Bounds and Krisam's Edge-Deletion Theorem

Formalizes the acyclic-component potential theorem for `3`-degenerate graphs, Krisam's `n / 2`
edge-deletion bound for triangle-free and bipartite planar graphs, and concrete `[Nontrivial]`
cube ($Q_3$) and $K_4$ sharpness witnesses, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

All public declarations live in `namespace PaperLib.SimpleGraph`.

## Main definitions

- `PaperLib.SimpleGraph.acyclicComponentCount`: count of acyclic connected components.

## Main results

- `PaperLib.SimpleGraph.acyclicComponentCount_def`,
  `PaperLib.SimpleGraph.Iso.acyclicComponentCount_eq`,
  `PaperLib.SimpleGraph.acyclicComponentCount_bot`: definitional expansion, isomorphism invariance,
  and edgeless evaluation of `acyclicComponentCount`.
- `PaperLib.SimpleGraph.IsSubgraphDegenerate.exists_le_isDegenerate_two_mul_sdiff_le`,
  `PaperLib.SimpleGraph.IsDegenerate.exists_le_isDegenerate_two_mul_sdiff_le`: `3`-degenerate
  acyclic-component potential theorem.
- `PaperLib.SimpleGraph.IsTopologicallyPlanar.exists_le_isDegenerate_two_of_cliqueFree`,
  `PaperLib.SimpleGraph.IsWagnerPlanar.exists_le_isDegenerate_two_of_cliqueFree`,
  `PaperLib.SimpleGraph.IsTopologicallyPlanar.exists_le_isDegenerate_two_of_isBipartite`,
  `PaperLib.SimpleGraph.IsWagnerPlanar.exists_le_isDegenerate_two_of_isBipartite`,
  `PaperLib.SimpleGraph.IsTopologicallyPlanar.exists_deleteEdges_isDegenerate_two_of_cliqueFree`,
  `PaperLib.SimpleGraph.IsWagnerPlanar.exists_deleteEdges_isDegenerate_two_of_cliqueFree`,
  `PaperLib.SimpleGraph.IsTopologicallyPlanar.exists_deleteEdges_isDegenerate_two_of_isBipartite`,
  `PaperLib.SimpleGraph.IsWagnerPlanar.exists_deleteEdges_isDegenerate_two_of_isBipartite`: Krisam's
  `n / 2` edge-deletion theorem for triangle-free and bipartite planar graphs.
- Concrete `[Nontrivial]` witnesses on `unitThreeCubeGraph` ($Q_3$) and `completeGraph (Fin 4)`
  ($K_4$): `PaperLib.SimpleGraph.isBipartite_cubeThreeGraph`,
  `PaperLib.SimpleGraph.not_isDegenerate_two_cubeThreeGraph`,
  `PaperLib.SimpleGraph.exists_deleteEdges_one_isDegenerate_two_cubeThreeGraph`,
  `PaperLib.SimpleGraph.acyclicComponentCount_completeGraph_fin_four`,
  `PaperLib.SimpleGraph.completeGraph_fin_four_potential_sharpness`.

## References

* Krisam (2021), *$n / 2$ edge-deletion bound for $2$-degenerate spanning subgraphs of
  triangle-free and bipartite planar graphs*.
* J. A. Bondy and U. S. R. Murty (2007), *Graph Theory*, Graduate Texts in Mathematics **244**,
  Springer, doi:10.1007/978-1-84628-970-5.
* R. Diestel (2017), *Graph Theory*, 5th ed., Graduate Texts in Mathematics **173**, Springer,
  doi:10.1007/978-3-662-53622-3.

## Tags

simple graph, degeneracy, planar graph, triangle-free graph, edge deletion, potential bound
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section ThreeDegeneratePotential

/-- The number of connected components of `G` whose induced graph is a tree (`IsTree`, i.e., an
acyclic connected component). -/
@[expose] noncomputable def acyclicComponentCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  {c : G.ConnectedComponent | c.toSimpleGraph.IsTree}.ncard

/-- Definitional expansion of `PaperLib.SimpleGraph.acyclicComponentCount`. -/
theorem acyclicComponentCount_def {V : Type*} (G : SimpleGraph V) :
    acyclicComponentCount G = {c : G.ConnectedComponent | c.toSimpleGraph.IsTree}.ncard := rfl

private def toSimpleGraphIsoOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : G.ConnectedComponent) :
    c.toSimpleGraph ≃g (e.connectedComponentEquiv c).toSimpleGraph where
  toEquiv := c.isoEquivSupp e
  map_rel_iff' := e.map_rel_iff

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.acyclicComponentCount`. -/
theorem Iso.acyclicComponentCount_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : acyclicComponentCount G = acyclicComponentCount H := by
  rw [acyclicComponentCount_def, acyclicComponentCount_def]
  have himg : e.connectedComponentEquiv '' {c : G.ConnectedComponent | c.toSimpleGraph.IsTree} =
      {c : H.ConnectedComponent | c.toSimpleGraph.IsTree} := by
    ext d; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨c, hc, hd⟩ ↦ hd ▸ (toSimpleGraphIsoOfIso e c).isTree_iff.mp hc, fun hd ↦ ?_⟩
    refine ⟨e.connectedComponentEquiv.symm d, ?_, e.connectedComponentEquiv.apply_symm_apply d⟩
    have hiso := toSimpleGraphIsoOfIso e (e.connectedComponentEquiv.symm d)
    rw [e.connectedComponentEquiv.apply_symm_apply] at hiso
    exact hiso.isTree_iff.mpr hd
  rw [← himg, Set.ncard_image_of_injective _ e.connectedComponentEquiv.injective]

/-- Every connected component of the edgeless graph `⊥` on `V` is a singleton tree, so
`acyclicComponentCount (⊥ : SimpleGraph V) = Nat.card V`. -/
@[simp, grind =]
theorem acyclicComponentCount_bot {V : Type*} :
    acyclicComponentCount (⊥ : SimpleGraph V) = Nat.card V := by
  have huniv : {c : (⊥ : SimpleGraph V).ConnectedComponent | c.toSimpleGraph.IsTree} =
      Set.univ := Set.eq_univ_of_forall isAcyclic_bot.isTree_connectedComponent
  rw [acyclicComponentCount_def, huniv, Set.ncard_univ]
  have hbij : Function.Bijective (⊥ : SimpleGraph V).connectedComponentMk := by
    refine ⟨fun u v h ↦ ?_, ConnectedComponent.ind fun v ↦ ⟨v, rfl⟩⟩
    obtain ⟨p⟩ := ConnectedComponent.exact h
    cases p with | nil => rfl | cons hadj _ => exact hadj.elim
  exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm

private def liftComplGraph {V : Type*} (v : V) (H' : SimpleGraph ({v}ᶜ : Set V)) (T : Set V) :
    SimpleGraph V where
  Adj a b :=
    (∃ (ha : a ≠ v) (hb : b ≠ v), H'.Adj ⟨a, ha⟩ ⟨b, hb⟩) ∨
    (a = v ∧ b ≠ v ∧ b ∈ T) ∨ (b = v ∧ a ≠ v ∧ a ∈ T)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨ha, hb, h⟩ | ⟨rfl, hb, hT⟩ | ⟨rfl, ha, hT⟩
    · exact Or.inl ⟨hb, ha, h.symm⟩
    · exact Or.inr (Or.inr ⟨rfl, hb, hT⟩)
    · exact Or.inr (Or.inl ⟨rfl, ha, hT⟩)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, h⟩ | ⟨rfl, hb, _⟩ | ⟨rfl, ha, _⟩
    · exact H'.loopless.irrefl _ h
    · exact hb rfl
    · exact ha rfl⟩

private def extendLastEquiv {V : Type*} [DecidableEq V] (v₂ : V) {m n : ℕ} (hm : m + 1 = n)
    (ord' : Fin m ≃ ({v₂}ᶜ : Set V)) : Fin n ≃ V where
  toFun i := if h : i.1 < m then (ord' ⟨i.1, h⟩).1 else v₂
  invFun x := if hx : x = v₂ then ⟨m, by omega⟩ else ⟨(ord'.symm ⟨x, hx⟩).1, by omega⟩
  left_inv i := by
    by_cases h : i.1 < m
    · have hne : (ord' ⟨i.1, h⟩).1 ≠ v₂ := (ord' ⟨i.1, h⟩).2
      dsimp only; rw [dite_eq_left h, dite_eq_right hne]
      have hsymm : ord'.symm ⟨(ord' ⟨i.1, h⟩).1, hne⟩ = ⟨i.1, h⟩ := ord'.symm_apply_apply _
      exact Fin.ext (by simp [hsymm])
    · have him : i.1 = m := by omega
      dsimp only; rw [dite_eq_right h, dite_eq_left rfl]; exact Fin.ext him.symm
  right_inv x := by
    by_cases hx : x = v₂
    · subst hx; dsimp only; rw [dite_eq_left rfl, dite_eq_right (Nat.lt_irrefl m)]
    · dsimp only; rw [dite_eq_right hx, dite_eq_left (ord'.symm ⟨x, hx⟩).isLt]
      exact congrArg Subtype.val (ord'.apply_symm_apply ⟨x, hx⟩)

private lemma extendLastEquiv_lt {V : Type*} [DecidableEq V] (v₂ : V) {m n : ℕ} (hm : m + 1 = n)
    (ord' : Fin m ≃ ({v₂}ᶜ : Set V)) {i : Fin n} (hi : i.1 < m) :
    extendLastEquiv v₂ hm ord' i = (ord' ⟨i.1, hi⟩).1 :=
  dite_eq_left hi

private lemma extendLastEquiv_last {V : Type*} [DecidableEq V] (v₂ : V) {m n : ℕ} (hm : m + 1 = n)
    (ord' : Fin m ≃ ({v₂}ᶜ : Set V)) {i : Fin n} (hi : i.1 = m) :
    extendLastEquiv v₂ hm ord' i = v₂ :=
  dite_eq_right (by omega)

private lemma isDegenerate_two_liftComplGraph {V : Type*} [Finite V] {v : V}
    {H' : SimpleGraph ({v}ᶜ : Set V)} (hdeg2 : H'.IsDegenerate 2) {T : Set V} (hT : T.ncard ≤ 2) :
    (liftComplGraph v H' T).IsDegenerate 2 := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨m, ord', hord'⟩ := isDegenerate_iff_exists_equiv_fin.mp hdeg2
  have hm_card : m + 1 = Fintype.card V := by
    have hm_eq : m = Fintype.card ({v}ᶜ : Set V) := by simpa using Fintype.card_congr ord'
    have hadd := Set.ncard_add_ncard_compl ({v} : Set V)
    rw [Set.ncard_singleton, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card] at hadd
    omega
  let ord : Fin (Fintype.card V) ≃ V := extendLastEquiv v hm_card ord'
  let H : SimpleGraph V := liftComplGraph v H' T
  refine isDegenerate_iff_exists_equiv_fin.mpr ⟨Fintype.card V, ord, fun i ↦ ?_⟩
  by_cases hi : i.1 < m
  · have hord_i : ord i = (ord' ⟨i.1, hi⟩).1 := extendLastEquiv_lt v hm_card ord' hi
    have himg : ({j : Fin (Fintype.card V) | j < i ∧ H.Adj (ord j) (ord i)} :
        Set (Fin (Fintype.card V))) =
        (fun k : Fin m ↦ (⟨k.1, by omega⟩ : Fin (Fintype.card V))) ''
          {k : Fin m | k < ⟨i.1, hi⟩ ∧ H'.Adj (ord' k) (ord' ⟨i.1, hi⟩)} := by
      ext j; simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hji, hadj⟩
        have hj : j.1 < m := by have := Fin.lt_def.mp hji; omega
        refine ⟨⟨j.1, hj⟩, ⟨Fin.lt_def.mpr (Fin.lt_def.mp hji), ?_⟩, Fin.ext rfl⟩
        rw [extendLastEquiv_lt v hm_card ord' hj, hord_i] at hadj
        rcases hadj with ⟨_, _, hadj⟩ | ⟨hjv, _, _⟩ | ⟨hiv, _, _⟩
        · exact hadj
        · exact ((ord' ⟨j.1, hj⟩).2 hjv).elim
        · exact ((ord' ⟨i.1, hi⟩).2 hiv).elim
      · rintro ⟨k, ⟨hki, hadj⟩, rfl⟩
        refine ⟨Fin.lt_def.mpr hki, ?_⟩
        rw [extendLastEquiv_lt v hm_card ord' k.isLt, hord_i]
        exact Or.inl ⟨(ord' k).2, (ord' ⟨i.1, hi⟩).2, hadj⟩
    have hinj : Function.Injective
        (fun k : Fin m ↦ (⟨k.1, by omega⟩ : Fin (Fintype.card V))) :=
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
    rw [himg, Set.ncard_image_of_injective _ hinj]
    exact hord' ⟨i.1, hi⟩
  · have hord_i : ord i = v := extendLastEquiv_last v hm_card ord' (by omega)
    have hsub : ord '' {j : Fin (Fintype.card V) | j < i ∧ H.Adj (ord j) (ord i)} ⊆ T := by
      rintro w ⟨j, ⟨_, hadj⟩, rfl⟩
      rw [hord_i] at hadj
      rcases hadj with ⟨_, hb, _⟩ | ⟨_, hbv, _⟩ | ⟨_, _, hmem⟩
      · exact (hb rfl).elim
      · exact (hbv rfl).elim
      · exact hmem
    rw [← Set.ncard_image_of_injective _ ord.injective]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hT

private lemma ncard_edgeSet_sdiff_liftComplGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    {v : V} {H' : SimpleGraph ({v}ᶜ : Set V)} (hH' : H' ≤ G.induce ({v}ᶜ : Set V)) {T : Set V}
    (hT : T ⊆ G.neighborSet v) :
    let H := liftComplGraph v H' T
    H ≤ G ∧ (G.edgeSet \ H.edgeSet).ncard + T.ncard =
      ((G.induce ({v}ᶜ : Set V)).edgeSet \ H'.edgeSet).ncard + (G.neighborSet v).ncard := by
  intro H
  have hH_le : H ≤ G := fun a b h ↦ h.elim (fun ⟨_, _, hab⟩ ↦ hH' hab)
    (fun h' ↦ h'.elim (fun ⟨rfl, _, hmem⟩ ↦ hT hmem) (fun ⟨rfl, _, hmem⟩ ↦ (hT hmem).symm))
  refine ⟨hH_le, ?_⟩
  let E_compl : Set (Sym2 V) := {e ∈ G.edgeSet \ H.edgeSet | v ∉ e}
  let E_inc : Set (Sym2 V) := {e ∈ G.edgeSet \ H.edgeSet | v ∈ e}
  have hunion : E_compl ∪ E_inc = G.edgeSet \ H.edgeSet := by
    ext e; simp only [Set.mem_union, Set.mem_ofPred_eq, E_compl, E_inc]; tauto
  have hdisj : Disjoint E_compl E_inc := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
  have hcard_compl : E_compl.ncard = ((G.induce ({v}ᶜ : Set V)).edgeSet \ H'.edgeSet).ncard := by
    let φ : ({v}ᶜ : Set V) ↪ V := Function.Embedding.subtype _
    have himg : Sym2.map φ '' ((G.induce ({v}ᶜ : Set V)).edgeSet \ H'.edgeSet) = E_compl := by
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [Set.mem_image, Set.mem_sdiff, mem_edgeSet, E_compl, Set.mem_ofPred_eq,
        Sym2.mem_iff, not_or]
      constructor
      · rintro ⟨e', ⟨he'G, he'H'⟩, heq⟩
        induction e' using Sym2.ind with | _ x y =>
        rcases Sym2.eq_iff.mp (show s(x.1, y.1) = s(a, b) from heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨⟨he'G, fun hH ↦ ?_⟩, Ne.symm x.2, Ne.symm y.2⟩
          rcases hH with ⟨_, _, h'⟩ | ⟨hxv, _, _⟩ | ⟨hyv, _, _⟩
          · exact he'H' h'
          · exact x.2 hxv
          · exact y.2 hyv
        · refine ⟨⟨he'G.symm, fun hH ↦ ?_⟩, Ne.symm y.2, Ne.symm x.2⟩
          rcases hH with ⟨_, _, h'⟩ | ⟨hyv, _, _⟩ | ⟨hxv, _, _⟩
          · exact he'H' h'.symm
          · exact y.2 hyv
          · exact x.2 hxv
      · rintro ⟨⟨habG, habH⟩, hav, hbv⟩
        exact ⟨s(⟨a, Ne.symm hav⟩, ⟨b, Ne.symm hbv⟩),
          ⟨habG, fun hH' ↦ habH (Or.inl ⟨Ne.symm hav, Ne.symm hbv, hH'⟩)⟩, rfl⟩
    rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective φ.injective)]
  have hcard_inc : E_inc.ncard + T.ncard = (G.neighborSet v).ncard := by
    have himg : (fun u ↦ s(v, u)) '' (G.neighborSet v \ T) = E_inc := by
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [Set.mem_image, Set.mem_sdiff, mem_neighborSet, E_inc, Set.mem_ofPred_eq,
        mem_edgeSet, Sym2.mem_iff]
      constructor
      · rintro ⟨u, ⟨hvu, huT⟩, heq⟩
        rcases Sym2.eq_iff.mp heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨⟨hvu, fun hH ↦ ?_⟩, Or.inl rfl⟩
          rcases hH with ⟨hv, _, _⟩ | ⟨_, _, huT'⟩ | ⟨huv, _, _⟩
          · exact hv rfl
          · exact huT huT'
          · exact hvu.ne huv.symm
        · refine ⟨⟨hvu.symm, fun hH ↦ ?_⟩, Or.inr rfl⟩
          rcases hH with ⟨_, hv, _⟩ | ⟨huv, _, _⟩ | ⟨_, _, huT'⟩
          · exact hv rfl
          · exact hvu.ne huv.symm
          · exact huT huT'
      · rintro ⟨⟨habG, habH⟩, rfl | rfl⟩
        · exact ⟨b, ⟨habG, fun hbT ↦ habH (Or.inr (Or.inl ⟨rfl, habG.ne.symm, hbT⟩))⟩, rfl⟩
        · exact ⟨a, ⟨habG.symm, fun haT ↦ habH (Or.inr (Or.inr ⟨rfl, habG.ne, haT⟩))⟩,
            Sym2.eq_swap⟩
    have hinj : Function.Injective (fun u : V ↦ s(v, u)) := fun _ _ h ↦
      (Sym2.eq_iff.mp h).elim (fun ⟨_, rfl⟩ ↦ rfl) (fun ⟨rfl, rfl⟩ ↦ rfl)
    rw [← himg, Set.ncard_image_of_injective _ hinj,
      Set.ncard_sdiff_add_ncard_of_subset hT (Set.toFinite _)]
  rw [← hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hcard_compl]; omega

private lemma ncard_edgeSet_induce_compl_add_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.induce ({v}ᶜ : Set V)).edgeSet.ncard + G.degree v = G.edgeSet.ncard := by
  classical
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset,
    ← (G.induce ({v}ᶜ : Set V)).coe_edgeFinset, Set.ncard_coe_finset,
    G.card_edgeFinset_induce_compl_singleton v, G.card_edgeFinset_deleteIncidenceSet v]
  have hle : G.degree v ≤ G.edgeFinset.card := by
    rw [← G.card_incidenceFinset_eq_degree v]
    exact Finset.card_le_card (G.incidenceFinset_subset v)
  omega

private lemma degree_toSimpleGraph_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : G.ConnectedComponent) [Fintype c] [DecidableRel c.toSimpleGraph.Adj]
    (u : c) : c.toSimpleGraph.degree u = G.degree u.1 := by
  rw [← c.toSimpleGraph.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ x.1)
    (fun x hx ↦ (G.mem_neighborFinset u.1 x.1).mpr ((c.toSimpleGraph.mem_neighborFinset u x).mp hx))
    (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦ ?_
  have hadj : G.Adj u.1 w := (G.mem_neighborFinset u.1 w).mp hw
  exact ⟨⟨w, c.mem_supp_of_adj_mem_supp u.2 hadj⟩,
    (c.toSimpleGraph.mem_neighborFinset _ _).mpr hadj, rfl⟩

private lemma acyclicComponentCount_eq_zero_of_two_le_minDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hmin : 2 ≤ G.minDegree) :
    acyclicComponentCount G = 0 := by
  classical
  have hempty : {c : G.ConnectedComponent | c.toSimpleGraph.IsTree} = ∅ := by
    ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hctree
    by_cases hnt : Nontrivial c
    · obtain ⟨u, hu1⟩ := hctree.exists_vert_degree_one_of_nontrivial
      rw [degree_toSimpleGraph_eq G c u] at hu1
      have := hmin.trans (G.minDegree_le_degree u.1); omega
    · obtain ⟨u⟩ := hctree.connected.nonempty
      have hdeg0 : c.toSimpleGraph.degree u = 0 := by
        rw [← c.toSimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
        ext w; simp only [Finset.notMem_empty, iff_false, c.toSimpleGraph.mem_neighborFinset]
        exact fun h ↦ (not_nontrivial_iff_subsingleton.mp hnt).elim u w |> h.ne
      rw [degree_toSimpleGraph_eq G c u] at hdeg0
      have := hmin.trans (G.minDegree_le_degree u.1); omega
  rw [acyclicComponentCount_def, hempty, Set.ncard_empty]

private lemma degree_induce_compl_add_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (x : ({v}ᶜ : Set V))
    [Fintype ((G.induce ({v}ᶜ : Set V)).neighborSet x)] :
    G.degree x.1 ≤ (G.induce ({v}ᶜ : Set V)).degree x + (if G.Adj v x.1 then 1 else 0) := by
  classical
  rw [← G.card_neighborFinset_eq_degree, ← (G.induce ({v}ᶜ : Set V)).card_neighborFinset_eq_degree]
  have hsub : G.neighborFinset x.1 ⊆
      ((G.induce ({v}ᶜ : Set V)).neighborFinset x).map (Function.Embedding.subtype _) ∪ {v} := by
    intro w hw; rw [Finset.mem_union, Finset.mem_singleton]
    by_cases hwv : w = v
    · exact Or.inr hwv
    · exact Or.inl (Finset.mem_map.mpr ⟨⟨w, hwv⟩,
        ((G.induce ({v}ᶜ : Set V)).mem_neighborFinset x ⟨w, hwv⟩).mpr
          ((G.mem_neighborFinset x.1 w).mp hw), rfl⟩)
  by_cases hadj : G.Adj v x.1
  · simp only [hadj, ↓reduceIte]
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by simp))
  · simp only [hadj, ↓reduceIte, add_zero]
    have hsub' : G.neighborFinset x.1 ⊆
        ((G.induce ({v}ᶜ : Set V)).neighborFinset x).map (Function.Embedding.subtype _) :=
      fun w hw ↦ (Finset.mem_union.mp (hsub hw)).resolve_right fun hs ↦
        hadj (Finset.mem_singleton.mp hs ▸ ((G.mem_neighborFinset x.1 w).mp hw).symm)
    exact (Finset.card_le_card hsub').trans (by simp)

private lemma acyclicComponentCount_induce_compl_of_degree_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.degree v = 0 →
      acyclicComponentCount (G.induce ({v}ᶜ : Set V)) + 1 = acyclicComponentCount G) ∧
    (G.degree v = 1 →
      acyclicComponentCount (G.induce ({v}ᶜ : Set V)) ≤ acyclicComponentCount G) := by
  classical
  let G' := G.induce ({v}ᶜ : Set V); let c₀ := G.connectedComponentMk v
  let T_out : Set G'.ConnectedComponent :=
    {d : G'.ConnectedComponent | d.toSimpleGraph.IsTree ∧ (Subtype.val '' d.supp) ∩ c₀.supp = ∅}
  let T_in : Set G'.ConnectedComponent :=
    {d : G'.ConnectedComponent | d.toSimpleGraph.IsTree ∧
      ((Subtype.val '' d.supp) ∩ c₀.supp).Nonempty}
  have hunion : T_out ∪ T_in = {d : G'.ConnectedComponent | d.toSimpleGraph.IsTree} := by
    ext d; simp only [Set.mem_union, Set.mem_ofPred_eq, T_out, T_in]
    by_cases h : ((Subtype.val '' d.supp) ∩ c₀.supp).Nonempty
    · simp [h, Set.nonempty_iff_ne_empty.mp h]
    · simp [Set.not_nonempty_iff_eq_empty.mp h]
  have hdisj : Disjoint T_out T_in :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.nonempty_iff_ne_empty.mp h2.2 h1.2
  let incl : G' →g G := ⟨Subtype.val, fun h ↦ h⟩
  have hmap_supp_eq : ∀ d ∈ T_out, (d.map incl).supp = Subtype.val '' d.supp := by
    intro d hd; obtain ⟨u₀, hu₀⟩ := d.nonempty_supp
    have hu₀_not : u₀.1 ∉ c₀.supp := fun hm ↦ by
      have : u₀.1 ∈ (Subtype.val '' d.supp) ∩ c₀.supp := ⟨⟨u₀, hu₀, rfl⟩, hm⟩
      rw [hd.2] at this; exact this
    have hd_eq : d = G'.connectedComponentMk u₀ :=
      ((ConnectedComponent.mem_supp_iff d u₀).mp hu₀).symm
    have hmap_eq : d.map incl = G.connectedComponentMk u₀.1 := by rw [hd_eq]; rfl
    ext w
    simp only [ConnectedComponent.mem_supp_iff, hmap_eq, ConnectedComponent.eq, Set.mem_image]
    constructor
    · intro hreach
      have hw_ne : w ∈ ({v}ᶜ : Set V) := fun h ↦ hu₀_not (by
        rw [Set.mem_singleton_iff] at h; subst h
        rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]; exact hreach.symm)
      obtain ⟨p⟩ := hreach
      have hp_no_v : ∀ z ∈ p.support, z ∈ ({v}ᶜ : Set V) := fun z hz hzv ↦ hu₀_not (by
        rw [Set.mem_singleton_iff] at hzv; subst hzv
        rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
        exact (p.reachable_of_mem_support hz p.end_mem_support).symm)
      refine ⟨⟨w, hw_ne⟩, ?_, rfl⟩; rw [hd_eq, ConnectedComponent.eq]
      exact ⟨(p.induce ({v}ᶜ : Set V) hp_no_v).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
    · rintro ⟨x, hx, rfl⟩
      exact (ConnectedComponent.exact (((ConnectedComponent.mem_supp_iff d x).mp hx).trans
        hd_eq)).map incl
  have hT_out_maps : ∀ d ∈ T_out, (d.map incl).toSimpleGraph.IsTree ∧ d.map incl ≠ c₀ := by
    intro d hd; have hsupp := hmap_supp_eq d hd; obtain ⟨u₀, hu₀⟩ := d.nonempty_supp
    have hne_c₀ : d.map incl ≠ c₀ := fun heq ↦ by
      have hm : u₀.1 ∈ (d.map incl).supp := by rw [hsupp]; exact ⟨u₀, hu₀, rfl⟩
      rw [heq] at hm
      have : u₀.1 ∈ (Subtype.val '' d.supp) ∩ c₀.supp := ⟨⟨u₀, hu₀, rfl⟩, hm⟩
      rw [hd.2] at this; exact this
    let f : d → d.map incl := fun ⟨x, hx⟩ ↦
      ⟨x.1, by change x.1 ∈ (d.map incl).supp; rw [hsupp]; exact ⟨x, hx, rfl⟩⟩
    have hf_bij : Function.Bijective f :=
      ⟨fun a b h ↦ Subtype.ext (Subtype.ext (show (f a).1 = (f b).1 from congrArg Subtype.val h)),
        fun ⟨w, hw⟩ ↦ by
          have hw' : w ∈ Subtype.val '' d.supp := by rw [← hsupp]; exact hw
          obtain ⟨x, hx, rfl⟩ := hw'; exact ⟨⟨x, hx⟩, rfl⟩⟩
    let iso : d.toSimpleGraph ≃g (d.map incl).toSimpleGraph :=
      { Equiv.ofBijective f hf_bij with map_rel_iff' := Iff.rfl }
    exact ⟨iso.isTree_iff.mp hd.1, hne_c₀⟩
  have hT_out_inj : Set.InjOn (ConnectedComponent.map incl) T_out := by
    intro d₁ hd₁ d₂ hd₂ heq; obtain ⟨u₁, hu₁⟩ := d₁.nonempty_supp
    have hm : u₁.1 ∈ Subtype.val '' d₂.supp := by
      rw [← hmap_supp_eq d₂ hd₂, ← heq, hmap_supp_eq d₁ hd₁]; exact ⟨u₁, hu₁, rfl⟩
    obtain ⟨u₂, hu₂, hu_eq⟩ := hm
    exact ConnectedComponent.eq_of_common_vertex hu₁ (Subtype.ext hu_eq.symm ▸ hu₂)
  have hwalk_last : ∀ {a b : V}, G.Walk a b → b = v → ∀ (hav : a ≠ v),
      ∃ w : V, ∃ hw : w ≠ v, G'.Reachable ⟨a, hav⟩ ⟨w, hw⟩ ∧ G.Adj v w := by
    intro a b q hbv hav; induction q with
    | nil => exact (hav hbv).elim
    | @cons x y _ hxy _ ih =>
      by_cases hyv : y = v
      · subst hyv; exact ⟨x, hav, .refl _, hxy.symm⟩
      · obtain ⟨w, hw, hreach, hadj⟩ := ih hbv hyv
        exact ⟨w, hw, (show G'.Adj ⟨x, hav⟩ ⟨y, hyv⟩ from hxy).reachable.trans hreach, hadj⟩
  have hT_in_nbr : ∀ d ∈ T_in, ∃ u : ({v}ᶜ : Set V), u ∈ d.supp ∧ G.Adj v u.1 := by
    rintro d ⟨_, _, ⟨u₀, hu₀, rfl⟩, hx_c₀⟩
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hx_c₀
    obtain ⟨p⟩ := hx_c₀; obtain ⟨w, hw, hreach, hadj⟩ := hwalk_last p rfl u₀.2
    exact ⟨⟨w, hw⟩, (ConnectedComponent.mem_supp_iff d ⟨w, hw⟩).mpr
      ((ConnectedComponent.sound hreach.symm).trans
        ((ConnectedComponent.mem_supp_iff d u₀).mp hu₀)), hadj⟩
  let pickNbr : T_in → G.neighborFinset v := fun ⟨d, hd⟩ ↦
    ⟨(hT_in_nbr d hd).choose.1, (G.mem_neighborFinset v _).mpr (hT_in_nbr d hd).choose_spec.2⟩
  have hpick_inj : Function.Injective pickNbr := by
    rintro ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ heq
    have hu_eq : (hT_in_nbr d₁ hd₁).choose = (hT_in_nbr d₂ hd₂).choose :=
      Subtype.ext (show (pickNbr ⟨d₁, hd₁⟩).1 = (pickNbr ⟨d₂, hd₂⟩).1 from
        congrArg Subtype.val heq)
    exact Subtype.ext (ConnectedComponent.eq_of_common_vertex
      (hT_in_nbr d₁ hd₁).choose_spec.1 (hu_eq ▸ (hT_in_nbr d₂ hd₂).choose_spec.1))
  have hT_in_le : T_in.ncard ≤ G.degree v := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← G.card_neighborFinset_eq_degree v]
    exact (Fintype.card_le_of_injective pickNbr hpick_inj).trans_eq (Fintype.card_coe _)
  have hT_out_sub : ConnectedComponent.map incl '' T_out ⊆
      {c : G.ConnectedComponent | c.toSimpleGraph.IsTree} \ {c₀} := by
    rintro _ ⟨d, hd, rfl⟩
    exact ⟨(hT_out_maps d hd).1, fun h ↦ (hT_out_maps d hd).2 (Set.mem_singleton_iff.mp h)⟩
  have hle_out : T_out.ncard ≤
      ({c : G.ConnectedComponent | c.toSimpleGraph.IsTree} \ {c₀}).ncard :=
    (Set.InjOn.ncard_image hT_out_inj).symm.trans_le
      (Set.ncard_le_ncard hT_out_sub (Set.toFinite _))
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have hT_in_zero : T_in.ncard = 0 := by omega
    have h_no_edge : ∀ x ∈ c₀.supp, x = v := fun x hx ↦ by
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hx; obtain ⟨p⟩ := hx
      have hwalk : ∀ {a b : V}, G.Walk a b → b = v → a = v := fun q hbv ↦ by
        induction q with
        | nil => exact hbv
        | @cons r s _ hrs _ ih =>
          have hsv : s = v := ih hbv; subst hsv
          have hpos : 0 < G.degree s := by
            rw [← G.card_neighborFinset_eq_degree s]
            exact Finset.card_pos.mpr ⟨r, (G.mem_neighborFinset s r).mpr hrs.symm⟩
          omega
      exact hwalk p rfl
    have hc₀_tree : c₀.toSimpleGraph.IsTree := by
      have : Subsingleton c₀ := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦
        Subtype.ext ((h_no_edge a ha).trans (h_no_edge b hb).symm)⟩
      have : Nonempty c₀ := ⟨⟨v, ConnectedComponent.connectedComponentMk_mem⟩⟩
      exact IsTree.of_subsingleton
    have hsurj : {c : G.ConnectedComponent | c.toSimpleGraph.IsTree} \ {c₀} ⊆
        ConnectedComponent.map incl '' T_out := by
      intro c ⟨hctree, hc_ne⟩; obtain ⟨w, hw⟩ := c.nonempty_supp
      have hc_eq : c = G.connectedComponentMk w :=
        ((ConnectedComponent.mem_supp_iff c w).mp hw).symm
      have hw_ne_v : w ≠ v := fun h ↦ hc_ne (Set.mem_singleton_iff.mpr (by rw [hc_eq, h]))
      let d := G'.connectedComponentMk ⟨w, hw_ne_v⟩
      have hd_disj : (Subtype.val '' d.supp) ∩ c₀.supp = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false,
          not_and]
        rintro ⟨y, _, rfl⟩ hz_c₀; exact y.2 (h_no_edge y.1 hz_c₀)
      have hsupp_d : c.supp = Subtype.val '' d.supp := by
        ext z
        simp only [hc_eq, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_image]
        constructor
        · intro hreach
          have hzv : z ∈ ({v}ᶜ : Set V) := fun h ↦ hc_ne (Set.mem_singleton_iff.mpr (by
            rw [Set.mem_singleton_iff] at h; subst h
            rw [hc_eq]; exact ConnectedComponent.sound hreach.symm))
          obtain ⟨p⟩ := hreach
          have hp_no_v : ∀ s ∈ p.support, s ∈ ({v}ᶜ : Set V) := fun s hs hsv ↦
            hc_ne (Set.mem_singleton_iff.mpr (by
              rw [Set.mem_singleton_iff] at hsv; subst hsv; rw [hc_eq]
              exact ConnectedComponent.sound
                (p.reachable_of_mem_support hs p.end_mem_support).symm))
          exact ⟨⟨z, hzv⟩, ConnectedComponent.sound
            ⟨(p.induce ({v}ᶜ : Set V) hp_no_v).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff d x).mp hx)).map incl
      let f : d → c := fun ⟨x, hx⟩ ↦ ⟨x.1, by change x.1 ∈ c.supp; rw [hsupp_d]; exact ⟨x, hx, rfl⟩⟩
      have hf_bij : Function.Bijective f :=
        ⟨fun a b h ↦ Subtype.ext (Subtype.ext (show (f a).1 = (f b).1 from congrArg Subtype.val h)),
          fun ⟨z, hz⟩ ↦ by
            have hz' : z ∈ Subtype.val '' d.supp := by rw [← hsupp_d]; exact hz
            obtain ⟨x, hx, rfl⟩ := hz'; exact ⟨⟨x, hx⟩, rfl⟩⟩
      let iso : d.toSimpleGraph ≃g c.toSimpleGraph :=
        { Equiv.ofBijective f hf_bij with map_rel_iff' := Iff.rfl }
      exact ⟨d, ⟨iso.isTree_iff.mpr hctree, hd_disj⟩, by rw [hc_eq]; rfl⟩
    have heq_out : T_out.ncard =
        ({c : G.ConnectedComponent | c.toSimpleGraph.IsTree} \ {c₀}).ncard := by
      rw [← Set.Subset.antisymm hT_out_sub hsurj, Set.InjOn.ncard_image hT_out_inj]
    have hc₀_mem : c₀ ∈ {c : G.ConnectedComponent | c.toSimpleGraph.IsTree} := hc₀_tree
    have hsdiff := Set.ncard_sdiff_singleton_add_one hc₀_mem (Set.toFinite _)
    change acyclicComponentCount G' + 1 = acyclicComponentCount G
    rw [acyclicComponentCount_def, ← hunion,
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hT_in_zero, add_zero,
      heq_out, acyclicComponentCount_def, ← hsdiff]
  · change acyclicComponentCount G' ≤ acyclicComponentCount G
    by_cases hT_in_ne : T_in.Nonempty
    · obtain ⟨d₀, hd₀⟩ := hT_in_ne
      obtain ⟨u, hvu, hu_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp h1
      have hc₀_tree : c₀.toSimpleGraph.IsTree := by
        refine ⟨c₀.connected_toSimpleGraph, fun x p hp ↦ ?_⟩
        let pG : G.Walk x.1 x.1 := p.map c₀.toSimpleGraph_hom
        have hpG : pG.IsCycle := hp.map fun _ _ h ↦ Subtype.ext h
        have hv_not_pG : v ∉ pG.support := fun hv_mem ↦ by
          let q := pG.rotate v hv_mem; have hq : q.IsCycle := hpG.rotate hv_mem
          cases hq_cons : q with
          | nil => exact hq.not_nil (hq_cons ▸ Walk.Nil.nil)
          | @cons _ u₁ _ hvu₁ rest =>
            obtain ⟨_, hnot_edges⟩ := (Walk.cons_isCycle_iff rest hvu₁).mp (hq_cons ▸ hq)
            cases hrest_rev : rest.reverse with
            | nil =>
              have hnil : rest = .nil := by
                have := congrArg Walk.reverse hrest_rev; simpa using this
              cases hnil; exact hvu₁.ne rfl
            | @cons _ u₂ _ hvu₂ _ =>
              have hu12 : u₁ = u₂ := (hu_uniq u₁ hvu₁).trans (hu_uniq u₂ hvu₂).symm
              have he_u₂ : s(v, u₂) ∈ rest.edges := by
                have he_rev : s(v, u₂) ∈ rest.reverse.edges := by
                  rw [hrest_rev, Walk.edges_cons]; exact List.mem_cons_self
                rwa [Walk.edges_reverse, List.mem_reverse] at he_rev
              exact hnot_edges (hu12.symm ▸ he_u₂)
        have hno_v : ∀ z ∈ pG.support, z ∈ ({v}ᶜ : Set V) := fun z hz hzv ↦
          hv_not_pG ((Set.mem_singleton_iff.mp hzv) ▸ hz)
        have hx_ne : x.1 ∈ ({v}ᶜ : Set V) := hno_v x.1 pG.start_mem_support
        let pG' : G'.Walk ⟨x.1, hx_ne⟩ ⟨x.1, hx_ne⟩ :=
          (pG.induce ({v}ᶜ : Set V) hno_v).copy (Subtype.ext rfl) (Subtype.ext rfl)
        have hpG'_map : pG'.map incl = pG := by
          dsimp only [pG']; rw [Walk.map_copy]
          have hmap_ind : ∀ {a b : V} (w : G.Walk a b) (hw : ∀ z ∈ w.support, z ∈ ({v}ᶜ : Set V)),
              (w.induce ({v}ᶜ : Set V) hw).map incl = w := fun w hw ↦ by
            induction w with
            | nil => rfl
            | @cons _ _ _ hrs _ ih =>
              simp only [Walk.induce_cons, Walk.map_cons]; exact congrArg (Walk.cons hrs) (ih _)
          simpa using hmap_ind pG hno_v
        have hpG'_cyc : pG'.IsCycle := Walk.IsCycle.of_map (hpG'_map.symm ▸ hpG)
        have hx_c₀ : x.1 ∈ c₀.supp := x.2
        rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hx_c₀
        obtain ⟨w_xv⟩ := hx_c₀
        obtain ⟨w, hw, hreach_w, hvw⟩ := hwalk_last w_xv rfl hx_ne
        have hw_u : (⟨w, hw⟩ : ({v}ᶜ : Set V)) = ⟨u, hvu.ne.symm⟩ := Subtype.ext (hu_uniq w hvw)
        have hreach_u : G'.Reachable ⟨x.1, hx_ne⟩ ⟨u, hvu.ne.symm⟩ := hw_u ▸ hreach_w
        have hd₀_u : ⟨u, hvu.ne.symm⟩ ∈ d₀.supp := by
          have hsub_u : (hT_in_nbr d₀ hd₀).choose = ⟨u, hvu.ne.symm⟩ :=
            Subtype.ext (hu_uniq _ (hT_in_nbr d₀ hd₀).choose_spec.2)
          exact hsub_u ▸ (hT_in_nbr d₀ hd₀).choose_spec.1
        have hx_in_d₀ : ⟨x.1, hx_ne⟩ ∈ d₀.supp :=
          (ConnectedComponent.mem_supp_iff d₀ _).mpr ((ConnectedComponent.sound hreach_u).trans
            ((ConnectedComponent.mem_supp_iff d₀ _).mp hd₀_u))
        have hpG'_in_d₀ : ∀ y ∈ pG'.support, y ∈ d₀.supp := fun y hy ↦
          (ConnectedComponent.mem_supp_iff d₀ y).mpr
            ((ConnectedComponent.sound
              (pG'.reachable_of_mem_support pG'.start_mem_support hy).symm).trans
              ((ConnectedComponent.mem_supp_iff d₀ _).mp hx_in_d₀))
        let incl_d₀ : G'.induce d₀.supp →g G' := ⟨Subtype.val, fun h ↦ h⟩
        let p_d₀ : (G'.induce d₀.supp).Walk ⟨⟨x.1, hx_ne⟩, hx_in_d₀⟩ ⟨⟨x.1, hx_ne⟩, hx_in_d₀⟩ :=
          (pG'.induce d₀.supp hpG'_in_d₀).copy (Subtype.ext rfl) (Subtype.ext rfl)
        have hp_d₀_map : p_d₀.map incl_d₀ = pG' := by
          dsimp only [p_d₀]; rw [Walk.map_copy]
          have hmap_ind : ∀ {a b : ({v}ᶜ : Set V)} (w : G'.Walk a b)
              (hw : ∀ y ∈ w.support, y ∈ d₀.supp), (w.induce d₀.supp hw).map incl_d₀ = w :=
            fun w hw ↦ by
              induction w with
              | nil => rfl
              | @cons _ _ _ hrs _ ih =>
                simp only [Walk.induce_cons, Walk.map_cons]; exact congrArg (Walk.cons hrs) (ih _)
          simpa using hmap_ind pG' hpG'_in_d₀
        exact hd₀.1.isAcyclic _ (Walk.IsCycle.of_map (hp_d₀_map.symm ▸ hpG'_cyc))
      have hc₀_mem : c₀ ∈ {c : G.ConnectedComponent | c.toSimpleGraph.IsTree} := hc₀_tree
      have hsdiff := Set.ncard_sdiff_singleton_add_one hc₀_mem (Set.toFinite _)
      rw [acyclicComponentCount_def, ← hunion,
        Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), acyclicComponentCount_def]
      omega
    · have hT_in_zero : T_in.ncard = 0 := by
        rw [Set.not_nonempty_iff_eq_empty.mp hT_in_ne, Set.ncard_empty]
      have hsdiff_le := Set.ncard_sdiff_singleton_le
        {c : G.ConnectedComponent | c.toSimpleGraph.IsTree} c₀
      rw [acyclicComponentCount_def, ← hunion,
        Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hT_in_zero, add_zero,
        acyclicComponentCount_def]
      omega

private lemma acyclicComponentCount_induce_compl_le_one_of_minDegree_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (hv2 : G.degree v = 2)
    (hmin : G.minDegree = 2) :
    acyclicComponentCount (G.induce ({v}ᶜ : Set V)) ≤ 1 := by
  classical
  let G' := G.induce ({v}ᶜ : Set V)
  by_contra hgt
  have htwo : 1 < {d : G'.ConnectedComponent | d.toSimpleGraph.IsTree}.ncard := by
    change 1 < acyclicComponentCount G'; change ¬ acyclicComponentCount G' ≤ 1 at hgt; omega
  obtain ⟨d₁, d₂, hd₁, hd₂, hd_ne⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp htwo
  have htwo_nbrs : ∀ d : G'.ConnectedComponent, d.toSimpleGraph.IsTree →
      2 ≤ (G.neighborFinset v ∩ (d.supp.toFinset.map (Function.Embedding.subtype _))).card := by
    intro d hdtree
    have : Nonempty d := hdtree.connected.nonempty
    have hdeg_pos : ∀ u : d, 1 ≤ d.toSimpleGraph.degree u := fun u ↦ by
      rw [degree_toSimpleGraph_eq G' d u]
      have h2_le : 2 ≤ G.degree u.1.1 := hmin ▸ G.minDegree_le_degree u.1.1
      have hle := degree_induce_compl_add_ge G v u.1
      change G.degree u.1.1 ≤ G'.degree u.1 + _ at hle; split_ifs at hle <;> omega
    have : Nontrivial d := by
      obtain ⟨u₀⟩ := ‹Nonempty d›
      obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp
        (by rw [d.toSimpleGraph.card_neighborFinset_eq_degree]; exact hdeg_pos u₀)
      exact ⟨⟨u₀, u₁, ((d.toSimpleGraph.mem_neighborFinset u₀ u₁).mp hu₁).ne⟩⟩
    obtain ⟨x₁, x₂, hx_ne, hx₁_deg, hx₂_deg⟩ := hdtree.exists_ne_and_degree_eq_one
    have hx_adj_v : ∀ x : d, d.toSimpleGraph.degree x = 1 → G.Adj v x.1.1 := fun x hx1 ↦ by
      rw [degree_toSimpleGraph_eq G' d x] at hx1
      have h2_le : 2 ≤ G.degree x.1.1 := hmin ▸ G.minDegree_le_degree x.1.1
      have hle := degree_induce_compl_add_ge G v x.1
      change G.degree x.1.1 ≤ G'.degree x.1 + _ at hle
      by_contra hnot; simp only [hnot, ↓reduceIte, add_zero] at hle; omega
    have hx₁_mem : x₁.1.1 ∈ G.neighborFinset v ∩
        (d.supp.toFinset.map (Function.Embedding.subtype _)) :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hx_adj_v x₁ hx₁_deg),
        Finset.mem_map.mpr ⟨x₁.1, Set.mem_toFinset.mpr x₁.2, rfl⟩⟩
    have hx₂_mem : x₂.1.1 ∈ G.neighborFinset v ∩
        (d.supp.toFinset.map (Function.Embedding.subtype _)) :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hx_adj_v x₂ hx₂_deg),
        Finset.mem_map.mpr ⟨x₂.1, Set.mem_toFinset.mpr x₂.2, rfl⟩⟩
    have hsub_pair : ({x₁.1.1, x₂.1.1} : Finset V) ⊆ G.neighborFinset v ∩
        (d.supp.toFinset.map (Function.Embedding.subtype _)) := fun z hz ↦
      (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ hx₁_mem)
        (fun h ↦ Finset.mem_singleton.mp h ▸ hx₂_mem)
    have hx12_ne : x₁.1.1 ≠ x₂.1.1 := Subtype.val_injective.ne (Subtype.val_injective.ne hx_ne)
    exact (Finset.card_pair hx12_ne).symm.trans_le (Finset.card_le_card hsub_pair)
  have h1 := htwo_nbrs d₁ hd₁; have h2_ := htwo_nbrs d₂ hd₂
  have hdisj_12 : Disjoint
      (G.neighborFinset v ∩ (d₁.supp.toFinset.map (Function.Embedding.subtype _)))
      (G.neighborFinset v ∩ (d₂.supp.toFinset.map (Function.Embedding.subtype _))) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    rw [Finset.mem_inter, Finset.mem_map] at hw1 hw2
    obtain ⟨_, ⟨y₁, hy₁, rfl⟩⟩ := hw1; obtain ⟨_, ⟨y₂, hy₂, hy_eq⟩⟩ := hw2
    exact hd_ne (ConnectedComponent.eq_of_common_vertex (Set.mem_toFinset.mp hy₁)
      (Subtype.ext hy_eq.symm ▸ Set.mem_toFinset.mp hy₂))
  have hcard_le := (Finset.card_union_of_disjoint hdisj_12).symm.trans_le
    ((Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
      Finset.inter_subset_left)).trans_eq (G.card_neighborFinset_eq_degree v))
  omega

/-- **Potential Bound for `2`-Degenerate Spanning Subgraphs of `3`-Degenerate Graphs**: every
finite `3`-subgraph-degenerate simple graph `G` contains a `2`-degenerate spanning subgraph `H ≤ G`
satisfying
`2 * (G.edgeSet \ H.edgeSet).ncard + Nat.card V ≤ G.edgeSet.ncard + acyclicComponentCount G`. -/
theorem IsSubgraphDegenerate.exists_le_isDegenerate_two_mul_sdiff_le {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG3 : G.IsSubgraphDegenerate 3) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsDegenerate 2 ∧
      2 * (G.edgeSet \ H.edgeSet).ncard + Nat.card V ≤
        G.edgeSet.ncard + acyclicComponentCount G := by
  suffices hmain : ∀ (n : ℕ) (W : Type _) [Finite W] (K : SimpleGraph W),
      Nat.card W = n → K.IsSubgraphDegenerate 3 →
      ∃ H : SimpleGraph W, H ≤ K ∧ H.IsDegenerate 2 ∧
        2 * (K.edgeSet \ H.edgeSet).ncard + n ≤ K.edgeSet.ncard + acyclicComponentCount K from
    hmain (Nat.card V) V G rfl hG3
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ K hcard hK3
    classical
    let _ := Fintype.ofFinite W
    by_cases hn0 : n = 0
    · exact ⟨K, le_rfl, K.isSubgraphDegenerate_card_sub_one_of_finite.isDegenerate.mono (by omega),
        by simp [hn0]⟩
    have : Nonempty W := (Nat.card_pos_iff.mp (by omega)).1
    obtain ⟨v, hv_min⟩ := K.exists_minimal_degree_vertex
    have hv_le3 : K.degree v ≤ 3 := by
      rw [← hv_min]
      obtain ⟨⟨w, hw⟩, hw_le⟩ := (isSubgraphDegenerate_iff_forall_induce.mp hK3)
        Finset.univ Finset.univ_nonempty
      have hw_eq : (K.induce ((Finset.univ : Finset W) : Set W)).degree ⟨w, hw⟩ = K.degree w := by
        let hiso : K.induce ((Finset.univ : Finset W) : Set W) ≃g K :=
          { toFun := Subtype.val, invFun := fun y ↦ ⟨y, Finset.mem_univ y⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
        exact (hiso.degree_eq ⟨w, hw⟩).symm
      exact (K.minDegree_le_degree w).trans (hw_eq ▸ hw_le)
    have hcard_S : Nat.card ({v}ᶜ : Set W) + 1 = n := by
      have hadd := Set.ncard_add_ncard_compl ({v} : Set W)
      rw [Set.ncard_singleton, ← Nat.card_coe_set_eq, hcard] at hadd; omega
    obtain ⟨H', hH'_le, hH'_deg2, hH'_bound⟩ :=
      ih (Nat.card ({v}ᶜ : Set W)) (by omega) ({v}ᶜ : Set W) (K.induce ({v}ᶜ : Set W)) rfl
        (hK3.induce ({v}ᶜ : Set W))
    have hedge_K := ncard_edgeSet_induce_compl_add_degree K v
    have hnbr_ncard : (K.neighborSet v).ncard = K.degree v := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, K.card_neighborSet_eq_degree]
    rcases (by omega : K.degree v = 0 ∨ K.degree v = 1 ∨ K.degree v = 2 ∨ K.degree v = 3) with
        hd0 | hd1 | hd2 | hd3
    · have hH_deg2 := isDegenerate_two_liftComplGraph hH'_deg2 (T := K.neighborSet v) (by omega)
      obtain ⟨hH_le, hedge_eq⟩ :=
        ncard_edgeSet_sdiff_liftComplGraph hH'_le (Set.Subset.refl (K.neighborSet v))
      have htau := (acyclicComponentCount_induce_compl_of_degree_le_one K v).1 hd0
      exact ⟨_, hH_le, hH_deg2, by omega⟩
    · have hH_deg2 := isDegenerate_two_liftComplGraph hH'_deg2 (T := K.neighborSet v) (by omega)
      obtain ⟨hH_le, hedge_eq⟩ :=
        ncard_edgeSet_sdiff_liftComplGraph hH'_le (Set.Subset.refl (K.neighborSet v))
      have htau := (acyclicComponentCount_induce_compl_of_degree_le_one K v).2 hd1
      exact ⟨_, hH_le, hH_deg2, by omega⟩
    · have hmin2 : K.minDegree = 2 := hv_min.trans hd2
      have htauK := acyclicComponentCount_eq_zero_of_two_le_minDegree K (by omega)
      have htauK' := acyclicComponentCount_induce_compl_le_one_of_minDegree_two K v hd2 hmin2
      have hH_deg2 := isDegenerate_two_liftComplGraph hH'_deg2 (T := K.neighborSet v) (by omega)
      obtain ⟨hH_le, hedge_eq⟩ :=
        ncard_edgeSet_sdiff_liftComplGraph hH'_le (Set.Subset.refl (K.neighborSet v))
      exact ⟨_, hH_le, hH_deg2, by omega⟩
    · have hmin3 : K.minDegree = 3 := hv_min.trans hd3
      have htauK := acyclicComponentCount_eq_zero_of_two_le_minDegree K (by omega)
      have : Nonempty ({v}ᶜ : Set W) := by
        obtain ⟨w, hw⟩ := Finset.card_pos.mp
          (by rw [K.card_neighborFinset_eq_degree]; omega : 0 < (K.neighborFinset v).card)
        exact ⟨⟨w, ((K.mem_neighborFinset v w).mp hw).ne.symm⟩⟩
      have hminK' : 2 ≤ (K.induce ({v}ᶜ : Set W)).minDegree :=
        (K.induce ({v}ᶜ : Set W)).le_minDegree_of_forall_le_degree 2 fun x ↦ by
          have h3_le : 3 ≤ K.degree x.1 := hmin3 ▸ K.minDegree_le_degree x.1
          have hle := degree_induce_compl_add_ge K v x
          split_ifs at hle <;> omega
      have htauK' :=
        acyclicComponentCount_eq_zero_of_two_le_minDegree (K.induce ({v}ᶜ : Set W)) hminK'
      obtain ⟨T, hT_sub, hT_card⟩ := Set.exists_subset_card_eq (s := K.neighborSet v) (n := 2)
        (by omega)
      have hH_deg2 := isDegenerate_two_liftComplGraph hH'_deg2 (le_of_eq hT_card)
      obtain ⟨hH_le, hedge_eq⟩ := ncard_edgeSet_sdiff_liftComplGraph hH'_le hT_sub
      exact ⟨_, hH_le, hH_deg2, by omega⟩

/-- `SimpleGraph.IsDegenerate` formulation of the `3`-degenerate acyclic-component potential
theorem. -/
theorem IsDegenerate.exists_le_isDegenerate_two_mul_sdiff_le {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG3 : G.IsDegenerate 3) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsDegenerate 2 ∧
      2 * (G.edgeSet \ H.edgeSet).ncard + Nat.card V ≤
        G.edgeSet.ncard + acyclicComponentCount G :=
  IsSubgraphDegenerate.exists_le_isDegenerate_two_mul_sdiff_le hG3.isSubgraphDegenerate

private lemma ncard_edgeSet_add_acyclicComponentCount_le_two_mul_card {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) (hcf : G.CliqueFree 3) :
    G.edgeSet.ncard + acyclicComponentCount G ≤ 2 * Nat.card V := by
  classical
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite G.ConnectedComponent
  have hsum_V := G.sum_connectedComponent_ncard_supp
  have hsum_E := G.sum_connectedComponent_ncard_edgeSet
  have htau_eq : acyclicComponentCount G =
      ∑ c : G.ConnectedComponent, if c.toSimpleGraph.IsTree then 1 else 0 := by
    rw [acyclicComponentCount_def, Set.ncard_eq_toFinset_card']; simp [Finset.sum_boole]
  rw [← hsum_E, htau_eq, ← Finset.sum_add_distrib, ← hsum_V, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hc_card : Nat.card c = c.supp.ncard := Nat.card_coe_set_eq c.supp
  by_cases htree : c.toSimpleGraph.IsTree
  · simp only [htree, ↓reduceIte]; have h1 := htree.ncard_edgeSet_add_one
    have _hpos : 1 ≤ c.supp.ncard := (Set.ncard_pos (Set.toFinite _)).mpr c.nonempty_supp; omega
  · simp only [htree, ↓reduceIte, add_zero]
    obtain ⟨_, p, hp⟩ := not_isAcyclic_iff_exists_isCycle.mp fun ha ↦
      htree ⟨c.connected_toSimpleGraph, ha⟩
    have hcard3 : 3 ≤ Nat.card c := by
      have hlen := hp.three_le_length
      have hle : p.support.tail.length ≤ Fintype.card c := hp.support_nodup.length_le_card
      rw [List.length_tail, Walk.length_support] at hle; rw [Nat.card_eq_fintype_card]; omega
    have hW_c : c.toSimpleGraph.IsWagnerPlanar :=
      hG.of_isMinor (IsMinor.of_injective_of_adj Subtype.val_injective fun _ _ h ↦ h)
    have hcf_c : c.toSimpleGraph.CliqueFree 3 :=
      hcf.comap ⟨(_root_.SimpleGraph.Embedding.induce c.supp).toCopy⟩
    have heuler := hW_c.satisfiesEulerPlanarBound.2 hcard3 hcf_c; omega

/-- **Krisam's `n / 2` Edge-Deletion Theorem** (triangle-free Wagner-planar spanning-subgraph form):
every finite triangle-free Wagner-planar simple graph `G` contains a `2`-degenerate spanning
subgraph `H ≤ G` with `2 * (G.edgeSet \ H.edgeSet).ncard ≤ Nat.card V`. -/
theorem IsWagnerPlanar.exists_le_isDegenerate_two_of_cliqueFree {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) (hcf : G.CliqueFree 3) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsDegenerate 2 ∧
      2 * (G.edgeSet \ H.edgeSet).ncard ≤ Nat.card V := by
  have h3 : G.IsSubgraphDegenerate 3 :=
    (hG.isDegenerate_three_of_cliqueFree hcf).isSubgraphDegenerate
  obtain ⟨H, hHG, hH2, hpot⟩ :=
    IsSubgraphDegenerate.exists_le_isDegenerate_two_mul_sdiff_le h3
  have heuler := ncard_edgeSet_add_acyclicComponentCount_le_two_mul_card hG hcf
  exact ⟨H, hHG, hH2, by omega⟩

/-- **Krisam's `n / 2` Edge-Deletion Theorem** (triangle-free topologically planar spanning-subgraph
form): every finite triangle-free topologically planar simple graph `G` contains a `2`-degenerate
spanning subgraph `H ≤ G` with `2 * (G.edgeSet \ H.edgeSet).ncard ≤ Nat.card V`. -/
theorem IsTopologicallyPlanar.exists_le_isDegenerate_two_of_cliqueFree {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (hcf : G.CliqueFree 3) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsDegenerate 2 ∧
      2 * (G.edgeSet \ H.edgeSet).ncard ≤ Nat.card V :=
  IsWagnerPlanar.exists_le_isDegenerate_two_of_cliqueFree
    ((isTopologicallyPlanar_iff_isWagnerPlanar G).mp hG) hcf

/-- **Krisam's `n / 2` Edge-Deletion Theorem** (bipartite Wagner-planar spanning-subgraph form):
every finite bipartite Wagner-planar simple graph `G` contains a `2`-degenerate spanning subgraph
`H ≤ G` with `2 * (G.edgeSet \ H.edgeSet).ncard ≤ Nat.card V`. -/
theorem IsWagnerPlanar.exists_le_isDegenerate_two_of_isBipartite {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) (hbip : G.IsBipartite) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsDegenerate 2 ∧
      2 * (G.edgeSet \ H.edgeSet).ncard ≤ Nat.card V :=
  IsWagnerPlanar.exists_le_isDegenerate_two_of_cliqueFree hG (hbip.cliqueFree (by decide))

/-- **Krisam's `n / 2` Edge-Deletion Theorem** (bipartite topologically planar spanning-subgraph
form): every finite bipartite topologically planar simple graph `G` contains a `2`-degenerate
spanning subgraph `H ≤ G` with `2 * (G.edgeSet \ H.edgeSet).ncard ≤ Nat.card V`. -/
theorem IsTopologicallyPlanar.exists_le_isDegenerate_two_of_isBipartite {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (hbip : G.IsBipartite) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsDegenerate 2 ∧
      2 * (G.edgeSet \ H.edgeSet).ncard ≤ Nat.card V :=
  IsTopologicallyPlanar.exists_le_isDegenerate_two_of_cliqueFree hG (hbip.cliqueFree (by decide))

/-- Edge-set formulation (`G.deleteEdges s`) of Krisam's `n / 2` theorem for finite triangle-free
Wagner-planar graphs. -/
theorem IsWagnerPlanar.exists_deleteEdges_isDegenerate_two_of_cliqueFree {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) (hcf : G.CliqueFree 3) :
    ∃ s : Set (Sym2 V), s ⊆ G.edgeSet ∧ 2 * s.ncard ≤ Nat.card V ∧
      (G.deleteEdges s).IsDegenerate 2 := by
  obtain ⟨H, hHG, hH2, hle⟩ :=
    IsWagnerPlanar.exists_le_isDegenerate_two_of_cliqueFree hG hcf
  exact ⟨G.edgeSet \ H.edgeSet, Set.sdiff_subset, hle, by
    rwa [G.deleteEdges_sdiff_eq_of_le hHG]⟩

/-- Edge-set formulation (`G.deleteEdges s`) of Krisam's `n / 2` theorem for finite triangle-free
topologically planar graphs. -/
theorem IsTopologicallyPlanar.exists_deleteEdges_isDegenerate_two_of_cliqueFree {V : Type*}
    [Finite V] {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (hcf : G.CliqueFree 3) :
    ∃ s : Set (Sym2 V), s ⊆ G.edgeSet ∧ 2 * s.ncard ≤ Nat.card V ∧
      (G.deleteEdges s).IsDegenerate 2 :=
  IsWagnerPlanar.exists_deleteEdges_isDegenerate_two_of_cliqueFree
    ((isTopologicallyPlanar_iff_isWagnerPlanar G).mp hG) hcf

/-- Edge-set formulation (`G.deleteEdges s`) of Krisam's `n / 2` theorem for finite bipartite
Wagner-planar graphs. -/
theorem IsWagnerPlanar.exists_deleteEdges_isDegenerate_two_of_isBipartite {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) (hbip : G.IsBipartite) :
    ∃ s : Set (Sym2 V), s ⊆ G.edgeSet ∧ 2 * s.ncard ≤ Nat.card V ∧
      (G.deleteEdges s).IsDegenerate 2 :=
  IsWagnerPlanar.exists_deleteEdges_isDegenerate_two_of_cliqueFree hG
    (hbip.cliqueFree (by decide))

/-- Edge-set formulation (`G.deleteEdges s`) of Krisam's `n / 2` theorem for finite bipartite
topologically planar graphs. -/
theorem IsTopologicallyPlanar.exists_deleteEdges_isDegenerate_two_of_isBipartite {V : Type*}
    [Finite V] {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (hbip : G.IsBipartite) :
    ∃ s : Set (Sym2 V), s ⊆ G.edgeSet ∧ 2 * s.ncard ≤ Nat.card V ∧
      (G.deleteEdges s).IsDegenerate 2 :=
  IsTopologicallyPlanar.exists_deleteEdges_isDegenerate_two_of_cliqueFree hG
    (hbip.cliqueFree (by decide))

end ThreeDegeneratePotential

section ConcreteDecompWitnesses

private lemma degree_cubeThreeGraph_eq_three [DecidableRel unitThreeCubeGraph.Adj]
    (x : Fin 3 → Bool) : unitThreeCubeGraph.degree x = 3 := by
  rw [← unitThreeCubeGraph.card_neighborFinset_eq_degree]
  have himg : (Finset.univ : Finset (Fin 3)).image (fun i : Fin 3 ↦ Function.update x i (!x i)) =
      unitThreeCubeGraph.neighborFinset x := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_neighborFinset,
      cubeThreeGraph_adj]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, by simp, fun j hj ↦ (Function.update_of_ne hj (!x i) x).symm⟩
    · rintro ⟨i, hne, hall⟩; refine ⟨i, funext fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self]; cases hx : x j <;> cases hy : y j <;> simp_all
      · rw [Function.update_of_ne hji, hall j hji]
  rw [← himg, Finset.card_image_of_injective]
  · simp
  · intro i j hij; by_contra hne; have := congrFun hij i; simp [hne] at this

/-- The $3$-dimensional cube graph `unitThreeCubeGraph` ($Q_3$) on `Fin 3 → Bool` is bipartite
(`2`-colorable by coordinate parity). -/
theorem isBipartite_cubeThreeGraph : unitThreeCubeGraph.IsBipartite := by
  let par : (Fin 3 → Bool) → Fin 2 := fun x ↦
    ⟨((if x 0 then 1 else 0) + (if x 1 then 1 else 0) + (if x 2 then 1 else 0)) % 2,
      Nat.mod_lt _ (by decide)⟩
  refine ⟨Coloring.mk par fun {u v} hadj ↦ ?_⟩
  rw [cubeThreeGraph_adj] at hadj; obtain ⟨i, hne, hall⟩ := hadj
  dsimp only [par]; rw [ne_eq, Fin.ext_iff]; fin_cases i
  · have h1 := hall 1 (by decide); have h2 := hall 2 (by decide)
    change u 0 ≠ v 0 at hne; rw [h1, h2]
    cases hu : u 0 <;> cases hv : v 0 <;> simp_all <;> omega
  · have h0 := hall 0 (by decide); have h2 := hall 2 (by decide)
    change u 1 ≠ v 1 at hne; rw [h0, h2]
    cases hu : u 1 <;> cases hv : v 1 <;> simp_all <;> omega
  · have h0 := hall 0 (by decide); have h1 := hall 1 (by decide)
    change u 2 ≠ v 2 at hne; rw [h0, h1]
    cases hu : u 2 <;> cases hv : v 2 <;> simp_all <;> omega

/-- The $3$-dimensional cube graph `unitThreeCubeGraph` ($Q_3$) is not `2`-degenerate (since it is
`3`-regular). -/
theorem not_isDegenerate_two_cubeThreeGraph : ¬ unitThreeCubeGraph.IsDegenerate 2 := by
  classical
  intro h2
  have hreg : unitThreeCubeGraph.IsRegularOfDegree 3 := degree_cubeThreeGraph_eq_three
  have hmin : unitThreeCubeGraph.minDegree = 3 := hreg.minDegree_eq
  have hle : unitThreeCubeGraph.minDegree ≤ 2 :=
    (minDegree_le_degeneracy unitThreeCubeGraph).trans h2.isSubgraphDegenerate.degeneracy_le
  omega

/-- Deleting a single edge from `unitThreeCubeGraph` ($Q_3$) yields a `2`-degenerate spanning
subgraph (demonstrating that at least `1` and at most `1 ≤ 8 / 2` edge deletions make $Q_3$
`2`-degenerate). -/
theorem exists_deleteEdges_one_isDegenerate_two_cubeThreeGraph :
    ∃ e ∈ unitThreeCubeGraph.edgeSet, (unitThreeCubeGraph.deleteEdges {e}).IsDegenerate 2 := by
  classical
  let u₀ : Fin 3 → Bool := fun _ ↦ false
  let v₀ : Fin 3 → Bool := Function.update u₀ 0 true
  have hadj₀ : unitThreeCubeGraph.Adj u₀ v₀ := by
    rw [cubeThreeGraph_adj]; exact ⟨0, by simp [u₀, v₀], fun j hj ↦ by simp [u₀, v₀, hj]⟩
  refine ⟨s(u₀, v₀), hadj₀, ?_⟩
  rw [← isSubgraphDegenerate_iff_isDegenerate]; intro S _ hSne
  let H := unitThreeCubeGraph.deleteEdges {s(u₀, v₀)}
  by_cases hSuniv : S = Set.univ
  · subst hSuniv; refine ⟨u₀, Set.mem_univ u₀, ?_⟩
    let E0 : Finset (Fin 3 → Bool) := (unitThreeCubeGraph.neighborFinset u₀).erase v₀
    have hsub : {w : Fin 3 → Bool | w ∈ Set.univ ∧ H.Adj u₀ w} ⊆ (E0 : Set (Fin 3 → Bool)) := by
      rintro z ⟨_, hz⟩; rw [deleteEdges_adj, Set.mem_singleton_iff] at hz
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨fun hzv ↦ hz.2 (by rw [hzv]), (mem_neighborFinset _ _ _).mpr hz.1⟩)
    have hcard_er : (E0 : Set (Fin 3 → Bool)).ncard = 2 := by
      rw [Set.ncard_coe_finset,
        Finset.card_erase_of_mem ((unitThreeCubeGraph.mem_neighborFinset u₀ v₀).mpr hadj₀),
        unitThreeCubeGraph.card_neighborFinset_eq_degree, degree_cubeThreeGraph_eq_three u₀]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq hcard_er
  · obtain ⟨w_out, hw_out⟩ : ∃ w, w ∉ S := by
      by_contra hall; push Not at hall; exact hSuniv (Set.eq_univ_of_forall hall)
    obtain ⟨w_in, hw_in⟩ := hSne
    obtain ⟨p⟩ := isVertexConnected_three_cubeThreeGraph.connected (by decide) w_in w_out
    have hex_bdry : ∃ a ∈ S, ∃ b ∉ S, unitThreeCubeGraph.Adj a b := by
      have hwalk : ∀ {x y : Fin 3 → Bool}, unitThreeCubeGraph.Walk x y →
          x ∈ S → y ∉ S → ∃ a ∈ S, ∃ b ∉ S, unitThreeCubeGraph.Adj a b := fun q hx hy ↦ by
        induction q with
        | nil => exact (hy hx).elim
        | @cons r s _ hrs _ ih =>
          by_cases hs : s ∈ S
          · exact ih hs hy
          · exact ⟨r, hx, s, hs, hrs⟩
      exact hwalk p hw_in hw_out
    obtain ⟨a, haS, b, hbS, hab⟩ := hex_bdry; refine ⟨a, haS, ?_⟩
    let Ea : Finset (Fin 3 → Bool) := (unitThreeCubeGraph.neighborFinset a).erase b
    have hsub : {w : Fin 3 → Bool | w ∈ S ∧ H.Adj a w} ⊆ (Ea : Set (Fin 3 → Bool)) := by
      rintro z ⟨hzS, hz⟩
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨fun hzb ↦ hbS (hzb ▸ hzS), (mem_neighborFinset _ _ _).mpr (deleteEdges_le _ hz)⟩)
    have hcard_er : (Ea : Set (Fin 3 → Bool)).ncard = 2 := by
      rw [Set.ncard_coe_finset,
        Finset.card_erase_of_mem ((unitThreeCubeGraph.mem_neighborFinset a b).mpr hab),
        unitThreeCubeGraph.card_neighborFinset_eq_degree, degree_cubeThreeGraph_eq_three a]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq hcard_er

/-- On `Fin 4`, `completeGraph (Fin 4)` ($K_4$) has `0` acyclic connected components. -/
@[simp, grind =]
theorem acyclicComponentCount_completeGraph_fin_four :
    acyclicComponentCount (completeGraph (Fin 4)) = 0 :=
  acyclicComponentCount_eq_zero_of_two_le_minDegree (completeGraph (Fin 4)) (by decide)

/-- Tightness witness on `completeGraph (Fin 4)` ($K_4$): $K_4$ is `3`-degenerate with
`acyclicComponentCount = 0`, `6` edges, and every `2`-degenerate spanning subgraph `H ≤ K_4`
deletes at least `1` edge, attaining equality `2 * 1 + 4 = 6 + 0` in the `3`-degenerate potential
bound when a single edge is deleted. -/
theorem completeGraph_fin_four_potential_sharpness :
    (completeGraph (Fin 4)).IsDegenerate 3 ∧
    (completeGraph (Fin 4)).edgeSet.ncard = 6 ∧
    acyclicComponentCount (completeGraph (Fin 4)) = 0 ∧
    (∀ H ≤ completeGraph (Fin 4), H.IsDegenerate 2 →
      1 ≤ ((completeGraph (Fin 4)).edgeSet \ H.edgeSet).ncard) ∧
    ∃ H ≤ completeGraph (Fin 4), H.IsDegenerate 2 ∧
      2 * ((completeGraph (Fin 4)).edgeSet \ H.edgeSet).ncard + Nat.card (Fin 4) =
        (completeGraph (Fin 4)).edgeSet.ncard +
          acyclicComponentCount (completeGraph (Fin 4)) := by
  have hdeg3 : (completeGraph (Fin 4)).IsDegenerate 3 :=
    degeneracy_witness_completeGraph_fin_four.2.1
  have hedge6 : (completeGraph (Fin 4)).edgeSet.ncard = 6 := by
    rw [← (completeGraph (Fin 4)).coe_edgeFinset, Set.ncard_coe_finset]; decide
  have htau0 : acyclicComponentCount (completeGraph (Fin 4)) = 0 :=
    acyclicComponentCount_completeGraph_fin_four
  have hlower : ∀ H ≤ completeGraph (Fin 4), H.IsDegenerate 2 →
      1 ≤ ((completeGraph (Fin 4)).edgeSet \ H.edgeSet).ncard := by
    intro H hHle hH2; by_contra h0
    have hempty : (completeGraph (Fin 4)).edgeSet \ H.edgeSet = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
    have hsub : (completeGraph (Fin 4)).edgeSet ⊆ H.edgeSet := fun e he ↦ by
      by_contra hne; have hmem : e ∈ (completeGraph (Fin 4)).edgeSet \ H.edgeSet := ⟨he, hne⟩
      rw [hempty] at hmem; exact hmem
    exact degeneracy_witness_completeGraph_fin_four.2.2.1
      ((le_antisymm hHle (edgeSet_subset_edgeSet.mp hsub)) ▸ hH2)
  obtain ⟨H, hHle, hH2, hpot⟩ :=
    IsDegenerate.exists_le_isDegenerate_two_mul_sdiff_le hdeg3
  have h1 := hlower H hHle hH2
  have hcard4 : Nat.card (Fin 4) = 4 := Nat.card_fin 4
  exact ⟨hdeg3, hedge6, htau0, hlower, H, hHle, hH2, by omega⟩

end ConcreteDecompWitnesses

end PaperLib.SimpleGraph
