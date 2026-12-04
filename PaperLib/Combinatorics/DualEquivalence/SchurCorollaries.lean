/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DualEquivalence.Graph
public import PaperLib.Combinatorics.DualEquivalence.Involution

/-!
# Classification-Parameterized Schur Corollaries and Dominant/Subordinate Vertices

Develops the dominant (dominance-maximal) and subordinate (dominance-minimal) vertex theory for
signed colored graphs and abstract dual equivalences, together with generating-function and
Schur-positivity corollaries parameterized by componentwise classification into standard dual
equivalence graphs `DualEquivalence.stdDualEquivGraph`.

## Main declarations

- **Dominant and subordinate predicates**:
  `DualEquivalence.SignedColoredGraph.IsDominant`,
  `DualEquivalence.SignedColoredGraph.isDominant_iff`,
  `DualEquivalence.SignedColoredGraph.IsSubordinate`,
  `DualEquivalence.SignedColoredGraph.isSubordinate_iff`,
  `DualEquivalence.IsDualEquivalence.IsDominant`,
  `DualEquivalence.IsDualEquivalence.isDominant_iff`,
  `DualEquivalence.IsDualEquivalence.IsSubordinate`,
  `DualEquivalence.IsDualEquivalence.isSubordinate_iff`.
- **Single-component corollaries**:
  `DualEquivalence.fundamentalQSym_map_finCongr`,
  `DualEquivalence.sum_fundamentalQSym_eq_schurPoly_of_iso`,
  `DualEquivalence.existsUnique_isDominant_of_iso`,
  `DualEquivalence.existsUnique_isSubordinate_of_iso`.
- **Componentwise Schur positivity and extremal expansions**:
  `DualEquivalence.sum_fundamentalQSym_eq_sum_components_of_classified`,
  `DualEquivalence.isSchurPositive_of_classified`,
  `DualEquivalence.isSchurPositivePoly_of_classified`,
  `DualEquivalence.existsUnique_isDominant_in_component_of_classified`,
  `DualEquivalence.existsUnique_isSubordinate_in_component_of_classified`,
  `DualEquivalence.sum_fundamentalQSym_eq_sum_dominant_of_classified`,
  `DualEquivalence.sum_fundamentalQSym_eq_sum_subordinate_of_classified`.
- **Witness**: `DualEquivalence.schurCorollaries_nontrivial_witness`.
-/

public section

namespace DualEquivalence

open Finset SimpleGraph TauCeti

/-! ### Dominant and subordinate vertices -/

section DominantSubordinate

variable {n : ℕ} {V : Type*}

/-- Casting a descent set across equal lengths preserves `fundamentalQSym`. -/
theorem fundamentalQSym_map_finCongr (R : Type*) [CommSemiring R] (d : ℕ) {m n : ℕ} (h : m = n)
    (D : Finset (Fin (m - 1))) :
    fundamentalQSym R d n (D.map (finCongr (by rw [h])).toEmbedding) = fundamentalQSym R d m D := by
  subst h; congr 1; ext j; simp [finCongr]

/-- A vertex `v` in a signed colored graph `G` is **dominant** (dominance-maximal) if its descent
composition dominates the descent composition of every vertex in its connected component. -/
def SignedColoredGraph.IsDominant (G : SignedColoredGraph n V) (v : V) : Prop :=
  ∀ u : V, G.allEdges.Reachable v u →
    CompDominates (descentSetToComp n (G.sigDes v)) (descentSetToComp n (G.sigDes u))

theorem SignedColoredGraph.isDominant_iff (G : SignedColoredGraph n V) (v : V) :
    G.IsDominant v ↔ ∀ u : V, G.allEdges.Reachable v u →
      CompDominates (descentSetToComp n (G.sigDes v)) (descentSetToComp n (G.sigDes u)) :=
  (Iff.rfl)

/-- A vertex `v` in a signed colored graph `G` is **subordinate** (dominance-minimal) if its
descent composition is dominated by the descent composition of every vertex in its connected
component. -/
def SignedColoredGraph.IsSubordinate (G : SignedColoredGraph n V) (v : V) : Prop :=
  ∀ u : V, G.allEdges.Reachable v u →
    CompDominates (descentSetToComp n (G.sigDes u)) (descentSetToComp n (G.sigDes v))

theorem SignedColoredGraph.isSubordinate_iff (G : SignedColoredGraph n V) (v : V) :
    G.IsSubordinate v ↔ ∀ u : V, G.allEdges.Reachable v u →
      CompDominates (descentSetToComp n (G.sigDes u)) (descentSetToComp n (G.sigDes v)) :=
  (Iff.rfl)

/-- Dominant (dominance-maximal) element for an abstract dual equivalence `(des, φ)`. -/
def IsDualEquivalence.IsDominant {des : V → Finset (Fin (n - 1))}
    {φ : ∀ i : ℕ, 1 ≤ i → i + 1 < n → V → V} (v : V) : Prop :=
  ∀ u : V, dualEquivRel φ v u →
    CompDominates (descentSetToComp n (des v)) (descentSetToComp n (des u))

theorem IsDualEquivalence.isDominant_iff {des : V → Finset (Fin (n - 1))}
    {φ : ∀ i : ℕ, 1 ≤ i → i + 1 < n → V → V} (v : V) :
    IsDualEquivalence.IsDominant (des := des) (φ := φ) v ↔
      ∀ u : V, dualEquivRel φ v u →
        CompDominates (descentSetToComp n (des v)) (descentSetToComp n (des u)) :=
  (Iff.rfl)

/-- Subordinate (dominance-minimal) element for an abstract dual equivalence `(des, φ)`. -/
def IsDualEquivalence.IsSubordinate {des : V → Finset (Fin (n - 1))}
    {φ : ∀ i : ℕ, 1 ≤ i → i + 1 < n → V → V} (v : V) : Prop :=
  ∀ u : V, dualEquivRel φ v u →
    CompDominates (descentSetToComp n (des u)) (descentSetToComp n (des v))

theorem IsDualEquivalence.isSubordinate_iff {des : V → Finset (Fin (n - 1))}
    {φ : ∀ i : ℕ, 1 ≤ i → i + 1 < n → V → V} (v : V) :
    IsDualEquivalence.IsSubordinate (des := des) (φ := φ) v ↔
      ∀ u : V, dualEquivRel φ v u →
        CompDominates (descentSetToComp n (des u)) (descentSetToComp n (des v)) :=
  (Iff.rfl)

/-- Isomorphisms of signed colored graphs preserve and reflect dominance. -/
@[simp] theorem SignedColoredGraphIso.map_isDominant {W : Type*}
    {G : SignedColoredGraph n V} {H : SignedColoredGraph n W}
    (φ : SignedColoredGraphIso G H) (v : V) :
    H.IsDominant (φ v) ↔ G.IsDominant v := by
  let eIso : G.allEdges ≃g H.allEdges :=
    { toEquiv := φ.toEquiv, map_rel_iff' := fun {a b} ↦ φ.map_allEdges a b }
  constructor
  · intro hv u hvu
    simpa only [φ.map_sigDes] using hv (φ u) (eIso.reachable_iff.mpr hvu)
  · intro hv w hvw
    obtain ⟨u, rfl⟩ := φ.toEquiv.surjective w
    simpa only [φ.map_sigDes] using hv u (eIso.reachable_iff.mp hvw)

/-- Isomorphisms of signed colored graphs preserve and reflect subordinance. -/
@[simp] theorem SignedColoredGraphIso.map_isSubordinate {W : Type*}
    {G : SignedColoredGraph n V} {H : SignedColoredGraph n W}
    (φ : SignedColoredGraphIso G H) (v : V) :
    H.IsSubordinate (φ v) ↔ G.IsSubordinate v := by
  let eIso : G.allEdges ≃g H.allEdges :=
    { toEquiv := φ.toEquiv, map_rel_iff' := fun {a b} ↦ φ.map_allEdges a b }
  constructor
  · intro hv u hvu
    simpa only [φ.map_sigDes] using hv (φ u) (eIso.reachable_iff.mpr hvu)
  · intro hv w hvw
    obtain ⟨u, rfl⟩ := φ.toEquiv.surjective w
    simpa only [φ.map_sigDes] using hv u (eIso.reachable_iff.mp hvw)

end DominantSubordinate

/-! ### Generating functions and Schur-positivity corollaries -/

section SchurCorollaries

variable {n : ℕ} {V : Type*}

/-- **Corollary `cor:de-deg-schur`(1)**: if `G ≃ stdDualEquivGraph μ`, then the fundamental
quasisymmetric generating function of `G` equals the Schur polynomial `s_μ`. -/
theorem sum_fundamentalQSym_eq_schurPoly_of_iso (R : Type*) [CommSemiring R] (d : ℕ) [Fintype V]
    {G : SignedColoredGraph n V} {μ : Nat.Partition n}
    (φ : SignedColoredGraphIso G (stdDualEquivGraph μ)) :
    ∑ v : V, fundamentalQSym R d n (G.sigDes v) = TauCeti.schurPoly (Fin d) R μ := by
  rw [schurPoly_eq_sum_fundamentalQSym]
  refine Fintype.sum_equiv φ.toEquiv _ _ fun v ↦ ?_
  rw [← φ.map_sigDes v, stdDualEquivGraph_sigDes,
    fundamentalQSym_map_finCongr R d (YoungDiagram.card_ofPartition μ)]

private theorem descentSetToComp_stdDualEquivGraph {μ : Nat.Partition n}
    (T : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    descentSetToComp n ((stdDualEquivGraph μ).sigDes T) =
      descentSetToComp (YoungDiagram.ofPartition μ).card (sytDescentSet T) := by
  rw [stdDualEquivGraph_sigDes, descentSetToComp_map_finCongr (YoungDiagram.card_ofPartition μ)]

private theorem descentSetToComp_compl_stdDualEquivGraph {μ : Nat.Partition n}
    (T : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    descentSetToComp n (univ \ (stdDualEquivGraph μ).sigDes T) =
      descentSetToComp (YoungDiagram.ofPartition μ).card (univ \ sytDescentSet T) := by
  have heq : univ \ (stdDualEquivGraph μ).sigDes T =
      (univ \ sytDescentSet T).map
        (finCongr (by rw [YoungDiagram.card_ofPartition μ])).toEmbedding := by
    ext j; simp only [mem_sdiff, mem_univ, true_and, stdDualEquivGraph_sigDes, mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro h
      refine ⟨(finCongr (by rw [YoungDiagram.card_ofPartition μ])).symm j,
        fun hm ↦ h ⟨_, hm, Equiv.apply_symm_apply _ _⟩, Equiv.apply_symm_apply _ _⟩
    · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      exact ha (((finCongr _).injective hab) ▸ hb)
  rw [heq, descentSetToComp_map_finCongr (YoungDiagram.card_ofPartition μ)]

/-- **Dominant vertex characterization on a classified connected graph (`cor:de-deg-schur`(3))**:
if `φ : G ≃ stdDualEquivGraph μ`, then `v* = φ.symm (rowSuperstandard μ)` is the unique dominant
vertex of `G`, and its descent composition is `rowLengthsComp (YoungDiagram.ofPartition μ)`. -/
theorem existsUnique_isDominant_of_iso {G : SignedColoredGraph n V} {μ : Nat.Partition n}
    (φ : SignedColoredGraphIso G (stdDualEquivGraph μ)) :
    ∃! v : V, G.IsDominant v ∧
      descentSetToComp n (G.sigDes v) = rowLengthsComp (YoungDiagram.ofPartition μ) := by
  set T₀ := StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition μ)
  have hdomT₀ : ∀ T : StandardYoungTableau (YoungDiagram.ofPartition μ),
      CompDominates (descentSetToComp n ((stdDualEquivGraph μ).sigDes T₀))
        (descentSetToComp n ((stdDualEquivGraph μ).sigDes T)) := fun T ↦ by
    rw [descentSetToComp_stdDualEquivGraph, descentSetToComp_stdDualEquivGraph,
      descentSetToComp_rowSuperstandard]
    exact compDominates_rowSuperstandard T
  refine ⟨φ.symm T₀, ⟨fun u _ ↦ ?_, ?_⟩, fun v ⟨hv, _⟩ ↦ ?_⟩
  · rw [← φ.map_sigDes (φ.symm T₀), φ.apply_symm_apply, ← φ.map_sigDes u]
    exact hdomT₀ (φ u)
  · rw [← φ.map_sigDes (φ.symm T₀), φ.apply_symm_apply, descentSetToComp_stdDualEquivGraph,
      descentSetToComp_rowSuperstandard]
  · have hconn : G.allEdges.Reachable v (φ.symm T₀) := by
      let eIso : G.allEdges ≃g (stdDualEquivGraph μ).allEdges :=
        { toEquiv := φ.toEquiv, map_rel_iff' := fun {a b} ↦ φ.map_allEdges a b }
      exact eIso.reachable_iff.mp (stdDualEquivGraph_connected μ (φ v) (φ (φ.symm T₀)))
    have hcomp := hv (φ.symm T₀) hconn
    rw [← φ.map_sigDes v, ← φ.map_sigDes (φ.symm T₀), φ.apply_symm_apply,
      descentSetToComp_stdDualEquivGraph, descentSetToComp_stdDualEquivGraph,
      descentSetToComp_rowSuperstandard] at hcomp
    have hEq := (compDominates_rowSuperstandard_eq_iff (φ v)).mp hcomp
    exact φ.toEquiv.injective (hEq.trans (φ.apply_symm_apply T₀).symm)

/-- **Subordinate vertex characterization on a classified connected graph
(`cor:de-subordinate-schur`(1)-(2))**: if `φ : G ≃ stdDualEquivGraph μ`, then
`v_* = φ.symm (colSuperstandard μ)` is the unique subordinate vertex of `G`, and its complemented
descent composition is `rowLengthsComp (YoungDiagram.ofPartition μ).transpose`. -/
theorem existsUnique_isSubordinate_of_iso {G : SignedColoredGraph n V} {μ : Nat.Partition n}
    (φ : SignedColoredGraphIso G (stdDualEquivGraph μ)) :
    ∃! v : V, G.IsSubordinate v ∧
      descentSetToComp n (univ \ G.sigDes v) =
        rowLengthsComp (YoungDiagram.ofPartition μ).transpose := by
  set T₀ := StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition μ)
  have hsubT₀ : ∀ T : StandardYoungTableau (YoungDiagram.ofPartition μ),
      CompDominates (descentSetToComp n ((stdDualEquivGraph μ).sigDes T))
        (descentSetToComp n ((stdDualEquivGraph μ).sigDes T₀)) := fun T ↦ by
    rw [descentSetToComp_stdDualEquivGraph, descentSetToComp_stdDualEquivGraph]
    exact compDominates_colSuperstandard T
  refine ⟨φ.symm T₀, ⟨fun u _ ↦ ?_, ?_⟩, fun v ⟨hv, _⟩ ↦ ?_⟩
  · rw [← φ.map_sigDes (φ.symm T₀), φ.apply_symm_apply, ← φ.map_sigDes u]
    exact hsubT₀ (φ u)
  · rw [← φ.map_sigDes (φ.symm T₀), φ.apply_symm_apply, descentSetToComp_compl_stdDualEquivGraph,
      descentSetToComp_compl_colSuperstandard]
  · have hconn : G.allEdges.Reachable v (φ.symm T₀) := by
      let eIso : G.allEdges ≃g (stdDualEquivGraph μ).allEdges :=
        { toEquiv := φ.toEquiv, map_rel_iff' := fun {a b} ↦ φ.map_allEdges a b }
      exact eIso.reachable_iff.mp (stdDualEquivGraph_connected μ (φ v) (φ (φ.symm T₀)))
    have hcomp := hv (φ.symm T₀) hconn
    rw [← φ.map_sigDes v, ← φ.map_sigDes (φ.symm T₀), φ.apply_symm_apply,
      descentSetToComp_stdDualEquivGraph, descentSetToComp_stdDualEquivGraph] at hcomp
    have hEq := (compDominates_colSuperstandard_eq_iff (φ v)).mp hcomp
    exact φ.toEquiv.injective (hEq.trans (φ.apply_symm_apply T₀).symm)

private theorem reachable_restrictComponent_iff {G : SignedColoredGraph n V}
    (C : G.allEdges.ConnectedComponent) (u v : C.supp) :
    (G.restrictSubgraph (· ∈ C.supp)).allEdges.Reachable u v ↔ G.allEdges.Reachable u.1 v.1 := by
  have hadj : ∀ a b : C.supp,
      (G.restrictSubgraph (· ∈ C.supp)).allEdges.Adj a b ↔ G.allEdges.Adj a.1 b.1 := fun a b ↦ by
    simp only [SignedColoredGraph.allEdges_adj, SignedColoredGraph.restrictSubgraph_edge_adj]
  constructor
  · rintro ⟨w⟩; induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih => exact ((hadj a b).mp hab).reachable.trans ih
  · intro huv
    have hw : ∀ {a b : V} (p : G.allEdges.Walk a b) (ha : a ∈ C.supp),
        ∃ hb : b ∈ C.supp,
          Nonempty ((G.restrictSubgraph (· ∈ C.supp)).allEdges.Walk ⟨a, ha⟩ ⟨b, hb⟩) := by
      intro a b p; induction p with
      | nil => intro ha; exact ⟨ha, ⟨SimpleGraph.Walk.nil⟩⟩
      | @cons x y z hxy _ ih =>
        intro hx
        have hy : y ∈ C.supp := (ConnectedComponent.mem_supp_iff C y).mpr
          ((ConnectedComponent.eq.mpr hxy.reachable).symm.trans
            ((ConnectedComponent.mem_supp_iff C x).mp hx))
        obtain ⟨hz, ⟨w'⟩⟩ := ih hy
        exact ⟨hz, ⟨SimpleGraph.Walk.cons ((hadj ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy) w'⟩⟩
    obtain ⟨p⟩ := huv
    exact (hw p u.2).2

private theorem isDominant_restrictComponent_iff {G : SignedColoredGraph n V}
    (C : G.allEdges.ConnectedComponent) (v : C.supp) :
    (G.restrictSubgraph (· ∈ C.supp)).IsDominant v ↔ G.IsDominant v.1 := by
  have hsig : ∀ x : C.supp, (G.restrictSubgraph (· ∈ C.supp)).sigDes x = G.sigDes x.1 :=
    fun x ↦ by ext j; simp
  constructor
  · intro hv u hvu
    have huC : u ∈ C.supp := (ConnectedComponent.mem_supp_iff C u).mpr
      ((ConnectedComponent.eq.mpr hvu).symm.trans ((ConnectedComponent.mem_supp_iff C v.1).mp v.2))
    simpa only [hsig] using hv ⟨u, huC⟩ ((reachable_restrictComponent_iff C v ⟨u, huC⟩).mpr hvu)
  · intro hv u hvu
    simpa only [hsig] using hv u.1 ((reachable_restrictComponent_iff C v u).mp hvu)

private theorem isSubordinate_restrictComponent_iff {G : SignedColoredGraph n V}
    (C : G.allEdges.ConnectedComponent) (v : C.supp) :
    (G.restrictSubgraph (· ∈ C.supp)).IsSubordinate v ↔ G.IsSubordinate v.1 := by
  have hsig : ∀ x : C.supp, (G.restrictSubgraph (· ∈ C.supp)).sigDes x = G.sigDes x.1 :=
    fun x ↦ by ext j; simp
  constructor
  · intro hv u hvu
    have huC : u ∈ C.supp := (ConnectedComponent.mem_supp_iff C u).mpr
      ((ConnectedComponent.eq.mpr hvu).symm.trans ((ConnectedComponent.mem_supp_iff C v.1).mp v.2))
    simpa only [hsig] using hv ⟨u, huC⟩ ((reachable_restrictComponent_iff C v ⟨u, huC⟩).mpr hvu)
  · intro hv u hvu
    simpa only [hsig] using hv u.1 ((reachable_restrictComponent_iff C v u).mp hvu)

/-- **Corollary `cor:de-deg-schur`(2)**: componentwise Schur expansion for any graph whose
connected components are classified by `shape : G.allEdges.ConnectedComponent → Nat.Partition n`.
-/
theorem sum_fundamentalQSym_eq_sum_components_of_classified (R : Type*) [CommSemiring R] (d : ℕ)
    [Fintype V] {G : SignedColoredGraph n V} [Fintype G.allEdges.ConnectedComponent]
    (shape : G.allEdges.ConnectedComponent → Nat.Partition n)
    (hiso : ∀ C : G.allEdges.ConnectedComponent,
      Nonempty (SignedColoredGraphIso (G.restrictSubgraph (· ∈ C.supp))
        (stdDualEquivGraph (shape C)))) :
    ∑ v : V, fundamentalQSym R d n (G.sigDes v) =
      ∑ C : G.allEdges.ConnectedComponent, TauCeti.schurPoly (Fin d) R (shape C) := by
  classical
  let e : V ≃ Σ C : G.allEdges.ConnectedComponent, C.supp :=
    { toFun := fun v ↦ ⟨G.allEdges.connectedComponentMk v,
        ⟨v, (ConnectedComponent.mem_supp_iff _ v).mpr rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨C, ⟨v, hv⟩⟩ ↦ by
        have hC : G.allEdges.connectedComponentMk v = C :=
          (ConnectedComponent.mem_supp_iff C v).mp hv
        subst hC; rfl }
  calc
    ∑ v : V, fundamentalQSym R d n (G.sigDes v)
        = ∑ p : Σ C : G.allEdges.ConnectedComponent, C.supp,
            fundamentalQSym R d n (G.sigDes p.2.1) :=
          Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    _ = ∑ C : G.allEdges.ConnectedComponent,
          ∑ x : C.supp, fundamentalQSym R d n (G.sigDes x.1) :=
          Fintype.sum_sigma _
    _ = ∑ C : G.allEdges.ConnectedComponent, TauCeti.schurPoly (Fin d) R (shape C) := by
          refine Finset.sum_congr rfl fun C _ ↦ ?_
          obtain ⟨φ⟩ := hiso C
          have hsig : ∀ x : C.supp, (G.restrictSubgraph (· ∈ C.supp)).sigDes x = G.sigDes x.1 :=
            fun x ↦ by ext j; simp
          simpa only [hsig] using sum_fundamentalQSym_eq_schurPoly_of_iso R d φ

/-- **Schur positivity** of the fundamental quasisymmetric generating function of any
componentwise-classified signed colored graph (`cor:de-deg-schur`(2)). -/
theorem isSchurPositive_of_classified (d : ℕ) [Fintype V] {G : SignedColoredGraph n V}
    (shape : G.allEdges.ConnectedComponent → Nat.Partition n)
    (hiso : ∀ C : G.allEdges.ConnectedComponent,
      Nonempty (SignedColoredGraphIso (G.restrictSubgraph (· ∈ C.supp))
        (stdDualEquivGraph (shape C)))) :
    IsSchurPositive n d (∑ v : V, fundamentalQSym ℤ d n (G.sigDes v)) := by
  classical
  have : Finite G.allEdges.ConnectedComponent :=
    Finite.of_surjective G.allEdges.connectedComponentMk Quot.exists_rep
  let _ : Fintype G.allEdges.ConnectedComponent := Fintype.ofFinite _
  rw [isSchurPositive_iff]
  refine ⟨fun μ ↦ (Finset.univ.filter fun C : G.allEdges.ConnectedComponent ↦ shape C = μ).card, ?_⟩
  rw [sum_fundamentalQSym_eq_sum_components_of_classified ℤ d shape hiso]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := shape) (fun _ _ ↦ Finset.mem_univ _)
    (f := fun C : G.allEdges.ConnectedComponent ↦ TauCeti.schurPoly (Fin d) ℤ (shape C))
  rw [← hfib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_congr rfl (fun C hC ↦ by rw [(Finset.mem_filter.mp hC).2]),
    Finset.sum_const, natCast_zsmul]

/-- **Uniform Schur positivity** across all variable counts `d` (`cor:de-deg-schur`(2)). -/
theorem isSchurPositivePoly_of_classified [Fintype V] {G : SignedColoredGraph n V}
    (shape : G.allEdges.ConnectedComponent → Nat.Partition n)
    (hiso : ∀ C : G.allEdges.ConnectedComponent,
      Nonempty (SignedColoredGraphIso (G.restrictSubgraph (· ∈ C.supp))
        (stdDualEquivGraph (shape C)))) :
    IsSchurPositivePoly n (fun d ↦ ∑ v : V, fundamentalQSym ℤ d n (G.sigDes v)) := by
  classical
  have : Finite G.allEdges.ConnectedComponent :=
    Finite.of_surjective G.allEdges.connectedComponentMk Quot.exists_rep
  let _ : Fintype G.allEdges.ConnectedComponent := Fintype.ofFinite _
  rw [isSchurPositivePoly_iff]
  refine ⟨fun μ ↦ (Finset.univ.filter fun C : G.allEdges.ConnectedComponent ↦ shape C = μ).card,
    fun d ↦ ?_⟩
  rw [sum_fundamentalQSym_eq_sum_components_of_classified ℤ d shape hiso]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := shape) (fun _ _ ↦ Finset.mem_univ _)
    (f := fun C : G.allEdges.ConnectedComponent ↦ TauCeti.schurPoly (Fin d) ℤ (shape C))
  rw [← hfib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_congr rfl (fun C hC ↦ by rw [(Finset.mem_filter.mp hC).2]),
    Finset.sum_const, natCast_zsmul]

/-- Unique dominant vertex in each classified connected component (`cor:de-deg-schur`(3)). -/
theorem existsUnique_isDominant_in_component_of_classified {G : SignedColoredGraph n V}
    {C : G.allEdges.ConnectedComponent} {μ : Nat.Partition n}
    (φ : SignedColoredGraphIso (G.restrictSubgraph (· ∈ C.supp)) (stdDualEquivGraph μ)) :
    ∃! v : V, v ∈ C.supp ∧ G.IsDominant v ∧
      descentSetToComp n (G.sigDes v) = rowLengthsComp (YoungDiagram.ofPartition μ) := by
  obtain ⟨v₀, ⟨hv₀, hcomp₀⟩, huniq⟩ := existsUnique_isDominant_of_iso φ
  have hsig : ∀ x : C.supp, (G.restrictSubgraph (· ∈ C.supp)).sigDes x = G.sigDes x.1 :=
    fun x ↦ by ext j; simp
  refine ⟨v₀.1, ⟨v₀.2, (isDominant_restrictComponent_iff C v₀).mp hv₀, by rwa [hsig] at hcomp₀⟩,
    fun v ⟨hvC, hdom, hcomp⟩ ↦ ?_⟩
  exact congrArg Subtype.val (huniq ⟨v, hvC⟩
    ⟨(isDominant_restrictComponent_iff C ⟨v, hvC⟩).mpr hdom, by rwa [hsig]⟩)

/-- Unique subordinate vertex in each classified connected component
(`cor:de-subordinate-schur`(1)-(2)). -/
theorem existsUnique_isSubordinate_in_component_of_classified {G : SignedColoredGraph n V}
    {C : G.allEdges.ConnectedComponent} {μ : Nat.Partition n}
    (φ : SignedColoredGraphIso (G.restrictSubgraph (· ∈ C.supp)) (stdDualEquivGraph μ)) :
    ∃! v : V, v ∈ C.supp ∧ G.IsSubordinate v ∧
      descentSetToComp n (univ \ G.sigDes v) =
        rowLengthsComp (YoungDiagram.ofPartition μ).transpose := by
  obtain ⟨v₀, ⟨hv₀, hcomp₀⟩, huniq⟩ := existsUnique_isSubordinate_of_iso φ
  have hsig : ∀ x : C.supp, (G.restrictSubgraph (· ∈ C.supp)).sigDes x = G.sigDes x.1 :=
    fun x ↦ by ext j; simp
  refine ⟨v₀.1, ⟨v₀.2, (isSubordinate_restrictComponent_iff C v₀).mp hv₀, by rwa [hsig] at hcomp₀⟩,
    fun v ⟨hvC, hsub, hcomp⟩ ↦ ?_⟩
  exact congrArg Subtype.val (huniq ⟨v, hvC⟩
    ⟨(isSubordinate_restrictComponent_iff C ⟨v, hvC⟩).mpr hsub, by rwa [hsig]⟩)

private theorem youngDiagram_eq_of_rowLengthsComp_eq {μ ν : YoungDiagram}
    (h : rowLengthsComp μ = rowLengthsComp ν) : μ = ν := by
  have hrl : μ.rowLens = ν.rowLens := by
    have := congrArg (List.map PNat.val) h
    simpa only [map_val_rowLengthsComp] using this
  exact YoungDiagram.rowLen_injective (funext fun i ↦ by
    rw [← YoungDiagram.getD_rowLens, ← YoungDiagram.getD_rowLens, hrl])

/-- **Dominant-vertex Schur expansion (`cor:de-deg-schur`(3))**: the Schur multiplicity of `μ`
equals the number of dominant vertices `v` whose descent composition equals
`rowLengthsComp (YoungDiagram.ofPartition μ)`. -/
theorem sum_fundamentalQSym_eq_sum_dominant_of_classified (R : Type*) [CommSemiring R] (d : ℕ)
    [Fintype V] {G : SignedColoredGraph n V}
    [∀ μ : Nat.Partition n, DecidablePred fun v : V ↦ G.IsDominant v ∧
      descentSetToComp n (G.sigDes v) = rowLengthsComp (YoungDiagram.ofPartition μ)]
    (shape : G.allEdges.ConnectedComponent → Nat.Partition n)
    (hiso : ∀ C : G.allEdges.ConnectedComponent,
      Nonempty (SignedColoredGraphIso (G.restrictSubgraph (· ∈ C.supp))
        (stdDualEquivGraph (shape C)))) :
    ∑ v : V, fundamentalQSym R d n (G.sigDes v) =
      ∑ μ : Nat.Partition n,
        (Finset.univ.filter fun v : V ↦ G.IsDominant v ∧
          descentSetToComp n (G.sigDes v) = rowLengthsComp (YoungDiagram.ofPartition μ)).card •
          TauCeti.schurPoly (Fin d) R μ := by
  classical
  have : Finite G.allEdges.ConnectedComponent :=
    Finite.of_surjective G.allEdges.connectedComponentMk Quot.exists_rep
  let _ : Fintype G.allEdges.ConnectedComponent := Fintype.ofFinite _
  rw [sum_fundamentalQSym_eq_sum_components_of_classified R d shape hiso]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := shape) (fun _ _ ↦ Finset.mem_univ _)
    (f := fun C : G.allEdges.ConnectedComponent ↦ TauCeti.schurPoly (Fin d) R (shape C))
  rw [← hfib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_congr rfl (fun C hC ↦ by rw [(Finset.mem_filter.mp hC).2]), Finset.sum_const]
  refine congrArg (· • TauCeti.schurPoly (Fin d) R μ) ?_
  have hex : ∀ C : G.allEdges.ConnectedComponent,
      ∃! v : V, v ∈ C.supp ∧ G.IsDominant v ∧
        descentSetToComp n (G.sigDes v) = rowLengthsComp (YoungDiagram.ofPartition (shape C)) :=
    fun C ↦ let ⟨φ⟩ := hiso C; existsUnique_isDominant_in_component_of_classified φ
  refine Finset.card_bij (fun C _ ↦ Classical.choose (hex C)) ?_ ?_ ?_
  · intro C hC
    have hshape : shape C = μ := (Finset.mem_filter.mp hC).2
    have ⟨_, hdom, hcomp⟩ := (Classical.choose_spec (hex C)).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdom, hshape ▸ hcomp⟩
  · intro C₁ _ C₂ _ heq
    have h1 := ((Classical.choose_spec (hex C₁)).1).1
    have h2 := ((Classical.choose_spec (hex C₂)).1).1
    rw [heq] at h1
    exact ((ConnectedComponent.mem_supp_iff C₁ _).mp h1).symm.trans
      ((ConnectedComponent.mem_supp_iff C₂ _).mp h2)
  · intro v hv
    have ⟨hdom, hcomp⟩ := (Finset.mem_filter.mp hv).2
    set C := G.allEdges.connectedComponentMk v
    have hvC : v ∈ C.supp := (ConnectedComponent.mem_supp_iff C v).mpr rfl
    obtain ⟨φ⟩ := hiso C
    obtain ⟨v₀, ⟨hv₀C, hdom₀, hcomp₀⟩, huniq⟩ :=
      existsUnique_isDominant_in_component_of_classified φ
    have hv_eq : v = v₀ := by
      have h1 := hdom v₀ (ConnectedComponent.eq.mp
        (((ConnectedComponent.mem_supp_iff C v).mp hvC).trans
          ((ConnectedComponent.mem_supp_iff C v₀).mp hv₀C).symm))
      have h2 := hdom₀ v (ConnectedComponent.eq.mp
        (((ConnectedComponent.mem_supp_iff C v₀).mp hv₀C).trans
          ((ConnectedComponent.mem_supp_iff C v).mp hvC).symm))
      exact huniq v ⟨hvC, hdom, (h1.antisymm h2).trans hcomp₀⟩
    have hshape_eq : shape C = μ :=
      YoungDiagram.ofPartition_injective (youngDiagram_eq_of_rowLengthsComp_eq
        (by rw [← hcomp₀, ← hv_eq, hcomp]))
    refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hshape_eq⟩, ?_⟩
    exact ((Classical.choose_spec (hex C)).2 v ⟨hvC, hdom, hshape_eq.symm ▸ hcomp⟩).symm

/-- **Subordinate-vertex Schur expansion (`cor:de-subordinate-schur`(3))**: the Schur multiplicity
of `μ` equals the number of subordinate vertices `v` whose complemented descent composition equals
`rowLengthsComp (YoungDiagram.ofPartition μ).transpose`. -/
theorem sum_fundamentalQSym_eq_sum_subordinate_of_classified (R : Type*) [CommSemiring R] (d : ℕ)
    [Fintype V] {G : SignedColoredGraph n V}
    [∀ μ : Nat.Partition n, DecidablePred fun v : V ↦ G.IsSubordinate v ∧
      descentSetToComp n (univ \ G.sigDes v) =
        rowLengthsComp (YoungDiagram.ofPartition μ).transpose]
    (shape : G.allEdges.ConnectedComponent → Nat.Partition n)
    (hiso : ∀ C : G.allEdges.ConnectedComponent,
      Nonempty (SignedColoredGraphIso (G.restrictSubgraph (· ∈ C.supp))
        (stdDualEquivGraph (shape C)))) :
    ∑ v : V, fundamentalQSym R d n (G.sigDes v) =
      ∑ μ : Nat.Partition n,
        (Finset.univ.filter fun v : V ↦ G.IsSubordinate v ∧
          descentSetToComp n (univ \ G.sigDes v) =
            rowLengthsComp (YoungDiagram.ofPartition μ).transpose).card •
          TauCeti.schurPoly (Fin d) R μ := by
  classical
  have : Finite G.allEdges.ConnectedComponent :=
    Finite.of_surjective G.allEdges.connectedComponentMk Quot.exists_rep
  let _ : Fintype G.allEdges.ConnectedComponent := Fintype.ofFinite _
  rw [sum_fundamentalQSym_eq_sum_components_of_classified R d shape hiso]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := shape) (fun _ _ ↦ Finset.mem_univ _)
    (f := fun C : G.allEdges.ConnectedComponent ↦ TauCeti.schurPoly (Fin d) R (shape C))
  rw [← hfib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_congr rfl (fun C hC ↦ by rw [(Finset.mem_filter.mp hC).2]), Finset.sum_const]
  refine congrArg (· • TauCeti.schurPoly (Fin d) R μ) ?_
  have hex : ∀ C : G.allEdges.ConnectedComponent,
      ∃! v : V, v ∈ C.supp ∧ G.IsSubordinate v ∧
        descentSetToComp n (univ \ G.sigDes v) =
          rowLengthsComp (YoungDiagram.ofPartition (shape C)).transpose :=
    fun C ↦ let ⟨φ⟩ := hiso C; existsUnique_isSubordinate_in_component_of_classified φ
  refine Finset.card_bij (fun C _ ↦ Classical.choose (hex C)) ?_ ?_ ?_
  · intro C hC
    have hshape : shape C = μ := (Finset.mem_filter.mp hC).2
    have ⟨_, hsub, hcomp⟩ := (Classical.choose_spec (hex C)).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub, hshape ▸ hcomp⟩
  · intro C₁ _ C₂ _ heq
    have h1 := ((Classical.choose_spec (hex C₁)).1).1
    have h2 := ((Classical.choose_spec (hex C₂)).1).1
    rw [heq] at h1
    exact ((ConnectedComponent.mem_supp_iff C₁ _).mp h1).symm.trans
      ((ConnectedComponent.mem_supp_iff C₂ _).mp h2)
  · intro v hv
    have ⟨hsub, hcomp⟩ := (Finset.mem_filter.mp hv).2
    set C := G.allEdges.connectedComponentMk v
    have hvC : v ∈ C.supp := (ConnectedComponent.mem_supp_iff C v).mpr rfl
    obtain ⟨φ⟩ := hiso C
    obtain ⟨v₀, ⟨hv₀C, hsub₀, hcomp₀⟩, huniq⟩ :=
      existsUnique_isSubordinate_in_component_of_classified φ
    have hv_eq : v = v₀ := by
      have h1 := hsub v₀ (ConnectedComponent.eq.mp
        (((ConnectedComponent.mem_supp_iff C v).mp hvC).trans
          ((ConnectedComponent.mem_supp_iff C v₀).mp hv₀C).symm))
      have h2 := hsub₀ v (ConnectedComponent.eq.mp
        (((ConnectedComponent.mem_supp_iff C v₀).mp hv₀C).trans
          ((ConnectedComponent.mem_supp_iff C v).mp hvC).symm))
      have hdes_eq : G.sigDes v = G.sigDes v₀ :=
        (descentSetCompEquiv n).injective (Subtype.ext (by
          simpa only [descentSetCompEquiv_apply] using h2.antisymm h1))
      exact huniq v ⟨hvC, hsub, hdes_eq ▸ hcomp₀⟩
    have hshape_eq : shape C = μ := by
      have htr : (YoungDiagram.ofPartition (shape C)).transpose =
          (YoungDiagram.ofPartition μ).transpose :=
        youngDiagram_eq_of_rowLengthsComp_eq (by rw [← hcomp₀, ← hv_eq, hcomp])
      have hdiag : YoungDiagram.ofPartition (shape C) = YoungDiagram.ofPartition μ := by
        simpa only [YoungDiagram.transpose_transpose] using congrArg YoungDiagram.transpose htr
      exact YoungDiagram.ofPartition_injective hdiag
    refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hshape_eq⟩, ?_⟩
    exact ((Classical.choose_spec (hex C)).2 v ⟨hvC, hsub, hshape_eq.symm ▸ hcomp⟩).symm

end SchurCorollaries

/-! ### Non-vacuity witness -/

section Witnesses

/-- Non-vacuity witness on the nontrivial standard dual equivalence graph of shape `(2, 1)`:
its fundamental quasisymmetric generating function equals `s_{(2, 1)}`, and it has a unique
dominant and unique subordinate vertex. -/
theorem schurCorollaries_nontrivial_witness :
    let μ : Nat.Partition 3 := TauCeti.Nat.Partition.singletonSecondRow 1
    Nontrivial (StandardYoungTableau (YoungDiagram.ofPartition μ)) ∧
      (∑ T : StandardYoungTableau (YoungDiagram.ofPartition μ),
        fundamentalQSym ℤ 3 3 ((stdDualEquivGraph μ).sigDes T) =
          TauCeti.schurPoly (Fin 3) ℤ μ) ∧
      (∃! T, (stdDualEquivGraph μ).IsDominant T ∧
        descentSetToComp 3 ((stdDualEquivGraph μ).sigDes T) =
          rowLengthsComp (YoungDiagram.ofPartition μ)) ∧
      (∃! T, (stdDualEquivGraph μ).IsSubordinate T ∧
        descentSetToComp 3 (univ \ (stdDualEquivGraph μ).sigDes T) =
          rowLengthsComp (YoungDiagram.ofPartition μ).transpose) := by
  let μ : Nat.Partition 3 := TauCeti.Nat.Partition.singletonSecondRow 1
  have hnt : Nontrivial (StandardYoungTableau (YoungDiagram.ofPartition μ)) :=
    ⟨⟨StandardYoungTableau.rowSuperstandard _, StandardYoungTableau.colSuperstandard _,
      StandardYoungTableau.rowSuperstandard_ne_colSuperstandard
        (by
          rw [YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
          decide)
        (by rw [YoungDiagram.colLen_zero_ofPartition,
              TauCeti.Nat.Partition.singletonSecondRow_parts]; decide)⟩⟩
  exact ⟨hnt, sum_fundamentalQSym_eq_schurPoly_of_iso ℤ 3 (SignedColoredGraphIso.refl _),
    existsUnique_isDominant_of_iso (SignedColoredGraphIso.refl _),
    existsUnique_isSubordinate_of_iso (SignedColoredGraphIso.refl _)⟩

end Witnesses

end DualEquivalence
