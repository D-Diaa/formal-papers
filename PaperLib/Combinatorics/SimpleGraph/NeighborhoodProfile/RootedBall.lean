module

public import PaperLib.Combinatorics.SimpleGraph.NeighborhoodProfile.DisjointUnion

import Mathlib.Algebra.BigOperators.Field

/-!
# Rooted Finite Graphs, Bounded-Degree Balls, and Neighborhood Distributions

Bundled rooted finite simple graphs `PaperLib.SimpleGraph.RootedGraph`, root-preserving graph
isomorphisms `PaperLib.SimpleGraph.RootedIso`, rooted isomorphism classes
`PaperLib.SimpleGraph.RootedGraphClass`, rooted radius-`r` balls
`PaperLib.SimpleGraph.FiniteGraph.rootedBall` and their isomorphism classes
`PaperLib.SimpleGraph.FiniteGraph.rootedBallClass`, finiteness of bounded-degree `r`-ball families,
and empirical / `k`-sample radius-`r` neighborhood distributions
`PaperLib.SimpleGraph.FiniteGraph.neighborhoodDist` and
`PaperLib.SimpleGraph.FiniteGraph.sampleNeighborhoodDist`.

## Main declarations

- `PaperLib.SimpleGraph.RootedGraph`, `PaperLib.SimpleGraph.RootedIso`,
  `PaperLib.SimpleGraph.RootedGraph.IsIso`, `PaperLib.SimpleGraph.RootedGraph.isoSetoid`,
  `PaperLib.SimpleGraph.RootedGraph.exists_isIso_nontrivial`,
  `PaperLib.SimpleGraph.RootedGraph.exists_not_isIso_nontrivial`,
  `PaperLib.SimpleGraph.RootedGraphClass`.
- `PaperLib.SimpleGraph.FiniteGraph.rootedBall`,
  `PaperLib.SimpleGraph.FiniteGraph.rootedBallClass`,
  `PaperLib.SimpleGraph.FiniteGraph.rootedBallIsoOfIso`,
  `PaperLib.SimpleGraph.FiniteGraph.rootedBallIsoOfAdjClosed`,
  `PaperLib.SimpleGraph.FiniteGraph.rootedBallClass_disjUnion_inl`,
  `PaperLib.SimpleGraph.FiniteGraph.rootedBallClass_disjUnion_inr`,
  `PaperLib.SimpleGraph.FiniteGraph.rootedBallClass_sigma`,
  `PaperLib.SimpleGraph.FiniteGraph.rootedBallClass_replicate`,
  `PaperLib.SimpleGraph.FiniteGraph.exists_rootedBallClass_finsetDisjUnion_eq`,
  `PaperLib.SimpleGraph.rootedBallFamily`.
- `PaperLib.SimpleGraph.card_closedBallFinset_le_pow`,
  `PaperLib.SimpleGraph.FiniteGraph.IsBoundedDegree.card_rootedBall_le`,
  `PaperLib.SimpleGraph.finCanonToRootedGraphClass`,
  `PaperLib.SimpleGraph.finite_boundedDegree_rootedBallClass`,
  `PaperLib.SimpleGraph.finite_rootedBallFamily_of_isBoundedDegree`.
- `PaperLib.SimpleGraph.FiniteGraph.neighborhoodDist`,
  `PaperLib.SimpleGraph.FiniteGraph.card_mul_neighborhoodDist`,
  `PaperLib.SimpleGraph.FiniteGraph.sum_neighborhoodDist_mul_eq`,
  `PaperLib.SimpleGraph.FiniteGraph.sum_neighborhoodDist_eq_one`,
  `PaperLib.SimpleGraph.FiniteGraph.IsIso.neighborhoodDist_eq`,
  `PaperLib.SimpleGraph.FiniteGraph.card_add_mul_neighborhoodDist_disjUnion`,
  `PaperLib.SimpleGraph.FiniteGraph.neighborhoodDist_disjUnion`,
  `PaperLib.SimpleGraph.FiniteGraph.neighborhoodDist_replicate`.
- `PaperLib.SimpleGraph.FiniteGraph.sampleNeighborhoodDist`,
  `PaperLib.SimpleGraph.FiniteGraph.sum_sampleNeighborhoodDist_mul_eq`,
  `PaperLib.SimpleGraph.FiniteGraph.sum_sampleNeighborhoodDist_eq_one`,
  `PaperLib.SimpleGraph.FiniteGraph.sum_sampleNeighborhoodDist_eq`,
  `PaperLib.SimpleGraph.FiniteGraph.avg_sampleNeighborhoodDist_eq_neighborhoodDist`.
-/

public section

namespace PaperLib.SimpleGraph
open _root_.SimpleGraph

/-! ### Bundled Rooted Finite Graphs and Rooted Isomorphisms -/

/-- A bundled finite simple graph equipped with a distinguished root vertex. -/
structure RootedGraph where
  /-- The underlying finite simple graph. -/
  base : FiniteGraph
  /-- The distinguished root vertex. -/
  root : base.V

/-- A root-preserving graph isomorphism between two bundled rooted finite simple graphs. -/
structure RootedIso (H₁ H₂ : RootedGraph) where
  /-- The underlying graph isomorphism between the base graphs. -/
  toIso : H₁.base.graph ≃g H₂.base.graph
  /-- The isomorphism sends the root of `H₁` to the root of `H₂`. -/
  map_root' : toIso H₁.root = H₂.root

namespace RootedIso

/-- `FunLike` instance viewing a `RootedIso` as a function on vertex types. -/
instance instFunLike (H₁ H₂ : RootedGraph) :
    FunLike (RootedIso H₁ H₂) H₁.base.V H₂.base.V where
  coe e := e.toIso
  coe_injective := by
    rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ h
    have he : e₁ = e₂ := DFunLike.coe_injective h
    subst he; rfl

@[ext] theorem ext {H₁ H₂ : RootedGraph} {e₁ e₂ : RootedIso H₁ H₂} (h : ∀ x, e₁ x = e₂ x) :
    e₁ = e₂ := DFunLike.ext e₁ e₂ h

@[simp] theorem coe_toIso {H₁ H₂ : RootedGraph} (e : RootedIso H₁ H₂) (x : H₁.base.V) :
    e.toIso x = e x := rfl

@[simp, grind =] theorem map_root {H₁ H₂ : RootedGraph} (e : RootedIso H₁ H₂) :
    e H₁.root = H₂.root := e.map_root'

@[simp] theorem map_adj_iff {H₁ H₂ : RootedGraph} (e : RootedIso H₁ H₂) (x y : H₁.base.V) :
    H₂.base.graph.Adj (e x) (e y) ↔ H₁.base.graph.Adj x y := e.toIso.map_adj_iff

/-- The identity rooted isomorphism on a rooted finite graph. -/
@[expose] def refl (H : RootedGraph) : RootedIso H H where
  toIso := Iso.refl
  map_root' := rfl

@[simp, grind =] theorem refl_apply (H : RootedGraph) (x : H.base.V) : refl H x = x := rfl

/-- The inverse of a rooted graph isomorphism. -/
@[expose] def symm {H₁ H₂ : RootedGraph} (e : RootedIso H₁ H₂) : RootedIso H₂ H₁ where
  toIso := e.toIso.symm
  map_root' := e.toIso.symm_apply_eq.mpr e.map_root'.symm

@[simp, grind =] theorem symm_apply_apply {H₁ H₂ : RootedGraph} (e : RootedIso H₁ H₂)
    (x : H₁.base.V) : e.symm (e x) = x := e.toIso.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply {H₁ H₂ : RootedGraph} (e : RootedIso H₁ H₂)
    (y : H₂.base.V) : e (e.symm y) = y := e.toIso.apply_symm_apply y

@[grind =] theorem symm_map_root {H₁ H₂ : RootedGraph} (e : RootedIso H₁ H₂) :
    e.symm H₂.root = H₁.root := e.symm.map_root

@[simp] theorem symm_symm {H₁ H₂ : RootedGraph} (e : RootedIso H₁ H₂) :
    e.symm.symm = e := ext fun _ ↦ rfl

/-- Composition of rooted graph isomorphisms. -/
@[expose] def trans {H₁ H₂ H₃ : RootedGraph} (e₁ : RootedIso H₁ H₂) (e₂ : RootedIso H₂ H₃) :
    RootedIso H₁ H₃ where
  toIso := e₁.toIso.trans e₂.toIso
  map_root' := by
    change e₂.toIso (e₁.toIso H₁.root) = H₃.root
    rw [e₁.map_root', e₂.map_root']

@[simp, grind =] theorem trans_apply {H₁ H₂ H₃ : RootedGraph} (e₁ : RootedIso H₁ H₂)
    (e₂ : RootedIso H₂ H₃) (x : H₁.base.V) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp] theorem refl_trans {H₁ H₂ : RootedGraph} (e : RootedIso H₁ H₂) :
    (refl H₁).trans e = e := ext fun _ ↦ rfl

@[simp] theorem trans_refl {H₁ H₂ : RootedGraph} (e : RootedIso H₁ H₂) :
    e.trans (refl H₂) = e := ext fun _ ↦ rfl

end RootedIso

namespace RootedGraph

/-- Two bundled rooted finite graphs are isomorphic when there is a root-preserving graph
isomorphism `RootedIso H₁ H₂`. -/
@[expose] def IsIso (H₁ H₂ : RootedGraph) : Prop := Nonempty (RootedIso H₁ H₂)

theorem isIso_def (H₁ H₂ : RootedGraph) : H₁.IsIso H₂ = Nonempty (RootedIso H₁ H₂) := rfl

@[simp, grind =] theorem isIso_iff {H₁ H₂ : RootedGraph} :
    H₁.IsIso H₂ ↔ Nonempty (RootedIso H₁ H₂) := Iff.rfl

/-- Lift an explicit rooted graph isomorphism to `RootedGraph.IsIso`. -/
theorem IsIso.of_iso {H₁ H₂ : RootedGraph} (e : RootedIso H₁ H₂) : H₁.IsIso H₂ := ⟨e⟩

/-- Reflexivity of `PaperLib.SimpleGraph.RootedGraph.IsIso`. -/
@[refl] theorem IsIso.refl (H : RootedGraph) : H.IsIso H := ⟨RootedIso.refl H⟩

/-- Symmetry of `PaperLib.SimpleGraph.RootedGraph.IsIso`. -/
@[symm] theorem IsIso.symm {H₁ H₂ : RootedGraph} (h : H₁.IsIso H₂) : H₂.IsIso H₁ :=
  h.elim fun e ↦ ⟨e.symm⟩

/-- Transitivity of `PaperLib.SimpleGraph.RootedGraph.IsIso`. -/
@[trans] theorem IsIso.trans {H₁ H₂ H₃ : RootedGraph} (h₁ : H₁.IsIso H₂) (h₂ : H₂.IsIso H₃) :
    H₁.IsIso H₃ := h₁.elim fun e₁ ↦ h₂.elim fun e₂ ↦ ⟨e₁.trans e₂⟩

/-- `PaperLib.SimpleGraph.RootedGraph.IsIso` is an equivalence relation on `RootedGraph`. -/
theorem IsIso.equivalence : Equivalence IsIso :=
  ⟨IsIso.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Rooted isomorphism implies isomorphism of the underlying finite graphs. -/
theorem IsIso.base_isIso {H₁ H₂ : RootedGraph} (h : H₁.IsIso H₂) : H₁.base.IsIso H₂.base :=
  h.elim fun e ↦ FiniteGraph.IsIso.of_iso e.toIso

/-- Isomorphic rooted finite graphs have equal vertex counts. -/
theorem IsIso.card_eq {H₁ H₂ : RootedGraph} (h : H₁.IsIso H₂) : H₁.base.card = H₂.base.card :=
  h.base_isIso.card_eq

/-- Setoid of rooted finite simple graphs under root-preserving isomorphism. -/
@[expose] def isoSetoid : Setoid RootedGraph := ⟨IsIso, IsIso.equivalence⟩

theorem isoSetoid_def : isoSetoid = ⟨IsIso, IsIso.equivalence⟩ := rfl

@[simp, grind =] theorem isoSetoid_r_iff {H₁ H₂ : RootedGraph} :
    isoSetoid.r H₁ H₂ ↔ H₁.IsIso H₂ := Iff.rfl

/-- Positive `[Nontrivial]` witness on `Fin 2`: distinct rootings of `⊤ : SimpleGraph (Fin 2)` are
rooted-isomorphic. -/
theorem exists_isIso_nontrivial :
    ∃ H₁ H₂ : RootedGraph, Nontrivial H₁.base.V ∧ H₁ ≠ H₂ ∧ H₁.IsIso H₂ := by
  let G : FiniteGraph := ⟨Fin 2, (⊤ : SimpleGraph (Fin 2))⟩
  let H₁ : RootedGraph := ⟨G, (0 : Fin 2)⟩
  let H₂ : RootedGraph := ⟨G, (1 : Fin 2)⟩
  refine ⟨H₁, H₂, inferInstance, ?_, ⟨?_⟩⟩
  · intro heq
    have hroot : HEq H₁.root H₂.root := by rw [heq]
    exact zero_ne_one (eq_of_heq hroot)
  · exact
      { toIso :=
          { toEquiv := Equiv.swap (0 : Fin 2) 1
            map_rel_iff' := by
              intro a b
              change (⊤ : SimpleGraph (Fin 2)).Adj (Equiv.swap 0 1 a) (Equiv.swap 0 1 b) ↔
                (⊤ : SimpleGraph (Fin 2)).Adj a b
              simp }
        map_root' := by change Equiv.swap (0 : Fin 2) 1 0 = 1; simp }

/-- Negative `[Nontrivial]` witness on `Fin 2`: the rooted edgeless and complete graphs on `Fin 2`
are not rooted-isomorphic. -/
theorem exists_not_isIso_nontrivial :
    ∃ H₁ H₂ : RootedGraph, Nontrivial H₁.base.V ∧ Nontrivial H₂.base.V ∧ ¬ H₁.IsIso H₂ := by
  let H₁ : RootedGraph := ⟨⟨Fin 2, (⊥ : SimpleGraph (Fin 2))⟩, (0 : Fin 2)⟩
  let H₂ : RootedGraph := ⟨⟨Fin 2, (⊤ : SimpleGraph (Fin 2))⟩, (0 : Fin 2)⟩
  refine ⟨H₁, H₂, inferInstance, inferInstance, ?_⟩
  rintro ⟨e⟩
  have hadj : H₂.base.graph.Adj (0 : Fin 2) 1 := by simp [H₂]
  have hbot : H₁.base.graph.Adj (e.symm 0) (e.symm 1) := by
    rw [← e.map_adj_iff, e.apply_symm_apply, e.apply_symm_apply]
    exact hadj
  simp [H₁] at hbot

end RootedGraph

/-- Isomorphism classes of rooted finite simple graphs. -/
@[expose] def RootedGraphClass : Type 1 := Quotient RootedGraph.isoSetoid

namespace RootedGraphClass

/-- Quotient map sending a rooted finite graph to its rooted isomorphism class. -/
@[expose] def mk (H : RootedGraph) : RootedGraphClass := Quotient.mk RootedGraph.isoSetoid H

theorem mk_def (H : RootedGraph) : mk H = Quotient.mk RootedGraph.isoSetoid H := rfl

theorem mk_eq_iff {H₁ H₂ : RootedGraph} : mk H₁ = mk H₂ ↔ H₁.IsIso H₂ :=
  Quotient.eq (r := RootedGraph.isoSetoid)

/-- Induction principle for `PaperLib.SimpleGraph.RootedGraphClass`. -/
theorem ind {p : RootedGraphClass → Prop} (h : ∀ H : RootedGraph, p (mk H))
    (q : RootedGraphClass) : p q := Quotient.ind h q

/-- Lift a rooted-isomorphism-invariant function from `RootedGraph` to `RootedGraphClass`. -/
@[expose] def lift {α : Sort*} (f : RootedGraph → α)
    (hf : ∀ H₁ H₂, H₁.IsIso H₂ → f H₁ = f H₂) :
    RootedGraphClass → α := Quotient.lift f hf

@[simp, grind =] theorem lift_mk {α : Sort*} (f : RootedGraph → α)
    (hf : ∀ H₁ H₂, H₁.IsIso H₂ → f H₁ = f H₂) (H : RootedGraph) :
    lift f hf (mk H) = f H := rfl

/-- Every rooted isomorphism class has a representative `RootedGraph`. -/
theorem exists_rep (q : RootedGraphClass) : ∃ H : RootedGraph, mk H = q := Quotient.exists_rep q

end RootedGraphClass

/-! ### Rooted Radius-`r` Balls and Isomorphism Classes -/

namespace FiniteGraph

/-- The rooted closed `r`-ball around `x : G.V` in `G : FiniteGraph`, equipped with the induced
simple graph on `G.graph.closedBallFinset x r` and root `x`. -/
@[expose, reducible] noncomputable def rootedBall (G : FiniteGraph) (r : ℕ) (x : G.V) :
    RootedGraph where
  base :=
    { V := (G.graph.closedBallFinset x r : Set G.V)
      graph := G.graph.induce (G.graph.closedBallFinset x r : Set G.V) }
  root := ⟨x, G.graph.self_mem_closedBallFinset x r⟩

theorem rootedBall_def (G : FiniteGraph) (r : ℕ) (x : G.V) :
    G.rootedBall r x =
      ⟨⟨(G.graph.closedBallFinset x r : Set G.V),
        G.graph.induce (G.graph.closedBallFinset x r : Set G.V)⟩,
        ⟨x, G.graph.self_mem_closedBallFinset x r⟩⟩ := rfl

@[simp↓] theorem rootedBall_root (G : FiniteGraph) (r : ℕ) (x : G.V) :
    ((G.rootedBall r x).root : G.V) = x := rfl

@[simp↓, grind =] theorem rootedBall_adj (G : FiniteGraph) (r : ℕ) (x : G.V)
    (u v : (G.rootedBall r x).base.V) :
    (G.rootedBall r x).base.graph.Adj u v ↔ G.graph.Adj u.1 v.1 := Iff.rfl

theorem rootedBall_card_eq (G : FiniteGraph) (r : ℕ) (x : G.V) :
    (G.rootedBall r x).base.card = (G.graph.closedBallFinset x r).card := by
  rw [FiniteGraph.card_def]
  exact Fintype.card_coe (G.graph.closedBallFinset x r)

/-- The rooted isomorphism class of the closed `r`-ball around `x : G.V` in `G : FiniteGraph`. -/
@[expose] noncomputable def rootedBallClass (G : FiniteGraph) (r : ℕ) (x : G.V) :
    RootedGraphClass :=
  RootedGraphClass.mk (G.rootedBall r x)

theorem rootedBallClass_def (G : FiniteGraph) (r : ℕ) (x : G.V) :
    G.rootedBallClass r x = RootedGraphClass.mk (G.rootedBall r x) := rfl

theorem rootedBallClass_eq_iff {G₁ G₂ : FiniteGraph} {r₁ r₂ : ℕ} {x₁ : G₁.V} {x₂ : G₂.V} :
    G₁.rootedBallClass r₁ x₁ = G₂.rootedBallClass r₂ x₂ ↔
      (G₁.rootedBall r₁ x₁).IsIso (G₂.rootedBall r₂ x₂) := RootedGraphClass.mk_eq_iff

/-- A graph isomorphism `e : G₁.graph ≃g G₂.graph` induces a rooted isomorphism between the
closed `r`-balls around `x` and `e x`. -/
@[expose] noncomputable def rootedBallIsoOfIso {G₁ G₂ : FiniteGraph} (e : G₁.graph ≃g G₂.graph)
    (r : ℕ) (x : G₁.V) : RootedIso (G₁.rootedBall r x) (G₂.rootedBall r (e x)) where
  toIso :=
    { toFun := fun v ↦ ⟨e v.1, e.mem_closedBallFinset_iff.mpr v.2⟩
      invFun := fun w ↦ ⟨e.symm w.1, e.mem_closedBallFinset_iff.mp (by simp)⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
      map_rel_iff' := by intro _ _; exact e.map_adj_iff }
  map_root' := rfl

@[simp↓, grind =] theorem rootedBallIsoOfIso_apply {G₁ G₂ : FiniteGraph} (e : G₁.graph ≃g G₂.graph)
    (r : ℕ) (x : G₁.V) (v : (G₁.rootedBall r x).base.V) :
    ((rootedBallIsoOfIso e r x v) : G₂.V) = e v.1 := rfl

@[simp↓, grind =] theorem rootedBallIsoOfIso_symm_apply {G₁ G₂ : FiniteGraph}
    (e : G₁.graph ≃g G₂.graph) (r : ℕ) (x : G₁.V) (w : (G₂.rootedBall r (e x)).base.V) :
    (((rootedBallIsoOfIso e r x).symm w) : G₁.V) = e.symm w.1 := rfl

/-- Graph isomorphisms preserve rooted `r`-ball isomorphism classes. -/
theorem rootedBallClass_eq_of_iso {G₁ G₂ : FiniteGraph} (e : G₁.graph ≃g G₂.graph)
    (r : ℕ) (x : G₁.V) : G₁.rootedBallClass r x = G₂.rootedBallClass r (e x) :=
  rootedBallClass_eq_iff.mpr (RootedGraph.IsIso.of_iso (rootedBallIsoOfIso e r x))

/-- An adjacency-closed graph embedding `f : G₁.graph ↪g G₂.graph` induces a rooted isomorphism
between the closed `r`-balls around `x` and `f x`. -/
@[expose] noncomputable def rootedBallIsoOfAdjClosed {G₁ G₂ : FiniteGraph}
    (f : G₁.graph ↪g G₂.graph)
    (hclosed : ∀ u v, G₂.graph.Adj (f u) v → ∃ w, f w = v) (r : ℕ) (x : G₁.V) :
    RootedIso (G₁.rootedBall r x) (G₂.rootedBall r (f x)) where
  toIso := Embedding.closedBallIsoOfAdjClosed f hclosed x r
  map_root' := Embedding.closedBallIsoOfAdjClosed_center f hclosed x r

@[simp↓, grind =] theorem rootedBallIsoOfAdjClosed_apply {G₁ G₂ : FiniteGraph}
    (f : G₁.graph ↪g G₂.graph) (hclosed : ∀ u v, G₂.graph.Adj (f u) v → ∃ w, f w = v)
    (r : ℕ) (x : G₁.V) (v : (G₁.rootedBall r x).base.V) :
    ((rootedBallIsoOfAdjClosed f hclosed r x v) : G₂.V) = f v.1 := rfl

/-- Adjacency-closed graph embeddings preserve rooted `r`-ball isomorphism classes. -/
theorem rootedBallClass_eq_of_adj_closed {G₁ G₂ : FiniteGraph} (f : G₁.graph ↪g G₂.graph)
    (hclosed : ∀ u v, G₂.graph.Adj (f u) v → ∃ w, f w = v) (r : ℕ) (x : G₁.V) :
    G₁.rootedBallClass r x = G₂.rootedBallClass r (f x) :=
  rootedBallClass_eq_iff.mpr (RootedGraph.IsIso.of_iso (rootedBallIsoOfAdjClosed f hclosed r x))

/-- Left inclusion into a binary disjoint union preserves rooted `r`-ball classes. -/
@[simp, grind =] theorem rootedBallClass_disjUnion_inl (G₁ G₂ : FiniteGraph) (r : ℕ) (x : G₁.V) :
    (G₁.disjUnion G₂).rootedBallClass r (.inl x) = G₁.rootedBallClass r x := by
  rw [← disjUnionInlEmb_apply G₁ G₂ x]
  exact (rootedBallClass_eq_of_adj_closed (disjUnionInlEmb G₁ G₂)
    (disjUnionInlEmb_adj_closed G₁ G₂) r x).symm

/-- Right inclusion into a binary disjoint union preserves rooted `r`-ball classes. -/
@[simp, grind =] theorem rootedBallClass_disjUnion_inr (G₁ G₂ : FiniteGraph) (r : ℕ) (x : G₂.V) :
    (G₁.disjUnion G₂).rootedBallClass r (.inr x) = G₂.rootedBallClass r x := by
  rw [← disjUnionInrEmb_apply G₁ G₂ x]
  exact (rootedBallClass_eq_of_adj_closed (disjUnionInrEmb G₁ G₂)
    (disjUnionInrEmb_adj_closed G₁ G₂) r x).symm

/-- Component inclusion into a finite sigma disjoint union preserves rooted `r`-ball classes. -/
@[simp, grind =] theorem rootedBallClass_sigma {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : ι → FiniteGraph) (r : ℕ) (i : ι) (x : (G i).V) :
    (FiniteGraph.sigma G).rootedBallClass r ⟨i, x⟩ = (G i).rootedBallClass r x := by
  rw [← sigmaEmb_apply G i x]
  exact (rootedBallClass_eq_of_adj_closed (sigmaEmb G i) (sigmaEmb_adj_closed G i) r x).symm

/-- Copy inclusion into a replication preserves rooted `r`-ball classes. -/
@[simp, grind =] theorem rootedBallClass_replicate (k : ℕ) (G : FiniteGraph) (r : ℕ)
    (i : Fin k) (x : G.V) :
    (replicate k G).rootedBallClass r (i, x) = G.rootedBallClass r x := by
  rw [← replicateEmb_apply k G i x]
  exact (rootedBallClass_eq_of_adj_closed (replicateEmb k G i)
    (replicateEmb_adj_closed k G i) r x).symm

private lemma exists_rootedBallClass_of_eq_sigma {α : Type*} (S : Finset α)
    (G : α → FiniteGraph) (r : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → α) (hf : ∀ i, f i ∈ S) {H : FiniteGraph}
    (hH : H = FiniteGraph.sigma (fun i ↦ G (f i))) (v : H.V) :
    ∃ a ∈ S, ∃ x : (G a).V, H.rootedBallClass r v = (G a).rootedBallClass r x := by
  subst hH; rcases v with ⟨i, x⟩
  exact ⟨f i, hf i, x, rootedBallClass_sigma (fun j ↦ G (f j)) r i x⟩

/-- Every vertex of a `Finset`-indexed disjoint union has the same rooted `r`-ball class as some
vertex in one of the summands. -/
theorem exists_rootedBallClass_finsetDisjUnion_eq {α : Type*} (S : Finset α)
    (G : α → FiniteGraph) (r : ℕ) (v : (finsetDisjUnion S G).V) :
    ∃ a ∈ S, ∃ x : (G a).V,
      (finsetDisjUnion S G).rootedBallClass r v = (G a).rootedBallClass r x :=
  exists_rootedBallClass_of_eq_sigma S G r (fun i : Fin S.card ↦ (S.equivFin.symm i).1)
    (fun i ↦ (S.equivFin.symm i).2) (finsetDisjUnion_def S G) v

private lemma exists_rootedBallClass_eq_of_eq {G₁ G₂ : FiniteGraph} (h : G₁ = G₂) (r : ℕ)
    (x : G₁.V) : ∃ y : G₂.V, G₂.rootedBallClass r y = G₁.rootedBallClass r x := by
  subst h; exact ⟨x, rfl⟩

private lemma exists_vertex_sigma_of_eq {α : Type*} (G : α → FiniteGraph) (r : ℕ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → α) {H : FiniteGraph}
    (hH : H = FiniteGraph.sigma (fun i ↦ G (f i))) {a : α} (i : ι) (hi : f i = a)
    (x : (G a).V) : ∃ v : H.V, H.rootedBallClass r v = (G a).rootedBallClass r x := by
  subst hH
  obtain ⟨y, hy⟩ := exists_rootedBallClass_eq_of_eq (congrArg G hi.symm) r x
  exact ⟨⟨i, y⟩, (rootedBallClass_sigma (fun j ↦ G (f j)) r i y).trans hy⟩

/-- Every rooted `r`-ball class of a summand `G a` (`a ∈ S`) occurs as the rooted `r`-ball class of
some vertex in `finsetDisjUnion S G`. -/
theorem exists_vertex_finsetDisjUnion_rootedBallClass_eq {α : Type*} {S : Finset α}
    (G : α → FiniteGraph) (r : ℕ) {a : α} (ha : a ∈ S) (x : (G a).V) :
    ∃ v : (finsetDisjUnion S G).V,
      (finsetDisjUnion S G).rootedBallClass r v = (G a).rootedBallClass r x :=
  exists_vertex_sigma_of_eq G r (fun i : Fin S.card ↦ (S.equivFin.symm i).1)
    (finsetDisjUnion_def S G) (S.equivFin ⟨a, ha⟩)
    (congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨a, ha⟩)) x

end FiniteGraph

/-- The set of rooted radius-`r` ball isomorphism classes occurring in a family `ℱ` of finite
graphs. -/
@[expose] def rootedBallFamily (ℱ : Set FiniteGraph) (r : ℕ) : Set RootedGraphClass :=
  {H | ∃ G ∈ ℱ, ∃ x : G.V, G.rootedBallClass r x = H}

theorem rootedBallFamily_def (ℱ : Set FiniteGraph) (r : ℕ) :
    rootedBallFamily ℱ r = {H | ∃ G ∈ ℱ, ∃ x : G.V, G.rootedBallClass r x = H} := rfl

@[grind =] theorem mem_rootedBallFamily_iff {ℱ : Set FiniteGraph} {r : ℕ}
    {H : RootedGraphClass} :
    H ∈ rootedBallFamily ℱ r ↔ ∃ G ∈ ℱ, ∃ x : G.V, G.rootedBallClass r x = H := Iff.rfl

/-- `PaperLib.SimpleGraph.rootedBallFamily` is monotone in the graph family. -/
theorem rootedBallFamily_mono {ℱ₁ ℱ₂ : Set FiniteGraph} (h : ℱ₁ ⊆ ℱ₂) (r : ℕ) :
    rootedBallFamily ℱ₁ r ⊆ rootedBallFamily ℱ₂ r := fun _ ⟨G, hG, x, hx⟩ ↦ ⟨G, h hG, x, hx⟩

/-! ### Finiteness of Bounded-Degree Rooted `r`-Ball Classes -/

/-- In a finite simple graph whose vertices all have degree at most `D`, every closed `r`-ball
contains at most `(D + 1) ^ r` vertices. -/
theorem card_closedBallFinset_le_pow {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v : V, G.degree v ≤ D)
    (x : V) (r : ℕ) : (G.closedBallFinset x r).card ≤ (D + 1) ^ r := by
  classical
  induction r with
  | zero => simp
  | succ r ih =>
    have hsub : G.closedBallFinset x (r + 1) ⊆
        (G.closedBallFinset x r).biUnion fun y ↦ insert y (G.neighborFinset y) := by
      intro z hz
      rw [mem_closedBallFinset] at hz
      have hne : G.edist x z ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top (r + 1)) hz
      obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
      have hlen : p.length ≤ r + 1 := Nat.cast_le.mp (hp.trans_le hz)
      cases hrev : p.reverse with
      | nil =>
        refine Finset.mem_biUnion.mpr ⟨x, G.self_mem_closedBallFinset x r, by simp⟩
      | @cons _ y _ hadj q =>
        have hqlen : q.length ≤ r := by
          have hl : p.reverse.length = p.length := Walk.length_reverse p
          rw [hrev, Walk.length_cons] at hl; omega
        have hy : y ∈ G.closedBallFinset x r := by
          rw [mem_closedBallFinset, edist_comm]
          exact q.edist_le.trans (Nat.cast_le.mpr hqlen)
        exact Finset.mem_biUnion.mpr
          ⟨y, hy, Finset.mem_insert_of_mem ((mem_neighborFinset G y _).mpr hadj.symm)⟩
    calc
      (G.closedBallFinset x (r + 1)).card
        ≤ ((G.closedBallFinset x r).biUnion fun y ↦ insert y (G.neighborFinset y)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ y ∈ G.closedBallFinset x r, (insert y (G.neighborFinset y)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ G.closedBallFinset x r, (D + 1) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          calc
            (insert y (G.neighborFinset y)).card
              ≤ (G.neighborFinset y).card + 1 := Finset.card_insert_le _ _
            _ = G.degree y + 1 := by rw [card_neighborFinset_eq_degree]
            _ ≤ D + 1 := Nat.add_le_add_right (hD y) 1
      _ = (G.closedBallFinset x r).card * (D + 1) := by simp
      _ ≤ (D + 1) ^ r * (D + 1) := Nat.mul_le_mul_right (D + 1) ih
      _ = (D + 1) ^ (r + 1) := by rw [pow_succ]

/-- Every closed `r`-ball of a `D`-bounded-degree `FiniteGraph` has at most `(D + 1) ^ r`
vertices. -/
theorem FiniteGraph.IsBoundedDegree.card_rootedBall_le {D : ℕ} {G : FiniteGraph}
    (hG : G.IsBoundedDegree D) (r : ℕ) (x : G.V) :
    (G.rootedBall r x).base.card ≤ (D + 1) ^ r := by
  rw [FiniteGraph.rootedBall_card_eq]
  exact card_closedBallFinset_le_pow G.graph hG.degree_le x r

/-- Canonical map sending a simple graph on `Fin n` with distinguished root `v : Fin n` to its
rooted isomorphism class in `RootedGraphClass`. -/
@[expose] noncomputable def finCanonToRootedGraphClass (n : ℕ) (H : SimpleGraph (Fin n))
    (v : Fin n) : RootedGraphClass := by
  classical exact RootedGraphClass.mk ⟨⟨Fin n, H⟩, v⟩

theorem finCanonToRootedGraphClass_def (n : ℕ) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (v : Fin n) :
    finCanonToRootedGraphClass n H v = RootedGraphClass.mk ⟨FiniteGraph.ofSimpleGraph H, v⟩ := by
  classical
  dsimp [finCanonToRootedGraphClass]
  rw [RootedGraphClass.mk_eq_iff, RootedGraph.isIso_iff]
  exact ⟨{ toIso := Iso.refl, map_root' := rfl }⟩

private lemma exists_finCanonToRootedGraphClass_eq (H : RootedGraph) :
    ∃ (G : SimpleGraph (Fin H.base.card)) (v : Fin H.base.card),
      finCanonToRootedGraphClass H.base.card G v = RootedGraphClass.mk H := by
  classical
  let e : H.base.V ≃ Fin H.base.card :=
    (Fintype.equivFin H.base.V).trans (Equiv.cast (by rw [FiniteGraph.card_def]))
  let G : SimpleGraph (Fin H.base.card) := H.base.graph.comap e.symm
  refine ⟨G, e H.root, ?_⟩
  rw [finCanonToRootedGraphClass_def, RootedGraphClass.mk_eq_iff, RootedGraph.isIso_iff]
  refine ⟨RootedIso.symm
    { toIso :=
        { toEquiv := e
          map_rel_iff' := by
            intro a b
            change H.base.graph.Adj (e.symm (e a)) (e.symm (e b)) ↔ H.base.graph.Adj a b
            rw [e.symm_apply_apply, e.symm_apply_apply] }
      map_root' := rfl }⟩

/-- The set of rooted isomorphism classes of bounded vertex count `≤ N` is finite. -/
theorem finite_rootedGraphClass_of_card_le (N : ℕ) :
    {q : RootedGraphClass |
      ∃ H : RootedGraph, H.base.card ≤ N ∧ RootedGraphClass.mk H = q}.Finite := by
  let f : (Σ n : Fin (N + 1), SimpleGraph (Fin n.1) × Fin n.1) → RootedGraphClass :=
    fun p ↦ finCanonToRootedGraphClass p.1.1 p.2.1 p.2.2
  refine (Set.finite_range f).subset ?_
  rintro q ⟨H, hcard, rfl⟩
  obtain ⟨G, v, hGv⟩ := exists_finCanonToRootedGraphClass_eq H
  exact ⟨⟨⟨H.base.card, Nat.lt_succ_of_le hcard⟩, G, v⟩, hGv⟩

/-- For any degree bound `D` and radius `r`, there are only finitely many rooted isomorphism classes
of closed `r`-balls in `D`-bounded-degree finite graphs. -/
theorem finite_boundedDegree_rootedBallClass (D r : ℕ) :
    {H : RootedGraphClass |
      ∃ G : FiniteGraph, G.IsBoundedDegree D ∧ ∃ x : G.V, G.rootedBallClass r x = H}.Finite := by
  refine (finite_rootedGraphClass_of_card_le ((D + 1) ^ r)).subset ?_
  rintro q ⟨G, hG, x, rfl⟩
  exact ⟨G.rootedBall r x, hG.card_rootedBall_le r x, rfl⟩

/-- Any family of `D`-bounded-degree finite graphs generates only finitely many rooted `r`-ball
isomorphism classes. -/
theorem finite_rootedBallFamily_of_isBoundedDegree {D : ℕ} {ℱ : Set FiniteGraph}
    (hℱ : ∀ G ∈ ℱ, G.IsBoundedDegree D) (r : ℕ) : (rootedBallFamily ℱ r).Finite :=
  (finite_boundedDegree_rootedBallClass D r).subset fun _ ⟨G, hG, x, hx⟩ ↦
    ⟨G, hℱ G hG, x, hx⟩

/-! ### Empirical `r`-Neighborhood Distribution and `k`-Sample Statistics -/

namespace FiniteGraph

/-- The empirical radius-`r` neighborhood distribution `s_r(G)` evaluated at `H : RootedGraphClass`:
the fraction of vertices of `G` whose rooted closed `r`-ball lies in `H`. Equals `0` if `G.V` is
empty. -/
@[expose] noncomputable def neighborhoodDist (G : FiniteGraph) (r : ℕ)
    (H : RootedGraphClass) : ℝ := by
  classical
  exact ((Finset.univ.filter fun x : G.V ↦ G.rootedBallClass r x = H).card : ℝ) / (G.card : ℝ)

theorem neighborhoodDist_def (G : FiniteGraph) (r : ℕ) (H : RootedGraphClass)
    [DecidablePred fun x : G.V ↦ G.rootedBallClass r x = H] :
    G.neighborhoodDist r H =
      ((Finset.univ.filter fun x : G.V ↦ G.rootedBallClass r x = H).card : ℝ) / (G.card : ℝ) := by
  dsimp [neighborhoodDist]; congr 3; ext x; simp

/-- Multiplying `G.neighborhoodDist r H` by `G.card` unconditionally recovers the exact count of
vertices whose rooted `r`-ball class equals `H` (including when `G.card = 0`). -/
theorem card_mul_neighborhoodDist (G : FiniteGraph) (r : ℕ) (H : RootedGraphClass)
    [DecidablePred fun x : G.V ↦ G.rootedBallClass r x = H] :
    (G.card : ℝ) * G.neighborhoodDist r H =
      ((Finset.univ.filter fun x : G.V ↦ G.rootedBallClass r x = H).card : ℝ) := by
  rw [neighborhoodDist_def]
  rcases Nat.eq_zero_or_pos G.card with h0 | hpos
  · have hemp : IsEmpty G.V := Fintype.card_eq_zero_iff.mp (by rwa [← FiniteGraph.card_def])
    simp [h0]
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hpos.ne')

/-- The empirical `r`-neighborhood distribution is everywhere nonnegative. -/
theorem neighborhoodDist_nonneg (G : FiniteGraph) (r : ℕ) (H : RootedGraphClass) :
    0 ≤ G.neighborhoodDist r H := by
  classical rw [neighborhoodDist_def]; positivity

/-- The empirical `r`-neighborhood distribution is everywhere at most `1`. -/
theorem neighborhoodDist_le_one (G : FiniteGraph) (r : ℕ) (H : RootedGraphClass) :
    G.neighborhoodDist r H ≤ 1 := by
  classical
  rw [neighborhoodDist_def]
  rcases Nat.eq_zero_or_pos G.card with h0 | hpos
  · simp [h0]
  · refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, card_def])

/-- Every vertex `x : G.V` contributes at least `1 / G.card` mass to its own rooted `r`-ball
class. -/
theorem one_div_card_le_neighborhoodDist_self (G : FiniteGraph) (r : ℕ) (x : G.V) :
    1 / (G.card : ℝ) ≤ G.neighborhoodDist r (G.rootedBallClass r x) := by
  classical
  rw [neighborhoodDist_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hmem : x ∈ Finset.univ.filter fun y : G.V ↦
      G.rootedBallClass r y = G.rootedBallClass r x := by simp
  exact_mod_cast Finset.one_le_card.mpr ⟨x, hmem⟩

/-- Every rooted `r`-ball class occurring at a vertex `x : G.V` has strictly positive empirical
probability in `G`. -/
theorem neighborhoodDist_self_pos (G : FiniteGraph) (r : ℕ) (x : G.V) :
    0 < G.neighborhoodDist r (G.rootedBallClass r x) := by
  have hpos : (0 : ℝ) < (G.card : ℝ) := by
    rw [card_def]; exact_mod_cast Fintype.card_pos_iff.mpr ⟨x⟩
  exact lt_of_lt_of_le (one_div_pos.mpr hpos) (G.one_div_card_le_neighborhoodDist_self r x)

/-- If no vertex of `G` has rooted `r`-ball class `H`, then `G.neighborhoodDist r H = 0`. -/
theorem neighborhoodDist_eq_zero_of_forall_ne (G : FiniteGraph) (r : ℕ) {H : RootedGraphClass}
    (hH : ∀ x : G.V, G.rootedBallClass r x ≠ H) : G.neighborhoodDist r H = 0 := by
  classical
  rw [neighborhoodDist_def]
  have hempty : (Finset.univ.filter fun x : G.V ↦ G.rootedBallClass r x = H) = ∅ := by
    ext x; simp [hH x]
  simp [hempty]

/-- `G.neighborhoodDist r H` is strictly positive if and only if `H` occurs as the rooted `r`-ball
class of some vertex of `G`. -/
theorem neighborhoodDist_pos_iff (G : FiniteGraph) (r : ℕ) (H : RootedGraphClass) :
    0 < G.neighborhoodDist r H ↔ ∃ x : G.V, G.rootedBallClass r x = H := by
  refine ⟨fun hpos ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ G.neighborhoodDist_self_pos r x⟩
  by_contra hne; push Not at hne
  exact hpos.ne' (G.neighborhoodDist_eq_zero_of_forall_ne r hne)

/-- Integration against `G.neighborhoodDist r` over any finite support `S` covering all rooted
`r`-ball classes of `G` equals the vertex average of `p (G.rootedBallClass r x)`. -/
theorem sum_neighborhoodDist_mul_eq (G : FiniteGraph) (r : ℕ) (S : Finset RootedGraphClass)
    (hS : ∀ x : G.V, G.rootedBallClass r x ∈ S) (p : RootedGraphClass → ℝ) :
    ∑ H ∈ S, G.neighborhoodDist r H * p H =
      (∑ x : G.V, p (G.rootedBallClass r x)) / (G.card : ℝ) := by
  classical
  simp_rw [neighborhoodDist_def, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S)
    (g := G.rootedBallClass r) (fun x _ ↦ hS x) (fun x ↦ p (G.rootedBallClass r x))
  rw [← hfib]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  calc
    ((Finset.univ.filter fun x : G.V ↦ G.rootedBallClass r x = H).card : ℝ) * p H
      = ∑ _x ∈ Finset.univ.filter fun x : G.V ↦ G.rootedBallClass r x = H, p H := by simp
    _ = ∑ x ∈ Finset.univ.filter fun x : G.V ↦ G.rootedBallClass r x = H,
          p (G.rootedBallClass r x) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]

/-- On a nonempty finite graph `G`, `G.neighborhoodDist r` sums to `1` over any finite set `S`
containing all rooted `r`-ball classes of `G`. -/
theorem sum_neighborhoodDist_eq_one (G : FiniteGraph) [Nonempty G.V] (r : ℕ)
    (S : Finset RootedGraphClass) (hS : ∀ x : G.V, G.rootedBallClass r x ∈ S) :
    ∑ H ∈ S, G.neighborhoodDist r H = 1 := by
  have h := G.sum_neighborhoodDist_mul_eq r S hS (fun _ ↦ 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [← card_def] at h
  have hne : (G.card : ℝ) ≠ 0 := by rw [card_def]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa [div_self hne] using h

/-- Isomorphic finite graphs have identical empirical `r`-neighborhood distributions. -/
theorem IsIso.neighborhoodDist_eq {G₁ G₂ : FiniteGraph} (h : G₁.IsIso G₂) (r : ℕ) :
    G₁.neighborhoodDist r = G₂.neighborhoodDist r := by
  funext H
  have hcard : G₁.card = G₂.card := h.card_eq
  obtain ⟨e⟩ := h
  classical
  rw [neighborhoodDist_def, neighborhoodDist_def, hcard]
  congr 2
  refine Finset.card_nbij' (fun x ↦ e x) (fun y ↦ e.symm y) ?_ ?_
    (fun x _ ↦ e.symm_apply_apply x) (fun y _ ↦ e.apply_symm_apply y)
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rwa [← rootedBallClass_eq_of_iso e r x]
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rwa [rootedBallClass_eq_of_iso e r (e.symm y), e.apply_symm_apply]

/-- Unconditional weighted-count additivity of `neighborhoodDist` under binary disjoint union. -/
theorem card_add_mul_neighborhoodDist_disjUnion (G₁ G₂ : FiniteGraph) (r : ℕ)
    (H : RootedGraphClass) :
    ((G₁.card : ℝ) + (G₂.card : ℝ)) * (G₁.disjUnion G₂).neighborhoodDist r H =
      (G₁.card : ℝ) * G₁.neighborhoodDist r H + (G₂.card : ℝ) * G₂.neighborhoodDist r H := by
  classical
  have hcard : ((G₁.card : ℝ) + (G₂.card : ℝ)) = ((G₁.disjUnion G₂).card : ℝ) := by
    rw [card_disjUnion, Nat.cast_add]
  rw [hcard, card_mul_neighborhoodDist, card_mul_neighborhoodDist, card_mul_neighborhoodDist]
  have hnat :
      (Finset.univ.filter fun x : (G₁.disjUnion G₂).V ↦
        (G₁.disjUnion G₂).rootedBallClass r x = H).card =
      (Finset.univ.filter fun x : G₁.V ↦ G₁.rootedBallClass r x = H).card +
      (Finset.univ.filter fun x : G₂.V ↦ G₂.rootedBallClass r x = H).card := by
    simp_rw [Finset.card_filter]
    rw [Fintype.sum_sum_type]
    simp_rw [rootedBallClass_disjUnion_inl, rootedBallClass_disjUnion_inr]
  exact_mod_cast hnat

/-- Convex-combination formula for `neighborhoodDist` of a binary disjoint union when at least one
summand is nonempty. -/
theorem neighborhoodDist_disjUnion (G₁ G₂ : FiniteGraph)
    (hne : Nonempty G₁.V ∨ Nonempty G₂.V) (r : ℕ) (H : RootedGraphClass) :
    (G₁.disjUnion G₂).neighborhoodDist r H =
      ((G₁.card : ℝ) * G₁.neighborhoodDist r H + (G₂.card : ℝ) * G₂.neighborhoodDist r H) /
        ((G₁.card : ℝ) + (G₂.card : ℝ)) := by
  have hpos : (0 : ℝ) < (G₁.card : ℝ) + (G₂.card : ℝ) := by
    rcases hne with h₁ | h₂
    · have hc₁ : (0 : ℝ) < (G₁.card : ℝ) := by
        rw [card_def]; exact_mod_cast Fintype.card_pos_iff.mpr h₁
      linarith [Nat.cast_nonneg (α := ℝ) G₂.card]
    · have hc₂ : (0 : ℝ) < (G₂.card : ℝ) := by
        rw [card_def]; exact_mod_cast Fintype.card_pos_iff.mpr h₂
      linarith [Nat.cast_nonneg (α := ℝ) G₁.card]
  rw [eq_div_iff hpos.ne', mul_comm]
  exact card_add_mul_neighborhoodDist_disjUnion G₁ G₂ r H

/-- Replicating a finite graph `k > 0` times leaves its empirical `r`-neighborhood distribution
unchanged. -/
theorem neighborhoodDist_replicate {k : ℕ} (hk : 0 < k) (G : FiniteGraph) (r : ℕ)
    (H : RootedGraphClass) : (replicate k G).neighborhoodDist r H = G.neighborhoodDist r H := by
  classical
  rw [neighborhoodDist_def, neighborhoodDist_def, card_replicate, Nat.cast_mul]
  have hcount :
      (Finset.univ.filter fun p : (replicate k G).V ↦
        (replicate k G).rootedBallClass r p = H).card =
      k * (Finset.univ.filter fun x : G.V ↦ G.rootedBallClass r x = H).card := by
    simp_rw [Finset.card_filter]
    rw [Fintype.sum_prod_type]
    simp_rw [rootedBallClass_replicate]
    simp
  rw [hcount, Nat.cast_mul]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hk.ne')

/-- The empirical radius-`r` neighborhood distribution `s_{r,k}(G)` of a `k`-vertex sample
`xs : Fin k → G.V` evaluated at `H : RootedGraphClass`. Equals `0` when `k = 0`. -/
@[expose] noncomputable def sampleNeighborhoodDist (G : FiniteGraph) (r k : ℕ)
    (xs : Fin k → G.V) (H : RootedGraphClass) : ℝ := by
  classical
  exact ((Finset.univ.filter fun i : Fin k ↦ G.rootedBallClass r (xs i) = H).card : ℝ) / (k : ℝ)

theorem sampleNeighborhoodDist_def (G : FiniteGraph) (r k : ℕ) (xs : Fin k → G.V)
    (H : RootedGraphClass) [DecidablePred fun i : Fin k ↦ G.rootedBallClass r (xs i) = H] :
    G.sampleNeighborhoodDist r k xs H =
      ((Finset.univ.filter fun i : Fin k ↦ G.rootedBallClass r (xs i) = H).card : ℝ) / (k : ℝ) := by
  dsimp [sampleNeighborhoodDist]; congr 3; ext i; simp

/-- The `k`-sample empirical `r`-neighborhood distribution is everywhere nonnegative. -/
theorem sampleNeighborhoodDist_nonneg (G : FiniteGraph) (r k : ℕ) (xs : Fin k → G.V)
    (H : RootedGraphClass) : 0 ≤ G.sampleNeighborhoodDist r k xs H := by
  classical rw [sampleNeighborhoodDist_def]; positivity

/-- The `k`-sample empirical `r`-neighborhood distribution is everywhere at most `1`. -/
theorem sampleNeighborhoodDist_le_one (G : FiniteGraph) (r k : ℕ) (xs : Fin k → G.V)
    (H : RootedGraphClass) : G.sampleNeighborhoodDist r k xs H ≤ 1 := by
  classical
  rw [sampleNeighborhoodDist_def]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Integration against `G.sampleNeighborhoodDist r k xs` over any finite support `S` covering all
sampled rooted `r`-ball classes equals the sample average of `p (G.rootedBallClass r (xs i))`. -/
theorem sum_sampleNeighborhoodDist_mul_eq (G : FiniteGraph) (r k : ℕ) (xs : Fin k → G.V)
    (S : Finset RootedGraphClass) (hS : ∀ i : Fin k, G.rootedBallClass r (xs i) ∈ S)
    (p : RootedGraphClass → ℝ) :
    ∑ H ∈ S, G.sampleNeighborhoodDist r k xs H * p H =
      (∑ i : Fin k, p (G.rootedBallClass r (xs i))) / (k : ℝ) := by
  classical
  simp_rw [sampleNeighborhoodDist_def, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S)
    (g := fun i : Fin k ↦ G.rootedBallClass r (xs i)) (fun i _ ↦ hS i)
    (fun i ↦ p (G.rootedBallClass r (xs i)))
  rw [← hfib]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  calc
    ((Finset.univ.filter fun i : Fin k ↦ G.rootedBallClass r (xs i) = H).card : ℝ) * p H
      = ∑ _i ∈ Finset.univ.filter fun i : Fin k ↦ G.rootedBallClass r (xs i) = H, p H := by simp
    _ = ∑ i ∈ Finset.univ.filter fun i : Fin k ↦ G.rootedBallClass r (xs i) = H,
          p (G.rootedBallClass r (xs i)) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]

/-- For `k > 0`, `G.sampleNeighborhoodDist r k xs` sums to `1` over any finite set `S` covering all
sampled rooted `r`-ball classes. -/
theorem sum_sampleNeighborhoodDist_eq_one (G : FiniteGraph) (r : ℕ) {k : ℕ} (hk : 0 < k)
    (xs : Fin k → G.V) (S : Finset RootedGraphClass)
    (hS : ∀ i : Fin k, G.rootedBallClass r (xs i) ∈ S) :
    ∑ H ∈ S, G.sampleNeighborhoodDist r k xs H = 1 := by
  have h := G.sum_sampleNeighborhoodDist_mul_eq r k xs S hS (fun _ ↦ 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simpa [div_self hkR] using h

/-- Unconditional sum of `G.sampleNeighborhoodDist r k xs H` over all `k`-tuples `xs : Fin k → G.V`
for `k > 0`. -/
theorem sum_sampleNeighborhoodDist_eq (G : FiniteGraph) (r : ℕ) {k : ℕ} (hk : 0 < k)
    (H : RootedGraphClass) :
    ∑ xs : Fin k → G.V, G.sampleNeighborhoodDist r k xs H =
      (G.card : ℝ) ^ k * G.neighborhoodDist r H := by
  classical
  simp_rw [sampleNeighborhoodDist_def, ← Finset.sum_div, Finset.card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin k,
      (∑ xs : Fin k → G.V, (if G.rootedBallClass r (xs i) = H then (1 : ℝ) else 0)) =
        (G.card : ℝ) ^ (k - 1) *
          ((Finset.univ.filter fun x : G.V ↦ G.rootedBallClass r x = H).card : ℝ) := by
    intro i
    let e : (Fin k → G.V) ≃ G.V × ({j : Fin k // j ≠ i} → G.V) :=
      Equiv.piSplitAt i (fun _ : Fin k ↦ G.V)
    have hsum :
        (∑ xs : Fin k → G.V, (if G.rootedBallClass r (xs i) = H then (1 : ℝ) else 0)) =
          ∑ p : G.V × ({j : Fin k // j ≠ i} → G.V),
            (if G.rootedBallClass r p.1 = H then (1 : ℝ) else 0) :=
      Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    rw [hsum, Fintype.sum_prod_type]
    have hcard_rest : Fintype.card ({j : Fin k // j ≠ i} → G.V) = G.card ^ (k - 1) := by
      have hsub : Fintype.card {j : Fin k // j ≠ i} = k - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        have h1 : Fintype.card {j : Fin k // j = i} = 1 := Fintype.card_unique
        rw [h1]
      rw [Fintype.card_fun, hsub, card_def]
    have hinner :
        (∑ x : G.V, ∑ _y : {j : Fin k // j ≠ i} → G.V,
          if G.rootedBallClass r x = H then (1 : ℝ) else 0) =
        ∑ x : G.V, (G.card : ℝ) ^ (k - 1) * (if G.rootedBallClass r x = H then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_rest, Nat.cast_pow]
    rw [hinner, ← Finset.mul_sum, Finset.sum_boole]
  rw [Finset.sum_congr rfl fun i _ ↦ hcoord i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hk.ne'),
    ← card_mul_neighborhoodDist G r H, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]

/-- Averaging `G.sampleNeighborhoodDist r k xs H` uniformly over all `k`-vertex samples
`xs : Fin k → G.V` recovers `G.neighborhoodDist r H` whenever `k > 0` and `[Nonempty G.V]`. -/
theorem avg_sampleNeighborhoodDist_eq_neighborhoodDist (G : FiniteGraph) [Nonempty G.V]
    (r : ℕ) {k : ℕ} (hk : 0 < k) (H : RootedGraphClass) :
    (∑ xs : Fin k → G.V, G.sampleNeighborhoodDist r k xs H) /
        (Fintype.card (Fin k → G.V) : ℝ) =
      G.neighborhoodDist r H := by
  rw [sum_sampleNeighborhoodDist_eq G r hk H, Fintype.card_fun, Fintype.card_fin, ← card_def,
    Nat.cast_pow]
  have hne : (G.card : ℝ) ^ k ≠ 0 := by
    refine pow_ne_zero k ?_
    rw [card_def]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_div_cancel_left₀ _ hne

end FiniteGraph

end PaperLib.SimpleGraph
