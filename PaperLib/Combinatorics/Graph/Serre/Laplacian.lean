module

public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Graph.Serre.Multigraph

/-!
# Degree, Adjacency, and Combinatorial Laplacian Matrices of Serre Multigraphs

For a Serre multigraph `Γ : TauCeti.SerreGraph` (permitting undirected loops and parallel edges),
this module develops under standard Lean axioms:
1. **Directed dart multiplicities and loop/link bridges**: `dartCountBetween`, symmetry
   `dartsBetweenCommEquiv` and `dartCountBetween_comm`, isomorphism invariance
   `Iso.dartCountBetween_eq` and `Iso.card_outDarts_eq`, outgoing-valency sum
   `sum_dartCountBetween_eq_card_outDarts`, diagonal loop identity
   `loopDartsEquivLoopEdgesProdBool` and `dartCountBetween_self_eq_two_mul_card_loopEdges` (each
   undirected loop carries two reverse darts), and off-diagonal link identity
   `dartsBetweenEquivEdgesOfNe` and `dartCountBetween_eq_card_edges_of_ne`.
2. **Degree, adjacency, and Laplacian matrices**: `degreeMatrix`, `adjacencyMatrix`, and
   `combLaplacianMatrix` defined without `[DecidableEq Γ.V]` binders, diagonal loop cancellation
   `combLaplacianMatrix_apply_same`, off-diagonal `combLaplacianMatrix_apply_of_ne`, symmetry,
   semiring/ring-homomorphism functoriality, isomorphism reindexing, row/column sum vanishing,
   constant-vector annihilation `mulVec_const_combLaplacianMatrix_eq_zero`, singularity
   `det_combLaplacianMatrix_eq_zero`, and concrete bouquet/segment matrix checks.

## Main declarations

- `dartCountBetween`, `dartsBetweenCommEquiv`, `dartCountBetween_comm`,
  `sum_dartCountBetween_eq_card_outDarts`, `Iso.dartCountBetween_eq`, `Iso.card_outDarts_eq`,
  `loopDartsEquivLoopEdgesProdBool`, `dartCountBetween_self_eq_two_mul_card_loopEdges`,
  `dartsBetweenEquivEdgesOfNe`, `dartCountBetween_eq_card_edges_of_ne`
- `degreeMatrix`, `adjacencyMatrix`, `combLaplacianMatrix`, `combLaplacianMatrix_apply_same`,
  `combLaplacianMatrix_apply_of_ne`, `sum_row_combLaplacianMatrix_eq_zero`,
  `sum_col_combLaplacianMatrix_eq_zero`, `mulVec_const_combLaplacianMatrix_eq_zero`,
  `det_combLaplacianMatrix_eq_zero`
- `dartCountBetween_rose`, `combLaplacianMatrix_rose`, `dartCountBetween_segment_self`,
  `dartCountBetween_segment_of_ne`
-/

@[expose] public section

open Matrix
open scoped BigOperators Matrix

universe u v w x

namespace TauCeti.SerreGraph

/-! ### 1. Directed Dart Multiplicities and Undirected Loop/Link Identities -/

section DartCounts

/-- Directed dart multiplicity from `u` to `v` in `Γ` (`0` if infinitely many such darts exist). -/
noncomputable def dartCountBetween (Γ : SerreGraph.{u, v}) (u v : Γ.V) : ℕ :=
  Nat.card {e : Γ.E // Γ.src e = u ∧ Γ.tgt e = v}

/-- Definitional expansion of `TauCeti.SerreGraph.dartCountBetween`. -/
theorem dartCountBetween_def (Γ : SerreGraph.{u, v}) (u v : Γ.V) :
    Γ.dartCountBetween u v = Nat.card {e : Γ.E // Γ.src e = u ∧ Γ.tgt e = v} := rfl

/-- Fixed-point-free dart reversal identifies darts from `u` to `v` with darts from `v` to `u`. -/
def dartsBetweenCommEquiv (Γ : SerreGraph.{u, v}) (u v : Γ.V) :
    {e : Γ.E // Γ.src e = u ∧ Γ.tgt e = v} ≃ {e : Γ.E // Γ.src e = v ∧ Γ.tgt e = u} :=
  ⟨fun e ↦ ⟨Γ.rev e.1, (Γ.src_rev e.1).trans e.2.2, (Γ.tgt_rev e.1).trans e.2.1⟩,
   fun e ↦ ⟨Γ.rev e.1, (Γ.src_rev e.1).trans e.2.2, (Γ.tgt_rev e.1).trans e.2.1⟩,
   fun e ↦ Subtype.ext (Γ.rev_rev e.1), fun e ↦ Subtype.ext (Γ.rev_rev e.1)⟩

@[simp, grind =] theorem dartsBetweenCommEquiv_apply_val (Γ : SerreGraph.{u, v}) (u v : Γ.V)
    (e : {e : Γ.E // Γ.src e = u ∧ Γ.tgt e = v}) :
    (Γ.dartsBetweenCommEquiv u v e).1 = Γ.rev e.1 := rfl

@[simp, grind =] theorem dartsBetweenCommEquiv_symm_apply_val (Γ : SerreGraph.{u, v}) (u v : Γ.V)
    (e : {e : Γ.E // Γ.src e = v ∧ Γ.tgt e = u}) :
    ((Γ.dartsBetweenCommEquiv u v).symm e).1 = Γ.rev e.1 := rfl

/-- Directed dart multiplicity is symmetric in `u` and `v`. -/
theorem dartCountBetween_comm (Γ : SerreGraph.{u, v}) (u v : Γ.V) :
    Γ.dartCountBetween u v = Γ.dartCountBetween v u :=
  Nat.card_congr (Γ.dartsBetweenCommEquiv u v)

/-- When `Γ.E` is finite, `0 < Γ.dartCountBetween u v` holds iff a dart runs from `u` to `v`. -/
theorem dartCountBetween_pos_iff (Γ : SerreGraph.{u, v}) [Finite Γ.E] (u v : Γ.V) :
    0 < Γ.dartCountBetween u v ↔ ∃ e : Γ.E, Γ.src e = u ∧ Γ.tgt e = v := by
  rw [dartCountBetween_def, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨⟨e, hs, ht⟩⟩, _⟩ ↦ ⟨e, hs, ht⟩, fun ⟨e, hs, ht⟩ ↦ ⟨⟨⟨e, hs, ht⟩⟩, inferInstance⟩⟩

/-- When `Γ.E` is finite, `Γ.dartCountBetween u v = 0` iff no dart runs from `u` to `v`. -/
theorem dartCountBetween_eq_zero_iff (Γ : SerreGraph.{u, v}) [Finite Γ.E] (u v : Γ.V) :
    Γ.dartCountBetween u v = 0 ↔ ∀ e : Γ.E, Γ.src e = u → Γ.tgt e ≠ v := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, dartCountBetween_pos_iff]; push Not; rfl

/-- Summing `dartCountBetween u v` over `v` equals the outgoing valency of `u`. -/
theorem sum_dartCountBetween_eq_card_outDarts (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [Finite Γ.E]
    (u : Γ.V) : ∑ v : Γ.V, Γ.dartCountBetween u v = Nat.card {e : Γ.E // Γ.src e = u} := by
  classical
  let eqv : (Σ v : Γ.V, {e : Γ.E // Γ.src e = u ∧ Γ.tgt e = v}) ≃ {e : Γ.E // Γ.src e = u} :=
    ⟨fun x ↦ ⟨x.2.1, x.2.2.1⟩, fun e ↦ ⟨Γ.tgt e.1, ⟨e.1, e.2, rfl⟩⟩,
      fun ⟨_, ⟨_, _, ht⟩⟩ ↦ Sigma.ext ht (by subst ht; rfl), fun _ ↦ rfl⟩
  let _ : ∀ v : Γ.V, Fintype {e : Γ.E // Γ.src e = u ∧ Γ.tgt e = v} := fun _ ↦ Fintype.ofFinite _
  let _ : Fintype {e : Γ.E // Γ.src e = u} := Fintype.ofFinite _
  calc ∑ v : Γ.V, Γ.dartCountBetween u v
      = ∑ v : Γ.V, Fintype.card {e : Γ.E // Γ.src e = u ∧ Γ.tgt e = v} :=
        Finset.sum_congr rfl fun _ _ ↦ Nat.card_eq_fintype_card
    _ = Fintype.card (Σ v : Γ.V, {e : Γ.E // Γ.src e = u ∧ Γ.tgt e = v}) := Fintype.card_sigma.symm
    _ = Fintype.card {e : Γ.E // Γ.src e = u} := Fintype.card_congr eqv
    _ = Nat.card {e : Γ.E // Γ.src e = u} := Nat.card_eq_fintype_card.symm

/-- Serre-graph isomorphisms preserve `dartCountBetween`. -/
theorem Iso.dartCountBetween_eq {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}}
    (φ : Γ.Iso Δ) (u v : Γ.V) :
    Δ.dartCountBetween (φ.equivV u) (φ.equivV v) = Γ.dartCountBetween u v :=
  Nat.card_congr
    ⟨fun d ↦ ⟨φ.equivE.symm d.1,
        (φ.symm.map_src d.1).trans (by rw [d.2.1]; exact φ.equivV.symm_apply_apply u),
        (φ.symm.map_tgt d.1).trans (by rw [d.2.2]; exact φ.equivV.symm_apply_apply v)⟩,
     fun e ↦ ⟨φ.equivE e.1, (φ.map_src e.1).trans (congrArg φ.equivV e.2.1),
        (φ.map_tgt e.1).trans (congrArg φ.equivV e.2.2)⟩,
     fun d ↦ Subtype.ext (φ.equivE.apply_symm_apply d.1),
     fun e ↦ Subtype.ext (φ.equivE.symm_apply_apply e.1)⟩

/-- Serre-graph isomorphisms preserve outgoing dart fiber cardinalities (vertex valencies). -/
theorem Iso.card_outDarts_eq {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}}
    (φ : Γ.Iso Δ) (u : Γ.V) :
    Nat.card {e : Δ.E // Δ.src e = φ.equivV u} = Nat.card {e : Γ.E // Γ.src e = u} :=
  Nat.card_congr
    ⟨fun d ↦ ⟨φ.equivE.symm d.1,
        (φ.symm.map_src d.1).trans (by rw [d.2]; exact φ.equivV.symm_apply_apply u)⟩,
     fun e ↦ ⟨φ.equivE e.1, (φ.map_src e.1).trans (congrArg φ.equivV e.2)⟩,
     fun d ↦ Subtype.ext (φ.equivE.apply_symm_apply d.1),
     fun e ↦ Subtype.ext (φ.equivE.symm_apply_apply e.1)⟩

/-- Equivalence between loop darts at `v` and undirected loops at `v` paired with `Bool`. -/
noncomputable def loopDartsEquivLoopEdgesProdBool (Γ : SerreGraph.{u, v}) (v : Γ.V) :
    {e : Γ.E // Γ.src e = v ∧ Γ.tgt e = v} ≃ {q : Γ.Edge // Γ.edgeEnds q = s(v, v)} × Bool := by
  classical
  let rep : Γ.Edge → Γ.E := fun q ↦ (Γ.edge_surjective q).choose
  have hrep : ∀ q : Γ.Edge, Γ.edge (rep q) = q := fun q ↦ (Γ.edge_surjective q).choose_spec
  have hout : ∀ q : {q : Γ.Edge // Γ.edgeEnds q = s(v, v)},
      Γ.src (rep q.1) = v ∧ Γ.tgt (rep q.1) = v := fun q ↦ by
    have hq : Γ.edgeEnds (Γ.edge (rep q.1)) = s(v, v) := by rw [hrep q.1]; exact q.2
    rw [edgeEnds_edge, Sym2.eq_iff] at hq; exact hq.elim id id
  refine ⟨fun e ↦
      (⟨Γ.edge e.1, by rw [edgeEnds_edge, e.2.1, e.2.2]⟩, decide (e.1 = rep (Γ.edge e.1))),
    fun ⟨q, b⟩ ↦ if b then ⟨rep q.1, hout q⟩
      else ⟨Γ.rev (rep q.1), (Γ.src_rev _).trans (hout q).2, (Γ.tgt_rev _).trans (hout q).1⟩,
    fun ⟨e, hs, ht⟩ ↦ ?_, fun ⟨⟨q, hq⟩, b⟩ ↦ ?_⟩
  · rcases (Γ.edge_eq_iff e (rep (Γ.edge e))).mp (hrep (Γ.edge e)).symm with heq | hrev
    · dsimp only; rw [decide_eq_true heq]; simp only [↓reduceIte]; exact Subtype.ext heq.symm
    · have hne : e ≠ rep (Γ.edge e) := fun h ↦ Γ.rev_ne (rep (Γ.edge e)) (hrev.symm.trans h)
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]; exact Subtype.ext hrev.symm
  · cases b
    · have hedge : Γ.edge (Γ.rev (rep q)) = q := (Γ.edge_rev (rep q)).trans (hrep q)
      exact Prod.ext (Subtype.ext hedge) (by simp [hedge, Γ.rev_ne (rep q)])
    · exact Prod.ext (Subtype.ext (hrep q)) (by simp [hrep q])

/-- **Diagonal loop multiplicity bridge**: `dartCountBetween v v` equals twice the number of
undirected loops at `v`, since every loop `{e, rev e}` has two distinct darts from `v` to `v`. -/
theorem dartCountBetween_self_eq_two_mul_card_loopEdges (Γ : SerreGraph.{u, v}) (v : Γ.V) :
    Γ.dartCountBetween v v = 2 * Nat.card {q : Γ.Edge // Γ.edgeEnds q = s(v, v)} := by
  rw [dartCountBetween_def, Nat.card_congr (Γ.loopDartsEquivLoopEdgesProdBool v), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]

/-- Canonical equivalence between darts from `u` to `v` and undirected edges with endpoints
`s(u, v)` whenever `u ≠ v`. -/
noncomputable def dartsBetweenEquivEdgesOfNe (Γ : SerreGraph.{u, v}) {u v : Γ.V} (huv : u ≠ v) :
    {e : Γ.E // Γ.src e = u ∧ Γ.tgt e = v} ≃ {q : Γ.Edge // Γ.edgeEnds q = s(u, v)} :=
  Equiv.ofBijective (fun e ↦ ⟨Γ.edge e.1, by rw [edgeEnds_edge, e.2.1, e.2.2]⟩)
    ⟨fun e₁ e₂ h ↦ by
      rcases (Γ.edge_eq_iff _ _).mp (congrArg Subtype.val h) with h1 | h2
      · exact Subtype.ext h1
      · exact False.elim (huv (by rw [← e₁.2.1, h2, Γ.src_rev, e₂.2.2])),
     fun ⟨q, hq⟩ ↦ by
      obtain ⟨d, rfl⟩ := Γ.edge_surjective q; rw [edgeEnds_edge, Sym2.eq_iff] at hq
      rcases hq with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · exact ⟨⟨d, hs, ht⟩, rfl⟩
      · exact ⟨⟨Γ.rev d, (Γ.src_rev d).trans ht, (Γ.tgt_rev d).trans hs⟩,
          Subtype.ext (Γ.edge_rev d)⟩⟩

@[simp, grind =] theorem dartsBetweenEquivEdgesOfNe_apply_val (Γ : SerreGraph.{u, v}) {u v : Γ.V}
    (huv : u ≠ v) (e : {e : Γ.E // Γ.src e = u ∧ Γ.tgt e = v}) :
    (Γ.dartsBetweenEquivEdgesOfNe huv e).1 = Γ.edge e.1 := rfl

/-- **Off-diagonal link multiplicity bridge**: for `u ≠ v`, `dartCountBetween u v` equals the
number of undirected edges of `Γ` joining `u` and `v`. -/
theorem dartCountBetween_eq_card_edges_of_ne (Γ : SerreGraph.{u, v}) {u v : Γ.V} (huv : u ≠ v) :
    Γ.dartCountBetween u v = Nat.card {q : Γ.Edge // Γ.edgeEnds q = s(u, v)} :=
  Nat.card_congr (Γ.dartsBetweenEquivEdgesOfNe huv)

end DartCounts

/-! ### 2. Degree, Adjacency, and Laplacian Matrices -/

section Matrices

/-- The diagonal degree (valency) matrix of `Γ` over `R` (no `[DecidableEq Γ.V]` required). -/
noncomputable def degreeMatrix (Γ : SerreGraph.{u, v}) (R : Type*) [Zero R] [NatCast R] :
    Matrix Γ.V Γ.V R := by
  classical exact Matrix.of fun u v ↦ if u = v then (Nat.card {e : Γ.E // Γ.src e = u} : R) else 0

/-- Diagonal-matrix presentation of `TauCeti.SerreGraph.degreeMatrix` given `[DecidableEq Γ.V]`. -/
theorem degreeMatrix_def (Γ : SerreGraph.{u, v}) [DecidableEq Γ.V] (R : Type*) [Zero R]
    [NatCast R] :
    Γ.degreeMatrix R = Matrix.diagonal fun v ↦ (Nat.card {e : Γ.E // Γ.src e = v} : R) := by
  ext u v; simp only [degreeMatrix, of_apply, diagonal_apply]; split_ifs <;> rfl

@[simp, grind =] theorem degreeMatrix_apply_same (Γ : SerreGraph.{u, v}) (R : Type*) [Zero R]
    [NatCast R] (v : Γ.V) : Γ.degreeMatrix R v v = (Nat.card {e : Γ.E // Γ.src e = v} : R) := by
  simp [degreeMatrix]

/-- Off-diagonal entries of `Γ.degreeMatrix R` vanish. -/
theorem degreeMatrix_apply_of_ne (Γ : SerreGraph.{u, v}) (R : Type*) [Zero R] [NatCast R]
    {u v : Γ.V} (huv : u ≠ v) : Γ.degreeMatrix R u v = 0 := by simp [degreeMatrix, huv]

/-- The degree matrix of `Γ` is symmetric. -/
theorem isSymm_degreeMatrix (Γ : SerreGraph.{u, v}) (R : Type*) [Zero R] [NatCast R] :
    (Γ.degreeMatrix R).IsSymm := by
  ext u v; rw [transpose_apply]; by_cases h : u = v
  · subst h; rfl
  · rw [Γ.degreeMatrix_apply_of_ne R (Ne.symm h), Γ.degreeMatrix_apply_of_ne R h]

/-- Entrywise application of a semiring homomorphism maps `degreeMatrix R` to `degreeMatrix S`. -/
theorem map_degreeMatrix (Γ : SerreGraph.{u, v}) {R S : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) : (Γ.degreeMatrix R).map f = Γ.degreeMatrix S := by
  ext u v; by_cases h : u = v
  · subst h; simp
  · rw [Matrix.map_apply, Γ.degreeMatrix_apply_of_ne R h, Γ.degreeMatrix_apply_of_ne S h, map_zero]

/-- Reindexing `Γ.degreeMatrix R` along a Serre-graph isomorphism yields `Δ.degreeMatrix R`. -/
theorem Iso.reindex_degreeMatrix {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}}
    (φ : Γ.Iso Δ) (R : Type*) [Zero R] [NatCast R] :
    (Γ.degreeMatrix R).reindex φ.equivV φ.equivV = Δ.degreeMatrix R := by
  ext u v; rw [reindex_apply, submatrix_apply]; by_cases h : u = v
  · subst h; rw [Γ.degreeMatrix_apply_same, Δ.degreeMatrix_apply_same]
    have hcard := φ.card_outDarts_eq (φ.equivV.symm u)
    rw [φ.equivV.apply_symm_apply] at hcard; rw [hcard]
  · rw [Γ.degreeMatrix_apply_of_ne R (fun heq ↦ h (φ.equivV.symm.injective heq)),
      Δ.degreeMatrix_apply_of_ne R h]

/-- The adjacency matrix of `Γ` over `R`, with `(u, v)`-entry `(Γ.dartCountBetween u v : R)`. -/
noncomputable def adjacencyMatrix (Γ : SerreGraph.{u, v}) (R : Type*) [NatCast R] :
    Matrix Γ.V Γ.V R :=
  Matrix.of fun u v ↦ (Γ.dartCountBetween u v : R)

/-- Definitional expansion of `TauCeti.SerreGraph.adjacencyMatrix`. -/
theorem adjacencyMatrix_def (Γ : SerreGraph.{u, v}) (R : Type*) [NatCast R] :
    Γ.adjacencyMatrix R = Matrix.of fun u v ↦ (Γ.dartCountBetween u v : R) := rfl

@[simp, grind =] theorem adjacencyMatrix_apply (Γ : SerreGraph.{u, v}) (R : Type*) [NatCast R]
    (u v : Γ.V) : Γ.adjacencyMatrix R u v = (Γ.dartCountBetween u v : R) := rfl

/-- The adjacency matrix of `Γ` is symmetric. -/
theorem isSymm_adjacencyMatrix (Γ : SerreGraph.{u, v}) (R : Type*) [NatCast R] :
    (Γ.adjacencyMatrix R).IsSymm := by ext u v; simp [Γ.dartCountBetween_comm v u]

/-- Entrywise application of a semiring homomorphism maps `Γ.adjacencyMatrix R` to
`Γ.adjacencyMatrix S`. -/
theorem map_adjacencyMatrix (Γ : SerreGraph.{u, v}) {R S : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) : (Γ.adjacencyMatrix R).map f = Γ.adjacencyMatrix S := by ext u v; simp

/-- Reindexing `Γ.adjacencyMatrix R` along a Serre-graph isomorphism yields
`Δ.adjacencyMatrix R`. -/
theorem Iso.reindex_adjacencyMatrix {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}}
    (φ : Γ.Iso Δ) (R : Type*) [NatCast R] :
    (Γ.adjacencyMatrix R).reindex φ.equivV φ.equivV = Δ.adjacencyMatrix R := by
  ext u v; simpa [reindex_apply, submatrix_apply] using
    congrArg (Nat.cast : ℕ → R) (φ.symm.dartCountBetween_eq u v)

/-- The combinatorial Laplacian matrix `Q = D - A` of a Serre graph `Γ` over a ring `R`. -/
noncomputable def combLaplacianMatrix (Γ : SerreGraph.{u, v}) (R : Type*) [Ring R] :
    Matrix Γ.V Γ.V R := Γ.degreeMatrix R - Γ.adjacencyMatrix R

/-- Definitional expansion of `TauCeti.SerreGraph.combLaplacianMatrix`. -/
theorem combLaplacianMatrix_def (Γ : SerreGraph.{u, v}) (R : Type*) [Ring R] :
    Γ.combLaplacianMatrix R = Γ.degreeMatrix R - Γ.adjacencyMatrix R := rfl

/-- Raw diagonal entry of `Γ.combLaplacianMatrix R` before finite summation. -/
theorem combLaplacianMatrix_apply_diag (Γ : SerreGraph.{u, v}) (R : Type*) [Ring R] (v : Γ.V) :
    Γ.combLaplacianMatrix R v v =
      (Nat.card {e : Γ.E // Γ.src e = v} : R) - (Γ.dartCountBetween v v : R) := by
  simp [combLaplacianMatrix_def]

/-- **Diagonal loop cancellation**: in a finite Serre graph, loop darts at `v` cancel between
`degreeMatrix` and `adjacencyMatrix`, leaving the sum of non-loop dart multiplicities leaving
`v`. -/
theorem combLaplacianMatrix_apply_same (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [DecidableEq Γ.V]
    [Finite Γ.E] (R : Type*) [Ring R] (v : Γ.V) :
    Γ.combLaplacianMatrix R v v = ∑ u ∈ Finset.univ.erase v, (Γ.dartCountBetween v u : R) := by
  rw [Γ.combLaplacianMatrix_apply_diag R v, ← Γ.sum_dartCountBetween_eq_card_outDarts v,
    Nat.cast_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_sub_cancel_left]

/-- Off-diagonal entry of `Γ.combLaplacianMatrix R` for `u ≠ v`. -/
theorem combLaplacianMatrix_apply_of_ne (Γ : SerreGraph.{u, v}) (R : Type*) [Ring R]
    {u v : Γ.V} (huv : u ≠ v) : Γ.combLaplacianMatrix R u v = -(Γ.dartCountBetween u v : R) := by
  change Γ.degreeMatrix R u v - Γ.adjacencyMatrix R u v = _
  rw [Γ.degreeMatrix_apply_of_ne R huv, adjacencyMatrix_apply, zero_sub]

/-- The Laplacian matrix of `Γ` is symmetric. -/
theorem isSymm_combLaplacianMatrix (Γ : SerreGraph.{u, v}) (R : Type*) [Ring R] :
    (Γ.combLaplacianMatrix R).IsSymm := (Γ.isSymm_degreeMatrix R).sub (Γ.isSymm_adjacencyMatrix R)

/-- Entrywise application of a ring homomorphism maps `Γ.combLaplacianMatrix R` to
`Γ.combLaplacianMatrix S`. -/
theorem map_combLaplacianMatrix (Γ : SerreGraph.{u, v}) {R S : Type*} [Ring R] [Ring S]
    {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) :
    (Γ.combLaplacianMatrix R).map f = Γ.combLaplacianMatrix S := by
  ext u v; by_cases h : u = v
  · subst h; simp [combLaplacianMatrix_def]
  · rw [Matrix.map_apply, Γ.combLaplacianMatrix_apply_of_ne R h,
      Γ.combLaplacianMatrix_apply_of_ne S h, map_neg, map_natCast]

/-- Reindexing `Γ.combLaplacianMatrix R` along an isomorphism yields `Δ.combLaplacianMatrix R`. -/
theorem Iso.reindex_combLaplacianMatrix {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}}
    (φ : Γ.Iso Δ) (R : Type*) [Ring R] :
    (Γ.combLaplacianMatrix R).reindex φ.equivV φ.equivV = Δ.combLaplacianMatrix R := by
  ext u v; exact congrArg₂ Sub.sub (congrFun (congrFun (φ.reindex_degreeMatrix R) u) v)
    (congrFun (congrFun (φ.reindex_adjacencyMatrix R) u) v)

/-- Every row of `Γ.combLaplacianMatrix R` sums to `0` on a finite Serre graph. -/
theorem sum_row_combLaplacianMatrix_eq_zero (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [Finite Γ.E]
    (R : Type*) [Ring R] (u : Γ.V) : ∑ v : Γ.V, Γ.combLaplacianMatrix R u v = 0 := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), Γ.combLaplacianMatrix_apply_same R u]
  have hoff : (∑ v ∈ Finset.univ.erase u, Γ.combLaplacianMatrix R u v) =
      ∑ v ∈ Finset.univ.erase u, -(Γ.dartCountBetween u v : R) :=
    Finset.sum_congr rfl fun v hv ↦
      Γ.combLaplacianMatrix_apply_of_ne R (Finset.ne_of_mem_erase hv).symm
  rw [hoff, Finset.sum_neg_distrib, add_neg_cancel]

/-- Every column of `Γ.combLaplacianMatrix R` sums to `0` on a finite Serre graph. -/
theorem sum_col_combLaplacianMatrix_eq_zero (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [Finite Γ.E]
    (R : Type*) [Ring R] (v : Γ.V) : ∑ u : Γ.V, Γ.combLaplacianMatrix R u v = 0 := by
  have hsymm := Γ.isSymm_combLaplacianMatrix R
  rw [Finset.sum_congr rfl fun u _ ↦ by
    simpa [transpose_apply] using congrFun (congrFun hsymm.eq v) u]
  exact Γ.sum_row_combLaplacianMatrix_eq_zero R v

/-- Every constant vector lies in the right nullspace of `Γ.combLaplacianMatrix R` over `R`. -/
theorem mulVec_const_combLaplacianMatrix_eq_zero (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [Finite Γ.E]
    (R : Type*) [Ring R] (c : R) : Γ.combLaplacianMatrix R *ᵥ Function.const Γ.V c = 0 := by
  ext u; rw [mulVec, dotProduct, Pi.zero_apply]; simp only [Function.const_apply]
  rw [← Finset.sum_mul, Γ.sum_row_combLaplacianMatrix_eq_zero R u, zero_mul]

/-- On a nonempty finite Serre graph, `Γ.combLaplacianMatrix R` has determinant `0` over any
commutative ring `R`. -/
theorem det_combLaplacianMatrix_eq_zero (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [DecidableEq Γ.V]
    [Finite Γ.E] [Nonempty Γ.V] (R : Type*) [CommRing R] : (Γ.combLaplacianMatrix R).det = 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty Γ.V›
  have hdet := Matrix.det_updateCol_sum (Γ.combLaplacianMatrix R) v₀ (fun _ ↦ (1 : R))
  have hzero : Matrix.updateCol (Γ.combLaplacianMatrix R) v₀
      (fun u ↦ ∑ v : Γ.V, (1 : R) • Γ.combLaplacianMatrix R u v) =
      Matrix.updateCol (Γ.combLaplacianMatrix R) v₀ 0 := by
    ext u v; by_cases hv : v = v₀
    · subst hv; simp only [updateCol_self, Pi.zero_apply, one_smul]
      exact Γ.sum_row_combLaplacianMatrix_eq_zero R u
    · simp [hv]
  rw [hzero, Matrix.det_eq_zero_of_column_eq_zero v₀ (fun _ ↦ by simp)] at hdet
  simpa using hdet.symm

end Matrices

/-! ### 3. Concrete Bouquet and Segment Matrix Checks -/

section Benchmarks

/-- In the bouquet `rose α` on `PUnit`, every petal contributes two loop darts at the vertex. -/
@[simp, grind =] theorem dartCountBetween_rose (α : Type w) (u v : (rose α).V) :
    (rose α).dartCountBetween u v = 2 * Nat.card α := by
  rw [dartCountBetween_def]
  let eqv : {e : (rose α).E // (rose α).src e = u ∧ (rose α).tgt e = v} ≃ Bool × α :=
    ⟨fun e ↦ (e.1.2, e.1.1), fun p ↦ ⟨(p.2, p.1), Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

/-- All loops cancel in the Laplacian matrix of any bouquet `rose α`. -/
@[simp, grind =] theorem combLaplacianMatrix_rose (α : Type w) (R : Type*) [Ring R] :
    (rose α).combLaplacianMatrix R = 0 := by
  ext u v; cases Subsingleton.elim u v; rw [combLaplacianMatrix_apply_diag, dartCountBetween_def]
  have hcard : Nat.card {e : (rose α).E // (rose α).src e = u} =
      Nat.card {e : (rose α).E // (rose α).src e = u ∧ (rose α).tgt e = u} :=
    Nat.card_congr ⟨fun e ↦ ⟨e.1, e.2, Subsingleton.elim _ _⟩, fun e ↦ ⟨e.1, e.2.1⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hcard, sub_self]; rfl

/-- The segment has no loop darts (`dartCountBetween u u = 0`). -/
@[simp, grind =] theorem dartCountBetween_segment_self (u : segment.V) :
    segment.dartCountBetween u u = 0 := by
  rw [dartCountBetween_def]
  exact @Nat.card_of_isEmpty _ ⟨fun ⟨e, hs, ht⟩ ↦ Bool.not_ne_self e (ht.trans hs.symm)⟩

/-- The segment has `1` dart in each direction between its two distinct vertices. -/
theorem dartCountBetween_segment_of_ne {u v : segment.V} (huv : u ≠ v) :
    segment.dartCountBetween u v = 1 := by
  rw [dartCountBetween_def]
  have hvu : segment.tgt u = v := by
    change (!(u : Bool)) = (v : Bool); cases u <;> cases v <;> first | exact absurd rfl huv | rfl
  let eqv : {e : segment.E // segment.src e = u ∧ segment.tgt e = v} ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ ⟨u, rfl, hvu⟩, fun ⟨_, hs, _⟩ ↦ Subtype.ext hs.symm, fun _ ↦ rfl⟩
  rw [Nat.card_congr eqv, Nat.card_unique]

end Benchmarks

end TauCeti.SerreGraph
