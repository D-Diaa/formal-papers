/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Bidirected

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Transfer-Matrix Method, Layered Walks, and Multigraph Adjacency Powers

This module develops the transfer-matrix method for weighted directed paths in quivers,
heterogeneous layered step transfer matrices, and adjacency matrix powers on Mathlib's multigraph
carrier `Graph α β` via `TauCeti`'s `Graph.Walk`, `Graph.BidirectedHom`, and
`Graph.Walk.bidirectedEquiv`.

## Main declarations

- **Weighted quiver transfer matrices and path enumeration (`PaperLib.Quiver`)**:
  `PaperLib.Quiver.Path.weight_const`, `PaperLib.Quiver.transferMatrix`,
  `PaperLib.Quiver.transferMatrix_def`, `PaperLib.Quiver.transferMatrix_apply`,
  `PaperLib.Quiver.transferMatrix_zero`, `PaperLib.Quiver.transferMatrix_add`,
  `PaperLib.Quiver.transferMatrix_smul`, `PaperLib.Quiver.map_transferMatrix`,
  `PaperLib.Quiver.transferMatrix_mulVec_apply`, `PaperLib.Quiver.finsetPathLength`,
  `PaperLib.Quiver.finsetPathLength_zero`, `PaperLib.Quiver.finsetPathLength_zero_self`,
  `PaperLib.Quiver.finsetPathLength_zero_of_ne`, `PaperLib.Quiver.finsetPathLength_succ`,
  `PaperLib.Quiver.coe_finsetPathLength_eq`, `PaperLib.Quiver.mem_finsetPathLength_iff`,
  `PaperLib.Quiver.sum_finsetPathLength_succ`,
  `PaperLib.Quiver.WalkMatrix.instFintypeSubtypePathLength`,
  `PaperLib.Quiver.sum_subtype_pathLength_eq`, `PaperLib.Quiver.card_subtype_pathLength_eq`,
  `PaperLib.Quiver.card_subtype_pathLength_succ`, `PaperLib.Quiver.transferMatrix_pow_apply`,
  `PaperLib.Quiver.trace_transferMatrix_pow`,
  `PaperLib.Quiver.transferMatrix_const_one_pow_apply`,
  `PaperLib.Quiver.trace_transferMatrix_const_one_pow`.
- **Heterogeneous and layered step transfer matrices (`PaperLib.Quiver`)**:
  `PaperLib.Quiver.stepTransferMatrix`, `PaperLib.Quiver.stepTransferMatrix_def`,
  `PaperLib.Quiver.stepTransferMatrix_apply`,
  `PaperLib.Quiver.transferMatrix_eq_stepTransferMatrix`,
  `PaperLib.Quiver.TwoStepHom`, `PaperLib.Quiver.ThreeStepHom`,
  `PaperLib.Quiver.stepTransferMatrix_mul_eq_stepTransferMatrix`,
  `PaperLib.Quiver.stepTransferMatrix_mul_apply`,
  `PaperLib.Quiver.stepTransferMatrix_mul_apply_sum`,
  `PaperLib.Quiver.trace_stepTransferMatrix_mul`,
  `PaperLib.Quiver.stepTransferMatrix_mul_mul_eq_stepTransferMatrix`,
  `PaperLib.Quiver.stepTransferMatrix_mul_mul_apply`,
  `PaperLib.Quiver.trace_stepTransferMatrix_mul_mul`,
  `PaperLib.Quiver.fintypeSubtypeArrowWalkLength`,
  `PaperLib.Quiver.stepTransferMatrix_mul_pow_apply`,
  `PaperLib.Quiver.trace_stepTransferMatrix_mul_pow`,
  `PaperLib.Quiver.trace_stepTransferMatrix_mul_sq`,
  `PaperLib.Quiver.stepTransferMatrix_mul_mul_pow_apply`,
  `PaperLib.Quiver.trace_stepTransferMatrix_mul_mul_pow`,
  `PaperLib.Quiver.trace_stepTransferMatrix_mul_mul_sq`,
  `PaperLib.Quiver.LayeredWalk`, `PaperLib.Quiver.LayeredWalk.weight`,
  `PaperLib.Quiver.layeredWalkZeroEquiv`, `PaperLib.Quiver.layeredWalkSuccEquiv`,
  `PaperLib.Quiver.instFintypeLayeredWalk`, `PaperLib.Quiver.layerTransferProd`,
  `PaperLib.Quiver.layerTransferProd_apply`, `PaperLib.Quiver.trace_layerTransferProd_submatrix`,
  `PaperLib.Quiver.trace_layerTransferProd_of_eq`, `PaperLib.Quiver.layerTransferProd_two`,
  `PaperLib.Quiver.layerTransferProd_three`.
- **Multigraph adjacency matrices and walk counting (`PaperLib.Graph`)**:
  `PaperLib.Graph.adjMatrix`, `PaperLib.Graph.adjMatrix_def`, `PaperLib.Graph.adjMatrix_apply`,
  `PaperLib.Graph.transpose_adjMatrix`, `PaperLib.Graph.isSymm_adjMatrix`,
  `PaperLib.Graph.adjMatrix_eq_transferMatrix`,
  `PaperLib.Graph.Simple.adjMatrix_eq_toSimpleGraph_adjMatrix`,
  `PaperLib.Graph.walkLengthEquivBidirected`,
  `PaperLib.Graph.WalkMatrix.instFintypeSubtypeWalkLength`,
  `PaperLib.Graph.card_subtype_walkLength_eq_bidirected`,
  `PaperLib.Graph.adjMatrix_pow_apply_eq_card_walk`,
  `PaperLib.Graph.trace_adjMatrix_pow_eq_card_closedWalk`,
  `PaperLib.Graph.trace_adjMatrix_pow_eq_card_sigma_closedWalk`.
-/

public section

open scoped Matrix

universe u v w

/-! ### 1. Weighted Quiver Transfer Matrices and Path-Length Sums -/

namespace PaperLib.Quiver

open _root_.Quiver (Path)

section PathWeightConst

variable {V : Type*} [_root_.Quiver V]

/-- A constant multiplicative weight `c` assigns weight `c ^ p.length` to any quiver path `p`. -/
theorem Path.weight_const {R : Type*} [Monoid R] (c : R) {a b : V} (p : _root_.Quiver.Path a b) :
    p.weight (fun _ ↦ c) = c ^ p.length := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih, pow_succ]

end PathWeightConst

section TransferMatrix

variable {V : Type*} [_root_.Quiver V] [∀ u v : V, Fintype (u ⟶ v)]

/-- The weighted transfer matrix of a locally finite quiver `V` with arrow weights `w` valued in an
additive commutative monoid `R`: the `(u, v)`-entry sums `w e` over all arrows `e : u ⟶ v`. -/
def transferMatrix {R : Type*} [AddCommMonoid R] (w : ∀ {u v : V}, (u ⟶ v) → R) :
    Matrix V V R :=
  Matrix.of fun u v ↦ ∑ e : u ⟶ v, w e

/-- Definitional unfolding of `PaperLib.Quiver.transferMatrix`. -/
theorem transferMatrix_def {R : Type*} [AddCommMonoid R] (w : ∀ {u v : V}, (u ⟶ v) → R) :
    transferMatrix w = Matrix.of fun u v ↦ ∑ e : u ⟶ v, w e := by rfl

/-- Entrywise evaluation of `PaperLib.Quiver.transferMatrix`. -/
@[simp, grind =]
theorem transferMatrix_apply {R : Type*} [AddCommMonoid R] (w : ∀ {u v : V}, (u ⟶ v) → R)
    (u v : V) :
    transferMatrix w u v = ∑ e : u ⟶ v, w e := by rfl

/-- The transfer matrix of the zero arrow weight vanishes. -/
@[simp]
theorem transferMatrix_zero {R : Type*} [AddCommMonoid R] :
    transferMatrix (V := V) (fun {_ _} _ ↦ (0 : R)) = 0 := by
  ext u v
  simp

/-- The transfer matrix is additive in the arrow weight function. -/
theorem transferMatrix_add {R : Type*} [AddCommMonoid R] (w₁ w₂ : ∀ {u v : V}, (u ⟶ v) → R) :
    transferMatrix (fun {u v} e ↦ w₁ (u := u) (v := v) e + w₂ e) =
      transferMatrix w₁ + transferMatrix w₂ := by
  ext u v
  simp [Finset.sum_add_distrib]

/-- Scaling arrow weights by a scalar scales the transfer matrix. -/
theorem transferMatrix_smul {M R : Type*} [Monoid M] [AddCommMonoid R] [DistribMulAction M R]
    (c : M) (w : ∀ {u v : V}, (u ⟶ v) → R) :
    transferMatrix (fun {u v} e ↦ c • w (u := u) (v := v) e) = c • transferMatrix w := by
  ext u v
  simp [Finset.smul_sum]

/-- Applying an additive monoid homomorphism entrywise to `transferMatrix w` maps the arrow
weights along that homomorphism. -/
theorem map_transferMatrix {R S : Type*} [AddCommMonoid R] [AddCommMonoid S] (f : R →+ S)
    (w : ∀ {u v : V}, (u ⟶ v) → R) :
    (transferMatrix w).map f = transferMatrix (fun {u v} e ↦ f (w (u := u) (v := v) e)) := by
  ext u v
  simp [map_sum]

/-- Matrix-vector multiplication by `transferMatrix w` sums weighted outgoing neighbor values. -/
theorem transferMatrix_mulVec_apply [Fintype V] {R : Type*} [NonUnitalNonAssocSemiring R]
    (w : ∀ {u v : V}, (u ⟶ v) → R) (x : V → R) (u : V) :
    (transferMatrix w *ᵥ x) u = ∑ v : V, ∑ e : u ⟶ v, w e * x v := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_mul]

end TransferMatrix

section PathLengthFinset

/-- The embedding `e ↦ q.cons e` appending an arrow onto a fixed prefix path `q`. -/
def consHomEmbedding {V : Type*} [_root_.Quiver V] {u x v : V} (q : Path u x) :
    (x ⟶ v) ↪ Path u v where
  toFun e := q.cons e
  inj' _ _ heq := eq_of_heq (Path.hom_heq_of_cons_eq_cons heq)

/-- Evaluation of `PaperLib.Quiver.consHomEmbedding`. -/
@[simp]
theorem consHomEmbedding_apply {V : Type*} [_root_.Quiver V] {u x v : V} (q : Path u x)
    (e : x ⟶ v) :
    consHomEmbedding q e = q.cons e := by rfl

/-- Distinct prefix paths `q₁ ≠ q₂` yield disjoint arrow-extension images under
`consHomEmbedding`. -/
theorem pairwiseDisjoint_consHomEmbedding {V : Type*} [_root_.Quiver V]
    [∀ u v : V, Fintype (u ⟶ v)] {u x v : V} (s : Finset (Path u x)) :
    (s : Set (Path u x)).PairwiseDisjoint
      fun q ↦ (Finset.univ : Finset (x ⟶ v)).map (consHomEmbedding q) :=
  fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ by
    obtain ⟨_, -, he₁⟩ := Finset.mem_map.mp hp₁
    obtain ⟨_, -, he₂⟩ := Finset.mem_map.mp hp₂
    exact hne (eq_of_heq (Path.heq_of_cons_eq_cons (he₁.trans he₂.symm)))

/-- Distinct intermediate vertices `x₁ ≠ x₂` yield disjoint length-`(ℓ + 1)` path extension
images. -/
theorem pairwiseDisjoint_finsetPathLengthStep {V : Type*} [Fintype V] [_root_.Quiver V]
    [∀ u v : V, Fintype (u ⟶ v)] {u v : V} (prev : ∀ x : V, Finset (Path u x)) :
    ((Finset.univ : Finset V) : Set V).PairwiseDisjoint
      fun x : V ↦ (prev x).disjiUnion
        (fun q : Path u x ↦ (Finset.univ : Finset (x ⟶ v)).map (consHomEmbedding q))
        (pairwiseDisjoint_consHomEmbedding (prev x)) :=
  fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ by
    obtain ⟨_, -, hq₁⟩ := Finset.mem_disjiUnion.mp hp₁
    obtain ⟨_, -, he₁⟩ := Finset.mem_map.mp hq₁
    obtain ⟨_, -, hq₂⟩ := Finset.mem_disjiUnion.mp hp₂
    obtain ⟨_, -, he₂⟩ := Finset.mem_map.mp hq₂
    exact hne (Path.obj_eq_of_cons_eq_cons (he₁.trans he₂.symm))

variable {V : Type*} [Fintype V] [DecidableEq V] [_root_.Quiver V] [∀ u v : V, Fintype (u ⟶ v)]

/-- The finite set of directed paths of exact length `ℓ` from `u` to `v` in a finite quiver `V`.
Constructed via `Finset.disjiUnion` so no decidable equality on arrow types is required. -/
def finsetPathLength : ℕ → ∀ u v : V, Finset (Path u v)
  | 0, u, v => if h : u = v then by subst u; exact {Path.nil} else ∅
  | ℓ + 1, u, v =>
    Finset.univ.disjiUnion
      (fun x : V ↦ (finsetPathLength ℓ u x).disjiUnion
        (fun q : Path u x ↦ (Finset.univ : Finset (x ⟶ v)).map (consHomEmbedding q))
        (pairwiseDisjoint_consHomEmbedding (finsetPathLength ℓ u x)))
      (pairwiseDisjoint_finsetPathLengthStep (finsetPathLength ℓ u))

/-- Zero-length path finset formula for arbitrary endpoints. -/
theorem finsetPathLength_zero (u v : V) :
    finsetPathLength 0 u v = if h : u = v then by subst u; exact {Path.nil} else ∅ := by rfl

/-- The unique length-`0` path from `u` to itself is `Path.nil`. -/
@[simp]
theorem finsetPathLength_zero_self (u : V) : finsetPathLength 0 u u = {Path.nil} := by
  simp [finsetPathLength_zero]

/-- There are no length-`0` paths between distinct vertices. -/
@[simp]
theorem finsetPathLength_zero_of_ne {u v : V} (h : u ≠ v) : finsetPathLength 0 u v = ∅ := by
  simp [finsetPathLength_zero, h]

/-- Recursive disjoint-union decomposition of `finsetPathLength (ℓ + 1) u v`. -/
theorem finsetPathLength_succ (ℓ : ℕ) (u v : V) :
    finsetPathLength (ℓ + 1) u v =
      Finset.univ.disjiUnion
        (fun x : V ↦ (finsetPathLength ℓ u x).disjiUnion
          (fun q : Path u x ↦ (Finset.univ : Finset (x ⟶ v)).map (consHomEmbedding q))
          (pairwiseDisjoint_consHomEmbedding (finsetPathLength ℓ u x)))
        (pairwiseDisjoint_finsetPathLengthStep (finsetPathLength ℓ u)) := by rfl

/-- Membership characterization for `finsetPathLength (ℓ + 1) u v`. -/
theorem mem_finsetPathLength_succ {ℓ : ℕ} {u v : V} {p : Path u v} :
    p ∈ finsetPathLength (ℓ + 1) u v ↔
      ∃ (x : V) (q : Path u x) (e : x ⟶ v), q ∈ finsetPathLength ℓ u x ∧ p = q.cons e := by
  rw [finsetPathLength_succ, Finset.mem_disjiUnion]
  constructor
  · rintro ⟨x, -, hx⟩
    rw [Finset.mem_disjiUnion] at hx
    obtain ⟨q, hq, hq'⟩ := hx
    rw [Finset.mem_map] at hq'
    obtain ⟨e, -, rfl⟩ := hq'
    exact ⟨x, q, e, hq, rfl⟩
  · rintro ⟨x, q, e, hq, rfl⟩
    refine ⟨x, Finset.mem_univ x, ?_⟩
    rw [Finset.mem_disjiUnion]
    refine ⟨q, hq, ?_⟩
    rw [Finset.mem_map]
    exact ⟨e, Finset.mem_univ e, rfl⟩

/-- A path `p : Quiver.Path u v` belongs to `finsetPathLength ℓ u v` iff `p.length = ℓ`. -/
@[simp, grind =]
theorem mem_finsetPathLength_iff {ℓ : ℕ} {u v : V} {p : Path u v} :
    p ∈ finsetPathLength ℓ u v ↔ p.length = ℓ := by
  induction ℓ generalizing v with
  | zero =>
    by_cases h : u = v
    · subst h
      cases p with
      | nil => simp
      | cons q e => simp
    · constructor
      · intro hp
        simp [h] at hp
      · intro hp
        exact absurd (Path.eq_of_length_zero p hp) h
  | succ ℓ ih =>
    rw [mem_finsetPathLength_succ]
    constructor
    · rintro ⟨x, q, e, hq, rfl⟩
      simp [ih.mp hq]
    · intro hp
      cases p with
      | nil => simp at hp
      | @cons x _ q e =>
        exact ⟨x, q, e, ih.mpr (Nat.succ.inj hp), rfl⟩

/-- The coercion of `finsetPathLength ℓ u v` to `Set (Path u v)` is `{p : Path u v | p.length = ℓ}`.
-/
theorem coe_finsetPathLength_eq (ℓ : ℕ) (u v : V) :
    (finsetPathLength ℓ u v : Set (Path u v)) = {p : Path u v | p.length = ℓ} :=
  Set.ext fun _ ↦ mem_finsetPathLength_iff

/-- Decomposition of sums over `finsetPathLength (ℓ + 1) u v` by penultimate vertex, prefix path,
and final arrow. -/
theorem sum_finsetPathLength_succ {R : Type*} [AddCommMonoid R] (ℓ : ℕ) (u v : V)
    (f : Path u v → R) :
    ∑ p ∈ finsetPathLength (ℓ + 1) u v, f p =
      ∑ x : V, ∑ p ∈ finsetPathLength ℓ u x, ∑ e : x ⟶ v, f (p.cons e) := by
  rw [finsetPathLength_succ, Finset.sum_disjiUnion]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_disjiUnion]
  simp only [Finset.sum_map, consHomEmbedding_apply]

namespace WalkMatrix

/-- Scoped `Fintype` instance for `{p : Quiver.Path u v // p.length = ℓ}` in a finite quiver. -/
scoped instance instFintypeSubtypePathLength (u v : V) (ℓ : ℕ) :
    Fintype {p : Path u v // p.length = ℓ} :=
  Fintype.subtype (finsetPathLength ℓ u v) fun _ ↦ mem_finsetPathLength_iff

end WalkMatrix

open scoped WalkMatrix

/-- Summation over `{p : Quiver.Path u v // p.length = ℓ}` agrees with summation over
`finsetPathLength ℓ u v`. -/
theorem sum_subtype_pathLength_eq {R : Type*} [AddCommMonoid R] (ℓ : ℕ) (u v : V)
    (f : Path u v → R) :
    (∑ p : {p : Path u v // p.length = ℓ}, f p.1) = ∑ p ∈ finsetPathLength ℓ u v, f p :=
  (Finset.sum_subtype (finsetPathLength ℓ u v) (fun _ ↦ mem_finsetPathLength_iff) f).symm

/-- The cardinality of `{p : Quiver.Path u v // p.length = ℓ}` equals
`(finsetPathLength ℓ u v).card`. -/
theorem card_subtype_pathLength_eq (ℓ : ℕ) (u v : V) :
    Fintype.card {p : Path u v // p.length = ℓ} = (finsetPathLength ℓ u v).card := by
  rw [Fintype.card_eq_sum_ones, sum_subtype_pathLength_eq ℓ u v (fun _ ↦ 1),
    Finset.card_eq_sum_ones]

/-- Recursive formula for the number of paths of length `ℓ + 1` from `u` to `v`. -/
theorem card_subtype_pathLength_succ (ℓ : ℕ) (u v : V) :
    Fintype.card {p : Path u v // p.length = ℓ + 1} =
      ∑ x : V, Fintype.card {p : Path u x // p.length = ℓ} * Fintype.card (x ⟶ v) := by
  rw [card_subtype_pathLength_eq, finsetPathLength_succ, Finset.card_disjiUnion]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.card_disjiUnion]
  simp [card_subtype_pathLength_eq]

end PathLengthFinset

section TransferMatrixPowers

open scoped WalkMatrix

variable {V : Type*} [Fintype V] [DecidableEq V] [_root_.Quiver V] [∀ u v : V, Fintype (u ⟶ v)]

/-- **Weighted Transfer-Matrix Power Theorem**: for any semiring `R`, arrow weight `w`, and
length `ℓ`, the `(u, v)`-entry of `(transferMatrix w) ^ ℓ` equals the sum of path weights over all
length-`ℓ` paths from `u` to `v`. -/
theorem transferMatrix_pow_apply {R : Type*} [Semiring R] (w : ∀ {u v : V}, (u ⟶ v) → R)
    (ℓ : ℕ) (u v : V) :
    (transferMatrix w ^ ℓ) u v = ∑ p : {p : Path u v // p.length = ℓ}, p.1.weight w := by
  rw [sum_subtype_pathLength_eq]
  induction ℓ generalizing u v with
  | zero =>
    by_cases h : u = v
    · subst h
      simp
    · simp [Matrix.one_apply_ne h, finsetPathLength_zero_of_ne h]
  | succ ℓ ih =>
    rw [pow_succ, Matrix.mul_apply, sum_finsetPathLength_succ]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ih u x, transferMatrix_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    simp only [Path.weight_cons]

/-- **Weighted Transfer-Matrix Trace Theorem**: the trace of `(transferMatrix w) ^ ℓ` equals the
sum of weights of all closed paths of length `ℓ` across all base vertices. -/
theorem trace_transferMatrix_pow {R : Type*} [Semiring R] (w : ∀ {u v : V}, (u ⟶ v) → R)
    (ℓ : ℕ) :
    Matrix.trace (transferMatrix w ^ ℓ) =
      ∑ u : V, ∑ p : {p : Path u u // p.length = ℓ}, p.1.weight w := by
  simp only [Matrix.trace, Matrix.diag_apply, transferMatrix_pow_apply]

/-- With constant weight `1`, the `(u, v)`-entry of `(transferMatrix (fun _ ↦ 1)) ^ ℓ` counts
directed paths of length `ℓ` from `u` to `v`. -/
theorem transferMatrix_const_one_pow_apply {R : Type*} [Semiring R] (ℓ : ℕ) (u v : V) :
    (transferMatrix (V := V) (fun {_ _} _ ↦ (1 : R)) ^ ℓ) u v =
      (Fintype.card {p : Path u v // p.length = ℓ} : R) := by
  rw [transferMatrix_pow_apply]
  simp [PaperLib.Quiver.Path.weight_const]

/-- With constant weight `1`, the trace of `(transferMatrix (fun _ ↦ 1)) ^ ℓ` counts closed
directed paths of length `ℓ`. -/
theorem trace_transferMatrix_const_one_pow {R : Type*} [Semiring R] (ℓ : ℕ) :
    Matrix.trace (transferMatrix (V := V) (fun {_ _} _ ↦ (1 : R)) ^ ℓ) =
      ∑ u : V, (Fintype.card {p : Path u u // p.length = ℓ} : R) := by
  simp only [Matrix.trace, Matrix.diag_apply, transferMatrix_const_one_pow_apply]

end TransferMatrixPowers

/-! ### 2. Heterogeneous and Layered Step Transfer Matrices -/

section StepTransferMatrix

/-- The heterogeneous step transfer matrix between vertex layers `α` and `β` along a transition
family `Q : α → β → Type*` with weights `w`. -/
def stepTransferMatrix {α β : Type*} (Q : α → β → Type*) [∀ a b, Fintype (Q a b)]
    {R : Type*} [AddCommMonoid R] (w : ∀ {a b}, Q a b → R) : Matrix α β R :=
  Matrix.of fun a b ↦ ∑ e : Q a b, w e

/-- Definitional unfolding of `PaperLib.Quiver.stepTransferMatrix`. -/
theorem stepTransferMatrix_def {α β : Type*} (Q : α → β → Type*) [∀ a b, Fintype (Q a b)]
    {R : Type*} [AddCommMonoid R] (w : ∀ {a b}, Q a b → R) :
    stepTransferMatrix Q w = Matrix.of fun a b ↦ ∑ e : Q a b, w e := by rfl

/-- Entrywise evaluation of `PaperLib.Quiver.stepTransferMatrix`. -/
@[simp, grind =]
theorem stepTransferMatrix_apply {α β : Type*} (Q : α → β → Type*) [∀ a b, Fintype (Q a b)]
    {R : Type*} [AddCommMonoid R] (w : ∀ {a b}, Q a b → R) (a : α) (b : β) :
    stepTransferMatrix Q w a b = ∑ e : Q a b, w e := by rfl

/-- Homogeneous `PaperLib.Quiver.transferMatrix` coincides with `PaperLib.Quiver.stepTransferMatrix`
on `(· ⟶ ·)`. -/
theorem transferMatrix_eq_stepTransferMatrix {V : Type*} [_root_.Quiver V]
    [∀ u v : V, Fintype (u ⟶ v)] {R : Type*} [AddCommMonoid R] (w : ∀ {u v : V}, (u ⟶ v) → R) :
    transferMatrix w = stepTransferMatrix (fun u v : V ↦ (u ⟶ v)) w := by rfl

/-- Two-step composite arrow type `Σ b : β, Q₁ a b × Q₂ b c` for layered transitions
`α → β → γ`. -/
abbrev TwoStepHom {α β γ : Type*} (Q₁ : α → β → Type*) (Q₂ : β → γ → Type*)
    (a : α) (c : γ) : Type _ :=
  Σ b : β, Q₁ a b × Q₂ b c

/-- Three-step composite arrow type `Σ (b : β) (c : γ), Q₁ a b × Q₂ b c × Q₃ c d` for layered
transitions `α → β → γ → δ`. -/
abbrev ThreeStepHom {α β γ δ : Type*} (Q₁ : α → β → Type*) (Q₂ : β → γ → Type*)
    (Q₃ : γ → δ → Type*) (a : α) (d : δ) : Type _ :=
  Σ (b : β) (c : γ), Q₁ a b × Q₂ b c × Q₃ c d

section TwoStepAndThreeStep

variable {α β γ δ R : Type*} [Semiring R]

/-- The product of two step transfer matrices is the step transfer matrix of `TwoStepHom`. -/
theorem stepTransferMatrix_mul_eq_stepTransferMatrix [Fintype β]
    (Q₁ : α → β → Type*) (Q₂ : β → γ → Type*) [∀ a b, Fintype (Q₁ a b)] [∀ b c, Fintype (Q₂ b c)]
    (w₁ : ∀ {a b}, Q₁ a b → R) (w₂ : ∀ {b c}, Q₂ b c → R) :
    stepTransferMatrix Q₁ w₁ * stepTransferMatrix Q₂ w₂ =
      stepTransferMatrix (TwoStepHom Q₁ Q₂) (fun p ↦ w₁ p.2.1 * w₂ p.2.2) := by
  ext a c
  rw [Matrix.mul_apply, stepTransferMatrix_apply]
  simp only [stepTransferMatrix_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
  rw [Finset.mul_sum]

/-- Entry `(a, c)` of `stepTransferMatrix Q₁ w₁ * stepTransferMatrix Q₂ w₂` sums weights over
all `2`-step layered walks from `a` to `c`. -/
theorem stepTransferMatrix_mul_apply [Fintype β]
    (Q₁ : α → β → Type*) (Q₂ : β → γ → Type*) [∀ a b, Fintype (Q₁ a b)] [∀ b c, Fintype (Q₂ b c)]
    (w₁ : ∀ {a b}, Q₁ a b → R) (w₂ : ∀ {b c}, Q₂ b c → R) (a : α) (c : γ) :
    (stepTransferMatrix Q₁ w₁ * stepTransferMatrix Q₂ w₂) a c =
      ∑ p : Σ b : β, Q₁ a b × Q₂ b c, w₁ p.2.1 * w₂ p.2.2 := by
  rw [stepTransferMatrix_mul_eq_stepTransferMatrix, stepTransferMatrix_apply]

/-- Nested-sum form of `stepTransferMatrix_mul_apply`. -/
theorem stepTransferMatrix_mul_apply_sum [Fintype β]
    (Q₁ : α → β → Type*) (Q₂ : β → γ → Type*) [∀ a b, Fintype (Q₁ a b)] [∀ b c, Fintype (Q₂ b c)]
    (w₁ : ∀ {a b}, Q₁ a b → R) (w₂ : ∀ {b c}, Q₂ b c → R) (a : α) (c : γ) :
    (stepTransferMatrix Q₁ w₁ * stepTransferMatrix Q₂ w₂) a c =
      ∑ b : β, ∑ e₁ : Q₁ a b, ∑ e₂ : Q₂ b c, w₁ e₁ * w₂ e₂ := by
  rw [stepTransferMatrix_mul_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_prod_type]

/-- Closed `2`-step layered walk trace formula for `Matrix.trace (A * B)`. -/
theorem trace_stepTransferMatrix_mul [Fintype α] [Fintype β]
    (Q₁ : α → β → Type*) (Q₂ : β → α → Type*) [∀ a b, Fintype (Q₁ a b)] [∀ b a, Fintype (Q₂ b a)]
    (w₁ : ∀ {a b}, Q₁ a b → R) (w₂ : ∀ {b a}, Q₂ b a → R) :
    Matrix.trace (stepTransferMatrix Q₁ w₁ * stepTransferMatrix Q₂ w₂) =
      ∑ a : α, ∑ b : β, ∑ e₁ : Q₁ a b, ∑ e₂ : Q₂ b a, w₁ e₁ * w₂ e₂ := by
  simp only [Matrix.trace, Matrix.diag_apply, stepTransferMatrix_mul_apply_sum]

/-- The product of three step transfer matrices is the step transfer matrix of `ThreeStepHom`. -/
theorem stepTransferMatrix_mul_mul_eq_stepTransferMatrix [Fintype β] [Fintype γ]
    (Q₁ : α → β → Type*) (Q₂ : β → γ → Type*) (Q₃ : γ → δ → Type*)
    [∀ a b, Fintype (Q₁ a b)] [∀ b c, Fintype (Q₂ b c)] [∀ c d, Fintype (Q₃ c d)]
    (w₁ : ∀ {a b}, Q₁ a b → R) (w₂ : ∀ {b c}, Q₂ b c → R) (w₃ : ∀ {c d}, Q₃ c d → R) :
    stepTransferMatrix Q₁ w₁ * stepTransferMatrix Q₂ w₂ * stepTransferMatrix Q₃ w₃ =
      stepTransferMatrix (ThreeStepHom Q₁ Q₂ Q₃) (fun p ↦ w₁ p.2.2.1 * w₂ p.2.2.2.1 * w₃ p.2.2.2.2)
    := by
  ext a d
  rw [Matrix.mul_apply, stepTransferMatrix_apply]
  simp only [stepTransferMatrix_mul_apply_sum, stepTransferMatrix_apply, Fintype.sum_sigma,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp_rw [Finset.sum_mul, Finset.mul_sum]

/-- Entry `(a, d)` of `stepTransferMatrix Q₁ w₁ * stepTransferMatrix Q₂ w₂ *
stepTransferMatrix Q₃ w₃` sums weights over all `3`-step layered walks from `a` to `d`. -/
theorem stepTransferMatrix_mul_mul_apply [Fintype β] [Fintype γ]
    (Q₁ : α → β → Type*) (Q₂ : β → γ → Type*) (Q₃ : γ → δ → Type*)
    [∀ a b, Fintype (Q₁ a b)] [∀ b c, Fintype (Q₂ b c)] [∀ c d, Fintype (Q₃ c d)]
    (w₁ : ∀ {a b}, Q₁ a b → R) (w₂ : ∀ {b c}, Q₂ b c → R) (w₃ : ∀ {c d}, Q₃ c d → R)
    (a : α) (d : δ) :
    (stepTransferMatrix Q₁ w₁ * stepTransferMatrix Q₂ w₂ * stepTransferMatrix Q₃ w₃) a d =
      ∑ b : β, ∑ c : γ, ∑ e₁ : Q₁ a b, ∑ e₂ : Q₂ b c, ∑ e₃ : Q₃ c d,
        w₁ e₁ * w₂ e₂ * w₃ e₃ := by
  rw [stepTransferMatrix_mul_mul_eq_stepTransferMatrix, stepTransferMatrix_apply]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]

/-- Closed `3`-step layered walk trace formula for `Matrix.trace (A * B * C)`. -/
theorem trace_stepTransferMatrix_mul_mul [Fintype α] [Fintype β] [Fintype γ]
    (Q₁ : α → β → Type*) (Q₂ : β → γ → Type*) (Q₃ : γ → α → Type*)
    [∀ a b, Fintype (Q₁ a b)] [∀ b c, Fintype (Q₂ b c)] [∀ c a, Fintype (Q₃ c a)]
    (w₁ : ∀ {a b}, Q₁ a b → R) (w₂ : ∀ {b c}, Q₂ b c → R) (w₃ : ∀ {c a}, Q₃ c a → R) :
    Matrix.trace (stepTransferMatrix Q₁ w₁ * stepTransferMatrix Q₂ w₂ * stepTransferMatrix Q₃ w₃) =
      ∑ a : α, ∑ b : β, ∑ c : γ, ∑ e₁ : Q₁ a b, ∑ e₂ : Q₂ b c, ∑ e₃ : Q₃ c a,
        w₁ e₁ * w₂ e₂ * w₃ e₃ := by
  simp only [Matrix.trace, Matrix.diag_apply, stepTransferMatrix_mul_mul_apply]

/-- Finite type structure on length-`m` directed walks along an explicit arrow family `Q`. -/
@[instance_reducible] def fintypeSubtypeArrowWalkLength {V : Type*} [Fintype V] [DecidableEq V]
    (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] (u v : V) (m : ℕ) :
    Fintype {p : TauCeti.ArrowWalk Q u v // p.length = m} :=
  @WalkMatrix.instFintypeSubtypePathLength V _ _ ⟨Q⟩ _ u v m

/-- Entries of `((stepTransferMatrix Q₁ w₁ * stepTransferMatrix Q₂ w₂) ^ m)` sum weights of
length-`m` paths of `2`-step alternating transitions. -/
theorem stepTransferMatrix_mul_pow_apply [Fintype α] [DecidableEq α] [Fintype β]
    (Q₁ : α → β → Type*) (Q₂ : β → α → Type*) [∀ a b, Fintype (Q₁ a b)] [∀ b a, Fintype (Q₂ b a)]
    (w₁ : ∀ {a b}, Q₁ a b → R) (w₂ : ∀ {b a}, Q₂ b a → R) (m : ℕ) (a a' : α) :
    ((stepTransferMatrix Q₁ w₁ * stepTransferMatrix Q₂ w₂) ^ m) a a' =
      ∑ p ∈ @Finset.univ _ (fintypeSubtypeArrowWalkLength (TwoStepHom Q₁ Q₂) a a' m),
        @Path.weight α ⟨TwoStepHom Q₁ Q₂⟩ R _ (fun q ↦ w₁ q.2.1 * w₂ q.2.2) a a' p.1 := by
  have htr :
      stepTransferMatrix (TwoStepHom Q₁ Q₂) (fun q ↦ w₁ q.2.1 * w₂ q.2.2) =
        @transferMatrix α ⟨TwoStepHom Q₁ Q₂⟩
          (fun u v ↦ (inferInstance : Fintype (TwoStepHom Q₁ Q₂ u v))) R _
          (fun q ↦ w₁ q.2.1 * w₂ q.2.2) := by
    ext u v
    simp only [stepTransferMatrix_apply, transferMatrix_apply]
  rw [stepTransferMatrix_mul_eq_stepTransferMatrix, htr]
  exact @transferMatrix_pow_apply α _ _ ⟨TwoStepHom Q₁ Q₂⟩
    (fun u v ↦ (inferInstance : Fintype (TwoStepHom Q₁ Q₂ u v))) R _
    (fun q ↦ w₁ q.2.1 * w₂ q.2.2) m a a'

/-- Trace of `(stepTransferMatrix Q₁ w₁ * stepTransferMatrix Q₂ w₂) ^ m` as a sum over closed
`m`-fold `2`-step alternating walks. -/
theorem trace_stepTransferMatrix_mul_pow [Fintype α] [DecidableEq α] [Fintype β]
    (Q₁ : α → β → Type*) (Q₂ : β → α → Type*) [∀ a b, Fintype (Q₁ a b)] [∀ b a, Fintype (Q₂ b a)]
    (w₁ : ∀ {a b}, Q₁ a b → R) (w₂ : ∀ {b a}, Q₂ b a → R) (m : ℕ) :
    Matrix.trace ((stepTransferMatrix Q₁ w₁ * stepTransferMatrix Q₂ w₂) ^ m) =
      ∑ a : α, ∑ p ∈ @Finset.univ _ (fintypeSubtypeArrowWalkLength (TwoStepHom Q₁ Q₂) a a m),
        @Path.weight α ⟨TwoStepHom Q₁ Q₂⟩ R _ (fun q ↦ w₁ q.2.1 * w₂ q.2.2) a a p.1 := by
  simp only [Matrix.trace, Matrix.diag_apply, stepTransferMatrix_mul_pow_apply]

/-- Expanded trace formula for `Matrix.trace ((A * B) ^ 2)` summing over all closed `4`-step
alternating cycles `a₁ → b₁ → a₂ → b₂ → a₁`. -/
theorem trace_stepTransferMatrix_mul_sq [Fintype α] [DecidableEq α] [Fintype β]
    (Q₁ : α → β → Type*) (Q₂ : β → α → Type*) [∀ a b, Fintype (Q₁ a b)] [∀ b a, Fintype (Q₂ b a)]
    (w₁ : ∀ {a b}, Q₁ a b → R) (w₂ : ∀ {b a}, Q₂ b a → R) :
    Matrix.trace ((stepTransferMatrix Q₁ w₁ * stepTransferMatrix Q₂ w₂) ^ 2) =
      ∑ a₁ : α, ∑ b₁ : β, ∑ a₂ : α, ∑ b₂ : β,
        ∑ e₁ : Q₁ a₁ b₁, ∑ e₂ : Q₂ b₁ a₂, ∑ e₃ : Q₁ a₂ b₂, ∑ e₄ : Q₂ b₂ a₁,
          (w₁ e₁ * w₂ e₂) * (w₁ e₃ * w₂ e₄) := by
  rw [sq, Matrix.trace]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  simp_rw [stepTransferMatrix_mul_apply_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
  trans ∑ e₁ : Q₁ a₁ b₁, ∑ b₂ : β, ∑ e₂ : Q₂ b₁ a₂,
      ∑ e₃ : Q₁ a₂ b₂, ∑ e₄ : Q₂ b₂ a₁, (w₁ e₁ * w₂ e₂) * (w₁ e₃ * w₂ e₄)
  · refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]

/-- Entries of
`((stepTransferMatrix Q₁ w₁ * stepTransferMatrix Q₂ w₂ * stepTransferMatrix Q₃ w₃) ^ m)` sum weights
of length-`m` paths of `3`-step cyclic layered transitions. -/
theorem stepTransferMatrix_mul_mul_pow_apply [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ]
    (Q₁ : α → β → Type*) (Q₂ : β → γ → Type*) (Q₃ : γ → α → Type*)
    [∀ a b, Fintype (Q₁ a b)] [∀ b c, Fintype (Q₂ b c)] [∀ c a, Fintype (Q₃ c a)]
    (w₁ : ∀ {a b}, Q₁ a b → R) (w₂ : ∀ {b c}, Q₂ b c → R) (w₃ : ∀ {c a}, Q₃ c a → R)
    (m : ℕ) (a a' : α) :
    ((stepTransferMatrix Q₁ w₁ * stepTransferMatrix Q₂ w₂ * stepTransferMatrix Q₃ w₃) ^ m) a a' =
      ∑ p ∈ @Finset.univ _ (fintypeSubtypeArrowWalkLength (ThreeStepHom Q₁ Q₂ Q₃) a a' m),
        @Path.weight α ⟨ThreeStepHom Q₁ Q₂ Q₃⟩ R _
          (fun q ↦ w₁ q.2.2.1 * w₂ q.2.2.2.1 * w₃ q.2.2.2.2) a a' p.1 := by
  have htr :
      stepTransferMatrix (ThreeStepHom Q₁ Q₂ Q₃)
          (fun q ↦ w₁ q.2.2.1 * w₂ q.2.2.2.1 * w₃ q.2.2.2.2) =
        @transferMatrix α ⟨ThreeStepHom Q₁ Q₂ Q₃⟩
          (fun u v ↦ (inferInstance : Fintype (ThreeStepHom Q₁ Q₂ Q₃ u v))) R _
          (fun q ↦ w₁ q.2.2.1 * w₂ q.2.2.2.1 * w₃ q.2.2.2.2) := by
    ext u v
    simp only [stepTransferMatrix_apply, transferMatrix_apply]
  rw [stepTransferMatrix_mul_mul_eq_stepTransferMatrix, htr]
  exact @transferMatrix_pow_apply α _ _ ⟨ThreeStepHom Q₁ Q₂ Q₃⟩
    (fun u v ↦ (inferInstance : Fintype (ThreeStepHom Q₁ Q₂ Q₃ u v))) R _
    (fun q ↦ w₁ q.2.2.1 * w₂ q.2.2.2.1 * w₃ q.2.2.2.2) m a a'

/-- Trace of `(stepTransferMatrix Q₁ w₁ * stepTransferMatrix Q₂ w₂ * stepTransferMatrix Q₃ w₃) ^ m`
as a sum over closed `m`-fold `3`-step cyclic layered walks. -/
theorem trace_stepTransferMatrix_mul_mul_pow [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ]
    (Q₁ : α → β → Type*) (Q₂ : β → γ → Type*) (Q₃ : γ → α → Type*)
    [∀ a b, Fintype (Q₁ a b)] [∀ b c, Fintype (Q₂ b c)] [∀ c a, Fintype (Q₃ c a)]
    (w₁ : ∀ {a b}, Q₁ a b → R) (w₂ : ∀ {b c}, Q₂ b c → R) (w₃ : ∀ {c a}, Q₃ c a → R) (m : ℕ) :
    Matrix.trace
        ((stepTransferMatrix Q₁ w₁ * stepTransferMatrix Q₂ w₂ * stepTransferMatrix Q₃ w₃) ^ m) =
      ∑ a : α, ∑ p ∈ @Finset.univ _ (fintypeSubtypeArrowWalkLength (ThreeStepHom Q₁ Q₂ Q₃) a a m),
        @Path.weight α ⟨ThreeStepHom Q₁ Q₂ Q₃⟩ R _
          (fun q ↦ w₁ q.2.2.1 * w₂ q.2.2.2.1 * w₃ q.2.2.2.2) a a p.1 := by
  simp only [Matrix.trace, Matrix.diag_apply, stepTransferMatrix_mul_mul_pow_apply]

/-- Expanded trace formula for `Matrix.trace ((A * B * C) ^ 2)` summing over all closed `6`-step
layered cycles `a₁ → b₁ → c₁ → a₂ → b₂ → c₂ → a₁`. -/
theorem trace_stepTransferMatrix_mul_mul_sq [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ]
    (Q₁ : α → β → Type*) (Q₂ : β → γ → Type*) (Q₃ : γ → α → Type*)
    [∀ a b, Fintype (Q₁ a b)] [∀ b c, Fintype (Q₂ b c)] [∀ c a, Fintype (Q₃ c a)]
    (w₁ : ∀ {a b}, Q₁ a b → R) (w₂ : ∀ {b c}, Q₂ b c → R) (w₃ : ∀ {c a}, Q₃ c a → R) :
    Matrix.trace
        ((stepTransferMatrix Q₁ w₁ * stepTransferMatrix Q₂ w₂ * stepTransferMatrix Q₃ w₃) ^ 2) =
      ∑ a₁ : α, ∑ b₁ : β, ∑ c₁ : γ, ∑ a₂ : α, ∑ b₂ : β, ∑ c₂ : γ,
        ∑ e₁ : Q₁ a₁ b₁, ∑ e₂ : Q₂ b₁ c₁, ∑ e₃ : Q₃ c₁ a₂,
        ∑ e₄ : Q₁ a₂ b₂, ∑ e₅ : Q₂ b₂ c₂, ∑ e₆ : Q₃ c₂ a₁,
          (w₁ e₁ * w₂ e₂ * w₃ e₃) * (w₁ e₄ * w₂ e₅ * w₃ e₆) := by
  rw [sq, Matrix.trace]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  simp_rw [stepTransferMatrix_mul_mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
  trans ∑ e₁ : Q₁ a₁ b₁, ∑ e₂ : Q₂ b₁ c₁, ∑ b₂ : β, ∑ c₂ : γ, ∑ e₃ : Q₃ c₁ a₂,
      ∑ e₄ : Q₁ a₂ b₂, ∑ e₅ : Q₂ b₂ c₂, ∑ e₆ : Q₃ c₂ a₁,
        (w₁ e₁ * w₂ e₂ * w₃ e₃) * (w₁ e₄ * w₂ e₅ * w₃ e₆)
  · refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
    rw [Finset.sum_comm]
  · trans ∑ e₁ : Q₁ a₁ b₁, ∑ b₂ : β, ∑ c₂ : γ, ∑ e₂ : Q₂ b₁ c₁, ∑ e₃ : Q₃ c₁ a₂,
        ∑ e₄ : Q₁ a₂ b₂, ∑ e₅ : Q₂ b₂ c₂, ∑ e₆ : Q₃ c₂ a₁,
          (w₁ e₁ * w₂ e₂ * w₃ e₃) * (w₁ e₄ * w₂ e₅ * w₃ e₆)
    · refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
      rw [Finset.sum_comm]

end TwoStepAndThreeStep

section LayeredWalk

/-- A `k`-step layered directed walk from `a : V 0` to `b : V k` along layer vertex types
`V : ℕ → Type u` and transition arrow families `Q : ∀ i, V i → V (i + 1) → Type v`. -/
inductive LayeredWalk (V : ℕ → Type u) (Q : ∀ i, V i → V (i + 1) → Type v) (a : V 0) :
    ∀ k : ℕ, V k → Type (max u v)
  | nil : LayeredWalk V Q a 0 a
  | cons {k : ℕ} {b : V k} {c : V (k + 1)} :
      LayeredWalk V Q a k b → Q k b c → LayeredWalk V Q a (k + 1) c

/-- The multiplicative weight of a `k`-step layered walk along edge weights `w`. -/
def LayeredWalk.weight {V : ℕ → Type u} {Q : ∀ i, V i → V (i + 1) → Type v}
    {R : Type*} [Monoid R] (w : ∀ i {x : V i} {y : V (i + 1)}, Q i x y → R)
    {a : V 0} : ∀ {k : ℕ} {b : V k}, LayeredWalk V Q a k b → R
  | _, _, .nil => 1
  | _, _, .cons p e => p.weight w * w _ e

/-- The empty `0`-step layered walk has weight `1`. -/
@[simp]
theorem LayeredWalk.weight_nil {V : ℕ → Type u} {Q : ∀ i, V i → V (i + 1) → Type v}
    {R : Type*} [Monoid R] (w : ∀ i {x : V i} {y : V (i + 1)}, Q i x y → R) (a : V 0) :
    (LayeredWalk.nil (V := V) (Q := Q) (a := a)).weight w = 1 := by rfl

/-- Appending one layer step multiplies the layered-walk weight on the right by the step weight. -/
@[simp]
theorem LayeredWalk.weight_cons {V : ℕ → Type u} {Q : ∀ i, V i → V (i + 1) → Type v}
    {R : Type*} [Monoid R] (w : ∀ i {x : V i} {y : V (i + 1)}, Q i x y → R)
    {a : V 0} {k : ℕ} {b : V k} {c : V (k + 1)} (p : LayeredWalk V Q a k b) (e : Q k b c) :
    (p.cons e).weight w = p.weight w * w k e := by rfl

/-- Zero-step layered walks from `a` to `b` in `V 0` are equivalent to `PLift (a = b)`. -/
def layeredWalkZeroEquiv (V : ℕ → Type u) (Q : ∀ i, V i → V (i + 1) → Type v) (a b : V 0) :
    LayeredWalk V Q a 0 b ≃ PLift (a = b) where
  toFun | .nil => ⟨rfl⟩
  invFun | ⟨rfl⟩ => .nil
  left_inv | .nil => rfl
  right_inv | ⟨rfl⟩ => rfl

/-- `(k + 1)`-step layered walks from `a` to `c : V (k + 1)` decompose bijectively into a
penultimate vertex `b : V k`, a `k`-step prefix walk, and a final step `Q k b c`. -/
def layeredWalkSuccEquiv (V : ℕ → Type u) (Q : ∀ i, V i → V (i + 1) → Type v)
    (a : V 0) (k : ℕ) (c : V (k + 1)) :
    LayeredWalk V Q a (k + 1) c ≃ Σ b : V k, LayeredWalk V Q a k b × Q k b c where
  toFun | .cons p e => ⟨_, p, e⟩
  invFun | ⟨_, p, e⟩ => .cons p e
  left_inv | .cons _ _ => rfl
  right_inv | ⟨_, _, _⟩ => rfl

/-- Finite layered-walk types have a canonical `Fintype` instance when all layers and transition
hom-types are finite and `V 0` has decidable equality. -/
instance instFintypeLayeredWalk (V : ℕ → Type u) (Q : ∀ i, V i → V (i + 1) → Type v)
    [∀ i, Fintype (V i)] [DecidableEq (V 0)] [∀ i x y, Fintype (Q i x y)]
    (a : V 0) : ∀ (k : ℕ) (b : V k), Fintype (LayeredWalk V Q a k b)
  | 0, b => Fintype.ofEquiv (PLift (a = b)) (layeredWalkZeroEquiv V Q a b).symm
  | k + 1, c =>
    have _ := instFintypeLayeredWalk V Q a k
    Fintype.ofEquiv _ (layeredWalkSuccEquiv V Q a k c).symm

/-- The `k`-step layered transfer-matrix product `A₀ * A₁ * ⋯ * A_{k-1} : Matrix (V 0) (V k) R`.
-/
def layerTransferProd (V : ℕ → Type u) (Q : ∀ i, V i → V (i + 1) → Type v)
    [∀ i, Fintype (V i)] [DecidableEq (V 0)] [∀ i x y, Fintype (Q i x y)]
    {R : Type*} [Semiring R] (w : ∀ i {x : V i} {y : V (i + 1)}, Q i x y → R) :
    ∀ k : ℕ, Matrix (V 0) (V k) R
  | 0 => 1
  | k + 1 => layerTransferProd V Q w k * stepTransferMatrix (Q k) (w k)

/-- Zero-step specialization of `PaperLib.Quiver.layerTransferProd`. -/
@[simp]
theorem layerTransferProd_zero (V : ℕ → Type u) (Q : ∀ i, V i → V (i + 1) → Type v)
    [∀ i, Fintype (V i)] [DecidableEq (V 0)] [∀ i x y, Fintype (Q i x y)]
    {R : Type*} [Semiring R] (w : ∀ i {x : V i} {y : V (i + 1)}, Q i x y → R) :
    layerTransferProd V Q w 0 = 1 := by rfl

/-- Inductive step formula for `PaperLib.Quiver.layerTransferProd`. -/
@[simp]
theorem layerTransferProd_succ (V : ℕ → Type u) (Q : ∀ i, V i → V (i + 1) → Type v)
    [∀ i, Fintype (V i)] [DecidableEq (V 0)] [∀ i x y, Fintype (Q i x y)]
    {R : Type*} [Semiring R] (w : ∀ i {x : V i} {y : V (i + 1)}, Q i x y → R) (k : ℕ) :
    layerTransferProd V Q w (k + 1) =
      layerTransferProd V Q w k * stepTransferMatrix (Q k) (w k) := by rfl

/-- One-step specialization of `layerTransferProd`. -/
theorem layerTransferProd_one (V : ℕ → Type u) (Q : ∀ i, V i → V (i + 1) → Type v)
    [∀ i, Fintype (V i)] [DecidableEq (V 0)] [∀ i x y, Fintype (Q i x y)]
    {R : Type*} [Semiring R] (w : ∀ i {x : V i} {y : V (i + 1)}, Q i x y → R) :
    layerTransferProd V Q w 1 = stepTransferMatrix (Q 0) (w 0) := by
  simp

/-- Two-step specialization of `layerTransferProd`. -/
theorem layerTransferProd_two (V : ℕ → Type u) (Q : ∀ i, V i → V (i + 1) → Type v)
    [∀ i, Fintype (V i)] [DecidableEq (V 0)] [∀ i x y, Fintype (Q i x y)]
    {R : Type*} [Semiring R] (w : ∀ i {x : V i} {y : V (i + 1)}, Q i x y → R) :
    layerTransferProd V Q w 2 =
      stepTransferMatrix (Q 0) (w 0) * stepTransferMatrix (Q 1) (w 1) := by
  simp

/-- Three-step specialization of `layerTransferProd`. -/
theorem layerTransferProd_three (V : ℕ → Type u) (Q : ∀ i, V i → V (i + 1) → Type v)
    [∀ i, Fintype (V i)] [DecidableEq (V 0)] [∀ i x y, Fintype (Q i x y)]
    {R : Type*} [Semiring R] (w : ∀ i {x : V i} {y : V (i + 1)}, Q i x y → R) :
    layerTransferProd V Q w 3 =
      stepTransferMatrix (Q 0) (w 0) * stepTransferMatrix (Q 1) (w 1) *
        stepTransferMatrix (Q 2) (w 2) := by
  simp

/-- **General `k`-Step Layered Transfer-Matrix Theorem**: entry `(a, b)` of `layerTransferProd`
equals the sum of weights of all `k`-step layered walks from `a : V 0` to `b : V k`. -/
theorem layerTransferProd_apply (V : ℕ → Type u) (Q : ∀ i, V i → V (i + 1) → Type v)
    [∀ i, Fintype (V i)] [DecidableEq (V 0)] [∀ i x y, Fintype (Q i x y)]
    {R : Type*} [Semiring R] (w : ∀ i {x : V i} {y : V (i + 1)}, Q i x y → R)
    (k : ℕ) (a : V 0) (b : V k) :
    layerTransferProd V Q w k a b = ∑ p : LayeredWalk V Q a k b, p.weight w := by
  induction k with
  | zero =>
    rw [layerTransferProd_zero]
    rw [← Equiv.sum_comp (layeredWalkZeroEquiv V Q a b).symm]
    by_cases h : a = b
    · subst h
      simp [layeredWalkZeroEquiv]
    · have : IsEmpty (PLift (a = b)) := ⟨fun ⟨heq⟩ ↦ h heq⟩
      simp [Matrix.one_apply_ne h]
  | succ k ih =>
    rw [layerTransferProd_succ, Matrix.mul_apply,
      ← Equiv.sum_comp (layeredWalkSuccEquiv V Q a k b).symm]
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type, layeredWalkSuccEquiv, Equiv.coe_fn_symm_mk,
      LayeredWalk.weight_cons, stepTransferMatrix_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ih x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]

/-- Closed `k`-step layered walk trace formula when `V k` is identified with `V 0` via `e`. -/
theorem trace_layerTransferProd_submatrix (V : ℕ → Type u) (Q : ∀ i, V i → V (i + 1) → Type v)
    [∀ i, Fintype (V i)] [DecidableEq (V 0)] [∀ i x y, Fintype (Q i x y)]
    {R : Type*} [Semiring R] (w : ∀ i {x : V i} {y : V (i + 1)}, Q i x y → R)
    (k : ℕ) (e : V 0 ≃ V k) :
    Matrix.trace ((layerTransferProd V Q w k).submatrix id e) =
      ∑ a : V 0, ∑ p : LayeredWalk V Q a k (e a), p.weight w := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, id_eq,
    layerTransferProd_apply]

/-- Closed `k`-step layered walk trace formula when `V 0 = V k` propositionally. -/
theorem trace_layerTransferProd_of_eq (V : ℕ → Type u) (Q : ∀ i, V i → V (i + 1) → Type v)
    [∀ i, Fintype (V i)] [DecidableEq (V 0)] [∀ i x y, Fintype (Q i x y)]
    {R : Type*} [Semiring R] (w : ∀ i {x : V i} {y : V (i + 1)}, Q i x y → R)
    {k : ℕ} (hk : V 0 = V k) :
    Matrix.trace ((layerTransferProd V Q w k).submatrix id (Equiv.cast hk)) =
      ∑ a : V 0, ∑ p : LayeredWalk V Q a k (cast hk a), p.weight w :=
  trace_layerTransferProd_submatrix V Q w k (Equiv.cast hk)

end LayeredWalk

end StepTransferMatrix

end PaperLib.Quiver

/-! ### 3. Multigraph Adjacency Matrices and Multigraph Walk Counting -/

namespace PaperLib.Graph

open scoped _root_.Graph

section AdjMatrix

variable {α : Type u} {β : Type v}

/-- The adjacency matrix of a multigraph `G : Graph α β` over `R` indexed by actual vertices `V(G)`:
the `(u, v)`-entry counts the number of edges linking `u` and `v` (counting each loop once and
each parallel edge with multiplicity). -/
def adjMatrix (G : _root_.Graph α β) (R : Type*) [AddCommMonoidWithOne R]
    [∀ u v : V(G), Fintype (G.BidirectedHom u v)] : Matrix V(G) V(G) R :=
  Matrix.of fun u v ↦ (Fintype.card (G.BidirectedHom u v) : R)

/-- Definitional unfolding of `PaperLib.Graph.adjMatrix`. -/
theorem adjMatrix_def (G : _root_.Graph α β) (R : Type*) [AddCommMonoidWithOne R]
    [∀ u v : V(G), Fintype (G.BidirectedHom u v)] :
    adjMatrix G R = Matrix.of fun u v ↦ (Fintype.card (G.BidirectedHom u v) : R) := by rfl

/-- Entrywise evaluation of `PaperLib.Graph.adjMatrix`. -/
@[simp, grind =]
theorem adjMatrix_apply (G : _root_.Graph α β) (R : Type*) [AddCommMonoidWithOne R]
    [∀ u v : V(G), Fintype (G.BidirectedHom u v)] (u v : V(G)) :
    adjMatrix G R u v = (Fintype.card (G.BidirectedHom u v) : R) := by rfl

/-- The multigraph adjacency matrix is invariant under transposition. -/
@[simp]
theorem transpose_adjMatrix (G : _root_.Graph α β) (R : Type*) [AddCommMonoidWithOne R]
    [∀ u v : V(G), Fintype (G.BidirectedHom u v)] :
    (adjMatrix G R)ᵀ = adjMatrix G R := by
  ext u v
  simp only [Matrix.transpose_apply, adjMatrix_apply]
  congr 1
  exact Fintype.card_congr
    { toFun := fun e ↦ ⟨e.1, e.2.symm⟩
      invFun := fun e ↦ ⟨e.1, e.2.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The multigraph adjacency matrix is symmetric. -/
theorem isSymm_adjMatrix (G : _root_.Graph α β) (R : Type*) [AddCommMonoidWithOne R]
    [∀ u v : V(G), Fintype (G.BidirectedHom u v)] :
    (adjMatrix G R).IsSymm :=
  transpose_adjMatrix G R

/-- The multigraph adjacency matrix `adjMatrix G R` equals the constant-weight-`1` quiver transfer
matrix of the bidirected arrow family `G.BidirectedHom`. -/
theorem adjMatrix_eq_transferMatrix (G : _root_.Graph α β) (R : Type*) [AddCommMonoidWithOne R]
    [∀ u v : V(G), Fintype (G.BidirectedHom u v)] :
    adjMatrix G R =
      @PaperLib.Quiver.transferMatrix V(G) ⟨G.BidirectedHom⟩ _ R _ (fun {_ _} _ ↦ (1 : R)) := by
  ext u v
  simp only [adjMatrix_apply]
  change _ = ∑ _ : G.BidirectedHom u v, (1 : R)
  simp

/-- For a simple multigraph `G`, `adjMatrix G R` coincides with Mathlib's `SimpleGraph.adjMatrix`
on `G.toSimpleGraph`. -/
theorem Simple.adjMatrix_eq_toSimpleGraph_adjMatrix (G : _root_.Graph α β) [G.Simple]
    (R : Type*) [AddCommMonoidWithOne R] [∀ u v : V(G), Fintype (G.BidirectedHom u v)]
    [DecidableRel G.toSimpleGraph.Adj] :
    adjMatrix G R = G.toSimpleGraph.adjMatrix R := by
  ext u v
  simp only [adjMatrix_apply, SimpleGraph.adjMatrix_apply]
  by_cases hadj : G.toSimpleGraph.Adj u v
  · simp only [hadj, ↓reduceIte]
    obtain ⟨e, he⟩ := (G.toSimpleGraph_adj_iff u v).mp hadj
    have huniq : Fintype.card (G.BidirectedHom u v) = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨e, he⟩, fun f ↦ Subtype.ext (f.2.eq he)⟩
    simp [huniq]
  · simp only [hadj, ↓reduceIte]
    have hempty : IsEmpty (G.BidirectedHom u v) :=
      ⟨fun e ↦ hadj ((G.toSimpleGraph_adj_iff u v).mpr ⟨e.1, e.2⟩)⟩
    simp

end AdjMatrix

section WalkCounting

variable {α : Type u} {β : Type v}

/-- Equivalence between length-`ℓ` multigraph walks in `G` and length-`ℓ` directed paths in the
bidirected arrow family `G.BidirectedHom`, induced by `Graph.Walk.bidirectedEquiv`. -/
def walkLengthEquivBidirected (G : _root_.Graph α β) (u v : V(G)) (ℓ : ℕ) :
    {p : G.Walk u v // p.length = ℓ} ≃
      {q : TauCeti.ArrowWalk G.BidirectedHom u v // q.length = ℓ} where
  toFun p := ⟨_root_.Graph.Walk.bidirectedEquiv G u v p.1, by simp [p.2]⟩
  invFun q := ⟨(_root_.Graph.Walk.bidirectedEquiv G u v).symm q.1, by simp [q.2]⟩
  left_inv p := Subtype.ext ((_root_.Graph.Walk.bidirectedEquiv G u v).left_inv p.1)
  right_inv q := Subtype.ext ((_root_.Graph.Walk.bidirectedEquiv G u v).right_inv q.1)

namespace WalkMatrix

/-- Scoped `Fintype` instance for `{p : G.Walk u v // p.length = ℓ}` obtained via
`Graph.Walk.bidirectedEquiv` and `PaperLib.Quiver.fintypeSubtypeArrowWalkLength`. -/
scoped instance instFintypeSubtypeWalkLength (G : _root_.Graph α β)
    [Fintype V(G)] [DecidableEq V(G)] [∀ u v : V(G), Fintype (G.BidirectedHom u v)]
    (u v : V(G)) (ℓ : ℕ) :
    Fintype {p : G.Walk u v // p.length = ℓ} :=
  @Fintype.ofEquiv _ _ (PaperLib.Quiver.fintypeSubtypeArrowWalkLength G.BidirectedHom u v ℓ)
    (walkLengthEquivBidirected G u v ℓ).symm

end WalkMatrix

open scoped WalkMatrix

/-- Length-`ℓ` walks in `G` between `u, v : V(G)` are equinumerous with length-`ℓ` directed
paths in the bidirected arrow family. -/
theorem card_subtype_walkLength_eq_bidirected (G : _root_.Graph α β) [Fintype V(G)]
    [DecidableEq V(G)] [∀ u v : V(G), Fintype (G.BidirectedHom u v)] (u v : V(G)) (ℓ : ℕ) :
    Fintype.card {p : G.Walk u v // p.length = ℓ} =
      @Fintype.card _ (PaperLib.Quiver.fintypeSubtypeArrowWalkLength G.BidirectedHom u v ℓ) :=
  @Fintype.card_congr _ _ _ (PaperLib.Quiver.fintypeSubtypeArrowWalkLength G.BidirectedHom u v ℓ)
    (walkLengthEquivBidirected G u v ℓ)

/-- **Multigraph Walk-Counting Theorem**: for any multigraph `G : Graph α β`, semiring `R`,
length `ℓ : ℕ`, and actual vertices `u v : V(G)`, the `(u, v)`-entry of `(adjMatrix G R) ^ ℓ`
counts the edge-labelled walks of length `ℓ` from `u` to `v` in `G`. -/
theorem adjMatrix_pow_apply_eq_card_walk (G : _root_.Graph α β) (R : Type*) [Semiring R]
    [Fintype V(G)] [DecidableEq V(G)] [∀ u v : V(G), Fintype (G.BidirectedHom u v)]
    (ℓ : ℕ) (u v : V(G)) :
    (adjMatrix G R ^ ℓ) u v = (Fintype.card {p : G.Walk u v // p.length = ℓ} : R) := by
  let _ : _root_.Quiver V(G) := ⟨G.BidirectedHom⟩
  rw [adjMatrix_eq_transferMatrix, PaperLib.Quiver.transferMatrix_const_one_pow_apply,
    card_subtype_walkLength_eq_bidirected]

/-- **Multigraph Closed-Walk Trace Theorem**: the trace of `(adjMatrix G R) ^ ℓ` equals the sum
of the numbers of closed edge-labelled walks of length `ℓ` based at each actual vertex `u : V(G)`.
-/
theorem trace_adjMatrix_pow_eq_card_closedWalk (G : _root_.Graph α β) (R : Type*) [Semiring R]
    [Fintype V(G)] [DecidableEq V(G)] [∀ u v : V(G), Fintype (G.BidirectedHom u v)]
    (ℓ : ℕ) :
    Matrix.trace (adjMatrix G R ^ ℓ) =
      ∑ u : V(G), (Fintype.card {p : G.Walk u u // p.length = ℓ} : R) := by
  simp only [Matrix.trace, Matrix.diag_apply, adjMatrix_pow_apply_eq_card_walk]

/-- Total-cardinality form of `PaperLib.Graph.trace_adjMatrix_pow_eq_card_closedWalk`. -/
theorem trace_adjMatrix_pow_eq_card_sigma_closedWalk (G : _root_.Graph α β) (R : Type*) [Semiring R]
    [Fintype V(G)] [DecidableEq V(G)] [∀ u v : V(G), Fintype (G.BidirectedHom u v)]
    (ℓ : ℕ) :
    Matrix.trace (adjMatrix G R ^ ℓ) =
      (Fintype.card (Σ u : V(G), {p : G.Walk u u // p.length = ℓ}) : R) := by
  rw [trace_adjMatrix_pow_eq_card_closedWalk, Fintype.card_sigma, Nat.cast_sum]

end WalkCounting

end PaperLib.Graph

end

/-! ### 4. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

open scoped Matrix

namespace PaperLib.Graph

open scoped _root_.Graph WalkMatrix

/-- **Witness 1 (Multigraph vs. simple graph walk separation on `Graph.banana`)**: on the `2`-edge
banana multigraph on `Bool`, `Matrix.trace (adjMatrix G ℕ ^ 2) = 8` counts all `8` closed walks
of length `2` (four at each endpoint), strictly exceeding `Matrix.trace (G.toSimpleGraph.adjMatrix ℕ
^ 2) = 2`, while `¬ G.Simple`. -/
private theorem bananaTwo_adjMatrix_pow_two_witness :
    let G := _root_.Graph.banana false true (Set.univ : Set (Fin 2))
    ¬ G.Simple ∧
      ∀ [Fintype V(G)] [∀ u v : V(G), Fintype (G.BidirectedHom u v)]
        [DecidableRel G.toSimpleGraph.Adj],
        Matrix.trace (adjMatrix G ℕ ^ 2) = 8 ∧
          Matrix.trace (G.toSimpleGraph.adjMatrix ℕ ^ 2) = 2 ∧
          (∑ u : V(G), Fintype.card {p : G.Walk u u // p.length = 2}) = 8 ∧
          (∑ u : V(G), Fintype.card {p : G.toSimpleGraph.Walk u u // p.length = 2}) = 2 := by
  intro G
  refine ⟨fun hS ↦ ?_, ?_⟩
  · have h01 : (0 : Fin 2) = 1 :=
      @_root_.Graph.Simple.eq_of_isLink _ _ G hS 0 1 false true (by simp [G]) (by simp [G])
    exact absurd h01 (by decide)
  · intro _ _ _
    classical
    let eV : V(G) ≃ Bool :=
      { toFun := Subtype.val
        invFun := fun b ↦ ⟨b, by cases b <;> simp [G]⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl }
    have hcard_hom : ∀ u v : V(G),
        Fintype.card (G.BidirectedHom u v) = if u.1 = v.1 then 0 else 2 := fun u v ↦ by
      rcases Bool.dichotomy u.1 with hu | hu <;> rcases Bool.dichotomy v.1 with hv | hv
      · have hempty : IsEmpty (G.BidirectedHom u v) := ⟨fun e ↦ by
          have := e.2; simp [G, hu, hv] at this⟩
        simp [hu, hv]
      · have heq : G.BidirectedHom u v ≃ Fin 2 :=
          { toFun := Subtype.val
            invFun := fun i ↦ ⟨i, by simp [G, hu, hv]⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ rfl }
        simp [hu, hv, Fintype.card_congr heq]
      · have heq : G.BidirectedHom u v ≃ Fin 2 :=
          { toFun := Subtype.val
            invFun := fun i ↦ ⟨i, by simp [G, hu, hv]⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ rfl }
        simp [hu, hv, Fintype.card_congr heq]
      · have hempty : IsEmpty (G.BidirectedHom u v) := ⟨fun e ↦ by
          have := e.2; simp [G, hu, hv] at this⟩
        simp [hu, hv]
    have hA_sq : ∀ u : V(G), (adjMatrix G ℕ ^ 2) u u = 4 := fun u ↦ by
      rw [sq, Matrix.mul_apply, ← eV.symm.sum_comp]
      simp only [adjMatrix_apply, eV, Equiv.coe_fn_symm_mk, hcard_hom]
      rcases Bool.dichotomy u.1 with hu | hu <;> simp [hu]
    have htrG : Matrix.trace (adjMatrix G ℕ ^ 2) = 8 := by
      rw [Matrix.trace, ← eV.symm.sum_comp]
      simp [Matrix.diag_apply, hA_sq]
    have hS_adj : ∀ u v : V(G), G.toSimpleGraph.Adj u v ↔ u.1 ≠ v.1 := fun u v ↦ by
      rw [_root_.Graph.toSimpleGraph_adj]
      constructor
      · rintro ⟨hne, _⟩
        exact fun h ↦ hne (Subtype.ext h)
      · intro hne
        refine ⟨fun h ↦ hne (congrArg Subtype.val h), 0, ?_⟩
        rcases Bool.dichotomy u.1 with hu | hu <;>
          rcases Bool.dichotomy v.1 with hv | hv <;> simp_all [G]
    have hS_sq : ∀ u : V(G), (G.toSimpleGraph.adjMatrix ℕ ^ 2) u u = 1 := fun u ↦ by
      rw [sq, Matrix.mul_apply, ← eV.symm.sum_comp]
      simp only [SimpleGraph.adjMatrix_apply, eV, Equiv.coe_fn_symm_mk, hS_adj]
      rcases Bool.dichotomy u.1 with hu | hu <;> simp [hu]
    have htrS : Matrix.trace (G.toSimpleGraph.adjMatrix ℕ ^ 2) = 2 := by
      rw [Matrix.trace, ← eV.symm.sum_comp]
      simp [Matrix.diag_apply, hS_sq]
    have hwalkG := (trace_adjMatrix_pow_eq_card_closedWalk G ℕ 2).symm.trans htrG
    have hwalkS :
        (∑ u : V(G), Fintype.card {p : G.toSimpleGraph.Walk u u // p.length = 2}) = 2 := by
      have hdiag : ∀ u : V(G),
          (G.toSimpleGraph.adjMatrix ℕ ^ 2) u u =
            Fintype.card {p : G.toSimpleGraph.Walk u u // p.length = 2} := fun u ↦ by
        rw [G.toSimpleGraph.adjMatrix_pow_apply_eq_card_walk (α := ℕ) 2 u u]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
      simp_rw [← hdiag]
      exact htrS
    exact ⟨htrG, htrS, hwalkG, hwalkS⟩

/-- **Witness 2 (Loop-multiplicity separation on `Graph.bouquet`)**: on the `1`-vertex bouquet
with `2` self-loops, `¬ B.Simple`, `Matrix.trace (adjMatrix B ℕ ^ 2) = 4` counts all `4`
length-`2` loop walks, whereas `B.toSimpleGraph` is loopless and has
`Matrix.trace (B.toSimpleGraph.adjMatrix ℕ ^ 2) = 0`. -/
private theorem bouquetTwo_adjMatrix_pow_two_witness :
    let B := _root_.Graph.bouquet () (Set.univ : Set (Fin 2))
    ¬ B.Simple ∧
      ∀ [Fintype V(B)] [∀ u v : V(B), Fintype (B.BidirectedHom u v)]
        [DecidableRel B.toSimpleGraph.Adj],
        Matrix.trace (adjMatrix B ℕ ^ 2) = 4 ∧
          Matrix.trace (B.toSimpleGraph.adjMatrix ℕ ^ 2) = 0 ∧
          (∑ u : V(B), Fintype.card {p : B.Walk u u // p.length = 2}) = 4 := by
  intro B
  refine ⟨fun hS ↦ ?_, ?_⟩
  · exact hS.toLoopless.not_isLoopAt (0 : Fin 2) ()
      (by rw [_root_.Graph.bouquet_isLoopAt]; simp)
  · intro _ _ _
    classical
    let u₀ : V(B) := ⟨(), by simp [B]⟩
    have huniq : Unique V(B) :=
      { default := u₀
        uniq := fun u ↦ Subtype.ext (Subsingleton.elim u.1 ()) }
    have heq : B.BidirectedHom u₀ u₀ ≃ Fin 2 :=
      { toFun := Subtype.val
        invFun := fun i ↦ ⟨i, by simp [B, u₀]⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl }
    have hcard : Fintype.card (B.BidirectedHom u₀ u₀) = 2 := Fintype.card_congr heq
    have htrB : Matrix.trace (adjMatrix B ℕ ^ 2) = 4 := by
      rw [Matrix.trace, Fintype.sum_unique]
      simp [Matrix.diag_apply, sq, Matrix.mul_apply, hcard]
    have htrS : Matrix.trace (B.toSimpleGraph.adjMatrix ℕ ^ 2) = 0 := by
      rw [Matrix.trace, Fintype.sum_unique]
      simp [Matrix.diag_apply, sq, Matrix.mul_apply]
    exact ⟨htrB, htrS, (trace_adjMatrix_pow_eq_card_closedWalk B ℕ 2).symm.trans htrB⟩

end PaperLib.Graph

namespace PaperLib.Quiver

open _root_.Quiver (Path)
open scoped WalkMatrix

/-- Two-vertex directed quiver state space for concrete weighted transfer-matrix witnesses. -/
private inductive TwoState : Type
  | s₀
  | s₁
  deriving DecidableEq

/-- Fintype instance on `TwoState`. -/
private noncomputable instance instFintypeTwoState : Fintype TwoState :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .s₁ else .s₀
      invFun := fun | .s₀ => false | .s₁ => true
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }

/-- Quiver structure on `TwoState` with `1` self-loop at `s₀`, `2` parallel arrows
`s₀ ⟶ s₁`, `1` arrow `s₁ ⟶ s₀`, and no arrows `s₁ ⟶ s₁`. -/
private instance instQuiverTwoState : _root_.Quiver TwoState where
  Hom
    | .s₀, .s₀ => Fin 1
    | .s₀, .s₁ => Fin 2
    | .s₁, .s₀ => Fin 1
    | .s₁, .s₁ => Fin 0

/-- Fintype instances on hom-types of `TwoState`. -/
private noncomputable instance instFintypeTwoStateHom (u v : TwoState) : Fintype (u ⟶ v) := by
  cases u <;> cases v <;> exact inferInstanceAs (Fintype (Fin _))

/-- Edge-weight function on `TwoState` with loop weight `2`, parallel weights `3` and `-1`,
and return weight `4`. -/
private noncomputable def TwoState.weight : ∀ {u v : TwoState}, (u ⟶ v) → ℤ
  | .s₀, .s₀, _ => 2
  | .s₀, .s₁, ⟨0, _⟩ => 3
  | .s₀, .s₁, ⟨1, _⟩ => -1
  | .s₁, .s₀, _ => 4

/-- **Witness 3 (Weighted 2-vertex quiver with parallel cancellation and self-loop)**: on `TwoState`
with signed weights `TwoState.weight`, the weighted `2`-step transfer matrix satisfies
`(transferMatrix TwoState.weight ^ 2) .s₀ .s₀ = 12` and
`Matrix.trace (transferMatrix TwoState.weight ^ 2) = 20`, while the unweighted path counts equal
`Fintype.card {p : Path .s₀ .s₀ // p.length = 2} = 3` and
`Matrix.trace (transferMatrix (fun _ ↦ 1) ^ 2) = 5`. -/
private theorem TwoState.transferMatrix_pow_two_witness :
    let T := transferMatrix TwoState.weight
    let T₁ := transferMatrix (V := TwoState) (fun {_ _} _ ↦ (1 : ℤ))
    T .s₀ .s₀ = 2 ∧ T .s₀ .s₁ = 2 ∧ T .s₁ .s₀ = 4 ∧ T .s₁ .s₁ = 0 ∧
      (T ^ 2) .s₀ .s₀ = 12 ∧ Matrix.trace (T ^ 2) = 20 ∧
      (∑ p : {p : Path TwoState.s₀ TwoState.s₀ // p.length = 2}, p.1.weight TwoState.weight) = 12 ∧
      Fintype.card {p : Path TwoState.s₀ TwoState.s₀ // p.length = 2} = 3 ∧
      Matrix.trace (T₁ ^ 2) = 5 := by
  intro T T₁
  have hsum : ∀ (f : TwoState → ℤ), ∑ s : TwoState, f s = f .s₀ + f .s₁ := fun f ↦ by
    let he : TwoState ≃ Bool :=
      { toFun := fun | .s₀ => false | .s₁ => true
        invFun := fun | false => .s₀ | true => .s₁
        left_inv := fun s ↦ by cases s <;> rfl
        right_inv := fun b ↦ by cases b <;> rfl }
    rw [← he.symm.sum_comp, Fintype.sum_bool, add_comm]
    rfl
  have hT00 : T .s₀ .s₀ = 2 := by
    dsimp [T]
    change ∑ _ : Fin 1, (2 : ℤ) = 2
    simp
  have hT01 : T .s₀ .s₁ = 2 := by
    dsimp [T]
    change ∑ e : Fin 2, TwoState.weight (u := .s₀) (v := .s₁) e = 2
    rw [Fin.sum_univ_two]
    decide
  have hT10 : T .s₁ .s₀ = 4 := by
    dsimp [T]
    change ∑ _ : Fin 1, (4 : ℤ) = 4
    simp
  have hT11 : T .s₁ .s₁ = 0 := by
    dsimp [T]
    change ∑ e : Fin 0, TwoState.weight (u := .s₁) (v := .s₁) e = 0
    simp
  have hsq00 : (T ^ 2) .s₀ .s₀ = 12 := by
    rw [sq, Matrix.mul_apply, hsum (fun j ↦ T .s₀ j * T j .s₀), hT00, hT01, hT10]
    decide
  have hsq11 : (T ^ 2) .s₁ .s₁ = 8 := by
    rw [sq, Matrix.mul_apply, hsum (fun j ↦ T .s₁ j * T j .s₁), hT10, hT01, hT11]
    decide
  have htr : Matrix.trace (T ^ 2) = 20 := by
    rw [Matrix.trace, hsum (fun i ↦ (T ^ 2).diag i)]
    simp [Matrix.diag_apply, hsq00, hsq11]
  have hpath_w := (transferMatrix_pow_apply TwoState.weight 2 .s₀ .s₀).symm.trans hsq00
  have hT1_00 : T₁ .s₀ .s₀ = 1 := by
    dsimp [T₁]
    change ∑ _ : Fin 1, (1 : ℤ) = 1
    simp
  have hT1_01 : T₁ .s₀ .s₁ = 2 := by
    dsimp [T₁]
    change ∑ _ : Fin 2, (1 : ℤ) = 2
    simp
  have hT1_10 : T₁ .s₁ .s₀ = 1 := by
    dsimp [T₁]
    change ∑ _ : Fin 1, (1 : ℤ) = 1
    simp
  have hT1_11 : T₁ .s₁ .s₁ = 0 := by
    dsimp [T₁]
    change ∑ _ : Fin 0, (1 : ℤ) = 0
    simp
  have h1_00 : (T₁ ^ 2) .s₀ .s₀ = 3 := by
    rw [sq, Matrix.mul_apply, hsum (fun j ↦ T₁ .s₀ j * T₁ j .s₀), hT1_00, hT1_01, hT1_10]
    decide
  have h1_11 : (T₁ ^ 2) .s₁ .s₁ = 2 := by
    rw [sq, Matrix.mul_apply, hsum (fun j ↦ T₁ .s₁ j * T₁ j .s₁), hT1_10, hT1_01, hT1_11]
    decide
  have htr1 : Matrix.trace (T₁ ^ 2) = 5 := by
    rw [Matrix.trace, hsum (fun i ↦ (T₁ ^ 2).diag i)]
    simp [Matrix.diag_apply, h1_00, h1_11]
  have hcard : Fintype.card {p : Path TwoState.s₀ TwoState.s₀ // p.length = 2} = 3 := by
    have hcast : (Fintype.card {p : Path TwoState.s₀ TwoState.s₀ // p.length = 2} : ℤ) = 3 := by
      rw [← transferMatrix_const_one_pow_apply (V := TwoState) (R := ℤ) 2 .s₀ .s₀]
      exact h1_00
    omega
  exact ⟨hT00, hT01, hT10, hT11, hsq00, htr, hpath_w, hcard, htr1⟩

/-- **Witness 4 (Rectangular 2-step layered transfer matrices)**: for rectangular step transfer
matrices `A : Matrix (Fin 2) (Fin 3) ℤ` and `B : Matrix (Fin 3) (Fin 2) ℤ`,
`Matrix.trace ((A * B) ^ 2) = Matrix.trace ((B * A) ^ 2) = 21`, while at exponent `0` the traces
separate as `2 ≠ 3`. -/
private theorem layered_twoStep_trace_sq_and_zero_witness :
    let Q₁ : Fin 2 → Fin 3 → Type := fun i j ↦ Fin (if i.1 ≤ j.1 then 1 else 0)
    let Q₂ : Fin 3 → Fin 2 → Type := fun j i ↦ Fin (if i.1 ≤ j.1 then 1 else 0)
    let w₁ : ∀ {i : Fin 2} {j : Fin 3}, Q₁ i j → ℤ := fun {_ _} _ ↦ 1
    let w₂ : ∀ {j : Fin 3} {i : Fin 2}, Q₂ j i → ℤ := fun {_ _} _ ↦ 1
    let A := stepTransferMatrix Q₁ w₁
    let B := stepTransferMatrix Q₂ w₂
    Matrix.trace ((A * B) ^ 2) = 21 ∧ Matrix.trace ((B * A) ^ 2) = 21 ∧
      Matrix.trace ((A * B) ^ 0) = 2 ∧ Matrix.trace ((B * A) ^ 0) = 3 := by
  intro Q₁ Q₂ w₁ w₂ A B
  have hA : ∀ i j, A i j = if i.1 ≤ j.1 then 1 else 0 := fun i j ↦ by
    simp only [A, stepTransferMatrix_apply, w₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    change (Fintype.card (Fin (if i.1 ≤ j.1 then 1 else 0)) : ℤ) = if i.1 ≤ j.1 then 1 else 0
    rw [Fintype.card_fin]
    split_ifs <;> rfl
  have hB : ∀ j i, B j i = if i.1 ≤ j.1 then 1 else 0 := fun j i ↦ by
    simp only [B, stepTransferMatrix_apply, w₂, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    change (Fintype.card (Fin (if i.1 ≤ j.1 then 1 else 0)) : ℤ) = if i.1 ≤ j.1 then 1 else 0
    rw [Fintype.card_fin]
    split_ifs <;> rfl
  have hAB : ∀ i k : Fin 2, (A * B) i k =
      if i = 0 ∧ k = 0 then 3 else 2 := fun i k ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases k <;> simp [hA, hB]
  have hBA : ∀ j l : Fin 3, (B * A) j l =
      if j = 0 ∨ l = 0 then 1 else 2 := fun j l ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases j <;> fin_cases l <;> simp [hA, hB]
  have htrAB : Matrix.trace ((A * B) ^ 2) = 21 := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp [Matrix.diag_apply, sq, Matrix.mul_apply, Fin.sum_univ_two, hAB]
  have htrBA : Matrix.trace ((B * A) ^ 2) = 21 := by
    rw [Matrix.trace, Fin.sum_univ_three]
    simp [Matrix.diag_apply, sq, Matrix.mul_apply, Fin.sum_univ_three, hBA]
  refine ⟨htrAB, htrBA, ?_, ?_⟩
  · simp
  · simp

/-- **Witness 5 (3-step cyclic layered transfer matrices)**: for `A : Matrix (Fin 2) (Fin 3) ℤ`,
`B : Matrix (Fin 3) (Fin 2) ℤ`, and `C : Matrix (Fin 2) (Fin 2) ℤ`, we have
`Matrix.trace (A * B * C) = 8` and `Matrix.trace ((A * B * C) ^ 2) = 88`. -/
private theorem layered_threeStep_trace_sq_witness :
    let Q₁ : Fin 2 → Fin 3 → Type := fun i j ↦ Fin (if i.1 ≤ j.1 then 1 else 0)
    let Q₂ : Fin 3 → Fin 2 → Type := fun j k ↦ Fin (if j.1 = k.1 then 1 else 0)
    let Q₃ : Fin 2 → Fin 2 → Type := fun _ _ ↦ Fin 1
    let w₁ : ∀ {i : Fin 2} {j : Fin 3}, Q₁ i j → ℤ := fun {_ _} _ ↦ 1
    let w₂ : ∀ {j : Fin 3} {k : Fin 2}, Q₂ j k → ℤ := fun {_ _} _ ↦ 2
    let w₃ (k i : Fin 2) (_ : Q₃ k i) : ℤ := if k = i then 1 else 2
    let A := stepTransferMatrix Q₁ w₁
    let B := stepTransferMatrix Q₂ w₂
    let C := stepTransferMatrix Q₃ (fun {k i} ↦ w₃ k i)
    Matrix.trace (A * B * C) = 8 ∧ Matrix.trace ((A * B * C) ^ 2) = 88 := by
  intro Q₁ Q₂ Q₃ w₁ w₂ w₃ A B C
  have hA : ∀ i j, A i j = if i.1 ≤ j.1 then 1 else 0 := fun i j ↦ by
    simp only [A, stepTransferMatrix_apply, w₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    change (Fintype.card (Fin (if i.1 ≤ j.1 then 1 else 0)) : ℤ) = if i.1 ≤ j.1 then 1 else 0
    rw [Fintype.card_fin]
    split_ifs <;> rfl
  have hB : ∀ j k, B j k = if j.1 = k.1 then 2 else 0 := fun j k ↦ by
    simp only [B, stepTransferMatrix_apply, w₂, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (Fintype.card (Fin (if j.1 = k.1 then 1 else 0)) : ℤ) * 2 = if j.1 = k.1 then 2 else 0
    rw [Fintype.card_fin]
    split_ifs <;> decide
  have hC : ∀ k i, C k i = if k = i then 1 else 2 := fun k i ↦ by
    simp [C, stepTransferMatrix_apply, w₃]
  have hABC : ∀ i i' : Fin 2, (A * B * C) i i' =
      if i = 0 then 6 else if i' = 0 then 4 else 2 := fun i i' ↦ by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    fin_cases i <;> fin_cases i' <;> simp [hA, hB, hC]
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace, Fin.sum_univ_two]
    simp [Matrix.diag_apply, hABC]
  · rw [Matrix.trace, Fin.sum_univ_two]
    simp [Matrix.diag_apply, sq, Matrix.mul_apply, Fin.sum_univ_two, hABC]

end PaperLib.Quiver

end Witnesses
