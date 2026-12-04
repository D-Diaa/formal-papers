/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Combinatorics.SpectralGraph.LaplacianZero
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Order.Partition.Finpartition

/-!
# Almost Equitable Partitions, Quotient Laplacians, and Structural Eigenbases

This module develops the spectral theory of almost equitable partitions (externally equitable
partitions) for finite weighted and unweighted graphs, building on `Matrix.outLaplacian`
(`PaperLib.Combinatorics.Digraph.WeightedLaplacian`), `SimpleGraph.lapMatrix`
(`Mathlib.Combinatorics.SimpleGraph.LapMatrix`), and `Matrix.IsEquitablePartition`
(`PaperLib.LinearAlgebra.Matrix.EquitablePartition`):

1. **Almost equitable partitions (`Matrix.IsAlmostEquitablePartition`,
   `SimpleGraph.IsAlmostEquitablePartition`)**: vertex partitions `π : V → K` whose inter-cluster
   row sums `∑_{π u = b} A i u` (`a ≠ b`) depend only on the cluster `a = π i`, together with
   unweighted `SimpleGraph` equivalence and `Finpartition` bridges.
2. **Partition indicator matrices and quotient Laplacians (`Matrix.partitionIndicator`,
   `Matrix.quotientLaplacian`)**: the indicator matrix `P^π ∈ M_{V × K}(R)` and quotient Laplacian
   `L^π = ((P^π)ᵀ P^π)⁻¹ (P^π)ᵀ L P^π`.
3. **Invariant-subspace and commutation characterization**: for a surjective cluster assignment
   `π : V → K` and weight matrix `A : Matrix V V ℝ`, `π` is an almost equitable partition of `A`
   if and only if `π` is an equitable partition of `A.outLaplacian`, if and only if
   `A.outLaplacian * P^π = P^π * L^π`, if and only if `range (P^π).mulVecLin` is
   `A.outLaplacian`-invariant.
4. **Quotient eigenvector lifting and orthonormal structural sub-bases**: `(v, μ)` is an eigenpair
   of `L^π` if and only if `(P^π *ᵥ v, μ)` is an eigenpair of `A.outLaplacian`; when `A` is
   symmetric, `L^π` admits a full eigenbasis whose lifts form an orthonormal structural sub-basis
   spanning the cluster-constant subspace and extending to an orthonormal eigenbasis of
   `A.outLaplacian`.
5. **Non-vacuity and sharpness witnesses**: active AEP and non-AEP examples, plus a 3-vertex path
   witness showing `L^π` need not be normal when cluster sizes differ.

## Main declarations

- `Matrix.IsAlmostEquitablePartition`, `SimpleGraph.IsAlmostEquitablePartition`,
  `SimpleGraph.isAlmostEquitablePartition_iff_adjMatrix`
- `Matrix.clusterCard`, `Matrix.partitionIndicator`, `Matrix.quotientLaplacian`,
  `Matrix.quotientLaplacian_eq_inv_mul`, `Matrix.quotientLaplacian_mulVec_one`
- `Matrix.isAlmostEquitablePartition_iff_isEquitablePartition_outLaplacian`,
  `Matrix.isAlmostEquitablePartition_iff_mul_partitionIndicator`,
  `Matrix.isAlmostEquitablePartition_iff_range_invariant`
- `Matrix.quotientLaplacian_mulVec_iff_partitionIndicator_mulVec`,
  `Matrix.isSymm_symmetrized_quotientLaplacian`,
  `Matrix.exists_eigenvector_basis_quotientLaplacian`,
  `Matrix.exists_orthonormal_eigenbasis_extending_quotient`
- `Matrix.exists_almostEquitablePartition_witness`,
  `Matrix.exists_not_almostEquitablePartition_witness`,
  `Matrix.exists_quotientLaplacian_not_isSymm_witness`
-/

public section

open scoped InnerProductSpace
open Finset Matrix Module

namespace Matrix

/-! ### 1. Almost Equitable Partitions, Indicator Matrices, and Quotient Laplacians -/

section Definitions

variable {V K R : Type*}

/-- A cluster map `π : V → K` is an **almost equitable partition** (AEP) of `A : Matrix V V R` if
for every pair of distinct clusters `a ≠ b`, all vertices `i, j` in cluster `a` have the same
total weight `∑_{π u = b} A i u` into cluster `b`. -/
@[expose]
def IsAlmostEquitablePartition [Fintype V] [DecidableEq K] [AddCommMonoid R]
    (π : V → K) (A : Matrix V V R) : Prop :=
  ∀ (a b : K), a ≠ b → ∀ i j : V, π i = a → π j = a →
    ∑ u ∈ univ.filter (fun u ↦ π u = b), A i u =
      ∑ u ∈ univ.filter (fun u ↦ π u = b), A j u

/-- Definitional unfolding of `Matrix.IsAlmostEquitablePartition`. -/
theorem isAlmostEquitablePartition_def [Fintype V] [DecidableEq K] [AddCommMonoid R]
    (π : V → K) (A : Matrix V V R) :
    IsAlmostEquitablePartition π A ↔
      ∀ (a b : K), a ≠ b → ∀ i j : V, π i = a → π j = a →
        ∑ u ∈ univ.filter (fun u ↦ π u = b), A i u =
          ∑ u ∈ univ.filter (fun u ↦ π u = b), A j u := Iff.rfl

@[simp, grind =]
theorem isAlmostEquitablePartition_iff [Fintype V] [DecidableEq K] [AddCommMonoid R]
    (π : V → K) (A : Matrix V V R) :
    IsAlmostEquitablePartition π A ↔
      ∀ (a b : K), a ≠ b → ∀ i j : V, π i = a → π j = a →
        ∑ u ∈ univ.filter (fun u ↦ π u = b), A i u =
          ∑ u ∈ univ.filter (fun u ↦ π u = b), A j u := Iff.rfl

/-- Cardinality `|{i : V | π i = b}|` of cluster `b : K` under `π : V → K`. -/
@[expose]
def clusterCard [Fintype V] [DecidableEq K] (π : V → K) (b : K) : ℕ :=
  (univ.filter (fun i : V ↦ π i = b)).card

/-- Definitional unfolding of `Matrix.clusterCard`. -/
theorem clusterCard_def [Fintype V] [DecidableEq K] (π : V → K) (b : K) :
    clusterCard π b = (univ.filter (fun i : V ↦ π i = b)).card := rfl

/-- When `π : V → K` is surjective, every cluster has positive cardinality. -/
theorem clusterCard_pos [Fintype V] [DecidableEq K] {π : V → K}
    (hπ : Function.Surjective π) (b : K) : 0 < clusterCard π b := by
  obtain ⟨i, hi⟩ := hπ b
  exact Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩

/-- When `π : V → K` is surjective, `(clusterCard π b : R) ≠ 0` in any `CharZero` ring. -/
theorem clusterCard_ne_zero [Fintype V] [DecidableEq K] [AddCommMonoidWithOne R] [CharZero R]
    {π : V → K} (hπ : Function.Surjective π) (b : K) : (clusterCard π b : R) ≠ 0 :=
  Nat.cast_ne_zero.mpr (clusterCard_pos hπ b).ne'

/-- The cluster indicator matrix `P^π : Matrix V K R` with `P^π i b = 1` if `π i = b` and `0`
otherwise. -/
@[expose]
def partitionIndicator (R : Type*) [Zero R] [One R] [DecidableEq K] (π : V → K) :
    Matrix V K R :=
  Matrix.of fun i b ↦ if π i = b then 1 else 0

/-- Definitional unfolding of `Matrix.partitionIndicator`. -/
theorem partitionIndicator_def (R : Type*) [Zero R] [One R] [DecidableEq K] (π : V → K) :
    partitionIndicator R π = Matrix.of fun i b ↦ if π i = b then 1 else 0 := rfl

@[simp, grind =]
theorem partitionIndicator_apply (R : Type*) [Zero R] [One R] [DecidableEq K]
    (π : V → K) (i : V) (b : K) :
    partitionIndicator R π i b = if π i = b then 1 else 0 := rfl

/-- Action of `partitionIndicator R π` on a cluster vector `v : K → R`: `(P^π *ᵥ v) i = v (π i)`.
-/
@[simp]
theorem partitionIndicator_mulVec [Fintype K] [DecidableEq K] [NonAssocSemiring R]
    (π : V → K) (v : K → R) :
    partitionIndicator R π *ᵥ v = v ∘ π := by
  ext i
  simp [mulVec, dotProduct]

/-- When `π : V → K` is surjective, `partitionIndicator R π *ᵥ ·` is injective. -/
theorem partitionIndicator_mulVec_injective [Fintype K] [DecidableEq K] [NonAssocSemiring R]
    {π : V → K} (hπ : Function.Surjective π) :
    Function.Injective (fun v : K → R ↦ partitionIndicator R π *ᵥ v) := by
  intro u v huv
  ext b
  obtain ⟨i, rfl⟩ := hπ b
  simpa using congrFun huv i

/-- Gram identity `(P^π)ᵀ * P^π = diagonal (fun b ↦ (clusterCard π b : R))`. -/
theorem partitionIndicator_transpose_mul_self [Fintype V] [DecidableEq K] [NonAssocSemiring R]
    (π : V → K) :
    (partitionIndicator R π)ᵀ * partitionIndicator R π =
      diagonal (fun b ↦ (clusterCard π b : R)) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, Matrix.transpose_apply, partitionIndicator_apply, mul_ite, mul_one,
      mul_zero, ← sum_filter, sum_const, nsmul_eq_mul, clusterCard_def]
    congr 2
    ext i
    simp
  · simp only [Matrix.transpose_apply, partitionIndicator_apply, hab, ↓reduceIte]
    exact sum_eq_zero fun i _ ↦ by
      split_ifs with h1 h2
      · exact absurd (by rw [← h1, ← h2]) hab
      · simp
      · simp
      · simp

/-- The **quotient Laplacian** (or quotient matrix) `L^π = ((P^π)ᵀ P^π)⁻¹ (P^π)ᵀ L P^π` of
`L : Matrix V V R` with respect to `π : V → K`. -/
@[expose]
def quotientLaplacian [Fintype V] [Fintype K] [DecidableEq K] [DivisionRing R]
    (π : V → K) (L : Matrix V V R) : Matrix K K R :=
  diagonal (fun b ↦ (clusterCard π b : R)⁻¹) *
    ((partitionIndicator R π)ᵀ * L * partitionIndicator R π)

/-- Definitional unfolding of `Matrix.quotientLaplacian`. -/
theorem quotientLaplacian_def [Fintype V] [Fintype K] [DecidableEq K] [DivisionRing R]
    (π : V → K) (L : Matrix V V R) :
    quotientLaplacian π L =
      diagonal (fun b ↦ (clusterCard π b : R)⁻¹) *
        ((partitionIndicator R π)ᵀ * L * partitionIndicator R π) := rfl

/-- Entrywise block-average formula for `Matrix.quotientLaplacian`. -/
@[simp, grind =]
theorem quotientLaplacian_apply [Fintype V] [Fintype K] [DecidableEq K] [DivisionRing R]
    (π : V → K) (L : Matrix V V R) (a b : K) :
    quotientLaplacian π L a b =
      (clusterCard π a : R)⁻¹ *
        ∑ i ∈ univ.filter (fun i : V ↦ π i = a),
          ∑ j ∈ univ.filter (fun j : V ↦ π j = b), L i j := by
  rw [quotientLaplacian_def, diagonal_mul]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, partitionIndicator_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, ← sum_filter]
  rw [sum_comm]

/-- When `π` is surjective over a `CharZero` field, `quotientLaplacian π L` equals
`((P^π)ᵀ * P^π)⁻¹ * (P^π)ᵀ * L * P^π`. -/
theorem quotientLaplacian_eq_inv_mul [Fintype V] [Fintype K] [DecidableEq K]
    [Field R] [CharZero R] {π : V → K} (hπ : Function.Surjective π)
    (L : Matrix V V R) :
    quotientLaplacian π L =
      ((partitionIndicator R π)ᵀ * partitionIndicator R π)⁻¹ *
        (partitionIndicator R π)ᵀ * L * partitionIndicator R π := by
  rw [partitionIndicator_transpose_mul_self, inv_diagonal]
  simp only [quotientLaplacian_def, Matrix.mul_assoc]
  have hdiag : diagonal (fun b ↦ (clusterCard π b : R)⁻¹) =
      diagonal (Ring.inverse (fun b ↦ (clusterCard π b : R))) := by
    let u : (K → R)ˣ :=
      ⟨fun b ↦ (clusterCard π b : R), fun b ↦ (clusterCard π b : R)⁻¹,
       funext fun b ↦ mul_inv_cancel₀ (clusterCard_ne_zero hπ b),
       funext fun b ↦ inv_mul_cancel₀ (clusterCard_ne_zero hπ b)⟩
    have hinv : Ring.inverse (fun b ↦ (clusterCard π b : R)) = fun b ↦ (clusterCard π b : R)⁻¹ :=
      Ring.inverse_unit u
    rw [hinv]
  rw [← hdiag]

/-- The quotient Laplacian preserves zero row sums: if `L *ᵥ 1 = 0`, then
`(quotientLaplacian π L) *ᵥ 1 = 0`. -/
theorem quotientLaplacian_mulVec_one [Fintype V] [Fintype K] [DecidableEq K] [DivisionRing R]
    (π : V → K) {L : Matrix V V R} (hL : L *ᵥ (fun _ ↦ (1 : R)) = 0) :
    quotientLaplacian π L *ᵥ (fun _ ↦ (1 : R)) = 0 := by
  ext a
  rw [mulVec, dotProduct, Pi.zero_apply]
  simp only [quotientLaplacian_apply, mul_one, ← mul_sum]
  have hsum : ∑ b : K, ∑ i ∈ univ.filter (fun i : V ↦ π i = a),
      ∑ j ∈ univ.filter (fun j : V ↦ π j = b), L i j = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun i _ ↦ ?_
    rw [sum_fiberwise_of_maps_to (t := (univ : Finset K)) (fun j _ ↦ mem_univ (π j))]
    simpa [mulVec, dotProduct] using congrFun hL i
  rw [hsum, mul_zero]

end Definitions

/-! ### 2. Finpartition Bridge -/

section FinpartitionBridge

variable {V K : Type*} [Fintype V] [DecidableEq V]

/-- A surjective cluster map `π : V → K` induces a `Finpartition (univ : Finset V)` whose parts
are the nonempty cluster fibers `{i : V | π i = b}`. -/
def finpartitionOfSurjective [Fintype K] [DecidableEq K]
    (π : V → K) (hπ : Function.Surjective π) : Finpartition (univ : Finset V) where
  parts := univ.image (fun b : K ↦ univ.filter (fun i : V ↦ π i = b))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro s hs t ht hst
    rcases mem_image.mp hs with ⟨a, _, rfl⟩
    rcases mem_image.mp ht with ⟨b, _, rfl⟩
    have hab : a ≠ b := fun h ↦ hst (by subst h; rfl)
    exact Finset.disjoint_filter.mpr fun i _ ha hb ↦ hab (ha.symm.trans hb)
  sup_parts := by
    ext i
    simp only [Finset.sup_eq_biUnion, mem_biUnion, mem_image, mem_univ, true_and, iff_true]
    exact ⟨_, ⟨π i, rfl⟩, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩
  bot_notMem := by
    simp only [mem_image, mem_univ, true_and, Finset.bot_eq_empty, not_exists]
    intro b hb
    obtain ⟨i, hi⟩ := hπ b
    have hmem : i ∈ univ.filter (fun j : V ↦ π j = b) := mem_filter.mpr ⟨mem_univ i, hi⟩
    rw [hb] at hmem
    exact notMem_empty i hmem

/-- Canonical surjective cluster map `V → P.parts` induced by `P : Finpartition (univ : Finset V)`.
-/
noncomputable def clusterMapOfFinpartition (P : Finpartition (univ : Finset V)) (v : V) :
    P.parts :=
  ⟨P.part v, (P.part_mem).mpr (mem_univ v)⟩

/-- The canonical cluster map `clusterMapOfFinpartition P` is surjective. -/
theorem surjective_clusterMapOfFinpartition (P : Finpartition (univ : Finset V)) :
    Function.Surjective (clusterMapOfFinpartition P) := by
  rintro ⟨s, hs⟩
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hs)
  obtain ⟨v, hv⟩ := hne
  refine ⟨v, Subtype.ext ?_⟩
  exact (P.part_eq_iff_mem hs).mpr hv

end FinpartitionBridge

/-! ### 3. Quotient Invariance and Eigenvector Lifting for Almost Equitable Partitions -/

section QuotientCharacterization

variable {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]

private lemma sum_filter_outLaplacian_of_ne (A : Matrix V V ℝ) (π : V → K) (i : V)
    {b : K} (hb : π i ≠ b) :
    ∑ j ∈ univ.filter (fun j : V ↦ π j = b), A.outLaplacian i j =
      -∑ j ∈ univ.filter (fun j : V ↦ π j = b), A i j := by
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := fun h ↦ hb (h ▸ (mem_filter.mp hj).2)
  exact outLaplacian_apply_of_ne A hij

private lemma sum_filter_outLaplacian_self [Fintype K] (A : Matrix V V ℝ) (π : V → K) (i : V) :
    ∑ j ∈ univ.filter (fun j : V ↦ π j = π i), A.outLaplacian i j =
      ∑ b ∈ univ.erase (π i), ∑ j ∈ univ.filter (fun j : V ↦ π j = b), A i j := by
  have hrow : ∑ j : V, A.outLaplacian i j = 0 := by
    simpa [mulVec, dotProduct] using congrFun (outLaplacian_mulVec_const A (1 : ℝ)) i
  have hsplit := sum_fiberwise_of_maps_to (s := (univ : Finset V)) (t := (univ : Finset K))
    (f := fun j : V ↦ A.outLaplacian i j) (g := π) (fun j _ ↦ mem_univ (π j))
  rw [hrow, ← add_sum_erase _ _ (mem_univ (π i))] at hsplit
  have hoff : ∑ b ∈ univ.erase (π i),
      ∑ j ∈ univ.filter (fun j : V ↦ π j = b), A.outLaplacian i j =
      -∑ b ∈ univ.erase (π i), ∑ j ∈ univ.filter (fun j : V ↦ π j = b), A i j := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun b hb ↦
      sum_filter_outLaplacian_of_ne A π i (mem_erase.mp hb).1.symm
  linarith

/-- **Bridge between AEP and `Matrix.IsEquitablePartition`**: for a surjective cluster assignment
`π : V → K` and weight matrix `A : Matrix V V ℝ`, `π` is an almost equitable partition of `A` if
and only if `π` is an equitable partition of `A.outLaplacian` with quotient matrix
`quotientLaplacian π A.outLaplacian`. -/
theorem isAlmostEquitablePartition_iff_isEquitablePartition_outLaplacian [Fintype K]
    {π : V → K} (hπ : Function.Surjective π) (A : Matrix V V ℝ) :
    IsAlmostEquitablePartition π A ↔
      IsEquitablePartition π (quotientLaplacian π A.outLaplacian) A.outLaplacian := by
  have hcard : ∀ a : K, (clusterCard π a : ℝ) ≠ 0 := clusterCard_ne_zero hπ
  refine ⟨fun hAEP i b ↦ ?_, fun hEP a b hab i j hi hj ↦ ?_⟩
  · have hconst_ne : ∀ c : K, π i ≠ c → ∀ i' : V, π i' = π i →
        ∑ u ∈ univ.filter (fun u : V ↦ π u = c), A.outLaplacian i' u =
          ∑ u ∈ univ.filter (fun u : V ↦ π u = c), A.outLaplacian i u := by
      intro c hic i' hi'
      rw [sum_filter_outLaplacian_of_ne A π i hic, sum_filter_outLaplacian_of_ne A π i'
        (hi' ▸ hic)]
      exact congrArg Neg.neg (hAEP (π i) c hic i' i hi' rfl)
    have hconst : ∀ i' : V, π i' = π i →
        ∑ u ∈ univ.filter (fun u : V ↦ π u = b), A.outLaplacian i' u =
          ∑ u ∈ univ.filter (fun u : V ↦ π u = b), A.outLaplacian i u := by
      intro i' hi'
      by_cases hib : π i = b
      · subst hib
        rw [sum_filter_outLaplacian_self A π i, ← hi', sum_filter_outLaplacian_self A π i']
        refine sum_congr rfl fun c hc ↦ ?_
        have hic : π i' ≠ c := (mem_erase.mp hc).1.symm
        exact hAEP (π i') c hic i' i rfl hi'.symm
      · exact hconst_ne b hib i' hi'
    rw [quotientLaplacian_apply]
    have hsum : ∑ i' ∈ univ.filter (fun i' : V ↦ π i' = π i),
        ∑ u ∈ univ.filter (fun u : V ↦ π u = b), A.outLaplacian i' u =
        (clusterCard π (π i) : ℝ) *
          ∑ u ∈ univ.filter (fun u : V ↦ π u = b), A.outLaplacian i u := by
      rw [sum_congr rfl fun i' hi' ↦ hconst i' (mem_filter.mp hi').2, sum_const, nsmul_eq_mul,
        clusterCard_def]
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ (hcard (π i)), one_mul]
  · have hi_eq := hEP i b
    have hj_eq := hEP j b
    rw [hi] at hi_eq
    rw [hj] at hj_eq
    have hL_eq : ∑ u ∈ univ.filter (fun u : V ↦ π u = b), A.outLaplacian i u =
        ∑ u ∈ univ.filter (fun u : V ↦ π u = b), A.outLaplacian j u := hi_eq.trans hj_eq.symm
    rw [sum_filter_outLaplacian_of_ne A π i (hi ▸ hab),
      sum_filter_outLaplacian_of_ne A π j (hj ▸ hab)] at hL_eq
    linarith

/-- **Intertwining theorem (`L P^π = P^π L^π`)**: for a surjective cluster assignment `π : V → K`,
`π` is an almost equitable partition of `A : Matrix V V ℝ` if and only if
`A.outLaplacian * partitionIndicator ℝ π =`
`partitionIndicator ℝ π * quotientLaplacian π A.outLaplacian`. -/
theorem isAlmostEquitablePartition_iff_mul_partitionIndicator [Fintype K]
    {π : V → K} (hπ : Function.Surjective π) (A : Matrix V V ℝ) :
    IsAlmostEquitablePartition π A ↔
      A.outLaplacian * partitionIndicator ℝ π =
        partitionIndicator ℝ π * quotientLaplacian π A.outLaplacian := by
  rw [isAlmostEquitablePartition_iff_isEquitablePartition_outLaplacian hπ A]
  refine ⟨fun hEP ↦ ?_, fun hmul i b ↦ ?_⟩
  · ext i b
    have hLP : (A.outLaplacian * partitionIndicator ℝ π) i b =
        ∑ j ∈ univ.filter (fun j : V ↦ π j = b), A.outLaplacian i j := by
      rw [Matrix.mul_apply]
      simp only [partitionIndicator_apply, mul_ite, mul_one, mul_zero, sum_filter]
    have hPLq : (partitionIndicator ℝ π * quotientLaplacian π A.outLaplacian) i b =
        quotientLaplacian π A.outLaplacian (π i) b := by
      rw [Matrix.mul_apply]
      simp [partitionIndicator_apply]
    rw [hLP, hPLq, hEP i b]
  · have hij := congrFun (congrFun hmul i) b
    have hLP : (A.outLaplacian * partitionIndicator ℝ π) i b =
        ∑ j ∈ univ.filter (fun j : V ↦ π j = b), A.outLaplacian i j := by
      rw [Matrix.mul_apply]
      simp only [partitionIndicator_apply, mul_ite, mul_one, mul_zero, sum_filter]
    have hPLq : (partitionIndicator ℝ π * quotientLaplacian π A.outLaplacian) i b =
        quotientLaplacian π A.outLaplacian (π i) b := by
      rw [Matrix.mul_apply]
      simp [partitionIndicator_apply]
    rwa [hLP, hPLq] at hij

/-- **Invariant-subspace characterization**: for a surjective cluster assignment `π : V → K`,
`π` is an almost equitable partition of `A : Matrix V V ℝ` if and only if
`LinearMap.range (partitionIndicator ℝ π).mulVecLin` is `A.outLaplacian`-invariant. -/
theorem isAlmostEquitablePartition_iff_range_invariant [Fintype K]
    {π : V → K} (hπ : Function.Surjective π) (A : Matrix V V ℝ) :
    IsAlmostEquitablePartition π A ↔
      ∀ x ∈ LinearMap.range (partitionIndicator ℝ π).mulVecLin,
        A.outLaplacian *ᵥ x ∈ LinearMap.range (partitionIndicator ℝ π).mulVecLin := by
  rw [isAlmostEquitablePartition_iff_mul_partitionIndicator hπ A]
  refine ⟨?_, fun hinv ↦ ?_⟩
  · rintro hmul _ ⟨v, rfl⟩
    refine ⟨quotientLaplacian π A.outLaplacian *ᵥ v, ?_⟩
    change partitionIndicator ℝ π *ᵥ (quotientLaplacian π A.outLaplacian *ᵥ v) =
      A.outLaplacian *ᵥ (partitionIndicator ℝ π *ᵥ v)
    rw [mulVec_mulVec, ← hmul, ← mulVec_mulVec]
  · ext i b
    have hmem : partitionIndicator ℝ π *ᵥ (Pi.single b (1 : ℝ)) ∈
        LinearMap.range (partitionIndicator ℝ π).mulVecLin :=
      ⟨Pi.single b (1 : ℝ), rfl⟩
    obtain ⟨w, hw⟩ := hinv _ hmem
    have hcol : ∀ j : V, (A.outLaplacian * partitionIndicator ℝ π) j b =
        (A.outLaplacian *ᵥ (partitionIndicator ℝ π *ᵥ Pi.single b (1 : ℝ))) j := fun j ↦ by
      rw [mulVec_mulVec, mulVec_single_one]
      rfl
    have hw_eq : (A.outLaplacian * partitionIndicator ℝ π) i b = w (π i) := by
      have h1 := congrFun hw i
      rw [hcol i, ← h1]
      change (partitionIndicator ℝ π *ᵥ w) i = w (π i)
      simp
    have hP_col : ∀ j : V, (A.outLaplacian * partitionIndicator ℝ π) j b =
        ∑ u ∈ univ.filter (fun u : V ↦ π u = b), A.outLaplacian j u := fun j ↦ by
      rw [Matrix.mul_apply]
      simp only [partitionIndicator_apply, mul_ite, mul_one, mul_zero, sum_filter]
    have hw_val : w (π i) = quotientLaplacian π A.outLaplacian (π i) b := by
      rw [quotientLaplacian_apply]
      have hsum : ∑ j ∈ univ.filter (fun j : V ↦ π j = π i),
          ∑ u ∈ univ.filter (fun u : V ↦ π u = b), A.outLaplacian j u =
          (clusterCard π (π i) : ℝ) * w (π i) := by
        have hcongr : ∀ j ∈ univ.filter (fun j : V ↦ π j = π i),
            ∑ u ∈ univ.filter (fun u : V ↦ π u = b), A.outLaplacian j u = w (π i) := by
          intro j hj
          have hj_eq := congrFun hw j
          have h2 : (A.outLaplacian * partitionIndicator ℝ π) j b = w (π j) := by
            rw [hcol j, ← hj_eq]
            change (partitionIndicator ℝ π *ᵥ w) j = w (π j)
            simp
          rw [← hP_col j, h2, (mem_filter.mp hj).2]
        rw [sum_congr rfl hcongr, sum_const, nsmul_eq_mul, clusterCard_def]
      rw [hsum, ← mul_assoc, inv_mul_cancel₀ (clusterCard_ne_zero hπ (π i)), one_mul]
    have hPLq : (partitionIndicator ℝ π * quotientLaplacian π A.outLaplacian) i b =
        quotientLaplacian π A.outLaplacian (π i) b := by
      rw [Matrix.mul_apply]
      simp [partitionIndicator_apply]
    rw [hw_eq, hw_val, hPLq]

/-- **Quotient eigenvector lifting**: if `π : V → K` is a surjective almost equitable partition of
`A : Matrix V V ℝ`, then for every `v : K → ℝ` and `μ : ℝ`,
`quotientLaplacian π A.outLaplacian *ᵥ v = μ • v` if and only if
`A.outLaplacian *ᵥ (partitionIndicator ℝ π *ᵥ v) = μ • (partitionIndicator ℝ π *ᵥ v)`. -/
theorem quotientLaplacian_mulVec_iff_partitionIndicator_mulVec [Fintype K]
    {π : V → K} (hπ : Function.Surjective π) {A : Matrix V V ℝ}
    (hAEP : IsAlmostEquitablePartition π A) (v : K → ℝ) (μ : ℝ) :
    quotientLaplacian π A.outLaplacian *ᵥ v = μ • v ↔
      A.outLaplacian *ᵥ (partitionIndicator ℝ π *ᵥ v) =
        μ • (partitionIndicator ℝ π *ᵥ v) := by
  have hmul := (isAlmostEquitablePartition_iff_mul_partitionIndicator hπ A).mp hAEP
  have h1 : A.outLaplacian *ᵥ (partitionIndicator ℝ π *ᵥ v) =
      partitionIndicator ℝ π *ᵥ (quotientLaplacian π A.outLaplacian *ᵥ v) := by
    rw [mulVec_mulVec, hmul, ← mulVec_mulVec]
  have h2 : μ • (partitionIndicator ℝ π *ᵥ v) = partitionIndicator ℝ π *ᵥ (μ • v) := by
    rw [mulVec_smul]
  rw [h1, h2]
  exact (partitionIndicator_mulVec_injective hπ).eq_iff.symm

end QuotientCharacterization

/-! ### 4. Quotient Diagonalizability and Orthonormal Structural Sub-Basis -/

section StructuralSubBasis

/-- Normalized cluster indicator vector `e_c ∈ EuclideanSpace ℝ V` taking value
`(clusterCard π c)⁻¹/²` on vertices in cluster `c` and `0` elsewhere. -/
@[expose]
noncomputable def clusterUnitVec {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (c : K) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun i : V ↦ if π i = c then (Real.sqrt (clusterCard π c : ℝ))⁻¹ else 0)

@[simp]
theorem clusterUnitVec_apply {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (c : K) (i : V) :
    (clusterUnitVec π c).ofLp i =
      if π i = c then (Real.sqrt (clusterCard π c : ℝ))⁻¹ else 0 := rfl

/-- When `π : V → K` is surjective, `{clusterUnitVec π c}_{c : K}` is an orthonormal family in
`EuclideanSpace ℝ V`. -/
theorem orthonormal_clusterUnitVec {V K : Type*} [Fintype V] [DecidableEq K]
    {π : V → K} (hπ : Function.Surjective π) :
    Orthonormal ℝ (clusterUnitVec π) := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, clusterUnitVec_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hdiag : (∑ i : V, (if π i = a then (Real.sqrt (clusterCard π a : ℝ))⁻¹ else 0) *
        (if π i = a then (Real.sqrt (clusterCard π a : ℝ))⁻¹ else 0)) =
        ∑ _i ∈ univ.filter (fun i : V ↦ π i = a),
          (Real.sqrt (clusterCard π a : ℝ))⁻¹ * (Real.sqrt (clusterCard π a : ℝ))⁻¹ := by
      rw [Finset.sum_filter]
      refine sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    have hsum : ∑ _i ∈ univ.filter (fun i : V ↦ π i = a),
        (Real.sqrt (clusterCard π a : ℝ))⁻¹ * (Real.sqrt (clusterCard π a : ℝ))⁻¹ =
        (clusterCard π a : ℝ) *
          ((Real.sqrt (clusterCard π a : ℝ))⁻¹ * (Real.sqrt (clusterCard π a : ℝ))⁻¹) := by
      rw [sum_const, nsmul_eq_mul, clusterCard_def]
    calc
      ∑ i : V, (if π i = a then (Real.sqrt (clusterCard π a : ℝ))⁻¹ else 0) *
          (if π i = a then (Real.sqrt (clusterCard π a : ℝ))⁻¹ else 0)
          = (clusterCard π a : ℝ) *
              ((Real.sqrt (clusterCard π a : ℝ))⁻¹ * (Real.sqrt (clusterCard π a : ℝ))⁻¹) :=
              hdiag.trans hsum
      _ = (clusterCard π a : ℝ) *
            (Real.sqrt (clusterCard π a : ℝ) * Real.sqrt (clusterCard π a : ℝ))⁻¹ := by ring
      _ = (clusterCard π a : ℝ) * (clusterCard π a : ℝ)⁻¹ := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
      _ = 1 := mul_inv_cancel₀ (clusterCard_ne_zero hπ a)
  · simp only [hab, ↓reduceIte]
    exact sum_eq_zero fun i _ ↦ by
      split_ifs with h1 h2
      · exact absurd (h2.symm.trans h1) hab
      · simp
      · simp
      · simp

/-- The cluster-constant subspace `{x : EuclideanSpace ℝ V | ∀ i j, π i = π j → x i = x j}` in
`EuclideanSpace ℝ V`. -/
@[expose]
def clusterConstSubmodule {V K : Type*} (π : V → K) : Submodule ℝ (EuclideanSpace ℝ V) where
  carrier := {x | ∀ i j : V, π i = π j → x i = x j}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy i j hij := by simp [hx i j hij, hy i j hij]
  smul_mem' c x hx i j hij := by simp [hx i j hij]

@[simp]
theorem mem_clusterConstSubmodule_iff {V K : Type*} (π : V → K) (x : EuclideanSpace ℝ V) :
    x ∈ clusterConstSubmodule π ↔ ∀ i j : V, π i = π j → x i = x j := Iff.rfl

/-- For a surjective cluster map `π : V → K`, `clusterConstSubmodule π` is spanned by the
orthonormal family `{clusterUnitVec π c}_{c : K}`. -/
theorem span_clusterUnitVec_eq_clusterConstSubmodule {V K : Type*}
    [Fintype V] [DecidableEq K]
    {π : V → K} (hπ : Function.Surjective π) :
    Submodule.span ℝ (Set.range (clusterUnitVec π)) = clusterConstSubmodule π := by
  have hfinK : Finite K := Finite.of_surjective π hπ
  let _ : Fintype K := Fintype.ofFinite K
  refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
  · rintro _ ⟨c, rfl⟩ i j hij
    simp [clusterUnitVec_apply, hij]
  · have hdecomp : x = ∑ c : K, (∑ i ∈ univ.filter (fun i : V ↦ π i = c), x i) •
        ((Real.sqrt (clusterCard π c : ℝ))⁻¹ • clusterUnitVec π c) := by
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      have hterm : ∀ c : K, ((∑ j ∈ univ.filter (fun j : V ↦ π j = c), x j) •
          ((Real.sqrt (clusterCard π c : ℝ))⁻¹ • clusterUnitVec π c)).ofLp i =
          if π i = c then (∑ j ∈ univ.filter (fun j : V ↦ π j = c), x j) *
            ((Real.sqrt (clusterCard π c : ℝ))⁻¹ *
              (Real.sqrt (clusterCard π c : ℝ))⁻¹) else 0 := fun c ↦ by
        rw [WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul, clusterUnitVec_apply]
        split_ifs <;> ring
      simp_rw [hterm]
      rw [sum_eq_single (π i)]
      · simp only [↓reduceIte]
        have hconst : ∀ j ∈ univ.filter (fun j : V ↦ π j = π i), x j = x i :=
          fun j hj ↦ hx j i (mem_filter.mp hj).2
        rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
        have hpos : (0 : ℝ) < clusterCard π (π i) := Nat.cast_pos.mpr (clusterCard_pos hπ (π i))
        have hcardeq : (univ.filter fun j : V ↦ π j = π i).card = clusterCard π (π i) := rfl
        rw [hcardeq]
        have hcancel :
            (clusterCard π (π i) : ℝ) * x.ofLp i *
              ((Real.sqrt (clusterCard π (π i) : ℝ))⁻¹ *
                (Real.sqrt (clusterCard π (π i) : ℝ))⁻¹) = x.ofLp i := by
          calc
            (clusterCard π (π i) : ℝ) * x.ofLp i *
                ((Real.sqrt (clusterCard π (π i) : ℝ))⁻¹ *
                  (Real.sqrt (clusterCard π (π i) : ℝ))⁻¹)
                = x.ofLp i * ((clusterCard π (π i) : ℝ) *
                    (Real.sqrt (clusterCard π (π i) : ℝ) *
                      Real.sqrt (clusterCard π (π i) : ℝ))⁻¹) := by ring
            _ = x.ofLp i * ((clusterCard π (π i) : ℝ) * (clusterCard π (π i) : ℝ)⁻¹) := by
                  rw [Real.mul_self_sqrt hpos.le]
            _ = x.ofLp i := by rw [mul_inv_cancel₀ hpos.ne', mul_one]
        exact hcancel.symm
      · intro c _ hci
        rw [ite_eq_right_iff]
        exact fun h ↦ absurd h hci.symm
      · intro hi
        exact absurd (mem_univ (π i)) hi
    rw [hdecomp]
    exact Submodule.sum_mem _ fun c _ ↦
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩))

/-- Every vector in `clusterConstSubmodule π` is of the form
`WithLp.toLp 2 (partitionIndicator ℝ π *ᵥ v)` for some cluster vector `v : K → ℝ`. -/
theorem mem_clusterConstSubmodule_iff_exists_mulVec {V K : Type*} [Fintype K] [DecidableEq K]
    {π : V → K} (hπ : Function.Surjective π) (x : EuclideanSpace ℝ V) :
    x ∈ clusterConstSubmodule π ↔
      ∃ v : K → ℝ, x = WithLp.toLp 2 (partitionIndicator ℝ π *ᵥ v) := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · refine ⟨fun c ↦ x (Classical.choose (hπ c)), ?_⟩
    ext i
    simp only [partitionIndicator_mulVec, Function.comp_apply]
    exact hx i (Classical.choose (hπ (π i))) (Classical.choose_spec (hπ (π i))).symm
  · rintro ⟨v, rfl⟩ i j hij
    simp [hij]

/-- For a symmetric weight matrix `A : Matrix V V ℝ`, the symmetrized quotient Laplacian
`symmetrizedEquitableQuotient π (quotientLaplacian π A.outLaplacian)` is symmetric (even when `π`
is not an AEP). -/
theorem isSymm_symmetrized_quotientLaplacian {V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] {A : Matrix V V ℝ} (hA : A.IsSymm) (π : V → K) :
    (symmetrizedEquitableQuotient π (quotientLaplacian π A.outLaplacian)).IsSymm := by
  have hLs : A.outLaplacian.IsSymm := (isSymm_outLaplacian_iff A).mpr hA
  ext a b
  simp only [transpose_apply, symmetrizedEquitableQuotient_apply, quotientLaplacian_apply]
  set ca : ℝ := (clusterCard π a : ℝ)
  set cb : ℝ := (clusterCard π b : ℝ)
  have hsum_eq :
      ∑ i ∈ univ.filter (fun i : V ↦ π i = a),
        ∑ j ∈ univ.filter (fun j : V ↦ π j = b), A.outLaplacian i j =
      ∑ i ∈ univ.filter (fun i : V ↦ π i = b),
        ∑ j ∈ univ.filter (fun j : V ↦ π j = a), A.outLaplacian i j := by
    have hsplit : ∀ (c d : K),
        ∑ i ∈ univ.filter (fun i : V ↦ π i = c),
          ∑ j ∈ univ.filter (fun j : V ↦ π j = d), A.outLaplacian i j =
        ∑ i : V, ∑ j : V, if π i = c ∧ π j = d then A.outLaplacian i j else 0 := fun c d ↦ by
      rw [Finset.sum_filter]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter]
      by_cases hic : π i = c
      · simp [hic]
      · simp [hic]
    rw [hsplit a b, hsplit b a, Finset.sum_comm]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : π i = a <;> by_cases h2 : π j = b
    · simp only [h1, h2, and_self, ↓reduceIte]
      exact (hLs.apply i j).symm
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  change Real.sqrt cb * (cb⁻¹ * _) / Real.sqrt ca = Real.sqrt ca * (ca⁻¹ * _) / Real.sqrt cb
  rw [hsum_eq]
  set S : ℝ := ∑ i ∈ univ.filter (fun i : V ↦ π i = b),
    ∑ j ∈ univ.filter (fun j : V ↦ π j = a), A.outLaplacian i j
  by_cases ha0 : ca = 0
  · simp [ha0]
  · by_cases hb0 : cb = 0
    · simp [hb0]
    · have hsa : Real.sqrt ca ≠ 0 :=
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm ha0))).ne'
      have hsb : Real.sqrt cb ≠ 0 :=
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hb0))).ne'
      have hsqa : Real.sqrt ca * Real.sqrt ca = ca := Real.mul_self_sqrt (Nat.cast_nonneg _)
      have hsqb : Real.sqrt cb * Real.sqrt cb = cb := Real.mul_self_sqrt (Nat.cast_nonneg _)
      calc
        Real.sqrt cb * (cb⁻¹ * S) / Real.sqrt ca
            = Real.sqrt cb * ((Real.sqrt cb * Real.sqrt cb)⁻¹ * S) / Real.sqrt ca := by rw [hsqb]
        _ = (Real.sqrt cb * (Real.sqrt cb)⁻¹) * ((Real.sqrt cb)⁻¹ * S) / Real.sqrt ca := by ring
        _ = 1 * ((Real.sqrt cb)⁻¹ * S) / Real.sqrt ca := by rw [mul_inv_cancel₀ hsb]
        _ = (Real.sqrt ca * (Real.sqrt ca)⁻¹) * ((Real.sqrt ca)⁻¹ * S) / Real.sqrt cb := by
              rw [mul_inv_cancel₀ hsa]; ring
        _ = Real.sqrt ca * ((Real.sqrt ca * Real.sqrt ca)⁻¹ * S) / Real.sqrt cb := by ring
        _ = Real.sqrt ca * (ca⁻¹ * S) / Real.sqrt cb := by rw [hsqa]

/-- **Quotient Laplacian diagonalizability & orthonormal lifted basis**: for any symmetric weight
matrix `A : Matrix V V ℝ` and surjective cluster map `π : V → K`,
`quotientLaplacian π A.outLaplacian` admits a basis `u : Basis K ℝ (K → ℝ)` of eigenvectors with
real eigenvalues `μ : K → ℝ` whose lifts `WithLp.toLp 2 (partitionIndicator ℝ π *ᵥ u c)` are
orthonormal in `EuclideanSpace ℝ V` and span `clusterConstSubmodule π`. -/
theorem exists_eigenvector_basis_quotientLaplacian {V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] {A : Matrix V V ℝ} (hA : A.IsSymm)
    {π : V → K} (hπ : Function.Surjective π) :
    ∃ (u : Basis K ℝ (K → ℝ)) (μ : K → ℝ),
      (∀ c : K, quotientLaplacian π A.outLaplacian *ᵥ u c = μ c • u c) ∧
      Orthonormal ℝ (fun c : K ↦ WithLp.toLp 2 (partitionIndicator ℝ π *ᵥ u c)) ∧
      Submodule.span ℝ (Set.range fun c : K ↦ WithLp.toLp 2 (partitionIndicator ℝ π *ᵥ u c)) =
        clusterConstSubmodule π := by
  set L := A.outLaplacian
  set Lq := quotientLaplacian π L
  set M := symmetrizedEquitableQuotient π Lq
  have hM_herm : M.IsHermitian :=
    isHermitian_iff_isSymm.mpr (isSymm_symmetrized_quotientLaplacian hA π)
  let q := hM_herm.eigenvectorBasis
  let μ := hM_herm.eigenvalues
  let d : K → ℝ := fun c ↦ Real.sqrt (clusterCard π c : ℝ)
  have hd_pos : ∀ c : K, 0 < d c := fun c ↦
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (clusterCard_pos hπ c))
  let uFun : K → (K → ℝ) := fun c a ↦ (d a)⁻¹ * (q c).ofLp a
  have hLq_u : ∀ c : K, Lq *ᵥ uFun c = μ c • uFun c := by
    intro c
    have hMq : M *ᵥ ⇑(q c) = μ c • ⇑(q c) := hM_herm.mulVec_eigenvectorBasis c
    ext a
    have ha := congrFun hMq a
    simp only [mulVec, dotProduct, M, symmetrizedEquitableQuotient_apply, ← clusterCard_def,
      Pi.smul_apply, smul_eq_mul, d, uFun] at ha ⊢
    have hsum : ∑ b : K, d a * Lq a b / d b * (q c).ofLp b =
        d a * ∑ b : K, Lq a b * ((d b)⁻¹ * (q c).ofLp b) := by
      rw [mul_sum]
      refine sum_congr rfl fun b _ ↦ by ring
    rw [hsum] at ha
    calc
      ∑ b : K, Lq a b * ((d b)⁻¹ * (q c).ofLp b)
          = (d a)⁻¹ * (d a * ∑ b : K, Lq a b * ((d b)⁻¹ * (q c).ofLp b)) := by
              rw [← mul_assoc, inv_mul_cancel₀ (hd_pos a).ne', one_mul]
      _ = (d a)⁻¹ * (μ c * (q c).ofLp a) := by rw [ha]
      _ = μ c * ((d a)⁻¹ * (q c).ofLp a) := by ring
  have hP_lift : ∀ c : K,
      WithLp.toLp 2 (partitionIndicator ℝ π *ᵥ uFun c) =
        ∑ a : K, (q c).ofLp a • clusterUnitVec π a := by
    intro c
    ext i
    rw [PiLp.toLp_apply, partitionIndicator_mulVec, Function.comp_apply,
      WithLp.ofLp_sum, Finset.sum_apply]
    have hsm : ∀ a : K, ((q c).ofLp a • clusterUnitVec π a).ofLp i =
        if π i = a then (q c).ofLp a * (d a)⁻¹ else 0 := fun a ↦ by
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, clusterUnitVec_apply]
      split_ifs <;> simp [d]
    simp_rw [hsm]
    rw [sum_eq_single (π i)]
    · simp only [↓reduceIte, uFun]; ring
    · intro a _ hai
      rw [ite_eq_right_iff]
      exact fun h ↦ absurd h hai.symm
    · intro hi
      exact absurd (mem_univ (π i)) hi
  have hoc : ∀ a b : K, ⟪clusterUnitVec π a, clusterUnitVec π b⟫_ℝ = if a = b then 1 else 0 :=
    orthonormal_iff_ite.mp (orthonormal_clusterUnitVec hπ)
  have hortho : Orthonormal ℝ (fun c : K ↦ WithLp.toLp 2 (partitionIndicator ℝ π *ᵥ uFun c)) := by
    rw [orthonormal_iff_ite]
    intro c₁ c₂
    rw [hP_lift c₁, hP_lift c₂]
    simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial, hoc, mul_ite, mul_one, mul_zero]
    have hq_inner : ∑ a : K, ∑ x : K, (if x = a then (q c₁).ofLp x * (q c₂).ofLp a else 0) =
        ⟪q c₁, q c₂⟫_ℝ := by
      have hsingle : ∀ a : K, (∑ x : K, if x = a then (q c₁).ofLp x * (q c₂).ofLp a else 0) =
          (q c₁).ofLp a * (q c₂).ofLp a := fun a ↦ by simp
      simp_rw [hsingle]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp [mul_comm]
    have hcollapse : (∑ x : K, ∑ x_1 : K,
        if x_1 = x then (q c₂).ofLp x * (q c₁).ofLp x_1 else 0) =
        ∑ x : K, ∑ x_1 : K, if x_1 = x then (q c₁).ofLp x_1 * (q c₂).ofLp x else 0 := by
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun x₁ _ ↦ ?_
      split_ifs <;> ring
    have hq_inner' : (∑ x : K, (q c₂).ofLp x * ∑ x_1 : K, if x_1 = x then (q c₁).ofLp x_1 else 0) =
        ⟪q c₁, q c₂⟫_ℝ := by
      rw [← hq_inner, ← hcollapse]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun x₁ _ ↦ by split_ifs <;> ring
    rw [hq_inner']
    exact orthonormal_iff_ite.mp q.orthonormal c₁ c₂
  have hspan_lift :
      Submodule.span ℝ (Set.range fun c : K ↦ WithLp.toLp 2 (partitionIndicator ℝ π *ᵥ uFun c)) =
        clusterConstSubmodule π := by
    rw [← span_clusterUnitVec_eq_clusterConstSubmodule hπ]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨c, rfl⟩
      exact (congrArg (· ∈ Submodule.span ℝ (Set.range (clusterUnitVec π))) (hP_lift c)).mpr
        (Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))
    · rintro _ ⟨a, rfl⟩
      have ha_eq : clusterUnitVec π a =
          ∑ c : K, (q c).ofLp a • WithLp.toLp 2 (partitionIndicator ℝ π *ᵥ uFun c) := by
        ext i
        rw [clusterUnitVec_apply, WithLp.ofLp_sum, Finset.sum_apply]
        have hterm : ∀ c : K,
            ((q c).ofLp a • WithLp.toLp 2 (partitionIndicator ℝ π *ᵥ uFun c)).ofLp i =
              (q c).ofLp a * ((Real.sqrt (clusterCard π (π i) : ℝ))⁻¹ * (q c).ofLp (π i)) :=
          fun c ↦ by
            rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.toLp_apply,
              partitionIndicator_mulVec]
            rfl
        simp_rw [hterm]
        have hdot : ∑ c : K, (q c).ofLp a * ((Real.sqrt (clusterCard π (π i) : ℝ))⁻¹ *
            (q c).ofLp (π i)) =
            (Real.sqrt (clusterCard π (π i) : ℝ))⁻¹ *
              ∑ c : K, (q c).ofLp a * (q c).ofLp (π i) := by
          rw [mul_sum]
          refine sum_congr rfl fun c _ ↦ by ring
        have hq_row : ∑ c : K, (q c).ofLp a * (q c).ofLp (π i) = if a = π i then 1 else 0 := by
          have hid := q.sum_inner_mul_inner (EuclideanSpace.single a (1 : ℝ))
            (EuclideanSpace.single (π i) (1 : ℝ))
          have hLHS : ∑ c : K, ⟪EuclideanSpace.single a (1 : ℝ), q c⟫_ℝ *
              ⟪q c, EuclideanSpace.single (π i) (1 : ℝ)⟫_ℝ =
              ∑ c : K, (q c).ofLp a * (q c).ofLp (π i) := by
            refine sum_congr rfl fun c _ ↦ ?_
            rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
            simp
          have hRHS : ⟪EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single (π i) (1 : ℝ)⟫_ℝ =
              if a = π i then 1 else 0 := by
            rw [EuclideanSpace.inner_single_right]
            simp only [starRingEnd_apply, star_trivial, one_mul]
            change ((EuclideanSpace.single a (1 : ℝ)).ofLp (π i)) = if a = π i then 1 else 0
            have h1 : (EuclideanSpace.single a (1 : ℝ)).ofLp (π i) = if π i = a then 1 else 0 := by
              rw [EuclideanSpace.single, PiLp.single_apply]
            rw [h1]
            simp [eq_comm]
          exact hLHS.symm.trans (hid.trans hRHS)
        rw [hdot, hq_row]
        by_cases hai : a = π i
        · subst hai; simp
        · simp [hai, Ne.symm hai]
      rw [ha_eq]
      exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  have hu_lin : LinearIndependent ℝ uFun := by
    refine LinearIndependent.of_comp
      ((WithLp.linearEquiv 2 ℝ (V → ℝ)).symm.toLinearMap.comp
        (partitionIndicator ℝ π).mulVecLin) ?_
    simpa [Function.comp_def] using hortho.linearIndependent
  have hu_span : ⊤ ≤ Submodule.span ℝ (Set.range uFun) := by
    by_cases hK : Nonempty K
    · have hfin : Module.finrank ℝ (K → ℝ) = Fintype.card K := by simp
      exact (hu_lin.span_eq_top_of_card_eq_finrank hfin.symm).ge
    · intro x _
      have h0 : x = 0 := funext fun c ↦ False.elim (hK ⟨c⟩)
      rw [h0]
      exact Submodule.zero_mem _
  let uBasis : Basis K ℝ (K → ℝ) := Basis.mk hu_lin hu_span
  have huBasis_coe : ∀ c : K, uBasis c = uFun c := fun c ↦ by
    simp [uBasis]
  refine ⟨uBasis, μ, ?_, ?_, ?_⟩
  · intro c; rw [huBasis_coe c]; exact hLq_u c
  · simpa [huBasis_coe] using hortho
  · simpa [huBasis_coe] using hspan_lift

/-- **Orthonormal structural eigenvector sub-basis theorem**: for any symmetric weight matrix
`A : Matrix V V ℝ` and surjective almost equitable partition `π : V → K`, there exist an
orthonormal eigenbasis `v : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)` of `A.outLaplacian` with
eigenvalues `ev : V → ℝ`, an embedding `ι : K ↪ V`, and a quotient eigenbasis
`u : Basis K ℝ (K → ℝ)` such that:
1. every `v r` is an eigenvector of `A.outLaplacian` with eigenvalue `ev r`;
2. for every cluster index `c : K`, `(u c, ev (ι c))` is an eigenpair of
   `quotientLaplacian π A.outLaplacian` and `⇑(v (ι c)) = partitionIndicator ℝ π *ᵥ u c`;
3. `Submodule.span ℝ (Set.range fun c : K ↦ v (ι c)) = clusterConstSubmodule π`;
4. every non-structural eigenvector `v r` (`r ∉ Set.range ι`) is orthogonal to all vectors in
   `clusterConstSubmodule π`. -/
theorem exists_orthonormal_eigenbasis_extending_quotient {V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] {A : Matrix V V ℝ} (hA : A.IsSymm)
    {π : V → K} (hπ : Function.Surjective π) (hAEP : IsAlmostEquitablePartition π A) :
    ∃ (v : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) (ev : V → ℝ) (ι : K ↪ V)
      (u : Basis K ℝ (K → ℝ)),
      (∀ r : V, A.outLaplacian *ᵥ ⇑(v r) = ev r • ⇑(v r)) ∧
      (∀ c : K, quotientLaplacian π A.outLaplacian *ᵥ u c = ev (ι c) • u c ∧
        ⇑(v (ι c)) = partitionIndicator ℝ π *ᵥ u c) ∧
      Submodule.span ℝ (Set.range fun c : K ↦ v (ι c)) = clusterConstSubmodule π ∧
      (∀ r : V, r ∉ Set.range ι → ∀ x ∈ clusterConstSubmodule π, ⟪x, v r⟫_ℝ = 0) := by
  obtain ⟨u, μ, hLq_u, hortho_u, hspan_u⟩ := exists_eigenvector_basis_quotientLaplacian hA hπ
  set L := A.outLaplacian
  set S : Submodule ℝ (EuclideanSpace ℝ V) := clusterConstSubmodule π
  have hL_herm : L.IsHermitian := isHermitian_iff_isSymm.mpr ((isSymm_outLaplacian_iff A).mpr hA)
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := L.toEuclideanLin
  have hT_symm : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hL_herm
  have hS_inv : ∀ x ∈ S, T x ∈ S := by
    intro x hx
    obtain ⟨w, rfl⟩ := (mem_clusterConstSubmodule_iff_exists_mulVec hπ x).mp hx
    have hmem : L *ᵥ (partitionIndicator ℝ π *ᵥ w) ∈
        LinearMap.range (partitionIndicator ℝ π).mulVecLin :=
      (isAlmostEquitablePartition_iff_range_invariant hπ A).mp hAEP
        (partitionIndicator ℝ π *ᵥ w) ⟨w, rfl⟩
    obtain ⟨w', hw'⟩ := hmem
    refine (mem_clusterConstSubmodule_iff_exists_mulVec hπ _).mpr ⟨w', ?_⟩
    ext i
    exact (congrFun hw' i).symm
  have hSperp_inv : ∀ y ∈ Sᗮ, T y ∈ Sᗮ := by
    intro y hy x hx
    rw [← hT_symm x y]
    exact hy (T x) (hS_inv x hx)
  let Tperp : Sᗮ →ₗ[ℝ] Sᗮ := T.restrict hSperp_inv
  have hTperp_symm : Tperp.IsSymmetric := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ hT_symm x y
  let m := Module.finrank ℝ Sᗮ
  let qPerp := hTperp_symm.eigenvectorBasis (rfl : Module.finrank ℝ Sᗮ = m)
  let μPerp := hTperp_symm.eigenvalues (rfl : Module.finrank ℝ Sᗮ = m)
  let wStruct : K → EuclideanSpace ℝ V := fun c ↦ WithLp.toLp 2 (partitionIndicator ℝ π *ᵥ u c)
  let wPerp : Fin m → EuclideanSpace ℝ V := fun j ↦ (qPerp j : EuclideanSpace ℝ V)
  have hwStruct_mem : ∀ c : K, wStruct c ∈ S := fun c ↦ by
    rw [← hspan_u]
    exact Submodule.subset_span ⟨c, rfl⟩
  have hwPerp_mem : ∀ j : Fin m, wPerp j ∈ Sᗮ := fun j ↦ (qPerp j).2
  have hwPerp_ortho : Orthonormal ℝ wPerp := by
    rw [orthonormal_iff_ite]
    intro i j
    exact orthonormal_iff_ite.mp qPerp.orthonormal i j
  have hwCombined_ortho : Orthonormal ℝ (Sum.elim wStruct wPerp) := by
    rw [orthonormal_iff_ite]
    rintro (c₁ | j₁) (c₂ | j₂)
    · simpa [wStruct] using orthonormal_iff_ite.mp hortho_u c₁ c₂
    · simp [(hwPerp_mem j₂) (wStruct c₁) (hwStruct_mem c₁)]
    · rw [real_inner_comm]
      simp [(hwPerp_mem j₁) (wStruct c₂) (hwStruct_mem c₂)]
    · simpa using orthonormal_iff_ite.mp hwPerp_ortho j₁ j₂
  have hcard_S : Module.finrank ℝ S = Fintype.card K := by
    rw [← hspan_u]
    exact finrank_span_eq_card hortho_u.linearIndependent
  have hcard_sum : Fintype.card V = Fintype.card (K ⊕ Fin m) := by
    have hadd := Submodule.finrank_add_finrank_orthogonal S
    rw [finrank_euclideanSpace, hcard_S] at hadd
    simpa [m] using hadd.symm
  let e : V ≃ K ⊕ Fin m := Fintype.equivOfCardEq hcard_sum
  have hspan_top : ⊤ ≤ Submodule.span ℝ (Set.range (Sum.elim wStruct wPerp ∘ e)) := by
    have hrange : Set.range (Sum.elim wStruct wPerp ∘ e) =
        Set.range wStruct ∪ Set.range wPerp := by
      ext x
      simp only [Set.mem_range, Function.comp_apply, Set.mem_union]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, rfl⟩
        cases h : e r with
        | inl c => exact Or.inl ⟨c, rfl⟩
        | inr j => exact Or.inr ⟨j, rfl⟩
      · rintro (⟨c, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨e.symm (Sum.inl c), by simp⟩
        · exact ⟨e.symm (Sum.inr j), by simp⟩
    rw [hrange, Submodule.span_union, hspan_u]
    have hspan_perp : Submodule.span ℝ (Set.range wPerp) = Sᗮ := by
      refine le_antisymm (Submodule.span_le.mpr ?_) fun y hy ↦ ?_
      · rintro _ ⟨j, rfl⟩; exact hwPerp_mem j
      · have hrepr : ∑ j : Fin m, (qPerp.repr ⟨y, hy⟩).ofLp j • qPerp j = ⟨y, hy⟩ :=
          qPerp.sum_repr ⟨y, hy⟩
        have hy_eq : y = ∑ j : Fin m, (qPerp.repr ⟨y, hy⟩).ofLp j • wPerp j := by
          simpa [wPerp] using (congrArg Subtype.val hrepr).symm
        rw [hy_eq]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [hspan_perp]
    intro x _
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := S) x
    exact Submodule.add_mem _ (Submodule.mem_sup_left hy) (Submodule.mem_sup_right hz)
  let v := OrthonormalBasis.mk (hwCombined_ortho.comp e e.injective) hspan_top
  let ev : V → ℝ := Sum.elim μ μPerp ∘ e
  let ι : K ↪ V := ⟨fun c ↦ e.symm (Sum.inl c), e.symm.injective.comp Sum.inl_injective⟩
  refine ⟨v, ev, ι, u, ?_, ?_, ?_, ?_⟩
  · intro r
    have hv_eq : v r = Sum.elim wStruct wPerp (e r) := by
      simp [v]
    cases hr : e r with
    | inl c =>
      have hv_c : ⇑(v r) = partitionIndicator ℝ π *ᵥ u c := by
        rw [hv_eq, hr]
        rfl
      have hev_c : ev r = μ c := by simp [ev, hr]
      rw [hv_c, hev_c]
      exact (quotientLaplacian_mulVec_iff_partitionIndicator_mulVec hπ hAEP (u c) (μ c)).mp
        (hLq_u c)
    | inr j =>
      have hv_j : v r = wPerp j := by rw [hv_eq, hr]; rfl
      have hev_j : ev r = μPerp j := by simp [ev, hr]
      have hTq := hTperp_symm.apply_eigenvectorBasis (rfl : Module.finrank ℝ Sᗮ = m) j
      have hTq' : T (wPerp j) = μPerp j • wPerp j := congrArg Subtype.val hTq
      rw [hv_j, hev_j]
      ext i
      simpa [T, L] using congrArg (fun z : EuclideanSpace ℝ V ↦ z i) hTq'
  · intro c
    have hvc : ⇑(v (ι c)) = partitionIndicator ℝ π *ᵥ u c := by
      have hv_eq : v (ι c) = Sum.elim wStruct wPerp (e (ι c)) := by
        simp [v]
      have heι : e (ι c) = Sum.inl c := e.apply_symm_apply (Sum.inl c)
      rw [hv_eq, heι]
      rfl
    have hev_c : ev (ι c) = μ c := by simp [ev, ι]
    rw [hev_c]
    exact ⟨hLq_u c, hvc⟩
  · have hrange_ι : (Set.range fun c : K ↦ v (ι c)) = Set.range wStruct := by
      ext x
      simp only [Set.mem_range]
      refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
      · rw [← hc]
        have hv_eq : v (ι c) = Sum.elim wStruct wPerp (e (ι c)) := by
          simp [v]
        rw [hv_eq, show e (ι c) = Sum.inl c from e.apply_symm_apply (Sum.inl c)]
        rfl
      · rw [← hc]
        have hv_eq : v (ι c) = Sum.elim wStruct wPerp (e (ι c)) := by
          simp [v]
        rw [hv_eq, show e (ι c) = Sum.inl c from e.apply_symm_apply (Sum.inl c)]
        rfl
    rw [hrange_ι, hspan_u]
  · intro r hr x hx
    have hv_eq : v r = Sum.elim wStruct wPerp (e r) := by
      simp [v]
    cases her : e r with
    | inl c =>
      exfalso
      apply hr
      refine ⟨c, ?_⟩
      apply e.injective
      rw [show e (ι c) = Sum.inl c from e.apply_symm_apply (Sum.inl c), her]
    | inr j =>
      have hv_j : v r = wPerp j := by rw [hv_eq, her]; rfl
      rw [hv_j]
      exact (hwPerp_mem j) x hx

end StructuralSubBasis

/-! ### 5. Unweighted SimpleGraph Bridge -/

section SimpleGraphBridge

/-- A cluster map `π : V → K` is an **almost equitable partition** of a simple graph `G` if
for every `a ≠ b` and all `i, j` with `π i = a` and `π j = a`, `i` and `j` have the same number of
neighbors in cluster `b`. -/
@[expose]
def _root_.SimpleGraph.IsAlmostEquitablePartition {V K : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq K] (π : V → K) (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (a b : K), a ≠ b → ∀ i j : V, π i = a → π j = a →
    (G.neighborFinset i ∩ univ.filter (fun u : V ↦ π u = b)).card =
      (G.neighborFinset j ∩ univ.filter (fun u : V ↦ π u = b)).card

/-- Equivalence between `SimpleGraph.IsAlmostEquitablePartition π G` and
`Matrix.IsAlmostEquitablePartition π (G.adjMatrix R)` over any `CharZero` semiring `R`. -/
theorem _root_.SimpleGraph.isAlmostEquitablePartition_iff_adjMatrix {V K : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq K] (R : Type*) [AddCommMonoidWithOne R] [CharZero R]
    (π : V → K) (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsAlmostEquitablePartition π ↔ Matrix.IsAlmostEquitablePartition π (G.adjMatrix R) := by
  have hsum : ∀ (i : V) (b : K),
      ∑ u ∈ univ.filter (fun u : V ↦ π u = b), (G.adjMatrix R) i u =
        ((G.neighborFinset i ∩ univ.filter (fun u : V ↦ π u = b)).card : R) := by
    intro i b
    simp only [SimpleGraph.adjMatrix_apply, sum_boole]
    congr 2
    ext u
    simp [and_comm]
  refine forall₅_congr fun a b _ i j ↦ ?_
  rw [hsum i b, hsum j b, Nat.cast_inj]

/-- Intertwining characterization for simple graph Laplacians: a surjective cluster map `π : V → K`
is an AEP of `G` if and only if
`G.lapMatrix ℝ * partitionIndicator ℝ π = partitionIndicator ℝ π *`
`quotientLaplacian π (G.lapMatrix ℝ)`. -/
theorem _root_.SimpleGraph.isAlmostEquitablePartition_iff_lapMatrix_mul {V K : Type*}
    [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] {π : V → K}
    (hπ : Function.Surjective π) (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsAlmostEquitablePartition π ↔
      G.lapMatrix ℝ * partitionIndicator ℝ π =
        partitionIndicator ℝ π * quotientLaplacian π (G.lapMatrix ℝ) := by
  rw [SimpleGraph.isAlmostEquitablePartition_iff_adjMatrix ℝ π G,
    isAlmostEquitablePartition_iff_mul_partitionIndicator hπ (G.adjMatrix ℝ),
    SimpleGraph.outLaplacian_adjMatrix]

end SimpleGraphBridge

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def witnessAdjC4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val then 1 else 0

private def witnessPiC4 : Fin 4 → Fin 2 := fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩

private def witnessAdjP3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i.val + 1 = j.val) ∨ (j.val + 1 = i.val) then 1 else 0

private def witnessPiP3Bad : Fin 3 → Fin 2 := fun i ↦ if i.val < 2 then 0 else 1

private def witnessPiP3Good : Fin 3 → Fin 2 := fun i ↦ if i.val = 1 then 0 else 1

private lemma witnessC4_row_sum (i : Fin 4) (b : Fin 2) (h : witnessPiC4 i ≠ b) :
    ∑ u ∈ univ.filter (fun u : Fin 4 ↦ witnessPiC4 u = b), witnessAdjC4 i u = 2 := by
  rw [Finset.sum_filter, Fin.sum_univ_four]
  fin_cases i <;> fin_cases b <;>
    (try exact absurd (by decide : witnessPiC4 _ = _) h) <;>
    · simp only [witnessPiC4, witnessAdjC4, Matrix.of_apply]
      norm_num

private lemma witnessC4_isAEP : IsAlmostEquitablePartition witnessPiC4 witnessAdjC4 := by
  intro a b hab i j hi hj
  have hi' : witnessPiC4 i ≠ b := hi.symm ▸ hab
  have hj' : witnessPiC4 j ≠ b := hj.symm ▸ hab
  rw [witnessC4_row_sum i b hi', witnessC4_row_sum j b hj']

/-- Active non-degenerate witness: the 4-cycle adjacency matrix admits a nontrivial surjective AEP
into 2 clusters of size 2. -/
theorem exists_almostEquitablePartition_witness :
    ∃ (π : Fin 4 → Fin 2) (A : Matrix (Fin 4) (Fin 4) ℝ),
      A.IsSymm ∧ Function.Surjective π ∧ IsAlmostEquitablePartition π A ∧
      A.outLaplacian * partitionIndicator ℝ π =
        partitionIndicator ℝ π * quotientLaplacian π A.outLaplacian := by
  have hsurj : Function.Surjective witnessPiC4 := by
    intro b
    fin_cases b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  refine ⟨witnessPiC4, witnessAdjC4, ?_, hsurj, witnessC4_isAEP,
    (isAlmostEquitablePartition_iff_mul_partitionIndicator hsurj witnessAdjC4).mp witnessC4_isAEP⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessAdjC4]

/-- Negative witness: on the 3-vertex path `0 - 1 - 2`, the partition `{{0, 1}, {2}}` is not an
almost equitable partition. -/
theorem exists_not_almostEquitablePartition_witness :
    ∃ (π : Fin 3 → Fin 2) (A : Matrix (Fin 3) (Fin 3) ℝ),
      A.IsSymm ∧ Function.Surjective π ∧ ¬ IsAlmostEquitablePartition π A := by
  refine ⟨witnessPiP3Bad, witnessAdjP3, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [witnessAdjP3]
  · intro b
    fin_cases b
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  · intro hAEP
    have h01 := hAEP 0 1 (by decide) 0 1 (by decide) (by decide)
    rw [Finset.sum_filter, Fin.sum_univ_three, Finset.sum_filter, Fin.sum_univ_three] at h01
    have hlhs : ∑ x : Fin 3, (if witnessPiP3Bad x = 1 then witnessAdjP3 0 x else 0) = 0 := by
      rw [Fin.sum_univ_three]; simp [witnessPiP3Bad, witnessAdjP3]
    have hrhs : ∑ x : Fin 3, (if witnessPiP3Bad x = 1 then witnessAdjP3 1 x else 0) = 1 := by
      rw [Fin.sum_univ_three]; simp [witnessPiP3Bad, witnessAdjP3]
    have h01' : (∑ x : Fin 3, if witnessPiP3Bad x = 1 then witnessAdjP3 0 x else 0) =
        ∑ x : Fin 3, if witnessPiP3Bad x = 1 then witnessAdjP3 1 x else 0 := by
      simpa [Fin.sum_univ_three] using h01
    linarith

private lemma witnessP3Good_row_sum (i : Fin 3) (b : Fin 2) (h : witnessPiP3Good i ≠ b) :
    ∑ u ∈ univ.filter (fun u : Fin 3 ↦ witnessPiP3Good u = b), witnessAdjP3 i u =
      if i = 1 then 2 else 1 := by
  rw [Finset.sum_filter, Fin.sum_univ_three]
  fin_cases i <;> fin_cases b
  · simp only [witnessPiP3Good, witnessAdjP3, Matrix.of_apply]; norm_num
  · exact absurd (by decide : witnessPiP3Good 0 = 1) h
  · exact absurd (by decide : witnessPiP3Good 1 = 0) h
  · simp only [witnessPiP3Good, witnessAdjP3, Matrix.of_apply]; norm_num
  · simp only [witnessPiP3Good, witnessAdjP3, Matrix.of_apply]; norm_num
  · exact absurd (by decide : witnessPiP3Good 2 = 1) h

private lemma witnessP3Good_outLaplacian (i j : Fin 3) :
    witnessAdjP3.outLaplacian i j =
      (if i = j then (if i = 1 then 2 else 1) else -(witnessAdjP3 i j)) := by
  rw [outLaplacian_apply, outWeight_def, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [witnessAdjP3]; norm_num

/-- Sharpness witness: on the 3-vertex path `0 - 1 - 2` with AEP `{{1}, {0, 2}}` (unequal cluster
sizes `1` and `2`), `quotientLaplacian` is neither symmetric nor normal, whereas its symmetrization
is symmetric. -/
theorem exists_quotientLaplacian_not_isSymm_witness :
    ∃ (π : Fin 3 → Fin 2) (A : Matrix (Fin 3) (Fin 3) ℝ),
      A.IsSymm ∧ Function.Surjective π ∧ IsAlmostEquitablePartition π A ∧
      ¬ (quotientLaplacian π A.outLaplacian).IsSymm ∧
      (quotientLaplacian π A.outLaplacian)ᵀ * (quotientLaplacian π A.outLaplacian) ≠
        (quotientLaplacian π A.outLaplacian) * (quotientLaplacian π A.outLaplacian)ᵀ ∧
      (symmetrizedEquitableQuotient π (quotientLaplacian π A.outLaplacian)).IsSymm := by
  have hsymm : witnessAdjP3.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessAdjP3]
  have hsurj : Function.Surjective witnessPiP3Good := by
    intro b
    fin_cases b
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  have hAEP : IsAlmostEquitablePartition witnessPiP3Good witnessAdjP3 := by
    intro a b hab i j hi hj
    have hi1 : i = 1 ↔ a = 0 := by
      fin_cases a <;> fin_cases i <;> simp_all [witnessPiP3Good]
    have hj1 : j = 1 ↔ a = 0 := by
      fin_cases a <;> fin_cases j <;> simp_all [witnessPiP3Good]
    rw [witnessP3Good_row_sum i b (hi.symm ▸ hab),
      witnessP3Good_row_sum j b (hj.symm ▸ hab)]
    simp [hi1, hj1]
  have hcard0 : clusterCard witnessPiP3Good 0 = 1 := by
    rw [clusterCard_def, Finset.card_filter, Fin.sum_univ_three]; decide
  have hcard1 : clusterCard witnessPiP3Good 1 = 2 := by
    rw [clusterCard_def, Finset.card_filter, Fin.sum_univ_three]; decide
  have hLq00 : quotientLaplacian witnessPiP3Good witnessAdjP3.outLaplacian 0 0 = 2 := by
    rw [quotientLaplacian_apply, hcard0]
    simp_rw [witnessP3Good_outLaplacian, Finset.sum_filter, Fin.sum_univ_three]
    simp [witnessPiP3Good]
  have hLq01 : quotientLaplacian witnessPiP3Good witnessAdjP3.outLaplacian 0 1 = -2 := by
    rw [quotientLaplacian_apply, hcard0]
    simp_rw [witnessP3Good_outLaplacian, Finset.sum_filter, Fin.sum_univ_three]
    simp [witnessPiP3Good, witnessAdjP3]
    norm_num
  have hLq10 : quotientLaplacian witnessPiP3Good witnessAdjP3.outLaplacian 1 0 = -1 := by
    rw [quotientLaplacian_apply, hcard1]
    simp_rw [witnessP3Good_outLaplacian, Finset.sum_filter, Fin.sum_univ_three]
    simp [witnessPiP3Good, witnessAdjP3]
    norm_num
  refine ⟨witnessPiP3Good, witnessAdjP3, hsymm, hsurj, hAEP, ?_, ?_,
    isSymm_symmetrized_quotientLaplacian hsymm witnessPiP3Good⟩
  · intro hLq
    have h01 := congrFun (congrFun hLq 0) 1
    rw [transpose_apply, hLq01, hLq10] at h01
    norm_num at h01
  · intro hnorm
    have h00 := congrFun (congrFun hnorm 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two] at h00
    simp only [transpose_apply, hLq00, hLq01, hLq10] at h00
    norm_num at h00

end Witnesses

end Matrix
