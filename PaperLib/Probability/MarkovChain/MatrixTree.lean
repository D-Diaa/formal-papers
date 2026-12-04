module

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Probability.MarkovChain.MartinBoundary.GreenKernel
public import PaperLib.Probability.MarkovChain.OcinneidePerturbation
public import PaperLib.Probability.LargeDeviations.WentzellGraph.Basic

import PaperLib.LinearAlgebra.Matrix.Adjugate

/-!
# Determinantal Markov Chain Tree Formulas, Laplacianized Left Eigenvectors, and Exit Ratios

This module bridges rooted in-arborescence stationary formulas (`Matrix.IsInArborescence`,
`Matrix.treeWeightSum`) with Freidlin--Wentzell `$W$-graphs` and directed Laplacians
(`PaperLib.ProbabilityTheory.IsWGraph`, `PaperLib.ProbabilityTheory.directedLaplacian`), develops
the cofactor left-kernel theory of zero-row-sum matrices and column-Laplacianized `λ`-eigenmatrices
over commutative rings and fields, proves the single-gateway first-exit determinantal ratio theorem
for countable-state Markov chains, and provides concrete non-reversible and sharpness witnesses.

## Main declarations

* Singleton `$W$-graph` bridge, loop invariance, and determinantal stationary laws:
  `Matrix.isInArborescence_iff_isWGraph_singleton`,
  `Matrix.arborescenceWeight_eq_wGraphWeight_singleton`,
  `Matrix.treeWeightSum_eq_sum_wGraphFinset_singleton`,
  `Matrix.treeWeightSum_eq_det_directedLaplacian_submatrix`,
  `Matrix.treeWeightSum_eq_det_one_sub_submatrix`,
  `ProbabilityTheory.directedLaplacian_congr_offDiag`,
  `ProbabilityTheory.directedLaplacian_add_diagonal`,
  `Matrix.treeWeightSum_congr_offDiag`, `Matrix.treeWeightSum_add_diagonal`,
  `Matrix.det_one_sub_submatrix_pos_of_isStochasticMatrix`,
  `Matrix.stationary_eq_det_one_sub_div`.
* Zero-row-sum cofactor kernels and column-Laplacianized `λ`-left eigenvectors:
  `Matrix.principalMinorVec`, `Matrix.principalMinorVec_def`, `Matrix.principalMinorVec_apply`,
  `Matrix.det_eq_zero_of_row_sum_eq_zero`,
  `Matrix.adjugate_apply_eq_principalMinorVec_of_row_sum_eq_zero`,
  `Matrix.vecMul_principalMinorVec_eq_zero`, `Matrix.laplacianizeCol`,
  `Matrix.laplacianizeCol_def`, `Matrix.laplacianizeCol_apply_same`,
  `Matrix.laplacianizeCol_apply_ne`, `Matrix.sum_row_laplacianizeCol`,
  `Matrix.mul_sum_eq_zero_of_vecMul_eq_smul`, `Matrix.sum_eq_zero_of_vecMul_eq_smul`,
  `Matrix.det_smul_one_sub_eq_mul_sum_principalMinorVec_laplacianizeCol`,
  `Matrix.vecMul_principalMinorVec_laplacianizeCol_smul_one_sub`,
  `Matrix.vecMul_principalMinorVec_laplacianizeCol_eq_smul_of_det_eq_zero`,
  `Matrix.vecMul_smul_one_sub_eq_zero_iff_laplacianizeCol_and_sum_eq_zero`,
  `Matrix.forall_vecMul_smul_one_sub_eq_zero_iff_laplacianizeCol`,
  `Matrix.principalMinorVec_laplacianizeCol_ne_zero`,
  `Matrix.vecMul_eq_smul_iff_exists_smul_principalMinorVec_laplacianizeCol`.
* Single-gateway first-exit determinantal ratios and concrete witnesses:
  `Matrix.adjugate_one_sub_apply_self`, `Matrix.inv_one_sub_apply_self`,
  `Matrix.det_one_sub_nonneg_of_isRowSubstochastic`,
  `Matrix.perronRoot_lt_one_iff_forall_exists_pow_rowSum_lt_one`,
  `Matrix.det_one_sub_pos_of_isRowSubstochastic_of_perronRoot_lt_one`,
  `ProbabilityTheory.Kernel.perronRoot_submatrix_lt_one_iff_forall_exists_matrixPow_lt_one`,
  `ProbabilityTheory.Kernel.det_one_sub_submatrix_pos_of_forall_exists_matrixPow_lt_one`,
  `ProbabilityTheory.Kernel.pathLaw_real_hittingAfter_lt_compl_eq_sum_inv`,
  `ProbabilityTheory.Kernel.pathLaw_real_hittingAfter_lt_compl_single_gateway`,
  `ProbabilityTheory.Kernel.markovChainLaw_real_hittingAfter_lt_compl_single_gateway`,
  `Matrix.asymmThreeChain`, `Matrix.asymmThreeStat`,
  `Matrix.asymmThreeChain_stationary_and_nonreversible`, `Matrix.eigenThreeChain`,
  `Matrix.eigenThreeChain_laplacianizeCol_half`, `Matrix.twoStateRightZeroChain`,
  `Matrix.twoStateRightZeroChain_sharpness`, `ProbabilityTheory.Kernel.singleGatewayFourChain`,
  `ProbabilityTheory.Kernel.twoGatewayFourChain`,
  `ProbabilityTheory.Kernel.singleGatewayFourChain_hitting_eq`,
  `ProbabilityTheory.Kernel.twoGatewayFourChain_hitting_ne_single_gateway`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix Topology

/-! ### 1. Singleton `$W$-Graph` Bridge, Loop Invariance, and Determinantal Stationary Laws -/

namespace ProbabilityTheory

section DirectedLaplacianLoop

open PaperLib.ProbabilityTheory

variable {S R : Type*} [Fintype S] [DecidableEq S] [CommRing R]

/-- Every row of `directedLaplacian A` over a commutative ring sums to `0`. -/
theorem sum_row_directedLaplacian (A : Matrix S S R) (i : S) :
    ∑ j : S, directedLaplacian A i j = 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), directedLaplacian_apply_same]
  have hrest : ∑ j ∈ Finset.univ.erase i, directedLaplacian A i j =
      -∑ j ∈ Finset.univ.erase i, A i j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦
      directedLaplacian_apply_ne A (Finset.ne_of_mem_erase hj).symm
  rw [hrest, add_neg_cancel]

/-- Two matrices agreeing off the diagonal have identical `directedLaplacian`. -/
theorem directedLaplacian_congr_offDiag {A B : Matrix S S R}
    (h : ∀ i j : S, i ≠ j → A i j = B i j) : directedLaplacian A = directedLaplacian B := by
  ext i j; by_cases hij : i = j
  · subst hij; rw [directedLaplacian_apply_same, directedLaplacian_apply_same]
    exact Finset.sum_congr rfl fun k hk ↦ h i k (Finset.ne_of_mem_erase hk).symm
  · rw [directedLaplacian_apply_ne A hij, directedLaplacian_apply_ne B hij, h i j hij]

/-- Adding any diagonal matrix leaves `directedLaplacian` unchanged (loop invariance). -/
@[simp, grind =]
theorem directedLaplacian_add_diagonal (A : Matrix S S R) (d : S → R) :
    directedLaplacian (A + Matrix.diagonal d) = directedLaplacian A :=
  directedLaplacian_congr_offDiag fun i j hij ↦ by simp [hij]

/-- Any square matrix `L` with zero row sums satisfies `directedLaplacian (-L) = L`. -/
theorem directedLaplacian_neg_of_row_sum_eq_zero {L : Matrix S S R}
    (hrow : ∀ i : S, ∑ j : S, L i j = 0) : directedLaplacian (-L) = L := by
  ext i j; by_cases hij : i = j
  · subst hij; rw [directedLaplacian_apply_same]
    have hi := hrow i; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hi
    simp only [Matrix.neg_apply, Finset.sum_neg_distrib]
    exact neg_eq_iff_add_eq_zero.mpr (add_comm (L i i) _ ▸ hi)
  · rw [directedLaplacian_apply_ne (-L) hij, Matrix.neg_apply, neg_neg]

end DirectedLaplacianLoop

end ProbabilityTheory

namespace Matrix

section ArborescenceWGraphBridge

variable {S : Type*}

/-- An `r`-rooted in-arborescence `f : S → S` is equivalently a Freidlin--Wentzell `{r}`-graph. -/
theorem isInArborescence_iff_isWGraph_singleton (r : S) (f : S → S) :
    IsInArborescence r f ↔ PaperLib.ProbabilityTheory.IsWGraph {r} f := by
  rw [isInArborescence_iff, PaperLib.ProbabilityTheory.isWGraph_iff]
  simp only [Finset.mem_singleton, forall_eq]

variable [Fintype S] [DecidableEq S]

/-- `Matrix.arborescenceWeight P r f` coincides with
`PaperLib.ProbabilityTheory.wGraphWeight P {r} f`. -/
theorem arborescenceWeight_eq_wGraphWeight_singleton (P : Matrix S S ℝ) (r : S) (f : S → S) :
    arborescenceWeight P r f = PaperLib.ProbabilityTheory.wGraphWeight P {r} f := by
  rw [arborescenceWeight_def, PaperLib.ProbabilityTheory.wGraphWeight_def]
  have hcomp : ({r} : Finset S)ᶜ = Finset.univ.erase r := by ext x; simp
  rw [hcomp]

/-- `Matrix.treeWeightSum P r` equals the sum of `wGraphWeight P {r}` over `wGraphFinset {r}`. -/
theorem treeWeightSum_eq_sum_wGraphFinset_singleton (P : Matrix S S ℝ) (r : S) :
    treeWeightSum P r =
      ∑ f ∈ PaperLib.ProbabilityTheory.wGraphFinset {r},
        PaperLib.ProbabilityTheory.wGraphWeight P {r} f := by
  rw [treeWeightSum_def]; classical
  refine Finset.sum_bij (fun f _ ↦ f.1)
    (fun f _ ↦ PaperLib.ProbabilityTheory.mem_wGraphFinset.mpr
      ((isInArborescence_iff_isWGraph_singleton r f.1).mp f.2))
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun g hg ↦ ⟨⟨g, (isInArborescence_iff_isWGraph_singleton r g).mpr
      (PaperLib.ProbabilityTheory.mem_wGraphFinset.mp hg)⟩, Finset.mem_univ _, rfl⟩)
    (fun f _ ↦ arborescenceWeight_eq_wGraphWeight_singleton P r f.1)

private def neSubtypeEquivNotMemSingleton (r : S) :
    {i : S // i ≠ r} ≃ {i : S // i ∉ ({r} : Finset S)} :=
  ⟨fun x ↦ ⟨x.1, Finset.notMem_singleton.mpr x.2⟩,
   fun x ↦ ⟨x.1, Finset.notMem_singleton.mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma submatrix_one_sub_eq {ι α R : Type*} [DecidableEq ι] [DecidableEq α] [Ring R]
    (A : Matrix α α R) {f : ι → α} (hf : Function.Injective f) :
    ((1 : Matrix α α R) - A).submatrix f f = (1 : Matrix ι ι R) - A.submatrix f f := by
  ext i j; simp [Matrix.one_apply, hf.eq_iff]

/-- **Directed Matrix-Tree Bridge**: `treeWeightSum P r` equals the `(r, r)` principal minor of
`PaperLib.ProbabilityTheory.directedLaplacian P`. -/
theorem treeWeightSum_eq_det_directedLaplacian_submatrix (P : Matrix S S ℝ) (r : S) :
    treeWeightSum P r = ((PaperLib.ProbabilityTheory.directedLaplacian P).submatrix
      (Subtype.val : {i : S // i ≠ r} → S) Subtype.val).det := by
  rw [treeWeightSum_eq_sum_wGraphFinset_singleton,
    ← PaperLib.ProbabilityTheory.det_directedLaplacian_submatrix P {r},
    ← det_submatrix_equiv_self (neSubtypeEquivNotMemSingleton r)]; rfl

/-- Two real matrices agreeing off the diagonal have identical `treeWeightSum` at every root `r`. -/
theorem treeWeightSum_congr_offDiag {P Q : Matrix S S ℝ}
    (h : ∀ i j : S, i ≠ j → P i j = Q i j) (r : S) : treeWeightSum P r = treeWeightSum Q r := by
  rw [treeWeightSum_eq_det_directedLaplacian_submatrix,
    treeWeightSum_eq_det_directedLaplacian_submatrix,
    ProbabilityTheory.directedLaplacian_congr_offDiag h]

/-- Adding any diagonal matrix leaves `treeWeightSum` unchanged (loop invariance). -/
@[simp, grind =]
theorem treeWeightSum_add_diagonal (P : Matrix S S ℝ) (d : S → ℝ) (r : S) :
    treeWeightSum (P + diagonal d) r = treeWeightSum P r :=
  treeWeightSum_congr_offDiag (fun i j hij ↦ by simp [hij]) r

/-- **Stochastic Directed Matrix-Tree Identity**: if every row of `P` except possibly `r` sums to
`1`, then `treeWeightSum P r` equals the `(r, r)` principal minor of `1 - P`. -/
theorem treeWeightSum_eq_det_one_sub_submatrix (P : Matrix S S ℝ) (r : S)
    (hrow : ∀ i ≠ r, ∑ j : S, P i j = 1) :
    treeWeightSum P r = (((1 : Matrix S S ℝ) - P).submatrix
      (Subtype.val : {i : S // i ≠ r} → S) Subtype.val).det := by
  have hrow' : ∀ i ∉ ({r} : Finset S), ∑ j : S, P i j = 1 :=
    fun i hi ↦ hrow i (Finset.notMem_singleton.mp hi)
  rw [treeWeightSum_eq_sum_wGraphFinset_singleton,
    ← PaperLib.ProbabilityTheory.det_one_sub_submatrix_eq_sum_wGraphWeight P {r} hrow',
    submatrix_one_sub_eq P Subtype.val_injective,
    ← det_submatrix_equiv_self (neSubtypeEquivNotMemSingleton r)]
  congr 1; ext i j; simp [neSubtypeEquivNotMemSingleton, Matrix.one_apply, Subtype.ext_iff]

/-- **Strict Positivity of `(1 - P)|_{≠ r}` Minors**: for a finite irreducible row-stochastic
matrix `P`, every `(r, r)` principal minor of `1 - P` is strictly positive. -/
theorem det_one_sub_submatrix_pos_of_isStochasticMatrix {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible) (r : S) :
    0 < (((1 : Matrix S S ℝ) - P).submatrix
      (Subtype.val : {i : S // i ≠ r} → S) Subtype.val).det := by
  rw [← treeWeightSum_eq_det_one_sub_submatrix P r (fun i _ ↦ hP.row_sum i)]
  exact treeWeightSum_pos_of_isIrreducible hIrr r

/-- **Determinantal Markov Chain Tree Theorem**: for any finite irreducible row-stochastic matrix
`P` and its stationary probability distribution `π`, `π r` equals the `(r, r)` principal minor of
`1 - P` divided by the sum of all codimension-one principal minors of `1 - P`. -/
theorem stationary_eq_det_one_sub_div {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hstat : ProbabilityTheory.IsStationaryMeasure P π) (hprob : ProbabilityTheory.IsProbDist π)
    (r : S) :
    π r = (((1 : Matrix S S ℝ) - P).submatrix
        (Subtype.val : {i : S // i ≠ r} → S) Subtype.val).det /
      ∑ s : S, (((1 : Matrix S S ℝ) - P).submatrix
        (Subtype.val : {i : S // i ≠ s} → S) Subtype.val).det := by
  rw [stationary_eq_treeWeightSum_div hP hIrr hstat hprob r,
    treeWeightSum_eq_det_one_sub_submatrix P r (fun i _ ↦ hP.row_sum i)]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦
    treeWeightSum_eq_det_one_sub_submatrix P s (fun i _ ↦ hP.row_sum i)

end ArborescenceWGraphBridge

/-! ### 2. Zero-Row-Sum Cofactor Kernels and Column-Laplacianized `λ`-Left Eigenvectors -/

section ZeroRowSumAndLaplacianize

section RowSumEigenvalue

/-- Over any commutative ring `R`, if `∀ i, ∑ j, M i j = 1` and `ν ᵥ* M = μ • ν`, then
`(μ - 1) * ∑ i, ν i = 0`. -/
theorem mul_sum_eq_zero_of_vecMul_eq_smul {S R : Type*} [Fintype S] [CommRing R]
    {M : Matrix S S R} (hrow : ∀ i : S, ∑ j : S, M i j = 1) {μ : R} {ν : S → R}
    (hν : ν ᵥ* M = μ • ν) : (μ - 1) * ∑ i : S, ν i = 0 := by
  have hsum : ∑ j : S, (ν ᵥ* M) j = ∑ j : S, (μ • ν) j := by rw [hν]
  have hlhs : ∑ j : S, (ν ᵥ* M) j = ∑ i : S, ν i := by
    simp only [vecMul, dotProduct]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrow, mul_one]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsum
  rw [hlhs] at hsum; linear_combination hsum.symm

/-- Over a field `K`, any `μ`-left eigenvector `ν` of a unit-row-sum matrix `M` with `μ ≠ 1` has
coordinate sum `∑ i, ν i = 0`. -/
theorem sum_eq_zero_of_vecMul_eq_smul {S K : Type*} [Fintype S] [Field K]
    {M : Matrix S S K} (hrow : ∀ i : S, ∑ j : S, M i j = 1) {μ : K} (hμ : μ ≠ 1) {ν : S → K}
    (hν : ν ᵥ* M = μ • ν) : ∑ i : S, ν i = 0 :=
  (mul_eq_zero.mp (mul_sum_eq_zero_of_vecMul_eq_smul hrow hν)).resolve_left (sub_ne_zero.mpr hμ)

end RowSumEigenvalue

section CommRing

variable {S R : Type*} [Fintype S] [DecidableEq S] [CommRing R]

/-- The **codimension-one principal-minor vector** `r ↦ det (L|_{≠ r})` of `L : Matrix S S R`. -/
def principalMinorVec (L : Matrix S S R) (r : S) : R :=
  (L.submatrix (Subtype.val : {i : S // i ≠ r} → S) Subtype.val).det

/-- Definitional expansion of `Matrix.principalMinorVec`. -/
theorem principalMinorVec_def (L : Matrix S S R) :
    L.principalMinorVec =
      fun r : S ↦ (L.submatrix (Subtype.val : {i : S // i ≠ r} → S) Subtype.val).det := rfl

/-- Coordinate evaluation of `Matrix.principalMinorVec`. -/
@[simp, grind =]
theorem principalMinorVec_apply (L : Matrix S S R) (r : S) :
    L.principalMinorVec r =
      (L.submatrix (Subtype.val : {i : S // i ≠ r} → S) Subtype.val).det := rfl

/-- Each entry `L.principalMinorVec r` equals the diagonal cofactor `L.adjugate r r`. -/
theorem principalMinorVec_eq_adjugate_self (L : Matrix S S R) (r : S) :
    L.principalMinorVec r = L.adjugate r r := by
  let e : {i : S // i ≠ r} ⊕ Unit ≃ S :=
    ⟨Sum.elim Subtype.val fun _ ↦ r, fun x ↦ if hx : x = r then Sum.inr () else Sum.inl ⟨x, hx⟩,
     fun s ↦ by cases s with | inl x => simp [x.2] | inr _ => simp,
     fun x ↦ by by_cases hx : x = r <;> simp [hx]⟩
  rw [adjugate_apply, ← det_submatrix_equiv_self e]
  have hblk : (L.updateRow r (Pi.single r 1)).submatrix e e =
      fromBlocks (L.submatrix (Subtype.val : {i : S // i ≠ r} → S) Subtype.val)
        (replicateCol Unit fun i ↦ L i.1 r) 0 1 := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> [simp [e, i.2]; simp [e, i.2]; simp [e, Pi.single_eq_of_ne j.2];
      simp [e]]
  rw [hblk, det_fromBlocks_zero₂₁, det_one, mul_one, principalMinorVec_apply]

/-- `principalMinorVec` of the identity matrix is the all-ones vector. -/
@[simp]
theorem principalMinorVec_one : (1 : Matrix S S R).principalMinorVec = fun _ ↦ 1 := by
  ext r; rw [principalMinorVec_eq_adjugate_self, adjugate_one, one_apply_eq]

/-- `principalMinorVec` commutes with transposition. -/
@[simp]
theorem principalMinorVec_transpose (L : Matrix S S R) :
    Lᵀ.principalMinorVec = L.principalMinorVec := by
  ext r; rw [principalMinorVec_apply, ← transpose_submatrix, det_transpose, principalMinorVec_apply]

/-- `principalMinorVec` commutes with ring homomorphisms. -/
theorem principalMinorVec_map {R' : Type*} [CommRing R'] (L : Matrix S S R) (φ : R →+* R') :
    (L.map φ).principalMinorVec = φ ∘ L.principalMinorVec := by
  ext r
  rw [principalMinorVec_apply, Function.comp_apply, principalMinorVec_apply, RingHom.map_det,
    RingHom.mapMatrix_apply, submatrix_map]

/-- On a nonempty finite index type, any matrix with zero row sums has determinant `0`. -/
theorem det_eq_zero_of_row_sum_eq_zero [Nonempty S] {L : Matrix S S R}
    (hrow : ∀ i : S, ∑ j : S, L i j = 0) : L.det = 0 := by
  obtain ⟨r₀⟩ := ‹Nonempty S›
  have hdet := det_updateCol_sum L r₀ (fun _ ↦ (1 : R))
  have hzero : L.updateCol r₀ (fun i ↦ ∑ j : S, (1 : R) • L i j) = L.updateCol r₀ 0 := by
    ext i j; by_cases hj : j = r₀
    · subst hj; simp only [updateCol_self, Pi.zero_apply, one_smul]; exact hrow i
    · simp [hj]
  rw [hzero, det_eq_zero_of_column_eq_zero r₀ (fun _ ↦ by simp)] at hdet
  simpa using hdet.symm

/-- **Adjugate row-constancy for zero-row-sum matrices**: if every row of `L` sums to `0`, then
`L.adjugate i r = L.principalMinorVec r` for all `i, r : S`. -/
theorem adjugate_apply_eq_principalMinorVec_of_row_sum_eq_zero {L : Matrix S S R}
    (hrow : ∀ i : S, ∑ j : S, L i j = 0) (i r : S) :
    L.adjugate i r = L.principalMinorVec r := by
  let N : Matrix S S R := L.updateRow r (Pi.single i (1 : R) - Pi.single r (1 : R))
  have hN_row : ∀ k : S, ∑ j : S, N k j = 0 := fun k ↦ by
    by_cases hk : k = r
    · subst hk; simp [N, updateRow_self, Finset.sum_sub_distrib]
    · simp only [N, updateRow_ne hk]; exact hrow k
  have hN_det : N.det = 0 := let _ : Nonempty S := ⟨r⟩; det_eq_zero_of_row_sum_eq_zero hN_row
  have hadd := det_updateRow_add L r (Pi.single i (1 : R) - Pi.single r 1) (Pi.single r 1)
  rw [sub_add_cancel, hN_det, zero_add] at hadd
  rw [adjugate_apply, hadd, ← adjugate_apply, ← principalMinorVec_eq_adjugate_self]

/-- **Zero-Row-Sum Cofactor Kernel Theorem**: over any commutative ring `R`, if every row of
`L : Matrix S S R` sums to `0`, then `L.principalMinorVec ᵥ* L = 0`. -/
theorem vecMul_principalMinorVec_eq_zero {L : Matrix S S R}
    (hrow : ∀ i : S, ∑ j : S, L i j = 0) : L.principalMinorVec ᵥ* L = 0 := by
  ext j; let _ : Nonempty S := ⟨j⟩
  have hmul := congr_fun₂ (adjugate_mul L) j j
  rw [det_eq_zero_of_row_sum_eq_zero hrow, zero_smul, Matrix.zero_apply, Matrix.mul_apply] at hmul
  rw [vecMul, dotProduct, Pi.zero_apply, ← hmul]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [adjugate_apply_eq_principalMinorVec_of_row_sum_eq_zero hrow j r]

/-- The **column-Laplacianized `μ`-eigenmatrix** obtained from `μ • 1 - M` by replacing column
`n₀` with `-∑ k ∈ Finset.univ.erase n₀, (μ • 1 - M) · k`, ensuring zero row sums. -/
def laplacianizeCol (M : Matrix S S R) (μ : R) (n₀ : S) : Matrix S S R :=
  (μ • (1 : Matrix S S R) - M).updateCol n₀
    (fun i ↦ -∑ k ∈ Finset.univ.erase n₀, (μ • (1 : Matrix S S R) - M) i k)

/-- Definitional expansion of `Matrix.laplacianizeCol`. -/
theorem laplacianizeCol_def (M : Matrix S S R) (μ : R) (n₀ : S) :
    laplacianizeCol M μ n₀ = (μ • (1 : Matrix S S R) - M).updateCol n₀
      (fun i ↦ -∑ k ∈ Finset.univ.erase n₀, (μ • (1 : Matrix S S R) - M) i k) := rfl

/-- Evaluation of `Matrix.laplacianizeCol` on the replaced column `n₀`. -/
@[simp, grind =]
theorem laplacianizeCol_apply_same (M : Matrix S S R) (μ : R) (n₀ i : S) :
    laplacianizeCol M μ n₀ i n₀ =
      -∑ k ∈ Finset.univ.erase n₀, (μ • (1 : Matrix S S R) - M) i k := by
  rw [laplacianizeCol_def, updateCol_self]

/-- Evaluation of `Matrix.laplacianizeCol` on any unreplaced column `j ≠ n₀`. -/
@[simp, grind =]
theorem laplacianizeCol_apply_ne (M : Matrix S S R) (μ : R) {n₀ j : S} (hj : j ≠ n₀) (i : S) :
    laplacianizeCol M μ n₀ i j = (μ • (1 : Matrix S S R) - M) i j := by
  rw [laplacianizeCol_def, updateCol_ne hj]

/-- Every row of `laplacianizeCol M μ n₀` sums to `0` (with no row-sum hypothesis on `M`). -/
theorem sum_row_laplacianizeCol (M : Matrix S S R) (μ : R) (n₀ i : S) :
    ∑ j : S, laplacianizeCol M μ n₀ i j = 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n₀), laplacianizeCol_apply_same]
  have hrest : ∑ j ∈ Finset.univ.erase n₀, laplacianizeCol M μ n₀ i j =
      ∑ j ∈ Finset.univ.erase n₀, (μ • (1 : Matrix S S R) - M) i j :=
    Finset.sum_congr rfl fun j hj ↦ laplacianizeCol_apply_ne M μ (Finset.ne_of_mem_erase hj) i
  rw [hrest, neg_add_cancel]

/-- `(laplacianizeCol M μ n₀).principalMinorVec` always lies in the left kernel of
`laplacianizeCol M μ n₀`. -/
theorem vecMul_principalMinorVec_laplacianizeCol_eq_zero (M : Matrix S S R) (μ : R) (n₀ : S) :
    (laplacianizeCol M μ n₀).principalMinorVec ᵥ* laplacianizeCol M μ n₀ = 0 :=
  vecMul_principalMinorVec_eq_zero (sum_row_laplacianizeCol M μ n₀)

/-- When every row of `M` sums to `1`, column `n₀` of `laplacianizeCol M μ n₀` equals column `n₀`
of `μ • 1 - M` shifted by `-(μ - 1)`. -/
theorem laplacianizeCol_apply_same_of_row_sum_eq_one {M : Matrix S S R}
    (hrow : ∀ i : S, ∑ j : S, M i j = 1) (μ : R) (n₀ i : S) :
    laplacianizeCol M μ n₀ i n₀ = (μ • (1 : Matrix S S R) - M) i n₀ - (μ - 1) := by
  have hsum : ∑ j : S, (μ • (1 : Matrix S S R) - M) i j = μ - 1 := by
    simp [Matrix.sub_apply, Matrix.one_apply, Finset.sum_sub_distrib, hrow i]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n₀)] at hsum
  rw [laplacianizeCol_apply_same]; linear_combination -hsum

/-- At `μ = 1`, `laplacianizeCol M 1 n₀ = 1 - M` whenever every row of `M` sums to `1`. -/
theorem laplacianizeCol_one_of_row_sum_eq_one {M : Matrix S S R}
    (hrow : ∀ i : S, ∑ j : S, M i j = 1) (n₀ : S) : laplacianizeCol M 1 n₀ = 1 - M := by
  ext i j; by_cases hj : j = n₀
  · subst hj; rw [laplacianizeCol_apply_same_of_row_sum_eq_one hrow, sub_self, sub_zero, one_smul]
  · rw [laplacianizeCol_apply_ne M 1 hj, one_smul]

/-- **Rank-one left-action shift**: when every row of `M` sums to `1`,
`ν ᵥ* (μ • 1 - M) = ν ᵥ* laplacianizeCol M μ n₀ + ((μ - 1) * ∑ i, ν i) • Pi.single n₀ 1`. -/
theorem vecMul_smul_one_sub_eq_vecMul_laplacianizeCol_add {M : Matrix S S R}
    (hrow : ∀ i : S, ∑ j : S, M i j = 1) (μ : R) (n₀ : S) (ν : S → R) :
    ν ᵥ* (μ • (1 : Matrix S S R) - M) =
      ν ᵥ* laplacianizeCol M μ n₀ + ((μ - 1) * ∑ i : S, ν i) • Pi.single n₀ 1 := by
  ext j; by_cases hj : j = n₀
  · subst hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, vecMul,
      dotProduct, laplacianizeCol_apply_same_of_row_sum_eq_one hrow]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm]; ring
  · simp [hj, vecMul, dotProduct]

/-- Every `μ`-left eigenvector of a unit-row-sum matrix `M` lies in the left kernel of
`laplacianizeCol M μ n₀`. -/
theorem vecMul_laplacianizeCol_eq_zero_of_vecMul_eq_smul {M : Matrix S S R}
    (hrow : ∀ i : S, ∑ j : S, M i j = 1) {μ : R} {ν : S → R} (hν : ν ᵥ* M = μ • ν) (n₀ : S) :
    ν ᵥ* laplacianizeCol M μ n₀ = 0 := by
  have hA : ν ᵥ* (μ • (1 : Matrix S S R) - M) = 0 := by
    rw [vecMul_sub, vecMul_smul, vecMul_one, hν, sub_self]
  have hshift := vecMul_smul_one_sub_eq_vecMul_laplacianizeCol_add hrow μ n₀ ν
  rw [hA, mul_sum_eq_zero_of_vecMul_eq_smul hrow hν, zero_smul, add_zero] at hshift
  exact hshift.symm

/-- **Cofactor-sum determinant identity**: for any matrix `M` with unit row sums,
`(μ • 1 - M).det = (μ - 1) * ∑ r, (laplacianizeCol M μ n₀).principalMinorVec r`. -/
theorem det_smul_one_sub_eq_mul_sum_principalMinorVec_laplacianizeCol {M : Matrix S S R}
    (hrow : ∀ i : S, ∑ j : S, M i j = 1) (μ : R) (n₀ : S) :
    (μ • (1 : Matrix S S R) - M).det =
      (μ - 1) * ∑ r : S, (laplacianizeCol M μ n₀).principalMinorVec r := by
  let _ : Nonempty S := ⟨n₀⟩
  set L := laplacianizeCol M μ n₀
  have hA_eq : μ • (1 : Matrix S S R) - M =
      L.updateCol n₀ ((fun i ↦ L i n₀) + (μ - 1) • fun _ ↦ (1 : R)) := by
    ext i j; by_cases hj : j = n₀
    · subst hj
      simp only [updateCol_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, L,
        laplacianizeCol_apply_same_of_row_sum_eq_one hrow]; ring
    · simp [hj, L]
  have hL_det : L.det = 0 := det_eq_zero_of_row_sum_eq_zero (sum_row_laplacianizeCol M μ n₀)
  have hcram : (L.updateCol n₀ (fun _ ↦ (1 : R))).det = ∑ r : S, L.principalMinorVec r := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [mul_one,
        adjugate_apply_eq_principalMinorVec_of_row_sum_eq_zero (sum_row_laplacianizeCol M μ n₀)]
  rw [hA_eq, det_updateCol_add, updateCol_eq_self, hL_det, zero_add, det_updateCol_smul, hcram]

/-- **Exact residual identity**: for any matrix `M` with unit row sums,
`(laplacianizeCol M μ n₀).principalMinorVec ᵥ* (μ • 1 - M) = (μ • 1 - M).det • Pi.single n₀ 1`. -/
theorem vecMul_principalMinorVec_laplacianizeCol_smul_one_sub {M : Matrix S S R}
    (hrow : ∀ i : S, ∑ j : S, M i j = 1) (μ : R) (n₀ : S) :
    (laplacianizeCol M μ n₀).principalMinorVec ᵥ* (μ • (1 : Matrix S S R) - M) =
      (μ • (1 : Matrix S S R) - M).det • Pi.single n₀ 1 := by
  rw [vecMul_smul_one_sub_eq_vecMul_laplacianizeCol_add hrow μ n₀,
    vecMul_principalMinorVec_laplacianizeCol_eq_zero, zero_add,
    ← det_smul_one_sub_eq_mul_sum_principalMinorVec_laplacianizeCol hrow μ n₀]

/-- **Unconditional Determinantal Left-Eigenvector Theorem**: over any commutative ring `R`, if
every row of `M` sums to `1` and `(μ • 1 - M).det = 0`, then
`(laplacianizeCol M μ n₀).principalMinorVec` is a `μ`-left eigenvector of `M`. -/
theorem vecMul_principalMinorVec_laplacianizeCol_eq_smul_of_det_eq_zero {M : Matrix S S R}
    (hrow : ∀ i : S, ∑ j : S, M i j = 1) {μ : R} (hdet : (μ • (1 : Matrix S S R) - M).det = 0)
    (n₀ : S) :
    (laplacianizeCol M μ n₀).principalMinorVec ᵥ* M =
      μ • (laplacianizeCol M μ n₀).principalMinorVec := by
  have h := vecMul_principalMinorVec_laplacianizeCol_smul_one_sub hrow μ n₀
  rw [hdet, zero_smul, vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero] at h
  exact h.symm

end CommRing

section Field

variable {S K : Type*} [Fintype S] [DecidableEq S] [Field K]

/-- **Zero-Sum Left-Kernel Equivalence**: over a field `K`, for `∀ i, ∑ j, M i j = 1` and `μ ≠ 1`,
`ν ᵥ* (μ • 1 - M) = 0` holds iff `ν ᵥ* laplacianizeCol M μ n₀ = 0` and `∑ i, ν i = 0`. -/
theorem vecMul_smul_one_sub_eq_zero_iff_laplacianizeCol_and_sum_eq_zero {M : Matrix S S K}
    (hrow : ∀ i : S, ∑ j : S, M i j = 1) {μ : K} (hμ : μ ≠ 1) (n₀ : S) (ν : S → K) :
    ν ᵥ* (μ • (1 : Matrix S S K) - M) = 0 ↔
      ν ᵥ* laplacianizeCol M μ n₀ = 0 ∧ ∑ i : S, ν i = 0 := by
  refine ⟨fun hA ↦ ?_, fun ⟨hL, hsum⟩ ↦ ?_⟩
  · have hν : ν ᵥ* M = μ • ν := by
      rw [vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero] at hA; exact hA.symm
    exact ⟨vecMul_laplacianizeCol_eq_zero_of_vecMul_eq_smul hrow hν n₀,
      sum_eq_zero_of_vecMul_eq_smul hrow hμ hν⟩
  · rw [vecMul_smul_one_sub_eq_vecMul_laplacianizeCol_add hrow μ n₀ ν, hL, hsum, mul_zero,
      zero_smul, add_zero]

private lemma piSingle_notMem_range_vecMul_iff {A : Matrix S S K} (n₀ : S) :
    Pi.single n₀ (1 : K) ∉ Set.range (fun ν : S → K ↦ ν ᵥ* A) ↔
      ∃ x : S → K, A *ᵥ x = 0 ∧ x n₀ ≠ 0 := by
  constructor
  · intro hnot
    have hmem_not : Pi.single n₀ (1 : K) ∉ LinearMap.range Aᵀ.mulVecLin := fun hm ↦ by
      obtain ⟨ν, hν⟩ := LinearMap.mem_range.mp hm
      exact hnot ⟨ν, by simpa [mulVecLin_apply, mulVec_transpose] using hν⟩
    obtain ⟨f, hfn₀, hfrange⟩ :=
      (LinearMap.range Aᵀ.mulVecLin).exists_dual_map_eq_bot_of_notMem hmem_not inferInstance
    refine ⟨fun j ↦ f (Pi.single j 1), ?_, hfn₀⟩
    ext i
    have hi_mem : A i ∈ LinearMap.range Aᵀ.mulVecLin :=
      LinearMap.mem_range.mpr ⟨Pi.single i 1, by ext j; simp⟩
    have hfi : f (A i) = 0 :=
      (Submodule.mem_bot K).mp (hfrange ▸ Submodule.mem_map.mpr ⟨A i, hi_mem, rfl⟩)
    have hrow_eq : A i = ∑ j : S, A i j • Pi.single j (1 : K) := by
      ext j; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    have hexpand : f (A i) = (A *ᵥ fun j ↦ f (Pi.single j 1)) i := by
      conv_lhs => rw [hrow_eq, map_sum]
      simp only [mulVec, dotProduct, map_smul, smul_eq_mul]
    rw [Pi.zero_apply, ← hexpand, hfi]
  · rintro ⟨x, hx, hxn₀⟩ ⟨ν, hν⟩
    dsimp only at hν
    have hdot : (ν ᵥ* A) ⬝ᵥ x = 0 := by rw [← dotProduct_mulVec, hx, dotProduct_zero]
    rw [hν, single_dotProduct, one_mul] at hdot; exact hxn₀ hdot

/-- **Exact Criterion for Bare Left-Kernel Equality**: over a field `K`, for `∀ i, ∑ j, M i j = 1`
and `μ ≠ 1`, `∀ ν, ν ᵥ* (μ • 1 - M) = 0 ↔ ν ᵥ* laplacianizeCol M μ n₀ = 0` holds iff `M` admits a
right `μ`-eigenvector `x` with `x n₀ ≠ 0`. -/
theorem forall_vecMul_smul_one_sub_eq_zero_iff_laplacianizeCol {M : Matrix S S K}
    (hrow : ∀ i : S, ∑ j : S, M i j = 1) {μ : K} (hμ : μ ≠ 1) (n₀ : S) :
    (∀ ν : S → K, ν ᵥ* (μ • (1 : Matrix S S K) - M) = 0 ↔ ν ᵥ* laplacianizeCol M μ n₀ = 0) ↔
      ∃ x : S → K, M *ᵥ x = μ • x ∧ x n₀ ≠ 0 := by
  have hsub : ∀ x : S → K, (μ • (1 : Matrix S S K) - M) *ᵥ x = 0 ↔ M *ᵥ x = μ • x := fun x ↦ by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]
  simp_rw [← hsub]; rw [← piSingle_notMem_range_vecMul_iff n₀]
  constructor
  · intro heqv ⟨ν₀, hν₀⟩
    dsimp only at hν₀
    have hsum : (μ - 1) * ∑ i : S, ν₀ i = 1 := by
      have hs : ∑ j : S, (ν₀ ᵥ* (μ • (1 : Matrix S S K) - M)) j =
          ∑ j : S, Pi.single n₀ (1 : K) j := congrArg (fun v ↦ ∑ j : S, v j) hν₀
      have hsingle : ∑ j : S, Pi.single n₀ (1 : K) j = 1 := by simp [Pi.single_apply]
      rw [hsingle] at hs
      simp only [vecMul, dotProduct] at hs; rw [Finset.sum_comm] at hs
      have hrowA : ∀ i : S, ∑ j : S, (μ • (1 : Matrix S S K) - M) i j = μ - 1 := fun i ↦ by
        simp_rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hrow i]
        simp [Matrix.one_apply]
      simp_rw [← Finset.mul_sum, hrowA, ← Finset.sum_mul] at hs; linear_combination hs
    have hL0 : ν₀ ᵥ* laplacianizeCol M μ n₀ = 0 := by
      have hshift := vecMul_smul_one_sub_eq_vecMul_laplacianizeCol_add hrow μ n₀ ν₀
      rw [hν₀, hsum, one_smul] at hshift
      ext j; have hj := congr_fun hshift j
      rw [Pi.add_apply] at hj; rw [Pi.zero_apply]; linear_combination -hj
    have hA0 := congr_fun ((heqv ν₀).mpr hL0) n₀
    rw [hν₀, Pi.single_eq_same, Pi.zero_apply] at hA0
    exact one_ne_zero hA0
  · intro hnot ν
    refine ⟨fun hA ↦ ((vecMul_smul_one_sub_eq_zero_iff_laplacianizeCol_and_sum_eq_zero
      hrow hμ n₀ ν).mp hA).1, fun hL ↦ ?_⟩
    have hshift := vecMul_smul_one_sub_eq_vecMul_laplacianizeCol_add hrow μ n₀ ν
    rw [hL, zero_add] at hshift
    by_cases hc : (μ - 1) * ∑ i : S, ν i = 0
    · rw [hshift, hc, zero_smul]
    · refine False.elim (hnot ⟨((μ - 1) * ∑ i : S, ν i)⁻¹ • ν, ?_⟩)
      dsimp only
      rw [smul_vecMul, hshift, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Whenever `(μ • 1 - M).det = 0`, there exists a column `n₀ : S` admitting a right
`μ`-eigenvector `x` with `x n₀ ≠ 0`. -/
theorem exists_right_eigenvector_coord_ne_zero_of_det_eq_zero {M : Matrix S S K} {μ : K}
    (hdet : (μ • (1 : Matrix S S K) - M).det = 0) :
    ∃ n₀ : S, ∃ x : S → K, M *ᵥ x = μ • x ∧ x n₀ ≠ 0 := by
  obtain ⟨x, hx0, hx⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨n₀, hn₀⟩ := Function.ne_iff.mp hx0
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hx
  exact ⟨n₀, x, hx.symm, hn₀⟩

/-- **Nonvanishing of `(laplacianizeCol M μ n₀).principalMinorVec` at Corank One**: if
`∀ i, ∑ j, M i j = 1`, `μ ≠ 1`, `(μ • 1 - M).rank + 1 = Fintype.card S`, and `x` is a right
`μ`-eigenvector of `M` with `x n₀ ≠ 0`, then `(laplacianizeCol M μ n₀).principalMinorVec ≠ 0`. -/
theorem principalMinorVec_laplacianizeCol_ne_zero {M : Matrix S S K}
    (hrow : ∀ i : S, ∑ j : S, M i j = 1) {μ : K} (hμ : μ ≠ 1)
    (hrank : (μ • (1 : Matrix S S K) - M).rank + 1 = Fintype.card S)
    {n₀ : S} {x : S → K} (hx : M *ᵥ x = μ • x) (hxn₀ : x n₀ ≠ 0) :
    (laplacianizeCol M μ n₀).principalMinorVec ≠ 0 := by
  set A := μ • (1 : Matrix S S K) - M; set L := laplacianizeCol M μ n₀
  have heqv := (forall_vecMul_smul_one_sub_eq_zero_iff_laplacianizeCol hrow hμ n₀).mpr ⟨x, hx, hxn₀⟩
  have hker_eq : LinearMap.ker Lᵀ.mulVecLin = LinearMap.ker Aᵀ.mulVecLin := by
    ext ν; simp only [LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose]; exact (heqv ν).symm
  have hbalA := Aᵀ.mulVecLin.finrank_range_add_finrank_ker
  have hbalL := Lᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, rank_transpose, Module.finrank_fintype_fun_eq_card] at hbalA hbalL
  rw [hker_eq] at hbalL
  have hadj_ne : L.adjugate ≠ 0 := adjugate_ne_zero_of_rank_add_one_eq_card (by omega)
  intro hv0; apply hadj_ne; ext i r
  rw [adjugate_apply_eq_principalMinorVec_of_row_sum_eq_zero (sum_row_laplacianizeCol M μ n₀) i r,
    hv0, Pi.zero_apply, Matrix.zero_apply]

/-- **One-Dimensional `μ`-Left Eigenspace Spanning**: over a field `K`, if `∀ i, ∑ j, M i j = 1`,
`(μ • 1 - M).rank + 1 = Fintype.card S`, and `(laplacianizeCol M μ n₀).principalMinorVec ≠ 0`, then
`ν ᵥ* M = μ • ν` holds iff `ν` is a scalar multiple of
`(laplacianizeCol M μ n₀).principalMinorVec`. -/
theorem vecMul_eq_smul_iff_exists_smul_principalMinorVec_laplacianizeCol {M : Matrix S S K}
    (hrow : ∀ i : S, ∑ j : S, M i j = 1) {μ : K} {n₀ : S}
    (hrank : (μ • (1 : Matrix S S K) - M).rank + 1 = Fintype.card S)
    (hne : (laplacianizeCol M μ n₀).principalMinorVec ≠ 0) (ν : S → K) :
    ν ᵥ* M = μ • ν ↔ ∃ c : K, ν = c • (laplacianizeCol M μ n₀).principalMinorVec := by
  set A := μ • (1 : Matrix S S K) - M; set v := (laplacianizeCol M μ n₀).principalMinorVec
  have hdet : A.det = 0 := det_eq_zero_iff_rank_lt_card.mpr (by omega)
  have hv_eig : v ᵥ* M = μ • v :=
    vecMul_principalMinorVec_laplacianizeCol_eq_smul_of_det_eq_zero hrow hdet n₀
  constructor
  · intro hν
    have hbal := Aᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, rank_transpose, Module.finrank_fintype_fun_eq_card] at hbal
    have hker1 : Module.finrank K (LinearMap.ker Aᵀ.mulVecLin) = 1 := by omega
    have hv_ker : v ∈ LinearMap.ker Aᵀ.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose, vecMul_sub, vecMul_smul,
        vecMul_one, hv_eig, sub_self]
    have hν_ker : ν ∈ LinearMap.ker Aᵀ.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose, vecMul_sub, vecMul_smul,
        vecMul_one, hν, sub_self]
    let vSub : LinearMap.ker Aᵀ.mulVecLin := ⟨v, hv_ker⟩
    have hvSub_ne : vSub ≠ 0 := fun h ↦ hne (congrArg Subtype.val h)
    have hspan : Submodule.span K {vSub} = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hvSub_ne).trans hker1.symm)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hspan.symm ▸ (Submodule.mem_top : (⟨ν, hν_ker⟩ : LinearMap.ker Aᵀ.mulVecLin) ∈ ⊤))
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  · rintro ⟨c, hν⟩
    rw [hν, smul_vecMul, hv_eig, smul_comm]

end Field

end ZeroRowSumAndLaplacianize

/-! ### 3. Single-Gateway First-Exit Determinantal Ratios -/

section AlgebraicResolventDiagonal

/-- Over any commutative ring `R`, the `(i, i)` entry of `(1 - A).adjugate` equals the `(i, i)`
principal minor `det (1 - A|_{≠ i})`. -/
theorem adjugate_one_sub_apply_self {F R : Type*} [Fintype F] [DecidableEq F] [CommRing R]
    (A : Matrix F F R) (i : F) :
    ((1 : Matrix F F R) - A).adjugate i i =
      ((1 : Matrix {x : F // x ≠ i} {x : F // x ≠ i} R) -
        A.submatrix (Subtype.val : {x : F // x ≠ i} → F) Subtype.val).det := by
  rw [← principalMinorVec_eq_adjugate_self, principalMinorVec_apply,
    submatrix_one_sub_eq A Subtype.val_injective]

/-- Over a field `K`, whenever `(1 - A).det ≠ 0`, the `(i, i)` entry of `(1 - A)⁻¹` equals the
ratio `det (1 - A|_{≠ i}) / det (1 - A)`. -/
theorem inv_one_sub_apply_self {F K : Type*} [Fintype F] [DecidableEq F] [Field K]
    (A : Matrix F F K) (hdet : ((1 : Matrix F F K) - A).det ≠ 0) (i : F) :
    (((1 : Matrix F F K) - A)⁻¹) i i =
      ((1 : Matrix {x : F // x ≠ i} {x : F // x ≠ i} K) -
        A.submatrix (Subtype.val : {x : F // x ≠ i} → F) Subtype.val).det /
      ((1 : Matrix F F K) - A).det := by
  let _ := hdet
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
    adjugate_one_sub_apply_self, div_eq_inv_mul]

/-- Every finite row-substochastic real matrix `A` satisfies `0 ≤ ((1 : Matrix F F ℝ) - A).det`. -/
theorem det_one_sub_nonneg_of_isRowSubstochastic {F : Type*} [Fintype F] [DecidableEq F]
    {A : Matrix F F ℝ} (hA : A.IsRowSubstochastic) : 0 ≤ ((1 : Matrix F F ℝ) - A).det := by
  let P : Matrix (Option F) (Option F) ℝ := Matrix.of fun x y ↦ match x, y with
    | none, none => 1 | none, some _ => 0
    | some u, none => 1 - ∑ v : F, A u v | some u, some v => A u v
  have hP_nn : ∀ x y : Option F, 0 ≤ P x y := by
    rintro (_ | u) (_ | v)
    · exact zero_le_one
    · exact le_rfl
    · exact sub_nonneg.mpr (hA.rowSum_le_one u)
    · exact hA.nonneg u v
  have hP_row : ∀ x ∉ ({none} : Finset (Option F)), ∑ y : Option F, P x y = 1 := by
    rintro (_ | u) hu
    · exact absurd (Finset.mem_singleton_self none) hu
    · rw [Fintype.sum_option]; simp only [P, Matrix.of_apply]; ring
  let e : F ≃ {x : Option F // x ∉ ({none} : Finset (Option F))} :=
    ⟨fun u ↦ ⟨some u, by simp⟩,
     fun x ↦ Option.get x.1 (Option.isSome_iff_ne_none.mpr (by simpa using x.2)),
     fun _ ↦ rfl, fun x ↦ Subtype.ext (Option.some_get _)⟩
  have hsub : (1 : Matrix F F ℝ) - A =
      ((1 : Matrix {x : Option F // x ∉ ({none} : Finset (Option F))} _ ℝ) -
        P.submatrix Subtype.val Subtype.val).submatrix e e := by
    ext u v; simp [e, P, Matrix.one_apply]
  rw [hsub, det_submatrix_equiv_self e,
    PaperLib.ProbabilityTheory.det_one_sub_submatrix_eq_sum_wGraphWeight P {none} hP_row]
  refine Finset.sum_nonneg fun g _ ↦ ?_
  rw [PaperLib.ProbabilityTheory.wGraphWeight_def]
  exact Finset.prod_nonneg fun x _ ↦ hP_nn x (g x)

/-- For a row-substochastic matrix `A`, `perronRoot A < 1` holds iff every row eventually has row
sum strictly less than `1`. -/
theorem perronRoot_lt_one_iff_forall_exists_pow_rowSum_lt_one {F : Type*} [Fintype F]
    [DecidableEq F] {A : Matrix F F ℝ} (hA : A.IsRowSubstochastic) :
    perronRoot A < 1 ↔ ∀ u : F, ∃ k : ℕ, ∑ v : F, (A ^ k) u v < 1 := by
  refine ⟨fun hρ u ↦ ?_, fun h ↦ perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hA fun u ↦ ?_⟩
  · have ht := tendsto_pow_atTop_zero_of_perronRoot_lt_one hρ
    have hsum_zero : ∀ s : Finset F, Tendsto (fun k : ℕ ↦ ∑ v ∈ s, (A ^ k) u v) atTop (𝓝 0) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht u) a).add ih
    exact ((tendsto_order.mp (hsum_zero Finset.univ)).2 1 zero_lt_one).exists
  · obtain ⟨k, hk⟩ := h u
    refine ⟨k, ?_, hk⟩
    by_contra hk0; rw [Nat.eq_zero_of_not_pos hk0, pow_zero] at hk; simp [Matrix.one_apply] at hk

/-- If `A : Matrix F F ℝ` is row-substochastic with `perronRoot A < 1`, then
`0 < ((1 : Matrix F F ℝ) - A).det`. -/
theorem det_one_sub_pos_of_isRowSubstochastic_of_perronRoot_lt_one {F : Type*} [Fintype F]
    [DecidableEq F] {A : Matrix F F ℝ} (hA : A.IsRowSubstochastic) (hρ : perronRoot A < 1) :
    0 < ((1 : Matrix F F ℝ) - A).det := by
  have hunit : IsUnit ((1 : Matrix F F ℝ) - A).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_perronRoot_lt_one hρ)
  exact lt_of_le_of_ne (det_one_sub_nonneg_of_isRowSubstochastic hA) hunit.ne_zero.symm

end AlgebraicResolventDiagonal

end Matrix

namespace ProbabilityTheory.Kernel

section SingleGatewayExit

private lemma isRowSubstochastic_submatrix {V : Type*} {U : Matrix V V ℝ}
    (hU : IsStochasticMatrix U) (F : Finset V) :
    (U.submatrix (Subtype.val : F → V) Subtype.val).IsRowSubstochastic :=
  ⟨fun u v ↦ hU.nonneg u.1 v.1, fun u ↦ (Finset.sum_coe_sort F (fun v ↦ U u.1 v)).trans_le
    ((Summable.sum_le_tsum F (fun v _ ↦ hU.nonneg u.1 v) (hU.summable u.1)).trans_eq
      (hU.tsum_eq_one u.1))⟩

private def directExitAtEvent {V : Type*} (F : Finset V) (r : V) (m : ℕ) : Set (ℕ → V) :=
  {ω : ℕ → V | (∀ k < m, ω k ∈ F) ∧ ω m = r}

private lemma hittingAfter_lt_compl_eq_iUnion_directExitAtEvent {V : Type*} (F : Finset V)
    (r : V) :
    {ω : ℕ → V | hittingAfter (fun k ω ↦ ω k) {r} 0 ω <
        hittingAfter (fun k ω ↦ ω k) ((F : Set V) ∪ {r})ᶜ 0 ω} =
      ⋃ m : ℕ, directExitAtEvent F r m := by
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, directExitAtEvent]
  constructor
  · intro hlt
    have hne : hittingAfter (fun k ω ↦ ω k) {r} 0 ω ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨m, hm_coe⟩ := WithTop.ne_top_iff_exists.mp hne
    have hωm : ω m = r := by
      have hmem := hittingAfter_mem_set_of_ne_top hne
      rw [← hm_coe] at hmem
      exact Set.mem_singleton_iff.mp hmem
    refine ⟨m, fun k hk ↦ ?_, hωm⟩
    have hk_wt : (k : WithTop ℕ) < (m : WithTop ℕ) := WithTop.coe_lt_coe.mpr hk
    have hnot_r : ω k ≠ r := Set.mem_singleton_iff.not.mp
      (notMem_of_lt_hittingAfter (hk_wt.trans_eq hm_coe) (Nat.zero_le k))
    have hmem_union : ω k ∈ (F : Set V) ∪ {r} := Set.notMem_compl_iff.mp
      (notMem_of_lt_hittingAfter (hk_wt.trans (hm_coe.trans_lt hlt)) (Nat.zero_le k))
    exact hmem_union.resolve_right fun hkr ↦ hnot_r (Set.mem_singleton_iff.mp hkr)
  · rintro ⟨m, hkF, hωm⟩
    refine lt_of_le_of_lt
      (hittingAfter_le_of_mem (Nat.zero_le m) (Set.mem_singleton_iff.mpr hωm)) ?_
    by_contra hnot_lt
    have hle_c := not_lt.mp hnot_lt
    have hne_c := ne_top_of_le_ne_top (WithTop.coe_ne_top (a := m)) hle_c
    obtain ⟨k₀, hk₀_coe⟩ := WithTop.ne_top_iff_exists.mp hne_c
    have hk₀_le : k₀ ≤ m := WithTop.coe_le_coe.mp (hk₀_coe.trans_le hle_c)
    have hk₀_mem : ω k₀ ∈ ((F : Set V) ∪ {r})ᶜ := by
      have hmem := hittingAfter_mem_set_of_ne_top hne_c
      rwa [← hk₀_coe] at hmem
    rcases lt_or_eq_of_le hk₀_le with hk₀_lt | rfl
    · exact hk₀_mem (Or.inl (hkF k₀ hk₀_lt))
    · exact hk₀_mem (Or.inr (Set.mem_singleton_iff.mpr hωm))

private lemma pairwise_disjoint_directExitAtEvent {V : Type*} (F : Finset V) {r : V} (hr : r ∉ F) :
    Pairwise (Disjoint on directExitAtEvent F r) := by
  intro m₁ m₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ω hm₁ hm₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hr (hm₁.2 ▸ hm₂.1 m₁ hlt)
  · exact hr (hm₂.2 ▸ hm₁.1 m₂ hgt)

private lemma measurableSet_directExitAtEvent {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] (F : Finset V) (r : V) (m : ℕ) :
    MeasurableSet (directExitAtEvent F r m) := by
  have heq : directExitAtEvent F r m =
      (⋂ k ∈ Finset.range m, (fun ω : ℕ → V ↦ ω k) ⁻¹' (F : Set V)) ∩
        (fun ω : ℕ → V ↦ ω m) ⁻¹' {r} := by ext ω; simp [directExitAtEvent, Finset.mem_range]
  rw [heq]
  exact (MeasurableSet.biInter (Set.to_countable _) fun k _ ↦
    F.measurableSet.preimage (measurable_pi_apply k)).inter
    ((measurableSet_singleton r).preimage (measurable_pi_apply m))

private lemma sum_traj_prod_eq_pow_mulVec {F : Type*} [Fintype F] [DecidableEq F]
    (A : Matrix F F ℝ) (b : F → ℝ) (u : F) (n : ℕ) :
    ∑ w : Fin (n + 1) → F, (if u = w 0 then 1 else 0) *
        (∏ t : Fin n, A (w t.castSucc) (w t.succ)) * b (w (Fin.last n)) =
      ∑ v : F, (A ^ n) u v * b v := by
  induction n generalizing b with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) F).symm.sum_comp]; simp only [Fin.prod_univ_zero, mul_one]
    exact Finset.sum_congr rfl fun v _ ↦ by
      simp [Equiv.funUnique_symm_apply, pow_zero, Matrix.one_apply]
  | succ n ih =>
    let splitEquiv : (Fin (n + 1) → F) × F ≃ (Fin (n + 2) → F) :=
      { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ F) p.1 p.2
        invFun := fun w ↦ (Fin.init w, w (Fin.last (n + 1)))
        left_inv := fun p ↦ Prod.ext
          (Fin.init_snoc (α := fun _ ↦ F) p.2 p.1)
          (Fin.snoc_last (α := fun _ ↦ F) p.2 p.1)
        right_inv := fun w ↦ Fin.snoc_init_self w }
    rw [← splitEquiv.sum_comp, Fintype.sum_prod_type]
    have hstep : ∀ (w₀ : Fin (n + 1) → F) (v : F),
        (if u = splitEquiv (w₀, v) 0 then 1 else 0) *
          (∏ t : Fin (n + 1), A (splitEquiv (w₀, v) t.castSucc) (splitEquiv (w₀, v) t.succ)) *
          b (splitEquiv (w₀, v) (Fin.last (n + 1))) =
        (if u = w₀ 0 then 1 else 0) * (∏ t : Fin n, A (w₀ t.castSucc) (w₀ t.succ)) *
          (A (w₀ (Fin.last n)) v * b v) := fun w₀ v ↦ by
      have h0 : splitEquiv (w₀, v) 0 = w₀ 0 := Fin.snoc_castSucc (α := fun _ ↦ F) v w₀ 0
      have hlast : splitEquiv (w₀, v) (Fin.last (n + 1)) = v :=
        Fin.snoc_last (α := fun _ ↦ F) v w₀
      rw [h0, hlast, Fin.prod_univ_castSucc]
      have hprod : ∏ i : Fin n, A (Fin.snoc (α := fun _ ↦ F) w₀ v i.castSucc.castSucc)
          (Fin.snoc (α := fun _ ↦ F) w₀ v i.castSucc.succ) =
          ∏ i : Fin n, A (w₀ i.castSucc) (w₀ i.succ) :=
        Finset.prod_congr rfl fun i _ ↦ by
          rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
      have hend : A (Fin.snoc (α := fun _ ↦ F) w₀ v (Fin.last n).castSucc)
          (Fin.snoc (α := fun _ ↦ F) w₀ v (Fin.last n).succ) = A (w₀ (Fin.last n)) v := by
        rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      simp only [splitEquiv, Equiv.coe_fn_mk]; rw [hprod, hend]; ring
    simp_rw [hstep, ← Finset.mul_sum]; rw [ih (fun x ↦ ∑ v : F, A x v * b v)]
    simp_rw [pow_succ, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma submatrix_pow_le_matrixPow {U : Matrix V V ℝ} (hU : IsStochasticMatrix U)
    (F : Finset V) [DecidableEq F] (k : ℕ) (u v : F) :
    ((U.submatrix (Subtype.val : F → V) Subtype.val) ^ k) u v ≤ matrixPow U k u.1 v.1 := by
  set A := U.submatrix (Subtype.val : F → V) Subtype.val
  induction k generalizing v with
  | zero =>
    change (1 : Matrix F F ℝ) u v ≤ matrixPow U 0 u.1 v.1
    by_cases huv : u = v
    · subst huv; rw [Matrix.one_apply_eq, matrixPow_zero_self (P := U)]
    · rw [Matrix.one_apply_ne huv, matrixPow_zero_of_ne (P := U) (Subtype.ext_iff.not.mp huv)]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, matrixPow_succ_right hU k u.1 v.1]
    calc ∑ w : F, (A ^ k) u w * A w v
        ≤ ∑ w : F, matrixPow U k u.1 w.1 * U w.1 v.1 :=
          Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right (ih w) (hU.nonneg w.1 v.1)
      _ = ∑ w ∈ F, matrixPow U k u.1 w * U w v.1 :=
          Finset.sum_coe_sort F (fun w ↦ matrixPow U k u.1 w * U w v.1)
      _ ≤ ∑' w : V, matrixPow U k u.1 w * U w v.1 :=
          Summable.sum_le_tsum F (fun w _ ↦ mul_nonneg (matrixPow_nonneg U k u.1 w)
            (hU.nonneg w v.1))
            (by simpa [matrixPow_one hU] using summable_matrixPow_mul hU k 1 u.1 v.1)

/-- **Equivalence of Finite-Subset Escape Criteria**: for a countable-state stochastic matrix `U`
and finite subset `F : Finset V`, `perronRoot (U|_F) < 1` holds iff every state `u ∈ F` has a power
`k` where the `U`-probability of being in `F` at time `k` is strictly less than `1`. -/
theorem perronRoot_submatrix_lt_one_iff_forall_exists_matrixPow_lt_one
    {U : Matrix V V ℝ} (hU : IsStochasticMatrix U) (F : Finset V) :
    Matrix.perronRoot (U.submatrix (Subtype.val : F → V) Subtype.val) < 1 ↔
      ∀ u ∈ F, ∃ k : ℕ, ∑ v ∈ F, matrixPow U k u v < 1 := by
  classical
  have hA := isRowSubstochastic_submatrix hU F
  rw [Matrix.perronRoot_lt_one_iff_forall_exists_pow_rowSum_lt_one hA]
  set A := U.submatrix (Subtype.val : F → V) Subtype.val
  constructor
  · intro h u hu
    let uF : F := ⟨u, hu⟩
    obtain ⟨k₀, hk₀⟩ := h uF
    have hex : ∃ m : ℕ, ∑ v : F, (A ^ (m + 1)) uF v < 1 := by
      cases k₀ with | zero => simp [Matrix.one_apply] at hk₀ | succ m => exact ⟨m, hk₀⟩
    let m := Nat.find hex
    have hm_lt : ∑ v : F, (A ^ (m + 1)) uF v < 1 := Nat.find_spec hex
    have hm_eq : ∑ w : F, (A ^ m) uF w = 1 := by
      rcases hm_def : Nat.find hex with _ | m'
      · change ∑ w : F, (A ^ Nat.find hex) uF w = 1
        rw [hm_def]; simp [Matrix.one_apply]
      · change ∑ w : F, (A ^ Nat.find hex) uF w = 1
        rw [hm_def]
        have hle := (hA.pow (m' + 1)).rowSum_le_one uF
        have hlt_m : m' < Nat.find hex := by omega
        have hge := not_lt.mp (Nat.find_min hex hlt_m)
        exact le_antisymm hle hge
    have hex_w : ∃ w : F, 0 < (A ^ m) uF w ∧ ∑ v : F, A w v < 1 := by
      by_contra hall; push Not at hall
      have h1 : ∑ v : F, (A ^ (m + 1)) uF v = ∑ w : F, (A ^ m) uF w * ∑ v : F, A w v := by
        simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_comm
      have h2 : ∀ w : F, (A ^ m) uF w * ∑ v : F, A w v = (A ^ m) uF w := fun w ↦ by
        rcases eq_or_lt_of_le ((hA.pow m).nonneg uF w) with h0 | hpos
        · rw [← h0, zero_mul]
        · rw [le_antisymm (hA.rowSum_le_one w) (hall w hpos), mul_one]
      rw [h1, Finset.sum_congr rfl fun w _ ↦ h2 w, hm_eq] at hm_lt; exact lt_irrefl 1 hm_lt
    obtain ⟨w, hw_pos, hw_sum⟩ := hex_w
    have hex_z : ∃ z ∉ F, 0 < U w.1 z := by
      by_contra hnoz; push Not at hnoz
      have htsum : ∑' z : V, U w.1 z = ∑ v ∈ F, U w.1 v :=
        tsum_eq_sum fun z hz ↦ le_antisymm (hnoz z hz) (hU.nonneg w.1 z)
      exact hw_sum.ne ((Finset.sum_coe_sort F fun v ↦ U w.1 v).trans
        (htsum.symm.trans (hU.tsum_eq_one w.1)))
    obtain ⟨z, hzF, hUz⟩ := hex_z
    have hstep_z : (A ^ m) uF w * U w.1 z ≤ matrixPow U (m + 1) u z := by
      calc (A ^ m) uF w * U w.1 z
          ≤ matrixPow U m u w.1 * matrixPow U 1 w.1 z := by
            rw [matrixPow_one hU]
            exact mul_le_mul_of_nonneg_right (submatrix_pow_le_matrixPow hU F m uF w) hUz.le
        _ ≤ matrixPow U (m + 1) u z := mul_le_matrixPow_add hU m 1 u w.1 z
    have hpow_z : 0 < matrixPow U (m + 1) u z := (mul_pos hw_pos hUz).trans_le hstep_z
    have hPm1 := isStochasticMatrix_matrixPow hU (m + 1)
    have hins : ∑ v ∈ insert z F, matrixPow U (m + 1) u v ≤ 1 :=
      (Summable.sum_le_tsum (insert z F) (fun v _ ↦ hPm1.nonneg u v)
        (hPm1.summable u)).trans_eq (hPm1.tsum_eq_one u)
    rw [Finset.sum_insert hzF] at hins; exact ⟨m + 1, by linarith⟩
  · intro h u; obtain ⟨k, hk⟩ := h u.1 u.2
    exact ⟨k, ((Finset.sum_le_sum fun v _ ↦ submatrix_pow_le_matrixPow hU F k u v).trans_eq
      (Finset.sum_coe_sort F fun v ↦ matrixPow U k u.1 v)).trans_lt hk⟩

/-- Strict positivity `0 < det (1 - U|_F)` under finite-subset escape on a countable-state
stochastic matrix `U`. -/
theorem det_one_sub_submatrix_pos_of_forall_exists_matrixPow_lt_one [DecidableEq V]
    {U : Matrix V V ℝ} (hU : IsStochasticMatrix U) (F : Finset V)
    (hesc : ∀ u ∈ F, ∃ k : ℕ, ∑ v ∈ F, matrixPow U k u v < 1) :
    0 < ((1 : Matrix F F ℝ) - U.submatrix (Subtype.val : F → V) Subtype.val).det :=
  Matrix.det_one_sub_pos_of_isRowSubstochastic_of_perronRoot_lt_one
    (isRowSubstochastic_submatrix hU F)
    ((perronRoot_submatrix_lt_one_iff_forall_exists_matrixPow_lt_one hU F).mpr hesc)

private lemma pathLaw_real_directExitAtEvent_succ [DecidableEq V] {U : Matrix V V ℝ}
    (hU : IsStochasticMatrix U) (F : Finset V) (r : V) (u : F) (n : ℕ) :
    (pathLaw U u.1).real (directExitAtEvent F r (n + 1)) =
      ∑ v : F, ((U.submatrix (Subtype.val : F → V) Subtype.val) ^ n) u v * U v.1 r := by
  let _ := isProbabilityMeasure_pathLaw hU u.1
  let extendTraj : (Fin (n + 1) → F) → Fin (n + 2) → V := fun w ↦
    Fin.snoc (α := fun _ ↦ V) (fun t ↦ (w t).1) r
  let cyl : (Fin (n + 1) → F) → Set (ℕ → V) := fun w ↦
    {ω : ℕ → V | ∀ k : Fin (n + 2), ω k.1 = extendTraj w k}
  have hdisj : (↑(Finset.univ : Finset (Fin (n + 1) → F)) : Set (Fin (n + 1) → F)).PairwiseDisjoint
      cyl := by
    intro w₁ _ w₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂; apply hne; ext t
    have ht1 := h₁ t.castSucc; have ht2 := h₂ t.castSucc
    simp only [extendTraj, Fin.snoc_castSucc] at ht1 ht2; exact ht1.symm.trans ht2
  have hmeas_cyl : ∀ w : Fin (n + 1) → F, MeasurableSet (cyl w) := fun w ↦ by
    have heq : cyl w = ⋂ k : Fin (n + 2),
        (fun ω : ℕ → V ↦ ω k.1) ⁻¹' {extendTraj w k} := by ext ω; simp [cyl]
    rw [heq]; exact MeasurableSet.iInter fun k ↦
      (measurableSet_singleton _).preimage (measurable_pi_apply k.1)
  have hunion : directExitAtEvent F r (n + 1) =
      ⋃ w ∈ (Finset.univ : Finset (Fin (n + 1) → F)), cyl w := by
    ext ω; simp only [directExitAtEvent, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, cyl,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨hkF, hωr⟩ ↦ ⟨fun t ↦ ⟨ω t.1, hkF t.1 t.2⟩, fun k ↦ ?_⟩,
      fun ⟨w, hw⟩ ↦ ⟨fun k hk ↦ ?_, by simpa [extendTraj] using hw (Fin.last (n + 1))⟩⟩
    · cases k using Fin.lastCases with
      | last => simp [extendTraj, hωr]
      | cast t => simp [extendTraj]
    · let t : Fin (n + 1) := ⟨k, hk⟩
      have htk := hw t.castSucc; simp only [Fin.val_castSucc, extendTraj, Fin.snoc_castSucc] at htk
      rw [htk]; exact (w t).2
  rw [hunion, measureReal_biUnion_finset hdisj (fun w _ ↦ hmeas_cyl w)]
  have hterm : ∀ w : Fin (n + 1) → F, (pathLaw U u.1).real (cyl w) =
      (if u = w 0 then 1 else 0) *
        (∏ t : Fin n, U (w t.castSucc).1 (w t.succ).1) * U (w (Fin.last n)).1 r := fun w ↦ by
    dsimp only [cyl]; rw [pathLaw_real_cylinder_eq_prod hU (n + 1) u.1 (extendTraj w)]
    have h0 : extendTraj w 0 = (w 0).1 :=
      Fin.snoc_castSucc (α := fun _ ↦ V) r (fun t ↦ (w t).1) 0
    have hif : (if u.1 = extendTraj w 0 then (1 : ℝ) else 0) = if u = w 0 then 1 else 0 := by
      rw [h0]
      by_cases huw : u = w 0
      · subst huw; simp
      · have hne_val : u.1 ≠ (w 0).1 := fun h ↦ huw (Subtype.ext h)
        simp [huw, hne_val]
    rw [hif, Fin.prod_univ_castSucc, mul_assoc]; congr 1
    have hprod : ∏ i : Fin n, U (extendTraj w i.castSucc.castSucc)
        (extendTraj w i.castSucc.succ) = ∏ t : Fin n, U (w t.castSucc).1 (w t.succ).1 :=
      Finset.prod_congr rfl fun i _ ↦ by
        simp only [extendTraj, Fin.snoc_castSucc, ← Fin.castSucc_succ]
    have hend : U (extendTraj w (Fin.last n).castSucc) (extendTraj w (Fin.last n).succ) =
        U (w (Fin.last n)).1 r := by
      simp only [extendTraj, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
    rw [hprod, hend]
  simp_rw [hterm]
  exact sum_traj_prod_eq_pow_mulVec (U.submatrix (Subtype.val : F → V) Subtype.val)
    (fun v ↦ U v.1 r) u n

/-- **General Finite-Subset Gateway Exit Identity**: for a countable-state stochastic matrix `U`,
finite subset `F : Finset V`, target `r ∉ F`, and escape from `F`, the probability starting at
`u ∈ F` of hitting `{r}` strictly before `((F : Set V) ∪ {r})ᶜ` equals
`∑ v : F, ((1 - U|_F)⁻¹ u v) * U v.1 r`. -/
theorem pathLaw_real_hittingAfter_lt_compl_eq_sum_inv [DecidableEq V] {U : Matrix V V ℝ}
    (hU : IsStochasticMatrix U) (F : Finset V) {r : V} (hr : r ∉ F)
    (hesc : ∀ x ∈ F, ∃ k : ℕ, ∑ y ∈ F, matrixPow U k x y < 1) {u : V} (hu : u ∈ F) :
    (pathLaw U u).real {ω : ℕ → V | hittingAfter (fun k ω ↦ ω k) {r} 0 ω <
        hittingAfter (fun k ω ↦ ω k) ((F : Set V) ∪ {r})ᶜ 0 ω} =
      ∑ v : F, (((1 : Matrix F F ℝ) - U.submatrix (Subtype.val : F → V) Subtype.val)⁻¹ :
        Matrix F F ℝ) ⟨u, hu⟩ v * U v.1 r := by
  let _ := isProbabilityMeasure_pathLaw hU u
  let uF : F := ⟨u, hu⟩; set A := U.submatrix (Subtype.val : F → V) Subtype.val
  have hρ := (perronRoot_submatrix_lt_one_iff_forall_exists_matrixPow_lt_one hU F).mpr hesc
  rw [hittingAfter_lt_compl_eq_iUnion_directExitAtEvent F r, Measure.real,
    measure_iUnion (pairwise_disjoint_directExitAtEvent F hr)
      (measurableSet_directExitAtEvent F r),
    ENNReal.tsum_toReal_eq (fun m ↦ measure_ne_top _ _)]
  change ∑' m : ℕ, (pathLaw U u).real (directExitAtEvent F r m) = _
  have hsum_m : Summable (fun m : ℕ ↦ (pathLaw U u).real (directExitAtEvent F r m)) := by
    refine ENNReal.summable_toReal ?_
    rw [← measure_iUnion (pairwise_disjoint_directExitAtEvent F hr)
      (measurableSet_directExitAtEvent F r)]
    exact measure_ne_top _ _
  rw [hsum_m.tsum_eq_zero_add]
  have h0 : (pathLaw U u).real (directExitAtEvent F r 0) = 0 := by
    have heq0 : directExitAtEvent F r 0 = {ω : ℕ → V | ω 0 = r} := by
      ext ω; simp [directExitAtEvent]
    have hur : u ≠ r := fun h ↦ hr (h ▸ hu)
    rw [heq0, Measure.real_def, pathLaw_apply_coord_zero hU u r, ite_eq_right_iff.mpr
      (fun h ↦ absurd h hur), ENNReal.toReal_zero]
  have hsucc : (fun n : ℕ ↦ (pathLaw U u).real (directExitAtEvent F r (n + 1))) =
      fun n ↦ ∑ v : F, (A ^ n) uF v * U v.1 r :=
    funext (pathLaw_real_directExitAtEvent_succ hU F r uF)
  rw [h0, zero_add, hsucc]
  exact (hasSum_sum fun v _ ↦ (Pi.hasSum.mp (Pi.hasSum.mp
    (Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ) uF) v).mul_right (U v.1 r)).tsum_eq

/-- **Single-Gateway First-Exit Determinantal Ratio (`pathLaw` form)**: if `U` is a countable-state
stochastic matrix, `F : Finset V`, `r ∉ F`, `i ∈ F`, `U u r = 0` for all `u ∈ F \ {i}`, and every
state in `F` can escape `F`, then starting at `i`, the probability of hitting `{r}` strictly before
`((F : Set V) ∪ {r})ᶜ` equals `(det (1 - U|_{F \ {i}}) / det (1 - U|_F)) * U i r`. -/
theorem pathLaw_real_hittingAfter_lt_compl_single_gateway [DecidableEq V] {U : Matrix V V ℝ}
    (hU : IsStochasticMatrix U) (F : Finset V) {r i : V} (hr : r ∉ F) (hi : i ∈ F)
    (hgate : ∀ u ∈ F, u ≠ i → U u r = 0)
    (hesc : ∀ u ∈ F, ∃ k : ℕ, ∑ v ∈ F, matrixPow U k u v < 1) :
    (pathLaw U i).real {ω : ℕ → V | hittingAfter (fun k ω ↦ ω k) {r} 0 ω <
        hittingAfter (fun k ω ↦ ω k) ((F : Set V) ∪ {r})ᶜ 0 ω} =
      (((1 : Matrix {x : F // x.1 ≠ i} {x : F // x.1 ≠ i} ℝ) -
          U.submatrix (fun x : {x : F // x.1 ≠ i} ↦ x.1.1)
            (fun x : {x : F // x.1 ≠ i} ↦ x.1.1)).det /
        ((1 : Matrix F F ℝ) - U.submatrix (Subtype.val : F → V) Subtype.val).det) * U i r := by
  rw [pathLaw_real_hittingAfter_lt_compl_eq_sum_inv hU F hr hesc hi]
  let iF : F := ⟨i, hi⟩
  have hdet_pos := det_one_sub_submatrix_pos_of_forall_exists_matrixPow_lt_one hU F hesc
  rw [Finset.sum_eq_single iF
    (fun v _ hv ↦ by rw [hgate v.1 v.2 (fun h ↦ hv (Subtype.ext h)), mul_zero])
    (fun hnot ↦ absurd (Finset.mem_univ iF) hnot), Matrix.inv_one_sub_apply_self _ hdet_pos.ne' iF]
  congr 2
  let e : {x : F // x ≠ iF} ≃ {x : F // x.1 ≠ i} :=
    ⟨fun x ↦ ⟨x.1, fun h ↦ x.2 (Subtype.ext h)⟩,
     fun x ↦ ⟨x.1, fun h ↦ x.2 (congrArg Subtype.val h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1; ext x y
  by_cases hxy : x = y
  · subst hxy; simp [e]
  · have hne : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hxy
    simp [e, hxy, hne]

/-- **Single-Gateway First-Exit Determinantal Ratio (`markovChainLaw` form)**: canonical
`TauCeti.Probability.markovChainLaw` statement with `F.erase i` principal submatrix. -/
theorem markovChainLaw_real_hittingAfter_lt_compl_single_gateway [DecidableEq V]
    {U : Matrix V V ℝ} (hU : IsStochasticMatrix U)
    [IsMarkovKernel (transitionKernelOfMatrix U)] (F : Finset V) {r i : V}
    (hr : r ∉ F) (hi : i ∈ F) (hgate : ∀ u ∈ F, u ≠ i → U u r = 0)
    (hesc : ∀ u ∈ F, ∃ k : ℕ, ∑ v ∈ F, matrixPow U k u v < 1) :
    (markovChainLaw (Measure.dirac i) (transitionKernelOfMatrix U)).real
        {ω : ℕ → V | hittingAfter (fun k ω ↦ ω k) {r} 0 ω <
          hittingAfter (fun k ω ↦ ω k) ((F : Set V) ∪ {r})ᶜ 0 ω} =
      (((1 : Matrix (F.erase i) (F.erase i) ℝ) -
          U.submatrix (Subtype.val : F.erase i → V) Subtype.val).det /
        ((1 : Matrix F F ℝ) - U.submatrix (Subtype.val : F → V) Subtype.val).det) * U i r := by
  rw [← pathLaw_eq_markovChainLaw hU i,
    pathLaw_real_hittingAfter_lt_compl_single_gateway hU F hr hi hgate hesc]; congr 2
  let e : {x : F // x.1 ≠ i} ≃ ↥(F.erase i) :=
    ⟨fun x ↦ ⟨x.1.1, Finset.mem_erase.mpr ⟨x.2, x.1.2⟩⟩,
     fun y ↦ ⟨⟨y.1, Finset.mem_of_mem_erase y.2⟩, (Finset.mem_erase.mp y.2).1⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1; ext x y
  by_cases hxy : x = y
  · subst hxy; simp [e]
  · have hne : x.1.1 ≠ y.1.1 := fun h ↦ hxy (Subtype.ext (Subtype.ext h))
    simp [e, hxy, hne]

end SingleGatewayExit

end ProbabilityTheory.Kernel

/-! ### 4. Concrete `[Nontrivial]` Witnesses and Sharpness Counterexamples -/

namespace Matrix

section ThreeStateWitnesses

/-- Asymmetric irreducible `3`-state row-stochastic matrix
`![![0, 2/3, 1/3], ![1/2, 0, 1/2], ![1, 0, 0]]`. -/
noncomputable def asymmThreeChain : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 2 / 3, 1 / 3; 1 / 2, 0, 1 / 2; 1, 0, 0]

/-- Definitional expansion of `Matrix.asymmThreeChain`. -/
theorem asymmThreeChain_def :
    asymmThreeChain = !![0, 2 / 3, 1 / 3; 1 / 2, 0, 1 / 2; 1, 0, 0] := rfl

@[simp, grind =]
theorem asymmThreeChain_apply (i j : Fin 3) :
    asymmThreeChain i j = (!![0, 2 / 3, 1 / 3; 1 / 2, 0, 1 / 2; 1, 0, 0] :
      Matrix (Fin 3) (Fin 3) ℝ) i j := rfl

/-- Stationary probability vector `![3/7, 2/7, 2/7]` of `Matrix.asymmThreeChain`. -/
noncomputable def asymmThreeStat : Fin 3 → ℝ := ![3 / 7, 2 / 7, 2 / 7]

/-- Definitional expansion of `Matrix.asymmThreeStat`. -/
theorem asymmThreeStat_def : asymmThreeStat = ![3 / 7, 2 / 7, 2 / 7] := rfl

@[simp, grind =]
theorem asymmThreeStat_apply (i : Fin 3) :
    asymmThreeStat i = (![3 / 7, 2 / 7, 2 / 7] : Fin 3 → ℝ) i := rfl

/-- `asymmThreeChain` is row-stochastic, irreducible, has `2 × 2` principal minors `(1, 2/3, 2/3)`
on `1 - asymmThreeChain`, stationary law `(3/7, 2/7, 2/7)` matching `stationary_eq_det_one_sub_div`,
and violates detailed balance (`asymmThreeStat 0 * P 0 2 ≠ asymmThreeStat 2 * P 2 0`). -/
theorem asymmThreeChain_stationary_and_nonreversible :
    ProbabilityTheory.IsStochasticMatrix asymmThreeChain ∧
      asymmThreeChain.IsIrreducible ∧
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) - asymmThreeChain).principalMinorVec = ![1, 2 / 3, 2 / 3] ∧
      ProbabilityTheory.IsStationaryMeasure asymmThreeChain asymmThreeStat ∧
      ProbabilityTheory.IsProbDist asymmThreeStat ∧
      ∃ i j : Fin 3,
        asymmThreeStat i * asymmThreeChain i j ≠ asymmThreeStat j * asymmThreeChain j i := by
  have hnn : ∀ i j : Fin 3, 0 ≤ asymmThreeChain i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [asymmThreeChain_apply]
  have hsto : ProbabilityTheory.IsStochasticMatrix asymmThreeChain :=
    (ProbabilityTheory.isStochasticMatrix_iff _).mpr ⟨hnn, fun i ↦ by
      fin_cases i <;> norm_num [Fin.sum_univ_three, asymmThreeChain_apply]⟩
  have hirr : asymmThreeChain.IsIrreducible := by
    rw [isIrreducible_iff_forall_transGen hnn]
    have h01 : asymmThreeChain.supportDigraph.Adj 0 1 := by
      rw [supportDigraph_adj]; norm_num [asymmThreeChain_apply]
    have h12 : asymmThreeChain.supportDigraph.Adj 1 2 := by
      rw [supportDigraph_adj]; norm_num [asymmThreeChain_apply]
    have h20 : asymmThreeChain.supportDigraph.Adj 2 0 := by
      rw [supportDigraph_adj]; norm_num [asymmThreeChain_apply]
    intro i j; fin_cases i <;> fin_cases j
    · exact ((Relation.TransGen.single h01).tail h12).tail h20
    · exact Relation.TransGen.single h01
    · exact (Relation.TransGen.single h01).tail h12
    · exact (Relation.TransGen.single h12).tail h20
    · exact ((Relation.TransGen.single h12).tail h20).tail h01
    · exact Relation.TransGen.single h12
    · exact Relation.TransGen.single h20
    · exact (Relation.TransGen.single h20).tail h01
    · exact ((Relation.TransGen.single h20).tail h01).tail h12
  have hminors : ((1 : Matrix (Fin 3) (Fin 3) ℝ) - asymmThreeChain).principalMinorVec =
      ![1, 2 / 3, 2 / 3] := by
    ext r; rw [principalMinorVec_eq_adjugate_self, adjugate_apply]
    fin_cases r <;>
      norm_num [det_fin_three, asymmThreeChain_apply, updateRow_apply, Pi.single_apply]
  have hstat : ProbabilityTheory.IsStationaryMeasure asymmThreeChain asymmThreeStat := by
    rw [ProbabilityTheory.isStationaryMeasure_iff]; ext j; fin_cases j <;>
      norm_num [vecMul, dotProduct, Fin.sum_univ_three, asymmThreeChain_apply, asymmThreeStat_apply]
  have hprob : ProbabilityTheory.IsProbDist asymmThreeStat := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [asymmThreeStat_apply], ?_⟩
    norm_num [Fin.sum_univ_three, asymmThreeStat_apply]
  refine ⟨hsto, hirr, hminors, hstat, hprob, 0, 2, ?_⟩
  norm_num [asymmThreeChain_apply, asymmThreeStat_apply]

/-- Irreducible `3`-state row-stochastic matrix `![![1/2, 1/2, 0], ![1/4, 1/2, 1/4],
![0, 1/2, 1/2]]` with rational eigenvalues `1`, `1/2`, and `0`. -/
noncomputable def eigenThreeChain : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 1 / 2, 0; 1 / 4, 1 / 2, 1 / 4; 0, 1 / 2, 1 / 2]

/-- Definitional expansion of `Matrix.eigenThreeChain`. -/
theorem eigenThreeChain_def :
    eigenThreeChain = !![1 / 2, 1 / 2, 0; 1 / 4, 1 / 2, 1 / 4; 0, 1 / 2, 1 / 2] := rfl

@[simp, grind =]
theorem eigenThreeChain_apply (i j : Fin 3) :
    eigenThreeChain i j = (!![1 / 2, 1 / 2, 0; 1 / 4, 1 / 2, 1 / 4; 0, 1 / 2, 1 / 2] :
      Matrix (Fin 3) (Fin 3) ℝ) i j := rfl

/-- At `μ = 1/2 ≠ 1` and `n₀ = 2`, `(laplacianizeCol eigenThreeChain (1/2) 2).principalMinorVec`
equals `![1/8, 0, -1/8] ≠ 0` and is a `(1/2)`-left eigenvector of `eigenThreeChain`. -/
theorem eigenThreeChain_laplacianizeCol_half :
    (laplacianizeCol eigenThreeChain (1 / 2) 2).principalMinorVec = ![1 / 8, 0, -1 / 8] ∧
      (laplacianizeCol eigenThreeChain (1 / 2) 2).principalMinorVec ≠ 0 ∧
      (laplacianizeCol eigenThreeChain (1 / 2) 2).principalMinorVec ᵥ* eigenThreeChain =
        (1 / 2 : ℝ) • (laplacianizeCol eigenThreeChain (1 / 2) 2).principalMinorVec := by
  have hvec : (laplacianizeCol eigenThreeChain (1 / 2) 2).principalMinorVec =
      ![1 / 8, 0, -1 / 8] := by
    ext r; rw [principalMinorVec_eq_adjugate_self, adjugate_apply]
    fin_cases r <;> norm_num [det_fin_three, laplacianizeCol_def, eigenThreeChain_apply,
      updateRow_apply, updateCol_apply, Fin.sum_univ_three, Finset.sum_erase_eq_sub,
      Pi.single_apply]
  refine ⟨hvec, fun h ↦ by have h0 := congr_fun (hvec.symm.trans h) 0; norm_num at h0, ?_⟩
  rw [hvec]; ext j; fin_cases j <;>
    norm_num [vecMul, dotProduct, Fin.sum_univ_three, eigenThreeChain_apply]

/-- At `μ = 0 ≠ 1` and `n₀ = 2`, `(laplacianizeCol eigenThreeChain 0 2).principalMinorVec` equals
`![1/8, -1/4, 1/8]` and lies in the left kernel of `eigenThreeChain`. -/
theorem eigenThreeChain_laplacianizeCol_zero :
    (laplacianizeCol eigenThreeChain 0 2).principalMinorVec = ![1 / 8, -1 / 4, 1 / 8] ∧
      (laplacianizeCol eigenThreeChain 0 2).principalMinorVec ᵥ* eigenThreeChain = 0 := by
  have hvec : (laplacianizeCol eigenThreeChain 0 2).principalMinorVec =
      ![1 / 8, -1 / 4, 1 / 8] := by
    ext r; rw [principalMinorVec_eq_adjugate_self, adjugate_apply]
    fin_cases r <;> norm_num [det_fin_three, laplacianizeCol_def, eigenThreeChain_apply,
      updateRow_apply, updateCol_apply, Fin.sum_univ_three, Finset.sum_erase_eq_sub,
      Pi.single_apply]
  refine ⟨hvec, ?_⟩
  rw [hvec]; ext j; fin_cases j <;>
    norm_num [vecMul, dotProduct, Fin.sum_univ_three, eigenThreeChain_apply]

/-- Asymmetric `2`-state stochastic matrix `![![1, 0], ![1/2, 1/2]]` whose `(1/2)`-left
eigenvector `![1, -1]` is everywhere nonzero while its `(1/2)`-right eigenvector `![0, 1]`
vanishes at `n₀ = 0`. -/
noncomputable def twoStateRightZeroChain : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1 / 2, 1 / 2]

/-- Definitional expansion of `Matrix.twoStateRightZeroChain`. -/
theorem twoStateRightZeroChain_def : twoStateRightZeroChain = !![1, 0; 1 / 2, 1 / 2] := rfl

@[simp, grind =]
theorem twoStateRightZeroChain_apply (i j : Fin 2) :
    twoStateRightZeroChain i j = (!![1, 0; 1 / 2, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) i j := rfl

/-- **Sharpness of the right-eigenvector coordinate condition**: at `n₀ = 0`,
`laplacianizeCol twoStateRightZeroChain (1/2) 0 = 0` so bare left-kernel equality fails, whereas at
`n₀ = 1` `(laplacianizeCol twoStateRightZeroChain (1/2) 1).principalMinorVec = ![1/2, -1/2] ≠ 0`
recovers the `(1/2)`-left eigenvector. -/
theorem twoStateRightZeroChain_sharpness :
    laplacianizeCol twoStateRightZeroChain (1 / 2) 0 = 0 ∧
      (∃ ν : Fin 2 → ℝ, ν ᵥ* laplacianizeCol twoStateRightZeroChain (1 / 2) 0 = 0 ∧
        ν ᵥ* ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - twoStateRightZeroChain) ≠ 0) ∧
      (laplacianizeCol twoStateRightZeroChain (1 / 2) 1).principalMinorVec = ![1 / 2, -1 / 2] := by
  have h0 : laplacianizeCol twoStateRightZeroChain (1 / 2) 0 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [laplacianizeCol_def,
      twoStateRightZeroChain_apply, updateCol_apply, Fin.sum_univ_two, Finset.sum_erase_eq_sub]
  refine ⟨h0, ⟨![1, 0], by rw [h0, vecMul_zero], fun h ↦ ?_⟩, ?_⟩
  · have hc := congr_fun h 0
    norm_num [vecMul, dotProduct, Fin.sum_univ_two, twoStateRightZeroChain_apply] at hc
  · ext r; rw [principalMinorVec_eq_adjugate_self, adjugate_apply]
    fin_cases r <;> norm_num [det_fin_two, laplacianizeCol_def, twoStateRightZeroChain_apply,
      updateRow_apply, updateCol_apply, Fin.sum_univ_two, Finset.sum_erase_eq_sub, Pi.single_apply]

end ThreeStateWitnesses

end Matrix

namespace ProbabilityTheory.Kernel

section GatewayWitnesses

/-- `4`-state single-gateway Markov chain on `Fin 4` with transient subset `F = {0, 1}`, unique
gateway `i = 0` to `r = 2`, and absorbing states `2, 3`. -/
noncomputable def singleGatewayFourChain : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1 / 2, 1 / 4, 1 / 4; 1 / 2, 0, 0, 1 / 2; 0, 0, 1, 0; 0, 0, 0, 1]

/-- Definitional expansion of `ProbabilityTheory.Kernel.singleGatewayFourChain`. -/
theorem singleGatewayFourChain_def :
    singleGatewayFourChain =
      !![0, 1 / 2, 1 / 4, 1 / 4; 1 / 2, 0, 0, 1 / 2; 0, 0, 1, 0; 0, 0, 0, 1] := rfl

@[simp, grind =]
theorem singleGatewayFourChain_apply (i j : Fin 4) :
    singleGatewayFourChain i j =
      (!![0, 1 / 2, 1 / 4, 1 / 4; 1 / 2, 0, 0, 1 / 2; 0, 0, 1, 0; 0, 0, 0, 1] :
        Matrix (Fin 4) (Fin 4) ℝ) i j := rfl

/-- `4`-state two-gateway Markov chain on `Fin 4` sharing the same `F = {0, 1}` restriction and
`U 0 2 = 1/4`, but with a second positive gateway `U 1 2 = 1/2 > 0`. -/
noncomputable def twoGatewayFourChain : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1 / 2, 1 / 4, 1 / 4; 1 / 2, 0, 1 / 2, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- Definitional expansion of `ProbabilityTheory.Kernel.twoGatewayFourChain`. -/
theorem twoGatewayFourChain_def :
    twoGatewayFourChain =
      !![0, 1 / 2, 1 / 4, 1 / 4; 1 / 2, 0, 1 / 2, 0; 0, 0, 1, 0; 0, 0, 0, 1] := rfl

@[simp, grind =]
theorem twoGatewayFourChain_apply (i j : Fin 4) :
    twoGatewayFourChain i j =
      (!![0, 1 / 2, 1 / 4, 1 / 4; 1 / 2, 0, 1 / 2, 0; 0, 0, 1, 0; 0, 0, 0, 1] :
        Matrix (Fin 4) (Fin 4) ℝ) i j := rfl

private def finTwoEquivPairFour : Fin 2 ≃ ({0, 1} : Finset (Fin 4)) where
  toFun := ![⟨0, by simp⟩, ⟨1, by simp⟩]
  invFun x := if x.1 = 0 then 0 else 1
  left_inv k := by fin_cases k <;> rfl
  right_inv := by
    rintro ⟨x, hx⟩; apply Subtype.ext
    fin_cases x <;> [rfl; rfl; simp at hx; simp at hx]

private def finOneEquivSingletonOneFour :
    Fin 1 ≃ {x : ({0, 1} : Finset (Fin 4)) // x.1 ≠ 0} where
  toFun _ := ⟨⟨1, by simp⟩, by simp⟩
  invFun _ := 0
  left_inv k := by fin_cases k; rfl
  right_inv := by
    rintro ⟨⟨x, hx⟩, hne⟩; apply Subtype.ext; apply Subtype.ext
    fin_cases x <;> [exact absurd rfl hne; rfl; simp at hx; simp at hx]

private lemma submatrix_inv_equiv_self {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [CommRing R] (Q : Matrix n n R) (e : m ≃ n) :
    Q⁻¹.submatrix e e = (Q.submatrix e e)⁻¹ := by
  ext a b
  rw [Matrix.submatrix_apply, Matrix.inv_def, Matrix.inv_def, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.det_submatrix_equiv_self e, Matrix.adjugate_submatrix_equiv_self e,
    Matrix.submatrix_apply]

private lemma isStochasticMatrix_singleGatewayFourChain :
    IsStochasticMatrix singleGatewayFourChain := by
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [singleGatewayFourChain_apply],
    fun i ↦ ⟨Summable.of_finite, ?_⟩⟩
  rw [tsum_fintype]; fin_cases i <;> norm_num [Fin.sum_univ_four, singleGatewayFourChain_apply]

private lemma isStochasticMatrix_twoGatewayFourChain :
    IsStochasticMatrix twoGatewayFourChain := by
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [twoGatewayFourChain_apply],
    fun i ↦ ⟨Summable.of_finite, ?_⟩⟩
  rw [tsum_fintype]; fin_cases i <;> norm_num [Fin.sum_univ_four, twoGatewayFourChain_apply]

/-- Positive active witness for `pathLaw_real_hittingAfter_lt_compl_single_gateway` on `Fin 4`:
with `F = {0, 1}`, `i = 0`, and `r = 2`, the exit probability to `2` before `{3}` equals `1 / 3`. -/
theorem singleGatewayFourChain_hitting_eq :
    (pathLaw singleGatewayFourChain 0).real
        {ω : ℕ → Fin 4 | hittingAfter (fun k ω ↦ ω k) {(2 : Fin 4)} 0 ω <
          hittingAfter (fun k ω ↦ ω k) ((({0, 1} : Finset (Fin 4)) : Set (Fin 4)) ∪ {2})ᶜ 0 ω} =
      1 / 3 := by
  set F : Finset (Fin 4) := {0, 1}
  have hU := isStochasticMatrix_singleGatewayFourChain
  have hr : (2 : Fin 4) ∉ F := by simp [F]
  have hi : (0 : Fin 4) ∈ F := by simp [F]
  have hgate : ∀ u ∈ F, u ≠ 0 → singleGatewayFourChain u 2 = 0 := fun u hu hne ↦ by
    fin_cases u <;> [exact absurd rfl hne; norm_num [singleGatewayFourChain_apply];
      simp [F] at hu; simp [F] at hu]
  have hesc : ∀ u ∈ F, ∃ k : ℕ, ∑ v ∈ F, matrixPow singleGatewayFourChain k u v < 1 :=
    fun u hu ↦ ⟨1, by
      simp_rw [matrixPow_one hU]
      have h01 : (0 : Fin 4) ≠ 1 := by simp
      fin_cases u <;>
        [norm_num [F, Finset.sum_pair h01, singleGatewayFourChain_apply];
         norm_num [F, Finset.sum_pair h01, singleGatewayFourChain_apply];
         simp [F] at hu; simp [F] at hu]⟩
  rw [pathLaw_real_hittingAfter_lt_compl_single_gateway hU F hr hi hgate hesc]
  have hsub2 : ((1 : Matrix F F ℝ) -
      singleGatewayFourChain.submatrix (Subtype.val : F → Fin 4) Subtype.val).submatrix
      finTwoEquivPairFour finTwoEquivPairFour = !![1, -1 / 2; -1 / 2, 1] := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [finTwoEquivPairFour, singleGatewayFourChain_apply] <;> norm_num
  have hden : ((1 : Matrix F F ℝ) -
      singleGatewayFourChain.submatrix (Subtype.val : F → Fin 4) Subtype.val).det = 3 / 4 := by
    rw [← Matrix.det_submatrix_equiv_self finTwoEquivPairFour, hsub2, Matrix.det_fin_two]; norm_num
  have hsub1 : ((1 : Matrix {x : F // x.1 ≠ 0} {x : F // x.1 ≠ 0} ℝ) -
      singleGatewayFourChain.submatrix (fun x : {x : F // x.1 ≠ 0} ↦ x.1.1)
        (fun x : {x : F // x.1 ≠ 0} ↦ x.1.1)).submatrix
      finOneEquivSingletonOneFour finOneEquivSingletonOneFour = !![1] := by
    ext a b; fin_cases a; fin_cases b
    simp [finOneEquivSingletonOneFour, singleGatewayFourChain_apply]
  have hnum : ((1 : Matrix {x : F // x.1 ≠ 0} {x : F // x.1 ≠ 0} ℝ) -
      singleGatewayFourChain.submatrix (fun x : {x : F // x.1 ≠ 0} ↦ x.1.1)
        (fun x : {x : F // x.1 ≠ 0} ↦ x.1.1)).det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self finOneEquivSingletonOneFour, hsub1, Matrix.det_fin_one]
    norm_num
  rw [hnum, hden]; norm_num [singleGatewayFourChain_apply]

/-- **Sharpness of the single-gateway hypothesis**: `twoGatewayFourChain` satisfies escape on
`F = {0, 1}` with identical `(det (1 - U|_{F \ {0}}) / det (1 - U|_F)) * U 0 2 = 1 / 3`, but
because `U 1 2 = 1 / 2 > 0`, the true hitting probability equals `2 / 3 ≠ 1 / 3`. -/
theorem twoGatewayFourChain_hitting_ne_single_gateway :
    (pathLaw twoGatewayFourChain 0).real
        {ω : ℕ → Fin 4 | hittingAfter (fun k ω ↦ ω k) {(2 : Fin 4)} 0 ω <
          hittingAfter (fun k ω ↦ ω k) ((({0, 1} : Finset (Fin 4)) : Set (Fin 4)) ∪ {2})ᶜ 0 ω} =
      2 / 3 ∧
      (((1 : Matrix {x : ({0, 1} : Finset (Fin 4)) // x.1 ≠ 0}
            {x : ({0, 1} : Finset (Fin 4)) // x.1 ≠ 0} ℝ) -
          twoGatewayFourChain.submatrix
            (fun x : {x : ({0, 1} : Finset (Fin 4)) // x.1 ≠ 0} ↦ x.1.1)
            (fun x : {x : ({0, 1} : Finset (Fin 4)) // x.1 ≠ 0} ↦ x.1.1)).det /
        ((1 : Matrix ({0, 1} : Finset (Fin 4)) ({0, 1} : Finset (Fin 4)) ℝ) -
          twoGatewayFourChain.submatrix
            (Subtype.val : ({0, 1} : Finset (Fin 4)) → Fin 4) Subtype.val).det) *
        twoGatewayFourChain 0 2 = 1 / 3 := by
  set F : Finset (Fin 4) := {0, 1}
  have hU := isStochasticMatrix_twoGatewayFourChain
  have hr : (2 : Fin 4) ∉ F := by simp [F]
  have hi : (0 : Fin 4) ∈ F := by simp [F]
  have hesc : ∀ u ∈ F, ∃ k : ℕ, ∑ v ∈ F, matrixPow twoGatewayFourChain k u v < 1 :=
    fun u hu ↦ ⟨1, by
      simp_rw [matrixPow_one hU]
      have h01 : (0 : Fin 4) ≠ 1 := by simp
      fin_cases u <;>
        [norm_num [F, Finset.sum_pair h01, twoGatewayFourChain_apply];
         norm_num [F, Finset.sum_pair h01, twoGatewayFourChain_apply];
         simp [F] at hu; simp [F] at hu]⟩
  set Q : Matrix F F ℝ :=
    (1 : Matrix F F ℝ) - twoGatewayFourChain.submatrix (Subtype.val : F → Fin 4) Subtype.val
  have hQsub : Q.submatrix finTwoEquivPairFour finTwoEquivPairFour = !![1, -1 / 2; -1 / 2, 1] := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Q, finTwoEquivPairFour, twoGatewayFourChain_apply] <;> norm_num
  have hdetQ : Q.det = 3 / 4 := by
    rw [← Matrix.det_submatrix_equiv_self finTwoEquivPairFour, hQsub, Matrix.det_fin_two]; norm_num
  have hsub1 : ((1 : Matrix {x : F // x.1 ≠ 0} {x : F // x.1 ≠ 0} ℝ) -
      twoGatewayFourChain.submatrix (fun x : {x : F // x.1 ≠ 0} ↦ x.1.1)
        (fun x : {x : F // x.1 ≠ 0} ↦ x.1.1)).submatrix
      finOneEquivSingletonOneFour finOneEquivSingletonOneFour = !![1] := by
    ext a b; fin_cases a; fin_cases b
    simp [finOneEquivSingletonOneFour, twoGatewayFourChain_apply]
  have hnum : ((1 : Matrix {x : F // x.1 ≠ 0} {x : F // x.1 ≠ 0} ℝ) -
      twoGatewayFourChain.submatrix (fun x : {x : F // x.1 ≠ 0} ↦ x.1.1)
        (fun x : {x : F // x.1 ≠ 0} ↦ x.1.1)).det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self finOneEquivSingletonOneFour, hsub1, Matrix.det_fin_one]
    norm_num
  refine ⟨?_, by rw [hnum, hdetQ]; norm_num [twoGatewayFourChain_apply]⟩
  rw [pathLaw_real_hittingAfter_lt_compl_eq_sum_inv hU F hr hesc hi,
    ← finTwoEquivPairFour.sum_comp]
  have hinv_sub : Q⁻¹.submatrix finTwoEquivPairFour finTwoEquivPairFour =
      (!![1, -1 / 2; -1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ := by
    rw [submatrix_inv_equiv_self Q finTwoEquivPairFour, hQsub]
  have h00 : Q⁻¹ (finTwoEquivPairFour 0) (finTwoEquivPairFour 0) = 4 / 3 := by
    change (Q⁻¹.submatrix finTwoEquivPairFour finTwoEquivPairFour) 0 0 = 4 / 3
    rw [hinv_sub, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
      Matrix.adjugate_fin_two, Matrix.det_fin_two]; norm_num
  have h01 : Q⁻¹ (finTwoEquivPairFour 0) (finTwoEquivPairFour 1) = 2 / 3 := by
    change (Q⁻¹.submatrix finTwoEquivPairFour finTwoEquivPairFour) 0 1 = 2 / 3
    rw [hinv_sub, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
      Matrix.adjugate_fin_two, Matrix.det_fin_two]; norm_num
  have heF0 : (⟨0, hi⟩ : F) = finTwoEquivPairFour 0 := by apply Subtype.ext; rfl
  rw [Fin.sum_univ_two, heF0, h00, h01]
  simp only [finTwoEquivPairFour, Equiv.coe_fn_mk]
  norm_num [twoGatewayFourChain_apply]

end GatewayWitnesses

end ProbabilityTheory.Kernel
