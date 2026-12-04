module

public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.NumericalAnalysis.FiniteElement.VariationalMultiscale.Splitting

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Normed.Operator.Coercive

/-!
# Finite-Dimensional Gram–Green Matrix Formula and Biorthogonal Basis Reproduction

This module establishes the finite-dimensional Hughes–Sangalli `μ`-vector matrix representation of
the Variational Multiscale (VMS) fine-scale Green's operator `NumericalAnalysis.fineScaleGreen`,
projected and direct biorthogonal basis reproduction formulas, and concrete non-symmetric 3D
Euclidean witnesses:

1. **Gram–Green matrix**: for a coercive continuous bilinear form `B : V →L[ℝ] V →L[ℝ] ℝ` on a real
   Hilbert space `V` and an indexed family of continuous linear functionals
   `μ : ι → StrongDual ℝ V`, `NumericalAnalysis.vmsGramGreen hB μ` has entries
   `A_{i j} = μ_i (G μ_j)`, satisfies the quadratic identity
   `c ⬝ᵥ (A *ᵥ c) = B (G ν) (G ν)` for `ν = ∑ i, c_i μ_i`, and is invertible (`IsUnit`) whenever
   `μ` is linearly independent (even for non-symmetric `B`), and symmetric positive definite
   (`Matrix.PosDef`) when `B` is symmetric.
2. **Matrix formula & biorthogonal basis reproduction**: when `coarseSubspace P` has finite
   dimension `N` and `μ : Fin N → StrongDual ℝ V` is a linearly independent family vanishing on
   `fineSubspace P`, `NumericalAnalysis.fineScaleGreen_eq_matrix_formula` expresses `G' ν` via
   `(vmsGramGreen hB μ)⁻¹`, and `NumericalAnalysis.proj_basis_reproduction_of_biorthogonal` /
   `NumericalAnalysis.basis_reproduction_of_biorthogonal` recover any biorthogonal coarse basis `ψ`.
3. **Concrete 3D witnesses**: explicit non-symmetric coercive bilinear form `witnessBilin`,
   non-orthogonal and orthogonal rank-2 projectors `witnessProj` and `witnessOrthProj` on
   `EuclideanSpace ℝ (Fin 3)`, closed-form `2 × 2` Gram–Green matrix and inverse, explicit
   fine-scale Green evaluation, and projected/direct basis reproduction.

## Main declarations

* Gram–Green matrix (`NumericalAnalysis`):
  `NumericalAnalysis.vmsGramGreen`, `NumericalAnalysis.dotProduct_mulVec_vmsGramGreen`,
  `NumericalAnalysis.dotProduct_mulVec_vmsGramGreen_pos`, `NumericalAnalysis.isUnit_vmsGramGreen`,
  `NumericalAnalysis.isSymm_vmsGramGreen`, `NumericalAnalysis.posDef_vmsGramGreen`,
  `NumericalAnalysis.fineScaleGreen_apply_mu_eq_zero`,
  `NumericalAnalysis.mu_apply_fineScaleGreen_eq_zero`.
* Matrix formula and basis reproduction (`NumericalAnalysis`):
  `NumericalAnalysis.fineScaleGreen_eq_matrix_formula`,
  `NumericalAnalysis.proj_basis_reproduction_of_biorthogonal`,
  `NumericalAnalysis.basis_reproduction_of_biorthogonal`.
* Concrete 3D witnesses (`NumericalAnalysis`):
  `NumericalAnalysis.witnessBilin`, `NumericalAnalysis.witnessProj`, `NumericalAnalysis.witnessMu`,
  `NumericalAnalysis.witnessPsi`, `NumericalAnalysis.witnessForcing`,
  `NumericalAnalysis.vmsGramGreen_witness_eq`, `NumericalAnalysis.vmsGramGreen_witness_inv_eq`,
  `NumericalAnalysis.fineScaleGreen_witness_eq_matrix_formula`,
  `NumericalAnalysis.witness_basis_reproduction`, `NumericalAnalysis.witnessOrthProj`,
  `NumericalAnalysis.witnessOrthMu`, `NumericalAnalysis.witnessOrth_direct_basis_reproduction`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace NumericalAnalysis

open ContinuousLinearMap

/-! ### 1. Finite-Dimensional `μ`-Vector Formulation -/

section FiniteDimensionalVector

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The Gram–Green matrix `(vmsGramGreen hB μ)_{i j} = μ_i (G μ_j)` associated with a coercive
bilinear form `B` and a family `μ : ι → StrongDual ℝ V`. -/
def vmsGramGreen {ι : Type*} {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (μ : ι → StrongDual ℝ V) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ μ i (coerciveGreen hB (μ j))

/-- Definitional unfolding of `NumericalAnalysis.vmsGramGreen`. -/
theorem vmsGramGreen_def {ι : Type*} {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (μ : ι → StrongDual ℝ V) :
    vmsGramGreen hB μ = Matrix.of fun i j ↦ μ i (coerciveGreen hB (μ j)) := by rfl

/-- Entry evaluation formula `(vmsGramGreen hB μ)_{i j} = μ i (coerciveGreen hB (μ j))`. -/
@[simp, grind =]
theorem vmsGramGreen_apply {ι : Type*} {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (μ : ι → StrongDual ℝ V) (i j : ι) :
    vmsGramGreen hB μ i j = μ i (coerciveGreen hB (μ j)) := by rfl

/-- Quadratic form identity `c ⬝ᵥ (vmsGramGreen hB μ *ᵥ c) = B (G ν) (G ν)` for
`ν = ∑ i, c i • μ i`. -/
theorem dotProduct_mulVec_vmsGramGreen {ι : Type*} [Fintype ι]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (μ : ι → StrongDual ℝ V) (c : ι → ℝ) :
    c ⬝ᵥ (vmsGramGreen hB μ *ᵥ c) =
      B (coerciveGreen hB (∑ i : ι, c i • μ i)) (coerciveGreen hB (∑ i : ι, c i • μ i)) := by
  calc
    c ⬝ᵥ (vmsGramGreen hB μ *ᵥ c)
        = ∑ i : ι, c i * ∑ j : ι, μ i (coerciveGreen hB (μ j)) * c j := by
            simp [dotProduct, Matrix.mulVec]
    _ = ∑ i : ι, (c i • μ i) (coerciveGreen hB (∑ j : ι, c j • μ j)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [smul_apply, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ i : ι, c i • μ i) (coerciveGreen hB (∑ j : ι, c j • μ j)) := by rw [sum_apply]
    _ = B (coerciveGreen hB (∑ i : ι, c i • μ i)) (coerciveGreen hB (∑ i : ι, c i • μ i)) :=
            (apply_coerciveGreen_eq hB _ _).symm

/-- Strict quadratic positivity `0 < c ⬝ᵥ (vmsGramGreen hB μ *ᵥ c)` for every `c ≠ 0` when
`μ` is linearly independent. -/
theorem dotProduct_mulVec_vmsGramGreen_pos {ι : Type*} [Fintype ι]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) {μ : ι → StrongDual ℝ V}
    (hμ_li : LinearIndependent ℝ μ) {c : ι → ℝ} (hc : c ≠ 0) :
    0 < c ⬝ᵥ (vmsGramGreen hB μ *ᵥ c) := by
  rw [dotProduct_mulVec_vmsGramGreen]
  have hν : ∑ i : ι, c i • μ i ≠ 0 := fun hsum ↦
    hc (funext fun i ↦ Fintype.linearIndependent_iff.mp hμ_li c hsum i)
  have hGν : coerciveGreen hB (∑ i : ι, c i • μ i) ≠ 0 := by
    intro hzero
    apply hν
    simpa only [map_zero] using (congrArg (coerciveOperator B hB) hzero).symm.trans
      (coerciveOperator_coerciveGreen hB _) |>.symm
  exact hB.apply_self_pos hGν

/-- Nonsingularity (`IsUnit`) of `NumericalAnalysis.vmsGramGreen` for any linearly independent
family `μ` and coercive bilinear form `B` (not necessarily symmetric). -/
theorem isUnit_vmsGramGreen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) {μ : ι → StrongDual ℝ V}
    (hμ_li : LinearIndependent ℝ μ) :
    IsUnit (vmsGramGreen hB μ) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun c d hcd ↦ ?_
  by_contra hne
  have hpos := dotProduct_mulVec_vmsGramGreen_pos hB hμ_li (sub_ne_zero.mpr hne)
  rw [Matrix.mulVec_sub, hcd, sub_self, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Symmetry of `NumericalAnalysis.vmsGramGreen` when `B` is symmetric. -/
theorem isSymm_vmsGramGreen {ι : Type*} {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (hsym : ∀ u v : V, B u v = B v u) (μ : ι → StrongDual ℝ V) :
    (vmsGramGreen hB μ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, vmsGramGreen_apply]
  rw [← apply_coerciveGreen_eq hB (μ j) (coerciveGreen hB (μ i)), hsym,
    apply_coerciveGreen_eq hB (μ i) (coerciveGreen hB (μ j))]

/-- Positive definiteness of `NumericalAnalysis.vmsGramGreen` when `B` is symmetric and `μ` is
linearly independent. -/
theorem posDef_vmsGramGreen {ι : Type*} [Finite ι]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (hsym : ∀ u v : V, B u v = B v u)
    {μ : ι → StrongDual ℝ V} (hμ_li : LinearIndependent ℝ μ) :
    (vmsGramGreen hB μ).PosDef := by
  cases nonempty_fintype ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_vmsGramGreen hB hsym μ)) fun c hc ↦ ?_
  simpa only [star_trivial] using dotProduct_mulVec_vmsGramGreen_pos hB hμ_li hc

/-- `fineScaleGreen hB hP` annihilates every functional `μ i` that vanishes on
`fineSubspace P`. -/
@[simp]
theorem fineScaleGreen_apply_mu_eq_zero {N : ℕ} {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) {μ : Fin N → StrongDual ℝ V}
    (hμ_ker : ∀ i : Fin N, ∀ v' ∈ fineSubspace P, μ i v' = 0) (i : Fin N) :
    fineScaleGreen hB hP (μ i) = 0 := by
  rw [eq_coarseProj_dualTranspose_of_mem_fineSubspace_ker hP (hμ_ker i)]
  exact fineScaleGreen_dualTranspose_eq_zero hB hP _

/-- Every functional `μ i` vanishing on `fineSubspace P` vanishes on `fineScaleGreen hB hP ν`. -/
theorem mu_apply_fineScaleGreen_eq_zero {N : ℕ} {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) {μ : Fin N → StrongDual ℝ V}
    (hμ_ker : ∀ i : Fin N, ∀ v' ∈ fineSubspace P, μ i v' = 0) (i : Fin N)
    (ν : StrongDual ℝ V) :
    μ i (fineScaleGreen hB hP ν) = 0 :=
  hμ_ker i _ (fineScaleGreen_mem_fineSubspace hB hP ν)

private lemma span_comp_subtypeL_eq_top {N : ℕ} {P : V →L[ℝ] V} (hP : P.comp P = P)
    [FiniteDimensional ℝ (coarseSubspace P)]
    {μ : Fin N → StrongDual ℝ V} (hμ_li : LinearIndependent ℝ μ)
    (hμ_ker : ∀ i : Fin N, ∀ v' ∈ fineSubspace P, μ i v' = 0)
    (hN : Module.finrank ℝ (coarseSubspace P) = N) :
    Submodule.span ℝ (Set.range fun i : Fin N ↦ (μ i).comp (coarseSubspace P).subtypeL) = ⊤ := by
  let μbar : Fin N → StrongDual ℝ (coarseSubspace P) :=
    fun i ↦ (μ i).comp (coarseSubspace P).subtypeL
  have hli_bar : LinearIndependent ℝ μbar := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum_zero : ∑ j : Fin N, c j • μ j = 0 := by
      have heq_sum : ∑ j : Fin N, c j • μ j =
          (coarseProj P).dualTranspose (∑ j : Fin N, c j • μbar j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul]
        congr 1
        exact eq_coarseProj_dualTranspose_of_mem_fineSubspace_ker hP (hμ_ker j)
      rw [heq_sum, hc, map_zero]
    exact Fintype.linearIndependent_iff.mp hμ_li c hsum_zero i
  have : CompleteSpace (coarseSubspace P) := completeSpace_coarseSubspace hP
  have hfinrank_dual : Module.finrank ℝ (StrongDual ℝ (coarseSubspace P)) = N := by
    rw [← hN]
    exact ((InnerProductSpace.toDual ℝ
      (coarseSubspace P)).toContinuousLinearEquiv.toLinearEquiv.finrank_eq).symm
  have hcard : Fintype.card (Fin N) = Module.finrank ℝ (StrongDual ℝ (coarseSubspace P)) := by
    rw [Fintype.card_fin, hfinrank_dual]
  have : FiniteDimensional ℝ (StrongDual ℝ (coarseSubspace P)) :=
    (InnerProductSpace.toDual ℝ
      (coarseSubspace P)).toContinuousLinearEquiv.toLinearEquiv.finiteDimensional
  exact hli_bar.span_eq_top_of_card_eq_finrank' hcard

/-- **Finite-dimensional Hughes–Sangalli matrix representation of `fineScaleGreen`**:
`G' ν = G ν - ∑ i, (∑ j, (μ G μᵀ)⁻¹_{ij} μ_j(G ν)) G(μ_i)`. -/
theorem fineScaleGreen_eq_matrix_formula {N : ℕ} {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) [FiniteDimensional ℝ (coarseSubspace P)]
    {μ : Fin N → StrongDual ℝ V} (hμ_li : LinearIndependent ℝ μ)
    (hμ_ker : ∀ i : Fin N, ∀ v' ∈ fineSubspace P, μ i v' = 0)
    (hN : Module.finrank ℝ (coarseSubspace P) = N) (ν : StrongDual ℝ V) :
    fineScaleGreen hB hP ν =
      coerciveGreen hB ν -
        ∑ i : Fin N,
          (∑ j : Fin N, (vmsGramGreen hB μ)⁻¹ i j * μ j (coerciveGreen hB ν)) •
            coerciveGreen hB (μ i) := by
  let lamBar : StrongDual ℝ (coarseSubspace P) :=
    (vmsSchurEquiv hB hP).symm (coarseProj P (coerciveGreen hB ν))
  have hmem : lamBar ∈ Submodule.span ℝ
      (Set.range fun i : Fin N ↦ (μ i).comp (coarseSubspace P).subtypeL) := by
    rw [span_comp_subtypeL_eq_top hP hμ_li hμ_ker hN]; trivial
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  have hπ_lam : (coarseProj P).dualTranspose lamBar = ∑ i : Fin N, d i • μ i := by
    rw [← hd, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    congr 1
    exact (eq_coarseProj_dualTranspose_of_mem_fineSubspace_ker hP (hμ_ker i)).symm
  have hsaddle := ((vms_saddle_point_iff hB hP ν (fineScaleGreen hB hP ν) lamBar).mpr
    ⟨rfl, rfl⟩).1
  have hu'_eq : fineScaleGreen hB hP ν =
      coerciveGreen hB ν - ∑ i : Fin N, d i • coerciveGreen hB (μ i) := by
    have h1 : coerciveOperator B hB (fineScaleGreen hB hP ν) = ν - ∑ i : Fin N, d i • μ i := by
      rw [← hπ_lam]; exact eq_sub_of_add_eq hsaddle
    simpa only [coerciveGreen_coerciveOperator, map_sub, map_sum, map_smul] using
      congrArg (coerciveGreen hB) h1
  have hsys : vmsGramGreen hB μ *ᵥ d = fun j : Fin N ↦ μ j (coerciveGreen hB ν) := by
    ext j
    have hj_zero := mu_apply_fineScaleGreen_eq_zero hB hP hμ_ker j ν
    rw [hu'_eq, map_sub, map_sum] at hj_zero
    have hsum_j : ∑ i : Fin N, μ j (d i • coerciveGreen hB (μ i)) =
        (vmsGramGreen hB μ *ᵥ d) j := by
      simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, vmsGramGreen_apply]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hsum_j, sub_eq_zero] at hj_zero
    exact hj_zero.symm
  have hdet : IsUnit (vmsGramGreen hB μ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_vmsGramGreen hB hμ_li)
  have hd_eq : d = (vmsGramGreen hB μ)⁻¹ *ᵥ fun j : Fin N ↦ μ j (coerciveGreen hB ν) := by
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] using
      congrArg ((vmsGramGreen hB μ)⁻¹ *ᵥ ·) hsys
  rw [hu'_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdi : d i = ∑ j : Fin N, (vmsGramGreen hB μ)⁻¹ i j * μ j (coerciveGreen hB ν) := by
    simpa only [Matrix.mulVec, dotProduct] using congrFun hd_eq i
  rw [hdi]

/-- **Projected biorthogonal basis reproduction**: if `ψ : Fin N → coarseSubspace P` is
biorthogonal to `μ` (`μ i (ψ j : V) = δ_{i j}`), then
`P (∑ i, (vmsGramGreen hB μ)⁻¹ i j • coerciveGreen hB (μ i)) = (ψ j : V)`. -/
theorem proj_basis_reproduction_of_biorthogonal {N : ℕ} {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) [FiniteDimensional ℝ (coarseSubspace P)]
    {μ : Fin N → StrongDual ℝ V} (hμ_li : LinearIndependent ℝ μ)
    (hμ_ker : ∀ i : Fin N, ∀ v' ∈ fineSubspace P, μ i v' = 0)
    (hN : Module.finrank ℝ (coarseSubspace P) = N)
    {ψ : Fin N → coarseSubspace P}
    (hbio : ∀ i j : Fin N, μ i (ψ j : V) = if i = j then 1 else 0) (j : Fin N) :
    P (∑ i : Fin N, (vmsGramGreen hB μ)⁻¹ i j • coerciveGreen hB (μ i)) = (ψ j : V) := by
  let x : coarseSubspace P :=
    coarseProj P (∑ i : Fin N, (vmsGramGreen hB μ)⁻¹ i j • coerciveGreen hB (μ i))
  rw [← coe_coarseProj_apply P]
  change (x : V) = (ψ j : V)
  have hdet : IsUnit (vmsGramGreen hB μ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_vmsGramGreen hB hμ_li)
  have hmul_inv : vmsGramGreen hB μ * (vmsGramGreen hB μ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  have hspan := span_comp_subtypeL_eq_top hP hμ_li hμ_ker hN
  have heq_dual : ∀ φ : StrongDual ℝ (coarseSubspace P), φ x = φ (ψ j) := by
    intro φ
    have hmem : φ ∈ Submodule.span ℝ
        (Set.range fun k : Fin N ↦ (μ k).comp (coarseSubspace P).subtypeL) := by
      rw [hspan]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
    rw [← hc]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hker_diff : μ k ((x : V) - ∑ i : Fin N, (vmsGramGreen hB μ)⁻¹ i j •
        coerciveGreen hB (μ i)) = 0 := by
      have hdiff_mem : (∑ i : Fin N, (vmsGramGreen hB μ)⁻¹ i j • coerciveGreen hB (μ i)) -
          (x : V) ∈ fineSubspace P := by
        simpa only [x, coe_coarseProj_apply] using
          sub_proj_mem_fineSubspace hP
            (∑ i : Fin N, (vmsGramGreen hB μ)⁻¹ i j • coerciveGreen hB (μ i))
      have hneg := (fineSubspace P).neg_mem hdiff_mem
      have hneg_eq : -((∑ i : Fin N, (vmsGramGreen hB μ)⁻¹ i j • coerciveGreen hB (μ i)) -
          (x : V)) = (x : V) - ∑ i : Fin N, (vmsGramGreen hB μ)⁻¹ i j • coerciveGreen hB (μ i) :=
        neg_sub _ _
      rw [hneg_eq] at hneg
      exact hμ_ker k _ hneg
    rw [map_sub, sub_eq_zero] at hker_diff
    rw [hker_diff, hbio k j]
    simp only [map_sum, map_smul, smul_eq_mul]
    simpa only [Matrix.mul_apply, vmsGramGreen_apply, Matrix.one_apply, mul_comm] using
      congrFun (congrFun hmul_inv k) j
  have : CompleteSpace (coarseSubspace P) := completeSpace_coarseSubspace hP
  have hx_eq : x = ψ j := ext_inner_left ℝ fun z ↦ by
    simpa only [InnerProductSpace.toDual_apply_apply] using
      heq_dual (InnerProductSpace.toDual ℝ (coarseSubspace P) z)
  exact congrArg Subtype.val hx_eq

/-- **Direct biorthogonal basis reproduction** when every Green image `coerciveGreen hB (μ i)`
already lies in `coarseSubspace P`. -/
theorem basis_reproduction_of_biorthogonal {N : ℕ} {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) [FiniteDimensional ℝ (coarseSubspace P)]
    {μ : Fin N → StrongDual ℝ V} (hμ_li : LinearIndependent ℝ μ)
    (hμ_ker : ∀ i : Fin N, ∀ v' ∈ fineSubspace P, μ i v' = 0)
    (hN : Module.finrank ℝ (coarseSubspace P) = N)
    {ψ : Fin N → coarseSubspace P}
    (hbio : ∀ i j : Fin N, μ i (ψ j : V) = if i = j then 1 else 0)
    (hmem : ∀ i : Fin N, coerciveGreen hB (μ i) ∈ coarseSubspace P) (j : Fin N) :
    (∑ i : Fin N, (vmsGramGreen hB μ)⁻¹ i j • coerciveGreen hB (μ i)) = (ψ j : V) := by
  have hsum_mem : (∑ i : Fin N, (vmsGramGreen hB μ)⁻¹ i j • coerciveGreen hB (μ i)) ∈
      coarseSubspace P :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hmem i)
  rw [← (mem_coarseSubspace_iff_apply_eq hP).mp hsum_mem]
  exact proj_basis_reproduction_of_biorthogonal hB hP hμ_li hμ_ker hN hbio j

end FiniteDimensionalVector

/-! ### 2. Concrete Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 3)` -/

section ConcreteWitness

/-- Non-symmetric bilinear form on `EuclideanSpace ℝ (Fin 3)`:
`witnessBilin u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 0 * v 1 - u 1 * v 0`. -/
def witnessBilin :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 0 * v 1 - u 1 * v 0
          map_add' := fun v w ↦ by simp only [PiLp.add_apply]; ring
          map_smul' := fun c v ↦ by
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun u w ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, LinearMap.add_apply]
        ring
      map_smul' := fun c u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul,
          LinearMap.smul_apply, RingHom.id_apply]
        ring }
    5
    (fun u v ↦ by
      have hu : ∀ i : Fin 3, |u i| ≤ ‖u‖ := fun i ↦ PiLp.norm_apply_le u i
      have hv : ∀ i : Fin 3, |v i| ≤ ‖v‖ := fun i ↦ PiLp.norm_apply_le v i
      have hmul : ∀ i j : Fin 3, |u i * v j| ≤ ‖u‖ * ‖v‖ := fun i j ↦ by
        rw [abs_mul]; exact mul_le_mul (hu i) (hv j) (abs_nonneg _) (norm_nonneg _)
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      calc
        |u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 0 * v 1 - u 1 * v 0|
            ≤ |u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 0 * v 1| + |u 1 * v 0| := abs_sub _ _
        _ ≤ |u 0 * v 0 + u 1 * v 1 + u 2 * v 2| + |u 0 * v 1| + |u 1 * v 0| := by
              linarith [abs_add_le (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) (u 0 * v 1)]
        _ ≤ |u 0 * v 0 + u 1 * v 1| + |u 2 * v 2| + |u 0 * v 1| + |u 1 * v 0| := by
              linarith [abs_add_le (u 0 * v 0 + u 1 * v 1) (u 2 * v 2)]
        _ ≤ |u 0 * v 0| + |u 1 * v 1| + |u 2 * v 2| + |u 0 * v 1| + |u 1 * v 0| := by
              linarith [abs_add_le (u 0 * v 0) (u 1 * v 1)]
        _ ≤ 5 * ‖u‖ * ‖v‖ := by
              linarith [hmul 0 0, hmul 1 1, hmul 2 2, hmul 0 1, hmul 1 0])

/-- Pointwise evaluation formula for `NumericalAnalysis.witnessBilin`. -/
@[simp, grind =]
theorem witnessBilin_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    witnessBilin u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 0 * v 1 - u 1 * v 0 := by rfl

/-- `NumericalAnalysis.witnessBilin` is coercive with coercivity constant `1`. -/
theorem isCoercive_witnessBilin : IsCoercive witnessBilin := by
  refine ⟨1, one_pos, fun u ↦ ?_⟩
  rw [one_mul, ← sq, EuclideanSpace.real_norm_sq_eq, witnessBilin_apply]
  simp only [Fin.sum_univ_three]
  linarith

/-- `NumericalAnalysis.witnessBilin` is genuinely non-symmetric. -/
theorem witnessBilin_nonsymm :
    witnessBilin (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) ≠
      witnessBilin (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := by
  simp only [witnessBilin_apply, EuclideanSpace.single, PiLp.single_apply]
  norm_num

/-- Non-orthogonal rank-2 idempotent projector on `EuclideanSpace ℝ (Fin 3)` sending
`(x₀, x₁, x₂) ↦ (x₀ - x₂, x₁, 0)`. -/
def witnessProj : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 3 ↦
        if i = 0 then x 0 - x 2 else if i = 1 then x 1 else 0
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_sub_add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_sub] }
    2
    (fun x ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three, Fin.isValue,
        WithLp.ofLp_toLp, Fin.reduceEq, ↓reduceIte]
      nlinarith [sq_nonneg (x 0 + x 2), sq_nonneg (x 1), sq_nonneg (x 0), sq_nonneg (x 2)])

/-- Coordinate evaluation formula for `NumericalAnalysis.witnessProj`. -/
@[simp, grind =]
theorem witnessProj_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    witnessProj x i = if i = 0 then x 0 - x 2 else if i = 1 then x 1 else 0 := by rfl

/-- `NumericalAnalysis.witnessProj` is idempotent (`witnessProj.comp witnessProj = witnessProj`). -/
theorem witnessProj_idem : witnessProj.comp witnessProj = witnessProj := by
  ext x i; fin_cases i <;> simp

/-- `NumericalAnalysis.witnessProj` is non-orthogonal (not self-adjoint). -/
theorem witnessProj_nonorthogonal :
    ⟪witnessProj (EuclideanSpace.single 2 1), EuclideanSpace.single 0 1⟫_ℝ ≠
      ⟪EuclideanSpace.single 2 1, witnessProj (EuclideanSpace.single 0 1)⟫_ℝ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.single,
    PiLp.single_apply]

/-- Two-element dual functional basis `μ₀(v) = v₀ - v₂`, `μ₁(v) = v₁` annihilating
`fineSubspace witnessProj`. -/
def witnessMu : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 3))
  | 0 => LinearMap.mkContinuous
      { toFun := fun v ↦ v 0 - v 2
        map_add' := fun u v ↦ by simp; ring
        map_smul' := fun c v ↦ by simp; ring }
      2
      (fun v ↦ by
        have h0 : |v 0| ≤ ‖v‖ := PiLp.norm_apply_le v 0
        have h2 : |v 2| ≤ ‖v‖ := PiLp.norm_apply_le v 2
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
        linarith [abs_sub (v 0) (v 2)])
  | 1 => LinearMap.mkContinuous
      { toFun := fun v ↦ v 1
        map_add' := fun u v ↦ by simp
        map_smul' := fun c v ↦ by simp }
      1
      (fun v ↦ by
        simp only [Real.norm_eq_abs, one_mul]
        exact PiLp.norm_apply_le v 1)

/-- Evaluation formula `witnessMu 0 v = v 0 - v 2`. -/
@[simp, grind =]
theorem witnessMu_zero_apply (v : EuclideanSpace ℝ (Fin 3)) : witnessMu 0 v = v 0 - v 2 := by rfl

/-- Evaluation formula `witnessMu 1 v = v 1`. -/
@[simp, grind =]
theorem witnessMu_one_apply (v : EuclideanSpace ℝ (Fin 3)) : witnessMu 1 v = v 1 := by rfl

/-- Concrete coarse basis `ψ₀ = (1, 0, 0)`, `ψ₁ = (0, 1, 0)` of `coarseSubspace witnessProj`. -/
def witnessPsi : Fin 2 → coarseSubspace witnessProj
  | 0 => ⟨EuclideanSpace.single 0 1,
      (mem_coarseSubspace_iff_apply_eq witnessProj_idem).mpr (by
        ext i; fin_cases i <;> simp [EuclideanSpace.single])⟩
  | 1 => ⟨EuclideanSpace.single 1 1,
      (mem_coarseSubspace_iff_apply_eq witnessProj_idem).mpr (by
        ext i; fin_cases i <;> simp [EuclideanSpace.single])⟩

/-- Biorthogonality `witnessMu i (witnessPsi j : EuclideanSpace ℝ (Fin 3)) = δ_{i j}`. -/
theorem witnessPsi_biorthogonal (i j : Fin 2) :
    witnessMu i (witnessPsi j : EuclideanSpace ℝ (Fin 3)) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [witnessPsi, EuclideanSpace.single]

/-- Linear independence of `NumericalAnalysis.witnessMu`. -/
theorem witnessMu_linearIndependent : LinearIndependent ℝ witnessMu := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hj := fun j : Fin 2 ↦ DFunLike.congr_fun hc (witnessPsi j : EuclideanSpace ℝ (Fin 3))
  fin_cases i
  · simpa [witnessPsi_biorthogonal] using hj 0
  · simpa [witnessPsi_biorthogonal] using hj 1

/-- Annihilation of `fineSubspace witnessProj` by `NumericalAnalysis.witnessMu`. -/
theorem witnessMu_mem_ker (i : Fin 2) {v' : EuclideanSpace ℝ (Fin 3)}
    (hv' : v' ∈ fineSubspace witnessProj) : witnessMu i v' = 0 := by
  rw [mem_fineSubspace_iff] at hv'
  have h0 : witnessProj v' 0 = 0 := by rw [hv']; rfl
  have h1 : witnessProj v' 1 = 0 := by rw [hv']; rfl
  fin_cases i
  · simpa [witnessProj_apply] using h0
  · simpa [witnessProj_apply] using h1

private lemma linearIndependent_and_finrank_two
    {P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (μ : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))
    (ψ : Fin 2 → coarseSubspace P)
    (hbio : ∀ i j : Fin 2, μ i (ψ j : EuclideanSpace ℝ (Fin 3)) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = ⊤) :
    LinearIndependent ℝ μ ∧ Module.finrank ℝ (coarseSubspace P) = 2 := by
  have hli_mu : LinearIndependent ℝ μ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hj := fun j : Fin 2 ↦ DFunLike.congr_fun hc (ψ j : EuclideanSpace ℝ (Fin 3))
    fin_cases i
    · simpa [hbio] using hj 0
    · simpa [hbio] using hj 1
  have hli_psi : LinearIndependent ℝ ψ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hval := congrArg (fun x : coarseSubspace P ↦ μ i (x : EuclideanSpace ℝ (Fin 3))) hc
    rw [Fin.sum_univ_two] at hval
    simp only [ZeroMemClass.coe_zero, map_zero, Submodule.coe_add, Submodule.coe_smul,
      map_add, map_smul, smul_eq_mul] at hval
    fin_cases i
    · simpa [hbio] using hval
    · simpa [hbio] using hval
  let b : Module.Basis (Fin 2) ℝ (coarseSubspace P) := Module.Basis.mk hli_psi hspan.ge
  exact ⟨hli_mu, by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]⟩

/-- The coarse subspace `coarseSubspace witnessProj` has dimension `2`. -/
theorem finrank_coarseSubspace_witnessProj :
    Module.finrank ℝ (coarseSubspace witnessProj) = 2 := by
  refine (linearIndependent_and_finrank_two witnessMu witnessPsi witnessPsi_biorthogonal ?_).2
  rw [eq_top_iff]
  intro x _
  have hx : witnessProj (x : EuclideanSpace ℝ (Fin 3)) = (x : EuclideanSpace ℝ (Fin 3)) :=
    (mem_coarseSubspace_iff_apply_eq witnessProj_idem).mp x.2
  have h2 : (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hx
    simpa using this.symm
  have hdecomp : x = (x : EuclideanSpace ℝ (Fin 3)) 0 • witnessPsi 0 +
      (x : EuclideanSpace ℝ (Fin 3)) 1 • witnessPsi 1 := by
    ext i; fin_cases i <;> simp [witnessPsi, h2, EuclideanSpace.single]
  rw [hdecomp]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- Concrete forcing functional `witnessForcing v = v 2` on `EuclideanSpace ℝ (Fin 3)`. -/
def witnessForcing : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ v 2
      map_add' := fun u v ↦ by simp
      map_smul' := fun c v ↦ by simp }
    1
    (fun v ↦ by
      simp only [Real.norm_eq_abs, one_mul]
      exact PiLp.norm_apply_le v 2)

/-- Pointwise evaluation formula `witnessForcing v = v 2`. -/
@[simp, grind =]
theorem witnessForcing_apply (v : EuclideanSpace ℝ (Fin 3)) : witnessForcing v = v 2 := by rfl

private theorem coerciveGreen_witnessMu_zero :
    coerciveGreen isCoercive_witnessBilin (witnessMu 0) =
      WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then 1 / 2 else if i = 1 then -1 / 2 else -1) := by
  symm
  refine eq_coerciveGreen isCoercive_witnessBilin fun v ↦ ?_
  simp only [witnessBilin_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, witnessMu_zero_apply]
  ring

private theorem coerciveGreen_witnessMu_one :
    coerciveGreen isCoercive_witnessBilin (witnessMu 1) =
      WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then 1 / 2 else if i = 1 then 1 / 2 else 0) := by
  symm
  refine eq_coerciveGreen isCoercive_witnessBilin fun v ↦ ?_
  simp only [witnessBilin_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, witnessMu_one_apply]
  ring

private theorem coerciveGreen_witnessForcing :
    coerciveGreen isCoercive_witnessBilin witnessForcing =
      WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then 0 else if i = 1 then 0 else 1) := by
  symm
  refine eq_coerciveGreen isCoercive_witnessBilin fun v ↦ ?_
  simp only [witnessBilin_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, witnessForcing_apply]
  ring

/-- Explicit entries of the `2 × 2` Gram–Green matrix `vmsGramGreen` on the concrete witness. -/
theorem vmsGramGreen_witness_eq :
    vmsGramGreen isCoercive_witnessBilin witnessMu =
      Matrix.of ![![3 / 2, 1 / 2], ![-1 / 2, 1 / 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vmsGramGreen_apply, coerciveGreen_witnessMu_zero, coerciveGreen_witnessMu_one]; norm_num

/-- Explicit inverse of the non-symmetric `2 × 2` Gram–Green matrix on the concrete witness. -/
theorem vmsGramGreen_witness_inv_eq :
    (vmsGramGreen isCoercive_witnessBilin witnessMu)⁻¹ =
      Matrix.of ![![1 / 2, -1 / 2], ![1 / 2, 3 / 2]] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [vmsGramGreen_witness_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Concrete verification of `witnessProj (G' witnessForcing) = 0`. -/
theorem witnessProj_fineScaleGreen_eq_zero :
    witnessProj (fineScaleGreen isCoercive_witnessBilin witnessProj_idem witnessForcing) = 0 :=
  proj_fineScaleGreen_eq_zero isCoercive_witnessBilin witnessProj_idem witnessForcing

/-- Concrete verification of `G' (witnessMu i) = 0`. -/
theorem fineScaleGreen_witnessMu_eq_zero (i : Fin 2) :
    fineScaleGreen isCoercive_witnessBilin witnessProj_idem (witnessMu i) = 0 :=
  fineScaleGreen_apply_mu_eq_zero isCoercive_witnessBilin witnessProj_idem
    (fun j _ hv' ↦ witnessMu_mem_ker j hv') i

/-- Explicit evaluation of `fineScaleGreen` via the `2 × 2` inverse matrix formula on the
concrete witness, giving `(1/2, 0, 1/2)`. -/
theorem fineScaleGreen_witness_eq_matrix_formula :
    fineScaleGreen isCoercive_witnessBilin witnessProj_idem witnessForcing =
      WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then 1 / 2 else if i = 1 then 0 else 1 / 2) := by
  have hmat := fineScaleGreen_eq_matrix_formula isCoercive_witnessBilin witnessProj_idem
    witnessMu_linearIndependent (fun j _ hv' ↦ witnessMu_mem_ker j hv')
    finrank_coarseSubspace_witnessProj witnessForcing
  rw [hmat, vmsGramGreen_witness_inv_eq, coerciveGreen_witnessForcing]
  ext i
  fin_cases i <;>
    simp [Fin.sum_univ_two, coerciveGreen_witnessMu_zero, coerciveGreen_witnessMu_one] <;>
    norm_num

/-- Nondegeneracy check `G' witnessForcing ≠ 0` on the concrete witness. -/
theorem fineScaleGreen_witnessForcing_ne_zero :
    fineScaleGreen isCoercive_witnessBilin witnessProj_idem witnessForcing ≠ 0 := by
  rw [fineScaleGreen_witness_eq_matrix_formula]
  intro hzero
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hzero
  simp at h0

/-- Concrete verification of projected basis reproduction for `witnessPsi`. -/
theorem witness_basis_reproduction (j : Fin 2) :
    witnessProj (∑ i : Fin 2,
      (vmsGramGreen isCoercive_witnessBilin witnessMu)⁻¹ i j •
        coerciveGreen isCoercive_witnessBilin (witnessMu i)) =
      (witnessPsi j : EuclideanSpace ℝ (Fin 3)) :=
  proj_basis_reproduction_of_biorthogonal isCoercive_witnessBilin witnessProj_idem
    witnessMu_linearIndependent (fun i _ hv' ↦ witnessMu_mem_ker i hv')
    finrank_coarseSubspace_witnessProj witnessPsi_biorthogonal j

/-- Orthogonal rank-2 projector `(x₀, x₁, x₂) ↦ (x₀, x₁, 0)` on `EuclideanSpace ℝ (Fin 3)`
illustrating direct basis reproduction when `coerciveGreen hB (μ i) ∈ coarseSubspace P`. -/
def witnessOrthProj : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 3 ↦
        if i = 0 then x 0 else if i = 1 then x 1 else 0
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
    1
    (fun x ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), one_mul,
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three, Fin.isValue,
        WithLp.ofLp_toLp, Fin.reduceEq, ↓reduceIte]
      nlinarith [sq_nonneg (x 2)])

/-- Idempotence of `NumericalAnalysis.witnessOrthProj`. -/
theorem witnessOrthProj_idem : witnessOrthProj.comp witnessOrthProj = witnessOrthProj := by
  ext x i; fin_cases i <;> simp [witnessOrthProj]

/-- Coordinate dual basis `μ₀(v) = v₀`, `μ₁(v) = v₁` for `witnessOrthProj`. -/
def witnessOrthMu : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 3))
  | 0 => LinearMap.mkContinuous
      { toFun := fun v ↦ v 0
        map_add' := fun u v ↦ by simp
        map_smul' := fun c v ↦ by simp }
      1
      (fun v ↦ by
        simp only [Real.norm_eq_abs, one_mul]
        exact PiLp.norm_apply_le v 0)
  | 1 => witnessMu 1

private theorem witnessOrthMu_zero_apply (v : EuclideanSpace ℝ (Fin 3)) :
    witnessOrthMu 0 v = v 0 := rfl

private theorem witnessOrthMu_one_apply (v : EuclideanSpace ℝ (Fin 3)) :
    witnessOrthMu 1 v = v 1 := rfl

/-- Direct biorthogonal basis reproduction on the non-symmetric `witnessBilin` with
`witnessOrthProj`, where every `coerciveGreen hB (witnessOrthMu i)` lies in `coarseSubspace`. -/
theorem witnessOrth_direct_basis_reproduction (j : Fin 2) :
    (∑ i : Fin 2,
      (vmsGramGreen isCoercive_witnessBilin witnessOrthMu)⁻¹ i j •
        coerciveGreen isCoercive_witnessBilin (witnessOrthMu i)) =
      (if j = 0 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1) := by
  let ψ : Fin 2 → coarseSubspace witnessOrthProj
    | 0 => ⟨EuclideanSpace.single 0 1,
        (mem_coarseSubspace_iff_apply_eq witnessOrthProj_idem).mpr (by
          ext i; fin_cases i <;> simp [witnessOrthProj, EuclideanSpace.single])⟩
    | 1 => ⟨EuclideanSpace.single 1 1,
        (mem_coarseSubspace_iff_apply_eq witnessOrthProj_idem).mpr (by
          ext i; fin_cases i <;> simp [witnessOrthProj, EuclideanSpace.single])⟩
  have hbio : ∀ i k : Fin 2, witnessOrthMu i (ψ k : EuclideanSpace ℝ (Fin 3)) =
      if i = k then 1 else 0 := by
    intro i k; fin_cases i <;> fin_cases k <;>
      simp [ψ, witnessOrthMu_zero_apply, witnessOrthMu_one_apply, EuclideanSpace.single]
  have hspan : Submodule.span ℝ (Set.range ψ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : witnessOrthProj (x : EuclideanSpace ℝ (Fin 3)) = (x : EuclideanSpace ℝ (Fin 3)) :=
      (mem_coarseSubspace_iff_apply_eq witnessOrthProj_idem).mp x.2
    have h2 : (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hx
      simpa [witnessOrthProj] using this.symm
    have hdecomp : x = (x : EuclideanSpace ℝ (Fin 3)) 0 • ψ 0 +
        (x : EuclideanSpace ℝ (Fin 3)) 1 • ψ 1 := by
      ext i; fin_cases i <;> simp [ψ, h2, EuclideanSpace.single]
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  obtain ⟨hli, hfin⟩ := linearIndependent_and_finrank_two witnessOrthMu ψ hbio hspan
  have hker : ∀ i : Fin 2, ∀ v' ∈ fineSubspace witnessOrthProj, witnessOrthMu i v' = 0 := by
    intro i v' hv'
    rw [mem_fineSubspace_iff] at hv'
    have h0 : witnessOrthProj v' 0 = 0 := by rw [hv']; rfl
    have h1 : witnessOrthProj v' 1 = 0 := by rw [hv']; rfl
    fin_cases i
    · simpa [witnessOrthProj, witnessOrthMu_zero_apply] using h0
    · simpa [witnessOrthProj, witnessOrthMu_one_apply] using h1
  have hmem : ∀ i : Fin 2,
      coerciveGreen isCoercive_witnessBilin (witnessOrthMu i) ∈ coarseSubspace witnessOrthProj := by
    have hG0 : coerciveGreen isCoercive_witnessBilin (witnessOrthMu 0) =
        WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then 1 / 2 else if i = 1 then -1 / 2 else 0) := by
      symm
      refine eq_coerciveGreen isCoercive_witnessBilin fun v ↦ ?_
      simp only [witnessBilin_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
        witnessOrthMu_zero_apply]
      ring
    have hG1 : coerciveGreen isCoercive_witnessBilin (witnessOrthMu 1) =
        WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then 1 / 2 else if i = 1 then 1 / 2 else 0) := by
      simpa [witnessOrthMu] using coerciveGreen_witnessMu_one
    intro i
    rw [mem_coarseSubspace_iff_apply_eq witnessOrthProj_idem]
    fin_cases i
    · dsimp; rw [hG0]; ext k; fin_cases k <;> simp [witnessOrthProj]
    · dsimp; rw [hG1]; ext k; fin_cases k <;> simp [witnessOrthProj]
  have hrep := basis_reproduction_of_biorthogonal isCoercive_witnessBilin witnessOrthProj_idem
    hli hker hfin hbio hmem j
  fin_cases j <;> simpa [ψ] using hrep

end ConcreteWitness

end NumericalAnalysis
