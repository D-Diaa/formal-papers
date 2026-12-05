module

public import PaperLib.MeasureTheory.OptimalTransport.Adapted.Basic
public import PaperLib.MeasureTheory.OptimalTransport.Adapted.Distance
public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration

/-!
# Bicausal White-Noise Cross-Moments and Gaussian Bicausal Couplings

Discrete-time standard Gaussian white-noise path measures on `Fin N → EuclideanSpace ℝ (Fin d)`,
universal off-diagonal cross-moment vanishing and diagonal contraction bounds for arbitrary
(not necessarily Gaussian) bicausal couplings of martingale-difference white-noise laws,
independent step couplings `piCoupling`, product Gaussian bicausal couplings
`gaussianBicausalCoupling`, the characterization of jointly Gaussian bicausal white-noise
couplings, and non-vacuity / sharpness witnesses.

## Main declarations

- **Time-block-diagonal matrices and flat-path equivalences**: `timeBlockDiagonal`,
  `timeBlockDiagonal_def`, `timeBlockDiagonal_apply`, `timeBlockDiagonal_transpose`,
  `timeBlockDiagonal_zero`, `timeBlockDiagonal_one`, `timeBlockDiagonal_mul`, `diagBlock`,
  `diagBlock_def`, `diagBlock_apply`, `trace_mul_timeBlockDiagonal`,
  `l2_opNorm_timeBlockDiagonal_le_one_iff`, `posSemidef_fromBlocks_timeBlockDiagonal_iff`,
  `finProdEquivPiLp`, `finProdEquivPath`, `pairFinProdEquivPath`,
  `pathSqEDist_eq_edist_finProdEquivPath_symm_sq`, `norm_finProdEquivPath_symm_sq`.
- **Standard Gaussian white-noise path measure**: `stdGaussianPath`, `stdGaussianPath_def`,
  `instIsProbabilityMeasureStdGaussianPath`, `instIsGaussianStdGaussianPath`,
  `map_finProdEquivPiLp_stdGaussian`, `map_finProdEquivPath_stdGaussian`,
  `map_finProdEquivPath_symm_stdGaussianPath`, `measurePreserving_eval_stdGaussianPath`,
  `condExp_eval_pi_eq_const`, `condExp_eval_stdGaussianPath_eq_zero`,
  `secondMomentMatrix_eval_stdGaussianPath`,
  `secondMomentMatrix_finProdEquivPath_symm_stdGaussianPath`.
- **General bicausal white-noise cross-moments and quadratic lower bound**:
  `crossSecondMomentMatrix_eq_zero_of_isCausal`,
  `crossSecondMomentMatrix_eq_zero_of_isBicausal_of_ne`,
  `crossSecondMomentMatrix_eq_zero_of_isBicausal_stdGaussianPath`,
  `l2_opNorm_crossSecondMoment_le_one_of_isBicausal_stdGaussianPath`,
  `l2_opNorm_crossSecondMoment_swap_le_one_of_isBicausal_stdGaussianPath`,
  `crossSecondMomentMatrix_finProdEquivPath_symm_of_isBicausal_stdGaussianPath`,
  `integral_norm_mulVec_sub_sq_of_isBicausal_stdGaussianPath`,
  `frobenius_sub_two_sum_nuclearNorm_le_integral_of_isBicausal_stdGaussianPath`,
  `frobenius_sub_two_sum_nuclearNorm_eq_integral_iff_of_isBicausal_stdGaussianPath`.
- **Independent step couplings and Gaussian bicausal characterization**: `piCoupling`,
  `piCoupling_def`, `isCoupling_piCoupling`, `piCoupling_map_swap`, `isCausalCoupling_piCoupling`,
  `isBicausalCoupling_piCoupling`, `gaussianBicausalCoupling`, `gaussianBicausalCoupling_def`,
  `instIsProbabilityMeasureGaussianBicausalCoupling`, `instIsGaussianGaussianBicausalCoupling`,
  `isBicausalCoupling_gaussianBicausalCoupling`,
  `gaussianBicausalCoupling_eq_map_multivariateGaussian`,
  `crossSecondMomentMatrix_gaussianBicausalCoupling_same`,
  `crossSecondMomentMatrix_gaussianBicausalCoupling_swap`,
  `crossSecondMomentMatrix_gaussianBicausalCoupling_ne`,
  `integral_norm_mulVec_sub_sq_gaussianBicausalCoupling`,
  `exists_orthogonal_gaussianBicausalCoupling_attaining_nuclearNorm`,
  `isBicausalCoupling_and_isGaussian_iff`.
- **Non-vacuity and sharpness witnesses**: `gaussianBicausalCoupling_one_eq_diagonalCoupling`,
  `gaussianBicausalCoupling_zero_eq_prod`, `twoStepSwapGaussianCoupling`,
  `isCoupling_twoStepSwapGaussianCoupling`, `instIsGaussianTwoStepSwapGaussianCoupling`,
  `not_isCausalCoupling_twoStepSwapGaussianCoupling`,
  `not_isBicausalCoupling_twoStepSwapGaussianCoupling`.
-/

@[expose] public section

noncomputable section

open Matrix ProbabilityTheory Set WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace MeasureTheory

/-! ### 1. Time-Block-Diagonal Matrices and Flat-Path Euclidean Equivalences -/

section BlockMatrices

/-- Time-major block-diagonal matrix on `Fin N × Fin d` whose `t`-th `d × d` diagonal block is
`P t` and whose off-diagonal time blocks vanish. -/
def timeBlockDiagonal {N d : ℕ} (P : Fin N → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then P p.1 p.2 q.2 else 0

/-- Definitional expansion of `timeBlockDiagonal`. -/
theorem timeBlockDiagonal_def {N d : ℕ} (P : Fin N → Matrix (Fin d) (Fin d) ℝ) :
    timeBlockDiagonal P = Matrix.of fun p q ↦ if p.1 = q.1 then P p.1 p.2 q.2 else 0 := rfl

@[simp, grind =]
theorem timeBlockDiagonal_apply {N d : ℕ} (P : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (s t : Fin N) (i j : Fin d) :
    timeBlockDiagonal P (s, i) (t, j) = if s = t then P s i j else 0 := rfl

@[simp]
theorem timeBlockDiagonal_transpose {N d : ℕ} (P : Fin N → Matrix (Fin d) (Fin d) ℝ) :
    (timeBlockDiagonal P)ᵀ = timeBlockDiagonal fun t ↦ (P t)ᵀ := by
  ext ⟨s, i⟩ ⟨t, j⟩
  by_cases h : s = t <;> simp [h, Ne.symm]

@[simp]
theorem timeBlockDiagonal_zero {N d : ℕ} :
    timeBlockDiagonal (0 : Fin N → Matrix (Fin d) (Fin d) ℝ) = 0 := by
  ext ⟨s, i⟩ ⟨t, j⟩; simp

@[simp]
theorem timeBlockDiagonal_one {N d : ℕ} :
    timeBlockDiagonal (fun _ : Fin N ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
  ext ⟨s, i⟩ ⟨t, j⟩
  by_cases h : s = t
  · subst h; simp [Matrix.one_apply, Prod.mk.injEq]
  · simp [h]

@[simp]
theorem timeBlockDiagonal_mul {N d : ℕ} (P Q : Fin N → Matrix (Fin d) (Fin d) ℝ) :
    timeBlockDiagonal P * timeBlockDiagonal Q = timeBlockDiagonal fun t ↦ P t * Q t := by
  ext ⟨s, i⟩ ⟨t, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, timeBlockDiagonal_apply]
  by_cases hst : s = t
  · subst hst; simp only [↓reduceIte]
    rw [Finset.sum_eq_single s]
    · simp
    · intro r _ hrs; simp [Ne.symm hrs]
    · intro h; exact absurd (Finset.mem_univ s) h
  · simp only [hst, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hsr : s = r
    · subst hsr; simp [hst]
    · simp [hsr]

/-- The `t`-th `d × d` diagonal time block of a matrix indexed by `Fin N × Fin d`. -/
def diagBlock {N d : ℕ} (A : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (t : Fin N) :
    Matrix (Fin d) (Fin d) ℝ :=
  A.submatrix (fun i ↦ (t, i)) (fun j ↦ (t, j))

/-- Definitional expansion of `diagBlock`. -/
theorem diagBlock_def {N d : ℕ} (A : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (t : Fin N) :
    diagBlock A t = A.submatrix (fun i ↦ (t, i)) (fun j ↦ (t, j)) := rfl

@[simp, grind =]
theorem diagBlock_apply {N d : ℕ} (A : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)
    (t : Fin N) (i j : Fin d) : diagBlock A t i j = A (t, i) (t, j) := rfl

/-- Trace of a matrix multiplied by a `timeBlockDiagonal` matrix splits into the sum of block
traces. -/
theorem trace_mul_timeBlockDiagonal {N d : ℕ} (A : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)
    (P : Fin N → Matrix (Fin d) (Fin d) ℝ) :
    (A * timeBlockDiagonal P).trace = ∑ t : Fin N, (diagBlock A t * P t).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    timeBlockDiagonal_apply, diagBlock_apply]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hst; simp [hst]
  · intro h; exact absurd (Finset.mem_univ t) h

open scoped Matrix.Norms.L2Operator in
/-- A `timeBlockDiagonal` matrix is an `ℓ²` contraction if and only if each diagonal block is an
`ℓ²` contraction. -/
theorem l2_opNorm_timeBlockDiagonal_le_one_iff {N d : ℕ}
    (P : Fin N → Matrix (Fin d) (Fin d) ℝ) :
    ‖timeBlockDiagonal P‖ ≤ 1 ↔ ∀ t : Fin N, ‖P t‖ ≤ 1 := by
  simp_rw [← Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  have hsub : (1 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) -
      (timeBlockDiagonal P)ᵀ * timeBlockDiagonal P =
      timeBlockDiagonal fun t ↦ 1 - (P t)ᵀ * P t := by
    rw [timeBlockDiagonal_transpose, timeBlockDiagonal_mul, ← timeBlockDiagonal_one]
    ext ⟨s, i⟩ ⟨t, j⟩
    by_cases h : s = t
    · subst h; simp [Matrix.one_apply, Prod.mk.injEq]
    · simp [h]
  rw [hsub]
  constructor
  · intro h t; convert h.submatrix (fun i : Fin d ↦ (t, i)) using 1; ext i j; simp
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, timeBlockDiagonal_transpose]
      congr 1; funext t
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (h t).isHermitian.eq
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
        timeBlockDiagonal_apply]
      have hquad :
          ∑ s : Fin N, ∑ i : Fin d, v (s, i) *
              ∑ t : Fin N, ∑ j : Fin d, (if s = t then (1 - (P s)ᵀ * P s) i j else 0) * v (t, j) =
            ∑ s : Fin N, (fun i ↦ v (s, i)) ⬝ᵥ (1 - (P s)ᵀ * P s) *ᵥ (fun j ↦ v (s, j)) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun i _ ↦ congrArg (v (s, i) * ·) ?_
        rw [Finset.sum_eq_single s]
        · simp
        · intro t _ hts; simp [Ne.symm hts]
        · intro hmem; exact absurd (Finset.mem_univ s) hmem
      rw [hquad]
      exact Finset.sum_nonneg fun s _ ↦ by
        simpa only [star_trivial] using (h s).dotProduct_mulVec_nonneg (fun i ↦ v (s, i))

open scoped Matrix.Norms.L2Operator in
/-- Block-diagonal Schur contraction equivalence: `fromBlocks 1 (timeBlockDiagonal P) _ 1` is PSD
if and only if every block `P t` is an `ℓ²` contraction. -/
theorem posSemidef_fromBlocks_timeBlockDiagonal_iff {N d : ℕ}
    (P : Fin N → Matrix (Fin d) (Fin d) ℝ) :
    (Matrix.fromBlocks (1 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)
      (timeBlockDiagonal P) (timeBlockDiagonal P)ᵀ
      (1 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)).PosSemidef ↔ ∀ t : Fin N, ‖P t‖ ≤ 1 :=
  (Matrix.posSemidef_fromBlocks_one_iff_opNorm_le_one (timeBlockDiagonal P)).trans
    (l2_opNorm_timeBlockDiagonal_le_one_iff P)

end BlockMatrices

section FlatPathEquivs

/-- Isometric linear equivalence identifying `EuclideanSpace ℝ (Fin N × Fin d)` with the `ℓ²` path
space `PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))`. -/
def finProdEquivPiLp (N d : ℕ) :
    EuclideanSpace ℝ (Fin N × Fin d) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) :=
  { toFun := fun x ↦ toLp 2 fun t ↦ toLp 2 fun i ↦ x (t, i)
    invFun := fun y ↦ toLp 2 fun p ↦ y p.1 p.2
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    norm_map' := fun x ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun t _ ↦ EuclideanSpace.norm_sq_eq _ }

@[simp, grind =]
theorem finProdEquivPiLp_apply (N d : ℕ) (x : EuclideanSpace ℝ (Fin N × Fin d))
    (t : Fin N) (i : Fin d) : finProdEquivPiLp N d x t i = x (t, i) := rfl

@[simp, grind =]
theorem finProdEquivPiLp_symm_apply (N d : ℕ)
    (y : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))) (p : Fin N × Fin d) :
    (finProdEquivPiLp N d).symm y p = y p.1 p.2 := rfl

/-- Continuous linear equivalence between flat Euclidean space `EuclideanSpace ℝ (Fin N × Fin d)`
and the canonical path space `Fin N → EuclideanSpace ℝ (Fin d)`. -/
def finProdEquivPath (N d : ℕ) :
    EuclideanSpace ℝ (Fin N × Fin d) ≃L[ℝ] (Fin N → EuclideanSpace ℝ (Fin d)) :=
  (finProdEquivPiLp N d).toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))

@[simp, grind =]
theorem finProdEquivPath_apply (N d : ℕ) (x : EuclideanSpace ℝ (Fin N × Fin d))
    (t : Fin N) (i : Fin d) : finProdEquivPath N d x t i = x (t, i) := rfl

@[simp, grind =]
theorem finProdEquivPath_symm_apply (N d : ℕ) (y : Fin N → EuclideanSpace ℝ (Fin d))
    (p : Fin N × Fin d) : (finProdEquivPath N d).symm y p = y p.1 p.2 := rfl

/-- Squared Euclidean distance on `EuclideanSpace ℝ (Fin N × Fin d)` agrees with `pathSqEDist` on
`Fin N → EuclideanSpace ℝ (Fin d)`. -/
theorem pathSqEDist_eq_edist_finProdEquivPath_symm_sq {N d : ℕ}
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) :
    pathSqEDist x y =
      edist ((finProdEquivPath N d).symm x) ((finProdEquivPath N d).symm y) ^ 2 := by
  rw [pathSqEDist_eq_edist_toLp_sq]
  exact congrArg (· ^ 2) ((finProdEquivPiLp N d).symm.isometry.edist_eq (toLp 2 x) (toLp 2 y)).symm

/-- Squared Euclidean norm on `EuclideanSpace ℝ (Fin N × Fin d)` equals the sum of squared step
norms along the path. -/
theorem norm_finProdEquivPath_symm_sq {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    ‖(finProdEquivPath N d).symm x‖ ^ 2 = ∑ t : Fin N, ‖x t‖ ^ 2 := by
  change ‖(finProdEquivPiLp N d).symm (toLp 2 x)‖ ^ 2 = _
  rw [(finProdEquivPiLp N d).symm.norm_map (toLp 2 x), PiLp.norm_sq_eq_of_L2]

/-- Continuous linear equivalence between `EuclideanSpace ℝ ((Fin N × Fin d) ⊕ (Fin N × Fin d))`
and pairs of canonical paths on `Fin N → EuclideanSpace ℝ (Fin d)`. -/
def pairFinProdEquivPath (N d : ℕ) :
    EuclideanSpace ℝ ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ≃L[ℝ]
      ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :=
  EuclideanSpace.sumEquivProd.toContinuousLinearEquiv.trans
    ((finProdEquivPath N d).prodCongr (finProdEquivPath N d))

@[simp, grind =] theorem pairFinProdEquivPath_apply_fst (N d : ℕ)
    (x : EuclideanSpace ℝ ((Fin N × Fin d) ⊕ (Fin N × Fin d))) (t : Fin N) (i : Fin d) :
    (pairFinProdEquivPath N d x).1 t i = x (Sum.inl (t, i)) := rfl

@[simp, grind =] theorem pairFinProdEquivPath_apply_snd (N d : ℕ)
    (x : EuclideanSpace ℝ ((Fin N × Fin d) ⊕ (Fin N × Fin d))) (t : Fin N) (i : Fin d) :
    (pairFinProdEquivPath N d x).2 t i = x (Sum.inr (t, i)) := rfl

@[simp, grind =] theorem pairFinProdEquivPath_symm_apply_inl (N d : ℕ)
    (z : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))
    (p : Fin N × Fin d) : (pairFinProdEquivPath N d).symm z (Sum.inl p) = z.1 p.1 p.2 := rfl

@[simp, grind =] theorem pairFinProdEquivPath_symm_apply_inr (N d : ℕ)
    (z : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))
    (p : Fin N × Fin d) : (pairFinProdEquivPath N d).symm z (Sum.inr p) = z.2 p.1 p.2 := rfl

end FlatPathEquivs

/-! ### 2. Standard Gaussian White-Noise Path Measure and Conditioning -/

section GaussianHelpers

private lemma isGaussian_pi {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, MeasurableSpace (E i)]
    [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]
    {μ : (i : ι) → Measure (E i)} [∀ i, IsGaussian (μ i)] :
    IsGaussian (Measure.pi μ) := by
  classical
  refine isGaussian_of_charFunDual_eq fun L ↦ ?_
  have hsum_pt (x : Π j, E j) :
      L x = ∑ i, L (ContinuousLinearMap.single ℝ E i (x i)) := by
    simpa [ContinuousLinearMap.sum_comp_single] using
      (congrArg L (Finset.univ_sum_single x)).symm
  have hint (i : ι) :
      Integrable (fun x : Π j, E j ↦ L (ContinuousLinearMap.single ℝ E i (x i))) (Measure.pi μ) :=
    (integrable_map_measure
      (L.comp (ContinuousLinearMap.single ℝ E i)).continuous.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp <| by
      rw [(measurePreserving_eval μ i).map_eq]
      exact IsGaussian.integrable_dual (μ i) (L.comp (ContinuousLinearMap.single ℝ E i))
  have hmean : (Measure.pi μ)[L] = ∑ i, (μ i)[L.comp (ContinuousLinearMap.single ℝ E i)] := by
    have hL : (fun x : Π j, E j ↦ L x) =
        fun x ↦ ∑ i, L (ContinuousLinearMap.single ℝ E i (x i)) := funext hsum_pt
    rw [hL, integral_finsetSum _ fun i _ ↦ hint i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm := (integral_map (measurable_pi_apply i).aemeasurable
      (L.comp (ContinuousLinearMap.single ℝ E i)).continuous.aestronglyMeasurable
      (μ := Measure.pi μ)).symm
    rwa [(measurePreserving_eval μ i).map_eq] at hm
  have hvar : Var[L; Measure.pi μ] = ∑ i, Var[L.comp (ContinuousLinearMap.single ℝ E i); μ i] := by
    have hfun : (L : (Π j, E j) → ℝ) = ∑ i, fun x : Π j, E j ↦
        L (ContinuousLinearMap.single ℝ E i (x i)) := funext fun x ↦ by
      rw [Finset.sum_apply]; exact hsum_pt x
    rw [hfun]
    exact variance_sum_pi (μ := μ) (X := fun i y ↦ L (ContinuousLinearMap.single ℝ E i y))
      fun i ↦ IsGaussian.memLp_dual (μ i) (L.comp (ContinuousLinearMap.single ℝ E i)) 2 (by simp)
  rw [charFunDual_pi]
  simp_rw [IsGaussian.charFunDual_eq, integral_complex_ofReal]
  rw [← Complex.exp_sum, hmean, hvar]
  congr 1
  simp_rw [Complex.ofReal_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]

private lemma eq_of_isGaussian_euclidean_moments {α : Type*} [Finite α]
    {μ ν : Measure (EuclideanSpace ℝ α)} [IsGaussian μ] [IsGaussian ν]
    (hμ0 : ∀ a, ∫ x, x a ∂μ = 0) (hν0 : ∀ a, ∫ x, x a ∂ν = 0)
    (hcov : ∀ a b, ∫ x, x a * x b ∂μ = ∫ x, x a * x b ∂ν) : μ = ν := by
  have := Fintype.ofFinite α; classical
  have hmean (ρ : Measure (EuclideanSpace ℝ α)) [IsGaussian ρ] (h0 : ∀ a, ∫ x, x a ∂ρ = 0) :
      ρ[id] = 0 := by
    ext a; change (∫ x, x ∂ρ).ofLp a = 0
    have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_id_comm
      (IsGaussian.integrable_id (μ := ρ))).symm
    simpa only [EuclideanSpace.coe_proj, h0 a] using hproj
  have hbilin (ρ : Measure (EuclideanSpace ℝ α)) [IsGaussian ρ] (h0 : ∀ a, ∫ x, x a ∂ρ = 0)
      (a b : α) :
      covarianceBilin ρ (EuclideanSpace.basisFun α ℝ a) (EuclideanSpace.basisFun α ℝ b) =
        ∫ x, x a * x b ∂ρ := by
    rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id]
    have hinner (c : α) :
        (fun x : EuclideanSpace ℝ α ↦ ⟪EuclideanSpace.basisFun α ℝ c, x⟫_ℝ) = fun x ↦ x c := by
      ext x; simp [PiLp.inner_apply, EuclideanSpace.basisFun_apply]
    have hmem (c : α) : MemLp (fun x : EuclideanSpace ℝ α ↦ x c) 2 ρ := by
      simpa only [EuclideanSpace.coe_proj] using
        IsGaussian.memLp_dual ρ (EuclideanSpace.proj (𝕜 := ℝ) c) 2 (by simp)
    rw [hinner a, hinner b, covariance_eq_sub (hmem a) (hmem b), h0 a, h0 b, mul_zero, sub_zero]
    rfl
  refine IsGaussian.ext ((hmean μ hμ0).trans (hmean ν hν0).symm) ?_
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [← (EuclideanSpace.basisFun α ℝ).sum_repr' u, ← (EuclideanSpace.basisFun α ℝ).sum_repr' v]
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (_ * ·) <|
    Finset.sum_congr rfl fun b _ ↦ congrArg (_ * ·) ?_
  rw [hbilin μ hμ0 b a, hbilin ν hν0 b a, hcov b a]

end GaussianHelpers

section StdGaussianPath

/-- Standard Gaussian white-noise path measure on `Fin N → EuclideanSpace ℝ (Fin d)`: independent
`stdGaussian (EuclideanSpace ℝ (Fin d))` coordinates across time steps `t : Fin N`. -/
def stdGaussianPath (N d : ℕ) : Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d))

/-- Definitional expansion of `stdGaussianPath`. -/
theorem stdGaussianPath_def (N d : ℕ) :
    stdGaussianPath N d = Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d)) := rfl

instance instIsProbabilityMeasureStdGaussianPath (N d : ℕ) :
    IsProbabilityMeasure (stdGaussianPath N d) := by
  rw [stdGaussianPath_def]; infer_instance

instance instIsGaussianStdGaussianPath (N d : ℕ) : IsGaussian (stdGaussianPath N d) := by
  rw [stdGaussianPath_def]; exact isGaussian_pi

/-- Pushing `stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))` along `finProdEquivPiLp N d` gives
the `PiLp 2` pushforward of `stdGaussianPath N d`. -/
theorem map_finProdEquivPiLp_stdGaussian (N d : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))).map (finProdEquivPiLp N d) =
      (stdGaussianPath N d).map (toLp 2) := by
  rw [stdGaussian_map (finProdEquivPiLp N d)]
  refine (Measure.ext_of_charFun <| funext fun t ↦ ?_).symm
  rw [stdGaussianPath_def, charFun_pi, charFun_stdGaussian, ← Complex.ofReal_pow,
    PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum]
  simp_rw [charFun_stdGaussian, ← Complex.exp_sum, ← Complex.ofReal_pow]
  congr 1; rw [← Finset.sum_div, ← Finset.sum_neg_distrib]

/-- Pushing `stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))` along `finProdEquivPath N d` yields
`stdGaussianPath N d`. -/
theorem map_finProdEquivPath_stdGaussian (N d : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))).map (finProdEquivPath N d) =
      stdGaussianPath N d := by
  have h := congrArg (Measure.map (ofLp (p := 2))) (map_finProdEquivPiLp_stdGaussian N d)
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h
  have hL : ((ofLp (p := 2)) ∘ (finProdEquivPiLp N d : _ → _)) = finProdEquivPath N d := rfl
  rw [hL, show ((ofLp (p := 2)) ∘ (toLp 2)) = id from rfl, Measure.map_id] at h
  exact h

/-- Pushing `stdGaussianPath N d` along `(finProdEquivPath N d).symm` yields
`stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))`. -/
theorem map_finProdEquivPath_symm_stdGaussianPath (N d : ℕ) :
    (stdGaussianPath N d).map (finProdEquivPath N d).symm =
      stdGaussian (EuclideanSpace ℝ (Fin N × Fin d)) := by
  rw [← map_finProdEquivPath_stdGaussian N d, Measure.map_map (by fun_prop) (by fun_prop)]
  simp

/-- Coordinate evaluation `x ↦ x t` is measure-preserving from `stdGaussianPath N d` to
`stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem measurePreserving_eval_stdGaussianPath (N d : ℕ) (t : Fin N) :
    MeasurePreserving (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ x t)
      (stdGaussianPath N d) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  measurePreserving_eval (fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) t

/-- Under any product probability measure `Measure.pi μ` on `Fin N → E` (for a Banach space `E`),
a future coordinate `t > s` has constant conditional expectation given `coordFiltration N E s`,
equal to its marginal mean. -/
theorem condExp_eval_pi_eq_const {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Fin N → Measure E) [∀ r, IsProbabilityMeasure (μ r)] {s t : Fin N} (hst : s < t) :
    (Measure.pi μ)[fun x : Fin N → E ↦ x t | coordFiltration N E s] =ᵐ[Measure.pi μ]
      fun _ ↦ ∫ y, y ∂μ t := by
  have hind_all : iIndepFun (fun r (x : Fin N → E) ↦ x r) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hdisj : Disjoint ({t} : Set (Fin N)) {r : Fin N | r ≤ s} :=
    Set.disjoint_singleton_left.2 (show ¬ t ≤ s from not_le.2 hst)
  have hind := indep_iSup_of_disjoint (fun r ↦ (measurable_pi_apply r).comap_le) hind_all hdisj
  have hleft : (⨆ r ∈ ({t} : Set (Fin N)), MeasurableSpace.comap (fun x : Fin N → E ↦ x r)
      inferInstance) = MeasurableSpace.comap (fun x : Fin N → E ↦ x t) inferInstance := by simp
  have hright : (⨆ r ∈ {r : Fin N | r ≤ s}, MeasurableSpace.comap (fun x : Fin N → E ↦ x r)
      inferInstance) = coordFiltration N E s := by rw [coordFiltration_eq_iSup]; rfl
  rw [hleft, hright] at hind
  have hsm : StronglyMeasurable[MeasurableSpace.comap (fun x : Fin N → E ↦ x t) inferInstance]
      (fun x : Fin N → E ↦ x t) := (comap_measurable (fun x : Fin N → E ↦ x t)).stronglyMeasurable
  have hce := condExp_indep_eq (measurable_pi_apply t).comap_le (coordFiltration_le s) hsm hind
  have hmean : ∫ x, x t ∂Measure.pi μ = ∫ y, y ∂μ t := by
    have hm := (integral_map (measurable_pi_apply t).aemeasurable aestronglyMeasurable_id
      (μ := Measure.pi μ)).symm
    rwa [(measurePreserving_eval μ t).map_eq] at hm
  simpa only [hmean] using hce

/-- Under `stdGaussianPath N d`, any future step `t > s` has zero conditional expectation given
`coordFiltration N (EuclideanSpace ℝ (Fin d)) s`. -/
theorem condExp_eval_stdGaussianPath_eq_zero {N d : ℕ} {s t : Fin N} (hst : s < t) :
    (stdGaussianPath N d)[fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ x t |
        coordFiltration N (EuclideanSpace ℝ (Fin d)) s] =ᵐ[stdGaussianPath N d] 0 := by
  have h := condExp_eval_pi_eq_const
    (fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) hst
  rw [stdGaussianPath_def]
  filter_upwards [h] with x hx
  rwa [integral_id_stdGaussian] at hx

private lemma secondMomentMatrix_eq_one_of_mp_stdGaussian {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ ι} (hmp : MeasurePreserving X μ (stdGaussian (EuclideanSpace ℝ ι))) :
    secondMomentMatrix μ X = 1 := by
  have hmem : MemLp X 2 μ := IsGaussian.memLp_two_id.comp_measurePreserving hmp
  rw [secondMomentMatrix_eq_covMatrix_add_outer hmem, hmp.map_eq]
  have hmean : ∫ ω, X ω ∂μ = 0 := by
    have hm := (integral_map hmp.measurable.aemeasurable aestronglyMeasurable_id (μ := μ)).symm
    simp only [id_eq] at hm
    rwa [hmp.map_eq, integral_id_stdGaussian] at hm
  rw [hmean, ← multivariateGaussian_zero_one,
    TauCeti.Probability.covMatrix_multivariateGaussian _ Matrix.PosSemidef.one]
  ext i j; simp

/-- Each step `x ↦ x t` under `stdGaussianPath N d` has raw second-moment matrix `1`. -/
theorem secondMomentMatrix_eval_stdGaussianPath (N d : ℕ) (t : Fin N) :
    secondMomentMatrix (stdGaussianPath N d) (fun x ↦ x t) = 1 :=
  secondMomentMatrix_eq_one_of_mp_stdGaussian (measurePreserving_eval_stdGaussianPath N d t)

/-- The flattened path `(finProdEquivPath N d).symm` under `stdGaussianPath N d` has raw
second-moment matrix `1`. -/
theorem secondMomentMatrix_finProdEquivPath_symm_stdGaussianPath (N d : ℕ) :
    secondMomentMatrix (stdGaussianPath N d) (fun x ↦ (finProdEquivPath N d).symm x) = 1 :=
  secondMomentMatrix_eq_one_of_mp_stdGaussian
    ⟨by fun_prop, map_finProdEquivPath_symm_stdGaussianPath N d⟩

end StdGaussianPath

/-! ### 3. General Bicausal White-Noise Cross-Moments and Quadratic Lower Bound -/

section BicausalCrossMoments

private lemma condExp_drop_of_indicator_drop {Ω : Type*} {mG mF mH : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmGF : mG ≤ mF) (hmF : mF ≤ mΩ) (hmH : mH ≤ mΩ)
    (h : ∀ B : Set Ω, MeasurableSet[mH] B →
      μ[B.indicator (fun _ ↦ (1 : ℝ)) | mF] =ᵐ[μ] μ[B.indicator (fun _ ↦ (1 : ℝ)) | mG])
    {g : Ω → ℝ} (hg_meas : StronglyMeasurable[mH] g) (hg_int : Integrable g μ) :
    μ[g | mF] =ᵐ[μ] μ[g | mG] := by
  have hmG : mG ≤ mΩ := hmGF.trans hmF
  refine MemLp.induction_stronglyMeasurable (p := 1) hmH ENNReal.one_ne_top
    (fun f ↦ μ[f | mF] =ᵐ[μ] μ[f | mG]) ?_ ?_ ?_
    (fun _ _ hfg _ hP ↦ (condExp_congr_ae hfg.symm).trans (hP.trans (condExp_congr_ae hfg)))
    (memLp_one_iff_integrable.2 hg_int) hg_meas.aestronglyMeasurable
  · intro c s hs _
    rw [show s.indicator (fun _ ↦ c) = c • s.indicator (fun _ ↦ (1 : ℝ)) by
      ext ω; by_cases hω : ω ∈ s <;> simp [hω]]
    exact (condExp_smul c _ mF).trans (((h s hs).fun_comp (c • ·)).trans (condExp_smul c _ mG).symm)
  · intro _ _ _ hf₁ hf₂ _ _ h₁ h₂
    have i1 := memLp_one_iff_integrable.1 hf₁; have i2 := memLp_one_iff_integrable.1 hf₂
    exact (condExp_add i1 i2 mF).trans ((h₁.add h₂).trans (condExp_add i1 i2 mG).symm)
  · have hEq (f : Lp ℝ 1 μ) (m : MeasurableSpace Ω) (hm : m ≤ mΩ) :
        (condExpL1CLM ℝ hm μ f : Ω → ℝ) =ᵐ[μ] μ[f | m] := by
      have hf := memLp_one_iff_integrable.1 (Lp.memLp f)
      have := condExp_ae_eq_condExpL1CLM hm hf
      rw [show hf.toL1 (f : Ω → ℝ) = f from Lp.ext hf.coeFn_toL1] at this; exact this.symm
    change IsClosed {f : lpMeas ℝ ℝ mH 1 μ | μ[(f.1 : Ω → ℝ) | mF] =ᵐ[μ] μ[(f.1 : Ω → ℝ) | mG]}
    rw [show {f : lpMeas ℝ ℝ mH 1 μ | μ[(f.1 : Ω → ℝ) | mF] =ᵐ[μ] μ[(f.1 : Ω → ℝ) | mG]} =
        {f : lpMeas ℝ ℝ mH 1 μ | condExpL1CLM ℝ hmF μ f.1 = condExpL1CLM ℝ hmG μ f.1} by
      ext ⟨f, _⟩; simp only [mem_ofPred_eq, Lp.ext_iff]
      exact ⟨fun h ↦ (hEq f _ hmF).trans (h.trans (hEq f _ hmG).symm),
        fun h ↦ (hEq f _ hmF).symm.trans (h.trans (hEq f _ hmG))⟩]
    exact isClosed_eq ((condExpL1CLM ℝ hmF μ).continuous.comp continuous_subtype_val)
      ((condExpL1CLM ℝ hmG μ).continuous.comp continuous_subtype_val)

private lemma condExp_comp_fst_ae_eq {α β : Type*} {m : MeasurableSpace α}
    [mα : MeasurableSpace α] [MeasurableSpace β] (hm : m ≤ mα) {π : Measure (α × β)}
    [IsFiniteMeasure π] {μ : Measure α} (hfst : π.fst = μ) {g : α → ℝ} (hg : Integrable g μ) :
    (fun z : α × β ↦ μ[g | m] z.1) =ᵐ[π] π[g ∘ Prod.fst | m.comap Prod.fst] := by
  rw [Measure.fst] at hfst; subst hfst
  let _ : IsFiniteMeasure (π.map Prod.fst) := Measure.isFiniteMeasure_map π Prod.fst
  have hg_comp : Integrable (g ∘ Prod.fst) π :=
    (integrable_map_measure hg.aestronglyMeasurable measurable_fst.aemeasurable).mp hg
  have hce_comp : Integrable (fun z : α × β ↦ (π.map Prod.fst)[g | m] z.1) π :=
    (integrable_map_measure (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
      measurable_fst.aemeasurable).mp integrable_condExp
  refine ae_eq_condExp_of_forall_setIntegral_eq ((MeasurableSpace.comap_mono hm).trans
      measurable_fst.comap_le) hg_comp (fun _ _ _ ↦ hce_comp.integrableOn)
    (fun _ ⟨A, hA, hEq⟩ _ ↦ ?_)
    (stronglyMeasurable_condExp.comp_measurable (comap_measurable Prod.fst)).aestronglyMeasurable
  subst hEq; have hAm : MeasurableSet[mα] A := hm _ hA
  rw [← setIntegral_map hAm (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
      measurable_fst.aemeasurable,
    setIntegral_condExp hm hg hA,
    setIntegral_map hAm hg.aestronglyMeasurable measurable_fst.aemeasurable]; rfl

/-- **Causal cross-moment vanishing**: under ANY causal coupling `π` of `μ` and `ν` on
`Fin N → EuclideanSpace ℝ ι`, if the marginal `X_s` has zero conditional expectation given
`coordFiltration N _ t`, then `E_π[X_s Y_tᵀ] = 0`. -/
theorem crossSecondMomentMatrix_eq_zero_of_isCausal {N : ℕ} {ι : Type*} [Fintype ι]
    {π : Measure ((Fin N → EuclideanSpace ℝ ι) × (Fin N → EuclideanSpace ℝ ι))}
    {μ ν : Measure (Fin N → EuclideanSpace ℝ ι)} (hπ : IsCausalCoupling π μ ν)
    {s t : Fin N}
    (hμs : MemLp (fun x : Fin N → EuclideanSpace ℝ ι ↦ x s) 2 μ)
    (hνt : MemLp (fun y : Fin N → EuclideanSpace ℝ ι ↦ y t) 2 ν)
    (hμ0 : μ[fun x : Fin N → EuclideanSpace ℝ ι ↦ x s |
      coordFiltration N (EuclideanSpace ℝ ι) t] =ᵐ[μ] 0) :
    crossSecondMomentMatrix π (fun z ↦ z.1 s) (fun z ↦ z.2 t) = 0 := by
  let _ : IsFiniteMeasure π := hπ.isFinite
  let _ : IsFiniteMeasure μ := hπ.isCoupling.fst_eq ▸ Measure.isFiniteMeasure_map π Prod.fst
  have hX : MemLp (fun z : (Fin N → EuclideanSpace ℝ ι) × (Fin N → EuclideanSpace ℝ ι) ↦ z.1 s)
      2 π := hμs.comp_measurePreserving hπ.isCoupling.measurePreserving_fst
  have hY : MemLp (fun z : (Fin N → EuclideanSpace ℝ ι) × (Fin N → EuclideanSpace ℝ ι) ↦ z.2 t)
      2 π := hνt.comp_measurePreserving hπ.isCoupling.measurePreserving_snd
  ext i j
  rw [crossSecondMomentMatrix_apply, Matrix.zero_apply]
  set f : (Fin N → EuclideanSpace ℝ ι) × (Fin N → EuclideanSpace ℝ ι) → ℝ := fun z ↦ z.2 t j
  set g : (Fin N → EuclideanSpace ℝ ι) × (Fin N → EuclideanSpace ℝ ι) → ℝ := fun z ↦ z.1 s i
  have hf2 : MemLp f 2 π := (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hY
  have hg2 : MemLp g 2 π := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hX
  have hf_int : Integrable f π := hf2.integrable one_le_two
  have hg_int : Integrable g π := hg2.integrable one_le_two
  have hf_sm : StronglyMeasurable[(coordFiltration N (EuclideanSpace ℝ ι) t).comap Prod.snd] f :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
      ((measurable_eval_coordFiltration le_rfl).comp
        (comap_measurable Prod.snd))).stronglyMeasurable
  have hg_sm : StronglyMeasurable[MeasurableSpace.pi.comap Prod.fst] g :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      ((measurable_pi_apply s).comp (comap_measurable Prod.fst))).stronglyMeasurable
  have hdrop : π[f | MeasurableSpace.pi.comap Prod.fst] =ᵐ[π]
      π[f | (coordFiltration N (EuclideanSpace ℝ ι) t).comap Prod.fst] :=
    condExp_drop_of_indicator_drop (MeasurableSpace.comap_mono (coordFiltration_le t))
      measurable_fst.comap_le (coordFiltration_comap_snd_le t) (hπ.causal t) hf_sm hf_int
  have hgi_int : Integrable (fun x : Fin N → EuclideanSpace ℝ ι ↦ x s i) μ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hμs).integrable one_le_two
  have hμi0 : μ[fun x : Fin N → EuclideanSpace ℝ ι ↦ x s i |
      coordFiltration N (EuclideanSpace ℝ ι) t] =ᵐ[μ] 0 := by
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_condExp_comm
      (hμs.integrable one_le_two) (m := coordFiltration N (EuclideanSpace ℝ ι) t)
    filter_upwards [hc, hμ0] with x hx h0
    simp only [Function.comp_def, EuclideanSpace.coe_proj, Pi.zero_apply] at hx h0 ⊢
    rw [← hx, h0]; rfl
  have hg_cond0 : π[g | (coordFiltration N (EuclideanSpace ℝ ι) t).comap Prod.fst] =ᵐ[π] 0 := by
    have hpull := condExp_comp_fst_ae_eq (m := coordFiltration N (EuclideanSpace ℝ ι) t)
      (coordFiltration_le t) hπ.isCoupling.fst_eq hgi_int
    exact hpull.symm.trans
      (hπ.isCoupling.measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp hμi0)
  calc
    ∫ z, z.1 s i * z.2 t j ∂π
        = ∫ z, π[g * f | MeasurableSpace.pi.comap Prod.fst] z ∂π :=
          (integral_condExp measurable_fst.comap_le).symm
    _ = ∫ z, g z * π[f | MeasurableSpace.pi.comap Prod.fst] z ∂π :=
          integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hg_sm
            (hg2.integrable_mul hf2) hf_int)
    _ = ∫ z, g z * π[f | (coordFiltration N (EuclideanSpace ℝ ι) t).comap Prod.fst] z ∂π :=
          integral_congr_ae (by filter_upwards [hdrop] with z hz; rw [hz])
    _ = ∫ z, π[g * π[f | (coordFiltration N (EuclideanSpace ℝ ι) t).comap Prod.fst] |
            (coordFiltration N (EuclideanSpace ℝ ι) t).comap Prod.fst] z ∂π :=
          (integral_condExp (coordFiltration_comap_fst_le t)).symm
    _ = ∫ z, π[g | (coordFiltration N (EuclideanSpace ℝ ι) t).comap Prod.fst] z *
            π[f | (coordFiltration N (EuclideanSpace ℝ ι) t).comap Prod.fst] z ∂π :=
          integral_congr_ae (condExp_mul_of_stronglyMeasurable_right
            stronglyMeasurable_condExp (hg2.integrable_mul (hf2.condExp one_le_two)) hg_int)
    _ = 0 := by
          have h0 : (fun z ↦ π[g | (coordFiltration N (EuclideanSpace ℝ ι) t).comap Prod.fst] z *
              π[f | (coordFiltration N (EuclideanSpace ℝ ι) t).comap Prod.fst] z) =ᵐ[π]
              fun _ ↦ (0 : ℝ) := by
            filter_upwards [hg_cond0] with z hz; simp [hz]
          rw [integral_congr_ae h0, integral_zero]

/-- **General bicausal white-noise off-diagonal cross-moment vanishing**: under ANY (not
necessarily Gaussian) bicausal coupling `π` of two martingale-difference laws `μ, ν` on
`Fin N → EuclideanSpace ℝ ι`, all off-diagonal (`s ≠ t`) cross-second-moment matrices vanish. -/
theorem crossSecondMomentMatrix_eq_zero_of_isBicausal_of_ne {N : ℕ} {ι : Type*} [Fintype ι]
    {π : Measure ((Fin N → EuclideanSpace ℝ ι) × (Fin N → EuclideanSpace ℝ ι))}
    {μ ν : Measure (Fin N → EuclideanSpace ℝ ι)} (hπ : IsBicausalCoupling π μ ν)
    (hμm : ∀ t : Fin N, MemLp (fun x : Fin N → EuclideanSpace ℝ ι ↦ x t) 2 μ)
    (hνm : ∀ t : Fin N, MemLp (fun y : Fin N → EuclideanSpace ℝ ι ↦ y t) 2 ν)
    (hμ0 : ∀ {s t : Fin N}, s < t →
      μ[fun x : Fin N → EuclideanSpace ℝ ι ↦ x t |
        coordFiltration N (EuclideanSpace ℝ ι) s] =ᵐ[μ] 0)
    (hν0 : ∀ {s t : Fin N}, s < t →
      ν[fun y : Fin N → EuclideanSpace ℝ ι ↦ y t |
        coordFiltration N (EuclideanSpace ℝ ι) s] =ᵐ[ν] 0)
    {s t : Fin N} (hst : s ≠ t) :
    crossSecondMomentMatrix π (fun z ↦ z.1 s) (fun z ↦ z.2 t) = 0 := by
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · have hswap := crossSecondMomentMatrix_eq_zero_of_isCausal hπ.2 (hνm t) (hμm s) (hν0 hlt)
    have htr : crossSecondMomentMatrix (π.map Prod.swap) (fun z ↦ z.1 t) (fun z ↦ z.2 s) =
        (crossSecondMomentMatrix π (fun z ↦ z.1 s) (fun z ↦ z.2 t))ᵀ := by
      ext j i
      rw [crossSecondMomentMatrix_apply, Matrix.transpose_apply, crossSecondMomentMatrix_apply,
        integral_map measurable_swap.aemeasurable (by fun_prop)]
      exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
    rw [htr] at hswap
    exact Matrix.transpose_eq_zero.mp hswap
  · exact crossSecondMomentMatrix_eq_zero_of_isCausal hπ.1 (hμm s) (hνm t) (hμ0 hgt)

/-- Under ANY bicausal coupling `π` of `stdGaussianPath N d` with itself, all off-diagonal
(`s ≠ t`) cross-second-moment matrices vanish. -/
theorem crossSecondMomentMatrix_eq_zero_of_isBicausal_stdGaussianPath {N d : ℕ}
    {π : Measure ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))}
    (hπ : IsBicausalCoupling π (stdGaussianPath N d) (stdGaussianPath N d))
    {s t : Fin N} (hst : s ≠ t) :
    crossSecondMomentMatrix π (fun z ↦ z.1 s) (fun z ↦ z.2 t) = 0 :=
  crossSecondMomentMatrix_eq_zero_of_isBicausal_of_ne hπ
    (fun r ↦ IsGaussian.memLp_two_id.comp_measurePreserving
      (measurePreserving_eval_stdGaussianPath N d r))
    (fun r ↦ IsGaussian.memLp_two_id.comp_measurePreserving
      (measurePreserving_eval_stdGaussianPath N d r))
    (fun h ↦ condExp_eval_stdGaussianPath_eq_zero h)
    (fun h ↦ condExp_eval_stdGaussianPath_eq_zero h) hst

open scoped Matrix.Norms.L2Operator in
/-- Under ANY bicausal coupling `π` of `stdGaussianPath N d` with itself, every diagonal
cross-second-moment matrix `E_π[ε_t^X (ε_t^Y)ᵀ]` is an `ℓ²` contraction. -/
theorem l2_opNorm_crossSecondMoment_le_one_of_isBicausal_stdGaussianPath {N d : ℕ}
    {π : Measure ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))}
    (hπ : IsBicausalCoupling π (stdGaussianPath N d) (stdGaussianPath N d)) (t : Fin N) :
    ‖crossSecondMomentMatrix π (fun z ↦ z.1 t) (fun z ↦ z.2 t)‖ ≤ 1 := by
  have h1 : MeasurePreserving (fun z : (Fin N → EuclideanSpace ℝ (Fin d)) ×
      (Fin N → EuclideanSpace ℝ (Fin d)) ↦ z.1 t) π (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (measurePreserving_eval_stdGaussianPath N d t).comp hπ.isCoupling.measurePreserving_fst
  have h2 : MeasurePreserving (fun z : (Fin N → EuclideanSpace ℝ (Fin d)) ×
      (Fin N → EuclideanSpace ℝ (Fin d)) ↦ z.2 t) π (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (measurePreserving_eval_stdGaussianPath N d t).comp hπ.isCoupling.measurePreserving_snd
  let _ : IsProbabilityMeasure π := hπ.isCoupling.isProbabilityMeasure
  exact l2_opNorm_crossSecondMoment_le_one
    (IsGaussian.memLp_two_id.comp_measurePreserving h1)
    (IsGaussian.memLp_two_id.comp_measurePreserving h2)
    (by rw [secondMomentMatrix_eq_one_of_mp_stdGaussian h1, sub_self]; exact Matrix.PosSemidef.zero)
    (by rw [secondMomentMatrix_eq_one_of_mp_stdGaussian h2, sub_self]; exact Matrix.PosSemidef.zero)

open scoped Matrix.Norms.L2Operator in
/-- Swapped diagonal contraction bound: under ANY bicausal coupling `π` of `stdGaussianPath N d`
with itself, `‖E_π[ε_t^Y (ε_t^X)ᵀ]‖ ≤ 1`. -/
theorem l2_opNorm_crossSecondMoment_swap_le_one_of_isBicausal_stdGaussianPath {N d : ℕ}
    {π : Measure ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))}
    (hπ : IsBicausalCoupling π (stdGaussianPath N d) (stdGaussianPath N d)) (t : Fin N) :
    ‖crossSecondMomentMatrix π (fun z ↦ z.2 t) (fun z ↦ z.1 t)‖ ≤ 1 := by
  rw [← crossSecondMomentMatrix_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.l2_opNorm_conjTranspose]
  exact l2_opNorm_crossSecondMoment_le_one_of_isBicausal_stdGaussianPath hπ t

/-- Under ANY bicausal coupling `π` of `stdGaussianPath N d` with itself, the flattened
cross-second-moment matrix `E_π[ε^Y (ε^X)ᵀ]` is `timeBlockDiagonal`. -/
theorem crossSecondMomentMatrix_finProdEquivPath_symm_of_isBicausal_stdGaussianPath {N d : ℕ}
    {π : Measure ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))}
    (hπ : IsBicausalCoupling π (stdGaussianPath N d) (stdGaussianPath N d)) :
    crossSecondMomentMatrix π
        (fun z ↦ (finProdEquivPath N d).symm z.2) (fun z ↦ (finProdEquivPath N d).symm z.1) =
      timeBlockDiagonal fun t ↦ crossSecondMomentMatrix π (fun z ↦ z.2 t) (fun z ↦ z.1 t) := by
  ext ⟨s, i⟩ ⟨t, j⟩
  simp only [crossSecondMomentMatrix_apply, finProdEquivPath_symm_apply, timeBlockDiagonal_apply]
  by_cases hst : s = t
  · subst hst; simp
  · simp only [hst, ↓reduceIte]
    have h0 := crossSecondMomentMatrix_eq_zero_of_isBicausal_stdGaussianPath hπ (Ne.symm hst)
    have hentry := congrFun (congrFun h0 j) i
    simp only [crossSecondMomentMatrix_apply, Matrix.zero_apply] at hentry
    exact (integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)).trans hentry

open scoped Matrix.Norms.Frobenius in
/-- **Exact quadratic cost decomposition under any bicausal white-noise coupling**: for arbitrary
matrices `L, M` on `Fin N × Fin d` and ANY bicausal coupling `π` of `stdGaussianPath N d` with
itself, the squared `L²` distance between `L ε^X` and `M ε^Y` depends only on the diagonal
cross-second-moment blocks `C_t = E_π[ε_t^Y (ε_t^X)ᵀ]`. -/
theorem integral_norm_mulVec_sub_sq_of_isBicausal_stdGaussianPath {N d : ℕ}
    {π : Measure ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))}
    (hπ : IsBicausalCoupling π (stdGaussianPath N d) (stdGaussianPath N d))
    (L M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) :
    ∫ z, ‖L.toEuclideanLin ((finProdEquivPath N d).symm z.1) -
          M.toEuclideanLin ((finProdEquivPath N d).symm z.2)‖ ^ 2 ∂π =
      ‖L‖ ^ 2 + ‖M‖ ^ 2 -
        2 * ∑ t : Fin N,
          (diagBlock (Lᵀ * M) t *
            crossSecondMomentMatrix π (fun z ↦ z.2 t) (fun z ↦ z.1 t)).trace := by
  let _ : IsProbabilityMeasure π := hπ.isCoupling.isProbabilityMeasure
  have hmp_flat : MeasurePreserving (finProdEquivPath N d).symm (stdGaussianPath N d)
      (stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))) :=
    ⟨by fun_prop, map_finProdEquivPath_symm_stdGaussianPath N d⟩
  have h1 : MeasurePreserving (fun z : (Fin N → EuclideanSpace ℝ (Fin d)) ×
      (Fin N → EuclideanSpace ℝ (Fin d)) ↦ (finProdEquivPath N d).symm z.1) π
      (stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))) :=
    hmp_flat.comp hπ.isCoupling.measurePreserving_fst
  have h2 : MeasurePreserving (fun z : (Fin N → EuclideanSpace ℝ (Fin d)) ×
      (Fin N → EuclideanSpace ℝ (Fin d)) ↦ (finProdEquivPath N d).symm z.2) π
      (stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))) :=
    hmp_flat.comp hπ.isCoupling.measurePreserving_snd
  have hm1 : MemLp (fun z : (Fin N → EuclideanSpace ℝ (Fin d)) ×
      (Fin N → EuclideanSpace ℝ (Fin d)) ↦ (finProdEquivPath N d).symm z.1) 2 π :=
    IsGaussian.memLp_two_id.comp_measurePreserving h1
  have hm2 : MemLp (fun z : (Fin N → EuclideanSpace ℝ (Fin d)) ×
      (Fin N → EuclideanSpace ℝ (Fin d)) ↦ (finProdEquivPath N d).symm z.2) 2 π :=
    IsGaussian.memLp_two_id.comp_measurePreserving h2
  rw [integral_norm_mulVec_sub_sq hm1 hm2 L M,
    secondMomentMatrix_eq_one_of_mp_stdGaussian h1,
    secondMomentMatrix_eq_one_of_mp_stdGaussian h2, Matrix.mul_one, Matrix.mul_one,
    ← Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self L,
    ← Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self M,
    crossSecondMomentMatrix_finProdEquivPath_symm_of_isBicausal_stdGaussianPath hπ,
    trace_mul_timeBlockDiagonal]

open scoped Matrix.Norms.Frobenius in
/-- **Universal adapted quadratic lower bound**: for arbitrary matrices `L, M` on `Fin N × Fin d`
and ANY bicausal coupling `π` of `stdGaussianPath N d` with itself,
`‖L‖_F² + ‖M‖_F² - 2 ∑_t ‖(Lᵀ M)_{t,t}‖_* ≤ E_π[‖L ε^X - M ε^Y‖²]`. -/
theorem frobenius_sub_two_sum_nuclearNorm_le_integral_of_isBicausal_stdGaussianPath {N d : ℕ}
    {π : Measure ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))}
    (hπ : IsBicausalCoupling π (stdGaussianPath N d) (stdGaussianPath N d))
    (L M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) :
    ‖L‖ ^ 2 + ‖M‖ ^ 2 - 2 * ∑ t : Fin N, Matrix.nuclearNorm (diagBlock (Lᵀ * M) t) ≤
      ∫ z, ‖L.toEuclideanLin ((finProdEquivPath N d).symm z.1) -
            M.toEuclideanLin ((finProdEquivPath N d).symm z.2)‖ ^ 2 ∂π := by
  rw [integral_norm_mulVec_sub_sq_of_isBicausal_stdGaussianPath hπ L M]
  have hsum : ∑ t : Fin N, (diagBlock (Lᵀ * M) t *
        crossSecondMomentMatrix π (fun z ↦ z.2 t) (fun z ↦ z.1 t)).trace ≤
      ∑ t : Fin N, Matrix.nuclearNorm (diagBlock (Lᵀ * M) t) :=
    Finset.sum_le_sum fun t _ ↦ (le_abs_self _).trans <|
      Matrix.abs_trace_mul_le_nuclearNorm_of_opNorm_le_one
        (l2_opNorm_crossSecondMoment_swap_le_one_of_isBicausal_stdGaussianPath hπ t)
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Equality characterization in the adapted quadratic lower bound**: a bicausal coupling `π` of
`stdGaussianPath N d` attains `‖L‖_F² + ‖M‖_F² - 2 ∑_t ‖(Lᵀ M)_{t,t}‖_*` if and only if every
diagonal cross-second-moment block `E_π[ε_t^Y (ε_t^X)ᵀ]` belongs to
`Matrix.traceMaximizerSet (diagBlock (Lᵀ * M) t)`. -/
theorem frobenius_sub_two_sum_nuclearNorm_eq_integral_iff_of_isBicausal_stdGaussianPath {N d : ℕ}
    {π : Measure ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))}
    (hπ : IsBicausalCoupling π (stdGaussianPath N d) (stdGaussianPath N d))
    (L M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) :
    ∫ z, ‖L.toEuclideanLin ((finProdEquivPath N d).symm z.1) -
          M.toEuclideanLin ((finProdEquivPath N d).symm z.2)‖ ^ 2 ∂π =
        ‖L‖ ^ 2 + ‖M‖ ^ 2 - 2 * ∑ t : Fin N, Matrix.nuclearNorm (diagBlock (Lᵀ * M) t) ↔
      ∀ t : Fin N, crossSecondMomentMatrix π (fun z ↦ z.2 t) (fun z ↦ z.1 t) ∈
        Matrix.traceMaximizerSet (diagBlock (Lᵀ * M) t) := by
  rw [integral_norm_mulVec_sub_sq_of_isBicausal_stdGaussianPath hπ L M]
  have hle (t : Fin N) : (diagBlock (Lᵀ * M) t *
        crossSecondMomentMatrix π (fun z ↦ z.2 t) (fun z ↦ z.1 t)).trace ≤
      Matrix.nuclearNorm (diagBlock (Lᵀ * M) t) :=
    (le_abs_self _).trans <| Matrix.abs_trace_mul_le_nuclearNorm_of_opNorm_le_one
      (l2_opNorm_crossSecondMoment_swap_le_one_of_isBicausal_stdGaussianPath hπ t)
  constructor
  · intro heq t
    refine ⟨l2_opNorm_crossSecondMoment_swap_le_one_of_isBicausal_stdGaussianPath hπ t, ?_⟩
    have hsum_eq : ∑ r : Fin N, (Matrix.nuclearNorm (diagBlock (Lᵀ * M) r) -
        (diagBlock (Lᵀ * M) r *
          crossSecondMomentMatrix π (fun z ↦ z.2 r) (fun z ↦ z.1 r)).trace) = 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    have ht0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sub_nonneg.mpr (hle r)).mp
      hsum_eq t (Finset.mem_univ t)
    linarith
  · intro hmem
    rw [Finset.sum_congr rfl fun t _ ↦ (hmem t).2]

end BicausalCrossMoments

/-! ### 4. Independent Step Couplings and Gaussian Bicausal Characterization -/

section PiCoupling

private lemma condExp_sup_eq_of_indep_sup {Ω : Type*} {m₁ m₂ mH : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hmH : mH ≤ mΩ)
    (hind : Indep (m₁ ⊔ mH) m₂ μ) {h : Ω → ℝ}
    (hh_sm : StronglyMeasurable[mH] h) (hh_int : Integrable h μ) :
    μ[h | m₁ ⊔ m₂] =ᵐ[μ] μ[h | m₁] := by
  let C : Set (Set Ω) := {S | ∃ A B, MeasurableSet[m₁] A ∧ MeasurableSet[m₂] B ∧ S = A ∩ B}
  have hpi : IsPiSystem C := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂,
      by ext ω; simp [and_left_comm, and_assoc]⟩
  have hgen : m₁ ⊔ m₂ = MeasurableSpace.generateFrom C := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro A hA
      exact MeasurableSpace.measurableSet_generateFrom ⟨A, Set.univ, hA, .univ, by simp⟩
    · intro B hB
      exact MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, B, .univ, hB, by simp⟩
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      exact ((le_sup_left : m₁ ≤ m₁ ⊔ m₂) _ hA).inter ((le_sup_right : m₂ ≤ m₁ ⊔ m₂) _ hB)
  set g : Ω → ℝ := μ[h | m₁]
  have hg_int : Integrable g μ := integrable_condExp
  have hset : ∀ S, MeasurableSet[m₁ ⊔ m₂] S → ∫ ω in S, g ω ∂μ = ∫ ω in S, h ω ∂μ := by
    intro S hS
    induction S, hS using MeasurableSpace.induction_on_inter hgen hpi with
    | empty => simp
    | basic S hSC =>
      obtain ⟨A, B, hA, hB, rfl⟩ := hSC
      have hAg_sm : StronglyMeasurable[m₁ ⊔ mH] (A.indicator g) :=
        (stronglyMeasurable_condExp.indicator hA).mono le_sup_left
      have hAh_sm : StronglyMeasurable[m₁ ⊔ mH] (A.indicator h) :=
        (hh_sm.mono le_sup_right).indicator ((le_sup_left : m₁ ≤ m₁ ⊔ mH) _ hA)
      have hB1_sm : StronglyMeasurable[m₂] (B.indicator (fun _ ↦ (1 : ℝ))) :=
        stronglyMeasurable_const.indicator hB
      have hind_g : IndepFun (A.indicator g) (B.indicator (fun _ ↦ (1 : ℝ))) μ :=
        indep_of_indep_of_le_left
          (indep_of_indep_of_le_right hind hB1_sm.measurable.comap_le) hAg_sm.measurable.comap_le
      have hind_h : IndepFun (A.indicator h) (B.indicator (fun _ ↦ (1 : ℝ))) μ :=
        indep_of_indep_of_le_left
          (indep_of_indep_of_le_right hind hB1_sm.measurable.comap_le) hAh_sm.measurable.comap_le
      have hind_eq (f : Ω → ℝ) :
          (A ∩ B).indicator f = A.indicator f * B.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B <;> simp [hωA, hωB]
      have hAm : MeasurableSet[mΩ] A := hm₁ _ hA
      have hBm : MeasurableSet[mΩ] B := hm₂ _ hB
      rw [← integral_indicator (hAm.inter hBm), ← integral_indicator (hAm.inter hBm),
        hind_eq g, hind_eq h,
        hind_g.integral_mul_eq_mul_integral (hAg_sm.mono (sup_le hm₁ hmH)).aestronglyMeasurable
          (hB1_sm.mono hm₂).aestronglyMeasurable,
        hind_h.integral_mul_eq_mul_integral (hAh_sm.mono (sup_le hm₁ hmH)).aestronglyMeasurable
          (hB1_sm.mono hm₂).aestronglyMeasurable,
        integral_indicator hAm, integral_indicator hAm, setIntegral_condExp hm₁ hh_int hA]
    | compl T hT ih =>
      have hTm : MeasurableSet[mΩ] T := (sup_le hm₁ hm₂) _ hT
      have hg_add := integral_add_compl hTm hg_int
      have hh_add := integral_add_compl hTm hh_int
      have htot : ∫ ω, g ω ∂μ = ∫ ω, h ω ∂μ := integral_condExp hm₁
      linarith
    | iUnion f hdisj hf ih =>
      have hfm (n : ℕ) : MeasurableSet[mΩ] (f n) := (sup_le hm₁ hm₂) _ (hf n)
      rw [integral_iUnion hfm hdisj hg_int.integrableOn,
        integral_iUnion hfm hdisj hh_int.integrableOn]
      exact tsum_congr ih
  have hg_aesm : AEStronglyMeasurable[m₁ ⊔ m₂] g μ :=
    (stronglyMeasurable_condExp.mono (le_sup_left : m₁ ≤ m₁ ⊔ m₂)).aestronglyMeasurable
  exact (ae_eq_condExp_of_forall_setIntegral_eq (sup_le hm₁ hm₂) hh_int
    (fun _ _ _ ↦ hg_int.integrableOn) (fun S hS _ ↦ hset S hS) hg_aesm).symm

/-- Independent product coupling on `(Fin N → E) × (Fin N → E)` formed from a family of step
couplings `ρ : Fin N → Measure (E × E)` via `MeasurableEquiv.arrowProdEquivProdArrow`. -/
def piCoupling {N : ℕ} {E : Type*} [MeasurableSpace E] (ρ : Fin N → Measure (E × E)) :
    Measure ((Fin N → E) × (Fin N → E)) :=
  (Measure.pi ρ).map (MeasurableEquiv.arrowProdEquivProdArrow E E (Fin N))

/-- Definitional expansion of `piCoupling`. -/
theorem piCoupling_def {N : ℕ} {E : Type*} [MeasurableSpace E] (ρ : Fin N → Measure (E × E)) :
    piCoupling ρ = (Measure.pi ρ).map (MeasurableEquiv.arrowProdEquivProdArrow E E (Fin N)) := rfl

instance instIsProbabilityMeasurePiCoupling {N : ℕ} {E : Type*} [MeasurableSpace E]
    (ρ : Fin N → Measure (E × E)) [∀ t, IsProbabilityMeasure (ρ t)] :
    IsProbabilityMeasure (piCoupling ρ) := by
  rw [piCoupling_def]; infer_instance

/-- If each `ρ t` couples `μ t` and `ν t`, then `piCoupling ρ` couples `Measure.pi μ` and
`Measure.pi ν`. -/
theorem isCoupling_piCoupling {N : ℕ} {E : Type*} [MeasurableSpace E]
    {ρ : Fin N → Measure (E × E)} {μ ν : Fin N → Measure E}
    [∀ t, IsProbabilityMeasure (μ t)] [∀ t, IsProbabilityMeasure (ν t)]
    (hρ : ∀ t, TauCeti.IsCoupling (ρ t) (μ t) (ν t)) :
    TauCeti.IsCoupling (piCoupling ρ) (Measure.pi μ) (Measure.pi ν) := by
  let _ (t : Fin N) : IsProbabilityMeasure (ρ t) := (hρ t).isProbabilityMeasure
  let _ (t : Fin N) : SigmaFinite ((ρ t).map Prod.fst) := by
    rw [← Measure.fst, (hρ t).fst_eq]; infer_instance
  let _ (t : Fin N) : SigmaFinite ((ρ t).map Prod.snd) := by
    rw [← Measure.snd, (hρ t).snd_eq]; infer_instance
  have he := (MeasurableEquiv.arrowProdEquivProdArrow E E (Fin N)).measurable
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, piCoupling_def, Measure.map_map measurable_fst he]
    change (Measure.pi ρ).map (fun f t ↦ (f t).1) = Measure.pi μ
    rw [Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable)]
    congr 1; funext t; exact (hρ t).fst_eq
  · rw [Measure.snd, piCoupling_def, Measure.map_map measurable_snd he]
    change (Measure.pi ρ).map (fun f t ↦ (f t).2) = Measure.pi ν
    rw [Measure.pi_map_pi (fun _ ↦ measurable_snd.aemeasurable)]
    congr 1; funext t; exact (hρ t).snd_eq

/-- Swapping coordinates commutes with `piCoupling`. -/
theorem piCoupling_map_swap {N : ℕ} {E : Type*} [MeasurableSpace E]
    (ρ : Fin N → Measure (E × E)) [∀ t, IsProbabilityMeasure (ρ t)] :
    (piCoupling ρ).map Prod.swap = piCoupling (fun t ↦ (ρ t).map Prod.swap) := by
  let _ (t : Fin N) : SigmaFinite ((ρ t).map Prod.swap) :=
    (Measure.isFiniteMeasure_map (ρ t) Prod.swap).toSigmaFinite
  have he := (MeasurableEquiv.arrowProdEquivProdArrow E E (Fin N)).measurable
  have hsw : Measurable (fun f : Fin N → E × E ↦ fun t ↦ (f t).swap) :=
    Measurable.of_eval fun t ↦ measurable_swap.comp (measurable_pi_apply t)
  rw [piCoupling_def, piCoupling_def, Measure.map_map measurable_swap he,
    ← Measure.pi_map_pi (fun _ ↦ measurable_swap.aemeasurable), Measure.map_map he hsw]
  rfl

/-- Every independent product of probability step couplings is causal. -/
theorem isCausalCoupling_piCoupling {N : ℕ} {E : Type*} [mE : MeasurableSpace E]
    {ρ : Fin N → Measure (E × E)} {μ ν : Fin N → Measure E}
    [∀ t, IsProbabilityMeasure (μ t)] [∀ t, IsProbabilityMeasure (ν t)]
    (hρ : ∀ t, TauCeti.IsCoupling (ρ t) (μ t) (ν t)) :
    IsCausalCoupling (piCoupling ρ) (Measure.pi μ) (Measure.pi ν) := by
  let _ (t : Fin N) : IsProbabilityMeasure (ρ t) := (hρ t).isProbabilityMeasure
  let e := MeasurableEquiv.arrowProdEquivProdArrow E E (Fin N)
  refine ⟨isCoupling_piCoupling hρ, inferInstance, fun t B hB ↦ ?_⟩
  have hmFull : MeasurableSpace.pi.comap (Prod.fst : (Fin N → E) × (Fin N → E) → _) =
      (coordFiltration N E t).comap Prod.fst ⊔
        ⨆ r ∈ {r : Fin N | ¬ r ≤ t},
          MeasurableSpace.comap (fun z : (Fin N → E) × (Fin N → E) ↦ z.1 r) mE := by
    refine le_antisymm ?_ (sup_le (MeasurableSpace.comap_mono (coordFiltration_le t))
      (iSup₂_le fun r _ ↦ ((measurable_pi_apply r).comp
        (comap_measurable (m := MeasurableSpace.pi) Prod.fst)).comap_le))
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun r ↦ ?_
    by_cases hr : r ≤ t
    · refine le_trans ?_ le_sup_left
      rw [MeasurableSpace.comap_comp]
      exact ((measurable_eval_coordFiltration hr).comp (comap_measurable Prod.fst)).comap_le
    · refine le_trans ?_ le_sup_right
      exact le_iSup₂_of_le r hr (by rw [MeasurableSpace.comap_comp]; rfl)
  have hmFut_le : (⨆ r ∈ {r : Fin N | ¬ r ≤ t},
      MeasurableSpace.comap (fun z : (Fin N → E) × (Fin N → E) ↦ z.1 r) mE) ≤
      (inferInstance : MeasurableSpace ((Fin N → E) × (Fin N → E))) :=
    iSup₂_le fun r _ ↦ ((measurable_pi_apply r).comp measurable_fst).comap_le
  have hind_split : Indep
      (⨆ r ∈ {r : Fin N | r ≤ t},
        MeasurableSpace.comap (fun f : Fin N → E × E ↦ f r) (mE.prod mE))
      (⨆ r ∈ {r : Fin N | ¬ r ≤ t},
        MeasurableSpace.comap (fun f : Fin N → E × E ↦ f r) (mE.prod mE)) (Measure.pi ρ) :=
    indep_iSup_of_disjoint (fun r ↦ (measurable_pi_apply r).comap_le)
      (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id))
      (Set.disjoint_left.2 fun _ hr hnr ↦ hnr hr)
  have hind_pair : Indep
      ((coordFiltration N E t).comap Prod.fst ⊔ (coordFiltration N E t).comap Prod.snd)
      (⨆ r ∈ {r : Fin N | ¬ r ≤ t},
        MeasurableSpace.comap (fun z : (Fin N → E) × (Fin N → E) ↦ z.1 r) mE) (piCoupling ρ) := by
    refine (Indep_iff _ _ (piCoupling ρ)).mpr fun s₁ s₂ hs₁ hs₂ ↦ ?_
    rw [piCoupling_def]
    have hm1 : (coordFiltration N E t).comap Prod.fst ⊔ (coordFiltration N E t).comap Prod.snd ≤
        (inferInstance : MeasurableSpace ((Fin N → E) × (Fin N → E))) :=
      sup_le (coordFiltration_comap_fst_le t) (coordFiltration_comap_snd_le t)
    rw [Measure.map_apply e.measurable ((hm1 _ hs₁).inter (hmFut_le _ hs₂)),
      Measure.map_apply e.measurable (hm1 _ hs₁),
      Measure.map_apply e.measurable (hmFut_le _ hs₂), Set.preimage_inter]
    have hle1 : ((coordFiltration N E t).comap Prod.fst ⊔
          (coordFiltration N E t).comap Prod.snd).comap e ≤
        ⨆ r ∈ {r : Fin N | r ≤ t},
          MeasurableSpace.comap (fun f : Fin N → E × E ↦ f r) (mE.prod mE) := by
      rw [MeasurableSpace.comap_sup]
      refine sup_le ?_ ?_
      · rw [MeasurableSpace.comap_comp, coordFiltration_eq_iSup, MeasurableSpace.comap_iSup]
        refine iSup_le fun r ↦ ?_; rw [MeasurableSpace.comap_iSup]; refine iSup_le fun hr ↦ ?_
        exact le_iSup₂_of_le r hr <| by
          rw [MeasurableSpace.comap_comp]
          exact (measurable_fst.comp (comap_measurable (fun f : Fin N → E × E ↦ f r))).comap_le
      · rw [MeasurableSpace.comap_comp, coordFiltration_eq_iSup, MeasurableSpace.comap_iSup]
        refine iSup_le fun r ↦ ?_; rw [MeasurableSpace.comap_iSup]; refine iSup_le fun hr ↦ ?_
        exact le_iSup₂_of_le r hr <| by
          rw [MeasurableSpace.comap_comp]
          exact (measurable_snd.comp (comap_measurable (fun f : Fin N → E × E ↦ f r))).comap_le
    have hle2 : (⨆ r ∈ {r : Fin N | ¬ r ≤ t},
          MeasurableSpace.comap (fun z : (Fin N → E) × (Fin N → E) ↦ z.1 r) mE).comap e ≤
        ⨆ r ∈ {r : Fin N | ¬ r ≤ t},
          MeasurableSpace.comap (fun f : Fin N → E × E ↦ f r) (mE.prod mE) := by
      rw [MeasurableSpace.comap_iSup]; refine iSup_le fun r ↦ ?_
      rw [MeasurableSpace.comap_iSup]; refine iSup_le fun hr ↦ ?_
      exact le_iSup₂_of_le r hr <| by
        rw [MeasurableSpace.comap_comp]
        exact (measurable_fst.comp (comap_measurable (fun f : Fin N → E × E ↦ f r))).comap_le
    exact (Indep_iff _ _ _).mp hind_split _ _ (hle1 _ ⟨s₁, hs₁, rfl⟩) (hle2 _ ⟨s₂, hs₂, rfl⟩)
  have hBm : MeasurableSet B := coordFiltration_comap_snd_le t _ hB
  rw [hmFull]
  exact condExp_sup_eq_of_indep_sup (coordFiltration_comap_fst_le t) hmFut_le
    (coordFiltration_comap_snd_le t) hind_pair (stronglyMeasurable_const.indicator hB)
    ((integrable_const (1 : ℝ)).indicator hBm)

/-- Every independent product of probability step couplings is bicausal. -/
theorem isBicausalCoupling_piCoupling {N : ℕ} {E : Type*} [MeasurableSpace E]
    {ρ : Fin N → Measure (E × E)} {μ ν : Fin N → Measure E}
    [∀ t, IsProbabilityMeasure (μ t)] [∀ t, IsProbabilityMeasure (ν t)]
    (hρ : ∀ t, TauCeti.IsCoupling (ρ t) (μ t) (ν t)) :
    IsBicausalCoupling (piCoupling ρ) (Measure.pi μ) (Measure.pi ν) := by
  let _ (t : Fin N) : IsProbabilityMeasure (ρ t) := (hρ t).isProbabilityMeasure
  exact ⟨isCausalCoupling_piCoupling hρ, by
    rw [piCoupling_map_swap]
    exact isCausalCoupling_piCoupling fun t ↦ (hρ t).swap⟩

end PiCoupling

section GaussianBicausalCoupling

/-- Product Gaussian bicausal white-noise coupling on
`(Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))` whose `t`-th step has
cross-covariance block `P t` (`E[ε_t^X (ε_t^Y)ᵀ] = P t`, `E[ε_t^Y (ε_t^X)ᵀ] = (P t)ᵀ`). -/
def gaussianBicausalCoupling {N d : ℕ} (P : Fin N → Matrix (Fin d) (Fin d) ℝ) :
    Measure ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :=
  piCoupling fun t : Fin N ↦ gaussianWhiteNoisePair (P t)

/-- Definitional expansion of `gaussianBicausalCoupling`. -/
theorem gaussianBicausalCoupling_def {N d : ℕ} (P : Fin N → Matrix (Fin d) (Fin d) ℝ) :
    gaussianBicausalCoupling P = piCoupling fun t : Fin N ↦ gaussianWhiteNoisePair (P t) := rfl

instance instIsProbabilityMeasureGaussianBicausalCoupling {N d : ℕ}
    (P : Fin N → Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (gaussianBicausalCoupling P) := by
  rw [gaussianBicausalCoupling_def]; infer_instance

instance instIsGaussianGaussianBicausalCoupling {N d : ℕ}
    (P : Fin N → Matrix (Fin d) (Fin d) ℝ) : IsGaussian (gaussianBicausalCoupling P) := by
  let eCLM : (Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun f ↦ (fun t ↦ (f t).1, fun t ↦ (f t).2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := by fun_prop }
  have hpi : IsGaussian (Measure.pi fun t : Fin N ↦ gaussianWhiteNoisePair (P t)) := isGaussian_pi
  have hmap : gaussianBicausalCoupling P =
      (Measure.pi fun t : Fin N ↦ gaussianWhiteNoisePair (P t)).map eCLM := rfl
  rw [hmap]; infer_instance

open scoped Matrix.Norms.L2Operator in
/-- When every block `P t` is an `ℓ²` contraction, `gaussianBicausalCoupling P` is a bicausal
coupling of `stdGaussianPath N d` with itself. -/
theorem isBicausalCoupling_gaussianBicausalCoupling {N d : ℕ}
    {P : Fin N → Matrix (Fin d) (Fin d) ℝ} (hP : ∀ t : Fin N, ‖P t‖ ≤ 1) :
    IsBicausalCoupling (gaussianBicausalCoupling P) (stdGaussianPath N d) (stdGaussianPath N d) :=
  isBicausalCoupling_piCoupling fun t ↦ isCoupling_gaussianWhiteNoisePair (hP t)

open scoped Matrix.Norms.L2Operator in
/-- At the same time step `t`, `E[ε_t^X (ε_t^Y)ᵀ] = P t` under `gaussianBicausalCoupling P`. -/
theorem crossSecondMomentMatrix_gaussianBicausalCoupling_same {N d : ℕ}
    {P : Fin N → Matrix (Fin d) (Fin d) ℝ} (hP : ∀ t : Fin N, ‖P t‖ ≤ 1) (t : Fin N) :
    crossSecondMomentMatrix (gaussianBicausalCoupling P) (fun z ↦ z.1 t) (fun z ↦ z.2 t) = P t := by
  ext i j
  rw [crossSecondMomentMatrix_apply, gaussianBicausalCoupling_def, piCoupling_def,
    integral_map (MeasurableEquiv.arrowProdEquivProdArrow _ _ _).measurable.aemeasurable
      (by fun_prop)]
  have hm := (integral_map (measurable_pi_apply t).aemeasurable (f := fun w :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ w.1 i * w.2 j) (by fun_prop)
      (μ := Measure.pi fun r ↦ gaussianWhiteNoisePair (P r))).symm
  rw [(measurePreserving_eval (fun r ↦ gaussianWhiteNoisePair (P r)) t).map_eq] at hm
  exact hm.trans (congrFun (congrFun (crossSecondMomentMatrix_gaussianWhiteNoisePair (hP t)) i) j)

open scoped Matrix.Norms.L2Operator in
/-- Swapped diagonal cross-second-moment under `gaussianBicausalCoupling P`:
`E[ε_t^Y (ε_t^X)ᵀ] = (P t)ᵀ`. -/
theorem crossSecondMomentMatrix_gaussianBicausalCoupling_swap {N d : ℕ}
    {P : Fin N → Matrix (Fin d) (Fin d) ℝ} (hP : ∀ t : Fin N, ‖P t‖ ≤ 1) (t : Fin N) :
    crossSecondMomentMatrix (gaussianBicausalCoupling P) (fun z ↦ z.2 t) (fun z ↦ z.1 t) =
      (P t)ᵀ := by
  rw [← crossSecondMomentMatrix_transpose,
    crossSecondMomentMatrix_gaussianBicausalCoupling_same hP t]

open scoped Matrix.Norms.L2Operator in
/-- Off-diagonal (`s ≠ t`) cross-second-moments vanish under `gaussianBicausalCoupling P`. -/
theorem crossSecondMomentMatrix_gaussianBicausalCoupling_ne {N d : ℕ}
    {P : Fin N → Matrix (Fin d) (Fin d) ℝ} (hP : ∀ t : Fin N, ‖P t‖ ≤ 1)
    {s t : Fin N} (hst : s ≠ t) :
    crossSecondMomentMatrix (gaussianBicausalCoupling P) (fun z ↦ z.1 s) (fun z ↦ z.2 t) = 0 :=
  crossSecondMomentMatrix_eq_zero_of_isBicausal_stdGaussianPath
    (isBicausalCoupling_gaussianBicausalCoupling hP) hst

private lemma integral_eval_coord_stdGaussianPath {N d : ℕ} (t : Fin N) (i : Fin d) :
    ∫ x : Fin N → EuclideanSpace ℝ (Fin d), x t i ∂stdGaussianPath N d = 0 := by
  have hm := (integral_map (measurable_pi_apply t).aemeasurable
    (f := fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
    (μ := stdGaussianPath N d)).symm
  rw [(measurePreserving_eval_stdGaussianPath N d t).map_eq] at hm
  exact hm.trans <| by
    simpa only [EuclideanSpace.coe_proj] using
      integral_strongDual_stdGaussian (EuclideanSpace.proj (𝕜 := ℝ) i)

private lemma integral_coord_map_pair_symm_eq_zero {N d : ℕ}
    {ρ : Measure ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))}
    (hc : TauCeti.IsCoupling ρ (stdGaussianPath N d) (stdGaussianPath N d))
    (a : (Fin N × Fin d) ⊕ (Fin N × Fin d)) :
    ∫ x, x a ∂(ρ.map (pairFinProdEquivPath N d).symm) = 0 := by
  rw [integral_map (by fun_prop) (by fun_prop)]
  rcases a with ⟨t, i⟩ | ⟨t, i⟩
  · simp only [pairFinProdEquivPath_symm_apply_inl]
    rw [hc.integral_comp_fst (f := fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ x t i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_apply t)).aestronglyMeasurable]
    exact integral_eval_coord_stdGaussianPath t i
  · simp only [pairFinProdEquivPath_symm_apply_inr]
    rw [hc.integral_comp_snd (f := fun y : Fin N → EuclideanSpace ℝ (Fin d) ↦ y t i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_apply t)).aestronglyMeasurable]
    exact integral_eval_coord_stdGaussianPath t i

private lemma eq_map_multivariateGaussian_of_isBicausal_isGaussian {N d : ℕ}
    {π : Measure ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))}
    (hbc : IsBicausalCoupling π (stdGaussianPath N d) (stdGaussianPath N d)) [IsGaussian π] :
    π = (multivariateGaussian (0 : EuclideanSpace ℝ ((Fin N × Fin d) ⊕ (Fin N × Fin d)))
      (Matrix.fromBlocks (1 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)
        (timeBlockDiagonal fun t ↦ crossSecondMomentMatrix π (fun z ↦ z.1 t) (fun z ↦ z.2 t))
        (timeBlockDiagonal fun t ↦ crossSecondMomentMatrix π (fun z ↦ z.1 t) (fun z ↦ z.2 t))ᵀ
        (1 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ))).map (pairFinProdEquivPath N d) := by
  let P : Fin N → Matrix (Fin d) (Fin d) ℝ :=
    fun t ↦ crossSecondMomentMatrix π (fun z ↦ z.1 t) (fun z ↦ z.2 t)
  have hpsd := (posSemidef_fromBlocks_timeBlockDiagonal_iff P).mpr
    (l2_opNorm_crossSecondMoment_le_one_of_isBicausal_stdGaussianPath hbc)
  let e := pairFinProdEquivPath N d
  let S := Matrix.fromBlocks (1 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)
    (timeBlockDiagonal P) (timeBlockDiagonal P)ᵀ (1 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)
  have hflat : π.map e.symm = multivariateGaussian 0 S := by
    let _ : IsGaussian (π.map e.symm) := by
      change IsGaussian (π.map e.symm.toContinuousLinearMap); infer_instance
    refine eq_of_isGaussian_euclidean_moments
      (integral_coord_map_pair_symm_eq_zero hbc.isCoupling) (fun a ↦ by simp) fun a b ↦ ?_
    have hm_rhs : ∫ x, x a * x b ∂multivariateGaussian 0 S = S a b := by
      have hcov := covariance_eval_multivariateGaussian (μ := 0) hpsd a b
      have hmem (c : (Fin N × Fin d) ⊕ (Fin N × Fin d)) :
          MemLp (fun x : EuclideanSpace ℝ ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ↦ x c) 2
            (multivariateGaussian 0 S) := by
        simpa only [EuclideanSpace.coe_proj] using
          IsGaussian.memLp_dual (multivariateGaussian 0 S) (EuclideanSpace.proj (𝕜 := ℝ) c) 2
            (by simp)
      have h0 (c : (Fin N × Fin d) ⊕ (Fin N × Fin d)) :
          ∫ x, x c ∂multivariateGaussian 0 S = 0 := by simp
      rw [covariance_eq_sub (hmem a) (hmem b)] at hcov
      simpa only [Pi.mul_apply, h0, mul_zero, sub_zero] using hcov
    rw [hm_rhs, integral_map (by fun_prop) (by fun_prop)]
    rcases a with ⟨s, i⟩ | ⟨s, i⟩ <;> rcases b with ⟨t, j⟩ | ⟨t, j⟩
    · simp only [e, pairFinProdEquivPath_symm_apply_inl, S, Matrix.fromBlocks_apply₁₁]
      rw [hbc.isCoupling.integral_comp_fst
        (f := fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ x s i * x t j) (by fun_prop)]
      exact congrFun (congrFun (secondMomentMatrix_finProdEquivPath_symm_stdGaussianPath N d)
        (s, i)) (t, j)
    · simp only [e, pairFinProdEquivPath_symm_apply_inl, pairFinProdEquivPath_symm_apply_inr, S,
        Matrix.fromBlocks_apply₁₂, timeBlockDiagonal_apply]
      change crossSecondMomentMatrix π (fun z ↦ z.1 s) (fun z ↦ z.2 t) i j =
        if s = t then P s i j else 0
      by_cases hst : s = t
      · subst hst; simp [P]
      · rw [crossSecondMomentMatrix_eq_zero_of_isBicausal_stdGaussianPath hbc hst]; simp [hst]
    · simp only [e, pairFinProdEquivPath_symm_apply_inr, pairFinProdEquivPath_symm_apply_inl, S,
        Matrix.fromBlocks_apply₂₁, timeBlockDiagonal_transpose, timeBlockDiagonal_apply,
        Matrix.transpose_apply]
      change crossSecondMomentMatrix π (fun z ↦ z.2 s) (fun z ↦ z.1 t) i j =
        if s = t then P s j i else 0
      rw [← crossSecondMomentMatrix_transpose, Matrix.transpose_apply]
      by_cases hst : s = t
      · subst hst; simp [P]
      · rw [crossSecondMomentMatrix_eq_zero_of_isBicausal_stdGaussianPath hbc (Ne.symm hst)]
        simp [hst]
    · simp only [e, pairFinProdEquivPath_symm_apply_inr, S, Matrix.fromBlocks_apply₂₂]
      rw [hbc.isCoupling.integral_comp_snd
        (f := fun y : Fin N → EuclideanSpace ℝ (Fin d) ↦ y s i * y t j) (by fun_prop)]
      exact congrFun (congrFun (secondMomentMatrix_finProdEquivPath_symm_stdGaussianPath N d)
        (s, i)) (t, j)
  have hback := congrArg (Measure.map e) hflat
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at hback
  simpa only [show ((e : _ → _) ∘ e.symm) = id from funext fun _ ↦ e.apply_symm_apply _,
    Measure.map_id] using hback

open scoped Matrix.Norms.L2Operator in
/-- Flat multivariate Gaussian representation: when `∀ t, ‖P t‖ ≤ 1`,
`gaussianBicausalCoupling P` is the pushforward of `N(0, fromBlocks 1 (timeBlockDiagonal P) _ 1)`
along `pairFinProdEquivPath N d`. -/
theorem gaussianBicausalCoupling_eq_map_multivariateGaussian {N d : ℕ}
    {P : Fin N → Matrix (Fin d) (Fin d) ℝ} (hP : ∀ t : Fin N, ‖P t‖ ≤ 1) :
    gaussianBicausalCoupling P =
      (multivariateGaussian (0 : EuclideanSpace ℝ ((Fin N × Fin d) ⊕ (Fin N × Fin d)))
        (Matrix.fromBlocks (1 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)
          (timeBlockDiagonal P) (timeBlockDiagonal P)ᵀ
          (1 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ))).map (pairFinProdEquivPath N d) := by
  have h := eq_map_multivariateGaussian_of_isBicausal_isGaussian
    (isBicausalCoupling_gaussianBicausalCoupling hP)
  have hcm : (fun t ↦ crossSecondMomentMatrix (gaussianBicausalCoupling P)
      (fun z ↦ z.1 t) (fun z ↦ z.2 t)) = P :=
    funext fun t ↦ crossSecondMomentMatrix_gaussianBicausalCoupling_same hP t
  rwa [hcm] at h

open scoped Matrix.Norms.Frobenius in
/-- **Exact quadratic transport cost under `gaussianBicausalCoupling P`** (note the `(P t)ᵀ`
transpose convention):
`E[‖L ε^X - M ε^Y‖²] = ‖L‖_F² + ‖M‖_F² - 2 ∑_t tr((Lᵀ M)_{t,t} (P t)ᵀ)`. -/
theorem integral_norm_mulVec_sub_sq_gaussianBicausalCoupling {N d : ℕ}
    (L M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)
    {P : Fin N → Matrix (Fin d) (Fin d) ℝ}
    (hP : ∀ t : Fin N,
      @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm (P t) ≤ 1) :
    ∫ z, ‖L.toEuclideanLin ((finProdEquivPath N d).symm z.1) -
          M.toEuclideanLin ((finProdEquivPath N d).symm z.2)‖ ^ 2 ∂(gaussianBicausalCoupling P) =
      ‖L‖ ^ 2 + ‖M‖ ^ 2 - 2 * ∑ t : Fin N, (diagBlock (Lᵀ * M) t * (P t)ᵀ).trace := by
  rw [integral_norm_mulVec_sub_sq_of_isBicausal_stdGaussianPath
    (isBicausalCoupling_gaussianBicausalCoupling hP) L M]
  congr 2; exact Finset.sum_congr rfl fun t _ ↦ by
    rw [crossSecondMomentMatrix_gaussianBicausalCoupling_swap hP t]

open scoped Matrix.Norms.Frobenius in
/-- **Existence of an orthogonal block-diagonal Gaussian bicausal optimizer**: for any matrices
`L, M` on `Fin N × Fin d`, there exists a family `P` of orthogonal `d × d` matrices attaining
`‖L‖_F² + ‖M‖_F² - 2 ∑_t ‖(Lᵀ M)_{t,t}‖_*`. -/
theorem exists_orthogonal_gaussianBicausalCoupling_attaining_nuclearNorm {N d : ℕ}
    (L M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) :
    ∃ P : Fin N → Matrix (Fin d) (Fin d) ℝ,
      (∀ t : Fin N, (P t)ᵀ * P t = 1) ∧
      (∀ t : Fin N, @Norm.norm (Matrix (Fin d) (Fin d) ℝ)
        Matrix.instL2OpNormedAddCommGroup.toNorm (P t) ≤ 1) ∧
      IsBicausalCoupling (gaussianBicausalCoupling P)
        (stdGaussianPath N d) (stdGaussianPath N d) ∧
      ∫ z, ‖L.toEuclideanLin ((finProdEquivPath N d).symm z.1) -
            M.toEuclideanLin ((finProdEquivPath N d).symm z.2)‖ ^ 2
          ∂(gaussianBicausalCoupling P) =
        ‖L‖ ^ 2 + ‖M‖ ^ 2 - 2 * ∑ t : Fin N, Matrix.nuclearNorm (diagBlock (Lᵀ * M) t) := by
  choose Q hQ_orth hQ_mem using fun t : Fin N ↦
    Matrix.exists_orthogonal_mem_traceMaximizerSet (diagBlock (Lᵀ * M) t)
  let P : Fin N → Matrix (Fin d) (Fin d) ℝ := fun t ↦ (Q t)ᵀ
  have hP_orth (t : Fin N) : (P t)ᵀ * P t = 1 := by
    simpa only [P, Matrix.transpose_transpose] using mul_eq_one_comm.mp (hQ_orth t)
  have hP_norm (t : Fin N) :
      @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm (P t) ≤ 1 := by
    open scoped Matrix.Norms.L2Operator in
    rw [← Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, hP_orth t, sub_self]
    exact Matrix.PosSemidef.zero
  refine ⟨P, hP_orth, hP_norm, isBicausalCoupling_gaussianBicausalCoupling hP_norm, ?_⟩
  rw [integral_norm_mulVec_sub_sq_gaussianBicausalCoupling L M hP_norm]
  congr 2; exact Finset.sum_congr rfl fun t _ ↦ by
    simp only [P, Matrix.transpose_transpose]; exact (hQ_mem t).2

open scoped Matrix.Norms.L2Operator in
/-- **Characterization of jointly Gaussian bicausal white-noise couplings**: a measure `π` on
`(Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))` is simultaneously a
bicausal coupling of `stdGaussianPath N d` with itself and jointly Gaussian if and only if
`π = gaussianBicausalCoupling P` for a family of `ℓ²` contractions
`P : Fin N → Matrix (Fin d) (Fin d) ℝ`. -/
theorem isBicausalCoupling_and_isGaussian_iff {N d : ℕ}
    {π : Measure ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))} :
    (IsBicausalCoupling π (stdGaussianPath N d) (stdGaussianPath N d) ∧ IsGaussian π) ↔
      ∃ P : Fin N → Matrix (Fin d) (Fin d) ℝ,
        (∀ t : Fin N, ‖P t‖ ≤ 1) ∧ π = gaussianBicausalCoupling P := by
  constructor
  · rintro ⟨hbc, hgauss⟩
    let _ : IsGaussian π := hgauss
    let P : Fin N → Matrix (Fin d) (Fin d) ℝ :=
      fun t ↦ crossSecondMomentMatrix π (fun z ↦ z.1 t) (fun z ↦ z.2 t)
    have hP : ∀ t : Fin N, ‖P t‖ ≤ 1 :=
      l2_opNorm_crossSecondMoment_le_one_of_isBicausal_stdGaussianPath hbc
    exact ⟨P, hP, (eq_map_multivariateGaussian_of_isBicausal_isGaussian hbc).trans
      (gaussianBicausalCoupling_eq_map_multivariateGaussian hP).symm⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨isBicausalCoupling_gaussianBicausalCoupling hP, inferInstance⟩

end GaussianBicausalCoupling

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Synchronous coupling witness (`P t = 1`)**: `gaussianBicausalCoupling (fun _ ↦ 1)` coincides
with the diagonal coupling `(stdGaussianPath N d).diagonalCoupling`. -/
theorem gaussianBicausalCoupling_one_eq_diagonalCoupling (N d : ℕ) :
    gaussianBicausalCoupling (fun _ : Fin N ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (stdGaussianPath N d).diagonalCoupling := by
  have hstep : gaussianWhiteNoisePair (1 : Matrix (Fin d) (Fin d) ℝ) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).diagonalCoupling := by
    have h := map_pair_orthogonal_stdGaussian_eq_gaussianWhiteNoisePair
      (Q := (1 : Matrix (Fin d) (Fin d) ℝ)) (by simp)
    rw [Matrix.transpose_one] at h
    rw [← h, ← (stdGaussian (EuclideanSpace ℝ (Fin d))).measurePreserving_diagonal.map_eq]
    congr 1; funext x
    exact Prod.ext rfl (by ext i; simp [Matrix.toEuclideanLin])
  rw [gaussianBicausalCoupling_def, piCoupling_def]
  simp_rw [hstep, ← (stdGaussian (EuclideanSpace ℝ (Fin d))).measurePreserving_diagonal.map_eq]
  rw [← (stdGaussianPath N d).measurePreserving_diagonal.map_eq, stdGaussianPath_def]
  have hd : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, x)) :=
    measurable_id.prodMk measurable_id
  have hdiag_pi : Measurable (fun f : Fin N → EuclideanSpace ℝ (Fin d) ↦ fun t ↦ (f t, f t)) :=
    Measurable.of_eval fun t ↦ hd.comp (measurable_pi_apply t)
  let _ : SigmaFinite ((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun x ↦ (x, x)) :=
    (Measure.isFiniteMeasure_map _ _).toSigmaFinite
  rw [← Measure.pi_map_pi (fun _ ↦ hd.aemeasurable),
    Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow _ _ _).measurable hdiag_pi]
  rfl

/-- **Independent coupling witness (`P t = 0`)**: `gaussianBicausalCoupling (fun _ ↦ 0)` coincides
with the product measure `(stdGaussianPath N d).prod (stdGaussianPath N d)`. -/
theorem gaussianBicausalCoupling_zero_eq_prod (N d : ℕ) :
    gaussianBicausalCoupling (fun _ : Fin N ↦ (0 : Matrix (Fin d) (Fin d) ℝ)) =
      (stdGaussianPath N d).prod (stdGaussianPath N d) := by
  obtain ⟨P, hP, heq⟩ := isBicausalCoupling_and_isGaussian_iff.mp
    ⟨IsBicausalCoupling.prod (stdGaussianPath N d) (stdGaussianPath N d), inferInstance⟩
  have hP0 : P = fun _ : Fin N ↦ (0 : Matrix (Fin d) (Fin d) ℝ) := by
    funext t; ext i j
    have hcm := congrFun (congrFun
      (crossSecondMomentMatrix_gaussianBicausalCoupling_same hP t) i) j
    rw [← heq, crossSecondMomentMatrix_apply] at hcm
    have hprod := integral_prod_mul (μ := stdGaussianPath N d) (ν := stdGaussianPath N d)
      (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ x t i)
      (fun y : Fin N → EuclideanSpace ℝ (Fin d) ↦ y t j)
    rw [integral_eval_coord_stdGaussianPath t i, zero_mul] at hprod
    exact (hcm.symm.trans hprod)
  rw [heq, hP0]

/-- Explicit non-block-diagonal orthogonal swap Gaussian coupling on `N = 2, d = 1`: pairs
`ε = (ε₀, ε₁)` with `(ε₁, ε₀)`. -/
def twoStepSwapGaussianCoupling :
    Measure ((Fin 2 → EuclideanSpace ℝ (Fin 1)) × (Fin 2 → EuclideanSpace ℝ (Fin 1))) :=
  (stdGaussianPath 2 1).map fun x ↦ (x, fun t ↦ x (Fin.rev t))

/-- Definitional expansion of `twoStepSwapGaussianCoupling`. -/
theorem twoStepSwapGaussianCoupling_def :
    twoStepSwapGaussianCoupling =
      (stdGaussianPath 2 1).map fun x ↦ (x, fun t ↦ x (Fin.rev t)) := rfl

instance instIsProbabilityMeasureTwoStepSwapGaussianCoupling :
    IsProbabilityMeasure twoStepSwapGaussianCoupling := by
  rw [twoStepSwapGaussianCoupling_def]; infer_instance

/-- `twoStepSwapGaussianCoupling` is a valid classical coupling of `stdGaussianPath 2 1` with
itself. -/
theorem isCoupling_twoStepSwapGaussianCoupling :
    TauCeti.IsCoupling twoStepSwapGaussianCoupling (stdGaussianPath 2 1) (stdGaussianPath 2 1) := by
  have hm : Measurable (fun x : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦ (x, fun t ↦ x (Fin.rev t))) :=
    measurable_id.prodMk (Measurable.of_eval fun t ↦ measurable_pi_apply (Fin.rev t))
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, twoStepSwapGaussianCoupling_def, Measure.map_map measurable_fst hm]
    exact Measure.map_id
  · rw [Measure.snd, twoStepSwapGaussianCoupling_def, Measure.map_map measurable_snd hm,
      stdGaussianPath_def]
    have hrev := (measurePreserving_piCongrLeft
      (fun _ : Fin 2 ↦ stdGaussian (EuclideanSpace ℝ (Fin 1))) Fin.revPerm).map_eq
    convert hrev using 2
    funext x t; fin_cases t <;> rfl

/-- `twoStepSwapGaussianCoupling` is jointly Gaussian. -/
instance instIsGaussianTwoStepSwapGaussianCoupling : IsGaussian twoStepSwapGaussianCoupling := by
  let L : (Fin 2 → EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (Fin 2 → EuclideanSpace ℝ (Fin 1)) × (Fin 2 → EuclideanSpace ℝ (Fin 1)) :=
    { toFun := fun x ↦ (x, fun t ↦ x (Fin.rev t))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := by fun_prop }
  change IsGaussian ((stdGaussianPath 2 1).map L)
  infer_instance

/-- **Sharpness of block-diagonality**: `twoStepSwapGaussianCoupling` is a jointly Gaussian
coupling of `stdGaussianPath 2 1` with itself, yet it is NOT causal. -/
theorem not_isCausalCoupling_twoStepSwapGaussianCoupling :
    ¬ IsCausalCoupling twoStepSwapGaussianCoupling (stdGaussianPath 2 1) (stdGaussianPath 2 1) := by
  intro hc
  have hzero := crossSecondMomentMatrix_eq_zero_of_isCausal hc (s := 1) (t := 0)
    (IsGaussian.memLp_two_id.comp_measurePreserving (measurePreserving_eval_stdGaussianPath 2 1 1))
    (IsGaussian.memLp_two_id.comp_measurePreserving (measurePreserving_eval_stdGaussianPath 2 1 0))
    (condExp_eval_stdGaussianPath_eq_zero (by decide : (0 : Fin 2) < 1))
  have h00 := congrFun (congrFun hzero 0) 0
  rw [crossSecondMomentMatrix_apply, Matrix.zero_apply, twoStepSwapGaussianCoupling_def,
    integral_map (by fun_prop) (by fun_prop)] at h00
  have hval : ∫ x : Fin 2 → EuclideanSpace ℝ (Fin 1), x 1 0 * x (Fin.rev 0) 0
      ∂stdGaussianPath 2 1 = 1 := by
    have hrev0 : Fin.rev (0 : Fin 2) = 1 := by decide
    rw [hrev0]
    exact congrFun (congrFun (secondMomentMatrix_eval_stdGaussianPath 2 1 1) 0) 0
  linarith

/-- `twoStepSwapGaussianCoupling` is NOT bicausal. -/
theorem not_isBicausalCoupling_twoStepSwapGaussianCoupling :
    ¬ IsBicausalCoupling twoStepSwapGaussianCoupling
        (stdGaussianPath 2 1) (stdGaussianPath 2 1) :=
  fun h ↦ not_isCausalCoupling_twoStepSwapGaussianCoupling h.1

end Witnesses

end MeasureTheory
