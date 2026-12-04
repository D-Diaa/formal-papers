module

public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Cholesky
public import TauCeti.Probability.Distributions.LKJ.Basic
public import PaperLib.MeasureTheory.Group.CompactConvolution.Convolution
public import Mathlib.LinearAlgebra.Matrix.Permutation

import PaperLib.MeasureTheory.Group.CompactConvolution.Basic
import PaperLib.MeasureTheory.Group.CompactConvolution.WendelKawadaIto
import PaperLib.Analysis.Matrix.Cholesky
import TauCeti.Analysis.Matrix.PartialCorrelation.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
import TauCeti.LinearAlgebra.Matrix.Cholesky.Coordinates
import TauCeti.LinearAlgebra.Matrix.Cholesky.Jacobian
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Correlation
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Lebesgue
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.LKJ.Cholesky.Basic
import TauCeti.Probability.Distributions.LKJ.CoordinateIntegral
import TauCeti.Probability.Distributions.LKJ.Normalizer
import TauCeti.Probability.Distributions.LKJ.PartialCorrelation
import TauCeti.Probability.Distributions.LKJ.Symmetry
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Cholesky Jacobians, LKJ Partial-Correlation Factorization, and Compact-Group Haar Convolution

This module bridges the Cholesky parametrization of symmetric positive-definite matrices, the
Lewandowski–Kurowicka–Joe (LKJ) correlation-matrix distribution in partial-correlation
coordinates, and the convolution monoid `MeasureTheory.RegularProbabilityMeasure G` on compact
Hausdorff topological groups.

## Main declarations

* `Probability.DirichletCholeskyInterop.choleskyJacobianReal` and
  `Probability.DirichletCholeskyInterop.choleskyGram_jacobian_prodDiagPow`: exact Cholesky
  Jacobian determinant `2 ^ p * ∏ i : Fin p, x ⟨(i, i), le_rfl⟩ ^ (p - i.1)`, scaling
  homogeneity, Gram determinant formula, bijection onto positive-definite matrices, and pushforward
  measure identity against `TauCeti.symmetricLebesgue`.
* `Probability.DirichletCholeskyInterop.partialCorrDetFactor` and
  `Probability.DirichletCholeskyInterop.lkjCorrelationDensity_choleskyFactorization`: onion /
  partial-correlation determinant factorization `∏ ij, (1 - z ij ^ 2)`, exact LKJ density
  representation, normalization integrals, and symmetric-Beta product identification.
* `Probability.DirichletCholeskyInterop.charFourier`,
  `Probability.DirichletCholeskyInterop.matrixFourier`,
  `Probability.DirichletCholeskyInterop.diracHom`, and
  `Probability.DirichletCholeskyInterop.regularProbMeasure_haarIdempotent_bridge`: Fourier-analytic
  and idempotent-measure bridge on compact Hausdorff topological groups (associativity, Haar
  absorption and idempotence, Kawada–Ito uniqueness, multiplicative character/matrix Fourier
  transforms, and orthogonality of non-trivial characters).
* Concrete non-vacuity witnesses: an explicit `2 × 2` Cholesky/correlation configuration with
  off-diagonal `1 / 2` and a compact finite-group bridge between the Haar idempotent on
  `Equiv.Perm (Fin p)` and permutation congruence invariance of `TauCeti.Probability.lkjMeasure`.

## References

* D. Lewandowski, D. Kurowicka, H. Joe, *Generating random correlation matrices based on vines
  and extended onion method*, J. Multivariate Anal. 100 (2009), 1989–2001.
* Y. Kawada and K. Itô, *On the probability distribution on a compact group. I*, Proc.
  Phys.-Math. Soc. Japan (3) 22 (1940), 977–998.
* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Probability

namespace DirichletCholeskyInterop

/-! ### 1. Cholesky-to-SPD Gram Parametrization & Exact Jacobian Bridge -/

section CholeskyJacobian

/-- The real-valued Jacobian factor `2 ^ p * ∏ i : Fin p, x ⟨(i, i), le_rfl⟩ ^ (p - i.1)` of
the Cholesky Gram map `L ↦ L * Lᵀ` on lower-triangular coordinates. -/
@[expose] def choleskyJacobianReal (p : ℕ) (x : TauCeti.lowerTriangle p → ℝ) : ℝ :=
  2 ^ p * ∏ i : Fin p, x ⟨(i, i), le_rfl⟩ ^ (p - i.1)

/-- Definitional unfolding of `choleskyJacobianReal`. -/
@[simp]
theorem choleskyJacobianReal_def (p : ℕ) (x : TauCeti.lowerTriangle p → ℝ) :
    choleskyJacobianReal p x = 2 ^ p * ∏ i : Fin p, x ⟨(i, i), le_rfl⟩ ^ (p - i.1) := rfl

/-- On the positive-diagonal region, `choleskyJacobianReal p x` is strictly positive. -/
theorem choleskyJacobianReal_pos {p : ℕ} {x : TauCeti.lowerTriangle p → ℝ}
    (hx : x ∈ TauCeti.posDiagLowerRegion p) : 0 < choleskyJacobianReal p x := by
  rw [choleskyJacobianReal_def]
  exact mul_pos (by positivity)
    (Finset.prod_pos fun i _ ↦ pow_pos ((TauCeti.mem_posDiagLowerRegion _).mp hx i) _)

/-- The `ℝ≥0∞`-valued Cholesky Jacobian density equals `ENNReal.ofReal` of
`choleskyJacobianReal`. -/
@[simp]
theorem choleskyJacobianDensity_eq_ofReal (p : ℕ) (x : TauCeti.lowerTriangle p → ℝ) :
    TauCeti.choleskyJacobianDensity p x = ENNReal.ofReal (choleskyJacobianReal p x) :=
  TauCeti.choleskyJacobianDensity_def p x

private lemma sum_sub_fin_eq (p : ℕ) :
    ∑ i : Fin p, (p - i.1) = p * (p + 1) / 2 := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ]
    rw [ih]
    have hmul : (n + 1) * (n + 1 + 1) = 2 * (n + 1) + n * (n + 1) := by ring
    omega

/-- Scaling homogeneity of the Cholesky Jacobian: scaling lower-triangular coordinates by `c : ℝ`
multiplies `choleskyJacobianReal p x` by `c ^ (p * (p + 1) / 2)`. -/
theorem choleskyJacobianReal_smul (p : ℕ) (c : ℝ) (x : TauCeti.lowerTriangle p → ℝ) :
    choleskyJacobianReal p (c • x) = c ^ (p * (p + 1) / 2) * choleskyJacobianReal p x := by
  simp only [choleskyJacobianReal_def, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_sub_fin_eq]
  ring

/-- The determinant of `TauCeti.lowerTriangleGram p x` equals the square of the product of the
diagonal coordinates of `x`. -/
theorem det_lowerTriangleGram_eq_prod_diag_sq (p : ℕ) (x : TauCeti.lowerTriangle p → ℝ) :
    (TauCeti.lowerTriangleGram p x : Matrix (Fin p) (Fin p) ℝ).det =
      (∏ i : Fin p, x ⟨(i, i), le_rfl⟩) ^ 2 := by
  rw [TauCeti.coe_lowerTriangleGram, Matrix.det_mul, Matrix.det_transpose, ← sq,
    TauCeti.det_lowerTriangleMatrix]

/-- On `TauCeti.posDiagLowerRegion p`, the Gram matrix `TauCeti.lowerTriangleGram p x` has
strictly positive determinant. -/
theorem det_lowerTriangleGram_pos {p : ℕ} {x : TauCeti.lowerTriangle p → ℝ}
    (hx : x ∈ TauCeti.posDiagLowerRegion p) :
    0 < (TauCeti.lowerTriangleGram p x : Matrix (Fin p) (Fin p) ℝ).det := by
  rw [det_lowerTriangleGram_eq_prod_diag_sq]
  exact pow_pos (Finset.prod_pos fun i _ ↦ (TauCeti.mem_posDiagLowerRegion _).mp hx i) 2

/-- `TauCeti.lowerTriangleGram p` maps `TauCeti.posDiagLowerRegion p` bijectively onto the
positive-definite cone. -/
theorem choleskyGram_bijOn_posDef (p : ℕ) :
    Set.BijOn (TauCeti.lowerTriangleGram p) (TauCeti.posDiagLowerRegion p)
      {A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
        (A : Matrix (Fin p) (Fin p) ℝ).PosDef} := by
  refine ⟨fun x hx ↦ TauCeti.posDef_lowerTriangleGram p hx,
    TauCeti.injOn_lowerTriangleGram p, ?_⟩
  intro A hA
  have hmem : A ∈ {B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
      (B : Matrix (Fin p) (Fin p) ℝ).PosDef} := hA
  rw [← TauCeti.lowerTriangleGram_image_posDiagLowerRegion p] at hmem
  exact hmem

/-- Explicit inverse identity: taking Cholesky coordinates of `lowerTriangleGram p x` recovers
`x` on `posDiagLowerRegion p`. -/
theorem choleskyLowerCoordinates_lowerTriangleGram_eq {p : ℕ} {x : TauCeti.lowerTriangle p → ℝ}
    (hx : x ∈ TauCeti.posDiagLowerRegion p) :
    TauCeti.choleskyLowerCoordinates p
        ⟨TauCeti.lowerTriangleGram p x, TauCeti.posDef_lowerTriangleGram p hx⟩ = x :=
  TauCeti.choleskyLowerCoordinates_lowerTriangleGram p hx

/-- Explicit inverse identity: applying `lowerTriangleGram p` to `choleskyLowerCoordinates p A`
recovers `A.1`. -/
theorem lowerTriangleGram_choleskyLowerCoordinates_eq {p : ℕ} (A : TauCeti.PosDefMatrix p) :
    TauCeti.lowerTriangleGram p (TauCeti.choleskyLowerCoordinates p A) = A.1 :=
  TauCeti.lowerTriangleGram_choleskyLowerCoordinates p A

/-- **Cholesky-to-SPD Gram Jacobian Bridge**: for any dimension `p : ℕ` and any positive-diagonal
lower-triangular coordinate vector `x ∈ TauCeti.posDiagLowerRegion p`, the coordinate derivative
determinant and its absolute value equal `2 ^ p * ∏ i, x (i, i) ^ (p - i)`, the Gram matrix is
positive definite with determinant `(∏ i, x (i, i)) ^ 2`, and the Jacobian-weighted volume
pushforward equals `TauCeti.symmetricLebesgue p` restricted to the positive-definite cone. -/
theorem choleskyGram_jacobian_prodDiagPow (p : ℕ) {x : TauCeti.lowerTriangle p → ℝ}
    (hx : x ∈ TauCeti.posDiagLowerRegion p) :
    ((fderiv ℝ (TauCeti.choleskyReconstructionCoordinates p) x).det =
        2 ^ p * ∏ i : Fin p, x ⟨(i, i), le_rfl⟩ ^ (p - i.1) ∧
      |(fderiv ℝ (TauCeti.choleskyReconstructionCoordinates p) x).det| =
        2 ^ p * ∏ i : Fin p, x ⟨(i, i), le_rfl⟩ ^ (p - i.1)) ∧
    ((TauCeti.lowerTriangleGram p x : Matrix (Fin p) (Fin p) ℝ).PosDef ∧
      (TauCeti.lowerTriangleGram p x : Matrix (Fin p) (Fin p) ℝ).det =
        (∏ i : Fin p, x ⟨(i, i), le_rfl⟩) ^ 2) ∧
    ((volume.restrict (TauCeti.posDiagLowerRegion p)).withDensity
        (TauCeti.choleskyJacobianDensity p)).map (TauCeti.lowerTriangleGram p) =
      (TauCeti.symmetricLebesgue p).restrict
        {A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
          (A : Matrix (Fin p) (Fin p) ℝ).PosDef} := by
  refine ⟨⟨TauCeti.det_fderiv_choleskyReconstructionCoordinates x,
      TauCeti.abs_det_fderiv_choleskyReconstructionCoordinates x
        ((TauCeti.mem_posDiagLowerRegion _).mp hx)⟩,
    ⟨TauCeti.posDef_lowerTriangleGram p hx, det_lowerTriangleGram_eq_prod_diag_sq p x⟩,
    TauCeti.map_cholesky_symmetricLebesgue p⟩

/-- Bochner integral transport over the positive-definite cone via Cholesky lower-triangular
coordinates. -/
theorem integral_posDef_via_cholesky {p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) → E}
    (hf : AEStronglyMeasurable f
      ((TauCeti.symmetricLebesgue p).restrict
        {A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
          (A : Matrix (Fin p) (Fin p) ℝ).PosDef})) :
    ∫ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
        (A : Matrix (Fin p) (Fin p) ℝ).PosDef}, f A ∂TauCeti.symmetricLebesgue p =
      ∫ x in TauCeti.posDiagLowerRegion p,
        choleskyJacobianReal p x • f (TauCeti.lowerTriangleGram p x) := by
  let _ := hf
  simpa only [choleskyJacobianReal_def] using TauCeti.integral_posDef_symmetricLebesgue p f

end CholeskyJacobian

/-! ### 2. Partial-Correlation / Onion Factorization & LKJ Density Normalization Bridge -/

section LKJFactorization

/-- Product of residual variance factors `∏ ij, (1 - z ij ^ 2)` in partial-correlation
coordinates. -/
@[expose] def partialCorrDetFactor (p : ℕ) (z : TauCeti.strictLowerTriangle p → ℝ) : ℝ :=
  ∏ ij : TauCeti.strictLowerTriangle p, (1 - z ij ^ 2)

/-- Definitional unfolding of `partialCorrDetFactor`. -/
theorem partialCorrDetFactor_def (p : ℕ) (z : TauCeti.strictLowerTriangle p → ℝ) :
    partialCorrDetFactor p z = ∏ ij : TauCeti.strictLowerTriangle p, (1 - z ij ^ 2) := rfl

/-- At zero partial correlations, `partialCorrDetFactor` equals `1`. -/
@[simp]
theorem partialCorrDetFactor_zero (p : ℕ) :
    partialCorrDetFactor p (0 : TauCeti.strictLowerTriangle p → ℝ) = 1 := by
  simp [partialCorrDetFactor_def]

/-- Inside the open partial-correlation cube `(-1, 1) ^ J`, `partialCorrDetFactor` is strictly
positive. -/
theorem partialCorrDetFactor_pos {p : ℕ} {z : TauCeti.strictLowerTriangle p → ℝ}
    (hz : ∀ ij, |z ij| < 1) : 0 < partialCorrDetFactor p z := by
  rw [partialCorrDetFactor_def]
  exact Finset.prod_pos fun ij _ ↦ sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr (hz ij))

/-- On the closed partial-correlation cube `[-1, 1] ^ J`, `partialCorrDetFactor` lies in
`[0, 1]`. -/
theorem partialCorrDetFactor_nonneg {p : ℕ} {z : TauCeti.strictLowerTriangle p → ℝ}
    (hz : ∀ ij, |z ij| ≤ 1) : 0 ≤ partialCorrDetFactor p z := by
  rw [partialCorrDetFactor_def]
  exact Finset.prod_nonneg fun ij _ ↦ sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr (hz ij))

/-- On the closed partial-correlation cube `[-1, 1] ^ J`, `partialCorrDetFactor` is at most
`1`. -/
theorem partialCorrDetFactor_le_one {p : ℕ} {z : TauCeti.strictLowerTriangle p → ℝ}
    (hz : ∀ ij, |z ij| ≤ 1) : partialCorrDetFactor p z ≤ 1 := by
  rw [partialCorrDetFactor_def]
  exact Finset.prod_le_one₀
    (fun ij _ ↦ sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr (hz ij)))
    fun ij _ ↦ sub_le_self 1 (sq_nonneg _)

/-- Determinant of the correlation matrix reconstructed from partial correlations `z` on the closed
cube `[-1, 1] ^ J`. -/
theorem det_correlationMatrix_of_partialCorrelation {p : ℕ}
    {z : TauCeti.strictLowerTriangle p → ℝ} (hz : ∀ ij, |z ij| ≤ 1) :
    (TauCeti.correlationMatrix p (TauCeti.correlationCoordinatesOfPartialCorrelation z) :
      Matrix (Fin p) (Fin p) ℝ).det = partialCorrDetFactor p z := by
  rw [TauCeti.coe_correlationMatrix_correlationCoordinatesOfPartialCorrelation hz,
    TauCeti.det_partialCorrelationGram hz, partialCorrDetFactor_def]

/-- Exact determinant factorization of a positive-definite correlation matrix in terms of its
recovered partial-correlation coordinates `partialCorrelationOfCorrelationCoordinates x`. -/
theorem det_correlationMatrix_eq_prod_one_sub_sq_partialCorr {p : ℕ}
    {x : TauCeti.strictLowerTriangle p → ℝ} (hx : x ∈ TauCeti.posDefCorrelationRegion p) :
    (TauCeti.correlationMatrix p x : Matrix (Fin p) (Fin p) ℝ).det =
      ∏ ij : TauCeti.strictLowerTriangle p,
        (1 - TauCeti.partialCorrelationOfCorrelationCoordinates x ij ^ 2) := by
  let z := TauCeti.partialCorrelationOfCorrelationCoordinates x
  have hz : ∀ ij, |z ij| < 1 := TauCeti.mapsTo_partialCorrelationOfCorrelationCoordinates hx
  have hcorr : TauCeti.correlationCoordinatesOfPartialCorrelation z = x :=
    TauCeti.correlationCoordinatesOfPartialCorrelation_partialCorrelationOfCorrelationCoordinates hx
  calc
    (TauCeti.correlationMatrix p x : Matrix (Fin p) (Fin p) ℝ).det
        = (TauCeti.correlationMatrix p (TauCeti.correlationCoordinatesOfPartialCorrelation z) :
            Matrix (Fin p) (Fin p) ℝ).det := by rw [hcorr]
    _ = ∏ ij : TauCeti.strictLowerTriangle p, (1 - z ij ^ 2) := by
        simpa [partialCorrDetFactor_def] using
          det_correlationMatrix_of_partialCorrelation fun ij ↦ (hz ij).le

/-- The determinant of every positive-definite correlation matrix lies in `(0, 1]`. -/
theorem det_correlationMatrix_mem_Ioc {p : ℕ} {x : TauCeti.strictLowerTriangle p → ℝ}
    (hx : x ∈ TauCeti.posDefCorrelationRegion p) :
    (TauCeti.correlationMatrix p x : Matrix (Fin p) (Fin p) ℝ).det ∈ Set.Ioc 0 1 := by
  let z := TauCeti.partialCorrelationOfCorrelationCoordinates x
  have hz : ∀ ij, |z ij| < 1 := TauCeti.mapsTo_partialCorrelationOfCorrelationCoordinates hx
  refine ⟨(TauCeti.mem_posDefCorrelationRegion.mp hx).det_pos, ?_⟩
  rw [det_correlationMatrix_eq_prod_one_sub_sq_partialCorr hx]
  exact partialCorrDetFactor_le_one fun ij ↦ (hz ij).le

/-- Each squared Cholesky diagonal entry `L i i ^ 2` of the partial-correlation triangular factor
equals the product of residual variances `∏ (1 - z ij ^ 2)` along row `i`. -/
theorem cholesky_diag_sq_eq_prod_one_sub_sq_partialCorr {p : ℕ}
    {z : TauCeti.strictLowerTriangle p → ℝ} (hz : ∀ ij, |z ij| ≤ 1) (i : Fin p) :
    TauCeti.partialCorrelationCholesky z i i ^ 2 =
      ∏ ij : TauCeti.strictLowerTriangle p with ij.1.1 = i, (1 - z ij ^ 2) := by
  rw [TauCeti.partialCorrelationCholesky_apply_self, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun ij _ ↦ ?_
  exact Real.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr (hz ij)))

/-- **LKJ Density and Partial-Correlation Factorization Bridge**: for `p : ℕ`, shape `0 < η`,
and `x ∈ TauCeti.posDefCorrelationRegion p`, gives (a) the determinant factorization into residual
variances, (b) the exact LKJ density in partial-correlation coordinates, and (c) both the LKJ
normalization integral against `TauCeti.correlationLebesgue p` and the coordinate integral of
`det R ^ (η - 1)` over `TauCeti.posDefCorrelationRegion p`. -/
theorem lkjCorrelationDensity_choleskyFactorization (p : ℕ) {η : ℝ} (hη : 0 < η)
    {x : TauCeti.strictLowerTriangle p → ℝ} (hx : x ∈ TauCeti.posDefCorrelationRegion p) :
    (TauCeti.correlationMatrix p x : Matrix (Fin p) (Fin p) ℝ).det =
        ∏ ij : TauCeti.strictLowerTriangle p,
          (1 - TauCeti.partialCorrelationOfCorrelationCoordinates x ij ^ 2) ∧
      TauCeti.Probability.lkjPDFReal p η (TauCeti.correlationMatrix p x) =
        (∏ ij : TauCeti.strictLowerTriangle p,
          (1 - TauCeti.partialCorrelationOfCorrelationCoordinates x ij ^ 2) ^ (η - 1)) /
          TauCeti.Probability.lkjNormalizer p η ∧
      ((∫ R, TauCeti.Probability.lkjPDFReal p η R ∂TauCeti.correlationLebesgue p = 1) ∧
        (∫ y in TauCeti.posDefCorrelationRegion p,
          (TauCeti.correlationMatrix p y : Matrix (Fin p) (Fin p) ℝ).det ^ (η - 1) =
          TauCeti.Probability.lkjNormalizer p η)) := by
  have hdet := det_correlationMatrix_eq_prod_one_sub_sq_partialCorr hx
  have hz : ∀ ij, |TauCeti.partialCorrelationOfCorrelationCoordinates x ij| < 1 :=
    TauCeti.mapsTo_partialCorrelationOfCorrelationCoordinates hx
  have hnn : ∀ ij ∈ (Finset.univ : Finset (TauCeti.strictLowerTriangle p)),
      0 ≤ 1 - TauCeti.partialCorrelationOfCorrelationCoordinates x ij ^ 2 := fun ij _ ↦
    sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr (hz ij).le)
  have hposR : (TauCeti.correlationMatrix p x : Matrix (Fin p) (Fin p) ℝ).PosDef :=
    TauCeti.mem_posDefCorrelationRegion.mp hx
  refine ⟨hdet, ?_,
    ⟨TauCeti.Probability.integral_lkjPDFReal_eq_one hη,
      TauCeti.Probability.setIntegral_rpow_det_posDefCorrelationRegion p hη⟩⟩
  rw [TauCeti.Probability.lkjPDFReal_of_posDef p η hposR, hdet,
    Real.finsetProd_rpow Finset.univ _ hnn (η - 1)]

/-- At shape `η = 1`, the real-valued LKJ density is uniform with constant value
`(TauCeti.Probability.lkjNormalizer p 1)⁻¹` on the positive-definite cone. -/
theorem lkjPDFReal_shape_one_eq_inv_normalizer {p : ℕ}
    {R : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hR : (R : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    TauCeti.Probability.lkjPDFReal p 1 R = (TauCeti.Probability.lkjNormalizer p 1)⁻¹ := by
  rw [TauCeti.Probability.lkjPDFReal_of_posDef p 1 hR, sub_self, Real.rpow_zero, one_div]

open TauCeti.Probability in
/-- Identification of `TauCeti.Probability.lkjMeasure p η` as the pushforward of the product of
independent centered symmetric Beta laws on partial correlations. -/
theorem lkjMeasure_eq_partialCorrelation_pushforward {p : ℕ} {η : ℝ} (hη : 0 < η) :
    TauCeti.Probability.lkjMeasure p η =
      ((Measure.pi fun ij : TauCeti.strictLowerTriangle p ↦
          (betaMeasure (TauCeti.Probability.lkjPartialCorrelationShape p η ij)
            (TauCeti.Probability.lkjPartialCorrelationShape p η ij)).map
            (fun t ↦ -1 + 2 * t)).map
          TauCeti.correlationCoordinatesOfPartialCorrelation).map
        (TauCeti.correlationMatrix p) :=
  (map_correlationMatrix_map_correlationCoordinatesOfPartialCorrelation_pi_betaMeasure
    (p := p) hη).symm

end LKJFactorization

/-! ### 3. Compact-Group Convolution, Fourier Transform & Haar Idempotent Bridge -/

section CompactGroupFourier

section FourierDefs

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- Scalar Fourier transform `∫ x, χ x ∂μ` of a regular probability measure `μ` against a
character homomorphism `χ : G →* ℂ`. -/
@[expose] def charFourier (μ : MeasureTheory.RegularProbabilityMeasure G) (χ : G →* ℂ) : ℂ :=
  ∫ x, χ x ∂μ.toMeasure

/-- Definitional unfolding of `charFourier`. -/
theorem charFourier_def (μ : MeasureTheory.RegularProbabilityMeasure G) (χ : G →* ℂ) :
    charFourier μ χ = ∫ x, χ x ∂μ.toMeasure := rfl

/-- Uniform bound `‖charFourier μ χ‖ ≤ 1` when `∀ x, ‖χ x‖ ≤ 1`. -/
theorem norm_charFourier_le_one (μ : MeasureTheory.RegularProbabilityMeasure G) (χ : G →* ℂ)
    (hχ : ∀ x : G, ‖χ x‖ ≤ 1) : ‖charFourier μ χ‖ ≤ 1 := by
  have : IsProbabilityMeasure μ.toMeasure := μ.isProbabilityMeasure
  rw [charFourier_def]
  calc ‖∫ x, χ x ∂μ.toMeasure‖
      ≤ 1 * μ.toMeasure.real Set.univ :=
        MeasureTheory.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hχ)
    _ = 1 := by simp [μ.measureReal_univ]

/-- Entrywise matrix Fourier transform `∫ x, ρ x i j ∂μ` of a regular probability measure `μ`
against a finite-dimensional matrix representation `ρ : G →* Matrix (Fin d) (Fin d) ℂ`. -/
@[expose] def matrixFourier {d : ℕ} (μ : MeasureTheory.RegularProbabilityMeasure G)
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ ∫ x, ρ x i j ∂μ.toMeasure

/-- Entrywise evaluation of `matrixFourier`. -/
@[simp]
theorem matrixFourier_apply {d : ℕ} (μ : MeasureTheory.RegularProbabilityMeasure G)
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    matrixFourier μ ρ i j = ∫ x, ρ x i j ∂μ.toMeasure := rfl

private lemma integrable_matrix_entry [CompactSpace G] [OpensMeasurableSpace G] {d : ℕ}
    (μ : MeasureTheory.RegularProbabilityMeasure G)
    {ρ : G →* Matrix (Fin d) (Fin d) ℂ} (hρ : Continuous ρ) (i j : Fin d) :
    Integrable (fun x : G ↦ ρ x i j) μ.toMeasure := by
  have hc : Continuous fun x : G ↦ ρ x i j :=
    (continuous_apply j).comp ((continuous_apply i).comp hρ)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end FourierDefs

section FourierDirac

variable {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G]

/-- The scalar Fourier transform of a Dirac point mass `dirac g` is `χ g`. -/
@[simp]
theorem charFourier_dirac (g : G) (χ : G →* ℂ) :
    charFourier (MeasureTheory.RegularProbabilityMeasure.dirac g) χ = χ g := by
  rw [charFourier_def, MeasureTheory.RegularProbabilityMeasure.toMeasure_dirac',
    MeasureTheory.integral_dirac]

/-- The matrix Fourier transform of `dirac g` is `ρ g`. -/
@[simp]
theorem matrixFourier_dirac {d : ℕ} (g : G) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) :
    matrixFourier (MeasureTheory.RegularProbabilityMeasure.dirac g) ρ = ρ g := by
  ext i j
  rw [matrixFourier_apply, MeasureTheory.RegularProbabilityMeasure.toMeasure_dirac',
    MeasureTheory.integral_dirac]

end FourierDirac

section FourierConvolution

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- The scalar Fourier transform of the convolution identity `1 = dirac 1` is `1`. -/
@[simp]
theorem charFourier_one (χ : G →* ℂ) :
    charFourier (1 : MeasureTheory.RegularProbabilityMeasure G) χ = 1 := by
  rw [charFourier_def, MeasureTheory.RegularProbabilityMeasure.toMeasure_one,
    MeasureTheory.integral_dirac, map_one]

/-- Multiplicativity of `charFourier` under convolution for continuous characters `χ : G →* ℂ`. -/
@[simp]
theorem charFourier_mul (μ ν : MeasureTheory.RegularProbabilityMeasure G) {χ : G →* ℂ}
    (hχ : Continuous χ) :
    charFourier (μ * ν) χ = charFourier μ χ * charFourier ν χ := by
  let fχ : C(G, ℂ) := ⟨χ, hχ⟩
  have hmul := MeasureTheory.RegularProbabilityMeasure.integral_mul_complex μ ν fχ
  change ∫ z, fχ z ∂(μ * ν).toMeasure = charFourier μ χ * charFourier ν χ
  rw [hmul]
  have hin : ∀ x : G, ∫ y, fχ (x * y) ∂ν.toMeasure = χ x * charFourier ν χ := fun x ↦ by
    simp only [fχ, ContinuousMap.coe_mk, map_mul, integral_const_mul, charFourier_def]
  simp_rw [hin, integral_mul_const, charFourier_def]

/-- Power formula `charFourier (μ ^ n) χ = (charFourier μ χ) ^ n` for continuous characters. -/
@[simp]
theorem charFourier_pow (μ : MeasureTheory.RegularProbabilityMeasure G) {χ : G →* ℂ}
    (hχ : Continuous χ) (n : ℕ) :
    charFourier (μ ^ n) χ = (charFourier μ χ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, charFourier_mul (μ ^ k) μ hχ, ih]

/-- Orthogonality against the Haar idempotent: every continuous character `χ` taking some value
different from `1` has zero integral against `haarProb G`. -/
theorem charFourier_haarProb_eq_zero_of_ne_one {χ : G →* ℂ} (hχ : Continuous χ)
    (hne : ∃ g : G, χ g ≠ 1) :
    charFourier (MeasureTheory.RegularProbabilityMeasure.haarProb G) χ = 0 := by
  obtain ⟨g, hg⟩ := hne
  have h_abs : MeasureTheory.RegularProbabilityMeasure.dirac g *
      MeasureTheory.RegularProbabilityMeasure.haarProb G =
      MeasureTheory.RegularProbabilityMeasure.haarProb G :=
    MeasureTheory.RegularProbabilityMeasure.mul_haarProb _
  have h_eq : charFourier (MeasureTheory.RegularProbabilityMeasure.dirac g *
      MeasureTheory.RegularProbabilityMeasure.haarProb G) χ =
      charFourier (MeasureTheory.RegularProbabilityMeasure.haarProb G) χ := by
    rw [h_abs]
  rw [charFourier_mul _ _ hχ, charFourier_dirac] at h_eq
  have h_zero : (1 - χ g) *
      charFourier (MeasureTheory.RegularProbabilityMeasure.haarProb G) χ = 0 := by
    calc (1 - χ g) * charFourier (MeasureTheory.RegularProbabilityMeasure.haarProb G) χ
        = charFourier (MeasureTheory.RegularProbabilityMeasure.haarProb G) χ -
          χ g * charFourier (MeasureTheory.RegularProbabilityMeasure.haarProb G) χ := by ring
      _ = 0 := sub_eq_zero.mpr h_eq.symm
  exact (mul_eq_zero.mp h_zero).resolve_left (sub_ne_zero.mpr hg.symm)

/-- For an idempotent regular probability measure `μ`, the scalar Fourier transform of a
continuous character is idempotent: `charFourier μ χ * charFourier μ χ = charFourier μ χ`. -/
theorem charFourier_idempotent_sq {μ : MeasureTheory.RegularProbabilityMeasure G}
    (hμ : IsIdempotentElem μ) {χ : G →* ℂ} (hχ : Continuous χ) :
    charFourier μ χ * charFourier μ χ = charFourier μ χ := by
  rw [← charFourier_mul μ μ hχ, hμ.eq]

/-- For an idempotent regular probability measure `μ`, `charFourier μ χ` is either `0` or `1`. -/
theorem charFourier_idempotent_eq_zero_or_one {μ : MeasureTheory.RegularProbabilityMeasure G}
    (hμ : IsIdempotentElem μ) {χ : G →* ℂ} (hχ : Continuous χ) :
    charFourier μ χ = 0 ∨ charFourier μ χ = 1 := by
  have hsq : charFourier μ χ * (charFourier μ χ - 1) = 0 := by
    calc charFourier μ χ * (charFourier μ χ - 1)
        = charFourier μ χ * charFourier μ χ - charFourier μ χ := by ring
      _ = 0 := sub_eq_zero.mpr (charFourier_idempotent_sq hμ hχ)
  rcases mul_eq_zero.mp hsq with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- The matrix Fourier transform of `1` is the identity matrix `1`. -/
@[simp]
theorem matrixFourier_one {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ) :
    matrixFourier (1 : MeasureTheory.RegularProbabilityMeasure G) ρ = 1 := by
  ext i j
  rw [matrixFourier_apply, MeasureTheory.RegularProbabilityMeasure.toMeasure_one,
    MeasureTheory.integral_dirac, map_one]

/-- Multiplicativity of the matrix Fourier transform under convolution:
`matrixFourier (μ * ν) ρ = matrixFourier μ ρ * matrixFourier ν ρ`. -/
@[simp]
theorem matrixFourier_mul {d : ℕ} (μ ν : MeasureTheory.RegularProbabilityMeasure G)
    {ρ : G →* Matrix (Fin d) (Fin d) ℂ} (hρ : Continuous ρ) :
    matrixFourier (μ * ν) ρ = matrixFourier μ ρ * matrixFourier ν ρ := by
  ext i j
  let fij : C(G, ℂ) :=
    ⟨fun x ↦ ρ x i j, (continuous_apply j).comp ((continuous_apply i).comp hρ)⟩
  have hmul := MeasureTheory.RegularProbabilityMeasure.integral_mul_complex μ ν fij
  rw [matrixFourier_apply, show ∫ z, ρ z i j ∂(μ * ν).toMeasure = ∫ z, fij z ∂(μ * ν).toMeasure
    from rfl, hmul]
  have h_inner : ∀ x : G,
      ∫ y, fij (x * y) ∂ν.toMeasure = ∑ k : Fin d, ρ x i k * matrixFourier ν ρ k j := by
    intro x
    have heq : (fun y : G ↦ fij (x * y)) = fun y : G ↦ ∑ k : Fin d, ρ x i k * ρ y k j := by
      ext y
      simp only [fij, ContinuousMap.coe_mk, map_mul, Matrix.mul_apply]
    rw [heq, MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, matrixFourier_apply]
    · intro k _
      exact (integrable_matrix_entry ν hρ k j).const_mul (ρ x i k)
  simp_rw [h_inner]
  rw [MeasureTheory.integral_finsetSum]
  · rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_mul_const, ← matrixFourier_apply μ ρ i k]
  · intro k _
    exact (integrable_matrix_entry μ hρ i k).mul_const (matrixFourier ν ρ k j)

/-- Power law `matrixFourier (μ ^ n) ρ = (matrixFourier μ ρ) ^ n`. -/
@[simp]
theorem matrixFourier_pow {d : ℕ} (μ : MeasureTheory.RegularProbabilityMeasure G)
    {ρ : G →* Matrix (Fin d) (Fin d) ℂ} (hρ : Continuous ρ) (n : ℕ) :
    matrixFourier (μ ^ n) ρ = (matrixFourier μ ρ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, matrixFourier_mul (μ ^ k) μ hρ, ih]

/-- For an idempotent regular probability measure `μ`, `matrixFourier μ ρ` is an idempotent
matrix. -/
theorem matrixFourier_idempotent {d : ℕ} {μ : MeasureTheory.RegularProbabilityMeasure G}
    (hμ : IsIdempotentElem μ) {ρ : G →* Matrix (Fin d) (Fin d) ℂ} (hρ : Continuous ρ) :
    IsIdempotentElem (matrixFourier μ ρ) := by
  rw [isIdempotentElem_iff, ← matrixFourier_mul μ μ hρ, hμ.eq]

/-- Left invariance of `matrixFourier (haarProb G) ρ` under multiplication by `ρ g`. -/
theorem matrixFourier_haarProb_mul_left {d : ℕ} {ρ : G →* Matrix (Fin d) (Fin d) ℂ}
    (hρ : Continuous ρ) (g : G) :
    ρ g * matrixFourier (MeasureTheory.RegularProbabilityMeasure.haarProb G) ρ =
      matrixFourier (MeasureTheory.RegularProbabilityMeasure.haarProb G) ρ := by
  rw [← matrixFourier_dirac g ρ, ← matrixFourier_mul _ _ hρ,
    MeasureTheory.RegularProbabilityMeasure.mul_haarProb]

/-- Right invariance of `matrixFourier (haarProb G) ρ` under multiplication by `ρ g`. -/
theorem matrixFourier_haarProb_mul_right {d : ℕ} {ρ : G →* Matrix (Fin d) (Fin d) ℂ}
    (hρ : Continuous ρ) (g : G) :
    matrixFourier (MeasureTheory.RegularProbabilityMeasure.haarProb G) ρ * ρ g =
      matrixFourier (MeasureTheory.RegularProbabilityMeasure.haarProb G) ρ := by
  rw [← matrixFourier_dirac g ρ, ← matrixFourier_mul _ _ hρ,
    MeasureTheory.RegularProbabilityMeasure.haarProb_mul]

/-- The group homomorphism `g ↦ RegularProbabilityMeasure.dirac g` embedding `G` into the unit
group of the convolution monoid `RegularProbabilityMeasure G`. -/
@[expose] def diracHom : G →* MeasureTheory.RegularProbabilityMeasure G where
  toFun := MeasureTheory.RegularProbabilityMeasure.dirac
  map_one' := rfl
  map_mul' x y := (MeasureTheory.RegularProbabilityMeasure.dirac_mul_dirac x y).symm

/-- Definitional evaluation of `diracHom`. -/
@[simp]
theorem diracHom_apply (g : G) :
    diracHom g = MeasureTheory.RegularProbabilityMeasure.dirac g := rfl

/-- Injectivity of `diracHom`. -/
theorem diracHom_injective : Function.Injective (diracHom (G := G)) :=
  MeasureTheory.RegularProbabilityMeasure.dirac_injective

end FourierConvolution

/-- **Compact-Group Convolution & Haar Idempotent Bridge**: on a compact Hausdorff Borel
topological group `G`, bundles (a) convolution associativity and unit laws, (b) two-sided Haar
absorption and idempotence, (c) Kawada–Ito uniqueness of full-support idempotents,
(d) multiplicativity of scalar and matrix Fourier transforms, and (e) orthogonality of
non-trivial continuous characters against `haarProb G`. -/
theorem regularProbMeasure_haarIdempotent_bridge (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] :
    (∀ μ ν ρ : MeasureTheory.RegularProbabilityMeasure G,
        (μ * ν) * ρ = μ * (ν * ρ) ∧ 1 * μ = μ ∧ μ * 1 = μ) ∧
      (∀ μ : MeasureTheory.RegularProbabilityMeasure G,
        MeasureTheory.RegularProbabilityMeasure.haarProb G * μ =
            MeasureTheory.RegularProbabilityMeasure.haarProb G ∧
          μ * MeasureTheory.RegularProbabilityMeasure.haarProb G =
            MeasureTheory.RegularProbabilityMeasure.haarProb G) ∧
      IsIdempotentElem (MeasureTheory.RegularProbabilityMeasure.haarProb G) ∧
      (∀ μ : MeasureTheory.RegularProbabilityMeasure G,
        IsIdempotentElem μ → μ.support = Set.univ →
          μ = MeasureTheory.RegularProbabilityMeasure.haarProb G) ∧
      (∀ (μ ν : MeasureTheory.RegularProbabilityMeasure G) (χ : G →* ℂ), Continuous χ →
        charFourier (μ * ν) χ = charFourier μ χ * charFourier ν χ) ∧
      (∀ {d : ℕ} (μ ν : MeasureTheory.RegularProbabilityMeasure G)
        (ρ : G →* Matrix (Fin d) (Fin d) ℂ), Continuous ρ →
        matrixFourier (μ * ν) ρ = matrixFourier μ ρ * matrixFourier ν ρ) ∧
      (∀ (χ : G →* ℂ), Continuous χ → (∃ g : G, χ g ≠ 1) →
        charFourier (MeasureTheory.RegularProbabilityMeasure.haarProb G) χ = 0) := by
  refine ⟨fun μ ν ρ ↦ ⟨mul_assoc μ ν ρ, one_mul μ, mul_one μ⟩,
    fun μ ↦ ⟨MeasureTheory.RegularProbabilityMeasure.haarProb_mul μ,
      MeasureTheory.RegularProbabilityMeasure.mul_haarProb μ⟩, ?_,
    fun μ hμ hsupp ↦
      MeasureTheory.RegularProbabilityMeasure.eq_haarProb_of_isIdempotentElem_of_support_eq_univ
        hμ hsupp,
    fun μ ν χ hχ ↦ charFourier_mul μ ν hχ,
    fun μ ν ρ hρ ↦ matrixFourier_mul μ ν hρ,
    fun χ hχ hne ↦ charFourier_haarProb_eq_zero_of_ne_one hχ hne⟩
  rw [isIdempotentElem_iff, MeasureTheory.RegularProbabilityMeasure.haarProb_mul]

end CompactGroupFourier

/-! ### 4. Concrete Interop Bridge & Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete `p = 2` lower-triangular Cholesky coordinate vector with `L 0 0 = 1`, `L 1 0 = 1 / 2`,
and `L 1 1 = √(3 / 4)`. -/
@[expose] def choleskyTwoByTwoWitness : TauCeti.lowerTriangle 2 → ℝ := fun ij ↦
  if ij.1 = (0, 0) then 1
  else if ij.1 = (1, 0) then 1 / 2
  else if ij.1 = (1, 1) then Real.sqrt (3 / 4)
  else 0

/-- Concrete `p = 2` strictly lower correlation coordinate with off-diagonal entry `1 / 2`. -/
@[expose] def corrTwoByTwoWitness : TauCeti.strictLowerTriangle 2 → ℝ := fun _ ↦ 1 / 2

@[simp]
private lemma choleskyTwoByTwoWitness_diag_zero :
    choleskyTwoByTwoWitness ⟨(0, 0), le_rfl⟩ = 1 := by
  simp [choleskyTwoByTwoWitness]

@[simp]
private lemma choleskyTwoByTwoWitness_one_zero :
    choleskyTwoByTwoWitness ⟨(1, 0), by decide⟩ = 1 / 2 := by
  simp [choleskyTwoByTwoWitness]

@[simp]
private lemma choleskyTwoByTwoWitness_diag_one :
    choleskyTwoByTwoWitness ⟨(1, 1), le_rfl⟩ = Real.sqrt (3 / 4) := by
  simp [choleskyTwoByTwoWitness]

/-- Verification of the concrete `p = 2` Cholesky witness: membership in
`TauCeti.posDiagLowerRegion 2`, positive Jacobian `4 * Real.sqrt (3 / 4)`, positive-definite
correlation Gram matrix with off-diagonal `1 / 2`, and determinant `3 / 4 = 1 - (1 / 2) ^ 2`. -/
theorem witness_choleskyTwoByTwo_and_correlationTwoByTwo :
    choleskyTwoByTwoWitness ∈ TauCeti.posDiagLowerRegion 2 ∧
      choleskyJacobianReal 2 choleskyTwoByTwoWitness = 4 * Real.sqrt (3 / 4) ∧
      0 < choleskyJacobianReal 2 choleskyTwoByTwoWitness ∧
      corrTwoByTwoWitness ∈ TauCeti.posDefCorrelationRegion 2 ∧
      (TauCeti.lowerTriangleGram 2 choleskyTwoByTwoWitness : Matrix (Fin 2) (Fin 2) ℝ) =
        (TauCeti.correlationMatrix 2 corrTwoByTwoWitness : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (TauCeti.correlationMatrix 2 corrTwoByTwoWitness : Matrix (Fin 2) (Fin 2) ℝ).det =
        1 - (1 / 2 : ℝ) ^ 2 := by
  have hpos_diag : choleskyTwoByTwoWitness ∈ TauCeti.posDiagLowerRegion 2 := by
    rw [TauCeti.mem_posDiagLowerRegion]
    intro i
    fin_cases i
    · simp
    · dsimp
      rw [choleskyTwoByTwoWitness_diag_one]
      exact Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3 / 4)
  have hjac : choleskyJacobianReal 2 choleskyTwoByTwoWitness = 4 * Real.sqrt (3 / 4) := by
    rw [choleskyJacobianReal_def, Fin.prod_univ_two]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_one, Nat.reduceSub, pow_one, one_pow,
      one_mul, choleskyTwoByTwoWitness_diag_zero, choleskyTwoByTwoWitness_diag_one]
    norm_num
  have hjac_pos : 0 < choleskyJacobianReal 2 choleskyTwoByTwoWitness :=
    choleskyJacobianReal_pos hpos_diag
  have hgram_eq :
      (TauCeti.lowerTriangleGram 2 choleskyTwoByTwoWitness : Matrix (Fin 2) (Fin 2) ℝ) =
        (TauCeti.correlationMatrix 2 corrTwoByTwoWitness : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [TauCeti.coe_lowerTriangleGram]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        TauCeti.lowerTriangleMatrix_apply_of_le, TauCeti.lowerTriangleMatrix_apply_of_lt,
        corrTwoByTwoWitness, TauCeti.coe_correlationMatrix_apply_self,
        TauCeti.coe_correlationMatrix_apply_of_gt, TauCeti.coe_correlationMatrix_apply_of_lt,
        Fin.mk_one, Fin.zero_eta, Fin.isValue, Fin.reduceLT, Fin.reduceLE,
        choleskyTwoByTwoWitness_diag_zero, choleskyTwoByTwoWitness_one_zero,
        choleskyTwoByTwoWitness_diag_one]
    · norm_num
    · norm_num
    · norm_num
    · rw [Real.mul_self_sqrt (by norm_num)]
      norm_num
  have hcorr_mem : corrTwoByTwoWitness ∈ TauCeti.posDefCorrelationRegion 2 := by
    rw [TauCeti.mem_posDefCorrelationRegion, ← hgram_eq]
    exact TauCeti.posDef_lowerTriangleGram 2 hpos_diag
  have hdet :
      (TauCeti.correlationMatrix 2 corrTwoByTwoWitness : Matrix (Fin 2) (Fin 2) ℝ).det =
        1 - (1 / 2 : ℝ) ^ 2 := by
    rw [← hgram_eq, det_lowerTriangleGram_eq_prod_diag_sq, Fin.prod_univ_two]
    simp only [choleskyTwoByTwoWitness_diag_zero, choleskyTwoByTwoWitness_diag_one, one_mul,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    norm_num
  exact ⟨hpos_diag, hjac, hjac_pos, hcorr_mem, hgram_eq, hdet⟩

private def permHaarProj (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  let _ : TopologicalSpace (Equiv.Perm (Fin p)) := ⊥
  let _ : DiscreteTopology (Equiv.Perm (Fin p)) := ⟨rfl⟩
  let _ : MeasurableSpace (Equiv.Perm (Fin p)) := ⊤
  let _ : DiscreteMeasurableSpace (Equiv.Perm (Fin p)) := ⟨fun _ ↦ trivial⟩
  let _ : IsTopologicalGroup (Equiv.Perm (Fin p)) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  matrixFourier (MeasureTheory.RegularProbabilityMeasure.haarProb (Equiv.Perm (Fin p)))
    (Matrix.permMatrixHom (R := ℂ))

/-- Concrete compact-group permutation-symmetry bridge between `Equiv.Perm (Fin p)` (with its
discrete compact Hausdorff Borel topological group structure) and `TauCeti.Probability.lkjMeasure`:
the Haar idempotent on `Equiv.Perm (Fin p)` is the unique full-support idempotent, its matrix
Fourier transform `permHaarProj p` is an idempotent left- and right-invariant matrix under every
permutation matrix, and every `σ : Equiv.Perm (Fin p)` preserves `lkjMeasure p η` under symmetric
congruence. -/
theorem witness_permGroup_haarIdempotent_and_lkjInvariance (p : ℕ) (η : ℝ) :
    let _ : TopologicalSpace (Equiv.Perm (Fin p)) := ⊥
    let _ : DiscreteTopology (Equiv.Perm (Fin p)) := ⟨rfl⟩
    let _ : MeasurableSpace (Equiv.Perm (Fin p)) := ⊤
    let _ : DiscreteMeasurableSpace (Equiv.Perm (Fin p)) := ⟨fun _ ↦ trivial⟩
    let _ : IsTopologicalGroup (Equiv.Perm (Fin p)) :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    ∃ (μ : MeasureTheory.RegularProbabilityMeasure (Equiv.Perm (Fin p)))
      (P : Matrix (Fin p) (Fin p) ℂ),
      μ = MeasureTheory.RegularProbabilityMeasure.haarProb (Equiv.Perm (Fin p)) ∧
      IsIdempotentElem μ ∧
      μ.support = Set.univ ∧
      IsIdempotentElem P ∧
      (∀ σ : Equiv.Perm (Fin p),
        Matrix.permMatrixHom (R := ℂ) σ * P = P ∧ P * Matrix.permMatrixHom (R := ℂ) σ = P) ∧
      (∀ σ : Equiv.Perm (Fin p),
        (TauCeti.Probability.lkjMeasure p η).map
            (Matrix.symmetricCongruenceLinearMap (σ.permMatrix ℝ)) =
          TauCeti.Probability.lkjMeasure p η) := by
  let _ : TopologicalSpace (Equiv.Perm (Fin p)) := ⊥
  let _ : DiscreteTopology (Equiv.Perm (Fin p)) := ⟨rfl⟩
  let _ : MeasurableSpace (Equiv.Perm (Fin p)) := ⊤
  let _ : DiscreteMeasurableSpace (Equiv.Perm (Fin p)) := ⟨fun _ ↦ trivial⟩
  let _ : IsTopologicalGroup (Equiv.Perm (Fin p)) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have hbridge := regularProbMeasure_haarIdempotent_bridge (Equiv.Perm (Fin p))
  refine ⟨MeasureTheory.RegularProbabilityMeasure.haarProb (Equiv.Perm (Fin p)),
    permHaarProj p, rfl, hbridge.2.2.1,
    MeasureTheory.RegularProbabilityMeasure.support_haarProb _, ?_, fun σ ↦ ?_,
    fun σ ↦ TauCeti.Probability.map_symmetricCongruenceLinearMap_permMatrix_lkjMeasure p η σ⟩
  · exact matrixFourier_idempotent hbridge.2.2.1 continuous_of_discreteTopology
  · exact ⟨matrixFourier_haarProb_mul_left continuous_of_discreteTopology σ,
      matrixFourier_haarProb_mul_right continuous_of_discreteTopology σ⟩

end ConcreteWitnesses

end DirichletCholeskyInterop

end Probability
