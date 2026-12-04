module

public import TauCeti.Probability.Moments.Covariance
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.TiltMoments
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Gradient

/-!
# Exponential-Quadratic-Linear Tilt Calculus and Backward Heat Identities

This module develops the multivariate tilt-moment calculus for exponential-quadratic-linear
tilted probability measures `expQuadLinearTilt P u s` on `EuclideanSpace ℝ ι`:

1. **Posterior tilt moments and coordinate derivatives**: defines `tiltMean`, `tiltCov`,
   `eucCoordPartial`, and Euclidean `laplacian`, establishing symmetry, positive semidefiniteness,
   and Frobenius/trace-cube matrix inequalities (`sum_sq_le_trace_sq_of_posSemidef`,
   `trace_pow_three_bounds_of_posSemidef`).
2. **Unnormalized tilt functionals and backward heat equation**: defines `tiltUnnorm` and proves
   spatial/temporal differentiability and the backward heat equations
   `∂_s tiltUnnorm P h u s = -(1 / 2) Δ_u tiltUnnorm P h u s` and
   `∂_s expQuadPartition P u s = -(1 / 2) Δ_u expQuadPartition P u s` for `s > 0`.
3. **Posterior ratios, third central moments, and Fokker--Planck generator identities**: defines
   `tiltRatio`, proves `∂_{u_k} tiltMean_i = tiltCov_{i, k}` and
   `∂_{u_k} tiltCov_{i, j} = E[(X_i - μ_i)(X_j - μ_j)(X_k - μ_k)]`, and establishes the
   pointwise Fokker--Planck generator identities `generator_tiltMean_apply` (`= 0`) and
   `generator_tiltCov_apply` (`= -(tiltCov ^ 2) i j`).

## Main declarations

- `PaperLib.ProbabilityTheory.tiltMean`, `PaperLib.ProbabilityTheory.tiltCov`,
  `PaperLib.ProbabilityTheory.eucCoordPartial`, `PaperLib.ProbabilityTheory.laplacian`,
  `PaperLib.ProbabilityTheory.tiltUnnorm`, `PaperLib.ProbabilityTheory.tiltRatio`.
- `PaperLib.ProbabilityTheory.sum_sq_le_trace_sq_of_posSemidef`,
  `PaperLib.ProbabilityTheory.trace_pow_three_bounds_of_posSemidef`,
  `PaperLib.ProbabilityTheory.trace_tiltCov_le_integral_norm_sub_sq`.
- `PaperLib.ProbabilityTheory.hasDerivAt_tiltUnnorm_eq_neg_half_laplacian`,
  `PaperLib.ProbabilityTheory.hasDerivAt_expQuadPartition`,
  `PaperLib.ProbabilityTheory.eucCoordPartial_tiltMean`,
  `PaperLib.ProbabilityTheory.eucCoordPartial_tiltCov`.
- `PaperLib.ProbabilityTheory.generator_tiltMean_apply`,
  `PaperLib.ProbabilityTheory.generator_tiltCov_apply`.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory Set WithLp
open scoped ENNReal Gradient InnerProductSpace MatrixOrder NNReal Real Topology

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Posterior Tilt Moments, Coordinate Derivatives, and Backward Heat Equation -/

section TiltMomentsAndDerivatives

/-- `expQuadLinearTilt P u s` is always a finite measure (zero or a probability measure). -/
instance isFiniteMeasure_expQuadLinearTilt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (P : Measure E) (u : E) (s : ℝ) :
    IsFiniteMeasure (expQuadLinearTilt P u s) := by
  rw [expQuadLinearTilt_def]
  infer_instance

/-- Posterior mean `∫ x, x ∂(expQuadLinearTilt P u s)` under `expQuadLinearTilt P u s`. -/
def tiltMean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (P : Measure E) (u : E) (s : ℝ) : E :=
  ∫ x, x ∂(expQuadLinearTilt P u s)

/-- Defining formula for `PaperLib.ProbabilityTheory.tiltMean`. -/
theorem tiltMean_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (P : Measure E) (u : E) (s : ℝ) :
    tiltMean P u s = ∫ x, x ∂(expQuadLinearTilt P u s) := by rfl

/-- Coordinate evaluation of `PaperLib.ProbabilityTheory.tiltMean` on `EuclideanSpace ℝ ι`. -/
@[simp, grind =]
theorem tiltMean_apply {ι : Type*} [Fintype ι] (P : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure P] (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) (i : ι) :
    tiltMean P u s i = ∫ x, x i ∂(expQuadLinearTilt P u s) := by
  rw [tiltMean_def]
  simpa only [EuclideanSpace.coe_proj] using
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
      (integrable_id_expQuadLinearTilt P u hs)).symm

/-- Posterior covariance matrix `TauCeti.covMatrix (expQuadLinearTilt P u s)`. -/
def tiltCov {ι : Type*} [Fintype ι] (P : Measure (EuclideanSpace ℝ ι))
    (u : EuclideanSpace ℝ ι) (s : ℝ) : Matrix ι ι ℝ :=
  TauCeti.covMatrix (expQuadLinearTilt P u s)

/-- Defining formula for `PaperLib.ProbabilityTheory.tiltCov`. -/
theorem tiltCov_def {ι : Type*} [Fintype ι] (P : Measure (EuclideanSpace ℝ ι))
    (u : EuclideanSpace ℝ ι) (s : ℝ) :
    tiltCov P u s = TauCeti.covMatrix (expQuadLinearTilt P u s) := by rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.tiltCov`. -/
@[simp, grind =]
theorem tiltCov_apply {ι : Type*} [Fintype ι] (P : Measure (EuclideanSpace ℝ ι))
    (u : EuclideanSpace ℝ ι) (s : ℝ) (i j : ι) :
    tiltCov P u s i j = cov[fun z : EuclideanSpace ℝ ι ↦ z i, fun z ↦ z j;
      expQuadLinearTilt P u s] := by
  rw [tiltCov_def, TauCeti.covMatrix_apply]

/-- `tiltCov P u s` is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_tiltCov {ι : Type*} [Fintype ι] (P : Measure (EuclideanSpace ℝ ι))
    (u : EuclideanSpace ℝ ι) (s : ℝ) :
    (tiltCov P u s).IsHermitian :=
  TauCeti.isHermitian_covMatrix (expQuadLinearTilt P u s)

/-- `expQuadLinearTilt P u s` has finite second moment (`MemLp id 2`) for `s > 0`. -/
theorem memLp_id_expQuadLinearTilt {ι : Type*} [Fintype ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) :
    MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 (expQuadLinearTilt P u s) :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
    (integrable_norm_pow_expQuadLinearTilt P u hs 2)

/-- `tiltCov P u s` is positive semidefinite for `s > 0`. -/
theorem posSemidef_tiltCov {ι : Type*} [Fintype ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) :
    (tiltCov P u s).PosSemidef := by
  rw [tiltCov_def]
  exact TauCeti.posSemidef_covMatrix (expQuadLinearTilt P u s) (memLp_id_expQuadLinearTilt P u hs)

/-- `i`-th coordinate partial derivative `fderiv ℝ f u (EuclideanSpace.single i 1)`. -/
def eucCoordPartial {ι : Type*} [DecidableEq ι] (i : ι)
    (f : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) : ℝ :=
  fderiv ℝ f u (EuclideanSpace.single i 1)

/-- Defining formula for `PaperLib.ProbabilityTheory.eucCoordPartial`. -/
theorem eucCoordPartial_def {ι : Type*} [DecidableEq ι] (i : ι)
    (f : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    eucCoordPartial i f u = fderiv ℝ f u (EuclideanSpace.single i 1) := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.eucCoordPartial` at `u`. -/
@[simp, grind =]
theorem eucCoordPartial_apply {ι : Type*} [DecidableEq ι] (i : ι)
    (f : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    eucCoordPartial i f u = fderiv ℝ f u (EuclideanSpace.single i 1) := by rfl

/-- `eucCoordPartial i f u` equals `(∇ f u) i`. -/
theorem eucCoordPartial_eq_gradient_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) (i : ι) :
    eucCoordPartial i f u = (∇ f u) i := by
  rw [eucCoordPartial_def, gradient, ← InnerProductSpace.toDual_symm_apply,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul]

/-- Inner product with the gradient expanded in coordinate partial derivatives. -/
theorem inner_gradient_eq_sum_eucCoordPartial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪v, ∇ f u⟫_ℝ = ∑ i : ι, v i * eucCoordPartial i f u := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, eucCoordPartial_eq_gradient_apply f u i, mul_comm]

/-- Euclidean Laplacian `∑ i, eucCoordPartial i (eucCoordPartial i f) u` on `EuclideanSpace ℝ ι`. -/
def laplacian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι, eucCoordPartial i (eucCoordPartial i f) u

/-- Defining formula for `PaperLib.ProbabilityTheory.laplacian`. -/
theorem laplacian_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    laplacian f u = ∑ i : ι, eucCoordPartial i (eucCoordPartial i f) u := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.laplacian` at `u`. -/
@[simp, grind =]
theorem laplacian_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    laplacian f u = ∑ i : ι, eucCoordPartial i (eucCoordPartial i f) u := by rfl

/-- Linearity of `eucCoordPartial` under addition. -/
theorem eucCoordPartial_add {ι : Type*} [Finite ι] [DecidableEq ι] (i : ι)
    {f g : EuclideanSpace ℝ ι → ℝ} {u : EuclideanSpace ℝ ι}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    eucCoordPartial i (fun y ↦ f y + g y) u = eucCoordPartial i f u + eucCoordPartial i g u := by
  have := Fintype.ofFinite ι
  have h : HasFDerivAt (fun y ↦ f y + g y) (fderiv ℝ f u + fderiv ℝ g u) u :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  rw [eucCoordPartial_def, h.fderiv, add_apply, eucCoordPartial_def, eucCoordPartial_def]

/-- Linearity of `eucCoordPartial` under subtraction. -/
theorem eucCoordPartial_sub {ι : Type*} [Finite ι] [DecidableEq ι] (i : ι)
    {f g : EuclideanSpace ℝ ι → ℝ} {u : EuclideanSpace ℝ ι}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    eucCoordPartial i (fun y ↦ f y - g y) u = eucCoordPartial i f u - eucCoordPartial i g u := by
  have := Fintype.ofFinite ι
  have h : HasFDerivAt (fun y ↦ f y - g y) (fderiv ℝ f u - fderiv ℝ g u) u :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  rw [eucCoordPartial_def, h.fderiv, sub_apply, eucCoordPartial_def, eucCoordPartial_def]

/-- Scalar multiplication rule for `eucCoordPartial`. -/
theorem eucCoordPartial_const_mul {ι : Type*} [Finite ι] [DecidableEq ι] (i : ι) (c : ℝ)
    {f : EuclideanSpace ℝ ι → ℝ} {u : EuclideanSpace ℝ ι}
    (hf : DifferentiableAt ℝ f u) :
    eucCoordPartial i (fun y ↦ c * f y) u = c * eucCoordPartial i f u := by
  have := Fintype.ofFinite ι
  have h : HasFDerivAt (fun y ↦ c * f y) (c • fderiv ℝ f u) u :=
    hf.hasFDerivAt.const_smul c
  rw [eucCoordPartial_def, h.fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    eucCoordPartial_def]

/-- Leibniz rule for `eucCoordPartial` on products. -/
theorem eucCoordPartial_mul {ι : Type*} [Finite ι] [DecidableEq ι] (i : ι)
    {f g : EuclideanSpace ℝ ι → ℝ} {u : EuclideanSpace ℝ ι}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    eucCoordPartial i (fun y ↦ f y * g y) u =
      eucCoordPartial i f u * g u + f u * eucCoordPartial i g u := by
  have := Fintype.ofFinite ι
  have h : HasFDerivAt (fun y ↦ f y * g y) (f u • fderiv ℝ g u + g u • fderiv ℝ f u) u :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [eucCoordPartial_def, h.fderiv, add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    eucCoordPartial_def, eucCoordPartial_def]
  ring

/-- Quotient rule for `eucCoordPartial`. -/
theorem eucCoordPartial_div {ι : Type*} [Finite ι] [DecidableEq ι] (i : ι)
    {f g : EuclideanSpace ℝ ι → ℝ} {u : EuclideanSpace ℝ ι}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) (hg0 : g u ≠ 0) :
    eucCoordPartial i (fun y ↦ f y / g y) u =
      (eucCoordPartial i f u * g u - f u * eucCoordPartial i g u) / g u ^ 2 := by
  have := Fintype.ofFinite ι
  have hinv_fd : HasFDerivAt (fun y ↦ (g y)⁻¹)
      (ContinuousLinearMap.toSpanSingleton ℝ (-(g u ^ 2)⁻¹) ∘SL fderiv ℝ g u) u :=
    (hasFDerivAt_inv hg0).comp u hg.hasFDerivAt
  have hinv_diff : DifferentiableAt ℝ (fun y ↦ (g y)⁻¹) u := hinv_fd.differentiableAt
  have hinv_cp : eucCoordPartial i (fun y ↦ (g y)⁻¹) u = -eucCoordPartial i g u / g u ^ 2 := by
    rw [eucCoordPartial_def, hinv_fd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, div_eq_mul_inv, neg_mul]
    rw [eucCoordPartial_def]
    ring
  have hdiv_eq : (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ := funext fun y ↦ div_eq_mul_inv _ _
  rw [hdiv_eq, eucCoordPartial_mul i hf hinv_diff, hinv_cp]
  field_simp [hg0]
  ring

/-- Linearity of `laplacian` under subtraction. -/
theorem laplacian_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : EuclideanSpace ℝ ι → ℝ} {u : EuclideanSpace ℝ ι}
    (hf : ∀ y, DifferentiableAt ℝ f y) (hg : ∀ y, DifferentiableAt ℝ g y)
    (hf2 : ∀ i, DifferentiableAt ℝ (fun y ↦ eucCoordPartial i f y) u)
    (hg2 : ∀ i, DifferentiableAt ℝ (fun y ↦ eucCoordPartial i g y) u) :
    laplacian (fun y ↦ f y - g y) u = laplacian f u - laplacian g u := by
  simp only [laplacian_def]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfn : eucCoordPartial i (fun y ↦ f y - g y) =
      fun y ↦ eucCoordPartial i f y - eucCoordPartial i g y :=
    funext fun y ↦ eucCoordPartial_sub i (hf y) (hg y)
  rw [hfn, eucCoordPartial_sub i (hf2 i) (hg2 i)]

end TiltMomentsAndDerivatives

section MatrixBounds

/-- For a positive semidefinite real matrix `A`, `A i j ^ 2 ≤ A i i * A j j`. -/
private lemma sq_le_diag_mul_of_posSemidef {ι : Type*} [Finite ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (i j : ι) :
    A i j ^ 2 ≤ A i i * A j j := by
  classical
  have := Fintype.ofFinite ι
  have hsymm : A j i = A i j := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).apply i j
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A i i + 2 * t * A i j + A j j := by
    let v : ι → ℝ := fun k ↦ (if k = i then t else 0) + (if k = j then 1 else 0)
    have hv : 0 ≤ dotProduct v (A.mulVec v) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v
    have hexp : dotProduct v (A.mulVec v) = t ^ 2 * A i i + 2 * t * A i j + A j j := by
      have h0 : dotProduct v (A.mulVec v) = ∑ k : ι, v k * ∑ l : ι, A k l * v l := by rfl
      rw [h0]
      simp [v, mul_add, add_mul, Finset.sum_add_distrib, hsymm]
      ring
    linarith
  rcases eq_or_lt_of_le (hA.diag_nonneg (i := i)) with hii | hii
  · have hij : A i j = 0 := by
      by_contra hne
      have hlt := hquad (-(A j j + 1) / (2 * A i j))
      have hid : (-(A j j + 1) / (2 * A i j)) ^ 2 * A i i +
          2 * (-(A j j + 1) / (2 * A i j)) * A i j + A j j = -1 := by
        rw [← hii]
        field_simp [hne]
        ring
      linarith
    rw [hij, ← hii]
    norm_num
  · have hmin := hquad (-A i j / A i i)
    have hid : (-A i j / A i i) ^ 2 * A i i + 2 * (-A i j / A i i) * A i j + A j j =
        (A i i * A j j - A i j ^ 2) / A i i := by
      field_simp [hii.ne']
      ring
    rw [hid, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- For a positive semidefinite real matrix `A`, `∑ i, ∑ j, A i j ^ 2 ≤ (Matrix.trace A) ^ 2`. -/
theorem sum_sq_le_trace_sq_of_posSemidef {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    ∑ i : ι, ∑ j : ι, A i j ^ 2 ≤ (Matrix.trace A) ^ 2 := by
  calc ∑ i : ι, ∑ j : ι, A i j ^ 2
      ≤ ∑ i : ι, ∑ j : ι, A i i * A j j :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ sq_le_diag_mul_of_posSemidef hA i j
    _ = (∑ i : ι, A i i) * (∑ j : ι, A j j) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (Matrix.trace A) ^ 2 := by simp [Matrix.trace, sq]

/-- For a positive semidefinite real matrix `A`, `0 ≤ Matrix.trace (A ^ 3)` and
`Matrix.trace (A ^ 3) ≤ (Matrix.trace A) ^ 3`. -/
theorem trace_pow_three_bounds_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    0 ≤ Matrix.trace (A ^ 3) ∧ Matrix.trace (A ^ 3) ≤ (Matrix.trace A) ^ 3 := by
  let R : Matrix ι ι ℝ := CFC.sqrt A
  have hR_psd : R.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hR_symm : ∀ i j, R i j = R j i :=
    fun i j ↦ (Matrix.isHermitian_iff_isSymm.mp hR_psd.isHermitian).apply j i
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have htrA : Matrix.trace A = ∑ i : ι, ∑ j : ι, R i j ^ 2 := by
    rw [← hRR]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hR_symm, sq]
  have hquad_le (v : ι → ℝ) : dotProduct v (A.mulVec v) ≤ Matrix.trace A * dotProduct v v := by
    have hv : dotProduct v (A.mulVec v) = ∑ i : ι, (∑ j : ι, R i j * v j) ^ 2 := by
      rw [← hRR, ← Matrix.mulVec_mulVec]
      simp only [dotProduct, Matrix.mulVec_apply, Matrix.row_apply, Finset.mul_sum, sq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hR_symm j k]
      ring
    rw [hv, htrA, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [dotProduct, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ R i j) v
  have hsymmA : ∀ i j, A i j = A j i :=
    fun i j ↦ (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).apply j i
  have htr3 : Matrix.trace (A ^ 3) =
      ∑ j : ι, dotProduct (fun i ↦ A i j) (A.mulVec (fun k ↦ A k j)) := by
    rw [pow_three, ← mul_assoc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec_apply,
      Matrix.row_apply, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsymmA i k, hsymmA j i]
    ring
  have hnonneg : 0 ≤ Matrix.trace (A ^ 3) := by
    rw [htr3]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (fun i ↦ A i j)
  have htrA_nn : 0 ≤ Matrix.trace A := hA.trace_nonneg
  have hupper : Matrix.trace (A ^ 3) ≤ (Matrix.trace A) ^ 3 := by
    calc Matrix.trace (A ^ 3)
        = ∑ j : ι, dotProduct (fun i ↦ A i j) (A.mulVec (fun k ↦ A k j)) := htr3
      _ ≤ ∑ j : ι, Matrix.trace A * dotProduct (fun i ↦ A i j) (fun i ↦ A i j) :=
          Finset.sum_le_sum fun j _ ↦ hquad_le (fun i ↦ A i j)
      _ = Matrix.trace A * ∑ i : ι, ∑ j : ι, A i j ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [dotProduct, sq]
      _ ≤ Matrix.trace A * (Matrix.trace A) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_sq_le_trace_sq_of_posSemidef hA) htrA_nn
      _ = (Matrix.trace A) ^ 3 := by ring
  exact ⟨hnonneg, hupper⟩

/-- Trace bound `Matrix.trace (tiltCov P u s) ≤ ∫ x, ‖x - s⁻¹ • u‖ ^ 2 ∂(expQuadLinearTilt P u s)`
for `s > 0` and any probability measure `P`. -/
theorem trace_tiltCov_le_integral_norm_sub_sq {ι : Type*} [Fintype ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) :
    Matrix.trace (tiltCov P u s) ≤
      ∫ x, ‖x - s⁻¹ • u‖ ^ 2 ∂(expQuadLinearTilt P u s) := by
  have hprob : IsProbabilityMeasure (expQuadLinearTilt P u s) :=
    isProbabilityMeasure_expQuadLinearTilt P u hs
  have h2 := memLp_id_expQuadLinearTilt P u hs
  have hid := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (expQuadLinearTilt P u s) h2 (s⁻¹ • u)
  rw [← tiltCov_def] at hid
  linarith [sq_nonneg ‖∫ x, x ∂(expQuadLinearTilt P u s) - s⁻¹ • u‖]

end MatrixBounds

section TiltUnnormAndBackwardHeat

/-- Unnormalized exponential-quadratic-linear tilt integral
`∫ x, h x * Real.exp (expQuadLinearWeight u s x) ∂P`. -/
def tiltUnnorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (P : Measure E) (h : E → ℝ) (u : E) (s : ℝ) : ℝ :=
  ∫ x, h x * Real.exp (expQuadLinearWeight u s x) ∂P

/-- Defining formula for `PaperLib.ProbabilityTheory.tiltUnnorm`. -/
theorem tiltUnnorm_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (P : Measure E) (h : E → ℝ) (u : E) (s : ℝ) :
    tiltUnnorm P h u s = ∫ x, h x * Real.exp (expQuadLinearWeight u s x) ∂P := by rfl

/-- For the constant integrand `1`, `tiltUnnorm P (fun _ ↦ 1) u s` equals `expQuadPartition P u s`.
-/
@[simp, grind =]
theorem tiltUnnorm_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (P : Measure E) (u : E) (s : ℝ) :
    tiltUnnorm P (fun _ ↦ 1) u s = expQuadPartition P u s := by
  simp [tiltUnnorm_def, expQuadPartition_def]

/-- Expectation under `expQuadLinearTilt P u s` written as the ratio
`tiltUnnorm P h u s / expQuadPartition P u s`. -/
theorem integral_expQuadLinearTilt_eq_tiltUnnorm_div {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (P : Measure E) (h : E → ℝ) (u : E) (s : ℝ) :
    ∫ x, h x ∂(expQuadLinearTilt P u s) = tiltUnnorm P h u s / expQuadPartition P u s := by
  rw [integral_expQuadLinearTilt_eq_div, tiltUnnorm_def, expQuadPartition_def, div_eq_inv_mul]
  simp only [smul_eq_mul, mul_comm]

private lemma one_add_pow_le {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    (1 + a) ^ m ≤ 2 ^ m * (1 + a ^ m) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hprod : 0 ≤ (1 - a) * (1 - a ^ m) := by
      rcases le_or_gt a 1 with ha1 | ha1
      · exact mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr (pow_le_one₀ ha ha1))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha1.le)
          (sub_nonpos.mpr (one_le_pow₀ ha1.le))
    have hstep : 1 + a + a ^ m + a ^ (m + 1) ≤ 2 * (1 + a ^ (m + 1)) := by
      have hid : 2 * (1 + a ^ (m + 1)) - (1 + a + a ^ m + a ^ (m + 1)) =
          (1 - a) * (1 - a ^ m) := by ring
      linarith
    calc (1 + a) ^ (m + 1)
        = (1 + a) * (1 + a) ^ m := pow_succ' (1 + a) m
      _ ≤ (1 + a) * (2 ^ m * (1 + a ^ m)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = 2 ^ m * (1 + a + a ^ m + a ^ (m + 1)) := by ring
      _ ≤ 2 ^ m * (2 * (1 + a ^ (m + 1))) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 2 ^ (m + 1) * (1 + a ^ (m + 1)) := by ring

private lemma norm_pow_mul_expQuadLinearWeight_le_on_nhds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u y : E} {s r : ℝ} (hs : 0 < s) (hy : ‖y - u‖ ≤ 1)
    (hr : s / 2 ≤ r) (k : ℕ) (x : E) :
    ‖x‖ ^ k * Real.exp (expQuadLinearWeight y r x) ≤
      Real.exp ((‖u‖ + 1) ^ 2 / (s / 2)) * (1 + (k.factorial : ℝ) / (s / 8) ^ k) := by
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hy_norm : ‖y‖ ≤ ‖u‖ + 1 := by
    calc ‖y‖ = ‖(y - u) + u‖ := by abel_nf
      _ ≤ ‖y - u‖ + ‖u‖ := norm_add_le _ _
      _ ≤ 1 + ‖u‖ := by linarith
      _ = ‖u‖ + 1 := add_comm _ _
  have h1 : Real.exp (‖y‖ ^ 2 / r) ≤ Real.exp ((‖u‖ + 1) ^ 2 / (s / 2)) :=
    Real.exp_le_exp.mpr (div_le_div₀ (by positivity)
      (pow_le_pow_left₀ (norm_nonneg y) hy_norm 2) (by positivity) hr)
  have h2 : 1 + (k.factorial : ℝ) / (r / 4) ^ k ≤ 1 + (k.factorial : ℝ) / (s / 8) ^ k := by
    have hpow : (s / 8) ^ k ≤ (r / 4) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    exact add_le_add_right (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hpow) 1
  exact (norm_pow_mul_expQuadLinearWeight_le y hr_pos k x).trans
    (mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le)

/-- Integrability of `x ↦ h x * exp (expQuadLinearWeight u s x)` for any finite Borel measure `P`,
`s > 0`, and polynomially bounded `h`. -/
theorem integrable_mul_expQuadLinearWeight {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure E) [IsFiniteMeasure P] (u : E) {s : ℝ} (hs : 0 < s)
    {h : E → ℝ} (hh_meas : AEStronglyMeasurable h P)
    {C : ℝ} (hC : 0 ≤ C) {m : ℕ} (hh_bound : ∀ x, |h x| ≤ C * (1 + ‖x‖) ^ m) :
    Integrable (fun x ↦ h x * Real.exp (expQuadLinearWeight u s x)) P := by
  have hdom : Integrable (fun x : E ↦
      (C * 2 ^ m) * (Real.exp (expQuadLinearWeight u s x) +
        ‖x‖ ^ m * Real.exp (expQuadLinearWeight u s x))) P :=
    ((integrable_expQuadLinearWeight P u hs).add
      (integrable_norm_pow_mul_expQuadLinearWeight P u hs m)).const_mul (C * 2 ^ m)
  refine hdom.mono' (hh_meas.mul (measurable_expQuadLinearWeight u s).exp.aestronglyMeasurable)
    (ae_of_all P fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |h x| * Real.exp (expQuadLinearWeight u s x)
      ≤ (C * (1 + ‖x‖) ^ m) * Real.exp (expQuadLinearWeight u s x) :=
        mul_le_mul_of_nonneg_right (hh_bound x) (Real.exp_pos _).le
    _ ≤ (C * (2 ^ m * (1 + ‖x‖ ^ m))) * Real.exp (expQuadLinearWeight u s x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (one_add_pow_le (norm_nonneg x) m) hC) (Real.exp_pos _).le
    _ = (C * 2 ^ m) * (Real.exp (expQuadLinearWeight u s x) +
          ‖x‖ ^ m * Real.exp (expQuadLinearWeight u s x)) := by ring

private lemma hasFDerivAt_expQuadLinearWeight_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y x : E) (s : ℝ) :
    HasFDerivAt (fun z : E ↦ expQuadLinearWeight z s x) (innerSL ℝ x) y := by
  have h1 : HasFDerivAt (fun z : E ↦ ⟪x, z⟫_ℝ) (innerSL ℝ x) y := (innerSL ℝ x).hasFDerivAt
  have h2 : (fun z : E ↦ ⟪x, z⟫_ℝ - (s / 2) * ‖x‖ ^ 2) =
      fun z : E ↦ expQuadLinearWeight z s x := by
    ext z
    rw [expQuadLinearWeight_def, real_inner_comm]
  rw [← h2]
  exact h1.sub_const ((s / 2) * ‖x‖ ^ 2)

/-- Spatial Fréchet differentiability of `u ↦ tiltUnnorm P h u s` for `s > 0`. -/
theorem hasFDerivAt_tiltUnnorm {ι : Type*} [Fintype ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s)
    {h : EuclideanSpace ℝ ι → ℝ} (hh_meas : AEStronglyMeasurable h P)
    {C : ℝ} (hC : 0 ≤ C) {m : ℕ} (hh_bound : ∀ x, |h x| ≤ C * (1 + ‖x‖) ^ m) :
    HasFDerivAt (fun y ↦ tiltUnnorm P h y s)
      (∫ x, (h x * Real.exp (expQuadLinearWeight u s x)) • (innerSL ℝ x) ∂P) u := by
  let E := EuclideanSpace ℝ ι
  let F : E → E → ℝ := fun y x ↦ h x * Real.exp (expQuadLinearWeight y s x)
  let F' : E → E → (E →L[ℝ] ℝ) :=
    fun y x ↦ (h x * Real.exp (expQuadLinearWeight y s x)) • (innerSL ℝ x)
  let B₀ : ℝ := Real.exp ((‖u‖ + 1) ^ 2 / (s / 2)) * 2
  let B₁ : ℝ := Real.exp ((‖u‖ + 1) ^ 2 / (s / 2)) *
    (1 + ((m + 1).factorial : ℝ) / (s / 8) ^ (m + 1))
  let K : ℝ := C * 2 ^ (m + 1) * (B₀ + B₁)
  have hF_meas : ∀ᶠ y in 𝓝 u, AEStronglyMeasurable (F y) P :=
    Eventually.of_forall fun y ↦
      hh_meas.mul (measurable_expQuadLinearWeight y s).exp.aestronglyMeasurable
  have hF_int : Integrable (F u) P :=
    integrable_mul_expQuadLinearWeight P u hs hh_meas hC hh_bound
  have hF'_meas : AEStronglyMeasurable (F' u) P :=
    (hh_meas.mul (measurable_expQuadLinearWeight u s).exp.aestronglyMeasurable).smul
      (innerSL ℝ).continuous.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂P, ∀ y ∈ Metric.ball u 1, ‖F' y x‖ ≤ K := by
    refine ae_of_all P fun x y hy ↦ ?_
    have hy_le : ‖y - u‖ ≤ 1 := (Metric.mem_ball.mp hy).le
    have hinner_norm : ‖(innerSL ℝ x : E →L[ℝ] ℝ)‖ = ‖x‖ := innerSL_apply_norm ℝ x
    have hpow_le : (1 + ‖x‖) ^ m * ‖x‖ ≤ 2 ^ (m + 1) * (1 + ‖x‖ ^ (m + 1)) := by
      calc (1 + ‖x‖) ^ m * ‖x‖
          ≤ (1 + ‖x‖) ^ m * (1 + ‖x‖) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (1 + ‖x‖) ^ (m + 1) := (pow_succ (1 + ‖x‖) m).symm
        _ ≤ 2 ^ (m + 1) * (1 + ‖x‖ ^ (m + 1)) := one_add_pow_le (norm_nonneg x) (m + 1)
    have h0 := norm_pow_mul_expQuadLinearWeight_le_on_nhds (s := s) (r := s) hs hy_le
      (by linarith) 0 x
    have hm1 := norm_pow_mul_expQuadLinearWeight_le_on_nhds (s := s) (r := s) hs hy_le
      (by linarith) (m + 1) x
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one] at h0
    have h0' : Real.exp (expQuadLinearWeight y s x) ≤ B₀ := by
      refine h0.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      norm_num
    have hsum : (1 + ‖x‖ ^ (m + 1)) * Real.exp (expQuadLinearWeight y s x) ≤ B₀ + B₁ := by
      calc (1 + ‖x‖ ^ (m + 1)) * Real.exp (expQuadLinearWeight y s x)
          = Real.exp (expQuadLinearWeight y s x) +
              ‖x‖ ^ (m + 1) * Real.exp (expQuadLinearWeight y s x) := by ring
        _ ≤ B₀ + B₁ := add_le_add h0' hm1
    calc ‖F' y x‖
        = ‖h x * Real.exp (expQuadLinearWeight y s x)‖ * ‖(innerSL ℝ x : E →L[ℝ] ℝ)‖ :=
          norm_smul _ _
      _ = |h x| * ‖x‖ * Real.exp (expQuadLinearWeight y s x) := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hinner_norm]; ring
      _ ≤ (C * (1 + ‖x‖) ^ m * ‖x‖) * Real.exp (expQuadLinearWeight y s x) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hh_bound x) (norm_nonneg x)) (Real.exp_pos _).le
      _ = C * ((1 + ‖x‖) ^ m * ‖x‖) * Real.exp (expQuadLinearWeight y s x) := by ring
      _ ≤ (C * (2 ^ (m + 1) * (1 + ‖x‖ ^ (m + 1)))) * Real.exp (expQuadLinearWeight y s x) := by
          gcongr
      _ = C * 2 ^ (m + 1) * ((1 + ‖x‖ ^ (m + 1)) * Real.exp (expQuadLinearWeight y s x)) := by
          ring
      _ ≤ C * 2 ^ (m + 1) * (B₀ + B₁) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  have h_diff : ∀ᵐ x ∂P, ∀ y ∈ Metric.ball u 1, HasFDerivAt (fun z ↦ F z x) (F' y x) y := by
    refine ae_of_all P fun x y _ ↦ ?_
    have hexp := (Real.hasDerivAt_exp (expQuadLinearWeight y s x)).comp_hasFDerivAt y
      (hasFDerivAt_expQuadLinearWeight_left y x s)
    refine (hexp.const_mul (h x)).congr_fderiv ?_
    ext v
    simp [F', smul_smul]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds u zero_lt_one)
    hF_meas hF_int hF'_meas h_bound (integrable_const K) h_diff

/-- Spatial differentiability of `u ↦ tiltUnnorm P h u s` for `s > 0`. -/
theorem differentiableAt_tiltUnnorm {ι : Type*} [Fintype ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s)
    {h : EuclideanSpace ℝ ι → ℝ} (hh_meas : AEStronglyMeasurable h P)
    {C : ℝ} (hC : 0 ≤ C) {m : ℕ} (hh_bound : ∀ x, |h x| ≤ C * (1 + ‖x‖) ^ m) :
    DifferentiableAt ℝ (fun y ↦ tiltUnnorm P h y s) u :=
  (hasFDerivAt_tiltUnnorm P u hs hh_meas hC hh_bound).differentiableAt

/-- Coordinate partial derivative `eucCoordPartial k (fun y ↦ tiltUnnorm P h y s) u`. -/
theorem eucCoordPartial_tiltUnnorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s)
    {h : EuclideanSpace ℝ ι → ℝ} (hh_meas : AEStronglyMeasurable h P)
    {C : ℝ} (hC : 0 ≤ C) {m : ℕ} (hh_bound : ∀ x, |h x| ≤ C * (1 + ‖x‖) ^ m) (k : ι) :
    eucCoordPartial k (fun y ↦ tiltUnnorm P h y s) u =
      tiltUnnorm P (fun x ↦ h x * x k) u s := by
  let E := EuclideanSpace ℝ ι
  let F' : E → (E →L[ℝ] ℝ) :=
    fun x ↦ (h x * Real.exp (expQuadLinearWeight u s x)) • (innerSL ℝ x)
  have hF'_int : Integrable F' P := by
    have hF'_meas : AEStronglyMeasurable F' P :=
      (hh_meas.mul (measurable_expQuadLinearWeight u s).exp.aestronglyMeasurable).smul
        (innerSL ℝ).continuous.aestronglyMeasurable
    have hdom : Integrable (fun x : E ↦
        C * (1 + ‖x‖) ^ (m + 1) * Real.exp (expQuadLinearWeight u s x)) P :=
      integrable_mul_expQuadLinearWeight P u hs
        (aestronglyMeasurable_const.mul ((aestronglyMeasurable_const.add
          continuous_norm.aestronglyMeasurable).pow (m + 1)))
        hC (fun x ↦ by rw [abs_of_nonneg (by positivity)])
    refine hdom.mono' hF'_meas (ae_of_all P fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), innerSL_apply_norm]
    calc |h x| * Real.exp (expQuadLinearWeight u s x) * ‖x‖
        ≤ (C * (1 + ‖x‖) ^ m) * Real.exp (expQuadLinearWeight u s x) * (1 + ‖x‖) := by
          gcongr
          · exact hh_bound x
          · exact le_add_of_nonneg_left zero_le_one
      _ = C * (1 + ‖x‖) ^ (m + 1) * Real.exp (expQuadLinearWeight u s x) := by ring
  rw [eucCoordPartial_def, (hasFDerivAt_tiltUnnorm P u hs hh_meas hC hh_bound).fderiv,
    ContinuousLinearMap.integral_apply hF'_int (EuclideanSpace.single k 1), tiltUnnorm_def]
  refine integral_congr_ae (ae_of_all P fun x ↦ ?_)
  simp only [F', FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  ring

/-- Temporal derivative of `s ↦ tiltUnnorm P h u s` for `s > 0`. -/
theorem hasDerivAt_tiltUnnorm {ι : Type*} [Fintype ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s)
    {h : EuclideanSpace ℝ ι → ℝ} (hh_meas : AEStronglyMeasurable h P)
    {C : ℝ} (hC : 0 ≤ C) {m : ℕ} (hh_bound : ∀ x, |h x| ≤ C * (1 + ‖x‖) ^ m) :
    HasDerivAt (fun r ↦ tiltUnnorm P h u r)
      (-(1 / 2) * tiltUnnorm P (fun x ↦ h x * ‖x‖ ^ 2) u s) s := by
  let E := EuclideanSpace ℝ ι
  let F : ℝ → E → ℝ := fun r x ↦ h x * Real.exp (expQuadLinearWeight u r x)
  let F' : ℝ → E → ℝ :=
    fun r x ↦ -(1 / 2) * (h x * ‖x‖ ^ 2) * Real.exp (expQuadLinearWeight u r x)
  let B₀ : ℝ := Real.exp ((‖u‖ + 1) ^ 2 / (s / 2)) * 2
  let B₂ : ℝ := Real.exp ((‖u‖ + 1) ^ 2 / (s / 2)) *
    (1 + ((m + 2).factorial : ℝ) / (s / 8) ^ (m + 2))
  let K : ℝ := (1 / 2) * C * 2 ^ (m + 2) * (B₀ + B₂)
  have hF_meas : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable (F r) P :=
    Eventually.of_forall fun r ↦
      hh_meas.mul (measurable_expQuadLinearWeight u r).exp.aestronglyMeasurable
  have hF_int : Integrable (F s) P :=
    integrable_mul_expQuadLinearWeight P u hs hh_meas hC hh_bound
  have hF'_meas : AEStronglyMeasurable (F' s) P :=
    ((hh_meas.mul (continuous_norm.pow 2).aestronglyMeasurable).const_mul (-(1 / 2))).mul
      (measurable_expQuadLinearWeight u s).exp.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂P, ∀ r ∈ Ioo (s / 2) (s + 1), ‖F' r x‖ ≤ K := by
    refine ae_of_all P fun x r hr ↦ ?_
    have hr_ge : s / 2 ≤ r := hr.1.le
    have hpow_le : (1 + ‖x‖) ^ m * ‖x‖ ^ 2 ≤ 2 ^ (m + 2) * (1 + ‖x‖ ^ (m + 2)) := by
      calc (1 + ‖x‖) ^ m * ‖x‖ ^ 2
          ≤ (1 + ‖x‖) ^ m * (1 + ‖x‖) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) 2)
              (by positivity)
        _ = (1 + ‖x‖) ^ (m + 2) := (pow_add (1 + ‖x‖) m 2).symm
        _ ≤ 2 ^ (m + 2) * (1 + ‖x‖ ^ (m + 2)) := one_add_pow_le (norm_nonneg x) (m + 2)
    have h0 := norm_pow_mul_expQuadLinearWeight_le_on_nhds hs
      (by simp : ‖u - u‖ ≤ 1) hr_ge 0 x
    have hm2 := norm_pow_mul_expQuadLinearWeight_le_on_nhds hs
      (by simp : ‖u - u‖ ≤ 1) hr_ge (m + 2) x
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one] at h0
    have h0' : Real.exp (expQuadLinearWeight u r x) ≤ B₀ := by
      refine h0.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      norm_num
    have hsum : (1 + ‖x‖ ^ (m + 2)) * Real.exp (expQuadLinearWeight u r x) ≤ B₀ + B₂ := by
      calc (1 + ‖x‖ ^ (m + 2)) * Real.exp (expQuadLinearWeight u r x)
          = Real.exp (expQuadLinearWeight u r x) +
              ‖x‖ ^ (m + 2) * Real.exp (expQuadLinearWeight u r x) := by ring
        _ ≤ B₀ + B₂ := add_le_add h0' hm2
    rw [Real.norm_eq_abs]
    calc |F' r x|
        = (1 / 2) * (|h x| * ‖x‖ ^ 2) * Real.exp (expQuadLinearWeight u r x) := by
          simp only [F', abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_sq, abs_of_pos (Real.exp_pos _)]
      _ ≤ (1 / 2) * (C * (1 + ‖x‖) ^ m * ‖x‖ ^ 2) * Real.exp (expQuadLinearWeight u r x) := by
          gcongr
          exact hh_bound x
      _ = (1 / 2) * (C * ((1 + ‖x‖) ^ m * ‖x‖ ^ 2)) * Real.exp (expQuadLinearWeight u r x) := by
          ring
      _ ≤ (1 / 2) * (C * (2 ^ (m + 2) * (1 + ‖x‖ ^ (m + 2)))) *
            Real.exp (expQuadLinearWeight u r x) := by
          gcongr
      _ = 1 / 2 * C * 2 ^ (m + 2) *
            ((1 + ‖x‖ ^ (m + 2)) * Real.exp (expQuadLinearWeight u r x)) := by ring
      _ ≤ K := mul_le_mul_of_nonneg_left hsum (by positivity)
  have h_diff : ∀ᵐ x ∂P, ∀ r ∈ Ioo (s / 2) (s + 1), HasDerivAt (fun t ↦ F t x) (F' r x) r := by
    refine ae_of_all P fun x r _ ↦ ?_
    have hw : HasDerivAt (fun t : ℝ ↦ expQuadLinearWeight u t x) (-(1 / 2) * ‖x‖ ^ 2) r := by
      have hlin : HasDerivAt (fun t : ℝ ↦ ⟪u, x⟫_ℝ - (t / 2) * ‖x‖ ^ 2)
          (0 - (1 / 2) * ‖x‖ ^ 2) r :=
        (hasDerivAt_const r ⟪u, x⟫_ℝ).sub (((hasDerivAt_id r).div_const 2).mul_const (‖x‖ ^ 2))
      have heq_fn : (fun t : ℝ ↦ ⟪u, x⟫_ℝ - (t / 2) * ‖x‖ ^ 2) =
          fun t : ℝ ↦ expQuadLinearWeight u t x := by
        ext t
        rw [expQuadLinearWeight_def]
      rw [← heq_fn]
      convert hlin using 1
      ring
    have hexp := (Real.hasDerivAt_exp (expQuadLinearWeight u r x)).comp r hw
    refine (hexp.const_mul (h x)).congr_deriv ?_
    dsimp only [F']
    ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith) (by linarith)) hF_meas hF_int hF'_meas
    h_bound (integrable_const K) h_diff).2
  refine hmain.congr_deriv ?_
  rw [tiltUnnorm_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all P fun x ↦ ?_)
  ring

/-- Laplacian of `y ↦ tiltUnnorm P h y s` at `u` for `s > 0`. -/
theorem laplacian_tiltUnnorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s)
    {h : EuclideanSpace ℝ ι → ℝ} (hh_meas : AEStronglyMeasurable h P)
    {C : ℝ} (hC : 0 ≤ C) {m : ℕ} (hh_bound : ∀ x, |h x| ≤ C * (1 + ‖x‖) ^ m) :
    laplacian (fun y ↦ tiltUnnorm P h y s) u =
      tiltUnnorm P (fun x ↦ h x * ‖x‖ ^ 2) u s := by
  let E := EuclideanSpace ℝ ι
  rw [laplacian_def]
  have hcoord (k : ι) :
      eucCoordPartial k (eucCoordPartial k (fun y ↦ tiltUnnorm P h y s)) u =
        tiltUnnorm P (fun x ↦ h x * x k ^ 2) u s := by
    have hfun : eucCoordPartial k (fun y ↦ tiltUnnorm P h y s) =
        fun y ↦ tiltUnnorm P (fun x ↦ h x * x k) y s :=
      funext fun y ↦ eucCoordPartial_tiltUnnorm P y hs hh_meas hC hh_bound k
    rw [hfun]
    have hk_meas : AEStronglyMeasurable (fun x : E ↦ h x * x k) P :=
      hh_meas.mul (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) k).aestronglyMeasurable
    have hk_bound : ∀ x : E, |h x * x k| ≤ C * (1 + ‖x‖) ^ (m + 1) := fun x ↦ by
      rw [abs_mul]
      have hxk : |x k| ≤ 1 + ‖x‖ :=
        (PiLp.norm_apply_le x k).trans (le_add_of_nonneg_left zero_le_one)
      calc |h x| * |x k| ≤ C * (1 + ‖x‖) ^ m * (1 + ‖x‖) :=
            mul_le_mul (hh_bound x) hxk (abs_nonneg _) (by positivity)
        _ = C * (1 + ‖x‖) ^ (m + 1) := by ring
    simpa only [mul_assoc, sq] using
      eucCoordPartial_tiltUnnorm P u hs hk_meas hC hk_bound k
  simp_rw [hcoord, tiltUnnorm_def]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (ae_of_all P fun x ↦ ?_)
    dsimp only
    rw [← Finset.sum_mul, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
  · intro k _
    have hk2_meas : AEStronglyMeasurable (fun x : E ↦ h x * x k ^ 2) P :=
      hh_meas.mul ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) k).pow 2).aestronglyMeasurable
    have hk2_bound : ∀ x : E, |h x * x k ^ 2| ≤ C * (1 + ‖x‖) ^ (m + 2) := fun x ↦ by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (x k)), ← sq_abs]
      have hxk : |x k| ^ 2 ≤ (1 + ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _)
          ((PiLp.norm_apply_le x k).trans (le_add_of_nonneg_left zero_le_one)) 2
      calc |h x| * |x k| ^ 2 ≤ C * (1 + ‖x‖) ^ m * (1 + ‖x‖) ^ 2 :=
            mul_le_mul (hh_bound x) hxk (sq_nonneg _) (by positivity)
        _ = C * (1 + ‖x‖) ^ (m + 2) := by ring
    exact integrable_mul_expQuadLinearWeight P u hs hk2_meas hC hk2_bound

/-- Backward heat equation for `tiltUnnorm P h u s` at `s > 0`. -/
theorem hasDerivAt_tiltUnnorm_eq_neg_half_laplacian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s)
    {h : EuclideanSpace ℝ ι → ℝ} (hh_meas : AEStronglyMeasurable h P)
    {C : ℝ} (hC : 0 ≤ C) {m : ℕ} (hh_bound : ∀ x, |h x| ≤ C * (1 + ‖x‖) ^ m) :
    HasDerivAt (fun r ↦ tiltUnnorm P h u r)
      (-(1 / 2) * laplacian (fun y ↦ tiltUnnorm P h y s) u) s := by
  rw [laplacian_tiltUnnorm P u hs hh_meas hC hh_bound]
  exact hasDerivAt_tiltUnnorm P u hs hh_meas hC hh_bound

/-- **Backward heat equation on `expQuadPartition P u s`** for `s > 0`:
`∂_s expQuadPartition P u s = -(1 / 2) * ∑ i, ∂²_{u_i} expQuadPartition P u s`. -/
theorem hasDerivAt_expQuadPartition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (expQuadPartition P u)
      (-(1 / 2) * laplacian (fun y ↦ expQuadPartition P y s) u) s := by
  have h1 : ∀ x : EuclideanSpace ℝ ι, |(1 : ℝ)| ≤ 1 * (1 + ‖x‖) ^ 0 := fun _ ↦ by norm_num
  have hmain := hasDerivAt_tiltUnnorm_eq_neg_half_laplacian P u hs
    aestronglyMeasurable_const zero_le_one h1
  simpa only [tiltUnnorm_one] using hmain

/-- `deriv` form of the backward heat equation on `expQuadPartition P u s` for `s > 0`. -/
theorem deriv_expQuadPartition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) :
    deriv (expQuadPartition P u) s =
      -(1 / 2) *
        ∑ i : ι, eucCoordPartial i (eucCoordPartial i (fun y ↦ expQuadPartition P y s)) u := by
  rw [(hasDerivAt_expQuadPartition P u hs).deriv, laplacian_def]

end TiltUnnormAndBackwardHeat

section TiltMeanAndCovCalculus

/-- Normalized posterior tilt ratio `tiltUnnorm P h u s / expQuadPartition P u s`. -/
def tiltRatio {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (P : Measure E) (h : E → ℝ) (u : E) (s : ℝ) : ℝ :=
  tiltUnnorm P h u s / expQuadPartition P u s

/-- Defining formula for `PaperLib.ProbabilityTheory.tiltRatio`. -/
theorem tiltRatio_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (P : Measure E) (h : E → ℝ) (u : E) (s : ℝ) :
    tiltRatio P h u s = tiltUnnorm P h u s / expQuadPartition P u s := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.tiltRatio` as a posterior expectation. -/
@[simp, grind =]
theorem tiltRatio_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (P : Measure E) (h : E → ℝ) (u : E) (s : ℝ) :
    tiltRatio P h u s = ∫ x, h x ∂(expQuadLinearTilt P u s) :=
  (integral_expQuadLinearTilt_eq_tiltUnnorm_div P h u s).symm

/-- `tiltMean P u s i` equals `tiltRatio P (fun x ↦ x i) u s` for `s > 0`. -/
theorem tiltMean_apply_eq_tiltRatio {ι : Type*} [Fintype ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) (i : ι) :
    tiltMean P u s i = tiltRatio P (fun x ↦ x i) u s := by
  rw [tiltMean_apply P u hs i, tiltRatio_eq_integral]

/-- `tiltCov P u s i j` equals
`tiltRatio P (fun x ↦ x i * x j) u s - tiltMean P u s i * tiltMean P u s j` for `s > 0`. -/
theorem tiltCov_apply_eq_tiltRatio_sub {ι : Type*} [Fintype ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) (i j : ι) :
    tiltCov P u s i j =
      tiltRatio P (fun x ↦ x i * x j) u s - tiltMean P u s i * tiltMean P u s j := by
  let E := EuclideanSpace ℝ ι
  by_cases hP : P = 0
  · subst hP
    simp [tiltCov_apply, tiltMean_def, expQuadLinearTilt_def]
  · have : NeZero P := ⟨hP⟩
    have hprob : IsProbabilityMeasure (expQuadLinearTilt P u s) :=
      isProbabilityMeasure_expQuadLinearTilt P u hs
    have hmem (a : ι) : MemLp (fun x : E ↦ x a) 2 (expQuadLinearTilt P u s) := by
      refine (memLp_two_iff_integrable_sq_norm
        (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) a).aestronglyMeasurable).mpr ?_
      refine (integrable_norm_pow_expQuadLinearTilt P u hs 2).mono'
        ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) a).norm.pow 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_sq, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le x a) 2
    rw [tiltCov_apply, covariance_eq_sub (hmem i) (hmem j), tiltRatio_eq_integral,
      tiltMean_apply P u hs i, tiltMean_apply P u hs j]
    rfl

private lemma differentiableAt_expQuadPartition_left {ι : Type*} [Fintype ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ (fun y ↦ expQuadPartition P y s) u := by
  have h1 : ∀ x : EuclideanSpace ℝ ι, |(1 : ℝ)| ≤ 1 * (1 + ‖x‖) ^ 0 := fun _ ↦ by norm_num
  have h := differentiableAt_tiltUnnorm P u hs aestronglyMeasurable_const zero_le_one h1
  simpa only [tiltUnnorm_one] using h

private lemma eucCoordPartial_expQuadPartition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) (k : ι) :
    eucCoordPartial k (fun y ↦ expQuadPartition P y s) u =
      expQuadPartition P u s * tiltMean P u s k := by
  have h1 : ∀ x : EuclideanSpace ℝ ι, |(1 : ℝ)| ≤ 1 * (1 + ‖x‖) ^ 0 := fun _ ↦ by norm_num
  have h := eucCoordPartial_tiltUnnorm P u hs aestronglyMeasurable_const zero_le_one h1 k
  simp only [tiltUnnorm_one, one_mul] at h
  rw [h, tiltMean_apply_eq_tiltRatio P u hs k, tiltRatio_def,
    mul_div_cancel₀ _ (expQuadPartition_pos P u hs).ne']

/-- Spatial differentiability of `u ↦ tiltRatio P h u s` for `s > 0`. -/
theorem differentiableAt_tiltRatio {ι : Type*} [Fintype ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s)
    {h : EuclideanSpace ℝ ι → ℝ} (hh_meas : AEStronglyMeasurable h P)
    {C : ℝ} (hC : 0 ≤ C) {m : ℕ} (hh_bound : ∀ x, |h x| ≤ C * (1 + ‖x‖) ^ m) :
    DifferentiableAt ℝ (fun y ↦ tiltRatio P h y s) u := by
  have hdiv : (fun y ↦ tiltRatio P h y s) =
      fun y ↦ tiltUnnorm P h y s * (expQuadPartition P y s)⁻¹ :=
    funext fun y ↦ div_eq_mul_inv _ _
  rw [hdiv]
  exact (differentiableAt_tiltUnnorm P u hs hh_meas hC hh_bound).fun_mul
    ((differentiableAt_expQuadPartition_left P u hs).fun_inv (expQuadPartition_pos P u hs).ne')

/-- Temporal differentiability of `s ↦ tiltRatio P h u s` for `s > 0`. -/
theorem differentiableAt_tiltRatio_time {ι : Type*} [Fintype ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s)
    {h : EuclideanSpace ℝ ι → ℝ} (hh_meas : AEStronglyMeasurable h P)
    {C : ℝ} (hC : 0 ≤ C) {m : ℕ} (hh_bound : ∀ x, |h x| ≤ C * (1 + ‖x‖) ^ m) :
    DifferentiableAt ℝ (fun r ↦ tiltRatio P h u r) s := by
  classical
  exact (hasDerivAt_tiltUnnorm P u hs hh_meas hC hh_bound).differentiableAt.div
    (hasDerivAt_expQuadPartition P u hs).differentiableAt (expQuadPartition_pos P u hs).ne'

/-- Coordinate partial derivative of `y ↦ tiltRatio P h y s` at `u` for `s > 0`. -/
theorem eucCoordPartial_tiltRatio {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s)
    {h : EuclideanSpace ℝ ι → ℝ} (hh_meas : AEStronglyMeasurable h P)
    {C : ℝ} (hC : 0 ≤ C) {m : ℕ} (hh_bound : ∀ x, |h x| ≤ C * (1 + ‖x‖) ^ m) (k : ι) :
    eucCoordPartial k (fun y ↦ tiltRatio P h y s) u =
      tiltRatio P (fun x ↦ h x * x k) u s - tiltRatio P h u s * tiltMean P u s k := by
  let H : EuclideanSpace ℝ ι → ℝ := fun y ↦ tiltUnnorm P h y s
  let Z : EuclideanSpace ℝ ι → ℝ := fun y ↦ expQuadPartition P y s
  have hH : DifferentiableAt ℝ H u := differentiableAt_tiltUnnorm P u hs hh_meas hC hh_bound
  have hZ : DifferentiableAt ℝ Z u := differentiableAt_expQuadPartition_left P u hs
  have hZ_ne : Z u ≠ 0 := (expQuadPartition_pos P u hs).ne'
  have hrat : (fun y ↦ tiltRatio P h y s) = fun y ↦ H y / Z y := rfl
  rw [hrat, eucCoordPartial_div k hH hZ hZ_ne,
    eucCoordPartial_tiltUnnorm P u hs hh_meas hC hh_bound k,
    eucCoordPartial_expQuadPartition P u hs k]
  simp only [tiltRatio_def, H, Z]
  field_simp [hZ_ne]

/-- Spatial differentiability of `u ↦ tiltMean P u s i` for `s > 0`. -/
theorem differentiableAt_tiltMean_apply {ι : Type*} [Fintype ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) (i : ι) :
    DifferentiableAt ℝ (fun y ↦ tiltMean P y s i) u := by
  have heq : (fun y ↦ tiltMean P y s i) = fun y ↦ tiltRatio P (fun x ↦ x i) y s :=
    funext fun y ↦ tiltMean_apply_eq_tiltRatio P y hs i
  rw [heq]
  refine differentiableAt_tiltRatio P u hs
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).aestronglyMeasurable zero_le_one
    (m := 1) fun x ↦ ?_
  rw [one_mul, pow_one]
  exact (PiLp.norm_apply_le x i).trans (le_add_of_nonneg_left zero_le_one)

/-- Coordinate partial derivative of `tiltMean`:
`eucCoordPartial k (fun y ↦ tiltMean P y s i) u = tiltCov P u s i k`. -/
theorem eucCoordPartial_tiltMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) (i k : ι) :
    eucCoordPartial k (fun y ↦ tiltMean P y s i) u = tiltCov P u s i k := by
  have heq : (fun y ↦ tiltMean P y s i) = fun y ↦ tiltRatio P (fun x ↦ x i) y s :=
    funext fun y ↦ tiltMean_apply_eq_tiltRatio P y hs i
  rw [heq]
  have hcp := eucCoordPartial_tiltRatio P u hs
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).aestronglyMeasurable zero_le_one
    (m := 1) (fun x ↦ by
      rw [one_mul, pow_one]
      exact (PiLp.norm_apply_le x i).trans (le_add_of_nonneg_left zero_le_one)) k
  rw [hcp, ← tiltMean_apply_eq_tiltRatio P u hs i, tiltCov_apply_eq_tiltRatio_sub P u hs i k]

private lemma aestronglyMeasurable_coord_mul {ι : Type*} [Finite ι]
    (P : Measure (EuclideanSpace ℝ ι)) (i j : ι) :
    AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦ x i * x j) P := by
  have := Fintype.ofFinite ι
  exact (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).aestronglyMeasurable.mul
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).aestronglyMeasurable

private lemma coord_mul_bound {ι : Type*} [Fintype ι] (i j : ι) (x : EuclideanSpace ℝ ι) :
    |x i * x j| ≤ 1 * (1 + ‖x‖) ^ 2 := by
  rw [one_mul, abs_mul, sq]
  exact mul_le_mul ((PiLp.norm_apply_le x i).trans (le_add_of_nonneg_left zero_le_one))
    ((PiLp.norm_apply_le x j).trans (le_add_of_nonneg_left zero_le_one)) (abs_nonneg _)
    (by positivity)

/-- Spatial differentiability of `u ↦ tiltCov P u s i j` for `s > 0`. -/
theorem differentiableAt_tiltCov_apply {ι : Type*} [Fintype ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) (i j : ι) :
    DifferentiableAt ℝ (fun y ↦ tiltCov P y s i j) u := by
  have heq : (fun y ↦ tiltCov P y s i j) =
      fun y ↦ tiltRatio P (fun x ↦ x i * x j) y s - tiltMean P y s i * tiltMean P y s j :=
    funext fun y ↦ tiltCov_apply_eq_tiltRatio_sub P y hs i j
  rw [heq]
  exact (differentiableAt_tiltRatio P u hs (aestronglyMeasurable_coord_mul P i j) zero_le_one
    (coord_mul_bound i j)).sub ((differentiableAt_tiltMean_apply P u hs i).mul
      (differentiableAt_tiltMean_apply P u hs j))

/-- Coordinate partial derivative of `tiltCov` as the third central moment under
`expQuadLinearTilt P u s`. -/
theorem eucCoordPartial_tiltCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) (i j k : ι) :
    eucCoordPartial k (fun y ↦ tiltCov P y s i j) u =
      ∫ x, (x i - tiltMean P u s i) * (x j - tiltMean P u s j) * (x k - tiltMean P u s k)
        ∂(expQuadLinearTilt P u s) := by
  let E := EuclideanSpace ℝ ι
  let μ := expQuadLinearTilt P u s
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_expQuadLinearTilt P u hs
  have heq : (fun y ↦ tiltCov P y s i j) =
      fun y ↦ tiltRatio P (fun x ↦ x i * x j) y s - tiltMean P y s i * tiltMean P y s j :=
    funext fun y ↦ tiltCov_apply_eq_tiltRatio_sub P y hs i j
  have h1 : DifferentiableAt ℝ (fun y ↦ tiltRatio P (fun x ↦ x i * x j) y s) u :=
    differentiableAt_tiltRatio P u hs (aestronglyMeasurable_coord_mul P i j) zero_le_one
      (coord_mul_bound i j)
  have h2 : DifferentiableAt ℝ (fun y ↦ tiltMean P y s i * tiltMean P y s j) u :=
    (differentiableAt_tiltMean_apply P u hs i).fun_mul (differentiableAt_tiltMean_apply P u hs j)
  have hsub : eucCoordPartial k (fun y ↦ tiltCov P y s i j) u =
      eucCoordPartial k (fun y ↦ tiltRatio P (fun x ↦ x i * x j) y s) u -
        (eucCoordPartial k (fun y ↦ tiltMean P y s i) u * tiltMean P u s j +
          tiltMean P u s i * eucCoordPartial k (fun y ↦ tiltMean P y s j) u) := by
    rw [heq, eucCoordPartial_sub k h1 h2, eucCoordPartial_mul k
      (differentiableAt_tiltMean_apply P u hs i) (differentiableAt_tiltMean_apply P u hs j)]
  have hcp_rat := eucCoordPartial_tiltRatio P u hs
    (aestronglyMeasurable_coord_mul P i j) zero_le_one (coord_mul_bound i j) k
  rw [hsub, hcp_rat,
    eucCoordPartial_tiltMean P u hs i k, eucCoordPartial_tiltMean P u hs j k,
    tiltCov_apply_eq_tiltRatio_sub P u hs i k, tiltCov_apply_eq_tiltRatio_sub P u hs j k,
    tiltRatio_eq_integral, tiltRatio_eq_integral, tiltRatio_eq_integral, tiltRatio_eq_integral]
  have hint_pow (n : ℕ) : Integrable (fun x : E ↦ ‖x‖ ^ n) μ :=
    integrable_norm_pow_expQuadLinearTilt P u hs n
  have hint1 (a : ι) : Integrable (fun x : E ↦ x a) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).integrable_comp (integrable_id_expQuadLinearTilt P u hs)
  have hint2 (a b : ι) : Integrable (fun x : E ↦ x a * x b) μ := by
    refine (hint_pow 2).mono' ((hint1 a).aestronglyMeasurable.mul (hint1 b).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (PiLp.norm_apply_le x a) (PiLp.norm_apply_le x b) (abs_nonneg _)
      (norm_nonneg x)).trans (le_of_eq (sq ‖x‖).symm)
  have hint3 : Integrable (fun x : E ↦ x i * x j * x k) μ := by
    refine (hint_pow 3).mono' ((hint2 i j).aestronglyMeasurable.mul (hint1 k).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |x i| * |x j| * |x k| ≤ ‖x‖ * ‖x‖ * ‖x‖ :=
          mul_le_mul (mul_le_mul (PiLp.norm_apply_le x i) (PiLp.norm_apply_le x j) (abs_nonneg _)
            (norm_nonneg x)) (PiLp.norm_apply_le x k) (abs_nonneg _) (by positivity)
      _ = ‖x‖ ^ 3 := by ring
  let mi := tiltMean P u s i
  let mj := tiltMean P u s j
  let mk := tiltMean P u s k
  change _ = ∫ x : E, (x i - mi) * (x j - mj) * (x k - mk) ∂μ
  have hexp : (fun x : E ↦ (x i - mi) * (x j - mj) * (x k - mk)) =
      fun x : E ↦ x i * x j * x k + (-(mk * (x i * x j)) +
        (-(mj * (x i * x k)) + (-(mi * (x j * x k)) +
          (mj * mk * x i + (mi * mk * x j + (mi * mj * x k + (-(mi * mj * mk)))))))) := by
    ext x
    ring
  rw [hexp]
  have h1' : Integrable (fun x : E ↦ -(mk * (x i * x j))) μ := ((hint2 i j).const_mul mk).neg
  have h2' : Integrable (fun x : E ↦ -(mj * (x i * x k))) μ := ((hint2 i k).const_mul mj).neg
  have h3' : Integrable (fun x : E ↦ -(mi * (x j * x k))) μ := ((hint2 j k).const_mul mi).neg
  have h4' : Integrable (fun x : E ↦ mj * mk * x i) μ := (hint1 i).const_mul _
  have h5' : Integrable (fun x : E ↦ mi * mk * x j) μ := (hint1 j).const_mul _
  have h6' : Integrable (fun x : E ↦ mi * mj * x k) μ := (hint1 k).const_mul _
  have h7' : Integrable (fun _ : E ↦ -(mi * mj * mk)) μ := integrable_const _
  have hint_rhs : ∫ x : E, x i * x j * x k + (-(mk * (x i * x j)) +
      (-(mj * (x i * x k)) + (-(mi * (x j * x k)) +
        (mj * mk * x i + (mi * mk * x j + (mi * mj * x k + (-(mi * mj * mk)))))))) ∂μ =
      (∫ x : E, x i * x j * x k ∂μ) + (-(mk * ∫ x : E, x i * x j ∂μ) +
        (-(mj * ∫ x : E, x i * x k ∂μ) + (-(mi * ∫ x : E, x j * x k ∂μ) +
          (mj * mk * ∫ x : E, x i ∂μ + (mi * mk * ∫ x : E, x j ∂μ +
            (mi * mj * ∫ x : E, x k ∂μ + (-(mi * mj * mk)))))))) := by
    rw [integral_add hint3]
    · rw [integral_add h1']
      · rw [integral_add h2']
        · rw [integral_add h3']
          · rw [integral_add h4']
            · rw [integral_add h5']
              · rw [integral_add h6' h7']
                simp only [integral_neg, integral_const_mul, integral_const,
                  probReal_univ, one_smul]
              · exact h6'.add h7'
            · exact h5'.add (h6'.add h7')
          · exact h4'.add (h5'.add (h6'.add h7'))
        · exact h3'.add (h4'.add (h5'.add (h6'.add h7')))
      · exact h2'.add (h3'.add (h4'.add (h5'.add (h6'.add h7'))))
    · exact h1'.add (h2'.add (h3'.add (h4'.add (h5'.add (h6'.add h7')))))
  rw [hint_rhs]
  have hmi : ∫ x, x i ∂μ = mi := (tiltMean_apply P u hs i).symm
  have hmj : ∫ x, x j ∂μ = mj := (tiltMean_apply P u hs j).symm
  have hmk : ∫ x, x k ∂μ = mk := (tiltMean_apply P u hs k).symm
  rw [hmi, hmj, hmk]
  ring

private noncomputable def genOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → ℝ → ℝ)
    (u : EuclideanSpace ℝ ι) (s : ℝ) : ℝ :=
  deriv (fun r ↦ f u r) s + ∑ k : ι, v k * eucCoordPartial k (fun y ↦ f y s) u +
    (1 / 2) * laplacian (fun y ↦ f y s) u

private lemma genOp_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) (f g : EuclideanSpace ℝ ι → ℝ → ℝ)
    (u : EuclideanSpace ℝ ι) (s : ℝ)
    (hf_t : DifferentiableAt ℝ (f u) s) (hg_t : DifferentiableAt ℝ (g u) s)
    (hf_u : ∀ y, DifferentiableAt ℝ (fun z ↦ f z s) y)
    (hg_u : ∀ y, DifferentiableAt ℝ (fun z ↦ g z s) y)
    (hf_uu : ∀ k, DifferentiableAt ℝ (fun y ↦ eucCoordPartial k (fun z ↦ f z s) y) u)
    (hg_uu : ∀ k, DifferentiableAt ℝ (fun y ↦ eucCoordPartial k (fun z ↦ g z s) y) u) :
    genOp v (fun y r ↦ f y r * g y r) u s =
      genOp v f u s * g u s + f u s * genOp v g u s +
        ∑ k : ι, eucCoordPartial k (fun y ↦ f y s) u * eucCoordPartial k (fun y ↦ g y s) u := by
  have hd_t : deriv (fun r ↦ f u r * g u r) s = deriv (f u) s * g u s + f u s * deriv (g u) s :=
    deriv_mul hf_t hg_t
  have hcp_fn (k : ι) : eucCoordPartial k (fun z ↦ f z s * g z s) =
      fun y ↦ eucCoordPartial k (fun z ↦ f z s) y * g y s +
        f y s * eucCoordPartial k (fun z ↦ g z s) y :=
    funext fun y ↦ eucCoordPartial_mul k (hf_u y) (hg_u y)
  have hd2 (k : ι) : eucCoordPartial k (eucCoordPartial k (fun z ↦ f z s * g z s)) u =
      eucCoordPartial k (eucCoordPartial k (fun z ↦ f z s)) u * g u s +
        2 * (eucCoordPartial k (fun z ↦ f z s) u * eucCoordPartial k (fun z ↦ g z s) u) +
        f u s * eucCoordPartial k (eucCoordPartial k (fun z ↦ g z s)) u := by
    rw [hcp_fn k,
      eucCoordPartial_add k ((hf_uu k).fun_mul (hg_u u)) ((hf_u u).fun_mul (hg_uu k)),
      eucCoordPartial_mul k (hf_uu k) (hg_u u), eucCoordPartial_mul k (hf_u u) (hg_uu k)]
    ring
  simp only [genOp, laplacian_def, hd_t]
  have hsum1 : ∑ k : ι, v k * eucCoordPartial k (fun y ↦ f y s * g y s) u =
      ∑ k : ι, (v k * eucCoordPartial k (fun z ↦ f z s) u * g u s +
        f u s * (v k * eucCoordPartial k (fun z ↦ g z s) u)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcp_fn k]
    ring
  have hsum2 : (1 / 2) * ∑ i : ι, eucCoordPartial i (eucCoordPartial i (fun y ↦ f y s * g y s)) u =
      ∑ i : ι, ((1 / 2 * eucCoordPartial i (eucCoordPartial i (fun z ↦ f z s)) u) * g u s +
        f u s * (1 / 2 * eucCoordPartial i (eucCoordPartial i (fun z ↦ g z s)) u) +
        eucCoordPartial i (fun z ↦ f z s) u * eucCoordPartial i (fun z ↦ g z s) u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hd2 k]
    ring
  rw [hsum1, hsum2, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  have hg_sum : ∑ i : ι, f u s * (1 / 2 * eucCoordPartial i (eucCoordPartial i (fun z ↦ g z s)) u) =
      f u s * (1 / 2 * ∑ i : ι, eucCoordPartial i (eucCoordPartial i (fun z ↦ g z s)) u) := by
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hg_sum]
  dsimp only
  ring

private lemma genOp_tiltRatio {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s)
    {h : EuclideanSpace ℝ ι → ℝ} (hh_meas : AEStronglyMeasurable h P)
    {C : ℝ} (hC : 0 ≤ C) {m : ℕ} (hh_bound : ∀ x, |h x| ≤ C * (1 + ‖x‖) ^ m) :
    genOp (tiltMean P u s) (tiltRatio P h) u s = 0 := by
  let E := EuclideanSpace ℝ ι
  let Q : E → ℝ → ℝ := tiltRatio P h
  let Z : E → ℝ → ℝ := fun y r ↦ expQuadPartition P y r
  let H : E → ℝ → ℝ := fun y r ↦ tiltUnnorm P h y r
  let mv : E := tiltMean P u s
  have hZ_pos : 0 < Z u s := expQuadPartition_pos P u hs
  have h1 : ∀ x : E, |(1 : ℝ)| ≤ 1 * (1 + ‖x‖) ^ 0 := fun _ ↦ by norm_num
  have hQ_t : DifferentiableAt ℝ (Q u) s :=
    differentiableAt_tiltRatio_time P u hs hh_meas hC hh_bound
  have hZ_t : DifferentiableAt ℝ (Z u) s := (hasDerivAt_expQuadPartition P u hs).differentiableAt
  have hQ_u : ∀ y, DifferentiableAt ℝ (fun z ↦ Q z s) y := fun y ↦
    differentiableAt_tiltRatio P y hs hh_meas hC hh_bound
  have hZ_u : ∀ y, DifferentiableAt ℝ (fun z ↦ Z z s) y := fun y ↦
    differentiableAt_expQuadPartition_left P y hs
  have hQ_uu : ∀ k, DifferentiableAt ℝ (fun y ↦ eucCoordPartial k (fun z ↦ Q z s) y) u := by
    intro k
    have hfun : eucCoordPartial k (fun z ↦ Q z s) =
        fun y ↦ tiltRatio P (fun x ↦ h x * x k) y s - tiltRatio P h y s * tiltMean P y s k :=
      funext fun y ↦ eucCoordPartial_tiltRatio P y hs hh_meas hC hh_bound k
    rw [hfun]
    have hk_meas : AEStronglyMeasurable (fun x : E ↦ h x * x k) P :=
      hh_meas.mul (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) k).aestronglyMeasurable
    have hk_bound : ∀ x : E, |h x * x k| ≤ C * (1 + ‖x‖) ^ (m + 1) := fun x ↦ by
      rw [abs_mul]
      calc |h x| * |x k| ≤ C * (1 + ‖x‖) ^ m * (1 + ‖x‖) :=
            mul_le_mul (hh_bound x) ((PiLp.norm_apply_le x k).trans
              (le_add_of_nonneg_left zero_le_one)) (abs_nonneg _) (by positivity)
        _ = C * (1 + ‖x‖) ^ (m + 1) := by ring
    exact (differentiableAt_tiltRatio P u hs hk_meas hC hk_bound).sub
      ((hQ_u u).mul (differentiableAt_tiltMean_apply P u hs k))
  have hZ_uu : ∀ k, DifferentiableAt ℝ (fun y ↦ eucCoordPartial k (fun z ↦ Z z s) y) u := by
    intro k
    have hfun : eucCoordPartial k (fun z ↦ Z z s) =
        fun y ↦ tiltUnnorm P (fun x ↦ x k) y s := by
      ext y
      have := eucCoordPartial_tiltUnnorm P y hs aestronglyMeasurable_const zero_le_one h1 k
      simpa only [tiltUnnorm_one, one_mul] using this
    rw [hfun]
    exact differentiableAt_tiltUnnorm P u hs
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) k).aestronglyMeasurable zero_le_one
      (m := 1) (fun x ↦ by
        rw [one_mul, pow_one]
        exact (PiLp.norm_apply_le x k).trans (le_add_of_nonneg_left zero_le_one))
  have hgen_eq : genOp mv (fun y r ↦ Q y r * Z y r) u s = genOp mv H u s := by
    have ht_eq : (fun r ↦ Q u r * Z u r) =ᶠ[𝓝 s] fun r ↦ H u r := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      simp only [Q, Z, H, tiltRatio_def, div_mul_cancel₀ _ (expQuadPartition_pos P u hr).ne']
    have hu_eq : (fun y ↦ Q y s * Z y s) = fun y ↦ H y s :=
      funext fun y ↦ div_mul_cancel₀ _ (expQuadPartition_pos P y hs).ne'
    simp only [genOp]
    rw [ht_eq.deriv_eq, hu_eq]
  have hH_heat : deriv (fun r ↦ H u r) s + (1 / 2) * laplacian (fun y ↦ H y s) u = 0 := by
    rw [(hasDerivAt_tiltUnnorm_eq_neg_half_laplacian P u hs hh_meas hC hh_bound).deriv]
    ring
  have hZ_heat : deriv (fun r ↦ Z u r) s + (1 / 2) * laplacian (fun y ↦ Z y s) u = 0 := by
    rw [(hasDerivAt_expQuadPartition P u hs).deriv]
    ring
  have hcp_H (k : ι) : eucCoordPartial k (fun y ↦ H y s) u =
      eucCoordPartial k (fun y ↦ Q y s) u * Z u s + Q u s * (Z u s * mv k) := by
    have hu_eq : (fun y ↦ H y s) = fun y ↦ Q y s * Z y s :=
      funext fun y ↦ (div_mul_cancel₀ _ (expQuadPartition_pos P y hs).ne').symm
    rw [hu_eq, eucCoordPartial_mul k (hQ_u u) (hZ_u u), eucCoordPartial_expQuadPartition P u hs k]
  have hmul := genOp_mul mv Q Z u s hQ_t hZ_t hQ_u hZ_u hQ_uu hZ_uu
  rw [hgen_eq] at hmul
  have hZ_gen : genOp mv Z u s = Z u s * ∑ k : ι, mv k * mv k := by
    simp only [genOp, add_assoc]
    rw [add_comm _ ((1 / 2) * _), ← add_assoc, hZ_heat, zero_add]
    have hZ_cp (k : ι) : eucCoordPartial k (fun y ↦ Z y s) u = Z u s * mv k :=
      eucCoordPartial_expQuadPartition P u hs k
    simp_rw [hZ_cp]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hH_gen : genOp mv H u s =
      Z u s * ∑ k : ι, mv k * eucCoordPartial k (fun y ↦ Q y s) u +
        Q u s * (Z u s * ∑ k : ι, mv k * mv k) := by
    simp only [genOp, add_assoc]
    rw [add_comm _ ((1 / 2) * _), ← add_assoc, hH_heat, zero_add]
    simp_rw [hcp_H, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hcross : ∑ k : ι, eucCoordPartial k (fun y ↦ Q y s) u * eucCoordPartial k (fun y ↦ Z y s) u =
      Z u s * ∑ k : ι, mv k * eucCoordPartial k (fun y ↦ Q y s) u := by
    have hZ_cp (k : ι) : eucCoordPartial k (fun y ↦ Z y s) u = Z u s * mv k :=
      eucCoordPartial_expQuadPartition P u hs k
    simp_rw [hZ_cp]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hH_gen, hZ_gen, hcross] at hmul
  have hprod_zero : genOp mv Q u s * Z u s = 0 := by linarith
  exact (mul_eq_zero.mp hprod_zero).resolve_right hZ_pos.ne'

/-- Second-order spatial differentiability of `u ↦ tiltRatio P h u s` for `s > 0`. -/
theorem differentiableAt_eucCoordPartial_tiltRatio {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s)
    {h : EuclideanSpace ℝ ι → ℝ} (hh_meas : AEStronglyMeasurable h P)
    {C : ℝ} (hC : 0 ≤ C) {m : ℕ} (hh_bound : ∀ x, |h x| ≤ C * (1 + ‖x‖) ^ m) (k : ι) :
    DifferentiableAt ℝ (fun y ↦ eucCoordPartial k (fun z ↦ tiltRatio P h z s) y) u := by
  let E := EuclideanSpace ℝ ι
  have hfun : eucCoordPartial k (fun z ↦ tiltRatio P h z s) =
      fun y ↦ tiltRatio P (fun x ↦ h x * x k) y s - tiltRatio P h y s * tiltMean P y s k :=
    funext fun y ↦ eucCoordPartial_tiltRatio P y hs hh_meas hC hh_bound k
  rw [hfun]
  have hk_meas : AEStronglyMeasurable (fun x : E ↦ h x * x k) P :=
    hh_meas.mul (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) k).aestronglyMeasurable
  have hk_bound : ∀ x : E, |h x * x k| ≤ C * (1 + ‖x‖) ^ (m + 1) := fun x ↦ by
    rw [abs_mul]
    calc |h x| * |x k| ≤ C * (1 + ‖x‖) ^ m * (1 + ‖x‖) :=
          mul_le_mul (hh_bound x) ((PiLp.norm_apply_le x k).trans
            (le_add_of_nonneg_left zero_le_one)) (abs_nonneg _) (by positivity)
      _ = C * (1 + ‖x‖) ^ (m + 1) := by ring
  exact (differentiableAt_tiltRatio P u hs hk_meas hC hk_bound).sub
    ((differentiableAt_tiltRatio P u hs hh_meas hC hh_bound).mul
      (differentiableAt_tiltMean_apply P u hs k))

/-- Second-order spatial differentiability of `u ↦ tiltCov P u s i j` for `s > 0`. -/
theorem differentiableAt_eucCoordPartial_tiltCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) (i j k : ι) :
    DifferentiableAt ℝ (fun y ↦ eucCoordPartial k (fun z ↦ tiltCov P z s i j) y) u := by
  let E := EuclideanSpace ℝ ι
  let Q₂ : E → ℝ → ℝ := tiltRatio P (fun x ↦ x i * x j)
  let M_i : E → ℝ → ℝ := fun y r ↦ tiltMean P y r i
  let M_j : E → ℝ → ℝ := fun y r ↦ tiltMean P y r j
  have hQ₂_u : ∀ y, DifferentiableAt ℝ (fun z ↦ Q₂ z s) y := fun y ↦
    differentiableAt_tiltRatio P y hs (aestronglyMeasurable_coord_mul P i j) zero_le_one
      (coord_mul_bound i j)
  have hMi_u : ∀ y, DifferentiableAt ℝ (fun z ↦ M_i z s) y := fun y ↦
    differentiableAt_tiltMean_apply P y hs i
  have hMj_u : ∀ y, DifferentiableAt ℝ (fun z ↦ M_j z s) y := fun y ↦
    differentiableAt_tiltMean_apply P y hs j
  have hfun : eucCoordPartial k (fun z ↦ tiltCov P z s i j) =
      fun y ↦ eucCoordPartial k (fun z ↦ Q₂ z s) y -
        (tiltCov P y s i k * M_j y s + M_i y s * tiltCov P y s j k) := by
    ext y
    have heq : (fun z ↦ tiltCov P z s i j) = fun z ↦ Q₂ z s - M_i z s * M_j z s :=
      funext fun z ↦ tiltCov_apply_eq_tiltRatio_sub P z hs i j
    rw [heq]
    change eucCoordPartial k (fun z ↦ Q₂ z s - M_i z s * M_j z s) y = _
    rw [eucCoordPartial_sub k (hQ₂_u y) ((hMi_u y).fun_mul (hMj_u y)),
      eucCoordPartial_mul k (hMi_u y) (hMj_u y)]
    have hci : eucCoordPartial k (fun z ↦ M_i z s) y = tiltCov P y s i k :=
      eucCoordPartial_tiltMean P y hs i k
    have hcj : eucCoordPartial k (fun z ↦ M_j z s) y = tiltCov P y s j k :=
      eucCoordPartial_tiltMean P y hs j k
    rw [hci, hcj]
  rw [hfun]
  have hQ₂_uu : DifferentiableAt ℝ (fun y ↦ eucCoordPartial k (fun z ↦ Q₂ z s) y) u :=
    differentiableAt_eucCoordPartial_tiltRatio P u hs (aestronglyMeasurable_coord_mul P i j)
      zero_le_one (coord_mul_bound i j) k
  exact hQ₂_uu.sub (((differentiableAt_tiltCov_apply P u hs i k).mul (hMj_u u)).add
    ((hMi_u u).mul (differentiableAt_tiltCov_apply P u hs j k)))

/-- Temporal differentiability of `s ↦ tiltMean P u s i` for `s > 0`. -/
theorem differentiableAt_tiltMean_time {ι : Type*} [Fintype ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) (i : ι) :
    DifferentiableAt ℝ (fun r ↦ tiltMean P u r i) s := by
  have heq : (fun r ↦ tiltMean P u r i) =ᶠ[𝓝 s] fun r ↦ tiltRatio P (fun x ↦ x i) u r := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact tiltMean_apply_eq_tiltRatio P u hr i
  refine (differentiableAt_tiltRatio_time P u hs
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).aestronglyMeasurable zero_le_one
    (m := 1) (fun x ↦ ?_)).congr_of_eventuallyEq heq
  rw [one_mul, pow_one]
  exact (PiLp.norm_apply_le x i).trans (le_add_of_nonneg_left zero_le_one)

/-- Temporal differentiability of `s ↦ tiltCov P u s i j` for `s > 0`. -/
theorem differentiableAt_tiltCov_time {ι : Type*} [Fintype ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) (i j : ι) :
    DifferentiableAt ℝ (fun r ↦ tiltCov P u r i j) s := by
  have heq : (fun r ↦ tiltCov P u r i j) =ᶠ[𝓝 s]
      fun r ↦ tiltRatio P (fun x ↦ x i * x j) u r - tiltMean P u r i * tiltMean P u r j := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact tiltCov_apply_eq_tiltRatio_sub P u hr i j
  exact ((differentiableAt_tiltRatio_time P u hs (aestronglyMeasurable_coord_mul P i j) zero_le_one
    (coord_mul_bound i j)).sub ((differentiableAt_tiltMean_time P u hs i).mul
      (differentiableAt_tiltMean_time P u hs j))).congr_of_eventuallyEq heq

/-- Pointwise Fokker–Planck generator identity on `tiltMean`:
`∂_s (tiltMean P u s i) + ⟪tiltMean P u s, ∇ (fun y ↦ tiltMean P y s i) u⟫ + (1 / 2) Δ_u = 0`. -/
theorem generator_tiltMean_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) (i : ι) :
    deriv (fun r ↦ tiltMean P u r i) s +
      ⟪tiltMean P u s, ∇ (fun y ↦ tiltMean P y s i) u⟫_ℝ +
      (1 / 2) * laplacian (fun y ↦ tiltMean P y s i) u = 0 := by
  have ht_eq : (fun r ↦ tiltMean P u r i) =ᶠ[𝓝 s] fun r ↦ tiltRatio P (fun x ↦ x i) u r := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact tiltMean_apply_eq_tiltRatio P u hr i
  have hu_eq : (fun y ↦ tiltMean P y s i) = fun y ↦ tiltRatio P (fun x ↦ x i) y s :=
    funext fun y ↦ tiltMean_apply_eq_tiltRatio P y hs i
  rw [inner_gradient_eq_sum_eucCoordPartial, ht_eq.deriv_eq, hu_eq]
  change genOp (tiltMean P u s) (tiltRatio P (fun x ↦ x i)) u s = 0
  refine genOp_tiltRatio P u hs
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).aestronglyMeasurable zero_le_one
    (m := 1) fun x ↦ ?_
  rw [one_mul, pow_one]
  exact (PiLp.norm_apply_le x i).trans (le_add_of_nonneg_left zero_le_one)

/-- Pointwise Fokker–Planck generator identity on `tiltCov`:
`∂_s (tiltCov P u s i j) + ⟪tiltMean P u s, ∇ (tiltCov_ij) u⟫ + (1 / 2) Δ_u = -(tiltCov^2) i j`. -/
theorem generator_tiltCov_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) (i j : ι) :
    deriv (fun r ↦ tiltCov P u r i j) s +
      ⟪tiltMean P u s, ∇ (fun y ↦ tiltCov P y s i j) u⟫_ℝ +
      (1 / 2) * laplacian (fun y ↦ tiltCov P y s i j) u =
      -(tiltCov P u s ^ 2) i j := by
  let E := EuclideanSpace ℝ ι
  let mv := tiltMean P u s
  let Q₂ : E → ℝ → ℝ := tiltRatio P (fun x ↦ x i * x j)
  let M_i : E → ℝ → ℝ := fun y r ↦ tiltMean P y r i
  let M_j : E → ℝ → ℝ := fun y r ↦ tiltMean P y r j
  have ht_eq : (fun r ↦ tiltCov P u r i j) =ᶠ[𝓝 s] fun r ↦ Q₂ u r - M_i u r * M_j u r := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact tiltCov_apply_eq_tiltRatio_sub P u hr i j
  have hu_eq : (fun y ↦ tiltCov P y s i j) = fun y ↦ Q₂ y s - M_i y s * M_j y s :=
    funext fun y ↦ tiltCov_apply_eq_tiltRatio_sub P y hs i j
  have hQ₂_t : DifferentiableAt ℝ (Q₂ u) s :=
    differentiableAt_tiltRatio_time P u hs (aestronglyMeasurable_coord_mul P i j) zero_le_one
      (coord_mul_bound i j)
  have hMi_t : DifferentiableAt ℝ (M_i u) s := differentiableAt_tiltMean_time P u hs i
  have hMj_t : DifferentiableAt ℝ (M_j u) s := differentiableAt_tiltMean_time P u hs j
  have hQ₂_u : ∀ y, DifferentiableAt ℝ (fun z ↦ Q₂ z s) y := fun y ↦
    differentiableAt_tiltRatio P y hs (aestronglyMeasurable_coord_mul P i j) zero_le_one
      (coord_mul_bound i j)
  have hMi_u : ∀ y, DifferentiableAt ℝ (fun z ↦ M_i z s) y := fun y ↦
    differentiableAt_tiltMean_apply P y hs i
  have hMj_u : ∀ y, DifferentiableAt ℝ (fun z ↦ M_j z s) y := fun y ↦
    differentiableAt_tiltMean_apply P y hs j
  have hMi_uu : ∀ k, DifferentiableAt ℝ (fun y ↦ eucCoordPartial k (fun z ↦ M_i z s) y) u := by
    intro k
    have hfun : eucCoordPartial k (fun z ↦ M_i z s) = fun y ↦ tiltCov P y s i k :=
      funext fun y ↦ eucCoordPartial_tiltMean P y hs i k
    rw [hfun]
    exact differentiableAt_tiltCov_apply P u hs i k
  have hMj_uu : ∀ k, DifferentiableAt ℝ (fun y ↦ eucCoordPartial k (fun z ↦ M_j z s) y) u := by
    intro k
    have hfun : eucCoordPartial k (fun z ↦ M_j z s) = fun y ↦ tiltCov P y s j k :=
      funext fun y ↦ eucCoordPartial_tiltMean P y hs j k
    rw [hfun]
    exact differentiableAt_tiltCov_apply P u hs j k
  have hQ₂_uu : ∀ k, DifferentiableAt ℝ (fun y ↦ eucCoordPartial k (fun z ↦ Q₂ z s) y) u :=
    differentiableAt_eucCoordPartial_tiltRatio P u hs (aestronglyMeasurable_coord_mul P i j)
      zero_le_one (coord_mul_bound i j)
  have hMij_uu : ∀ k, DifferentiableAt ℝ
      (fun y ↦ eucCoordPartial k (fun z ↦ M_i z s * M_j z s) y) u := by
    intro k
    have hfun : eucCoordPartial k (fun z ↦ M_i z s * M_j z s) =
        fun y ↦ eucCoordPartial k (fun z ↦ M_i z s) y * M_j y s +
          M_i y s * eucCoordPartial k (fun z ↦ M_j z s) y :=
      funext fun y ↦ eucCoordPartial_mul k (hMi_u y) (hMj_u y)
    rw [hfun]
    exact ((hMi_uu k).mul (hMj_u u)).add ((hMi_u u).mul (hMj_uu k))
  have hd_sub : deriv (fun r ↦ Q₂ u r - M_i u r * M_j u r) s =
      deriv (Q₂ u) s - deriv (fun r ↦ M_i u r * M_j u r) s :=
    deriv_sub hQ₂_t (hMi_t.mul hMj_t)
  have hcp_sub (k : ι) : eucCoordPartial k (fun y ↦ Q₂ y s - M_i y s * M_j y s) u =
      eucCoordPartial k (fun z ↦ Q₂ z s) u - eucCoordPartial k (fun z ↦ M_i z s * M_j z s) u :=
    eucCoordPartial_sub k (hQ₂_u u) ((hMi_u u).mul (hMj_u u))
  have hlap_sub : laplacian (fun y ↦ Q₂ y s - M_i y s * M_j y s) u =
      laplacian (fun z ↦ Q₂ z s) u - laplacian (fun z ↦ M_i z s * M_j z s) u :=
    laplacian_sub hQ₂_u (fun y ↦ (hMi_u y).mul (hMj_u y)) hQ₂_uu hMij_uu
  have hgen_sub : genOp mv (fun y r ↦ Q₂ y r - M_i y r * M_j y r) u s =
      genOp mv Q₂ u s - genOp mv (fun y r ↦ M_i y r * M_j y r) u s := by
    simp only [genOp, hd_sub, hcp_sub, hlap_sub, mul_sub, Finset.sum_sub_distrib]
    ring
  have hgen_Q₂ : genOp mv Q₂ u s = 0 :=
    genOp_tiltRatio P u hs (aestronglyMeasurable_coord_mul P i j) zero_le_one (coord_mul_bound i j)
  have hgen_Mi : genOp mv M_i u s = 0 := by
    simpa only [genOp, mv, M_i, ← inner_gradient_eq_sum_eucCoordPartial] using
      generator_tiltMean_apply P u hs i
  have hgen_Mj : genOp mv M_j u s = 0 := by
    simpa only [genOp, mv, M_j, ← inner_gradient_eq_sum_eucCoordPartial] using
      generator_tiltMean_apply P u hs j
  have hgen_Mij := genOp_mul mv M_i M_j u s hMi_t hMj_t hMi_u hMj_u hMi_uu hMj_uu
  rw [hgen_Mi, hgen_Mj, zero_mul, mul_zero, zero_add, zero_add] at hgen_Mij
  have hsq :
      ∑ k : ι, eucCoordPartial k (fun y ↦ M_i y s) u * eucCoordPartial k (fun y ↦ M_j y s) u =
      (tiltCov P u s ^ 2) i j := by
    rw [sq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eucCoordPartial_tiltMean P u hs i k, eucCoordPartial_tiltMean P u hs j k]
    have hsymm : tiltCov P u s j k = tiltCov P u s k j :=
      (Matrix.isHermitian_iff_isSymm.mp (isHermitian_tiltCov P u s)).apply k j
    rw [hsymm]
  rw [inner_gradient_eq_sum_eucCoordPartial, ht_eq.deriv_eq, hu_eq]
  change genOp mv (fun y r ↦ Q₂ y r - M_i y r * M_j y r) u s = _
  rw [hgen_sub, hgen_Q₂, hgen_Mij, hsq, zero_sub]

end TiltMeanAndCovCalculus

end PaperLib.ProbabilityTheory
