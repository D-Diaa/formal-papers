module

public import PaperLib.NumberTheory.UnitaryShimura.FactorizableBesselSquare.MatrixCoeffCore
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Local Ichino–Ikeda Matrix-Coefficient Integrals and Bochner–Parseval Positivity

This module develops the local Ichino–Ikeda matrix-coefficient period integral over a measurable
group `(H, μ)` (`MeasureTheory.Measure H`), establishing automatic `L¹` integrability and explicit
norm bounds on finite-measure groups, quadratic homogeneity and scale invariance of normalized
local period ratios, Hermitian conjugate symmetry and real-valuedness under inversion invariance,
two-sided `H`-translation bi-invariance, the Bochner–Parseval sum-of-squares decomposition,
unconditional diagonal nonnegativity (`0 ≤ (localPeriodDiag μ π σ v w).re`) on finite-measure
left-invariant groups, concrete `U(1) ↪ U(2)` Gan–Gross–Prasad branching witnesses, and the
off-diagonal sharpness counterexample `neg_re_of_non_diagonal_vectors`.

Following A. Ichino and T. Ikeda (*Geom. Funct. Anal.* 19, 2010, §1, Proposition 1.1 & §5) and
N. Harris (*Int. Math. Res. Not.* 2014, §2–§3), for unitary representations `π` on `V` and `σ` on
`W` of `(H, μ)`, we study
`localPeriod μ π σ v₁ w₁ v₂ w₂ = ∫ h : H, matrixCoeff π v₁ v₂ h * matrixCoeff σ w₁ w₂ h ∂μ`
together with its diagonal specialization `localPeriodDiag μ π σ v w` and scale-invariant ratio
`normalizedLocalPeriodDiag μ π σ v w`.

## Main declarations

All declarations below reside in `UnitaryShimura.FactorizableBesselSquare.MatrixCoeff`:

* `localPeriodIntegrand`, `localPeriod`, `localPeriodDiag`, `normalizedLocalPeriodDiag`,
  `branchingPeriod`, `branchingPeriodDiag`: local Ichino–Ikeda matrix-coefficient period
  integrals and normalized Rayleigh ratios.
* `integrable_localPeriodIntegrand_of_isFiniteMeasure`, `norm_localPeriod_le`,
  `normalizedLocalPeriodDiag_smul`, `conj_localPeriod`, `im_localPeriodDiag_eq_zero`,
  `localPeriod_translate_both`: finite-measure integrability, explicit `L¹` bounds, scale
  invariance, Hermitian conjugate symmetry, real-valuedness, and two-sided `H`-translation
  invariance.
* `measureReal_univ_mul_localPeriodDiag_eq_sum_norm_sq`,
  `localPeriodDiag_eq_zero_iff_forall_orthonormalBasis`, `re_localPeriodDiag_nonneg`,
  `re_normalizedLocalPeriodDiag_nonneg`, `re_localPeriodDiag_nonneg_of_invariant_subspace`:
  Bochner–Parseval sum-of-squares formula, spectral vanishing characterization, and diagonal
  nonnegativity on finite-dimensional representations and `H`-stable subspaces.
* `haarCircle`, `integral_circle_zpow`, `branchingPeriodDiag_u1_u2_eq`,
  `branchingPeriodDiag_u1_u2_dual_re_pos`, `branchingPeriodDiag_u1_u2_mismatch_eq_zero`,
  `neg_re_of_non_diagonal_vectors`: normalized Haar measure on `Circle = U(1)`, character
  orthogonality, concrete `U(1) ↪ U(2)` witnesses, and off-diagonal sharpness counterexample.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace UnitaryShimura.FactorizableBesselSquare.MatrixCoeff

open scoped UnitaryRep

/-! ### 1. Local Ichino–Ikeda Matrix-Coefficient Period Integral and Symmetries -/

variable {G H : Type*} [Group G] [Group H]
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Pointwise integrand `h ↦ Φ_π(v₁, v₂)(h) * Φ_σ(w₁, w₂)(h)` of the local Ichino–Ikeda
matrix-coefficient period integral. -/
def localPeriodIntegrand (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) (h : H) : ℂ :=
  matrixCoeff π v₁ v₂ h * matrixCoeff σ w₁ w₂ h

@[simp]
theorem localPeriodIntegrand_apply (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) (h : H) :
    localPeriodIntegrand π σ v₁ w₁ v₂ w₂ h =
      matrixCoeff π v₁ v₂ h * matrixCoeff σ w₁ w₂ h := rfl

/-- Pointwise Cauchy–Schwarz bound on the local Ichino–Ikeda integrand:
`‖Φ_π(v₁, v₂)(h) * Φ_σ(w₁, w₂)(h)‖ ≤ ‖v₁‖ * ‖v₂‖ * ‖w₁‖ * ‖w₂‖`. -/
theorem norm_localPeriodIntegrand_le (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) (h : H) :
    ‖localPeriodIntegrand π σ v₁ w₁ v₂ w₂ h‖ ≤ ‖v₁‖ * ‖v₂‖ * ‖w₁‖ * ‖w₂‖ := by
  have hπ := norm_matrixCoeff_le π v₁ v₂ h
  have hσ := norm_matrixCoeff_le σ w₁ w₂ h
  calc
    ‖localPeriodIntegrand π σ v₁ w₁ v₂ w₂ h‖
      = ‖matrixCoeff π v₁ v₂ h‖ * ‖matrixCoeff σ w₁ w₂ h‖ :=
        norm_mul (matrixCoeff π v₁ v₂ h) (matrixCoeff σ w₁ w₂ h)
    _ ≤ (‖v₁‖ * ‖v₂‖) * (‖w₁‖ * ‖w₂‖) :=
        mul_le_mul hπ hσ (norm_nonneg _) (mul_nonneg (norm_nonneg v₁) (norm_nonneg v₂))
    _ = ‖v₁‖ * ‖v₂‖ * ‖w₁‖ * ‖w₂‖ := by ring

/-- Pointwise unitary inversion identity for the local Ichino–Ikeda integrand:
evaluating at `h⁻¹` conjugates the integrand with `(v₁, w₁)` and `(v₂, w₂)` swapped. -/
theorem localPeriodIntegrand_inv (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) (h : H) :
    localPeriodIntegrand π σ v₁ w₁ v₂ w₂ h⁻¹ =
      starRingEnd ℂ (localPeriodIntegrand π σ v₂ w₂ v₁ w₁ h) := by
  rw [localPeriodIntegrand, localPeriodIntegrand, matrixCoeff_inv, matrixCoeff_inv, map_mul]

variable [MeasurableSpace H]

/-- The local Ichino–Ikeda sesquilinear matrix-coefficient period integral
`I_μ(π, σ, v₁, w₁, v₂, w₂) = ∫ h : H, Φ_π(v₁, v₂)(h) * Φ_σ(w₁, w₂)(h) ∂μ`. -/
def localPeriod (μ : Measure H) (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) : ℂ :=
  ∫ h : H, localPeriodIntegrand π σ v₁ w₁ v₂ w₂ h ∂μ

/-- The diagonal local Ichino–Ikeda quadratic period functional
`I_μ^diag(π, σ, v, w) = I_μ(π, σ, v, w, v, w)`. -/
def localPeriodDiag (μ : Measure H) (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v : V) (w : W) : ℂ :=
  localPeriod μ π σ v w v w

/-- Scale-invariant normalized local Ichino–Ikeda period ratio
`I_μ^norm(π, σ, v, w) = I_μ^diag(π, σ, v, w) / (‖v‖² * ‖w‖²)`. -/
def normalizedLocalPeriodDiag (μ : Measure H) (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v : V) (w : W) : ℂ :=
  localPeriodDiag μ π σ v w / (((‖v‖ ^ 2 : ℝ) : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ))

/-- Local Ichino–Ikeda branching period integral for an ambient unitary representation `π` of `G`
restricted along a subgroup homomorphism `ι : H →* G` paired against `σ` on `H`. -/
def branchingPeriod (μ : Measure H) (ι : H →* G) (π : UnitaryRep G V) (σ : UnitaryRep H W)
    (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) : ℂ :=
  localPeriod μ (π.compHom ι) σ v₁ w₁ v₂ w₂

/-- Diagonal local Ichino–Ikeda branching period functional along `ι : H →* G`. -/
def branchingPeriodDiag (μ : Measure H) (ι : H →* G) (π : UnitaryRep G V) (σ : UnitaryRep H W)
    (v : V) (w : W) : ℂ :=
  localPeriodDiag μ (π.compHom ι) σ v w

theorem localPeriod_def (μ : Measure H) (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) :
    localPeriod μ π σ v₁ w₁ v₂ w₂ =
      ∫ h : H, matrixCoeff π v₁ v₂ h * matrixCoeff σ w₁ w₂ h ∂μ := rfl

theorem localPeriodDiag_def (μ : Measure H) (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v : V) (w : W) :
    localPeriodDiag μ π σ v w = localPeriod μ π σ v w v w := rfl

@[simp]
theorem branchingPeriod_eq_localPeriod (μ : Measure H) (ι : H →* G)
    (π : UnitaryRep G V) (σ : UnitaryRep H W) (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) :
    branchingPeriod μ ι π σ v₁ w₁ v₂ w₂ =
      localPeriod μ (π.compHom ι) σ v₁ w₁ v₂ w₂ := rfl

@[simp]
theorem branchingPeriodDiag_eq_localPeriodDiag (μ : Measure H) (ι : H →* G)
    (π : UnitaryRep G V) (σ : UnitaryRep H W) (v : V) (w : W) :
    branchingPeriodDiag μ ι π σ v w =
      localPeriodDiag μ (π.compHom ι) σ v w := rfl

/-- Automatic `L¹` integrability of the local Ichino–Ikeda integrand on any finite-measure
space `(H, μ)` (such as Haar measure on a compact group) once strong measurability holds. -/
theorem integrable_localPeriodIntegrand_of_isFiniteMeasure
    (μ : Measure H) [IsFiniteMeasure μ] (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W)
    (hmeas : AEStronglyMeasurable (localPeriodIntegrand π σ v₁ w₁ v₂ w₂) μ) :
    Integrable (localPeriodIntegrand π σ v₁ w₁ v₂ w₂) μ :=
  Integrable.of_bound hmeas (‖v₁‖ * ‖v₂‖ * ‖w₁‖ * ‖w₂‖)
    (Filter.Eventually.of_forall (norm_localPeriodIntegrand_le π σ v₁ w₁ v₂ w₂))

/-- Automatic `L¹` integrability of the local Ichino–Ikeda integrand on `[IsFiniteMeasure μ]`
from strong measurability of the individual matrix coefficients `Φ_π(v₁, v₂)` and
`Φ_σ(w₁, w₂)`. -/
theorem integrable_localPeriodIntegrand_of_factors
    (μ : Measure H) [IsFiniteMeasure μ] (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W)
    (hπ : AEStronglyMeasurable (matrixCoeff π v₁ v₂) μ)
    (hσ : AEStronglyMeasurable (matrixCoeff σ w₁ w₂) μ) :
    Integrable (localPeriodIntegrand π σ v₁ w₁ v₂ w₂) μ :=
  integrable_localPeriodIntegrand_of_isFiniteMeasure μ π σ v₁ w₁ v₂ w₂ (hπ.mul hσ)

/-- Explicit `L¹` norm bound for the local Ichino–Ikeda period on a finite-measure group:
`‖I_μ(π, σ, v₁, w₁, v₂, w₂)‖ ≤ μ.real Set.univ * (‖v₁‖ * ‖v₂‖ * ‖w₁‖ * ‖w₂‖)`. -/
theorem norm_localPeriod_le (μ : Measure H) [IsFiniteMeasure μ]
    (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) :
    ‖localPeriod μ π σ v₁ w₁ v₂ w₂‖ ≤
      μ.real Set.univ * (‖v₁‖ * ‖v₂‖ * ‖w₁‖ * ‖w₂‖) := by
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall (norm_localPeriodIntegrand_le π σ v₁ w₁ v₂ w₂))

/-- Explicit quadratic norm bound for the diagonal local Ichino–Ikeda period:
`‖I_μ^diag(π, σ, v, w)‖ ≤ μ.real Set.univ * (‖v‖² * ‖w‖²)`. -/
theorem norm_localPeriodDiag_le (μ : Measure H) [IsFiniteMeasure μ]
    (π : UnitaryRep H V) (σ : UnitaryRep H W) (v : V) (w : W) :
    ‖localPeriodDiag μ π σ v w‖ ≤ μ.real Set.univ * (‖v‖ ^ 2 * ‖w‖ ^ 2) := by
  calc
    ‖localPeriodDiag μ π σ v w‖ ≤ μ.real Set.univ * (‖v‖ * ‖v‖ * ‖w‖ * ‖w‖) :=
      norm_localPeriod_le μ π σ v w v w
    _ = μ.real Set.univ * (‖v‖ ^ 2 * ‖w‖ ^ 2) := by ring

@[simp]
theorem localPeriod_zero_measure (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) :
    localPeriod (0 : Measure H) π σ v₁ w₁ v₂ w₂ = 0 :=
  integral_zero_measure _

@[simp]
theorem localPeriodDiag_zero_measure (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v : V) (w : W) :
    localPeriodDiag (0 : Measure H) π σ v w = 0 :=
  integral_zero_measure _

@[simp]
theorem localPeriod_zero_v₁ (μ : Measure H) (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (w₁ : W) (v₂ : V) (w₂ : W) : localPeriod μ π σ 0 w₁ v₂ w₂ = 0 := by
  simp [localPeriod, localPeriodIntegrand]

@[simp]
theorem localPeriod_zero_w₁ (μ : Measure H) (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v₁ : V) (v₂ : V) (w₂ : W) : localPeriod μ π σ v₁ 0 v₂ w₂ = 0 := by
  simp [localPeriod, localPeriodIntegrand]

@[simp]
theorem localPeriod_zero_v₂ (μ : Measure H) (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v₁ : V) (w₁ : W) (w₂ : W) : localPeriod μ π σ v₁ w₁ 0 w₂ = 0 := by
  simp [localPeriod, localPeriodIntegrand]

@[simp]
theorem localPeriod_zero_w₂ (μ : Measure H) (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v₁ : V) (w₁ : W) (v₂ : V) : localPeriod μ π σ v₁ w₁ v₂ 0 = 0 := by
  simp [localPeriod, localPeriodIntegrand]

/-- `ℂ`-linearity of `localPeriod` in `v₁`. -/
theorem localPeriod_smul_v₁ (μ : Measure H) (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (c : ℂ) (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) :
    localPeriod μ π σ (c • v₁) w₁ v₂ w₂ = c * localPeriod μ π σ v₁ w₁ v₂ w₂ := by
  unfold localPeriod
  have hpt :
      (fun h ↦ localPeriodIntegrand π σ (c • v₁) w₁ v₂ w₂ h) =
        fun h ↦ c * localPeriodIntegrand π σ v₁ w₁ v₂ w₂ h := by
    ext h
    simp [localPeriodIntegrand, mul_assoc]
  rw [hpt, integral_const_mul]

/-- `ℂ`-linearity of `localPeriod` in `w₁`. -/
theorem localPeriod_smul_w₁ (μ : Measure H) (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (c : ℂ) (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) :
    localPeriod μ π σ v₁ (c • w₁) v₂ w₂ = c * localPeriod μ π σ v₁ w₁ v₂ w₂ := by
  unfold localPeriod
  have hpt :
      (fun h ↦ localPeriodIntegrand π σ v₁ (c • w₁) v₂ w₂ h) =
        fun h ↦ c * localPeriodIntegrand π σ v₁ w₁ v₂ w₂ h := by
    ext h
    simp only [localPeriodIntegrand, matrixCoeff_smul_left]
    ring
  rw [hpt, integral_const_mul]

/-- Conjugate-linearity of `localPeriod` in `v₂`. -/
theorem localPeriod_smul_v₂ (μ : Measure H) (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (c : ℂ) (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) :
    localPeriod μ π σ v₁ w₁ (c • v₂) w₂ =
      starRingEnd ℂ c * localPeriod μ π σ v₁ w₁ v₂ w₂ := by
  unfold localPeriod
  have hpt :
      (fun h ↦ localPeriodIntegrand π σ v₁ w₁ (c • v₂) w₂ h) =
        fun h ↦ starRingEnd ℂ c * localPeriodIntegrand π σ v₁ w₁ v₂ w₂ h := by
    ext h
    simp [localPeriodIntegrand, mul_assoc]
  rw [hpt, integral_const_mul]

/-- Conjugate-linearity of `localPeriod` in `w₂`. -/
theorem localPeriod_smul_w₂ (μ : Measure H) (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (c : ℂ) (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) :
    localPeriod μ π σ v₁ w₁ v₂ (c • w₂) =
      starRingEnd ℂ c * localPeriod μ π σ v₁ w₁ v₂ w₂ := by
  unfold localPeriod
  have hpt :
      (fun h ↦ localPeriodIntegrand π σ v₁ w₁ v₂ (c • w₂) h) =
        fun h ↦ starRingEnd ℂ c * localPeriodIntegrand π σ v₁ w₁ v₂ w₂ h := by
    ext h
    simp only [localPeriodIntegrand, matrixCoeff_smul_right]
    ring
  rw [hpt, integral_const_mul]

@[simp]
theorem localPeriod_neg_v₁ (μ : Measure H) (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) :
    localPeriod μ π σ (-v₁) w₁ v₂ w₂ = -localPeriod μ π σ v₁ w₁ v₂ w₂ := by
  simpa using localPeriod_smul_v₁ μ π σ (-1 : ℂ) v₁ w₁ v₂ w₂

@[simp]
theorem localPeriod_neg_v₂ (μ : Measure H) (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) :
    localPeriod μ π σ v₁ w₁ (-v₂) w₂ = -localPeriod μ π σ v₁ w₁ v₂ w₂ := by
  simpa using localPeriod_smul_v₂ μ π σ (-1 : ℂ) v₁ w₁ v₂ w₂

/-- Quadratic homogeneity of `localPeriodDiag` under scalar multiplication of test vectors:
`I_μ^diag(π, σ, c • v, d • w) = ‖c‖² * ‖d‖² * I_μ^diag(π, σ, v, w)`. -/
theorem localPeriodDiag_smul (μ : Measure H) (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (c d : ℂ) (v : V) (w : W) :
    localPeriodDiag μ π σ (c • v) (d • w) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) * ((‖d‖ ^ 2 : ℝ) : ℂ) * localPeriodDiag μ π σ v w := by
  unfold localPeriodDiag
  rw [localPeriod_smul_v₁, localPeriod_smul_w₁, localPeriod_smul_v₂, localPeriod_smul_w₂]
  have hc : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hd : starRingEnd ℂ d * d = ((‖d‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc
    c * (d * (starRingEnd ℂ c * (starRingEnd ℂ d * localPeriod μ π σ v w v w)))
      = (starRingEnd ℂ c * c) * (starRingEnd ℂ d * d) * localPeriod μ π σ v w v w := by ring
    _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * ((‖d‖ ^ 2 : ℝ) : ℂ) * localPeriod μ π σ v w v w := by
      rw [hc, hd]

/-- On unit vectors `‖v‖ = 1` and `‖w‖ = 1`, `normalizedLocalPeriodDiag` coincides with
`localPeriodDiag`. -/
@[simp]
theorem normalizedLocalPeriodDiag_of_norm_eq_one (μ : Measure H)
    (π : UnitaryRep H V) (σ : UnitaryRep H W) {v : V} {w : W}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    normalizedLocalPeriodDiag μ π σ v w = localPeriodDiag μ π σ v w := by
  simp [normalizedLocalPeriodDiag, hv, hw]

/-- Scale invariance of `normalizedLocalPeriodDiag` under nonzero complex rescaling of both
test vectors (`c ≠ 0`, `d ≠ 0`). -/
theorem normalizedLocalPeriodDiag_smul (μ : Measure H)
    (π : UnitaryRep H V) (σ : UnitaryRep H W)
    {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (v : V) (w : W) :
    normalizedLocalPeriodDiag μ π σ (c • v) (d • w) =
      normalizedLocalPeriodDiag μ π σ v w := by
  unfold normalizedLocalPeriodDiag
  rw [localPeriodDiag_smul, norm_smul, norm_smul]
  have hc_sq : ((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have hd_sq : ((‖d‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  have hden :
      (((‖c‖ * ‖v‖) ^ 2 : ℝ) : ℂ) * (((‖d‖ * ‖w‖) ^ 2 : ℝ) : ℂ) =
        (((‖c‖ ^ 2 : ℝ) : ℂ) * ((‖d‖ ^ 2 : ℝ) : ℂ)) *
          (((‖v‖ ^ 2 : ℝ) : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hden]
  exact mul_div_mul_left (localPeriodDiag μ π σ v w)
    (((‖v‖ ^ 2 : ℝ) : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ)) (mul_ne_zero hc_sq hd_sq)

/-- Uniform bound on the scale-invariant local Ichino–Ikeda period ratio:
`‖normalizedLocalPeriodDiag μ π σ v w‖ ≤ μ.real Set.univ`. -/
theorem norm_normalizedLocalPeriodDiag_le (μ : Measure H) [IsFiniteMeasure μ]
    (π : UnitaryRep H V) (σ : UnitaryRep H W) (v : V) (w : W) :
    ‖normalizedLocalPeriodDiag μ π σ v w‖ ≤ μ.real Set.univ := by
  unfold normalizedLocalPeriodDiag
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real]
  rw [Real.norm_of_nonneg (sq_nonneg ‖v‖), Real.norm_of_nonneg (sq_nonneg ‖w‖)]
  by_cases hvw : ‖v‖ ^ 2 * ‖w‖ ^ 2 = 0
  · rw [hvw, div_zero]
    exact measureReal_nonneg
  · have hpos : 0 < ‖v‖ ^ 2 * ‖w‖ ^ 2 :=
      lt_of_le_of_ne (mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖w‖)) (Ne.symm hvw)
    exact (div_le_iff₀ hpos).mpr (norm_localPeriodDiag_le μ π σ v w)

/-- Additivity of `localPeriod` in `v₁` under integrability of the two summands. -/
theorem localPeriod_add_v₁ (μ : Measure H) (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v₁ v₁' : V) (w₁ : W) (v₂ : V) (w₂ : W)
    (h₁ : Integrable (localPeriodIntegrand π σ v₁ w₁ v₂ w₂) μ)
    (h₁' : Integrable (localPeriodIntegrand π σ v₁' w₁ v₂ w₂) μ) :
    localPeriod μ π σ (v₁ + v₁') w₁ v₂ w₂ =
      localPeriod μ π σ v₁ w₁ v₂ w₂ + localPeriod μ π σ v₁' w₁ v₂ w₂ := by
  unfold localPeriod
  have hpt :
      localPeriodIntegrand π σ (v₁ + v₁') w₁ v₂ w₂ =
        fun h ↦ localPeriodIntegrand π σ v₁ w₁ v₂ w₂ h +
          localPeriodIntegrand π σ v₁' w₁ v₂ w₂ h := by
    ext h
    simp [localPeriodIntegrand, matrixCoeff_add_left, add_mul]
  rw [hpt]
  exact integral_add h₁ h₁'

/-- Additivity of `localPeriod` in `v₂` under integrability of the two summands. -/
theorem localPeriod_add_v₂ (μ : Measure H) (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v₁ : V) (w₁ : W) (v₂ v₂' : V) (w₂ : W)
    (h₂ : Integrable (localPeriodIntegrand π σ v₁ w₁ v₂ w₂) μ)
    (h₂' : Integrable (localPeriodIntegrand π σ v₁ w₁ v₂' w₂) μ) :
    localPeriod μ π σ v₁ w₁ (v₂ + v₂') w₂ =
      localPeriod μ π σ v₁ w₁ v₂ w₂ + localPeriod μ π σ v₁ w₁ v₂' w₂ := by
  unfold localPeriod
  have hpt :
      localPeriodIntegrand π σ v₁ w₁ (v₂ + v₂') w₂ =
        fun h ↦ localPeriodIntegrand π σ v₁ w₁ v₂ w₂ h +
          localPeriodIntegrand π σ v₁ w₁ v₂' w₂ h := by
    ext h
    simp [localPeriodIntegrand, matrixCoeff_add_right, add_mul]
  rw [hpt]
  exact integral_add h₂ h₂'

/-- Scaling of `localPeriod` under non-negative Haar normalization `c • μ` (`c : ℝ≥0`). -/
theorem localPeriod_nnreal_smul_measure (c : ℝ≥0) (μ : Measure H)
    (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) :
    localPeriod ((c : ℝ≥0∞) • μ) π σ v₁ w₁ v₂ w₂ =
      (c : ℂ) * localPeriod μ π σ v₁ w₁ v₂ w₂ := by
  unfold localPeriod
  rw [integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul]

/-- **Hermitian Conjugate Symmetry of the Local Ichino–Ikeda Integral**:
under inversion invariance of `μ` (`[MeasurableInv H] [IsInvInvariant μ]`),
`conj (I_μ(π, σ, v₁, w₁, v₂, w₂)) = I_μ(π, σ, v₂, w₂, v₁, w₁)`. -/
theorem conj_localPeriod [MeasurableInv H] (μ : Measure H) [IsInvInvariant μ]
    (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) :
    starRingEnd ℂ (localPeriod μ π σ v₁ w₁ v₂ w₂) =
      localPeriod μ π σ v₂ w₂ v₁ w₁ := by
  unfold localPeriod
  rw [← integral_conj]
  have hpt :
      (fun h ↦ starRingEnd ℂ (localPeriodIntegrand π σ v₁ w₁ v₂ w₂ h)) =
        fun h ↦ localPeriodIntegrand π σ v₂ w₂ v₁ w₁ h⁻¹ := by
    ext h
    exact (localPeriodIntegrand_inv π σ v₂ w₂ v₁ w₁ h).symm
  rw [hpt, integral_inv_eq_self]

/-- Self-conjugacy of the diagonal local Ichino–Ikeda period under inversion invariance of `μ`. -/
theorem conj_localPeriodDiag [MeasurableInv H] (μ : Measure H) [IsInvInvariant μ]
    (π : UnitaryRep H V) (σ : UnitaryRep H W) (v : V) (w : W) :
    starRingEnd ℂ (localPeriodDiag μ π σ v w) = localPeriodDiag μ π σ v w :=
  conj_localPeriod μ π σ v w v w

/-- **Real-Valuedness of the Diagonal Local Ichino–Ikeda Period**:
under `[MeasurableInv H] [IsInvInvariant μ]`, `(I_μ^diag(π, σ, v, w)).im = 0`. -/
theorem im_localPeriodDiag_eq_zero [MeasurableInv H] (μ : Measure H) [IsInvInvariant μ]
    (π : UnitaryRep H V) (σ : UnitaryRep H W) (v : V) (w : W) :
    (localPeriodDiag μ π σ v w).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_localPeriodDiag μ π σ v w)

/-- Under `[MeasurableInv H] [IsInvInvariant μ]`, the diagonal local period equals the coercion
of its real part `((localPeriodDiag μ π σ v w).re : ℂ)`. -/
theorem ofReal_re_localPeriodDiag [MeasurableInv H] (μ : Measure H) [IsInvInvariant μ]
    (π : UnitaryRep H V) (σ : UnitaryRep H W) (v : V) (w : W) :
    ((localPeriodDiag μ π σ v w).re : ℂ) = localPeriodDiag μ π σ v w :=
  Complex.conj_eq_iff_re.mp (conj_localPeriodDiag μ π σ v w)

/-- Right `H`-invariance of `μ` implies `H`-invariance of `localPeriod` under simultaneous
translation in the first pair `(v₁, w₁) ↦ (π(h₁) v₁, σ(h₁) w₁)`. -/
theorem localPeriod_translate_first [MeasurableMul H] (μ : Measure H) [IsMulRightInvariant μ]
    (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (h₁ : H) (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) :
    localPeriod μ π σ (π h₁ v₁) (σ h₁ w₁) v₂ w₂ =
      localPeriod μ π σ v₁ w₁ v₂ w₂ := by
  unfold localPeriod
  have hpt :
      localPeriodIntegrand π σ (π h₁ v₁) (σ h₁ w₁) v₂ w₂ =
        fun h ↦ localPeriodIntegrand π σ v₁ w₁ v₂ w₂ (h * h₁) := by
    ext h
    simp [localPeriodIntegrand, matrixCoeff_translate_left]
  rw [hpt, integral_mul_right_eq_self]

/-- Left `H`-invariance of `μ` implies `H`-invariance of `localPeriod` under simultaneous
translation in the second pair `(v₂, w₂) ↦ (π(h₂) v₂, σ(h₂) w₂)`. -/
theorem localPeriod_translate_second [MeasurableMul H] (μ : Measure H) [IsMulLeftInvariant μ]
    (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (h₂ : H) (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) :
    localPeriod μ π σ v₁ w₁ (π h₂ v₂) (σ h₂ w₂) =
      localPeriod μ π σ v₁ w₁ v₂ w₂ := by
  unfold localPeriod
  have hpt :
      localPeriodIntegrand π σ v₁ w₁ (π h₂ v₂) (σ h₂ w₂) =
        fun h ↦ localPeriodIntegrand π σ v₁ w₁ v₂ w₂ (h₂⁻¹ * h) := by
    ext h
    simp [localPeriodIntegrand, matrixCoeff_translate_right]
  rw [hpt, integral_mul_left_eq_self]

/-- **Two-Sided `H`-Translation Bi-Invariance of the Local Ichino–Ikeda Integral**:
under `[MeasurableMul H] [IsMulLeftInvariant μ] [IsMulRightInvariant μ]`,
`I_μ(π, σ, π(h₁) v₁, σ(h₁) w₁, π(h₂) v₂, σ(h₂) w₂) = I_μ(π, σ, v₁, w₁, v₂, w₂)`. -/
theorem localPeriod_translate_both [MeasurableMul H] (μ : Measure H)
    [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
    (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (h₁ h₂ : H) (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) :
    localPeriod μ π σ (π h₁ v₁) (σ h₁ w₁) (π h₂ v₂) (σ h₂ w₂) =
      localPeriod μ π σ v₁ w₁ v₂ w₂ := by
  rw [localPeriod_translate_first μ π σ h₁, localPeriod_translate_second μ π σ h₂]

/-- Diagonal `H`-invariance of `localPeriodDiag` under `[IsMulLeftInvariant μ]` and
`[IsMulRightInvariant μ]`. -/
theorem localPeriodDiag_translate [MeasurableMul H] (μ : Measure H)
    [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
    (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (h₀ : H) (v : V) (w : W) :
    localPeriodDiag μ π σ (π h₀ v) (σ h₀ w) = localPeriodDiag μ π σ v w :=
  localPeriod_translate_both μ π σ h₀ h₀ v w v w

/-- Two-sided `H`-translation bi-invariance for `branchingPeriod` along `ι : H →* G`. -/
theorem branchingPeriod_translate_both [MeasurableMul H] (μ : Measure H)
    [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
    (ι : H →* G) (π : UnitaryRep G V) (σ : UnitaryRep H W)
    (h₁ h₂ : H) (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) :
    branchingPeriod μ ι π σ (π (ι h₁) v₁) (σ h₁ w₁) (π (ι h₂) v₂) (σ h₂ w₂) =
      branchingPeriod μ ι π σ v₁ w₁ v₂ w₂ :=
  localPeriod_translate_both μ (π.compHom ι) σ h₁ h₂ v₁ w₁ v₂ w₂

/-- Restriction compatibility of `localPeriod` on `H`-invariant subspaces `U ≤ V` and `U' ≤ W`. -/
theorem localPeriod_restrictSubmodule (μ : Measure H)
    (π : UnitaryRep H V) (U : Submodule ℂ V) (hU : ∀ (h : H) {u : V}, u ∈ U → π h u ∈ U)
    (σ : UnitaryRep H W) (U' : Submodule ℂ W) (hU' : ∀ (h : H) {u : W}, u ∈ U' → σ h u ∈ U')
    (u₁ u₂ : U) (w₁ w₂ : U') :
    localPeriod μ (π.restrictSubmodule U hU) (σ.restrictSubmodule U' hU') u₁ w₁ u₂ w₂ =
      localPeriod μ π σ (u₁ : V) (w₁ : W) (u₂ : V) (w₂ : W) := rfl

/-- Restriction compatibility of `localPeriodDiag` on `H`-invariant subspaces `U ≤ V` and
`U' ≤ W`. -/
theorem localPeriodDiag_restrictSubmodule (μ : Measure H)
    (π : UnitaryRep H V) (U : Submodule ℂ V) (hU : ∀ (h : H) {u : V}, u ∈ U → π h u ∈ U)
    (σ : UnitaryRep H W) (U' : Submodule ℂ W) (hU' : ∀ (h : H) {u : W}, u ∈ U' → σ h u ∈ U')
    (u : U) (w : U') :
    localPeriodDiag μ (π.restrictSubmodule U hU) (σ.restrictSubmodule U' hU') u w =
      localPeriodDiag μ π σ (u : V) (w : W) := rfl

/-! ### 2. Bochner–Parseval Sum-of-Squares Decomposition and Diagonal Nonnegativity -/

private lemma norm_sq_coe_eq_conj_mul (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ z * z := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma conj_mul_integral_eq_iterated_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : X → ℂ) :
    starRingEnd ℂ (∫ h : X, g h ∂μ) * (∫ h : X, g h ∂μ) =
      ∫ h₂ : X, (∫ h₁ : X, starRingEnd ℂ (g h₂) * g h₁ ∂μ) ∂μ := by
  calc
    starRingEnd ℂ (∫ h : X, g h ∂μ) * (∫ h : X, g h ∂μ)
      = (∫ h₂ : X, starRingEnd ℂ (g h₂) ∂μ) * (∫ h₁ : X, g h₁ ∂μ) := by
          rw [integral_conj]
    _ = ∫ h₂ : X, starRingEnd ℂ (g h₂) * (∫ h₁ : X, g h₁ ∂μ) ∂μ := by
          rw [integral_mul_const]
    _ = ∫ h₂ : X, (∫ h₁ : X, starRingEnd ℂ (g h₂) * g h₁ ∂μ) ∂μ := by
          congr with h₂
          rw [integral_const_mul]

variable [MeasurableMul H]

/-- **Bochner–Parseval Sum-of-Squares Decomposition of the Diagonal Local Period**:
for any finite-measure left-invariant group `(H, μ)` and finite orthonormal bases `e` of `V`
and `f` of `W`, multiplying `I_μ^diag(π, σ, v, w)` by `μ.real Set.univ` expands it as the
sum of squared moduli of the branching projections `I_μ(π, σ, v, w, e i, f j)`. -/
theorem measureReal_univ_mul_localPeriodDiag_eq_sum_norm_sq
    {ιV ιW : Type*} [Fintype ιV] [Fintype ιW]
    (μ : Measure H) [IsMulLeftInvariant μ] [IsFiniteMeasure μ]
    (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (e : OrthonormalBasis ιV ℂ V) (f : OrthonormalBasis ιW ℂ W)
    (v : V) (w : W)
    (hπ : ∀ i : ιV, AEStronglyMeasurable (matrixCoeff π v (e i)) μ)
    (hσ : ∀ j : ιW, AEStronglyMeasurable (matrixCoeff σ w (f j)) μ) :
    (μ.real Set.univ : ℂ) * localPeriodDiag μ π σ v w =
      ∑ i : ιV, ∑ j : ιW,
        ((‖localPeriod μ π σ v w (e i) (f j)‖ ^ 2 : ℝ) : ℂ) := by
  have hg_int : ∀ (i : ιV) (j : ιW),
      Integrable (localPeriodIntegrand π σ v w (e i) (f j)) μ :=
    fun i j ↦ integrable_localPeriodIntegrand_of_factors μ π σ v w (e i) (f j) (hπ i) (hσ j)
  have houter_int : ∀ (i : ιV) (j : ιW),
      Integrable (fun h₂ : H ↦
        ∫ h₁ : H,
          starRingEnd ℂ (localPeriodIntegrand π σ v w (e i) (f j) h₂) *
            localPeriodIntegrand π σ v w (e i) (f j) h₁ ∂μ) μ := by
    intro i j
    have hpt :
        (fun h₂ : H ↦
          ∫ h₁ : H,
            starRingEnd ℂ (localPeriodIntegrand π σ v w (e i) (f j) h₂) *
              localPeriodIntegrand π σ v w (e i) (f j) h₁ ∂μ) =
        fun h₂ : H ↦
          starRingEnd ℂ (localPeriodIntegrand π σ v w (e i) (f j) h₂) *
            localPeriod μ π σ v w (e i) (f j) := by
      ext h₂
      rw [integral_const_mul]
      rfl
    rw [hpt]
    have hconj_int :
        Integrable (fun h₂ : H ↦
          starRingEnd ℂ (localPeriodIntegrand π σ v w (e i) (f j) h₂)) μ :=
      RCLike.conjCLE.toContinuousLinearMap.integrable_comp (hg_int i j)
    exact hconj_int.mul_const _
  have hinner_int : ∀ (h₂ : H) (i : ιV) (j : ιW),
      Integrable (fun h₁ : H ↦
        starRingEnd ℂ (localPeriodIntegrand π σ v w (e i) (f j) h₂) *
          localPeriodIntegrand π σ v w (e i) (f j) h₁) μ :=
    fun h₂ i j ↦ (hg_int i j).const_mul _
  symm
  calc
    ∑ i : ιV, ∑ j : ιW, ((‖localPeriod μ π σ v w (e i) (f j)‖ ^ 2 : ℝ) : ℂ)
      = ∑ i : ιV, ∑ j : ιW,
          (∫ h₂ : H,
            (∫ h₁ : H,
              starRingEnd ℂ (localPeriodIntegrand π σ v w (e i) (f j) h₂) *
                localPeriodIntegrand π σ v w (e i) (f j) h₁ ∂μ) ∂μ) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_sq_coe_eq_conj_mul, localPeriod]
          exact conj_mul_integral_eq_iterated_integral μ
            (localPeriodIntegrand π σ v w (e i) (f j))
    _ = ∑ i : ιV,
          ∫ h₂ : H,
            (∑ j : ιW,
              ∫ h₁ : H,
                starRingEnd ℂ (localPeriodIntegrand π σ v w (e i) (f j) h₂) *
                  localPeriodIntegrand π σ v w (e i) (f j) h₁ ∂μ) ∂μ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (integral_finsetSum Finset.univ fun j _ ↦ houter_int i j).symm
    _ = ∫ h₂ : H,
          (∑ i : ιV, ∑ j : ιW,
            ∫ h₁ : H,
              starRingEnd ℂ (localPeriodIntegrand π σ v w (e i) (f j) h₂) *
                localPeriodIntegrand π σ v w (e i) (f j) h₁ ∂μ) ∂μ := by
          refine (integral_finsetSum Finset.univ fun i _ ↦ ?_).symm
          exact integrable_finsetSum Finset.univ fun j _ ↦ houter_int i j
    _ = ∫ h₂ : H,
          (∫ h₁ : H,
            (∑ i : ιV, ∑ j : ιW,
              starRingEnd ℂ (localPeriodIntegrand π σ v w (e i) (f j) h₂) *
                localPeriodIntegrand π σ v w (e i) (f j) h₁) ∂μ) ∂μ := by
          congr with h₂
          calc
            ∑ i : ιV, ∑ j : ιW,
                ∫ h₁ : H,
                  starRingEnd ℂ (localPeriodIntegrand π σ v w (e i) (f j) h₂) *
                    localPeriodIntegrand π σ v w (e i) (f j) h₁ ∂μ
              = ∑ i : ιV,
                  ∫ h₁ : H,
                    (∑ j : ιW,
                      starRingEnd ℂ (localPeriodIntegrand π σ v w (e i) (f j) h₂) *
                        localPeriodIntegrand π σ v w (e i) (f j) h₁) ∂μ := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  exact (integral_finsetSum Finset.univ fun j _ ↦ hinner_int h₂ i j).symm
            _ = ∫ h₁ : H,
                  (∑ i : ιV, ∑ j : ιW,
                    starRingEnd ℂ (localPeriodIntegrand π σ v w (e i) (f j) h₂) *
                      localPeriodIntegrand π σ v w (e i) (f j) h₁) ∂μ := by
                  refine (integral_finsetSum Finset.univ fun i _ ↦ ?_).symm
                  exact integrable_finsetSum Finset.univ fun j _ ↦ hinner_int h₂ i j
    _ = ∫ h₂ : H,
          (∫ h₁ : H, localPeriodIntegrand π σ v w v w (h₂⁻¹ * h₁) ∂μ) ∂μ := by
          congr with h₂
          congr with h₁
          calc
            ∑ i : ιV, ∑ j : ιW,
                starRingEnd ℂ (localPeriodIntegrand π σ v w (e i) (f j) h₂) *
                  localPeriodIntegrand π σ v w (e i) (f j) h₁
              = (∑ i : ιV,
                  starRingEnd ℂ (matrixCoeff π v (e i) h₂) * matrixCoeff π v (e i) h₁) *
                (∑ j : ιW,
                  starRingEnd ℂ (matrixCoeff σ w (f j) h₂) * matrixCoeff σ w (f j) h₁) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  simp only [localPeriodIntegrand, map_mul]
                  ring
            _ = matrixCoeff π v v (h₂⁻¹ * h₁) * matrixCoeff σ w w (h₂⁻¹ * h₁) := by
                  rw [← matrixCoeff_inv_mul_eq_sum_orthonormalBasis π e v v h₁ h₂]
                  rw [← matrixCoeff_inv_mul_eq_sum_orthonormalBasis σ f w w h₁ h₂]
            _ = localPeriodIntegrand π σ v w v w (h₂⁻¹ * h₁) := rfl
    _ = ∫ _ : H, localPeriodDiag μ π σ v w ∂μ := by
          congr with h₂
          exact integral_mul_left_eq_self (localPeriodIntegrand π σ v w v w) h₂⁻¹
    _ = (μ.real Set.univ : ℂ) * localPeriodDiag μ π σ v w := by
          rw [integral_const, Complex.real_smul]

/-- Real-part form of the Bochner–Parseval sum-of-squares decomposition:
`μ.real Set.univ * (I_μ^diag(π, σ, v, w)).re = ∑ i, ∑ j, ‖I_μ(π, σ, v, w, e i, f j)‖²`. -/
theorem measureReal_univ_mul_re_localPeriodDiag_eq_sum_norm_sq
    {ιV ιW : Type*} [Fintype ιV] [Fintype ιW]
    (μ : Measure H) [IsMulLeftInvariant μ] [IsFiniteMeasure μ]
    (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (e : OrthonormalBasis ιV ℂ V) (f : OrthonormalBasis ιW ℂ W)
    (v : V) (w : W)
    (hπ : ∀ i : ιV, AEStronglyMeasurable (matrixCoeff π v (e i)) μ)
    (hσ : ∀ j : ιW, AEStronglyMeasurable (matrixCoeff σ w (f j)) μ) :
    μ.real Set.univ * (localPeriodDiag μ π σ v w).re =
      ∑ i : ιV, ∑ j : ιW, ‖localPeriod μ π σ v w (e i) (f j)‖ ^ 2 := by
  have h := congrArg Complex.re
    (measureReal_univ_mul_localPeriodDiag_eq_sum_norm_sq μ π σ e f v w hπ hσ)
  simp only [Complex.re_ofReal_mul, Complex.re_sum, Complex.ofReal_re] at h
  exact h

/-- Explicit normalized sum-of-squares formula for `localPeriodDiag` when `μ Set.univ ≠ 0`. -/
theorem localPeriodDiag_eq_inv_measureReal_mul_sum_norm_sq
    {ιV ιW : Type*} [Fintype ιV] [Fintype ιW]
    (μ : Measure H) [IsMulLeftInvariant μ] [IsFiniteMeasure μ]
    (hμ : μ Set.univ ≠ 0)
    (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (e : OrthonormalBasis ιV ℂ V) (f : OrthonormalBasis ιW ℂ W)
    (v : V) (w : W)
    (hπ : ∀ i : ιV, AEStronglyMeasurable (matrixCoeff π v (e i)) μ)
    (hσ : ∀ j : ιW, AEStronglyMeasurable (matrixCoeff σ w (f j)) μ) :
    localPeriodDiag μ π σ v w =
      ((μ.real Set.univ)⁻¹ : ℂ) *
        ∑ i : ιV, ∑ j : ιW,
          ((‖localPeriod μ π σ v w (e i) (f j)‖ ^ 2 : ℝ) : ℂ) := by
  have hreal_ne : μ.real Set.univ ≠ 0 :=
    (ENNReal.toReal_pos hμ (measure_ne_top μ Set.univ)).ne'
  rw [← measureReal_univ_mul_localPeriodDiag_eq_sum_norm_sq μ π σ e f v w hπ hσ]
  rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  rw [inv_mul_cancel₀ hreal_ne, Complex.ofReal_one, one_mul]

/-- **Orthonormal-Basis Diagonal Nonnegativity**:
for any finite-measure left-invariant group `(H, μ)` and finite orthonormal bases `e` of `V`
and `f` of `W`, `0 ≤ (I_μ^diag(π, σ, v, w)).re`. -/
theorem re_localPeriodDiag_nonneg_of_orthonormalBasis
    {ιV ιW : Type*} [Fintype ιV] [Fintype ιW]
    (μ : Measure H) [IsMulLeftInvariant μ] [IsFiniteMeasure μ]
    (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (e : OrthonormalBasis ιV ℂ V) (f : OrthonormalBasis ιW ℂ W)
    (v : V) (w : W)
    (hπ : ∀ i : ιV, AEStronglyMeasurable (matrixCoeff π v (e i)) μ)
    (hσ : ∀ j : ιW, AEStronglyMeasurable (matrixCoeff σ w (f j)) μ) :
    0 ≤ (localPeriodDiag μ π σ v w).re := by
  by_cases hμ : μ Set.univ = 0
  · have hzero : μ = 0 := Measure.measure_univ_eq_zero.mp hμ
    rw [hzero, localPeriodDiag_zero_measure, Complex.zero_re]
  · have hpos : 0 < μ.real Set.univ :=
      ENNReal.toReal_pos hμ (measure_ne_top μ Set.univ)
    have hmul : 0 ≤ μ.real Set.univ * (localPeriodDiag μ π σ v w).re := by
      rw [measureReal_univ_mul_re_localPeriodDiag_eq_sum_norm_sq μ π σ e f v w hπ hσ]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    exact nonneg_of_mul_nonneg_right hmul hpos

/-- Real-valuedness `(I_μ^diag(π, σ, v, w)).im = 0` from the Bochner–Parseval identity on any
finite-measure left-invariant group (even without explicitly assuming `IsInvInvariant μ`). -/
theorem im_localPeriodDiag_eq_zero_of_orthonormalBasis
    {ιV ιW : Type*} [Fintype ιV] [Fintype ιW]
    (μ : Measure H) [IsMulLeftInvariant μ] [IsFiniteMeasure μ]
    (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (e : OrthonormalBasis ιV ℂ V) (f : OrthonormalBasis ιW ℂ W)
    (v : V) (w : W)
    (hπ : ∀ i : ιV, AEStronglyMeasurable (matrixCoeff π v (e i)) μ)
    (hσ : ∀ j : ιW, AEStronglyMeasurable (matrixCoeff σ w (f j)) μ) :
    (localPeriodDiag μ π σ v w).im = 0 := by
  by_cases hμ : μ Set.univ = 0
  · have hzero : μ = 0 := Measure.measure_univ_eq_zero.mp hμ
    rw [hzero, localPeriodDiag_zero_measure, Complex.zero_im]
  · have hreal_ne : μ.real Set.univ ≠ 0 :=
      (ENNReal.toReal_pos hμ (measure_ne_top μ Set.univ)).ne'
    have him := congrArg Complex.im
      (measureReal_univ_mul_localPeriodDiag_eq_sum_norm_sq μ π σ e f v w hπ hσ)
    simp only [Complex.im_ofReal_mul, Complex.im_sum, Complex.ofReal_im,
      Finset.sum_const_zero] at him
    exact (mul_eq_zero.mp him).resolve_left hreal_ne

/-- **Spectral Vanishing Criterion for the Diagonal Local Period**:
when `μ Set.univ ≠ 0`, `I_μ^diag(π, σ, v, w) = 0` if and only if every orthonormal-basis
branching projection `I_μ(π, σ, v, w, e i, f j)` vanishes. -/
theorem localPeriodDiag_eq_zero_iff_forall_orthonormalBasis
    {ιV ιW : Type*} [Fintype ιV] [Fintype ιW]
    (μ : Measure H) [IsMulLeftInvariant μ] [IsFiniteMeasure μ]
    (hμ : μ Set.univ ≠ 0)
    (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (e : OrthonormalBasis ιV ℂ V) (f : OrthonormalBasis ιW ℂ W)
    (v : V) (w : W)
    (hπ : ∀ i : ιV, AEStronglyMeasurable (matrixCoeff π v (e i)) μ)
    (hσ : ∀ j : ιW, AEStronglyMeasurable (matrixCoeff σ w (f j)) μ) :
    localPeriodDiag μ π σ v w = 0 ↔
      ∀ (i : ιV) (j : ιW), localPeriod μ π σ v w (e i) (f j) = 0 := by
  have hsum := measureReal_univ_mul_re_localPeriodDiag_eq_sum_norm_sq μ π σ e f v w hπ hσ
  have hpos : 0 < μ.real Set.univ := ENNReal.toReal_pos hμ (measure_ne_top μ Set.univ)
  constructor
  · intro hdiag i j
    have hre0 : (localPeriodDiag μ π σ v w).re = 0 := by rw [hdiag, Complex.zero_re]
    rw [hre0, mul_zero] at hsum
    have houter :
        ∀ i' ∈ (Finset.univ : Finset ιV),
          (∑ j' : ιW, ‖localPeriod μ π σ v w (e i') (f j')‖ ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦ sq_nonneg _).mp hsum.symm
    have hinner :
        ∀ j' ∈ (Finset.univ : Finset ιW),
          ‖localPeriod μ π σ v w (e i) (f j')‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ sq_nonneg _).mp
        (houter i (Finset.mem_univ i))
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hinner j (Finset.mem_univ j)))
  · intro hall
    have him := im_localPeriodDiag_eq_zero_of_orthonormalBasis μ π σ e f v w hπ hσ
    have hre0 : (localPeriodDiag μ π σ v w).re = 0 := by
      have hmul0 : μ.real Set.univ * (localPeriodDiag μ π σ v w).re = 0 := by
        rw [hsum]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hall i j, norm_zero, zero_pow two_ne_zero]
      exact (mul_eq_zero.mp hmul0).resolve_left hpos.ne'
    exact Complex.ext hre0 him

/-- **Diagonal Nonnegativity of Local Ichino–Ikeda Periods (Finite-Dimensional Case)**:
on any finite-measure left-invariant measurable group `(H, μ)` and any finite-dimensional
unitary representations `(V, π)` and `(W, σ)`, `0 ≤ (I_μ^diag(π, σ, v, w)).re`. -/
theorem re_localPeriodDiag_nonneg
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (μ : Measure H) [IsMulLeftInvariant μ] [IsFiniteMeasure μ]
    (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v : V) (w : W)
    (hπ : ∀ u : V, AEStronglyMeasurable (matrixCoeff π v u) μ)
    (hσ : ∀ u : W, AEStronglyMeasurable (matrixCoeff σ w u) μ) :
    0 ≤ (localPeriodDiag μ π σ v w).re := by
  obtain ⟨_, e, _⟩ := exists_orthonormalBasis ℂ V
  obtain ⟨_, f, _⟩ := exists_orthonormalBasis ℂ W
  exact re_localPeriodDiag_nonneg_of_orthonormalBasis μ π σ e f v w
    (fun i ↦ hπ (e i)) (fun j ↦ hσ (f j))

/-- Nonnegativity of the scale-invariant normalized local period ratio
`0 ≤ (normalizedLocalPeriodDiag μ π σ v w).re`. -/
theorem re_normalizedLocalPeriodDiag_nonneg
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (μ : Measure H) [IsMulLeftInvariant μ] [IsFiniteMeasure μ]
    (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v : V) (w : W)
    (hπ : ∀ u : V, AEStronglyMeasurable (matrixCoeff π v u) μ)
    (hσ : ∀ u : W, AEStronglyMeasurable (matrixCoeff σ w u) μ) :
    0 ≤ (normalizedLocalPeriodDiag μ π σ v w).re := by
  have hre :
      (normalizedLocalPeriodDiag μ π σ v w).re =
        (localPeriodDiag μ π σ v w).re / (‖v‖ ^ 2 * ‖w‖ ^ 2) := by
    unfold normalizedLocalPeriodDiag
    rw [← Complex.ofReal_mul, Complex.div_ofReal_re]
  rw [hre]
  exact div_nonneg (re_localPeriodDiag_nonneg μ π σ v w hπ hσ)
    (mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖w‖))

/-- Diagonal nonnegativity under strong orbit continuity on a finite-measure left-invariant
topological group `(H, μ)`. -/
theorem re_localPeriodDiag_nonneg_of_continuous_orbit
    [TopologicalSpace H] [OpensMeasurableSpace H]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (μ : Measure H) [IsMulLeftInvariant μ] [IsFiniteMeasure μ]
    (π : UnitaryRep H V) (σ : UnitaryRep H W)
    (v : V) (w : W)
    (hπ : Continuous fun h : H ↦ π h v)
    (hσ : Continuous fun h : H ↦ σ h w) :
    0 ≤ (localPeriodDiag μ π σ v w).re :=
  re_localPeriodDiag_nonneg μ π σ v w
    (aestronglyMeasurable_matrixCoeff_of_continuous_orbit μ π hπ)
    (aestronglyMeasurable_matrixCoeff_of_continuous_orbit μ σ hσ)

/-- Diagonal nonnegativity of `branchingPeriodDiag` along any homomorphism `ι : H →* G`. -/
theorem re_branchingPeriodDiag_nonneg
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (μ : Measure H) [IsMulLeftInvariant μ] [IsFiniteMeasure μ]
    (ι : H →* G) (π : UnitaryRep G V) (σ : UnitaryRep H W)
    (v : V) (w : W)
    (hπ : ∀ u : V, AEStronglyMeasurable (fun h : H ↦ matrixCoeff π v u (ι h)) μ)
    (hσ : ∀ u : W, AEStronglyMeasurable (matrixCoeff σ w u) μ) :
    0 ≤ (branchingPeriodDiag μ ι π σ v w).re :=
  re_localPeriodDiag_nonneg μ (π.compHom ι) σ v w hπ hσ

/-- **Infinite-Dimensional `H`-Finite Subspace Bridge**:
if `v ∈ U` and `w ∈ U'` lie in finite-dimensional `H`-invariant subspaces `U ≤ V` and `U' ≤ W`
of arbitrary (possibly infinite-dimensional) complex inner product spaces `V` and `W`, then
`0 ≤ (I_μ^diag(π, σ, v, w)).re`. -/
theorem re_localPeriodDiag_nonneg_of_invariant_subspace
    (μ : Measure H) [IsMulLeftInvariant μ] [IsFiniteMeasure μ]
    (π : UnitaryRep H V) (U : Submodule ℂ V) [FiniteDimensional ℂ U]
    (hU : ∀ (h : H) {u : V}, u ∈ U → π h u ∈ U)
    (σ : UnitaryRep H W) (U' : Submodule ℂ W) [FiniteDimensional ℂ U']
    (hU' : ∀ (h : H) {u : W}, u ∈ U' → σ h u ∈ U')
    {v : V} (hv : v ∈ U) {w : W} (hw : w ∈ U')
    (hπ : ∀ u ∈ U, AEStronglyMeasurable (matrixCoeff π v u) μ)
    (hσ : ∀ u' ∈ U', AEStronglyMeasurable (matrixCoeff σ w u') μ) :
    0 ≤ (localPeriodDiag μ π σ v w).re := by
  rw [← localPeriodDiag_restrictSubmodule μ π U hU σ U' hU' ⟨v, hv⟩ ⟨w, hw⟩]
  exact re_localPeriodDiag_nonneg μ (π.restrictSubmodule U hU) (σ.restrictSubmodule U' hU')
    ⟨v, hv⟩ ⟨w, hw⟩ (fun u ↦ hπ (u : V) u.2) (fun u' ↦ hσ (u' : W) u'.2)

/-! ### 3. Concrete `U(1) ↪ U(2)` Branching Witnesses and Sharpness Counterexample -/

/-- Normalized Haar probability measure on the compact unit circle `Circle = U(1)`, normalized
so that `haarCircle Set.univ = 1`. -/
def haarCircle : Measure Circle :=
  haarMeasure (⊤ : PositiveCompacts Circle)

/-- `haarCircle` is a left-invariant Haar measure on `Circle`. -/
theorem isHaarMeasure_haarCircle : IsHaarMeasure haarCircle :=
  isHaarMeasure_haarMeasure (⊤ : PositiveCompacts Circle)

/-- `haarCircle` has total mass `1` on `Circle`. -/
@[scoped simp]
theorem haarCircle_univ : haarCircle Set.univ = 1 := haarMeasure_self

/-- `haarCircle` is a probability measure on `Circle`. -/
theorem isProbabilityMeasure_haarCircle : IsProbabilityMeasure haarCircle :=
  ⟨haarCircle_univ⟩

attribute [local instance] isHaarMeasure_haarCircle isProbabilityMeasure_haarCircle

private lemma regular_haarCircle : Regular haarCircle := regular_haarMeasure

attribute [local instance] regular_haarCircle

/-- Real-valued total mass of `haarCircle` is `1`. -/
@[scoped simp]
theorem haarCircle_real_univ : haarCircle.real Set.univ = 1 := by
  simp [measureReal_def]

/-- **Character Orthogonality on `Circle = U(1)`**:
integrating `z ↦ (z : ℂ) ^ m` against normalized Haar measure `haarCircle` yields `1` when
`m = 0` and `0` for every `m ≠ 0`. -/
theorem integral_circle_zpow (m : ℤ) :
    (∫ z : Circle, (z : ℂ) ^ m ∂haarCircle) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · let z₀ : Circle := Circle.exp (Real.pi / (m : ℝ))
    have hz₀ : (z₀ : ℂ) ^ m = -1 := by
      have hexp : z₀ ^ m = Circle.exp Real.pi := by
        rw [← Circle.exp_intCast_mul]
        congr 1
        exact mul_div_cancel₀ Real.pi (Int.cast_ne_zero.mpr hm)
      calc
        (z₀ : ℂ) ^ m = ((z₀ ^ m : Circle) : ℂ) := (Circle.coe_zpow z₀ m).symm
        _ = (Circle.exp Real.pi : ℂ) := by rw [hexp]
        _ = Complex.exp (Real.pi * Complex.I) := Circle.coe_exp Real.pi
        _ = -1 := Complex.exp_pi_mul_I
    refine integral_eq_zero_of_mul_left_eq_neg (g := z₀) fun z ↦ ?_
    rw [Circle.coe_mul, mul_zpow, hz₀, neg_one_mul]

/-- Closed-form evaluation of `localPeriod` for two unitary characters `circleCharRep a` and
`circleCharRep b` on `(Circle, haarCircle)`. -/
theorem localPeriod_circleCharRep_eq (a b : ℤ) (v₁ w₁ v₂ w₂ : ℂ) :
    localPeriod haarCircle (circleCharRep a) (circleCharRep b) v₁ w₁ v₂ w₂ =
      v₁ * w₁ * starRingEnd ℂ v₂ * starRingEnd ℂ w₂ *
        if a + b = 0 then 1 else 0 := by
  unfold localPeriod
  have hpt :
      localPeriodIntegrand (circleCharRep a) (circleCharRep b) v₁ w₁ v₂ w₂ =
        fun z : Circle ↦
          (v₁ * w₁ * starRingEnd ℂ v₂ * starRingEnd ℂ w₂) * (z : ℂ) ^ (a + b) := by
    ext z
    rw [localPeriodIntegrand, matrixCoeff_circleCharRep, matrixCoeff_circleCharRep,
      zpow_add₀ (Circle.coe_ne_zero z)]
    ring
  rw [hpt, integral_const_mul, integral_circle_zpow]

/-- Closed-form evaluation of `localPeriodDiag` on unit vectors for `(circleCharRep a,
circleCharRep b)`. -/
theorem localPeriodDiag_circleCharRep_eq (a b : ℤ) :
    localPeriodDiag haarCircle (circleCharRep a) (circleCharRep b) (1 : ℂ) (1 : ℂ) =
      if a + b = 0 then 1 else 0 := by
  simpa [localPeriodDiag] using localPeriod_circleCharRep_eq a b 1 1 1 1

/-- **Closed-Form `U(1) ↪ U(2)` Gan–Gross–Prasad Branching Period Formula**:
on `(Circle, haarCircle)`, the diagonal local Ichino–Ikeda period of `u2StdRep` along
`ggpCircleToU2 a` paired against `circleCharRep b` on `(u2Basis0, 1)` equals `1` if
`a + b = 0` and `0` otherwise. -/
theorem branchingPeriodDiag_u1_u2_eq (a b : ℤ) :
    branchingPeriodDiag haarCircle (ggpCircleToU2 a) u2StdRep (circleCharRep b)
      u2Basis0 (1 : ℂ) = if a + b = 0 then 1 else 0 := by
  unfold branchingPeriodDiag localPeriodDiag localPeriod
  have hpt :
      localPeriodIntegrand (u2StdRep.compHom (ggpCircleToU2 a)) (circleCharRep b)
        u2Basis0 (1 : ℂ) u2Basis0 (1 : ℂ) =
      fun z : Circle ↦ (z : ℂ) ^ (a + b) := by
    ext z
    rw [localPeriodIntegrand, matrixCoeff_compHom, matrixCoeff_u2_ggp_u2Basis0,
      matrixCoeff_circleCharRep_one_one, zpow_add₀ (Circle.coe_ne_zero z)]
  rw [hpt, integral_circle_zpow]

/-- **Concrete Witness 1 (Positive Local Ichino–Ikeda Branching Period)**:
for every weight `a : ℤ`, pairing `u2StdRep ∘ ggpCircleToU2 a` with the contragredient
character `circleCharRep (-a)` on `(u2Basis0, 1)` yields `I_μ^diag = 1`. -/
theorem branchingPeriodDiag_u1_u2_dual_eq_one (a : ℤ) :
    branchingPeriodDiag haarCircle (ggpCircleToU2 a) u2StdRep (circleCharRep (-a))
      u2Basis0 (1 : ℂ) = 1 := by
  rw [branchingPeriodDiag_u1_u2_eq, add_neg_cancel]
  simp

/-- Strictly positive real part `0 < (I_μ^diag).re` for the contragredient `U(1) ↪ U(2)`
branching witness. -/
theorem branchingPeriodDiag_u1_u2_dual_re_pos (a : ℤ) :
    0 < (branchingPeriodDiag haarCircle (ggpCircleToU2 a) u2StdRep (circleCharRep (-a))
      u2Basis0 (1 : ℂ)).re := by
  rw [branchingPeriodDiag_u1_u2_dual_eq_one, Complex.one_re]
  exact zero_lt_one

/-- Concrete scale-invariance witness for `normalizedLocalPeriodDiag` on non-unit vectors of
norms `3` and `2`: rescaling `(u2Basis0, 1)` by `(3, 2 * I)` preserves the normalized period
ratio `1`. -/
theorem normalizedLocalPeriodDiag_u1_u2_scaled_eq_one (a : ℤ) :
    normalizedLocalPeriodDiag haarCircle (u2StdRep.compHom (ggpCircleToU2 a))
      (circleCharRep (-a)) ((3 : ℂ) • u2Basis0) ((2 * Complex.I) • (1 : ℂ)) = 1 := by
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [normalizedLocalPeriodDiag_smul haarCircle _ _ h3 h2I]
  rw [normalizedLocalPeriodDiag_of_norm_eq_one _ _ _ norm_u2Basis0 norm_one]
  exact branchingPeriodDiag_u1_u2_dual_eq_one a

/-- **Concrete Witness 2 (Orthogonal Character Mismatch / Local Branching Obstruction)**:
whenever `a + b ≠ 0`, the local Ichino–Ikeda period on `U(1) ↪ U(2)` vanishes identically. -/
theorem branchingPeriodDiag_u1_u2_eq_zero_of_add_ne_zero {a b : ℤ} (hab : a + b ≠ 0) :
    branchingPeriodDiag haarCircle (ggpCircleToU2 a) u2StdRep (circleCharRep b)
      u2Basis0 (1 : ℂ) = 0 := by
  rw [branchingPeriodDiag_u1_u2_eq]
  simp [hab]

/-- Unconditional concrete local branching obstruction witness `(a = 1, b = 1)`:
`I_μ^diag = 0` when the `U(1)` character fails to match the contragredient weight, together
with `normalizedLocalPeriodDiag = 0`. -/
theorem branchingPeriodDiag_u1_u2_mismatch_eq_zero :
    branchingPeriodDiag haarCircle (ggpCircleToU2 1) u2StdRep (circleCharRep 1)
        u2Basis0 (1 : ℂ) = 0 ∧
      normalizedLocalPeriodDiag haarCircle (u2StdRep.compHom (ggpCircleToU2 1))
        (circleCharRep 1) u2Basis0 (1 : ℂ) = 0 := by
  have h0 :
      branchingPeriodDiag haarCircle (ggpCircleToU2 1) u2StdRep (circleCharRep 1)
        u2Basis0 (1 : ℂ) = 0 :=
    branchingPeriodDiag_u1_u2_eq_zero_of_add_ne_zero (by decide)
  refine ⟨h0, ?_⟩
  rw [normalizedLocalPeriodDiag_of_norm_eq_one _ _ _ norm_u2Basis0 norm_one]
  exact h0

/-- Orthogonal test-vector obstruction inside the matched pair `(a = 1, b = -1)`: evaluating
on the `U(1)`-fixed second basis vector `u2Basis1` instead of `u2Basis0` gives `I_μ^diag = 0`. -/
theorem branchingPeriodDiag_u1_u2_u2Basis1_eq_zero :
    branchingPeriodDiag haarCircle (ggpCircleToU2 1) u2StdRep (circleCharRep (-1))
      u2Basis1 (1 : ℂ) = 0 := by
  unfold branchingPeriodDiag localPeriodDiag localPeriod
  have hpt :
      localPeriodIntegrand (u2StdRep.compHom (ggpCircleToU2 1)) (circleCharRep (-1))
        u2Basis1 (1 : ℂ) u2Basis1 (1 : ℂ) =
      fun z : Circle ↦ (z : ℂ) ^ (-1 : ℤ) := by
    ext z
    rw [localPeriodIntegrand, matrixCoeff_compHom, matrixCoeff_u2_ggp_u2Basis1,
      matrixCoeff_circleCharRep_one_one, one_mul]
  rw [hpt, integral_circle_zpow]
  simp

/-- General off-diagonal sign reversal: whenever `0 < (localPeriodDiag μ π σ v₁ w₁).re`,
replacing `v₂ = v₁` by `v₂ = -v₁` flips the real part strictly below zero. -/
theorem re_localPeriod_neg_v₂_lt_zero {H' : Type*} [Group H'] [MeasurableSpace H']
    {V' W' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
    [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
    (μ : Measure H') (π : UnitaryRep H' V') (σ : UnitaryRep H' W')
    (v₁ : V') (w₁ : W')
    (hpos : 0 < (localPeriodDiag μ π σ v₁ w₁).re) :
    (localPeriod μ π σ v₁ w₁ (-v₁) w₁).re < 0 := by
  rw [localPeriod_neg_v₂, Complex.neg_re, neg_lt_zero]
  exact hpos

/-- **Sharpness Counterexample (`neg_re_of_non_diagonal_vectors`)**:
for off-diagonal unit vectors `v₁ = u2Basis0` and `v₂ = -u2Basis0` (with `w₁ = w₂ = 1`) in the
canonical `U(1) ↪ U(2)` branching pair `(u2StdRep ∘ ggpCircleToU2 1, circleCharRep (-1))`,
`I_μ(π, σ, v₁, w₁, -v₁, w₁) = -1` and its real part is `-1 < 0`, proving that diagonal
nonnegativity (`re_localPeriodDiag_nonneg`) fails without the diagonal matching hypothesis
`(v₁, w₁) = (v₂, w₂)`. -/
theorem neg_re_of_non_diagonal_vectors :
    branchingPeriod haarCircle (ggpCircleToU2 1) u2StdRep (circleCharRep (-1))
        u2Basis0 (1 : ℂ) (-u2Basis0) (1 : ℂ) = -1 ∧
      (branchingPeriod haarCircle (ggpCircleToU2 1) u2StdRep (circleCharRep (-1))
        u2Basis0 (1 : ℂ) (-u2Basis0) (1 : ℂ)).re < 0 := by
  have heval :
      branchingPeriod haarCircle (ggpCircleToU2 1) u2StdRep (circleCharRep (-1))
        u2Basis0 (1 : ℂ) (-u2Basis0) (1 : ℂ) = -1 := by
    rw [branchingPeriod_eq_localPeriod, localPeriod_neg_v₂]
    change -(branchingPeriodDiag haarCircle (ggpCircleToU2 1) u2StdRep (circleCharRep (-1))
      u2Basis0 (1 : ℂ)) = -1
    rw [branchingPeriodDiag_u1_u2_dual_eq_one]
  refine ⟨heval, ?_⟩
  rw [heval]
  norm_num

end UnitaryShimura.FactorizableBesselSquare.MatrixCoeff
