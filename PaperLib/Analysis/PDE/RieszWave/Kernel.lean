module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Riesz Kernels, Admissible Covariance Factors, and Spectral Condition `(H_η)`

This module establishes the spatial and spectral kernel foundations on Euclidean space for
three-dimensional stochastic wave equations driven by spatially homogeneous noise with
Riesz-modulated spatial covariance densities `f(x) = φ(x) ‖x‖ ^ (-β)`.

## Main declarations

* `PaperLib.MeasureTheory.rieszKernel`, `PaperLib.MeasureTheory.spatialCovDensity`: Riesz kernels
  `k_β(x) = ‖x‖ ^ (-β)` and modulated spatial covariance densities `φ x * k_β(x)` on
  `EuclideanSpace ℝ (Fin d)`, together with positivity, symmetry, scaling homogeneity, and
  `TauCeti.MeasureTheory.Integral.NormRpow` ball/exterior integrability bridges
  (`integrableOn_rieszKernel_ball_iff`, `integrableOn_rieszKernel_compl_closedBall_iff`,
  `integral_rieszKernel_ball`, `integral_rieszKernel_ball_fin_three`,
  `integral_rieszKernel_compl_closedBall`, `integral_rieszKernel_compl_closedBall_fin_three`).
* `PaperLib.MeasureTheory.IsAdmissibleCovFactor`, `PaperLib.MeasureTheory.gaussianCovFactor`:
  typeclass for positive bounded `C¹` spatial covariance factors
  `φ : EuclideanSpace ℝ (Fin 3) → ℝ` with bounded gradient and `δ`-Hölder `fderiv` (`δ ∈ (0, 1]`),
  global Lipschitz deduction (`IsAdmissibleCovFactor.exists_lipschitz_bound`), Gaussian
  admissibility for all `σ : ℝ` (`isAdmissibleCovFactor_gaussianCovFactor`), and negative witness
  `not_isAdmissibleCovFactor_zero`.
* `PaperLib.MeasureTheory.SatisfiesWaveSpectralH`,
  `PaperLib.MeasureTheory.SatisfiesSpatialDalangCondition`,
  `PaperLib.MeasureTheory.radialRieszSpectralDensity`,
  `PaperLib.MeasureTheory.rieszSpectralMeasure`: spectral integrability condition `(H_η)`
  (`∫ (1 + ‖ξ‖ ^ 2) ^ (-η) dμ < ∞`), Dalang's condition `(H_1)`, monotonicity
  (`SatisfiesWaveSpectralH.mono`), polar-coordinate correspondence for the 3D Riesz spectral
  measure `‖ξ‖ ^ (β - 3) dξ`, verification of `(H_η)` and `(H_1)` for `0 < β < 2η`, `η ≤ 1`, and
  refutation for unweighted 3D Lebesgue measure (`not_satisfiesSpatialDalangCondition_volume`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped RealInnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### 1. Riesz Kernels and Modulated Spatial Covariance Densities -/

section RieszKernel

/-- The `d`-dimensional Riesz kernel `k_β(x) = ‖x‖ ^ (-β)` on `EuclideanSpace ℝ (Fin d)`. -/
def rieszKernel {d : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x‖ ^ (-β)

/-- Definitional unfolding of `PaperLib.MeasureTheory.rieszKernel`. -/
theorem rieszKernel_def {d : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rieszKernel β x = ‖x‖ ^ (-β) := by
  rw [rieszKernel]

/-- Evaluation formula for `PaperLib.MeasureTheory.rieszKernel`. -/
@[simp, grind =] theorem rieszKernel_apply {d : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rieszKernel β x = ‖x‖ ^ (-β) := by
  rw [rieszKernel]

/-- The Riesz kernel is nonnegative everywhere on `EuclideanSpace ℝ (Fin d)`. -/
theorem rieszKernel_nonneg {d : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ rieszKernel β x :=
  Real.rpow_nonneg (norm_nonneg x) (-β)

/-- Away from the origin, the Riesz kernel is strictly positive. -/
theorem rieszKernel_pos {d : ℕ} (β : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    0 < rieszKernel β x :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) (-β)

/-- For nonzero order `β ≠ 0`, `PaperLib.MeasureTheory.rieszKernel` evaluates to `0` at the
origin. -/
theorem rieszKernel_zero {d : ℕ} {β : ℝ} (hβ : β ≠ 0) :
    rieszKernel β (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [Real.zero_rpow (neg_ne_zero.mpr hβ)]

/-- Evenness of `PaperLib.MeasureTheory.rieszKernel`. -/
theorem rieszKernel_neg {d : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rieszKernel β (-x) = rieszKernel β x := by
  simp [norm_neg]

/-- Symmetry of the difference kernel `x, y ↦ k_β(x - y)`. -/
theorem rieszKernel_sub_comm {d : ℕ} (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    rieszKernel β (x - y) = rieszKernel β (y - x) := by
  simp [norm_sub_rev]

/-- Positive homogeneity of `PaperLib.MeasureTheory.rieszKernel` under scalar multiplication by
`c > 0`. -/
theorem rieszKernel_smul {d : ℕ} (β : ℝ) {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin d)) :
    rieszKernel β (c • x) = c ^ (-β) * rieszKernel β x := by
  simp only [rieszKernel_def, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  exact Real.mul_rpow hc.le (norm_nonneg x)

/-- Modulated spatial covariance density `f_{φ, β}(x) = φ(x) * k_β(x)`. -/
def spatialCovDensity {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  φ x * rieszKernel β x

/-- Definitional unfolding of `PaperLib.MeasureTheory.spatialCovDensity`. -/
theorem spatialCovDensity_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialCovDensity φ β x = φ x * rieszKernel β x := by
  rw [spatialCovDensity]

/-- Evaluation formula for `PaperLib.MeasureTheory.spatialCovDensity`. -/
@[simp, grind =] theorem spatialCovDensity_apply {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialCovDensity φ β x = φ x * rieszKernel β x := by
  rw [spatialCovDensity]

/-- Nonnegativity of `PaperLib.MeasureTheory.spatialCovDensity` when the factor `φ` is
nonnegative. -/
theorem spatialCovDensity_nonneg {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ y, 0 ≤ φ y) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ spatialCovDensity φ β x :=
  mul_nonneg (hφ x) (rieszKernel_nonneg β x)

/-- Pointwise domination of `PaperLib.MeasureTheory.spatialCovDensity` by `M * k_β(x)` when
`|φ x| ≤ M`. -/
theorem abs_spatialCovDensity_le {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (β : ℝ)
    {M : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hφ : |φ x| ≤ M) :
    |spatialCovDensity φ β x| ≤ M * rieszKernel β x := by
  rw [spatialCovDensity_apply, abs_mul, abs_of_nonneg (rieszKernel_nonneg β x)]
  exact mul_le_mul_of_nonneg_right hφ (rieszKernel_nonneg β x)

/-- The Riesz kernel `k_β` is integrable on every origin-centered ball in `ℝ ^ d` for `β < d`. -/
theorem integrableOn_rieszKernel_ball {d : ℕ} {β : ℝ} (hβ : β < d) (R : ℝ) :
    IntegrableOn (rieszKernel (d := d) β) (Metric.ball 0 R) volume := by
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < -β := by
    rw [finrank_euclideanSpace_fin]
    linarith
  change IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (-β)) (Metric.ball 0 R) volume
  exact TauCeti.integrableOn_norm_rpow_ball hs

/-- In nontrivial dimension `d ≠ 0`, `k_β` is integrable on a ball of radius `R > 0` iff
`β < d`. -/
theorem integrableOn_rieszKernel_ball_iff {d : ℕ} [NeZero d] {β R : ℝ} (hR : 0 < R) :
    IntegrableOn (rieszKernel (d := d) β) (Metric.ball 0 R) volume ↔ β < d := by
  have h := TauCeti.integrableOn_norm_rpow_ball_iff (E := EuclideanSpace ℝ (Fin d)) (mu := volume)
    (s := -β) hR
  rw [finrank_euclideanSpace_fin] at h
  change IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (-β)) (Metric.ball 0 R) volume ↔
    β < d
  simpa [neg_lt_neg_iff] using h

/-- In nontrivial dimension `d ≠ 0`, `k_β` is integrable on the complement of `closedBall 0 R`
(`R > 0`) iff `d < β`. -/
theorem integrableOn_rieszKernel_compl_closedBall_iff {d : ℕ} [NeZero d] {β R : ℝ}
    (hR : 0 < R) :
    IntegrableOn (rieszKernel (d := d) β) (Metric.closedBall 0 R)ᶜ volume ↔ (d : ℝ) < β := by
  have h := TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
    (E := EuclideanSpace ℝ (Fin d)) (mu := volume) (s := -β) hR
  rw [finrank_euclideanSpace_fin] at h
  change IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (-β))
    (Metric.closedBall 0 R)ᶜ volume ↔ (d : ℝ) < β
  simpa [neg_lt_neg_iff] using h

/-- Exact integral of `k_β` over `ball 0 R` in `EuclideanSpace ℝ (Fin d)` for `β < d` and
`0 ≤ R`. -/
theorem integral_rieszKernel_ball {d : ℕ} {β R : ℝ} (hβ : β < d) (hR : 0 ≤ R) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, rieszKernel β x =
      (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (R ^ ((d : ℝ) - β) / ((d : ℝ) - β)) := by
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < -β := by
    rw [finrank_euclideanSpace_fin]
    linarith
  have h := TauCeti.integral_norm_rpow_ball (E := EuclideanSpace ℝ (Fin d)) (mu := volume) hs hR
  rw [finrank_euclideanSpace_fin] at h
  simpa [rieszKernel_def, sub_eq_add_neg] using h

/-- Three-dimensional unit-ball identity: `3 * volume.real (ball 0 1) = 4 * π`. -/
theorem three_mul_volumeReal_unitBall_fin_three :
    (3 : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 * Real.pi := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- In dimension `d = 3`, for `β < 3` and `R ≥ 0`,
`∫ x in ball 0 R, k_β(x) = 4π R ^ (3 - β) / (3 - β)`. -/
theorem integral_rieszKernel_ball_fin_three {β R : ℝ} (hβ : β < 3) (hR : 0 ≤ R) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, rieszKernel β x =
      4 * Real.pi * R ^ (3 - β) / (3 - β) := by
  rw [integral_rieszKernel_ball (d := 3) (by norm_num; exact hβ) hR]
  norm_num only
  rw [three_mul_volumeReal_unitBall_fin_three]
  ring

/-- Exact integral of `k_β` over `(closedBall 0 R)ᶜ` in `EuclideanSpace ℝ (Fin d)` for
`d ≠ 0`, `d < β`, and `0 < R`. -/
theorem integral_rieszKernel_compl_closedBall {d : ℕ} [NeZero d] {β R : ℝ}
    (hβ : (d : ℝ) < β) (hR : 0 < R) :
    ∫ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, rieszKernel β x =
      (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (R ^ ((d : ℝ) - β) / (β - (d : ℝ))) := by
  let f : ℝ → ℝ := (Set.Ioi R).indicator (fun ρ ↦ ρ ^ (-β))
  have hconv :
      ∫ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, rieszKernel β x =
        ∫ x : EuclideanSpace ℝ (Fin d), f ‖x‖ := by
    rw [← integral_indicator isClosed_closedBall.measurableSet.compl]
    congr 1
    ext x
    simp [f, Set.indicator, Metric.mem_closedBall, not_le]
  have hrad := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d))) f
  have hd_pos : 1 ≤ d := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne d))
  have heq : Set.EqOn
      (fun ρ : ℝ ↦ ρ ^ (d - 1) • f ρ)
      ((Set.Ioi R).indicator (fun ρ ↦ ρ ^ ((d : ℝ) - 1 - β))) (Set.Ioi 0) := by
    intro ρ hρ
    by_cases hρR : R < ρ
    · have hρ0 : 0 < ρ := hρ
      have hmem : ρ ∈ Set.Ioi R := hρR
      simp only [f, Set.indicator_of_mem hmem, smul_eq_mul]
      rw [← Real.rpow_natCast ρ (d - 1), Nat.cast_sub hd_pos, Nat.cast_one, ← Real.rpow_add hρ0]
      simp only [sub_eq_add_neg]
    · simp [f, hρR]
  have h1d : ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (d - 1) • f ρ =
      R ^ ((d : ℝ) - β) / (β - (d : ℝ)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi hR.le),
      integral_Ioi_rpow_of_lt (by linarith) hR]
    have hpow : (d : ℝ) - 1 - β + 1 = (d : ℝ) - β := by ring
    rw [hpow, neg_div]
    have hneg : (d : ℝ) - β = -(β - (d : ℝ)) := by ring
    rw [hneg, div_neg, neg_neg]
  rw [hconv, hrad, nsmul_eq_mul, smul_eq_mul, finrank_euclideanSpace_fin, h1d, ← mul_assoc]

/-- In dimension `d = 3`, for `3 < β` and `0 < R`,
`∫ x in (closedBall 0 R)ᶜ, k_β(x) = 4π R ^ (3 - β) / (β - 3)`. -/
theorem integral_rieszKernel_compl_closedBall_fin_three {β R : ℝ} (hβ : 3 < β) (hR : 0 < R) :
    ∫ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ, rieszKernel β x =
      4 * Real.pi * R ^ (3 - β) / (β - 3) := by
  rw [integral_rieszKernel_compl_closedBall (d := 3) (by norm_num; exact hβ) hR]
  norm_num only
  rw [three_mul_volumeReal_unitBall_fin_three]
  ring

end RieszKernel

/-! ### 2. Admissible Covariance Factors and the Gaussian Witness -/

section AdmissibleCovFactor

/-- An admissible covariance factor `φ : EuclideanSpace ℝ (Fin 3) → ℝ` of Hölder order `δ`:
`δ ∈ (0, 1]`, `φ ∈ C¹(ℝ³)`, `φ > 0` everywhere, `φ` and `fderiv ℝ φ` are uniformly bounded,
and `fderiv ℝ φ` is globally `δ`-Hölder continuous. -/
class IsAdmissibleCovFactor (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (δ : ℝ) : Prop where
  /-- Hölder exponent lies in `(0, 1]`. -/
  delta_mem : δ ∈ Set.Ioc 0 1
  /-- `φ` is continuously differentiable. -/
  contDiff_one : ContDiff ℝ 1 φ
  /-- `φ` is strictly positive everywhere. -/
  pos : ∀ x, 0 < φ x
  /-- `φ` is uniformly bounded. -/
  exists_bound : ∃ M > 0, ∀ x, |φ x| ≤ M
  /-- `fderiv ℝ φ` is uniformly bounded in operator norm. -/
  exists_fderiv_bound : ∃ M₁ > 0, ∀ x, ‖fderiv ℝ φ x‖ ≤ M₁
  /-- `fderiv ℝ φ` is globally `δ`-Hölder continuous. -/
  exists_fderiv_holder : ∃ Cδ > 0, ∀ x y, ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ Cδ * ‖x - y‖ ^ δ

/-- Equivalence unfolding all clauses of `PaperLib.MeasureTheory.IsAdmissibleCovFactor`. -/
theorem isAdmissibleCovFactor_iff (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (δ : ℝ) :
    IsAdmissibleCovFactor φ δ ↔
      δ ∈ Set.Ioc 0 1 ∧
      ContDiff ℝ 1 φ ∧
      (∀ x, 0 < φ x) ∧
      (∃ M > 0, ∀ x, |φ x| ≤ M) ∧
      (∃ M₁ > 0, ∀ x, ‖fderiv ℝ φ x‖ ≤ M₁) ∧
      (∃ Cδ > 0, ∀ x y, ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ Cδ * ‖x - y‖ ^ δ) :=
  ⟨fun h ↦ ⟨h.delta_mem, h.contDiff_one, h.pos, h.exists_bound, h.exists_fderiv_bound,
      h.exists_fderiv_holder⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

namespace IsAdmissibleCovFactor

variable {φ : EuclideanSpace ℝ (Fin 3) → ℝ} {δ : ℝ}

/-- The Hölder order `δ` of an admissible covariance factor is strictly positive. -/
theorem delta_pos (h : IsAdmissibleCovFactor φ δ) : 0 < δ :=
  (@delta_mem φ δ h).1

/-- The Hölder order `δ` of an admissible covariance factor is at most `1`. -/
theorem delta_le_one (h : IsAdmissibleCovFactor φ δ) : δ ≤ 1 :=
  (@delta_mem φ δ h).2

/-- An admissible covariance factor is globally Fréchet differentiable. -/
theorem differentiable (h : IsAdmissibleCovFactor φ δ) : Differentiable ℝ φ :=
  (@contDiff_one φ δ h).differentiable one_ne_zero

/-- An admissible covariance factor is globally continuous. -/
theorem continuous (h : IsAdmissibleCovFactor φ δ) : Continuous φ :=
  (@contDiff_one φ δ h).continuous

/-- Every admissible covariance factor is globally Lipschitz continuous. -/
theorem exists_lipschitz_bound (h : IsAdmissibleCovFactor φ δ) :
    ∃ L > 0, ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖ := by
  obtain ⟨M₁, hM₁, hbound⟩ := @exists_fderiv_bound φ δ h
  refine ⟨M₁, hM₁, fun x y ↦ ?_⟩
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ h.differentiable z) (fun z _ ↦ hbound z) (mem_univ y) (mem_univ x)

end IsAdmissibleCovFactor

/-- The Gaussian covariance factor `φ_σ(x) = exp(-(σ ^ 2 * ‖x‖ ^ 2 / 2))` on
`EuclideanSpace ℝ (Fin d)`. -/
def gaussianCovFactor {d : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(σ ^ 2 * ‖x‖ ^ 2 / 2))

/-- Definitional unfolding of `PaperLib.MeasureTheory.gaussianCovFactor`. -/
theorem gaussianCovFactor_def {d : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianCovFactor σ x = Real.exp (-(σ ^ 2 * ‖x‖ ^ 2 / 2)) := by
  rw [gaussianCovFactor]

/-- Evaluation formula for `PaperLib.MeasureTheory.gaussianCovFactor`. -/
@[simp, grind =] theorem gaussianCovFactor_apply {d : ℕ} (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianCovFactor σ x = Real.exp (-(σ ^ 2 * ‖x‖ ^ 2 / 2)) := by
  rw [gaussianCovFactor]

/-- `PaperLib.MeasureTheory.gaussianCovFactor` is strictly positive everywhere. -/
theorem gaussianCovFactor_pos {d : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianCovFactor σ x :=
  Real.exp_pos _

/-- `PaperLib.MeasureTheory.gaussianCovFactor` is bounded above by `1`. -/
theorem gaussianCovFactor_le_one {d : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianCovFactor σ x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

/-- `PaperLib.MeasureTheory.gaussianCovFactor` is an even function on
`EuclideanSpace ℝ (Fin d)`. -/
theorem gaussianCovFactor_neg {d : ℕ} (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianCovFactor σ (-x) = gaussianCovFactor σ x := by
  simp [norm_neg]

private lemma scalar_mul_exp_neg_sq_half_le_one (t : ℝ) :
    t * Real.exp (-(t ^ 2 / 2)) ≤ 1 := by
  have hexp : 1 + t ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) := by
    simpa [add_comm] using Real.add_one_le_exp (t ^ 2 / 2)
  have hquad : t ≤ 1 + t ^ 2 / 2 := by nlinarith [sq_nonneg (t - 1)]
  calc
    t * Real.exp (-(t ^ 2 / 2)) ≤ Real.exp (t ^ 2 / 2) * Real.exp (-(t ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_right (hquad.trans hexp) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma scalar_sq_mul_exp_neg_half_le_two (u : ℝ) :
    u * Real.exp (-(u / 2)) ≤ 2 := by
  have hexp : 1 + u / 2 ≤ Real.exp (u / 2) := by
    simpa [add_comm] using Real.add_one_le_exp (u / 2)
  have hlin : u ≤ 2 * Real.exp (u / 2) := by linarith
  calc
    u * Real.exp (-(u / 2)) ≤ 2 * Real.exp (u / 2) * Real.exp (-(u / 2)) :=
      mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
    _ = 2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- `PaperLib.MeasureTheory.gaussianCovFactor` is `C^n` smooth for every order `n`. -/
theorem contDiff_gaussianCovFactor {d : ℕ} (n : WithTop ℕ∞) (σ : ℝ) :
    ContDiff ℝ n (gaussianCovFactor (d := d) σ) := by
  have harg : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ -(σ ^ 2 * ‖x‖ ^ 2 / 2)) := by
    have h1 : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ (-(σ ^ 2 / 2)) * ‖x‖ ^ 2) :=
      contDiff_const.mul (contDiff_norm_sq ℝ)
    convert h1 using 2 with x
    ring
  convert harg.exp
  exact gaussianCovFactor_def σ _

/-- Explicit Fréchet derivative of `PaperLib.MeasureTheory.gaussianCovFactor` at `x`:
`-(σ ^ 2 * gaussianCovFactor σ x) • innerSL ℝ x`. -/
theorem hasFDerivAt_gaussianCovFactor {d : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gaussianCovFactor σ)
      (-(σ ^ 2 * gaussianCovFactor σ x) • innerSL ℝ x) x := by
  have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -(σ ^ 2 * ‖y‖ ^ 2 / 2))
      (-(σ ^ 2) • innerSL ℝ x) x := by
    have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(σ ^ 2 / 2))
    convert h1 using 1
    · ext y; ring
    · ext v; simp [two_smul, smul_eq_mul]; ring
  have hexp := (Real.hasDerivAt_exp (-(σ ^ 2 * ‖x‖ ^ 2 / 2))).comp_hasFDerivAt x harg
  convert hexp using 1
  · ext y; rfl
  · rw [gaussianCovFactor_def, smul_smul]; congr 1; ring

/-- `fderiv ℝ` formula for `PaperLib.MeasureTheory.gaussianCovFactor`. -/
theorem fderiv_gaussianCovFactor {d : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (gaussianCovFactor σ) x = -(σ ^ 2 * gaussianCovFactor σ x) • innerSL ℝ x :=
  (hasFDerivAt_gaussianCovFactor σ x).fderiv

private lemma norm_innerSL_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖innerSL ℝ x‖ ≤ ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ by
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm x y

private lemma norm_fderiv_gaussianCovFactor_le {d : ℕ} (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (gaussianCovFactor σ) x‖ ≤ σ ^ 2 + 1 := by
  rw [fderiv_gaussianCovFactor, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (mul_nonneg (sq_nonneg σ) (gaussianCovFactor_pos σ x).le)]
  have h1 : σ ^ 2 * gaussianCovFactor σ x * ‖innerSL ℝ x‖ ≤
      |σ| * ((|σ| * ‖x‖) * Real.exp (-((|σ| * ‖x‖) ^ 2 / 2))) := by
    calc
      σ ^ 2 * gaussianCovFactor σ x * ‖innerSL ℝ x‖
          ≤ σ ^ 2 * gaussianCovFactor σ x * ‖x‖ :=
        mul_le_mul_of_nonneg_left (norm_innerSL_le x)
          (mul_nonneg (sq_nonneg σ) (gaussianCovFactor_pos σ x).le)
      _ = |σ| * ((|σ| * ‖x‖) * Real.exp (-((|σ| * ‖x‖) ^ 2 / 2))) := by
        rw [gaussianCovFactor_def, ← sq_abs σ, mul_pow]
        ring
  have h2 := scalar_mul_exp_neg_sq_half_le_one (|σ| * ‖x‖)
  have h3 : |σ| * ((|σ| * ‖x‖) * Real.exp (-((|σ| * ‖x‖) ^ 2 / 2))) ≤ |σ| * 1 :=
    mul_le_mul_of_nonneg_left h2 (abs_nonneg σ)
  have h4 : |σ| ≤ σ ^ 2 + 1 := by
    rw [← sq_abs σ]
    nlinarith [sq_nonneg (|σ| - 1)]
  linarith [h1.trans h3]

private lemma norm_fderiv_gaussianCovFactor_sub_le (σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (gaussianCovFactor σ) x - fderiv ℝ (gaussianCovFactor σ) y‖ ≤
      (3 * σ ^ 2 + 1) * ‖x - y‖ ^ (1 : ℝ) := by
  rw [Real.rpow_one]
  let innerMap :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
    { toLinearMap :=
        { toFun := fun z ↦ innerSL ℝ z
          map_add' := fun a b ↦ map_add (innerSL ℝ) a b
          map_smul' := fun c a ↦ map_smul (innerSL ℝ) c a }
      cont := (innerSL ℝ).continuous }
  let F : EuclideanSpace ℝ (Fin 3) → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
    fderiv ℝ (gaussianCovFactor σ)
  have hF_eq : F = fun z ↦ (-(σ ^ 2) * gaussianCovFactor σ z) • innerMap z := by
    ext z v
    simp [F, fderiv_gaussianCovFactor, innerMap, mul_comm]
  let DF : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
    fun z ↦ (-(σ ^ 2) * gaussianCovFactor σ z) • innerMap +
      (-(σ ^ 2) • fderiv ℝ (gaussianCovFactor σ) z).smulRight (innerMap z)
  have hF_deriv : ∀ z, HasFDerivAt F (DF z) z := by
    intro z
    rw [hF_eq]
    have hsc : HasFDerivAt (fun w ↦ -(σ ^ 2) * gaussianCovFactor σ w)
        (-(σ ^ 2) • fderiv ℝ (gaussianCovFactor σ) z) z := by
      rw [fderiv_gaussianCovFactor]
      exact (hasFDerivAt_gaussianCovFactor σ z).const_mul (-(σ ^ 2))
    exact hsc.smul innerMap.hasFDerivAt
  have hbound : ∀ z, ‖DF z‖ ≤ 3 * σ ^ 2 + 1 := by
    intro z
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hDFv : DF z v =
        (-(σ ^ 2) * gaussianCovFactor σ z) • innerSL ℝ v +
          (-(σ ^ 2) * (fderiv ℝ (gaussianCovFactor σ) z v)) • innerSL ℝ z := rfl
    have h1 : ‖(-(σ ^ 2) * gaussianCovFactor σ z) • innerSL ℝ v‖ ≤ σ ^ 2 * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg σ),
        abs_of_pos (gaussianCovFactor_pos σ z)]
      calc
        σ ^ 2 * gaussianCovFactor σ z * ‖innerSL ℝ v‖
            ≤ σ ^ 2 * 1 * ‖v‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (gaussianCovFactor_le_one σ z) (sq_nonneg σ))
            (norm_innerSL_le v) (norm_nonneg (innerSL ℝ v)) (by positivity)
        _ = σ ^ 2 * ‖v‖ := by ring
    have h2 :
        ‖(-(σ ^ 2) * (fderiv ℝ (gaussianCovFactor σ) z v)) • innerSL ℝ z‖ ≤
          2 * σ ^ 2 * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, fderiv_gaussianCovFactor, smul_apply,
        smul_eq_mul, innerSL_apply_apply, real_inner_comm]
      have habs : |-(σ ^ 2) * (-(σ ^ 2 * gaussianCovFactor σ z) * ⟪v, z⟫)| ≤
          σ ^ 2 * (σ ^ 2 * gaussianCovFactor σ z * ‖z‖) * ‖v‖ := by
        rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg σ), abs_mul, abs_neg,
          abs_of_nonneg (mul_nonneg (sq_nonneg σ) (gaussianCovFactor_pos σ z).le)]
        calc
          σ ^ 2 * (σ ^ 2 * gaussianCovFactor σ z * |⟪v, z⟫|)
              ≤ σ ^ 2 * (σ ^ 2 * gaussianCovFactor σ z * (‖v‖ * ‖z‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v z)
                (mul_nonneg (sq_nonneg σ) (gaussianCovFactor_pos σ z).le))
              (sq_nonneg σ)
          _ = σ ^ 2 * (σ ^ 2 * gaussianCovFactor σ z * ‖z‖) * ‖v‖ := by ring
      calc
        |-(σ ^ 2) * (-(σ ^ 2 * gaussianCovFactor σ z) * ⟪v, z⟫)| * ‖innerSL ℝ z‖
            ≤ (σ ^ 2 * (σ ^ 2 * gaussianCovFactor σ z * ‖z‖) * ‖v‖) * ‖z‖ :=
          mul_le_mul habs (norm_innerSL_le z) (norm_nonneg (innerSL ℝ z))
            (mul_nonneg
              (mul_nonneg (sq_nonneg σ)
                (mul_nonneg (mul_nonneg (sq_nonneg σ) (gaussianCovFactor_pos σ z).le)
                  (norm_nonneg z)))
              (norm_nonneg v))
        _ = σ ^ 2 * ((σ ^ 2 * ‖z‖ ^ 2) * Real.exp (-(σ ^ 2 * ‖z‖ ^ 2 / 2))) * ‖v‖ := by
          rw [gaussianCovFactor_def]; ring
        _ ≤ σ ^ 2 * 2 * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (scalar_sq_mul_exp_neg_half_le_two _) (sq_nonneg σ))
            (norm_nonneg v)
        _ = 2 * σ ^ 2 * ‖v‖ := by ring
    rw [hDFv]
    calc
      ‖(-(σ ^ 2) * gaussianCovFactor σ z) • innerSL ℝ v +
          (-(σ ^ 2) * (fderiv ℝ (gaussianCovFactor σ) z v)) • innerSL ℝ z‖
          ≤ ‖(-(σ ^ 2) * gaussianCovFactor σ z) • innerSL ℝ v‖ +
            ‖(-(σ ^ 2) * (fderiv ℝ (gaussianCovFactor σ) z v)) • innerSL ℝ z‖ :=
        norm_add_le _ _
      _ ≤ σ ^ 2 * ‖v‖ + 2 * σ ^ 2 * ‖v‖ := add_le_add h1 h2
      _ ≤ (3 * σ ^ 2 + 1) * ‖v‖ := by nlinarith [norm_nonneg v]
  exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hF_deriv z).hasFDerivWithinAt) (fun z _ ↦ hbound z) (mem_univ y) (mem_univ x)

/-- For every `σ : ℝ`, the Gaussian covariance factor `gaussianCovFactor σ` is an admissible
covariance factor of order `δ = 1`. -/
theorem isAdmissibleCovFactor_gaussianCovFactor (σ : ℝ) :
    IsAdmissibleCovFactor (gaussianCovFactor σ) 1 := by
  refine ⟨⟨zero_lt_one, le_rfl⟩, contDiff_gaussianCovFactor 1 σ, gaussianCovFactor_pos σ,
    ⟨1, zero_lt_one, fun x ↦ ?_⟩, ⟨σ ^ 2 + 1, by positivity, norm_fderiv_gaussianCovFactor_le σ⟩,
    ⟨3 * σ ^ 2 + 1, by positivity, norm_fderiv_gaussianCovFactor_sub_le σ⟩⟩
  rw [abs_of_pos (gaussianCovFactor_pos σ x)]
  exact gaussianCovFactor_le_one σ x

/-- The zero function is not an admissible covariance factor for any Hölder order `δ`. -/
theorem not_isAdmissibleCovFactor_zero (δ : ℝ) :
    ¬ IsAdmissibleCovFactor (0 : EuclideanSpace ℝ (Fin 3) → ℝ) δ := by
  intro h
  exact (h.pos 0).ne rfl

end AdmissibleCovFactor

/-! ### 3. Spectral Condition `(H_η)`, Dalang's Condition, and the Riesz Spectral Measure -/

section SpectralCondition

/-- Spectral regularity condition `(H_η)` for a Borel measure `μ` on `EuclideanSpace ℝ (Fin 3)`:
`η ∈ (0, 1]` and `ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (-η)` is `μ`-integrable. -/
def SatisfiesWaveSpectralH (μ : Measure (EuclideanSpace ℝ (Fin 3))) (η : ℝ) : Prop :=
  η ∈ Set.Ioc 0 1 ∧ Integrable (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (-η)) μ

/-- Equivalence unfolding `PaperLib.MeasureTheory.SatisfiesWaveSpectralH`. -/
@[simp, grind =] theorem satisfiesWaveSpectralH_iff (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (η : ℝ) :
    SatisfiesWaveSpectralH μ η ↔
      η ∈ Set.Ioc 0 1 ∧ Integrable (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (-η)) μ := Iff.rfl

/-- Spatial Dalang condition `(H_1)` for a Borel measure `μ` on `EuclideanSpace ℝ (Fin 3)`. -/
def SatisfiesSpatialDalangCondition (μ : Measure (EuclideanSpace ℝ (Fin 3))) : Prop :=
  SatisfiesWaveSpectralH μ 1

/-- Definitional unfolding of `PaperLib.MeasureTheory.SatisfiesSpatialDalangCondition`. -/
theorem satisfiesSpatialDalangCondition_def (μ : Measure (EuclideanSpace ℝ (Fin 3))) :
    SatisfiesSpatialDalangCondition μ = SatisfiesWaveSpectralH μ 1 := by
  rw [SatisfiesSpatialDalangCondition]

/-- Characterization of `PaperLib.MeasureTheory.SatisfiesSpatialDalangCondition`. -/
@[simp, grind =] theorem satisfiesSpatialDalangCondition_iff
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) :
    SatisfiesSpatialDalangCondition μ ↔ Integrable (fun ξ ↦ (1 + ‖ξ‖ ^ 2)⁻¹) μ := by
  simp [SatisfiesSpatialDalangCondition, satisfiesWaveSpectralH_iff, Real.rpow_neg_one]

/-- Monotonicity of `(H_η)`: if `μ` satisfies `(H_{η₁})` and `η₁ ≤ η₂ ≤ 1`, then `μ` satisfies
`(H_{η₂})`. -/
theorem SatisfiesWaveSpectralH.mono {μ : Measure (EuclideanSpace ℝ (Fin 3))} {η₁ η₂ : ℝ}
    (h : SatisfiesWaveSpectralH μ η₁) (h12 : η₁ ≤ η₂) (h2 : η₂ ≤ 1) :
    SatisfiesWaveSpectralH μ η₂ := by
  refine ⟨⟨h.1.1.trans_le h12, h2⟩, ?_⟩
  have hmeas : Measurable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖ξ‖ ^ 2) ^ (-η₂)) := by
    fun_prop
  refine h.2.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  have hbase : 1 ≤ 1 + ‖ξ‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact Real.rpow_le_rpow_of_exponent_le hbase (neg_le_neg h12)

/-- Every spectral measure satisfying `(H_η)` satisfies the spatial Dalang condition `(H_1)`. -/
theorem SatisfiesWaveSpectralH.satisfiesSpatialDalangCondition
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {η : ℝ} (h : SatisfiesWaveSpectralH μ η) :
    SatisfiesSpatialDalangCondition μ :=
  h.mono h.1.2 le_rfl

/-- The radial Riesz spectral density `4π ρ ^ (β - 1)` on `(0, ∞)`. -/
def radialRieszSpectralDensity (β ρ : ℝ) : ℝ :=
  4 * Real.pi * ρ ^ (β - 1)

/-- Definitional unfolding of `PaperLib.MeasureTheory.radialRieszSpectralDensity`. -/
theorem radialRieszSpectralDensity_def (β ρ : ℝ) :
    radialRieszSpectralDensity β ρ = 4 * Real.pi * ρ ^ (β - 1) := by
  rw [radialRieszSpectralDensity]

/-- Evaluation formula for `PaperLib.MeasureTheory.radialRieszSpectralDensity`. -/
@[simp, grind =] theorem radialRieszSpectralDensity_apply (β ρ : ℝ) :
    radialRieszSpectralDensity β ρ = 4 * Real.pi * ρ ^ (β - 1) := by
  rw [radialRieszSpectralDensity]

/-- The 3D Riesz spectral measure `μ_β(dξ) = ‖ξ‖ ^ (β - 3) dξ` on `EuclideanSpace ℝ (Fin 3)`,
whose radial pushforward density on `(0, ∞)` is `radialRieszSpectralDensity β`. -/
def rieszSpectralMeasure (β : ℝ) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  volume.withDensity (fun ξ ↦ ENNReal.ofReal (rieszKernel (3 - β) ξ))

/-- Definitional unfolding of `PaperLib.MeasureTheory.rieszSpectralMeasure`. -/
theorem rieszSpectralMeasure_def (β : ℝ) :
    rieszSpectralMeasure β =
      volume.withDensity (fun ξ ↦ ENNReal.ofReal (rieszKernel (3 - β) ξ)) := by
  rw [rieszSpectralMeasure]

private lemma radial_riesz_mul_eq (β : ℝ) (g : ℝ → ℝ) :
    Set.EqOn
      (fun ρ : ℝ ↦ ρ ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) •
        (g ρ * ρ ^ (-(3 - β))))
      (fun ρ ↦ (4 * Real.pi)⁻¹ * (radialRieszSpectralDensity β ρ * g ρ)) (Set.Ioi 0) := by
  intro ρ (hρ : 0 < ρ)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by
    rw [finrank_euclideanSpace_fin]
  dsimp only
  rw [hfin, smul_eq_mul, radialRieszSpectralDensity_apply]
  have hpow : ρ ^ (2 : ℕ) * ρ ^ (-(3 - β)) = ρ ^ (β - 1) := by
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_add hρ]
    congr 1; ring
  calc
    ρ ^ (2 : ℕ) * (g ρ * ρ ^ (-(3 - β))) = g ρ * (ρ ^ (2 : ℕ) * ρ ^ (-(3 - β))) := by ring
    _ = (4 * Real.pi)⁻¹ * (4 * Real.pi * ρ ^ (β - 1) * g ρ) := by
      rw [hpow]
      have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp [hpi]

/-- Radial integrability characterization for `PaperLib.MeasureTheory.rieszSpectralMeasure`: a
radial function `ξ ↦ g ‖ξ‖` is integrable against `rieszSpectralMeasure β` if and only if
`ρ ↦ radialRieszSpectralDensity β ρ * g ρ` is integrable on `(0, ∞)`. -/
theorem integrable_norm_comp_rieszSpectralMeasure_iff (β : ℝ) (g : ℝ → ℝ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ g ‖ξ‖) (rieszSpectralMeasure β) ↔
      IntegrableOn (fun ρ : ℝ ↦ radialRieszSpectralDensity β ρ * g ρ) (Set.Ioi 0) := by
  have hmeas : Measurable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      ENNReal.ofReal (rieszKernel (3 - β) ξ)) := by
    simp only [rieszKernel_def]; fun_prop
  have hlt : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
      ENNReal.ofReal (rieszKernel (3 - β) ξ) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [rieszSpectralMeasure_def, integrable_withDensity_iff hmeas hlt]
  have hcongr : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      g ‖ξ‖ * (ENNReal.ofReal (rieszKernel (3 - β) ξ)).toReal) =
      fun ξ ↦ (fun ρ ↦ g ρ * ρ ^ (-(3 - β))) ‖ξ‖ := by
    ext ξ
    rw [ENNReal.toReal_ofReal (rieszKernel_nonneg _ _), rieszKernel_def]
  rw [hcongr,
    integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (f := fun ρ ↦ g ρ * ρ ^ (-(3 - β))),
    integrableOn_congr_fun (radial_riesz_mul_eq β g) measurableSet_Ioi]
  constructor
  · intro h
    refine IntegrableOn.congr_fun (h.const_mul (4 * Real.pi)) (fun ρ _ ↦ ?_) measurableSet_Ioi
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  · intro h
    exact h.const_mul (4 * Real.pi)⁻¹

/-- Radial integral identity for `PaperLib.MeasureTheory.rieszSpectralMeasure`: for every radial
profile `g : ℝ → ℝ`,
`∫ ξ, g ‖ξ‖ ∂(rieszSpectralMeasure β) = ∫ ρ in Ioi 0, radialRieszSpectralDensity β ρ * g ρ`. -/
theorem integral_norm_comp_rieszSpectralMeasure (β : ℝ) (g : ℝ → ℝ) :
    ∫ ξ : EuclideanSpace ℝ (Fin 3), g ‖ξ‖ ∂(rieszSpectralMeasure β) =
      ∫ ρ in Set.Ioi (0 : ℝ), radialRieszSpectralDensity β ρ * g ρ := by
  have hmeas : Measurable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      ENNReal.ofReal (rieszKernel (3 - β) ξ)) := by
    simp only [rieszKernel_def]; fun_prop
  have hlt : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
      ENNReal.ofReal (rieszKernel (3 - β) ξ) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [rieszSpectralMeasure_def, integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  have hcongr : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      (ENNReal.ofReal (rieszKernel (3 - β) ξ)).toReal • g ‖ξ‖) =
      fun ξ ↦ (fun ρ ↦ g ρ * ρ ^ (-(3 - β))) ‖ξ‖ := by
    ext ξ
    rw [ENNReal.toReal_ofReal (rieszKernel_nonneg _ _), rieszKernel_def, smul_eq_mul, mul_comm]
  rw [hcongr,
    integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (f := fun ρ ↦ g ρ * ρ ^ (-(3 - β))),
    nsmul_eq_mul, smul_eq_mul, finrank_euclideanSpace_fin, Nat.cast_ofNat,
    ← mul_assoc (3 : ℝ), three_mul_volumeReal_unitBall_fin_three]
  have hset : ∫ y in Set.Ioi (0 : ℝ), y ^ (3 - 1) • (g y * y ^ (-(3 - β))) =
      ∫ ρ in Set.Ioi (0 : ℝ), (4 * Real.pi)⁻¹ * (radialRieszSpectralDensity β ρ * g ρ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
    have hmul := radial_riesz_mul_eq β g hρ
    rwa [finrank_euclideanSpace_fin] at hmul
  rw [hset, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- Radial integrability of `(1 + ρ ^ 2) ^ (-η)` against `radialRieszSpectralDensity β` on
`(0, ∞)` whenever `0 < β < 2 * η`. -/
theorem integrableOn_radialRieszSpectralDensity {β η : ℝ} (hβ : 0 < β) (hβη : β < 2 * η) :
    IntegrableOn (fun ρ : ℝ ↦ radialRieszSpectralDensity β ρ * (1 + ρ ^ 2) ^ (-η))
      (Set.Ioi 0) := by
  have hη_pos : 0 < η := by linarith
  have hmeas : Measurable (fun ρ : ℝ ↦ radialRieszSpectralDensity β ρ * (1 + ρ ^ 2) ^ (-η)) := by
    simp only [radialRieszSpectralDensity_apply]; fun_prop
  have hinner_pow : IntegrableOn (fun ρ : ℝ ↦ 4 * Real.pi * ρ ^ (β - 1)) (Set.Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (4 * Real.pi)
  have hinner : IntegrableOn
      (fun ρ : ℝ ↦ radialRieszSpectralDensity β ρ * (1 + ρ ^ 2) ^ (-η)) (Set.Ioc 0 1) := by
    refine hinner_pow.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    have hpow_le : (1 + ρ ^ 2) ^ (-η) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg ρ))
        (neg_nonpos.mpr hη_pos.le)
    rw [radialRieszSpectralDensity_apply, Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (by positivity) (Real.rpow_nonneg hρ.1.le _))
      (Real.rpow_nonneg (by positivity) _))]
    exact mul_le_of_le_one_right (mul_nonneg (by positivity) (Real.rpow_nonneg hρ.1.le _)) hpow_le
  have houter_pow :
      IntegrableOn (fun ρ : ℝ ↦ 4 * Real.pi * ρ ^ (β - 1 - 2 * η)) (Set.Ioi 1) :=
    ((integrableOn_Ioi_rpow_iff zero_lt_one (s := β - 1 - 2 * η)).mpr (by linarith)).const_mul
      (4 * Real.pi)
  have houter : IntegrableOn
      (fun ρ : ℝ ↦ radialRieszSpectralDensity β ρ * (1 + ρ ^ 2) ^ (-η)) (Set.Ioi 1) := by
    refine houter_pow.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ (hρ : 1 < ρ)
    have hρ0 : 0 < ρ := zero_lt_one.trans hρ
    have hpow_le : (1 + ρ ^ 2) ^ (-η) ≤ ρ ^ (-2 * η) := by
      have h1 : (ρ ^ 2) ^ (-η) = ρ ^ (-2 * η) := by
        rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ0.le]
        ring_nf
      rw [← h1]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_left zero_le_one)
        (neg_nonpos.mpr hη_pos.le)
    rw [radialRieszSpectralDensity_apply, Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (by positivity) (Real.rpow_nonneg hρ0.le _))
      (Real.rpow_nonneg (by positivity) _))]
    calc
      4 * Real.pi * ρ ^ (β - 1) * (1 + ρ ^ 2) ^ (-η)
          ≤ 4 * Real.pi * ρ ^ (β - 1) * ρ ^ (-2 * η) :=
        mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (by positivity) (Real.rpow_nonneg hρ0.le _))
      _ = 4 * Real.pi * ρ ^ (β - 1 - 2 * η) := by
        rw [mul_assoc, ← Real.rpow_add hρ0]
        ring_nf
  simpa only [Ioc_union_Ioi_eq_Ioi zero_le_one] using hinner.union houter

/-- Specialization of `integrableOn_radialRieszSpectralDensity` to `η = 1` for `0 < β < 2`. -/
theorem integrableOn_radialRieszSpectralDensity_one {β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2) :
    IntegrableOn (fun ρ : ℝ ↦ radialRieszSpectralDensity β ρ * (1 + ρ ^ 2) ^ (-1 : ℝ))
      (Set.Ioi 0) :=
  integrableOn_radialRieszSpectralDensity hβ0 (by linarith)

/-- For `0 < β < 2η` with `η ≤ 1`, the Riesz spectral measure `rieszSpectralMeasure β` satisfies
spectral condition `(H_η)`. -/
theorem satisfiesWaveSpectralH_rieszSpectralMeasure {β η : ℝ} (hβ : 0 < β) (hβη : β < 2 * η)
    (hη : η ≤ 1) :
    SatisfiesWaveSpectralH (rieszSpectralMeasure β) η := by
  refine ⟨⟨by linarith, hη⟩, ?_⟩
  rw [integrable_norm_comp_rieszSpectralMeasure_iff β (fun ρ : ℝ ↦ (1 + ρ ^ 2) ^ (-η))]
  exact integrableOn_radialRieszSpectralDensity hβ hβη

/-- For `0 < β < 2`, the Riesz spectral measure `rieszSpectralMeasure β` satisfies the spatial
Dalang condition `(H_1)`. -/
theorem satisfiesSpatialDalangCondition_rieszSpectralMeasure {β : ℝ} (hβ0 : 0 < β)
    (hβ2 : β < 2) :
    SatisfiesSpatialDalangCondition (rieszSpectralMeasure β) :=
  satisfiesWaveSpectralH_rieszSpectralMeasure hβ0 (by linarith) le_rfl

/-- Negative witness: unweighted three-dimensional Lebesgue measure fails the spatial Dalang
condition `(H_1)`. -/
theorem not_satisfiesSpatialDalangCondition_volume :
    ¬ SatisfiesSpatialDalangCondition (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
  rw [satisfiesSpatialDalangCondition_iff]
  intro hint
  have hrad := (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    (f := fun ρ : ℝ ↦ (1 + ρ ^ 2)⁻¹)).mp hint
  have hge : IntegrableOn (fun _ : ℝ ↦ (2⁻¹ : ℝ)) (Set.Ioi 1) := by
    refine (hrad.mono_set (Ioi_subset_Ioi zero_le_one)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ (hρ : 1 < ρ)
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by
      rw [finrank_euclideanSpace_fin]
    rw [hfin, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    have hle : 2⁻¹ * (1 + ρ ^ 2) ≤ ρ ^ 2 := by nlinarith
    exact (le_mul_inv_iff₀ (by positivity)).mpr hle
  have htop : ¬ IntegrableOn (fun _ : ℝ ↦ (2⁻¹ : ℝ)) (Set.Ioi 1) := by
    rw [integrableOn_const_iff]
    simp [Real.volume_Ioi]
  exact htop hge

end SpectralCondition

end PaperLib.MeasureTheory
