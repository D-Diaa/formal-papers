module

public import PaperLib.Analysis.FourierRestriction.LevelHypersurface
public import PaperLib.Analysis.FourierRestriction.LevelHypersurfaceIntegral
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Geometry.Euclidean.Volume.Measure

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Local Chart and Away-from-Hypersurface Dyadic Cancellation Estimates

Definitions of dyadic Schwartz kernels and regularized / principal-value / surface-layer
convolutions around a level hypersurface `M = F ⁻¹' {0}` in `EuclideanSpace ℝ (Fin N)`, together
with sharp single-chart and away-from-`M` pointwise bounds and `ε → 0⁺` Sokhotski–Plemelj limits.

## Main declarations

* `MeasureTheory.dyadicKernel`, `MeasureTheory.regDyadicConv`, `MeasureTheory.imagDyadicConv`,
  `MeasureTheory.resolventDyadicConv`, `MeasureTheory.pvDyadicConv`,
  `MeasureTheory.surfaceDyadicConv`: dyadic kernel, regularized symmetric/imaginary/one-sided
  resolvent convolutions, principal-value limit, and surface-layer convolution.
* `MeasureTheory.resolventDyadicConv_eq_reg_add_imag`: algebraic splitting of the one-sided
  resolvent convolution into symmetric and imaginary parts.
* `MeasureTheory.away_piece_bounds_and_limits`: uniform bounds and `ε → 0⁺` limits for weights
  supported strictly away from `F ⁻¹' {0}`.
* `MeasureTheory.chart_piece_bounds_and_limits`: uniform sharp bounds and `ε → 0⁺` limits for
  weights supported inside a single `LocalGraphChart F`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Real RealInnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Dyadic Schwartz Kernels and Definitions -/

section Defs

variable {N : ℕ}

/-- `L¹`-normalized dyadic rescaling `z ↦ 2 ^ (k * N) • ηHat (2 ^ k • z)` of a Schwartz function
on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def dyadicKernel (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ)
    (k : ℕ) (z : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ((2 : ℝ) ^ (k * N) : ℝ) • ηHat (((2 : ℝ) ^ k : ℝ) • z)

theorem dyadicKernel_def (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ)
    (k : ℕ) (z : EuclideanSpace ℝ (Fin N)) :
    dyadicKernel ηHat k z = ((2 : ℝ) ^ (k * N) : ℝ) • ηHat (((2 : ℝ) ^ k : ℝ) • z) := rfl

@[simp]
theorem dyadicKernel_zero_scale (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ)
    (z : EuclideanSpace ℝ (Fin N)) : dyadicKernel ηHat 0 z = ηHat z := by
  simp [dyadicKernel]

/-- Regularized symmetric-resolvent dyadic convolution
`∫ (F(s) / (F(s)² + ε²)) ψHat(s) K_k(ξ - s) ds`. -/
noncomputable def regDyadicConv (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ψHat : EuclideanSpace ℝ (Fin N) → ℂ)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (k : ℕ) (ε : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ∫ s, ((F s / (F s ^ 2 + ε ^ 2) : ℝ) : ℂ) * ψHat s * dyadicKernel ηHat k (ξ - s)

theorem regDyadicConv_def (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ψHat : EuclideanSpace ℝ (Fin N) → ℂ)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (k : ℕ) (ε : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    regDyadicConv F ψHat ηHat k ε ξ =
      ∫ s, ((F s / (F s ^ 2 + ε ^ 2) : ℝ) : ℂ) * ψHat s * dyadicKernel ηHat k (ξ - s) := rfl

@[simp]
theorem regDyadicConv_zero_weight (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (k : ℕ) (ε : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : regDyadicConv F 0 ηHat k ε ξ = 0 := by
  simp [regDyadicConv]

/-- Regularized Poisson/imaginary-part dyadic convolution
`∫ (ε / (F(s)² + ε²)) ψHat(s) K_k(ξ - s) ds`. -/
noncomputable def imagDyadicConv (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ψHat : EuclideanSpace ℝ (Fin N) → ℂ)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (k : ℕ) (ε : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ∫ s, ((ε / (F s ^ 2 + ε ^ 2) : ℝ) : ℂ) * ψHat s * dyadicKernel ηHat k (ξ - s)

theorem imagDyadicConv_def (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ψHat : EuclideanSpace ℝ (Fin N) → ℂ)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (k : ℕ) (ε : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    imagDyadicConv F ψHat ηHat k ε ξ =
      ∫ s, ((ε / (F s ^ 2 + ε ^ 2) : ℝ) : ℂ) * ψHat s * dyadicKernel ηHat k (ξ - s) := rfl

@[simp]
theorem imagDyadicConv_zero_weight (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (k : ℕ) (ε : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : imagDyadicConv F 0 ηHat k ε ξ = 0 := by
  simp [imagDyadicConv]

/-- Regularized one-sided resolvent dyadic convolution
`∫ (1 / (F(s) - i σ ε)) ψHat(s) K_k(ξ - s) ds` for sign `σ : ℝ`. -/
noncomputable def resolventDyadicConv (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ψHat : EuclideanSpace ℝ (Fin N) → ℂ)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (k : ℕ) (σ ε : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ∫ s, ((F s : ℂ) - Complex.I * (σ : ℂ) * (ε : ℂ))⁻¹ * ψHat s * dyadicKernel ηHat k (ξ - s)

theorem resolventDyadicConv_def (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ψHat : EuclideanSpace ℝ (Fin N) → ℂ)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (k : ℕ) (σ ε : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    resolventDyadicConv F ψHat ηHat k σ ε ξ =
      ∫ s, ((F s : ℂ) - Complex.I * (σ : ℂ) * (ε : ℂ))⁻¹ * ψHat s *
        dyadicKernel ηHat k (ξ - s) := rfl

@[simp]
theorem resolventDyadicConv_zero_weight (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (k : ℕ) (σ ε : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : resolventDyadicConv F 0 ηHat k σ ε ξ = 0 := by
  simp [resolventDyadicConv]

/-- Limiting principal-value dyadic convolution `lim_{ε → 0⁺} regDyadicConv F ψHat ηHat k ε ξ`. -/
noncomputable def pvDyadicConv (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ψHat : EuclideanSpace ℝ (Fin N) → ℂ)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (k : ℕ)
    (ξ : EuclideanSpace ℝ (Fin N)) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ regDyadicConv F ψHat ηHat k ε ξ)

theorem pvDyadicConv_def (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ψHat : EuclideanSpace ℝ (Fin N) → ℂ)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (k : ℕ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    pvDyadicConv F ψHat ηHat k ξ =
      limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ regDyadicConv F ψHat ηHat k ε ξ) := rfl

@[simp]
theorem pvDyadicConv_zero_weight (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (k : ℕ)
    (ξ : EuclideanSpace ℝ (Fin N)) : pvDyadicConv F 0 ηHat k ξ = 0 := by
  simp [pvDyadicConv, tendsto_const_nhds.limUnder_eq]

/-- Surface-layer dyadic convolution over the zero level set `F ⁻¹' {0}` weighted by
`‖gradient F s‖⁻¹` with respect to normalized Euclidean Hausdorff measure `μHE[N - 1]`. -/
noncomputable def surfaceDyadicConv (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ψHat : EuclideanSpace ℝ (Fin N) → ℂ)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (k : ℕ)
    (ξ : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ∫ s in F ⁻¹' {0}, ((‖gradient F s‖⁻¹ : ℝ) : ℂ) * ψHat s *
    dyadicKernel ηHat k (ξ - s) ∂μHE[N - 1]

theorem surfaceDyadicConv_def (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ψHat : EuclideanSpace ℝ (Fin N) → ℂ)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (k : ℕ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    surfaceDyadicConv F ψHat ηHat k ξ =
      ∫ s in F ⁻¹' {0}, ((‖gradient F s‖⁻¹ : ℝ) : ℂ) * ψHat s *
        dyadicKernel ηHat k (ξ - s) ∂μHE[N - 1] := rfl

@[simp]
theorem surfaceDyadicConv_zero_weight (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (k : ℕ)
    (ξ : EuclideanSpace ℝ (Fin N)) : surfaceDyadicConv F 0 ηHat k ξ = 0 := by
  simp [surfaceDyadicConv]

/-- Algebraic splitting of `1 / (t - i σ ε)` when `σ ^ 2 = 1` and `ε ≠ 0`. -/
lemma inv_sub_I_mul_eq {t σ ε : ℝ} (hσ : σ ^ 2 = 1) (hε : ε ≠ 0) :
    ((t : ℂ) - Complex.I * (σ : ℂ) * (ε : ℂ))⁻¹ =
      ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) +
        Complex.I * (σ : ℂ) * ((ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
  have hden_pos : 0 < t ^ 2 + ε ^ 2 := by positivity
  have hden : ((t ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hprod : ((t : ℂ) - Complex.I * (σ : ℂ) * (ε : ℂ)) *
      ((t : ℂ) + Complex.I * (σ : ℂ) * (ε : ℂ)) = ((t ^ 2 + ε ^ 2 : ℝ) : ℂ) := by
    push_cast
    calc ((t : ℂ) - Complex.I * ↑σ * ↑ε) * ((t : ℂ) + Complex.I * ↑σ * ↑ε)
        = (t : ℂ) ^ 2 - Complex.I ^ 2 * (σ : ℂ) ^ 2 * (ε : ℂ) ^ 2 := by ring
      _ = (t : ℂ) ^ 2 + (ε : ℂ) ^ 2 := by rw [Complex.I_sq, hσc]; ring
  have hne : (t : ℂ) - Complex.I * (σ : ℂ) * (ε : ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hprod; exact hden hprod.symm
  refine inv_eq_of_mul_eq_one_right ?_
  have hrhs : ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) +
      Complex.I * (σ : ℂ) * ((ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) =
      ((t : ℂ) + Complex.I * (σ : ℂ) * (ε : ℂ)) / ((t ^ 2 + ε ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hrhs, mul_div_assoc', hprod, div_self hden]

lemma contDiff_dyadicKernel (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (k : ℕ) :
    ContDiff ℝ ∞ (dyadicKernel ηHat k) := by
  have hsmul : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin N) ↦ ((2 : ℝ) ^ k : ℝ) • z) :=
    contDiff_const_smul ((2 : ℝ) ^ k : ℝ)
  exact ((ηHat.smooth ⊤).comp hsmul).const_smul ((2 : ℝ) ^ (k * N) : ℝ)

lemma norm_dyadicKernel_eq (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ)
    (k : ℕ) (z : EuclideanSpace ℝ (Fin N)) :
    ‖dyadicKernel ηHat k z‖ = (2 : ℝ) ^ (k * N) * ‖ηHat (((2 : ℝ) ^ k : ℝ) • z)‖ := by
  rw [dyadicKernel, norm_smul, Real.norm_of_nonneg (by positivity)]

lemma fderiv_dyadicKernel (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ)
    (k : ℕ) (z : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (dyadicKernel ηHat k) z =
      ((2 : ℝ) ^ (k * N + k) : ℝ) • fderiv ℝ ηHat (((2 : ℝ) ^ k : ℝ) • z) := by
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ ((2 : ℝ) ^ k : ℝ) • w)
      (((2 : ℝ) ^ k : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) z :=
    (hasFDerivAt_id z).const_smul ((2 : ℝ) ^ k : ℝ)
  have h2 : HasFDerivAt (fun w ↦ ηHat (((2 : ℝ) ^ k : ℝ) • w))
      ((fderiv ℝ ηHat (((2 : ℝ) ^ k : ℝ) • z)).comp
        (((2 : ℝ) ^ k : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) z :=
    ((ηHat.smooth ⊤).differentiable (by simp) _).hasFDerivAt.comp z h1
  have h3 : HasFDerivAt (dyadicKernel ηHat k)
      (((2 : ℝ) ^ (k * N) : ℝ) • ((fderiv ℝ ηHat (((2 : ℝ) ^ k : ℝ) • z)).comp
        (((2 : ℝ) ^ k : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))))) z :=
    h2.const_smul ((2 : ℝ) ^ (k * N) : ℝ)
  rw [h3.fderiv]
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_smul, pow_add]

lemma norm_fderiv_dyadicKernel_eq (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ)
    (k : ℕ) (z : EuclideanSpace ℝ (Fin N)) :
    ‖fderiv ℝ (dyadicKernel ηHat k) z‖ =
      (2 : ℝ) ^ (k * N + k) * ‖fderiv ℝ ηHat (((2 : ℝ) ^ k : ℝ) • z)‖ := by
  rw [fderiv_dyadicKernel, norm_smul, Real.norm_of_nonneg (by positivity)]

lemma schwartz_one_add_norm_pow_mul_le (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : EuclideanSpace ℝ (Fin N),
      ‖ηHat z‖ ≤ C * (1 + ‖z‖) ^ (-(m : ℝ)) := by
  let C : ℝ := (2 : ℝ) ^ m * (SchwartzMap.seminorm ℝ 0 0 ηHat + SchwartzMap.seminorm ℝ m 0 ηHat)
  refine ⟨C, by positivity, fun z ↦ ?_⟩
  have hpos : 0 < 1 + ‖z‖ := by positivity
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos m)]
  have h0 : ‖ηHat z‖ ≤ SchwartzMap.seminorm ℝ 0 0 ηHat := by
    simpa using SchwartzMap.le_seminorm ℝ 0 0 ηHat z
  have hm : ‖z‖ ^ m * ‖ηHat z‖ ≤ SchwartzMap.seminorm ℝ m 0 ηHat := by
    simpa using SchwartzMap.le_seminorm ℝ m 0 ηHat z
  have hpow : (1 + ‖z‖) ^ m ≤ (2 : ℝ) ^ m * (1 + ‖z‖ ^ m) := by
    have h1 : 1 + ‖z‖ ≤ 2 * max 1 ‖z‖ := by
      have := le_max_left (1 : ℝ) ‖z‖; have := le_max_right (1 : ℝ) ‖z‖; linarith
    have h2 : (1 + ‖z‖) ^ m ≤ (2 * max 1 ‖z‖) ^ m := pow_le_pow_left₀ hpos.le h1 m
    rw [mul_pow] at h2
    have h3 : (max (1 : ℝ) ‖z‖) ^ m ≤ 1 + ‖z‖ ^ m := by
      rcases le_total 1 ‖z‖ with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg z) m]
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  calc ‖ηHat z‖ * (1 + ‖z‖) ^ m
      ≤ ‖ηHat z‖ * ((2 : ℝ) ^ m * (1 + ‖z‖ ^ m)) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = (2 : ℝ) ^ m * (‖ηHat z‖ + ‖z‖ ^ m * ‖ηHat z‖) := by ring
    _ ≤ (2 : ℝ) ^ m * (SchwartzMap.seminorm ℝ 0 0 ηHat + SchwartzMap.seminorm ℝ m 0 ηHat) := by
        gcongr

lemma schwartz_one_add_norm_pow_mul_fderiv_le (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : EuclideanSpace ℝ (Fin N),
      ‖fderiv ℝ ηHat z‖ ≤ C * (1 + ‖z‖) ^ (-(m : ℝ)) := by
  let C : ℝ := (2 : ℝ) ^ m * (SchwartzMap.seminorm ℝ 0 1 ηHat + SchwartzMap.seminorm ℝ m 1 ηHat)
  refine ⟨C, by positivity, fun z ↦ ?_⟩
  have hpos : 0 < 1 + ‖z‖ := by positivity
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos m)]
  have h0 : ‖fderiv ℝ ηHat z‖ ≤ SchwartzMap.seminorm ℝ 0 1 ηHat := by
    simpa [norm_iteratedFDeriv_one] using SchwartzMap.le_seminorm ℝ 0 1 ηHat z
  have hm : ‖z‖ ^ m * ‖fderiv ℝ ηHat z‖ ≤ SchwartzMap.seminorm ℝ m 1 ηHat := by
    simpa [norm_iteratedFDeriv_one] using SchwartzMap.le_seminorm ℝ m 1 ηHat z
  have hpow : (1 + ‖z‖) ^ m ≤ (2 : ℝ) ^ m * (1 + ‖z‖ ^ m) := by
    have h1 : 1 + ‖z‖ ≤ 2 * max 1 ‖z‖ := by
      have := le_max_left (1 : ℝ) ‖z‖; have := le_max_right (1 : ℝ) ‖z‖; linarith
    have h2 : (1 + ‖z‖) ^ m ≤ (2 * max 1 ‖z‖) ^ m := pow_le_pow_left₀ hpos.le h1 m
    rw [mul_pow] at h2
    have h3 : (max (1 : ℝ) ‖z‖) ^ m ≤ 1 + ‖z‖ ^ m := by
      rcases le_total 1 ‖z‖ with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg z) m]
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  calc ‖fderiv ℝ ηHat z‖ * (1 + ‖z‖) ^ m
      ≤ ‖fderiv ℝ ηHat z‖ * ((2 : ℝ) ^ m * (1 + ‖z‖ ^ m)) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = (2 : ℝ) ^ m * (‖fderiv ℝ ηHat z‖ + ‖z‖ ^ m * ‖fderiv ℝ ηHat z‖) := by ring
    _ ≤ (2 : ℝ) ^ m * (SchwartzMap.seminorm ℝ 0 1 ηHat + SchwartzMap.seminorm ℝ m 1 ηHat) := by
        gcongr

lemma integral_norm_dyadicKernel_eq (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (k : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin N), ‖dyadicKernel ηHat k z‖ =
      ∫ u : EuclideanSpace ℝ (Fin N), ‖ηHat u‖ := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by
    simp [finrank_euclideanSpace]
  have h1 : (fun z ↦ ‖dyadicKernel ηHat k z‖) =
      fun z ↦ (2 : ℝ) ^ (k * N) * ‖ηHat (((2 : ℝ) ^ k : ℝ) • z)‖ :=
    funext fun z ↦ norm_dyadicKernel_eq ηHat k z
  rw [h1, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (μ := volume) (fun u ↦ ‖ηHat u‖) ((2 : ℝ) ^ k)
      (hR := by positivity),
    hfin, smul_eq_mul, ← pow_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

lemma integral_slice_dyadic_decay {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    (y₀ : EuclideanSpace ℝ (Fin (N - 1))) :
    ∫ y : EuclideanSpace ℝ (Fin (N - 1)),
        (2 : ℝ) ^ (k * N) * (1 + (2 : ℝ) ^ k * ‖y₀ - y‖) ^ (-((N + 1 : ℕ) : ℝ)) =
      (2 : ℝ) ^ k * ∫ u : EuclideanSpace ℝ (Fin (N - 1)),
        (1 + ‖u‖) ^ (-((N + 1 : ℕ) : ℝ)) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (N - 1))) = N - 1 := by
    simp [finrank_euclideanSpace]
  have hsub : ∀ y : EuclideanSpace ℝ (Fin (N - 1)),
      (2 : ℝ) ^ k * ‖y₀ - y‖ = ‖((2 : ℝ) ^ k : ℝ) • (y₀ - y)‖ := fun y ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  simp_rw [hsub]
  rw [integral_const_mul,
    integral_sub_left_eq_self
      (fun u : EuclideanSpace ℝ (Fin (N - 1)) ↦
        (1 + ‖((2 : ℝ) ^ k : ℝ) • u‖) ^ (-((N + 1 : ℕ) : ℝ))) volume y₀,
    Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun u : EuclideanSpace ℝ (Fin (N - 1)) ↦ (1 + ‖u‖) ^ (-((N + 1 : ℕ) : ℝ)))
      ((2 : ℝ) ^ k) (hR := by positivity),
    hfin, smul_eq_mul, ← mul_assoc]
  congr 1
  have hmul : k * N = k * (N - 1) + k := by
    have : N = (N - 1) + 1 := by omega
    conv_lhs => rw [this, mul_add, mul_one]
  rw [hmul, pow_add, ← pow_mul, mul_comm ((2 : ℝ) ^ (k * (N - 1))), mul_assoc,
    mul_inv_cancel₀ (by positivity), mul_one]

lemma integrable_slice_dyadic_decay {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    (y₀ : EuclideanSpace ℝ (Fin (N - 1))) :
    Integrable (fun y : EuclideanSpace ℝ (Fin (N - 1)) ↦
      (2 : ℝ) ^ (k * N) * (1 + (2 : ℝ) ^ k * ‖y₀ - y‖) ^ (-((N + 1 : ℕ) : ℝ))) := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (N - 1))) : ℝ) < ((N + 1 : ℕ) : ℝ) := by
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    exact_mod_cast (show N - 1 < N + 1 by omega)
  have hbase : Integrable (fun u : EuclideanSpace ℝ (Fin (N - 1)) ↦
      (1 + ‖u‖) ^ (-((N + 1 : ℕ) : ℝ))) := integrable_one_add_norm hfin
  have hsc : Integrable (fun u : EuclideanSpace ℝ (Fin (N - 1)) ↦
      (1 + ‖((2 : ℝ) ^ k : ℝ) • u‖) ^ (-((N + 1 : ℕ) : ℝ))) :=
    hbase.comp_smul (show ((2 : ℝ) ^ k : ℝ) ≠ 0 by positivity)
  have htr : Integrable (fun y : EuclideanSpace ℝ (Fin (N - 1)) ↦
      (1 + ‖((2 : ℝ) ^ k : ℝ) • (y₀ - y)‖) ^ (-((N + 1 : ℕ) : ℝ))) :=
    hsc.comp_sub_left y₀
  refine (htr.const_mul ((2 : ℝ) ^ (k * N))).congr (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]

lemma resolventDyadicConv_eq_reg_add_imag {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : Continuous F) {ψHat : EuclideanSpace ℝ (Fin N) → ℂ}
    (hψ_cont : Continuous ψHat) (hψ_cpt : HasCompactSupport ψHat)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (k : ℕ)
    {σ ε : ℝ} (hσ : σ ^ 2 = 1) (hε : ε ≠ 0) (ξ : EuclideanSpace ℝ (Fin N)) :
    resolventDyadicConv F ψHat ηHat k σ ε ξ =
      regDyadicConv F ψHat ηHat k ε ξ +
        Complex.I * (σ : ℂ) * imagDyadicConv F ψHat ηHat k ε ξ := by
  have hint_reg : Integrable (fun s ↦
      ((F s / (F s ^ 2 + ε ^ 2) : ℝ) : ℂ) * ψHat s * dyadicKernel ηHat k (ξ - s)) := by
    have hcont : Continuous (fun s ↦
        ((F s / (F s ^ 2 + ε ^ 2) : ℝ) : ℂ) * ψHat s * dyadicKernel ηHat k (ξ - s)) := by
      refine Continuous.mul (Continuous.mul ?_ hψ_cont)
        ((contDiff_dyadicKernel ηHat k).continuous.comp (continuous_const.sub continuous_id))
      exact Complex.continuous_ofReal.comp
        (hF.div ((hF.pow 2).add continuous_const) fun s ↦ by positivity)
    exact hcont.integrable_of_hasCompactSupport ((hψ_cpt.mul_left).mul_right)
  have hint_im : Integrable (fun s ↦
      ((ε / (F s ^ 2 + ε ^ 2) : ℝ) : ℂ) * ψHat s * dyadicKernel ηHat k (ξ - s)) := by
    have hcont : Continuous (fun s ↦
        ((ε / (F s ^ 2 + ε ^ 2) : ℝ) : ℂ) * ψHat s * dyadicKernel ηHat k (ξ - s)) := by
      refine Continuous.mul (Continuous.mul ?_ hψ_cont)
        ((contDiff_dyadicKernel ηHat k).continuous.comp (continuous_const.sub continuous_id))
      exact Complex.continuous_ofReal.comp
        (continuous_const.div ((hF.pow 2).add continuous_const) fun s ↦ by positivity)
    exact hcont.integrable_of_hasCompactSupport ((hψ_cpt.mul_left).mul_right)
  rw [resolventDyadicConv, regDyadicConv, imagDyadicConv, ← integral_const_mul,
    ← integral_add hint_reg (hint_im.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [inv_sub_I_mul_eq hσ hε]
  ring

lemma integrable_norm_dyadicKernel
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (k : ℕ) (ξ : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun s ↦ ‖dyadicKernel ηHat k (ξ - s)‖) volume := by
  have hsc := (ηHat.integrable (μ := volume)).norm.comp_smul
    (show ((2 : ℝ) ^ k : ℝ) ≠ 0 by positivity)
  exact ((hsc.const_mul ((2 : ℝ) ^ (k * N))).congr
    (Eventually.of_forall fun z ↦ (norm_dyadicKernel_eq ηHat k z).symm)).comp_sub_left ξ

end Defs

/-! ### Section 2: Away-from-`M` and 1D Cancellation Helpers -/

section SinglePiece

variable {N : ℕ}

/-- Exact 1D Poisson integral `∫_{(-η, η)} ε / (t² + ε²) dt = 2 arctan(η / ε)` (`η, ε > 0`). -/
lemma integral_poisson_Ioo_eq {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∫ t in Ioo (-η) η, ε / (t ^ 2 + ε ^ 2) = 2 * Real.arctan (η / ε) := by
  have heq : ∫ t in Ioo (-η) η, ε / (t ^ 2 + ε ^ 2) =
      ∫ t in (-η)..η, ε / (t ^ 2 + ε ^ 2) := by
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hderiv : ∀ t ∈ uIcc (-η) η,
      HasDerivAt (fun x : ℝ ↦ Real.arctan (x / ε)) (ε / (t ^ 2 + ε ^ 2)) t := by
    intro t _
    have h1 := (Real.hasDerivAt_arctan (t / ε)).comp t ((hasDerivAt_id' t).div_const ε)
    refine h1.congr_deriv ?_
    have hne : t ^ 2 + ε ^ 2 ≠ 0 := by positivity
    have hne2 : 1 + (t / ε) ^ 2 ≠ 0 := by positivity
    field_simp [hε.ne', hne, hne2]
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ ε / (t ^ 2 + ε ^ 2)) volume (-η) η :=
    (continuous_const.div ((continuous_id.pow 2).add continuous_const) fun t ↦ by
      have : 0 < t ^ 2 + ε ^ 2 := by positivity
      exact this.ne').intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, neg_div, Real.arctan_neg,
    sub_neg_eq_add, two_mul]

/-- Elementary 1D bound `∫_{(-η, η)} ε / (t² + ε²) dt ≤ π` for `η > 0, ε > 0`. -/
lemma integral_poisson_Ioo_le_pi {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∫ t in Ioo (-η) η, ε / (t ^ 2 + ε ^ 2) ≤ π := by
  rw [integral_poisson_Ioo_eq hη hε]
  linarith [Real.arctan_lt_pi_div_two (η / ε)]

/-- Odd-kernel pairing identity on a symmetric interval `Ioo (-η) η`. -/
lemma integral_odd_resolvent_pair {η ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℂ} (hf : IntegrableOn f (Ioo (-η) η) volume) :
    ∫ t in Ioo (-η) η, ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * f t =
      ((1 / 2 : ℝ) : ℂ) * ∫ t in Ioo (-η) η,
        ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * (f t - f (-t)) := by
  have hker_bd : ∀ t : ℝ, ‖((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ)‖ ≤ (2 * ε)⁻¹ := fun t ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < t ^ 2 + ε ^ 2), div_le_iff₀ (by positivity)]
    have h2 : 2 * ε * |t| ≤ t ^ 2 + ε ^ 2 := by
      nlinarith [sq_nonneg (|t| - ε), sq_abs t]
    calc |t| = (2 * ε)⁻¹ * (2 * ε * |t|) := by field_simp [hε.ne']
      _ ≤ (2 * ε)⁻¹ * (t ^ 2 + ε ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hker_cont : Continuous (fun t : ℝ ↦ ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_id.div ((continuous_id.pow 2).add continuous_const) fun t ↦ by
        have hpos : 0 < t ^ 2 + ε ^ 2 := by positivity
        exact hpos.ne')
  have h1 : IntegrableOn (fun t : ℝ ↦ ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * f t)
      (Ioo (-η) η) volume := by
    refine Integrable.mono' (hf.norm.const_mul (2 * ε)⁻¹)
      (hker_cont.aestronglyMeasurable.mul hf.aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hker_bd t) (norm_nonneg _)
  have hneg_pre : Neg.neg ⁻¹' Ioo (-η) η = Ioo (-η) η := by
    ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;>
      linarith
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) (volume.restrict (Ioo (-η) η))
      (volume.restrict (Ioo (-η) η)) := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (s := Ioo (-η) η) measurableSet_Ioo
    rwa [hneg_pre] at h
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding
  have h2_int : IntegrableOn (fun t : ℝ ↦ ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * f (-t))
      (Ioo (-η) η) volume := by
    have hc := (hmp.integrable_comp_emb hemb).mpr h1
    refine hc.neg.congr (Eventually.of_forall fun t ↦ ?_)
    change -(((-t / ((-t) ^ 2 + ε ^ 2) : ℝ) : ℂ) * f (-t)) = _
    rw [neg_sq, neg_div, Complex.ofReal_neg, neg_mul, neg_neg]
  have hneg_eq : ∫ t in Ioo (-η) η, ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * f t =
      -(∫ t in Ioo (-η) η, ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * f (-t)) := by
    have hcomp := (hmp.integral_comp hemb
      (fun t : ℝ ↦ ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * f t)).symm
    rw [hcomp, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    change ((-t / ((-t) ^ 2 + ε ^ 2) : ℝ) : ℂ) * f (-t) = _
    rw [neg_sq, neg_div, Complex.ofReal_neg, neg_mul]
  have hsub : ∫ t in Ioo (-η) η, ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * (f t - f (-t)) =
      (∫ t in Ioo (-η) η, ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * f t) -
        (∫ t in Ioo (-η) η, ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * f (-t)) := by
    rw [← integral_sub h1 h2_int]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); ring
  have hsum : (∫ t in Ioo (-η) η, ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * f t) +
      (∫ t in Ioo (-η) η, ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * f t) =
      ∫ t in Ioo (-η) η, ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * (f t - f (-t)) := by
    rw [hsub]; nth_rw 2 [hneg_eq]; ring
  rw [← hsum]; push_cast; ring

/-- Uniform bounds and `ε → 0⁺` limits for a smooth piece `ψ` supported strictly away from `M`. -/
lemma away_piece_bounds_and_limits {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContDiff ℝ ∞ F) {ψ : EuclideanSpace ℝ (Fin N) → ℂ} (hψ_smooth : ContDiff ℝ ∞ ψ)
    (hψ_cpt : HasCompactSupport ψ) (haway : ∀ ξ ∈ tsupport ψ, F ξ ≠ 0)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) {R : ℝ} (hR : 0 < R) :
    (∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) {ε : ℝ} (ξ : EuclideanSpace ℝ (Fin N)),
      0 < ε → |F ξ| ≤ R →
        ‖regDyadicConv F ψ ηHat k ε ξ‖ ≤ C / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) ∧
        ‖imagDyadicConv F ψ ηHat k ε ξ‖ ≤ C / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) ∧
        ‖surfaceDyadicConv F ψ ηHat k ξ‖ ≤ C / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|)) ∧
    (∀ (k : ℕ) (ξ : EuclideanSpace ℝ (Fin N)),
      (∃ L : ℂ, Tendsto (fun ε ↦ regDyadicConv F ψ ηHat k ε ξ) (𝓝[>] 0) (𝓝 L)) ∧
      Tendsto (fun ε ↦ imagDyadicConv F ψ ηHat k ε ξ) (𝓝[>] 0)
        (𝓝 ((π : ℂ) * surfaceDyadicConv F ψ ηHat k ξ)) ∧
      IntegrableOn (fun s ↦ ((‖gradient F s‖⁻¹ : ℝ) : ℂ) * ψ s * dyadicKernel ηHat k (ξ - s))
        (F ⁻¹' {0}) μHE[N - 1]) := by
  have hsurf_zero_pt : ∀ k ξ, ∀ s ∈ F ⁻¹' ({0} : Set ℝ),
      ((‖gradient F s‖⁻¹ : ℝ) : ℂ) * ψ s * dyadicKernel ηHat k (ξ - s) = 0 := fun k ξ s hs ↦ by
    rw [image_eq_zero_of_notMem_tsupport (fun hmem ↦ haway s hmem hs), mul_zero, zero_mul]
  have hsurf_zero : ∀ k ξ, surfaceDyadicConv F ψ ηHat k ξ = 0 := fun k ξ ↦
    setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ hsurf_zero_pt k ξ s hs
  obtain ⟨c, hc_pos, hc_le⟩ : ∃ c : ℝ, 0 < c ∧ ∀ s ∈ tsupport ψ, c ≤ |F s| := by
    by_cases hne : (tsupport ψ).Nonempty
    · obtain ⟨s₀, hs₀, hmin⟩ := hψ_cpt.exists_isMinOn hne hF.continuous.abs.continuousOn
      exact ⟨|F s₀|, abs_pos.mpr (haway s₀ hs₀), fun s hs ↦ hmin hs⟩
    · exact ⟨1, one_pos, fun s hs ↦ False.elim (hne ⟨s, hs⟩)⟩
  obtain ⟨Mψ, hMψ_nonneg, hMψ_le⟩ : ∃ Mψ : ℝ, 0 ≤ Mψ ∧ ∀ s, ‖ψ s‖ ≤ Mψ := by
    obtain ⟨C, hC⟩ := hψ_smooth.continuous.bounded_above_of_compact_support hψ_cpt
    exact ⟨max C 0, le_max_right _ _, fun s ↦ (hC s).trans (le_max_left _ _)⟩
  let Iη : ℝ := ∫ u : EuclideanSpace ℝ (Fin N), ‖ηHat u‖
  have hIη_nonneg : 0 ≤ Iη := integral_nonneg fun _ ↦ norm_nonneg _
  have hK_eq : ∀ k ξ, ∫ s, ‖dyadicKernel ηHat k (ξ - s)‖ = Iη := fun k ξ ↦ by
    rw [integral_sub_left_eq_self (fun z ↦ ‖dyadicKernel ηHat k z‖) volume ξ,
      integral_norm_dyadicKernel_eq]
  have hfrac_reg : ∀ (s : EuclideanSpace ℝ (Fin N)) {ε : ℝ},
      s ∈ tsupport ψ → 0 < ε → |F s / (F s ^ 2 + ε ^ 2)| ≤ c⁻¹ := by
    intro s ε hs hε
    have hFs : c ≤ |F s| := hc_le s hs
    rw [abs_div, abs_of_pos (by positivity : 0 < F s ^ 2 + ε ^ 2), div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ c⁻¹ * |F s| := by rw [inv_mul_eq_div, one_le_div hc_pos]; exact hFs
    have h2 : |F s| ^ 2 ≤ F s ^ 2 + ε ^ 2 := by rw [sq_abs]; linarith [sq_nonneg ε]
    nlinarith [abs_nonneg (F s), inv_nonneg.mpr hc_pos.le]
  have hfrac_im : ∀ (s : EuclideanSpace ℝ (Fin N)) {ε : ℝ},
      s ∈ tsupport ψ → 0 < ε → |ε / (F s ^ 2 + ε ^ 2)| ≤ c⁻¹ := by
    intro s ε hs hε
    have hFs : c ≤ |F s| := hc_le s hs
    rw [abs_of_pos (by positivity : 0 < ε / (F s ^ 2 + ε ^ 2)), div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ c⁻¹ * |F s| := by rw [inv_mul_eq_div, one_le_div hc_pos]; exact hFs
    have h2 : 2 * |F s| * ε ≤ F s ^ 2 + ε ^ 2 := by nlinarith [sq_nonneg (|F s| - ε), sq_abs (F s)]
    nlinarith [inv_nonneg.mpr hc_pos.le]
  have hbound : ∀ k ε ξ, 0 < ε →
      ‖regDyadicConv F ψ ηHat k ε ξ‖ ≤ c⁻¹ * Mψ * Iη ∧
      ‖imagDyadicConv F ψ ηHat k ε ξ‖ ≤ c⁻¹ * Mψ * Iη := by
    intro k ε ξ hε
    have hint_dom : Integrable (fun s ↦ c⁻¹ * Mψ * ‖dyadicKernel ηHat k (ξ - s)‖) volume :=
      (integrable_norm_dyadicKernel ηHat k ξ).const_mul (c⁻¹ * Mψ)
    constructor
    · rw [regDyadicConv]
      refine (norm_integral_le_integral_norm _).trans <|
        (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_dom
          (Eventually.of_forall fun s ↦ ?_)).trans_eq (by rw [integral_const_mul, hK_eq])
      dsimp only
      by_cases hs : s ∈ tsupport ψ
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hfrac_reg s hs hε) (hMψ_le s) (norm_nonneg _) (by positivity))
          (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hs, mul_zero, zero_mul, norm_zero]; positivity
    · rw [imagDyadicConv]
      refine (norm_integral_le_integral_norm _).trans <|
        (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_dom
          (Eventually.of_forall fun s ↦ ?_)).trans_eq (by rw [integral_const_mul, hK_eq])
      dsimp only
      by_cases hs : s ∈ tsupport ψ
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hfrac_im s hs hε) (hMψ_le s) (norm_nonneg _) (by positivity)) (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hs, mul_zero, zero_mul, norm_zero]; positivity
  refine ⟨⟨(c⁻¹ * Mψ * Iη + 1) * (1 + R), by positivity, fun k ε ξ hε hξR ↦ ?_⟩, fun k ξ ↦ ?_⟩
  · have hden_le : (2 : ℝ) ^ (-(k : ℝ)) + |F ξ| ≤ 1 + R := by
      have h2k : (2 : ℝ) ^ (-(k : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      linarith
    have hden_pos : 0 < (2 : ℝ) ^ (-(k : ℝ)) + |F ξ| := by positivity
    have hM0 : 0 ≤ c⁻¹ * Mψ * Iη := by positivity
    have hconst : c⁻¹ * Mψ * Iη ≤
        ((c⁻¹ * Mψ * Iη + 1) * (1 + R)) / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
      rw [le_div_iff₀ hden_pos]; nlinarith
    refine ⟨(hbound k ε ξ hε).1.trans hconst, (hbound k ε ξ hε).2.trans hconst, ?_⟩
    rw [hsurf_zero, norm_zero]; exact div_nonneg (by positivity) hden_pos.le
  · refine ⟨⟨∫ s, (((F s)⁻¹ : ℝ) : ℂ) * ψ s * dyadicKernel ηHat k (ξ - s), ?_⟩, ?_, ?_⟩
    · refine tendsto_integral_filter_of_dominated_convergence
        (fun s ↦ c⁻¹ * Mψ * ‖dyadicKernel ηHat k (ξ - s)‖) ?_ ?_
        ((integrable_norm_dyadicKernel ηHat k ξ).const_mul (c⁻¹ * Mψ)) ?_
      · refine eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_
        exact ((Complex.continuous_ofReal.comp (hF.continuous.div
          ((hF.continuous.pow 2).add continuous_const) fun s ↦ by
            have hpos : 0 < F s ^ 2 + ε ^ 2 := by positivity
            exact hpos.ne')).mul
          hψ_smooth.continuous |>.mul ((contDiff_dyadicKernel ηHat k).continuous.comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable
      · refine eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
          Eventually.of_forall fun s ↦ ?_
        by_cases hs : s ∈ tsupport ψ
        · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hfrac_reg s hs hε) (hMψ_le s) (norm_nonneg _) (by positivity))
            (norm_nonneg _)
        · rw [image_eq_zero_of_notMem_tsupport hs, mul_zero, zero_mul, norm_zero]; positivity
      · refine Eventually.of_forall fun s ↦ ?_
        by_cases hs : s ∈ tsupport ψ
        · have hFs : F s ≠ 0 := haway s hs
          have htend : Tendsto (fun ε : ℝ ↦ F s / (F s ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 (F s)⁻¹) := by
            have h1 : Tendsto (fun ε : ℝ ↦ F s / (F s ^ 2 + ε ^ 2)) (𝓝 0)
                (𝓝 (F s / (F s ^ 2 + (0 : ℝ) ^ 2))) :=
              tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_id.pow 2)) (by positivity)
            have h2 : F s / (F s ^ 2 + (0 : ℝ) ^ 2) = (F s)⁻¹ := by
              rw [zero_pow two_ne_zero, add_zero, sq, div_mul_cancel_left₀ hFs]
            rw [h2] at h1; exact h1.mono_left nhdsWithin_le_nhds
          exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp htend).mul_const _).mul_const
            _
        · simp [image_eq_zero_of_notMem_tsupport hs]
    · rw [hsurf_zero, mul_zero]
      have hzero_lim : Tendsto (fun ε : ℝ ↦ (ε / c ^ 2) * Mψ * Iη) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun ε : ℝ ↦ (ε / c ^ 2) * Mψ * Iη) (𝓝 0)
            (𝓝 ((0 / c ^ 2) * Mψ * Iη)) :=
          ((tendsto_id.div_const _).mul_const _).mul_const _
        simpa using h1.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hzero_lim
      refine eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_
      rw [imagDyadicConv]
      refine (norm_integral_le_integral_norm _).trans <|
        (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((integrable_norm_dyadicKernel ηHat k ξ).const_mul ((ε / c ^ 2) * Mψ))
          (Eventually.of_forall fun s ↦ ?_)).trans_eq (by rw [integral_const_mul, hK_eq])
      dsimp only
      by_cases hs : s ∈ tsupport ψ
      · have hFs : c ≤ |F s| := hc_le s hs
        have hfrac : |ε / (F s ^ 2 + ε ^ 2)| ≤ ε / c ^ 2 := by
          rw [abs_of_pos (by positivity : 0 < ε / (F s ^ 2 + ε ^ 2))]
          refine div_le_div_of_nonneg_left hε.le (by positivity) ?_
          nlinarith [sq_abs (F s), sq_nonneg ε]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hfrac (hMψ_le s) (norm_nonneg _) (by positivity)) (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hs, mul_zero, zero_mul, norm_zero]; positivity
    · exact (integrableOn_zero (μ := μHE[N - 1]) (s := F ⁻¹' {0})).congr_fun
        (fun s hs ↦ (hsurf_zero_pt k ξ s hs).symm)
        (measurableSet_preimage hF.continuous.measurable (measurableSet_singleton 0))

end SinglePiece

end MeasureTheory
