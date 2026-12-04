/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SphericalMaximal

/-!
# The Bilinear Circular Maximal Operator on $\mathbb{R}$

This module introduces the one-dimensional complex-valued bilinear circular average, its positive
(`ℝ≥0∞`) variant, and the local (`t ∈ [1, 2]`) and global (`t > 0`) bilinear circular maximal
operators, and establishes their basic properties unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Operators and pointwise domination**:
   `PaperLib.MeasureTheory.circularBilinearAverage`,
   `PaperLib.MeasureTheory.circularBilinearPosAverage`,
   `PaperLib.MeasureTheory.localCircularBilinearMaximal`,
   `PaperLib.MeasureTheory.globalCircularBilinearMaximal`, with `_def` and `_apply` API lemmas,
   `enorm_circularBilinearAverage_le_posAverage`, and `localCircularBilinearMaximal_le_global`.
2. **Bridge to Euclidean bilinear spherical averages and symmetries**:
   `PaperLib.MeasureTheory.circularBilinearAverage_real_eq_bilinearSphericalAverage` connects the
   complex circular average of continuous real functions to
   `PaperLib.MeasureTheory.bilinearSphericalAverage` on `EuclideanSpace ℝ (Fin 1)`, together with
   translation covariance (`circularBilinearAverage_translation`,
   `circularBilinearPosAverage_translation`, `localCircularBilinearMaximal_translation`,
   `globalCircularBilinearMaximal_translation`) and dilation covariance
   (`circularBilinearAverage_dilation`, `circularBilinearPosAverage_dilation`,
   `globalCircularBilinearMaximal_dilation`).
3. **Base cases, constant-one witnesses, and dilation-scaling sharpness**:
   `PaperLib.MeasureTheory.globalCircularBilinearMaximal_le_of_bdd` and
   `PaperLib.MeasureTheory.localCircularBilinearMaximal_le_of_bdd` establish unconditional
   `L^∞ × L^∞ → L^∞` bounds, `*_const_one` computes the constant-one values, and
   `PaperLib.MeasureTheory.not_globalCircularBilinearMaximal_bound_of_scaling_ne` (with its
   `AEStronglyMeasurable` corollary) proves that the scaling relation `1 / r = 1 / p + 1 / q` is
   necessary even on continuous compactly supported inputs.

## Main definitions

* `PaperLib.MeasureTheory.circularBilinearAverage`: complex-valued bilinear circular average.
* `PaperLib.MeasureTheory.circularBilinearPosAverage`: `ℝ≥0∞`-valued bilinear circular average.
* `PaperLib.MeasureTheory.localCircularBilinearMaximal`: maximal operator over radii `t ∈ [1, 2]`.
* `PaperLib.MeasureTheory.globalCircularBilinearMaximal`: maximal operator over radii `t > 0`.

## Main results

In `namespace PaperLib.MeasureTheory`:

* `circularBilinearAverage_def`, `circularBilinearAverage_apply`,
  `circularBilinearPosAverage_def`, `circularBilinearPosAverage_apply`,
  `localCircularBilinearMaximal_def`, `localCircularBilinearMaximal_apply`,
  `globalCircularBilinearMaximal_def`, `globalCircularBilinearMaximal_apply`
* `circularBilinearAverage_zero_left`, `circularBilinearAverage_zero_right`,
  `circularBilinearPosAverage_zero_left`, `circularBilinearPosAverage_zero_right`,
  `localCircularBilinearMaximal_zero_left`, `localCircularBilinearMaximal_zero_right`,
  `globalCircularBilinearMaximal_zero_left`, `globalCircularBilinearMaximal_zero_right`
* `circularBilinearPosAverage_mono`, `globalCircularBilinearMaximal_mono`
* `circularBilinearPosAverage_const_smul_left`, `circularBilinearPosAverage_const_smul_right`,
  `globalCircularBilinearMaximal_const_smul_left`,
  `globalCircularBilinearMaximal_const_smul_right`
* `enorm_circularBilinearAverage_le_posAverage`, `localCircularBilinearMaximal_le_global`
* `circularBilinearAverage_real_eq_bilinearSphericalAverage`
* `circularBilinearAverage_translation`, `circularBilinearPosAverage_translation`,
  `localCircularBilinearMaximal_translation`, `globalCircularBilinearMaximal_translation`,
  `circularBilinearAverage_dilation`, `circularBilinearPosAverage_dilation`,
  `globalCircularBilinearMaximal_dilation`
* `globalCircularBilinearMaximal_le_of_bdd`, `localCircularBilinearMaximal_le_of_bdd`,
  `circularBilinearAverage_const_one`, `circularBilinearPosAverage_const_one`,
  `localCircularBilinearMaximal_const_one`, `globalCircularBilinearMaximal_const_one`,
  `not_globalCircularBilinearMaximal_bound_of_scaling_ne`,
  `not_globalCircularBilinearMaximal_aestronglyMeasurable_bound_of_scaling_ne`

## References

* M. T. Lacey, *The bilinear maximal functions map into $L^p$ for $2/3 < p \le 1$*,
  Ann. of Math. (2) **151** (2000), no. 1, 35–57, `doi:10.2307/121111`.
* E.-H. Jeong and S. Lee, *Maximal estimates for the bilinear spherical averages and the bilinear
  Bochner–Riesz operators*, J. Funct. Anal. **279** (2020), no. 7, Paper No. 108629,
  `doi:10.1016/j.jfa.2020.108629`.
* M. Christ and Z. Zhou, *A class of singular bilinear maximal functions*,
  J. Funct. Anal. **287** (2024), no. 8, Paper No. 110572, `doi:10.1016/j.jfa.2024.110572`.
* G. Dosidis and J. P. G. Ramos, *A note on the 1D bilinear circular maximal function*,
  Proc. Edinb. Math. Soc. (2) **67** (2024), no. 4, 1185–1204.
* C. Muscalu and W. Schlag, *Classical and Multilinear Harmonic Analysis*, Cambridge University
  Press, 2013, `doi:10.1017/cbo9781139047081`.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer, 2014,
  `doi:10.1007/978-1-4939-1230-8`.

## Tags

bilinear circular maximal operator, spherical average, dilation scaling, harmonic analysis
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.MeasureTheory

/-! ### 1. Bilinear Circular Averages and Maximal Operators -/

section CoreDefs

/-- The one-dimensional complex-valued **bilinear circular average** of `f, g : ℝ → ℂ` at radius
`t : ℝ` and base point `x : ℝ`:
`(2π)⁻¹ ∫_0^{2π} f(x - t cos θ) g(x - t sin θ) dθ`. -/
def circularBilinearAverage (t : ℝ) (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (x - t * Real.cos θ) * g (x - t * Real.sin θ)

/-- Definitional unfolding of `PaperLib.MeasureTheory.circularBilinearAverage`. -/
theorem circularBilinearAverage_def (t : ℝ) (f g : ℝ → ℂ) :
    circularBilinearAverage t f g = fun x ↦
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f (x - t * Real.cos θ) * g (x - t * Real.sin θ) := by
  funext x; unfold circularBilinearAverage; rfl

/-- Pointwise evaluation formula for `PaperLib.MeasureTheory.circularBilinearAverage`. -/
theorem circularBilinearAverage_apply (t : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    circularBilinearAverage t f g x =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f (x - t * Real.cos θ) * g (x - t * Real.sin θ) := by
  unfold circularBilinearAverage; rfl

/-- The positive (`ℝ≥0∞`-valued) **bilinear circular average** of `f, g : ℝ → ℂ` at radius
`t : ℝ` and base point `x : ℝ`:
`(2π)⁻¹ ∫⁻ θ in (0, 2π], ‖f(x - t cos θ)‖ₑ * ‖g(x - t sin θ)‖ₑ`. -/
def circularBilinearPosAverage (t : ℝ) (f g : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ *
    ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ‖f (x - t * Real.cos θ)‖ₑ * ‖g (x - t * Real.sin θ)‖ₑ

/-- Definitional unfolding of `PaperLib.MeasureTheory.circularBilinearPosAverage`. -/
theorem circularBilinearPosAverage_def (t : ℝ) (f g : ℝ → ℂ) :
    circularBilinearPosAverage t f g = fun x ↦
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
          ‖f (x - t * Real.cos θ)‖ₑ * ‖g (x - t * Real.sin θ)‖ₑ := by
  funext x; unfold circularBilinearPosAverage; rfl

/-- Pointwise evaluation formula for `PaperLib.MeasureTheory.circularBilinearPosAverage`. -/
theorem circularBilinearPosAverage_apply (t : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    circularBilinearPosAverage t f g x =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
          ‖f (x - t * Real.cos θ)‖ₑ * ‖g (x - t * Real.sin θ)‖ₑ := by
  unfold circularBilinearPosAverage; rfl

/-- The **local bilinear circular maximal operator** over radii `t ∈ [1, 2]`:
`⨆ t ∈ Set.Icc (1 : ℝ) 2, ‖circularBilinearAverage t f g x‖ₑ`. -/
def localCircularBilinearMaximal (f g : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ Set.Icc (1 : ℝ) 2, ‖circularBilinearAverage t f g x‖ₑ

/-- Definitional unfolding of `PaperLib.MeasureTheory.localCircularBilinearMaximal`. -/
theorem localCircularBilinearMaximal_def (f g : ℝ → ℂ) :
    localCircularBilinearMaximal f g = fun x ↦
      ⨆ t ∈ Set.Icc (1 : ℝ) 2, ‖circularBilinearAverage t f g x‖ₑ := by
  funext x; unfold localCircularBilinearMaximal; rfl

/-- Pointwise evaluation formula for `PaperLib.MeasureTheory.localCircularBilinearMaximal`. -/
theorem localCircularBilinearMaximal_apply (f g : ℝ → ℂ) (x : ℝ) :
    localCircularBilinearMaximal f g x =
      ⨆ t ∈ Set.Icc (1 : ℝ) 2, ‖circularBilinearAverage t f g x‖ₑ := by
  unfold localCircularBilinearMaximal; rfl

/-- The **global bilinear circular maximal operator** over all positive radii `t > 0`:
`⨆ t ∈ Set.Ioi (0 : ℝ), circularBilinearPosAverage t f g x`. -/
def globalCircularBilinearMaximal (f g : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ Set.Ioi (0 : ℝ), circularBilinearPosAverage t f g x

/-- Definitional unfolding of `PaperLib.MeasureTheory.globalCircularBilinearMaximal`. -/
theorem globalCircularBilinearMaximal_def (f g : ℝ → ℂ) :
    globalCircularBilinearMaximal f g = fun x ↦
      ⨆ t ∈ Set.Ioi (0 : ℝ), circularBilinearPosAverage t f g x := by
  funext x; unfold globalCircularBilinearMaximal; rfl

/-- Pointwise evaluation formula for `PaperLib.MeasureTheory.globalCircularBilinearMaximal`. -/
theorem globalCircularBilinearMaximal_apply (f g : ℝ → ℂ) (x : ℝ) :
    globalCircularBilinearMaximal f g x =
      ⨆ t ∈ Set.Ioi (0 : ℝ), circularBilinearPosAverage t f g x := by
  unfold globalCircularBilinearMaximal; rfl

end CoreDefs

/-! ### 2. Zero-Input, Monotonicity, Homogeneity, Euclidean Bridge, and Symmetries -/

section BasicProperties

/-- Vanishing of `circularBilinearAverage` when the first argument is zero. -/
@[simp]
theorem circularBilinearAverage_zero_left (t : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    circularBilinearAverage t 0 g x = 0 := by
  simp [circularBilinearAverage_apply]

/-- Vanishing of `circularBilinearAverage` when the second argument is zero. -/
@[simp]
theorem circularBilinearAverage_zero_right (t : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    circularBilinearAverage t f 0 x = 0 := by
  simp [circularBilinearAverage_apply]

/-- Vanishing of `circularBilinearPosAverage` when the first argument is zero. -/
@[simp]
theorem circularBilinearPosAverage_zero_left (t : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    circularBilinearPosAverage t 0 g x = 0 := by
  simp [circularBilinearPosAverage_apply]

/-- Vanishing of `circularBilinearPosAverage` when the second argument is zero. -/
@[simp]
theorem circularBilinearPosAverage_zero_right (t : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    circularBilinearPosAverage t f 0 x = 0 := by
  simp [circularBilinearPosAverage_apply]

/-- Vanishing of `localCircularBilinearMaximal` when the first argument is zero. -/
@[simp]
theorem localCircularBilinearMaximal_zero_left (g : ℝ → ℂ) (x : ℝ) :
    localCircularBilinearMaximal 0 g x = 0 := by
  simp [localCircularBilinearMaximal_apply]

/-- Vanishing of `localCircularBilinearMaximal` when the second argument is zero. -/
@[simp]
theorem localCircularBilinearMaximal_zero_right (f : ℝ → ℂ) (x : ℝ) :
    localCircularBilinearMaximal f 0 x = 0 := by
  simp [localCircularBilinearMaximal_apply]

/-- Vanishing of `globalCircularBilinearMaximal` when the first argument is zero. -/
@[simp]
theorem globalCircularBilinearMaximal_zero_left (g : ℝ → ℂ) (x : ℝ) :
    globalCircularBilinearMaximal 0 g x = 0 := by
  simp [globalCircularBilinearMaximal_apply]

/-- Vanishing of `globalCircularBilinearMaximal` when the second argument is zero. -/
@[simp]
theorem globalCircularBilinearMaximal_zero_right (f : ℝ → ℂ) (x : ℝ) :
    globalCircularBilinearMaximal f 0 x = 0 := by
  simp [globalCircularBilinearMaximal_apply]

/-- Pointwise monotonicity of `circularBilinearPosAverage` in the extended norms of its inputs. -/
@[gcongr only]
theorem circularBilinearPosAverage_mono {t : ℝ} {f₁ f₂ g₁ g₂ : ℝ → ℂ} {x : ℝ}
    (hf : ∀ y, ‖f₁ y‖ₑ ≤ ‖f₂ y‖ₑ) (hg : ∀ y, ‖g₁ y‖ₑ ≤ ‖g₂ y‖ₑ) :
    circularBilinearPosAverage t f₁ g₁ x ≤ circularBilinearPosAverage t f₂ g₂ x := by
  rw [circularBilinearPosAverage_apply, circularBilinearPosAverage_apply]
  gcongr with θ
  · exact hf _
  · exact hg _

/-- Pointwise monotonicity of `globalCircularBilinearMaximal` in the extended norms of its
inputs. -/
@[gcongr only]
theorem globalCircularBilinearMaximal_mono {f₁ f₂ g₁ g₂ : ℝ → ℂ} {x : ℝ}
    (hf : ∀ y, ‖f₁ y‖ₑ ≤ ‖f₂ y‖ₑ) (hg : ∀ y, ‖g₁ y‖ₑ ≤ ‖g₂ y‖ₑ) :
    globalCircularBilinearMaximal f₁ g₁ x ≤ globalCircularBilinearMaximal f₂ g₂ x := by
  rw [globalCircularBilinearMaximal_apply, globalCircularBilinearMaximal_apply]
  refine iSup₂_le fun t ht ↦ ?_
  exact (circularBilinearPosAverage_mono hf hg).trans
    (le_biSup (fun s ↦ circularBilinearPosAverage s f₂ g₂ x) ht)

/-- Scalar homogeneity of `circularBilinearPosAverage` in the first argument. -/
theorem circularBilinearPosAverage_const_smul_left (t : ℝ) (c : ℂ) (f g : ℝ → ℂ) (x : ℝ) :
    circularBilinearPosAverage t (c • f) g x = ‖c‖ₑ * circularBilinearPosAverage t f g x := by
  rw [circularBilinearPosAverage_apply, circularBilinearPosAverage_apply]
  have hint :
      ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
        ‖(c • f) (x - t * Real.cos θ)‖ₑ * ‖g (x - t * Real.sin θ)‖ₑ =
      ‖c‖ₑ * ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
        ‖f (x - t * Real.cos θ)‖ₑ * ‖g (x - t * Real.sin θ)‖ₑ := by
    rw [← lintegral_const_mul' _ _ eNorm_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    simp [Pi.smul_apply, smul_eq_mul, eNorm_mul, mul_assoc]
  rw [hint, mul_left_comm]

/-- Scalar homogeneity of `circularBilinearPosAverage` in the second argument. -/
theorem circularBilinearPosAverage_const_smul_right (t : ℝ) (f : ℝ → ℂ) (c : ℂ) (g : ℝ → ℂ)
    (x : ℝ) :
    circularBilinearPosAverage t f (c • g) x = ‖c‖ₑ * circularBilinearPosAverage t f g x := by
  rw [circularBilinearPosAverage_apply, circularBilinearPosAverage_apply]
  have hint :
      ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
        ‖f (x - t * Real.cos θ)‖ₑ * ‖(c • g) (x - t * Real.sin θ)‖ₑ =
      ‖c‖ₑ * ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
        ‖f (x - t * Real.cos θ)‖ₑ * ‖g (x - t * Real.sin θ)‖ₑ := by
    rw [← lintegral_const_mul' _ _ eNorm_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    simp [Pi.smul_apply, smul_eq_mul, eNorm_mul, mul_left_comm]
  rw [hint, mul_left_comm]

/-- Scalar homogeneity of `globalCircularBilinearMaximal` in the first argument. -/
theorem globalCircularBilinearMaximal_const_smul_left (c : ℂ) (f g : ℝ → ℂ) (x : ℝ) :
    globalCircularBilinearMaximal (c • f) g x = ‖c‖ₑ * globalCircularBilinearMaximal f g x := by
  rw [globalCircularBilinearMaximal_apply, globalCircularBilinearMaximal_apply]
  simp_rw [circularBilinearPosAverage_const_smul_left]
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun t ↦ ?_
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · simp [ht]
  · simp [ht]

/-- Scalar homogeneity of `globalCircularBilinearMaximal` in the second argument. -/
theorem globalCircularBilinearMaximal_const_smul_right (f : ℝ → ℂ) (c : ℂ) (g : ℝ → ℂ) (x : ℝ) :
    globalCircularBilinearMaximal f (c • g) x = ‖c‖ₑ * globalCircularBilinearMaximal f g x := by
  rw [globalCircularBilinearMaximal_apply, globalCircularBilinearMaximal_apply]
  simp_rw [circularBilinearPosAverage_const_smul_right]
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun t ↦ ?_
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · simp [ht]
  · simp [ht]

/-- Pointwise domination of the extended norm of `circularBilinearAverage` by
`circularBilinearPosAverage`. -/
theorem enorm_circularBilinearAverage_le_posAverage (t : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    ‖circularBilinearAverage t f g x‖ₑ ≤ circularBilinearPosAverage t f g x := by
  rw [circularBilinearAverage_apply, circularBilinearPosAverage_apply]
  have hnorm_inv : ‖(2 * Real.pi : ℂ)⁻¹‖ₑ = (ENNReal.ofReal (2 * Real.pi))⁻¹ := by
    rw [eNorm_inv (by exact_mod_cast Real.two_pi_pos.ne')]
    congr 1
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
  rw [eNorm_mul, hnorm_inv]
  gcongr
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  exact eNorm_mul _ _

/-- Pointwise domination of the local bilinear circular maximal operator (`t ∈ [1, 2]`) by the
global bilinear circular maximal operator (`t > 0`). -/
theorem localCircularBilinearMaximal_le_global (f g : ℝ → ℂ) (x : ℝ) :
    localCircularBilinearMaximal f g x ≤ globalCircularBilinearMaximal f g x := by
  rw [localCircularBilinearMaximal_apply, globalCircularBilinearMaximal_apply]
  refine iSup₂_le fun t ht ↦ ?_
  have ht_pos : t ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le zero_lt_one ht.1
  exact (enorm_circularBilinearAverage_le_posAverage t f g x).trans
    (le_biSup (fun s ↦ circularBilinearPosAverage s f g x) ht_pos)

/-- For continuous real-valued functions `f, g : ℝ → ℝ`, `circularBilinearAverage` agrees with the
complexification of `PaperLib.MeasureTheory.bilinearSphericalAverage` on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem circularBilinearAverage_real_eq_bilinearSphericalAverage
    (t : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (x : ℝ) :
    circularBilinearAverage t (fun u ↦ (f u : ℂ)) (fun u ↦ (g u : ℂ)) x =
      (bilinearSphericalAverage t
        (fun u : EuclideanSpace ℝ (Fin 1) ↦ f (u.ofLp 0))
        (fun u : EuclideanSpace ℝ (Fin 1) ↦ g (u.ofLp 0))
        (EuclideanSpace.single 0 x) : ℂ) := by
  have hcoord : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hf₁ : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦ f (u.ofLp 0)) := hf.comp hcoord
  have hg₁ : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦ g (u.ofLp 0)) := hg.comp hcoord
  have hsph := bilinearSphericalAverage_fin_one_eq_intervalIntegral t
    hf₁ hg₁ (EuclideanSpace.single 0 x)
  rw [hsph, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
    ← intervalIntegral.integral_ofReal, circularBilinearAverage_apply]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp [Complex.ofReal_mul]

/-- Translation covariance of `circularBilinearAverage`. -/
theorem circularBilinearAverage_translation (t : ℝ) (f g : ℝ → ℂ) (z x : ℝ) :
    circularBilinearAverage t (fun y ↦ f (y - z)) (fun y ↦ g (y - z)) x =
      circularBilinearAverage t f g (x - z) := by
  simp only [circularBilinearAverage_apply, sub_right_comm]

/-- Translation covariance of `circularBilinearPosAverage`. -/
theorem circularBilinearPosAverage_translation (t : ℝ) (f g : ℝ → ℂ) (z x : ℝ) :
    circularBilinearPosAverage t (fun y ↦ f (y - z)) (fun y ↦ g (y - z)) x =
      circularBilinearPosAverage t f g (x - z) := by
  simp only [circularBilinearPosAverage_apply, sub_right_comm]

/-- Translation covariance of `localCircularBilinearMaximal`. -/
theorem localCircularBilinearMaximal_translation (f g : ℝ → ℂ) (z x : ℝ) :
    localCircularBilinearMaximal (fun y ↦ f (y - z)) (fun y ↦ g (y - z)) x =
      localCircularBilinearMaximal f g (x - z) := by
  simp only [localCircularBilinearMaximal_apply, circularBilinearAverage_translation]

/-- Translation covariance of `globalCircularBilinearMaximal`. -/
theorem globalCircularBilinearMaximal_translation (f g : ℝ → ℂ) (z x : ℝ) :
    globalCircularBilinearMaximal (fun y ↦ f (y - z)) (fun y ↦ g (y - z)) x =
      globalCircularBilinearMaximal f g (x - z) := by
  simp only [globalCircularBilinearMaximal_apply, circularBilinearPosAverage_translation]

/-- Dilation covariance of `circularBilinearAverage` under nonzero rescaling `y ↦ y / a`. -/
theorem circularBilinearAverage_dilation (a t : ℝ) (ha : a ≠ 0) (f g : ℝ → ℂ) (x : ℝ) :
    circularBilinearAverage t (fun y ↦ f (y / a)) (fun y ↦ g (y / a)) x =
      circularBilinearAverage (t / a) f g (x / a) := by
  have _ := ha
  simp only [circularBilinearAverage_apply, sub_div, mul_div_right_comm]

/-- Dilation covariance of `circularBilinearPosAverage` under nonzero rescaling `y ↦ y / a`. -/
theorem circularBilinearPosAverage_dilation (a t : ℝ) (ha : a ≠ 0) (f g : ℝ → ℂ) (x : ℝ) :
    circularBilinearPosAverage t (fun y ↦ f (y / a)) (fun y ↦ g (y / a)) x =
      circularBilinearPosAverage (t / a) f g (x / a) := by
  have _ := ha
  simp only [circularBilinearPosAverage_apply, sub_div, mul_div_right_comm]

/-- Dilation covariance of `globalCircularBilinearMaximal` under positive rescaling `a > 0`. -/
theorem globalCircularBilinearMaximal_dilation {a : ℝ} (ha : 0 < a) (f g : ℝ → ℂ) (x : ℝ) :
    globalCircularBilinearMaximal (fun y ↦ f (y / a)) (fun y ↦ g (y / a)) x =
      globalCircularBilinearMaximal f g (x / a) := by
  rw [globalCircularBilinearMaximal_apply, globalCircularBilinearMaximal_apply]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun t ht ↦ ?_
    rw [circularBilinearPosAverage_dilation a t ha.ne']
    exact le_biSup (fun s ↦ circularBilinearPosAverage s f g (x / a)) (div_pos ht ha)
  · refine iSup₂_le fun s hs ↦ ?_
    have hmul : s = (a * s) / a := by field_simp [ha.ne']
    rw [hmul, ← circularBilinearPosAverage_dilation a (a * s) ha.ne']
    exact le_biSup
      (fun t ↦ circularBilinearPosAverage t (fun y ↦ f (y / a)) (fun y ↦ g (y / a)) x)
      (mul_pos ha hs)

end BasicProperties

/-! ### 3. Base Cases, Constant Witnesses, and Scaling Sharpness -/

section BaseAndSharpness

/-- **Unconditional $L^\infty \times L^\infty \to L^\infty$ base bound**: if `‖f x‖ ≤ Mf` and
`‖g x‖ ≤ Mg` pointwise on `ℝ` (`0 ≤ Mf, Mg`), then
`globalCircularBilinearMaximal f g x ≤ ENNReal.ofReal (Mf * Mg)` for every `x : ℝ`. -/
theorem globalCircularBilinearMaximal_le_of_bdd
    {f g : ℝ → ℂ} {Mf Mg : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ Mf) (hg : ∀ x, ‖g x‖ ≤ Mg)
    (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg) (x : ℝ) :
    globalCircularBilinearMaximal f g x ≤ ENNReal.ofReal (Mf * Mg) := by
  rw [globalCircularBilinearMaximal_apply]
  refine iSup₂_le fun t _ ↦ ?_
  rw [circularBilinearPosAverage_apply]
  have hint :
      ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
        ‖f (x - t * Real.cos θ)‖ₑ * ‖g (x - t * Real.sin θ)‖ₑ ≤
          ENNReal.ofReal (Mf * Mg) * ENNReal.ofReal (2 * Real.pi) := by
    have hpt : ∀ θ : ℝ, ‖f (x - t * Real.cos θ)‖ₑ * ‖g (x - t * Real.sin θ)‖ₑ ≤
        ENNReal.ofReal (Mf * Mg) := fun θ ↦ by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg hMf hMg)]
      exact mul_le_mul (hf _) (hg _) (norm_nonneg _) hMf
    calc ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
          ‖f (x - t * Real.cos θ)‖ₑ * ‖g (x - t * Real.sin θ)‖ₑ
        ≤ ∫⁻ _ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (Mf * Mg) :=
          setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ hpt θ
      _ = ENNReal.ofReal (Mf * Mg) * volume (Set.Ioc 0 (2 * Real.pi)) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal (Mf * Mg) * ENNReal.ofReal (2 * Real.pi) := by
          rw [Real.volume_Ioc, sub_zero]
  have hpi_ne0 : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  have hpi_neTop : ENNReal.ofReal (2 * Real.pi) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
          ‖f (x - t * Real.cos θ)‖ₑ * ‖g (x - t * Real.sin θ)‖ₑ
      ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          (ENNReal.ofReal (Mf * Mg) * ENNReal.ofReal (2 * Real.pi)) := by gcongr
    _ = ENNReal.ofReal (Mf * Mg) := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel hpi_ne0 hpi_neTop, mul_one]

/-- **Unconditional $L^\infty \times L^\infty \to L^\infty$ local base bound**: if `‖f x‖ ≤ Mf`
and `‖g x‖ ≤ Mg` pointwise on `ℝ` (`0 ≤ Mf, Mg`), then
`localCircularBilinearMaximal f g x ≤ ENNReal.ofReal (Mf * Mg)` for every `x : ℝ`. -/
theorem localCircularBilinearMaximal_le_of_bdd
    {f g : ℝ → ℂ} {Mf Mg : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ Mf) (hg : ∀ x, ‖g x‖ ≤ Mg)
    (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg) (x : ℝ) :
    localCircularBilinearMaximal f g x ≤ ENNReal.ofReal (Mf * Mg) :=
  (localCircularBilinearMaximal_le_global f g x).trans
    (globalCircularBilinearMaximal_le_of_bdd hf hg hMf hMg x)

/-- Constant-one witness for `circularBilinearAverage`. -/
theorem circularBilinearAverage_const_one (t x : ℝ) :
    circularBilinearAverage t (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) x = 1 := by
  rw [circularBilinearAverage_apply]
  simp only [mul_one, intervalIntegral.integral_const, sub_zero]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [show (2 * Real.pi : ℝ) • (1 : ℂ) = (2 * Real.pi : ℂ) by simp [Complex.real_smul]]
  exact inv_mul_cancel₀ hpi

/-- Constant-one witness for `circularBilinearPosAverage`. -/
theorem circularBilinearPosAverage_const_one (t x : ℝ) :
    circularBilinearPosAverage t (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) x = 1 := by
  rw [circularBilinearPosAverage_apply]
  simp only [eNorm_one, mul_one, setLIntegral_const, Real.volume_Ioc, sub_zero, one_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top

/-- Constant-one witness for `localCircularBilinearMaximal`. -/
theorem localCircularBilinearMaximal_const_one (x : ℝ) :
    localCircularBilinearMaximal (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) x = 1 := by
  rw [localCircularBilinearMaximal_apply]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun t _ ↦ ?_
    rw [circularBilinearAverage_const_one, eNorm_one]
  · have h1 :=
      le_biSup (fun t ↦ ‖circularBilinearAverage t (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) x‖ₑ)
        (show (1 : ℝ) ∈ Set.Icc (1 : ℝ) 2 from ⟨le_rfl, by norm_num⟩)
    rw [circularBilinearAverage_const_one, eNorm_one] at h1
    exact h1

/-- Constant-one witness for `globalCircularBilinearMaximal`. -/
theorem globalCircularBilinearMaximal_const_one (x : ℝ) :
    globalCircularBilinearMaximal (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) x = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using globalCircularBilinearMaximal_le_of_bdd
      (f := fun _ ↦ (1 : ℂ)) (g := fun _ ↦ (1 : ℂ)) (Mf := 1) (Mg := 1)
      (fun _ ↦ by simp) (fun _ ↦ by simp) zero_le_one zero_le_one x
  · rw [globalCircularBilinearMaximal_apply]
    have h1 :=
      le_biSup (fun t ↦ circularBilinearPosAverage t (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) x)
        (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) from zero_lt_one)
    rw [circularBilinearPosAverage_const_one] at h1
    exact h1

private theorem lintegral_comp_div_pos {a : ℝ} (ha : 0 < a) (h : ℝ → ℝ≥0∞) :
    ∫⁻ x, h (x / a) ∂volume = ENNReal.ofReal a * ∫⁻ y, h y ∂volume := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulRight₀ a⁻¹ (inv_ne_zero ha.ne')).toMeasurableEquiv
  have he : ∀ x, e x = x / a := fun x ↦ div_eq_mul_inv x a |>.symm
  have hmap : Measure.map e volume = ENNReal.ofReal a • volume := by
    change Measure.map (· * a⁻¹) volume = ENNReal.ofReal a • volume
    rw [Real.map_volume_mul_right (inv_ne_zero ha.ne'), inv_inv, abs_of_pos ha]
  calc ∫⁻ x, h (x / a) ∂volume
      = ∫⁻ x, h (e x) ∂volume := by simp_rw [he]
    _ = ∫⁻ y, h y ∂(Measure.map e volume) := (lintegral_map_equiv h e).symm
    _ = ENNReal.ofReal a * ∫⁻ y, h y ∂volume := by
        rw [hmap, lintegral_smul_measure, smul_eq_mul]

private theorem eLpNorm_comp_div_pos {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume)
    (hfa : AEStronglyMeasurable (fun x ↦ f (x / a)) volume) :
    eLpNorm (fun x ↦ f (x / a)) (ENNReal.ofReal p) volume =
      (ENNReal.ofReal a) ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_neTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_neTop hfa,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_neTop hf, hp_toReal, one_div]
  rw [lintegral_comp_div_pos ha (fun y ↦ ‖f y‖ₑ ^ p)]
  exact ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp.le)

private theorem eLpNorm_le_of_bdd_Icc {s : ℝ} (hs : 0 < s) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume)
    (hf_bd : ∀ u, ‖f u‖ ≤ 1) (hf_supp : ∀ u, 2 ≤ |u| → f u = 0) :
    eLpNorm f (ENNReal.ofReal s) volume ≤ (ENNReal.ofReal 4) ^ (1 / s) := by
  have hs_ne0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hs_neTop : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs_ne0 hs_neTop hf,
    ENNReal.toReal_ofReal hs.le, one_div]
  refine ENNReal.rpow_le_rpow ?_ (inv_nonneg.mpr hs.le)
  have hpt : ∀ u : ℝ, ‖f u‖ₑ ^ s ≤ (Set.Icc (-2 : ℝ) 2).indicator (fun _ ↦ 1) u := fun u ↦ by
    by_cases hu : u ∈ Set.Icc (-2 : ℝ) 2
    · rw [Set.indicator_of_mem hu]
      have h1 : ‖f u‖ₑ ≤ 1 := (ofReal_norm _).symm.trans_le
        (by simpa using ENNReal.ofReal_le_ofReal (hf_bd u))
      simpa using ENNReal.rpow_le_rpow h1 hs.le
    · have habs : 2 ≤ |u| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
        rcases hu with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hf_supp u habs, eNorm_zero, ENNReal.zero_rpow_of_pos hs]
      exact zero_le
  calc ∫⁻ u, ‖f u‖ₑ ^ s ∂volume
      ≤ ∫⁻ u, (Set.Icc (-2 : ℝ) 2).indicator (fun _ ↦ 1) u ∂volume := lintegral_mono hpt
    _ = volume (Set.Icc (-2 : ℝ) 2) := by
        rw [lintegral_indicator measurableSet_Icc, setLIntegral_one]
    _ = ENNReal.ofReal 4 := by rw [Real.volume_Icc]; norm_num

/-- **Dilation-scaling sharpness (standard Lean axioms)**: for any exponents `p, q, r > 0`
(in particular `2 < p, q`) violating the scaling balance `1 / r = 1 / p + 1 / q`, no constant
`C : ℝ` can satisfy the `L^p × L^q → L^r` inequality for `globalCircularBilinearMaximal` even
when restricted to continuous compactly supported functions `f, g : ℝ → ℂ`. -/
theorem not_globalCircularBilinearMaximal_bound_of_scaling_ne
    {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hne : 1 / r ≠ 1 / p + 1 / q) :
    ¬ ∃ C : ℝ,
      ∀ f g : ℝ → ℂ, Continuous f → HasCompactSupport f →
        Continuous g → HasCompactSupport g →
        (∫⁻ x, (globalCircularBilinearMaximal f g x) ^ r ∂volume) ^ (1 / r) ≤
          ENNReal.ofReal C *
            eLpNorm f (ENNReal.ofReal p) volume *
            eLpNorm g (ENNReal.ofReal q) volume := by
  rintro ⟨C, hC⟩
  let φ₀ : ℝ → ℝ := fun u ↦ max 0 (min 1 (2 - |u|))
  let φ : ℝ → ℂ := fun u ↦ (φ₀ u : ℂ)
  have hφ_cont : Continuous φ :=
    Complex.continuous_ofReal.comp
      (continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs)))
  have hφ_bd : ∀ u, ‖φ u‖ ≤ 1 := fun u ↦ by
    have h0 : 0 ≤ φ₀ u := le_max_left _ _
    have h1 : φ₀ u ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [Complex.norm_real, Real.norm_of_nonneg h0]
    exact h1
  have hφ_supp_eq : ∀ u, 2 ≤ |u| → φ u = 0 := fun u hu ↦ by
    have hle : min 1 (2 - |u|) ≤ 0 := (min_le_right _ _).trans (by linarith)
    simp [φ, φ₀, max_eq_left hle]
  have hφ_one : ∀ u, |u| ≤ 1 → φ u = 1 := fun u hu ↦ by
    have h1 : 1 ≤ 2 - |u| := by linarith
    simp [φ, φ₀, min_eq_left h1]
  let M₀ : ℝ≥0∞ := (∫⁻ x, (globalCircularBilinearMaximal φ φ x) ^ r ∂volume) ^ (1 / r)
  let A : ℝ≥0∞ := eLpNorm φ (ENNReal.ofReal p) volume
  let B : ℝ≥0∞ := eLpNorm φ (ENNReal.ofReal q) volume
  have hA_top : A < ⊤ :=
    (eLpNorm_le_of_bdd_Icc hp hφ_cont.aestronglyMeasurable hφ_bd hφ_supp_eq).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  have hB_top : B < ⊤ :=
    (eLpNorm_le_of_bdd_Icc hq hφ_cont.aestronglyMeasurable hφ_bd hφ_supp_eq).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  have hM₀_ge_one : 1 ≤ M₀ := by
    have hpt : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        (1 : ℝ≥0∞) ≤ (globalCircularBilinearMaximal φ φ x) ^ r := fun x hx ↦ by
      have havg : circularBilinearPosAverage (1 / 4) φ φ x = 1 := by
        rw [circularBilinearPosAverage_apply]
        have hcongr : ∀ θ : ℝ, ‖φ (x - (1 / 4) * Real.cos θ)‖ₑ *
            ‖φ (x - (1 / 4) * Real.sin θ)‖ₑ = 1 := fun θ ↦ by
          have hxabs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
          have hc : |x - (1 / 4) * Real.cos θ| ≤ 1 := by
            have h1 := abs_sub x ((1 / 4 : ℝ) * Real.cos θ)
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h1
            linarith [Real.abs_cos_le_one θ]
          have hs : |x - (1 / 4) * Real.sin θ| ≤ 1 := by
            have h1 := abs_sub x ((1 / 4 : ℝ) * Real.sin θ)
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h1
            linarith [Real.abs_sin_le_one θ]
          rw [hφ_one _ hc, hφ_one _ hs, eNorm_one, mul_one]
        simp_rw [hcongr]
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, one_mul]
        exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
          ENNReal.ofReal_ne_top
      have hge1 : 1 ≤ globalCircularBilinearMaximal φ φ x := by
        rw [globalCircularBilinearMaximal_apply, ← havg]
        exact le_biSup (fun t ↦ circularBilinearPosAverage t φ φ x)
          (show (0 : ℝ) < 1 / 4 by norm_num)
      simpa using ENNReal.rpow_le_rpow hge1 hr.le
    have hint_ge : 1 ≤ ∫⁻ x, (globalCircularBilinearMaximal φ φ x) ^ r ∂volume := by
      calc (1 : ℝ≥0∞)
          = volume (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
            rw [Real.volume_Icc]; norm_num
        _ = ∫⁻ _ in Set.Icc (-1 / 2 : ℝ) (1 / 2), (1 : ℝ≥0∞) := by rw [setLIntegral_one]
        _ ≤ ∫⁻ x in Set.Icc (-1 / 2 : ℝ) (1 / 2),
              (globalCircularBilinearMaximal φ φ x) ^ r ∂volume :=
            setLIntegral_mono' measurableSet_Icc hpt
        _ ≤ ∫⁻ x, (globalCircularBilinearMaximal φ φ x) ^ r ∂volume :=
            setLIntegral_le_lintegral _ _
    simpa [M₀] using ENNReal.rpow_le_rpow hint_ge (by positivity : (0 : ℝ) ≤ 1 / r)
  let K_enn : ℝ≥0∞ := ENNReal.ofReal C * A * B
  have hK_top : K_enn < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA_top) hB_top
  let K : ℝ := K_enn.toReal
  have h_scale : ∀ a : ℝ, 0 < a → a ^ (1 / r) ≤ a ^ (1 / p + 1 / q) * K := fun a ha ↦ by
    let φa : ℝ → ℂ := fun x ↦ φ (x / a)
    have hφa_cont : Continuous φa := hφ_cont.comp (continuous_id.div_const a)
    have hφa_supp : HasCompactSupport φa := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -2 * a) (b := 2 * a)) fun x hx ↦ ?_
      by_contra hmem
      have habs : 2 ≤ |x / a| := by
        rw [abs_div, abs_of_pos ha, le_div_iff₀ ha]
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
        rcases hmem with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact hx (hφ_supp_eq (x / a) habs)
    have h_app := hC φa φa hφa_cont hφa_supp hφa_cont hφa_supp
    have h_lhs : (∫⁻ x, (globalCircularBilinearMaximal φa φa x) ^ r ∂volume) ^ (1 / r) =
        (ENNReal.ofReal a) ^ (1 / r) * M₀ := by
      have hcomp : ∀ x : ℝ, (globalCircularBilinearMaximal φa φa x) ^ r =
          (globalCircularBilinearMaximal φ φ (x / a)) ^ r := fun x ↦ by
        rw [globalCircularBilinearMaximal_dilation ha]
      simp_rw [hcomp]
      rw [lintegral_comp_div_pos ha (fun y ↦ (globalCircularBilinearMaximal φ φ y) ^ r)]
      exact ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    have h_rhs : ENNReal.ofReal C * eLpNorm φa (ENNReal.ofReal p) volume *
          eLpNorm φa (ENNReal.ofReal q) volume =
        (ENNReal.ofReal a) ^ (1 / p + 1 / q) * K_enn := by
      rw [eLpNorm_comp_div_pos ha hp hφ_cont.aestronglyMeasurable hφa_cont.aestronglyMeasurable,
        eLpNorm_comp_div_pos ha hq hφ_cont.aestronglyMeasurable hφa_cont.aestronglyMeasurable,
        ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top]
      simp only [K_enn, A, B]
      ring
    rw [h_lhs, h_rhs] at h_app
    have h_step : (ENNReal.ofReal a) ^ (1 / r) ≤ (ENNReal.ofReal a) ^ (1 / p + 1 / q) * K_enn :=
      (le_mul_of_one_le_right' hM₀_ge_one).trans h_app
    have h_toReal := ENNReal.toReal_mono
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
        hK_top).ne h_step
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal ha.le] at h_toReal
    exact h_toReal
  let δ : ℝ := 1 / r - (1 / p + 1 / q)
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
  let M : ℝ := max 1 (K + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let a : ℝ := M ^ (1 / δ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hM_pos _
  have h_in := h_scale a ha_pos
  have hpow_pos : 0 < a ^ (1 / p + 1 / q) := Real.rpow_pos_of_pos ha_pos _
  have h_div : a ^ δ ≤ K := by
    rw [← div_le_iff₀' hpow_pos] at h_in
    rwa [← Real.rpow_sub ha_pos] at h_in
  have haδ : a ^ δ = M := by
    dsimp only [a]
    rw [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hδ, Real.rpow_one]
  rw [haδ] at h_div
  linarith [le_max_right (1 : ℝ) (K + 1)]

/-- Corollary of `not_globalCircularBilinearMaximal_bound_of_scaling_ne`: the scaling balance
`1 / r = 1 / p + 1 / q` is necessary for the `AEStronglyMeasurable` maximal estimate as well. -/
theorem not_globalCircularBilinearMaximal_aestronglyMeasurable_bound_of_scaling_ne
    {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hne : 1 / r ≠ 1 / p + 1 / q) :
    ¬ ∃ C : ℝ,
      ∀ f g : ℝ → ℂ, AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
        (∫⁻ x, (globalCircularBilinearMaximal f g x) ^ r ∂volume) ^ (1 / r) ≤
          ENNReal.ofReal C *
            eLpNorm f (ENNReal.ofReal p) volume *
            eLpNorm g (ENNReal.ofReal q) volume := by
  rintro ⟨C, hC⟩
  exact not_globalCircularBilinearMaximal_bound_of_scaling_ne hp hq hr hne
    ⟨C, fun f g hf _ hg _ ↦ hC f g hf.aestronglyMeasurable hg.aestronglyMeasurable⟩

end BaseAndSharpness

end PaperLib.MeasureTheory
