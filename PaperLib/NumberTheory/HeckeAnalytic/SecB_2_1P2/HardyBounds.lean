module

public import PaperLib.Analysis.MellinTransform.Differential
public import PaperLib.Analysis.MellinTransform.Inversion
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.Complex.VerticalStrip.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Vertical-Strip `Lᵖ` Bounds, Cauchy Derivative Decay, and Vertical Integration by Parts

This module develops analytic complements to the Mellin transform on vertical strips:
1. **Uniform vertical-strip `L¹` and `Lᵖ` bounds**: splitting the logarithmic Mellin integral on
   `[0, ∞)` and `(-∞, 0]` bounds `‖mellin ϕ (σ + y * I)‖` uniformly over `σ ∈ [a, b]`; combining a
   uniform vertical bound with `|y|⁻ᴺ` tail decay (`N > 1`) gives explicit `Lᵖ(ℝ, dy)` membership
   and norm bounds for all `1 ≤ p` uniformly on closed strips.
2. **Cauchy-estimate polynomial decay of holomorphic derivatives**: if `f : ℂ → ℂ` is holomorphic
   on an open vertical strip `a < Re s < b` and `‖s‖ ^ N * ‖f s‖` is bounded on every closed
   sub-strip `[c, d] ⊆ (a, b)`, then `‖s‖ ^ m * ‖iteratedDeriv k f s‖` is bounded on every closed
   sub-strip for every `k : ℕ` and every `m ≤ N`; when `2 ≤ N`, every `iteratedDeriv k f` is
   vertically integrable along every line in `(a, b)`.
3. **Vertical integration by parts for `mellinInv`**: along any vertical line `Re s = σ` in an
   open strip of holomorphy, `mellinInv σ (deriv f) t = (Real.log t : ℂ) * mellinInv σ f t` and
   iteratively `mellinInv σ (iteratedDeriv k f) t = (Real.log t : ℂ) ^ k * mellinInv σ f t`,
   yielding `L¹((0, ∞), dt / t)` integrability of `t ↦ t ^ σ * mellinInv σ f t` and forward-of-
   inverse Mellin inversion on the strip.

## Main declarations

- `MeasureTheory.mellinConvergent_of_split_exp_integrable`: Mellin convergence on `[a, b]` from
  split exponential `L¹` integrability on `[0, ∞)` and `(-∞, 0]`.
- `MeasureTheory.norm_mellin_le_split_exp_integral`: uniform vertical-strip bound on
  `‖mellin ϕ (σ + y * I)‖` via the split `[0, ∞)` and `(-∞, 0]` integrals.
- `MeasureTheory.norm_le_piecewise_of_strip_decay`: pointwise piecewise majorant separating
  `|y| < 1 / 2` and `1 / 2 ≤ |y|`.
- `MeasureTheory.integrableOn_inv_abs_rpow_ge_half`: integrability of `|y| ^ (-r)` on
  `{y : ℝ | 1 / 2 ≤ |y|}` for `1 < r`.
- `MeasureTheory.memLp_vertical_of_strip_decay`,
  `MeasureTheory.eLpNorm_vertical_le_of_strip_decay`: vertical `Lᵖ` membership and uniform bound
  for `1 ≤ p` and `1 < p * N`.
- `MeasureTheory.memLp_mellin_vertical_of_eulerHomogOp_strip`: uniform vertical `Lᵖ` membership
  and norm bound for `mellin ϕ` under Euler-operator integrability on `[a, b]`.
- `Complex.exists_bound_norm_pow_mul_iteratedDeriv_on_verticalClosedStrip`: Cauchy-estimate
  polynomial decay of every `iteratedDeriv k f` on closed sub-strips.
- `Complex.verticalIntegrable_iteratedDeriv_of_strip_decay`: vertical integrability of every
  `iteratedDeriv k f` when `2 ≤ N`.
- `MeasureTheory.mellinInv_deriv_eq_log_mul`,
  `MeasureTheory.mellinInv_iteratedDeriv_eq_log_pow_mul`: vertical integration-by-parts identities
  for `mellinInv`.
- `MeasureTheory.mellinConvergent_mellinInv_of_poly_decay` and
  `MeasureTheory.hasMellin_mellinInv_of_poly_decay`: `L¹((0, ∞), dt / t)` integrability and
  Mellin inversion on an open strip under quadratic-or-higher polynomial decay.
- `MeasureTheory.exists_strip_poly_decay_mellinInv_witness`: concrete non-vacuity witness.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Real Complex
open scoped Topology ENNReal Interval Pointwise

namespace MeasureTheory

/-! ### Uniform vertical-strip `L¹` and `Lᵖ` bounds -/

section SplitExpAndLp

private lemma exp_mul_le_of_mem_Icc_Ici {a b σ x : ℝ} (hσ : σ ∈ Icc a b) (hx : 0 ≤ x) :
    Real.exp (σ * x) ≤ Real.exp (b * x) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσ.2 hx)

private lemma exp_mul_le_of_mem_Icc_Iic {a b σ x : ℝ} (hσ : σ ∈ Icc a b) (hx : x ≤ 0) :
    Real.exp (σ * x) ≤ Real.exp (a * x) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hσ.1 hx)

private lemma integrable_mellin_exp_pullback_of_split {ϕ : ℝ → ℂ} {a b σ : ℝ}
    (hσ : σ ∈ Icc a b)
    (hpos : IntegrableOn (fun x : ℝ ↦ ϕ (Real.exp x) * (Real.exp (b * x) : ℂ)) (Ici 0))
    (hneg : IntegrableOn (fun x : ℝ ↦ ϕ (Real.exp x) * (Real.exp (a * x) : ℂ)) (Iic 0)) :
    Integrable (fun x : ℝ ↦ ϕ (Real.exp x) * (Real.exp (σ * x) : ℂ)) := by
  have hIci : IntegrableOn (fun x : ℝ ↦ ϕ (Real.exp x) * (Real.exp (σ * x) : ℂ)) (Ici 0) := by
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ ↦ ϕ (Real.exp x) * (Real.exp (σ * x) : ℂ)) (volume.restrict (Ici 0)) := by
      have hratio : Continuous (fun x : ℝ ↦ (Real.exp ((σ - b) * x) : ℂ)) := by fun_prop
      refine (hpos.aestronglyMeasurable.mul hratio.aestronglyMeasurable).congr ?_
      filter_upwards with x
      simp only [Pi.mul_apply]
      rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
        show b * x + (σ - b) * x = σ * x by ring]
    refine hpos.norm.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (exp_mul_le_of_mem_Icc_Ici hσ hx) (norm_nonneg _)
  have hIic : IntegrableOn (fun x : ℝ ↦ ϕ (Real.exp x) * (Real.exp (σ * x) : ℂ)) (Iic 0) := by
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ ↦ ϕ (Real.exp x) * (Real.exp (σ * x) : ℂ)) (volume.restrict (Iic 0)) := by
      have hratio : Continuous (fun x : ℝ ↦ (Real.exp ((σ - a) * x) : ℂ)) := by fun_prop
      refine (hneg.aestronglyMeasurable.mul hratio.aestronglyMeasurable).congr ?_
      filter_upwards with x
      simp only [Pi.mul_apply]
      rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
        show a * x + (σ - a) * x = σ * x by ring]
    refine hneg.norm.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (exp_mul_le_of_mem_Icc_Iic hσ hx) (norm_nonneg _)
  rw [← integrableOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
  exact hIic.union hIci

/-- If `x ↦ ϕ (exp x) * exp (b * x)` is integrable on `[0, ∞)` and `x ↦ ϕ (exp x) * exp (a * x)`
is integrable on `(-∞, 0]`, then `ϕ` is Mellin convergent at `σ + y * I` for every
`σ ∈ Set.Icc a b` and every `y : ℝ`. -/
theorem mellinConvergent_of_split_exp_integrable {ϕ : ℝ → ℂ} {a b σ : ℝ} (hσ : σ ∈ Icc a b)
    (hpos : IntegrableOn (fun x : ℝ ↦ ϕ (Real.exp x) * (Real.exp (b * x) : ℂ)) (Ici 0))
    (hneg : IntegrableOn (fun x : ℝ ↦ ϕ (Real.exp x) * (Real.exp (a * x) : ℂ)) (Iic 0))
    (y : ℝ) :
    MellinConvergent ϕ ((σ : ℂ) + (y : ℂ) * Complex.I) := by
  rw [mellinConvergent_iff_integrable_mellinLogPullback]
  have hre : ((σ : ℂ) + (y : ℂ) * Complex.I).re = σ := by simp
  rw [hre]
  have hint := (integrable_mellin_exp_pullback_of_split hσ hpos hneg).comp_neg
  refine hint.congr (Eventually.of_forall fun u ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [mellinLogPullback_apply, Complex.real_smul, mul_comm, mul_neg, neg_mul]

/-- Uniform vertical-strip `L¹` bound for the Mellin transform: for `σ ∈ Set.Icc a b` and `y : ℝ`,
`‖mellin ϕ (σ + y * I)‖` is bounded by the sum of the `[0, ∞)` norm integral at abscissa `b` and
the `(-∞, 0]` norm integral at abscissa `a`. -/
theorem norm_mellin_le_split_exp_integral {ϕ : ℝ → ℂ} {a b σ : ℝ} (hσ : σ ∈ Icc a b)
    (hpos : IntegrableOn (fun x : ℝ ↦ ϕ (Real.exp x) * (Real.exp (b * x) : ℂ)) (Ici 0))
    (hneg : IntegrableOn (fun x : ℝ ↦ ϕ (Real.exp x) * (Real.exp (a * x) : ℂ)) (Iic 0))
    (y : ℝ) :
    ‖mellin ϕ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (∫ x in Ici (0 : ℝ), ‖ϕ (Real.exp x) * (Real.exp (b * x) : ℂ)‖) +
        (∫ x in Iic (0 : ℝ), ‖ϕ (Real.exp x) * (Real.exp (a * x) : ℂ)‖) := by
  have hσ_int := integrable_mellin_exp_pullback_of_split hσ hpos hneg
  have hre : ((σ : ℂ) + (y : ℂ) * Complex.I).re = σ := by simp
  have h1 : ‖mellin ϕ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      ∫ x : ℝ, ‖ϕ (Real.exp x) * (Real.exp (σ * x) : ℂ)‖ := by
    calc ‖mellin ϕ ((σ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ mellinL1Norm ϕ (((σ : ℂ) + (y : ℂ) * Complex.I).re) :=
          norm_mellin_le_mellinL1Norm ϕ _
      _ = ∫ u : ℝ, ‖mellinLogPullback σ ϕ u‖ := by
          rw [hre, integral_norm_mellinLogPullback]
      _ = ∫ x : ℝ, ‖ϕ (Real.exp x) * (Real.exp (σ * x) : ℂ)‖ := by
          rw [← integral_neg_eq_self]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only
          rw [norm_mellinLogPullback, neg_neg, show -σ * -x = σ * x by ring, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  have hsplit : (∫ x : ℝ, ‖ϕ (Real.exp x) * (Real.exp (σ * x) : ℂ)‖) =
      (∫ x in Iic (0 : ℝ), ‖ϕ (Real.exp x) * (Real.exp (σ * x) : ℂ)‖) +
        (∫ x in Ici (0 : ℝ), ‖ϕ (Real.exp x) * (Real.exp (σ * x) : ℂ)‖) := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hσ_int.norm.integrableOn hσ_int.norm.integrableOn,
      integral_Ici_eq_integral_Ioi]
  have hle_pos : (∫ x in Ici (0 : ℝ), ‖ϕ (Real.exp x) * (Real.exp (σ * x) : ℂ)‖) ≤
      ∫ x in Ici (0 : ℝ), ‖ϕ (Real.exp x) * (Real.exp (b * x) : ℂ)‖ := by
    refine setIntegral_mono_on hσ_int.norm.integrableOn hpos.norm measurableSet_Ici fun x hx ↦ ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (exp_mul_le_of_mem_Icc_Ici hσ hx) (norm_nonneg _)
  have hle_neg : (∫ x in Iic (0 : ℝ), ‖ϕ (Real.exp x) * (Real.exp (σ * x) : ℂ)‖) ≤
      ∫ x in Iic (0 : ℝ), ‖ϕ (Real.exp x) * (Real.exp (a * x) : ℂ)‖ := by
    refine setIntegral_mono_on hσ_int.norm.integrableOn hneg.norm measurableSet_Iic fun x hx ↦ ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (exp_mul_le_of_mem_Icc_Iic hσ hx) (norm_nonneg _)
  linarith [h1, hsplit, hle_pos, hle_neg]

/-- Pointwise piecewise majorant separating the core `|y| < 1 / 2` from the tail `1 / 2 ≤ |y|`
along vertical lines in `[a, b]`. -/
theorem norm_le_piecewise_of_strip_decay {Φ : ℂ → ℂ} {a b N B C : ℝ}
    (hbdd : ∀ σ ∈ Icc a b, ∀ y : ℝ, ‖Φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B)
    (htail : ∀ σ ∈ Icc a b, ∀ y : ℝ, (1 / 2 : ℝ) ≤ |y| →
      ‖Φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / |y| ^ N)
    {σ : ℝ} (hσ : σ ∈ Icc a b) (y : ℝ) :
    ‖Φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (Ioo (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ ↦ B) y +
        ({t : ℝ | (1 / 2 : ℝ) ≤ |t|}).indicator (fun t ↦ C / |t| ^ N) y := by
  by_cases hy : (1 / 2 : ℝ) ≤ |y|
  · have hnot : y ∉ Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
      intro hmem
      have habs : |y| < 1 / 2 := abs_lt.mpr hmem
      linarith
    rw [indicator_of_notMem hnot, zero_add, indicator_of_mem hy]
    exact htail σ hσ y hy
  · push Not at hy
    have hmem : y ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) := abs_lt.mp hy
    have hnot : y ∉ {t : ℝ | (1 / 2 : ℝ) ≤ |t|} := not_le.mpr hy
    rw [indicator_of_mem hmem, indicator_of_notMem hnot, add_zero]
    exact hbdd σ hσ y

/-- The tail function `y ↦ 1 / |y| ^ r` is integrable on `{y : ℝ | 1 / 2 ≤ |y|}` for every
`r > 1`. -/
theorem integrableOn_inv_abs_rpow_ge_half {r : ℝ} (hr : 1 < r) :
    IntegrableOn (fun y : ℝ ↦ (1 : ℝ) / |y| ^ r) {y : ℝ | (1 / 2 : ℝ) ≤ |y|} volume := by
  have hset : {y : ℝ | (1 / 2 : ℝ) ≤ |y|} = Iic (-(1 / 2 : ℝ)) ∪ Ici (1 / 2 : ℝ) := by
    ext y
    simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hpos : IntegrableOn (fun y : ℝ ↦ (1 : ℝ) / |y| ^ r) (Ici (1 / 2 : ℝ)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine (integrableOn_Ioi_rpow_of_lt (a := -r) (c := 1 / 2)
      (by linarith) (by norm_num)).congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    dsimp only
    have hy0 : 0 < y := lt_trans (by norm_num) hy
    rw [abs_of_pos hy0, one_div, Real.rpow_neg hy0.le]
  have hneg : IntegrableOn (fun y : ℝ ↦ (1 : ℝ) / |y| ^ r) (Iic (-(1 / 2 : ℝ))) volume := by
    have hcomp := hpos.comp_neg
    have hpre : -Ici (1 / 2 : ℝ) = Iic (-(1 / 2 : ℝ)) := by
      ext y; simp [le_neg]
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun y _ ↦ ?_) measurableSet_Iic
    dsimp only
    rw [abs_neg]
  rw [hset]
  exact hneg.union hpos

private lemma measurableSet_abs_ge_half :
    MeasurableSet {y : ℝ | (1 / 2 : ℝ) ≤ |y|} :=
  measurableSet_le measurable_const continuous_abs.measurable

private lemma eLpNorm_indicator_core {B p : ℝ} (hB : 0 ≤ B) (hp : 1 ≤ p) :
    eLpNorm ((Ioo (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ : ℝ ↦ B)) (ENNReal.ofReal p) volume =
      ENNReal.ofReal B := by
  have hp_pos : 0 < p := by linarith
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas : AEStronglyMeasurable
      ((Ioo (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ : ℝ ↦ B)) volume :=
    aestronglyMeasurable_const.indicator measurableSet_Ioo
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas, ENNReal.toReal_ofReal hp_pos.le]
  have hlint : ∫⁻ y : ℝ, ‖(Ioo (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ : ℝ ↦ B) y‖ₑ ^ p =
      ENNReal.ofReal B ^ p := by
    have hcongr : (fun y : ℝ ↦
        ‖(Ioo (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ : ℝ ↦ B) y‖ₑ ^ p) =
        (Ioo (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ : ℝ ↦ ENNReal.ofReal B ^ p) := by
      ext y
      by_cases hy : y ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)
      · rw [indicator_of_mem hy, indicator_of_mem hy, Real.eNorm_of_nonneg hB]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, eNorm_zero,
          ENNReal.zero_rpow_of_pos hp_pos]
    rw [hcongr, lintegral_indicator measurableSet_Ioo, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num
  rw [hlint, ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

private lemma eLpNorm_indicator_tail {C N p : ℝ} (hC : 0 ≤ C) (hp : 1 ≤ p) (hpN : 1 < p * N) :
    eLpNorm (({t : ℝ | (1 / 2 : ℝ) ≤ |t|}).indicator (fun t : ℝ ↦ C / |t| ^ N))
        (ENNReal.ofReal p) volume =
      ENNReal.ofReal (C * (∫ t in {t : ℝ | (1 / 2 : ℝ) ≤ |t|}, (1 : ℝ) / |t| ^ (p * N)) ^
        (1 / p)) := by
  have hp_pos : 0 < p := by linarith
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas : AEStronglyMeasurable
      (({t : ℝ | (1 / 2 : ℝ) ≤ |t|}).indicator (fun t : ℝ ↦ C / |t| ^ N)) volume :=
    (measurable_const.div (continuous_abs.measurable.pow_const N)).aestronglyMeasurable.indicator
      measurableSet_abs_ge_half
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas, ENNReal.toReal_ofReal hp_pos.le]
  have hint := integrableOn_inv_abs_rpow_ge_half hpN
  have hcongr : (fun t : ℝ ↦
      ‖({y : ℝ | (1 / 2 : ℝ) ≤ |y|}).indicator (fun y : ℝ ↦ C / |y| ^ N) t‖ₑ ^ p) =
      ({y : ℝ | (1 / 2 : ℝ) ≤ |y|}).indicator
        (fun y : ℝ ↦ ENNReal.ofReal (C ^ p * ((1 : ℝ) / |y| ^ (p * N)))) := by
    ext t
    by_cases ht : (1 / 2 : ℝ) ≤ |t|
    · rw [indicator_of_mem ht, indicator_of_mem ht,
        Real.eNorm_of_nonneg (div_nonneg hC (Real.rpow_nonneg (abs_nonneg t) N)),
        ENNReal.ofReal_rpow_of_nonneg
          (div_nonneg hC (Real.rpow_nonneg (abs_nonneg t) N)) hp_pos.le]
      congr 1
      rw [Real.div_rpow hC (Real.rpow_nonneg (abs_nonneg t) N), ← Real.rpow_mul (abs_nonneg t),
        mul_comm N p, mul_one_div]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, eNorm_zero,
        ENNReal.zero_rpow_of_pos hp_pos]
  rw [hcongr, lintegral_indicator measurableSet_abs_ge_half]
  have hnonneg : ∀ t : ℝ, 0 ≤ C ^ p * ((1 : ℝ) / |t| ^ (p * N)) := fun t ↦
    mul_nonneg (Real.rpow_nonneg hC p) (div_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg t) _))
  have hint_nn : 0 ≤ ∫ t in {t : ℝ | (1 / 2 : ℝ) ≤ |t|}, (1 : ℝ) / |t| ^ (p * N) :=
    setIntegral_nonneg measurableSet_abs_ge_half fun t _ ↦
      div_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg t) _)
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul (C ^ p))
      (Eventually.of_forall hnonneg),
    integral_const_mul,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hC p) hint_nn) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hC p) hint_nn,
    ← Real.rpow_mul hC, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Vertical `Lᵖ` membership on `[a, b]` from a uniform bound `B` and tail decay `C / |y| ^ N`
with `1 ≤ p` and `1 < p * N`. -/
theorem memLp_vertical_of_strip_decay {Φ : ℂ → ℂ} {a b N B C p : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hp : 1 ≤ p) (hpN : 1 < p * N)
    (hbdd : ∀ σ ∈ Icc a b, ∀ y : ℝ, ‖Φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B)
    (htail : ∀ σ ∈ Icc a b, ∀ y : ℝ, (1 / 2 : ℝ) ≤ |y| →
      ‖Φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / |y| ^ N)
    {σ : ℝ} (hσ : σ ∈ Icc a b)
    (hmeas : AEStronglyMeasurable (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * Complex.I)) volume) :
    MemLp (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * Complex.I)) (ENNReal.ofReal p) volume := by
  let g₁ : ℝ → ℝ := (Ioo (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ ↦ B)
  let g₂ : ℝ → ℝ := ({t : ℝ | (1 / 2 : ℝ) ≤ |t|}).indicator (fun t ↦ C / |t| ^ N)
  have hle : eLpNorm (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * Complex.I)) (ENNReal.ofReal p) volume ≤
      eLpNorm (g₁ + g₂) (ENNReal.ofReal p) volume := by
    refine eLpNorm_mono_ae hmeas (Eventually.of_forall fun y ↦ ?_)
    have hnn : 0 ≤ g₁ y + g₂ y := add_nonneg
      (indicator_nonneg (fun _ _ ↦ hB) y)
      (indicator_nonneg (fun t _ ↦ div_nonneg hC (Real.rpow_nonneg (abs_nonneg t) N)) y)
    rw [Pi.add_apply, Real.norm_of_nonneg hnn]
    exact norm_le_piecewise_of_strip_decay hbdd htail hσ y
  have htri : eLpNorm (g₁ + g₂) (ENNReal.ofReal p) volume ≤
      eLpNorm g₁ (ENNReal.ofReal p) volume + eLpNorm g₂ (ENNReal.ofReal p) volume :=
    eLpNorm_add_le (by simpa using ENNReal.ofReal_le_ofReal hp)
  exact lt_of_le_of_lt (hle.trans htri) (by
    rw [eLpNorm_indicator_core hB hp, eLpNorm_indicator_tail hC hp hpN]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)

/-- Explicit uniform vertical `Lᵖ` norm estimate on `[a, b]`: for `1 ≤ p` and `1 < p * N`,
`(eLpNorm (y ↦ Φ (σ + y * I)) (ENNReal.ofReal p) volume).toReal ≤
  B + C * (∫_{|y| ≥ 1/2} |y| ^ (-p * N) dy) ^ (1 / p)`. -/
theorem eLpNorm_vertical_le_of_strip_decay {Φ : ℂ → ℂ} {a b N B C p : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hp : 1 ≤ p) (hpN : 1 < p * N)
    (hbdd : ∀ σ ∈ Icc a b, ∀ y : ℝ, ‖Φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B)
    (htail : ∀ σ ∈ Icc a b, ∀ y : ℝ, (1 / 2 : ℝ) ≤ |y| →
      ‖Φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / |y| ^ N)
    {σ : ℝ} (hσ : σ ∈ Icc a b)
    (hmeas : AEStronglyMeasurable (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * Complex.I)) volume) :
    (eLpNorm (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * Complex.I)) (ENNReal.ofReal p) volume).toReal ≤
      B + C * (∫ y in {t : ℝ | (1 / 2 : ℝ) ≤ |t|}, (1 : ℝ) / |y| ^ (p * N)) ^ (1 / p) := by
  let g₁ : ℝ → ℝ := (Ioo (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ ↦ B)
  let g₂ : ℝ → ℝ := ({t : ℝ | (1 / 2 : ℝ) ≤ |t|}).indicator (fun t ↦ C / |t| ^ N)
  have hle : eLpNorm (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * Complex.I)) (ENNReal.ofReal p) volume ≤
      eLpNorm g₁ (ENNReal.ofReal p) volume + eLpNorm g₂ (ENNReal.ofReal p) volume := by
    refine (eLpNorm_mono_ae hmeas (Eventually.of_forall fun y ↦ ?_)).trans
      (eLpNorm_add_le (by simpa using ENNReal.ofReal_le_ofReal hp))
    have hnn : 0 ≤ g₁ y + g₂ y := add_nonneg
      (indicator_nonneg (fun _ _ ↦ hB) y)
      (indicator_nonneg (fun t _ ↦ div_nonneg hC (Real.rpow_nonneg (abs_nonneg t) N)) y)
    rw [Pi.add_apply, Real.norm_of_nonneg hnn]
    exact norm_le_piecewise_of_strip_decay hbdd htail hσ y
  rw [eLpNorm_indicator_core hB hp, eLpNorm_indicator_tail hC hp hpN] at hle
  have htail_nn : 0 ≤ C * (∫ y in {t : ℝ | (1 / 2 : ℝ) ≤ |t|}, (1 : ℝ) / |y| ^ (p * N)) ^ (1 / p) :=
    mul_nonneg hC (Real.rpow_nonneg (setIntegral_nonneg measurableSet_abs_ge_half fun t _ ↦
      div_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg t) _)) _)
  rw [← ENNReal.ofReal_add hB htail_nn] at hle
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg hB htail_nn))

/-- Uniform vertical `Lᵖ` membership and bound for `mellin ϕ` across `σ ∈ Set.Icc a b` when `ϕ`
and its Euler-operator iterates up to order `N` (`2 ≤ N`) are Mellin convergent at the endpoints
`a` and `b`. -/
theorem memLp_mellin_vertical_of_eulerHomogOp_strip {ϕ : ℝ → ℂ} {a b p : ℝ} {N : ℕ}
    (hab : a ≤ b) (hp : 1 ≤ p) (hN : 2 ≤ N)
    (hdiff : ∀ k < N, DifferentiableOn ℝ (eulerHomogOp^[k] ϕ) (Ioi 0))
    (hconv_a : ∀ k ≤ N, MellinConvergent (eulerHomogOp^[k] ϕ) a)
    (hconv_b : ∀ k ≤ N, MellinConvergent (eulerHomogOp^[k] ϕ) b)
    {σ : ℝ} (hσ : σ ∈ Icc a b) :
    MemLp (fun y : ℝ ↦ mellin ϕ ((σ : ℂ) + (y : ℂ) * Complex.I)) (ENNReal.ofReal p) volume ∧
      (eLpNorm (fun y : ℝ ↦ mellin ϕ ((σ : ℂ) + (y : ℂ) * Complex.I))
        (ENNReal.ofReal p) volume).toReal ≤
      max (mellinL1Norm ϕ a) (mellinL1Norm ϕ b) +
        max (mellinL1Norm (eulerHomogOp^[N] ϕ) a) (mellinL1Norm (eulerHomogOp^[N] ϕ) b) *
          (∫ y in {t : ℝ | (1 / 2 : ℝ) ≤ |t|}, (1 : ℝ) / |y| ^ (p * (N : ℝ))) ^ (1 / p) := by
  have hconv_strip : ∀ k ≤ N, ∀ τ ∈ Icc a b, MellinConvergent (eulerHomogOp^[k] ϕ) τ := by
    intro k hk τ hτ
    exact (hconv_a k hk).mono_strip (hconv_b k hk) (by simpa using hτ.1) (by simpa using hτ.2)
  have hL1_le : ∀ (g : ℝ → ℂ) (τ : ℝ), τ ∈ Icc a b →
      MellinConvergent g a → MellinConvergent g b →
      mellinL1Norm g τ ≤ max (mellinL1Norm g a) (mellinL1Norm g b) := by
    intro g τ hτ ha hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have hτa : τ = a := le_antisymm hτ.2 hτ.1
      rw [hτa]; exact le_max_left _ _
    · set θ : ℝ := (τ - a) / (b - a)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hτ.1) (sub_pos.mpr hlt).le
      have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hτ.2])
      have hcomb : (1 - θ) * a + θ * b = τ := by
        dsimp only [θ]; field_simp [(sub_pos.mpr hlt).ne']; ring
      have hlog := mellinL1Norm_le_rpow_mul_rpow (f := g) ha hb hθ0 hθ1
      rw [hcomb] at hlog
      set M := max (mellinL1Norm g a) (mellinL1Norm g b)
      have hM_nn : 0 ≤ M := (mellinL1Norm_nonneg g a).trans (le_max_left _ _)
      refine hlog.trans ?_
      calc mellinL1Norm g a ^ (1 - θ) * mellinL1Norm g b ^ θ
          ≤ M ^ (1 - θ) * M ^ θ := mul_le_mul
            (Real.rpow_le_rpow (mellinL1Norm_nonneg g a) (le_max_left _ _) (sub_nonneg.mpr hθ1))
            (Real.rpow_le_rpow (mellinL1Norm_nonneg g b) (le_max_right _ _) hθ0)
            (Real.rpow_nonneg (mellinL1Norm_nonneg g b) _) (Real.rpow_nonneg hM_nn _)
        _ = M := by
            rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
            · rw [← hM0]
              rcases eq_or_lt_of_le hθ0 with h0 | h0
              · rw [← h0, sub_zero, Real.rpow_zero, Real.rpow_one, mul_one]
              · rw [Real.zero_rpow h0.ne', mul_zero]
            · rw [← Real.rpow_add hMpos, sub_add_cancel, Real.rpow_one]
  set B : ℝ := max (mellinL1Norm ϕ a) (mellinL1Norm ϕ b)
  set C : ℝ := max (mellinL1Norm (eulerHomogOp^[N] ϕ) a) (mellinL1Norm (eulerHomogOp^[N] ϕ) b)
  have hB : 0 ≤ B := (mellinL1Norm_nonneg ϕ a).trans (le_max_left _ _)
  have hC : 0 ≤ C := (mellinL1Norm_nonneg _ a).trans (le_max_left _ _)
  have hpN : 1 < p * (N : ℝ) := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hbdd : ∀ τ ∈ Icc a b, ∀ y : ℝ, ‖mellin ϕ ((τ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B := by
    intro τ hτ y
    calc ‖mellin ϕ ((τ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ mellinL1Norm ϕ (((τ : ℂ) + (y : ℂ) * Complex.I).re) := norm_mellin_le_mellinL1Norm _ _
      _ = mellinL1Norm ϕ τ := by simp
      _ ≤ B := hL1_le ϕ τ hτ (hconv_a 0 (Nat.zero_le N)) (hconv_b 0 (Nat.zero_le N))
  have htail : ∀ τ ∈ Icc a b, ∀ y : ℝ, (1 / 2 : ℝ) ≤ |y| →
      ‖mellin ϕ ((τ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / |y| ^ (N : ℝ) := by
    intro τ hτ y hy
    have hy_pos : 0 < |y| := lt_of_lt_of_le (by norm_num) hy
    have hy_le : |y| ≤ ‖(τ : ℂ) + (y : ℂ) * Complex.I‖ := by
      simpa using Complex.abs_im_le_norm ((τ : ℂ) + (y : ℂ) * Complex.I)
    have hpow : |y| ^ N ≤ ‖(τ : ℂ) + (y : ℂ) * Complex.I‖ ^ N :=
      pow_le_pow_left₀ (abs_nonneg y) hy_le N
    have hdec := norm_pow_mul_norm_mellin_vertical_le hdiff
      (fun k hk ↦ hconv_strip k hk τ hτ) y
    have hL1 : mellinL1Norm (eulerHomogOp^[N] ϕ) τ ≤ C :=
      hL1_le _ τ hτ (hconv_a N le_rfl) (hconv_b N le_rfl)
    rw [Real.rpow_natCast, le_div_iff₀ (pow_pos hy_pos N)]
    calc ‖mellin ϕ ((τ : ℂ) + (y : ℂ) * Complex.I)‖ * |y| ^ N
        ≤ ‖(τ : ℂ) + (y : ℂ) * Complex.I‖ ^ N * ‖mellin ϕ ((τ : ℂ) + (y : ℂ) * Complex.I)‖ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ mellinL1Norm (eulerHomogOp^[N] ϕ) τ := hdec
      _ ≤ C := hL1
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ mellin ϕ ((σ : ℂ) + (y : ℂ) * Complex.I)) volume :=
    (continuous_mellin_vertical (hconv_strip 0 (Nat.zero_le N) σ hσ)).aestronglyMeasurable
  exact ⟨memLp_vertical_of_strip_decay hB hC hp hpN hbdd htail hσ hmeas,
    eLpNorm_vertical_le_of_strip_decay hB hC hp hpN hbdd htail hσ hmeas⟩

end SplitExpAndLp

end MeasureTheory

/-! ### Cauchy-estimate polynomial decay of holomorphic derivatives on vertical strips -/

namespace Complex

section StripDerivativeDecay

private lemma differentiableOn_iteratedDeriv_verticalStrip {a b : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (HadamardThreeLines.verticalStrip a b)) (k : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv k f) (HadamardThreeLines.verticalStrip a b) := by
  have hopen := TauCeti.Complex.HadamardThreeLines.isOpen_verticalStrip a b
  have hcont : ContDiffOn ℂ ⊤ f (HadamardThreeLines.verticalStrip a b) :=
    hf.contDiffOn hopen
  have hlt : (k : WithTop ℕ∞) < (⊤ : WithTop ℕ∞) := by simp
  have hdiff_within :
      DifferentiableOn ℂ (iteratedDerivWithin k f (HadamardThreeLines.verticalStrip a b))
        (HadamardThreeLines.verticalStrip a b) :=
    hcont.differentiableOn_iteratedDerivWithin hlt hopen.uniqueDiffOn
  refine hdiff_within.congr fun z hz ↦ ?_
  exact (iteratedDerivWithin_of_isOpen hopen hz).symm

private lemma norm_le_of_poly_bound_and_compact {f : ℂ → ℂ} {c d : ℝ} {N : ℕ}
    (hf_cont : ContinuousOn f (HadamardThreeLines.verticalClosedStrip c d))
    (hpoly : ∃ C ≥ 0, ∀ s ∈ HadamardThreeLines.verticalClosedStrip c d, ‖s‖ ^ N * ‖f s‖ ≤ C)
    {m : ℕ} (hm : m ≤ N) :
    ∃ M ≥ 0, ∀ s ∈ HadamardThreeLines.verticalClosedStrip c d, ‖s‖ ^ m * ‖f s‖ ≤ M := by
  obtain ⟨C, hC_nn, hC⟩ := hpoly
  let K : Set ℂ := HadamardThreeLines.verticalClosedStrip c d ∩ closedBall 0 1
  have hK_compact : IsCompact K := by
    have hclosed : IsClosed (HadamardThreeLines.verticalClosedStrip c d) :=
      isClosed_Icc.preimage Complex.continuous_re
    exact (isCompact_closedBall (0 : ℂ) 1).inter_left hclosed
  have hK_bdd : ∃ M₀ ≥ 0, ∀ s ∈ K, ‖f s‖ ≤ M₀ := by
    rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
    · exact ⟨0, le_rfl, fun s hs ↦ by simp [hK_empty] at hs⟩
    · obtain ⟨s₀, -, hs₀⟩ := hK_compact.exists_isMaxOn hK_ne
        (hf_cont.mono inter_subset_left).norm
      exact ⟨max ‖f s₀‖ 0, le_max_right _ _, fun s hs ↦ (hs₀ hs).trans (le_max_left _ _)⟩
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := hK_bdd
  refine ⟨max M₀ C, le_max_of_le_right hC_nn, fun s hs ↦ ?_⟩
  by_cases h1 : ‖s‖ ≤ 1
  · have hsK : s ∈ K := ⟨hs, by simpa [mem_closedBall, dist_zero_right] using h1⟩
    have hpow : ‖s‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg s) h1
    calc ‖s‖ ^ m * ‖f s‖ ≤ 1 * M₀ := mul_le_mul hpow (hM₀ s hsK) (norm_nonneg _) zero_le_one
      _ = M₀ := one_mul M₀
      _ ≤ max M₀ C := le_max_left _ _
  · push Not at h1
    have hpow : ‖s‖ ^ m ≤ ‖s‖ ^ N := pow_le_pow_right₀ h1.le hm
    calc ‖s‖ ^ m * ‖f s‖ ≤ ‖s‖ ^ N * ‖f s‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ C := hC s hs
      _ ≤ max M₀ C := le_max_right _ _

/-- **Cauchy-estimate polynomial decay of holomorphic derivatives on vertical strips**:
if `f : ℂ → ℂ` is holomorphic on the open vertical strip `a < Re s < b` and `‖s‖ ^ N * ‖f s‖` is
bounded on every closed bounded sub-strip `c ≤ Re s ≤ d` (`a < c ≤ d < b`), then for every
derivative order `k : ℕ`, every exponent `m ≤ N`, and every closed sub-strip `[c, d] ⊆ (a, b)`,
`‖s‖ ^ m * ‖iteratedDeriv k f s‖` is uniformly bounded on `verticalClosedStrip c d`. -/
theorem exists_bound_norm_pow_mul_iteratedDeriv_on_verticalClosedStrip
    {a b : ℝ} {f : ℂ → ℂ} {N : ℕ}
    (hf : DifferentiableOn ℂ f (HadamardThreeLines.verticalStrip a b))
    (hdecay : ∀ c d : ℝ, a < c → c ≤ d → d < b →
      ∃ C ≥ 0, ∀ s ∈ HadamardThreeLines.verticalClosedStrip c d, ‖s‖ ^ N * ‖f s‖ ≤ C)
    (k : ℕ) {m : ℕ} (hm : m ≤ N) {c d : ℝ} (hac : a < c) (hcd : c ≤ d) (hdb : d < b) :
    ∃ A ≥ 0, ∀ s ∈ HadamardThreeLines.verticalClosedStrip c d,
      ‖s‖ ^ m * ‖iteratedDeriv k f s‖ ≤ A := by
  set δ : ℝ := min (c - a) (b - d) / 2 with hδ_def
  have hδ_pos : 0 < δ := by
    have hmin : 0 < min (c - a) (b - d) := lt_min (sub_pos.mpr hac) (sub_pos.mpr hdb)
    rw [hδ_def]; linarith
  have hc' : a < c - δ := by
    have : δ ≤ (c - a) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hd' : d + δ < b := by
    have : δ ≤ (b - d) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  have hsub_strip : HadamardThreeLines.verticalClosedStrip (c - δ) (d + δ) ⊆
      HadamardThreeLines.verticalStrip a b := by
    intro z hz
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff] at hz
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]
    exact ⟨lt_of_lt_of_le hc' hz.1, lt_of_le_of_lt hz.2 hd'⟩
  have hcont' : ContinuousOn f (HadamardThreeLines.verticalClosedStrip (c - δ) (d + δ)) :=
    (hf.mono hsub_strip).continuousOn
  have hbound_j : ∀ j ≤ m, ∃ M ≥ 0, ∀ z ∈ HadamardThreeLines.verticalClosedStrip (c - δ) (d + δ),
      ‖z‖ ^ j * ‖f z‖ ≤ M := fun j hj ↦
    norm_le_of_poly_bound_and_compact hcont' (hdecay (c - δ) (d + δ) hc' (by linarith) hd')
      (hj.trans hm)
  choose M hM_nn hM using hbound_j
  let B : ℝ := ∑ j : Fin (m + 1),
    (m.choose j.val : ℝ) * δ ^ (m - j.val) * M j.val (Nat.le_of_lt_succ j.isLt)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ_pos.le _)) (hM_nn j.val _)
  refine ⟨(k.factorial : ℝ) / δ ^ k * B, by positivity, fun s hs ↦ ?_⟩
  have hball_sub : closedBall s δ ⊆ HadamardThreeLines.verticalClosedStrip (c - δ) (d + δ) := by
    intro z hz
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff] at hs ⊢
    have hre : |z.re - s.re| ≤ δ := by
      have h1 : |z.re - s.re| = |(z - s).re| := by simp
      rw [h1]
      have hdist : ‖z - s‖ ≤ δ := by simpa [mem_closedBall, dist_eq_norm] using hz
      exact (Complex.abs_re_le_norm (z - s)).trans hdist
    exact ⟨by linarith [(abs_le.mp hre).1, hs.1], by linarith [(abs_le.mp hre).2, hs.2]⟩
  have hdiff_ball : DifferentiableOn ℂ f (closedBall s δ) := hf.mono (hball_sub.trans hsub_strip)
  have hcauchy := hdiff_ball.circleIntegral_one_div_sub_center_pow_smul hδ_pos k
  have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hiter_eq : iteratedDeriv k f s =
      ((k.factorial : ℂ) / (2 * Real.pi * Complex.I)) •
        ∮ z in C(s, δ), (1 / (z - s) ^ (k + 1)) • f z := by
    rw [hcauchy, smul_smul]
    have h1 : ((k.factorial : ℂ) / (2 * Real.pi * Complex.I)) *
        (2 * Real.pi * Complex.I / (k.factorial : ℂ)) = 1 := by
      field_simp [hfac_ne, h2pi_ne]
    rw [h1, one_smul]
  have hsphere_bd : ∀ z ∈ sphere s δ,
      ‖s‖ ^ m * ‖(1 / (z - s) ^ (k + 1)) • f z‖ ≤ B / δ ^ (k + 1) := by
    intro z hz
    have hzs : ‖z - s‖ = δ := by simpa [mem_sphere, dist_eq_norm] using hz
    have hz_mem : z ∈ HadamardThreeLines.verticalClosedStrip (c - δ) (d + δ) :=
      hball_sub (sphere_subset_closedBall hz)
    have hs_le : ‖s‖ ≤ ‖z‖ + δ := by
      calc ‖s‖ = ‖z - (z - s)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖z - s‖ := norm_sub_le _ _
        _ = ‖z‖ + δ := by rw [hzs]
    have hsm_le : ‖s‖ ^ m * ‖f z‖ ≤ B := by
      calc ‖s‖ ^ m * ‖f z‖
          ≤ (‖z‖ + δ) ^ m * ‖f z‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg s) hs_le m) (norm_nonneg _)
        _ = (∑ j ∈ Finset.range (m + 1), ‖z‖ ^ j * δ ^ (m - j) * (m.choose j : ℝ)) * ‖f z‖ := by
            rw [add_pow]
        _ = ∑ j ∈ Finset.range (m + 1),
              ((m.choose j : ℝ) * δ ^ (m - j)) * (‖z‖ ^ j * ‖f z‖) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : Fin (m + 1),
              ((m.choose j.val : ℝ) * δ ^ (m - j.val)) * (‖z‖ ^ j.val * ‖f z‖) := by
            rw [← Fin.sum_univ_eq_sum_range]
        _ ≤ B := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hM j.val (Nat.le_of_lt_succ j.isLt) z hz_mem)
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ_pos.le _))
    rw [norm_smul, norm_div, norm_one, norm_pow, hzs]
    calc ‖s‖ ^ m * (1 / δ ^ (k + 1) * ‖f z‖)
        = (‖s‖ ^ m * ‖f z‖) / δ ^ (k + 1) := by ring
      _ ≤ B / δ ^ (k + 1) := div_le_div_of_nonneg_right hsm_le (pow_nonneg hδ_pos.le _)
  have hint_norm : ‖s‖ ^ m * ‖∮ z in C(s, δ), (1 / (z - s) ^ (k + 1)) • f z‖ ≤
      2 * Real.pi * δ * (B / δ ^ (k + 1)) := by
    have hbd := circleIntegral.norm_integral_le_of_norm_le_const hδ_pos.le
      (f := fun z ↦ ((‖s‖ ^ m : ℝ) : ℂ) • ((1 / (z - s) ^ (k + 1)) • f z))
      (C := B / δ ^ (k + 1)) (fun z hz ↦ by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg s) m)]
        exact hsphere_bd z hz)
    rw [circleIntegral.integral_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg s) m)] at hbd
    exact hbd
  rw [hiter_eq, norm_smul, norm_div, Complex.norm_natCast, norm_mul, norm_mul, norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc ‖s‖ ^ m * ((k.factorial : ℝ) / (2 * Real.pi) *
          ‖∮ z in C(s, δ), (1 / (z - s) ^ (k + 1)) • f z‖)
      = (k.factorial : ℝ) / (2 * Real.pi) *
          (‖s‖ ^ m * ‖∮ z in C(s, δ), (1 / (z - s) ^ (k + 1)) • f z‖) := by ring
    _ ≤ (k.factorial : ℝ) / (2 * Real.pi) * (2 * Real.pi * δ * (B / δ ^ (k + 1))) :=
        mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = (k.factorial : ℝ) / δ ^ k * B := by
        rw [pow_succ]
        field_simp [Real.pi_ne_zero, hδ_pos.ne']

/-- If `f` is holomorphic on `verticalStrip a b` and `‖s‖ ^ N * ‖f s‖` is bounded on every closed
sub-strip with `2 ≤ N`, then every iterated derivative `iteratedDeriv k f` is vertically integrable
along every vertical line `Re s = σ` with `σ ∈ (a, b)`. -/
theorem verticalIntegrable_iteratedDeriv_of_strip_decay
    {a b : ℝ} {f : ℂ → ℂ} {N : ℕ} (hN : 2 ≤ N)
    (hf : DifferentiableOn ℂ f (HadamardThreeLines.verticalStrip a b))
    (hdecay : ∀ c d : ℝ, a < c → c ≤ d → d < b →
      ∃ C ≥ 0, ∀ s ∈ HadamardThreeLines.verticalClosedStrip c d, ‖s‖ ^ N * ‖f s‖ ≤ C)
    (k : ℕ) {σ : ℝ} (hσ : σ ∈ Ioo a b) :
    VerticalIntegrable (iteratedDeriv k f) σ := by
  obtain ⟨A₀, -, hA₀⟩ := exists_bound_norm_pow_mul_iteratedDeriv_on_verticalClosedStrip
    hf hdecay k (Nat.zero_le N) hσ.1 le_rfl hσ.2
  obtain ⟨A₂, -, hA₂⟩ := exists_bound_norm_pow_mul_iteratedDeriv_on_verticalClosedStrip
    hf hdecay k hN hσ.1 le_rfl hσ.2
  have hdiff_k := differentiableOn_iteratedDeriv_verticalStrip hf k
  have hcont : Continuous (fun y : ℝ ↦ iteratedDeriv k f ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
    refine ContinuousOn.comp_continuous hdiff_k.continuousOn (by fun_prop) fun y ↦ ?_
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]
    simpa using hσ
  refine (integrable_inv_one_add_sq.const_mul (A₀ + A₂)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with y
  have hmem : ((σ : ℂ) + (y : ℂ) * Complex.I) ∈ HadamardThreeLines.verticalClosedStrip σ σ := by
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff]
    simp
  have h0 : ‖iteratedDeriv k f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ A₀ := by
    simpa using hA₀ _ hmem
  have h2 : y ^ 2 * ‖iteratedDeriv k f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ A₂ := by
    have hy : y ^ 2 ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 := by
      have := Complex.abs_im_le_norm ((σ : ℂ) + (y : ℂ) * Complex.I)
      have hsq : |y| ^ 2 ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg y) (by simpa using this) 2
      simpa [sq_abs] using hsq
    calc y ^ 2 * ‖iteratedDeriv k f ((σ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 *
            ‖iteratedDeriv k f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ :=
          mul_le_mul_of_nonneg_right hy (norm_nonneg _)
      _ ≤ A₂ := hA₂ _ hmem
  have hpos : 0 < 1 + y ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀' hpos]
  linarith

end StripDerivativeDecay

end Complex

/-! ### Vertical integration by parts for `mellinInv` and strip Mellin inversion -/

namespace MeasureTheory

section VerticalIBP

/-- Finite-height vertical integration by parts for `deriv f (σ + i y) * t ^ (-(σ + i y))` on
`[-T, T]`. -/
private lemma intervalIntegral_deriv_mul_cpow_neg {a b σ t T : ℝ} {f : ℂ → ℂ}
    (hσ : σ ∈ Ioo a b) (ht : 0 < t)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a b)) :
    (∫ y in (-T)..T, deriv f ((σ : ℂ) + (y : ℂ) * Complex.I) *
        (t : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I))) =
      (Real.log t : ℂ) * (∫ y in (-T)..T, f ((σ : ℂ) + (y : ℂ) * Complex.I) *
        (t : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I))) +
      (-Complex.I) *
        (f ((σ : ℂ) + (T : ℂ) * Complex.I) * (t : ℂ) ^ (-((σ : ℂ) + (T : ℂ) * Complex.I)) -
          f ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) *
            (t : ℂ) ^ (-((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))) := by
  have hopen := TauCeti.Complex.HadamardThreeLines.isOpen_verticalStrip a b
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  let γ : ℝ → ℂ := fun y ↦ (σ : ℂ) + (y : ℂ) * Complex.I
  let G : ℝ → ℂ := fun y ↦ f (γ y) * (t : ℂ) ^ (-(γ y))
  let G' : ℝ → ℂ := fun y ↦
    Complex.I * (deriv f (γ y) * (t : ℂ) ^ (-(γ y)) -
      (Real.log t : ℂ) * (f (γ y) * (t : ℂ) ^ (-(γ y))))
  have hγ_mem : ∀ y : ℝ, γ y ∈ Complex.HadamardThreeLines.verticalStrip a b := fun y ↦ by
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]
    simpa [γ] using hσ
  have hG_deriv : ∀ y : ℝ, HasDerivAt G (G' y) y := fun y ↦ by
    let γC : ℂ → ℂ := fun z ↦ (σ : ℂ) + z * Complex.I
    have hγC : HasDerivAt γC Complex.I (y : ℂ) := by
      simpa [γC] using ((hasDerivAt_id (y : ℂ)).mul_const Complex.I).const_add (σ : ℂ)
    have hf_at : HasDerivAt f (deriv f (γ y)) (γ y) :=
      (hf.differentiableAt (hopen.mem_nhds (hγ_mem y))).hasDerivAt
    have hcomp_f : HasDerivAt (fun x : ℝ ↦ f (γ x)) (deriv f (γ y) * Complex.I) y := by
      simpa [γ, γC] using (hf_at.comp (y : ℂ) hγC).comp_ofReal
    have hcpow_at : HasDerivAt (fun s : ℂ ↦ (t : ℂ) ^ (-s))
        ((t : ℂ) ^ (-(γ y)) * (Real.log t : ℂ) * (-1)) (γ y) := by
      have h := (hasDerivAt_neg (γ y)).const_cpow (Or.inl ht0)
      simpa [Complex.ofReal_log ht.le] using h
    have hcomp_p : HasDerivAt (fun x : ℝ ↦ (t : ℂ) ^ (-(γ x)))
        (((t : ℂ) ^ (-(γ y)) * (Real.log t : ℂ) * (-1)) * Complex.I) y := by
      simpa [γ, γC] using (hcpow_at.comp (y : ℂ) hγC).comp_ofReal
    convert hcomp_f.mul hcomp_p using 1
    dsimp only [G']
    ring
  have hcont_f : Continuous (fun y : ℝ ↦ f (γ y)) :=
    hf.continuousOn.comp_continuous (by fun_prop) hγ_mem
  have hcont_df : Continuous (fun y : ℝ ↦ deriv f (γ y)) := by
    have hdiff_d : DifferentiableOn ℂ (deriv f) (Complex.HadamardThreeLines.verticalStrip a b) := by
      simpa [iteratedDeriv_one] using Complex.differentiableOn_iteratedDeriv_verticalStrip hf 1
    exact hdiff_d.continuousOn.comp_continuous (by fun_prop) hγ_mem
  have hcont_pow : Continuous (fun y : ℝ ↦ (t : ℂ) ^ (-(γ y))) :=
    Continuous.const_cpow (by fun_prop) (Or.inl ht0)
  have hint_df : IntervalIntegrable (fun y : ℝ ↦ deriv f (γ y) * (t : ℂ) ^ (-(γ y)))
      volume (-T) T :=
    (hcont_df.mul hcont_pow).intervalIntegrable _ _
  have hint_f : IntervalIntegrable (fun y : ℝ ↦ f (γ y) * (t : ℂ) ^ (-(γ y))) volume (-T) T :=
    (hcont_f.mul hcont_pow).intervalIntegrable _ _
  have hint_G' : IntervalIntegrable G' volume (-T) T :=
    (hint_df.sub (hint_f.const_mul (Real.log t : ℂ))).const_mul Complex.I
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hG_deriv y) hint_G'
  have hG'_int : ∫ y in (-T)..T, G' y =
      Complex.I * ((∫ y in (-T)..T, deriv f (γ y) * (t : ℂ) ^ (-(γ y))) -
        (Real.log t : ℂ) * ∫ y in (-T)..T, f (γ y) * (t : ℂ) ^ (-(γ y))) := by
    simp only [G', intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hint_df (hint_f.const_mul (Real.log t : ℂ))]
  rw [hG'_int] at hftc
  have hmul := congrArg ((-Complex.I) * ·) hftc
  have hII : (-Complex.I) * Complex.I = (1 : ℂ) := by simp
  rw [← mul_assoc, hII, one_mul, sub_eq_iff_eq_add] at hmul
  simpa [G, γ, add_comm] using hmul

/-- Vertical integration by parts for `mellinInv`: if `f` is holomorphic on `verticalStrip a b`,
`f` and `deriv f` are vertically integrable at `σ ∈ (a, b)`, and `f (σ + y * I) → 0` as
`|y| → ∞`, then `mellinInv σ (deriv f) t = (Real.log t : ℂ) * mellinInv σ f t` for all `t > 0`. -/
theorem mellinInv_deriv_eq_log_mul {a b σ t : ℝ} {f : ℂ → ℂ}
    (hσ : σ ∈ Ioo a b) (ht : 0 < t)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a b))
    (hint_f : Complex.VerticalIntegrable f σ)
    (hint_df : Complex.VerticalIntegrable (deriv f) σ)
    (hvan : Tendsto (fun y : ℝ ↦ ‖f ((σ : ℂ) + (y : ℂ) * Complex.I)‖) (cocompact ℝ) (𝓝 0)) :
    mellinInv σ (deriv f) t = (Real.log t : ℂ) * mellinInv σ f t := by
  have hL : Tendsto (fun T : ℝ ↦ (1 / (2 * Real.pi)) •
      ∫ y in (-T)..T, deriv f ((σ : ℂ) + (y : ℂ) * Complex.I) *
        (t : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 (mellinInv σ (deriv f) t)) := by
    refine (tendsto_intervalIntegral_mellinInv ht hint_df).congr fun T ↦ ?_
    congr 1
    exact intervalIntegral.integral_congr fun y _ ↦ by rw [smul_eq_mul, mul_comm]
  have hR_main : Tendsto (fun T : ℝ ↦ (Real.log t : ℂ) * ((1 / (2 * Real.pi)) •
      ∫ y in (-T)..T, f ((σ : ℂ) + (y : ℂ) * Complex.I) *
        (t : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I))))
      atTop (𝓝 ((Real.log t : ℂ) * mellinInv σ f t)) := by
    refine ((tendsto_intervalIntegral_mellinInv ht hint_f).congr fun T ↦ ?_).const_mul _
    congr 1
    exact intervalIntegral.integral_congr fun y _ ↦ by rw [smul_eq_mul, mul_comm]
  have hbd_zero : ∀ s_fn : ℝ → ℝ, Tendsto s_fn atTop (cocompact ℝ) →
      Tendsto (fun T : ℝ ↦ f ((σ : ℂ) + (s_fn T : ℂ) * Complex.I) *
        (t : ℂ) ^ (-((σ : ℂ) + (s_fn T : ℂ) * Complex.I))) atTop (𝓝 0) := by
    intro s_fn hs_fn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun T : ℝ ↦ ‖f ((σ : ℂ) + (s_fn T : ℂ) * Complex.I) *
        (t : ℂ) ^ (-((σ : ℂ) + (s_fn T : ℂ) * Complex.I))‖) =
        fun T : ℝ ↦ ‖f ((σ : ℂ) + (s_fn T : ℂ) * Complex.I)‖ * t ^ (-σ) := by
      ext T
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
      simp
    rw [hnorm]
    simpa using (hvan.comp hs_fn).mul_const (t ^ (-σ))
  have hpos_cc : Tendsto (fun T : ℝ ↦ T) atTop (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop]
    exact tendsto_id.mono_right le_sup_right
  have hneg_cc : Tendsto (fun T : ℝ ↦ -T) atTop (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop]
    exact tendsto_neg_atTop_atBot.mono_right le_sup_left
  have hbd_diff : Tendsto (fun T : ℝ ↦ (1 / (2 * Real.pi)) • ((-Complex.I) *
      (f ((σ : ℂ) + (T : ℂ) * Complex.I) * (t : ℂ) ^ (-((σ : ℂ) + (T : ℂ) * Complex.I)) -
        f ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) *
          (t : ℂ) ^ (-((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))))) atTop (𝓝 0) := by
    have hsub := (hbd_zero _ hpos_cc).sub (hbd_zero _ hneg_cc)
    simpa using (hsub.const_mul (-Complex.I)).const_smul (1 / (2 * Real.pi))
  have hR : Tendsto (fun T : ℝ ↦ (1 / (2 * Real.pi)) •
      ∫ y in (-T)..T, deriv f ((σ : ℂ) + (y : ℂ) * Complex.I) *
        (t : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 ((Real.log t : ℂ) * mellinInv σ f t)) := by
    have hadd := hR_main.add hbd_diff
    rw [add_zero] at hadd
    refine hadd.congr fun T ↦ ?_
    rw [intervalIntegral_deriv_mul_cpow_neg hσ ht hf, smul_add,
      Complex.real_smul, Complex.real_smul, Complex.real_smul]
    ring
  exact tendsto_nhds_unique hL hR

/-- Iterated vertical integration by parts for `mellinInv`: under strip holomorphy and `2 ≤ N`
polynomial decay on every closed sub-strip,
`mellinInv σ (iteratedDeriv k f) t = (Real.log t : ℂ) ^ k * mellinInv σ f t` for every `k : ℕ`,
`σ ∈ (a, b)`, and `t > 0`. -/
theorem mellinInv_iteratedDeriv_eq_log_pow_mul {a b σ t : ℝ} {f : ℂ → ℂ} {N : ℕ}
    (hN : 2 ≤ N) (hσ : σ ∈ Ioo a b) (ht : 0 < t)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a b))
    (hdecay : ∀ c d : ℝ, a < c → c ≤ d → d < b →
      ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c d, ‖s‖ ^ N * ‖f s‖ ≤ C)
    (k : ℕ) :
    mellinInv σ (iteratedDeriv k f) t = (Real.log t : ℂ) ^ k * mellinInv σ f t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, pow_succ', mul_assoc, ← ih]
    have hdiff_k := Complex.differentiableOn_iteratedDeriv_verticalStrip hf k
    have hint_k := Complex.verticalIntegrable_iteratedDeriv_of_strip_decay hN hf hdecay k hσ
    have hint_succ : Complex.VerticalIntegrable (deriv (iteratedDeriv k f)) σ := by
      simpa [← iteratedDeriv_succ] using
        Complex.verticalIntegrable_iteratedDeriv_of_strip_decay hN hf hdecay (k + 1) hσ
    have hvan : Tendsto (fun y : ℝ ↦ ‖iteratedDeriv k f ((σ : ℂ) + (y : ℂ) * Complex.I)‖)
        (cocompact ℝ) (𝓝 0) := by
      obtain ⟨A, hA_nn, hA⟩ :=
        Complex.exists_bound_norm_pow_mul_iteratedDeriv_on_verticalClosedStrip
          hf hdecay k (show 1 ≤ N by omega) hσ.1 le_rfl hσ.2
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hmem : {y : ℝ | A / ε < |y|} ∈ cocompact ℝ := by
        rw [cocompact_eq_atBot_atTop]
        refine Filter.mem_sup.mpr ⟨?_, ?_⟩
        · filter_upwards [eventually_lt_atBot (-(A / ε))] with y hy
          have : -(A / ε) > y := hy
          have : A / ε < -y := by linarith
          exact this.trans_le (neg_le_abs y)
        · filter_upwards [eventually_gt_atTop (A / ε)] with y hy
          exact hy.trans_le (le_abs_self y)
      filter_upwards [hmem] with y hy
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hy_pos : 0 < |y| := lt_of_le_of_lt (div_nonneg hA_nn hε.le) hy
      have hbd := hA ((σ : ℂ) + (y : ℂ) * Complex.I) (by
        rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff]; simp)
      have hy_le : |y| ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ := by
        simpa using Complex.abs_im_le_norm ((σ : ℂ) + (y : ℂ) * Complex.I)
      have h1 : |y| * ‖iteratedDeriv k f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ A := by
        calc |y| * ‖iteratedDeriv k f ((σ : ℂ) + (y : ℂ) * Complex.I)‖
            ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ^ 1 *
                ‖iteratedDeriv k f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := by
              rw [pow_one]
              exact mul_le_mul_of_nonneg_right hy_le (norm_nonneg _)
          _ ≤ A := hbd
      have hA_lt : A < ε * |y| := by
        rwa [div_lt_iff₀ hε, mul_comm] at hy
      nlinarith
    exact mellinInv_deriv_eq_log_mul hσ ht hdiff_k hint_k hint_succ hvan

/-- Direct `L¹((0, ∞), dt / t)` integrability of `t ↦ t ^ σ * mellinInv σ f t` (i.e.,
`MellinConvergent (mellinInv σ f) σ`) via the second-order integration-by-parts identity
`(log t) ^ 2 * mellinInv σ f t = mellinInv σ (iteratedDeriv 2 f) t`. -/
theorem mellinConvergent_mellinInv_of_poly_decay {a b σ : ℝ} {f : ℂ → ℂ} {N : ℕ}
    (hN : 2 ≤ N) (hσ : σ ∈ Ioo a b)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a b))
    (hdecay : ∀ c d : ℝ, a < c → c ≤ d → d < b →
      ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c d, ‖s‖ ^ N * ‖f s‖ ≤ C) :
    MellinConvergent (mellinInv σ f) σ := by
  have hint₀ := Complex.verticalIntegrable_iteratedDeriv_of_strip_decay hN hf hdecay 0 hσ
  have hint_f : Complex.VerticalIntegrable f σ := by simpa using hint₀
  rw [mellinConvergent_ofReal_iff_integrable_mellinLogPullback]
  let C : ℝ := (2 * Real.pi)⁻¹ *
    ((∫ y : ℝ, ‖f ((σ : ℂ) + (y : ℂ) * Complex.I)‖) +
      ∫ y : ℝ, ‖iteratedDeriv 2 f ((σ : ℂ) + (y : ℂ) * Complex.I)‖)
  have hcont : Continuous (mellinLogPullback σ (mellinInv σ f)) := by
    rw [mellinLogPullback_def]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      ((continuousOn_mellinInv hint_f).comp_continuous
        (Real.continuous_exp.comp continuous_neg) fun u ↦ Real.exp_pos (-u))
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with u
  set t : ℝ := Real.exp (-u)
  have ht : 0 < t := Real.exp_pos (-u)
  have hlog : Real.log t = -u := Real.log_exp (-u)
  have hnorm_pull : ‖mellinLogPullback σ (mellinInv σ f) u‖ = t ^ σ * ‖mellinInv σ f t‖ := by
    rw [norm_mellinLogPullback, Real.rpow_def_of_pos ht, hlog]
    congr 2; ring
  have h0 : t ^ σ * ‖mellinInv σ f t‖ ≤
      (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := by
    have hle := norm_mellinInv_le σ f ht
    have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_pos_of_pos ht σ).le
    have hcancel : t ^ σ * t ^ (-σ) = 1 := by
      rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
    calc t ^ σ * ‖mellinInv σ f t‖
        ≤ t ^ σ * ((2 * Real.pi)⁻¹ * t ^ (-σ) *
            ∫ y : ℝ, ‖f ((σ : ℂ) + (y : ℂ) * Complex.I)‖) := hmul
      _ = (2 * Real.pi)⁻¹ * (t ^ σ * t ^ (-σ)) *
            ∫ y : ℝ, ‖f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := by ring
      _ = (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := by
            rw [hcancel, mul_one]
  have h2 : u ^ 2 * (t ^ σ * ‖mellinInv σ f t‖) ≤
      (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖iteratedDeriv 2 f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := by
    have hibp := mellinInv_iteratedDeriv_eq_log_pow_mul hN hσ ht hf hdecay 2
    have hnorm2 : ‖mellinInv σ (iteratedDeriv 2 f) t‖ = u ^ 2 * ‖mellinInv σ f t‖ := by
      rw [hibp, norm_mul, norm_pow, Complex.norm_real, hlog, Real.norm_eq_abs, abs_neg, sq_abs]
    have hle := norm_mellinInv_le σ (iteratedDeriv 2 f) ht
    rw [hnorm2] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_pos_of_pos ht σ).le
    have hcancel : t ^ σ * t ^ (-σ) = 1 := by
      rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
    calc u ^ 2 * (t ^ σ * ‖mellinInv σ f t‖)
        = t ^ σ * (u ^ 2 * ‖mellinInv σ f t‖) := by ring
      _ ≤ t ^ σ * ((2 * Real.pi)⁻¹ * t ^ (-σ) *
            ∫ y : ℝ, ‖iteratedDeriv 2 f ((σ : ℂ) + (y : ℂ) * Complex.I)‖) := hmul
      _ = (2 * Real.pi)⁻¹ * (t ^ σ * t ^ (-σ)) *
            ∫ y : ℝ, ‖iteratedDeriv 2 f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := by ring
      _ = (2 * Real.pi)⁻¹ *
            ∫ y : ℝ, ‖iteratedDeriv 2 f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := by
            rw [hcancel, mul_one]
  have hpos : 0 < 1 + u ^ 2 := by positivity
  rw [hnorm_pull, ← div_eq_mul_inv, le_div_iff₀' hpos]
  dsimp only [C]
  linarith

/-- Forward-of-inverse Mellin inversion on an open vertical strip under polynomial decay of order
`N ≥ 2`: for every `c ∈ (a, b)` and every `s ∈ verticalStrip a b`,
`HasMellin (mellinInv c f) s (f s)`. -/
theorem hasMellin_mellinInv_of_poly_decay {a b c : ℝ} {f : ℂ → ℂ} {N : ℕ} {s : ℂ}
    (hN : 2 ≤ N) (hc : c ∈ Ioo a b) (hs : s ∈ Complex.HadamardThreeLines.verticalStrip a b)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a b))
    (hdecay : ∀ c₁ c₂ : ℝ, a < c₁ → c₁ ≤ c₂ → c₂ < b →
      ∃ C ≥ 0, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip c₁ c₂, ‖z‖ ^ N * ‖f z‖ ≤ C) :
    HasMellin (mellinInv c f) s (f s) := by
  have hstrip_eq :
      {z : ℂ | a < z.re ∧ z.re < b} = Complex.HadamardThreeLines.verticalStrip a b := by
    ext z; simp [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]
  refine hasMellin_mellinInv_of_strip hc hs.1 hs.2 (hstrip_eq.symm ▸ hf)
    (fun σ hσ ↦ by
      simpa using Complex.verticalIntegrable_iteratedDeriv_of_strip_decay hN hf hdecay 0 hσ)
    (fun σ₁ σ₂ h1 h2 ε hε ↦ ?_)
  by_cases h12 : σ₁ ≤ σ₂
  · obtain ⟨C, hC_nn, hC⟩ := hdecay σ₁ σ₂ h1 h12 h2
    refine ⟨max (C / ε + 1) 1, fun t ht σ hσ ↦ ?_⟩
    have ht1 : 1 ≤ |t| := (le_max_right _ _).trans ht
    have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht1
    have hmem : ((σ : ℂ) + (t : ℂ) * Complex.I) ∈
        Complex.HadamardThreeLines.verticalClosedStrip σ₁ σ₂ := by
      rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff]
      simpa using hσ
    have hbd := hC _ hmem
    have ht_le_norm : |t| ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
      simpa using Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I)
    have ht_le_pow : |t| ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ N := by
      calc |t| = |t| ^ 1 := (pow_one _).symm
        _ ≤ |t| ^ N := pow_le_pow_right₀ ht1 (by omega)
        _ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ N := pow_le_pow_left₀ ht_pos.le ht_le_norm N
    have hmul : |t| * ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C :=
      (mul_le_mul_of_nonneg_right ht_le_pow (norm_nonneg _)).trans hbd
    have hC_le : C ≤ ε * |t| := by
      have hlt : C / ε < |t| := lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans ht)
      rw [div_lt_iff₀ hε, mul_comm] at hlt
      exact hlt.le
    nlinarith
  · exact ⟨0, fun _ _ σ hσ ↦ absurd (hσ.1.trans hσ.2) h12⟩

end VerticalIBP

/-! ### Non-vacuity witness -/

section Witness

/-- Concrete non-vacuity witness for strip polynomial decay, iterated vertical integration by
parts, and Mellin inversion: `f s = (s ^ 2 + 1)⁻¹` on the strip `1 < Re s < 3` satisfies quadratic
decay (`N = 2`), with `mellinInv 2 (iteratedDeriv 2 f) 1 = 0` and
`HasMellin (mellinInv 2 f) 2 (1 / 5)`. -/
theorem exists_strip_poly_decay_mellinInv_witness :
    ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip 1 3) ∧
      (∀ c d : ℝ, 1 < c → c ≤ d → d < 3 →
        ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c d,
          ‖s‖ ^ 2 * ‖f s‖ ≤ C) ∧
      HasMellin (mellinInv 2 f) 2 (1 / 5 : ℂ) ∧
      mellinInv 2 (iteratedDeriv 2 f) 1 = 0 := by
  let f : ℂ → ℂ := fun s ↦ (s ^ 2 + 1)⁻¹
  have hne : ∀ s ∈ Complex.HadamardThreeLines.verticalStrip 1 3, s ^ 2 + 1 ≠ 0 := by
    intro s hs h0
    have hsq : s ^ 2 = -1 := eq_neg_of_add_eq_zero_left h0
    have him : 2 * s.re * s.im = 0 := by
      have := congrArg Complex.im hsq
      simp [sq] at this
      linarith
    have hsre : 1 < s.re := hs.1
    have hsim : s.im = 0 := by
      rcases mul_eq_zero.mp him with h1 | h2
      · linarith
      · exact h2
    have hre := congrArg Complex.re hsq
    simp [sq, hsim] at hre
    nlinarith
  have hdiff : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip 1 3) := by
    intro s hs
    have hd : DifferentiableAt ℂ (fun z : ℂ ↦ z ^ 2 + 1) s :=
      (differentiableAt_id.pow 2).add (differentiableAt_const (1 : ℂ))
    exact (hd.inv (hne s hs)).differentiableWithinAt
  have hdecay : ∀ c d : ℝ, 1 < c → c ≤ d → d < 3 →
      ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c d,
        ‖s‖ ^ 2 * ‖f s‖ ≤ C := by
    intro c d hc _ _
    refine ⟨max 2 (4 / (c ^ 2 - 1)), by positivity, fun s hs ↦ ?_⟩
    have hs_re : c ≤ s.re := hs.1
    by_cases hbig : 2 ≤ ‖s‖ ^ 2
    · have hden : ‖s‖ ^ 2 / 2 ≤ ‖s ^ 2 + 1‖ := by
        have htri := norm_sub_norm_le (s ^ 2) (-1 : ℂ)
        rw [sub_neg_eq_add, norm_neg, norm_one, norm_pow] at htri
        linarith
      have hden_pos : 0 < ‖s ^ 2 + 1‖ := lt_of_lt_of_le (by positivity) hden
      rw [show f s = (s ^ 2 + 1)⁻¹ from rfl, norm_inv, ← div_eq_mul_inv, div_le_iff₀ hden_pos]
      calc ‖s‖ ^ 2 ≤ 2 * (‖s‖ ^ 2 / 2) := by linarith
        _ ≤ 2 * ‖s ^ 2 + 1‖ := mul_le_mul_of_nonneg_left hden (by norm_num)
        _ ≤ max 2 (4 / (c ^ 2 - 1)) * ‖s ^ 2 + 1‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hden_pos.le
    · push Not at hbig
      have hfac : s ^ 2 + 1 = (s - Complex.I) * (s + Complex.I) := by
        calc s ^ 2 + 1 = s ^ 2 - Complex.I ^ 2 := by rw [Complex.I_sq]; ring
          _ = (s - Complex.I) * (s + Complex.I) := by ring
      have hden : c ^ 2 ≤ ‖s ^ 2 + 1‖ := by
        rw [hfac, norm_mul]
        have h1 : c ≤ ‖s - Complex.I‖ := by
          calc c ≤ s.re := hs_re
            _ = (s - Complex.I).re := by simp
            _ ≤ ‖s - Complex.I‖ := Complex.re_le_norm _
        have h2 : c ≤ ‖s + Complex.I‖ := by
          calc c ≤ s.re := hs_re
            _ = (s + Complex.I).re := by simp
            _ ≤ ‖s + Complex.I‖ := Complex.re_le_norm _
        have hmul := mul_le_mul h1 h2 (by linarith) (norm_nonneg _)
        simpa [sq] using hmul
      have hden_pos : 0 < ‖s ^ 2 + 1‖ := lt_of_lt_of_le (by positivity) hden
      rw [show f s = (s ^ 2 + 1)⁻¹ from rfl, norm_inv, ← div_eq_mul_inv, div_le_iff₀ hden_pos]
      have h2_le : (2 : ℝ) ≤ max 2 (4 / (c ^ 2 - 1)) := le_max_left _ _
      have hc1 : (1 : ℝ) ≤ c ^ 2 := by nlinarith
      nlinarith
  have h2_mem : (2 : ℂ) ∈ Complex.HadamardThreeLines.verticalStrip 1 3 := by
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]; norm_num
  have hM := hasMellin_mellinInv_of_poly_decay (N := 2) le_rfl (by norm_num : (2 : ℝ) ∈ Ioo 1 3)
    h2_mem hdiff hdecay
  have hf2 : f 2 = (1 / 5 : ℂ) := by dsimp only [f]; norm_num
  have hibp := mellinInv_iteratedDeriv_eq_log_pow_mul (N := 2) le_rfl
    (by norm_num : (2 : ℝ) ∈ Ioo 1 3) zero_lt_one hdiff hdecay 2
  rw [Real.log_one, Complex.ofReal_zero, zero_pow two_ne_zero, zero_mul] at hibp
  exact ⟨f, hdiff, hdecay, hf2 ▸ hM, hibp⟩

end Witness

end MeasureTheory
