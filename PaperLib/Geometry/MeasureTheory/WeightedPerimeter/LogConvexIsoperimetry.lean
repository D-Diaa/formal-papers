module

public import PaperLib.Geometry.MeasureTheory.WeightedPerimeter.RadialStretch

import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Isoperimetric
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Isoperimetric
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Log-Convex Radial Ball Isoperimetry, Global Sobolev Bound, and Tightness

This module (in `namespace PaperLib.Geometry.MeasureTheory`) establishes the weighted perimeter
pushforward under `PaperLib.Geometry.MeasureTheory.radialStretch`, the global weighted
Sobolev–isoperimetric inequality and exterior tail tightness bound for monotone radial exponents,
and the constant-weight and Gaussian non-convexity witnesses:

1. **Weighted perimeter pushforward**
   (`PaperLib.Geometry.MeasureTheory.perimeter_image_radialStretch_le`):
   `perimeter volume ⊤ (radialStretch E w '' s) ≤ exp(-w 0) * radialWeightedPerimeter w ⊤ s`.
2. **Global weighted Sobolev–isoperimetric inequality and exterior tail tightness**
   (`ofReal_mul_radialWeightedMeasure_rpow_le_radialWeightedPerimeter`,
   `mul_radialWeightedMeasure_toReal_rpow_le_radialWeightedPerimeter_toReal`,
   `PaperLib.Geometry.MeasureTheory.mul_radialWeightedMeasure_sdiff_ball_toReal_rpow_le_add`).
3. **Constant-weight and non-convexity witnesses**
   (`PaperLib.Geometry.MeasureTheory.radialWeightedPerimeter_ball_le_of_const`,
   `isRadialBallIsoperimetric_const_of_ae_lineSection_ordConnected`,
   `PaperLib.Geometry.MeasureTheory.exists_translated_ball_radialWeightedPerimeter_eq_const`,
   `PaperLib.Geometry.MeasureTheory.not_isRadialBallIsoperimetric_neg_sq`).

## Main results

All declarations below live in `namespace PaperLib.Geometry.MeasureTheory`:

- `PaperLib.Geometry.MeasureTheory.perimeter_image_radialStretch_le`
- `ofReal_mul_radialWeightedMeasure_rpow_le_radialWeightedPerimeter`,
  `mul_radialWeightedMeasure_toReal_rpow_le_radialWeightedPerimeter_toReal`,
  `PaperLib.Geometry.MeasureTheory.mul_radialWeightedMeasure_sdiff_ball_toReal_rpow_le_add`
- `PaperLib.Geometry.MeasureTheory.radialWeightedPerimeter_ball_le_of_const`,
  `isRadialBallIsoperimetric_const_of_ae_lineSection_ordConnected`,
  `PaperLib.Geometry.MeasureTheory.exists_translated_ball_radialWeightedPerimeter_eq_const`,
  `PaperLib.Geometry.MeasureTheory.not_isRadialBallIsoperimetric_neg_sq`

-
  (`\label{sec:wp-lci}`, all in `PaperLib.Geometry.MeasureTheory`):
  - `\label{thm:wp-lci-perimeter-pushforward}`:
    `PaperLib.Geometry.MeasureTheory.perimeter_image_radialStretch_le`.
  - `\label{thm:wp-lci-sobolev-isop}`:
    `ofReal_mul_radialWeightedMeasure_rpow_le_radialWeightedPerimeter`,
    `mul_radialWeightedMeasure_toReal_rpow_le_radialWeightedPerimeter_toReal`.
  - `\label{thm:wp-lci-tail-tightness}`:
    `PaperLib.Geometry.MeasureTheory.mul_radialWeightedMeasure_sdiff_ball_toReal_rpow_le_add`.
  - `\label{prop:wp-lci-const-weight}`:
    `PaperLib.Geometry.MeasureTheory.radialWeightedPerimeter_ball_le_of_const`,
    `isRadialBallIsoperimetric_const_of_ae_lineSection_ordConnected`,
    `PaperLib.Geometry.MeasureTheory.exists_translated_ball_radialWeightedPerimeter_eq_const`.
  - `\label{prop:wp-lci-neg-sq}`:
    `PaperLib.Geometry.MeasureTheory.not_isRadialBallIsoperimetric_neg_sq`.

## References

- G. R. Chambers, *Proof of the Log-Convex Density Conjecture*, J. Eur. Math. Soc. (JEMS)
  **21** (2019), no. 8, 2301–2332, `doi:10.4171/jems/885`.
- D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Springer, Cham, 2013, `doi:10.1007/978-3-319-00227-9`.
- M. Ledoux, *The Concentration of Measure Phenomenon*, Mathematical Surveys and Monographs
  **89**, American Mathematical Society, Providence, RI, 2005, `doi:10.1090/surv/089`.
- F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, Cambridge, 2012, `doi:10.1017/cbo9781139108133`.
-/

public section

noncomputable section

open Set Filter Metric Module MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace symmDiff

namespace PaperLib.Geometry.MeasureTheory

open TauCeti

/-! ### 1. Weighted Perimeter Pushforward, Global Isoperimetric Bound, and Exterior Tightness -/

private def cofactorField (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ℝ → ℝ) (φ : E → E) (x : E) : E := by
  classical
  let n := finrank ℝ E
  let Φ := radialStretchProfile n w
  let t := ‖x‖
  let u := t⁻¹ • x
  let a := (Φ t / t) ^ (n - 1)
  let b := (t / Φ t) * Real.exp (w t - w 0)
  exact if x = 0 then 0 else
    b • φ (radialStretch E w x) + ((a - b) * ⟪u, φ (radialStretch E w x)⟫) • u

section WeightedIsoperimetricAndTightness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma contDiffAt_radialStretch (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (hwm : MonotoneOn w (Ici 0)) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (radialStretch E w) x := by
  have ht : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hΦ : ContDiffAt ℝ 1 (radialStretchProfile (finrank ℝ E) w) ‖x‖ :=
    ((contDiffOn_radialStretchProfile h1 hw hwm).of_le (by norm_num)).contDiffAt
      (Ioi_mem_nhds ht)
  have hn : ContDiffAt ℝ 1 (fun y : E ↦ ‖y‖) x := contDiffAt_norm ℝ hx
  have hdiv : ContDiffAt ℝ 1 (fun y : E ↦
      (radialStretchProfile (finrank ℝ E) w ‖y‖ / ‖y‖) • y) x :=
    ((hΦ.comp x hn).div hn ht.ne').smul contDiffAt_id
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
  exact radialStretch_of_ne_zero w hy

omit [FiniteDimensional ℝ E] in
private lemma cofactorField_of_ne_zero (w : ℝ → ℝ) (φ : E → E) {x : E} (hx : x ≠ 0) :
    cofactorField E w φ x =
      ((‖x‖ / radialStretchProfile (finrank ℝ E) w ‖x‖) * Real.exp (w ‖x‖ - w 0)) •
          φ (radialStretch E w x) +
        (((radialStretchProfile (finrank ℝ E) w ‖x‖ / ‖x‖) ^ (finrank ℝ E - 1) -
            (‖x‖ / radialStretchProfile (finrank ℝ E) w ‖x‖) * Real.exp (w ‖x‖ - w 0)) *
          ⟪‖x‖⁻¹ • x, φ (radialStretch E w x)⟫) • (‖x‖⁻¹ • x) := by
  classical simp [cofactorField, hx]

omit [FiniteDimensional ℝ E] in
private lemma norm_cofactorField_le (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w)
    (hwm : MonotoneOn w (Ici 0)) {φ : E → E} (hφ1 : ∀ y, ‖φ y‖ ≤ 1) {x : E} (hx : x ≠ 0) :
    ‖cofactorField E w φ x‖ ≤ Real.exp (w ‖x‖ - w 0) := by
  let n := finrank ℝ E; let Φ := radialStretchProfile n w; let t := ‖x‖
  let u := t⁻¹ • x; let v := φ (radialStretch E w x)
  let a := (Φ t / t) ^ (n - 1); let b := (t / Φ t) * Real.exp (w t - w 0)
  have ht : 0 < t := norm_pos_iff.mpr hx
  have hΦ_pos : 0 < Φ t := radialStretchProfile_pos h1 hw hwm ht
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hx
  have hw0 : 0 ≤ w t - w 0 := sub_nonneg.mpr (hwm le_rfl ht.le ht.le)
  have ha_le : a ≤ Real.exp (w t - w 0) := by
    have hq : Φ t / t ≤ Real.exp ((w t - w 0) / n) :=
      (div_le_iff₀ ht).mpr (radialStretchProfile_le_mul_exp h1 hw hwm ht.le)
    calc a ≤ (Real.exp ((w t - w 0) / n)) ^ (n - 1) := pow_le_pow_left₀ (by positivity) hq _
      _ = Real.exp (((n - 1 : ℕ) : ℝ) / n * (w t - w 0)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (w t - w 0) := Real.exp_le_exp.mpr <|
          mul_le_of_le_one_left hw0 (div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le n 1)
            (Nat.cast_nonneg _))
  have hb_le : b ≤ Real.exp (w t - w 0) := by
    have hq : t / Φ t ≤ 1 := (div_le_one hΦ_pos).mpr (le_radialStretchProfile h1 hw hwm ht.le)
    simpa [b] using mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le
  have hY : cofactorField E w φ x = a • (⟪u, v⟫ • u) + b • (v - ⟪u, v⟫ • u) := by
    rw [cofactorField_of_ne_zero w φ hx]
    change b • v + ((a - b) * ⟪u, v⟫) • u = _
    module
  have horth : ⟪⟪u, v⟫ • u, v - ⟪u, v⟫ • u⟫ = 0 := by
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, real_inner_comm v u, sub_self, mul_zero]
  have horth2 : ⟪a • (⟪u, v⟫ • u), b • (v - ⟪u, v⟫ • u)⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero]
  have hsq : ‖cofactorField E w φ x‖ ^ 2 ≤ Real.exp (w t - w 0) ^ 2 := by
    have hn1 : ‖a • (⟪u, v⟫ • u)‖ = a * ‖⟪u, v⟫ • u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hn2 : ‖b • (v - ⟪u, v⟫ • u)‖ = b * ‖v - ⟪u, v⟫ • u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [hY, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth2, ← sq, ← sq,
      hn1, hn2, mul_pow, mul_pow]
    have hadd : ‖⟪u, v⟫ • u‖ ^ 2 + ‖v - ⟪u, v⟫ • u‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [sq, sq, ← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
        add_sub_cancel, ← sq]
    calc a ^ 2 * ‖⟪u, v⟫ • u‖ ^ 2 + b ^ 2 * ‖v - ⟪u, v⟫ • u‖ ^ 2
        ≤ Real.exp (w t - w 0) ^ 2 * ‖⟪u, v⟫ • u‖ ^ 2 +
            Real.exp (w t - w 0) ^ 2 * ‖v - ⟪u, v⟫ • u‖ ^ 2 := by gcongr
      _ = Real.exp (w t - w 0) ^ 2 * (‖⟪u, v⟫ • u‖ ^ 2 + ‖v - ⟪u, v⟫ • u‖ ^ 2) := by ring
      _ = Real.exp (w t - w 0) ^ 2 * ‖v‖ ^ 2 := by rw [hadd]
      _ ≤ Real.exp (w t - w 0) ^ 2 * 1 ^ 2 := by
          gcongr; simpa only [Real.norm_eq_abs] using hφ1 (radialStretch E w x)
      _ = Real.exp (w t - w 0) ^ 2 := by ring
  nlinarith [norm_nonneg (cofactorField E w φ x), Real.exp_pos (w t - w 0)]

omit [FiniteDimensional ℝ E] in
private lemma contDiffAt_cofactorField (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (hwm : MonotoneOn w (Ici 0)) {φ : E → E} (hφ : ContDiff ℝ 1 φ) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (cofactorField E w φ) x := by
  have ht : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hΦ : ContDiffAt ℝ 1 (radialStretchProfile (finrank ℝ E) w) ‖x‖ :=
    ((contDiffOn_radialStretchProfile h1 hw hwm).of_le (by norm_num)).contDiffAt (Ioi_mem_nhds ht)
  have hn : ContDiffAt ℝ 1 (fun y : E ↦ ‖y‖) x := contDiffAt_norm ℝ hx
  have hΦn : ContDiffAt ℝ 1 (fun y : E ↦ radialStretchProfile (finrank ℝ E) w ‖y‖) x :=
    hΦ.comp x hn
  have hΦ_ne : radialStretchProfile (finrank ℝ E) w ‖x‖ ≠ 0 :=
    (radialStretchProfile_pos h1 hw.continuous hwm ht).ne'
  have ha : ContDiffAt ℝ 1 (fun y : E ↦
      (radialStretchProfile (finrank ℝ E) w ‖y‖ / ‖y‖) ^ (finrank ℝ E - 1)) x :=
    (hΦn.div hn ht.ne').pow _
  have hb : ContDiffAt ℝ 1 (fun y : E ↦
      (‖y‖ / radialStretchProfile (finrank ℝ E) w ‖y‖) * Real.exp (w ‖y‖ - w 0)) x :=
    (hn.div hΦn hΦ_ne).mul (Real.contDiff_exp.contDiffAt.comp x
      ((hw.contDiffAt.comp x hn).sub contDiffAt_const))
  have hu : ContDiffAt ℝ 1 (fun y : E ↦ ‖y‖⁻¹ • y) x :=
    (hn.inv ht.ne').smul contDiffAt_id
  have hv : ContDiffAt ℝ 1 (fun y : E ↦ φ (radialStretch E w y)) x :=
    hφ.contDiffAt.comp x (contDiffAt_radialStretch h1 hw hwm hx)
  refine ((hb.smul hv).add (((ha.sub hb).mul (hu.inner ℝ hv)).smul hu)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
  exact cofactorField_of_ne_zero w φ hy

private lemma trace_fderiv_cofactorField (hn : 2 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (hwm : MonotoneOn w (Ici 0)) {φ : E → E} (hφ : ContDiff ℝ 1 φ) {x : E} (hx : x ≠ 0) :
    LinearMap.trace ℝ E (fderiv ℝ (cofactorField E w φ) x : E →ₗ[ℝ] E) =
      Real.exp (w ‖x‖ - w 0) *
        LinearMap.trace ℝ E (fderiv ℝ φ (radialStretch E w x) : E →ₗ[ℝ] E) := by
  let n := finrank ℝ E; let Φ := radialStretchProfile n w; let t := ‖x‖
  let u : E := t⁻¹ • x; let v : E := φ (radialStretch E w x)
  have h1 : 1 ≤ n := by omega
  have ht : 0 < t := norm_pos_iff.mpr hx
  have hΦ_pos : 0 < Φ t := radialStretchProfile_pos h1 hw.continuous hwm ht
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hx
  let aF : ℝ → ℝ := fun τ ↦ (Φ τ / τ) ^ (n - 1)
  let bF : ℝ → ℝ := fun τ ↦ (τ / Φ τ) * Real.exp (w τ - w 0)
  let a := aF t; let b := bF t
  have hΦ_d : HasDerivAt Φ (deriv Φ t) t :=
    (hasDerivAt_radialStretchProfile h1 hw.continuous hwm ht).deriv ▸
      hasDerivAt_radialStretchProfile h1 hw.continuous hwm ht
  have ha_d : HasDerivAt aF ((n - 1 : ℝ) / t * (b - a)) t := by
    have hq := hΦ_d.div (hasDerivAt_id t) ht.ne'
    have hpow := hq.pow (n - 1)
    refine hpow.congr_deriv ?_
    simp only [Pi.div_apply, id_eq, Nat.sub_sub, mul_one]
    rw [show n - (1 + 1) = n - 2 from rfl,
      (hasDerivAt_radialStretchProfile h1 hw.continuous hwm ht).deriv, Nat.cast_pred h1]
    have hpow1 : (Φ t / t) ^ (n - 1) = (Φ t / t) * (Φ t / t) ^ (n - 2) := by
      conv_lhs => rhs; rw [show n - 1 = (n - 2) + 1 by omega]
      rw [pow_succ']
    have hpow2 : (t / Φ t) ^ (n - 1) = (t / Φ t) * (t / Φ t) ^ (n - 2) := by
      conv_lhs => rhs; rw [show n - 1 = (n - 2) + 1 by omega]
      rw [pow_succ']
    have hc : (Φ t / t) ^ (n - 2) * (t / Φ t) ^ (n - 2) = 1 := by
      rw [← mul_pow]; simp [ht.ne', hΦ_pos.ne']
    have hterm : (Φ t / t) ^ (n - 2) * (t / Φ t) ^ (n - 1) = t / Φ t := by
      rw [hpow2, mul_comm (t / Φ t), ← mul_assoc, hc, one_mul]
    dsimp only [a, b, aF, bF, Φ]
    have h1_rhs : ((n : ℝ) - 1) * (Φ t / t) ^ (n - 2) *
          (((t / radialStretchProfile n w t) ^ (n - 1) * Real.exp (w t - w 0) * t - Φ t) /
            t ^ 2)
        = ((n : ℝ) - 1) / t *
            (((Φ t / t) ^ (n - 2) * (t / Φ t) ^ (n - 1)) * Real.exp (w t - w 0) -
              (Φ t / t) ^ (n - 2) * (Φ t / t)) := by
      dsimp only [Φ]
      field_simp [ht.ne']
    rw [h1_rhs, hterm, hpow1]
    dsimp only [Φ]
    ring
  have hb_diff : DifferentiableAt ℝ bF t := by
    have hq := (differentiableAt_id).div hΦ_d.differentiableAt hΦ_pos.ne'
    exact hq.mul (Real.differentiable_exp.comp
      ((hw.differentiable one_ne_zero).sub_const _)).differentiableAt
  let b' := deriv bF t
  have hb_d : HasDerivAt bF b' t := hb_diff.hasDerivAt
  have hnorm : HasFDerivAt (fun y : E ↦ ‖y‖) (innerSL ℝ u) x := by
    simpa only [u, t, map_smul] using hasFDerivAt_norm_of_ne hx
  let U : E →L[ℝ] E := t⁻¹ • (ContinuousLinearMap.id ℝ E - (innerSL ℝ u).smulRight u)
  have hu_d : HasFDerivAt (fun y : E ↦ ‖y‖⁻¹ • y) U x := by
    have hd := ((hasFDerivAt_inv ht.ne').comp x hnorm).smul (hasFDerivAt_id x)
    refine hd.congr_fderiv ?_
    ext z
    simp only [U, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.smulRight_apply, sub_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, Function.comp_apply, id_eq, smul_eq_mul]
    conv_lhs =>
      rhs; rhs
      rw [show x = t • u by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]]
    change t⁻¹ • z + (⟪u, z⟫ * -(t ^ 2)⁻¹) • (t • u) = t⁻¹ • (z - ⟪u, z⟫ • u)
    rw [smul_smul, smul_sub, smul_smul (t⁻¹) (⟪u, z⟫) u, sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp [ht.ne']
  let DT := radialStretchFDeriv E w x
  let Dφ := fderiv ℝ φ (radialStretch E w x)
  have hv_d : HasFDerivAt (fun y : E ↦ φ (radialStretch E w y)) (Dφ.comp DT) x :=
    (hφ.differentiable one_ne_zero _).hasFDerivAt.comp x
      (hasFDerivAt_radialStretch h1 hw.continuous hwm hx)
  let a' := (n - 1 : ℝ) / t * (b - a)
  have hb_norm : HasFDerivAt (fun y : E ↦ bF ‖y‖) (b' • innerSL ℝ u) x :=
    hb_d.comp_hasFDerivAt x hnorm
  have ha_norm : HasFDerivAt (fun y : E ↦ aF ‖y‖) (a' • innerSL ℝ u) x :=
    ha_d.comp_hasFDerivAt x hnorm
  have hY_raw := (hb_norm.smul hv_d).add
    (((ha_norm.sub hb_norm).mul (hu_d.inner ℝ hv_d)).smul hu_d)
  have hev : (fun y : E ↦ bF ‖y‖ • φ (radialStretch E w y) +
      ((aF ‖y‖ - bF ‖y‖) * ⟪‖y‖⁻¹ • y, φ (radialStretch E w y)⟫) • (‖y‖⁻¹ • y)) =ᶠ[𝓝 x]
      cofactorField E w φ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact (cofactorField_of_ne_zero w φ hy).symm
  have hY_d := hY_raw.congr_of_eventuallyEq hev.symm
  rw [hY_d.fderiv]
  let i0 : Fin n := ⟨0, h1⟩
  have h_orth : Orthonormal ℝ (({i0} : Set (Fin n)).domRestrict fun _ ↦ u) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi0 : i = i0 := by simpa using hi
    have hj0 : j = i0 := by simpa using hj
    subst hi0 hj0; simp [hu]
  obtain ⟨bonb, hbonb0⟩ := h_orth.exists_orthonormalBasis_extension_of_card_eq
    (Fintype.card_fin _).symm
  have hbi0 : bonb i0 = u := hbonb0 i0 (mem_singleton i0)
  rw [LinearMap.trace_eq_sum_inner _ bonb, LinearMap.trace_eq_sum_inner _ bonb, Finset.mul_sum]
  trans ∑ i : Fin n,
      (Real.exp (w t - w 0) * ⟪bonb i, (Dφ : E →ₗ[ℝ] E) (bonb i)⟫ +
        if i = i0 then a' * ⟪u, v⟫ else (a - b) / t * ⟪u, v⟫)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hDTi : (DT : E →ₗ[ℝ] E) (bonb i) =
        (if i = i0 then deriv Φ t else Φ t / t) • bonb i := by
      simp only [ContinuousLinearMap.coe_coe, DT, radialStretchFDeriv_apply]
      change deriv Φ t • (⟪u, bonb i⟫ • u) + (Φ t / t) • (bonb i - ⟪u, bonb i⟫ • u) = _
      by_cases hi : i = i0
      · subst hi
        have h1u : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
        rw [hbi0, h1u, one_smul, sub_self, smul_zero, add_zero]; simp
      · have hinner : ⟪u, bonb i⟫ = 0 := by
          rw [← hbi0]; exact bonb.orthonormal.inner_eq_zero (Ne.symm hi)
        rw [hinner, zero_smul, smul_zero, zero_add, sub_zero]; simp [hi]
    have hUi : U (bonb i) = if i = i0 then 0 else t⁻¹ • bonb i := by
      dsimp only [U]
      simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      by_cases hi : i = i0
      · subst hi
        have h1u : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
        rw [hbi0, h1u, one_smul, sub_self, smul_zero]; simp
      · have hinner : ⟪u, bonb i⟫ = 0 := by
          rw [← hbi0]; exact bonb.orthonormal.inner_eq_zero (Ne.symm hi)
        rw [hinner, zero_smul, sub_zero]; simp [hi]
    simp only [ContinuousLinearMap.coe_coe, add_apply, smul_apply, sub_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, innerSL_apply_apply,
      Pi.sub_apply, Pi.mul_apply,
      show (DT (bonb i) : E) = (DT : E →ₗ[ℝ] E) (bonb i) from rfl, hDTi, hUi]
    change ⟪bonb i, _⟫ = _
    by_cases hi : i = i0
    · subst hi
      have h1u : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
      have hux : t⁻¹ * ⟪u, x⟫ = 1 := by rw [← real_inner_smul_right, h1u]
      simp only [hbi0, ↓reduceIte, h1u, smul_zero, zero_add, inner_add_right,
        inner_smul_right, map_smul, smul_eq_mul]
      have hprod : bF t * deriv Φ t + (aF t - bF t) * deriv Φ t = Real.exp (w t - w 0) := by
        rw [(hasDerivAt_radialStretchProfile h1 hw.continuous hwm ht).deriv]
        have hpow : (t / Φ t) ^ (n - 1) * (Φ t / t) ^ (n - 1) = 1 := by
          rw [← mul_pow]; simp [ht.ne', hΦ_pos.ne']
        dsimp [aF, bF]
        calc t / Φ t * Real.exp (w t - w 0) * ((t / Φ t) ^ (n - 1) * Real.exp (w t - w 0)) +
              ((Φ t / t) ^ (n - 1) - t / Φ t * Real.exp (w t - w 0)) *
                ((t / Φ t) ^ (n - 1) * Real.exp (w t - w 0))
            = ((Φ t / t) ^ (n - 1) * (t / Φ t) ^ (n - 1)) * Real.exp (w t - w 0) := by ring
          _ = Real.exp (w t - w 0) := by rw [mul_comm ((Φ t / t) ^ _), hpow, one_mul]
      change bF t * (deriv Φ t * ⟪u, Dφ u⟫) + b' * 1 * ⟪u, v⟫ +
          ((aF t - bF t) * (deriv Φ t * ⟪u, Dφ u⟫ + ⟪(0 : E), v⟫) + ⟪u, v⟫ * (a' * 1 - b' * 1)) *
            (t⁻¹ * ⟪u, x⟫) = Real.exp (w t - w 0) * ⟪u, Dφ u⟫ + a' * ⟪u, v⟫
      rw [inner_zero_left, add_zero, hux]
      have hLHS : bF t * (deriv Φ t * ⟪u, Dφ u⟫) + b' * 1 * ⟪u, v⟫ +
          ((aF t - bF t) * (deriv Φ t * ⟪u, Dφ u⟫) + ⟪u, v⟫ * (a' * 1 - b' * 1)) * 1 =
          (bF t * deriv Φ t + (aF t - bF t) * deriv Φ t) * ⟪u, Dφ u⟫ + a' * ⟪u, v⟫ := by ring
      rw [hLHS, hprod]
    · have hinner : ⟪u, bonb i⟫ = 0 := by
        rw [← hbi0]; exact bonb.orthonormal.inner_eq_zero (Ne.symm hi)
      have h1b : ⟪bonb i, bonb i⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, bonb.orthonormal.1 i, one_pow]
      have hbx : ⟪bonb i, x⟫ = 0 := by
        rw [show x = t • u by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul],
          real_inner_smul_right, real_inner_comm, hinner, mul_zero]
      simp only [hi, ↓reduceIte, hinner, inner_add_right, inner_smul_right, map_smul,
        smul_eq_mul, h1b, mul_one, hbx, mul_zero]
      have hprod : bF t * (Φ t / t) = Real.exp (w t - w 0) := by
        dsimp [bF]; field_simp [ht.ne', hΦ_pos.ne']
      change bF t * (Φ t / t * ⟪bonb i, Dφ (bonb i)⟫) + 0 * ⟪bonb i, v⟫ +
        ((aF t - bF t) * ⟪u, v⟫ * t⁻¹ + 0) = _
      rw [zero_mul, add_zero, add_zero, ← mul_assoc, hprod, div_eq_mul_inv]
      dsimp only [a, b]; ring
  · rw [Finset.sum_add_distrib, add_eq_left,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have hrest : ∑ i ∈ Finset.univ.erase i0,
        (if i = i0 then a' * ⟪u, v⟫ else (a - b) / t * ⟪u, v⟫) =
        ((n - 1 : ℕ) : ℝ) * ((a - b) / t * ⟪u, v⟫) := by
      have hcongr : ∀ i ∈ Finset.univ.erase i0,
          (if i = i0 then a' * ⟪u, v⟫ else (a - b) / t * ⟪u, v⟫) = (a - b) / t * ⟪u, v⟫ :=
        fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hi).1
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ i0), Finset.card_fin, nsmul_eq_mul]
    rw [show (if i0 = i0 then a' * ⟪u, v⟫ else (a - b) / t * ⟪u, v⟫) = a' * ⟪u, v⟫ from
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      hrest, Nat.cast_pred h1]
    dsimp only [a']
    field_simp [ht.ne']
    ring

variable [MeasurableSpace E] [BorelSpace E]

/-- **Weighted-to-Euclidean perimeter pushforward under the radial stretch map.** -/
theorem perimeter_image_radialStretch_le (hn : 2 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (hwm : MonotoneOn w (Ici 0)) {s : Set E} (hs : MeasurableSet s) :
    perimeter volume (⊤ : Opens E) (radialStretch E w '' s) ≤
      ENNReal.ofReal (Real.exp (-w 0)) * radialWeightedPerimeter w (⊤ : Opens E) s := by
  have h1 : 1 ≤ finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos h1
  rcases eq_or_ne (radialWeightedPerimeter w (⊤ : Opens E) s) ⊤ with htop | hP
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']; exact le_top
  have hs_lfp : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s :=
    hasLocallyFinitePerimeterOn_of_radialWeightedPerimeter_ne_top hP
  let T := radialStretch E w
  let e := homeomorphRadialStretch h1 hw.continuous hwm
  have hs_im : MeasurableSet (T '' s) :=
    e.isOpenEmbedding.measurableEmbedding.measurableSet_image.mpr hs
  have hs0 : MeasurableSet (s \ {0}) := hs.diff (measurableSet_singleton 0)
  have hs_ae : s =ᵐ[volume] s \ {0} :=
    ae_eq_set.mpr ⟨measure_mono_null (fun _ h ↦ by by_contra h'; exact h.2 ⟨h.1, h'⟩)
      (measure_singleton (0 : E)), by simp⟩
  have him_eq : T '' s =ᵐ[volume] T '' (s \ {0}) := by
    by_cases h0 : (0 : E) ∈ s
    · have huniv : T '' s = insert 0 (T '' (s \ {0})) := by
        ext y; simp only [mem_image, mem_insert_iff, Set.mem_sdiff, mem_singleton_iff]
        refine ⟨fun ⟨x, hxs, hxy⟩ ↦ ?_, ?_⟩
        · by_cases hx0 : x = 0
          · subst hx0; left; simpa [T] using hxy.symm
          · right; exact ⟨x, ⟨hxs, hx0⟩, hxy⟩
        · rintro (rfl | ⟨x, ⟨hxs, _⟩, hxy⟩)
          · exact ⟨0, h0, radialStretch_zero w⟩
          · exact ⟨x, hxs, hxy⟩
      rw [huniv, insert_eq, union_comm]
      exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 (measure_singleton (0 : E)))
    · rw [Set.sdiff_singleton_eq_self h0]
  rw [← weightedPerimeter_one_eq_perimeter (by simpa using hs_im.nullMeasurableSet),
    show (1 : E → ℝ≥0∞) = fun _ ↦ ENNReal.ofReal (1 : ℝ) from
      funext fun _ ↦ ENNReal.ofReal_one.symm,
    weightedPerimeter_eq_iSup_div_of_contDiffOn contDiffOn_const (fun _ _ ↦ zero_lt_one)
      (by simpa using hs_im.nullMeasurableSet)]
  simp only [one_smul, iSup_le_iff]
  intro φ hφ hc _ hφ1
  refine ENNReal.ofReal_le_of_le_toReal ?_
  let divφ : E → ℝ := fun y ↦ LinearMap.trace ℝ E (fderiv ℝ φ y : E →ₗ[ℝ] E)
  have h_cov : ∫ y in T '' s, divφ y =
      ∫ x in s, Real.exp (w ‖x‖ - w 0) * divφ (T x) := by
    rw [setIntegral_congr_set him_eq]
    have hf' : ∀ x ∈ s \ {0}, HasFDerivWithinAt T (fderiv ℝ T x) (s \ {0}) x :=
      fun x hx ↦ (hasFDerivAt_radialStretch h1 hw.continuous hwm
        hx.2).hasFDerivWithinAt.congr_fderiv
        (hasFDerivAt_radialStretch h1 hw.continuous hwm hx.2).fderiv.symm
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs0 hf'
      (radialStretch_injective h1 hw.continuous hwm).injOn, setIntegral_congr_set hs_ae]
    refine setIntegral_congr_fun hs0 fun x hx ↦ ?_
    change |(fderiv ℝ (radialStretch E w) x : E →ₗ[ℝ] E).det| • divφ (T x) = _
    rw [det_fderiv_radialStretch h1 hw.continuous hwm hx.2,
      abs_of_pos (Real.exp_pos _), smul_eq_mul]
  let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  have hε_pos (k : ℕ) : 0 < ε k := by positivity
  have hε_le (k : ℕ) : ε k ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let χ : ℕ → E → ℝ := fun k x ↦ Real.smoothTransition (‖x‖ / ε k - 1)
  let Y := cofactorField E w φ
  let X : ℕ → E → E := fun k x ↦ χ k x • Y x
  have hK : IsCompact (e ⁻¹' tsupport φ) := e.isClosedEmbedding.isCompact_preimage hc
  have hX_diff (k : ℕ) : ContDiff ℝ 1 (X k) := contDiff_iff_contDiffAt.2 fun x ↦ by
    by_cases hx : ‖x‖ < ε k
    · have h0 : X k =ᶠ[𝓝 x] 0 := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
        have hy_le : ‖y‖ / ε k - 1 ≤ 0 :=
          sub_nonpos.mpr ((div_le_one (hε_pos k)).mpr (mem_ball_zero_iff.mp hy).le)
        simp [X, χ, Real.smoothTransition.zero_of_nonpos hy_le]
      exact contDiffAt_const.congr_of_eventuallyEq h0
    · have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le (hε_pos k) (not_lt.mp hx)).ne'
      have hχ : ContDiffAt ℝ 1 (χ k) x := Real.smoothTransition.contDiff.contDiffAt.comp x
        (((contDiffAt_norm ℝ hx0).div_const _).sub contDiffAt_const)
      exact hχ.smul (contDiffAt_cofactorField h1 hw hwm hφ hx0)
  have hX_supp (k : ℕ) : HasCompactSupport (X k) :=
    HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ by
      by_contra hnx
      have hφ0 : φ (T x) = 0 := image_eq_zero_of_notMem_tsupport hnx
      have hY0 : Y x = 0 := by
        rcases eq_or_ne x 0 with rfl | hx0
        · classical simp [Y, cofactorField]
        · simp [Y, cofactorField_of_ne_zero w φ hx0, show radialStretch E w x = T x from rfl, hφ0]
      exact hx (by simp [X, hY0])
  have h_exp_int : IntegrableOn (fun y ↦ Real.exp (w ‖y‖))
      (reducedBoundary volume ⊤ s) μHE[finrank ℝ E - 1] := by
    refine ⟨(Real.continuous_exp.comp
      (hw.continuous.comp continuous_norm)).aestronglyMeasurable, ?_⟩
    have hl := radialWeightedPerimeter_of_hasLocallyFinitePerimeterOn hs_lfp ▸ hP.lt_top
    simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _),
      radialExpWeight_def] using hl
  have hbound (k : ℕ) : ∫ x in s, LinearMap.trace ℝ E (fderiv ℝ (X k) x : E →ₗ[ℝ] E) ≤
      (ENNReal.ofReal (Real.exp (-w 0)) * radialWeightedPerimeter w ⊤ s).toReal := by
    rw [hs_lfp.integral_trace_fderiv_eq_integral_inner_outerNormal (hX_diff k) (hX_supp k)
      (subset_univ _)]
    have h_dom : IntegrableOn (fun y ↦ Real.exp (-w 0) * Real.exp (w ‖y‖))
        (reducedBoundary volume ⊤ s) μHE[finrank ℝ E - 1] := h_exp_int.const_mul _
    have h_meas : AEStronglyMeasurable (fun y ↦ ⟪X k y, outerNormal volume ⊤ s y⟫)
        (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume ⊤ s)) := by
      refine ((continuous_inner.measurable.comp
        ((hX_diff k).continuous.measurable.prodMk
          (measurable_outerNormalBorel (μ := volume) (Ω := ⊤) (s := s)))).aestronglyMeasurable
          ).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with y hy
      dsimp only [Function.comp_apply]
      rw [outerNormalBorel_of_mem hy]
    have hle_pt : ∀ y ∈ reducedBoundary volume ⊤ s,
        ‖⟪X k y, outerNormal volume ⊤ s y⟫‖ ≤ Real.exp (-w 0) * Real.exp (w ‖y‖) := fun y hy ↦ by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_outerNormal hy, mul_one]
      rcases eq_or_ne y 0 with rfl | hy0
      · have hX0 : X k 0 = 0 := by
          classical simp [X, Y, cofactorField]
        rw [hX0, norm_zero]; positivity
      · rw [show X k y = χ k y • Y y from rfl, norm_smul, Real.norm_eq_abs]
        calc |χ k y| * ‖Y y‖ ≤ 1 * Real.exp (w ‖y‖ - w 0) :=
              mul_le_mul (Real.smoothTransition.abs_le_one _)
                (norm_cofactorField_le h1 hw.continuous hwm hφ1 hy0) (norm_nonneg _) zero_le_one
          _ = Real.exp (-w 0) * Real.exp (w ‖y‖) := by rw [one_mul, sub_eq_add_neg, Real.exp_add,
              mul_comm]
    have hX_int : IntegrableOn (fun y ↦ ⟪X k y, outerNormal volume ⊤ s y⟫)
        (reducedBoundary volume ⊤ s) μHE[finrank ℝ E - 1] :=
      h_dom.mono' h_meas (by
        filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with y hy
        exact hle_pt y hy)
    calc ∫ y in reducedBoundary volume ⊤ s, ⟪X k y, outerNormal volume ⊤ s y⟫ ∂μHE[finrank ℝ E - 1]
        ≤ ∫ y in reducedBoundary volume ⊤ s,
            Real.exp (-w 0) * Real.exp (w ‖y‖) ∂μHE[finrank ℝ E - 1] :=
          setIntegral_mono_on hX_int h_dom measurableSet_reducedBoundary_measurability fun y hy ↦
            (le_abs_self _).trans (hle_pt y hy)
      _ = Real.exp (-w 0) * ∫ y in reducedBoundary volume ⊤ s,
            Real.exp (w ‖y‖) ∂μHE[finrank ℝ E - 1] := integral_const_mul _ _
      _ = (ENNReal.ofReal (Real.exp (-w 0)) * radialWeightedPerimeter w ⊤ s).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
            radialWeightedPerimeter_of_hasLocallyFinitePerimeterOn hs_lfp]
          simp_rw [radialExpWeight_def]
          congr 1
          exact integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
            (Real.continuous_exp.comp (hw.continuous.comp continuous_norm)).aestronglyMeasurable
  let g : E → ℝ := fun x ↦ Real.exp (w ‖x‖ - w 0) * divφ (T x)
  have hg_cont : Continuous g := by
    have heq : divφ = fun y ↦ traceCLM ℝ E (fderiv ℝ φ y) :=
      funext fun y ↦ (traceCLM_apply _).symm
    have hdivφ : Continuous divφ :=
      heq ▸ (traceCLM ℝ E).continuous.comp (hφ.continuous_fderiv one_ne_zero)
    exact (Real.continuous_exp.comp ((hw.continuous.comp continuous_norm).sub continuous_const)).mul
      (hdivφ.comp (continuous_radialStretch h1 hw.continuous))
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ by
      by_contra hnx
      have h0 : φ =ᶠ[𝓝 (T x)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnx
      exact hx (by simp [g, divφ, h0.fderiv_eq])
  have hg_int : IntegrableOn g s := (hg_cont.integrable_of_hasCompactSupport hg_supp).integrableOn
  obtain ⟨M, hM⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let C : ℝ := finrank ℝ E * M * Real.exp (w 2 - w 0)
  let err : ℕ → E → ℝ := fun k x ↦
    LinearMap.trace ℝ E (fderiv ℝ (X k) x : E →ₗ[ℝ] E) - χ k x * g x
  have herr_bound (k : ℕ) (x : E) :
      ‖err k x‖ ≤ (closedBall (0 : E) (2 * ε k)).indicator (fun _ ↦ C / ε k) x := by
    by_cases hx0 : ‖x‖ < ε k
    · have h0 : X k =ᶠ[𝓝 x] 0 := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx0)] with y hy
        simp [X, χ, Real.smoothTransition.zero_of_nonpos
          (sub_nonpos.mpr ((div_le_one (hε_pos k)).mpr (mem_ball_zero_iff.mp hy).le))]
      have hχ0 : χ k x = 0 := Real.smoothTransition.zero_of_nonpos
        (sub_nonpos.mpr ((div_le_one (hε_pos k)).mpr hx0.le))
      have hfd0 : fderiv ℝ (0 : E → E) x = 0 := (hasFDerivAt_const (0 : E) x).fderiv
      simp only [err, h0.fderiv_eq, hfd0, hχ0, zero_mul, sub_zero,
        ContinuousLinearMap.toLinearMap_zero, map_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _
    · by_cases hx2 : 2 * ε k < ‖x‖
      · have hxne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [hε_pos k])
        have hχ1 : χ k =ᶠ[𝓝 x] 1 := by
          have hmem : {y : E | 2 * ε k < ‖y‖} ∈ 𝓝 x :=
            (isOpen_lt continuous_const continuous_norm).mem_nhds hx2
          filter_upwards [hmem] with y hy
          exact Real.smoothTransition.one_of_one_le (by
            rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ (hε_pos k)]
            exact hy.le)
        have hX_eq : X k =ᶠ[𝓝 x] Y := hχ1.mono fun y hy ↦ by simp [X, hy]
        have hχx : χ k x = 1 := hχ1.eq_of_nhds
        simp only [err, hX_eq.fderiv_eq, hχx, one_mul]
        dsimp only [Y, g, divφ]
        rw [trace_fderiv_cofactorField hn hw hwm hφ hxne, sub_self, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _
      · have hxne : x ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le (hε_pos k) (not_lt.mp hx0)).ne'
        have hx_le2 : ‖x‖ ≤ 2 := (not_lt.mp hx2).trans (by linarith [hε_le k])
        have hχ_at : HasFDerivAt (χ k)
            ((deriv Real.smoothTransition (‖x‖ / ε k - 1) / ε k) •
              innerSL ℝ (‖x‖⁻¹ • x)) x := by
          have hn_at : HasFDerivAt (fun y : E ↦ ‖y‖) (innerSL ℝ (‖x‖⁻¹ • x)) x := by
            simpa only [map_smul] using hasFDerivAt_norm_of_ne hxne
          have hsub : HasFDerivAt (fun y : E ↦ ‖y‖ / ε k - 1)
              ((1 / ε k) • innerSL ℝ (‖x‖⁻¹ • x)) x :=
            (((hasDerivAt_id ‖x‖).div_const (ε k)).sub_const 1).comp_hasFDerivAt x hn_at
          have hst := (Real.smoothTransition.contDiff.differentiable one_ne_zero
            (‖x‖ / ε k - 1)).hasDerivAt
          rw [show (deriv Real.smoothTransition (‖x‖ / ε k - 1) / ε k) • innerSL ℝ (‖x‖⁻¹ • x) =
              deriv Real.smoothTransition (‖x‖ / ε k - 1) •
                ((1 / ε k) • innerSL ℝ (‖x‖⁻¹ • x)) by
            ext z; simp only [smul_apply, smul_eq_mul]; ring]
          exact hst.comp_hasFDerivAt x hsub
        have hY_at : HasFDerivAt Y (fderiv ℝ Y x) x :=
          ((contDiffAt_cofactorField h1 hw hwm hφ hxne).differentiableAt one_ne_zero).hasFDerivAt
        have hX_at : HasFDerivAt (X k)
            (χ k x • fderiv ℝ Y x +
              ((deriv Real.smoothTransition (‖x‖ / ε k - 1) / ε k) •
                innerSL ℝ (‖x‖⁻¹ • x)).smulRight (Y x)) x := hχ_at.smul hY_at
        have herr_eq : err k x = LinearMap.trace ℝ E
            ((fderiv ℝ (χ k) x).smulRight (Y x) : E →ₗ[ℝ] E) := by
          dsimp only [err]
          rw [hX_at.fderiv, ContinuousLinearMap.toLinearMap_add,
            ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, smul_eq_mul,
            trace_fderiv_cofactorField hn hw hwm hφ hxne, ← hχ_at.fderiv]
          ring
        have hmem_cb : x ∈ closedBall (0 : E) (2 * ε k) :=
          mem_closedBall_zero_iff.mpr (not_lt.mp hx2)
        rw [Set.indicator_of_mem hmem_cb, herr_eq]
        let b := stdOrthonormalBasis ℝ E
        rw [LinearMap.trace_eq_sum_inner _ b]
        calc ‖∑ i : Fin (finrank ℝ E), ⟪b i, (fderiv ℝ (χ k) x).smulRight (Y x) (b i)⟫‖
            ≤ ∑ i : Fin (finrank ℝ E), ‖⟪b i, fderiv ℝ (χ k) x (b i) • Y x⟫‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin (finrank ℝ E), (M / ε k) * Real.exp (w 2 - w 0) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              calc ‖⟪b i, fderiv ℝ (χ k) x (b i) • Y x⟫‖
                  ≤ ‖b i‖ * ‖fderiv ℝ (χ k) x (b i) • Y x‖ := norm_inner_le_norm _ _
                _ = 1 * (‖fderiv ℝ (χ k) x (b i)‖ * ‖Y x‖) := by
                    rw [b.orthonormal.1 i, norm_smul, Real.norm_eq_abs]
                _ ≤ (M / ε k) * Real.exp (w 2 - w 0) := by
                    rw [one_mul, hχ_at.fderiv]
                    refine mul_le_mul ?_
                      ((norm_cofactorField_le h1 hw.continuous hwm hφ1 hxne).trans
                        (Real.exp_le_exp.mpr (sub_le_sub_right (hwm (norm_nonneg x)
                          (by norm_num) hx_le2) _)))
                      (norm_nonneg _) (by positivity)
                    simp only [smul_apply, smul_eq_mul, Real.norm_eq_abs,
                      abs_mul, abs_div, abs_of_pos (hε_pos k), innerSL_apply_apply]
                    calc |deriv Real.smoothTransition (‖x‖ / ε k - 1)| / ε k *
                          |⟪‖x‖⁻¹ • x, b i⟫|
                        ≤ (M / ε k) * 1 := by
                          refine mul_le_mul (div_le_div_of_nonneg_right (hM _) (hε_pos k).le)
                            ((abs_real_inner_le_norm _ _).trans_eq (by
                              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
                                inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxne), b.orthonormal.1 i,
                                mul_one]))
                            (abs_nonneg _) (by positivity)
                      _ = M / ε k := mul_one _
          _ = C / ε k := by simp [C]; ring
  have hind_int (k : ℕ) :
      Integrable ((closedBall (0 : E) (2 * ε k)).indicator (fun _ ↦ C / ε k)) volume :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
      (integrableOn_const (C := C / ε k) measure_closedBall_lt_top.ne)
  have herr_int (k : ℕ) : IntegrableOn (err k) s := by
    have heqX : (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ (X k) x : E →ₗ[ℝ] E)) =
        fun x ↦ traceCLM ℝ E (fderiv ℝ (X k) x) := funext fun x ↦ (traceCLM_apply _).symm
    have hX_cont : Continuous fun x ↦ traceCLM ℝ E (fderiv ℝ (X k) x) :=
      (traceCLM ℝ E).continuous.comp ((hX_diff k).continuous_fderiv one_ne_zero)
    have hX_meas : AEStronglyMeasurable
        (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ (X k) x : E →ₗ[ℝ] E)) (volume.restrict s) :=
      (heqX ▸ hX_cont).aestronglyMeasurable
    have hχ_meas : AEStronglyMeasurable (χ k) (volume.restrict s) :=
      (Real.smoothTransition.continuous.comp
        ((continuous_norm.div_const _).sub continuous_const)).aestronglyMeasurable
    exact (hind_int k).integrableOn.mono' (hX_meas.sub (hχ_meas.mul hg_cont.aestronglyMeasurable))
      (Eventually.of_forall (herr_bound k))
  have hmain_int (k : ℕ) : IntegrableOn (fun x ↦ χ k x * g x) s :=
    hg_int.bdd_mul (Real.smoothTransition.continuous.comp
      ((continuous_norm.div_const _).sub continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using
        Real.smoothTransition.abs_le_one _)
  have h_lim_main : Tendsto (fun k : ℕ ↦ ∫ x in s, χ k x * g x) atTop (𝓝 (∫ x in s, g x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
      (fun k ↦ (hmain_int k).aestronglyMeasurable) hg_int.norm
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.abs_le_one _)) ?_
    have hae_ne : ∀ᵐ x ∂(volume.restrict s), x ≠ 0 :=
      (ae_restrict_iff' hs).mpr (ae_iff.mpr (measure_mono_null
        (fun _ hx ↦ by dsimp at hx; push Not at hx; exact hx.2) (measure_singleton (0 : E))))
    filter_upwards [hae_ne] with x hx0
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ‖x‖)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlt : 2 * ε k < ‖x‖ := by
      have hkN : 2 / ‖x‖ < (k : ℝ) + 2 := lt_of_lt_of_le hN
        (by exact_mod_cast (Nat.le_add_right _ _).trans (Nat.add_le_add_right hk 2))
      rw [show 2 * ε k = 2 / ((k : ℝ) + 2) by ring]
      exact (div_lt_iff₀ hk_pos).mpr (by rwa [div_lt_iff₀ hnx, mul_comm] at hkN)
    have hχ1 : χ k x = 1 := Real.smoothTransition.one_of_one_le (by
      rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ (hε_pos k)]
      exact hlt.le)
    simp [hχ1]
  have h_lim_err : Tendsto (fun k : ℕ ↦ ∫ x in s, err k x) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (g := fun k : ℕ ↦
          (C * 2 ^ finrank ℝ E * volume.real (ball (0 : E) 1)) * (ε k) ^ (finrank ℝ E - 1))
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_)
    · calc ‖∫ x in s, err k x‖ ≤ ∫ x in s, ‖err k x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in s, (closedBall (0 : E) (2 * ε k)).indicator (fun _ ↦ C / ε k) x :=
            integral_mono (herr_int k).norm (hind_int k).integrableOn (herr_bound k)
        _ ≤ ∫ x, (closedBall (0 : E) (2 * ε k)).indicator (fun _ ↦ C / ε k) x :=
            setIntegral_le_integral (hind_int k) (Eventually.of_forall fun _ ↦
              Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
        _ = (C / ε k) * volume.real (closedBall (0 : E) (2 * ε k)) := by
            rw [integral_indicator isClosed_closedBall.measurableSet, setIntegral_const,
              smul_eq_mul, mul_comm]
        _ = (C * 2 ^ finrank ℝ E * volume.real (ball (0 : E) 1)) * (ε k) ^ (finrank ℝ E - 1) := by
            rw [measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball,
              Measure.addHaar_ball volume 0 (by positivity), ENNReal.toReal_mul,
              ENNReal.toReal_ofReal (by positivity), mul_pow]
            have hpow : (ε k) ^ finrank ℝ E = ε k * (ε k) ^ (finrank ℝ E - 1) := by
              conv_lhs => rhs; rw [show finrank ℝ E = (finrank ℝ E - 1) + 1 by omega]
              rw [pow_succ']
            rw [hpow]; simp only [measureReal_def]; field_simp [(hε_pos k).ne']
    · have htend0 : Tendsto ε atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      have hpow0 : Tendsto (fun k ↦ (ε k) ^ (finrank ℝ E - 1)) atTop (𝓝 0) := by
        simpa [zero_pow (by omega : finrank ℝ E - 1 ≠ 0)] using htend0.pow (finrank ℝ E - 1)
      simpa using hpow0.const_mul (C * 2 ^ finrank ℝ E * volume.real (ball (0 : E) 1))
  have h_lim_tot :
      Tendsto (fun k : ℕ ↦ ∫ x in s, LinearMap.trace ℝ E (fderiv ℝ (X k) x : E →ₗ[ℝ] E))
        atTop (𝓝 (∫ x in s, g x)) := by
    have heq : (fun k : ℕ ↦ ∫ x in s, LinearMap.trace ℝ E (fderiv ℝ (X k) x : E →ₗ[ℝ] E)) =
        fun k : ℕ ↦ (∫ x in s, χ k x * g x) + ∫ x in s, err k x := funext fun k ↦ by
      rw [← integral_add (hmain_int k) (herr_int k)]
      exact setIntegral_congr_fun hs fun x _ ↦ by simp [err]
    rw [heq]
    simpa using h_lim_main.add h_lim_err
  rw [h_cov]
  exact le_of_tendsto h_lim_tot (Eventually.of_forall hbound)

/-- **Global weighted Sobolev–isoperimetric inequality** (extended-real form). -/
theorem ofReal_mul_radialWeightedMeasure_rpow_le_radialWeightedPerimeter (hn : 2 ≤ finrank ℝ E)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (hwm : MonotoneOn w (Ici 0))
    {s : Set E} (hs : MeasurableSet s) :
    ENNReal.ofReal (finrank ℝ E * volume.real (ball (0 : E) 1) ^ ((finrank ℝ E : ℝ)⁻¹) *
        Real.exp (w 0 / finrank ℝ E) *
        (radialWeightedMeasure w s).toReal ^ (((finrank ℝ E : ℝ) - 1) / finrank ℝ E)) ≤
      radialWeightedPerimeter w (⊤ : Opens E) s := by
  have h1 : 1 ≤ finrank ℝ E := by omega
  have hne : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp_ne : (((finrank ℝ E : ℝ) - 1) / finrank ℝ E) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (by omega : finrank ℝ E ≠ 1))) hne
  rcases eq_or_ne (radialWeightedMeasure w s) 0 with h0 | hne0
  · rw [h0, ENNReal.toReal_zero, Real.zero_rpow hexp_ne, mul_zero, ENNReal.ofReal_zero]
    exact zero_le
  rcases eq_or_ne (radialWeightedMeasure w s) ⊤ with htop | hfin
  · rw [htop, ENNReal.toReal_top, Real.zero_rpow hexp_ne, mul_zero, ENNReal.ofReal_zero]
    exact zero_le
  let T := radialStretch E w
  let e := homeomorphRadialStretch h1 hw.continuous hwm
  have hs_im : MeasurableSet (T '' s) :=
    e.isOpenEmbedding.measurableEmbedding.measurableSet_image.mpr hs
  have hvol : volume (T '' s) = ENNReal.ofReal (Real.exp (-w 0)) * radialWeightedMeasure w s :=
    volume_image_radialStretch h1 hw.continuous hwm hs
  have hvol_ne0 : volume (T '' s) ≠ 0 :=
    hvol ▸ mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hne0
  have hvol_fin : volume (T '' s) ≠ ⊤ := hvol ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hiso :=
    hs_im.nullMeasurableSet.ofReal_mul_volume_real_rpow_mul_le_perimeter hvol_fin hvol_ne0
  have hper := hiso.trans (perimeter_image_radialStretch_le hn hw hwm hs)
  have hmul := mul_le_mul_right hper (ENNReal.ofReal (Real.exp (w 0)))
  have hR : ENNReal.ofReal (Real.exp (w 0)) *
      (ENNReal.ofReal (Real.exp (-w 0)) * radialWeightedPerimeter w ⊤ s) =
      radialWeightedPerimeter w ⊤ s := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one, one_mul]
  rw [hR, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hmul
  refine le_trans ?_ hmul
  refine ENNReal.ofReal_le_ofReal ?_
  have hvr : volume.real (T '' s) = Real.exp (-w 0) * (radialWeightedMeasure w s).toReal := by
    rw [measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hexp_eq : 1 - (finrank ℝ E : ℝ)⁻¹ = ((finrank ℝ E : ℝ) - 1) / finrank ℝ E := by
    field_simp [hne]
  have h_exp :
      Real.exp (w 0 / finrank ℝ E) = Real.exp (w 0) * Real.exp (w 0 / finrank ℝ E - w 0) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hvr, hexp_eq, Real.mul_rpow (Real.exp_pos _).le ENNReal.toReal_nonneg,
    ← Real.exp_mul, show -(w 0) * (((finrank ℝ E : ℝ) - 1) / finrank ℝ E) =
      w 0 / finrank ℝ E - w 0 by field_simp [hne]; ring, h_exp]
  ring_nf; rfl

/-- **Global weighted Sobolev–isoperimetric inequality** (real-valued form). -/
theorem mul_radialWeightedMeasure_toReal_rpow_le_radialWeightedPerimeter_toReal
    (hn : 2 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (hwm : MonotoneOn w (Ici 0))
    {s : Set E} (hs : MeasurableSet s) (hPs : radialWeightedPerimeter w (⊤ : Opens E) s ≠ ⊤) :
    finrank ℝ E * volume.real (ball (0 : E) 1) ^ ((finrank ℝ E : ℝ)⁻¹) *
        Real.exp (w 0 / finrank ℝ E) *
        (radialWeightedMeasure w s).toReal ^ (((finrank ℝ E : ℝ) - 1) / finrank ℝ E) ≤
      (radialWeightedPerimeter w (⊤ : Opens E) s).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hPs).mp
    (ofReal_mul_radialWeightedMeasure_rpow_le_radialWeightedPerimeter hn hw hwm hs)

/-- **Exterior tail tightness inequality** for radial log-convex weights (`R ≥ 1`):
`n ω_n^{1/n} exp(w(R-1)/n) |s \ B(0, R+1)|_w^{(n-1)/n} ≤ P_w(s) + |s|_w`. -/
theorem mul_radialWeightedMeasure_sdiff_ball_toReal_rpow_le_add (hn : 2 ≤ finrank ℝ E)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (hwm : MonotoneOn w (Ici 0)) {s : Set E}
    (hs : MeasurableSet s) (hμs : radialWeightedMeasure w s ≠ ⊤)
    (hPs : radialWeightedPerimeter w (⊤ : Opens E) s ≠ ⊤) {R : ℝ} (hR : 1 ≤ R) :
    finrank ℝ E * volume.real (ball (0 : E) 1) ^ ((finrank ℝ E : ℝ)⁻¹) *
        Real.exp (w (R - 1) / finrank ℝ E) *
        (radialWeightedMeasure w (s \ ball (0 : E) (R + 1))).toReal ^
          (((finrank ℝ E : ℝ) - 1) / finrank ℝ E) ≤
      (radialWeightedPerimeter w (⊤ : Opens E) s).toReal +
        (radialWeightedMeasure w s).toReal := by
  have h1 : 1 ≤ finrank ℝ E := by omega
  have hs_lfp : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s :=
    hasLocallyFinitePerimeterOn_of_radialWeightedPerimeter_ne_top hPs
  let g : ℝ → ℝ := fun σ ↦ Real.smoothTransition (σ - (R - 1)) * deriv w σ
  have hg_cont : Continuous g :=
    (Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)).mul
      (hw.continuous_deriv le_rfl)
  let wR : ℝ → ℝ := fun τ ↦ w R - ∫ σ in τ..R, g σ
  have hwR_deriv : ∀ τ : ℝ, HasDerivAt wR (g τ) τ := fun τ ↦ by
    have h1' := intervalIntegral.integral_hasDerivAt_left (hg_cont.intervalIntegrable τ R)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
    convert (hasDerivAt_const τ (w R)).sub h1' using 1
    ring
  have hwR_diff : ContDiff ℝ 1 wR := by
    rw [show (1 : WithTop ℕ∞) = ((0 + 1 : ℕ∞) : WithTop ℕ∞) by norm_num,
      WithTop.coe_add, WithTop.coe_one, contDiff_succ_iff_deriv]
    refine ⟨fun τ ↦ (hwR_deriv τ).differentiableAt, fun h ↦ (WithTop.coe_ne_top h).elim, ?_⟩
    rw [show deriv wR = g from funext fun τ ↦ (hwR_deriv τ).deriv]
    exact contDiff_zero.mpr hg_cont
  have hderiv_w_nn : ∀ σ ∈ Ici (0 : ℝ), 0 ≤ deriv w σ := fun σ hσ ↦ by
    have hgt : ∀ τ ∈ Ioi (0 : ℝ), 0 ≤ deriv w τ := fun τ hτ ↦ by
      have hd := hwm.derivWithin_nonneg (x := τ)
      rwa [derivWithin_of_mem_nhds (Ici_mem_nhds hτ)] at hd
    rcases eq_or_lt_of_le hσ with rfl | hpos
    · have hlim : Tendsto (deriv w) (𝓝[>] 0) (𝓝 (deriv w 0)) :=
        (hw.continuous_deriv le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun τ hτ ↦ hgt τ hτ)
    · exact hgt σ hpos
  have hwR_mono : MonotoneOn wR (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hwR_diff.continuous.continuousOn
      (hwR_diff.differentiable one_ne_zero).differentiableOn (fun τ hτ ↦ ?_)
    rw [interior_Ici] at hτ
    rw [(hwR_deriv τ).deriv]
    exact mul_nonneg (Real.smoothTransition.nonneg _) (hderiv_w_nn τ hτ.le)
  have hwR_ge {τ : ℝ} (hτ : R ≤ τ) : wR τ = w τ := by
    have heq : ∫ σ in τ..R, g σ = ∫ σ in τ..R, deriv w σ := by
      rw [intervalIntegral.integral_symm R τ, intervalIntegral.integral_symm R τ]
      congr 1
      refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [Set.uIcc_of_le hτ] at hσ
      dsimp only [g]
      rw [Real.smoothTransition.one_of_one_le (by linarith [hσ.1]), one_mul]
    have hftc : ∫ σ in τ..R, deriv w σ = w R - w τ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun σ _ ↦ (hw.differentiable one_ne_zero σ).hasDerivAt)
        ((hw.continuous_deriv le_rfl).intervalIntegrable _ _)
    dsimp only [wR]; rw [heq, hftc]; ring
  have hwR_zero : w (R - 1) ≤ wR 0 := by
    have h0_eq : ∫ σ in (0 : ℝ)..R, g σ = ∫ σ in (R - 1)..R, g σ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable 0 (R - 1))
        (hg_cont.intervalIntegrable (R - 1) R)]
      have hzero : ∫ σ in (0 : ℝ)..(R - 1), g σ = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun σ hσ ↦ ?_,
          intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le (by linarith [hR])] at hσ
        simp [g, Real.smoothTransition.zero_of_nonpos (show σ - (R - 1) ≤ 0 by linarith [hσ.2])]
      rw [hzero, zero_add]
    have hle : ∫ σ in (R - 1)..R, g σ ≤ ∫ σ in (R - 1)..R, deriv w σ :=
      intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable _ _)
        ((hw.continuous_deriv le_rfl).intervalIntegrable _ _) fun σ hσ ↦
        mul_le_of_le_one_left (hderiv_w_nn σ (show (0 : ℝ) ≤ σ by linarith [hσ.1, hR]))
          (Real.smoothTransition.le_one _)
    have hftc : ∫ σ in (R - 1)..R, deriv w σ = w R - w (R - 1) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun σ _ ↦ (hw.differentiable one_ne_zero σ).hasDerivAt)
        ((hw.continuous_deriv le_rfl).intervalIntegrable _ _)
    dsimp only [wR]; linarith
  have hcoarea := setLIntegral_inter_annulus_eq_lintegral_Ioo h1
    (measurable_radialExpWeight hw.continuous.measurable) hs (by linarith : 0 ≤ R) (b := R + 1)
  have hslice_le : ∫⁻ t in Ioo R (R + 1),
      (∫⁻ x in s ∩ sphere (0 : E) t, radialExpWeight w x ∂μHE[finrank ℝ E - 1]) ≤
      radialWeightedMeasure w s := by
    calc ∫⁻ t in Ioo R (R + 1),
          (∫⁻ x in s ∩ sphere (0 : E) t, radialExpWeight w x ∂μHE[finrank ℝ E - 1])
        = ∫⁻ x in s ∩ {x | R < ‖x‖ ∧ ‖x‖ < R + 1}, radialExpWeight w x := hcoarea
      _ ≤ ∫⁻ x in s, radialExpWeight w x := lintegral_mono_set inter_subset_left
      _ = radialWeightedMeasure w s := (radialWeightedMeasure_apply w hs).symm
  have hae_sphere : ∃ t ∈ Ioo R (R + 1),
      (radialWeightedPerimeter w (⊤ : Opens E) (s \ ball (0 : E) t) ≤
        radialWeightedPerimeter w ⟨(closedBall (0 : E) t)ᶜ, isClosed_closedBall.isOpen_compl⟩ s +
          ∫⁻ x in s ∩ sphere (0 : E) t, radialExpWeight w x ∂μHE[finrank ℝ E - 1]) ∧
      ∫⁻ x in s ∩ sphere (0 : E) t, radialExpWeight w x ∂μHE[finrank ℝ E - 1] ≤
        radialWeightedMeasure w s := by
    have hae1 := (ae_weightedPerimeter_sdiff_ball_le h1 (radialExpWeight (E := E) w) hs_lfp)
    have hIoo_sub : volume.restrict (Ioo R (R + 1)) ≤ volume.restrict (Ioi 0) :=
      Measure.restrict_mono (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi (by linarith))) le_rfl
    have hae1' := hae1.filter_mono (ae_mono hIoo_sub)
    by_contra hnot
    push Not at hnot
    have hae2 : ∀ᵐ t ∂(volume.restrict (Ioo R (R + 1))),
        radialWeightedMeasure w s <
          ∫⁻ x in s ∩ sphere (0 : E) t, radialExpWeight w x ∂μHE[finrank ℝ E - 1] := by
      filter_upwards [hae1', ae_restrict_mem measurableSet_Ioo] with t ht1 ht2
      exact hnot t ht2 ht1
    have h_meas_slice : AEMeasurable
        (fun t : ℝ ↦ ∫⁻ x in s ∩ sphere (0 : E) t, radialExpWeight w x ∂μHE[finrank ℝ E - 1])
        (volume.restrict (Ioo R (R + 1))) := by
      have hm1 : Measurable fun t : ℝ ↦
          ENNReal.ofReal t ^ (finrank ℝ E - 1) *
            ∫⁻ u : sphere (0 : E) 1,
              s.indicator (radialExpWeight w) ((0 : E) + t • (u : E))
                ∂(volume : Measure E).toSphere := by
        refine ((ENNReal.measurable_ofReal.comp measurable_id).pow_const _).mul ?_
        refine Measurable.lintegral_prod_right' (f := fun p : ℝ × sphere (0 : E) 1 ↦
          s.indicator (radialExpWeight w) ((0 : E) + p.1 • (p.2 : E))) ?_
        exact ((measurable_radialExpWeight hw.continuous.measurable).indicator hs).comp
          ((measurable_const_add _).comp
            (measurable_fst.smul (measurable_subtype_coe.comp measurable_snd)))
      refine hm1.aemeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht_pos : 0 < t := lt_of_le_of_lt (by linarith) ht.1
      rw [← setLIntegral_indicator (μ := μHE[finrank ℝ E - 1]) (t := sphere (0 : E) t) hs
          (radialExpWeight w),
        setLIntegral_sphere_eq_mul_setLIntegral_sphere_zero_one _ 0 ht_pos,
        euclideanHausdorffMeasure_restrict_sphere,
        (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).lintegral_map]
    have hgt : radialWeightedMeasure w s <
        ∫⁻ t in Ioo R (R + 1),
          ∫⁻ x in s ∩ sphere (0 : E) t, radialExpWeight w x ∂μHE[finrank ℝ E - 1] := by
      have hmeas_Ioo : volume (Ioo R (R + 1)) = 1 := by simp [Real.volume_Ioo]
      have hne0 : volume.restrict (Ioo R (R + 1)) ≠ 0 := by
        intro h
        have h0 := congr_arg (fun m : Measure ℝ ↦ m univ) h
        simp [hmeas_Ioo] at h0
      calc radialWeightedMeasure w s = ∫⁻ _ in Ioo R (R + 1), radialWeightedMeasure w s := by
            simp [hmeas_Ioo]
        _ < ∫⁻ t in Ioo R (R + 1),
              ∫⁻ x in s ∩ sphere (0 : E) t, radialExpWeight w x ∂μHE[finrank ℝ E - 1] :=
            lintegral_strict_mono hne0 h_meas_slice (by simp [hmeas_Ioo, hμs]) hae2
    exact not_lt_of_ge hslice_le hgt
  obtain ⟨t, ht_Ioo, hper_sdiff, hsph_le⟩ := hae_sphere
  have ht_pos : 0 < t := lt_of_le_of_lt (by linarith) ht_Ioo.1
  have hsub : s \ ball (0 : E) (R + 1) ⊆ s \ ball (0 : E) t :=
    sdiff_subset_sdiff_right (ball_subset_ball ht_Ioo.2.le)
  have hm_eq : radialWeightedMeasure wR (s \ ball (0 : E) t) =
      radialWeightedMeasure w (s \ ball (0 : E) t) :=
    radialWeightedMeasure_congr_of_eqOn (hs.diff measurableSet_ball) fun x hx ↦
      hwR_ge (ht_Ioo.1.le.trans (not_lt.mp (mem_ball_zero_iff.not.mp hx.2)))
  have hper_eq : radialWeightedPerimeter wR (⊤ : Opens E) (s \ ball (0 : E) t) =
      radialWeightedPerimeter w (⊤ : Opens E) (s \ ball (0 : E) t) := by
    have hlfp_sdiff : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) (s \ ball (0 : E) t) :=
      hs_lfp.sdiff (hasLocallyFinitePerimeterOn_ball 0 ht_pos)
    rw [radialWeightedPerimeter_of_hasLocallyFinitePerimeterOn hlfp_sdiff,
      radialWeightedPerimeter_of_hasLocallyFinitePerimeterOn hlfp_sdiff]
    refine setLIntegral_congr_fun measurableSet_reducedBoundary_measurability fun x hx ↦ ?_
    have hxc : x ∈ (ball (0 : E) t)ᶜ :=
      reducedBoundary_subset_of_isClosed isOpen_ball.isClosed_compl
        (by rw [show (((⊤ : Opens E) : Set E) \ (ball (0 : E) t)ᶜ) ∩ (s \ ball (0 : E) t) = ∅ by
          ext y; simp]; exact measure_empty) hx
    simp [radialExpWeight_def,
      hwR_ge (ht_Ioo.1.le.trans (not_lt.mp (mem_ball_zero_iff.not.mp hxc)))]
  have hper_sdiff_fin : radialWeightedPerimeter w (⊤ : Opens E) (s \ ball (0 : E) t) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hPs, ne_top_of_le_ne_top hμs hsph_le⟩) ?_
    exact hper_sdiff.trans (add_le_add (radialWeightedPerimeter_mono le_top s) le_rfl)
  have hiso := mul_radialWeightedMeasure_toReal_rpow_le_radialWeightedPerimeter_toReal
    hn hwR_diff hwR_mono (hs.diff measurableSet_ball) (hper_eq ▸ hper_sdiff_fin)
  have hμ_sdiff_fin : radialWeightedMeasure w (s \ ball (0 : E) t) ≠ ⊤ :=
    ne_top_of_le_ne_top hμs (measure_mono sdiff_subset)
  have h_pow_mono : (radialWeightedMeasure w (s \ ball (0 : E) (R + 1))).toReal ^
      (((finrank ℝ E : ℝ) - 1) / finrank ℝ E) ≤
      (radialWeightedMeasure wR (s \ ball (0 : E) t)).toReal ^
        (((finrank ℝ E : ℝ) - 1) / finrank ℝ E) := by
    rw [hm_eq]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hμ_sdiff_fin (measure_mono hsub))
      (div_nonneg (by linarith [show (2 : ℝ) ≤ finrank ℝ E by exact_mod_cast hn])
        (Nat.cast_nonneg _))
  calc finrank ℝ E * volume.real (ball (0 : E) 1) ^ ((finrank ℝ E : ℝ)⁻¹) *
        Real.exp (w (R - 1) / finrank ℝ E) *
        (radialWeightedMeasure w (s \ ball (0 : E) (R + 1))).toReal ^
          (((finrank ℝ E : ℝ) - 1) / finrank ℝ E)
      ≤ finrank ℝ E * volume.real (ball (0 : E) 1) ^ ((finrank ℝ E : ℝ)⁻¹) *
          Real.exp (wR 0 / finrank ℝ E) *
          (radialWeightedMeasure wR (s \ ball (0 : E) t)).toReal ^
            (((finrank ℝ E : ℝ) - 1) / finrank ℝ E) := by
        gcongr
    _ ≤ (radialWeightedPerimeter wR (⊤ : Opens E) (s \ ball (0 : E) t)).toReal := hiso
    _ = (radialWeightedPerimeter w (⊤ : Opens E) (s \ ball (0 : E) t)).toReal := by rw [hper_eq]
    _ ≤ (radialWeightedPerimeter w ⟨(closedBall (0 : E) t)ᶜ, isClosed_closedBall.isOpen_compl⟩ s +
          ∫⁻ x in s ∩ sphere (0 : E) t, radialExpWeight w x ∂μHE[finrank ℝ E - 1]).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top hPs
          (radialWeightedPerimeter_mono le_top s), ne_top_of_le_ne_top hμs hsph_le⟩) hper_sdiff
    _ = (radialWeightedPerimeter w
          ⟨(closedBall (0 : E) t)ᶜ, isClosed_closedBall.isOpen_compl⟩ s).toReal +
          (∫⁻ x in s ∩ sphere (0 : E) t, radialExpWeight w x ∂μHE[finrank ℝ E - 1]).toReal :=
        ENNReal.toReal_add (ne_top_of_le_ne_top hPs (radialWeightedPerimeter_mono le_top s))
          (ne_top_of_le_ne_top hμs hsph_le)
    _ ≤ (radialWeightedPerimeter w (⊤ : Opens E) s).toReal + (radialWeightedMeasure w s).toReal :=
        add_le_add (ENNReal.toReal_mono hPs (radialWeightedPerimeter_mono le_top s))
          (ENNReal.toReal_mono hμs hsph_le)

end WeightedIsoperimetricAndTightness

/-! ### 2. Constant-Weight and Non-Convexity Witnesses -/

section ConstantAndNonConvexWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma radialWeightedMeasure_const (c : ℝ) {s : Set E} (hs : MeasurableSet s) :
    radialWeightedMeasure (fun _ ↦ c) s = ENNReal.ofReal (Real.exp c) * volume s := by
  rw [radialWeightedMeasure_apply _ hs]
  simp only [radialExpWeight_def]
  rw [setLIntegral_const, mul_comm]

private lemma radialWeightedMeasure_symmDiff_eq_zero_iff (c : ℝ) {s t : Set E}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    radialWeightedMeasure (fun _ ↦ c) (s ∆ t) = 0 ↔ s =ᵐ[volume] t := by
  rw [radialWeightedMeasure_const c (hs.symmDiff ht), mul_eq_zero,
    or_iff_right (ENNReal.ofReal_pos.mpr (Real.exp_pos c)).ne']
  exact measure_symmDiff_eq_zero_iff (μ := volume)

private lemma eq_radius_of_volume_ball_eq (h1 : 1 ≤ finrank ℝ E) {x₀ : E} {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hvol : volume (ball x₀ r') = volume (ball (0 : E) r)) :
    r' = r := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos h1
  rw [(volume : Measure E).addHaar_ball_of_pos x₀ hr',
    (volume : Measure E).addHaar_ball_of_pos 0 hr] at hvol
  have hω_ne0 : volume (ball (0 : E) 1) ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
  have heq : r' ^ finrank ℝ E = r ^ finrank ℝ E := by
    have h' := (ENNReal.mul_left_inj hω_ne0 measure_ball_lt_top.ne).mp hvol
    exact (ENNReal.ofReal_eq_ofReal_iff (pow_nonneg hr'.le _) (pow_nonneg hr.le _)).mp h'
  exact (pow_left_inj₀ hr'.le hr.le (by omega : finrank ℝ E ≠ 0)).mp heq

/-- Sharp Euclidean isoperimetric inequality for constant radial exponents `w ≡ c`. -/
theorem radialWeightedPerimeter_ball_le_of_const (h1 : 1 ≤ finrank ℝ E) (c : ℝ) {r : ℝ}
    (hr : 0 < r) {s : Set E} (hs : MeasurableSet s)
    (hvol : radialWeightedMeasure (fun _ ↦ c) s =
      radialWeightedMeasure (fun _ ↦ c) (ball (0 : E) r)) :
    radialWeightedPerimeter (fun _ ↦ c) (⊤ : Opens E) (ball (0 : E) r) ≤
      radialWeightedPerimeter (fun _ ↦ c) (⊤ : Opens E) s := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos h1
  have hc_ne0 : ENNReal.ofReal (Real.exp c) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos c)).ne'
  have hvol_eq : volume s = volume (ball (0 : E) r) := by
    rw [radialWeightedMeasure_const c hs, radialWeightedMeasure_const c measurableSet_ball] at hvol
    exact (ENNReal.mul_right_inj hc_ne0 ENNReal.ofReal_ne_top).mp hvol
  have hB_pos : volume (ball (0 : E) r) ≠ 0 := (measure_ball_pos volume 0 hr).ne'
  have hB_fin : volume (ball (0 : E) r) ≠ ⊤ := measure_ball_lt_top.ne
  have hiso := hs.nullMeasurableSet.finrank_pow_mul_volume_ball_mul_volume_pow_le_perimeter_pow
    (hvol_eq ▸ hB_fin) (hvol_eq ▸ hB_pos)
  rw [hvol_eq, ← perimeter_ball_pow (by omega) hr] at hiso
  have hper_le : perimeter volume (⊤ : Opens E) (ball (0 : E) r) ≤
      perimeter volume (⊤ : Opens E) s :=
    (ENNReal.pow_right_strictMono (by omega : finrank ℝ E ≠ 0)).le_iff_le.mp hiso
  rw [radialWeightedPerimeter_const_eq_mul_perimeter c
      (measurableSet_ball.inter isOpen_univ.measurableSet).nullMeasurableSet,
    radialWeightedPerimeter_const_eq_mul_perimeter c
      (hs.inter isOpen_univ.measurableSet).nullMeasurableSet]
  exact mul_le_mul_right hper_le _

/-- Constant-exponent radial ball isoperimetry and equality characterization for measurable sets
whose line sections are a.e. order-connected in every unit direction. -/
theorem isRadialBallIsoperimetric_const_of_ae_lineSection_ordConnected (h1 : 1 ≤ finrank ℝ E)
    (c : ℝ) {r : ℝ} (hr : 0 < r) {s : Set E} (hs : MeasurableSet s)
    (hvol : radialWeightedMeasure (fun _ ↦ c) s =
      radialWeightedMeasure (fun _ ↦ c) (ball (0 : E) r))
    (hsections : ∀ e : E, ‖e‖ = 1 → ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume,
      ∃ I : Set ℝ, I.OrdConnected ∧ {t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I) :
    radialWeightedPerimeter (fun _ ↦ c) (⊤ : Opens E) (ball (0 : E) r) ≤
        radialWeightedPerimeter (fun _ ↦ c) (⊤ : Opens E) s ∧
      (radialWeightedPerimeter (fun _ ↦ c) (⊤ : Opens E) s =
          radialWeightedPerimeter (fun _ ↦ c) (⊤ : Opens E) (ball (0 : E) r) ↔
        radialWeightedMeasure (fun _ ↦ c) (s ∆ ball (0 : E) r) = 0 ∨
          ∃ x₀ : E, x₀ ≠ 0 ∧ radialWeightedMeasure (fun _ ↦ c) (s ∆ ball x₀ r) = 0) := by
  refine ⟨radialWeightedPerimeter_ball_le_of_const h1 c hr hs hvol, ?_⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos h1
  have hc_ne0 : ENNReal.ofReal (Real.exp c) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos c)).ne'
  have hvol_eq : volume s = volume (ball (0 : E) r) := by
    rw [radialWeightedMeasure_const c hs, radialWeightedMeasure_const c measurableSet_ball] at hvol
    exact (ENNReal.mul_right_inj hc_ne0 ENNReal.ofReal_ne_top).mp hvol
  have hB_pos : volume (ball (0 : E) r) ≠ 0 := (measure_ball_pos volume 0 hr).ne'
  have hB_fin : volume (ball (0 : E) r) ≠ ⊤ := measure_ball_lt_top.ne
  rw [radialWeightedPerimeter_const_eq_mul_perimeter c
      (hs.inter isOpen_univ.measurableSet).nullMeasurableSet,
    radialWeightedPerimeter_const_eq_mul_perimeter c
      (measurableSet_ball.inter isOpen_univ.measurableSet).nullMeasurableSet,
    ENNReal.mul_right_inj hc_ne0 ENNReal.ofReal_ne_top,
    ← (ENNReal.pow_right_strictMono (by omega : finrank ℝ E ≠ 0)).injective.eq_iff,
    perimeter_ball_pow (by omega) hr, ← hvol_eq,
    hs.nullMeasurableSet.perimeter_pow_eq_iff_exists_ae_eq_ball_of_ae_lineSection_ordConnected
      (by omega) (hvol_eq ▸ pos_iff_ne_zero.mpr hB_pos) (hvol_eq ▸ hB_fin) hsections]
  constructor
  · rintro ⟨x₀, r', hr', hs_ae⟩
    have hr'_eq : r' = r :=
      eq_radius_of_volume_ball_eq h1 hr hr' ((measure_congr hs_ae).symm.trans hvol_eq)
    subst hr'_eq
    rcases eq_or_ne x₀ 0 with rfl | hx₀
    · left; exact (radialWeightedMeasure_symmDiff_eq_zero_iff c hs measurableSet_ball).mpr hs_ae
    · right; exact ⟨x₀, hx₀,
        (radialWeightedMeasure_symmDiff_eq_zero_iff c hs measurableSet_ball).mpr hs_ae⟩
  · rintro (h0 | ⟨x₀, _, hx₀⟩)
    · exact ⟨0, r, hr, (radialWeightedMeasure_symmDiff_eq_zero_iff c hs measurableSet_ball).mp h0⟩
    · exact ⟨x₀, r, hr, (radialWeightedMeasure_symmDiff_eq_zero_iff c hs measurableSet_ball).mp hx₀⟩

/-- Sharpness witness for the translated-ball equality disjunct of
`PaperLib.Geometry.MeasureTheory.IsRadialBallIsoperimetric`: for any constant exponent `w ≡ c`,
`1 ≤ finrank ℝ E`, and `r > 0`, there exists `x₀ ≠ 0` whose ball `ball x₀ r` has the same
weighted measure and weighted perimeter as `ball 0 r` while
`radialWeightedMeasure (fun _ ↦ c) (ball x₀ r ∆ ball 0 r) ≠ 0`. -/
theorem exists_translated_ball_radialWeightedPerimeter_eq_const (h1 : 1 ≤ finrank ℝ E)
    (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ x₀ : E, x₀ ≠ 0 ∧
      radialWeightedMeasure (fun _ ↦ c) (ball x₀ r) =
        radialWeightedMeasure (fun _ ↦ c) (ball (0 : E) r) ∧
      radialWeightedPerimeter (fun _ ↦ c) (⊤ : Opens E) (ball x₀ r) =
        radialWeightedPerimeter (fun _ ↦ c) (⊤ : Opens E) (ball (0 : E) r) ∧
      radialWeightedMeasure (fun _ ↦ c) (ball x₀ r ∆ ball (0 : E) r) ≠ 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos h1
  obtain ⟨e, he0⟩ := exists_ne (0 : E)
  let x₀ : E := ((2 * r) / ‖e‖) • e
  have hx₀_norm : ‖x₀‖ = 2 * r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr he0)]
  have hx₀_ne : x₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  refine ⟨x₀, hx₀_ne, ?_, ?_, ?_⟩
  · rw [radialWeightedMeasure_const c measurableSet_ball,
      radialWeightedMeasure_const c measurableSet_ball,
      (volume : Measure E).addHaar_ball_of_pos x₀ hr,
      (volume : Measure E).addHaar_ball_of_pos 0 hr]
  · rw [radialWeightedPerimeter_const_eq_mul_perimeter c
        (measurableSet_ball.inter isOpen_univ.measurableSet).nullMeasurableSet,
      radialWeightedPerimeter_const_eq_mul_perimeter c
        (measurableSet_ball.inter isOpen_univ.measurableSet).nullMeasurableSet,
      perimeter_ball hr, perimeter_ball hr]
  · intro h0
    have h_ae := (radialWeightedMeasure_symmDiff_eq_zero_iff c
      measurableSet_ball measurableSet_ball).mp h0
    have hdisj : Disjoint (ball x₀ r) (ball (0 : E) r) := by
      rw [disjoint_left]
      intro y hy1 hy2
      rw [mem_ball, dist_eq_norm] at hy1 hy2
      rw [sub_zero] at hy2
      have htri : ‖x₀‖ ≤ ‖x₀ - y‖ + ‖y‖ := by
        simpa [sub_add_cancel] using norm_add_le (x₀ - y) y
      rw [norm_sub_rev] at htri
      linarith
    have hB_le : volume (ball (0 : E) r) ≤ volume (ball x₀ r ∆ ball (0 : E) r) :=
      measure_mono fun y hy ↦ Or.inr ⟨hy, fun hy1 ↦ (disjoint_left.mp hdisj hy1) hy⟩
    rw [measure_symmDiff_eq_zero_iff.mpr h_ae, nonpos_iff_eq_zero] at hB_le
    exact (measure_ball_pos volume 0 hr).ne' hB_le

/-- Gaussian non-convexity counterexample: for `w(t) = -t^2` (smooth and even, but neither
nondecreasing nor convex on `[0, ∞)`) and `1 ≤ finrank ℝ E`, centered-ball weighted isoperimetry
`PaperLib.Geometry.MeasureTheory.IsRadialBallIsoperimetric E (fun t ↦ -(t ^ 2)) r` fails at the
half-mass radius. -/
theorem not_isRadialBallIsoperimetric_neg_sq (h1 : 1 ≤ finrank ℝ E) :
    ∃ r : ℝ, 0 < r ∧ ¬ IsRadialBallIsoperimetric E (fun t ↦ -(t ^ 2)) r := by
  let w : ℝ → ℝ := fun t ↦ -(t ^ 2)
  have hw : Continuous w := (continuous_pow 2).neg
  have h_int : Integrable (fun x : E ↦ Real.exp (-‖x‖ ^ 2)) := by
    let b := stdOrthonormalBasis ℝ E
    let e := (PiLp.volume_preserving_ofLp (Fin (finrank ℝ E))).comp b.measurePreserving_repr
    have h_pi : Integrable (fun y : Fin (finrank ℝ E) → ℝ ↦ ∏ i, Real.exp (-(y i) ^ 2)) :=
      Integrable.fintype_prod fun _ ↦ by
        simpa [neg_mul, one_mul] using integrable_exp_neg_mul_sq one_pos
    have h_comp := (e.integrable_comp_emb (f := fun x : E ↦ WithLp.ofLp (b.repr x))
      ((MeasurableEquiv.toLp 2 (Fin (finrank ℝ E) → ℝ)).symm.measurableEmbedding.comp
        b.repr.toHomeomorph.measurableEmbedding)).mpr h_pi
    refine h_comp.congr (Eventually.of_forall fun x ↦ ?_)
    have hnorm : ‖x‖ ^ 2 = ∑ i : Fin (finrank ℝ E), (b.repr x i) ^ 2 := by
      rw [← b.repr.norm_map x, PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    simp only [Function.comp_apply, hnorm, ← Finset.sum_neg_distrib, Real.exp_sum]
  have hμ_fin : radialWeightedMeasure (E := E) w univ ≠ ⊤ := by
    rw [radialWeightedMeasure_apply w MeasurableSet.univ, setLIntegral_univ]
    have hlt := h_int.hasFiniteIntegral
    simpa [HasFiniteIntegral, radialExpWeight_def, w, Real.eNorm_eq_ofReal_abs,
      abs_of_pos (Real.exp_pos _)] using hlt.ne
  have hμ_pos : 0 < radialWeightedMeasure (E := E) w univ := by
    have : Nontrivial E := Module.nontrivial_of_finrank_pos h1
    have hpos : 0 < radialWeightedMeasure (E := E) w (ball (0 : E) 1) :=
      pos_iff_ne_zero.mpr ((radialWeightedMeasure_eq_zero_iff hw.measurable
        measurableSet_ball).not.mpr (measure_ball_pos volume 0 one_pos).ne')
    exact lt_of_lt_of_le hpos (measure_mono (subset_univ _))
  have h_total_pos : 0 < (radialWeightedMeasure (E := E) w univ).toReal :=
    ENNReal.toReal_pos hμ_pos.ne' hμ_fin
  have h_tend : Tendsto (fun k : ℕ ↦ radialBallVolume E w k) atTop
      (𝓝 (radialWeightedMeasure (E := E) w univ).toReal) := by
    have h_mono : Monotone fun k : ℕ ↦ ball (0 : E) (k : ℝ) := fun i j hij ↦
      ball_subset_ball (by exact_mod_cast hij)
    have h_m : Tendsto (fun k : ℕ ↦ radialWeightedMeasure (E := E) w (ball (0 : E) k)) atTop
        (𝓝 (radialWeightedMeasure (E := E) w univ)) := by
      simpa only [Function.comp_def, iUnion_ball_nat] using
        tendsto_measure_iUnion_atTop (μ := radialWeightedMeasure (E := E) w) h_mono
    exact (ENNReal.tendsto_toReal hμ_fin).comp h_m
  obtain ⟨k, hk⟩ := ((tendsto_order.1 h_tend).1 ((radialWeightedMeasure (E := E) w univ).toReal / 2)
    (by linarith)).exists
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨r, ⟨hr0, _⟩, hr_eq⟩ := intermediate_value_Icc hk_nn
    (continuous_radialBallVolume h1 hw).continuousOn
    ⟨by rw [radialBallVolume_zero]; linarith, hk.le⟩
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 fun h ↦ by
    rw [← h, radialBallVolume_zero] at hr_eq; linarith
  refine ⟨r, hr_pos, fun hiso ↦ ?_⟩
  have hB_fin : radialWeightedMeasure (E := E) w (ball (0 : E) r) ≠ ⊤ :=
    ne_top_of_le_ne_top hμ_fin (measure_mono (subset_univ _))
  have hvol_compl : radialWeightedMeasure (E := E) w (ball (0 : E) r)ᶜ =
      radialWeightedMeasure (E := E) w (ball (0 : E) r) := by
    rw [measure_compl measurableSet_ball hB_fin, ← ENNReal.ofReal_toReal hμ_fin,
      ← ENNReal.ofReal_toReal hB_fin, ← radialBallVolume_def, hr_eq,
      ← ENNReal.ofReal_sub _ (by linarith)]
    congr 1; ring
  have h_eq := (hiso (ball (0 : E) r)ᶜ measurableSet_ball.compl hvol_compl).2.mp
    (radialWeightedPerimeter_compl w ⊤ (ball (0 : E) r))
  rcases h_eq with h0 | ⟨x₀, _, _, hconst⟩
  · rw [show (ball (0 : E) r)ᶜ ∆ ball (0 : E) r = univ by ext x; simp] at h0
    exact hμ_pos.ne' h0
  · have hw_eq := hconst r ⟨hr_pos.le, by linarith [norm_nonneg x₀]⟩
    dsimp only [w] at hw_eq
    nlinarith

end ConstantAndNonConvexWitnesses

end PaperLib.Geometry.MeasureTheory
