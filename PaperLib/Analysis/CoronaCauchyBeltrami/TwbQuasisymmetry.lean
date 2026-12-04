module

public import PaperLib.Analysis.CoronaCauchyBeltrami.TwbOscillation

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Global Quasisymmetry for Analytic Quasiconformal Homeomorphisms

This module proves the global quasisymmetry bound (`Complex.circleMax_le_exp_mul_circleMin`):
for every global analytic `K`-quasiconformal homeomorphism `f : ℂ ≃ₜ ℂ`, every center `z₀ ∈ ℂ`,
and every radius `r₀ > 0`,
`circleMax f z₀ r₀ ≤ Real.exp (quasisymConst * K) * circleMin f z₀ r₀`.
-/

@[expose] public section

namespace Complex

open Set Metric Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Real Topology

section GlobalQuasisymmetry

/-- Explicit universal geometric constant in the global quasisymmetry inequality
`circleMax f z₀ r₀ ≤ exp (quasisymConst * K) * circleMin f z₀ r₀`. -/
noncomputable def quasisymConst : ℝ :=
  ((2 + Real.log 2 / (2 * π)) * (4 * π)) ^ 2 / Real.log 2

/-- Positivity of `Complex.quasisymConst`. -/
lemma quasisymConst_pos : 0 < quasisymConst := by
  rw [quasisymConst]
  positivity

private lemma hasFDerivAt_log_norm {w : ℂ} (hw : w ≠ 0) :
    HasFDerivAt (fun z : ℂ ↦ Real.log ‖z‖) ((‖w‖ ^ 2)⁻¹ • innerSL ℝ w) w := by
  have hsq : HasFDerivAt (fun z : ℂ ↦ ‖z‖ ^ 2) (2 • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hlog : HasFDerivAt (fun z : ℂ ↦ Real.log (‖z‖ ^ 2))
      ((‖w‖ ^ 2)⁻¹ • (2 • innerSL ℝ w)) w :=
    hsq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw))
  have hhalf := hlog.const_mul (2 : ℝ)⁻¹
  have heq : (fun z : ℂ ↦ Real.log ‖z‖) =ᶠ[𝓝 w] fun z : ℂ ↦ (2 : ℝ)⁻¹ * Real.log (‖z‖ ^ 2) := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    dsimp only
    rw [Real.log_pow, Nat.cast_ofNat]
    ring
  refine (hhalf.congr_of_eventuallyEq heq).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma contDiffOn_log_norm_compl_zero :
    ContDiffOn ℝ 1 (fun z : ℂ ↦ Real.log ‖z‖) ({0}ᶜ : Set ℂ) := by
  intro z hz
  have hne : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
  exact ((contDiffAt_id.norm ℝ hne).log (norm_ne_zero_iff.mpr hne)).contDiffWithinAt

private lemma norm_fderiv_log_norm_le {w : ℂ} (hw : w ≠ 0) :
    ‖fderiv ℝ (fun z : ℂ ↦ Real.log ‖z‖) w‖ ≤ ‖w‖⁻¹ := by
  rw [(hasFDerivAt_log_norm hw).fderiv, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖w‖)), innerSL_apply_norm]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  exact le_of_eq (by field_simp [hw_pos.ne'])

/-- Smooth ramp construction on `[a, b]` with `0 < ε < (b - a) / 4`. -/
private lemma exists_smooth_ramp {a b ε : ℝ} (hε : 0 < ε) (hε_lt : ε < (b - a) / 4) :
    ∃ (φ ψ : ℝ → ℝ), ContDiff ℝ 1 φ ∧ Continuous ψ ∧
      (∀ t, HasDerivAt φ (ψ t) t) ∧
      (∀ t, 0 ≤ ψ t ∧ ψ t ≤ 1) ∧
      (∀ t ≤ a, φ t = 0 ∧ ψ t = 0) ∧
      (∀ t ≥ b, φ t = φ b ∧ ψ t = 0) ∧
      b - a - 2 * ε ≤ φ b := by
  let ψ : ℝ → ℝ := fun t ↦ max 0 (min 1 (min ((t - a) / ε) ((b - t) / ε)))
  let φ : ℝ → ℝ := fun t ↦ ∫ s in a..t, ψ s
  have hψ_cont : Continuous ψ := by fun_prop
  have hderiv : ∀ t, HasDerivAt φ (ψ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable a t)
      (hψ_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hψ_cont.continuousAt
  have hφ_c1 : ContDiff ℝ 1 φ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hderiv t).differentiableAt, ?_⟩
    have hdeq : deriv φ = ψ := funext fun t ↦ (hderiv t).deriv
    rwa [hdeq]
  have hψ_bounds : ∀ t, 0 ≤ ψ t ∧ ψ t ≤ 1 := fun t ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hψ_le_a : ∀ t ≤ a, ψ t = 0 := fun t ht ↦ by
    have h1 : (t - a) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    have h2 : min 1 (min ((t - a) / ε) ((b - t) / ε)) ≤ 0 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans h1)
    exact max_eq_left h2
  have hψ_ge_b : ∀ t ≥ b, ψ t = 0 := fun t ht ↦ by
    have h1 : (b - t) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    have h2 : min 1 (min ((t - a) / ε) ((b - t) / ε)) ≤ 0 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans h1)
    exact max_eq_left h2
  have hφ_le_a : ∀ t ≤ a, φ t = 0 ∧ ψ t = 0 := fun t ht ↦ by
    refine ⟨?_, hψ_le_a t ht⟩
    rw [show φ t = ∫ s in a..t, ψ s from rfl, intervalIntegral.integral_symm]
    have h0 : ∫ s in t..a, ψ s = ∫ _ in t..a, (0 : ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht] at hs; exact hψ_le_a s hs.2
    simp [h0]
  have hφ_ge_b : ∀ t ≥ b, φ t = φ b ∧ ψ t = 0 := fun t ht ↦ by
    refine ⟨?_, hψ_ge_b t ht⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hψ_cont.intervalIntegrable (μ := volume) a b)
      (hψ_cont.intervalIntegrable (μ := volume) b t)
    have h0 : ∫ s in b..t, ψ s = ∫ _ in b..t, (0 : ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht] at hs; exact hψ_ge_b s hs.1
    simp only [h0, intervalIntegral.integral_zero, add_zero] at hadd
    change ∫ s in a..t, ψ s = ∫ s in a..b, ψ s
    exact hadd.symm
  have hφ_b : b - a - 2 * ε ≤ φ b := by
    have hmid : ∀ s ∈ Icc (a + ε) (b - ε), ψ s = 1 := fun s hs ↦ by
      have h1 : 1 ≤ (s - a) / ε := (one_le_div hε).mpr (by linarith [hs.1])
      have h2 : 1 ≤ (b - s) / ε := (one_le_div hε).mpr (by linarith [hs.2])
      have h3 : min 1 (min ((s - a) / ε) ((b - s) / ε)) = 1 :=
        min_eq_left (le_min h1 h2)
      simp [ψ, h3]
    have hle1 : a ≤ a + ε := by linarith
    have hle2 : a + ε ≤ b - ε := by linarith
    have hle3 : b - ε ≤ b := by linarith
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hψ_cont.intervalIntegrable (μ := volume) a (a + ε))
      (hψ_cont.intervalIntegrable (μ := volume) (a + ε) b)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hψ_cont.intervalIntegrable (μ := volume) (a + ε) (b - ε))
      (hψ_cont.intervalIntegrable (μ := volume) (b - ε) b)
    have hp1 : 0 ≤ ∫ s in a..(a + ε), ψ s :=
      intervalIntegral.integral_nonneg hle1 fun s _ ↦ (hψ_bounds s).1
    have hp3 : 0 ≤ ∫ s in (b - ε)..b, ψ s :=
      intervalIntegral.integral_nonneg hle3 fun s _ ↦ (hψ_bounds s).1
    have hpm : ∫ s in (a + ε)..(b - ε), ψ s = b - a - 2 * ε := by
      have heq : ∫ s in (a + ε)..(b - ε), ψ s = ∫ _ in (a + ε)..(b - ε), (1 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦ hmid s (uIcc_of_le hle2 ▸ hs)
      rw [heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    change b - a - 2 * ε ≤ ∫ s in a..b, ψ s
    linarith
  exact ⟨φ, ψ, hφ_c1, hψ_cont, hderiv, hψ_bounds, hφ_le_a, hφ_ge_b, hφ_b⟩

private lemma quasisym_polar_annulus {F : ℂ → ℝ} (hF : Continuous F) (z₀ : ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in a..b, ∫ θ in (-π)..π, F (circleMap z₀ r θ) =
      ∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, F z / ‖z - z₀‖ ∂volume := by
  have hnorm_cont : Continuous (fun z : ℂ ↦ ‖z - z₀‖) := by fun_prop
  have hcont : ContinuousOn (fun z : ℂ ↦ F z / ‖z - z₀‖)
      {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} :=
    hF.continuousOn.div hnorm_cont.continuousOn fun z hz ↦ (lt_of_lt_of_le ha hz.1).ne'
  rw [TauCeti.integral_annulus_eq_integral_circleMap ha.le hab hcont]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le hab] at hr
  have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr_pos,
    mul_div_cancel₀ _ hr_pos.ne']

private lemma continuous_circleMap_prod (z₀ : ℂ) :
    Continuous (fun p : ℝ × ℝ ↦ circleMap z₀ p.1 p.2) :=
  continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
      continuous_const)))

private lemma quasisym_radial_swap {g : ℂ → ℝ} (hg : Continuous g) (z₀ : ℂ) {a b : ℝ}
    (hab : a ≤ b) :
    ∫ θ in (-π)..π, ∫ ρ in a..b, g (circleMap z₀ ρ θ) =
      ∫ ρ in a..b, ∫ θ in (-π)..π, g (circleMap z₀ ρ θ) := by
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hpi]
  have hcont : Continuous (fun p : ℝ × ℝ ↦ g (circleMap z₀ p.2 p.1)) :=
    hg.comp ((continuous_circleMap_prod z₀).comp continuous_swap)
  have hint_prod : Integrable (Function.uncurry fun θ ρ : ℝ ↦ g (circleMap z₀ ρ θ))
      ((volume.restrict (Ioc (-π) π)).prod (volume.restrict (Ioc a b))) := by
    rw [Measure.prod_restrict]
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact integral_integral_swap hint_prod

private lemma quasisym_radial_pt (z₀ : ℂ) {r₀ r : ℝ} (hr₀ : 0 < r₀)
    (hr : r ∈ Icc (r₀ / 4) (r₀ / 2))
    {u : ℂ → ℝ} {Du : ℂ → ℂ →L[ℝ] ℝ} (hDu_cont : Continuous Du)
    (hu_deriv : ∀ z ∈ {z : ℂ | r₀ / 4 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 4 * r₀}, HasFDerivAt u (Du z) z)
    (θ : ℝ) :
    u (circleMap z₀ (8 * r) θ) - u (circleMap z₀ r θ) ≤
      ∫ ρ in (r₀ / 4)..(4 * r₀), ‖Du (circleMap z₀ ρ θ)‖ := by
  have hftc := norm_sub_radial_le hDu_cont z₀ (by linarith [hr.1] : r ≤ 8 * r) θ
    fun ρ hρ ↦ hu_deriv _ ⟨by
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by linarith [hr.1, hρ.1])]
      linarith [hr.1, hρ.1], by
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by linarith [hr.1, hρ.1])]
      linarith [hr.2, hρ.2]⟩
  rw [Real.norm_eq_abs] at hftc
  have hcont_ρ : Continuous (fun ρ : ℝ ↦ ‖Du (circleMap z₀ ρ θ)‖) :=
    continuous_norm.comp (hDu_cont.comp ((continuous_circleMap_prod z₀).comp
      (continuous_id.prodMk continuous_const)))
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_ρ.intervalIntegrable (μ := volume) (r₀ / 4) r)
    (hcont_ρ.intervalIntegrable (μ := volume) r (4 * r₀))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_ρ.intervalIntegrable (μ := volume) r (8 * r))
    (hcont_ρ.intervalIntegrable (μ := volume) (8 * r) (4 * r₀))
  have hp1 : 0 ≤ ∫ ρ in (r₀ / 4)..r, ‖Du (circleMap z₀ ρ θ)‖ :=
    intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ norm_nonneg _
  have hp2 : 0 ≤ ∫ ρ in (8 * r)..(4 * r₀), ‖Du (circleMap z₀ ρ θ)‖ :=
    intervalIntegral.integral_nonneg (by linarith [hr.2]) fun _ _ ↦ norm_nonneg _
  linarith [le_abs_self (u (circleMap z₀ (8 * r) θ) - u (circleMap z₀ r θ))]

private lemma quasisym_smooth_radial_jump (z₀ : ℂ) {r₀ r : ℝ} (hr₀ : 0 < r₀)
    (hr : r ∈ Icc (r₀ / 4) (r₀ / 2))
    {u : ℂ → ℝ} {Du : ℂ → ℂ →L[ℝ] ℝ}
    (hu_cont : Continuous u) (hDu_cont : Continuous Du)
    (hu_deriv : ∀ z ∈ {z : ℂ | r₀ / 4 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 4 * r₀}, HasFDerivAt u (Du z) z) :
    ((2 * π)⁻¹ * ∫ θ in (-π)..π, u (circleMap z₀ (8 * r) θ)) -
        ((2 * π)⁻¹ * ∫ θ in (-π)..π, u (circleMap z₀ r θ)) ≤
      (2 * π)⁻¹ * ∫ z in {z : ℂ | r₀ / 4 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 4 * r₀},
        ‖Du z‖ / ‖z - z₀‖ ∂volume := by
  have hDu_norm : Continuous (fun z : ℂ ↦ ‖Du z‖) := continuous_norm.comp hDu_cont
  have hDu_A_eq :=
    quasisym_polar_annulus hDu_norm z₀ (by positivity : 0 < r₀ / 4) (by linarith : r₀ / 4 ≤ 4 * r₀)
  have hswap_cont : Continuous (Function.uncurry fun θ ρ : ℝ ↦ ‖Du (circleMap z₀ ρ θ)‖) :=
    hDu_norm.comp ((continuous_circleMap_prod z₀).comp continuous_swap)
  have hcont_inner : Continuous (fun θ : ℝ ↦ ∫ ρ in (r₀ / 4)..(4 * r₀),
      ‖Du (circleMap z₀ ρ θ)‖) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hswap_cont (r₀ / 4) (4 * r₀)
  have hint8 : IntervalIntegrable (fun θ : ℝ ↦ u (circleMap z₀ (8 * r) θ)) volume (-π) π :=
    (hu_cont.comp (continuous_circleMap z₀ (8 * r))).intervalIntegrable _ _
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦ u (circleMap z₀ r θ)) volume (-π) π :=
    (hu_cont.comp (continuous_circleMap z₀ r)).intervalIntegrable _ _
  have hsub_u : ((2 * π)⁻¹ * ∫ θ in (-π)..π, u (circleMap z₀ (8 * r) θ)) -
      ((2 * π)⁻¹ * ∫ θ in (-π)..π, u (circleMap z₀ r θ)) =
      (2 * π)⁻¹ * ∫ θ in (-π)..π, (u (circleMap z₀ (8 * r) θ) - u (circleMap z₀ r θ)) := by
    rw [intervalIntegral.integral_sub hint8 hint1, mul_sub]
  have hint_le : ∫ θ in (-π)..π, (u (circleMap z₀ (8 * r) θ) - u (circleMap z₀ r θ)) ≤
      ∫ θ in (-π)..π, ∫ ρ in (r₀ / 4)..(4 * r₀), ‖Du (circleMap z₀ ρ θ)‖ := by
    have h1 := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos] : -π ≤ π)
      (((hu_cont.comp (continuous_circleMap z₀ (8 * r))).sub
        (hu_cont.comp (continuous_circleMap z₀ r))).intervalIntegrable (μ := volume) _ _)
      (hcont_inner.intervalIntegrable (μ := volume) _ _)
      fun θ _ ↦ quasisym_radial_pt z₀ hr₀ hr hDu_cont hu_deriv θ
    simpa only [Pi.sub_apply, Function.comp_apply] using h1
  rw [hsub_u, ← hDu_A_eq, ← quasisym_radial_swap hDu_norm z₀ (by linarith : r₀ / 4 ≤ 4 * r₀)]
  exact mul_le_mul_of_nonneg_left hint_le (by positivity)

/-- Smooth annulus modulus estimate on `[r₀ / 4, 4 * r₀]` for a `C¹` function `u` with derivative
`Du` whose values stay within `δ` of `0` on points hitting the inner minimum and within `δ` of
`Lφ` on points hitting the outer maximum. -/
private lemma quasisym_smooth_step (f : ℂ ≃ₜ ℂ) (z₀ : ℂ) {r₀ Lφ δ : ℝ} (hr₀ : 0 < r₀)
    {u : ℂ → ℝ} {Du : ℂ → ℂ →L[ℝ] ℝ}
    (hu_cont : Continuous u) (hDu_cont : Continuous Du)
    (hu_deriv : ∀ z ∈ {z : ℂ | r₀ / 4 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 4 * r₀}, HasFDerivAt u (Du z) z)
    (hinner : ∀ z ∈ {z : ℂ | r₀ / 4 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₀ / 2},
      ‖f z - f z₀‖ ≤ circleMin f z₀ r₀ → u z ≤ δ)
    (houter : ∀ z ∈ {z : ℂ | 2 * r₀ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 4 * r₀},
      circleMax f z₀ r₀ ≤ ‖f z - f z₀‖ → Lφ - u z ≤ δ) :
    Lφ * Real.log 2 ≤ 2 * δ * Real.log 2 +
      (2 + Real.log 2 / (2 * π)) *
        ∫ z in {z : ℂ | r₀ / 4 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 4 * r₀}, ‖Du z‖ / ‖z - z₀‖ ∂volume := by
  set A : Set ℂ := {z : ℂ | r₀ / 4 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 4 * r₀}
  set A₁ : Set ℂ := {z : ℂ | r₀ / 4 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₀ / 2}
  set A₂ : Set ℂ := {z : ℂ | 2 * r₀ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 4 * r₀}
  have hnorm_cont : Continuous (fun z : ℂ ↦ ‖z - z₀‖) := by fun_prop
  have hA₁_sub_A : A₁ ⊆ A := fun z hz ↦ ⟨hz.1, by linarith [hz.2]⟩
  have hA₂_sub_A : A₂ ⊆ A := fun z hz ↦ ⟨by linarith [hz.1], hz.2⟩
  have hA_comp : IsCompact A :=
    IsCompact.of_isClosed_subset (isCompact_closedBall z₀ (4 * r₀))
      ((isClosed_le continuous_const hnorm_cont).inter (isClosed_le hnorm_cont continuous_const))
      fun z hz ↦ by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2
  let uBar : ℝ → ℝ := fun r ↦ (2 * π)⁻¹ * ∫ θ in (-π)..π, u (circleMap z₀ r θ)
  have hu_circ_cont : Continuous (fun p : ℝ × ℝ ↦ u (circleMap z₀ p.1 p.2)) :=
    hu_cont.comp (by simp only [circleMap]; fun_prop)
  have hDu_circ_cont : Continuous (fun p : ℝ × ℝ ↦ ‖Du (circleMap z₀ p.1 p.2)‖) :=
    continuous_norm.comp (hDu_cont.comp (by simp only [circleMap]; fun_prop))
  have huBar_cont : Continuous uBar :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hu_circ_cont (-π) π)
  have hDu_ann_cont : ContinuousOn (fun z : ℂ ↦ ‖Du z‖ / ‖z - z₀‖) A :=
    (continuous_norm.comp hDu_cont).continuousOn.div hnorm_cont.continuousOn fun z hz ↦
      (lt_of_lt_of_le (by positivity) hz.1).ne'
  have hDu_A1_eq : ∫ r in (r₀ / 4)..(r₀ / 2), ∫ θ in (-π)..π, ‖Du (circleMap z₀ r θ)‖ =
      ∫ z in A₁, ‖Du z‖ / ‖z - z₀‖ ∂volume :=
    quasisym_polar_annulus (continuous_norm.comp hDu_cont) z₀ (by positivity) (by linarith)
  have hDu_A2_eq : ∫ s in (2 * r₀)..(4 * r₀), ∫ θ in (-π)..π, ‖Du (circleMap z₀ s θ)‖ =
      ∫ z in A₂, ‖Du z‖ / ‖z - z₀‖ ∂volume :=
    quasisym_polar_annulus (continuous_norm.comp hDu_cont) z₀ (by positivity) (by linarith)
  have hA1_le_A : ∫ z in A₁, ‖Du z‖ / ‖z - z₀‖ ∂volume ≤
      ∫ z in A, ‖Du z‖ / ‖z - z₀‖ ∂volume :=
    setIntegral_mono_set (hDu_ann_cont.integrableOn_compact hA_comp)
      (Eventually.of_forall fun _ ↦ by positivity) hA₁_sub_A.eventuallySubset
  have hA2_le_A : ∫ z in A₂, ‖Du z‖ / ‖z - z₀‖ ∂volume ≤
      ∫ z in A, ‖Du z‖ / ‖z - z₀‖ ∂volume :=
    setIntegral_mono_set (hDu_ann_cont.integrableOn_compact hA_comp)
      (Eventually.of_forall fun _ ↦ by positivity) hA₂_sub_A.eventuallySubset
  -- Inner circles `r ∈ [r₀ / 4, r₀ / 2]`
  have hinner_pt : ∀ r ∈ Icc (r₀ / 4) (r₀ / 2),
      uBar r / r ≤ δ * r⁻¹ + ∫ θ in (-π)..π, ‖Du (circleMap z₀ r θ)‖ := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr.1
    obtain ⟨z_r, hz_r_s, hz_r_le⟩ :=
      exists_mem_sphere_norm_le_circleMin f z₀ hr₀ hr_pos.le (by linarith [hr.2])
    obtain ⟨θ_r, hθ_r, hθ_r_eq⟩ := exists_angle_circleMap_eq hz_r_s
    have hzr_A1 : z_r ∈ A₁ := by
      have hn : ‖z_r - z₀‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz_r_s
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hu_zr : u (circleMap z₀ r θ_r) ≤ δ := by
      rw [hθ_r_eq]; exact hinner z_r hzr_A1 hz_r_le
    have hcirc_A : ∀ θ ∈ Icc (-π) π, circleMap z₀ r θ ∈ A := fun θ _ ↦ by
      simp only [A, Set.mem_ofPred_eq, circleMap_sub_center, norm_circleMap_zero,
        abs_of_pos hr_pos]
      exact ⟨hr.1, by linarith [hr.2]⟩
    have hpt : ∀ θ ∈ Icc (-π) π,
        u (circleMap z₀ r θ) ≤ δ + r * ∫ s in (-π)..π, ‖Du (circleMap z₀ r s)‖ := fun θ hθ ↦ by
      have hftc := norm_sub_circleMap_le hDu_cont z₀ hr_pos hθ_r hθ
        fun s hs ↦ hu_deriv _ (hcirc_A s hs)
      rw [Real.norm_eq_abs] at hftc
      linarith [(le_abs_self _).trans hftc]
    have hint_le : ∫ θ in (-π)..π, u (circleMap z₀ r θ) ≤
        (2 * π) * (δ + r * ∫ s in (-π)..π, ‖Du (circleMap z₀ r s)‖) := by
      have h1 := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos] : -π ≤ π)
        ((hu_cont.comp (continuous_circleMap z₀ r)).intervalIntegrable (μ := volume) _ _)
        intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      simp only [Function.comp_apply] at h1
      linarith
    have hu_le : uBar r ≤ δ + r * ∫ s in (-π)..π, ‖Du (circleMap z₀ r s)‖ := by
      change (2 * π)⁻¹ * ∫ θ in (-π)..π, u (circleMap z₀ r θ) ≤ _
      have h2pi : 0 < 2 * π := by positivity
      calc (2 * π)⁻¹ * ∫ θ in (-π)..π, u (circleMap z₀ r θ)
          ≤ (2 * π)⁻¹ * ((2 * π) * (δ + r * ∫ s in (-π)..π, ‖Du (circleMap z₀ r s)‖)) := by gcongr
        _ = δ + r * ∫ s in (-π)..π, ‖Du (circleMap z₀ r s)‖ := by field_simp [h2pi.ne']
    calc uBar r / r
        ≤ (δ + r * ∫ s in (-π)..π, ‖Du (circleMap z₀ r s)‖) / r := by gcongr
      _ = δ * r⁻¹ + ∫ s in (-π)..π, ‖Du (circleMap z₀ r s)‖ := by field_simp [hr_pos.ne']
  -- Outer circles `s ∈ [2 * r₀, 4 * r₀]`
  have houter_pt : ∀ s ∈ Icc (2 * r₀) (4 * r₀),
      (Lφ - uBar s) / s ≤ δ * s⁻¹ + ∫ θ in (-π)..π, ‖Du (circleMap z₀ s θ)‖ := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs.1
    obtain ⟨z_s, hz_s_s, hz_s_ge⟩ :=
      exists_mem_sphere_circleMax_le_norm f z₀ hr₀ (by linarith [hs.1])
    obtain ⟨θ_s, hθ_s, hθ_s_eq⟩ := exists_angle_circleMap_eq hz_s_s
    have hzs_A2 : z_s ∈ A₂ := by
      have hn : ‖z_s - z₀‖ = s := by simpa [Metric.mem_sphere, dist_eq_norm] using hz_s_s
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hu_zs : Lφ - u (circleMap z₀ s θ_s) ≤ δ := by
      rw [hθ_s_eq]; exact houter z_s hzs_A2 hz_s_ge
    have hcirc_A : ∀ θ ∈ Icc (-π) π, circleMap z₀ s θ ∈ A := fun θ _ ↦ by
      simp only [A, Set.mem_ofPred_eq, circleMap_sub_center, norm_circleMap_zero,
        abs_of_pos hs_pos]
      exact ⟨by linarith [hs.1], hs.2⟩
    have hpt : ∀ θ ∈ Icc (-π) π,
        Lφ - u (circleMap z₀ s θ) ≤
          δ + s * ∫ θ' in (-π)..π, ‖Du (circleMap z₀ s θ')‖ := fun θ hθ ↦ by
      have hftc := norm_sub_circleMap_le hDu_cont z₀ hs_pos hθ hθ_s
        fun θ' hθ' ↦ hu_deriv _ (hcirc_A θ' hθ')
      rw [Real.norm_eq_abs] at hftc
      linarith [(le_abs_self _).trans hftc]
    have hint_le : ∫ θ in (-π)..π, (Lφ - u (circleMap z₀ s θ)) ≤
        (2 * π) * (δ + s * ∫ θ' in (-π)..π, ‖Du (circleMap z₀ s θ')‖) := by
      have h1 := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos] : -π ≤ π)
        ((continuous_const.sub (hu_cont.comp (continuous_circleMap z₀ s))).intervalIntegrable
          (μ := volume) _ _)
        intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      simp only [Pi.sub_apply, Function.comp_apply] at h1
      linarith
    have hsub_int : ∫ θ in (-π)..π, (Lφ - u (circleMap z₀ s θ)) = (2 * π) * (Lφ - uBar s) := by
      have hint_u : IntervalIntegrable (fun θ : ℝ ↦ u (circleMap z₀ s θ)) volume (-π) π :=
        (hu_cont.comp (continuous_circleMap z₀ s)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_u,
        intervalIntegral.integral_const, smul_eq_mul]
      change (π - -π) * Lφ - ∫ θ in (-π)..π, u (circleMap z₀ s θ) =
        (2 * π) * (Lφ - (2 * π)⁻¹ * ∫ θ in (-π)..π, u (circleMap z₀ s θ))
      have h2pi : 2 * π ≠ 0 := by positivity
      field_simp [h2pi]; ring
    have hu_le : Lφ - uBar s ≤ δ + s * ∫ θ' in (-π)..π, ‖Du (circleMap z₀ s θ')‖ := by
      rw [hsub_int] at hint_le
      exact le_of_mul_le_mul_left hint_le (by positivity)
    calc (Lφ - uBar s) / s
        ≤ (δ + s * ∫ θ' in (-π)..π, ‖Du (circleMap z₀ s θ')‖) / s := by gcongr
      _ = δ * s⁻¹ + ∫ θ' in (-π)..π, ‖Du (circleMap z₀ s θ')‖ := by field_simp [hs_pos.ne']
  -- Radial jump `uBar (8 * r) - uBar r`
  have hradial_pt : ∀ r ∈ Icc (r₀ / 4) (r₀ / 2),
      uBar (8 * r) - uBar r ≤ (2 * π)⁻¹ * ∫ z in A, ‖Du z‖ / ‖z - z₀‖ ∂volume := fun r hr ↦
    quasisym_smooth_radial_jump z₀ hr₀ hr hu_cont hDu_cont hu_deriv
  -- Integrate all three bounds over `[r₀ / 4, r₀ / 2]` and combine.
  have hlog_int : ∫ r in (r₀ / 4)..(r₀ / 2), r⁻¹ = Real.log 2 := by
    rw [integral_inv_of_pos (by positivity) (by positivity)]
    congr 1; field_simp [hr₀.ne']; norm_num
  have hlog_int2 : ∫ s in (2 * r₀)..(4 * r₀), s⁻¹ = Real.log 2 := by
    rw [integral_inv_of_pos (by positivity) (by positivity)]
    congr 1; field_simp [hr₀.ne']; norm_num
  have hcont_uBar_div : ContinuousOn (fun r : ℝ ↦ uBar r / r) (Icc (r₀ / 4) (r₀ / 2)) :=
    huBar_cont.continuousOn.div continuousOn_id fun r hr ↦
      (lt_of_lt_of_le (by positivity) hr.1).ne'
  have hcont_inv : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc (r₀ / 4) (r₀ / 2)) :=
    continuousOn_id.inv₀ fun r hr ↦ (lt_of_lt_of_le (by positivity) hr.1).ne'
  have hcont_circ_int : Continuous (fun r : ℝ ↦ ∫ θ in (-π)..π, ‖Du (circleMap z₀ r θ)‖) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hDu_circ_cont (-π) π
  have hI1 : ∫ r in (r₀ / 4)..(r₀ / 2), uBar r / r ≤
      δ * Real.log 2 + ∫ z in A, ‖Du z‖ / ‖z - z₀‖ ∂volume := by
    have h := intervalIntegral.integral_mono_on (by linarith : r₀ / 4 ≤ r₀ / 2)
      (hcont_uBar_div.intervalIntegrable_of_Icc (μ := volume) (by linarith))
      (((continuousOn_const.mul hcont_inv).add
        hcont_circ_int.continuousOn).intervalIntegrable_of_Icc (μ := volume) (by linarith))
      hinner_pt
    simp only [Pi.add_apply, Pi.mul_apply] at h
    rw [intervalIntegral.integral_add
      ((hcont_inv.intervalIntegrable_of_Icc (μ := volume) (by linarith)).const_mul δ)
      (hcont_circ_int.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hlog_int, hDu_A1_eq] at h
    linarith
  have hI2 : ∫ r in (r₀ / 4)..(r₀ / 2), (Lφ - uBar (8 * r)) / r ≤
      δ * Real.log 2 + ∫ z in A, ‖Du z‖ / ‖z - z₀‖ ∂volume := by
    have hcov : ∫ r in (r₀ / 4)..(r₀ / 2), (Lφ - uBar (8 * r)) / r =
        ∫ s in (2 * r₀)..(4 * r₀), (Lφ - uBar s) / s := by
      have h1 : ∀ r : ℝ, (Lφ - uBar (8 * r)) / r =
          (8 : ℝ) * ((Lφ - uBar (8 * r)) / (8 * r)) := fun r ↦ by ring
      simp_rw [h1, intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_comp_mul_left (f := fun s : ℝ ↦ (Lφ - uBar s) / s)
        (by norm_num : (8 : ℝ) ≠ 0)]
      rw [smul_eq_mul, mul_inv_cancel_left₀ (by norm_num : (8 : ℝ) ≠ 0)]
      congr 1 <;> ring
    rw [hcov]
    have hcont_out : ContinuousOn (fun s : ℝ ↦ (Lφ - uBar s) / s) (Icc (2 * r₀) (4 * r₀)) :=
      (continuousOn_const.sub huBar_cont.continuousOn).div continuousOn_id
        fun s hs ↦ (lt_of_lt_of_le (by positivity) hs.1).ne'
    have hcont_inv2 : ContinuousOn (fun s : ℝ ↦ s⁻¹) (Icc (2 * r₀) (4 * r₀)) :=
      continuousOn_id.inv₀ fun s hs ↦ (lt_of_lt_of_le (by positivity) hs.1).ne'
    have h := intervalIntegral.integral_mono_on (by linarith : 2 * r₀ ≤ 4 * r₀)
      (hcont_out.intervalIntegrable_of_Icc (μ := volume) (by linarith))
      (((continuousOn_const.mul hcont_inv2).add
        hcont_circ_int.continuousOn).intervalIntegrable_of_Icc (μ := volume) (by linarith))
      houter_pt
    simp only [Pi.add_apply, Pi.mul_apply] at h
    rw [intervalIntegral.integral_add
      ((hcont_inv2.intervalIntegrable_of_Icc (μ := volume) (by linarith)).const_mul δ)
      (hcont_circ_int.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hlog_int2, hDu_A2_eq] at h
    linarith
  have hcont_rad : ContinuousOn (fun r : ℝ ↦ (uBar (8 * r) - uBar r) / r)
      (Icc (r₀ / 4) (r₀ / 2)) :=
    ((huBar_cont.comp (continuous_const.mul continuous_id)).continuousOn.sub
      huBar_cont.continuousOn).div continuousOn_id
      fun r hr ↦ (lt_of_lt_of_le (by positivity) hr.1).ne'
  have hI3 : ∫ r in (r₀ / 4)..(r₀ / 2), (uBar (8 * r) - uBar r) / r ≤
      (Real.log 2 / (2 * π)) * ∫ z in A, ‖Du z‖ / ‖z - z₀‖ ∂volume := by
    have hpt3 : ∀ r ∈ Icc (r₀ / 4) (r₀ / 2), (uBar (8 * r) - uBar r) / r ≤
        ((2 * π)⁻¹ * ∫ z in A, ‖Du z‖ / ‖z - z₀‖ ∂volume) * r⁻¹ := fun r hr ↦ by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hradial_pt r hr) (inv_nonneg.mpr (by linarith [hr.1]))
    have h := intervalIntegral.integral_mono_on (by linarith : r₀ / 4 ≤ r₀ / 2)
      (hcont_rad.intervalIntegrable_of_Icc (μ := volume) (by linarith))
      ((continuousOn_const.mul hcont_inv).intervalIntegrable_of_Icc (μ := volume) (by linarith))
      hpt3
    simp only [Pi.mul_apply] at h
    rw [intervalIntegral.integral_const_mul, hlog_int] at h
    have hcoeff : ((2 * π)⁻¹ * ∫ z in A, ‖Du z‖ / ‖z - z₀‖ ∂volume) * Real.log 2 =
        (Real.log 2 / (2 * π)) * ∫ z in A, ‖Du z‖ / ‖z - z₀‖ ∂volume := by ring
    linarith
  have hsum_eq : Lφ * Real.log 2 =
      (∫ r in (r₀ / 4)..(r₀ / 2), uBar r / r) +
      (∫ r in (r₀ / 4)..(r₀ / 2), (uBar (8 * r) - uBar r) / r) +
      (∫ r in (r₀ / 4)..(r₀ / 2), (Lφ - uBar (8 * r)) / r) := by
    have hcont_out8 : ContinuousOn (fun r : ℝ ↦ (Lφ - uBar (8 * r)) / r)
        (Icc (r₀ / 4) (r₀ / 2)) :=
      (continuousOn_const.sub
        (huBar_cont.comp (continuous_const.mul continuous_id)).continuousOn).div
        continuousOn_id fun r hr ↦ (lt_of_lt_of_le (by positivity) hr.1).ne'
    have h1 := hcont_uBar_div.intervalIntegrable_of_Icc (μ := volume) (by linarith)
    have h2 := hcont_rad.intervalIntegrable_of_Icc (μ := volume) (by linarith)
    have h3 := hcont_out8.intervalIntegrable_of_Icc (μ := volume) (by linarith)
    rw [← intervalIntegral.integral_add h1 h2, ← intervalIntegral.integral_add (h1.add h2) h3]
    have hpt_id : ∀ r : ℝ, uBar r / r + (uBar (8 * r) - uBar r) / r +
        (Lφ - uBar (8 * r)) / r = Lφ * r⁻¹ := fun r ↦ by ring
    simp_rw [hpt_id, intervalIntegral.integral_const_mul, hlog_int]
  linarith

/-- Cauchy–Schwarz + quasiconformal area bound for `∫⁻ z in A, ofReal (‖Dv z‖ / ‖z - z₀‖)`. -/
private lemma quasisym_weak_deriv_bound {K : ℝ} {f : ℂ ≃ₜ ℂ}
    (hf : IsQuasiconformalHomeomorphOn K f Set.univ Set.univ) (z₀ : ℂ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {ψ : ℝ → ℝ} {Dv : ℂ → ℂ →L[ℝ] ℝ}
    (hψ_bounds : ∀ t, 0 ≤ ψ t ∧ ψ t ≤ 1)
    (hψ_le : ∀ t ≤ Real.log (circleMin f z₀ r₀), ψ t = 0)
    (hψ_ge : ∀ t ≥ Real.log (circleMax f z₀ r₀), ψ t = 0)
    (hDv_meas : AEMeasurable (fun z : ℂ ↦ ENNReal.ofReal ‖Dv z‖)
      (volume.restrict {z : ℂ | r₀ / 4 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 4 * r₀}))
    (hDv_le : ∀ z ∈ {z : ℂ | r₀ / 4 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 4 * r₀},
      ‖Dv z‖ ≤ |ψ (Real.log ‖f z - f z₀‖)| * ‖f z - f z₀‖⁻¹ * ‖fderiv ℝ (f : ℂ → ℂ) z‖) :
    ∫⁻ z in {z : ℂ | r₀ / 4 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 4 * r₀},
        ENNReal.ofReal (‖Dv z‖ / ‖z - z₀‖) ∂volume ≤
      ENNReal.ofReal (4 * π * Real.sqrt
        (Real.log 2 * K * Real.log (circleMax f z₀ r₀ / circleMin f z₀ r₀))) := by
  set m := circleMin f z₀ r₀
  set M := circleMax f z₀ r₀
  set L := Real.log (M / m)
  set A : Set ℂ := {z : ℂ | r₀ / 4 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 4 * r₀}
  have hm_pos : 0 < m := circleMin_pos f z₀ hr₀
  have hm_le_M : m ≤ M := circleMin_le_circleMax f z₀ hr₀.le
  have hM_pos : 0 < M := lt_of_lt_of_le hm_pos hm_le_M
  have hL_nonneg : 0 ≤ L := Real.log_nonneg ((one_le_div hm_pos).mpr hm_le_M)
  have hK0 : 0 ≤ K := zero_le_one.trans hf.one_le
  have hnorm_cont : Continuous (fun z : ℂ ↦ ‖z - z₀‖) := by fun_prop
  have hA_meas : MeasurableSet A :=
    ((isClosed_le continuous_const hnorm_cont).inter
      (isClosed_le hnorm_cont continuous_const)).measurableSet
  have hmeas_inv : AEMeasurable (fun z : ℂ ↦ ENNReal.ofReal (‖z - z₀‖⁻¹)) (volume.restrict A) :=
    hnorm_cont.measurable.inv.aemeasurable.ennreal_ofReal
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict A)
    Real.HolderConjugate.two_two hmeas_inv hDv_meas
  have hfac1 : (∫⁻ z in A, ENNReal.ofReal (‖z - z₀‖⁻¹) ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (8 * π * Real.log 2)) := by
    have hpow : ∀ z : ℂ, ENNReal.ofReal (‖z - z₀‖⁻¹) ^ (2 : ℝ) =
        ENNReal.ofReal ((‖z - z₀‖ ^ 2)⁻¹) := fun z ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two, inv_pow]
    simp_rw [hpow]
    rw [lintegral_annulus_inv_norm_sq z₀ (by positivity) (by linarith)]
    have hratio : (4 * r₀) / (r₀ / 4) = (2 : ℝ) ^ (4 : ℕ) := by field_simp [hr₀.ne']; norm_num
    rw [hratio, Real.log_pow, Nat.cast_ofNat,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
    congr 2; ring
  have hfac2 : (∫⁻ z in A, ENNReal.ofReal ‖Dv z‖ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (2 * π * K * L)) := by
    set U : Set ℂ := {z : ℂ | m < ‖f z - f z₀‖ ∧ ‖f z - f z₀‖ < M}
    have hfnorm_cont : Continuous (fun z : ℂ ↦ ‖f z - f z₀‖) := by fun_prop
    have hU_meas : MeasurableSet U :=
      ((isOpen_lt continuous_const hfnorm_cont).inter
        (isOpen_lt hfnorm_cont continuous_const)).measurableSet
    have hpt_ae : ∀ᵐ z : ℂ ∂volume.restrict A,
        ENNReal.ofReal ‖Dv z‖ ^ (2 : ℝ) ≤
          ENNReal.ofReal K *
            U.indicator (fun z : ℂ ↦ ENNReal.ofReal (complexJacobian (f : ℂ → ℂ) z) *
              ENNReal.ofReal ((‖f z - f z₀‖ ^ 2)⁻¹)) z := by
      have hbel : ∀ᵐ z : ℂ ∂volume,
          ‖planarWirtingerDerivBar (f : ℂ → ℂ) z‖ ≤
            beltramiEccentricity K * ‖planarWirtingerDeriv (f : ℂ → ℂ) z‖ := by
        simpa only [Measure.restrict_univ] using hf.ae_norm_planarWirtingerDerivBar_le
      have hJpos : ∀ᵐ z : ℂ ∂volume, 0 < complexJacobian (f : ℂ → ℂ) z := by
        simpa only [Measure.restrict_univ] using hf.ae_complexJacobian_pos
      rw [ae_restrict_iff' hA_meas]
      filter_upwards [hbel, hJpos] with z hbelz hJpz hzA
      have hz_ne : z ≠ z₀ := fun h ↦ by
        have h1 := hzA.1; rw [h, sub_self, norm_zero] at h1; linarith
      have hfz_pos : 0 < ‖f z - f z₀‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hz_ne (f.injective h))
      have hDvz := hDv_le z hzA
      rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
      by_cases hzU : z ∈ U
      · rw [Set.indicator_of_mem hzU, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hK0]
        refine ENNReal.ofReal_le_ofReal ?_
        have hψ1 : |ψ (Real.log ‖f z - f z₀‖)| ≤ 1 := by
          rw [abs_of_nonneg (hψ_bounds _).1]; exact (hψ_bounds _).2
        have hDv_le' : ‖Dv z‖ ≤ ‖f z - f z₀‖⁻¹ * ‖fderiv ℝ (f : ℂ → ℂ) z‖ := by
          calc ‖Dv z‖ ≤ |ψ (Real.log ‖f z - f z₀‖)| * ‖f z - f z₀‖⁻¹ *
                ‖fderiv ℝ (f : ℂ → ℂ) z‖ := hDvz
            _ ≤ 1 * ‖f z - f z₀‖⁻¹ * ‖fderiv ℝ (f : ℂ → ℂ) z‖ := by gcongr
            _ = ‖f z - f z₀‖⁻¹ * ‖fderiv ℝ (f : ℂ → ℂ) z‖ := by rw [one_mul]
        have hsq1 : ‖Dv z‖ ^ 2 ≤ (‖f z - f z₀‖ ^ 2)⁻¹ * ‖fderiv ℝ (f : ℂ → ℂ) z‖ ^ 2 := by
          calc ‖Dv z‖ ^ 2 ≤ (‖f z - f z₀‖⁻¹ * ‖fderiv ℝ (f : ℂ → ℂ) z‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hDv_le' 2
            _ = (‖f z - f z₀‖ ^ 2)⁻¹ * ‖fderiv ℝ (f : ℂ → ℂ) z‖ ^ 2 := by rw [mul_pow, inv_pow]
        have hqc := sq_norm_fderiv_le_mul_complexJacobian hf.one_le hbelz
        calc ‖Dv z‖ ^ 2
            ≤ (‖f z - f z₀‖ ^ 2)⁻¹ * (K * complexJacobian (f : ℂ → ℂ) z) :=
              hsq1.trans (mul_le_mul_of_nonneg_left hqc (by positivity))
          _ = K * (complexJacobian (f : ℂ → ℂ) z * (‖f z - f z₀‖ ^ 2)⁻¹) := by ring
      · rw [Set.indicator_of_notMem hzU, mul_zero]
        have hψ0 : ψ (Real.log ‖f z - f z₀‖) = 0 := by
          have hnot : ¬ (m < ‖f z - f z₀‖ ∧ ‖f z - f z₀‖ < M) := hzU
          by_cases hle : ‖f z - f z₀‖ ≤ m
          · exact hψ_le _ (Real.log_le_log hfz_pos hle)
          · push Not at hle
            have hge : M ≤ ‖f z - f z₀‖ := not_lt.mp fun hlt ↦ hnot ⟨hle, hlt⟩
            exact hψ_ge _ (Real.log_le_log hM_pos hge)
        rw [hψ0, abs_zero, zero_mul, zero_mul] at hDvz
        have h0 : ‖Dv z‖ = 0 := le_antisymm hDvz (norm_nonneg _)
        simp [h0]
    have hsq_le : ∫⁻ z in A, ENNReal.ofReal ‖Dv z‖ ^ (2 : ℝ) ∂volume ≤
        ENNReal.ofReal (2 * π * K * L) := by
      have hdiff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ (f : ℂ → ℂ) z := by
        simpa only [Measure.restrict_univ] using hf.ae_differentiableAt
      have hJnn : ∀ᵐ z : ℂ ∂volume, 0 ≤ complexJacobian (f : ℂ → ℂ) z := by
        have h : ∀ᵐ z : ℂ ∂volume, 0 < complexJacobian (f : ℂ → ℂ) z := by
          simpa only [Measure.restrict_univ] using hf.ae_complexJacobian_pos
        exact h.mono fun _ hp ↦ hp.le
      calc ∫⁻ z in A, ENNReal.ofReal ‖Dv z‖ ^ (2 : ℝ) ∂volume
          ≤ ∫⁻ z in A, ENNReal.ofReal K *
              U.indicator (fun z : ℂ ↦ ENNReal.ofReal (complexJacobian (f : ℂ → ℂ) z) *
                ENNReal.ofReal ((‖f z - f z₀‖ ^ 2)⁻¹)) z ∂volume :=
            lintegral_mono_ae hpt_ae
        _ = ENNReal.ofReal K * ∫⁻ z in A,
              U.indicator (fun z : ℂ ↦ ENNReal.ofReal (complexJacobian (f : ℂ → ℂ) z) *
                ENNReal.ofReal ((‖f z - f z₀‖ ^ 2)⁻¹)) z ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal K * ∫⁻ z in U,
              ENNReal.ofReal (complexJacobian (f : ℂ → ℂ) z) *
                ENNReal.ofReal ((‖f z - f z₀‖ ^ 2)⁻¹) ∂volume := by
            refine mul_le_mul_of_nonneg_left ?_ bot_le
            rw [← lintegral_indicator hU_meas]
            exact setLIntegral_le_lintegral A _
        _ ≤ ENNReal.ofReal K *
              ∫⁻ w in f '' U, ENNReal.ofReal ((‖w - f z₀‖ ^ 2)⁻¹) ∂volume := by
            refine mul_le_mul_of_nonneg_left ?_ bot_le
            exact lintegral_complexJacobian_mul_le hU_meas f.injective.injOn
              (ae_restrict_of_ae hdiff) (ae_restrict_of_ae hJnn)
              (fun w : ℂ ↦ ENNReal.ofReal ((‖w - f z₀‖ ^ 2)⁻¹))
        _ ≤ ENNReal.ofReal K *
              ∫⁻ w in {w : ℂ | m ≤ ‖w - f z₀‖ ∧ ‖w - f z₀‖ ≤ M},
                ENNReal.ofReal ((‖w - f z₀‖ ^ 2)⁻¹) ∂volume := by
            refine mul_le_mul_of_nonneg_left ?_ bot_le
            refine lintegral_mono_set ?_
            rintro w ⟨z, hzU, rfl⟩
            exact ⟨hzU.1.le, hzU.2.le⟩
        _ = ENNReal.ofReal (2 * π * K * L) := by
            rw [lintegral_annulus_inv_norm_sq (f z₀) hm_pos hm_le_M, ← ENNReal.ofReal_mul hK0]
            congr 1; ring
    calc (∫⁻ z in A, ENNReal.ofReal ‖Dv z‖ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (2 * π * K * L)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hsq_le (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt (2 * π * K * L)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
  calc ∫⁻ z in A, ENNReal.ofReal (‖Dv z‖ / ‖z - z₀‖) ∂volume
      = ∫⁻ z in A, ENNReal.ofReal (‖z - z₀‖⁻¹) * ENNReal.ofReal ‖Dv z‖ ∂volume := by
        refine lintegral_congr fun z ↦ ?_
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
    _ ≤ (∫⁻ z in A, ENNReal.ofReal (‖z - z₀‖⁻¹) ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) *
          (∫⁻ z in A, ENNReal.ofReal ‖Dv z‖ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) := by
        simpa only [one_div, Pi.mul_apply] using hcs
    _ ≤ ENNReal.ofReal (Real.sqrt (8 * π * Real.log 2)) *
          ENNReal.ofReal (Real.sqrt (2 * π * K * L)) := by
        rw [hfac1]; gcongr
    _ = ENNReal.ofReal (4 * π * Real.sqrt (Real.log 2 * K * L)) := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (by positivity)]
        congr 1
        have hprod : 8 * π * Real.log 2 * (2 * π * K * L) =
            (4 * π) ^ 2 * (Real.log 2 * K * L) := by ring
        rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- **Global Quasisymmetry Theorem**: for every global analytic `K`-quasiconformal homeomorphism
`f : ℂ ≃ₜ ℂ`, every center `z₀ ∈ ℂ`, and every radius `r₀ > 0`,
`circleMax f z₀ r₀ ≤ Real.exp (quasisymConst * K) * circleMin f z₀ r₀`. -/
theorem circleMax_le_exp_mul_circleMin {K : ℝ} {f : ℂ ≃ₜ ℂ}
    (hf : IsQuasiconformalHomeomorphOn K f Set.univ Set.univ) (z₀ : ℂ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    circleMax f z₀ r₀ ≤ Real.exp (quasisymConst * K) * circleMin f z₀ r₀ := by
  set m := circleMin f z₀ r₀
  set M := circleMax f z₀ r₀
  have hm_pos : 0 < m := circleMin_pos f z₀ hr₀
  have hm_le_M : m ≤ M := circleMin_le_circleMax f z₀ hr₀.le
  have hM_pos : 0 < M := lt_of_lt_of_le hm_pos hm_le_M
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < quasisymConst := by rw [quasisymConst]; positivity
  rcases eq_or_lt_of_le hm_le_M with hmM | hm_lt_M
  · rw [← hmM]
    have h1 : 1 ≤ Real.exp (quasisymConst * K) :=
      Real.one_le_exp (mul_nonneg hC_pos.le (zero_le_one.trans hf.one_le))
    nlinarith
  set L : ℝ := Real.log (M / m)
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hm_pos).mpr hm_lt_M)
  suffices hL_le : L ≤ quasisymConst * K by
    have hexp := Real.exp_le_exp.mpr hL_le
    rw [Real.exp_log (div_pos hM_pos hm_pos), div_le_iff₀ hm_pos] at hexp
    exact hexp
  set α : ℝ := 2 + Real.log 2 / (2 * π)
  have hα_pos : 0 < α := by positivity
  have hnorm_cont : Continuous (fun z : ℂ ↦ ‖z - z₀‖) := by fun_prop
  have h_eps : ∀ ε : ℝ, 0 < ε → ε < L / 4 →
      (L - 2 * ε) * Real.log 2 ≤ α * (4 * π * Real.sqrt (Real.log 2 * K * L)) := by
    intro ε hε hε_lt
    set a := Real.log m
    set b := Real.log M
    have hba : b - a = L := (Real.log_div hM_pos.ne' hm_pos.ne').symm
    obtain ⟨φ, ψ, hφ_c1, _, hφ_deriv, hψ_bounds, hφ_le_a, hφ_ge_b, hφ_b⟩ :=
      exists_smooth_ramp (a := a) (b := b) (ε := ε) hε (hba.symm ▸ hε_lt)
    set Lφ := φ b
    have hLφ_ge : L - 2 * ε ≤ Lφ := hba ▸ hφ_b
    let g : ℂ → ℝ := fun w ↦ φ (Real.log ‖w - f z₀‖)
    let W : Set ℂ := ({f z₀}ᶜ : Set ℂ)
    have hW_open : IsOpen W := isOpen_compl_singleton
    have hg_c1 : ContDiffOn ℝ 1 g W := by
      have hsub : ContDiffOn ℝ 1 (fun w : ℂ ↦ w - f z₀) W :=
        (contDiff_id.sub contDiff_const).contDiffOn
      have hmaps : MapsTo (fun w : ℂ ↦ w - f z₀) W ({0}ᶜ : Set ℂ) := fun w hw ↦
        sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hw)
      exact hφ_c1.comp_contDiffOn (contDiffOn_log_norm_compl_zero.comp hsub hmaps)
    have hg_fderiv_bound : ∀ w ∈ W,
        ‖fderiv ℝ g w‖ ≤ |ψ (Real.log ‖w - f z₀‖)| * ‖w - f z₀‖⁻¹ := fun w hw ↦ by
      have hne : w - f z₀ ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hw)
      have h1 : HasFDerivAt (fun y : ℂ ↦ Real.log ‖y - f z₀‖)
          ((fderiv ℝ (fun z : ℂ ↦ Real.log ‖z‖) (w - f z₀)).comp
            (ContinuousLinearMap.id ℝ ℂ)) w := by
        have hln := (hasFDerivAt_log_norm hne).differentiableAt.hasFDerivAt
        have htr : HasFDerivAt (fun y : ℂ ↦ y - f z₀) (ContinuousLinearMap.id ℝ ℂ) w :=
          (hasFDerivAt_id w).sub_const (f z₀)
        exact hln.comp w htr
      have h2 : HasFDerivAt g
          (ψ (Real.log ‖w - f z₀‖) •
            ((fderiv ℝ (fun z : ℂ ↦ Real.log ‖z‖) (w - f z₀)).comp
              (ContinuousLinearMap.id ℝ ℂ))) w :=
        (hφ_deriv (Real.log ‖w - f z₀‖)).comp_hasFDerivAt w h1
      rw [h2.fderiv, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.comp_id]
      exact mul_le_mul_of_nonneg_left (norm_fderiv_log_norm_le hne) (abs_nonneg _)
    let Ω : Opens ℂ := ⟨({z₀}ᶜ : Set ℂ), isOpen_compl_singleton⟩
    have hf_maps : MapsTo (f : ℂ → ℂ) Ω W := fun z hz ↦ by
      simp only [W, Set.mem_compl_singleton_iff]
      exact fun heq ↦ Set.mem_compl_singleton_iff.mp hz (f.injective heq)
    let v : ℂ → ℝ := fun z ↦ g (f z)
    let Dv : ℂ → ℂ →L[ℝ] ℝ := fun z ↦ (fderiv ℝ g (f z)).comp (fderiv ℝ (f : ℂ → ℂ) z)
    have hv_weak : TauCeti.HasWeakFDerivOn volume Ω v Dv :=
      (hf.hasWeakFDerivOn.mono (le_top : Ω ≤ ⊤)).contDiffOn_comp f.continuous.continuousOn
        hW_open hg_c1 hf_maps
    have hv_cont : ContinuousOn v Ω :=
      hg_c1.continuousOn.comp f.continuous.continuousOn hf_maps
    let V : Opens ℂ := ⟨{z : ℂ | r₀ / 8 < ‖z - z₀‖ ∧ ‖z - z₀‖ < 8 * r₀},
      (isOpen_lt continuous_const hnorm_cont).inter (isOpen_lt hnorm_cont continuous_const)⟩
    have hV_cl_sub_ann : closure (V : Set ℂ) ⊆
        {z : ℂ | r₀ / 8 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 8 * r₀} :=
      closure_minimal (fun z hz ↦ ⟨hz.1.le, hz.2.le⟩)
        ((isClosed_le continuous_const hnorm_cont).inter (isClosed_le hnorm_cont continuous_const))
    have hVc : IsCompact (closure (V : Set ℂ)) :=
      IsCompact.of_isClosed_subset (isCompact_closedBall z₀ (8 * r₀)) isClosed_closure
        fun z hz ↦ by simpa [Metric.mem_closedBall, dist_eq_norm] using (hV_cl_sub_ann hz).2
    have hVΩ : closure (V : Set ℂ) ⊆ (Ω : Set ℂ) := fun z hz ↦ by
      simp only [Ω, Opens.coe_mk, Set.mem_compl_singleton_iff]
      intro hzz
      have hge := (hV_cl_sub_ann hz).1
      rw [hzz, sub_self, norm_zero] at hge
      linarith
    obtain ⟨vn, Dn, hvn_cont, hDn_cont, hvn_deriv, hvn_unif, hDn_L1⟩ :=
      exists_smooth_approx_of_isCompact_closure hv_weak hv_cont V hVc hVΩ
    set A : Set ℂ := {z : ℂ | r₀ / 4 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 4 * r₀}
    have hA_sub_V : A ⊆ (V : Set ℂ) := fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hA_sub_clV : A ⊆ closure (V : Set ℂ) := hA_sub_V.trans subset_closure
    have hA_meas : MeasurableSet A :=
      ((isClosed_le continuous_const hnorm_cont).inter
        (isClosed_le hnorm_cont continuous_const)).measurableSet
    have hA_comp : IsCompact A :=
      IsCompact.of_isClosed_subset (isCompact_closedBall z₀ (4 * r₀))
        ((isClosed_le continuous_const hnorm_cont).inter (isClosed_le hnorm_cont continuous_const))
        fun z hz ↦ by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2
    have hDloc := hv_weak.locallyIntegrableOn_deriv.integrableOn_compact_subset hVΩ hVc
    have hDv_lintegral_le :
        ∫⁻ z in A, ENNReal.ofReal (‖Dv z‖ / ‖z - z₀‖) ∂volume ≤
          ENNReal.ofReal (4 * π * Real.sqrt (Real.log 2 * K * L)) :=
      quasisym_weak_deriv_bound hf z₀ hr₀ hψ_bounds
        (fun t ht ↦ (hφ_le_a t ht).2) (fun t ht ↦ (hφ_ge_b t ht).2)
        (hDloc.mono_set hA_sub_clV).aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal
        fun z hz ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hg_fderiv_bound (f z) (hf_maps (hVΩ (hA_sub_clV hz))))
            (norm_nonneg _))
    -- Pass `n → ∞` using uniform convergence of `vn` and `L¹` convergence of `Dn`.
    have hLφ_bound : Lφ * Real.log 2 ≤ α * (4 * π * Real.sqrt (Real.log 2 * K * L)) := by
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      set δ : ℝ := η / (4 * Real.log 2)
      have hδ_pos : 0 < δ := by positivity
      have hev1 : ∀ᶠ n in atTop, ∀ z ∈ A, |vn n z - v z| ≤ δ := by
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp hvn_unif δ hδ_pos] with n hn z hz
        have h := hn z (hA_sub_clV hz)
        rw [Real.dist_eq, abs_sub_comm] at h
        exact h.le
      have hev2 : ∀ᶠ n in atTop,
          ∫⁻ z in V, ‖Dn n z - Dv z‖ₑ ∂volume <
            ENNReal.ofReal (η / (2 * α * (4 / r₀))) :=
        hDn_L1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
      obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
      have hDn_ann_cont : ContinuousOn (fun z : ℂ ↦ ‖Dn n z‖ / ‖z - z₀‖) A :=
        (continuous_norm.comp (hDn_cont n)).continuousOn.div hnorm_cont.continuousOn fun z hz ↦
          (lt_of_lt_of_le (by positivity) hz.1).ne'
      have hDn_int : IntegrableOn (fun z : ℂ ↦ ‖Dn n z‖ / ‖z - z₀‖) A volume :=
        hDn_ann_cont.integrableOn_compact hA_comp
      have hDn_le : ENNReal.ofReal (∫ z in A, ‖Dn n z‖ / ‖z - z₀‖ ∂volume) ≤
          ENNReal.ofReal (4 * π * Real.sqrt (Real.log 2 * K * L)) +
            ENNReal.ofReal (4 / r₀) * ∫⁻ z in V, ‖Dn n z - Dv z‖ₑ ∂volume := by
        rw [ofReal_integral_eq_lintegral_ofReal hDn_int
          (Eventually.of_forall fun _ ↦ by positivity)]
        have htri : ∀ z ∈ A, ENNReal.ofReal (‖Dn n z‖ / ‖z - z₀‖) ≤
            ENNReal.ofReal (‖Dv z‖ / ‖z - z₀‖) + ENNReal.ofReal (4 / r₀) * ‖Dn n z - Dv z‖ₑ := by
          intro z hz
          have hz_pos : 0 < ‖z - z₀‖ := lt_of_lt_of_le (by positivity) hz.1
          have hinv_le : ‖z - z₀‖⁻¹ ≤ 4 / r₀ := by
            rw [inv_le_comm₀ hz_pos (by positivity)]
            simpa [div_eq_mul_inv] using hz.1
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hnorm_le : ‖Dn n z‖ ≤ ‖Dv z‖ + ‖Dn n z - Dv z‖ := norm_le_insert' _ _
          calc ‖Dn n z‖ / ‖z - z₀‖
              ≤ (‖Dv z‖ + ‖Dn n z - Dv z‖) / ‖z - z₀‖ := by gcongr
            _ = ‖Dv z‖ / ‖z - z₀‖ + ‖z - z₀‖⁻¹ * ‖Dn n z - Dv z‖ := by ring
            _ ≤ ‖Dv z‖ / ‖z - z₀‖ + (4 / r₀) * ‖Dn n z - Dv z‖ := by gcongr
        have hmeas_div :
            AEMeasurable (fun z : ℂ ↦ ENNReal.ofReal (‖Dv z‖ / ‖z - z₀‖)) (volume.restrict A) :=
          ((hDloc.mono_set hA_sub_clV).aestronglyMeasurable.norm.aemeasurable.div
            hnorm_cont.measurable.aemeasurable).ennreal_ofReal
        calc ∫⁻ z in A, ENNReal.ofReal (‖Dn n z‖ / ‖z - z₀‖) ∂volume
            ≤ ∫⁻ z in A, (ENNReal.ofReal (‖Dv z‖ / ‖z - z₀‖) +
                ENNReal.ofReal (4 / r₀) * ‖Dn n z - Dv z‖ₑ) ∂volume :=
              setLIntegral_mono_ae' hA_meas (Eventually.of_forall htri)
          _ = (∫⁻ z in A, ENNReal.ofReal (‖Dv z‖ / ‖z - z₀‖) ∂volume) +
                ENNReal.ofReal (4 / r₀) * ∫⁻ z in A, ‖Dn n z - Dv z‖ₑ ∂volume := by
              rw [lintegral_add_left' hmeas_div,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          _ ≤ ENNReal.ofReal (4 * π * Real.sqrt (Real.log 2 * K * L)) +
                ENNReal.ofReal (4 / r₀) * ∫⁻ z in V, ‖Dn n z - Dv z‖ₑ ∂volume := by
              gcongr
      have hDn_real_le : ∫ z in A, ‖Dn n z‖ / ‖z - z₀‖ ∂volume ≤
          4 * π * Real.sqrt (Real.log 2 * K * L) + η / (2 * α) := by
        have hlt : ENNReal.ofReal (4 / r₀) * ∫⁻ z in V, ‖Dn n z - Dv z‖ₑ ∂volume ≤
            ENNReal.ofReal (η / (2 * α)) := by
          calc ENNReal.ofReal (4 / r₀) * ∫⁻ z in V, ‖Dn n z - Dv z‖ₑ ∂volume
              ≤ ENNReal.ofReal (4 / r₀) * ENNReal.ofReal (η / (2 * α * (4 / r₀))) := by gcongr
            _ = ENNReal.ofReal (η / (2 * α)) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1; field_simp [hr₀.ne', hα_pos.ne']
        have htot : ENNReal.ofReal (∫ z in A, ‖Dn n z‖ / ‖z - z₀‖ ∂volume) ≤
            ENNReal.ofReal (4 * π * Real.sqrt (Real.log 2 * K * L) + η / (2 * α)) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          exact hDn_le.trans (add_le_add_right hlt _)
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot
      have hsm := quasisym_smooth_step f z₀ (Lφ := Lφ) (δ := δ) hr₀ (hvn_cont n) (hDn_cont n)
        (fun z hz ↦ hvn_deriv n z (hA_sub_V hz))
        (fun z hz hle ↦ by
          have hzA : z ∈ A := ⟨hz.1, by linarith [hz.2]⟩
          have hfz_pos : 0 < ‖f z - f z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
            have h1 := hz.1; rw [f.injective h, sub_self, norm_zero] at h1; linarith)
          have hv0 : v z = 0 := (hφ_le_a _ (Real.log_le_log hfz_pos hle)).1
          have hcl := hn1 z hzA; rw [hv0, sub_zero] at hcl
          exact (le_abs_self _).trans hcl)
        (fun z hz hge ↦ by
          have hzA : z ∈ A := ⟨by linarith [hz.1], hz.2⟩
          have hvL : v z = Lφ := (hφ_ge_b _ (Real.log_le_log hM_pos hge)).1
          have hcl := hn1 z hzA; rw [hvL] at hcl
          linarith [(neg_le_abs _).trans hcl])
      have h2δ : 2 * δ * Real.log 2 = η / 2 := by
        simp only [δ]; field_simp [hlog2_pos.ne']; ring
      have hαη : α * (η / (2 * α)) = η / 2 := by field_simp [hα_pos.ne']
      have hα_eq : 2 + Real.log 2 / (2 * π) = α := rfl
      nlinarith
    exact (mul_le_mul_of_nonneg_right hLφ_ge hlog2_pos.le).trans hLφ_bound
  -- Let `ε → 0⁺`, square both sides, and divide by `L * log 2`.
  have hmain : L * Real.log 2 ≤ α * (4 * π * Real.sqrt (Real.log 2 * K * L)) := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    set ε : ℝ := min (L / 8) (η / (2 * Real.log 2))
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    have hε_lt : ε < L / 4 := (min_le_left _ _).trans_lt (by linarith)
    have h1 := h_eps ε hε_pos hε_lt
    have h2 : 2 * ε * Real.log 2 ≤ η := by
      have hle : ε ≤ η / (2 * Real.log 2) := min_le_right _ _
      calc 2 * ε * Real.log 2 = ε * (2 * Real.log 2) := by ring
        _ ≤ (η / (2 * Real.log 2)) * (2 * Real.log 2) := by gcongr
        _ = η := div_mul_cancel₀ η (by positivity)
    linarith
  have hsq : (L * Real.log 2) ^ 2 ≤ (α * (4 * π)) ^ 2 * (Real.log 2 * K * L) := by
    have h1 : (L * Real.log 2) ^ 2 ≤ (α * (4 * π * Real.sqrt (Real.log 2 * K * L))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmain 2
    have hK0 : 0 ≤ K := zero_le_one.trans hf.one_le
    have hsq_rt : Real.sqrt (Real.log 2 * K * L) ^ 2 = Real.log 2 * K * L :=
      Real.sq_sqrt (by positivity)
    nlinarith [h1, hsq_rt]
  have hLlog2 : 0 < L * Real.log 2 := by positivity
  rw [quasisymConst, div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
  have hcancel : L * Real.log 2 * (L * Real.log 2) ≤
      (α * (4 * π)) ^ 2 * K * (L * Real.log 2) := by nlinarith [hsq]
  have hdiv := le_of_mul_le_mul_right hcancel hLlog2
  simpa only [α] using hdiv

end GlobalQuasisymmetry

end Complex
