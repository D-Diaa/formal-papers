module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Complex.Pompeiu.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.Analysis.Complex.Liouville
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff

/-!
# Planar Cauchy Transform on Schwartz Space

This module extends the planar Cauchy transform
`TauCeti.cauchyTransform f w = π⁻¹ • ∫ z, (w - z)⁻¹ • f z` from compactly supported smooth data
to rapidly decaying Schwartz functions `f : 𝓢(ℂ, F)` valued in a complex Banach space `F`.

## Main declarations

* `SchwartzMap.integrable_sub_inv_smul`: pointwise integrability of `z ↦ (w - z)⁻¹ • f z` for
  every Schwartz function `f : 𝓢(ℂ, F)` and every pole `w : ℂ`.
* `SchwartzMap.norm_cauchyTransform_le` and `SchwartzMap.tendsto_cauchyTransform_cobounded`:
  global boundedness and `O(|w|⁻¹)` decay at infinity for `TauCeti.cauchyTransform f`.
* `SchwartzMap.contDiff_cauchyTransform`, `SchwartzMap.conjWirtingerDeriv_cauchyTransform`,
  `SchwartzMap.cauchyTransform_conjWirtingerDeriv`, and
  `SchwartzMap.wirtingerDeriv_cauchyTransform`: smoothness and right/left inversion of
  `bar∂` (`TauCeti.conjWirtingerDeriv`) as well as commutation with `∂` (`TauCeti.wirtingerDeriv`).
* `SchwartzMap.cauchyTransform_mul_cauchyTransform`: the multiplicative product identity
  `(bar∂⁻¹ f) * (bar∂⁻¹ g) = bar∂⁻¹ (f * bar∂⁻¹ g + g * bar∂⁻¹ f)` for scalar Schwartz data.
* `Complex.conjCauchyTransform`: the conjugate Cauchy transform `∂⁻¹ f`, together with its
  conjugation relations and right-inverse property `∂ (∂⁻¹ f) = f` on Schwartz space.
* `Complex.integral_pow_mul_conjWirtingerDeriv_eq_of_asymptotic`: extraction of large-`|k|`
  Laurent-type asymptotic coefficients via `π⁻¹ ∫ kⁿ bar∂_k g(k) dA(k) = g_n` for `n ≥ 1`.

## Source correspondence

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter I, §1.2.
* R. Beals and R. R. Coifman, *Scattering and inverse scattering for first order systems*,
  Comm. Pure Appl. Math. **37** (1984), 39–90.
-/

public noncomputable section

open MeasureTheory Metric Set Filter Complex ComplexConjugate Bornology
open scoped ContDiff Topology SchwartzMap Real

namespace SchwartzMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- For any Schwartz function `f : 𝓢(ℂ, F)` and any pole `w : ℂ`, the Cauchy kernel integrand
`z ↦ (w - z)⁻¹ • f z` is Bochner integrable over `ℂ`. -/
theorem integrable_sub_inv_smul (f : 𝓢(ℂ, F)) (w : ℂ) :
    Integrable (fun z ↦ (w - z)⁻¹ • f z) volume := by
  have hmeas : AEStronglyMeasurable (fun z ↦ (w - z)⁻¹ • f z) volume :=
    (measurable_const.sub measurable_id).inv.aestronglyMeasurable.smul
      f.continuous.aestronglyMeasurable
  rw [← integrableOn_univ, ← union_compl_self (closedBall w 1)]
  refine IntegrableOn.union ?_ ?_
  · have hloc : IntegrableOn (fun z : ℂ ↦ ‖(w - z)⁻¹‖) (closedBall w 1) :=
      ((Complex.locallyIntegrable_sub_inv w).integrableOn_isCompact
        (isCompact_closedBall w 1)).norm
    refine (hloc.mul_const ‖f.toBoundedContinuousFunction‖).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (f.toBoundedContinuousFunction.norm_coe_le_norm z)
      (norm_nonneg _)
  · refine f.integrable.norm.restrict.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with z hz
    rw [mem_compl_iff, mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hz
    rw [norm_smul, norm_inv]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hz.le)

/-- Additivity of `TauCeti.cauchyTransform` on Schwartz functions. -/
theorem cauchyTransform_add (f g : 𝓢(ℂ, F)) (w : ℂ) :
    TauCeti.cauchyTransform (f + g) w =
      TauCeti.cauchyTransform f w + TauCeti.cauchyTransform g w := by
  simp only [TauCeti.cauchyTransform_apply, add_apply, smul_add]
  rw [integral_add (integrable_sub_inv_smul f w) (integrable_sub_inv_smul g w), smul_add]

/-- Subtractivity of `TauCeti.cauchyTransform` on Schwartz functions. -/
theorem cauchyTransform_sub (f g : 𝓢(ℂ, F)) (w : ℂ) :
    TauCeti.cauchyTransform (f - g) w =
      TauCeti.cauchyTransform f w - TauCeti.cauchyTransform g w := by
  simp only [TauCeti.cauchyTransform_apply, sub_apply, smul_sub]
  rw [integral_sub (integrable_sub_inv_smul f w) (integrable_sub_inv_smul g w), smul_sub]

/-- Global uniform norm bound for the Cauchy transform of a Schwartz function. -/
theorem norm_cauchyTransform_le (f : 𝓢(ℂ, F)) (w : ℂ) :
    ‖TauCeti.cauchyTransform f w‖ ≤
      Real.pi⁻¹ * (2 * Real.pi * ‖f.toBoundedContinuousFunction‖ + ∫ z, ‖f z‖) := by
  rw [TauCeti.cauchyTransform_apply, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  gcongr
  have hint := integrable_sub_inv_smul f w
  calc ‖∫ z, (w - z)⁻¹ • f z‖
      ≤ ∫ z, ‖(w - z)⁻¹ • f z‖ := norm_integral_le_integral_norm _
    _ = (∫ z in closedBall w 1, ‖(w - z)⁻¹ • f z‖) +
          ∫ z in (closedBall w 1)ᶜ, ‖(w - z)⁻¹ • f z‖ :=
        (integral_add_compl measurableSet_closedBall hint.norm).symm
    _ ≤ 2 * Real.pi * ‖f.toBoundedContinuousFunction‖ + ∫ z, ‖f z‖ := by
        refine add_le_add ?_ ?_
        · have hloc : IntegrableOn (fun z : ℂ ↦ ‖(w - z)⁻¹‖) (closedBall w 1) :=
            ((Complex.locallyIntegrable_sub_inv w).integrableOn_isCompact
              (isCompact_closedBall w 1)).norm
          calc (∫ z in closedBall w 1, ‖(w - z)⁻¹ • f z‖)
              ≤ ∫ z in closedBall w 1, ‖(w - z)⁻¹‖ * ‖f.toBoundedContinuousFunction‖ := by
                refine setIntegral_mono_on hint.norm.integrableOn
                  (hloc.mul_const ‖f.toBoundedContinuousFunction‖) measurableSet_closedBall
                  fun z _ ↦ ?_
                rw [norm_smul]
                exact mul_le_mul_of_nonneg_left (f.toBoundedContinuousFunction.norm_coe_le_norm z)
                  (norm_nonneg _)
            _ = (∫ z in closedBall w 1, ‖(w - z)⁻¹‖) * ‖f.toBoundedContinuousFunction‖ :=
                integral_mul_const _ _
            _ = (∫ z in closedBall w 1, ‖z - w‖⁻¹) * ‖f.toBoundedContinuousFunction‖ := by
                simp_rw [norm_inv, norm_sub_rev]
            _ = 2 * Real.pi * ‖f.toBoundedContinuousFunction‖ := by
                rw [TauCeti.integral_norm_sub_inv_closedBall zero_le_one, mul_one]
        · calc (∫ z in (closedBall w 1)ᶜ, ‖(w - z)⁻¹ • f z‖)
              ≤ ∫ z in (closedBall w 1)ᶜ, ‖f z‖ := by
                refine setIntegral_mono_on hint.norm.integrableOn
                  f.integrable.norm.integrableOn measurableSet_closedBall.compl fun z hz ↦ ?_
                rw [mem_compl_iff, mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hz
                rw [norm_smul, norm_inv]
                exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hz.le)
            _ ≤ ∫ z, ‖f z‖ :=
                setIntegral_le_integral f.integrable.norm
                  (Eventually.of_forall fun _ ↦ norm_nonneg _)

/-- Algebraic identity `w • TauCeti.cauchyTransform f w` used for `O(|w|⁻¹)` decay at infinity. -/
private theorem smul_cauchyTransform_eq (f : 𝓢(ℂ, F)) (w : ℂ) :
    w • TauCeti.cauchyTransform f w =
      ((Real.pi : ℂ)⁻¹ • ∫ z, f z) +
        TauCeti.cauchyTransform (smulLeftCLM F (fun z : ℂ ↦ z) f) w := by
  have hint1 := integrable_sub_inv_smul f w
  have hint2 := integrable_sub_inv_smul (smulLeftCLM F (fun z : ℂ ↦ z) f) w
  calc w • TauCeti.cauchyTransform f w
      = (Real.pi : ℂ)⁻¹ • (w • ∫ z, (w - z)⁻¹ • f z) := by
          rw [TauCeti.cauchyTransform_apply, smul_comm]
    _ = (Real.pi : ℂ)⁻¹ • ((∫ z, f z) + ∫ z, (w - z)⁻¹ • (smulLeftCLM F (fun z : ℂ ↦ z) f) z) := by
          congr 1
          rw [← integral_smul, ← integral_add f.integrable hint2]
          refine integral_congr_ae ?_
          filter_upwards [volume.ae_ne w] with z hzw
          have hwz : w - z ≠ 0 := sub_ne_zero.mpr hzw.symm
          have hlin : (fun y : ℂ ↦ y).HasTemperateGrowth := by fun_prop
          simp only [smulLeftCLM_apply_apply hlin, smul_smul]
          calc (w * (w - z)⁻¹) • f z
              = (1 + (w - z)⁻¹ * z) • f z := by
                  congr 1
                  field_simp [hwz]
                  ring
            _ = f z + ((w - z)⁻¹ * z) • f z := by rw [add_smul, one_smul]
    _ = ((Real.pi : ℂ)⁻¹ • ∫ z, f z) +
          TauCeti.cauchyTransform (smulLeftCLM F (fun z : ℂ ↦ z) f) w := by
          rw [smul_add, TauCeti.cauchyTransform_apply]

/-- The Cauchy transform of a Schwartz function decays to `0` at infinity (`O(|w|⁻¹)`). -/
theorem tendsto_cauchyTransform_cobounded (f : 𝓢(ℂ, F)) :
    Tendsto (TauCeti.cauchyTransform f) (cobounded ℂ) (𝓝 0) := by
  set g := smulLeftCLM F (fun z : ℂ ↦ z) f
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ w : ℂ, ‖w • TauCeti.cauchyTransform f w‖ ≤ C := by
    refine ⟨‖(Real.pi : ℂ)⁻¹ • ∫ z, f z‖ +
      Real.pi⁻¹ * (2 * Real.pi * ‖g.toBoundedContinuousFunction‖ + ∫ z, ‖g z‖), fun w ↦ ?_⟩
    rw [smul_cauchyTransform_eq]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_cauchyTransform_le g w) _)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' ?_ ?_
    ((tendsto_const_nhds (x := C)).div_atTop (tendsto_norm_cobounded_atTop (E := ℂ))))
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with w hw
    have hw0 : 0 < ‖w‖ := zero_lt_one.trans hw
    rw [le_div_iff₀ hw0, mul_comm, ← norm_smul]
    exact hC w

/-- If a Schwartz function `r : 𝓢(ℂ, F)` vanishes on `closedBall w₀ 2`, then its Cauchy transform
is complex differentiable on `ball w₀ 1`. -/
private theorem differentiableOn_cauchyTransform_of_eq_zero_closedBall {r : 𝓢(ℂ, F)} {w₀ : ℂ}
    (hr : ∀ z ∈ closedBall w₀ 2, r z = 0) :
    DifferentiableOn ℂ (TauCeti.cauchyTransform r) (ball w₀ 1) := by
  intro w₁ hw₁
  rw [mem_ball, dist_eq_norm] at hw₁
  set δ : ℝ := (1 - ‖w₁ - w₀‖) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hw₁)
  have hsub : ball w₁ δ ⊆ ball w₀ 1 := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw ⊢
    calc ‖w - w₀‖ ≤ ‖w - w₁‖ + ‖w₁ - w₀‖ := norm_sub_le_norm_sub_add_norm_sub w w₁ w₀
      _ < δ + ‖w₁ - w₀‖ := add_lt_add_left hw _
      _ < 1 := by simp only [δ]; linarith
  have hdiff_pt : ∀ w ∈ ball w₁ δ, ∀ z : ℂ,
      HasDerivAt (fun w' ↦ (w' - z)⁻¹ • r z) (-((w - z) ^ 2)⁻¹ • r z) w := by
    intro w hw z
    by_cases hz : z ∈ closedBall w₀ 2
    · simp only [hr z hz, smul_zero]
      exact hasDerivAt_const w 0
    · rw [mem_closedBall, dist_eq_norm, not_le] at hz
      have hw' : w ∈ ball w₀ 1 := hsub hw
      rw [mem_ball, dist_eq_norm] at hw'
      have hwz : w - z ≠ 0 := by
        intro h0
        have : w = z := sub_eq_zero.mp h0
        subst this
        linarith
      have h1 : HasDerivAt (fun w' : ℂ ↦ (w' - z)⁻¹) (-((w - z) ^ 2)⁻¹) w := by
        convert ((hasDerivAt_id w).sub_const z).inv hwz using 1
        · funext w'
          simp
        · simp only [id_eq]
          ring
      exact h1.smul_const (r z)
  have hbound : ∀ w ∈ ball w₁ δ, ∀ z : ℂ, ‖-((w - z) ^ 2)⁻¹ • r z‖ ≤ ‖r z‖ := by
    intro w hw z
    by_cases hz : z ∈ closedBall w₀ 2
    · simp [hr z hz]
    · rw [mem_closedBall, dist_eq_norm, not_le] at hz
      have hw' : w ∈ ball w₀ 1 := hsub hw
      rw [mem_ball, dist_eq_norm] at hw'
      have hge : 1 ≤ ‖w - z‖ := by
        have htri : ‖z - w₀‖ ≤ ‖w - z‖ + ‖w - w₀‖ := by
          calc ‖z - w₀‖ = ‖(z - w) + (w - w₀)‖ := by ring_nf
            _ ≤ ‖z - w‖ + ‖w - w₀‖ := norm_add_le _ _
            _ = ‖w - z‖ + ‖w - w₀‖ := by rw [norm_sub_rev]
        linarith
      rw [norm_smul, norm_neg, norm_inv, norm_pow]
      have hsq : 1 ≤ ‖w - z‖ ^ 2 := one_le_pow₀ hge
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hsq)
  have hF'_meas : AEStronglyMeasurable (fun z : ℂ ↦ -((w₁ - z) ^ 2)⁻¹ • r z) volume :=
    ((measurable_const.sub measurable_id).pow_const 2).inv.neg.aestronglyMeasurable.smul
      r.continuous.aestronglyMeasurable
  have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds w₁ hδ)
    (Eventually.of_forall fun w ↦ (integrable_sub_inv_smul r w).aestronglyMeasurable)
    (integrable_sub_inv_smul r w₁)
    hF'_meas
    (Eventually.of_forall fun z w hw ↦ hbound w hw z)
    r.integrable.norm
    (Eventually.of_forall fun z w hw ↦ hdiff_pt w hw z)
  have hd_smul : HasDerivAt (TauCeti.cauchyTransform r)
      ((Real.pi : ℂ)⁻¹ • ∫ z, -((w₁ - z) ^ 2)⁻¹ • r z) w₁ := by
    rw [funext (TauCeti.cauchyTransform_apply r)]
    exact hd_int.2.const_smul (Real.pi : ℂ)⁻¹
  exact hd_smul.differentiableAt.differentiableWithinAt

/-- Smooth cutoff decomposition of a Schwartz function around any ball `closedBall w₀ 2`:
`f = f_c + r` where `f_c : 𝓢(ℂ, F)` has compact support and `r : 𝓢(ℂ, F)` vanishes on
`closedBall w₀ 2`. -/
private theorem exists_compactSupport_decomp (f : 𝓢(ℂ, F)) (w₀ : ℂ) :
    ∃ (fc r : 𝓢(ℂ, F)), f = fc + r ∧ HasCompactSupport (fc : ℂ → F) ∧
      ∀ z ∈ closedBall w₀ 2, r z = 0 := by
  let R : ℝ := ‖w₀‖ + 3
  have hR : 0 < R := by positivity
  let φ : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hφt : (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)).HasTemperateGrowth := by
    have h1 : (⇑φ).HasTemperateGrowth := φ.hasCompactSupport.hasTemperateGrowth φ.contDiff
    have h2 : (fun z : ℂ ↦ φ (R⁻¹ • z)).HasTemperateGrowth :=
      h1.comp (R⁻¹ • ContinuousLinearMap.id ℝ ℂ).hasTemperateGrowth
    exact (Complex.ofRealCLM.hasTemperateGrowth).comp h2
  let fc : 𝓢(ℂ, F) := smulLeftCLM F (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) f
  let r : 𝓢(ℂ, F) := f - fc
  refine ⟨fc, r, (add_sub_cancel fc f).symm, ?_, ?_⟩
  · have hcs : HasCompactSupport (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) :=
      (φ.hasCompactSupport.comp_smul (inv_ne_zero hR.ne')).comp_left Complex.ofReal_zero
    rw [show (fc : ℂ → F) = fun z ↦ (φ (R⁻¹ • z) : ℂ) • f z from
      funext (smulLeftCLM_apply_apply hφt f)]
    exact hcs.smul_right
  · intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hnorm : ‖R⁻¹ • z‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR]
      calc ‖z‖ = ‖(z - w₀) + w₀‖ := by ring_nf
        _ ≤ ‖z - w₀‖ + ‖w₀‖ := norm_add_le _ _
        _ ≤ 2 + ‖w₀‖ := add_le_add_left hz _
        _ ≤ R * 1 := by simp only [R]; linarith
    have hφ1 : φ (R⁻¹ • z) = 1 := φ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hnorm)
    have hfc_z : fc z = (φ (R⁻¹ • z) : ℂ) • f z := smulLeftCLM_apply_apply hφt f z
    rw [sub_apply, hfc_z, hφ1]
    simp

variable [CompleteSpace F]

/-- The Cauchy transform of a Schwartz function `f : 𝓢(ℂ, F)` is smooth (`ContDiff ℝ ∞`). -/
theorem contDiff_cauchyTransform (f : 𝓢(ℂ, F)) :
    ContDiff ℝ ∞ (TauCeti.cauchyTransform f) := by
  rw [contDiff_iff_contDiffAt]
  intro w₀
  obtain ⟨fc, r, rfl, hfc, hr⟩ := exists_compactSupport_decomp f w₀
  have heq : TauCeti.cauchyTransform (fc + r) =
      TauCeti.cauchyTransform fc + TauCeti.cauchyTransform r :=
    funext (cauchyTransform_add fc r)
  rw [heq]
  refine (hfc.contDiff_cauchyTransform (fc.smooth ⊤)).contDiffAt.add ?_
  have hhol : DifferentiableOn ℂ (TauCeti.cauchyTransform r) (ball w₀ 1) :=
    differentiableOn_cauchyTransform_of_eq_zero_closedBall hr
  have hcd : ContDiffOn ℂ ∞ (TauCeti.cauchyTransform r) (ball w₀ 1) :=
    hhol.contDiffOn isOpen_ball
  exact (hcd.contDiffAt (ball_mem_nhds w₀ zero_lt_one)).restrict_scalars ℝ

/-- On Schwartz space `𝓢(ℂ, F)`, the Cauchy transform is a right inverse to `bar∂`:
`TauCeti.conjWirtingerDeriv (TauCeti.cauchyTransform f) w 1 = f w`. -/
theorem conjWirtingerDeriv_cauchyTransform (f : 𝓢(ℂ, F)) (w₀ : ℂ) :
    TauCeti.conjWirtingerDeriv (TauCeti.cauchyTransform f) w₀ 1 = f w₀ := by
  obtain ⟨fc, r, rfl, hfc, hr⟩ := exists_compactSupport_decomp f w₀
  have heq : TauCeti.cauchyTransform (fc + r) =
      TauCeti.cauchyTransform fc + TauCeti.cauchyTransform r :=
    funext (cauchyTransform_add fc r)
  have hd1 : DifferentiableAt ℝ (TauCeti.cauchyTransform fc) w₀ :=
    ((hfc.contDiff_cauchyTransform (fc.smooth 1)).differentiable one_ne_zero).differentiableAt
  have hhol : DifferentiableAt ℂ (TauCeti.cauchyTransform r) w₀ :=
    (differentiableOn_cauchyTransform_of_eq_zero_closedBall hr).differentiableAt
      (ball_mem_nhds w₀ zero_lt_one)
  rw [heq, TauCeti.conjWirtingerDeriv_add hd1 (hhol.restrictScalars ℝ), add_apply,
    hfc.conjWirtingerDeriv_cauchyTransform (fc.smooth 1) w₀,
    hhol.conjWirtingerDeriv_eq_zero, zero_apply, add_zero, add_apply,
    hr w₀ (mem_closedBall_self zero_le_two), add_zero]

end SchwartzMap
