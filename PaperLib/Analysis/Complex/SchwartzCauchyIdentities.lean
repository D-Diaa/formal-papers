module

public import PaperLib.Analysis.Complex.SchwartzCauchyTransform
public import TauCeti.Analysis.Complex.Wirtinger.Schwartz
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.MeasureTheory.Integral.Circle.Reciprocal

/-!
# Inversion, Commutation, and Product Identities for the Schwartz Cauchy Transform

This module establishes the operational calculus of the normalized planar Cauchy transform
`TauCeti.cauchyTransform` and conjugate Cauchy transform `Complex.conjCauchyTransform` on
Schwartz space `𝓢(ℂ, F)`, together with asymptotic residue extraction for rapidly decaying
`\bar∂`-data.

## Main declarations

* `SchwartzMap.cauchyTransform_conjWirtingerDeriv`: left inversion `bar∂⁻¹ (bar∂ f) = f` on
  `𝓢(ℂ, F)`.
* `SchwartzMap.fderiv_cauchyTransform_apply` and `SchwartzMap.wirtingerDeriv_cauchyTransform`:
  commutation `∂ (bar∂⁻¹ f) = bar∂⁻¹ (∂ f)` on `𝓢(ℂ, F)`.
* `SchwartzMap.hasTemperateGrowth_cauchyTransform`: temperate growth (uniformly bounded derivatives
  of all orders) of `TauCeti.cauchyTransform f` for `f : 𝓢(ℂ, F)`.
* `SchwartzMap.cauchyTransform_mul_cauchyTransform`: the multiplicative product identity
  `(bar∂⁻¹ f) * (bar∂⁻¹ g) = bar∂⁻¹ (f * bar∂⁻¹ g + g * bar∂⁻¹ f)` on `𝓢(ℂ, ℂ)`.
* `Complex.conjCauchyTransform`: the conjugate Cauchy transform `∂⁻¹ f`, with conjugation laws and
  left/right inversion of `∂` on `𝓢(ℂ, ℂ)`.
* `Complex.integral_pow_mul_conjWirtingerDeriv_eq_of_asymptotic`: extraction of large-`|k|`
  asymptotic Laurent coefficients via `π⁻¹ ∫ kⁿ bar∂ g(k) dA(k) = gₙ` for `n ≥ 1`.

## Source correspondence

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter I, §1.2.
* R. Beals and R. R. Coifman, *Scattering and inverse scattering for first order systems*,
  Comm. Pure Appl. Math. **37** (1984), 39–90.
-/

public noncomputable section

open MeasureTheory Metric Set Filter Complex ComplexConjugate Bornology Asymptotics
open scoped ContDiff Topology SchwartzMap Real

namespace SchwartzMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- If a Schwartz function `r : 𝓢(ℂ, F)` vanishes on `closedBall w₀ 2`, then the real derivative of
its Cauchy transform at `w₀` in direction `v` is bounded by `π⁻¹ * ‖v‖ * ∫ z, ‖r z‖`. -/
private theorem norm_fderiv_cauchyTransform_apply_le_of_eq_zero_closedBall
    {r : 𝓢(ℂ, F)} {w₀ : ℂ} (hr : ∀ z ∈ closedBall w₀ 2, r z = 0) (v : ℂ) :
    ‖fderiv ℝ (TauCeti.cauchyTransform r) w₀ v‖ ≤ Real.pi⁻¹ * ‖v‖ * ∫ z, ‖r z‖ := by
  have hdiff_pt : ∀ w ∈ ball w₀ 1, ∀ z : ℂ,
      HasDerivAt (fun w' ↦ (w' - z)⁻¹ • r z) (-((w - z) ^ 2)⁻¹ • r z) w := by
    intro w hw z
    by_cases hz : z ∈ closedBall w₀ 2
    · simp only [hr z hz, smul_zero]
      exact hasDerivAt_const w 0
    · rw [mem_closedBall, dist_eq_norm, not_le] at hz
      rw [mem_ball, dist_eq_norm] at hw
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
  have hbound : ∀ w ∈ ball w₀ 1, ∀ z : ℂ, ‖-((w - z) ^ 2)⁻¹ • r z‖ ≤ ‖r z‖ := by
    intro w hw z
    by_cases hz : z ∈ closedBall w₀ 2
    · simp [hr z hz]
    · rw [mem_closedBall, dist_eq_norm, not_le] at hz
      rw [mem_ball, dist_eq_norm] at hw
      have hge : 1 ≤ ‖w - z‖ := by
        have htri : ‖z - w₀‖ ≤ ‖w - z‖ + ‖w - w₀‖ := by
          calc ‖z - w₀‖ = ‖(z - w) + (w - w₀)‖ := by ring_nf
            _ ≤ ‖z - w‖ + ‖w - w₀‖ := norm_add_le _ _
            _ = ‖w - z‖ + ‖w - w₀‖ := by rw [norm_sub_rev]
        linarith
      rw [norm_smul, norm_neg, norm_inv, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hge))
  have hF'_meas : AEStronglyMeasurable (fun z : ℂ ↦ -((w₀ - z) ^ 2)⁻¹ • r z) volume :=
    ((measurable_const.sub measurable_id).pow_const 2).inv.neg.aestronglyMeasurable.smul
      r.continuous.aestronglyMeasurable
  have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds w₀ zero_lt_one)
    (Eventually.of_forall fun w ↦ (integrable_sub_inv_smul r w).aestronglyMeasurable)
    (integrable_sub_inv_smul r w₀)
    hF'_meas
    (Eventually.of_forall fun z w hw ↦ hbound w hw z)
    r.integrable.norm
    (Eventually.of_forall fun z w hw ↦ hdiff_pt w hw z)
  have hd_smul : HasDerivAt (TauCeti.cauchyTransform r)
      ((Real.pi : ℂ)⁻¹ • ∫ z, -((w₀ - z) ^ 2)⁻¹ • r z) w₀ := by
    rw [funext (TauCeti.cauchyTransform_apply r)]
    exact hd_int.2.const_smul (Real.pi : ℂ)⁻¹
  have hfderiv : fderiv ℝ (TauCeti.cauchyTransform r) w₀ v =
      v • ((Real.pi : ℂ)⁻¹ • ∫ z, -((w₀ - z) ^ 2)⁻¹ • r z) := by
    rw [(hd_smul.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  rw [hfderiv, norm_smul, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hint_le : ‖∫ z, -((w₀ - z) ^ 2)⁻¹ • r z‖ ≤ ∫ z, ‖r z‖ :=
    (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) r.integrable.norm
        (Eventually.of_forall fun z ↦ hbound w₀ (mem_ball_self zero_lt_one) z))
  calc ‖v‖ * (Real.pi⁻¹ * ‖∫ z, -((w₀ - z) ^ 2)⁻¹ • r z‖)
      ≤ ‖v‖ * (Real.pi⁻¹ * ∫ z, ‖r z‖) := by gcongr
    _ = Real.pi⁻¹ * ‖v‖ * ∫ z, ‖r z‖ := by ring

section ComplexBanach

variable [CompleteSpace F]

/-- On Schwartz space `𝓢(ℂ, F)`, the planar Cauchy transform is a left inverse to `bar∂`:
`TauCeti.cauchyTransform (conjWirtingerDerivCLM F f) w = f w`. -/
theorem cauchyTransform_conjWirtingerDeriv (f : 𝓢(ℂ, F)) (w : ℂ) :
    TauCeti.cauchyTransform (conjWirtingerDerivCLM F f) w = f w := by
  let g : ℂ → F := fun z ↦ TauCeti.cauchyTransform (conjWirtingerDerivCLM F f) z - f z
  have hg_diff : Differentiable ℝ g :=
    ((contDiff_cauchyTransform _).differentiable (by simp)).sub
      ((f.smooth ⊤).differentiable (by simp))
  have hg_dbar : ∀ z : ℂ, TauCeti.conjWirtingerDeriv g z = 0 := by
    intro z
    ext v
    have h1 : TauCeti.conjWirtingerDeriv g z 1 = 0 := by
      have hd1 : DifferentiableAt ℝ (TauCeti.cauchyTransform (conjWirtingerDerivCLM F f)) z :=
        ((contDiff_cauchyTransform _).differentiable (by simp)).differentiableAt
      have hd2 : DifferentiableAt ℝ (f : ℂ → F) z :=
        ((f.smooth ⊤).differentiable (by simp)).differentiableAt
      change TauCeti.conjWirtingerDeriv
        (TauCeti.cauchyTransform (conjWirtingerDerivCLM F f) - (f : ℂ → F)) z 1 = 0
      rw [TauCeti.conjWirtingerDeriv_sub hd1 hd2, sub_apply,
        conjWirtingerDeriv_cauchyTransform, ← conjWirtingerDerivCLM_apply, sub_self]
    have hv : v = v • (1 : ℂ) := ((smul_eq_mul v 1).trans (mul_one v)).symm
    rw [hv, map_smulₛₗ, h1, smul_zero, zero_apply]
  have hg_hol : Differentiable ℂ g := fun z ↦
    (TauCeti.differentiableAt_iff_conjWirtingerDeriv_eq_zero (hg_diff z)).mpr (hg_dbar z)
  have hg_lim : Tendsto g (cocompact ℂ) (𝓝 0) := by
    have h1 : Tendsto (TauCeti.cauchyTransform (conjWirtingerDerivCLM F f))
        (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_cauchyTransform_cobounded (conjWirtingerDerivCLM F f)
    simpa only [g, sub_self] using h1.sub f.tendsto_cocompact
  exact sub_eq_zero.mp (hg_hol.apply_eq_of_tendsto_cocompact w hg_lim)

/-- Pointwise differentiation of `TauCeti.cauchyTransform f` for any Schwartz function
`f : 𝓢(ℂ, F)`: `fderiv ℝ (TauCeti.cauchyTransform f) w v = TauCeti.cauchyTransform (∂_v f) w`. -/
theorem fderiv_cauchyTransform_apply (f : 𝓢(ℂ, F)) (w₀ v : ℂ) :
    fderiv ℝ (TauCeti.cauchyTransform f) w₀ v =
      TauCeti.cauchyTransform (LineDeriv.lineDerivOpCLM ℝ 𝓢(ℂ, F) v f) w₀ := by
  let φ : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  obtain ⟨Mφ, hMφ⟩ :=
    (φ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
      ((φ.contDiff (n := 2)).continuous_fderiv (by norm_num))
  have hφt : ∀ n : ℕ, (fun z : ℂ ↦ (φ (((n + 1 : ℝ)⁻¹) • z) : ℂ)).HasTemperateGrowth := by
    intro n
    have h1 : (⇑φ).HasTemperateGrowth := φ.hasCompactSupport.hasTemperateGrowth φ.contDiff
    have h2 : (fun z : ℂ ↦ φ (((n + 1 : ℝ)⁻¹) • z)).HasTemperateGrowth :=
      h1.comp (((n + 1 : ℝ)⁻¹) • ContinuousLinearMap.id ℝ ℂ).hasTemperateGrowth
    exact (Complex.ofRealCLM.hasTemperateGrowth).comp h2
  let fc : ℕ → 𝓢(ℂ, F) := fun n ↦
    smulLeftCLM F (fun z : ℂ ↦ (φ (((n + 1 : ℝ)⁻¹) • z) : ℂ)) f
  have hfc_supp : ∀ n : ℕ, HasCompactSupport (fc n : ℂ → F) := by
    intro n
    have hn0 : (0 : ℝ) < n + 1 := by positivity
    have hcs : HasCompactSupport (fun z : ℂ ↦ (φ (((n + 1 : ℝ)⁻¹) • z) : ℂ)) :=
      (φ.hasCompactSupport.comp_smul (inv_ne_zero hn0.ne')).comp_left Complex.ofReal_zero
    rw [show (fc n : ℂ → F) = fun z ↦ (φ (((n + 1 : ℝ)⁻¹) • z) : ℂ) • f z from
      funext (smulLeftCLM_apply_apply (hφt n) f)]
    exact hcs.smul_right
  have hfc_eq : ∀ n : ℕ,
      fderiv ℝ (TauCeti.cauchyTransform (fc n)) w₀ v =
        TauCeti.cauchyTransform (fun z ↦ fderiv ℝ (fc n : ℂ → F) z v) w₀ :=
    fun n ↦ (hfc_supp n).fderiv_cauchyTransform_apply ((fc n).smooth 1) w₀ v
  have hlhs : Tendsto (fun n : ℕ ↦ fderiv ℝ (TauCeti.cauchyTransform (fc n)) w₀ v) atTop
      (𝓝 (fderiv ℝ (TauCeti.cauchyTransform f) w₀ v)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h_int_lim : Tendsto (fun n : ℕ ↦ ∫ z, ‖(f - fc n) z‖) atTop (𝓝 0) := by
      rw [(integral_zero ℂ ℝ).symm]
      refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖f z‖)
        (fun n ↦ (f - fc n).continuous.norm.aestronglyMeasurable) f.integrable.norm ?_ ?_
      · intro n
        refine Eventually.of_forall fun z ↦ ?_
        have h1 : ‖(f - fc n) z‖ = |1 - φ (((n + 1 : ℝ)⁻¹) • z)| * ‖f z‖ := by
          rw [sub_apply, show fc n z = (φ (((n + 1 : ℝ)⁻¹) • z) : ℂ) • f z from
            smulLeftCLM_apply_apply (hφt n) f z]
          have hsub : f z - (φ (((n + 1 : ℝ)⁻¹) • z) : ℂ) • f z =
              ((1 - φ (((n + 1 : ℝ)⁻¹) • z) : ℝ) : ℂ) • f z := by
            push_cast
            rw [sub_smul, one_smul]
          rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        rw [h1]
        have habs : |1 - φ (((n + 1 : ℝ)⁻¹) • z)| ≤ 1 := by
          have h0 : 0 ≤ φ (((n + 1 : ℝ)⁻¹) • z) := φ.nonneg
          have hle : φ (((n + 1 : ℝ)⁻¹) • z) ≤ 1 := φ.le_one
          rw [abs_le]
          constructor <;> linarith
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (norm_nonneg (f z)) habs
      · refine Eventually.of_forall fun z ↦ ?_
        have hev : ∀ᶠ n in atTop, ‖(f - fc n) z‖ = 0 := by
          filter_upwards [eventually_ge_atTop (Nat.ceil ‖z‖)] with n hn
          have hn0 : (0 : ℝ) < n + 1 := by positivity
          have hnorm : ‖((n + 1 : ℝ)⁻¹) • z‖ ≤ 1 := by
            rw [norm_smul, norm_inv, Real.norm_of_nonneg hn0.le, inv_mul_le_iff₀ hn0]
            have : ‖z‖ ≤ n := Nat.ceil_le.mp hn
            linarith
          have hφ1 : φ (((n + 1 : ℝ)⁻¹) • z) = 1 :=
            φ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hnorm)
          have hfc_z : fc n z = (φ (((n + 1 : ℝ)⁻¹) • z) : ℂ) • f z :=
            smulLeftCLM_apply_apply (hφt n) f z
          rw [sub_apply, hfc_z, hφ1]
          simp
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using h_int_lim.const_mul (Real.pi⁻¹ * ‖v‖))
    filter_upwards [eventually_ge_atTop (Nat.ceil (‖w₀‖ + 3))] with n hn
    have hn0 : (0 : ℝ) < n + 1 := by positivity
    have hr_zero : ∀ z ∈ closedBall w₀ 2, (f - fc n) z = 0 := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      have hnorm : ‖((n + 1 : ℝ)⁻¹) • z‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hn0.le, inv_mul_le_iff₀ hn0]
        have hceil : ‖w₀‖ + 3 ≤ n := Nat.ceil_le.mp hn
        calc ‖z‖ = ‖(z - w₀) + w₀‖ := by ring_nf
          _ ≤ ‖z - w₀‖ + ‖w₀‖ := norm_add_le _ _
          _ ≤ 2 + ‖w₀‖ := add_le_add_left hz _
          _ ≤ (n + 1 : ℝ) * 1 := by linarith
      have hφ1 : φ (((n + 1 : ℝ)⁻¹) • z) = 1 :=
        φ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hnorm)
      have hfc_z : fc n z = (φ (((n + 1 : ℝ)⁻¹) • z) : ℂ) • f z :=
        smulLeftCLM_apply_apply (hφt n) f z
      rw [sub_apply, hfc_z, hφ1]
      simp
    have hd1 : DifferentiableAt ℝ (TauCeti.cauchyTransform f) w₀ :=
      ((contDiff_cauchyTransform f).differentiable (by simp)).differentiableAt
    have hd2 : DifferentiableAt ℝ (TauCeti.cauchyTransform (fc n)) w₀ :=
      ((contDiff_cauchyTransform (fc n)).differentiable (by simp)).differentiableAt
    have hsub : TauCeti.cauchyTransform (f - fc n) =
        TauCeti.cauchyTransform f - TauCeti.cauchyTransform (fc n) :=
      funext (cauchyTransform_sub f (fc n))
    rw [← norm_neg, neg_sub]
    have heq_fderiv : fderiv ℝ (TauCeti.cauchyTransform f) w₀ v -
        fderiv ℝ (TauCeti.cauchyTransform (fc n)) w₀ v =
        fderiv ℝ (TauCeti.cauchyTransform (f - fc n)) w₀ v := by
      rw [hsub, fderiv_sub hd1 hd2, sub_apply]
    rw [heq_fderiv]
    exact norm_fderiv_cauchyTransform_apply_le_of_eq_zero_closedBall hr_zero v
  have hrhs : Tendsto (fun n : ℕ ↦ TauCeti.cauchyTransform (fun z ↦ fderiv ℝ (fc n : ℂ → F) z v) w₀)
      atTop (𝓝 (TauCeti.cauchyTransform (LineDeriv.lineDerivOpCLM ℝ 𝓢(ℂ, F) v f) w₀)) := by
    simp_rw [TauCeti.cauchyTransform_apply]
    refine Filter.Tendsto.const_smul ?_ (Real.pi : ℂ)⁻¹
    let df := LineDeriv.lineDerivOpCLM ℝ 𝓢(ℂ, F) v f
    have hdf_eq : ∀ z : ℂ, fderiv ℝ (f : ℂ → F) z v = df z := fun z ↦ by
      change fderiv ℝ (f : ℂ → F) z v = LineDeriv.lineDerivOpCLM ℝ 𝓢(ℂ, F) v f z
      rw [LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ ‖(w₀ - z)⁻¹ • df z‖ + (|Mφ| * ‖v‖) * ‖(w₀ - z)⁻¹ • f z‖)
      (fun n ↦ ?_)
      ((integrable_sub_inv_smul df w₀).norm.add
        ((integrable_sub_inv_smul f w₀).norm.const_mul _)) ?_ ?_
    · exact (measurable_const.sub measurable_id).inv.aestronglyMeasurable.smul
        ((((fc n).smooth ⊤).continuous_fderiv (by simp)).clm_apply
          continuous_const).aestronglyMeasurable
    · intro n
      have hn0 : (0 : ℝ) < n + 1 := by positivity
      refine Eventually.of_forall fun z ↦ ?_
      have hφ_diff : DifferentiableAt ℝ (fun y : ℂ ↦ φ (((n + 1 : ℝ)⁻¹) • y)) z :=
        ((φ.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.comp z
          (differentiableAt_id.const_smul ((n + 1 : ℝ)⁻¹))
      have hf_diff : DifferentiableAt ℝ (f : ℂ → F) z :=
        ((f.smooth ⊤).differentiable (by simp)).differentiableAt
      have hfc_fun : (fc n : ℂ → F) = fun y : ℂ ↦ φ (((n + 1 : ℝ)⁻¹) • y) • f y := by
        funext y
        exact smulLeftCLM_apply_apply (hφt n) f y
      have hprod : fderiv ℝ (fc n : ℂ → F) z v =
          fderiv ℝ (fun y : ℂ ↦ φ (((n + 1 : ℝ)⁻¹) • y)) z v • f z +
            φ (((n + 1 : ℝ)⁻¹) • z) • fderiv ℝ (f : ℂ → F) z v := by
        rw [hfc_fun]
        change (fderiv ℝ ((fun y : ℂ ↦ φ (((n + 1 : ℝ)⁻¹) • y)) • (f : ℂ → F)) z) v = _
        rw [(hφ_diff.hasFDerivAt.smul hf_diff.hasFDerivAt).fderiv]
        simp [ContinuousLinearMap.smulRight_apply, add_comm]
      have hφ_bound : ‖fderiv ℝ (fun y : ℂ ↦ φ (((n + 1 : ℝ)⁻¹) • y)) z‖ ≤
          |Mφ| * (n + 1 : ℝ)⁻¹ := by
        change ‖fderiv ℝ ((⇑φ) ∘ fun y : ℂ ↦ ((n + 1 : ℝ)⁻¹) • y) z‖ ≤ _
        rw [fderiv_comp z
          (((φ.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt
            (x := ((n + 1 : ℝ)⁻¹) • z))
          (differentiableAt_id.const_smul (x := z) ((n + 1 : ℝ)⁻¹))]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        have hid : fderiv ℝ (HSMul.hSMul ((n + 1 : ℝ)⁻¹)) z =
            ((n + 1 : ℝ)⁻¹) • ContinuousLinearMap.id ℝ ℂ :=
          ((hasFDerivAt_id z).const_smul ((n + 1 : ℝ)⁻¹)).fderiv
        rw [hid, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn0.le),
          ContinuousLinearMap.norm_id, mul_one]
        exact mul_le_mul_of_nonneg_right
          ((hMφ (((n + 1 : ℝ)⁻¹) • z)).trans (le_abs_self Mφ)) (inv_nonneg.mpr hn0.le)
      rw [hprod, smul_add, add_comm]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [hdf_eq z, smul_comm (w₀ - z)⁻¹, norm_smul, Real.norm_eq_abs]
        have h0 : 0 ≤ φ (((n + 1 : ℝ)⁻¹) • z) := φ.nonneg
        have hle : φ (((n + 1 : ℝ)⁻¹) • z) ≤ 1 := φ.le_one
        rw [abs_of_nonneg h0]
        exact mul_le_of_le_one_left (norm_nonneg _) hle
      · rw [smul_comm (w₀ - z)⁻¹, norm_smul, Real.norm_eq_abs]
        have h1 : |fderiv ℝ (fun y : ℂ ↦ φ (((n + 1 : ℝ)⁻¹) • y)) z v| ≤ |Mφ| * ‖v‖ := by
          calc |fderiv ℝ (fun y : ℂ ↦ φ (((n + 1 : ℝ)⁻¹) • y)) z v|
              ≤ ‖fderiv ℝ (fun y : ℂ ↦ φ (((n + 1 : ℝ)⁻¹) • y)) z‖ * ‖v‖ :=
                (fderiv ℝ (fun y : ℂ ↦ φ (((n + 1 : ℝ)⁻¹) • y)) z).le_opNorm v
            _ ≤ (|Mφ| * (n + 1 : ℝ)⁻¹) * ‖v‖ := by gcongr
            _ ≤ (|Mφ| * 1) * ‖v‖ := by
                gcongr
                exact inv_le_one_of_one_le₀ (by linarith)
            _ = |Mφ| * ‖v‖ := by ring
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    · refine Eventually.of_forall fun z ↦ ?_
      have hev : ∀ᶠ n in atTop,
          (w₀ - z)⁻¹ • fderiv ℝ (fc n : ℂ → F) z v = (w₀ - z)⁻¹ • df z := by
        filter_upwards [eventually_ge_atTop (Nat.ceil (‖z‖ + 2))] with n hn
        have hn0 : (0 : ℝ) < n + 1 := by positivity
        have hagree : (fc n : ℂ → F) =ᶠ[𝓝 z] (f : ℂ → F) := by
          filter_upwards [ball_mem_nhds z zero_lt_one] with y hy
          rw [mem_ball, dist_eq_norm] at hy
          have hnorm : ‖((n + 1 : ℝ)⁻¹) • y‖ ≤ 1 := by
            rw [norm_smul, norm_inv, Real.norm_of_nonneg hn0.le, inv_mul_le_iff₀ hn0]
            have hceil : ‖z‖ + 2 ≤ n := Nat.ceil_le.mp hn
            calc ‖y‖ = ‖(y - z) + z‖ := by ring_nf
              _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
              _ ≤ 1 + ‖z‖ := add_le_add_left hy.le _
              _ ≤ (n + 1 : ℝ) * 1 := by linarith
          have hφ1 : φ (((n + 1 : ℝ)⁻¹) • y) = 1 :=
            φ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hnorm)
          have hfc_y : fc n y = (φ (((n + 1 : ℝ)⁻¹) • y) : ℂ) • f y :=
            smulLeftCLM_apply_apply (hφt n) f y
          rw [hfc_y, hφ1, Complex.ofReal_one, one_smul]
        rw [hagree.fderiv_eq, hdf_eq z]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact tendsto_nhds_unique (hlhs.congr hfc_eq) hrhs

/-- On Schwartz space `𝓢(ℂ, F)`, the Wirtinger derivative `∂` commutes with the Cauchy transform:
`TauCeti.wirtingerDeriv (TauCeti.cauchyTransform f) w 1 =`
`TauCeti.cauchyTransform (wirtingerDerivCLM F f) w`. -/
theorem wirtingerDeriv_cauchyTransform (f : 𝓢(ℂ, F)) (w : ℂ) :
    TauCeti.wirtingerDeriv (TauCeti.cauchyTransform f) w 1 =
      TauCeti.cauchyTransform (wirtingerDerivCLM F f) w := by
  simp only [TauCeti.wirtingerDeriv_apply, smul_eq_mul, mul_one]
  rw [fderiv_cauchyTransform_apply f w 1, fderiv_cauchyTransform_apply f w Complex.I,
    wirtingerDerivCLM_eq]
  simp only [TauCeti.cauchyTransform_apply, smul_apply, add_apply, smul_add]
  have hint1 : Integrable
      (fun z : ℂ ↦ (w - z)⁻¹ • ((2 : ℂ)⁻¹ • LineDeriv.lineDerivOp (1 : ℂ) f z)) volume := by
    have h := (integrable_sub_inv_smul (LineDeriv.lineDerivOpCLM ℝ 𝓢(ℂ, F) (1 : ℂ) f) w).smul
      (2 : ℂ)⁻¹
    refine h.congr (Eventually.of_forall fun z ↦ ?_)
    simp only [Pi.smul_apply, LineDeriv.lineDerivOpCLM_apply, smul_comm (w - z)⁻¹]
  have hint2 : Integrable
      (fun z : ℂ ↦ (w - z)⁻¹ • ((2 : ℂ)⁻¹ • (-Complex.I • LineDeriv.lineDerivOp Complex.I f z)))
      volume := by
    have h := ((integrable_sub_inv_smul (LineDeriv.lineDerivOpCLM ℝ 𝓢(ℂ, F) Complex.I f) w).smul
      (-Complex.I)).smul (2 : ℂ)⁻¹
    refine h.congr (Eventually.of_forall fun z ↦ ?_)
    simp only [Pi.smul_apply, LineDeriv.lineDerivOpCLM_apply, smul_comm (w - z)⁻¹]
  rw [integral_add hint1 hint2]
  simp only [smul_comm (w - _)⁻¹ (_ : ℂ), integral_smul, LineDeriv.lineDerivOpCLM_apply]
  module

/-- Decomposition of the real Fréchet derivative of `TauCeti.cauchyTransform f` in terms of
directional Cauchy transforms. -/
private theorem fderiv_cauchyTransform_eq (f : 𝓢(ℂ, F)) :
    fderiv ℝ (TauCeti.cauchyTransform f) = fun w : ℂ ↦
      ContinuousLinearMap.smulRight Complex.reCLM
          (TauCeti.cauchyTransform (LineDeriv.lineDerivOpCLM ℝ 𝓢(ℂ, F) (1 : ℂ) f) w) +
        ContinuousLinearMap.smulRight Complex.imCLM
          (TauCeti.cauchyTransform (LineDeriv.lineDerivOpCLM ℝ 𝓢(ℂ, F) Complex.I f) w) := by
  funext w
  ext v
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  calc fderiv ℝ (TauCeti.cauchyTransform f) w v
      = v.re • fderiv ℝ (TauCeti.cauchyTransform f) w 1 +
          v.im • fderiv ℝ (TauCeti.cauchyTransform f) w Complex.I := by
          conv_lhs => rw [hv, map_add, map_smul, map_smul]
    _ = _ := by
          rw [fderiv_cauchyTransform_apply f w 1, fderiv_cauchyTransform_apply f w Complex.I]
          simp [ContinuousLinearMap.smulRight_apply]

/-- Uniform global bound on every iterated real derivative of `TauCeti.cauchyTransform f`. -/
private theorem exists_norm_iteratedFDeriv_cauchyTransform_le :
    ∀ (n : ℕ) (f : 𝓢(ℂ, F)), ∃ C : ℝ, ∀ w : ℂ,
      ‖iteratedFDeriv ℝ n (TauCeti.cauchyTransform f) w‖ ≤ C
  | 0, f => by
      refine ⟨Real.pi⁻¹ * (2 * Real.pi * ‖f.toBoundedContinuousFunction‖ + ∫ z, ‖f z‖),
        fun w ↦ ?_⟩
      simpa only [norm_iteratedFDeriv_zero] using norm_cauchyTransform_le f w
  | n + 1, f => by
      obtain ⟨C₁, hC₁⟩ := exists_norm_iteratedFDeriv_cauchyTransform_le n
        (LineDeriv.lineDerivOpCLM ℝ 𝓢(ℂ, F) (1 : ℂ) f)
      obtain ⟨C₂, hC₂⟩ := exists_norm_iteratedFDeriv_cauchyTransform_le n
        (LineDeriv.lineDerivOpCLM ℝ 𝓢(ℂ, F) Complex.I f)
      let L₁ : F →L[ℝ] (ℂ →L[ℝ] F) :=
        ContinuousLinearMap.smulRightL ℝ ℂ F Complex.reCLM
      let L₂ : F →L[ℝ] (ℂ →L[ℝ] F) :=
        ContinuousLinearMap.smulRightL ℝ ℂ F Complex.imCLM
      refine ⟨‖L₁‖ * max C₁ 0 + ‖L₂‖ * max C₂ 0, fun w ↦ ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, fderiv_cauchyTransform_eq f]
      have hcd₁ : ContDiff ℝ n
          (TauCeti.cauchyTransform (LineDeriv.lineDerivOpCLM ℝ 𝓢(ℂ, F) (1 : ℂ) f)) :=
        (contDiff_cauchyTransform _).of_le (by simp)
      have hcd₂ : ContDiff ℝ n
          (TauCeti.cauchyTransform (LineDeriv.lineDerivOpCLM ℝ 𝓢(ℂ, F) Complex.I f)) :=
        (contDiff_cauchyTransform _).of_le (by simp)
      have hadd := congrFun (iteratedFDeriv_add (L₁.contDiff.comp hcd₁) (L₂.contDiff.comp hcd₂)) w
      change ‖iteratedFDeriv ℝ n
        ((L₁ ∘ TauCeti.cauchyTransform (LineDeriv.lineDerivOpCLM ℝ 𝓢(ℂ, F) (1 : ℂ) f)) +
          (L₂ ∘ TauCeti.cauchyTransform (LineDeriv.lineDerivOpCLM ℝ 𝓢(ℂ, F) Complex.I f))) w‖ ≤ _
      rw [hadd]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · calc ‖iteratedFDeriv ℝ n (L₁ ∘ _) w‖
            ≤ ‖L₁‖ * ‖iteratedFDeriv ℝ n
                (TauCeti.cauchyTransform (LineDeriv.lineDerivOpCLM ℝ 𝓢(ℂ, F) (1 : ℂ) f)) w‖ :=
              L₁.norm_iteratedFDeriv_comp_left hcd₁.contDiffAt (le_refl _)
          _ ≤ ‖L₁‖ * max C₁ 0 :=
              mul_le_mul_of_nonneg_left ((hC₁ w).trans (le_max_left _ _)) (norm_nonneg _)
      · calc ‖iteratedFDeriv ℝ n (L₂ ∘ _) w‖
            ≤ ‖L₂‖ * ‖iteratedFDeriv ℝ n
                (TauCeti.cauchyTransform (LineDeriv.lineDerivOpCLM ℝ 𝓢(ℂ, F) Complex.I f)) w‖ :=
              L₂.norm_iteratedFDeriv_comp_left hcd₂.contDiffAt (le_refl _)
          _ ≤ ‖L₂‖ * max C₂ 0 :=
              mul_le_mul_of_nonneg_left ((hC₂ w).trans (le_max_left _ _)) (norm_nonneg _)

/-- Every iterated real derivative of `TauCeti.cauchyTransform f` is uniformly bounded on `ℂ`, so
`TauCeti.cauchyTransform f` has temperate growth. -/
theorem hasTemperateGrowth_cauchyTransform (f : 𝓢(ℂ, F)) :
    (TauCeti.cauchyTransform f).HasTemperateGrowth := by
  refine ⟨contDiff_cauchyTransform f, fun n ↦ ?_⟩
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_cauchyTransform_le n f
  refine ⟨0, C, fun w ↦ ?_⟩
  simpa using hC w

end ComplexBanach

/-- Multiplicative product identity for planar Cauchy transforms of scalar Schwartz functions:
`(bar∂⁻¹ f) * (bar∂⁻¹ g) = bar∂⁻¹ (f * bar∂⁻¹ g + g * bar∂⁻¹ f)`. -/
theorem cauchyTransform_mul_cauchyTransform (f g : 𝓢(ℂ, ℂ)) (w : ℂ) :
    TauCeti.cauchyTransform f w * TauCeti.cauchyTransform g w =
      TauCeti.cauchyTransform
        (smulLeftCLM ℂ (TauCeti.cauchyTransform g) f +
          smulLeftCLM ℂ (TauCeti.cauchyTransform f) g) w := by
  set rhsSchwartz : 𝓢(ℂ, ℂ) :=
    smulLeftCLM ℂ (TauCeti.cauchyTransform g) f +
      smulLeftCLM ℂ (TauCeti.cauchyTransform f) g
  let H : ℂ → ℂ := fun z ↦
    TauCeti.cauchyTransform f z * TauCeti.cauchyTransform g z -
      TauCeti.cauchyTransform rhsSchwartz z
  have hTf : ContDiff ℝ ∞ (TauCeti.cauchyTransform f) := contDiff_cauchyTransform f
  have hTg : ContDiff ℝ ∞ (TauCeti.cauchyTransform g) := contDiff_cauchyTransform g
  have hTrhs : ContDiff ℝ ∞ (TauCeti.cauchyTransform rhsSchwartz) :=
    contDiff_cauchyTransform rhsSchwartz
  have hH_diff : Differentiable ℝ H :=
    ((hTf.differentiable (by simp)).mul (hTg.differentiable (by simp))).sub
      (hTrhs.differentiable (by simp))
  have hH_dbar : ∀ z : ℂ, TauCeti.conjWirtingerDeriv H z = 0 := by
    intro z
    ext v
    have h1 : TauCeti.conjWirtingerDeriv H z 1 = 0 := by
      have hdf : DifferentiableAt ℝ (TauCeti.cauchyTransform f) z :=
        (hTf.differentiable (by simp)).differentiableAt
      have hdg : DifferentiableAt ℝ (TauCeti.cauchyTransform g) z :=
        (hTg.differentiable (by simp)).differentiableAt
      have hdr : DifferentiableAt ℝ (TauCeti.cauchyTransform rhsSchwartz) z :=
        (hTrhs.differentiable (by simp)).differentiableAt
      have hmul : (TauCeti.conjWirtingerDeriv
          (TauCeti.cauchyTransform f * TauCeti.cauchyTransform g) z) 1 =
          (TauCeti.cauchyTransform f z • TauCeti.conjWirtingerDeriv (TauCeti.cauchyTransform g) z +
            TauCeti.cauchyTransform g z •
              TauCeti.conjWirtingerDeriv (TauCeti.cauchyTransform f) z) 1 :=
        congrArg (fun L ↦ L 1) (TauCeti.conjWirtingerDeriv_fun_mul hdf hdg)
      change TauCeti.conjWirtingerDeriv
        (TauCeti.cauchyTransform f * TauCeti.cauchyTransform g -
          TauCeti.cauchyTransform rhsSchwartz) z 1 = 0
      rw [TauCeti.conjWirtingerDeriv_sub (hdf.mul hdg) hdr, sub_apply, hmul,
        add_apply, smul_apply, smul_apply,
        conjWirtingerDeriv_cauchyTransform, conjWirtingerDeriv_cauchyTransform,
        conjWirtingerDeriv_cauchyTransform]
      simp only [rhsSchwartz, add_apply,
        smulLeftCLM_apply_apply (hasTemperateGrowth_cauchyTransform g),
        smulLeftCLM_apply_apply (hasTemperateGrowth_cauchyTransform f), smul_eq_mul]
      ring
    have hv : v = v • (1 : ℂ) := ((smul_eq_mul v 1).trans (mul_one v)).symm
    rw [hv, map_smulₛₗ, h1, smul_zero, zero_apply]
  have hH_hol : Differentiable ℂ H := fun z ↦
    (TauCeti.differentiableAt_iff_conjWirtingerDeriv_eq_zero (hH_diff z)).mpr (hH_dbar z)
  have hH_lim : Tendsto H (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    simpa only [H, mul_zero, sub_self] using
      ((tendsto_cauchyTransform_cobounded f).mul (tendsto_cauchyTransform_cobounded g)).sub
        (tendsto_cauchyTransform_cobounded rhsSchwartz)
  exact sub_eq_zero.mp (hH_hol.apply_eq_of_tendsto_cocompact w hH_lim)

end SchwartzMap

namespace Complex

/-- The conjugate planar Cauchy transform `(∂⁻¹ f)(w) = π⁻¹ ∫ (conj (w - z))⁻¹ * f(z) dA(z)`,
inverting the complex-linear Wirtinger derivative `∂ = (∂_x - i ∂_y) / 2`. -/
@[expose] noncomputable def conjCauchyTransform (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ z, (starRingEnd ℂ (w - z))⁻¹ * f z

/-- Defining integral formula for `Complex.conjCauchyTransform`. -/
theorem conjCauchyTransform_apply (f : ℂ → ℂ) (w : ℂ) :
    conjCauchyTransform f w = (Real.pi : ℂ)⁻¹ * ∫ z, (starRingEnd ℂ (w - z))⁻¹ * f z :=
  rfl

/-- Complex conjugation intertwines `TauCeti.cauchyTransform` and `Complex.conjCauchyTransform`. -/
theorem conj_cauchyTransform (f : ℂ → ℂ) (w : ℂ) :
    starRingEnd ℂ (TauCeti.cauchyTransform f w) =
      conjCauchyTransform (fun z ↦ starRingEnd ℂ (f z)) w := by
  rw [TauCeti.cauchyTransform_apply, conjCauchyTransform_apply, smul_eq_mul, map_mul,
    map_inv₀, Complex.conj_ofReal, ← integral_conj]
  congr 2
  funext z
  rw [smul_eq_mul, map_mul, map_inv₀]

/-- Complex conjugation intertwines `Complex.conjCauchyTransform` and `TauCeti.cauchyTransform`. -/
theorem conj_conjCauchyTransform (f : ℂ → ℂ) (w : ℂ) :
    starRingEnd ℂ (conjCauchyTransform f w) =
      TauCeti.cauchyTransform (fun z ↦ starRingEnd ℂ (f z)) w := by
  have h := congrArg (starRingEnd ℂ) (conj_cauchyTransform (fun z ↦ starRingEnd ℂ (f z)) w)
  simpa only [starRingEnd_self_apply] using h.symm

end Complex

namespace SchwartzMap

/-- Pointwise conjugation of a scalar Schwartz function `f : 𝓢(ℂ, ℂ)` as a Schwartz function. -/
@[expose] noncomputable def conjSchwartz (f : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) :=
  postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap f

@[simp]
theorem conjSchwartz_apply (f : 𝓢(ℂ, ℂ)) (z : ℂ) :
    conjSchwartz f z = starRingEnd ℂ (f z) := by
  rw [conjSchwartz, postcompCLM_apply]
  rfl

@[simp]
theorem conjSchwartz_conjSchwartz (f : 𝓢(ℂ, ℂ)) :
    conjSchwartz (conjSchwartz f) = f := by
  ext z
  simp

/-- Conjugating `wirtingerDerivCLM` produces `conjWirtingerDerivCLM` of the conjugated Schwartz
function. -/
theorem conj_wirtingerDerivCLM_apply (f : 𝓢(ℂ, ℂ)) (z : ℂ) :
    starRingEnd ℂ (wirtingerDerivCLM ℂ f z) = conjWirtingerDerivCLM ℂ (conjSchwartz f) z := by
  simp only [wirtingerDerivCLM_apply, conjWirtingerDerivCLM_apply, TauCeti.wirtingerDeriv_apply,
    TauCeti.conjWirtingerDeriv_apply, smul_eq_mul, mul_one]
  have hf_diff : DifferentiableAt ℝ (f : ℂ → ℂ) z :=
    ((f.smooth ⊤).differentiable (by simp)).differentiableAt
  have hconj_fun : (conjSchwartz f : ℂ → ℂ) = fun y : ℂ ↦ starRingEnd ℂ (f y) :=
    funext (conjSchwartz_apply f)
  have hcomp : fderiv ℝ (fun y : ℂ ↦ starRingEnd ℂ (f y)) z =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (f : ℂ → ℂ) z) :=
    (Complex.conjCLE.hasFDerivAt.comp z hf_diff.hasFDerivAt).fderiv
  have h1 : fderiv ℝ (conjSchwartz f : ℂ → ℂ) z 1 =
      starRingEnd ℂ (fderiv ℝ (f : ℂ → ℂ) z 1) := by
    rw [hconj_fun, hcomp]
    simp
  have hI : fderiv ℝ (conjSchwartz f : ℂ → ℂ) z Complex.I =
      starRingEnd ℂ (fderiv ℝ (f : ℂ → ℂ) z Complex.I) := by
    rw [hconj_fun, hcomp]
    simp
  rw [h1, hI]
  simp only [map_mul, map_sub, map_inv₀, map_ofNat, Complex.conj_I]
  ring

/-- Conjugating `conjWirtingerDerivCLM` produces `wirtingerDerivCLM` of the conjugated Schwartz
function. -/
theorem conj_conjWirtingerDerivCLM_apply (f : 𝓢(ℂ, ℂ)) (z : ℂ) :
    starRingEnd ℂ (conjWirtingerDerivCLM ℂ f z) = wirtingerDerivCLM ℂ (conjSchwartz f) z := by
  have h := congrArg (starRingEnd ℂ) (conj_wirtingerDerivCLM_apply (conjSchwartz f) z)
  simpa only [conjSchwartz_conjSchwartz, starRingEnd_self_apply] using h.symm

/-- Smoothness of `Complex.conjCauchyTransform f` for `f : 𝓢(ℂ, ℂ)`. -/
theorem contDiff_conjCauchyTransform (f : 𝓢(ℂ, ℂ)) :
    ContDiff ℝ ∞ (Complex.conjCauchyTransform f) := by
  have heq : Complex.conjCauchyTransform f =
      fun w ↦ starRingEnd ℂ (TauCeti.cauchyTransform (conjSchwartz f) w) := by
    funext w
    rw [Complex.conj_cauchyTransform]
    congr 2
    funext z
    simp
  rw [heq]
  exact Complex.conjCLE.contDiff.comp (contDiff_cauchyTransform (conjSchwartz f))

/-- On Schwartz space `𝓢(ℂ, ℂ)`, `Complex.conjCauchyTransform` is a right inverse to `∂`:
`TauCeti.wirtingerDeriv (Complex.conjCauchyTransform f) w 1 = f w`. -/
theorem wirtingerDeriv_conjCauchyTransform (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    TauCeti.wirtingerDeriv (Complex.conjCauchyTransform f) w 1 = f w := by
  have heq : Complex.conjCauchyTransform f =
      fun z ↦ starRingEnd ℂ (TauCeti.cauchyTransform (conjSchwartz f) z) := by
    funext z
    rw [Complex.conj_cauchyTransform]
    congr 2
    funext y
    simp
  have hd : DifferentiableAt ℝ (TauCeti.cauchyTransform (conjSchwartz f)) w :=
    ((contDiff_cauchyTransform (conjSchwartz f)).differentiable (by simp)).differentiableAt
  have hcomp : fderiv ℝ (Complex.conjCauchyTransform f) w =
      Complex.conjCLE.toContinuousLinearMap.comp
        (fderiv ℝ (TauCeti.cauchyTransform (conjSchwartz f)) w) := by
    rw [heq]
    exact (Complex.conjCLE.hasFDerivAt.comp w hd.hasFDerivAt).fderiv
  have hconj := congrArg (starRingEnd ℂ)
    (conjWirtingerDeriv_cauchyTransform (conjSchwartz f) w)
  simp only [TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, smul_eq_mul,
    mul_one, conjSchwartz_apply, starRingEnd_self_apply] at hconj ⊢
  rw [hcomp, ← hconj]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, map_mul, map_add, map_inv₀, map_ofNat, Complex.conj_I]
  ring

/-- On Schwartz space `𝓢(ℂ, ℂ)`, `Complex.conjCauchyTransform` is a left inverse to `∂`:
`Complex.conjCauchyTransform (wirtingerDerivCLM ℂ f) w = f w`. -/
theorem conjCauchyTransform_wirtingerDeriv (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    Complex.conjCauchyTransform (wirtingerDerivCLM ℂ f) w = f w := by
  apply (starRingEnd ℂ).injective
  rw [Complex.conj_conjCauchyTransform]
  have heq : (fun z ↦ starRingEnd ℂ (wirtingerDerivCLM ℂ f z)) =
      (conjWirtingerDerivCLM ℂ (conjSchwartz f) : ℂ → ℂ) :=
    funext (conj_wirtingerDerivCLM_apply f)
  rw [heq, cauchyTransform_conjWirtingerDeriv, conjSchwartz_apply]

/-- On Schwartz space `𝓢(ℂ, ℂ)`, `bar∂` commutes with `Complex.conjCauchyTransform`:
`TauCeti.conjWirtingerDeriv (Complex.conjCauchyTransform f) w 1 =`
`Complex.conjCauchyTransform (conjWirtingerDerivCLM ℂ f) w`. -/
theorem conjWirtingerDeriv_conjCauchyTransform (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    TauCeti.conjWirtingerDeriv (Complex.conjCauchyTransform f) w 1 =
      Complex.conjCauchyTransform (conjWirtingerDerivCLM ℂ f) w := by
  apply (starRingEnd ℂ).injective
  rw [Complex.conj_conjCauchyTransform]
  have heq1 : (fun z ↦ starRingEnd ℂ (conjWirtingerDerivCLM ℂ f z)) =
      (wirtingerDerivCLM ℂ (conjSchwartz f) : ℂ → ℂ) :=
    funext (conj_conjWirtingerDerivCLM_apply f)
  rw [heq1, ← wirtingerDeriv_cauchyTransform]
  have heq2 : Complex.conjCauchyTransform f =
      fun z ↦ starRingEnd ℂ (TauCeti.cauchyTransform (conjSchwartz f) z) := by
    funext z
    rw [Complex.conj_cauchyTransform]
    congr 2
    funext y
    simp
  have hd : DifferentiableAt ℝ (TauCeti.cauchyTransform (conjSchwartz f)) w :=
    ((contDiff_cauchyTransform (conjSchwartz f)).differentiable (by simp)).differentiableAt
  have hcomp : fderiv ℝ (Complex.conjCauchyTransform f) w =
      Complex.conjCLE.toContinuousLinearMap.comp
        (fderiv ℝ (TauCeti.cauchyTransform (conjSchwartz f)) w) := by
    rw [heq2]
    exact (Complex.conjCLE.hasFDerivAt.comp w hd.hasFDerivAt).fderiv
  simp only [TauCeti.conjWirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, smul_eq_mul, mul_one]
  rw [hcomp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, starRingEnd_self_apply, map_mul, map_add, map_inv₀, map_ofNat,
    Complex.conj_I]
  ring

end SchwartzMap

namespace Complex

private lemma continuous_conjWirtingerDeriv_bump (φ : ContDiffBump (0 : ℂ)) (R : ℝ) :
    Continuous (fun k : ℂ ↦ TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1) := by
  have hφ_cd1 : ContDiff ℝ 1 (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((φ.contDiff (n := 1)).comp (contDiff_id.const_smul R⁻¹))
  have hfd_cont : Continuous (fderiv ℝ (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ))) :=
    hφ_cd1.continuous_fderiv one_ne_zero
  simp only [TauCeti.conjWirtingerDeriv_apply]
  exact ((hfd_cont.clm_apply continuous_const).add
    ((hfd_cont.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹

/-- Cutoff integration by parts at `0` for `k^n * bar∂ g(k)` using compact-support
Cauchy–Pompeiu. -/
private theorem cauchy_pompeiu_cutoff_pow (φ : ContDiffBump (0 : ℂ))
    {n : ℕ} {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g)
    (hint : Integrable (fun k : ℂ ↦ k ^ n * TauCeti.conjWirtingerDeriv g k 1) volume)
    {R : ℝ} (hR : 0 < R) :
    (Real.pi : ℂ)⁻¹ * ∫ k : ℂ,
        (φ (R⁻¹ • k) : ℂ) * (k ^ n * TauCeti.conjWirtingerDeriv g k 1) =
      -(Real.pi : ℂ)⁻¹ * ∫ k : ℂ,
        TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 * (k ^ n * g k) := by
  have hφ_cd1 : ContDiff ℝ 1 (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((φ.contDiff (n := 1)).comp (contDiff_id.const_smul R⁻¹))
  have hφ_diff : Differentiable ℝ (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) :=
    hφ_cd1.differentiable one_ne_zero
  let uR : ℂ → ℂ := fun k ↦ (φ (R⁻¹ • k) : ℂ) * (k ^ (n + 1) * g k)
  have huR_supp : HasCompactSupport uR :=
    ((φ.hasCompactSupport.comp_smul (inv_ne_zero hR.ne')).comp_left Complex.ofReal_zero).mul_right
  have huR_cd : ContDiff ℝ 1 uR := hφ_cd1.mul ((contDiff_id.pow (n + 1)).mul hg)
  have hcp := huR_supp.cauchyTransform_conjWirtingerDeriv huR_cd 0
  have huR_zero : uR 0 = 0 := by
    simp [uR, zero_pow (by omega : n + 1 ≠ 0)]
  rw [huR_zero, TauCeti.cauchyTransform_apply] at hcp
  have hπ : (Real.pi : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [smul_eq_mul, mul_eq_zero, or_iff_right hπ] at hcp
  have hae : (fun k : ℂ ↦ (0 - k)⁻¹ • TauCeti.conjWirtingerDeriv uR k 1) =ᵐ[volume]
      fun k : ℂ ↦ -((φ (R⁻¹ • k) : ℂ) * (k ^ n * TauCeti.conjWirtingerDeriv g k 1) +
        TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 * (k ^ n * g k)) := by
    filter_upwards [volume.ae_ne 0] with k hk
    have hpow_hol : Differentiable ℂ (fun z : ℂ ↦ z ^ (n + 1)) := differentiable_id.pow (n + 1)
    have hg_d : DifferentiableAt ℝ g k := (hg.differentiable one_ne_zero).differentiableAt
    have hdbar_uR : TauCeti.conjWirtingerDeriv uR k 1 =
        (φ (R⁻¹ • k) : ℂ) * (k ^ (n + 1) * TauCeti.conjWirtingerDeriv g k 1) +
          TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 *
            (k ^ (n + 1) * g k) := by
      have h1 := congrArg (fun L ↦ L 1)
        (TauCeti.conjWirtingerDeriv_fun_mul (hφ_diff.differentiableAt (x := k))
          ((hpow_hol.differentiableAt (x := k).restrictScalars ℝ).mul hg_d))
      have h2 := congrArg (fun L ↦ L 1) (TauCeti.conjWirtingerDeriv_fun_mul
        ((hpow_hol.differentiableAt (x := k)).restrictScalars ℝ) hg_d)
      have h1' : (TauCeti.conjWirtingerDeriv uR k) 1 =
          (((φ (R⁻¹ • k) : ℂ) • TauCeti.conjWirtingerDeriv ((fun z : ℂ ↦ z ^ (n + 1)) * g) k +
            (((fun z : ℂ ↦ z ^ (n + 1)) * g) k) •
              TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k :
                ℂ →L⋆[ℂ] ℂ)) 1 := h1
      have h2' : (TauCeti.conjWirtingerDeriv ((fun z : ℂ ↦ z ^ (n + 1)) * g) k) 1 =
          (k ^ (n + 1) • TauCeti.conjWirtingerDeriv g k +
            g k • TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ z ^ (n + 1)) k) 1 := h2
      rw [h1', add_apply, smul_apply, smul_apply, h2', add_apply, smul_apply, smul_apply,
        (hpow_hol.differentiableAt (x := k)).conjWirtingerDeriv_eq_zero]
      simp only [zero_apply, smul_eq_mul, Pi.mul_apply]
      ring
    rw [smul_eq_mul, zero_sub, inv_neg, hdbar_uR]
    have hpow_eq : k ^ (n + 1) = k * k ^ n := pow_succ' k n
    rw [hpow_eq]
    calc -k⁻¹ * ((φ (R⁻¹ • k) : ℂ) * (k * k ^ n * TauCeti.conjWirtingerDeriv g k 1) +
            TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 *
              (k * k ^ n * g k))
        = -(k⁻¹ * k) * ((φ (R⁻¹ • k) : ℂ) * (k ^ n * TauCeti.conjWirtingerDeriv g k 1) +
            TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 * (k ^ n * g k)) := by
            ring
      _ = -((φ (R⁻¹ • k) : ℂ) * (k ^ n * TauCeti.conjWirtingerDeriv g k 1) +
            TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 * (k ^ n * g k)) := by
            rw [inv_mul_cancel₀ hk, neg_one_mul]
  rw [integral_congr_ae hae, integral_neg, neg_eq_zero] at hcp
  have hint1 : Integrable
      (fun k : ℂ ↦ (φ (R⁻¹ • k) : ℂ) * (k ^ n * TauCeti.conjWirtingerDeriv g k 1)) volume := by
    refine hint.norm.mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.comp
        (φ.continuous.comp (continuous_id.const_smul R⁻¹))).aestronglyMeasurable).mul
        hint.aestronglyMeasurable
    · filter_upwards with k
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg φ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) φ.le_one
  have hint2 : Integrable (fun k : ℂ ↦
      TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 * (k ^ n * g k)) volume := by
    have hsupp : HasCompactSupport (fun k : ℂ ↦
        TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 * (k ^ n * g k)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : ℂ) (R * φ.rOut)) fun k hk ↦ ?_
      rw [Function.mem_support] at hk
      rw [mem_closedBall, dist_zero_right]
      by_contra hlt
      push Not at hlt
      have hev : (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) =ᶠ[𝓝 k] 0 := by
        have hopen : IsOpen {z : ℂ | R * φ.rOut < ‖z‖} :=
          isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds hlt] with z hz
        have h2 : φ.rOut ≤ dist (R⁻¹ • z) 0 := by
          rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
            le_inv_mul_iff₀ hR]
          linarith
        rw [Pi.zero_apply, φ.zero_of_le_dist h2, Complex.ofReal_zero]
      rw [hev.conjWirtingerDeriv_eq] at hk
      simp at hk
    have hcont : Continuous (fun k : ℂ ↦
        TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 * (k ^ n * g k)) :=
      (continuous_conjWirtingerDeriv_bump φ R).mul ((continuous_pow n).mul hg.continuous)
    exact hcont.integrable_of_hasCompactSupport hsupp
  rw [integral_add hint1 hint2] at hcp
  have heq_int : ∫ k : ℂ, (φ (R⁻¹ • k) : ℂ) * (k ^ n * TauCeti.conjWirtingerDeriv g k 1) =
      -(∫ k : ℂ, TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 *
        (k ^ n * g k)) := eq_neg_of_add_eq_zero_left hcp
  rw [heq_int]
  ring

/-- Exact evaluation of `-π⁻¹ ∫ bar∂(χ_R) * k^n * (a₀ + ∑_{j=0}^n c_j / k^{j+1})` for a bump
function `φ` at `0`. -/
private theorem cauchy_pompeiu_cutoff_poly (φ : ContDiffBump (0 : ℂ)) (n : ℕ)
    (a₀ : ℂ) (c : Fin (n + 1) → ℂ) {R : ℝ} (hR : 0 < R) :
    -(Real.pi : ℂ)⁻¹ * ∫ k : ℂ,
        TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 *
          (k ^ n * (a₀ + ∑ j : Fin (n + 1), c j / k ^ ((j : ℕ) + 1))) =
      c ⟨n, Nat.lt_succ_self n⟩ := by
  have hφ_cd1 : ContDiff ℝ 1 (fun k : ℂ ↦ (φ (R⁻¹ • k) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((φ.contDiff (n := 1)).comp (contDiff_id.const_smul R⁻¹))
  have hφ_diff : Differentiable ℝ (fun k : ℂ ↦ (φ (R⁻¹ • k) : ℂ)) :=
    hφ_cd1.differentiable one_ne_zero
  let Ppoly : ℂ → ℂ := fun k ↦ a₀ * k ^ (n + 1) + ∑ j : Fin (n + 1), c j * k ^ (n - (j : ℕ))
  have hPpoly_hol : Differentiable ℂ Ppoly := by
    refine ((differentiable_id.pow (n + 1)).const_mul a₀).add ?_
    exact Differentiable.fun_sum fun j _ ↦ (differentiable_id.pow (n - (j : ℕ))).const_mul (c j)
  let wR : ℂ → ℂ := fun k ↦ (φ (R⁻¹ • k) : ℂ) * Ppoly k
  have hwR_supp : HasCompactSupport wR :=
    ((φ.hasCompactSupport.comp_smul (inv_ne_zero hR.ne')).comp_left Complex.ofReal_zero).mul_right
  have hwR_cd : ContDiff ℝ 1 wR :=
    hφ_cd1.mul ((hPpoly_hol.contDiff (n := 1)).restrict_scalars ℝ)
  have hcp := hwR_supp.cauchyTransform_conjWirtingerDeriv hwR_cd 0
  have hwR_zero : wR 0 = c ⟨n, Nat.lt_succ_self n⟩ := by
    have hφ0 : φ (0 : ℂ) = 1 := φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)
    have hP0 : Ppoly 0 = c ⟨n, Nat.lt_succ_self n⟩ := by
      simp only [Ppoly, zero_pow (by omega : n + 1 ≠ 0), mul_zero, zero_add]
      rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_self n⟩]
      · simp
      · intro j _ hj
        have hj_lt : (j : ℕ) < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2)
          (fun h ↦ hj (Fin.ext h))
        simp [zero_pow (by omega : n - (j : ℕ) ≠ 0)]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    simp [wR, hφ0, hP0]
  rw [hwR_zero, TauCeti.cauchyTransform_apply] at hcp
  have hae : (fun k : ℂ ↦ (0 - k)⁻¹ • TauCeti.conjWirtingerDeriv wR k 1) =ᵐ[volume]
      fun k : ℂ ↦ -(TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 *
        (k ^ n * (a₀ + ∑ j : Fin (n + 1), c j / k ^ ((j : ℕ) + 1)))) := by
    filter_upwards [volume.ae_ne 0] with k hk
    have hdbar_wR : TauCeti.conjWirtingerDeriv wR k 1 =
        TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 * Ppoly k := by
      have h1 := congrArg (fun L ↦ L 1)
        (TauCeti.conjWirtingerDeriv_fun_mul (hφ_diff.differentiableAt (x := k))
          ((hPpoly_hol.differentiableAt (x := k)).restrictScalars ℝ))
      dsimp only [wR]
      rw [h1, add_apply, smul_apply, smul_apply,
        (hPpoly_hol.differentiableAt (x := k)).conjWirtingerDeriv_eq_zero]
      simp [mul_comm]
    have hP_eq : Ppoly k = k * (k ^ n * (a₀ + ∑ j : Fin (n + 1), c j / k ^ ((j : ℕ) + 1))) := by
      simp only [Ppoly, mul_add, Finset.mul_sum]
      congr 1
      · rw [pow_succ']
        ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj_le : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.2
        have hpow_split : k ^ (n + 1) = k ^ (n - (j : ℕ)) * k ^ ((j : ℕ) + 1) := by
          rw [← pow_add]
          congr 1
          omega
        calc c j * k ^ (n - (j : ℕ))
            = (c j * k ^ (n - (j : ℕ)) * k ^ ((j : ℕ) + 1)) / k ^ ((j : ℕ) + 1) := by
                rw [mul_div_cancel_right₀ _ (pow_ne_zero ((j : ℕ) + 1) hk)]
          _ = (c j * k ^ (n + 1)) / k ^ ((j : ℕ) + 1) := by
                rw [mul_assoc, ← hpow_split]
          _ = k * (k ^ n * (c j / k ^ ((j : ℕ) + 1))) := by
                rw [pow_succ']
                ring
    rw [smul_eq_mul, zero_sub, inv_neg, hdbar_wR, hP_eq]
    calc -k⁻¹ * (TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 *
            (k * (k ^ n * (a₀ + ∑ j : Fin (n + 1), c j / k ^ ((j : ℕ) + 1)))))
        = -(k⁻¹ * k) * (TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 *
            (k ^ n * (a₀ + ∑ j : Fin (n + 1), c j / k ^ ((j : ℕ) + 1)))) := by ring
      _ = -(TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 *
            (k ^ n * (a₀ + ∑ j : Fin (n + 1), c j / k ^ ((j : ℕ) + 1)))) := by
            rw [inv_mul_cancel₀ hk, neg_one_mul]
  rw [integral_congr_ae hae, integral_neg, smul_eq_mul, mul_neg, ← neg_mul] at hcp
  exact hcp

/-- Vanishing of the `o(‖k‖^{-(n+1)})` remainder integral against `bar∂(χ_{m+1}) k^n` as
`m → ∞` for the standard unit bump `φ = ⟨1, 2, ...⟩`. -/
private theorem tendsto_cauchy_pompeiu_cutoff_rem {n : ℕ} {rem : ℂ → ℂ}
    (hasy : rem =o[cobounded ℂ] (fun k : ℂ ↦ ‖k‖ ^ (-(n + 1 : ℤ)))) :
    let φ : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    Tendsto (fun m : ℕ ↦
      -(Real.pi : ℂ)⁻¹ * ∫ k : ℂ,
        TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (((m + 1 : ℝ)⁻¹) • z) : ℂ)) k 1 *
          (k ^ n * rem k)) atTop (𝓝 0) := by
  intro φ
  obtain ⟨Mφ, hMφ⟩ :=
    (φ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
      ((φ.contDiff (n := 2)).continuous_fderiv (by norm_num))
  let Cφ : ℝ := |Mφ| + 1
  have hCφ : 0 < Cφ := by positivity
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε / (8 * Cφ) := div_pos hε (by positivity)
  have hlittle := hasy.def hε'
  rw [Metric.cobounded_eq_cocompact, Filter.eventually_iff_exists_mem] at hlittle
  obtain ⟨S, hS_mem, hS⟩ := hlittle
  obtain ⟨K, hK_cpct, hK_sub⟩ := mem_cocompact.mp hS_mem
  obtain ⟨R₀, hR₀⟩ := hK_cpct.isBounded.subset_closedBall 0
  refine ⟨Nat.ceil (max R₀ 1), fun m hm ↦ ?_⟩
  set R : ℝ := (m : ℝ) + 1
  have hR1 : 1 ≤ R := by
    have : max R₀ 1 ≤ m := Nat.ceil_le.mp hm
    have : (1 : ℝ) ≤ m := (le_max_right R₀ 1).trans this
    linarith
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hR_gt : R₀ < R := by
    have : max R₀ 1 ≤ m := Nat.ceil_le.mp hm
    have : R₀ ≤ m := (le_max_left R₀ 1).trans this
    linarith
  have hS_ann : ∀ k : ℂ, R ≤ ‖k‖ → k ∈ S := by
    intro k hk
    apply hK_sub
    intro hkK
    have h1 : ‖k‖ ≤ R₀ := by simpa using hR₀ hkK
    linarith
  have hdbar_bound : ∀ k : ℂ,
      ‖TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1‖ ≤ Cφ * R⁻¹ := by
    intro k
    have hfd : ‖fderiv ℝ (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k‖ ≤ Cφ * R⁻¹ := by
      have h1 : HasFDerivAt (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ))
          (Complex.ofRealCLM.toContinuousLinearMap.comp
            ((fderiv ℝ (⇑φ) (R⁻¹ • k)).comp (R⁻¹ • ContinuousLinearMap.id ℝ ℂ))) k :=
        (Complex.ofRealCLM.hasFDerivAt (x := φ (R⁻¹ • k))).comp k
          ((((φ.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt
            (x := R⁻¹ • k)).hasFDerivAt.comp k ((hasFDerivAt_id k).const_smul R⁻¹))
      rw [h1.fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hofR : ‖Complex.ofRealCLM.toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
      calc ‖Complex.ofRealCLM.toContinuousLinearMap‖ *
            ‖(fderiv ℝ (⇑φ) (R⁻¹ • k)).comp (R⁻¹ • ContinuousLinearMap.id ℝ ℂ)‖
          ≤ 1 * (‖fderiv ℝ (⇑φ) (R⁻¹ • k)‖ * ‖R⁻¹ • ContinuousLinearMap.id ℝ ℂ‖) :=
            mul_le_mul hofR (ContinuousLinearMap.opNorm_comp_le _ _)
              (norm_nonneg _) zero_le_one
        _ ≤ 1 * (Cφ * (R⁻¹ * 1)) := by
            gcongr
            · exact (hMφ (R⁻¹ • k)).trans
                ((le_abs_self Mφ).trans (le_add_of_nonneg_right zero_le_one))
            · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR0.le),
                ContinuousLinearMap.norm_id]
        _ = Cφ * R⁻¹ := by ring
    calc ‖TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1‖
        ≤ ‖fderiv ℝ (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k‖ * ‖(1 : ℂ)‖ :=
          TauCeti.norm_conjWirtingerDeriv_apply_le _ _ _
      _ ≤ (Cφ * R⁻¹) * 1 := by
          rw [norm_one]
          exact mul_le_mul_of_nonneg_right hfd zero_le_one
      _ = Cφ * R⁻¹ := mul_one _
  have hpt_bound : ∀ k : ℂ,
      ‖TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 * (k ^ n * rem k)‖ ≤
        (closedBall (0 : ℂ) (2 * R)).indicator
          (fun _ : ℂ ↦ (Cφ * R⁻¹) * ((ε / (8 * Cφ)) * R⁻¹)) k := by
    intro k
    by_cases hk_lt : ‖k‖ < R
    · have hev : (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) =ᶠ[𝓝 k] fun _ ↦ (1 : ℂ) := by
        have hopen : IsOpen {z : ℂ | ‖z‖ < R} := isOpen_lt continuous_norm continuous_const
        filter_upwards [hopen.mem_nhds hk_lt] with z hz
        have hnorm : ‖R⁻¹ • z‖ ≤ φ.rIn := by
          dsimp only [φ]
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, inv_mul_le_iff₀ hR0]
          linarith
        have hφ1 : φ (R⁻¹ • z) = 1 :=
          φ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hnorm)
        rw [hφ1]
        simp
      rw [hev.conjWirtingerDeriv_eq]
      simp only [differentiableAt_const, DifferentiableAt.conjWirtingerDeriv_eq_zero, zero_apply,
        zero_mul, norm_zero]
      exact indicator_nonneg (fun (_ : ℂ) _ ↦ by positivity) k
    · push Not at hk_lt
      by_cases hk_gt : 2 * R < ‖k‖
      · have hev : (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) =ᶠ[𝓝 k] 0 := by
          have hopen : IsOpen {z : ℂ | 2 * R < ‖z‖} :=
            isOpen_lt continuous_const continuous_norm
          filter_upwards [hopen.mem_nhds hk_gt] with z hz
          have h2 : φ.rOut ≤ dist (R⁻¹ • z) 0 := by
            dsimp only [φ]
            rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le,
              le_inv_mul_iff₀ hR0]
            linarith
          have h0 : φ (R⁻¹ • z) = 0 := φ.zero_of_le_dist h2
          rw [Pi.zero_apply, h0, Complex.ofReal_zero]
        rw [hev.conjWirtingerDeriv_eq]
        simp only [differentiableAt_zero, DifferentiableAt.conjWirtingerDeriv_eq_zero, zero_apply,
          zero_mul, norm_zero]
        exact indicator_nonneg (fun (_ : ℂ) _ ↦ by positivity) k
      · push Not at hk_gt
        have hmem : k ∈ closedBall (0 : ℂ) (2 * R) := by
          simpa [mem_closedBall, dist_zero_right] using hk_gt
        rw [indicator_of_mem hmem, norm_mul, norm_mul, norm_pow]
        have hk0 : 0 < ‖k‖ := hR0.trans_le hk_lt
        have hrem_k : ‖rem k‖ ≤ (ε / (8 * Cφ)) * ‖k‖ ^ (-(n + 1 : ℤ)) := by
          have hkS := hS k (hS_ann k hk_lt)
          have hnn : 0 ≤ ‖k‖ ^ (-(n + 1 : ℤ)) := zpow_nonneg (norm_nonneg _) _
          simpa [Real.norm_of_nonneg hnn] using hkS
        have hkn_rem : ‖k‖ ^ n * ‖rem k‖ ≤ (ε / (8 * Cφ)) * R⁻¹ := by
          calc ‖k‖ ^ n * ‖rem k‖
              ≤ ‖k‖ ^ n * ((ε / (8 * Cφ)) * ‖k‖ ^ (-(n + 1 : ℤ))) :=
                mul_le_mul_of_nonneg_left hrem_k (pow_nonneg (norm_nonneg _) _)
            _ = (ε / (8 * Cφ)) * ((‖k‖ : ℝ) ^ (n : ℤ) * ‖k‖ ^ (-(n + 1 : ℤ))) := by
                rw [zpow_natCast]
                ring
            _ = (ε / (8 * Cφ)) * ‖k‖ ^ (-1 : ℤ) := by
                rw [← zpow_add₀ hk0.ne']
                congr 2
                omega
            _ = (ε / (8 * Cφ)) * ‖k‖⁻¹ := by rw [zpow_neg_one]
            _ ≤ (ε / (8 * Cφ)) * R⁻¹ := by gcongr
        exact mul_le_mul (hdbar_bound k) hkn_rem (by positivity) (by positivity)
  have hvol_lt : volume (closedBall (0 : ℂ) (2 * R)) < ⊤ := by
    rw [Complex.volume_closedBall]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top
  have hint_ind : Integrable ((closedBall (0 : ℂ) (2 * R)).indicator
      (fun _ : ℂ ↦ (Cφ * R⁻¹) * ((ε / (8 * Cφ)) * R⁻¹))) volume :=
    (integrableOn_const (hs := hvol_lt.ne)).integrable_indicator measurableSet_closedBall
  have hnorm_int : ‖∫ k : ℂ,
      TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 * (k ^ n * rem k)‖ ≤
      Real.pi * (4 * R ^ 2) * ((Cφ * R⁻¹) * ((ε / (8 * Cφ)) * R⁻¹)) := by
    calc ‖∫ k : ℂ,
            TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 * (k ^ n * rem k)‖
        ≤ ∫ k : ℂ,
            ‖TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 *
              (k ^ n * rem k)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ k : ℂ, (closedBall (0 : ℂ) (2 * R)).indicator
            (fun _ : ℂ ↦ (Cφ * R⁻¹) * ((ε / (8 * Cφ)) * R⁻¹)) k :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_ind
            (Eventually.of_forall hpt_bound)
      _ = (volume.real (closedBall (0 : ℂ) (2 * R))) *
            ((Cφ * R⁻¹) * ((ε / (8 * Cφ)) * R⁻¹)) := by
          rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
      _ = Real.pi * (4 * R ^ 2) * ((Cφ * R⁻¹) * ((ε / (8 * Cφ)) * R⁻¹)) := by
          rw [measureReal_def, Complex.volume_closedBall]
          simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * R),
            ENNReal.coe_toReal, NNReal.coe_real_pi]
          ring
  rw [dist_zero_right, norm_norm, norm_mul, norm_neg, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hfinal : Real.pi⁻¹ * ‖∫ k : ℂ,
          TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 * (k ^ n * rem k)‖ ≤
      ε / 2 := by
    calc Real.pi⁻¹ * ‖∫ k : ℂ,
            TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 * (k ^ n * rem k)‖
        ≤ Real.pi⁻¹ * (Real.pi * (4 * R ^ 2) * ((Cφ * R⁻¹) * ((ε / (8 * Cφ)) * R⁻¹))) :=
          mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr Real.pi_pos.le)
      _ = ε / 2 := by
          field_simp [Real.pi_ne_zero, hR0.ne', hCφ.ne']
          norm_num
  linarith

/-- **Asymptotic residue extraction for `bar∂` on `ℂ`**: if `g : ℂ → ℂ` is `C¹` with
`k ↦ k ^ n * TauCeti.conjWirtingerDeriv g k 1` integrable (`n : ℕ`) and admits a large-`|k|`
asymptotic expansion `g(k) = a₀ + ∑_{j=0}^n c_j / k^{j+1} + o(‖k‖^{-(n+1)})`, then
`π⁻¹ ∫ kⁿ bar∂ g(k) dA(k) = c_n`. -/
theorem integral_pow_mul_conjWirtingerDeriv_eq_of_asymptotic
    {n : ℕ} {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g)
    (hint : Integrable (fun k : ℂ ↦ k ^ n * TauCeti.conjWirtingerDeriv g k 1) volume)
    (a₀ : ℂ) (c : Fin (n + 1) → ℂ)
    (hasy : (fun k : ℂ ↦ g k - (a₀ + ∑ j : Fin (n + 1), c j / k ^ ((j : ℕ) + 1))) =o[cobounded ℂ]
      (fun k : ℂ ↦ ‖k‖ ^ (-(n + 1 : ℤ)))) :
    (Real.pi : ℂ)⁻¹ * ∫ k : ℂ, k ^ n * TauCeti.conjWirtingerDeriv g k 1 =
      c ⟨n, Nat.lt_succ_self n⟩ := by
  let φ : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let P_rat : ℂ → ℂ := fun k ↦ a₀ + ∑ j : Fin (n + 1), c j / k ^ ((j : ℕ) + 1)
  let rem : ℂ → ℂ := fun k ↦ g k - P_rat k
  have hlhs_lim : Tendsto (fun m : ℕ ↦
      (Real.pi : ℂ)⁻¹ * ∫ k : ℂ,
        (φ (((m + 1 : ℝ)⁻¹) • k) : ℂ) * (k ^ n * TauCeti.conjWirtingerDeriv g k 1))
      atTop (𝓝 ((Real.pi : ℂ)⁻¹ * ∫ k : ℂ, k ^ n * TauCeti.conjWirtingerDeriv g k 1)) := by
    refine Filter.Tendsto.const_mul (Real.pi : ℂ)⁻¹ ?_
    refine tendsto_integral_of_dominated_convergence
      (fun k : ℂ ↦ ‖k ^ n * TauCeti.conjWirtingerDeriv g k 1‖)
      (fun m : ℕ ↦ ((Complex.continuous_ofReal.comp
        (φ.continuous.comp (continuous_id.const_smul ((m + 1 : ℝ)⁻¹)))).aestronglyMeasurable).mul
        hint.aestronglyMeasurable)
      hint.norm ?_ ?_
    · intro m
      refine Eventually.of_forall fun k ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg φ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) φ.le_one
    · refine Eventually.of_forall fun k ↦ ?_
      have hev : ∀ᶠ (m : ℕ) in atTop,
          (φ (((m + 1 : ℝ)⁻¹) • k) : ℂ) * (k ^ n * TauCeti.conjWirtingerDeriv g k 1) =
            k ^ n * TauCeti.conjWirtingerDeriv g k 1 := by
        filter_upwards [eventually_ge_atTop (Nat.ceil ‖k‖)] with (m : ℕ) hm
        have hm0 : (0 : ℝ) < m + 1 := by positivity
        have hnorm : ‖((m + 1 : ℝ)⁻¹) • k‖ ≤ φ.rIn := by
          dsimp only [φ]
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hm0.le, inv_mul_le_iff₀ hm0]
          have : ‖k‖ ≤ m := Nat.ceil_le.mp hm
          linarith
        rw [φ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hnorm),
          Complex.ofReal_one, one_mul]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hrem_lim := tendsto_cauchy_pompeiu_cutoff_rem hasy
  have hrhs_lim : Tendsto (fun m : ℕ ↦
      -(Real.pi : ℂ)⁻¹ * ∫ k : ℂ,
        TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (((m + 1 : ℝ)⁻¹) • z) : ℂ)) k 1 *
          (k ^ n * g k)) atTop (𝓝 (c ⟨n, Nat.lt_succ_self n⟩)) := by
    have heq_seq : ∀ m : ℕ,
        -(Real.pi : ℂ)⁻¹ * ∫ k : ℂ,
            TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (((m + 1 : ℝ)⁻¹) • z) : ℂ)) k 1 *
              (k ^ n * g k) =
          c ⟨n, Nat.lt_succ_self n⟩ +
            (-(Real.pi : ℂ)⁻¹ * ∫ k : ℂ,
              TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (((m + 1 : ℝ)⁻¹) • z) : ℂ)) k 1 *
                (k ^ n * rem k)) := by
      intro m
      set R : ℝ := (m : ℝ) + 1
      have hR0 : 0 < R := by positivity
      have hsplit : (fun k : ℂ ↦
          TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 * (k ^ n * g k)) =
          (fun k : ℂ ↦
            TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 * (k ^ n * P_rat k)) +
          (fun k : ℂ ↦
            TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 * (k ^ n * rem k)) := by
        funext k
        simp only [Pi.add_apply, rem, P_rat]
        ring
      have hsupp_dbar : HasCompactSupport (fun k : ℂ ↦
          TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : ℂ) (R * φ.rOut)) fun k hk ↦ ?_
        rw [Function.mem_support] at hk
        rw [mem_closedBall, dist_zero_right]
        by_contra hlt
        push Not at hlt
        have hev : (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) =ᶠ[𝓝 k] 0 := by
          have hopen : IsOpen {z : ℂ | R * φ.rOut < ‖z‖} :=
            isOpen_lt continuous_const continuous_norm
          filter_upwards [hopen.mem_nhds hlt] with z hz
          have h2 : φ.rOut ≤ dist (R⁻¹ • z) 0 := by
            rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le,
              le_inv_mul_iff₀ hR0]
            linarith
          rw [Pi.zero_apply, φ.zero_of_le_dist h2, Complex.ofReal_zero]
        rw [hev.conjWirtingerDeriv_eq] at hk
        simp at hk
      have hc_dbar : Continuous (fun k : ℂ ↦
          TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1) :=
        continuous_conjWirtingerDeriv_bump φ R
      have hint_g : Integrable (fun k : ℂ ↦
          TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 * (k ^ n * g k)) volume :=
        (hc_dbar.mul ((continuous_pow n).mul hg.continuous)).integrable_of_hasCompactSupport
          hsupp_dbar.mul_right
      have hint_P : Integrable (fun k : ℂ ↦
          TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 *
            (k ^ n * P_rat k)) volume := by
        have hc_prod : Continuous (fun k : ℂ ↦
            TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 *
              (k ^ n * P_rat k)) := by
          rw [continuous_iff_continuousAt]
          intro k
          by_cases hk0 : k = 0
          · subst hk0
            have hev : (fun z : ℂ ↦
                TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ (φ (R⁻¹ • w) : ℂ)) z 1 *
                  (z ^ n * P_rat z)) =ᶠ[𝓝 0] 0 := by
              have hopen : IsOpen (ball (0 : ℂ) R) := isOpen_ball
              filter_upwards [hopen.mem_nhds (mem_ball_self hR0)] with z hz
              have hev1 : (fun w : ℂ ↦ (φ (R⁻¹ • w) : ℂ)) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) := by
                filter_upwards [hopen.mem_nhds hz] with w hw
                rw [mem_ball, dist_zero_right] at hw
                have hnorm : ‖R⁻¹ • w‖ ≤ φ.rIn := by
                  dsimp only [φ]
                  rw [norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, inv_mul_le_iff₀ hR0]
                  linarith
                rw [φ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hnorm), Complex.ofReal_one]
              rw [hev1.conjWirtingerDeriv_eq]
              simp
            exact continuousAt_const.congr hev.symm
          · refine hc_dbar.continuousAt.mul ((continuousAt_id.pow n).mul ?_)
            have hsum_cont :
                ContinuousAt (fun x : ℂ ↦ ∑ j : Fin (n + 1), c j / x ^ ((j : ℕ) + 1)) k := by
              refine Finset.induction_on (Finset.univ : Finset (Fin (n + 1))) ?_ ?_
              · simp [continuousAt_const]
              · intro a s ha ih
                simp_rw [Finset.sum_insert ha]
                exact ((continuousAt_const (y := c a)).div
                  ((continuousAt_id (x := k)).pow ((a : ℕ) + 1))
                  (pow_ne_zero ((a : ℕ) + 1) hk0)).add ih
            exact continuousAt_const.add hsum_cont
        exact hc_prod.integrable_of_hasCompactSupport hsupp_dbar.mul_right
      have hint_rem : Integrable (fun k : ℂ ↦
          TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 *
            (k ^ n * rem k)) volume := by
        have heq_rem : (fun k : ℂ ↦
            TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 * (k ^ n * rem k)) =
            (fun k : ℂ ↦
              TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 * (k ^ n * g k)) -
            (fun k : ℂ ↦
              TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 *
                (k ^ n * P_rat k)) := by
          funext k
          simp only [Pi.sub_apply, rem, P_rat]
          ring
        rw [heq_rem]
        exact hint_g.sub hint_P
      have hadd_int : integral volume
          ((fun k : ℂ ↦ TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 *
              (k ^ n * P_rat k)) +
            (fun k : ℂ ↦ TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 *
              (k ^ n * rem k))) =
          (∫ k : ℂ, TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 *
            (k ^ n * P_rat k)) +
          (∫ k : ℂ, TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (R⁻¹ • z) : ℂ)) k 1 *
            (k ^ n * rem k)) :=
        integral_add hint_P hint_rem
      rw [hsplit, hadd_int, mul_add, cauchy_pompeiu_cutoff_poly φ n a₀ c hR0]
    simpa only [add_zero] using (tendsto_const_nhds.add hrem_lim).congr (fun m ↦ (heq_seq m).symm)
  have hlhs_eq : (fun m : ℕ ↦
      (Real.pi : ℂ)⁻¹ * ∫ k : ℂ,
        (φ (((m + 1 : ℝ)⁻¹) • k) : ℂ) * (k ^ n * TauCeti.conjWirtingerDeriv g k 1)) =
      fun m : ℕ ↦ -(Real.pi : ℂ)⁻¹ * ∫ k : ℂ,
        TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (φ (((m + 1 : ℝ)⁻¹) • z) : ℂ)) k 1 *
          (k ^ n * g k) :=
    funext fun m ↦ cauchy_pompeiu_cutoff_pow φ hg hint (by positivity : (0 : ℝ) < (m : ℝ) + 1)
  exact tendsto_nhds_unique (hlhs_lim.congr (congrFun hlhs_eq)) hrhs_lim

end Complex
