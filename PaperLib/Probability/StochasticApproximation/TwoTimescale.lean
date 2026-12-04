module

public import PaperLib.Analysis.ODE.GlobalRay
public import PaperLib.Analysis.Real.DiniDeriv
public import PaperLib.Dynamics.Semigroup.LyapunovFunction
public import PaperLib.Probability.StochasticApproximation.StepSize

import PaperLib.Analysis.ODE.SingularPerturbation

/-!
# Contraction ODEs and Multi-Timescale Stochastic Approximation

This module develops contraction-ODE stability on arbitrary real normed spaces, Banach-space
summation-by-parts linear noise vanishing, and multi-timescale contraction SA:
1. **Borkar–Soumyanatha contraction ODEs (`ODE`)**: upper-right Dini norm decay, exponential
   stability on arbitrary real normed spaces (covering `L^∞` and `L¹`), strict Lyapunov and
   gradient-system bridges, coordinatewise variation of constants, and simplex invariance.
2. **Banach-space linear noise (`ProbabilityTheory`)**: `linearNoiseIter`, `weightedPartialSum`,
   exact summation-by-parts (`linearNoiseIter_eq_sum_sub`), uniform oscillation bound, shift
   decomposition, and vanishing under Cauchy weighted partial sums.
3. **Multi-timescale contraction SA (`ProbabilityTheory`)**: moving-target tracking, perturbed
   slow contraction, and full two- and three-timescale contraction convergence theorems.
4. **Concrete `[Nontrivial]` witnesses**: scalar contraction ODE `T(y) = (1/2) y` and its strict
   Lyapunov function, coupled 2-timescale linear contraction on `ℝ × ℝ` with
   `polyStepSize 1 2 (2/3)` and `polyStepSize 1 2 (4/5)` converging from `(0, 0)` to `(3, 2)`, and
   sharpness witnesses at `κ = 1` (`T = id`).

## Main declarations

* `ODE.upperRightDini_norm_sub_le_of_quasiContracting`, `ODE.norm_sub_le_exp_of_quasiContracting`,
  `ODE.tendsto_of_quasiContracting`, `ODE.isStrictLyapunovFunction_norm_sub_of_exp_decay`,
  `ODE.isGradientSystem_of_exp_decay`, `ODE.apply_eq_exp_mul_add_integral_of_sub_id`,
  `ODE.nonneg_and_sum_eq_one_of_sub_id`
* `ProbabilityTheory.linearNoiseIter`, `ProbabilityTheory.weightedPartialSum`,
  `ProbabilityTheory.linearNoiseIter_eq_sum_sub`,
  `ProbabilityTheory.norm_linearNoiseIter_le_of_forall_norm_sub_le`,
  `ProbabilityTheory.linearNoiseIter_shift_decomp`, `ProbabilityTheory.tendsto_linearNoiseIter_zero`
* `ProbabilityTheory.tendsto_track_contraction_of_perturbation`,
  `ProbabilityTheory.tendsto_fast_track_contraction`,
  `ProbabilityTheory.tendsto_slow_contraction_of_perturbation`,
  `ProbabilityTheory.tendsto_twoTimescale_contraction`,
  `ProbabilityTheory.tendsto_threeTimescale_contraction`
* `ODE.isGlobalODESolutionIci_half_mul_sub`, `ODE.norm_sub_le_exp_half_mul_witness`,
  `ODE.isStrictLyapunovFunction_half_mul_flow`, `ODE.not_tendsto_zero_of_quasiContracting_id`,
  `ProbabilityTheory.twoTimescaleLinearWitness`,
  `ProbabilityTheory.tendsto_twoTimescaleLinearWitness`,
  `ProbabilityTheory.not_tendsto_zero_twoTimescale_id`

## Source correspondence (`TwoTimescale.tex`)

* `\label{sec:sa-two-timescale}`, `\label{thm:sa-contraction-ode}`:
  `ODE.upperRightDini_norm_sub_le_of_quasiContracting`, `ODE.norm_sub_le_exp_of_quasiContracting`,
  `ODE.tendsto_of_quasiContracting`, `ODE.isStrictLyapunovFunction_norm_sub_of_exp_decay`,
  `ODE.isGradientSystem_of_exp_decay`, `ODE.apply_eq_exp_mul_add_integral_of_sub_id`,
  `ODE.nonneg_and_sum_eq_one_of_sub_id`
* `\label{lem:sa-linear-noise-vanishing}`: `ProbabilityTheory.linearNoiseIter`,
  `linearNoiseIter_zero`, `linearNoiseIter_succ_def`, `linearNoiseIter_of_le`,
  `linearNoiseIter_succ_of_ge`, `linearNoiseIter_zero_succ`, `weightedPartialSum`,
  `weightedPartialSum_def`, `weightedPartialSum_zero`, `weightedPartialSum_succ`,
  `linearNoiseIter_eq_sum_sub`, `norm_linearNoiseIter_le_of_forall_norm_sub_le`,
  `linearNoiseIter_shift_decomp`, `tendsto_linearNoiseIter_zero`
* `\label{thm:sa-two-timescale-contraction}`: `tendsto_track_contraction_of_perturbation`,
  `tendsto_fast_track_contraction`, `tendsto_slow_contraction_of_perturbation`,
  `tendsto_twoTimescale_contraction`
* `\label{thm:sa-three-timescale-contraction}`: `tendsto_threeTimescale_contraction`
* `\label{prop:sa-two-timescale-witnesses}`: `ODE.isGlobalODESolutionIci_half_mul_sub`,
  `ODE.norm_sub_le_exp_half_mul_witness`, `ODE.isStrictLyapunovFunction_half_mul_flow`,
  `ODE.not_tendsto_zero_of_quasiContracting_id`, `ProbabilityTheory.twoTimescaleLinearWitness`,
  `twoTimescaleLinearWitness_zero`, `twoTimescaleLinearWitness_succ`,
  `tendsto_twoTimescaleLinearWitness`, `not_tendsto_zero_twoTimescale_id`
-/

public section

open Filter Finset Set
open scoped Topology

/-! ## 1. Borkar–Soumyanatha Contraction ODE Global Asymptotic Stability -/

namespace ODE

section ContractionODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Upper-right Dini norm-decay inequality for quasi-contracting ODEs**: on any real normed space
`E`, if `x : ℝ → E` has forward derivative `T (x t) - x t` within `Set.Ici 0` at `t ≥ 0` and
`‖T (x t) - xStar‖ ≤ κ * ‖x t - xStar‖`, then
`Real.upperRightDini (fun s ↦ ‖x s - xStar‖) t ≤ ((-(1 - κ) * ‖x t - xStar‖ : ℝ) : EReal)`. -/
theorem upperRightDini_norm_sub_le_of_quasiContracting {T : E → E} {xStar : E} {x : ℝ → E}
    {κ t : ℝ} (ht : 0 ≤ t) (hx : HasDerivWithinAt x (T (x t) - x t) (Ici 0) t)
    (hT : ‖T (x t) - xStar‖ ≤ κ * ‖x t - xStar‖) :
    Real.upperRightDini (fun s ↦ ‖x s - xStar‖) t ≤
      ((-(1 - κ) * ‖x t - xStar‖ : ℝ) : EReal) := by
  have hsub : Ioi t ⊆ Ici t \ {t} := fun _ (hs : t < _) ↦ ⟨hs.le, ne_of_gt hs⟩
  have hx_slope : Tendsto (slope x t) (𝓝[>] t) (𝓝 (T (x t) - x t)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp (hx.mono (Ici_subset_Ici.mpr ht))).mono_left
      (nhdsWithin_mono t hsub)
  have hg_lim : Tendsto (fun s ↦ -(1 - κ) * ‖x t - xStar‖ +
      ‖slope x t s - (T (x t) - x t)‖) (𝓝[>] t) (𝓝 (-(1 - κ) * ‖x t - xStar‖)) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_iff_norm_sub_tendsto_zero.mp hx_slope)
  have hle_ev : ∀ᶠ s in 𝓝[>] t, slope (fun τ ↦ ‖x τ - xStar‖) t s ≤
      -(1 - κ) * ‖x t - xStar‖ + ‖slope x t s - (T (x t) - x t)‖ := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show t < t + 1 by linarith))] with s (hts : t < s) hs1
    set h : ℝ := s - t
    have hh_pos : 0 < h := sub_pos.mpr hts
    have h1h : 0 ≤ 1 - h := sub_nonneg.mpr (by linarith [show s < t + 1 from hs1])
    have hdecomp : x s - xStar = (1 - h) • (x t - xStar) + h • (T (x t) - xStar) +
        (x s - x t - h • (T (x t) - x t)) := by
      simp only [sub_smul, one_smul, smul_sub]; abel
    have hnorm : ‖x s - xStar‖ ≤ (1 - h) * ‖x t - xStar‖ + h * ‖T (x t) - xStar‖ +
        ‖x s - x t - h • (T (x t) - x t)‖ := by
      have h1 := norm_add_le ((1 - h) • (x t - xStar) + h • (T (x t) - xStar))
        (x s - x t - h • (T (x t) - x t))
      have h2 := norm_add_le ((1 - h) • (x t - xStar)) (h • (T (x t) - xStar))
      rw [← hdecomp] at h1
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h1h, Real.norm_of_nonneg hh_pos.le] at h2
      linarith
    have hrem_eq : ‖x s - x t - h • (T (x t) - x t)‖ / h = ‖slope x t s - (T (x t) - x t)‖ := by
      rw [div_eq_inv_mul, ← Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le), ← norm_smul,
        smul_sub, smul_smul, inv_mul_cancel₀ hh_pos.ne', one_smul, slope_def_module]
    rw [slope_def_field, ← hrem_eq, ← mul_div_cancel_right₀ (-(1 - κ) * ‖x t - xStar‖) hh_pos.ne',
      ← add_div]
    exact div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hT hh_pos.le])
      hh_pos.le
  rw [Real.upperRightDini_def]
  exact (Filter.limsup_le_limsup (hle_ev.mono fun _ hs ↦ EReal.coe_le_coe_iff.mpr hs)
    (by isBoundedDefault) (by isBoundedDefault)).trans_eq (EReal.tendsto_coe.mpr hg_lim).limsup_eq

/-- **Borkar–Soumyanatha exponential decay bound for contraction ODEs**: on any real normed space
`E`, if `x : ℝ → E` solves `x' = T(x) - x` globally on `[0, ∞)` with `x(0) = x₀` inside `S` where
`‖T(y) - xStar‖ ≤ κ * ‖y - xStar‖`, then
`‖x t - xStar‖ ≤ ‖x₀ - xStar‖ * Real.exp (-(1 - κ) * t)` for all `t ≥ 0`. -/
theorem norm_sub_le_exp_of_quasiContracting {T : E → E} {S : Set E} {xStar x₀ : E} {x : ℝ → E}
    {κ : ℝ} (hx : IsGlobalODESolutionIci (fun _ y ↦ T y - y) x₀ x)
    (hxS : ∀ t ≥ 0, x t ∈ S) (hT : ∀ y ∈ S, ‖T y - xStar‖ ≤ κ * ‖y - xStar‖)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x t - xStar‖ ≤ ‖x₀ - xStar‖ * Real.exp (-(1 - κ) * t) := by
  simpa only [hx.apply_zero] using le_mul_exp_of_upperRightDini_le
    (u := fun s ↦ ‖x s - xStar‖) (d := 1 - κ) ((hx.continuousOn.sub continuousOn_const).norm)
    (fun s hs ↦ upperRightDini_norm_sub_le_of_quasiContracting hs (hx.hasDerivWithinAt hs)
      (hT (x s) (hxS s hs))) ht

/-- **Global asymptotic stability for contraction ODEs**: under the hypotheses of
`ODE.norm_sub_le_exp_of_quasiContracting` with `κ < 1`, `x t → xStar` as `t → +∞`. -/
theorem tendsto_of_quasiContracting {T : E → E} {S : Set E} {xStar x₀ : E} {x : ℝ → E}
    {κ : ℝ} (hκ : κ < 1) (hx : IsGlobalODESolutionIci (fun _ y ↦ T y - y) x₀ x)
    (hxS : ∀ t ≥ 0, x t ∈ S) (hT : ∀ y ∈ S, ‖T y - xStar‖ ≤ κ * ‖y - xStar‖) :
    Tendsto x atTop (𝓝 xStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-(1 - κ) * t)) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (sub_pos.mpr hκ))).congr fun t ↦ by
        simp only [Function.comp_apply, id_eq, neg_mul]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using h1.const_mul ‖x₀ - xStar‖)
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun _ ht ↦
      norm_sub_le_exp_of_quasiContracting hx hxS hT ht)

end ContractionODE

section ExpDecayLyapunov

variable {E : Type*} [NormedAddCommGroup E]

/-- **Strict Lyapunov function from exponential norm decay**: if `S : ℝ → E → E` satisfies
`‖S t y - xStar‖ ≤ ‖y - xStar‖ * Real.exp (-c * t)` on `B` for all `t ≥ 0` with `0 < c`, then
`y ↦ ‖y - xStar‖` is a strict Lyapunov function for `S` on `B`. -/
theorem isStrictLyapunovFunction_norm_sub_of_exp_decay {S : ℝ → E → E} {B : Set E} {xStar : E}
    {c : ℝ} (hc : 0 < c)
    (hdecay : ∀ y ∈ B, ∀ t ≥ 0, ‖S t y - xStar‖ ≤ ‖y - xStar‖ * Real.exp (-c * t)) :
    Dynamics.Semigroup.IsStrictLyapunovFunction S B (fun y ↦ ‖y - xStar‖) := by
  rw [Dynamics.Semigroup.isStrictLyapunovFunction_iff]
  refine ⟨(continuous_id.sub continuous_const).norm.continuousOn, fun y hy t ht ↦
    (hdecay y hy t ht).trans (mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ht))), ?_⟩
  intro y hy heq
  have h1 : ‖y - xStar‖ ≤ ‖y - xStar‖ * Real.exp (-c) := by
    have hd := hdecay y hy 1 zero_le_one; rw [heq zero_le_one, mul_one] at hd; exact hd
  have hy_eq : y = xStar := by
    by_contra hne
    have hpos : 0 < ‖y - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hlt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
    nlinarith
  rw [Dynamics.Semigroup.isStationaryPoint_iff]; intro t ht; rw [hy_eq] at hy ⊢
  have hd := hdecay xStar hy t ht; rw [sub_self, norm_zero, zero_mul] at hd
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hd)

/-- **Gradient-system structure from global exponential norm decay**: every continuous dynamical
semigroup `S : ℝ → E → E` with uniform exponential decay `‖S t y - xStar‖ ≤ ‖y - xStar‖ e^{-c t}`
(`0 < c`) is a gradient dynamical system with global strict Lyapunov function `y ↦ ‖y - xStar‖`. -/
theorem isGradientSystem_of_exp_decay {S : ℝ → E → E}
    (hS : PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S) {xStar : E} {c : ℝ} (hc : 0 < c)
    (hdecay : ∀ y : E, ∀ t ≥ 0, ‖S t y - xStar‖ ≤ ‖y - xStar‖ * Real.exp (-c * t)) :
    Dynamics.Semigroup.IsGradientSystem S := by
  rw [Dynamics.Semigroup.isGradientSystem_iff]
  exact ⟨hS, fun y ↦ ‖y - xStar‖,
    isStrictLyapunovFunction_norm_sub_of_exp_decay hc (fun y _ t ht ↦ hdecay y t ht)⟩

end ExpDecayLyapunov

section VariationOfConstants

variable {ι : Type*} [Fintype ι]

/-- **Coordinatewise variation-of-constants identity** for `x' = T(x) - x` on `ι → ℝ`: if `x` is a
global ODE solution on `[0, ∞)` with `x 0 = x₀` and `s ↦ T (x s) i` is continuous on `[0, ∞)`, then
`x t i = Real.exp (-t) * x₀ i + ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * T (x s) i` for all
`t ≥ 0`. -/
theorem apply_eq_exp_mul_add_integral_of_sub_id {T : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ}
    {x : ℝ → (ι → ℝ)} (hx : IsGlobalODESolutionIci (fun _ y ↦ T y - y) x₀ x)
    {i : ι} (hTi : ContinuousOn (fun s ↦ T (x s) i) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    x t i = Real.exp (-t) * x₀ i +
      ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * T (x s) i := by
  have hφ_cont : ContinuousOn (fun s ↦ Real.exp s * x s i) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    exact (Real.continuous_exp.continuousOn.mul
      ((continuous_apply i).comp_continuousOn hx.continuousOn)).mono Icc_subset_Ici_self
  have hφ_deriv : ∀ s ∈ Ioo (min 0 t) (max 0 t),
      HasDerivWithinAt (fun τ ↦ Real.exp τ * x τ i) (Real.exp s * T (x s) i) (Ioi s) s := by
    intro s hs; rw [min_eq_left ht] at hs
    have hxd : HasDerivAt (fun τ ↦ x τ i) (T (x s) i - x s i) s :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt s
        (hx.hasDerivAt hs.1)
    exact (((Real.hasDerivAt_exp s).mul hxd).congr_deriv (by ring)).hasDerivWithinAt
  have hint : IntervalIntegrable (fun s ↦ Real.exp s * T (x s) i) MeasureTheory.volume 0 t :=
    ((Real.continuous_exp.continuousOn.mul hTi).mono
      (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hftc : ∫ s in (0 : ℝ)..t, Real.exp s * T (x s) i = Real.exp t * x t i - x₀ i := by
    simpa only [Real.exp_zero, one_mul, congrFun hx.apply_zero i] using
      intervalIntegral.integral_eq_sub_of_hasDeriv_right hφ_cont hφ_deriv hint
  have hscale : Real.exp (-t) * ∫ s in (0 : ℝ)..t, Real.exp s * T (x s) i =
      ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * T (x s) i := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hcancel : Real.exp (-t) * (Real.exp t * x t i) = x t i := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [← hscale, hftc, mul_sub, hcancel]; ring

/-- **Probability-simplex forward invariance for `x' = T(x) - x`**: if `x : ℝ → (ι → ℝ)` solves
`x' = T(x) - x` globally on `[0, ∞)` from an initial probability vector `x₀` (`0 ≤ x₀ i` and
`∑ i, x₀ i = 1`) and `T` maps every vector into the probability simplex, then `x t` remains in the
probability simplex for all `t ≥ 0`. -/
theorem nonneg_and_sum_eq_one_of_sub_id {T : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ}
    {x : ℝ → (ι → ℝ)} (hx : IsGlobalODESolutionIci (fun _ y ↦ T y - y) x₀ x)
    (hx₀_nn : ∀ i, 0 ≤ x₀ i) (hx₀_sum : ∑ i, x₀ i = 1)
    (hT : ∀ y, (∀ i, 0 ≤ T y i) ∧ ∑ i, T y i = 1) {t : ℝ} (ht : 0 ≤ t) :
    (∀ i, 0 ≤ x t i) ∧ ∑ i, x t i = 1 := by
  have hcoord : ∀ (i : ι) {s : ℝ}, s ∈ Ici (0 : ℝ) →
      HasDerivWithinAt (fun τ ↦ x τ i) (T (x s) i - x s i) (Ici 0) s := fun i {s} hs ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt s
      (hx.hasDerivWithinAt hs)
  have hnn : ∀ i, 0 ≤ x t i := fun i ↦ by
    let g : ℝ → ℝ := fun s ↦ Real.exp s * x s i
    have hg_mono : MonotoneOn g (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (Real.continuous_exp.continuousOn.mul
          ((continuous_apply i).comp_continuousOn hx.continuousOn))
        (fun s hs ↦ (((Real.hasDerivAt_exp s).hasDerivWithinAt.mul
          (hcoord i (interior_subset hs))).congr_deriv (by ring)).mono interior_subset)
        (fun s _ ↦ mul_nonneg (Real.exp_pos s).le ((hT (x s)).1 i))
    have hg0 : 0 ≤ g 0 := by
      simp only [g, Real.exp_zero, one_mul, congrFun hx.apply_zero i]; exact hx₀_nn i
    exact nonneg_of_mul_nonneg_right (hg0.trans (hg_mono le_rfl ht ht)) (Real.exp_pos t)
  have hsum : ∑ i, x t i = 1 := by
    let ψ : ℝ → ℝ := fun s ↦ Real.exp s * ((∑ i, x s i) - 1)
    have hψ_cont : ContinuousOn ψ (Ici 0) :=
      Real.continuous_exp.continuousOn.mul
        (((by fun_prop : Continuous fun y : ι → ℝ ↦ ∑ i : ι, y i).comp_continuousOn
          hx.continuousOn).sub continuousOn_const)
    have hψ_deriv : ∀ s ∈ interior (Ici (0 : ℝ)),
        HasDerivWithinAt ψ 0 (interior (Ici (0 : ℝ))) s := fun s hs ↦ by
      have hSd : HasDerivWithinAt (fun τ ↦ (∑ i, x τ i) - 1) (1 - ∑ i, x s i) (Ici 0) s := by
        have h1 := (HasDerivWithinAt.fun_sum (u := Finset.univ)
          (fun i _ ↦ hcoord i (interior_subset hs))).sub_const (1 : ℝ)
        refine h1.congr_deriv ?_; rw [Finset.sum_sub_distrib, (hT (x s)).2]
      exact (((Real.hasDerivAt_exp s).hasDerivWithinAt.mul hSd).congr_deriv
        (by ring)).mono interior_subset
    have hψ_eq : ψ t = ψ 0 := le_antisymm
      (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hψ_cont hψ_deriv
        (fun _ _ ↦ le_rfl) le_rfl ht ht)
      (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hψ_cont hψ_deriv
        (fun _ _ ↦ le_rfl) le_rfl ht ht)
    have hψ0 : ψ 0 = 0 := by
      simp only [ψ, Real.exp_zero, one_mul, hx.apply_zero, hx₀_sum, sub_self]
    rw [hψ0] at hψ_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hψ_eq).resolve_left (Real.exp_pos t).ne')
  exact ⟨hnn, hsum⟩

end VariationOfConstants

end ODE

/-! ## 2. Banach-Space Summation-by-Parts Linear Noise Vanishing -/

namespace ProbabilityTheory

section LinearNoise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Shifted linear noise filter starting at `m₀`: vanishes for `n ≤ m₀` and obeys
`W (n + 1) = (1 - a n) • W n + a n • ξ n` for `n ≥ m₀`. -/
def linearNoiseIter (a : ℕ → ℝ) (ξ : ℕ → E) (m₀ : ℕ) : ℕ → E
  | 0 => 0
  | n + 1 => if n < m₀ then 0 else (1 - a n) • linearNoiseIter a ξ m₀ n + a n • ξ n

/-- At index `0`, `ProbabilityTheory.linearNoiseIter` vanishes. -/
@[simp, grind =]
theorem linearNoiseIter_zero (a : ℕ → ℝ) (ξ : ℕ → E) (m₀ : ℕ) :
    linearNoiseIter a ξ m₀ 0 = 0 := by rfl

/-- Definitional successor recurrence for `ProbabilityTheory.linearNoiseIter`. -/
theorem linearNoiseIter_succ_def (a : ℕ → ℝ) (ξ : ℕ → E) (m₀ n : ℕ) :
    linearNoiseIter a ξ m₀ (n + 1) =
      if n < m₀ then 0 else (1 - a n) • linearNoiseIter a ξ m₀ n + a n • ξ n := by rfl

/-- For every `n ≤ m₀`, `linearNoiseIter a ξ m₀ n = 0`. -/
theorem linearNoiseIter_of_le (a : ℕ → ℝ) (ξ : ℕ → E) {m₀ n : ℕ} (hn : n ≤ m₀) :
    linearNoiseIter a ξ m₀ n = 0 := by
  cases n with
  | zero => exact linearNoiseIter_zero a ξ m₀
  | succ k => rw [linearNoiseIter_succ_def, ite_eq_left_iff]; omega

/-- For every `n ≥ m₀`, `linearNoiseIter a ξ m₀ (n + 1) = (1 - a n) • W n + a n • ξ n`. -/
theorem linearNoiseIter_succ_of_ge (a : ℕ → ℝ) (ξ : ℕ → E) {m₀ n : ℕ} (hn : m₀ ≤ n) :
    linearNoiseIter a ξ m₀ (n + 1) = (1 - a n) • linearNoiseIter a ξ m₀ n + a n • ξ n := by
  rw [linearNoiseIter_succ_def, ite_eq_right_iff]; omega

/-- Successor recurrence for the unshifted linear noise filter `linearNoiseIter a ξ 0`. -/
@[simp, grind =]
theorem linearNoiseIter_zero_succ (a : ℕ → ℝ) (ξ : ℕ → E) (n : ℕ) :
    linearNoiseIter a ξ 0 (n + 1) = (1 - a n) • linearNoiseIter a ξ 0 n + a n • ξ n :=
  linearNoiseIter_succ_of_ge a ξ (Nat.zero_le n)

/-- Weighted partial sum `S_n = ∑ k ∈ Finset.range n, a k • ξ k`. -/
def weightedPartialSum (a : ℕ → ℝ) (ξ : ℕ → E) (n : ℕ) : E := ∑ k ∈ Finset.range n, a k • ξ k

/-- Definitional expansion of `ProbabilityTheory.weightedPartialSum`. -/
theorem weightedPartialSum_def (a : ℕ → ℝ) (ξ : ℕ → E) (n : ℕ) :
    weightedPartialSum a ξ n = ∑ k ∈ Finset.range n, a k • ξ k := by rfl

/-- At index `0`, `ProbabilityTheory.weightedPartialSum` vanishes. -/
@[simp, grind =]
theorem weightedPartialSum_zero (a : ℕ → ℝ) (ξ : ℕ → E) : weightedPartialSum a ξ 0 = 0 := by
  simp [weightedPartialSum]

/-- One-step recurrence for `ProbabilityTheory.weightedPartialSum`. -/
@[simp, grind =]
theorem weightedPartialSum_succ (a : ℕ → ℝ) (ξ : ℕ → E) (n : ℕ) :
    weightedPartialSum a ξ (n + 1) = weightedPartialSum a ξ n + a n • ξ n := by
  simp [weightedPartialSum, Finset.sum_range_succ]

private lemma prod_one_sub_add_sum_mul_prod_one_sub (a : ℕ → ℝ) {m₀ n : ℕ} (hmn : m₀ ≤ n) :
    (∏ j ∈ Finset.Ico m₀ n, (1 - a j)) +
        ∑ k ∈ Finset.Ico m₀ n, a k * ∏ j ∈ Finset.Ico (k + 1) n, (1 - a j) = 1 := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.prod_Ico_succ_top hmn, Finset.sum_Ico_succ_top hmn, Finset.Ico_self,
      Finset.prod_empty, mul_one]
    have hsum_eq :
        ∑ k ∈ Finset.Ico m₀ n, a k * ∏ j ∈ Finset.Ico (k + 1) (n + 1), (1 - a j) =
          (1 - a n) * ∑ k ∈ Finset.Ico m₀ n, a k * ∏ j ∈ Finset.Ico (k + 1) n, (1 - a j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.prod_Ico_succ_top (Finset.mem_Ico.mp hk).2]; ring
    rw [hsum_eq]
    have hmul_id : (∏ j ∈ Finset.Ico m₀ n, (1 - a j)) * (1 - a n) +
        ((1 - a n) * ∑ k ∈ Finset.Ico m₀ n, a k * ∏ j ∈ Finset.Ico (k + 1) n, (1 - a j) + a n) =
        (1 - a n) * ((∏ j ∈ Finset.Ico m₀ n, (1 - a j)) +
          ∑ k ∈ Finset.Ico m₀ n, a k * ∏ j ∈ Finset.Ico (k + 1) n, (1 - a j)) + a n := by ring
    rw [hmul_id, ih]; ring

/-- **Exact Banach-space summation-by-parts identity** for `linearNoiseIter`: for `m₀ ≤ n`,
`linearNoiseIter a ξ m₀ n` equals a convex-weight linear combination of tail increments
`S n - S k` of `S := weightedPartialSum a ξ`. -/
theorem linearNoiseIter_eq_sum_sub (a : ℕ → ℝ) (ξ : ℕ → E) {m₀ n : ℕ} (hmn : m₀ ≤ n) :
    linearNoiseIter a ξ m₀ n =
      (∏ j ∈ Finset.Ico m₀ n, (1 - a j)) •
          (weightedPartialSum a ξ n - weightedPartialSum a ξ m₀) +
        ∑ k ∈ Finset.Ico m₀ n,
          (a k * ∏ j ∈ Finset.Ico (k + 1) n, (1 - a j)) •
            (weightedPartialSum a ξ n - weightedPartialSum a ξ k) := by
  let S : ℕ → E := weightedPartialSum a ξ
  induction n, hmn using Nat.le_induction with
  | base => simp [linearNoiseIter_of_le a ξ le_rfl]
  | succ n hmn ih =>
    rw [linearNoiseIter_succ_of_ge a ξ hmn, ih]
    have hsplit : ∀ k : ℕ, S (n + 1) - S k = a n • ξ n + (S n - S k) := fun k ↦ by
      dsimp only [S]; rw [weightedPartialSum_succ]; abel
    have hfirst : (∏ j ∈ Finset.Ico m₀ (n + 1), (1 - a j)) • (S (n + 1) - S m₀) =
        ((1 - a n) * ∏ j ∈ Finset.Ico m₀ n, (1 - a j)) • (a n • ξ n) +
          (1 - a n) • ((∏ j ∈ Finset.Ico m₀ n, (1 - a j)) • (S n - S m₀)) := by
      rw [Finset.prod_Ico_succ_top hmn, mul_comm, hsplit m₀, smul_add]
      congr 1; exact mul_smul _ _ _
    have hsum : ∑ k ∈ Finset.Ico m₀ (n + 1),
          (a k * ∏ j ∈ Finset.Ico (k + 1) (n + 1), (1 - a j)) • (S (n + 1) - S k) =
        ((1 - a n) * ∑ k ∈ Finset.Ico m₀ n, a k * ∏ j ∈ Finset.Ico (k + 1) n, (1 - a j)) •
            (a n • ξ n) +
          (1 - a n) • (∑ k ∈ Finset.Ico m₀ n,
            (a k * ∏ j ∈ Finset.Ico (k + 1) n, (1 - a j)) • (S n - S k)) + a n • (a n • ξ n) := by
      rw [Finset.sum_Ico_succ_top hmn, Finset.Ico_self, Finset.prod_empty, mul_one,
        show S (n + 1) - S n = a n • ξ n by dsimp only [S]; rw [weightedPartialSum_succ]; abel]
      have hsplit_sum : ∑ k ∈ Finset.Ico m₀ n,
            (a k * ∏ j ∈ Finset.Ico (k + 1) (n + 1), (1 - a j)) • (S (n + 1) - S k) =
          (∑ k ∈ Finset.Ico m₀ n,
            ((1 - a n) * (a k * ∏ j ∈ Finset.Ico (k + 1) n, (1 - a j))) • (a n • ξ n)) +
          (∑ k ∈ Finset.Ico m₀ n,
            (1 - a n) • ((a k * ∏ j ∈ Finset.Ico (k + 1) n, (1 - a j)) • (S n - S k))) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.prod_Ico_succ_top (Finset.mem_Ico.mp hk).2,
          show a k * ((∏ j ∈ Finset.Ico (k + 1) n, (1 - a j)) * (1 - a n)) =
              (1 - a n) * (a k * ∏ j ∈ Finset.Ico (k + 1) n, (1 - a j)) by ring,
          hsplit k, smul_add]; congr 1; exact mul_smul _ _ _
      rw [hsplit_sum, ← Finset.sum_smul, ← Finset.mul_sum, ← Finset.smul_sum]
    have hcoeff : ((1 - a n) * ∏ j ∈ Finset.Ico m₀ n, (1 - a j)) • (a n • ξ n) +
          ((1 - a n) * ∑ k ∈ Finset.Ico m₀ n,
            a k * ∏ j ∈ Finset.Ico (k + 1) n, (1 - a j)) • (a n • ξ n) +
          a n • (a n • ξ n) = a n • ξ n := by
      rw [← add_smul, ← add_smul, ← mul_add, prod_one_sub_add_sum_mul_prod_one_sub a hmn,
        mul_one, sub_add_cancel, one_smul]
    change (1 - a n) • ((∏ j ∈ Finset.Ico m₀ n, (1 - a j)) • (S n - S m₀) +
        ∑ k ∈ Finset.Ico m₀ n, (a k * ∏ j ∈ Finset.Ico (k + 1) n, (1 - a j)) • (S n - S k)) +
        a n • ξ n = _
    rw [hfirst, hsum, smul_add]; conv_lhs => rw [← hcoeff]
    abel

/-- **Uniform oscillation bound for the linear noise filter**: if `0 ≤ a k ≤ 1` on `Finset.Ico m₀ n`
and `‖weightedPartialSum a ξ n - weightedPartialSum a ξ k‖ ≤ ε` for all `k ∈ Finset.Icc m₀ n`
with `0 ≤ ε`, then `‖linearNoiseIter a ξ m₀ n‖ ≤ ε`. -/
theorem norm_linearNoiseIter_le_of_forall_norm_sub_le {a : ℕ → ℝ} {ξ : ℕ → E} {m₀ n : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (ha : ∀ k ∈ Finset.Ico m₀ n, 0 ≤ a k ∧ a k ≤ 1)
    (hS : ∀ k ∈ Finset.Icc m₀ n, ‖weightedPartialSum a ξ n - weightedPartialSum a ξ k‖ ≤ ε) :
    ‖linearNoiseIter a ξ m₀ n‖ ≤ ε := by
  by_cases hmn : m₀ ≤ n
  · rw [linearNoiseIter_eq_sum_sub a ξ hmn]
    have hP_nn : ∀ k, m₀ ≤ k → 0 ≤ ∏ j ∈ Finset.Ico k n, (1 - a j) := fun k hk ↦
      Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr
        (ha j (Finset.mem_Ico.mpr ⟨hk.trans (Finset.mem_Ico.mp hj).1,
          (Finset.mem_Ico.mp hj).2⟩)).2
    have hterm1 : ‖(∏ j ∈ Finset.Ico m₀ n, (1 - a j)) •
          (weightedPartialSum a ξ n - weightedPartialSum a ξ m₀)‖ ≤
        (∏ j ∈ Finset.Ico m₀ n, (1 - a j)) * ε := by
      rw [norm_smul, Real.norm_of_nonneg (hP_nn m₀ le_rfl)]
      exact mul_le_mul_of_nonneg_left (hS m₀ (Finset.mem_Icc.mpr ⟨le_rfl, hmn⟩)) (hP_nn m₀ le_rfl)
    have hterm2 : ‖∑ k ∈ Finset.Ico m₀ n, (a k * ∏ j ∈ Finset.Ico (k + 1) n, (1 - a j)) •
          (weightedPartialSum a ξ n - weightedPartialSum a ξ k)‖ ≤
        (∑ k ∈ Finset.Ico m₀ n, a k * ∏ j ∈ Finset.Ico (k + 1) n, (1 - a j)) * ε := by
      refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkm : m₀ ≤ k := (Finset.mem_Ico.mp hk).1
      have hw_nn : 0 ≤ a k * ∏ j ∈ Finset.Ico (k + 1) n, (1 - a j) :=
        mul_nonneg (ha k hk).1 (hP_nn (k + 1) (hkm.trans (Nat.le_succ k)))
      rw [norm_smul, Real.norm_of_nonneg hw_nn]
      exact mul_le_mul_of_nonneg_left
        (hS k (Finset.mem_Icc.mpr ⟨hkm, (Finset.mem_Ico.mp hk).2.le⟩)) hw_nn
    have hsum_add := (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    rw [← add_mul, prod_one_sub_add_sum_mul_prod_one_sub a hmn, one_mul] at hsum_add
    exact hsum_add
  · rw [linearNoiseIter_of_le a ξ (Nat.le_of_not_le hmn), norm_zero]; exact hε

/-- **Shift decomposition of `linearNoiseIter`**: for every `m₀ ≤ n`, `linearNoiseIter a ξ 0 n`
splits into the damped prefix `(∏_{j=m₀}^{n-1} (1 - a_j)) • W₀(m₀)` plus the restarted tail filter
`linearNoiseIter a ξ m₀ n`. -/
theorem linearNoiseIter_shift_decomp (a : ℕ → ℝ) (ξ : ℕ → E) {m₀ n : ℕ} (hmn : m₀ ≤ n) :
    linearNoiseIter a ξ 0 n =
      (∏ j ∈ Finset.Ico m₀ n, (1 - a j)) • linearNoiseIter a ξ 0 m₀ +
        linearNoiseIter a ξ m₀ n := by
  induction n, hmn using Nat.le_induction with
  | base => simp [linearNoiseIter_of_le a ξ le_rfl]
  | succ n hmn ih =>
    rw [linearNoiseIter_zero_succ, ih, linearNoiseIter_succ_of_ge a ξ hmn,
      Finset.prod_Ico_succ_top hmn, mul_comm, smul_add, mul_smul, add_assoc]

/-- **Banach-space linear noise vanishing theorem**: on any real normed space `E`, if `a` is
nonnegative, eventually at most `1`, and not summable, and `weightedPartialSum a ξ` is Cauchy in
`E`, then `linearNoiseIter a ξ 0 n → 0`. -/
theorem tendsto_linearNoiseIter_zero {a : ℕ → ℝ} {ξ : ℕ → E}
    (ha_nn : ∀ n, 0 ≤ a n) (ha_le : ∀ᶠ n in atTop, a n ≤ 1) (ha_ns : ¬ Summable a)
    (hξ : CauchySeq (weightedPartialSum a ξ)) :
    Tendsto (linearNoiseIter a ξ 0) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hξ (ε / 2) hε2
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ha_le
  let m₀ : ℕ := max N₁ N₂
  have hm₀_le : ∀ k ≥ m₀, a k ≤ 1 := fun k hk ↦ hN₂ k ((le_max_right N₁ N₂).trans hk)
  have hprod0 : Tendsto (fun n ↦ ∏ j ∈ Finset.Ico m₀ n, (1 - a j)) atTop (𝓝 0) := by
    simpa only [one_mul] using tendsto_prod_one_sub_mul_zero ha_nn ha_ns one_pos (m := m₀)
      (fun k hk ↦ by simpa only [one_mul] using hm₀_le k hk)
  have hhead0 :
      Tendsto (fun n ↦ ‖(∏ j ∈ Finset.Ico m₀ n, (1 - a j)) • linearNoiseIter a ξ 0 m₀‖)
        atTop (𝓝 0) :=
    (by simpa only [abs_zero, zero_mul] using
      hprod0.abs.mul_const ‖linearNoiseIter a ξ 0 m₀‖ :
      Tendsto (fun n ↦ |∏ j ∈ Finset.Ico m₀ n, (1 - a j)| * ‖linearNoiseIter a ξ 0 m₀‖)
        atTop (𝓝 0)).congr fun n ↦ by rw [norm_smul, Real.norm_eq_abs]
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (hhead0.eventually (gt_mem_nhds hε2))
  refine ⟨max m₀ N₃, fun n hn ↦ ?_⟩
  have hmn : m₀ ≤ n := (le_max_left m₀ N₃).trans hn
  have hhead := hN₃ n ((le_max_right m₀ N₃).trans hn)
  have htail : ‖linearNoiseIter a ξ m₀ n‖ ≤ ε / 2 := by
    refine norm_linearNoiseIter_le_of_forall_norm_sub_le hε2.le
      (fun k hk ↦ ⟨ha_nn k, hm₀_le k (Finset.mem_Ico.mp hk).1⟩) (fun k hk ↦ ?_)
    have hdist := hN₁ n ((le_max_left N₁ N₂).trans hmn) k
      ((le_max_left N₁ N₂).trans (Finset.mem_Icc.mp hk).1)
    rw [dist_eq_norm] at hdist; exact hdist.le
  rw [dist_zero_right, linearNoiseIter_shift_decomp a ξ hmn]
  exact (norm_add_le _ _).trans_lt (by linarith)

end LinearNoise

/-! ## 3. Multi-Timescale Contraction Stochastic Approximation -/

section MultiTimescale

private lemma not_summable_of_mul_not_summable {a : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hns : ¬ Summable a) : ¬ Summable (fun n ↦ c * a n) := fun hs ↦
  hns ((hs.mul_left c⁻¹).congr fun n ↦ inv_mul_cancel_left₀ hc (a n))

private lemma tendsto_zero_of_div_tendsto_zero {a b : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_zero : Tendsto a atTop (𝓝 0)) (hba : Tendsto (fun n ↦ b n / a n) atTop (𝓝 0)) :
    Tendsto b atTop (𝓝 0) :=
  (by simpa only [mul_zero] using hba.mul ha_zero :
    Tendsto (fun n ↦ (b n / a n) * a n) atTop (𝓝 0)).congr fun n ↦
    div_mul_cancel₀ (b n) (ha_pos n).ne'

private lemma not_summable_of_div_tendsto_zero {a b : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (hb_nn : ∀ n, 0 ≤ b n) (hb_ns : ¬ Summable b)
    (hba : Tendsto (fun n ↦ b n / a n) atTop (𝓝 0)) : ¬ Summable a := by
  intro ha_sum
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hba.eventually (gt_mem_nhds zero_lt_one))
  apply hb_ns; rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun k ↦ hb_nn (k + N)) (fun k ↦ ?_)
    ((summable_nat_add_iff N).mpr ha_sum)
  exact ((div_lt_one (ha_pos (k + N))).mp (hN (k + N) (Nat.le_add_left N k))).le

private lemma tendsto_lip_step_div_zero {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {lam : E₂ → E₁} {y : ℕ → E₂} {a b : ℕ → ℝ} {L C : ℝ}
    (ha_pos : ∀ n, 0 < a n) (hba : Tendsto (fun n ↦ b n / a n) atTop (𝓝 0))
    (hL0 : 0 ≤ L) (hlam : ∀ y₁ y₂, ‖lam y₁ - lam y₂‖ ≤ L * ‖y₁ - y₂‖)
    (hy : ∀ n, ‖y (n + 1) - y n‖ ≤ C * b n) :
    Tendsto (fun n ↦ ‖lam (y (n + 1)) - lam (y n)‖ / a n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hba.const_mul (L * C))
    (fun n ↦ div_nonneg (norm_nonneg _) (ha_pos n).le) (fun n ↦ ?_)
  calc ‖lam (y (n + 1)) - lam (y n)‖ / a n
    _ ≤ (L * (C * b n)) / a n := div_le_div_of_nonneg_right
        ((hlam _ _).trans (mul_le_mul_of_nonneg_left (hy n) hL0)) (ha_pos n).le
    _ = (L * C) * (b n / a n) := by ring

private lemma tendsto_map_of_lip {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {lam : E₂ → E₁} {y : ℕ → E₂} {yStar : E₂} {L : ℝ}
    (hlam : ∀ y₁ y₂, ‖lam y₁ - lam y₂‖ ≤ L * ‖y₁ - y₂‖) (hy : Tendsto y atTop (𝓝 yStar)) :
    Tendsto (fun n ↦ lam (y n)) atTop (𝓝 (lam yStar)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hy).const_mul L)
    (fun _ ↦ norm_nonneg _) (fun n ↦ hlam (y n) yStar)

private lemma tendsto_add_of_sub_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    {x g : ℕ → E} {l : E} (hsub : Tendsto (fun n ↦ x n - g n) atTop (𝓝 0))
    (hg : Tendsto g atTop (𝓝 l)) : Tendsto x atTop (𝓝 l) :=
  (by simpa only [zero_add] using hsub.add hg :
    Tendsto (fun n ↦ (x n - g n) + g n) atTop (𝓝 l)).congr fun n ↦ sub_add_cancel (x n) (g n)

private lemma tendsto_sub_target_core {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x G target ξ : ℕ → E} {a δ ρ : ℕ → ℝ} {κ : ℝ}
    (hx_rec : ∀ n, x (n + 1) = x n + a n • (G n - x n + ξ n))
    (ha_nn : ∀ n, 0 ≤ a n) (ha_zero : Tendsto a atTop (𝓝 0)) (ha_ns : ¬ Summable a)
    (hξ : CauchySeq (weightedPartialSum a ξ)) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hG : ∀ n, ‖G n - target n‖ ≤ κ * ‖x n - target n‖ + δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) (hρ : Tendsto ρ atTop (𝓝 0))
    (htarget : ∀ n, ‖target (n + 1) - target n‖ ≤ a n * ρ n) :
    Tendsto (fun n ↦ x n - target n) atTop (𝓝 0) := by
  let W : ℕ → E := linearNoiseIter a ξ 0
  have ha_le : ∀ᶠ n in atTop, a n ≤ 1 :=
    (ha_zero.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hn ↦ hn.le
  have hW_zero : Tendsto W atTop (𝓝 0) := tendsto_linearNoiseIter_zero ha_nn ha_le ha_ns hξ
  let x' : ℕ → E := fun n ↦ x n - W n
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ1
  have hβ : Tendsto (fun n ↦ (κ * ‖W n‖ + δ n + ρ n) / (1 - κ)) atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero, add_zero, zero_div] using
      (((hW_zero.norm.const_mul κ).add hδ).add hρ).div_const (1 - κ)
  have hα_le : ∀ᶠ n in atTop, (1 - κ) * a n ≤ 1 :=
    ((by simpa only [mul_zero] using ha_zero.const_mul (1 - κ) :
      Tendsto (fun n ↦ (1 - κ) * a n) atTop (𝓝 0)).eventually
      (gt_mem_nhds zero_lt_one)).mono fun _ hn ↦ hn.le
  have hx'_norm_zero : Tendsto (fun n ↦ ‖x' n - target n‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_contraction_perturbation (fun _ ↦ norm_nonneg _)
      (fun n ↦ mul_nonneg h1κ.le (ha_nn n)) (fun _ ↦ le_rfl)
      (not_summable_of_mul_not_summable h1κ.ne' ha_ns) hα_le hβ summable_zero ?_
    filter_upwards [ha_le] with n han_le
    have hx'_step : x' (n + 1) - target (n + 1) =
        (1 - a n) • (x' n - target n) + a n • (G n - target n) + (target n - target (n + 1)) := by
      simp only [x', W, hx_rec n, linearNoiseIter_zero_succ, smul_add, smul_sub, sub_smul,
        one_smul]; abel
    have htri : ‖x' (n + 1) - target (n + 1)‖ ≤
        (1 - a n) * ‖x' n - target n‖ + a n * ‖G n - target n‖ + a n * ρ n := by
      have h1 := norm_add_le ((1 - a n) • (x' n - target n) + a n • (G n - target n))
        (target n - target (n + 1))
      have h2 := norm_add_le ((1 - a n) • (x' n - target n)) (a n • (G n - target n))
      rw [← hx'_step] at h1
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr han_le),
        Real.norm_of_nonneg (ha_nn n)] at h2
      rw [norm_sub_rev (target n)] at h1; linarith [htarget n]
    have hx_split : ‖x n - target n‖ ≤ ‖x' n - target n‖ + ‖W n‖ := by
      rw [show x n - target n = (x' n - target n) + W n by dsimp only [x']; abel]
      exact norm_add_le _ _
    have hGn : ‖G n - target n‖ ≤ κ * ‖x' n - target n‖ + κ * ‖W n‖ + δ n := by
      linarith [hG n, mul_le_mul_of_nonneg_left hx_split hκ0]
    have halg : (1 - a n) * ‖x' n - target n‖ +
        a n * (κ * ‖x' n - target n‖ + κ * ‖W n‖ + δ n) + a n * ρ n =
        (1 - (1 - κ) * a n) * ‖x' n - target n‖ +
          (1 - κ) * a n * ((κ * ‖W n‖ + δ n + ρ n) / (1 - κ)) + 0 := by
      field_simp [h1κ.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hGn (ha_nn n)]
  have hsum := (tendsto_zero_iff_norm_tendsto_zero.mpr hx'_norm_zero).add hW_zero
  rw [add_zero] at hsum; exact hsum.congr fun n ↦ by dsimp only [x']; abel

/-- **Moving-target contraction tracking under additive perturbations**: on any real normed space
`E`, if `x (n + 1) = x n + a n • (G n - x n + ξ n)` with strictly positive non-summable vanishing
step sizes `a`, Cauchy weighted noise sums `weightedPartialSum a ξ`, quasi-contraction
`‖G n - target n‖ ≤ κ * ‖x n - target n‖ + δ n` (`0 ≤ κ < 1`, `δ → 0`), and slowly varying target
`‖target (n + 1) - target n‖ / a n → 0`, then `x n - target n → 0`. -/
theorem tendsto_track_contraction_of_perturbation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x G target ξ : ℕ → E} {a δ : ℕ → ℝ} {κ : ℝ}
    (hx_rec : ∀ n, x (n + 1) = x n + a n • (G n - x n + ξ n))
    (ha_pos : ∀ n, 0 < a n) (ha_zero : Tendsto a atTop (𝓝 0)) (ha_ns : ¬ Summable a)
    (hξ : CauchySeq (weightedPartialSum a ξ)) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hG : ∀ n, ‖G n - target n‖ ≤ κ * ‖x n - target n‖ + δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (htarget : Tendsto (fun n ↦ ‖target (n + 1) - target n‖ / a n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ x n - target n) atTop (𝓝 0) :=
  tendsto_sub_target_core hx_rec (fun n ↦ (ha_pos n).le) ha_zero ha_ns hξ hκ0 hκ1 hG hδ htarget
    (fun n ↦ (mul_div_cancel₀ _ (ha_pos n).ne').ge)

/-- **Fast-timescale contraction tracking**: for arbitrary real normed space `E₁` and arbitrary
parameter type `E₂`, if `x (n + 1) = x n + a n • (F (x n) (y n) - x n + ξ n)` with strictly
positive non-summable vanishing step sizes `a`, Cauchy `weightedPartialSum a ξ`,
`κ₁`-quasi-contraction `‖F (x n) (y n) - lam (y n)‖ ≤ κ₁ * ‖x n - lam (y n)‖` (`0 ≤ κ₁ < 1`), and
`‖lam (y (n + 1)) - lam (y n)‖ / a n → 0`, then `x n - lam (y n) → 0`. -/
theorem tendsto_fast_track_contraction {E₁ : Type*} {E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] {F : E₁ → E₂ → E₁} {lam : E₂ → E₁} {x ξ : ℕ → E₁} {y : ℕ → E₂}
    {a : ℕ → ℝ} {κ₁ : ℝ}
    (hx_rec : ∀ n, x (n + 1) = x n + a n • (F (x n) (y n) - x n + ξ n))
    (ha_pos : ∀ n, 0 < a n) (ha_zero : Tendsto a atTop (𝓝 0)) (ha_ns : ¬ Summable a)
    (hξ : CauchySeq (weightedPartialSum a ξ)) (hκ₁0 : 0 ≤ κ₁) (hκ₁1 : κ₁ < 1)
    (hF : ∀ n, ‖F (x n) (y n) - lam (y n)‖ ≤ κ₁ * ‖x n - lam (y n)‖)
    (hlam_slow : Tendsto (fun n ↦ ‖lam (y (n + 1)) - lam (y n)‖ / a n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ x n - lam (y n)) atTop (𝓝 0) :=
  tendsto_track_contraction_of_perturbation (G := fun n ↦ F (x n) (y n))
    (target := fun n ↦ lam (y n)) (δ := fun _ ↦ 0) hx_rec ha_pos ha_zero ha_ns hξ hκ₁0 hκ₁1
    (fun n ↦ by simpa only [add_zero] using hF n) tendsto_const_nhds hlam_slow

/-- **Slow-timescale perturbed contraction convergence**: on any real normed space `E`, if
`y (n + 1) = y n + b n • (H n - y n + η n)` with nonnegative non-summable vanishing step sizes `b`,
Cauchy weighted noise sums `weightedPartialSum b η`, and perturbed quasi-contraction
`‖H n - yStar‖ ≤ κ * ‖y n - yStar‖ + δ n` (`0 ≤ κ < 1`, `δ → 0`), then `y n → yStar`. -/
theorem tendsto_slow_contraction_of_perturbation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {y H η : ℕ → E} {yStar : E} {b δ : ℕ → ℝ} {κ : ℝ}
    (hy_rec : ∀ n, y (n + 1) = y n + b n • (H n - y n + η n))
    (hb_nn : ∀ n, 0 ≤ b n) (hb_zero : Tendsto b atTop (𝓝 0)) (hb_ns : ¬ Summable b)
    (hη : CauchySeq (weightedPartialSum b η)) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hH : ∀ n, ‖H n - yStar‖ ≤ κ * ‖y n - yStar‖ + δ n) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 yStar) := by
  have hsub := tendsto_sub_target_core (target := fun _ ↦ yStar) (ρ := fun _ ↦ 0)
    hy_rec hb_nn hb_zero hb_ns hη hκ0 hκ1 hH hδ tendsto_const_nhds (fun _ ↦ by simp)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_zero_iff_norm_tendsto_zero.mp hsub)

/-- **Two-timescale contraction stochastic approximation**: in arbitrary real normed spaces `E₁`,
`E₂`, if `(x_n, y_n)` satisfies coupled fast/slow contraction recursions with `b_n / a_n → 0`,
`a_n → 0`, `∑ b_n = ∞`, Cauchy weighted noise partial sums, slow-step bound
`‖y (n + 1) - y n‖ ≤ C_y * b n`, `L_lam`-Lipschitz fast equilibrium map `lam`, fast
`κ₁`-quasi-contraction toward `lam (y n)`, reduced slow `κ₂`-quasi-contraction toward `yStar`, and
Lipschitz dependence of `H` on `x`, then `x n → lam yStar` and `y n → yStar`. -/
theorem tendsto_twoTimescale_contraction {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {F : E₁ → E₂ → E₁} {H : E₁ → E₂ → E₂} {lam : E₂ → E₁} {yStar : E₂}
    {x ξ : ℕ → E₁} {y η : ℕ → E₂} {a b : ℕ → ℝ} {κ₁ κ₂ L_lam L_Hx C_y : ℝ}
    (hx_rec : ∀ n, x (n + 1) = x n + a n • (F (x n) (y n) - x n + ξ n))
    (hy_rec : ∀ n, y (n + 1) = y n + b n • (H (x n) (y n) - y n + η n))
    (ha_pos : ∀ n, 0 < a n) (hb_nn : ∀ n, 0 ≤ b n)
    (ha_zero : Tendsto a atTop (𝓝 0)) (hb_ns : ¬ Summable b)
    (hba : Tendsto (fun n ↦ b n / a n) atTop (𝓝 0))
    (hξ : CauchySeq (weightedPartialSum a ξ)) (hη : CauchySeq (weightedPartialSum b η))
    (hy_step : ∀ n, ‖y (n + 1) - y n‖ ≤ C_y * b n)
    (hκ₁0 : 0 ≤ κ₁) (hκ₁1 : κ₁ < 1) (hκ₂0 : 0 ≤ κ₂) (hκ₂1 : κ₂ < 1)
    (hL_lam0 : 0 ≤ L_lam)
    (hlam_lip : ∀ y₁ y₂, ‖lam y₁ - lam y₂‖ ≤ L_lam * ‖y₁ - y₂‖)
    (hF : ∀ n, ‖F (x n) (y n) - lam (y n)‖ ≤ κ₁ * ‖x n - lam (y n)‖)
    (hH_con : ∀ n, ‖H (lam (y n)) (y n) - yStar‖ ≤ κ₂ * ‖y n - yStar‖)
    (hH_lip : ∀ n, ‖H (x n) (y n) - H (lam (y n)) (y n)‖ ≤ L_Hx * ‖x n - lam (y n)‖) :
    Tendsto x atTop (𝓝 (lam yStar)) ∧ Tendsto y atTop (𝓝 yStar) := by
  have hb_zero := tendsto_zero_of_div_tendsto_zero ha_pos ha_zero hba
  have ha_ns := not_summable_of_div_tendsto_zero ha_pos hb_nn hb_ns hba
  have hfast := tendsto_fast_track_contraction hx_rec ha_pos ha_zero ha_ns hξ hκ₁0 hκ₁1 hF
    (tendsto_lip_step_div_zero ha_pos hba hL_lam0 hlam_lip hy_step)
  have hslow : Tendsto y atTop (𝓝 yStar) := by
    refine tendsto_slow_contraction_of_perturbation (H := fun n ↦ H (x n) (y n))
      (δ := fun n ↦ L_Hx * ‖x n - lam (y n)‖) hy_rec hb_nn hb_zero hb_ns hη hκ₂0 hκ₂1
      (fun n ↦ ?_) (by simpa only [norm_zero, mul_zero] using hfast.norm.const_mul L_Hx)
    have h1 := norm_sub_le_norm_sub_add_norm_sub (H (x n) (y n)) (H (lam (y n)) (y n)) yStar
    linarith [hH_lip n, hH_con n]
  exact ⟨tendsto_add_of_sub_tendsto_zero hfast (tendsto_map_of_lip hlam_lip hslow), hslow⟩

/-- **Three-timescale contraction stochastic approximation**: in arbitrary real normed spaces
`E₁`, `E₂`, `E₃`, if `(z_n, x_n, y_n)` evolves on fast/middle/slow step sizes `(c_n, a_n, b_n)`
with `a_n / c_n → 0`, `b_n / a_n → 0`, `c_n → 0`, `∑ b_n = ∞`, Cauchy weighted noise partial sums,
bounded middle/slow step increments, Lipschitz equilibrium maps `lam₁ : E₂ → E₃ → E₁` and
`lam₂ : E₃ → E₂`, hierarchical quasi-contractions on all three timescales, and Lipschitz couplings
into the middle and slow drifts, then
`z n → lam₁ (lam₂ yStar) yStar`, `x n → lam₂ yStar`, and `y n → yStar`. -/
theorem tendsto_threeTimescale_contraction {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {F : E₁ → E₂ → E₃ → E₁} {G : E₁ → E₂ → E₃ → E₂} {H : E₁ → E₂ → E₃ → E₃}
    {lam₁ : E₂ → E₃ → E₁} {lam₂ : E₃ → E₂} {yStar : E₃}
    {z ζ : ℕ → E₁} {x ξ : ℕ → E₂} {y η : ℕ → E₃} {c a b : ℕ → ℝ}
    {κ₁ κ₂ κ₃ L_lam₁x L_lam₁y L_lam₂ L_Gz L_Hz L_Hx C_x C_y : ℝ}
    (hz_rec : ∀ n, z (n + 1) = z n + c n • (F (z n) (x n) (y n) - z n + ζ n))
    (hx_rec : ∀ n, x (n + 1) = x n + a n • (G (z n) (x n) (y n) - x n + ξ n))
    (hy_rec : ∀ n, y (n + 1) = y n + b n • (H (z n) (x n) (y n) - y n + η n))
    (hc_pos : ∀ n, 0 < c n) (ha_pos : ∀ n, 0 < a n) (hb_nn : ∀ n, 0 ≤ b n)
    (hc_zero : Tendsto c atTop (𝓝 0)) (hb_ns : ¬ Summable b)
    (hac : Tendsto (fun n ↦ a n / c n) atTop (𝓝 0))
    (hba : Tendsto (fun n ↦ b n / a n) atTop (𝓝 0))
    (hζ : CauchySeq (weightedPartialSum c ζ)) (hξ : CauchySeq (weightedPartialSum a ξ))
    (hη : CauchySeq (weightedPartialSum b η))
    (hx_step : ∀ n, ‖x (n + 1) - x n‖ ≤ C_x * a n)
    (hy_step : ∀ n, ‖y (n + 1) - y n‖ ≤ C_y * b n)
    (hκ₁0 : 0 ≤ κ₁) (hκ₁1 : κ₁ < 1) (hκ₂0 : 0 ≤ κ₂) (hκ₂1 : κ₂ < 1)
    (hκ₃0 : 0 ≤ κ₃) (hκ₃1 : κ₃ < 1)
    (hL_lam₁x0 : 0 ≤ L_lam₁x) (hL_lam₁y0 : 0 ≤ L_lam₁y) (hL_lam₂0 : 0 ≤ L_lam₂)
    (hlam₁x : ∀ x₁ x₂ y', ‖lam₁ x₁ y' - lam₁ x₂ y'‖ ≤ L_lam₁x * ‖x₁ - x₂‖)
    (hlam₁y : ∀ x' y₁ y₂, ‖lam₁ x' y₁ - lam₁ x' y₂‖ ≤ L_lam₁y * ‖y₁ - y₂‖)
    (hlam₂ : ∀ y₁ y₂, ‖lam₂ y₁ - lam₂ y₂‖ ≤ L_lam₂ * ‖y₁ - y₂‖)
    (hF : ∀ n, ‖F (z n) (x n) (y n) - lam₁ (x n) (y n)‖ ≤ κ₁ * ‖z n - lam₁ (x n) (y n)‖)
    (hG_con : ∀ n, ‖G (lam₁ (x n) (y n)) (x n) (y n) - lam₂ (y n)‖ ≤ κ₂ * ‖x n - lam₂ (y n)‖)
    (hG_lip : ∀ n, ‖G (z n) (x n) (y n) - G (lam₁ (x n) (y n)) (x n) (y n)‖ ≤
      L_Gz * ‖z n - lam₁ (x n) (y n)‖)
    (hH_con : ∀ n, ‖H (lam₁ (lam₂ (y n)) (y n)) (lam₂ (y n)) (y n) - yStar‖ ≤
      κ₃ * ‖y n - yStar‖)
    (hH_lipz : ∀ n, ‖H (z n) (x n) (y n) - H (lam₁ (lam₂ (y n)) (y n)) (x n) (y n)‖ ≤
      L_Hz * ‖z n - lam₁ (lam₂ (y n)) (y n)‖)
    (hH_lipx : ∀ n, ‖H (lam₁ (lam₂ (y n)) (y n)) (x n) (y n) -
        H (lam₁ (lam₂ (y n)) (y n)) (lam₂ (y n)) (y n)‖ ≤ L_Hx * ‖x n - lam₂ (y n)‖) :
    Tendsto z atTop (𝓝 (lam₁ (lam₂ yStar) yStar)) ∧
      Tendsto x atTop (𝓝 (lam₂ yStar)) ∧ Tendsto y atTop (𝓝 yStar) := by
  have ha_zero := tendsto_zero_of_div_tendsto_zero hc_pos hc_zero hac
  have hb_zero := tendsto_zero_of_div_tendsto_zero ha_pos ha_zero hba
  have ha_ns := not_summable_of_div_tendsto_zero ha_pos hb_nn hb_ns hba
  have hc_ns := not_summable_of_div_tendsto_zero hc_pos (fun n ↦ (ha_pos n).le) ha_ns hac
  have hbc : Tendsto (fun n ↦ b n / c n) atTop (𝓝 0) :=
    (by simpa only [mul_zero] using hba.mul hac :
      Tendsto (fun n ↦ (b n / a n) * (a n / c n)) atTop (𝓝 0)).congr fun n ↦ by
      field_simp [(ha_pos n).ne', (hc_pos n).ne']
  have hlam₁_slow :
      Tendsto (fun n ↦ ‖lam₁ (x (n + 1)) (y (n + 1)) - lam₁ (x n) (y n)‖ / c n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero, add_zero] using
        (hac.const_mul (L_lam₁x * C_x)).add (hbc.const_mul (L_lam₁y * C_y)))
      (fun n ↦ div_nonneg (norm_nonneg _) (hc_pos n).le) (fun n ↦ ?_)
    have htri : ‖lam₁ (x (n + 1)) (y (n + 1)) - lam₁ (x n) (y n)‖ ≤
        L_lam₁x * (C_x * a n) + L_lam₁y * (C_y * b n) :=
      (norm_sub_le_norm_sub_add_norm_sub _ (lam₁ (x n) (y (n + 1))) _).trans
        (add_le_add ((hlam₁x _ _ _).trans (mul_le_mul_of_nonneg_left (hx_step n) hL_lam₁x0))
          ((hlam₁y _ _ _).trans (mul_le_mul_of_nonneg_left (hy_step n) hL_lam₁y0)))
    have hdiv := div_le_div_of_nonneg_right htri (hc_pos n).le
    rw [add_div] at hdiv
    linarith [show L_lam₁x * (C_x * a n) / c n = (L_lam₁x * C_x) * (a n / c n) by ring,
      show L_lam₁y * (C_y * b n) / c n = (L_lam₁y * C_y) * (b n / c n) by ring]
  have hfast : Tendsto (fun n ↦ z n - lam₁ (x n) (y n)) atTop (𝓝 0) :=
    tendsto_fast_track_contraction (E₂ := E₂ × E₃) (F := fun z' p ↦ F z' p.1 p.2)
      (lam := fun p ↦ lam₁ p.1 p.2) (y := fun n ↦ (x n, y n))
      hz_rec hc_pos hc_zero hc_ns hζ hκ₁0 hκ₁1 hF hlam₁_slow
  have hmid : Tendsto (fun n ↦ x n - lam₂ (y n)) atTop (𝓝 0) := by
    refine tendsto_track_contraction_of_perturbation (G := fun n ↦ G (z n) (x n) (y n))
      (target := fun n ↦ lam₂ (y n)) (δ := fun n ↦ L_Gz * ‖z n - lam₁ (x n) (y n)‖)
      hx_rec ha_pos ha_zero ha_ns hξ hκ₂0 hκ₂1 (fun n ↦ ?_)
      (by simpa only [norm_zero, mul_zero] using hfast.norm.const_mul L_Gz)
      (tendsto_lip_step_div_zero ha_pos hba hL_lam₂0 hlam₂ hy_step)
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (G (z n) (x n) (y n)) (G (lam₁ (x n) (y n)) (x n) (y n)) (lam₂ (y n))
    linarith [hG_lip n, hG_con n]
  have hz_mid : Tendsto (fun n ↦ ‖z n - lam₁ (lam₂ (y n)) (y n)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [norm_zero, mul_zero, add_zero] using
        hfast.norm.add (hmid.norm.const_mul L_lam₁x))
      (fun _ ↦ norm_nonneg _) (fun n ↦
        (norm_sub_le_norm_sub_add_norm_sub _ (lam₁ (x n) (y n)) _).trans
          (add_le_add le_rfl (hlam₁x _ _ _)))
  have hslow : Tendsto y atTop (𝓝 yStar) := by
    refine tendsto_slow_contraction_of_perturbation (H := fun n ↦ H (z n) (x n) (y n))
      (δ := fun n ↦ L_Hz * ‖z n - lam₁ (lam₂ (y n)) (y n)‖ + L_Hx * ‖x n - lam₂ (y n)‖)
      hy_rec hb_nn hb_zero hb_ns hη hκ₃0 hκ₃1 (fun n ↦ ?_)
      (by simpa only [norm_zero, mul_zero, add_zero] using
        (hz_mid.const_mul L_Hz).add (hmid.norm.const_mul L_Hx))
    have h1 := norm_sub_le_norm_sub_add_norm_sub
      (H (z n) (x n) (y n)) (H (lam₁ (lam₂ (y n)) (y n)) (x n) (y n)) yStar
    have h2 := norm_sub_le_norm_sub_add_norm_sub
      (H (lam₁ (lam₂ (y n)) (y n)) (x n) (y n))
      (H (lam₁ (lam₂ (y n)) (y n)) (lam₂ (y n)) (y n)) yStar
    linarith [hH_lipz n, hH_lipx n, hH_con n]
  have hx_lim := tendsto_add_of_sub_tendsto_zero hmid (tendsto_map_of_lip hlam₂ hslow)
  have hlam₁_lim : Tendsto (fun n ↦ lam₁ (x n) (y n)) atTop (𝓝 (lam₁ (lam₂ yStar) yStar)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hupper : Tendsto (fun n ↦
        L_lam₁x * ‖x n - lam₂ yStar‖ + L_lam₁y * ‖y n - yStar‖) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        ((tendsto_iff_norm_sub_tendsto_zero.mp hx_lim).const_mul L_lam₁x).add
          ((tendsto_iff_norm_sub_tendsto_zero.mp hslow).const_mul L_lam₁y)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ norm_nonneg _) (fun n ↦
        (norm_sub_le_norm_sub_add_norm_sub _ (lam₁ (lam₂ yStar) (y n)) _).trans
          (add_le_add (hlam₁x _ _ _) (hlam₁y _ _ _)))
  exact ⟨tendsto_add_of_sub_tendsto_zero hfast hlam₁_lim, hx_lim, hslow⟩

end MultiTimescale

end ProbabilityTheory

/-! ## 4. Concrete `[Nontrivial]` Witnesses -/

namespace ODE

section ContractionODEWitnesses

/-- Concrete witness: `t ↦ x₀ * Real.exp (-(1 / 2) * t)` solves `x' = (1 / 2) * x - x` globally
on `[0, ∞)`. -/
theorem isGlobalODESolutionIci_half_mul_sub (x₀ : ℝ) :
    IsGlobalODESolutionIci (fun _ (y : ℝ) ↦ (1 / 2 : ℝ) * y - y) x₀
      (fun t ↦ x₀ * Real.exp (-(1 / 2 : ℝ) * t)) := by
  rw [isGlobalODESolutionIci_iff]; refine ⟨by fun_prop, by simp, fun t _ ↦ ?_⟩
  have h1 : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * s) (-(1 / 2 : ℝ)) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-(1 / 2 : ℝ))
  exact (((h1.exp).const_mul x₀).congr_deriv (by ring)).hasDerivWithinAt

/-- Concrete positive witness for `ODE.norm_sub_le_exp_of_quasiContracting` and
`ODE.tendsto_of_quasiContracting` at `T(y) = (1 / 2) * y` on `ℝ` (`κ = 1 / 2 < 1`, `x₀ = 1`). -/
theorem norm_sub_le_exp_half_mul_witness :
    (∀ t ≥ (0 : ℝ), ‖(1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t) - 0‖ ≤
        ‖(1 : ℝ) - 0‖ * Real.exp (-(1 - (1 / 2 : ℝ)) * t)) ∧
      Tendsto (fun t : ℝ ↦ (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t)) atTop (𝓝 0) := by
  have hsol := isGlobalODESolutionIci_half_mul_sub (1 : ℝ)
  have hT : ∀ y ∈ (univ : Set ℝ), ‖(1 / 2 : ℝ) * y - 0‖ ≤ (1 / 2 : ℝ) * ‖y - 0‖ := fun y _ ↦ by
    rw [sub_zero, sub_zero, norm_mul, Real.norm_of_nonneg (by norm_num)]
  exact ⟨fun t ht ↦ norm_sub_le_exp_of_quasiContracting hsol (fun _ _ ↦ mem_univ _) hT ht,
    tendsto_of_quasiContracting (by norm_num) hsol (fun _ _ ↦ mem_univ _) hT⟩

/-- Concrete positive witness for `ODE.isStrictLyapunovFunction_norm_sub_of_exp_decay` and
`ODE.isGradientSystem_of_exp_decay` via
`PaperLib.Dynamics.Semigroup.expContractionFlow (1 / 2)` on `ℝ`. -/
theorem isStrictLyapunovFunction_half_mul_flow :
    Dynamics.Semigroup.IsStrictLyapunovFunction
        (PaperLib.Dynamics.Semigroup.expContractionFlow (E := ℝ) (1 / 2)) univ
        (fun y : ℝ ↦ ‖y - 0‖) ∧
      Dynamics.Semigroup.IsGradientSystem
        (PaperLib.Dynamics.Semigroup.expContractionFlow (E := ℝ) (1 / 2)) := by
  have hdecay : ∀ y : ℝ, ∀ t ≥ (0 : ℝ),
      ‖PaperLib.Dynamics.Semigroup.expContractionFlow (E := ℝ) (1 / 2) t y - 0‖ ≤
        ‖y - 0‖ * Real.exp (-(1 / 2 : ℝ) * t) := fun y t _ ↦ by
    rw [sub_zero, sub_zero, PaperLib.Dynamics.Semigroup.norm_expContractionFlow, mul_comm]
  exact ⟨isStrictLyapunovFunction_norm_sub_of_exp_decay (by norm_num)
      (fun y _ t ht ↦ hdecay y t ht),
    isGradientSystem_of_exp_decay
      (PaperLib.Dynamics.Semigroup.isContinuousSemigroup_expContractionFlow (1 / 2))
      (by norm_num) hdecay⟩

/-- Concrete sharpness witness for `κ < 1` in `ODE.tendsto_of_quasiContracting`: for `T = id` on
`ℝ` (`κ = 1`), the constant curve `x(t) = 1` solves `x' = id(x) - x` globally on `[0, ∞)` and
obeys `‖id y - 0‖ ≤ 1 * ‖y - 0‖`, yet fails to converge to `0`. -/
theorem not_tendsto_zero_of_quasiContracting_id :
    IsGlobalODESolutionIci (fun _ (y : ℝ) ↦ id y - y) (1 : ℝ) (fun _ ↦ 1) ∧
      (∀ y : ℝ, ‖id y - 0‖ ≤ (1 : ℝ) * ‖y - 0‖) ∧
      ¬ Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 0) :=
  ⟨by rw [isGlobalODESolutionIci_iff]; refine ⟨continuousOn_const, rfl, fun t _ ↦ ?_⟩
      simpa only [id_eq, sub_self] using (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt,
    fun y ↦ by simp, fun h ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)⟩

end ContractionODEWitnesses

end ODE

namespace ProbabilityTheory

section TwoTimescaleWitnesses

/-- Concrete coupled two-timescale linear contraction sequence on `ℝ × ℝ` starting at `(0, 0)` with
`a n = polyStepSize 1 2 (2 / 3)`, `b n = polyStepSize 1 2 (4 / 5)`,
`F(x, y) = (1/2) x + (1/4) y + 1`, and `H(x, y) = (1/2) x + (1/4) y`. -/
noncomputable def twoTimescaleLinearWitness : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | n + 1 =>
    let p := twoTimescaleLinearWitness n
    let a := polyStepSize 1 2 (2 / 3) n; let b := polyStepSize 1 2 (4 / 5) n
    (p.1 + a * (((1 / 2 : ℝ) * p.1 + (1 / 4 : ℝ) * p.2 + 1) - p.1),
      p.2 + b * (((1 / 2 : ℝ) * p.1 + (1 / 4 : ℝ) * p.2) - p.2))

/-- Initial state of `ProbabilityTheory.twoTimescaleLinearWitness` is `(0, 0)`. -/
@[simp, grind =]
theorem twoTimescaleLinearWitness_zero : twoTimescaleLinearWitness 0 = (0, 0) := by rfl

/-- Successor recurrence of `ProbabilityTheory.twoTimescaleLinearWitness`. -/
@[simp, grind =]
theorem twoTimescaleLinearWitness_succ (n : ℕ) :
    twoTimescaleLinearWitness (n + 1) =
      let p := twoTimescaleLinearWitness n
      let a := polyStepSize 1 2 (2 / 3) n; let b := polyStepSize 1 2 (4 / 5) n
      (p.1 + a * (((1 / 2 : ℝ) * p.1 + (1 / 4 : ℝ) * p.2 + 1) - p.1),
        p.2 + b * (((1 / 2 : ℝ) * p.1 + (1 / 4 : ℝ) * p.2) - p.2)) := by rfl

private lemma polyStepSize_one_two_le_one {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    polyStepSize 1 2 p n ≤ 1 := by
  rw [polyStepSize_apply, div_le_one (Real.rpow_pos_of_pos (by positivity) p)]
  exact Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) hp

/-- Concrete positive witness for `ProbabilityTheory.tendsto_twoTimescale_contraction`: the coupled
linear recursion `twoTimescaleLinearWitness` with `polyStepSize 1 2 (2/3)` and
`polyStepSize 1 2 (4/5)` converges from `(0, 0)` to its unique nonzero equilibrium `(3, 2)`. -/
theorem tendsto_twoTimescaleLinearWitness :
    Tendsto (fun n ↦ (twoTimescaleLinearWitness n).1) atTop (𝓝 3) ∧
      Tendsto (fun n ↦ (twoTimescaleLinearWitness n).2) atTop (𝓝 2) := by
  let a := polyStepSize 1 2 (2 / 3); let b := polyStepSize 1 2 (4 / 5)
  let F : ℝ → ℝ → ℝ := fun x y ↦ (1 / 2 : ℝ) * x + (1 / 4 : ℝ) * y + 1
  let H : ℝ → ℝ → ℝ := fun x y ↦ (1 / 2 : ℝ) * x + (1 / 4 : ℝ) * y
  let lam : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * y + 2
  have ha_rm : IsRobbinsMonroStepSize a :=
    (isRobbinsMonroStepSize_polyStepSize_iff one_pos two_pos).mpr ⟨by norm_num, by norm_num⟩
  have hb_rm : IsRobbinsMonroStepSize b :=
    (isRobbinsMonroStepSize_polyStepSize_iff one_pos two_pos).mpr ⟨by norm_num, by norm_num⟩
  have ha_pos := polyStepSize_pos one_pos two_pos (c := 1) (γ := 2) (p := 2 / 3)
  have hb_pos := polyStepSize_pos one_pos two_pos (c := 1) (γ := 2) (p := 4 / 5)
  have hba : Tendsto (fun n ↦ b n / a n) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 15)).comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)).congr fun n ↦ by
      have hbase : 0 < (n : ℝ) + 2 := by positivity
      dsimp only [a, b, Function.comp_apply]
      rw [polyStepSize_apply, polyStepSize_apply, show -(2 / 15 : ℝ) = 2 / 3 - 4 / 5 by norm_num,
        Real.rpow_sub hbase]; field_simp
  have hbox : ∀ n, (0 ≤ (twoTimescaleLinearWitness n).1 ∧ (twoTimescaleLinearWitness n).1 ≤ 4) ∧
      (0 ≤ (twoTimescaleLinearWitness n).2 ∧ (twoTimescaleLinearWitness n).2 ≤ 4) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨⟨hx0, hx4⟩, ⟨hy0, hy4⟩⟩ := ih; simp only [twoTimescaleLinearWitness_succ]
      have ha1 := polyStepSize_one_two_le_one (by norm_num) n (p := 2 / 3)
      have hb1 := polyStepSize_one_two_le_one (by norm_num) n (p := 4 / 5)
      exact ⟨⟨by nlinarith [(ha_pos n).le], by nlinarith [(ha_pos n).le]⟩,
        ⟨by nlinarith [(hb_pos n).le], by nlinarith [(hb_pos n).le]⟩⟩
  have hzero_cauchy : ∀ s : ℕ → ℝ, CauchySeq (weightedPartialSum s (fun _ : ℕ ↦ (0 : ℝ))) :=
    fun s ↦ by
      have heq : weightedPartialSum s (fun _ : ℕ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
        ext n; simp [weightedPartialSum_def]
      rw [heq]; exact tendsto_const_nhds.cauchySeq
  have hhalf : ∀ u v : ℝ, u = (1 / 2 : ℝ) * v → ‖u‖ ≤ (1 / 2 : ℝ) * ‖v‖ := fun u v h ↦ by
    rw [h, norm_mul, Real.norm_of_nonneg (by norm_num)]
  have hmain := tendsto_twoTimescale_contraction (F := F) (H := H) (lam := lam) (yStar := (2 : ℝ))
    (x := fun n ↦ (twoTimescaleLinearWitness n).1) (y := fun n ↦ (twoTimescaleLinearWitness n).2)
    (ξ := fun _ ↦ 0) (η := fun _ ↦ 0) (a := a) (b := b) (κ₁ := 1 / 2) (κ₂ := 1 / 2)
    (L_lam := 1 / 2) (L_Hx := 1 / 2) (C_y := 4)
    (fun n ↦ by simp only [twoTimescaleLinearWitness_succ, add_zero, smul_eq_mul]; rfl)
    (fun n ↦ by simp only [twoTimescaleLinearWitness_succ, add_zero, smul_eq_mul]; rfl)
    ha_pos hb_rm.nonneg ha_rm.tendsto_zero hb_rm.not_summable hba (hzero_cauchy a) (hzero_cauchy b)
    (fun n ↦ by
      obtain ⟨⟨hx0, hx4⟩, ⟨hy0, hy4⟩⟩ := hbox n
      have hdiff : (twoTimescaleLinearWitness (n + 1)).2 - (twoTimescaleLinearWitness n).2 =
          b n * (H (twoTimescaleLinearWitness n).1 (twoTimescaleLinearWitness n).2 -
            (twoTimescaleLinearWitness n).2) := by
        simp only [twoTimescaleLinearWitness_succ, add_sub_cancel_left]; rfl
      rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos (hb_pos n), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (abs_le.mpr ⟨by dsimp only [H]; linarith, by dsimp only [H]; linarith⟩) (hb_pos n).le)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ ↦ hhalf _ _ (by dsimp only [lam]; ring))
    (fun _ ↦ hhalf _ _ (by dsimp only [F, lam]; ring))
    (fun _ ↦ hhalf _ _ (by dsimp only [H, lam]; ring)) (fun _ ↦ hhalf _ _ (by dsimp only [H]; ring))
  simpa only [lam, show (1 / 2 : ℝ) * 2 + 2 = 3 by norm_num] using hmain

/-- Concrete sharpness witness for `κ₁ < 1` and `κ₂ < 1` in
`ProbabilityTheory.tendsto_twoTimescale_contraction`: with `F(x, y) = x` and `H(x, y) = y`
(`κ₁ = κ₂ = 1`), zero noise, and `polyStepSize 1 2 (2/3)` and `polyStepSize 1 2 (4/5)`, the
constant trajectory `(1, 1)` obeys all non-strict contraction bounds toward `(0, 0)` without
converging to `(0, 0)`. -/
theorem not_tendsto_zero_twoTimescale_id :
    (∀ n : ℕ, (1 : ℝ) = (1 : ℝ) + polyStepSize 1 2 (2 / 3) n • ((1 : ℝ) - 1 + 0)) ∧
      (∀ n : ℕ, (1 : ℝ) = (1 : ℝ) + polyStepSize 1 2 (4 / 5) n • ((1 : ℝ) - 1 + 0)) ∧
      (∀ x : ℝ, ‖id x - 0‖ ≤ (1 : ℝ) * ‖x - 0‖) ∧ ¬ Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp,
    fun h ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)⟩

end TwoTimescaleWitnesses

end ProbabilityTheory

