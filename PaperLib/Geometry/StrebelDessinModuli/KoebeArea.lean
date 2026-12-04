module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import TauCeti.Analysis.Complex.Conformal.SquareRoots
public import TauCeti.Analysis.Green.Examples.CurveArea.Jordan

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.PlaneSeparation.Area

/-!
# Gronwall Area Theorem, Bieberbach's `|a₂| ≤ 2`, and Koebe 1/4 Theorem

This module proves the classical Koebe 1/4 distortion bounds for univalent holomorphic functions on
the unit disc `Metric.ball (0 : ℂ) 1` via Gronwall's area theorem and the signed-area Jordan curve
theorem (`AbsolutelyContinuousOnInterval.abs_signedArea_eq_volume_real`).

## Main declarations

* `TauCeti.RiemannSurface.norm_deriv_zero_le_one_of_injOn_inv_add`: Gronwall's bound `‖h' 0‖ ≤ 1`
  for univalent `z ↦ z⁻¹ + h z` on the punctured unit disc.
* `TauCeti.RiemannSurface.norm_deriv_dslope_zero_le_two`: Bieberbach's bound
  `‖deriv (dslope f 0) 0‖ ≤ 2` for normalized univalent maps on the unit disc.
* `TauCeti.RiemannSurface.quarter_le_norm_of_notMem_image`: the normalized Koebe 1/4 theorem.
* `TauCeti.RiemannSurface.ball_subset_image_of_injOn`:
  `ball (f 0) (‖deriv f 0‖ / 4) ⊆ f '' ball 0 1`.
* `TauCeti.RiemannSurface.norm_deriv_le_four_mul_dist_of_notMem`: `‖deriv f 0‖ ≤ 4 * ‖b - f 0‖`
  whenever `b ∉ f '' ball 0 1`.
-/

@[expose] public noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real Interval

namespace TauCeti.RiemannSurface

/-! ### 1. Circle integrals and radial area identity for holomorphic maps -/

private theorem circleMap_zero_ne_zero {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    circleMap 0 r θ ≠ 0 := by
  simp [circleMap, hr, Complex.exp_ne_zero]

private theorem integral_circleMap_mul_eq_zero {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ θ in (0 : ℝ)..(2 * π), circleMap 0 r θ * F (circleMap 0 r θ) = 0 := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr1
  have hci : ∮ z in C(0, r), F z = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr0.le countable_empty
      (hF.continuousOn.mono hsub) (fun z hz ↦ hF.differentiableAt (isOpen_ball.mem_nhds
        (hsub (ball_subset_closedBall hz.1))))
  rw [circleIntegral] at hci
  have hfac : ∀ θ : ℝ, deriv (circleMap 0 r) θ • F (circleMap 0 r θ) =
      I * (circleMap 0 r θ * F (circleMap 0 r θ)) := fun θ ↦ by
    rw [deriv_circleMap, smul_eq_mul]
    ring
  simp_rw [hfac] at hci
  rw [intervalIntegral.integral_const_mul] at hci
  exact (mul_eq_zero.mp hci).resolve_left I_ne_zero

private theorem holoMeanValue {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    F 0 = (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), F (circleMap 0 r θ) := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr1
  have hci := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
    hr0 countable_empty (hF.continuousOn.mono hsub) (fun z hz ↦ hF.differentiableAt
      (isOpen_ball.mem_nhds (hsub (ball_subset_closedBall hz.1))))
  have hsimp : ∮ z in C(0, r), (z - 0)⁻¹ • F z =
      I * ∫ θ in (0 : ℝ)..(2 * π), F (circleMap 0 r θ) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    congr 1
    funext θ
    rw [deriv_circleMap, sub_zero, smul_eq_mul, smul_eq_mul]
    have hne : circleMap 0 r θ ≠ 0 := circleMap_zero_ne_zero hr0.ne' θ
    field_simp [hne]
  rw [hsimp, smul_eq_mul] at hci
  have h2piI : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have h2pi : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  apply mul_left_cancel₀ h2piI
  calc (2 * π * I : ℂ) * F 0 = I * ∫ θ in (0 : ℝ)..(2 * π), F (circleMap 0 r θ) := hci.symm
    _ = (2 * π * I : ℂ) * ((2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), F (circleMap 0 r θ)) := by
      field_simp [h2pi]

private theorem norm_holo_zero_sq_le_integral {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    2 * π * ‖F 0‖ ^ 2 ≤ ∫ θ in (0 : ℝ)..(2 * π), ‖F (circleMap 0 r θ)‖ ^ 2 := by
  have hcont : Continuous fun θ : ℝ ↦ F (circleMap 0 r θ) := by
    refine hF.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ ↦ ?_
    simp [abs_of_pos hr0, hr1]
  have hint1 : IntervalIntegrable (fun θ ↦ ‖F (circleMap 0 r θ)‖) volume 0 (2 * π) :=
    hcont.norm.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ ↦ ‖F (circleMap 0 r θ)‖ ^ 2) volume 0 (2 * π) :=
    (hcont.norm.pow 2).intervalIntegrable _ _
  have hmean : 2 * π * ‖F 0‖ ≤ ∫ θ in (0 : ℝ)..(2 * π), ‖F (circleMap 0 r θ)‖ := by
    have hm := congrArg norm (holoMeanValue hF hr0 hr1)
    have hnorm2pi : ‖(2 * π : ℂ)‖ = 2 * π := by
      rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [norm_mul, norm_inv, hnorm2pi] at hm
    have hle : ‖∫ θ in (0 : ℝ)..(2 * π), F (circleMap 0 r θ)‖ ≤
        ∫ θ in (0 : ℝ)..(2 * π), ‖F (circleMap 0 r θ)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by positivity)
    have h2pi : (0 : ℝ) < 2 * π := by positivity
    rw [hm, inv_mul_eq_div, mul_div_cancel₀ _ h2pi.ne']
    exact hle
  have hsq_nonneg : 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), (‖F (circleMap 0 r θ)‖ - ‖F 0‖) ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ sq_nonneg _
  have hexp : ∫ θ in (0 : ℝ)..(2 * π), (‖F (circleMap 0 r θ)‖ - ‖F 0‖) ^ 2 =
      (∫ θ in (0 : ℝ)..(2 * π), ‖F (circleMap 0 r θ)‖ ^ 2) -
        2 * ‖F 0‖ * (∫ θ in (0 : ℝ)..(2 * π), ‖F (circleMap 0 r θ)‖) +
        2 * π * ‖F 0‖ ^ 2 := by
    have h1 : ∀ θ, (‖F (circleMap 0 r θ)‖ - ‖F 0‖) ^ 2 =
        ‖F (circleMap 0 r θ)‖ ^ 2 - 2 * ‖F 0‖ * ‖F (circleMap 0 r θ)‖ + ‖F 0‖ ^ 2 := fun θ ↦ by
      ring
    simp_rw [h1]
    rw [intervalIntegral.integral_add (hint2.sub (hint1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hint2 (hint1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  nlinarith [norm_nonneg (F 0)]

/-- Radial energy functional
`F h ρ = ∫₀^{2π} Re(conj (h (ρ e^{iθ})) * ρ e^{iθ} h' (ρ e^{iθ}))`. -/
private def holoAreaTwice (h : ℂ → ℂ) (ρ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π),
    ((starRingEnd ℂ) (h (circleMap 0 ρ θ)) * (circleMap 0 ρ θ * deriv h (circleMap 0 ρ θ))).re

private theorem hasDerivAt_holoAreaTwice {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasDerivAt (holoAreaTwice h)
      (2 * ρ * ∫ θ in (0 : ℝ)..(2 * π), ‖deriv h (circleMap 0 ρ θ)‖ ^ 2) ρ := by
  have hhd : DifferentiableOn ℂ (deriv h) (ball (0 : ℂ) 1) := hh.deriv isOpen_ball
  have hhdd : DifferentiableOn ℂ (deriv (deriv h)) (ball (0 : ℂ) 1) := hhd.deriv isOpen_ball
  set R : ℝ := (ρ + 1) / 2 with hR_def
  have hρR : ρ < R := by rw [hR_def]; linarith
  have hR1 : R < 1 := by rw [hR_def]; linarith
  have hR0 : 0 < R := by rw [hR_def]; linarith
  set δ : ℝ := (1 - ρ) / 2 with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  have hball_sub : ∀ t ∈ ball ρ δ, ∀ θ : ℝ, circleMap 0 t θ ∈ closedBall (0 : ℂ) R := by
    intro t ht θ
    rw [mem_closedBall_zero_iff, circleMap, zero_add, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have hlt := abs_lt.mp ht
    rw [abs_le]
    constructor <;> rw [hR_def] <;> rw [hδ_def] at hlt <;> linarith
  have hcb : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hR1
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hh.continuousOn.mono hcb)
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hhd.continuousOn.mono hcb)
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hhdd.continuousOn.mono hcb)
  let M : ℝ := max 0 M0 + max 0 M1 + max 0 M2 + 1
  have hM_pos : 0 < M := by positivity
  have hB0 : ∀ z ∈ closedBall (0 : ℂ) R, ‖h z‖ ≤ M := fun z hz ↦ by
    have h0 := hM0 z hz
    have hm0 : M0 ≤ max 0 M0 := le_max_right 0 M0
    have hm1 : 0 ≤ max 0 M1 := le_max_left 0 M1
    have hm2 : 0 ≤ max 0 M2 := le_max_left 0 M2
    dsimp only [M]; linarith
  have hB1 : ∀ z ∈ closedBall (0 : ℂ) R, ‖deriv h z‖ ≤ M := fun z hz ↦ by
    have h1 := hM1 z hz
    have hm0 : 0 ≤ max 0 M0 := le_max_left 0 M0
    have hm1 : M1 ≤ max 0 M1 := le_max_right 0 M1
    have hm2 : 0 ≤ max 0 M2 := le_max_left 0 M2
    dsimp only [M]; linarith
  have hB2 : ∀ z ∈ closedBall (0 : ℂ) R, ‖deriv (deriv h) z‖ ≤ M := fun z hz ↦ by
    have h2 := hM2 z hz
    have hm0 : 0 ≤ max 0 M0 := le_max_left 0 M0
    have hm1 : 0 ≤ max 0 M1 := le_max_left 0 M1
    have hm2 : M2 ≤ max 0 M2 := le_max_right 0 M2
    dsimp only [M]; linarith
  let e : ℝ → ℂ := fun θ ↦ Complex.exp (θ * I)
  let Φ : ℝ → ℝ → ℝ := fun t θ ↦
    ((starRingEnd ℂ) (h (circleMap 0 t θ)) * (circleMap 0 t θ * deriv h (circleMap 0 t θ))).re
  let Φ' : ℝ → ℝ → ℝ := fun t θ ↦
    ((starRingEnd ℂ) (e θ * deriv h (circleMap 0 t θ)) *
        (circleMap 0 t θ * deriv h (circleMap 0 t θ)) +
      (starRingEnd ℂ) (h (circleMap 0 t θ)) *
        (e θ * deriv h (circleMap 0 t θ) +
          circleMap 0 t θ * (e θ * deriv (deriv h) (circleMap 0 t θ)))).re
  have hcm_deriv : ∀ t θ : ℝ, HasDerivAt (fun s : ℝ ↦ circleMap 0 s θ) (e θ) t := fun t θ ↦ by
    have h1 : (fun s : ℝ ↦ circleMap 0 s θ) = fun s : ℝ ↦ (s : ℂ) * e θ := by
      funext s; simp [circleMap, e]
    rw [h1]
    simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (e θ)
  have hΦ_deriv : ∀ t ∈ ball ρ δ, ∀ θ : ℝ, HasDerivAt (fun s ↦ Φ s θ) (Φ' t θ) t := by
    intro t ht θ
    have hz : circleMap 0 t θ ∈ ball (0 : ℂ) 1 := hcb (hball_sub t ht θ)
    have h_cm := hcm_deriv t θ
    have h_h : HasDerivAt (fun s : ℝ ↦ h (circleMap 0 s θ))
        (e θ * deriv h (circleMap 0 t θ)) t := by
      have hdh := (hh.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have h1 := (hdh.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h_cm
      exact h1.congr_deriv (by simp)
    have h_hd : HasDerivAt (fun s : ℝ ↦ deriv h (circleMap 0 s θ))
        (e θ * deriv (deriv h) (circleMap 0 t θ)) t := by
      have hdh := (hhd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have h1 := (hdh.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h_cm
      exact h1.congr_deriv (by simp)
    have h_conj : HasDerivAt (fun s : ℝ ↦ (starRingEnd ℂ) (h (circleMap 0 s θ)))
        ((starRingEnd ℂ) (e θ * deriv h (circleMap 0 t θ))) t :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h_h
    have h_prod2 : HasDerivAt (fun s : ℝ ↦ circleMap 0 s θ * deriv h (circleMap 0 s θ))
        (e θ * deriv h (circleMap 0 t θ) +
          circleMap 0 t θ * (e θ * deriv (deriv h) (circleMap 0 t θ))) t :=
      h_cm.mul h_hd
    have h_prod := h_conj.mul h_prod2
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h_prod
  have hΦ_bound : ∀ t ∈ ball ρ δ, ∀ θ : ℝ, ‖Φ' t θ‖ ≤ 3 * M ^ 2 := by
    intro t ht θ
    have hz := hball_sub t ht θ
    have hcm_le : ‖circleMap 0 t θ‖ ≤ 1 := (mem_closedBall_zero_iff.mp hz).trans hR1.le
    have he_norm : ‖e θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have h0 := hB0 _ hz
    have h1 := hB1 _ hz
    have h2 := hB2 _ hz
    calc ‖Φ' t θ‖ ≤ ‖(starRingEnd ℂ) (e θ * deriv h (circleMap 0 t θ)) *
            (circleMap 0 t θ * deriv h (circleMap 0 t θ)) +
          (starRingEnd ℂ) (h (circleMap 0 t θ)) *
            (e θ * deriv h (circleMap 0 t θ) +
              circleMap 0 t θ * (e θ * deriv (deriv h) (circleMap 0 t θ)))‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ‖(starRingEnd ℂ) (e θ * deriv h (circleMap 0 t θ)) *
            (circleMap 0 t θ * deriv h (circleMap 0 t θ))‖ +
          ‖(starRingEnd ℂ) (h (circleMap 0 t θ)) *
            (e θ * deriv h (circleMap 0 t θ) +
              circleMap 0 t θ * (e θ * deriv (deriv h) (circleMap 0 t θ)))‖ := norm_add_le _ _
      _ ≤ (1 * M) * (1 * M) + M * (1 * M + 1 * (1 * M)) := by
          gcongr
          · rw [norm_mul, RCLike.norm_conj, norm_mul, he_norm, norm_mul]
            gcongr
          · rw [norm_mul, RCLike.norm_conj]
            refine mul_le_mul h0 ?_ (norm_nonneg _) hM_pos.le
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, he_norm, norm_mul, norm_mul, he_norm]
            gcongr
      _ = 3 * M ^ 2 := by ring
  have hΦ_cont : ∀ t ∈ ball ρ δ, Continuous (Φ t) := fun t ht ↦ by
    have hcm : Continuous fun θ : ℝ ↦ circleMap 0 t θ := continuous_circleMap 0 t
    have hsub : ∀ θ, circleMap 0 t θ ∈ ball (0 : ℂ) 1 := fun θ ↦ hcb (hball_sub t ht θ)
    exact Complex.continuous_re.comp <|
      (Complex.continuous_conj.comp (hh.continuousOn.comp_continuous hcm hsub)).mul
        (hcm.mul (hhd.continuousOn.comp_continuous hcm hsub))
  have hΦ'_cont : Continuous (Φ' ρ) := by
    have hcm : Continuous fun θ : ℝ ↦ circleMap 0 ρ θ := continuous_circleMap 0 ρ
    have hsub : ∀ θ, circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 := fun θ ↦
      hcb (hball_sub ρ (mem_ball_self hδ) θ)
    have hec : Continuous e := by fun_prop
    exact Complex.continuous_re.comp <|
      ((Complex.continuous_conj.comp (hec.mul (hhd.continuousOn.comp_continuous hcm hsub))).mul
        (hcm.mul (hhd.continuousOn.comp_continuous hcm hsub))).add
      ((Complex.continuous_conj.comp (hh.continuousOn.comp_continuous hcm hsub)).mul
        ((hec.mul (hhd.continuousOn.comp_continuous hcm hsub)).add
          (hcm.mul (hec.mul (hhdd.continuousOn.comp_continuous hcm hsub)))))
  have hdiff := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := Φ) (F' := Φ') (x₀ := ρ) (a := 0) (b := 2 * π) (s := ball ρ δ)
    (bound := fun _ ↦ 3 * M ^ 2)
    (Metric.ball_mem_nhds ρ hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds ρ hδ) fun t ht ↦
      (hΦ_cont t ht).aestronglyMeasurable)
    ((hΦ_cont ρ (mem_ball_self hδ)).intervalIntegrable 0 (2 * π))
    hΦ'_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ _ t ht ↦ hΦ_bound t ht θ)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ t ht ↦ hΦ_deriv t ht θ)).2
  have hcm_eq : ∀ θ : ℝ, circleMap 0 ρ θ = (ρ : ℂ) * e θ := fun θ ↦ by simp [circleMap, e]
  have hfirst : ∀ θ : ℝ,
      ((starRingEnd ℂ) (e θ * deriv h (circleMap 0 ρ θ)) *
        (circleMap 0 ρ θ * deriv h (circleMap 0 ρ θ))).re =
      ρ * ‖deriv h (circleMap 0 ρ θ)‖ ^ 2 := fun θ ↦ by
    have he_mul : (starRingEnd ℂ) (e θ) * e θ = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      simp
    have hcalc : (starRingEnd ℂ) (e θ * deriv h (circleMap 0 ρ θ)) *
        (circleMap 0 ρ θ * deriv h (circleMap 0 ρ θ)) =
        (ρ : ℂ) * ((starRingEnd ℂ) (deriv h (circleMap 0 ρ θ)) * deriv h (circleMap 0 ρ θ)) := by
      rw [map_mul, hcm_eq θ]
      calc (starRingEnd ℂ) (e θ) * (starRingEnd ℂ) (deriv h ((ρ : ℂ) * e θ)) *
            ((ρ : ℂ) * e θ * deriv h ((ρ : ℂ) * e θ))
          = ((starRingEnd ℂ) (e θ) * e θ) *
            ((ρ : ℂ) * ((starRingEnd ℂ) (deriv h ((ρ : ℂ) * e θ)) *
              deriv h ((ρ : ℂ) * e θ))) := by ring
        _ = (ρ : ℂ) * ((starRingEnd ℂ) (deriv h ((ρ : ℂ) * e θ)) *
              deriv h ((ρ : ℂ) * e θ)) := by rw [he_mul, one_mul]
    rw [hcalc, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  let G : ℝ → ℝ := fun θ ↦
    ((starRingEnd ℂ) (h (circleMap 0 ρ θ)) * (-I * e θ * deriv h (circleMap 0 ρ θ))).re
  have hG_deriv : ∀ θ : ℝ, HasDerivAt G
      (-ρ * ‖deriv h (circleMap 0 ρ θ)‖ ^ 2 +
        ((starRingEnd ℂ) (h (circleMap 0 ρ θ)) *
          (e θ * deriv h (circleMap 0 ρ θ) +
            circleMap 0 ρ θ * (e θ * deriv (deriv h) (circleMap 0 ρ θ)))).re) θ := by
    intro θ
    have hz : circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 := hcb (hball_sub ρ (mem_ball_self hδ) θ)
    have h_e : HasDerivAt e (I * e θ) θ := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * I) (1 * I) θ :=
        (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I
      have h2 := ((Complex.hasDerivAt_exp ((θ : ℂ) * I)).hasFDerivAt.restrictScalars
        ℝ).comp_hasDerivAt θ h1
      exact h2.congr_deriv (by simp [e, mul_comm])
    have h_cm : HasDerivAt (circleMap 0 ρ) (I * circleMap 0 ρ θ) θ :=
      (hasDerivAt_circleMap 0 ρ θ).congr_deriv (mul_comm _ _)
    have h_h : HasDerivAt (fun t ↦ h (circleMap 0 ρ t))
        (deriv h (circleMap 0 ρ θ) * (I * circleMap 0 ρ θ)) θ := by
      have hdh := (hh.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have h1 := (hdh.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ h_cm
      exact h1.congr_deriv (by simp [mul_comm])
    have h_hd : HasDerivAt (fun t ↦ deriv h (circleMap 0 ρ t))
        (deriv (deriv h) (circleMap 0 ρ θ) * (I * circleMap 0 ρ θ)) θ := by
      have hdh := (hhd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have h1 := (hdh.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ h_cm
      exact h1.congr_deriv (by simp [mul_comm])
    have h_conj : HasDerivAt (fun t ↦ (starRingEnd ℂ) (h (circleMap 0 ρ t)))
        ((starRingEnd ℂ) (deriv h (circleMap 0 ρ θ) * (I * circleMap 0 ρ θ))) θ :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt θ h_h
    have h_w : HasDerivAt (fun t ↦ -I * e t * deriv h (circleMap 0 ρ t))
        ((-I * (I * e θ)) * deriv h (circleMap 0 ρ θ) +
          (-I * e θ) * (deriv (deriv h) (circleMap 0 ρ θ) * (I * circleMap 0 ρ θ))) θ :=
      (h_e.const_mul (-I)).mul h_hd
    have h_prod := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (h_conj.mul h_w)
    refine h_prod.congr_deriv ?_
    have he_mul : (starRingEnd ℂ) (e θ) * e θ = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      simp
    have hp1 : ((starRingEnd ℂ) (deriv h (circleMap 0 ρ θ) * (I * circleMap 0 ρ θ)) *
        (-I * e θ * deriv h (circleMap 0 ρ θ))).re = -ρ * ‖deriv h (circleMap 0 ρ θ)‖ ^ 2 := by
      have hcalc : (starRingEnd ℂ) (deriv h (circleMap 0 ρ θ) * (I * circleMap 0 ρ θ)) *
          (-I * e θ * deriv h (circleMap 0 ρ θ)) =
          (-(ρ : ℂ)) * ((starRingEnd ℂ) (deriv h (circleMap 0 ρ θ)) *
            deriv h (circleMap 0 ρ θ)) := by
        rw [hcm_eq θ, map_mul, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
        calc (starRingEnd ℂ) (deriv h ((ρ : ℂ) * e θ)) *
              (-I * ((ρ : ℂ) * (starRingEnd ℂ) (e θ))) *
              (-I * e θ * deriv h ((ρ : ℂ) * e θ))
            = (I * I) * ((starRingEnd ℂ) (e θ) * e θ) *
              ((ρ : ℂ) * ((starRingEnd ℂ) (deriv h ((ρ : ℂ) * e θ)) *
                deriv h ((ρ : ℂ) * e θ))) := by ring
          _ = (-(ρ : ℂ)) * ((starRingEnd ℂ) (deriv h ((ρ : ℂ) * e θ)) *
                deriv h ((ρ : ℂ) * e θ)) := by rw [Complex.I_mul_I, he_mul]; ring
      rw [hcalc, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    have hp2 : (-I * (I * e θ)) * deriv h (circleMap 0 ρ θ) +
        (-I * e θ) * (deriv (deriv h) (circleMap 0 ρ θ) * (I * circleMap 0 ρ θ)) =
        e θ * deriv h (circleMap 0 ρ θ) +
          circleMap 0 ρ θ * (e θ * deriv (deriv h) (circleMap 0 ρ θ)) := by
      have hII : -I * I = (1 : ℂ) := by simp
      calc (-I * (I * e θ)) * deriv h (circleMap 0 ρ θ) +
            (-I * e θ) * (deriv (deriv h) (circleMap 0 ρ θ) * (I * circleMap 0 ρ θ))
          = (-I * I) * (e θ * deriv h (circleMap 0 ρ θ)) +
            (-I * I) * (circleMap 0 ρ θ * (e θ * deriv (deriv h) (circleMap 0 ρ θ))) := by ring
        _ = e θ * deriv h (circleMap 0 ρ θ) +
            circleMap 0 ρ θ * (e θ * deriv (deriv h) (circleMap 0 ρ θ)) := by rw [hII]; ring
    simp only [Complex.reCLM_apply, Complex.add_re]
    rw [hp1, hp2]
  have hG_per : G (2 * π) = G 0 := by
    simp [G, e, circleMap, Complex.exp_two_pi_mul_I]
  have hnorm_cont : Continuous fun θ : ℝ ↦ ‖deriv h (circleMap 0 ρ θ)‖ ^ 2 := by
    have hcm := continuous_circleMap 0 ρ
    have hsub : ∀ θ, circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 := fun θ ↦
      hcb (hball_sub ρ (mem_ball_self hδ) θ)
    exact ((hhd.continuousOn.comp_continuous hcm hsub).norm).pow 2
  have hsec_eq : ∀ θ : ℝ,
      Φ' ρ θ = 2 * ρ * ‖deriv h (circleMap 0 ρ θ)‖ ^ 2 +
        (-ρ * ‖deriv h (circleMap 0 ρ θ)‖ ^ 2 +
          ((starRingEnd ℂ) (h (circleMap 0 ρ θ)) *
            (e θ * deriv h (circleMap 0 ρ θ) +
              circleMap 0 ρ θ * (e θ * deriv (deriv h) (circleMap 0 ρ θ)))).re) := fun θ ↦ by
    simp only [Φ', Complex.add_re, hfirst θ]
    ring
  have hftc : ∫ θ in (0 : ℝ)..(2 * π),
      (-ρ * ‖deriv h (circleMap 0 ρ θ)‖ ^ 2 +
        ((starRingEnd ℂ) (h (circleMap 0 ρ θ)) *
          (e θ * deriv h (circleMap 0 ρ θ) +
            circleMap 0 ρ θ * (e θ * deriv (deriv h) (circleMap 0 ρ θ)))).re) = 0 := by
    have hintG' : IntervalIntegrable (fun θ ↦ -ρ * ‖deriv h (circleMap 0 ρ θ)‖ ^ 2 +
        ((starRingEnd ℂ) (h (circleMap 0 ρ θ)) *
          (e θ * deriv h (circleMap 0 ρ θ) +
            circleMap 0 ρ θ * (e θ * deriv (deriv h) (circleMap 0 ρ θ)))).re) volume 0 (2 * π) := by
      have h_eq : (fun θ ↦ -ρ * ‖deriv h (circleMap 0 ρ θ)‖ ^ 2 +
          ((starRingEnd ℂ) (h (circleMap 0 ρ θ)) *
            (e θ * deriv h (circleMap 0 ρ θ) +
              circleMap 0 ρ θ * (e θ * deriv (deriv h) (circleMap 0 ρ θ)))).re) =
          fun θ ↦ Φ' ρ θ - 2 * ρ * ‖deriv h (circleMap 0 ρ θ)‖ ^ 2 := by
        funext θ; rw [hsec_eq θ]; ring
      rw [h_eq]
      exact hΦ'_cont.intervalIntegrable _ _ |>.sub
        ((hnorm_cont.const_mul (2 * ρ)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hG_deriv θ) hintG', hG_per,
      sub_self]
  refine hdiff.congr_deriv ?_
  change ∫ θ in (0 : ℝ)..(2 * π), Φ' ρ θ =
    2 * ρ * ∫ θ in (0 : ℝ)..(2 * π), ‖deriv h (circleMap 0 ρ θ)‖ ^ 2
  simp_rw [hsec_eq]
  rw [intervalIntegral.integral_add ((hnorm_cont.const_mul (2 * ρ)).intervalIntegrable _ _),
    hftc, add_zero, intervalIntegral.integral_const_mul]
  have h_eq : (fun θ ↦ -ρ * ‖deriv h (circleMap 0 ρ θ)‖ ^ 2 +
      ((starRingEnd ℂ) (h (circleMap 0 ρ θ)) *
        (e θ * deriv h (circleMap 0 ρ θ) +
          circleMap 0 ρ θ * (e θ * deriv (deriv h) (circleMap 0 ρ θ)))).re) =
      fun θ ↦ Φ' ρ θ - 2 * ρ * ‖deriv h (circleMap 0 ρ θ)‖ ^ 2 := by
    funext θ; rw [hsec_eq θ]; ring
  rw [h_eq]
  exact hΦ'_cont.intervalIntegrable _ _ |>.sub
    ((hnorm_cont.const_mul (2 * ρ)).intervalIntegrable _ _)

private theorem holoAreaTwice_zero (h : ℂ → ℂ) : holoAreaTwice h 0 = 0 := by
  simp [holoAreaTwice, circleMap]

private theorem holoAreaTwice_ge {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    2 * π * r ^ 2 * ‖deriv h 0‖ ^ 2 ≤ holoAreaTwice h r := by
  have hhd : DifferentiableOn ℂ (deriv h) (ball (0 : ℂ) 1) := hh.deriv isOpen_ball
  let d : ℝ → ℝ := fun ρ ↦ 2 * ρ * ∫ θ in (0 : ℝ)..(2 * π), ‖deriv h (circleMap 0 ρ θ)‖ ^ 2
  have hd_cont : ContinuousOn d (Icc 0 r) := by
    have hcont2 : ContinuousOn (fun p : ℝ × ℝ ↦ ‖deriv h (circleMap 0 p.1 p.2)‖ ^ 2)
        (Icc 0 r ×ˢ Icc 0 (2 * π)) := by
      have hcm : Continuous fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2 := by
        simp only [circleMap, zero_add]
        fun_prop
      have hsub : MapsTo (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2) (Icc 0 r ×ˢ Icc 0 (2 * π))
          (ball (0 : ℂ) 1) := by
        rintro ⟨ρ, θ⟩ ⟨⟨hρ0, hρr⟩, _⟩
        simp only [mem_ball_zero_iff, circleMap, zero_add, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_nonneg hρ0]
        exact hρr.trans_lt hr1
      exact ((hhd.continuousOn.comp hcm.continuousOn hsub).norm).pow 2
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont2
    have hint_cont : ContinuousOn
        (fun ρ ↦ ∫ θ in (0 : ℝ)..(2 * π), ‖deriv h (circleMap 0 ρ θ)‖ ^ 2) (Icc 0 r) := by
      intro ρ hρ
      rw [ContinuousWithinAt]
      simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ max 0 B) ?_ ?_ ?_ ?_
      · exact Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
          (hcont2.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
            (fun θ hθ ↦ ⟨ht, Ioc_subset_Icc_self hθ⟩)).aestronglyMeasurable measurableSet_Ioc
      · refine Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        exact (hB (t, θ) ⟨ht, Ioc_subset_Icc_self hθ⟩).trans (le_max_right 0 B)
      · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        exact (hcont2.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
          (fun t ht ↦ ⟨ht, Ioc_subset_Icc_self hθ⟩)) ρ hρ
    exact (continuousOn_const.mul continuousOn_id).mul hint_cont
  have hftc : holoAreaTwice h r = ∫ ρ in (0 : ℝ)..r, d ρ := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := holoAreaTwice h) (f' := d) (a := 0) (b := r)
      (fun ρ hρ ↦ by
        rw [uIcc_of_le hr0.le] at hρ
        exact hasDerivAt_holoAreaTwice hh hρ.1 (hρ.2.trans_lt hr1))
      (hd_cont.intervalIntegrable_of_Icc hr0.le)
    rw [holoAreaTwice_zero, sub_zero] at this
    exact this.symm
  rw [hftc]
  have hlow : ∀ ρ ∈ Ioc 0 r, 4 * π * ‖deriv h 0‖ ^ 2 * ρ ≤ d ρ := by
    intro ρ hρ
    have hρ1 : ρ < 1 := hρ.2.trans_lt hr1
    have hmv := norm_holo_zero_sq_le_integral hhd hρ.1 hρ1
    dsimp [d]
    nlinarith [hρ.1]
  have hlow_int : ∫ ρ in (0 : ℝ)..r, 4 * π * ‖deriv h 0‖ ^ 2 * ρ =
      2 * π * r ^ 2 * ‖deriv h 0‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [← hlow_int]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hr0.le
    ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    (hd_cont.intervalIntegrable_of_Icc hr0.le)
    (fun ρ hρ ↦ hlow ρ ⟨hρ.1, hρ.2.le⟩)

private theorem continuousOn_holoAreaTwice {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) :
    ContinuousOn (holoAreaTwice h) (Ioo 0 1) := fun _ hρ ↦
  (hasDerivAt_holoAreaTwice hh hρ.1.le hρ.2).continuousAt.continuousWithinAt

private theorem tendsto_holoAreaTwice_zero {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) :
    Tendsto (holoAreaTwice h) (𝓝[>] 0) (𝓝 0) := by
  have hc := (hasDerivAt_holoAreaTwice hh le_rfl one_pos).continuousAt.tendsto
  rw [holoAreaTwice_zero] at hc
  exact hc.mono_left nhdsWithin_le_nhds

/-! ### 2. Signed area of `z ↦ z⁻¹ + h z` and Gronwall's Area Theorem -/

private theorem hasDerivAt_inv_add_circleMap {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (circleMap 0 r t)⁻¹ + h (circleMap 0 r t))
      (I * (-(circleMap 0 r θ)⁻¹ + circleMap 0 r θ * deriv h (circleMap 0 r θ))) θ := by
  have hcm := hasDerivAt_circleMap 0 r θ
  have hne : circleMap 0 r θ ≠ 0 := circleMap_zero_ne_zero hr0.ne' θ
  have hmem : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by simp [abs_of_pos hr0, hr1]
  have hinv : HasDerivAt (fun z : ℂ ↦ z⁻¹) (-((circleMap 0 r θ) ^ 2)⁻¹) (circleMap 0 r θ) :=
    hasDerivAt_inv hne
  have hinv_c : HasDerivAt (fun t : ℝ ↦ (circleMap 0 r t)⁻¹)
      (-((circleMap 0 r θ) ^ 2)⁻¹ * (circleMap 0 r θ * I)) θ := by
    have h1 := (hinv.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hcm
    exact h1.congr_deriv (by simp [mul_comm])
  have hh_c : HasDerivAt (fun t : ℝ ↦ h (circleMap 0 r t))
      (deriv h (circleMap 0 r θ) * (circleMap 0 r θ * I)) θ := by
    have hdh := (hh.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
    have h1 := (hdh.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hcm
    exact h1.congr_deriv (by simp [mul_comm])
  refine (hinv_c.add hh_c).congr_deriv ?_
  field_simp [hne]

private theorem signedArea_inv_add {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    TauCeti.signedArea (fun θ ↦ (circleMap 0 r θ)⁻¹ + h (circleMap 0 r θ)) 0 (2 * π) =
      -π / r ^ 2 + holoAreaTwice h r / 2 := by
  have hcm_ne : ∀ θ, circleMap 0 r θ ≠ 0 := fun θ ↦ circleMap_zero_ne_zero hr0.ne' θ
  have hcm_mem : ∀ θ, circleMap 0 r θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    simp [abs_of_pos hr0, hr1]
  rw [TauCeti.signedArea_eq_of_ae_hasDerivAt
    (Filter.Eventually.of_forall fun θ _ ↦ hasDerivAt_inv_add_circleMap hh hr0 hr1 θ)]
  have halg : ∀ u v : ℂ, u.re * (I * v).im - u.im * (I * v).re = ((starRingEnd ℂ) u * v).re :=
    fun u v ↦ by simp
  simp_rw [halg]
  have hexp : ∀ θ : ℝ,
      ((starRingEnd ℂ) ((circleMap 0 r θ)⁻¹ + h (circleMap 0 r θ)) *
        (-(circleMap 0 r θ)⁻¹ + circleMap 0 r θ * deriv h (circleMap 0 r θ))).re =
      -(r ^ 2)⁻¹ +
        (((r ^ 2 : ℝ)⁻¹ : ℂ) * (circleMap 0 r θ *
          (circleMap 0 r θ * deriv h (circleMap 0 r θ)))).re -
        (((r ^ 2 : ℝ)⁻¹ : ℂ) * (circleMap 0 r θ * h (circleMap 0 r θ))).re +
        ((starRingEnd ℂ) (h (circleMap 0 r θ)) *
          (circleMap 0 r θ * deriv h (circleMap 0 r θ))).re := by
    intro θ
    set z := circleMap 0 r θ
    have hz_ne : z ≠ 0 := hcm_ne θ
    have hz_norm : ‖z‖ = r := by
      simp [z, circleMap, abs_of_pos hr0]
    have hconj_inv : (starRingEnd ℂ) z⁻¹ = ((r ^ 2 : ℝ)⁻¹ : ℂ) * z := by
      have hzz : z * (starRingEnd ℂ) z = ((r ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]
      have hr2 : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hr0).ne'
      rw [map_inv₀]
      apply mul_left_cancel₀ (show (starRingEnd ℂ) z ≠ 0 by simp [hz_ne])
      calc (starRingEnd ℂ) z * ((starRingEnd ℂ) z)⁻¹ = 1 :=
            mul_inv_cancel₀ (by simp [hz_ne])
        _ = ((r ^ 2 : ℝ) : ℂ)⁻¹ * ((r ^ 2 : ℝ) : ℂ) := (inv_mul_cancel₀ hr2).symm
        _ = ((r ^ 2 : ℝ)⁻¹ : ℂ) * (z * (starRingEnd ℂ) z) := by rw [hzz]
        _ = (starRingEnd ℂ) z * (((r ^ 2 : ℝ)⁻¹ : ℂ) * z) := by ring
    have h1 : ((starRingEnd ℂ) z⁻¹ * (-z⁻¹)).re = -(r ^ 2)⁻¹ := by
      have hmul : (starRingEnd ℂ) z⁻¹ * (-z⁻¹) = -(((r ^ 2 : ℝ)⁻¹ : ℂ)) := by
        rw [hconj_inv]
        have : ((r ^ 2 : ℝ)⁻¹ : ℂ) * z * (-z⁻¹) = -((r ^ 2 : ℝ)⁻¹ : ℂ) * (z * z⁻¹) := by ring
        rw [this, mul_inv_cancel₀ hz_ne, mul_one]
      rw [hmul, Complex.neg_re, ← Complex.ofReal_inv, Complex.ofReal_re]
    have h2 : ((starRingEnd ℂ) z⁻¹ * (z * deriv h z)).re =
        (((r ^ 2 : ℝ)⁻¹ : ℂ) * (z * (z * deriv h z))).re := by
      rw [hconj_inv]; ring_nf
    have h3 : ((starRingEnd ℂ) (h z) * (-z⁻¹)).re =
        -(((r ^ 2 : ℝ)⁻¹ : ℂ) * (z * h z)).re := by
      have hconj_re : ∀ w : ℂ, ((starRingEnd ℂ) w).re = w.re := fun w ↦ by simp
      rw [← hconj_re ((starRingEnd ℂ) (h z) * (-z⁻¹)), map_mul, map_neg,
        RingHomCompTriple.comp_apply, RingHom.id_apply, hconj_inv]
      have : h z * -(((r ^ 2 : ℝ)⁻¹ : ℂ) * z) = -(((r ^ 2 : ℝ)⁻¹ : ℂ) * (z * h z)) := by ring
      rw [this, Complex.neg_re]
    rw [map_add, add_mul, mul_add, mul_add]
    simp only [Complex.add_re]
    rw [h1, h2, h3]
    ring
  simp_rw [hexp]
  have hhd : DifferentiableOn ℂ (deriv h) (ball (0 : ℂ) 1) := hh.deriv isOpen_ball
  have hcm_cont : Continuous fun θ : ℝ ↦ circleMap 0 r θ := continuous_circleMap 0 r
  have hh_cont : Continuous fun θ : ℝ ↦ h (circleMap 0 r θ) :=
    hh.continuousOn.comp_continuous hcm_cont hcm_mem
  have hhd_cont : Continuous fun θ : ℝ ↦ deriv h (circleMap 0 r θ) :=
    hhd.continuousOn.comp_continuous hcm_cont hcm_mem
  have hint_t2 : IntervalIntegrable (fun θ ↦
      (((r ^ 2 : ℝ)⁻¹ : ℂ) * (circleMap 0 r θ *
        (circleMap 0 r θ * deriv h (circleMap 0 r θ)))).re) volume 0 (2 * π) :=
    (Complex.continuous_re.comp
      (continuous_const.mul (hcm_cont.mul (hcm_cont.mul hhd_cont)))).intervalIntegrable _ _
  have hint_t3 : IntervalIntegrable (fun θ ↦
      (((r ^ 2 : ℝ)⁻¹ : ℂ) * (circleMap 0 r θ * h (circleMap 0 r θ))).re) volume 0 (2 * π) :=
    (Complex.continuous_re.comp
      (continuous_const.mul (hcm_cont.mul hh_cont))).intervalIntegrable _ _
  have hint_t4 : IntervalIntegrable (fun θ ↦
      ((starRingEnd ℂ) (h (circleMap 0 r θ)) * (circleMap 0 r θ * deriv h (circleMap 0 r θ))).re)
      volume 0 (2 * π) :=
    (Complex.continuous_re.comp ((Complex.continuous_conj.comp hh_cont).mul
      (hcm_cont.mul hhd_cont))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((intervalIntegrable_const.add hint_t2).sub hint_t3) hint_t4,
    intervalIntegral.integral_sub (intervalIntegrable_const.add hint_t2) hint_t3,
    intervalIntegral.integral_add intervalIntegrable_const hint_t2]
  have hz2 : ∫ θ in (0 : ℝ)..(2 * π),
      (((r ^ 2 : ℝ)⁻¹ : ℂ) * (circleMap 0 r θ *
        (circleMap 0 r θ * deriv h (circleMap 0 r θ)))).re = 0 := by
    have h_eq : ∫ θ in (0 : ℝ)..(2 * π),
        (((r ^ 2 : ℝ)⁻¹ : ℂ) * (circleMap 0 r θ *
          (circleMap 0 r θ * deriv h (circleMap 0 r θ)))).re =
        (((r ^ 2 : ℝ)⁻¹ : ℂ) * ∫ θ in (0 : ℝ)..(2 * π),
          circleMap 0 r θ * (circleMap 0 r θ * deriv h (circleMap 0 r θ))).re := by
      have hc : IntervalIntegrable (fun θ ↦
          ((r ^ 2 : ℝ)⁻¹ : ℂ) * (circleMap 0 r θ *
            (circleMap 0 r θ * deriv h (circleMap 0 r θ)))) volume 0 (2 * π) :=
        (continuous_const.mul (hcm_cont.mul (hcm_cont.mul hhd_cont))).intervalIntegrable _ _
      rw [← intervalIntegral.integral_const_mul]
      exact Complex.reCLM.intervalIntegral_comp_comm hc
    rw [h_eq, integral_circleMap_mul_eq_zero (F := fun z ↦ z * deriv h z)
      (differentiableOn_id.mul hhd) hr0 hr1, mul_zero, Complex.zero_re]
  have hz3 : ∫ θ in (0 : ℝ)..(2 * π),
      (((r ^ 2 : ℝ)⁻¹ : ℂ) * (circleMap 0 r θ * h (circleMap 0 r θ))).re = 0 := by
    have h_eq : ∫ θ in (0 : ℝ)..(2 * π),
        (((r ^ 2 : ℝ)⁻¹ : ℂ) * (circleMap 0 r θ * h (circleMap 0 r θ))).re =
        (((r ^ 2 : ℝ)⁻¹ : ℂ) * ∫ θ in (0 : ℝ)..(2 * π),
          circleMap 0 r θ * h (circleMap 0 r θ)).re := by
      have hc : IntervalIntegrable (fun θ ↦
          ((r ^ 2 : ℝ)⁻¹ : ℂ) * (circleMap 0 r θ * h (circleMap 0 r θ))) volume 0 (2 * π) :=
        (continuous_const.mul (hcm_cont.mul hh_cont)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_const_mul]
      exact Complex.reCLM.intervalIntegral_comp_comm hc
    rw [h_eq, integral_circleMap_mul_eq_zero hh hr0 hr1, mul_zero, Complex.zero_re]
  rw [hz2, hz3, add_zero, sub_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  change (2 * π * -(r ^ 2)⁻¹ + holoAreaTwice h r) / 2 = -π / r ^ 2 + holoAreaTwice h r / 2
  field_simp [hr0.ne']

/-- **Gronwall's Area Theorem (leading coefficient bound).** If `h` is holomorphic on the unit disc
and `z ↦ z⁻¹ + h z` is injective on the punctured unit disc, then `‖deriv h 0‖ ≤ 1`. -/
theorem norm_deriv_zero_le_one_of_injOn_inv_add {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hinj : InjOn (fun z ↦ z⁻¹ + h z) (ball (0 : ℂ) 1 \ {0})) :
    ‖deriv h 0‖ ≤ 1 := by
  let S : ℝ → ℝ := fun r ↦ -π / r ^ 2 + holoAreaTwice h r / 2
  have hS_ne : ∀ r ∈ Ioo (0 : ℝ) 1, S r ≠ 0 := by
    intro r hr
    let γ : ℝ → ℂ := fun θ ↦ (circleMap 0 r θ)⁻¹ + h (circleMap 0 r θ)
    have hcm_ne : ∀ θ, circleMap 0 r θ ≠ 0 := fun θ ↦ circleMap_zero_ne_zero hr.1.ne' θ
    have hcm_mem : ∀ θ, circleMap 0 r θ ∈ ball (0 : ℂ) 1 \ {0} := fun θ ↦ by
      refine ⟨?_, hcm_ne θ⟩
      simp [abs_of_pos hr.1, hr.2]
    let γ' : ℝ → ℂ := fun θ ↦
      I * (-(circleMap 0 r θ)⁻¹ + circleMap 0 r θ * deriv h (circleMap 0 r θ))
    have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (γ' θ) θ := hasDerivAt_inv_add_circleMap hh hr.1 hr.2
    have hhd : DifferentiableOn ℂ (deriv h) (ball (0 : ℂ) 1) := hh.deriv isOpen_ball
    have hγ'_cont : Continuous γ' := by
      have hcm := continuous_circleMap 0 r
      exact continuous_const.mul ((hcm.inv₀ hcm_ne).neg.add
        (hcm.mul (hhd.continuousOn.comp_continuous hcm fun θ ↦ (hcm_mem θ).1)))
    obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hγ'_cont.continuousOn
    have hγ_lip : LipschitzOnWith (Real.toNNReal (max 0 C)) γ (uIcc 0 (2 * π)) := by
      rw [uIcc_of_le Real.two_pi_pos.le]
      exact Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (convex_Icc (0 : ℝ) (2 * π))
        (fun θ _ ↦ (hγ_deriv θ).hasDerivWithinAt)
        (fun θ hθ ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_left 0 C)]
          exact (hC θ (by rwa [uIcc_of_le Real.two_pi_pos.le])).trans (le_max_right 0 C))
    have hγ_ac : AbsolutelyContinuousOnInterval γ 0 (2 * π) :=
      hγ_lip.absolutelyContinuousOnInterval
    have hclosed : γ 0 = γ (2 * π) := by
      simp [γ, circleMap, Complex.exp_two_pi_mul_I]
    have hγ_inj : InjOn γ (Ico 0 (2 * π)) := by
      intro θ₁ hθ₁ θ₂ hθ₂ heq
      have hcm_eq : circleMap 0 r θ₁ = circleMap 0 r θ₂ :=
        hinj (hcm_mem θ₁) (hcm_mem θ₂) heq
      have hexp_eq : Complex.exp (θ₁ * I) = Complex.exp (θ₂ * I) := by
        simp only [circleMap, zero_add] at hcm_eq
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.1.ne') hcm_eq
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
      obtain ⟨k, hk⟩ := hexp_eq
      have hre : θ₁ = θ₂ + k * (2 * π) := by
        have := congrArg Complex.im hk
        simp at this
        linarith
      have hk0 : k = 0 := by
        by_contra hkne
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          nlinarith [hθ₁.1, hθ₂.2, Real.pi_pos]
        · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
          nlinarith [hθ₁.2, hθ₂.1, Real.pi_pos]
      simpa [hk0] using hre
    have hab : (0 : ℝ) < 2 * π := by positivity
    have habs := hγ_ac.abs_signedArea_eq_volume_real hab hclosed hγ_inj
    rw [signedArea_inv_add hh hr.1 hr.2] at habs
    have hne : (TauCeti.filledHull (γ '' uIcc 0 (2 * π)) \ (γ '' uIcc 0 (2 * π))).Nonempty := by
      rcases hγ_ac.jordanSign_eq_one_or_neg_one hab hclosed hγ_inj with h1 | h2
      · exact (TauCeti.Contour.jordanSign_eq_one_iff.mp h1).1
      · exact (TauCeti.Contour.jordanSign_eq_neg_one_iff.mp h2).1
    have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun θ ↦
      (hγ_deriv θ).continuousAt
    have hK : IsCompact (γ '' uIcc 0 (2 * π)) := isCompact_uIcc.image hγ_cont
    have hopen : IsOpen (TauCeti.filledHull (γ '' uIcc 0 (2 * π)) \ (γ '' uIcc 0 (2 * π))) :=
      hK.isClosed.isOpen_filledHull_sdiff
    have hbdd : Bornology.IsBounded
        (TauCeti.filledHull (γ '' uIcc 0 (2 * π)) \ (γ '' uIcc 0 (2 * π))) :=
      (TauCeti.isBounded_filledHull.mpr hK.isBounded).subset sdiff_subset
    have hpos : 0 < volume.real
        (TauCeti.filledHull (γ '' uIcc 0 (2 * π)) \ (γ '' uIcc 0 (2 * π))) :=
      ENNReal.toReal_pos (hopen.measure_pos volume hne).ne' hbdd.measure_lt_top.ne
    intro h0
    have h0' : -π / r ^ 2 + holoAreaTwice h r / 2 = 0 := h0
    rw [h0', abs_zero] at habs
    linarith
  have hS_small : ∃ r₀ ∈ Ioo (0 : ℝ) 1, S r₀ < 0 := by
    have ht := tendsto_holoAreaTwice_zero hh
    rw [Metric.tendsto_nhdsWithin_nhds] at ht
    obtain ⟨δ, hδ, hlt⟩ := ht 1 one_pos
    set r₀ : ℝ := min (δ / 2) (min (1 / 2) (Real.sqrt π / 2))
    have hsqrt : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
    have hr₀0 : 0 < r₀ := lt_min (by linarith) (lt_min (by norm_num) (by linarith))
    have hr₀1 : r₀ < 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
    have hr₀δ : r₀ < δ := (min_le_left _ _).trans_lt (by linarith)
    have hr₀_pi : r₀ ≤ Real.sqrt π / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hdist : dist r₀ 0 < δ := by
      simpa [Real.dist_eq, abs_of_pos hr₀0] using hr₀δ
    have ha : |holoAreaTwice h r₀| < 1 := by
      simpa [Real.dist_eq] using hlt hr₀0 hdist
    have hle : holoAreaTwice h r₀ < 1 := (le_abs_self _).trans_lt ha
    have hsq : r₀ ^ 2 ≤ π / 4 := by
      have h1 : r₀ ^ 2 ≤ (Real.sqrt π / 2) ^ 2 := sq_le_sq' (by linarith) hr₀_pi
      rwa [div_pow, Real.sq_sqrt Real.pi_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
    have hdiv : 4 ≤ π / r₀ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hr₀0)]
      linarith
    refine ⟨r₀, ⟨hr₀0, hr₀1⟩, ?_⟩
    change -π / r₀ ^ 2 + holoAreaTwice h r₀ / 2 < 0
    rw [neg_div]
    linarith
  have hS_neg : ∀ r ∈ Ioo (0 : ℝ) 1, S r < 0 := by
    obtain ⟨r₀, hr₀, hSr₀⟩ := hS_small
    intro r hr
    by_contra hge
    push Not at hge
    have hcont : ContinuousOn S (Ioo 0 1) := by
      have h1 : ContinuousOn (fun x : ℝ ↦ -π / x ^ 2) (Ioo 0 1) :=
        continuousOn_const.div (continuousOn_id.pow 2) fun x hx ↦ pow_ne_zero 2 hx.1.ne'
      exact h1.add ((continuousOn_holoAreaTwice hh).div_const 2)
    have h0_mem : (0 : ℝ) ∈ S '' Ioo 0 1 := by
      rcases le_total r₀ r with hle | hle
      · have hsub : Icc r₀ r ⊆ Ioo 0 1 := fun x hx ↦ ⟨hr₀.1.trans_le hx.1, hx.2.trans_lt hr.2⟩
        obtain ⟨c, hc, hSc⟩ := intermediate_value_Icc hle (hcont.mono hsub) ⟨hSr₀.le, hge⟩
        exact ⟨c, hsub hc, hSc⟩
      · have hsub : Icc r r₀ ⊆ Ioo 0 1 := fun x hx ↦ ⟨hr.1.trans_le hx.1, hx.2.trans_lt hr₀.2⟩
        obtain ⟨c, hc, hSc⟩ := intermediate_value_Icc' hle (hcont.mono hsub) ⟨hSr₀.le, hge⟩
        exact ⟨c, hsub hc, hSc⟩
    obtain ⟨c, hc, hSc⟩ := h0_mem
    exact hS_ne c hc hSc
  have hbound : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ 4 * ‖deriv h 0‖ ^ 2 ≤ 1 := by
    intro r hr
    have hneg : -π / r ^ 2 + holoAreaTwice h r / 2 < 0 := hS_neg r hr
    have hge := holoAreaTwice_ge hh hr.1 hr.2
    rw [neg_div] at hneg
    have h1 : π * r ^ 2 * ‖deriv h 0‖ ^ 2 < π / r ^ 2 := by linarith
    have h2 : r ^ 2 * (π * r ^ 2 * ‖deriv h 0‖ ^ 2) < π := by
      rwa [lt_div_iff₀ (sq_pos_of_pos hr.1), mul_comm] at h1
    have h3 : π * (r ^ 4 * ‖deriv h 0‖ ^ 2) < π * 1 := by linarith
    exact (lt_of_mul_lt_mul_left h3 Real.pi_pos.le).le
  have hsq : ‖deriv h 0‖ ^ 2 ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hlim : Tendsto (fun r : ℝ ↦ r ^ 4 * ‖deriv h 0‖ ^ 2) (𝓝[<] 1)
        (𝓝 (1 ^ 4 * ‖deriv h 0‖ ^ 2)) :=
      ((continuous_pow 4).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simp only [one_pow, one_mul] at hlim
    have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ^ 4 * ‖deriv h 0‖ ^ 2 ≤ 1 := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
      exact hbound r hr
    exact not_le_of_gt hgt (le_of_tendsto hlim hev)
  nlinarith [norm_nonneg (deriv h 0)]

/-! ### 3. Bieberbach's `|a₂| ≤ 2` and the Koebe 1/4 Theorem -/

/-- **Bieberbach's second-coefficient bound.** If `f` is holomorphic and injective on the unit disc
with `f 0 = 0` and `deriv f 0 = 1`, then `‖deriv (dslope f 0) 0‖ ≤ 2`. -/
theorem norm_deriv_dslope_zero_le_two {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hinj : InjOn f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1) :
    ‖deriv (dslope f 0) 0‖ ≤ 2 := by
  let u : ℂ → ℂ := dslope f 0
  have hu_diff : DifferentiableOn ℂ u (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hf
  have hu0 : u 0 = 1 := by simp [u, dslope_same, hf'0]
  have hu_ne : (0 : ℂ) ∉ u '' ball (0 : ℂ) 1 := by
    rintro ⟨z, hz, huz⟩
    by_cases hz0 : z = 0
    · subst hz0; simp [hu0] at huz
    · have hfz : f z = 0 := by
        have h1 := sub_smul_dslope f 0 z
        rw [sub_zero, hf0, sub_zero, smul_eq_mul] at h1
        change z * u z = f z at h1
        rw [← h1, huz, mul_zero]
      exact hz0 (hinj hz (mem_ball_self one_pos) (hfz.trans hf0.symm))
  have hsqrt : HasHolomorphicSquareRoots (ball (0 : ℂ) 1) :=
    IsSimplyConnected.hasHolomorphicSquareRoots
      (@SimplyConnectedSpace.ofContractible _ _ (contractibleSpace_ball one_pos)) isOpen_ball
  obtain ⟨v₀, hv₀_diff, hv₀_sq⟩ := hsqrt.exists_differentiableOn_sq_eq hu_diff hu_ne
  have hv₀_0 : v₀ 0 = 1 ∨ v₀ 0 = -1 := by
    have h1 : v₀ 0 ^ 2 = 1 := (hv₀_sq (mem_ball_self one_pos)).trans hu0
    exact sq_eq_one_iff.mp h1
  obtain ⟨v, hv_diff, hv_sq, hv0⟩ : ∃ v : ℂ → ℂ, DifferentiableOn ℂ v (ball (0 : ℂ) 1) ∧
      EqOn (fun z ↦ v z ^ 2) u (ball (0 : ℂ) 1) ∧ v 0 = 1 := by
    rcases hv₀_0 with h1 | h1
    · exact ⟨v₀, hv₀_diff, hv₀_sq, h1⟩
    · exact ⟨fun z ↦ -v₀ z, hv₀_diff.neg, fun z hz ↦ by simpa using hv₀_sq hz, by simp [h1]⟩
  have hv_ne : ∀ z ∈ ball (0 : ℂ) 1, v z ≠ 0 := fun z hz h0 ↦ by
    have hsq : v z ^ 2 = u z := hv_sq hz
    rw [h0, zero_pow two_ne_zero] at hsq
    exact hu_ne ⟨z, hz, hsq.symm⟩
  let h : ℂ → ℂ := fun z ↦ -(z * dslope v 0 (z ^ 2)) / v (z ^ 2)
  have hsq_maps : MapsTo (fun z : ℂ ↦ z ^ 2) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz two_ne_zero
  have hdv_diff : DifferentiableOn ℂ (dslope v 0) (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hv_diff
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := by
    refine ((differentiableOn_id.mul (hdv_diff.comp (differentiableOn_id.pow 2) hsq_maps)).neg).div
      (hv_diff.comp (differentiableOn_id.pow 2) hsq_maps) (fun z hz ↦ hv_ne _ (hsq_maps hz))
  have hg_eq : ∀ z ∈ ball (0 : ℂ) 1 \ ({0} : Set ℂ),
      z⁻¹ + h z = (z * v (z ^ 2))⁻¹ := by
    intro z ⟨hz, hz0⟩
    have hz0' : z ≠ 0 := hz0
    have hvz : v (z ^ 2) ≠ 0 := hv_ne _ (hsq_maps hz)
    have hds : z ^ 2 * dslope v 0 (z ^ 2) = v (z ^ 2) - 1 := by
      have h1 := sub_smul_dslope v 0 (z ^ 2)
      rwa [sub_zero, hv0, smul_eq_mul] at h1
    dsimp [h]
    field_simp [hz0', hvz]
    linear_combination -hds
  have hg_inj : InjOn (fun z ↦ z⁻¹ + h z) (ball (0 : ℂ) 1 \ {0}) := by
    intro z₁ hz₁ z₂ hz₂ heq
    dsimp only at heq
    rw [hg_eq z₁ hz₁, hg_eq z₂ hz₂, inv_inj] at heq
    have hsq_eq : f (z₁ ^ 2) = f (z₂ ^ 2) := by
      have h1 : f (z₁ ^ 2) = (z₁ * v (z₁ ^ 2)) ^ 2 := by
        have hds := sub_smul_dslope f 0 (z₁ ^ 2)
        rw [sub_zero, hf0, sub_zero, smul_eq_mul] at hds
        change z₁ ^ 2 * u (z₁ ^ 2) = f (z₁ ^ 2) at hds
        rw [← hds, ← hv_sq (hsq_maps hz₁.1)]
        ring
      have h2 : f (z₂ ^ 2) = (z₂ * v (z₂ ^ 2)) ^ 2 := by
        have hds := sub_smul_dslope f 0 (z₂ ^ 2)
        rw [sub_zero, hf0, sub_zero, smul_eq_mul] at hds
        change z₂ ^ 2 * u (z₂ ^ 2) = f (z₂ ^ 2) at hds
        rw [← hds, ← hv_sq (hsq_maps hz₂.1)]
        ring
      rw [h1, h2, heq]
    have hz_sq : z₁ ^ 2 = z₂ ^ 2 := hinj (hsq_maps hz₁.1) (hsq_maps hz₂.1) hsq_eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz_sq with rfl | hneg
    · rfl
    · exfalso
      rw [hneg, neg_sq] at heq
      have h0 : (2 : ℂ) * (z₂ * v (z₂ ^ 2)) = 0 := by linear_combination -heq
      have hv2 : v (z₂ ^ 2) ≠ 0 := hv_ne _ (hsq_maps hz₂.1)
      have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
      have hprod : z₂ * v (z₂ ^ 2) = 0 := (mul_eq_zero.mp h0).resolve_left h2ne
      exact hz₂.2 ((mul_eq_zero.mp hprod).resolve_right hv2)
  have hgron : ‖deriv h 0‖ ≤ 1 := norm_deriv_zero_le_one_of_injOn_inv_add hh_diff hg_inj
  have hh'_0 : deriv h 0 = -deriv v 0 := by
    let ψ : ℂ → ℂ := fun z ↦ -(dslope v 0 (z ^ 2)) / v (z ^ 2)
    have hψ_diff : DifferentiableAt ℂ ψ 0 := by
      have hsqd : DifferentiableAt ℂ (fun z : ℂ ↦ z ^ 2) (0 : ℂ) :=
        (differentiableAt_id).pow 2
      have h0ball : ((0 : ℂ) ^ 2) ∈ ball (0 : ℂ) 1 := by simp
      have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ dslope v 0 (z ^ 2)) 0 :=
        DifferentiableAt.comp (0 : ℂ) (hdv_diff.differentiableAt (isOpen_ball.mem_nhds h0ball)) hsqd
      have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ v (z ^ 2)) 0 :=
        DifferentiableAt.comp (0 : ℂ) (hv_diff.differentiableAt (isOpen_ball.mem_nhds h0ball)) hsqd
      exact hd1.neg.div hd2 (by simp [hv0])
    have hh_eq : h = fun z ↦ z * ψ z := by funext z; dsimp [h, ψ]; ring
    have hd : HasDerivAt (fun z ↦ z * ψ z) (1 * ψ 0 + 0 * deriv ψ 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul hψ_diff.hasDerivAt
    rw [hh_eq, hd.deriv]
    simp [ψ, hv0, dslope_same]
  have hu'_0 : deriv u 0 = 2 * deriv v 0 := by
    have hev : (fun z ↦ v z ^ 2) =ᶠ[𝓝 0] u :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hv_sq
    rw [← hev.deriv_eq]
    have hv0_d : DifferentiableAt ℂ v 0 :=
      hv_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hsqd : HasDerivAt (fun z ↦ v z ^ 2) (2 * v 0 ^ (2 - 1) * deriv v 0) 0 :=
      hv0_d.hasDerivAt.pow 2
    rw [hsqd.deriv, hv0]
    ring
  rw [show deriv (dslope f 0) 0 = deriv u 0 from rfl, hu'_0, norm_mul,
    show ‖(2 : ℂ)‖ = 2 by norm_num]
  rw [hh'_0, norm_neg] at hgron
  linarith

/-- **Koebe 1/4 Theorem (normalized).** If `f` is holomorphic and injective on the unit disc with
`f 0 = 0` and `deriv f 0 = 1`, and `w ∉ f '' ball 0 1`, then `1 / 4 ≤ ‖w‖`. -/
theorem quarter_le_norm_of_notMem_image {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hinj : InjOn f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1) {w : ℂ} (hw : w ∉ f '' ball (0 : ℂ) 1) :
    (1 / 4 : ℝ) ≤ ‖w‖ := by
  have hw0 : w ≠ 0 := fun h ↦ hw ⟨0, mem_ball_self one_pos, by rw [hf0, h]⟩
  have hsub_ne : ∀ z ∈ ball (0 : ℂ) 1, w - f z ≠ 0 := fun z hz h0 ↦
    hw ⟨z, hz, (sub_eq_zero.mp h0).symm⟩
  let F : ℂ → ℂ := fun z ↦ w * f z / (w - f z)
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
    (hf.const_mul w).div (differentiableOn_const w |>.sub hf) hsub_ne
  have hF_inj : InjOn F (ball (0 : ℂ) 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 := hsub_ne z₁ hz₁
    have h2 := hsub_ne z₂ hz₂
    dsimp [F] at heq
    rw [div_eq_div_iff h1 h2] at heq
    have hmul : w ^ 2 * f z₁ = w ^ 2 * f z₂ := by linear_combination heq
    exact hinj hz₁ hz₂ (mul_left_cancel₀ (pow_ne_zero 2 hw0) hmul)
  have hF0 : F 0 = 0 := by simp [F, hf0]
  have hf0_d : DifferentiableAt ℂ f 0 :=
    hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hF'0 : deriv F 0 = 1 := by
    have hd1 : HasDerivAt (fun z ↦ w * f z) (w * 1) 0 :=
      (hf0_d.hasDerivAt.const_mul w).congr_deriv (by rw [hf'0])
    have hd2 : HasDerivAt (fun z ↦ w - f z) (0 - 1) 0 :=
      ((hasDerivAt_const (0 : ℂ) w).sub hf0_d.hasDerivAt).congr_deriv (by rw [hf'0])
    have hd : HasDerivAt F ((w * 1 * (w - f 0) - w * f 0 * (0 - 1)) / (w - f 0) ^ 2) 0 :=
      hd1.div hd2 (by simpa [hf0] using hw0)
    rw [hd.deriv]
    simp [hf0]
    field_simp [hw0]
  have hb1 : ‖deriv (dslope f 0) 0‖ ≤ 2 := norm_deriv_dslope_zero_le_two hf hinj hf0 hf'0
  have hb2 : ‖deriv (dslope F 0) 0‖ ≤ 2 := norm_deriv_dslope_zero_le_two hF_diff hF_inj hF0 hF'0
  have hds_eq : EqOn (dslope F 0) (fun z ↦ w * dslope f 0 z / (w - f z)) (ball (0 : ℂ) 1) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      simp [dslope_same, hF'0, hf'0, hf0, div_self hw0]
    · simp only [dslope_of_ne _ hz0, slope_def_field, hF0, hf0, sub_zero]
      dsimp [F]
      ring
  have hds_deriv : deriv (dslope F 0) 0 = deriv (dslope f 0) 0 + w⁻¹ := by
    have hev : dslope F 0 =ᶠ[𝓝 0] fun z ↦ w * dslope f 0 z / (w - f z) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hds_eq
    rw [hev.deriv_eq]
    have hdu : DifferentiableAt ℂ (dslope f 0) 0 :=
      ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
        hf).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hd1 : HasDerivAt (fun z ↦ w * dslope f 0 z) (w * deriv (dslope f 0) 0) 0 :=
      hdu.hasDerivAt.const_mul w
    have hd2 : HasDerivAt (fun z ↦ w - f z) (0 - 1) 0 :=
      ((hasDerivAt_const (0 : ℂ) w).sub hf0_d.hasDerivAt).congr_deriv (by rw [hf'0])
    have hd : HasDerivAt (fun z ↦ w * dslope f 0 z / (w - f z))
        ((w * deriv (dslope f 0) 0 * (w - f 0) - w * dslope f 0 0 * (0 - 1)) / (w - f 0) ^ 2) 0 :=
      hd1.div hd2 (by simpa [hf0] using hw0)
    rw [hd.deriv]
    simp only [dslope_same, hf'0, hf0, sub_zero, mul_one, zero_sub]
    field_simp [hw0]
    ring
  rw [hds_deriv] at hb2
  have hinv_le : ‖w⁻¹‖ ≤ 4 := by
    calc ‖w⁻¹‖ = ‖(deriv (dslope f 0) 0 + w⁻¹) - deriv (dslope f 0) 0‖ := by ring_nf
      _ ≤ ‖deriv (dslope f 0) 0 + w⁻¹‖ + ‖deriv (dslope f 0) 0‖ := norm_sub_le _ _
      _ ≤ 2 + 2 := add_le_add hb2 hb1
      _ = 4 := by norm_num
  rw [norm_inv] at hinv_le
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  rw [inv_le_iff_one_le_mul₀ hpos] at hinv_le
  linarith

/-- **Koebe 1/4 Theorem (unnormalized disc inclusion).** Every univalent holomorphic map `f` on the
unit disc covers the open disc of radius `‖deriv f 0‖ / 4` centered at `f 0`. -/
theorem ball_subset_image_of_injOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hinj : InjOn f (ball (0 : ℂ) 1)) :
    ball (f 0) (‖deriv f 0‖ / 4) ⊆ f '' ball (0 : ℂ) 1 := by
  intro w hw
  by_contra hnot
  by_cases hder : deriv f 0 = 0
  · rw [hder, norm_zero, zero_div] at hw
    exact absurd (mem_ball.mp hw) (not_lt_of_ge dist_nonneg)
  let g : ℂ → ℂ := fun z ↦ (f z - f 0) / deriv f 0
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    (hf.sub (differentiableOn_const (f 0))).div_const (deriv f 0)
  have hg_inj : InjOn g (ball (0 : ℂ) 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    dsimp [g] at heq
    have h1 := (div_left_inj₀ hder).mp heq
    exact hinj hz₁ hz₂ (sub_left_inj.mp h1)
  have hg0 : g 0 = 0 := by simp [g]
  have hf0_d : DifferentiableAt ℂ f 0 :=
    hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hg'0 : deriv g 0 = 1 := by
    have hd : HasDerivAt g ((deriv f 0 - 0) / deriv f 0) 0 :=
      (hf0_d.hasDerivAt.sub (hasDerivAt_const (0 : ℂ) (f 0))).div_const (deriv f 0)
    rw [hd.deriv, sub_zero, div_self hder]
  have hnot' : (w - f 0) / deriv f 0 ∉ g '' ball (0 : ℂ) 1 := by
    rintro ⟨z, hz, hgz⟩
    dsimp [g] at hgz
    have h1 := (div_left_inj₀ hder).mp hgz
    exact hnot ⟨z, hz, sub_left_inj.mp h1⟩
  have hq := quarter_le_norm_of_notMem_image hg_diff hg_inj hg0 hg'0 hnot'
  rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hder)] at hq
  rw [mem_ball, dist_eq_norm] at hw
  linarith

/-- **Koebe 1/4 derivative bound.** If `f` is holomorphic and injective on the unit disc and omits
a value `b`, then `‖deriv f 0‖ ≤ 4 * ‖b - f 0‖`. -/
theorem norm_deriv_le_four_mul_dist_of_notMem {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hinj : InjOn f (ball (0 : ℂ) 1))
    {b : ℂ} (hb : b ∉ f '' ball (0 : ℂ) 1) :
    ‖deriv f 0‖ ≤ 4 * ‖b - f 0‖ := by
  by_contra hgt
  push Not at hgt
  have hmem : b ∈ ball (f 0) (‖deriv f 0‖ / 4) := by
    rw [mem_ball, dist_eq_norm]
    linarith
  exact hb (ball_subset_image_of_injOn hf hinj hmem)

end TauCeti.RiemannSurface
