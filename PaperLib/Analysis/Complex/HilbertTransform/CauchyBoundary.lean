module

public import TauCeti.Analysis.Complex.Pompeiu.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Unit-Disc Boundary Cauchy Formulas and Planar `∂̄`-Inversion for Decaying Data

This module develops two complex-analytic integral tools:

1. **Unit-disc radial extension and interior/exterior Cauchy integral formulas**: continuous
   extension to the closed unit disc from uniform radial convergence on the unit circle, together
   with the interior and exterior angular Cauchy integral identities.
2. **Non-compact-support planar `∂̄`-inversion**:
   `TauCeti.conjWirtingerDeriv (TauCeti.cauchyTransform h) s 1 = h s` for `C¹` functions
   `h : ℂ → ℂ` decaying like `(1 + ‖z‖ ^ 3)⁻¹`.

## Main declarations

* `Complex.continuousOn_closedBall_of_tendstoUniformlyOn_sphere`
* `Complex.unitDisc_cauchy_integral_formula`
* `Complex.unitDisc_exterior_cauchy_integral_eq_zero`
* `Complex.conjWirtingerDeriv_cauchyTransform_of_decay`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Real ContDiff

namespace Complex

section UnitDiscCauchy

/-- **Unit-disc uniform radial extension**: if `h : ℂ → ℂ` is holomorphic on `Metric.ball 0 1`
and `w ↦ h (r * w)` converges uniformly on `Metric.sphere 0 1` to `h_b` as `r → 1⁻`, then the
radial extension `fun w ↦ if ‖w‖ < 1 then h w else h_b w` is continuous on `Metric.closedBall 0 1`.
Continuity of `h_b` on the unit circle follows automatically from the uniform radial limit. -/
theorem continuousOn_closedBall_of_tendstoUniformlyOn_sphere {h h_b : ℂ → ℂ}
    (hholo : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hrad : TendstoUniformlyOn (fun (r : ℝ) (w : ℂ) ↦ h ((r : ℂ) * w)) h_b
      (𝓝[<] (1 : ℝ)) (Metric.sphere (0 : ℂ) 1)) :
    ContinuousOn (fun w ↦ if ‖w‖ < 1 then h w else h_b w) (Metric.closedBall (0 : ℂ) 1) := by
  let F : ℂ → ℂ := fun w ↦ if ‖w‖ < 1 then h w else h_b w
  have hmaps : ∀ r ∈ Ioo (0 : ℝ) 1,
      MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (Metric.closedBall 0 1) (Metric.ball 0 1) := by
    intro r ⟨hr0, hr1⟩ z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact (mul_le_of_le_one_right hr0.le hz).trans_lt hr1
  have hdiff_r : ∀ r ∈ Ioo (0 : ℝ) 1,
      DiffContOnCl ℂ (fun z : ℂ ↦ h ((r : ℂ) * z)) (Metric.ball 0 1) := fun r hr ↦ by
    have hd : DifferentiableOn ℂ (fun z : ℂ ↦ h ((r : ℂ) * z)) (Metric.closedBall 0 1) :=
      hholo.comp (differentiable_const _ |>.mul differentiable_id).differentiableOn (hmaps r hr)
    exact ⟨hd.mono Metric.ball_subset_closedBall,
      hd.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
  have hunif : TendstoUniformlyOn (fun (r : ℝ) (z : ℂ) ↦ h ((r : ℂ) * z)) F
      (𝓝[<] (1 : ℝ)) (Metric.closedBall (0 : ℂ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨t, ht, hrad_t⟩ :=
      (Metric.tendstoUniformlyOn_iff.mp hrad (ε / 3) (by positivity)).exists_mem
    obtain ⟨a, ha1, hIoo⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
    let r₁ := max a 0
    have hr₁1 : r₁ < 1 := max_lt ha1 zero_lt_one
    have hIoo' : Ioo r₁ 1 ⊆ t := (Ioo_subset_Ioo_left (le_max_left a 0)).trans hIoo
    filter_upwards [Ioo_mem_nhdsLT hr₁1] with r hr
    intro z hz
    have hr01 : r ∈ Ioo (0 : ℝ) 1 := ⟨(le_max_right a 0).trans_lt hr.1, hr.2⟩
    have hpair : ∀ r' ∈ Ioo r₁ 1, ‖h ((r : ℂ) * z) - h ((r' : ℂ) * z)‖ ≤ 2 * (ε / 3) := by
      intro r' hr'
      refine Complex.norm_le_of_forall_mem_frontier_norm_le
        (f := fun w : ℂ ↦ h ((r : ℂ) * w) - h ((r' : ℂ) * w))
        (U := Metric.ball (0 : ℂ) 1) Metric.isBounded_ball
        ((hdiff_r r hr01).sub (hdiff_r r' ⟨(le_max_right a 0).trans_lt hr'.1, hr'.2⟩))
        (C := 2 * (ε / 3)) (fun w hw ↦ ?_) (by rwa [closure_ball (0 : ℂ) one_ne_zero])
      rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
      have h1 : ‖h_b w - h ((r : ℂ) * w)‖ < ε / 3 := by
        simpa [dist_eq_norm] using hrad_t r (hIoo' hr) w hw
      have h2 : ‖h_b w - h ((r' : ℂ) * w)‖ < ε / 3 := by
        simpa [dist_eq_norm] using hrad_t r' (hIoo' hr') w hw
      calc ‖h ((r : ℂ) * w) - h ((r' : ℂ) * w)‖
          = ‖(h_b w - h ((r' : ℂ) * w)) - (h_b w - h ((r : ℂ) * w))‖ := by ring_nf
        _ ≤ ‖h_b w - h ((r' : ℂ) * w)‖ + ‖h_b w - h ((r : ℂ) * w)‖ := norm_sub_le _ _
        _ ≤ 2 * (ε / 3) := by linarith
    rw [dist_eq_norm, norm_sub_rev]; rw [Metric.mem_closedBall, dist_zero_right] at hz
    rcases hz.lt_or_eq with hlt | heq
    · have htend : Tendsto (fun r' : ℝ ↦ ‖h ((r : ℂ) * z) - h ((r' : ℂ) * z)‖)
          (𝓝[<] (1 : ℝ)) (𝓝 ‖h ((r : ℂ) * z) - h z‖) :=
        (tendsto_const_nhds.sub ((hholo.continuousOn.continuousAt
          (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right]))).tendsto.comp
          (by simpa using ((Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
            nhdsWithin_le_nhds).mul_const z))).norm
      simpa only [F, ite_eq_left hlt] using
        (le_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsLT hr₁1) hpair)).trans_lt (by linarith)
    · have h1 : ‖h ((r : ℂ) * z) - h_b z‖ < ε / 3 := by
        simpa [dist_eq_norm, norm_sub_rev] using
          hrad_t r (hIoo' hr) z (by rwa [Metric.mem_sphere, dist_zero_right])
      simpa only [F, ite_eq_right heq.not_lt] using h1.trans (by linarith)
  refine hunif.continuousOn (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact hholo.continuousOn.comp (continuous_const.mul continuous_id).continuousOn (hmaps r hr)

/-- **Interior unit-disc Cauchy integral formula**: for `h` continuous on `closedBall 0 1` and
holomorphic on `ball 0 1`, and `μ ∈ ball 0 1`,
`h μ = (2 π)⁻¹ ∫ θ in 0..2π, h(e^{i θ}) / (1 - μ e^{-i θ})`. -/
theorem unitDisc_cauchy_integral_formula {h : ℂ → ℂ}
    (hcont : ContinuousOn h (Metric.closedBall (0 : ℂ) 1))
    (hholo : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    {μ : ℂ} (hμ : μ ∈ Metric.ball (0 : ℂ) 1) :
    h μ = ((2 * Real.pi : ℂ))⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        h (Complex.exp (Complex.I * θ)) / (1 - μ * Complex.exp (-Complex.I * θ)) := by
  have hdiff : DiffContOnCl ℂ h (Metric.ball (0 : ℂ) 1) :=
    ⟨hholo, by rwa [closure_ball (0 : ℂ) one_ne_zero]⟩
  rw [← hdiff.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hμ, circleIntegral, smul_eq_mul]
  have heq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap 0 1) θ • ((circleMap 0 1 θ - μ)⁻¹ • h (circleMap 0 1 θ))) =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        h (Complex.exp (Complex.I * θ)) / (1 - μ * Complex.exp (-Complex.I * θ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [deriv_circleMap, circleMap, zero_add, Complex.ofReal_one, one_mul, smul_eq_mul]
    have hmul_inv :
        Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hden2 : 1 - μ * Complex.exp (-Complex.I * (θ : ℂ)) ≠ 0 := fun h0 ↦ by
      have h1 : ‖μ * Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
        rw [← sub_eq_zero.mp h0, norm_one]
      rw [norm_mul, show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one] at h1
      rw [Metric.mem_ball, dist_zero_right] at hμ; linarith
    rw [mul_comm (θ : ℂ) Complex.I, show Complex.exp (Complex.I * (θ : ℂ)) - μ =
        Complex.exp (Complex.I * (θ : ℂ)) * (1 - μ * Complex.exp (-Complex.I * (θ : ℂ))) by
      linear_combination μ * hmul_inv, mul_inv]
    field_simp [Complex.exp_ne_zero _, hden2]
  rw [heq, ← mul_assoc]; congr 1
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]

/-- **Exterior unit-disc Cauchy integral vanishing**: if `h` is continuous on `(ball 0 1)ᶜ`,
holomorphic on `(closedBall 0 1)ᶜ`, and tends to `0` at infinity, then for every `μ ∈ ball 0 1`,
`∫ θ in 0..2π, h(e^{i θ}) / (1 - μ e^{-i θ}) = 0`. -/
theorem unitDisc_exterior_cauchy_integral_eq_zero {h : ℂ → ℂ}
    (hcont : ContinuousOn h (Metric.ball (0 : ℂ) 1)ᶜ)
    (hholo : DifferentiableOn ℂ h (Metric.closedBall (0 : ℂ) 1)ᶜ)
    (hinf : Tendsto h (Bornology.cobounded ℂ) (𝓝 0))
    {μ : ℂ} (hμ : μ ∈ Metric.ball (0 : ℂ) 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      h (Complex.exp (Complex.I * θ)) / (1 - μ * Complex.exp (-Complex.I * θ)) = 0 := by
  let g : ℂ → ℂ := fun z ↦ if z = 0 then 0 else h z⁻¹
  let F : ℂ → ℂ := fun z ↦ g z / (1 - μ * z)
  have hden_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 1 - μ * z ≠ 0 := fun z hz h0 ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hz; rw [Metric.mem_ball, dist_zero_right] at hμ
    have h1 : ‖μ‖ * ‖z‖ = 1 := by rw [← norm_mul, ← sub_eq_zero.mp h0, norm_one]
    nlinarith [norm_nonneg μ, norm_nonneg z]
  have hg_cont : ContinuousOn g (Metric.closedBall (0 : ℂ) 1) := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · refine ((Metric.tendsto_nhds (u := g) (a := (0 : ℂ)).mpr fun ε hε ↦ ?_).mono_left
        nhdsWithin_le_nhds).trans (by simp [g])
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp
        (Bornology.isBounded_compl_iff.mpr ((Metric.tendsto_nhds.mp hinf) ε hε))
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : 0 < (max R 1)⁻¹)] with w hw
      by_cases hw0 : w = 0
      · simp [g, hw0, hε]
      · rw [Metric.mem_ball, dist_zero_right] at hw
        have hbig : R < ‖w⁻¹‖ := by
          rw [norm_inv]
          exact (le_max_left R 1).trans_lt
            ((lt_inv_comm₀ (show 0 < max R 1 by positivity) (norm_pos_iff.mpr hw0)).mpr hw)
        have hnot : w⁻¹ ∉ {u : ℂ | dist (h u) 0 < ε}ᶜ := fun hm ↦ by
          have := Metric.mem_closedBall.mp (hR hm); rw [dist_zero_right] at this; linarith
        simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hnot; simpa [g, hw0] using hnot
    · have hinv_mem : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, w ≠ 0 →
          w⁻¹ ∈ (Metric.ball (0 : ℂ) 1)ᶜ := fun w hw hw0 ↦ by
        rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, norm_inv, not_lt]
        rw [Metric.mem_closedBall, dist_zero_right] at hw
        exact (one_le_inv₀ (norm_pos_iff.mpr hw0)).mpr hw
      have hnhds_eq : 𝓝[Metric.closedBall (0 : ℂ) 1 ∩ {y : ℂ | y ≠ 0}] z =
          𝓝[Metric.closedBall 0 1] z := by
        rw [inter_comm]
        exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz0))
      rw [ContinuousWithinAt, ← hnhds_eq]
      refine ((hcont z⁻¹ (hinv_mem z hz hz0)).comp (continuousAt_inv₀ hz0).continuousWithinAt
        (show MapsTo (fun w : ℂ ↦ w⁻¹) (Metric.closedBall 0 1 ∩ {y : ℂ | y ≠ 0})
          (Metric.ball (0 : ℂ) 1)ᶜ from
            fun w ⟨hw, hw0⟩ ↦ hinv_mem w hw hw0)).congr_of_eventuallyEq
        (hnhds_eq.symm ▸ ?_) (by simp [g, hz0])
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz0)] with w hw; simp [g, hw]
  have hF_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, DifferentiableAt ℂ F z := by
    rintro z ⟨hz, hz0⟩; rw [mem_singleton_iff] at hz0; rw [Metric.mem_ball, dist_zero_right] at hz
    have hz_inv : z⁻¹ ∈ (Metric.closedBall (0 : ℂ) 1)ᶜ := by
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, norm_inv, not_le]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hz0)).mpr hz
    exact (((hholo.differentiableAt (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz_inv)).comp
        z (differentiableAt_inv hz0)).congr_of_eventuallyEq
      (by filter_upwards [isOpen_ne.mem_nhds hz0] with w hw; simp [g, hw])).div
      ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id))
      (hden_ne z (Metric.ball_subset_closedBall (by rwa [Metric.mem_ball, dist_zero_right])))
  have hcauchy := Complex.circleIntegral_div_sub_of_differentiable_on_off_countable (f := F)
    (countable_singleton (0 : ℂ)) (Metric.mem_ball_self zero_lt_one)
    (hg_cont.div (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn hden_ne)
    hF_diff
  simp only [show F 0 = 0 by simp [F, g], mul_zero, sub_zero, circleIntegral] at hcauchy
  have hsimp : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap 0 1) φ • (F (circleMap 0 1 φ) / circleMap 0 1 φ)) =
      Complex.I * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        h (Complex.exp (-Complex.I * (φ : ℂ))) / (1 - μ * Complex.exp (Complex.I * (φ : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    simp only [deriv_circleMap, circleMap, zero_add, Complex.ofReal_one, one_mul, smul_eq_mul, F, g]
    have hne : Complex.exp ((φ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    rw [ite_eq_right hne, ← Complex.exp_neg,
      show -((φ : ℂ) * Complex.I) = -Complex.I * (φ : ℂ) by ring,
      show (φ : ℂ) * Complex.I = Complex.I * (φ : ℂ) from mul_comm _ _]
    field_simp [hne]
  rw [hsimp] at hcauchy
  have hzero := (mul_eq_zero.mp hcauchy).resolve_left Complex.I_ne_zero
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun φ : ℝ ↦ h (Complex.exp (-Complex.I * (φ : ℂ))) /
      (1 - μ * Complex.exp (Complex.I * (φ : ℂ)))) (a := 0) (b := 2 * Real.pi) (2 * Real.pi)
  simp only [sub_self, sub_zero] at hsub; rw [← hzero, ← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have he1 : Complex.exp (-Complex.I * ((2 * Real.pi - θ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [show -Complex.I * ((2 * Real.pi - θ : ℝ) : ℂ) =
        Complex.I * (θ : ℂ) + (-(2 * Real.pi * Complex.I)) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  have he2 : Complex.exp (Complex.I * ((2 * Real.pi - θ : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (θ : ℂ)) := by
    rw [show Complex.I * ((2 * Real.pi - θ : ℝ) : ℂ) =
        -Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [he1, he2]

end UnitDiscCauchy

section PlanarDbarDecay

private lemma integrable_inv_one_add_norm_cube :
    Integrable (fun z : ℂ ↦ (1 + ‖z‖ ^ 3)⁻¹) := by
  have hbase : Integrable (fun z : ℂ ↦ (1 + ‖z‖ ^ 2) ^ (-(3 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (E := ℂ) (r := 3)
      (by norm_num [Complex.finrank_real_complex])
  refine (hbase.const_mul (4 : ℝ)).mono'
    ((continuous_const.add (continuous_norm.pow 3)).inv₀ fun z ↦
      (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 3).ne').aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have hz : 0 ≤ ‖z‖ := norm_nonneg z
  have h1 : 0 < 1 + ‖z‖ ^ 3 := by positivity
  have h2 : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [Real.norm_of_nonneg (inv_nonneg.mpr h1.le), show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring,
    Real.rpow_neg h2.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h2 _),
    inv_mul_le_iff₀ h1]
  have hsq : (1 + ‖z‖ ^ 2) ^ 3 ≤ (4 * (1 + ‖z‖ ^ 3)) ^ 2 := by
    rcases le_or_gt ‖z‖ 1 with hle | hgt
    · nlinarith [sq_nonneg ‖z‖, pow_nonneg hz 3]
    · nlinarith [sq_nonneg (‖z‖ - 1), pow_nonneg hz 2, pow_nonneg hz 3,
        pow_nonneg hz 4, sq_nonneg (‖z‖ ^ 2 - 1)]
  have hleft : ((1 + ‖z‖ ^ 2) ^ ((3 : ℝ) / 2)) ^ 2 = (1 + ‖z‖ ^ 2) ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h2.le]; norm_num
  nlinarith [Real.rpow_nonneg h2.le ((3 : ℝ) / 2), hsq, hleft]

/-- **Non-compact-support planar `∂̄`-inversion**: if `h : ℂ → ℂ` is `C¹` and satisfies a cubic
decay bound `‖h z‖ ≤ C / (1 + ‖z‖ ^ 3)` for all `z : ℂ`, then the planar Cauchy transform
`TauCeti.cauchyTransform h` satisfies `∂̄ (T h) = h` at every point `s : ℂ`. -/
theorem conjWirtingerDeriv_cauchyTransform_of_decay {h : ℂ → ℂ} (hh : ContDiff ℝ 1 h)
    (hdecay : ∃ C : ℝ, ∀ z : ℂ, ‖h z‖ ≤ C / (1 + ‖z‖ ^ 3)) (s : ℂ) :
    TauCeti.conjWirtingerDeriv (TauCeti.cauchyTransform h) s 1 = h s := by
  obtain ⟨C, hC⟩ := hdecay
  have hC0 : 0 ≤ C := (norm_nonneg (h 0)).trans (by simpa using hC 0)
  let χ : ContDiffBump s := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let h₁ : ℂ → ℂ := fun z ↦ (χ z : ℂ) * h z
  let h₂ : ℂ → ℂ := fun z ↦ ((1 - χ z : ℝ) : ℂ) * h z
  have hh₁_supp : HasCompactSupport h₁ :=
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hh₁_c1 : ContDiff ℝ 1 h₁ := (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul hh
  have hh₂_cont : Continuous h₂ :=
    (Complex.continuous_ofReal.comp (continuous_const.sub χ.continuous)).mul hh.continuous
  have hh₂_zero : ∀ z ∈ Metric.closedBall s 1, h₂ z = 0 := fun z hz ↦ by
    simp [h₂, χ.one_of_mem_closedBall hz]
  have hh₂_bound (z : ℂ) : ‖h₂ z‖ ≤ C / (1 + ‖z‖ ^ 3) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr χ.le_one)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 χ.nonneg)).trans (hC z)
  have hdist : ∀ w ∈ Metric.ball s (1 / 2), ∀ z ∉ Metric.closedBall s 1,
      (1 / 2 : ℝ) ≤ ‖w - z‖ := fun w hw z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz
    have htri := norm_sub_norm_le (z - s) (w - s)
    rw [show z - s - (w - s) = z - w by ring, norm_sub_rev z w] at htri; linarith
  have hint₂ : ∀ w ∈ Metric.ball s (1 / 2), Integrable (fun z : ℂ ↦ (w - z)⁻¹ * h₂ z) :=
    fun w hw ↦ (integrable_inv_one_add_norm_cube.const_mul (2 * C)).mono'
      (((measurable_const.sub measurable_id).inv.mul hh₂_cont.measurable).aestronglyMeasurable)
      (.of_forall fun z ↦ by
        by_cases hz : z ∈ Metric.closedBall s 1
        · rw [hh₂_zero z hz, mul_zero, norm_zero]; positivity
        · rw [norm_mul, norm_inv]
          calc ‖w - z‖⁻¹ * ‖h₂ z‖ ≤ (1 / 2 : ℝ)⁻¹ * (C / (1 + ‖z‖ ^ 3)) :=
                mul_le_mul (inv_anti₀ (by norm_num) (hdist w hw z hz)) (hh₂_bound z)
                  (norm_nonneg _) (by norm_num)
            _ = 2 * C * (1 + ‖z‖ ^ 3)⁻¹ := by ring)
  have hderiv₂ : DifferentiableAt ℂ (TauCeti.cauchyTransform h₂) s := by
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
      (μ := (volume : Measure ℂ)) (F := fun w z : ℂ ↦ (w - z)⁻¹ * h₂ z)
      (F' := fun w z : ℂ ↦ -((w - z) ^ 2)⁻¹ * h₂ z)
      (bound := fun z : ℂ ↦ 4 * C * (1 + ‖z‖ ^ 3)⁻¹)
      (Metric.ball_mem_nhds s (by norm_num : (0 : ℝ) < 1 / 2))
      (eventually_of_mem (Metric.ball_mem_nhds s (by norm_num)) fun w hw ↦
        (hint₂ w hw).aestronglyMeasurable)
      (hint₂ s (Metric.mem_ball_self (by norm_num)))
      (((measurable_const.sub measurable_id).pow_const 2).inv.neg.mul
        hh₂_cont.measurable).aestronglyMeasurable
      (.of_forall fun z w hw ↦ by
        by_cases hz : z ∈ Metric.closedBall s 1
        · rw [hh₂_zero z hz, mul_zero, norm_zero]; positivity
        · rw [norm_mul, norm_neg, norm_inv, norm_pow]
          calc (‖w - z‖ ^ 2)⁻¹ * ‖h₂ z‖ ≤ (1 / 4 : ℝ)⁻¹ * (C / (1 + ‖z‖ ^ 3)) :=
                mul_le_mul (inv_anti₀ (by norm_num) (by nlinarith [hdist w hw z hz])) (hh₂_bound z)
                  (norm_nonneg _) (by norm_num)
            _ = 4 * C * (1 + ‖z‖ ^ 3)⁻¹ := by ring)
      (integrable_inv_one_add_norm_cube.const_mul (4 * C))
      (.of_forall fun z w hw ↦ by
        by_cases hz : z ∈ Metric.closedBall s 1
        · simp only [hh₂_zero z hz, mul_zero]; exact hasDerivAt_const w 0
        · exact (by simpa [neg_div, one_div] using (((hasDerivAt_id w).sub_const z).inv
            (norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
              (hdist w hw z hz)))).mul_const (h₂ z)))
    rw [show TauCeti.cauchyTransform h₂ = fun w ↦ (Real.pi : ℂ)⁻¹ * ∫ z : ℂ, (w - z)⁻¹ * h₂ z from
      funext fun w ↦ by simp [TauCeti.cauchyTransform_apply]]
    exact hmain.2.differentiableAt.const_mul _
  have hev : TauCeti.cauchyTransform h =ᶠ[𝓝 s]
      (TauCeti.cauchyTransform h₁ + TauCeti.cauchyTransform h₂) := by
    filter_upwards [Metric.ball_mem_nhds s (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    have hint₁ : Integrable (fun z : ℂ ↦ (w - z)⁻¹ * h₁ z) := by
      simpa only [smul_eq_mul] using (Complex.locallyIntegrable_sub_inv w
        ).integrable_smul_right_of_hasCompactSupport hh₁_c1.continuous hh₁_supp
    simp only [Pi.add_apply, TauCeti.cauchyTransform_apply, smul_eq_mul]
    rw [← mul_add, ← integral_add hint₁ (hint₂ w hw)]
    exact congrArg _ (integral_congr_ae (.of_forall fun z ↦ by
      simp only [h₁, h₂, Complex.ofReal_sub, Complex.ofReal_one]; ring))
  have hd₁ : DifferentiableAt ℝ (TauCeti.cauchyTransform h₁) s :=
    (hh₁_supp.hasFDerivAt_cauchyTransform hh₁_c1 s).differentiableAt
  have hd₂ : DifferentiableAt ℝ (TauCeti.cauchyTransform h₂) s := hderiv₂.restrictScalars ℝ
  rw [show TauCeti.conjWirtingerDeriv (TauCeti.cauchyTransform h) s 1 =
        TauCeti.conjWirtingerDeriv (TauCeti.cauchyTransform h₁ + TauCeti.cauchyTransform h₂) s 1 by
      simp only [TauCeti.conjWirtingerDeriv_apply, hev.fderiv_eq],
    TauCeti.conjWirtingerDeriv_add hd₁ hd₂, add_apply,
    hh₁_supp.conjWirtingerDeriv_cauchyTransform hh₁_c1 s,
    (TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hd₂).mp hderiv₂, add_zero]
  simp [h₁, χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]

end PlanarDbarDecay

end Complex
