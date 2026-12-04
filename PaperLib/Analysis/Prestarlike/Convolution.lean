module

public import PaperLib.Analysis.Prestarlike.DiscMultiplier
public import PaperLib.Analysis.Prestarlike.SlitHadamard

import PaperLib.Analysis.UnivalentFunctions.Convexity
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Hadamard Closure of Universally Prestarlike Functions

Proves Part (ii) of the universal Hadamard convolution closure theorem: the slit-plane Hadamard
continuation `Complex.hadamardProdSlit` preserves `Complex.IsUniversallyPrestarlikeOfOrder α`
for every `α : ℝ`, yielding the unique slit-plane analytic continuation of
`Complex.hadamardProd f g` inside $\mathcal{R}_\alpha^{(\mathrm{u})}$, as well as the mixed disc
action $\mathcal{R}_\alpha^{(\mathrm{u})} \odot \mathcal{R}_\alpha \subseteq \mathcal{R}_\alpha$.

## Main declarations

- `Complex.isUniversallyPrestarlikeOfOrder_hadamardProdSlit`: Hadamard convolution closure of
  `Complex.IsUniversallyPrestarlikeOfOrder α` under `Complex.hadamardProdSlit`.
- `Complex.existsUnique_continuation_hadamardProd_of_isUniversallyPrestarlikeOfOrder`:
  existence and uniqueness of the slit-plane analytic continuation of `Complex.hadamardProd f g`
  in `Complex.IsUniversallyPrestarlikeOfOrder α`.
- `Complex.exists_isUniversallyPrestarlikeOfOrder_hadamardProd_eqOn`: existential continuation
  form for `f, g ∈ Complex.IsUniversallyPrestarlikeOfOrder α`.
- `Complex.IsUniversallyPrestarlikeOfOrder.hadamardProd_isPrestarlikeOfOrder`: mixed disc
  convolution action `IsUniversallyPrestarlikeOfOrder α f → IsPrestarlikeOfOrder α g →
  IsPrestarlikeOfOrder α (hadamardProd f g)`.
- `Complex.isUniversallyPrestarlikeOfOrder_hadamardProdSlit_ruscheweyhKernel_one`,
  `Complex.not_isUniversallyPrestarlikeOfOrder_hadamardProd_add_two_mul_sq`:
  concrete non-vacuity and sharpness witnesses.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Complex

/-! ### 1. Shifted starlike kernel and Pick-test helpers -/

private lemma one_sub_slitShiftMap_mul_mem_slitPlane {u z : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) (x : unitInterval) :
    1 - slitShiftMap u z * (x : ℝ) ∈ slitPlane := by
  rw [one_sub_mem_slitPlane_iff]
  simpa [Complex.real_smul, mul_comm] using starConvex_zero_slitPlaneOne
    (mapsTo_slitShiftMap_slitPlaneOne hu hz) (a := 1 - (x : ℝ)) (b := (x : ℝ))
    (sub_nonneg.mpr x.2.2) x.2.1 (by ring)

private lemma one_sub_convex_comb_ball {u z : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) (x : unitInterval) :
    ((1 - (x : ℝ) : ℝ) : ℂ) * u + ((x : ℝ) : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  have h1 := norm_add_le (((1 - (x : ℝ) : ℝ) : ℂ) * u) (((x : ℝ) : ℂ) * z)
  rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (sub_nonneg.mpr x.2.2),
    Real.norm_of_nonneg x.2.1] at h1
  have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu; have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rcases eq_or_lt_of_le x.2.1 with hx0 | hxpos
  · rw [← hx0] at h1 ⊢; linarith
  · linarith [mul_le_of_le_one_right (sub_nonneg.mpr x.2.2) hu1.le,
      mul_lt_mul_of_pos_left hz1 hxpos]

private lemma shift_denom_eq {u w : ℂ} (h1u : 1 - u ≠ 0) (x : unitInterval) :
    (1 - u) * (1 - slitShiftMap u w * (x : ℝ)) =
      1 - ((1 - (x : ℝ) : ℝ) : ℂ) * u - (x : ℝ) * w := by
  rw [slitShiftMap_apply]; field_simp [h1u]; push_cast; ring

private lemma norm_shift_coeff_le_one {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) (x : unitInterval) :
    1 - (1 - (x : ℝ)) * ‖u‖ ≤ ‖1 - ((1 - (x : ℝ) : ℝ) : ℂ) * u‖ ∧
      0 < 1 - (1 - (x : ℝ)) * ‖u‖ ∧ ‖(x : ℂ) / (1 - ((1 - (x : ℝ) : ℝ) : ℂ) * u)‖ ≤ 1 := by
  have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have hx1u : 0 < 1 - (1 - (x : ℝ)) * ‖u‖ := by nlinarith [x.2.1, x.2.2, norm_nonneg u]
  have hlow : 1 - (1 - (x : ℝ)) * ‖u‖ ≤ ‖1 - ((1 - (x : ℝ) : ℝ) : ℂ) * u‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (((1 - (x : ℝ) : ℝ) : ℂ) * u)
    rwa [norm_one, norm_mul, norm_real, Real.norm_of_nonneg (sub_nonneg.mpr x.2.2)] at htri
  refine ⟨hlow, hx1u, ?_⟩
  rw [norm_div, norm_real, Real.norm_of_nonneg x.2.1]
  exact div_le_one_of_le₀ (le_trans (by nlinarith [x.2.1, x.2.2, norm_nonneg u]) hlow)
    (norm_nonneg _)

private lemma hasDerivAt_integral_log_slitShiftMap (ρ : Measure unitInterval) [IsFiniteMeasure ρ]
    {u z : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt
      (fun w : ℂ ↦ ∫ x : unitInterval, Complex.log (1 - slitShiftMap u w * (x : ℝ)) ∂ρ)
      (-((1 - u)⁻¹ * ∫ x : unitInterval,
        ((x : ℝ) : ℂ) * (1 - slitShiftMap u z * (x : ℝ))⁻¹ ∂ρ)) z := by
  have h1u : 1 - u ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hu)).ne_zero
  let r : ℝ := (‖z‖ + 1) / 2; let δ : ℝ := r - ‖z‖
  have hz_lt : ‖z‖ < r := by dsimp [r]; linarith [mem_ball_zero_iff.mp hz]
  have hr1 : r < 1 := by dsimp [r]; linarith [mem_ball_zero_iff.mp hz]
  have hδ : 0 < δ := sub_pos.mpr hz_lt
  have hball_r : ∀ w ∈ Metric.ball z δ, ‖w‖ < r := fun w hw ↦ by
    have h1 := norm_add_le (w - z) z; rw [sub_add_cancel] at h1
    have h2 : ‖w - z‖ < δ := by rwa [← dist_eq_norm]
    dsimp [δ] at h2; linarith
  let m : ℝ := (1 - ‖u‖) * (1 - r) / (1 + ‖u‖)
  have hm_pos : 0 < m := by have := mem_ball_zero_iff.mp hu; positivity
  have hlow (w : ℂ) (hw : w ∈ Metric.ball z δ) (x : unitInterval) :
      m ≤ ‖1 - slitShiftMap u w * (x : ℝ)‖ := by
    have hw_r := hball_r w hw; have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    have hconv_le : ‖((1 - (x : ℝ) : ℝ) : ℂ) * u + ((x : ℝ) : ℂ) * w‖ ≤
        (1 - (x : ℝ)) * ‖u‖ + (x : ℝ) * r := by
      have h1 := norm_add_le (((1 - (x : ℝ) : ℝ) : ℂ) * u) (((x : ℝ) : ℂ) * w)
      rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (sub_nonneg.mpr x.2.2),
        Real.norm_of_nonneg x.2.1] at h1; nlinarith [x.2.1, x.2.2]
    have hnum_low : (1 - ‖u‖) * (1 - r) ≤ ‖1 - ((1 - (x : ℝ) : ℝ) : ℂ) * u - (x : ℝ) * w‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (((1 - (x : ℝ) : ℝ) : ℂ) * u + ((x : ℝ) : ℂ) * w)
      rw [norm_one, show (1 : ℂ) - (((1 - (x : ℝ) : ℝ) : ℂ) * u + ((x : ℝ) : ℂ) * w) =
        1 - ((1 - (x : ℝ) : ℝ) : ℂ) * u - (x : ℝ) * w by ring] at htri
      have hpos1 := mul_le_of_le_one_right (by linarith : 0 ≤ 1 - ‖u‖)
        (by linarith [norm_nonneg z] : 1 - r ≤ 1)
      have hpos2 := mul_le_of_le_one_left (by linarith : 0 ≤ 1 - r)
        (by linarith [norm_nonneg u] : 1 - ‖u‖ ≤ 1)
      nlinarith [x.2.1, x.2.2]
    have h1u_hi : ‖1 - u‖ ≤ 1 + ‖u‖ := by simpa [norm_one] using norm_sub_le (1 : ℂ) u
    rw [show 1 - slitShiftMap u w * (x : ℝ) =
        (1 - ((1 - (x : ℝ) : ℝ) : ℂ) * u - (x : ℝ) * w) / (1 - u) from
      eq_div_of_mul_eq h1u (by rw [mul_comm, shift_denom_eq h1u]), norm_div]
    exact (div_le_div_of_nonneg_right hnum_low (by positivity)).trans
      (div_le_div_of_nonneg_left (norm_nonneg _) (norm_pos_iff.mpr h1u) h1u_hi)
  have hcont_log :
      Continuous (fun x : unitInterval ↦ Complex.log (1 - slitShiftMap u z * (x : ℝ))) :=
    continuous_iff_continuousAt.mpr fun x ↦ ContinuousAt.comp
      (f := fun y : unitInterval ↦ 1 - slitShiftMap u z * (y : ℝ)) (g := Complex.log)
      (continuousAt_clog (one_sub_slitShiftMap_mul_mem_slitPlane hu hz x))
      (by fun_prop : Continuous fun y : unitInterval ↦
        1 - slitShiftMap u z * (y : ℝ)).continuousAt
  have hcont_inv : Continuous (fun x : unitInterval ↦
      -((1 - u)⁻¹ * (((x : ℝ) : ℂ) * (1 - slitShiftMap u z * (x : ℝ))⁻¹))) :=
    (continuous_const.mul ((continuous_ofReal.comp continuous_subtype_val).mul (Continuous.inv₀
      (by fun_prop) fun x ↦
        slitPlane_ne_zero (one_sub_slitShiftMap_mul_mem_slitPlane hu hz x)))).neg
  simpa [integral_neg, integral_const_mul] using (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (x : unitInterval) ↦ Complex.log (1 - slitShiftMap u w * (x : ℝ)))
    (F' := fun (w : ℂ) (x : unitInterval) ↦
      -((1 - u)⁻¹ * (((x : ℝ) : ℂ) * (1 - slitShiftMap u w * (x : ℝ))⁻¹)))
    (bound := fun _ : unitInterval ↦ ‖1 - u‖⁻¹ * m⁻¹) (μ := ρ) (Metric.ball_mem_nhds z hδ)
    (Eventually.of_forall fun w ↦ ((continuous_const.sub (((continuous_const.sub
      continuous_const).div_const _).mul
        (continuous_ofReal.comp continuous_subtype_val))).measurable.clog).aestronglyMeasurable)
    (hcont_log.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hcont_inv.aestronglyMeasurable
    (ae_of_all _ fun x w hw ↦ by
      rw [norm_neg, norm_mul, norm_inv, norm_mul, norm_real, Real.norm_of_nonneg x.2.1, norm_inv]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by positivity) x.2.2).trans
        (inv_anti₀ hm_pos (hlow w hw x))) (by positivity))
    (integrable_const _)
    (ae_of_all _ fun x w hw ↦ by
      have hwb : w ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ((hball_r w hw).trans hr1)
      have hs : HasDerivAt (fun v : ℂ ↦ slitShiftMap u v) (1 - u)⁻¹ w := by
        simpa [slitShiftMap_apply, div_eq_mul_inv] using
          ((hasDerivAt_id' w).sub_const u).div_const (1 - u)
      have h1 : HasDerivAt (fun v : ℂ ↦ 1 - slitShiftMap u v * (x : ℝ))
          (-(1 - u)⁻¹ * (x : ℝ)) w := by simpa using (hs.mul_const ((x : ℝ) : ℂ)).const_sub (1 : ℂ)
      exact (h1.clog (one_sub_slitShiftMap_mul_mem_slitPlane hu hwb x)).congr_deriv (by ring))).2

private lemma shifted_starlike_mem_isStarlikeOfOrder {c : ℝ} (hc : 0 < c)
    {ρ : Measure unitInterval} [IsProbabilityMeasure ρ]
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    let F : ℂ → ℂ := fun w ↦ Complex.exp (-(c : ℂ) * ∫ x : unitInterval,
      Complex.log (1 - w * (x : ℝ)) ∂ρ)
    IsStarlikeOfOrder (1 - c / 2)
      (fun z ↦ z * (F (slitShiftMap u z) / F (slitShiftMap u 0))) := by
  intro F; let α : ℝ := 1 - c / 2
  have h1u : 1 - u ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hu)).ne_zero
  let M : ℂ → ℂ := fun z ↦ z * (F (slitShiftMap u z) / F (slitShiftMap u 0))
  have hF_ne (w : ℂ) : F w ≠ 0 := Complex.exp_ne_zero _
  have hQ_deriv (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      HasDerivAt (fun w ↦ F (slitShiftMap u w) / F (slitShiftMap u 0))
        ((c : ℂ) * (1 - u)⁻¹ *
          (∫ x : unitInterval, ((x : ℝ) : ℂ) * (1 - slitShiftMap u z * (x : ℝ))⁻¹ ∂ρ) *
          (F (slitShiftMap u z) / F (slitShiftMap u 0))) z :=
    (((hasDerivAt_integral_log_slitShiftMap ρ hu hz).const_mul (-(c : ℂ))).cexp.div_const
      (F (slitShiftMap u 0))).congr_deriv (by dsimp [F]; ring)
  have hM_norm : IsNormalizedHolomorphicOn (Metric.ball 0 1) M :=
    ⟨differentiableOn_id.mul (fun z hz ↦ (hQ_deriv z hz).differentiableAt.differentiableWithinAt),
      by simp [M], by simpa [M, div_self (hF_ne _)] using
        ((hasDerivAt_id' (0 : ℂ)).fun_mul (hQ_deriv 0 (mem_ball_self one_pos))).deriv⟩
  have hd_M (z : ℂ) : dslope M 0 z = F (slitShiftMap u z) / F (slitShiftMap u 0) := by
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same, hM_norm.2.2, div_self (hF_ne _)]
    · rw [dslope_of_ne _ hz0, slope_def_field, hM_norm.2.1, sub_zero, sub_zero]
      exact mul_div_cancel_left₀ _ hz0
  have hd_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope M 0 z ≠ 0 := fun z _ ↦ by
    rw [hd_M]; exact div_ne_zero (hF_ne _) (hF_ne _)
  refine ⟨hM_norm, hd_ne, fun z hz ↦ ?_⟩
  have hM'_eq : deriv (dslope M 0) z = (c : ℂ) * (1 - u)⁻¹ * (∫ x : unitInterval,
      ((x : ℝ) : ℂ) * (1 - slitShiftMap u z * (x : ℝ))⁻¹ ∂ρ) * dslope M 0 z := by
    rw [(EventuallyEq.of_eq (funext hd_M)).deriv_eq, (hQ_deriv z hz).deriv, hd_M]
  have hlog : logDerivNormalized M z = 1 + (c : ℂ) * (1 - u)⁻¹ * z *
      ∫ x : unitInterval, ((x : ℝ) : ℂ) * (1 - slitShiftMap u z * (x : ℝ))⁻¹ ∂ρ := by
    rw [logDerivNormalized_def, hM'_eq, ← mul_assoc z, mul_div_cancel_right₀ _ (hd_ne z hz)]; ring
  let θ : unitInterval → ℂ := fun x ↦ ((x : ℝ) : ℂ) / (1 - ((1 - (x : ℝ) : ℝ) : ℂ) * u) * z
  have hθ_ball (x : unitInterval) : θ x ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) (norm_shift_coeff_le_one hu x).2.2).trans_lt
      (mem_ball_zero_iff.mp hz)
  have hθ_den (x : unitInterval) : 1 - θ x ≠ 0 :=
    slitPlane_ne_zero (one_sub_mem_slitPlane_iff.mpr
      (ball_zero_one_subset_slitPlaneOne (hθ_ball x)))
  let K : unitInterval → ℂ := fun x ↦ (1 + θ x) / (1 - θ x)
  have hK_cont : Continuous K := by
    have hcoeff_ne (x : unitInterval) : 1 - ((1 - (x : ℝ) : ℝ) : ℂ) * u ≠ 0 :=
      norm_pos_iff.mp ((norm_shift_coeff_le_one hu x).2.1.trans_le (norm_shift_coeff_le_one hu x).1)
    have hθ_cont : Continuous θ := ((continuous_ofReal.comp continuous_subtype_val).div
      (by fun_prop) hcoeff_ne).mul continuous_const
    exact (continuous_const.add hθ_cont).div (continuous_const.sub hθ_cont) hθ_den
  have hK_int : Integrable K ρ :=
    hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hK_pos (x : unitInterval) : 0 < (K x).re := by
    have hden := hθ_den x; have hθ1 : ‖θ x‖ < 1 := mem_ball_zero_iff.mp (hθ_ball x)
    have hidK : K x = (1 + θ x) * starRingEnd ℂ (1 - θ x) / ((normSq (1 - θ x) : ℝ) : ℂ) := by
      dsimp [K]; rw [div_eq_div_iff hden (ofReal_ne_zero.mpr (normSq_pos.mpr hden).ne'), mul_assoc,
        mul_comm (starRingEnd ℂ (1 - θ x)), mul_conj]
    have hnum_re : ((1 + θ x) * starRingEnd ℂ (1 - θ x)).re = 1 - normSq (θ x) := by
      simp only [mul_re, add_re, sub_re, one_re, add_im, sub_im, one_im, conj_re, conj_im,
        normSq_apply]; ring
    rw [hidK, div_ofReal_re, hnum_re, normSq_eq_norm_sq]
    exact div_pos (by nlinarith [norm_nonneg (θ x)]) (normSq_pos.mpr hden)
  have hsub_K (x : unitInterval) :
      1 + (c : ℂ) * ((1 - u)⁻¹ * z * ((x : ℝ) : ℂ) * (1 - slitShiftMap u z * (x : ℝ))⁻¹) =
        (α : ℂ) + (1 - (α : ℂ)) * K x := by
    have hcoeff_ne : 1 - ((1 - (x : ℝ) : ℝ) : ℂ) * u ≠ 0 :=
      norm_pos_iff.mp ((norm_shift_coeff_le_one hu x).2.1.trans_le (norm_shift_coeff_le_one hu x).1)
    have hslit_ne := slitPlane_ne_zero (one_sub_slitShiftMap_mul_mem_slitPlane hu hz x)
    have hcomb_ne : 1 - ((1 - (x : ℝ) : ℝ) : ℂ) * u - (x : ℝ) * z ≠ 0 :=
      shift_denom_eq h1u x ▸ mul_ne_zero h1u hslit_ne
    have hfrac : (1 - u)⁻¹ * z * ((x : ℝ) : ℂ) * (1 - slitShiftMap u z * (x : ℝ))⁻¹ =
        θ x / (1 - θ x) := by
      have h1_sub : 1 - θ x = (1 - ((1 - (x : ℝ) : ℝ) : ℂ) * u - (x : ℝ) * z) /
          (1 - ((1 - (x : ℝ) : ℝ) : ℂ) * u) := by dsimp [θ]; field_simp [hcoeff_ne]
      calc (1 - u)⁻¹ * z * ((x : ℝ) : ℂ) * (1 - slitShiftMap u z * (x : ℝ))⁻¹
          = z * (x : ℝ) / ((1 - u) * (1 - slitShiftMap u z * (x : ℝ))) := by
            field_simp [h1u, hslit_ne]
        _ = z * (x : ℝ) / (1 - ((1 - (x : ℝ) : ℝ) : ℂ) * u - (x : ℝ) * z) := by
            rw [shift_denom_eq h1u]
        _ = θ x / (1 - θ x) := by rw [h1_sub]; dsimp [θ]; field_simp [hcoeff_ne, hcomb_ne]
    rw [hfrac]; dsimp only [K, α]; have hden := hθ_den x; push_cast; field_simp [hden]; ring
  have hlog_eq : logDerivNormalized M z = (α : ℂ) + (1 - (α : ℂ)) * ∫ x : unitInterval, K x ∂ρ := by
    have hmul_int : (1 - u)⁻¹ * z *
        ∫ x : unitInterval, ((x : ℝ) : ℂ) * (1 - slitShiftMap u z * (x : ℝ))⁻¹ ∂ρ =
        ∫ x : unitInterval,
          (1 - u)⁻¹ * z * ((x : ℝ) : ℂ) * (1 - slitShiftMap u z * (x : ℝ))⁻¹ ∂ρ := by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    have hint1 : Integrable (fun x : unitInterval ↦ (c : ℂ) *
        ((1 - u)⁻¹ * z * ((x : ℝ) : ℂ) * (1 - slitShiftMap u z * (x : ℝ))⁻¹)) ρ :=
      (continuous_const.mul <| (continuous_const.mul
        (continuous_ofReal.comp continuous_subtype_val)).mul <| Continuous.inv₀ (by fun_prop)
          fun x ↦ slitPlane_ne_zero (one_sub_slitShiftMap_mul_mem_slitPlane hu hz x))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc logDerivNormalized M z
        = 1 + (c : ℂ) * ∫ x : unitInterval,
            (1 - u)⁻¹ * z * ((x : ℝ) : ℂ) * (1 - slitShiftMap u z * (x : ℝ))⁻¹ ∂ρ := by
          rw [hlog, mul_assoc (c : ℂ), mul_assoc (c : ℂ), hmul_int]
      _ = ∫ x : unitInterval, (1 + (c : ℂ) *
            ((1 - u)⁻¹ * z * ((x : ℝ) : ℂ) * (1 - slitShiftMap u z * (x : ℝ))⁻¹)) ∂ρ := by
          rw [← integral_const_mul, integral_add (integrable_const _) hint1]; simp
      _ = ∫ x : unitInterval, ((α : ℂ) + (1 - (α : ℂ)) * K x) ∂ρ :=
          integral_congr_ae (ae_of_all _ hsub_K)
      _ = (α : ℂ) + (1 - (α : ℂ)) * ∫ x : unitInterval, K x ∂ρ := by
          rw [integral_add (integrable_const _) (hK_int.const_mul _), integral_const_mul]; simp
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_re.comp hK_cont).continuousOn
  have hle : (K x₀).re ≤ ∫ x : unitInterval, (K x).re ∂ρ := by
    simpa [integral_const, probReal_univ] using
      integral_mono (integrable_const _) hK_int.re fun x ↦ hx₀ (mem_univ x)
  have hint_pos : 0 < (∫ x : unitInterval, K x ∂ρ).re := by
    rw [show (∫ x : unitInterval, K x ∂ρ).re = ∫ x : unitInterval, (K x).re ∂ρ from
      (integral_re hK_int).symm]
    exact (hK_pos x₀).trans_le hle
  rw [hlog_eq, add_re, ofReal_re, show ((1 - (α : ℂ)) * ∫ x : unitInterval, K x ∂ρ).re =
      (1 - α) * (∫ x : unitInterval, K x ∂ρ).re by
    rw [show (1 - (α : ℂ)) = ((1 - α : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]]
  dsimp only [α]; nlinarith

private lemma re_inv_one_sub_mul_unitStieltjesTransform_slitShiftMap_gt (ρ : Measure unitInterval)
    [IsProbabilityMeasure ρ] {u w : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    1 / 2 < ((1 - u)⁻¹ * unitStieltjesTransform ρ (slitShiftMap u w)).re := by
  have h1u : 1 - u ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hu)).ne_zero
  let g : unitInterval → ℂ := fun x ↦ (1 - ((1 - (x : ℝ) : ℝ) : ℂ) * u - (x : ℝ) * w)⁻¹
  have heq_int : (1 - u)⁻¹ * unitStieltjesTransform ρ (slitShiftMap u w) = ∫ x, g x ∂ρ := by
    rw [unitStieltjesTransform_apply, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [g]; rw [← shift_denom_eq h1u, mul_inv]
  have hcont : Continuous g := Continuous.inv₀ (by fun_prop) fun x ↦ by
    have hne := slitPlane_ne_zero (one_sub_mem_slitPlane_iff.mpr
      (ball_zero_one_subset_slitPlaneOne (one_sub_convex_comb_ball hu hw x)))
    rwa [show (1 : ℂ) - (((1 - (x : ℝ) : ℝ) : ℂ) * u + ((x : ℝ) : ℂ) * w) =
      1 - ((1 - (x : ℝ) : ℝ) : ℂ) * u - (x : ℝ) * w by ring] at hne
  have hint : Integrable g ρ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_re.comp hcont).continuousOn
  have hle : (g x₀).re ≤ ∫ x, (g x).re ∂ρ := by
    simpa [integral_const, probReal_univ] using
      integral_mono (integrable_const _) hint.re fun x ↦ hx₀ (mem_univ x)
  rw [heq_int, show (∫ x, g x ∂ρ).re = ∫ x, (g x).re ∂ρ from (integral_re hint).symm]
  have hhalf := one_half_lt_re_inv_one_sub (one_sub_convex_comb_ball hu hw x₀)
  rw [show (1 : ℂ) - (((1 - (x₀ : ℝ) : ℝ) : ℂ) * u + ((x₀ : ℝ) : ℂ) * w) =
    1 - ((1 - (x₀ : ℝ) : ℝ) : ℂ) * u - (x₀ : ℝ) * w by ring] at hhalf
  exact hhalf.trans_le hle

private lemma exists_chart_universalMoebius {w : ℂ} (hw : w ∈ slitPlaneOne) :
    ∃ γ : ℂ, γ ≠ 0 ∧ ‖γ + 1‖ ≤ 1 ∧ ∃ u ∈ Metric.ball (0 : ℂ) 1, universalMoebius γ 1 u = w := by
  let γ := (w - 1) / (‖w - 1‖ : ℂ) - 1
  have hnorm_pos : (0 : ℝ) < ‖w - 1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ not_mem_slitPlaneOne_one (h ▸ hw))
  have hγ : γ ≠ 0 := fun h ↦ by
    have hmul := (div_eq_one_iff_eq (ofReal_ne_zero.mpr hnorm_pos.ne')).mp (sub_eq_zero.mp h)
    rw [show w = ((1 + ‖w - 1‖ : ℝ) : ℂ) by push_cast; linear_combination hmul,
      mem_slitPlaneOne_iff, ofReal_im, ofReal_re] at hw; simp at hw; linarith
  have hγ1 : ‖γ + 1‖ ≤ 1 := by
    dsimp [γ]; rw [sub_add_cancel, norm_div, norm_real, Real.norm_of_nonneg hnorm_pos.le,
      div_self hnorm_pos.ne']
  have hw_lt : ‖w‖ < ‖γ + w‖ := by
    rw [show γ + w = ((1 + ‖w - 1‖ : ℝ) : ℂ) * ((w - 1) / (‖w - 1‖ : ℂ)) by
        dsimp [γ]; push_cast; field_simp [ofReal_ne_zero.mpr hnorm_pos.ne']; ring,
      norm_mul, norm_real, Real.norm_of_nonneg (by positivity), norm_div, norm_real,
      Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne', mul_one]
    have hre_lt : (w - 1).re < ‖w - 1‖ := by
      by_contra! hle; have hns := normSq_eq_norm_sq (w - 1); rw [normSq_apply] at hns
      have him : (w - 1).im = 0 := by nlinarith [norm_nonneg (w - 1)]
      rcases mem_slitPlaneOne_iff.mp hw with h0 | hre
      · exact h0 (by simpa using him)
      · rw [sub_re, one_re] at hle; linarith
    refine (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [← normSq_eq_norm_sq, show normSq w = 1 + 2 * (w - 1).re + normSq (w - 1) by
      simp only [normSq_apply, sub_re, one_re, sub_im, one_im, sub_zero]; ring, normSq_eq_norm_sq]
    nlinarith [norm_nonneg (w - 1)]
  have hγw_ne : γ + w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hw_lt; linarith [norm_nonneg w]
  refine ⟨γ, hγ, hγ1, w / (γ + w),
    by rw [mem_ball_zero_iff, norm_div]; exact (div_lt_one (norm_pos_iff.mpr hγw_ne)).mpr hw_lt, ?_⟩
  rw [universalMoebius_apply, ofReal_one, one_mul,
    show 1 - w / (γ + w) = γ / (γ + w) by field_simp [hγw_ne]; ring]
  field_simp [hγw_ne, hγ]

private lemma inUnitStieltjesClass_of_moebius_test {Q : ℂ → ℂ}
    (hQ_diff : DifferentiableOn ℂ Q slitPlaneOne) (hQ0 : Q 0 = 1)
    (htest : ∀ γ : ℂ, γ ≠ 0 → ‖γ + 1‖ ≤ 1 → ∀ u ∈ Metric.ball (0 : ℂ) 1,
      1 / 2 < (Q (universalMoebius γ 1 u) / (1 - u)).re) :
    InUnitStieltjesClass Q := by
  refine inUnitStieltjesClass_iff_pick.mpr ⟨hQ_diff, hQ0, ?_, ?_⟩
  · intro z hz
    have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
    have hns_pos : 0 < normSq z := normSq_pos.mpr hz_ne; by_contra! hneg
    let ε₀ : ℝ := min (z.im / normSq z) (-(Q z).im / (|(Q z).re| + 1))
    have hε₀ : 0 < ε₀ := lt_min (div_pos hz hns_pos) (div_pos (neg_pos.mpr hneg) (by positivity))
    have hε_le : ε₀ * normSq z ≤ z.im := (le_div_iff₀ hns_pos).mp (min_le_left _ _)
    let γ : ℂ := Complex.I * (ε₀ : ℂ) * z
    have hγ_ne : γ ≠ 0 :=
      mul_ne_zero (mul_ne_zero Complex.I_ne_zero (ofReal_ne_zero.mpr hε₀.ne')) hz_ne
    have hγ1 : ‖γ + 1‖ ≤ 1 := by
      have hsq : normSq (γ + 1) ≤ 1 := by
        rw [show normSq (γ + 1) = 1 - 2 * ε₀ * z.im + ε₀ ^ 2 * normSq z by
          dsimp only [γ]; simp only [normSq_apply, add_re, add_im, one_re, one_im, mul_re, mul_im,
            Complex.I_re, Complex.I_im, ofReal_re, ofReal_im]; ring]; nlinarith
      rw [normSq_eq_norm_sq] at hsq; nlinarith [norm_nonneg (γ + 1)]
    let u : ℂ := (1 + Complex.I * (ε₀ : ℂ))⁻¹
    have h1i_ne : (1 : ℂ) + Complex.I * (ε₀ : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg re h; simp at this
    have hu_ball : u ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_inv]
      have hsq : 1 < normSq ((1 : ℂ) + Complex.I * (ε₀ : ℂ)) := by
        simp only [normSq_apply, add_re, add_im, one_re, one_im, mul_re, mul_im, Complex.I_re,
          Complex.I_im, ofReal_re, ofReal_im]; nlinarith
      rw [normSq_eq_norm_sq] at hsq
      exact inv_lt_one_of_one_lt₀ (by nlinarith [norm_nonneg ((1 : ℂ) + Complex.I * (ε₀ : ℂ))])
    have h1u : 1 - u = Complex.I * (ε₀ : ℂ) / (1 + Complex.I * (ε₀ : ℂ)) := by
      dsimp only [u]; field_simp [h1i_ne]; ring
    have hre := htest γ hγ_ne hγ1 u hu_ball
    rw [show universalMoebius γ 1 u = z by
        rw [universalMoebius_apply, ofReal_one, one_mul, h1u]
        dsimp only [γ, u]; field_simp [h1i_ne, Complex.I_ne_zero, ofReal_ne_zero.mpr hε₀.ne'],
      div_eq_mul_inv (Q z), show (1 - u)⁻¹ = 1 - Complex.I * ((ε₀⁻¹ : ℝ) : ℂ) by
        rw [h1u, inv_div, ofReal_inv]
        field_simp [Complex.I_ne_zero, ofReal_ne_zero.mpr hε₀.ne']; linear_combination Complex.I_sq,
      show (Q z * (1 - Complex.I * ((ε₀⁻¹ : ℝ) : ℂ))).re = (Q z).re + (Q z).im / ε₀ by
        simp only [mul_re, sub_re, one_re, mul_im, Complex.I_re, Complex.I_im, ofReal_re,
          ofReal_im, sub_im, one_im, div_eq_mul_inv]; ring] at hre
    have hmul_le : ε₀ * (|(Q z).re| + 1) ≤ -(Q z).im := (le_div_iff₀ (by positivity)).mp
      (min_le_right _ _)
    linarith [(div_le_iff₀ hε₀).mpr (by linarith : (Q z).im ≤ -(|(Q z).re| + 1) * ε₀),
      le_abs_self (Q z).re]
  · intro x hx
    have hparam : ∀ s : ℝ, 1 / 2 < (Q x).re * (1 - x / 2) + (Q x).im * (x * s / 2) := fun s ↦ by
      let d : ℂ := 1 + Complex.I * (s : ℂ)
      have hd_ne : d ≠ 0 := fun h ↦ by have := congrArg re h; simp [d] at this
      let γ : ℂ := (-2 : ℂ) / d; have hγ_ne : γ ≠ 0 := div_ne_zero (by norm_num) hd_ne
      have hγ1 : ‖γ + 1‖ ≤ 1 := by
        rw [show γ + 1 = -(starRingEnd ℂ d / d) by
            rw [show starRingEnd ℂ d = 1 - Complex.I * (s : ℂ) by simp [d]; ring]
            dsimp only [γ]; field_simp [hd_ne]; dsimp only [d]; ring,
          norm_neg, norm_div, norm_conj, div_self (norm_ne_zero_iff.mpr hd_ne)]
      have hlt_norm : ‖(x : ℂ)‖ < ‖γ + (x : ℂ)‖ := by
        rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
        have hre1 : (γ * starRingEnd ℂ (x : ℂ)).re = -2 * x / normSq d := by
          rw [conj_ofReal, show γ * (x : ℂ) = ((-2 * x : ℝ) : ℂ) / d by
            dsimp only [γ]; push_cast; ring, div_re]; simp [d, normSq_apply]
        have hadd : normSq (γ + (x : ℂ)) =
            normSq γ + 2 * (γ * starRingEnd ℂ (x : ℂ)).re + normSq (x : ℂ) := by
          simp only [normSq_apply, add_re, add_im, mul_re, conj_re, conj_im]; ring
        have hpos : 0 < 4 * (1 - x) / normSq d := div_pos (by linarith) (normSq_pos.mpr hd_ne)
        linarith [show normSq (γ + (x : ℂ)) - normSq (x : ℂ) = 4 * (1 - x) / normSq d by
          rw [hadd, show normSq γ = 4 / normSq d by rw [normSq_div]; norm_num, hre1]; ring]
      have hγx_ne : γ + (x : ℂ) ≠ 0 := fun h ↦ by
        rw [h, norm_zero] at hlt_norm; linarith [norm_nonneg (x : ℂ)]
      have hu_ball : (x : ℂ) / (γ + (x : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_div]
        exact (div_lt_one (norm_pos_iff.mpr hγx_ne)).mpr hlt_norm
      have hre := htest γ hγ_ne hγ1 _ hu_ball
      have h1u_x : (1 : ℂ) - (x : ℂ) / (γ + (x : ℂ)) = γ / (γ + (x : ℂ)) := by
        field_simp [hγx_ne]; ring
      rw [show universalMoebius γ 1 ((x : ℂ) / (γ + (x : ℂ))) = x by
          rw [universalMoebius_apply, ofReal_one, one_mul, h1u_x]; field_simp [hγx_ne, hγ_ne],
        div_eq_mul_inv (Q x), show (1 - (x : ℂ) / (γ + (x : ℂ)))⁻¹ =
            ((1 - x / 2 : ℝ) : ℂ) - Complex.I * ((x * s / 2 : ℝ) : ℂ) by
          rw [h1u_x, inv_div, show (γ + (x : ℂ)) / γ = 1 + (x : ℂ) / γ by field_simp [hγ_ne]]
          dsimp only [γ, d]; push_cast; field_simp; ring] at hre
      simpa [mul_re, Complex.I_re, Complex.I_im, div_eq_mul_inv] using hre
    refine ⟨?_, by have h0 := hparam 0; simp only [mul_zero, zero_div, add_zero] at h0; nlinarith⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [ofReal_zero, hQ0, one_im]
    · by_contra hne_im; let M : ℝ := |(Q x).re * (1 - x / 2)| + 1
      have hlt := hparam (-2 * M / ((Q x).im * x))
      rw [show (Q x).im * (x * (-2 * M / ((Q x).im * x)) / 2) = -M by
        field_simp [hne_im, hx0]] at hlt; linarith [le_abs_self ((Q x).re * (1 - x / 2))]

/-! ### 2. Main Hadamard closure and continuation theorems -/

/-- **Universal Hadamard Convolution Closure** (`\label{thm:ps-universal-hadamard-closure}`(ii)):
if `f` and `g` are universally prestarlike of order `α` on `Complex.slitPlaneOne`, then their
global slit-plane Hadamard product `Complex.hadamardProdSlit f g` is also universally prestarlike of
order `α`. -/
theorem isUniversallyPrestarlikeOfOrder_hadamardProdSlit {α : ℝ} {f g : ℂ → ℂ}
    (hf : IsUniversallyPrestarlikeOfOrder α f) (hg : IsUniversallyPrestarlikeOfOrder α g) :
    IsUniversallyPrestarlikeOfOrder α (hadamardProdSlit f g) := by
  have hα : α < 1 := hf.lt_one; let c : ℝ := 2 * (1 - α); have hc : 0 < c := by dsimp [c]; linarith
  have hf_norm := hf.1; have hg_norm := hg.1
  let H : ℂ → ℂ := hadamardProdSlit f g; have hH_norm := hf_norm.hadamardProdSlit hg_norm
  let F : ℂ → ℂ := ruscheweyhOpSlit c g; let F₁ : ℂ → ℂ := ruscheweyhOpSlit (c + 1) g
  have hF_norm := hg_norm.ruscheweyhOpSlit c; have hF₁_norm := hg_norm.ruscheweyhOpSlit (c + 1)
  obtain ⟨hF_ne, hT⟩ : (∀ w ∈ slitPlaneOne, dslope F 0 w ≠ 0) ∧
      InUnitStieltjesClass (fun w ↦ dslope F₁ 0 w / dslope F 0 w) := by
    have h := (isUniversallyPrestarlikeOfOrder_iff_dslope_div_inUnitStieltjesClass hα hg_norm).mp hg
    rwa [show 2 * (1 - α) = c from rfl, show 3 - 2 * α = c + 1 by dsimp [c]; ring] at h
  obtain ⟨ρ, hprob, hρ_eq⟩ := inUnitStieltjesClass_iff.mp hT
  have hQ_nhd : ∀ᶠ z in 𝓝 (0 : ℂ), dslope F₁ 0 z = unitStieltjesTransform ρ z * dslope F 0 z := by
    filter_upwards [isOpen_slitPlaneOne.mem_nhds zero_mem_slitPlaneOne] with z hz
    exact (div_eq_iff (hF_ne z hz)).mp (hρ_eq hz)
  have hF_exp : ∀ w ∈ slitPlaneOne, dslope F 0 w =
      Complex.exp (-(c : ℂ) * ∫ x : unitInterval, Complex.log (1 - w * (x : ℝ)) ∂ρ) :=
    fun w hw ↦ dslope_ruscheweyhOpSlit_eq_exp_integral_log hc.ne' hg_norm hQ_nhd hw
  have hΔH_eq :=
    ruscheweyhOpSlit_hadamardProdSlit_eqOn c hf_norm.1 hf_norm.2.1 hg_norm.1 hg_norm.2.1
  have hΔH₁_eq :=
    ruscheweyhOpSlit_hadamardProdSlit_eqOn (c + 1) hf_norm.1 hf_norm.2.1 hg_norm.1 hg_norm.2.1
  have hd_eq : ∀ (a : ℝ) (G : ℂ → ℂ),
      Set.EqOn (ruscheweyhOpSlit a H) (hadamardProdSlit f G) slitPlaneOne →
      ∀ w ∈ slitPlaneOne, dslope (ruscheweyhOpSlit a H) 0 w = dslope (hadamardProdSlit f G) 0 w :=
    fun a G heq w hw ↦ by
      by_cases hw0 : w = 0
      · subst hw0; rw [dslope_same, dslope_same,
          (heq.eventuallyEq_of_mem (isOpen_slitPlaneOne.mem_nhds zero_mem_slitPlaneOne)).deriv_eq]
      · rw [dslope_of_ne _ hw0, dslope_of_ne _ hw0, slope_def_field, slope_def_field,
          heq hw, heq zero_mem_slitPlaneOne]
  have hchart_all : ∀ γ : ℂ, γ ≠ 0 → ‖γ + 1‖ ≤ 1 → ∀ u ∈ Metric.ball (0 : ℂ) 1,
      dslope (ruscheweyhOpSlit c H) 0 (universalMoebius γ 1 u) ≠ 0 ∧
      1 / 2 < ((dslope (ruscheweyhOpSlit (c + 1) H) 0 (universalMoebius γ 1 u) /
        dslope (ruscheweyhOpSlit c H) 0 (universalMoebius γ 1 u)) / (1 - u)).re := by
    intro γ hγ hγ1 u hu
    have hω_slit :=
      mapsTo_universalMoebius_slitPlaneOne ⟨zero_le_one, le_rfl⟩ (by simpa using hγ1) hu
    let fγ : ℂ → ℂ := fun v ↦ γ⁻¹ * f (universalMoebius γ 1 v)
    have hfγ_pre : IsPrestarlikeOfOrder α fγ :=
      hf.2 1 ⟨zero_le_one, le_rfl⟩ γ hγ (by simpa using hγ1)
    let K_exp : ℂ → ℂ := fun w ↦
      Complex.exp (-(c : ℂ) * ∫ x : unitInterval, Complex.log (1 - w * (x : ℝ)) ∂ρ)
    let M_u : ℂ → ℂ := fun z ↦ z * (K_exp (slitShiftMap u z) / K_exp (slitShiftMap u 0))
    have hM_star : IsStarlikeOfOrder α M_u := by
      have h := shifted_starlike_mem_isStarlikeOfOrder (ρ := ρ) hc hu
      rwa [show 1 - c / 2 = α by dsimp [c]; ring] at h
    have hK0_ne : K_exp (slitShiftMap u 0) ≠ 0 := Complex.exp_ne_zero _
    have hM_dslope (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
        K_exp (slitShiftMap u 0) * dslope M_u 0 z = dslope F 0 (slitShiftMap u z) := by
      have hid : dslope M_u 0 z = K_exp (slitShiftMap u z) / K_exp (slitShiftMap u 0) := by
        by_cases hz0 : z = 0
        · subst hz0; rw [dslope_same, hM_star.1.2.2, div_self hK0_ne]
        · rw [dslope_of_ne _ hz0, slope_def_field, hM_star.1.2.1, sub_zero, sub_zero]
          exact mul_div_cancel_left₀ _ hz0
      rw [hid, mul_div_cancel₀ _ hK0_ne, hF_exp _ (mapsTo_slitShiftMap_slitPlaneOne hu hz)]
    have hdM_diff : DifferentiableOn ℂ (dslope M_u 0) (Metric.ball 0 1) :=
      (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hM_star.1.1
    have hmul_M : (fun z ↦ z * dslope M_u 0 z) = M_u := funext fun z ↦ by
      have hs := sub_smul_dslope M_u 0 z; rwa [sub_zero, smul_eq_mul, hM_star.1.2.1, sub_zero] at hs
    have hΔH_chart : dslope (ruscheweyhOpSlit c H) 0 (universalMoebius γ 1 u) =
        K_exp (slitShiftMap u 0) * dslope (hadamardProd fγ M_u) 0 u := by
      rw [hd_eq c F hΔH_eq _ hω_slit, dslope_hadamardProdSlit_comp_universalMoebius
          hf_norm.1 hf_norm.2.1 hF_norm.1 hF_norm.2.1 hγ hγ1 hu,
        hadamardEval_congr fun z hz ↦ (hM_dslope z hz).symm,
        hadamardEval_const_mul (K_exp (slitShiftMap u 0)) hfγ_pre.1.1 hdM_diff hu,
        hadamardEval_apply, hmul_M]
    let h_u : ℂ → ℂ := fun z ↦ (1 - u)⁻¹ * unitStieltjesTransform ρ (slitShiftMap u z)
    have hh_diff : DifferentiableOn ℂ h_u (Metric.ball 0 1) :=
      (differentiableOn_const (1 - u)⁻¹).mul ((differentiableOn_unitStieltjesTransform ρ).comp
        (differentiableOn_slitShiftMap u _) (mapsTo_slitShiftMap_slitPlaneOne hu))
    have h1u : 1 - u ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hu)).ne_zero
    have hF₁_shift (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope F₁ 0 (slitShiftMap u z) =
        (K_exp (slitShiftMap u 0) * (1 - u)) * (dslope M_u 0 z * h_u z) := by
      have hz_slit := mapsTo_slitShiftMap_slitPlaneOne hu hz
      rw [(div_eq_iff (hF_ne _ hz_slit)).mp (hρ_eq hz_slit), ← hM_dslope z hz]
      dsimp [h_u]; field_simp [h1u]
    have hΔH₁_chart : dslope (ruscheweyhOpSlit (c + 1) H) 0 (universalMoebius γ 1 u) / (1 - u) =
        K_exp (slitShiftMap u 0) * dslope (hadamardProd fγ (fun w ↦ M_u w * h_u w)) 0 u := by
      have hprod_diff : DifferentiableOn ℂ (fun z ↦ dslope M_u 0 z * h_u z) (Metric.ball 0 1) :=
        hdM_diff.mul hh_diff
      rw [hd_eq (c + 1) F₁ hΔH₁_eq _ hω_slit, dslope_hadamardProdSlit_comp_universalMoebius
          hf_norm.1 hf_norm.2.1 hF₁_norm.1 hF₁_norm.2.1 hγ hγ1 hu, hadamardEval_congr hF₁_shift,
        hadamardEval_const_mul (K_exp (slitShiftMap u 0) * (1 - u)) hfγ_pre.1.1 hprod_diff hu]
      have heval_eq : hadamardEval fγ u (fun z ↦ dslope M_u 0 z * h_u z) =
          dslope (hadamardProd fγ (fun w ↦ M_u w * h_u w)) 0 u := by
        rw [hadamardEval_apply]; congr 2; ext z
        have hs := sub_smul_dslope M_u 0 z
        rw [sub_zero, smul_eq_mul, hM_star.1.2.1, sub_zero] at hs; rw [← mul_assoc, hs]
      rw [heval_eq]; field_simp [h1u]
    refine ⟨?_, ?_⟩
    · rw [hΔH_chart]; exact mul_ne_zero hK0_ne (dslope_hadamardProd_ne_zero hfγ_pre hM_star hu)
    · rw [div_right_comm, hΔH₁_chart, hΔH_chart, mul_div_mul_left _ _ hK0_ne]
      exact re_dslope_hadamardProd_mul_div_gt_of_gt hfγ_pre hM_star hh_diff
        (fun w hw ↦ re_inv_one_sub_mul_unitStieltjesTransform_slitShiftMap_gt ρ hu hw) hu
  have hne_all : ∀ w ∈ slitPlaneOne, dslope (ruscheweyhOpSlit c H) 0 w ≠ 0 := fun w hw ↦ by
    obtain ⟨γ, hγ, hγ1, u, hu, hω⟩ := exists_chart_universalMoebius hw
    have h1 := (hchart_all γ hγ hγ1 u hu).1; rwa [hω] at h1
  have hQ0 : dslope (ruscheweyhOpSlit (c + 1) H) 0 0 / dslope (ruscheweyhOpSlit c H) 0 0 = 1 := by
    rw [dslope_same, dslope_same, (hH_norm.ruscheweyhOpSlit (c + 1)).2.2,
      (hH_norm.ruscheweyhOpSlit c).2.2, div_one]
  have hQ_diff : DifferentiableOn ℂ
      (fun w ↦ dslope (ruscheweyhOpSlit (c + 1) H) 0 w / dslope (ruscheweyhOpSlit c H) 0 w)
      slitPlaneOne :=
    ((differentiableOn_dslope (isOpen_slitPlaneOne.mem_nhds zero_mem_slitPlaneOne)).mpr
      (differentiableOn_ruscheweyhOpSlit (c + 1) hH_norm.1 hH_norm.2.1)).div
      ((differentiableOn_dslope (isOpen_slitPlaneOne.mem_nhds zero_mem_slitPlaneOne)).mpr
        (differentiableOn_ruscheweyhOpSlit c hH_norm.1 hH_norm.2.1)) hne_all
  refine isUniversallyPrestarlikeOfOrder_iff_dslope_div_inUnitStieltjesClass hα hH_norm |>.mpr ?_
  rw [show 2 * (1 - α) = c from rfl, show 3 - 2 * α = c + 1 by dsimp [c]; ring]
  exact ⟨hne_all, inUnitStieltjesClass_of_moebius_test hQ_diff hQ0
    fun γ hγ hγ1 u hu ↦ (hchart_all γ hγ hγ1 u hu).2⟩

/-- Existence and uniqueness of the slit-plane analytic continuation of
`Complex.hadamardProd f g` inside `Complex.IsUniversallyPrestarlikeOfOrder α`. -/
theorem existsUnique_continuation_hadamardProd_of_isUniversallyPrestarlikeOfOrder
    {α : ℝ} {f g : ℂ → ℂ} (hf : IsUniversallyPrestarlikeOfOrder α f)
    (hg : IsUniversallyPrestarlikeOfOrder α g) :
    ∃ H : ℂ → ℂ, IsUniversallyPrestarlikeOfOrder α H ∧
      Set.EqOn H (hadamardProd f g) (Metric.ball 0 1) ∧
      ∀ H' : ℂ → ℂ, DifferentiableOn ℂ H' slitPlaneOne →
        Set.EqOn H' (hadamardProd f g) (Metric.ball 0 1) → Set.EqOn H' H slitPlaneOne :=
  ⟨hadamardProdSlit f g, isUniversallyPrestarlikeOfOrder_hadamardProdSlit hf hg,
    hadamardProdSlit_eqOn_ball hf.1.1 hf.1.2.1 hg.1.1 hg.1.2.1,
    fun _ hH' heq ↦ hadamardProdSlit_eqOn_of_eqOn_ball hf.1.1 hf.1.2.1 hg.1.1 hg.1.2.1 hH' heq⟩

/-- Existential form of universal prestarlike Hadamard closure: for
`f, g ∈ IsUniversallyPrestarlikeOfOrder α`, there exists `H ∈ IsUniversallyPrestarlikeOfOrder α`
agreeing with `hadamardProd f g` on `Metric.ball (0 : ℂ) 1`. -/
theorem exists_isUniversallyPrestarlikeOfOrder_hadamardProd_eqOn {α : ℝ} {f g : ℂ → ℂ}
    (hf : IsUniversallyPrestarlikeOfOrder α f) (hg : IsUniversallyPrestarlikeOfOrder α g) :
    ∃ H : ℂ → ℂ, IsUniversallyPrestarlikeOfOrder α H ∧
      Set.EqOn H (hadamardProd f g) (Metric.ball 0 1) :=
  ⟨hadamardProdSlit f g, isUniversallyPrestarlikeOfOrder_hadamardProdSlit hf hg,
    hadamardProdSlit_eqOn_ball hf.1.1 hf.1.2.1 hg.1.1 hg.1.2.1⟩

/-- Mixed disc convolution action: if `f ∈ IsUniversallyPrestarlikeOfOrder α` and
`g ∈ IsPrestarlikeOfOrder α`, then `hadamardProd f g ∈ IsPrestarlikeOfOrder α`. -/
theorem IsUniversallyPrestarlikeOfOrder.hadamardProd_isPrestarlikeOfOrder {α : ℝ} {f g : ℂ → ℂ}
    (hf : IsUniversallyPrestarlikeOfOrder α f) (hg : IsPrestarlikeOfOrder α g) :
    IsPrestarlikeOfOrder α (hadamardProd f g) :=
  hf.isPrestarlikeOfOrder.hadamardProd hg

/-! ### 3. Concrete positive and negative witnesses -/

/-- Positive witness: `hadamardProdSlit (ruscheweyhKernel 1) (ruscheweyhKernel 1)` belongs to
`IsUniversallyPrestarlikeOfOrder α` for every `α < 1`. -/
theorem isUniversallyPrestarlikeOfOrder_hadamardProdSlit_ruscheweyhKernel_one
    {α : ℝ} (hα : α < 1) :
    IsUniversallyPrestarlikeOfOrder α
      (hadamardProdSlit (ruscheweyhKernel 1) (ruscheweyhKernel 1)) :=
  isUniversallyPrestarlikeOfOrder_hadamardProdSlit
    (isUniversallyPrestarlikeOfOrder_ruscheweyhKernel_one hα)
    (isUniversallyPrestarlikeOfOrder_ruscheweyhKernel_one hα)

/-- Sharpness witness: convolving `ruscheweyhKernel 1` with `z ↦ z + 2 z ^ 2` leaves
`IsUniversallyPrestarlikeOfOrder α` for every `α : ℝ`. -/
theorem not_isUniversallyPrestarlikeOfOrder_hadamardProd_add_two_mul_sq (α : ℝ) :
    ¬ IsUniversallyPrestarlikeOfOrder α
      (hadamardProd (ruscheweyhKernel 1) (fun z : ℂ ↦ z + 2 * z ^ 2)) := by
  intro h
  exact not_isPrestarlikeOfOrder_add_two_mul_sq α <| h.isPrestarlikeOfOrder.congr fun z hz ↦
    ruscheweyhOp_one_eqOn (differentiableOn_id.add
      ((differentiableOn_const 2).mul (differentiableOn_id.pow 2))) (by simp) hz

end Complex

end
