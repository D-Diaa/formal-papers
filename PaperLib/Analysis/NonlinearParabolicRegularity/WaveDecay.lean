module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Barriers
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Domain
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Predicates

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Bistable Reaction Bounds and Traveling-Wave Derivative Decay

Under standard Lean axioms, elementary calculus properties of admissible invading bistable
nonlinearities
`IsAdmissibleInvadingBistable f θ` and positively invading traveling waves
`IsPosInvadingBistableWave f φ c`: global Lipschitz and endpoint negative-slope bounds for `f` on
`[0, 1]`, `C²` regularity of `φ`, uniform boundedness and bilateral vanishing of `φ'`, positive
lower bounds for `φ'` on compact intervals, and exponential right-tail decay of `1 - φ` and `φ'`.

## Main declarations

* `TauCeti.PDE.exists_lipschitz_and_endpoint_neg_slope`: Lipschitz constant and strict negative
  slope near `0` and `1` for any admissible invading bistable reaction.
* `TauCeti.PDE.wave_contDiff_two`: `ContDiff ℝ 2 φ` for a positively invading bistable wave.
* `TauCeti.PDE.wave_deriv_le_add_sup_reaction`: unit-interval upper bound on `deriv φ z`.
* `TauCeti.PDE.exists_wave_deriv_bound`: global positive upper bound on `deriv φ` and Lipschitz
  estimate for `φ`.
* `TauCeti.PDE.tendsto_deriv_wave_atTop` and `TauCeti.PDE.tendsto_deriv_wave_atBot`: bilateral
  vanishing of `deriv φ` at `±∞`.
* `TauCeti.PDE.exists_exp_decay_wave_deriv`: exponential right-tail decay of `deriv φ` on `[0, ∞)`.
* `TauCeti.PDE.exists_pos_lower_bound_deriv_wave`: uniform positive lower bound of `deriv φ` on
  any compact interval `[a, b]`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Set Topology

/-! ### Reaction bounds on `[0, 1]` -/

section ReactionBounds

private lemma hasDerivAt_of_contDiffOn_Ioo {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 1))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt f (derivWithin f (Icc 0 1) u) u := by
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
  have hdw : DifferentiableWithinAt ℝ f (Icc 0 1) u :=
    (hf.differentiableOn (by decide)) u ⟨hu.1.le, hu.2.le⟩
  have hd : DifferentiableAt ℝ f u := hdw.differentiableAt hnhds
  simpa [derivWithin_of_mem_nhds hnhds] using hd.hasDerivAt

private lemma sub_le_mul_of_derivWithin_le {f : ℝ → ℝ} {a b C : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hbound : ∀ x ∈ Ioo a b, derivWithin f (Icc 0 1) x ≤ C)
    {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
    f v - f u ≤ C * (v - u) := by
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := fun x hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hcont : ContinuousOn f (Icc a b) := hf.continuousOn.mono hsub
  have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) := by
    rw [interior_Icc]
    exact fun x hx ↦ (hasDerivAt_of_contDiffOn_Ioo hf
      ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩).differentiableAt.differentiableWithinAt
  have hderiv : ∀ x ∈ interior (Icc a b), deriv f x ≤ C := by
    rw [interior_Icc]
    intro x hx
    rw [(hasDerivAt_of_contDiffOn_Ioo hf ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩).deriv]
    exact hbound x hx
  exact (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hcont hdiff hderiv u hu v hv huv

/-- Every admissible invading bistable nonlinearity `f` is Lipschitz on `[0, 1]` and has strictly
negative slope `≤ -2 * γ` on collar intervals `[0, 2 * η₀]` and `[1 - 2 * η₀, 1]`. -/
theorem exists_lipschitz_and_endpoint_neg_slope {f : ℝ → ℝ} {θ : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) :
    ∃ L_f γ η₀ : ℝ, 0 < L_f ∧ 0 < γ ∧ 0 < η₀ ∧ η₀ < 1 / 4 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |f u - f v| ≤ L_f * |u - v|) ∧
      (∀ u ∈ Icc (0 : ℝ) (2 * η₀), ∀ v ∈ Icc (0 : ℝ) (2 * η₀), u ≤ v →
        f v - f u ≤ -(2 * γ) * (v - u)) ∧
      (∀ u ∈ Icc (1 - 2 * η₀) 1, ∀ v ∈ Icc (1 - 2 * η₀) 1, u ≤ v →
        f v - f u ≤ -(2 * γ) * (v - u)) := by
  obtain ⟨_, _, hf_c2, _, _, hd0, hd1, _, _, _⟩ := isAdmissibleInvadingBistable_iff.mp hf
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hd_cont : ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    hf_c2.continuousOn_derivWithin hud (by decide)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
  let L_f : ℝ := max M 0 + 1
  have hL_pos : 0 < L_f := by positivity
  have hlip : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |f u - f v| ≤ L_f * |u - v| := by
    have hupper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u ≤ v →
        |f v - f u| ≤ L_f * (v - u) := by
      intro u hu v hv huv
      have h1 : f v - f u ≤ L_f * (v - u) :=
        sub_le_mul_of_derivWithin_le hf_c2 le_rfl le_rfl (fun x hx ↦ by
          have hb := hM x ⟨hx.1.le, hx.2.le⟩
          rw [Real.norm_eq_abs] at hb
          linarith [le_abs_self (derivWithin f (Icc 0 1) x), le_max_left M 0]) hu hv huv
      have h2 : (-f) v - (-f) u ≤ L_f * (v - u) :=
        sub_le_mul_of_derivWithin_le hf_c2.neg le_rfl le_rfl (fun x hx ↦ by
          have hb := hM x ⟨hx.1.le, hx.2.le⟩
          rw [Real.norm_eq_abs] at hb
          have hneg : derivWithin (fun y ↦ -f y) (Icc 0 1) x = -derivWithin f (Icc 0 1) x := by
            have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
            rw [derivWithin_of_mem_nhds hnhds, derivWithin_of_mem_nhds hnhds, deriv.fun_neg]
          rw [hneg]
          linarith [neg_le_abs (derivWithin f (Icc 0 1) x), le_max_left M 0]) hu hv huv
      rw [abs_le]
      simp only [Pi.neg_apply] at h2
      exact ⟨by linarith, h1⟩
    intro u hu v hv
    rcases le_total u v with huv | hvu
    · rw [abs_sub_comm, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
      exact hupper u hu v hv huv
    · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact hupper v hv u hu hvu
  let γ : ℝ := min (-derivWithin f (Icc 0 1) 0) (-derivWithin f (Icc 0 1) 1) / 4
  have hγ_pos : 0 < γ := by
    have : 0 < min (-derivWithin f (Icc 0 1) 0) (-derivWithin f (Icc 0 1) 1) :=
      lt_min (by linarith) (by linarith)
    positivity
  have hd0_lt : derivWithin f (Icc 0 1) 0 < -(2 * γ) := by
    have hmin : min (-derivWithin f (Icc 0 1) 0) (-derivWithin f (Icc 0 1) 1) ≤
        -derivWithin f (Icc 0 1) 0 := min_le_left _ _
    dsimp only [γ]; linarith
  have hd1_lt : derivWithin f (Icc 0 1) 1 < -(2 * γ) := by
    have hmin : min (-derivWithin f (Icc 0 1) 0) (-derivWithin f (Icc 0 1) 1) ≤
        -derivWithin f (Icc 0 1) 1 := min_le_right _ _
    dsimp only [γ]; linarith
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hd_cont 0 ⟨le_rfl, zero_le_one⟩).eventually (gt_mem_nhds hd0_lt))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hd_cont 1 ⟨zero_le_one, le_rfl⟩).eventually (gt_mem_nhds hd1_lt))
  let η₀ : ℝ := min (1 / 8) (min (δ₀ / 4) (δ₁ / 4))
  have hη₀_pos : 0 < η₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hη₀_lt : η₀ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have h2η₀_le1 : 2 * η₀ ≤ 1 := by linarith
  have h1m2η₀_nonneg : 0 ≤ 1 - 2 * η₀ := by linarith
  refine ⟨L_f, γ, η₀, hL_pos, hγ_pos, hη₀_pos, hη₀_lt, hlip, ?_, ?_⟩
  · intro u hu v hv huv
    refine sub_le_mul_of_derivWithin_le hf_c2 le_rfl h2η₀_le1 (fun x hx ↦ ?_) hu hv huv
    have hx_dist : x ∈ Metric.ball 0 δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
      have : η₀ ≤ δ₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [hx.2]
    exact (hδ₀ ⟨hx_dist, ⟨hx.1.le, hx.2.le.trans h2η₀_le1⟩⟩).le
  · intro u hu v hv huv
    refine sub_le_mul_of_derivWithin_le hf_c2 h1m2η₀_nonneg le_rfl (fun x hx ↦ ?_) hu hv huv
    have hx_dist : x ∈ Metric.ball 1 δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
      have : η₀ ≤ δ₁ / 4 := (min_le_right _ _).trans (min_le_right _ _)
      linarith [hx.1]
    exact (hδ₁ ⟨hx_dist, ⟨h1m2η₀_nonneg.trans hx.1.le, hx.2.le⟩⟩).le

end ReactionBounds

/-! ### Regularity, bounds, and decay of traveling waves -/

section WaveProperties

/-- Every positively invading bistable wave profile `φ` for an admissible reaction `f` is `C²`. -/
theorem wave_contDiff_two {f φ : ℝ → ℝ} {θ c : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) (hφ : IsPosInvadingBistableWave f φ c) :
    ContDiff ℝ 2 φ := by
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    (isAdmissibleInvadingBistable_iff.mp hf).2.2.1.continuousOn
  obtain ⟨_, hφd, hdφd, hode, hmem, _, _, _⟩ := isPosInvadingBistableWave_iff.mp hφ
  have hd2_cont : Continuous (deriv (deriv φ)) := by
    rw [show deriv (deriv φ) = fun z ↦ c * deriv φ z - f (φ z) from
      funext fun z ↦ by linarith [hode z]]
    exact (continuous_const.mul hdφd.continuous).sub
      (hf_cont.comp_continuous hφd.continuous fun z ↦ ⟨(hmem z).1.le, (hmem z).2.le⟩)
  exact contDiff_succ_iff_deriv.mpr ⟨hφd, fun h ↦ by simp at h,
    contDiff_succ_iff_deriv.mpr ⟨hdφd, fun h ↦ by simp at h, contDiff_zero.mpr hd2_cont⟩⟩

/-- Unit-interval upper bound on `deriv φ z`: `deriv φ z ≤ (φ (z + 1) - φ z) + M_loc` whenever
`|f (φ s)| ≤ M_loc` on `[z, z + 1]`. -/
theorem wave_deriv_le_add_sup_reaction {f φ : ℝ → ℝ} {c : ℝ}
    (hφ : IsPosInvadingBistableWave f φ c) {z M_loc : ℝ}
    (hM_nonneg : 0 ≤ M_loc) (hM : ∀ s ∈ Icc z (z + 1), |f (φ s)| ≤ M_loc) :
    deriv φ z ≤ (φ (z + 1) - φ z) + M_loc := by
  obtain ⟨hc, hφd, hdφd, hode, _, hd_pos, _, _⟩ := isPosInvadingBistableWave_iff.mp hφ
  obtain ⟨z₀, hz₀, hslope⟩ := exists_deriv_eq_slope φ (by linarith : z < z + 1)
    hφd.continuous.continuousOn (fun s _ ↦ (hφd s).differentiableWithinAt)
  have hφ'z₀ : deriv φ z₀ = φ (z + 1) - φ z := by
    simpa [add_sub_cancel_left] using hslope
  let h : ℝ → ℝ := fun s ↦ Real.exp (-c * s) * deriv φ s
  have hh_deriv : ∀ s : ℝ, HasDerivAt h (-Real.exp (-c * s) * f (φ s)) s := fun s ↦ by
    have he : HasDerivAt (fun r ↦ Real.exp (-c * r)) (Real.exp (-c * s) * (-c)) s := by
      simpa using (((hasDerivAt_id s).const_mul (-c)).exp)
    refine (he.mul (hdφd s).hasDerivAt).congr_deriv ?_
    linear_combination Real.exp (-c * s) * hode s
  have hmvt := (convex_Icc z z₀).norm_image_sub_le_of_norm_deriv_le
    (fun s _ ↦ (hh_deriv s).differentiableAt)
    (fun s hs ↦ by
      rw [(hh_deriv s).deriv, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (Real.exp_pos (-c * s))]
      have hsub : s ∈ Icc z (z + 1) := ⟨hs.1, hs.2.trans hz₀.2.le⟩
      have hexp_le : Real.exp (-c * s) ≤ Real.exp (-c * z) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.1])
      exact mul_le_mul hexp_le (hM s hsub) (abs_nonneg _) (Real.exp_pos _).le)
    (left_mem_Icc.mpr hz₀.1.le) (right_mem_Icc.mpr hz₀.1.le)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hz₀.1.le)] at hmvt
  have hdiff : h z - h z₀ ≤ Real.exp (-c * z) * M_loc := by
    have h1 : h z - h z₀ ≤ |h z₀ - h z| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have h2 : Real.exp (-c * z) * M_loc * (z₀ - z) ≤ Real.exp (-c * z) * M_loc :=
      mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le hM_nonneg) (by linarith [hz₀.2])
    exact h1.trans (hmvt.trans h2)
  have hexp_z₀ : Real.exp (-c * z₀) ≤ Real.exp (-c * z) :=
    Real.exp_le_exp.mpr (by nlinarith [hz₀.1])
  have hhz₀_le : h z₀ ≤ Real.exp (-c * z) * (φ (z + 1) - φ z) := by
    dsimp only [h]; rw [hφ'z₀]
    have hpos : 0 ≤ φ (z + 1) - φ z := by rw [← hφ'z₀]; exact (hd_pos z₀).le
    exact mul_le_mul_of_nonneg_right hexp_z₀ hpos
  have htot : Real.exp (-c * z) * deriv φ z ≤
      Real.exp (-c * z) * ((φ (z + 1) - φ z) + M_loc) := by
    dsimp only [h] at hdiff; linarith
  exact le_of_mul_le_mul_left htot (Real.exp_pos (-c * z))

/-- Global upper bound on `deriv φ` and global Lipschitz bound for `φ`. -/
theorem exists_wave_deriv_bound {f φ : ℝ → ℝ} {θ c : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) (hφ : IsPosInvadingBistableWave f φ c) :
    ∃ M > 0, (∀ z : ℝ, deriv φ z ≤ M) ∧
      (∀ z₁ z₂ : ℝ, |φ z₁ - φ z₂| ≤ M * |z₁ - z₂|) := by
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    (isAdmissibleInvadingBistable_iff.mp hf).2.2.1.continuousOn
  obtain ⟨M_f, hM_f⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  obtain ⟨_, hφd, _, _, hmem, hd_pos, _, _⟩ := isPosInvadingBistableWave_iff.mp hφ
  let M : ℝ := max M_f 0 + 2
  have hM_pos : 0 < M := by positivity
  have hbound : ∀ z : ℝ, deriv φ z ≤ M := fun z ↦ by
    have hloc := wave_deriv_le_add_sup_reaction hφ (z := z) (le_max_right M_f 0) fun s _ ↦ by
      have hm := hmem s
      exact (by simpa [Real.norm_eq_abs] using hM_f (φ s) ⟨hm.1.le, hm.2.le⟩ :
        |f (φ s)| ≤ M_f).trans (le_max_left M_f 0)
    have hm1 := hmem (z + 1); have hm0 := hmem z
    dsimp only [M]; linarith [hm1.2, hm0.1]
  refine ⟨M, hM_pos, hbound, fun z₁ z₂ ↦ ?_⟩
  have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hφd z)
    (fun z _ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hd_pos z)]
      exact hbound z) (mem_univ z₂) (mem_univ z₁)
  simpa [Real.norm_eq_abs] using hmvt

/-- Vanishing of `deriv φ z` as `z → +∞`. -/
theorem tendsto_deriv_wave_atTop {f φ : ℝ → ℝ} {θ c : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) (hφ : IsPosInvadingBistableWave f φ c) :
    Tendsto (deriv φ) atTop (𝓝 0) := by
  obtain ⟨L_f, _, _, hL_pos, _, _, _, hlip, _, _⟩ := exists_lipschitz_and_endpoint_neg_slope hf
  have hf1 : f 1 = 0 := (isAdmissibleInvadingBistable_iff.mp hf).2.2.2.2.1
  obtain ⟨_, _, _, _, hmem, hd_pos, _, htop⟩ := isPosInvadingBistableWave_iff.mp hφ
  have hmono : Monotone φ := (strictMono_of_deriv_pos hd_pos).monotone
  refine squeeze_zero (g := fun z ↦ (φ (z + 1) - φ z) + L_f * (1 - φ z))
    (fun z ↦ (hd_pos z).le) (fun z ↦ ?_) ?_
  · exact wave_deriv_le_add_sup_reaction hφ
      (mul_nonneg hL_pos.le (sub_nonneg.mpr (hmem z).2.le))
      (fun s hs ↦ by
        have hm := hmem s
        have h1 := hlip (φ s) ⟨hm.1.le, hm.2.le⟩ 1 ⟨zero_le_one, le_rfl⟩
        rw [hf1, sub_zero, abs_of_neg (sub_neg.mpr hm.2)] at h1
        have hle : 1 - φ s ≤ 1 - φ z := by linarith [hmono hs.1]
        nlinarith)
  · have h1 : Tendsto (fun z ↦ φ (z + 1) - φ z) atTop (𝓝 (1 - 1)) :=
      (htop.comp (tendsto_id.atTop_add tendsto_const_nhds)).sub htop
    have h2 : Tendsto (fun z ↦ L_f * (1 - φ z)) atTop (𝓝 (L_f * (1 - 1))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub htop)
    simpa using h1.add h2

/-- Vanishing of `deriv φ z` as `z → -∞`. -/
theorem tendsto_deriv_wave_atBot {f φ : ℝ → ℝ} {θ c : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) (hφ : IsPosInvadingBistableWave f φ c) :
    Tendsto (deriv φ) atBot (𝓝 0) := by
  obtain ⟨L_f, _, _, hL_pos, _, _, _, hlip, _, _⟩ := exists_lipschitz_and_endpoint_neg_slope hf
  have hf0 : f 0 = 0 := (isAdmissibleInvadingBistable_iff.mp hf).2.2.2.1
  obtain ⟨_, _, _, _, hmem, hd_pos, hbot, _⟩ := isPosInvadingBistableWave_iff.mp hφ
  have hmono : Monotone φ := (strictMono_of_deriv_pos hd_pos).monotone
  refine squeeze_zero (g := fun z ↦ (φ (z + 1) - φ z) + L_f * φ (z + 1))
    (fun z ↦ (hd_pos z).le) (fun z ↦ ?_) ?_
  · exact wave_deriv_le_add_sup_reaction hφ
      (mul_nonneg hL_pos.le (hmem (z + 1)).1.le)
      (fun s hs ↦ by
        have hm := hmem s
        have h1 := hlip (φ s) ⟨hm.1.le, hm.2.le⟩ 0 ⟨le_rfl, zero_le_one⟩
        rw [hf0, sub_zero, sub_zero, abs_of_pos hm.1] at h1
        have hle : φ s ≤ φ (z + 1) := hmono hs.2
        nlinarith)
  · have h1 : Tendsto (fun z ↦ φ (z + 1) - φ z) atBot (𝓝 (0 - 0)) :=
      (hbot.comp (tendsto_id.atBot_add tendsto_const_nhds)).sub hbot
    have h2 : Tendsto (fun z ↦ L_f * φ (z + 1)) atBot (𝓝 (L_f * 0)) :=
      tendsto_const_nhds.mul (hbot.comp (tendsto_id.atBot_add tendsto_const_nhds))
    simpa using h1.add h2

private lemma second_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} {z : ℝ}
    (hg1 : Differentiable ℝ g) (hg2 : DifferentiableAt ℝ (deriv g) z)
    (hmax : IsLocalMax g z) : deriv (deriv g) z ≤ 0 := by
  by_contra! hpos
  have hd0 : deriv g z = 0 := hmax.deriv_eq_zero
  have hslope : Tendsto (fun x ↦ (deriv g x - deriv g z) / (x - z))
      (𝓝[>] z) (𝓝 (deriv (deriv g) z)) :=
    ((hasDerivAt_iff_tendsto_slope.mp hg2.hasDerivAt).mono_left
      (nhdsWithin_mono z fun x (hx : x ∈ Ioi z) ↦ ne_of_gt hx)).congr
      (fun x ↦ slope_def_field (deriv g) z x)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.mp
    (hslope.eventually (lt_mem_nhds hpos))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hmax
  let ε : ℝ := min δ₁ δ₂ / 2
  have hε_pos : 0 < ε := half_pos (lt_min hδ₁_pos hδ₂_pos)
  have hgt : g z < g (z + ε) := by
    obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope g (by linarith : z < z + ε)
      hg1.continuous.continuousOn (fun x _ ↦ (hg1 x).differentiableWithinAt)
    have hξ_dist : ξ ∈ Metric.ball z δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
      have : ε < δ₁ := by dsimp [ε]; linarith [min_le_left δ₁ δ₂]
      linarith [hξ.2]
    have hq_pos : 0 < (deriv g ξ - deriv g z) / (ξ - z) := hδ₁ ⟨hξ_dist, hξ.1⟩
    rw [hd0, sub_zero] at hq_pos
    have hd_pos : 0 < deriv g ξ := (div_pos_iff_of_pos_right (sub_pos.mpr hξ.1)).mp hq_pos
    rw [hmv, add_sub_cancel_left] at hd_pos
    have hnum_pos : 0 < g (z + ε) - g z := (div_pos_iff_of_pos_right hε_pos).mp hd_pos
    linarith
  have hle : g (z + ε) ≤ g z := hδ₂ (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
    dsimp [ε]; linarith [min_le_right δ₁ δ₂])
  linarith

/-- Exponential right-tail decay of `deriv φ` on `[0, ∞)`. -/
theorem exists_exp_decay_wave_deriv {f φ : ℝ → ℝ} {θ c : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) (hφ : IsPosInvadingBistableWave f φ c) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ z : ℝ, 0 ≤ z → deriv φ z ≤ C * Real.exp (-α * z) := by
  obtain ⟨L_f, γ, η₀, hL_pos, hγ_pos, hη₀_pos, hη₀_lt, hlip, _, hneg1⟩ :=
    exists_lipschitz_and_endpoint_neg_slope hf
  have hf1 : f 1 = 0 := (isAdmissibleInvadingBistable_iff.mp hf).2.2.2.2.1
  obtain ⟨hc, hφd, hdφd, hode, hmem, hd_pos, _, htop⟩ := isPosInvadingBistableWave_iff.mp hφ
  obtain ⟨M, hM_pos, hM_bound, _⟩ := exists_wave_deriv_bound hf hφ
  have hmono : Monotone φ := (strictMono_of_deriv_pos hd_pos).monotone
  obtain ⟨Z_raw, hZ_raw⟩ := eventually_atTop.mp
    (htop.eventually (lt_mem_nhds (by linarith : 1 - η₀ < 1)))
  let Z₀ : ℝ := max Z_raw 0
  have hZ₀_nonneg : 0 ≤ Z₀ := le_max_right _ _
  have hφ_ge : ∀ z ≥ Z₀, 1 - η₀ ≤ φ z := fun z hz ↦
    (hZ_raw z ((le_max_left _ _).trans hz)).le
  let α : ℝ := min 1 (γ / (c + 1))
  have hα_pos : 0 < α := lt_min zero_lt_one (div_pos hγ_pos (by linarith))
  have hα_quad : α ^ 2 + c * α ≤ γ := by
    have hα1 : α ≤ 1 := min_le_left _ _
    have hα2 : α ≤ γ / (c + 1) := min_le_right _ _
    have hmul : α * (c + 1) ≤ γ := (le_div_iff₀ (by linarith)).mp hα2
    nlinarith [sq_nonneg α]
  have htail : ∀ z ≥ Z₀, 1 - φ z ≤ (1 - φ Z₀) * Real.exp (-α * (z - Z₀)) := by
    let q : ℝ → ℝ := fun z ↦ (1 - φ z) - (1 - φ Z₀) * Real.exp (-α * (z - Z₀))
    have hq_d1 : ∀ z : ℝ,
        HasDerivAt q (-deriv φ z + α * (1 - φ Z₀) * Real.exp (-α * (z - Z₀))) z := fun z ↦ by
      have h1 : HasDerivAt (fun r ↦ 1 - φ r) (-deriv φ z) z :=
        (hφd z).hasDerivAt.const_sub 1
      have h2 : HasDerivAt (fun r ↦ (1 - φ Z₀) * Real.exp (-α * (r - Z₀)))
          ((1 - φ Z₀) * (Real.exp (-α * (z - Z₀)) * (-α))) z := by
        have hin : HasDerivAt (fun r ↦ -α * (r - Z₀)) (-α) z := by
          simpa using ((hasDerivAt_id z).sub_const Z₀).const_mul (-α)
        exact (hin.exp).const_mul (1 - φ Z₀)
      exact (h1.sub h2).congr_deriv (by ring)
    have hq_d1_eq : deriv q = fun z ↦ -deriv φ z + α * (1 - φ Z₀) * Real.exp (-α * (z - Z₀)) :=
      funext fun z ↦ (hq_d1 z).deriv
    have hq_d2 : ∀ z : ℝ, HasDerivAt (deriv q)
        (-deriv (deriv φ) z - α ^ 2 * (1 - φ Z₀) * Real.exp (-α * (z - Z₀))) z := fun z ↦ by
      rw [hq_d1_eq]
      have h1 : HasDerivAt (fun r ↦ -deriv φ r) (-deriv (deriv φ) z) z := (hdφd z).hasDerivAt.neg
      have h2 : HasDerivAt (fun r ↦ α * (1 - φ Z₀) * Real.exp (-α * (r - Z₀)))
          (α * (1 - φ Z₀) * (Real.exp (-α * (z - Z₀)) * (-α))) z := by
        have hin : HasDerivAt (fun r ↦ -α * (r - Z₀)) (-α) z := by
          simpa using ((hasDerivAt_id z).sub_const Z₀).const_mul (-α)
        exact (hin.exp).const_mul (α * (1 - φ Z₀))
      exact (h1.add h2).congr_deriv (by ring)
    have hq_top : Tendsto q atTop (𝓝 0) := by
      have h1 : Tendsto (fun z ↦ 1 - φ z) atTop (𝓝 (1 - 1)) := tendsto_const_nhds.sub htop
      have harg : Tendsto (fun z ↦ -α * (z - Z₀)) atTop atBot := by
        have hsub : Tendsto (fun z ↦ z - Z₀) atTop atTop :=
          tendsto_id.atTop_add tendsto_const_nhds
        have hmul : Tendsto (fun z ↦ α * (z - Z₀)) atTop atTop := hsub.const_mul_atTop hα_pos
        exact (tendsto_neg_atTop_atBot.comp hmul).congr fun z ↦ by dsimp; ring
      have h2 : Tendsto (fun z ↦ (1 - φ Z₀) * Real.exp (-α * (z - Z₀)))
          atTop (𝓝 ((1 - φ Z₀) * 0)) :=
        tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp harg)
      simpa [q] using h1.sub h2
    have hq_diff : Differentiable ℝ q := fun r ↦ (hq_d1 r).differentiableAt
    intro z hz
    by_contra! hgt
    have hqz_pos : 0 < q z := by dsimp [q]; linarith
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hq_top.eventually (gt_mem_nhds (half_pos hqz_pos)))
    let R : ℝ := max (z + 1) R₀
    have hZR : Z₀ ≤ R := by linarith [le_max_left (z + 1) R₀]
    obtain ⟨z_star, hz_mem, hz_max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hZR) hq_diff.continuous.continuousOn
    have hq_star_ge : q z ≤ q z_star :=
      isMaxOn_iff.mp hz_max z ⟨hz, by linarith [le_max_left (z + 1) R₀]⟩
    have hq_star_pos : 0 < q z_star := hqz_pos.trans_le hq_star_ge
    have hne_Z₀ : z_star ≠ Z₀ := by
      intro heq; subst heq; simp [q] at hq_star_pos
    have hne_R : z_star ≠ R := by
      intro heq; subst heq
      have hR_lt := hR₀ R (le_max_right _ _)
      linarith
    have hz_Ioo : z_star ∈ Ioo Z₀ R :=
      ⟨lt_of_le_of_ne hz_mem.1 (Ne.symm hne_Z₀), lt_of_le_of_ne hz_mem.2 hne_R⟩
    have hloc : IsLocalMax q z_star :=
      hz_max.isLocalMax (Icc_mem_nhds hz_Ioo.1 hz_Ioo.2)
    have hd1_zero : deriv q z_star = 0 := hloc.deriv_eq_zero
    have hd2_nonpos : deriv (deriv q) z_star ≤ 0 :=
      second_deriv_nonpos_of_isLocalMax (fun r ↦ (hq_d1 r).differentiableAt)
        (hq_d2 z_star).differentiableAt hloc
    have hf_ge : 2 * γ * (1 - φ z_star) ≤ f (φ z_star) := by
      have h1 := hneg1 (φ z_star) ⟨by linarith [hφ_ge z_star hz_Ioo.1.le], (hmem z_star).2.le⟩
        1 ⟨by linarith, le_rfl⟩ (hmem z_star).2.le
      rw [hf1] at h1; linarith
    have he_pos : 0 < (1 - φ Z₀) * Real.exp (-α * (z_star - Z₀)) :=
      mul_pos (sub_pos.mpr (hmem Z₀).2) (Real.exp_pos _)
    have hcomb : deriv (deriv q) z_star - c * deriv q z_star =
        f (φ z_star) - (α ^ 2 + c * α) * ((1 - φ Z₀) * Real.exp (-α * (z_star - Z₀))) := by
      rw [(hq_d2 z_star).deriv, (hq_d1 z_star).deriv]
      have := hode z_star; ring_nf; linarith
    have hpos_lhs : 0 < deriv (deriv q) z_star - c * deriv q z_star := by
      rw [hcomb]
      have h1 : γ * (1 - φ z_star) ≤ f (φ z_star) := by
        nlinarith [sub_pos.mpr (hmem z_star).2]
      have h2 : (α ^ 2 + c * α) * ((1 - φ Z₀) * Real.exp (-α * (z_star - Z₀))) ≤
          γ * ((1 - φ Z₀) * Real.exp (-α * (z_star - Z₀))) :=
        mul_le_mul_of_nonneg_right hα_quad he_pos.le
      have h3 : 0 < γ * q z_star := mul_pos hγ_pos hq_star_pos
      dsimp only [q] at h3; linarith
    rw [hd1_zero, mul_zero, sub_zero] at hpos_lhs
    linarith
  let C₁ : ℝ := (1 + L_f) * (1 - φ Z₀) * Real.exp (α * Z₀)
  let C₂ : ℝ := M * Real.exp (α * Z₀)
  let C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := lt_of_lt_of_le (mul_pos hM_pos (Real.exp_pos _)) (le_max_right _ _)
  refine ⟨α, C, hα_pos, hC_pos, fun z hz ↦ ?_⟩
  by_cases hzZ : Z₀ ≤ z
  · have hloc := wave_deriv_le_add_sup_reaction hφ
      (mul_nonneg hL_pos.le (sub_nonneg.mpr (hmem z).2.le))
      (fun s hs ↦ by
        have hm := hmem s
        have h1 := hlip (φ s) ⟨hm.1.le, hm.2.le⟩ 1 ⟨zero_le_one, le_rfl⟩
        rw [hf1, sub_zero, abs_of_neg (sub_neg.mpr hm.2)] at h1
        have hle : 1 - φ s ≤ 1 - φ z := by linarith [hmono hs.1]
        nlinarith)
    have hstep1 : deriv φ z ≤ (1 + L_f) * (1 - φ z) := by
      have hm1 := (hmem (z + 1)).2; linarith
    have hstep2 : (1 + L_f) * (1 - φ z) ≤ C₁ * Real.exp (-α * z) := by
      have ht := htail z hzZ
      have hexp : Real.exp (-α * (z - Z₀)) = Real.exp (α * Z₀) * Real.exp (-α * z) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp] at ht
      have := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1 + L_f)
      dsimp only [C₁]; linarith
    exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_pos _).le))
  · push Not at hzZ
    have hexp_le : Real.exp (-α * Z₀) ≤ Real.exp (-α * z) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1 : M ≤ C₂ * Real.exp (-α * z) := by
      dsimp only [C₂]
      calc M = M * (Real.exp (α * Z₀) * Real.exp (-α * Z₀)) := by
            rw [← Real.exp_add]; simp
        _ = (M * Real.exp (α * Z₀)) * Real.exp (-α * Z₀) := by ring
        _ ≤ (M * Real.exp (α * Z₀)) * Real.exp (-α * z) :=
            mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hM_pos.le (Real.exp_pos _).le)
    exact (hM_bound z).trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.exp_pos _).le))

/-- Uniform positive lower bound for `deriv φ` on any compact interval `[a, b]` (`a ≤ b`). -/
theorem exists_pos_lower_bound_deriv_wave {f φ : ℝ → ℝ} {c : ℝ}
    (hφ : IsPosInvadingBistableWave f φ c) {a b : ℝ} (hab : a ≤ b) :
    ∃ m > 0, ∀ z ∈ Icc a b, m ≤ deriv φ z := by
  obtain ⟨_, _, hdφd, _, _, hd_pos, _, _⟩ := isPosInvadingBistableWave_iff.mp hφ
  obtain ⟨z₀, _, hz₀_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hab) hdφd.continuous.continuousOn
  exact ⟨deriv φ z₀, hd_pos z₀, fun z hz ↦ hz₀_min hz⟩

end WaveProperties

end TauCeti.PDE

end
