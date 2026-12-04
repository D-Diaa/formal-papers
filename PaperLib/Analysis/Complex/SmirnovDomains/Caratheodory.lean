/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SmirnovDomains.Class

import TauCeti.Analysis.Complex.Conformal.Jordan.Complement
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Contour.Argument.Lift
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Proximity
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.CurveAction.Polygonal

/-!
# Carathéodory–Riemann Orientation Criterion for Rectifiable Jordan Domains

This module establishes the Carathéodory–Riemann positive-orientation theorem under standard
Lean axioms for arbitrary bounded-variation rectifiable Jordan curves in $\mathbb{C}$: if $\gamma$
is a rectifiable Jordan curve on $[a, b]$ enclosing
$\Omega = \mathrm{boundedComponent}(\gamma([a, b]))$ and has Cauchy winding integral $2\pi i$ around
at least one point $w_0 \in \Omega$, then $(\Omega, \gamma, a, b)$ is a positively oriented Jordan
domain (`PaperLib.SmirnovDomains.IsPositivelyOrientedJordanDomain`). In particular, $\Omega$ admits
a
Carathéodory–Riemann conformal homeomorphic parametrization
$\varphi : \overline{\mathbb{D}} \to \overline{\Omega}$ intertwining $\gamma$ with the standard unit
circle via a strictly increasing continuous reparametrization $\tau : [a, b] \to [0, 2\pi]$, and
has a nontrivial aperture-$2$ Stolz cone at arc-length almost every boundary point.

We also prove the orientation-sharpness witness that the open unit disc bounded by the reversed unit
circle parametrization is not positively oriented.

## Main declarations

- `PaperLib.SmirnovDomains.isPositivelyOrientedJordanDomain_of_windingNumber`: every
  bounded-variation rectifiable
  Jordan curve whose Cauchy integral $\int_\gamma (z - w_0)^{-1}\,dz$ equals $2\pi i$ at some
  interior point $w_0 \in \Omega$ defines a positively oriented Jordan domain.
- `PaperLib.SmirnovDomains.not_isPositivelyOrientedJordanDomain_reverse_unitCircleCurve`: reversing
  the standard
  unit circle parametrization destroys positive orientation on the unit disc.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.SmirnovDomains

open _root_.Complex

/-! ### 1. Stolz-cone measurability and inward-normal boundary geometry -/

section StolzConeGeometry

/-- The set of points $\zeta \in \mathbb{C}$ at which `domainStolzCone Ω 2 ζ` accumulates is a
$G_\delta$ set, hence Borel measurable. -/
private theorem measurableSet_nhdsWithin_domainStolzCone_neBot (Ω : Set ℂ) :
    MeasurableSet {ζ : ℂ | (nhdsWithin ζ (domainStolzCone Ω 2 ζ)).NeBot} := by
  have heq : {ζ : ℂ | (nhdsWithin ζ (domainStolzCone Ω 2 ζ)).NeBot} =
      ⋂ n : ℕ, ⋃ z ∈ Ω, Metric.ball z (min (1 / ((n : ℝ) + 1)) (2 * infDist z Ωᶜ)) := by
    ext ζ
    simp only [mem_ofPred_eq, ← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff,
      mem_iInter, mem_iUnion, exists_prop, Metric.mem_ball, lt_min_iff]
    constructor
    · intro hcl n
      have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨z, hz_stolz, hz_dist⟩ := hcl (1 / ((n : ℝ) + 1)) hn
      rw [mem_domainStolzCone_iff] at hz_stolz
      exact ⟨z, hz_stolz.1, hz_dist, by rw [dist_comm, dist_eq_norm]; exact hz_stolz.2⟩
    · intro hall ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨z, hzΩ, hdist_n, hdist_inf⟩ := hall n
      refine ⟨z, mem_domainStolzCone_iff.mpr ⟨hzΩ, ?_⟩, hdist_n.trans hn⟩
      rwa [← dist_eq_norm, dist_comm]
  rw [heq]
  exact MeasurableSet.iInter fun _ ↦
    (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).measurableSet

/-- Any open ball around an interior point $w \in \mathrm{boundedComponent}(\Gamma)$ that avoids
$\Gamma$ lies entirely inside $\mathrm{boundedComponent}(\Gamma)$, giving a lower bound on
$\mathrm{dist}(w, \Omega^c)$. -/
private theorem le_infDist_compl_boundedComponent_of_forall_le {Γ : Set ℂ} {w : ℂ} {r : ℝ}
    (hw : w ∈ boundedComponent Γ) (hΓ_ne : Γ.Nonempty) (hr : 0 ≤ r)
    (hdist : ∀ ζ ∈ Γ, r ≤ ‖w - ζ‖) :
    r ≤ infDist w (boundedComponent Γ)ᶜ := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · exact infDist_nonneg
  obtain ⟨ζ₀, hζ₀⟩ := hΓ_ne
  have hcompl_ne : (boundedComponent Γ)ᶜ.Nonempty :=
    ⟨ζ₀, fun hmem ↦ (mem_boundedComponent_iff.mp hmem).1 hζ₀⟩
  refine (le_infDist hcompl_ne).mpr fun z hz ↦ ?_
  by_contra hlt
  push Not at hlt
  have hz_ball : z ∈ Metric.ball w r := by rwa [Metric.mem_ball, dist_comm]
  have hball_compl : Metric.ball w r ⊆ Γᶜ := by
    intro y hy hyΓ
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy
    exact (hdist y hyΓ).not_gt hy
  have hsub_cc : Metric.ball w r ⊆ connectedComponentIn Γᶜ w :=
    (convex_ball w r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr_pos) hball_compl
  have hz_cc : z ∈ connectedComponentIn Γᶜ w := hsub_cc hz_ball
  exact hz (mem_boundedComponent_iff.mpr
    ⟨hball_compl hz_ball, connectedComponentIn_eq hz_cc ▸ (mem_boundedComponent_iff.mp hw).2⟩)

/-- Orthogonal decomposition lower bound for $t v - h (i v)$ when $\|v\| = 1$. -/
private theorem linear_normal_lower_bound {v : ℂ} (hv : ‖v‖ = 1) (t h : ℝ) :
    (3 / 4) * h + (1 / 5) * |t| ≤ ‖t • v - h • (Complex.I * v)‖ := by
  have hfac : t • v - h • (Complex.I * v) = ((t : ℂ) - (h : ℂ) * Complex.I) * v := by
    simp only [Complex.real_smul]; ring
  have hnorm_sq : ‖(t : ℂ) - (h : ℂ) * Complex.I‖ ^ 2 = t ^ 2 + h ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      sub_zero, sub_im, mul_im, add_zero, zero_sub]
    ring
  have hnorm_rhs : ‖t • v - h • (Complex.I * v)‖ = ‖(t : ℂ) - (h : ℂ) * Complex.I‖ := by
    rw [hfac, norm_mul, hv, mul_one]
  rw [hnorm_rhs]
  have hsq_le : ((3 / 4) * h + (1 / 5) * |t|) ^ 2 ≤ ‖(t : ℂ) - (h : ℂ) * Complex.I‖ ^ 2 := by
    rw [hnorm_sq]
    nlinarith [sq_nonneg ((1 / 4) * h - (3 / 5) * |t|), sq_abs t]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq_le)

/-- At any interior parameter $u \in (0, L)$ where a unit-speed simple closed curve $\eta$ is
differentiable and the leftward normal ray enters
$\Omega = \mathrm{boundedComponent}(\eta([0, L]))$, the aperture-$2$ Stolz cone at $\eta(u)$ is
nontrivial. -/
private theorem nhdsWithin_domainStolzCone_neBot_of_hasDerivAt_inwardNormal
    {η : ℝ → ℂ} {L u : ℝ} {v : ℂ} {Ω : Set ℂ}
    (hL : 0 < L) (hη_cont : ContinuousOn η (Icc 0 L)) (hη_closed : η 0 = η L)
    (hη_inj : InjOn η (Ico 0 L)) (hΩ : Ω = boundedComponent (η '' Icc 0 L))
    (hu : u ∈ Ioo 0 L) (hd : HasDerivAt η v u) (hv : ‖v‖ = 1)
    (hin : ∀ᶠ h : ℝ in 𝓝[>] 0, η u + h • (Complex.I * v) ∈ Ω) :
    (nhdsWithin (η u) (domainStolzCone Ω 2 (η u))).NeBot := by
  have h_littleo : ∀ᶠ s : ℝ in 𝓝 u, ‖η s - η u - (s - u) • v‖ ≤ (1 / 5 : ℝ) * ‖s - u‖ :=
    hd.isLittleO.bound (by positivity)
  obtain ⟨δ, hδ_pos, hδ_taylor⟩ := Metric.eventually_nhds_iff.mp h_littleo
  have hnear : ∀ s : ℝ, |s - u| < δ → ∀ h : ℝ,
      (3 / 4) * h ≤ ‖(η u + h • (Complex.I * v)) - η s‖ := by
    intro s hs h
    have htay : ‖η s - η u - (s - u) • v‖ ≤ (1 / 5) * |s - u| := by
      simpa only [Real.norm_eq_abs] using hδ_taylor (by rwa [Real.dist_eq])
    have hlin := linear_normal_lower_bound hv (s - u) h
    have htri : ‖(s - u) • v - h • (Complex.I * v)‖ ≤
        ‖(η u + h • (Complex.I * v)) - η s‖ + ‖η s - η u - (s - u) • v‖ := by
      have hid : (s - u) • v - h • (Complex.I * v) =
          -((η u + h • (Complex.I * v)) - η s) - (η s - η u - (s - u) • v) := by abel
      calc ‖(s - u) • v - h • (Complex.I * v)‖
          = ‖-((η u + h • (Complex.I * v)) - η s) - (η s - η u - (s - u) • v)‖ :=
            congrArg norm hid
        _ ≤ ‖-((η u + h • (Complex.I * v)) - η s)‖ + ‖η s - η u - (s - u) • v‖ :=
            norm_sub_le _ _
        _ = ‖(η u + h • (Complex.I * v)) - η s‖ + ‖η s - η u - (s - u) • v‖ := by rw [norm_neg]
    linarith
  let K : Set ℝ := Icc 0 L \ Ioo (u - δ) (u + δ)
  have hK_compact : IsCompact K := isCompact_Icc.diff isOpen_Ioo
  have hK_ne_ηu : ∀ s ∈ K, η s ≠ η u := by
    intro s hs heq
    have hs_ne_u : s ≠ u := by
      rintro rfl
      exact hs.2 ⟨by linarith, by linarith⟩
    rcases eq_or_lt_of_le hs.1.2 with rfl | hs_lt
    · have h0u : η 0 = η u := hη_closed.trans heq
      exact hu.1.ne (hη_inj ⟨le_rfl, hL⟩ ⟨hu.1.le, hu.2⟩ h0u)
    · exact hs_ne_u (hη_inj ⟨hs.1.1, hs_lt⟩ ⟨hu.1.le, hu.2⟩ heq)
  have hfar : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s ∈ K,
      (3 / 4) * h ≤ ‖(η u + h • (Complex.I * v)) - η s‖ := by
    rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
    · exact Eventually.of_forall fun _ _ hs ↦ (hK_emp ▸ hs).elim
    have hcont_dist : ContinuousOn (fun s ↦ ‖η u - η s‖) K :=
      (continuousOn_const.sub (hη_cont.mono sdiff_subset)).norm
    obtain ⟨s₀, hs₀K, hs₀_min⟩ := hK_compact.exists_isMinOn hK_ne hcont_dist
    have hm_pos : 0 < ‖η u - η s₀‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (hK_ne_ηu s₀ hs₀K).symm)
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < (4 / 7) * ‖η u - η s₀‖)]
      with h hh s hsK
    have hmin_s : ‖η u - η s₀‖ ≤ ‖η u - η s‖ := isMinOn_iff.mp hs₀_min s hsK
    have hnorm_n : ‖h • (Complex.I * v)‖ = h := by
      rw [norm_smul, Real.norm_of_nonneg hh.1.le, norm_mul, Complex.norm_I, hv, mul_one, mul_one]
    have htri : ‖η u - η s‖ ≤ ‖(η u + h • (Complex.I * v)) - η s‖ + ‖h • (Complex.I * v)‖ := by
      have hid : η u - η s = ((η u + h • (Complex.I * v)) - η s) - h • (Complex.I * v) := by abel
      exact (congrArg norm hid).trans_le (norm_sub_le _ _)
    linarith [hh.2]
  have hΓ_ne : (η '' Icc 0 L).Nonempty := ⟨η 0, 0, ⟨le_rfl, hL.le⟩, rfl⟩
  have hev_stolz : ∀ᶠ h : ℝ in 𝓝[>] 0, η u + h • (Complex.I * v) ∈ domainStolzCone Ω 2 (η u) := by
    filter_upwards [self_mem_nhdsWithin, hin, hfar] with h (hh_pos : 0 < h) hmemΩ hfar_h
    refine mem_domainStolzCone_iff.mpr ⟨hmemΩ, ?_⟩
    have hall : ∀ ζ ∈ η '' Icc 0 L, (3 / 4) * h ≤ ‖(η u + h • (Complex.I * v)) - ζ‖ := by
      rintro _ ⟨s, hs, rfl⟩
      by_cases hlt : |s - u| < δ
      · exact hnear s hlt h
      · refine hfar_h s ⟨hs, fun hIoo ↦ hlt ?_⟩
        rw [abs_lt]
        exact ⟨by linarith [hIoo.1], by linarith [hIoo.2]⟩
    have hinf : (3 / 4) * h ≤ infDist (η u + h • (Complex.I * v)) Ωᶜ := by
      rw [hΩ]
      exact le_infDist_compl_boundedComponent_of_forall_le (hΩ ▸ hmemΩ) hΓ_ne
        (by positivity) hall
    have hnorm_step : ‖(η u + h • (Complex.I * v)) - η u‖ = h := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh_pos.le, norm_mul,
        Complex.norm_I, hv, mul_one, mul_one]
    linarith
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have hcont_ray : Continuous (fun h : ℝ ↦ η u + h • (Complex.I * v)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Tendsto (fun h : ℝ ↦ η u + h • (Complex.I * v)) (𝓝[>] 0) (𝓝 (η u)) := by
    simpa only [zero_smul, add_zero] using
      (hcont_ray.tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto htend hev_stolz

/-- If the natural parameterization of a rectifiable Jordan curve has `jordanSign = 1`, then the
aperture-$2$ Stolz cone is nontrivial at `arcLengthMeasure`-almost every boundary point. -/
private theorem ae_nhdsWithin_domainStolzCone_neBot_of_jordanSign_eq_one
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsRectifiableJordanCurve γ a b) (hΩ : Ω = boundedComponent (γ '' Icc a b))
    (hsign : TauCeti.Contour.jordanSign (naturalParameterization γ (Icc a b) a) 0
      (pathLength γ a b) = 1) :
    ∀ᵐ ζ ∂(arcLengthMeasure γ a b), (nhdsWithin ζ (domainStolzCone Ω 2 ζ)).NeBot := by
  set L : ℝ := pathLength γ a b
  set η : ℝ → ℂ := naturalParameterization γ (Icc a b) a
  have hL_pos : 0 < L := hγ.pathLength_pos
  have hη_lip : LipschitzOnWith 1 η (Icc 0 L) :=
    lipschitzOnWith_naturalParameterization_Icc hγ.le hγ.continuousOn hγ.boundedVariationOn
  have hη_AC : AbsolutelyContinuousOnInterval η 0 L :=
    hγ.boundedVariationOn.absolutelyContinuousOnInterval_naturalParameterization
      hγ.continuousOn hγ.le
  have hη_closed : η 0 = η L :=
    BoundedVariationOn.naturalParameterization_zero_eq_naturalParameterization_toReal_eVariationOn
      hγ.boundedVariationOn hγ.le hγ.closed
  have hη_inj : InjOn η (Ico 0 L) :=
    hγ.boundedVariationOn.injOn_naturalParameterization_Ico hγ.continuousOn hγ.injOn hγ.le
  have hη_img : η '' Icc 0 L = γ '' Icc a b :=
    hγ.boundedVariationOn.image_naturalParameterization_Icc hγ.continuousOn hγ.le
  have hη_aem : AEMeasurable η (volume.restrict (Icc 0 L)) :=
    hη_lip.continuousOn.aemeasurable measurableSet_Icc
  rw [arcLengthMeasure_def,
    paramArcLengthMeasure_eq_restrict_of_boundedVariationOn hγ.le hγ.continuousOn
      hγ.boundedVariationOn]
  refine (ae_map_iff hη_aem (measurableSet_nhdsWithin_domainStolzCone_neBot Ω)).mpr ?_
  have hae_unit := ae_hasDerivAt_naturalParameterization_norm_eq_one hγ.le hγ.continuousOn
    hγ.boundedVariationOn
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae_unit ⊢
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_unit] with u hu ⟨hdiff, hnorm⟩
  have hv_ne : deriv η u ≠ 0 :=
    norm_ne_zero_iff.mp (by dsimp only [η]; rw [hnorm]; exact one_ne_zero)
  have hin_hull :=
    (hη_AC.jordanSign_eq_one_iff_eventually_mem_filledHull_sdiff hη_closed hη_inj hu
      hdiff.hasDerivAt hv_ne).mp hsign
  have hin_Ω : ∀ᶠ h : ℝ in 𝓝[>] 0, η u + h • (Complex.I * deriv η u) ∈ Ω := by
    refine hin_hull.mono fun h hh ↦ ?_
    rwa [uIcc_of_le hL_pos.le, hη_img, ← boundedComponent_eq_filledHull_sdiff, ← hΩ] at hh
  exact nhdsWithin_domainStolzCone_neBot_of_hasDerivAt_inwardNormal
    hL_pos hη_lip.continuousOn hη_closed hη_inj (hη_img.symm ▸ hΩ) hu hdiff.hasDerivAt hnorm hin_Ω

end StolzConeGeometry

/-! ### 2. Polygonal monotone approximation and conformal Cauchy index -/

section ConformalOrientation

/-- Uniform polygonal approximation of a continuous monotone function on $[0, L]$ ($L > 0$) by an
absolutely continuous monotone function with the same endpoint values. -/
private theorem exists_polygonal_monotone_approx {L ε : ℝ} {ψ : ℝ → ℝ}
    (hL : 0 < L) (hψc : ContinuousOn ψ (Icc 0 L)) (hψm : MonotoneOn ψ (Icc 0 L)) (hε : 0 < ε) :
    ∃ α : ℝ → ℝ, AbsolutelyContinuousOnInterval α 0 L ∧ MonotoneOn α (Icc 0 L) ∧
      α 0 = ψ 0 ∧ α L = ψ L ∧ ∀ u ∈ Icc 0 L, |α u - ψ u| < ε := by
  have hunif : UniformContinuousOn ψ (Icc 0 L) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hψc
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (L / δ))
  have hN_one : (1 : ℝ) < N := (le_max_left 1 (L / δ)).trans_lt hN_gt
  have hN_pos : 0 < (N : ℝ) := zero_lt_one.trans hN_one
  have hN_ne : N ≠ 0 := by
    intro h0
    simp [h0] at hN_pos
  set h : ℝ := L / N
  have hh_pos : 0 < h := div_pos hL hN_pos
  have hNh : 0 + (N : ℝ) * h = L := by
    simp only [h, zero_add]
    exact mul_div_cancel₀ L hN_pos.ne'
  have hh_lt : h < δ := by
    have hdiv : L / δ < N := (le_max_right 1 (L / δ)).trans_lt hN_gt
    rw [div_lt_iff₀ hN_pos]
    linarith [(div_lt_iff₀ hδ_pos).mp hdiv]
  let x : ℕ → ℝ := fun k ↦ ψ (k * h)
  let α : ℝ → ℝ := TauCeti.polygonalInterpolation 0 h N x
  have hk_mem : ∀ {k : ℕ}, k ≤ N → (k : ℝ) * h ∈ Icc 0 L := fun {k} hk ↦
    ⟨by positivity, by
      calc (k : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh_pos.le
        _ = L := by linarith⟩
  have hx_mono : ∀ {j k : ℕ}, j ≤ k → k ≤ N → x j ≤ x k := fun {j k} hjk hk ↦
    hψm (hk_mem (hjk.trans hk)) (hk_mem hk)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hh_pos.le)
  have hpoly : TauCeti.IsPolygonalOnInterval α 0 L := by
    rw [← hNh]
    exact TauCeti.isPolygonalOnInterval_of_eqOn_polygonalInterpolation hN_ne hh_pos
      (eqOn_refl α _)
  have hcell : ∀ u ∈ Icc 0 L, ∃ k < N, u ∈ Icc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) := by
    intro u hu
    let k : ℕ := min (N - 1) ⌊u / h⌋₊
    have hk_lt : k < N := min_lt_of_left_lt (Nat.sub_lt (Nat.pos_of_ne_zero hN_ne) zero_lt_one)
    refine ⟨k, hk_lt, ?_⟩
    rcases le_or_gt ⌊u / h⌋₊ (N - 1) with hfl | hfl
    · have hk_eq : k = ⌊u / h⌋₊ := min_eq_right hfl
      rw [hk_eq]
      constructor
      · exact (le_div_iff₀ hh_pos).mp (Nat.floor_le (div_nonneg hu.1 hh_pos.le))
      · exact (div_le_iff₀ hh_pos).mp (by exact_mod_cast (Nat.lt_floor_add_one (u / h)).le)
    · have hk_eq : k = N - 1 := min_eq_left hfl.le
      have hN_le_fl : N ≤ ⌊u / h⌋₊ := by omega
      have hN_le_div : (N : ℝ) ≤ u / h :=
        (Nat.le_floor_iff (div_nonneg hu.1 hh_pos.le)).mp hN_le_fl
      have hL_le_u : L ≤ u := by
        have := (le_div_iff₀ hh_pos).mp hN_le_div
        linarith
      have hu_eq : u = L := le_antisymm hu.2 hL_le_u
      have hk1 : (k + 1 : ℕ) = N := by omega
      rw [hu_eq, hk1, show L = (N : ℝ) * h by linarith]
      exact ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast hk_lt.le) hh_pos.le, le_rfl⟩
  have hα_bounds : ∀ {k : ℕ} {u : ℝ}, k < N → u ∈ Icc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) →
      x k ≤ α u ∧ α u ≤ x (k + 1) := by
    intro k u hk hu_cell
    have hu_cell' : u ∈ Icc (0 + (k : ℝ) * h) (0 + ((k : ℝ) + 1) * h) := by
      have hcast : (((k + 1 : ℕ) : ℝ) * h) = ((k : ℝ) + 1) * h := by push_cast; rfl
      simpa only [zero_add, ← hcast] using hu_cell
    have hform := TauCeti.polygonalInterpolation_eq_of_mem_Icc (a := 0) x hh_pos hk hu_cell'
    simp only [zero_add, smul_eq_mul] at hform
    have hc0 : 0 ≤ (u - (k : ℝ) * h) / h := div_nonneg (sub_nonneg.mpr hu_cell.1) hh_pos.le
    have hc1 : (u - (k : ℝ) * h) / h ≤ 1 := (div_le_one hh_pos).mpr (by
      push_cast at hu_cell
      linarith [hu_cell.2])
    have hxdiff : 0 ≤ x (k + 1) - x k := sub_nonneg.mpr (hx_mono (Nat.le_succ k) hk)
    rw [show α u = TauCeti.polygonalInterpolation 0 h N x u from rfl, hform]
    exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨α, hpoly.absolutelyContinuousOnInterval, ?_, ?_, ?_, ?_⟩
  · -- `MonotoneOn α (Icc 0 L)`
    intro u₁ hu₁ u₂ hu₂ hu12
    obtain ⟨k₁, hk₁, hc₁⟩ := hcell u₁ hu₁
    obtain ⟨k₂, hk₂, hc₂⟩ := hcell u₂ hu₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact (hα_bounds hk₁ hc₁).2.trans
        ((hx_mono (Nat.succ_le_of_lt hlt) hk₂.le).trans (hα_bounds hk₂ hc₂).1)
    · have hcast : (((k₁ + 1 : ℕ) : ℝ) * h) = ((k₁ : ℝ) + 1) * h := by push_cast; rfl
      have hc₁' : u₁ ∈ Icc (0 + (k₁ : ℝ) * h) (0 + ((k₁ : ℝ) + 1) * h) := by
        simpa only [zero_add, ← hcast] using hc₁
      have hc₂' : u₂ ∈ Icc (0 + (k₁ : ℝ) * h) (0 + ((k₁ : ℝ) + 1) * h) := by
        simpa only [zero_add, ← hcast] using hc₂
      have hf₁ := TauCeti.polygonalInterpolation_eq_of_mem_Icc (a := 0) x hh_pos hk₁ hc₁'
      have hf₂ := TauCeti.polygonalInterpolation_eq_of_mem_Icc (a := 0) x hh_pos hk₁ hc₂'
      simp only [zero_add, smul_eq_mul] at hf₁ hf₂
      change TauCeti.polygonalInterpolation 0 h N x u₁ ≤
        TauCeti.polygonalInterpolation 0 h N x u₂
      rw [hf₁, hf₂]
      have hxdiff : 0 ≤ x (k₁ + 1) - x k₁ := sub_nonneg.mpr (hx_mono (Nat.le_succ k₁) hk₁)
      have hcdiff : (u₁ - (k₁ : ℝ) * h) / h ≤ (u₂ - (k₁ : ℝ) * h) / h :=
        div_le_div_of_nonneg_right (by linarith) hh_pos.le
      nlinarith
    · have hk21 : ((k₂ + 1 : ℕ) : ℝ) * h ≤ (k₁ : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hh_pos.le
      have hu_eq : u₁ = u₂ := le_antisymm hu12 (hc₂.2.trans (hk21.trans hc₁.1))
      rw [hu_eq]
  · -- `α 0 = ψ 0`
    simpa [α, x] using TauCeti.polygonalInterpolation_apply_grid (a := 0) x hh_pos (Nat.zero_le N)
  · -- `α L = ψ L`
    have hNh' : (N : ℝ) * h = L := by linarith [hNh]
    have hg := TauCeti.polygonalInterpolation_apply_grid (a := 0) x hh_pos (le_refl N)
    simpa only [α, x, zero_add, hNh'] using hg
  · -- Uniform error `< ε`
    intro u hu
    obtain ⟨k, hk, hc⟩ := hcell u hu
    have hαb := hα_bounds hk hc
    have hψb : x k ≤ ψ u ∧ ψ u ≤ x (k + 1) :=
      ⟨hψm (hk_mem hk.le) hu hc.1, hψm hu (hk_mem hk) hc.2⟩
    have hstep_lt : x (k + 1) - x k < ε := by
      have hd_step : dist (((k + 1 : ℕ) : ℝ) * h) ((k : ℝ) * h) < δ := by
        rw [Real.dist_eq, show ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h by push_cast; ring,
          abs_of_pos hh_pos]
        exact hh_lt
      have hψ_lt := hδ _ (hk_mem hk) _ (hk_mem hk.le) hd_step
      rw [Real.dist_eq] at hψ_lt
      exact (le_abs_self _).trans_lt hψ_lt
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- Reversing a rectifiable Jordan curve on $[a, b]$ yields a rectifiable Jordan curve on
$[a, b]$. -/
private theorem isRectifiableJordanCurve_reversePath {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsRectifiableJordanCurve γ a b) :
    IsRectifiableJordanCurve (reversePath γ a b) a b := by
  have hrect := isRectifiablePath_reversePath hγ.isRectifiablePath
  refine ⟨⟨hγ.lt, hrect.continuousOn, ?_, ?_⟩, hrect⟩
  · simp only [reversePath_apply, add_sub_cancel_left, add_sub_cancel_right]
    exact hγ.closed.symm
  · intro s hs t ht hEq
    simp only [reversePath_apply] at hEq
    rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
    · rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
      · rfl
      · exfalso
        rw [add_sub_cancel_left, ← hγ.closed] at hEq
        have h_eq_a : a = a + b - t :=
          hγ.injOn ⟨le_rfl, hγ.lt⟩ ⟨by linarith [ht.2], by linarith⟩ hEq
        linarith [ht.2]
    · rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
      · exfalso
        rw [add_sub_cancel_left, ← hγ.closed] at hEq
        have h_eq_a : a + b - s = a :=
          hγ.injOn ⟨by linarith [hs.2], by linarith⟩ ⟨le_rfl, hγ.lt⟩ hEq
        linarith [hs.2]
      · have hsub := hγ.injOn ⟨by linarith [hs.2], by linarith⟩
          ⟨by linarith [ht.2], by linarith⟩ hEq
        linarith

/-- Every conformal level curve $t \mapsto \varphi(r e^{it})$ ($0 \le r < 1$) is absolutely
continuous on any compact interval $[c, d]$ ($c \le d$). -/
private theorem absolutelyContinuousOnInterval_conformalLevelCurve {φ : ℂ → ℂ} {r c d : ℝ}
    (hφ : DifferentiableOn ℂ φ unitDisc) (hr0 : 0 ≤ r) (hr1 : r < 1) (hcd : c ≤ d) :
    AbsolutelyContinuousOnInterval (conformalLevelCurve φ r) c d := by
  have hsc_cont : Continuous (scaledCircleCurve r) :=
    scaledCircleCurve_eq_circleMap r ▸ continuous_circleMap 0 r
  have h1 : ContinuousOn (fun t ↦ deriv (scaledCircleCurve r) t) (Icc c d) := by
    simp_rw [deriv_scaledCircleCurve]
    exact (by fun_prop : Continuous fun t : ℝ ↦
      (r : ℂ) * Complex.exp (t * Complex.I) * Complex.I).continuousOn
  have h2 : ContinuousOn (fun t ↦ deriv φ (scaledCircleCurve r t)) (Icc c d) :=
    (hφ.deriv isOpen_unitDisc).continuousOn.comp hsc_cont.continuousOn
      fun t _ ↦ scaledCircleCurve_mem_unitDisc hr0 hr1 t
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (h1.mul h2)
  have hlip : LipschitzOnWith (Real.toNNReal M) (conformalLevelCurve φ r) (Icc c d) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc c d)
      (fun t _ ↦ (hasDerivAt_conformalLevelCurve hφ hr0 hr1 t).hasDerivWithinAt) fun t ht ↦ ?_
    exact_mod_cast (hM t ht).trans (Real.le_coe_toNNReal M)
  exact ((uIcc_of_le hcd).symm ▸ hlip).absolutelyContinuousOnInterval

/-- Transfers a continuous monotone angle lift $\theta : [a, b] \to \mathbb{R}$ of a rectifiable
Jordan curve $\gamma$ along cumulative arclength to $[0, \mathrm{pathLength}\,\gamma]$. -/
private theorem exists_arclength_angle_lift_of_monotoneOn
    {g : ℂ → ℂ} {γ : ℝ → ℂ} {θ : ℝ → ℝ} {a b : ℝ}
    (hγ : IsRectifiableJordanCurve γ a b)
    (hθ_cont : ContinuousOn θ (Icc a b))
    (hθ_mono : MonotoneOn θ (Icc a b))
    (hθ_eq : ∀ t ∈ Icc a b, g (circleMap 0 1 (θ t)) = γ t) :
    ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Icc 0 (pathLength γ a b)) ∧
      MonotoneOn ψ (Icc 0 (pathLength γ a b)) ∧
      ψ 0 = θ a ∧ ψ (pathLength γ a b) = θ b ∧
      ∀ u ∈ Icc 0 (pathLength γ a b),
        g (circleMap 0 1 (ψ u)) = naturalParameterization γ (Icc a b) a u := by
  set L : ℝ := pathLength γ a b
  set s : ℝ → ℝ := variationOnFromTo γ (Icc a b) a
  have hL_pos : 0 < L := hγ.pathLength_pos
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hγ.le
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hγ.le
  have hs_cont : ContinuousOn s (Icc a b) := fun t ht ↦
    (hγ.boundedVariationOn.continuousWithinAt_variationOnFromTo_iff ha_mem ht).mpr
      (hγ.continuousOn t ht)
  have hs_strict : StrictMonoOn s (Icc a b) :=
    hγ.boundedVariationOn.locallyBoundedVariationOn.strictMonoOn_variationOnFromTo_of_injOn_Ioo
      (hγ.injOn.mono Ioo_subset_Ico_self)
  have hs_img : s '' Icc a b = Icc 0 L :=
    hγ.boundedVariationOn.image_variationOnFromTo_Icc hγ.continuousOn hγ.le
  have hs_a : s a = 0 := variationOnFromTo.self _ _ _
  have hs_b : s b = L := by
    simp only [s, L, pathLength_def, variationOnFromTo.eq_of_le _ _ hγ.le, inter_self]
  have hs_bij : BijOn s (Icc a b) (Icc 0 L) := hs_img ▸ hs_strict.injOn.bijOn_image
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let es : Icc a b ≃ₜ Icc 0 L :=
    Continuous.homeoOfEquivCompactToT2 (f := hs_bij.equiv s)
      (hs_cont.mapsToRestrict hs_bij.mapsTo)
  have hes_apply : ∀ x : Icc a b, (es x : ℝ) = s x := fun _ ↦ rfl
  let clL : ℝ → Icc 0 L := fun u ↦
    ⟨max 0 (min L u), ⟨le_max_left _ _, max_le hL_pos.le (min_le_left _ _)⟩⟩
  have hclL_cont : Continuous clL :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  let ψ : ℝ → ℝ := fun u ↦ θ (es.symm (clL u))
  have hψ_cont : ContinuousOn ψ (Icc 0 L) :=
    (hθ_cont.comp_continuous (continuous_subtype_val.comp (es.symm.continuous.comp hclL_cont))
      fun u ↦ (es.symm (clL u)).2).continuousOn
  have hψ_val : ∀ u : ℝ, ∀ hu : u ∈ Icc 0 L, ψ u = θ (es.symm ⟨u, hu⟩) := fun u hu ↦ by
    have hcl : clL u = ⟨u, hu⟩ := Subtype.ext (by simp [clL, min_eq_right hu.2, max_eq_right hu.1])
    simp only [ψ, hcl]
  refine ⟨ψ, hψ_cont, ?_, ?_, ?_, ?_⟩
  · intro u₁ hu₁ u₂ hu₂ hu12
    rw [hψ_val u₁ hu₁, hψ_val u₂ hu₂]
    set t₁ := es.symm ⟨u₁, hu₁⟩
    set t₂ := es.symm ⟨u₂, hu₂⟩
    have hs1 : s t₁ = u₁ := by
      simpa only [hes_apply] using congrArg Subtype.val (es.apply_symm_apply _)
    have hs2 : s t₂ = u₂ := by
      simpa only [hes_apply] using congrArg Subtype.val (es.apply_symm_apply _)
    have ht12 : (t₁ : ℝ) ≤ t₂ := (hs_strict.le_iff_le t₁.2 t₂.2).mp (by linarith)
    exact hθ_mono t₁.2 t₂.2 ht12
  · rw [hψ_val 0 ⟨le_rfl, hL_pos.le⟩]
    have h0 : es ⟨a, ha_mem⟩ = ⟨0, ⟨le_rfl, hL_pos.le⟩⟩ := Subtype.ext hs_a
    rw [← h0, es.symm_apply_apply]
  · rw [hψ_val L ⟨hL_pos.le, le_rfl⟩]
    have hL' : es ⟨b, hb_mem⟩ = ⟨L, ⟨hL_pos.le, le_rfl⟩⟩ := Subtype.ext hs_b
    rw [← hL', es.symm_apply_apply]
  · intro u hu
    rw [hψ_val u hu]
    set t := es.symm ⟨u, hu⟩
    have hst : s t = u := by
      simpa only [hes_apply] using congrArg Subtype.val (es.apply_symm_apply _)
    rw [hθ_eq t t.2, ← hst]
    exact (hγ.boundedVariationOn.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
      ha_mem t.2).symm

/-- For an injective holomorphic map $\varphi$ on $\mathbb{D}$ and $0 < r < 1$, the conformal level
curve `conformalLevelCurve φ r` has winding number $1$ around $\varphi(0)$. -/
private theorem windingNumber_conformalLevelCurve_apply_zero
    {φ : ℂ → ℂ} {r : ℝ}
    (hφ_diff : DifferentiableOn ℂ φ unitDisc)
    (hφ_inj : InjOn φ unitDisc)
    (hr_pos : 0 < r) (hr_lt : r < 1) :
    TauCeti.Contour.windingNumber (conformalLevelCurve φ r) 0 (2 * Real.pi) (φ 0) = 1 := by
  have hφ_deriv : ∀ z ∈ unitDisc, deriv φ z ≠ 0 :=
    fun _ hz ↦ TauCeti.deriv_ne_zero_of_injOn hφ_diff isOpen_unitDisc hφ_inj hz
  have hlevel_AC : AbsolutelyContinuousOnInterval (conformalLevelCurve φ r) 0 (2 * Real.pi) :=
    absolutelyContinuousOnInterval_conformalLevelCurve hφ_diff hr_pos.le hr_lt Real.two_pi_pos.le
  have hw₀_not_level : φ 0 ∉ conformalLevelCurve φ r '' uIcc 0 (2 * Real.pi) := by
    rintro ⟨t, -, hEq⟩
    rw [conformalLevelCurve_apply] at hEq
    have hsc_mem : scaledCircleCurve r t ∈ unitDisc :=
      scaledCircleCurve_mem_unitDisc hr_pos.le hr_lt t
    have h0_eq : scaledCircleCurve r t = 0 := hφ_inj hsc_mem zero_mem_unitDisc hEq
    rw [scaledCircleCurve_eq_circleMap] at h0_eq
    exact circleMap_ne_center hr_pos.ne' h0_eq
  have hcauchy := cauchyIntegral_conformalLevelCurve_eq hφ_inj hφ_diff hφ_deriv rfl
    (differentiableOn_const (1 : ℂ)) zero_mem_unitDisc (by simpa using hr_pos) hr_lt
  rw [hlevel_AC.windingNumber_eq_integral hw₀_not_level]
  have hcont_eq := contourIntegral_eq_intervalIntegral_of_absolutelyContinuousOnInterval
    (f := fun z ↦ (1 : ℂ) / (z - φ 0)) Real.two_pi_pos.le hlevel_AC
  have hint_eq : (∫ t in (0 : ℝ)..(2 * Real.pi),
      (conformalLevelCurve φ r t - φ 0)⁻¹ * deriv (conformalLevelCurve φ r) t) =
      contourIntegral (conformalLevelCurve φ r) 0 (2 * Real.pi)
        (fun z ↦ (1 : ℂ) / (z - φ 0)) := by
    rw [hcont_eq]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [one_div, smul_eq_mul, mul_comm]
  rw [hint_eq]
  simpa only [← ofReal_ofNat, ← ofReal_mul] using hcauchy

private theorem dist_circleMap_lt_of_close {r x y δ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hr_close : 1 - r ≤ δ / 2) (hxy : |x - y| < δ / 2) :
    dist (circleMap (0 : ℂ) r x) (circleMap 0 1 y) < δ := by
  have hd1 : dist (circleMap (0 : ℂ) r x) (circleMap 0 r y) ≤ |x - y| := by
    have hr_unit : ∀ t : ℝ, circleMap (0 : ℂ) r t = (r : ℂ) * unitCircleCurve t := fun t ↦ by
      simp [circleMap, unitCircleCurve_apply]
    rw [hr_unit, hr_unit, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0, ← dist_eq_norm]
    have hlip1 : dist (unitCircleCurve x) (unitCircleCurve y) ≤ |x - y| := by
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
        lipschitzWith_unitCircleCurve.dist_le_mul x y
    calc r * dist (unitCircleCurve x) (unitCircleCurve y)
        ≤ 1 * dist (unitCircleCurve x) (unitCircleCurve y) :=
          mul_le_mul_of_nonneg_right hr1.le dist_nonneg
      _ ≤ |x - y| := by simpa only [one_mul] using hlip1
  have hd2 : dist (circleMap (0 : ℂ) r y) (circleMap 0 1 y) = 1 - r := by
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, dist_eq_norm]
    rw [show (r : ℂ) * Complex.exp ((y : ℂ) * Complex.I) -
        Complex.exp ((y : ℂ) * Complex.I) =
        ((r - 1 : ℝ) : ℂ) * Complex.exp ((y : ℂ) * Complex.I) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith), neg_sub,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  calc dist (circleMap (0 : ℂ) r x) (circleMap 0 1 y)
      ≤ dist (circleMap (0 : ℂ) r x) (circleMap 0 r y) +
          dist (circleMap (0 : ℂ) r y) (circleMap 0 1 y) := dist_triangle _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le (hd1.trans_lt hxy) (hd2.trans_le hr_close)
    _ = δ := add_halves δ

/-- If $g : \overline{\mathbb{D}} \to \mathbb{C}$ is continuous and injective on the closed unit
disc and holomorphic on $\mathbb{D}$, and a rectifiable Jordan curve $\gamma$ on $[a, b]$ lifts
monotonically via $\gamma(t) = g(e^{i \theta(t)})$ with $\theta(b) = \theta(a) + 2\pi$, then
$\int_\gamma (z - g(0))^{-1}\,dz = 2\pi i$. -/
private theorem contourIntegral_inv_sub_apply_zero_of_monotoneOn
    {g : ℂ → ℂ} {γ : ℝ → ℂ} {θ : ℝ → ℝ} {a b : ℝ}
    (hgc : ContinuousOn g (closedBall 0 1))
    (hgd : DifferentiableOn ℂ g (ball 0 1))
    (hgi : InjOn g (closedBall 0 1))
    (hγ : IsRectifiableJordanCurve γ a b)
    (hθ_cont : ContinuousOn θ (Icc a b))
    (hθ_mono : MonotoneOn θ (Icc a b))
    (hθ_turn : θ b = θ a + 2 * Real.pi)
    (hθ_eq : ∀ t ∈ Icc a b, g (circleMap 0 1 (θ t)) = γ t) :
    contourIntegral γ a b (fun z ↦ (z - g 0)⁻¹) = 2 * Real.pi * Complex.I := by
  set L : ℝ := pathLength γ a b
  set η : ℝ → ℂ := naturalParameterization γ (Icc a b) a
  set w₀ : ℂ := g 0
  set Γ : Set ℂ := γ '' Icc a b
  have hL_pos : 0 < L := hγ.pathLength_pos
  have hw₀_notMem : w₀ ∉ Γ := by
    rintro ⟨t, ht, hEq⟩
    rw [← hθ_eq t ht] at hEq
    have h0 : circleMap 0 1 (θ t) = 0 :=
      hgi (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one (θ t)))
        (mem_closedBall_self zero_le_one) hEq
    exact circleMap_ne_center one_ne_zero h0
  have hd₀_pos : 0 < infDist w₀ Γ :=
    (hγ.isCompact_image.isClosed.notMem_iff_infDist_pos
      ⟨γ a, a, left_mem_Icc.mpr hγ.le, rfl⟩).mp hw₀_notMem
  obtain ⟨ψ, hψ_cont, hψ_mono, hψ0, hψL, hψ_eq⟩ :=
    exists_arclength_angle_lift_of_monotoneOn hγ hθ_cont hθ_mono hθ_eq
  -- Choose inner radius `r ∈ [1/2, 1)` and polygonal monotone approximation `α` of `ψ`.
  have hunif_g : UniformContinuousOn g (closedBall 0 1) :=
    (isCompact_closedBall 0 1).uniformContinuousOn_of_continuous hgc
  obtain ⟨δ, hδ_pos, hδ_g⟩ := Metric.uniformContinuousOn_iff.mp hunif_g (infDist w₀ Γ) hd₀_pos
  set r : ℝ := max (1 / 2) (1 - δ / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hr_lt : r < 1 := max_lt (by norm_num) (by linarith)
  have hr_close : 1 - r ≤ δ / 2 := by linarith [le_max_right (1 / 2) (1 - δ / 2)]
  obtain ⟨α, hα_AC, hα_mono, hα0, hαL, hα_close⟩ :=
    exists_polygonal_monotone_approx hL_pos hψ_cont hψ_mono (half_pos hδ_pos)
  rw [hψ0] at hα0
  rw [hψL] at hαL
  -- Define rotated conformal map `g_rot` so `conformalLevelCurve g_rot r` shifts `θ a` to `0`.
  set c₀ : ℂ := Complex.exp ((θ a : ℂ) * Complex.I)
  have hc₀_norm : ‖c₀‖ = 1 := Complex.norm_exp_ofReal_mul_I (θ a)
  have hc₀_ne : c₀ ≠ 0 := norm_ne_zero_iff.mp (hc₀_norm.symm ▸ one_ne_zero)
  let g_rot : ℂ → ℂ := fun z ↦ g (c₀ * z)
  have hg_rot_diff : DifferentiableOn ℂ g_rot unitDisc := by
    refine hgd.comp (differentiableOn_id.const_mul c₀) fun z hz ↦ ?_
    rw [mem_ball_zero_iff, norm_mul, hc₀_norm, one_mul]
    exact mem_unitDisc_iff.mp hz
  have hg_rot_inj : InjOn g_rot unitDisc := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hz1' : c₀ * z₁ ∈ closedBall 0 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, hc₀_norm, one_mul]
      exact (mem_unitDisc_iff.mp hz₁).le
    have hz2' : c₀ * z₂ ∈ closedBall 0 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, hc₀_norm, one_mul]
      exact (mem_unitDisc_iff.mp hz₂).le
    exact mul_left_cancel₀ hc₀_ne (hgi hz1' hz2' hEq)
  have hg_rot_zero : g_rot 0 = w₀ := by simp [g_rot, w₀]
  -- Compare `η` with `γ_r ∘ α`, where `γ_r x = g (circleMap 0 r x)`.
  let γ_r : ℝ → ℂ := fun x ↦ g (circleMap 0 r x)
  have hγ_r_eq_shift : ∀ t : ℝ, conformalLevelCurve g_rot r t = γ_r (t + θ a) := fun t ↦ by
    simp only [conformalLevelCurve_apply, g_rot, γ_r, scaledCircleCurve_apply, circleMap,
      zero_add]
    congr 1
    rw [mul_left_comm c₀ (r : ℂ), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hθab : θ a ≤ θ b := by linarith [Real.two_pi_pos]
  have hγ_r_eq_level : γ_r = conformalLevelCurve g r := by
    ext x
    simp only [γ_r, conformalLevelCurve_apply, scaledCircleCurve_eq_circleMap]
  have hγ_r_AC : AbsolutelyContinuousOnInterval γ_r (θ a) (θ b) := by
    rw [hγ_r_eq_level]
    exact absolutelyContinuousOnInterval_conformalLevelCurve (unitDisc_eq_ball.symm ▸ hgd)
      hr_pos.le hr_lt hθab
  have hα_maps : MapsTo α (uIcc 0 L) (uIcc (θ a) (θ b)) := by
    rw [uIcc_of_le hL_pos.le, uIcc_of_le hθab]
    exact fun u hu ↦ ⟨hα0 ▸ hα_mono ⟨le_rfl, hL_pos.le⟩ hu hu.1,
      hαL ▸ hα_mono hu ⟨hL_pos.le, le_rfl⟩ hu.2⟩
  have hβ_AC : AbsolutelyContinuousOnInterval (γ_r ∘ α) 0 L :=
    hγ_r_AC.comp_monotoneOn hα_AC (uIcc_of_le hL_pos.le ▸ hα_mono) hα_maps
  have hη_AC : AbsolutelyContinuousOnInterval η 0 L :=
    hγ.boundedVariationOn.absolutelyContinuousOnInterval_naturalParameterization
      hγ.continuousOn hγ.le
  have hη_closed : η 0 = η L :=
    BoundedVariationOn.naturalParameterization_zero_eq_naturalParameterization_toReal_eVariationOn
      hγ.boundedVariationOn hγ.le hγ.closed
  have hη_img : η '' Icc 0 L = Γ := by
    rw [show L = (eVariationOn γ (Icc a b)).toReal from pathLength_def γ a b]
    exact hγ.boundedVariationOn.image_naturalParameterization_Icc hγ.continuousOn hγ.le
  have hβ_closed : (γ_r ∘ α) 0 = (γ_r ∘ α) L := by
    simp only [Function.comp_apply, γ_r, hα0, hαL, hθ_turn]
    rw [periodic_circleMap 0 r (θ a)]
  have hwind_eq₁ : TauCeti.Contour.windingNumber (γ_r ∘ α) 0 L w₀ =
      TauCeti.Contour.windingNumber η 0 L w₀ := by
    refine hη_AC.windingNumber_eq_of_dist_lt_dist hβ_AC hη_closed hβ_closed fun u hu ↦ ?_
    rw [uIcc_of_le hL_pos.le] at hu
    have hcirc_dist : dist (circleMap (0 : ℂ) r (α u)) (circleMap 0 1 (ψ u)) < δ :=
      dist_circleMap_lt_of_close hr_pos.le hr_lt hr_close (hα_close u hu)
    have hz1_cb : circleMap (0 : ℂ) r (α u) ∈ closedBall 0 1 := by
      rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hr_pos]
      exact hr_lt.le
    have hz2_cb : circleMap (0 : ℂ) 1 (ψ u) ∈ closedBall 0 1 :=
      sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one (ψ u))
    have hg_lt : dist ((γ_r ∘ α) u) (η u) < infDist w₀ Γ := by
      dsimp only [η]
      rw [Function.comp_apply, ← hψ_eq u hu]
      exact hδ_g _ hz1_cb _ hz2_cb hcirc_dist
    have hηu_mem : η u ∈ Γ := hη_img ▸ ⟨u, hu, rfl⟩
    exact hg_lt.trans_le (by rw [dist_comm]; exact infDist_le_dist_of_mem hηu_mem)
  have hw₀_not_γr : w₀ ∉ γ_r '' uIcc (θ a) (θ b) := by
    rintro ⟨x, -, hEq⟩
    have hx_cb : circleMap (0 : ℂ) r x ∈ closedBall 0 1 := by
      rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hr_pos]
      exact hr_lt.le
    exact circleMap_ne_center hr_pos.ne' (hgi hx_cb (mem_closedBall_self zero_le_one) hEq)
  have hwind_eq₂ : TauCeti.Contour.windingNumber (γ_r ∘ α) 0 L w₀ =
      TauCeti.Contour.windingNumber γ_r (θ a) (θ b) w₀ :=
    hγ_r_AC.windingNumber_comp_of_monotoneOn hα_AC hL_pos.le hα_mono hα0 hαL hw₀_not_γr
  let τ_shift : ℝ → ℝ := fun t ↦ t + θ a
  have hshift_lip : LipschitzWith (1 + 0) τ_shift :=
    LipschitzWith.id.add (LipschitzWith.const (θ a))
  have hshift_AC : AbsolutelyContinuousOnInterval τ_shift 0 (2 * Real.pi) :=
    hshift_lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hwind_shift : TauCeti.Contour.windingNumber (conformalLevelCurve g_rot r) 0
      (2 * Real.pi) w₀ = TauCeti.Contour.windingNumber γ_r (θ a) (θ b) w₀ := by
    rw [show conformalLevelCurve g_rot r = γ_r ∘ τ_shift from funext hγ_r_eq_shift]
    exact hγ_r_AC.windingNumber_comp_of_monotoneOn hshift_AC Real.two_pi_pos.le
      (fun _ _ _ _ hst ↦ by dsimp [τ_shift]; linarith) (zero_add (θ a))
      (by dsimp [τ_shift]; linarith [hθ_turn]) hw₀_not_γr
  have hwind_level : TauCeti.Contour.windingNumber (conformalLevelCurve g_rot r) 0
      (2 * Real.pi) w₀ = 1 :=
    hg_rot_zero ▸ windingNumber_conformalLevelCurve_apply_zero hg_rot_diff hg_rot_inj hr_pos hr_lt
  have hwind_η : TauCeti.Contour.windingNumber η 0 L w₀ = 1 := by
    rw [← hwind_eq₁, hwind_eq₂, ← hwind_shift, hwind_level]
  have hw₀_not_η : w₀ ∉ η '' uIcc 0 L := by rwa [uIcc_of_le hL_pos.le, hη_img]
  rw [hη_AC.windingNumber_eq_integral hw₀_not_η] at hwind_η
  have hcont_η : contourIntegral γ a b (fun z ↦ (z - w₀)⁻¹) =
      ∫ u in (0 : ℝ)..L, (η u - w₀)⁻¹ * deriv η u := by
    rw [contourIntegral_def]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [η, L]
    simp only [smul_eq_mul, mul_comm]
  rw [hcont_η]
  exact ((inv_mul_eq_one₀ Complex.two_pi_I_ne_zero).mp hwind_η).symm

/-- Existence of a Carathéodory–Riemann conformal Jordan parametrization when the Cauchy winding
integral around some interior point $w_0 \in \Omega$ equals $2\pi i$. -/
private theorem exists_conformalJordanParametrization_of_windingNumber
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {w₀ : ℂ}
    (hγ : IsRectifiableJordanCurve γ a b) (hΩ : Ω = boundedComponent (γ '' Icc a b))
    (hw₀ : w₀ ∈ Ω)
    (hint : contourIntegral γ a b (fun z ↦ (z - w₀)⁻¹) = 2 * Real.pi * Complex.I) :
    ∃ φ : ℂ → ℂ, IsConformalJordanParametrization Ω γ a b φ := by
  set Γ : Set ℂ := γ '' Icc a b
  have hw₀_hull : w₀ ∈ TauCeti.filledHull Γ \ Γ := by
    rwa [hΩ, boundedComponent_eq_filledHull_sdiff] at hw₀
  obtain ⟨g, hgc, hgd, hgbij, hgs, hg0, e, he⟩ :=
    hγ.isJordanCurve_image.exists_homeomorph_closedBall_filledHull hw₀_hull
  have hgi : InjOn g (closedBall 0 1) := fun x hx y hy hxy ↦ congrArg Subtype.val
    (e.injective (Subtype.ext ((he ⟨x, hx⟩).trans (hxy.trans (he ⟨y, hy⟩).symm))))
  -- Pull `γ` on `[a, b]` back to `sphere 0 1` via `e.symm`.
  let γ_cl : ℝ → ℂ := fun t ↦ γ (max a (min b t))
  have hcl_mem : ∀ t : ℝ, max a (min b t) ∈ Icc a b :=
    fun _ ↦ ⟨le_max_left _ _, max_le hγ.le (min_le_left _ _)⟩
  have hγ_cl_cont : Continuous γ_cl :=
    hγ.continuousOn.comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) hcl_mem
  let β : ℝ → ℂ :=
    fun t ↦ (e.symm ⟨γ_cl t, TauCeti.subset_filledHull ⟨max a (min b t), hcl_mem t, rfl⟩⟩ : ℂ)
  have hβ_cont : ContinuousOn β (Icc a b) :=
    (continuous_subtype_val.comp (e.symm.continuous.comp (hγ_cl_cont.subtype_mk _))).continuousOn
  have hgβ : ∀ t ∈ Icc a b, g (β t) = γ t := fun t ht ↦ by
    have hcb : β t ∈ closedBall (0 : ℂ) 1 :=
      (e.symm ⟨γ_cl t, TauCeti.subset_filledHull ⟨max a (min b t), hcl_mem t, rfl⟩⟩).2
    have hev := he ⟨β t, hcb⟩
    simp only [β, Subtype.coe_eta, Homeomorph.apply_symm_apply] at hev
    rw [← hev]
    simp only [γ_cl, min_eq_right ht.2, max_eq_right ht.1]
  have hβ_sphere : MapsTo β (Icc a b) (sphere 0 1) := by
    intro t ht
    have hcb : β t ∈ closedBall (0 : ℂ) 1 :=
      (e.symm ⟨γ_cl t, TauCeti.subset_filledHull ⟨max a (min b t), hcl_mem t, rfl⟩⟩).2
    obtain ⟨z, hz_sph, hgz⟩ := hgs.surjOn ⟨t, ht, rfl⟩
    have hEq : β t = z := hgi hcb (sphere_subset_closedBall hz_sph) ((hgβ t ht).trans hgz.symm)
    exact hEq ▸ hz_sph
  obtain ⟨θ, hθ_cont, hθ_eq⟩ := hβ_cont.exists_continuousOn_circleMap_comp_eqOn hβ_sphere
  have hgθ : ∀ t ∈ Icc a b, g (circleMap 0 1 (θ t)) = γ t :=
    fun t ht ↦ by rw [← Function.comp_apply (f := circleMap 0 1), hθ_eq ht, hgβ t ht]
  have hinj_θ : InjOn (circleMap (0 : ℂ) 1 ∘ θ) (Ico a b) := by
    intro s hs t ht hEq
    exact hγ.injOn hs ht (by
      rw [← hgθ s (Ico_subset_Icc_self hs), ← hgθ t (Ico_subset_Icc_self ht)]
      exact congrArg g hEq)
  have hclosed_θ : circleMap (0 : ℂ) 1 (θ a) = circleMap 0 1 (θ b) := by
    have ha : a ∈ Icc a b := left_mem_Icc.mpr hγ.le
    have hb : b ∈ Icc a b := right_mem_Icc.mpr hγ.le
    exact hgi (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one (θ a)))
      (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one (θ b)))
      ((hgθ a ha).trans (hγ.closed.trans (hgθ b hb).symm))
  rcases hθ_cont.monotoneOn_and_eq_add_two_pi_or_antitoneOn_and_eq_add_two_pi
      hγ.lt (hinj_θ.mono Ioo_subset_Ico_self) hclosed_θ with ⟨hmono, hθb⟩ | ⟨hanti, hθa⟩
  · -- Monotone branch: build `φ(z) = g(e^{i θ(a)} z)` and `τ(t) = θ(t) - θ(a)`.
    have hstrict : StrictMonoOn θ (Icc a b) := by
      intro s hs t ht hst
      refine lt_of_le_of_ne (hmono hs ht hst.le) fun hEq ↦ ?_
      have hs_co : s ∈ Ico a b := ⟨hs.1, hst.trans_le ht.2⟩
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · have hcirc_eq : circleMap (0 : ℂ) 1 (θ s) = circleMap 0 1 (θ a) := by
          rw [hEq, hθb, periodic_circleMap 0 1 (θ a)]
        have hsa : s = a := hinj_θ hs_co ⟨le_rfl, hγ.lt⟩ hcirc_eq
        subst hsa
        linarith [Real.two_pi_pos]
      · exact hst.ne (hinj_θ hs_co ⟨ht.1, ht_lt⟩ (congrArg (circleMap 0 1) hEq))
    set c₀ : ℂ := Complex.exp ((θ a : ℂ) * Complex.I)
    have hc₀_norm : ‖c₀‖ = 1 := Complex.norm_exp_ofReal_mul_I (θ a)
    have hc₀_ne : c₀ ≠ 0 := norm_ne_zero_iff.mp (hc₀_norm.symm ▸ one_ne_zero)
    let φ : ℂ → ℂ := fun z ↦ g (c₀ * z)
    let τ : ℝ → ℝ := fun t ↦ θ t - θ a
    have hφ_diff : DifferentiableOn ℂ φ unitDisc := by
      refine hgd.comp (differentiableOn_id.const_mul c₀) fun z hz ↦ ?_
      rw [mem_ball_zero_iff, norm_mul, hc₀_norm, one_mul]
      exact mem_unitDisc_iff.mp hz
    have hφ_inj_cb : InjOn φ (closedBall (0 : ℂ) 1) := by
      intro z₁ hz₁ z₂ hz₂ hEq
      have hz1' : c₀ * z₁ ∈ closedBall 0 1 := by
        rw [mem_closedBall_zero_iff, norm_mul, hc₀_norm, one_mul]
        exact mem_closedBall_zero_iff.mp hz₁
      have hz2' : c₀ * z₂ ∈ closedBall 0 1 := by
        rw [mem_closedBall_zero_iff, norm_mul, hc₀_norm, one_mul]
        exact mem_closedBall_zero_iff.mp hz₂
      exact mul_left_cancel₀ hc₀_ne (hgi hz1' hz2' hEq)
    have hrot_img : (fun z : ℂ ↦ c₀ * z) '' unitDisc = ball 0 1 := by
      ext w
      simp only [mem_image, mem_unitDisc_iff, mem_ball_zero_iff]
      refine ⟨?_, fun hw ↦ ⟨c₀⁻¹ * w, ?_, mul_inv_cancel_left₀ hc₀_ne w⟩⟩
      · rintro ⟨z, hz, rfl⟩
        rwa [norm_mul, hc₀_norm, one_mul]
      · rwa [norm_mul, norm_inv, hc₀_norm, inv_one, one_mul]
    have hφ_img : φ '' unitDisc = Ω := by
      change (g ∘ fun z ↦ c₀ * z) '' unitDisc = Ω
      rw [image_comp, hrot_img, hgbij.image_eq, ← boundedComponent_eq_filledHull_sdiff, hΩ]
    have hφ_cont : ContinuousOn φ (closedBall (0 : ℂ) 1) := by
      refine hgc.comp (continuousOn_const.mul continuousOn_id) fun z hz ↦ ?_
      rw [mem_closedBall_zero_iff, norm_mul, hc₀_norm, one_mul]
      exact mem_closedBall_zero_iff.mp hz
    have hφ_deriv : ∀ w ∈ unitDisc, deriv φ w ≠ 0 := fun w hw ↦
      TauCeti.deriv_ne_zero_of_injOn hφ_diff isOpen_unitDisc
        (hφ_inj_cb.mono (unitDisc_eq_ball.symm ▸ ball_subset_closedBall)) hw
    refine ⟨φ, isConformalJordanParametrization_iff Ω γ a b φ |>.mpr
      ⟨hγ, hΩ, hφ_diff, hφ_inj_cb, hφ_img, hφ_cont, hφ_deriv, τ,
        hθ_cont.sub continuousOn_const, fun s hs t ht hst ↦ sub_lt_sub_right (hstrict hs ht hst) _,
        sub_self (θ a), by dsimp [τ]; linarith [hθb], fun t ht ↦ ?_⟩⟩
    have hexp : c₀ * unitCircleCurve (τ t) = circleMap 0 1 (θ t) := by
      simp only [c₀, τ, unitCircleCurve_apply, circleMap, zero_add, Complex.ofReal_one, one_mul,
        ← Complex.exp_add]
      congr 1
      push_cast
      ring
    change g (c₀ * unitCircleCurve (τ t)) = γ t
    rw [hexp, hgθ t ht]
  · -- Antitone branch: reversing `γ` makes the lift monotone, contradicting `hint = 2πi`.
    exfalso
    let θ_rev : ℝ → ℝ := fun t ↦ θ (a + b - t)
    have hrev_maps : MapsTo (fun t : ℝ ↦ a + b - t) (Icc a b) (Icc a b) :=
      fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hθ_rev_cont : ContinuousOn θ_rev (Icc a b) :=
      hθ_cont.comp (continuous_const.sub continuous_id).continuousOn hrev_maps
    have hθ_rev_mono : MonotoneOn θ_rev (Icc a b) :=
      fun s hs t ht hst ↦ hanti (hrev_maps ht) (hrev_maps hs) (by linarith)
    have hθ_rev_turn : θ_rev b = θ_rev a + 2 * Real.pi := by
      simp only [θ_rev, add_sub_cancel_right, add_sub_cancel_left]
      exact hθa
    have hrev_int := contourIntegral_inv_sub_apply_zero_of_monotoneOn hgc hgd hgi
      (isRectifiableJordanCurve_reversePath hγ) hθ_rev_cont hθ_rev_mono hθ_rev_turn
      fun t ht ↦ hgθ (a + b - t) (hrev_maps ht)
    rw [hg0, contourIntegral_reversePath hγ.le hγ.continuousOn, hint] at hrev_int
    have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := Complex.two_pi_I_ne_zero
    exact h2pi_ne (by linear_combination -hrev_int / 2)

end ConformalOrientation

/-! ### 3. Main orientation theorems -/

/-- **Carathéodory–Riemann positive-orientation criterion for rectifiable Jordan domains**:
if $\gamma$ is a bounded-variation rectifiable Jordan curve on $[a, b]$ enclosing
$\Omega = \mathrm{boundedComponent}(\gamma([a, b]))$ and $\int_\gamma (z - w_0)^{-1}\,dz = 2\pi i$
for some interior point $w_0 \in \Omega$, then $(\Omega, \gamma, a, b)$ is a positively oriented
Jordan domain. -/
theorem isPositivelyOrientedJordanDomain_of_windingNumber {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsRectifiableJordanCurve γ a b) (hΩ : Ω = boundedComponent (γ '' Icc a b))
    (hw : ∃ w₀ ∈ Ω, contourIntegral γ a b (fun z ↦ (z - w₀)⁻¹) = 2 * Real.pi * Complex.I) :
    IsPositivelyOrientedJordanDomain Ω γ a b := by
  obtain ⟨w₀, hw₀, hint⟩ := hw
  rw [isPositivelyOrientedJordanDomain_iff]
  refine ⟨exists_conformalJordanParametrization_of_windingNumber hγ hΩ hw₀ hint, ?_⟩
  set L : ℝ := pathLength γ a b
  set η : ℝ → ℂ := naturalParameterization γ (Icc a b) a
  have hw₀_hull : w₀ ∈ TauCeti.filledHull (γ '' Icc a b) \ (γ '' Icc a b) := by
    rwa [hΩ, boundedComponent_eq_filledHull_sdiff] at hw₀
  have hw₀_not_η : w₀ ∉ η '' uIcc 0 L := by
    rw [uIcc_of_le (pathLength_nonneg γ a b), pathLength_def,
      hγ.boundedVariationOn.image_naturalParameterization_Icc hγ.continuousOn hγ.le]
    exact hw₀_hull.2
  have hη_AC : AbsolutelyContinuousOnInterval η 0 L :=
    hγ.boundedVariationOn.absolutelyContinuousOnInterval_naturalParameterization
      hγ.continuousOn hγ.le
  have hwind_one : TauCeti.Contour.windingNumber η 0 L w₀ = 1 := by
    rw [hη_AC.windingNumber_eq_integral hw₀_not_η]
    have hcont_eq : ∫ u in (0 : ℝ)..L, (η u - w₀)⁻¹ * deriv η u =
        contourIntegral γ a b (fun z ↦ (z - w₀)⁻¹) := by
      rw [contourIntegral_def]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only [η, L]
      simp only [smul_eq_mul, mul_comm]
    rw [hcont_eq, hint]
    exact inv_mul_cancel₀ Complex.two_pi_I_ne_zero
  have hsign_eq := hγ.continuousOn.windingNumber_naturalParameterization_eq_jordanSign
    hγ.closed hγ.injOn hw₀_hull
  rw [← pathLength_def] at hsign_eq
  have hsign_one : TauCeti.Contour.jordanSign η 0 L = 1 := by
    rw [hwind_one, ← Int.cast_one] at hsign_eq
    exact Int.cast_inj.mp hsign_eq.symm
  exact ae_nhdsWithin_domainStolzCone_neBot_of_jordanSign_eq_one hγ hΩ hsign_one

/-- Reversing the standard unit circle parametrization destroys positive orientation on the open
unit disc. -/
theorem not_isPositivelyOrientedJordanDomain_reverse_unitCircleCurve :
    ¬ IsPositivelyOrientedJordanDomain unitDisc (reversePath unitCircleCurve 0 (2 * Real.pi)) 0
      (2 * Real.pi) := by
  intro hpos
  obtain ⟨⟨φ, hφ⟩, -⟩ := (isPositivelyOrientedJordanDomain_iff _ _ _ _).mp hpos
  obtain ⟨hrev_J, -, hφ_diff, hφ_inj, hφ_img, hφ_cont, -, τ, hτ_cont, hτ_strict, hτ0, hτ2pi,
    hτ_eq⟩ := (isConformalJordanParametrization_iff _ _ _ _ _).mp hφ
  have hφ0_mem : φ 0 ∈ unitDisc := hφ_img ▸ ⟨0, zero_mem_unitDisc, rfl⟩
  have hpos_int := contourIntegral_inv_sub_apply_zero_of_monotoneOn hφ_cont
    (unitDisc_eq_ball ▸ hφ_diff) hφ_inj hrev_J hτ_cont hτ_strict.monotoneOn
    (by linarith [hτ0, hτ2pi]) fun t ht ↦ by
      simpa only [unitCircleCurve_eq_circleMap] using hτ_eq t ht
  have hunit_int :
      contourIntegral unitCircleCurve 0 (2 * Real.pi) (fun z ↦ (z - φ 0)⁻¹) =
        2 * Real.pi * Complex.I := by
    rw [← scaledCircleCurve_one, contourIntegral_scaledCircleCurve_eq_circleIntegral]
    have hcauchy :=
      Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        (R := 1) (c := 0) (w := φ 0) (s := ∅) (f := fun _ ↦ (1 : ℂ))
        countable_empty (unitDisc_eq_ball ▸ hφ0_mem) continuousOn_const
        fun _ _ ↦ differentiableAt_const 1
    simpa only [smul_eq_mul, mul_one] using hcauchy
  rw [contourIntegral_reversePath Real.two_pi_pos.le isRectifiablePath_unitCircleCurve.continuousOn,
    hunit_int] at hpos_int
  have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := Complex.two_pi_I_ne_zero
  exact h2pi_ne (by linear_combination -hpos_int / 2)

end PaperLib.SmirnovDomains

end
