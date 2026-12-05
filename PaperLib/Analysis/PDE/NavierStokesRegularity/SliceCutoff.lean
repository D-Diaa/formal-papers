module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.VorticityTest
public import PaperLib.Analysis.PDE.NavierStokesRegularity.SobolevCommutator

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Basic.Interpolation
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.MollifiedPde
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Smooth Cutoffs, $L^2$ Convergence, and Slice-Mollification Helpers

Provides explicit smooth spatial and temporal cutoffs on parabolic cylinders together with $L^2$
convergence, vorticity-test Lipschitz, and spacetime-to-slice mollification helpers.

## Main definitions

* `IncompressibleNavierStokes.radCut`: smooth radial spatial cutoff equal to `1` on
  `euclidBall 0 R'` and compactly supported inside `euclidBall 0 R`.
* `IncompressibleNavierStokes.timeRamp`: smooth temporal ramp equal to `0` for
  `t ≤ -R ^ 2 + (R ^ 2 - R' ^ 2) / 4` and `1` for `t ≥ -R' ^ 2`.

## Main results

* `IncompressibleNavierStokes.radCut_fderiv_laplacian_bound`,
  `IncompressibleNavierStokes.timeRamp_deriv_bound`: quantitative derivative and Laplacian bounds
  for `radCut` and `timeRamp` when `1 / 2 ≤ R' < R ≤ 3 / 4`.
* `IncompressibleNavierStokes.tendsto_setIntegral_mul_of_l2_both`,
  `IncompressibleNavierStokes.tendsto_setIntegral_bdd_lip_sq_of_l2`: $L^2$ convergence helpers for
  products and bounded Lipschitz compositions under set integrals.
* `IncompressibleNavierStokes.vortPhi_lipschitz`,
  `IncompressibleNavierStokes.vortHWeight_bdd_lip`,
  `IncompressibleNavierStokes.vortPsi_lipschitz`: Lipschitz and boundedness estimates for the
  vorticity test functions.
* `IncompressibleNavierStokes.tendsto_sq_stMollify_sub_sliceConv_on`,
  `IncompressibleNavierStokes.tendsto_sq_fderiv_stMollify_sub_sliceConvDeriv_on`: $L^2$
  convergence on `euclidBall 0 R ×ˢ I` as $\varepsilon \to 0^+$ of `stMollify` and its spatial
  derivatives to `sliceConv` and `sliceConvDeriv`.
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open PaperLib.Analysis.IncompressibleNavierStokesRegularity
open EuclideanSpace MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Laplacian RealInnerProductSpace Topology

/-! ### 1. Explicit smooth spatial and temporal cutoffs -/

/-- Canonical 1D smooth bump supported on $(0, 1)$ with unit integral. -/
def bump01 : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

lemma bump01_normed_eq_zero_of_notMem {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    bump01.normed (volume : Measure ℝ) t = 0 := by
  by_contra hne
  have hmem : t ∈ ball (1 / 2 : ℝ) bump01.rOut :=
    bump01.support_normed_eq (μ := volume) ▸ Function.mem_support.mpr hne
  rw [Metric.mem_ball, Real.dist_eq] at hmem
  dsimp only [bump01] at hmem
  exact ht ⟨by linarith [(abs_lt.mp hmem).1], by linarith [(abs_lt.mp hmem).2]⟩

lemma integral_bump01_normed_Ioo :
    ∫ t in (0 : ℝ)..1, bump01.normed (volume : Measure ℝ) t = 1 := by
  have h_eq : ∫ t in (0 : ℝ)..1, bump01.normed (volume : Measure ℝ) t =
      ∫ t : ℝ, bump01.normed (volume : Measure ℝ) t := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · simp [ht]
    · simp only [ht, not_false_eq_true, indicator_of_notMem]
      exact (bump01_normed_eq_zero_of_notMem fun h ↦ ht ⟨h.1, h.2.le⟩).symm
  rw [h_eq, bump01.integral_normed]

/-- Smooth decreasing step function equal to `1` on `(-∞, 0]` and `0` on `[1, ∞)`. -/
def unitDecBump (s : ℝ) : ℝ :=
  1 - ∫ t in (0 : ℝ)..s, bump01.normed (volume : Measure ℝ) t

lemma hasDerivAt_unitDecBump (s : ℝ) :
    HasDerivAt unitDecBump (-bump01.normed (volume : Measure ℝ) s) s := by
  have hc : Continuous (bump01.normed (volume : Measure ℝ)) :=
    (bump01.contDiff_normed (n := ⊤)).continuous
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  exact (((hasDerivAt_const s (1 : ℝ)).sub hi).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (zero_sub _)

lemma contDiff_unitDecBump : ContDiff ℝ ∞ unitDecBump := by
  have hder : deriv unitDecBump = fun s ↦ -bump01.normed (volume : Measure ℝ) s :=
    funext fun s ↦ (hasDerivAt_unitDecBump s).deriv
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun s ↦ (hasDerivAt_unitDecBump s).differentiableAt,
    hder ▸ (bump01.contDiff_normed (n := ⊤)).neg⟩

lemma unitDecBump_eq_one_of_nonpos {s : ℝ} (hs : s ≤ 0) : unitDecBump s = 1 := by
  dsimp only [unitDecBump]
  have hz : ∫ t in (0 : ℝ)..s, bump01.normed (volume : Measure ℝ) t = 0 := by
    have hcon : ∫ t in (0 : ℝ)..s, bump01.normed (volume : Measure ℝ) t =
        ∫ _ in (0 : ℝ)..s, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_ge hs] at ht
        exact bump01_normed_eq_zero_of_notMem fun h ↦ by linarith [h.1, ht.2]
    rw [hcon, intervalIntegral.integral_zero]
  rw [hz, sub_zero]

lemma unitDecBump_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) : unitDecBump s = 0 := by
  dsimp only [unitDecBump]
  have hc : Continuous (bump01.normed (volume : Measure ℝ)) :=
    (bump01.contDiff_normed (n := ⊤)).continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
    (hc.intervalIntegrable 1 s), integral_bump01_normed_Ioo]
  have hz : ∫ t in (1 : ℝ)..s, bump01.normed (volume : Measure ℝ) t = 0 := by
    have hcon : ∫ t in (1 : ℝ)..s, bump01.normed (volume : Measure ℝ) t =
        ∫ _ in (1 : ℝ)..s, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hs] at ht
        exact bump01_normed_eq_zero_of_notMem fun h ↦ by linarith [h.2, ht.1]
    rw [hcon, intervalIntegral.integral_zero]
  rw [hz, add_zero, sub_self]

@[simp] lemma unitDecBump_zero : unitDecBump 0 = 1 := unitDecBump_eq_one_of_nonpos le_rfl

@[simp] lemma unitDecBump_one : unitDecBump 1 = 0 := unitDecBump_eq_zero_of_one_le le_rfl

lemma unitDecBump_nonneg (s : ℝ) : 0 ≤ unitDecBump s := by
  rcases le_total s 0 with h0 | h0
  · rw [unitDecBump_eq_one_of_nonpos h0]; exact zero_le_one
  · rcases le_total 1 s with h1 | h1
    · rw [unitDecBump_eq_zero_of_one_le h1]
    · have hc : Continuous (bump01.normed (volume : Measure ℝ)) :=
        (bump01.contDiff_normed (n := ⊤)).continuous
      have hsub : ∫ t in (0 : ℝ)..1, bump01.normed (volume : Measure ℝ) t =
          (∫ t in (0 : ℝ)..s, bump01.normed (volume : Measure ℝ) t) +
            ∫ t in s..1, bump01.normed (volume : Measure ℝ) t :=
        (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s)
          (hc.intervalIntegrable s 1)).symm
      have hnn : 0 ≤ ∫ t in s..1, bump01.normed (volume : Measure ℝ) t :=
        intervalIntegral.integral_nonneg h1 fun _ _ ↦ bump01.nonneg_normed _
      rw [integral_bump01_normed_Ioo] at hsub
      dsimp only [unitDecBump]; linarith

lemma unitDecBump_le_one (s : ℝ) : unitDecBump s ≤ 1 := by
  rcases le_total s 0 with h0 | h0
  · rw [unitDecBump_eq_one_of_nonpos h0]
  · have hnn : 0 ≤ ∫ t in (0 : ℝ)..s, bump01.normed (volume : Measure ℝ) t :=
      intervalIntegral.integral_nonneg h0 fun _ _ ↦ bump01.nonneg_normed _
    dsimp only [unitDecBump]; linarith

lemma bump01_normed_bdd :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, bump01.normed (volume : Measure ℝ) s ≤ C := by
  obtain ⟨B, hB⟩ := (bump01.hasCompactSupport_normed (μ := volume)).exists_bound_of_continuous
    (bump01.contDiff_normed (n := ⊤)).continuous
  refine ⟨max B 1, by positivity, fun s ↦ ?_⟩
  exact (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hB s)).trans (le_max_left _ _)

lemma unitDecBump_deriv_bdd :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (∀ s : ℝ, |deriv unitDecBump s| ≤ C₁) ∧
      (∀ s : ℝ, |deriv (deriv unitDecBump) s| ≤ C₂) := by
  obtain ⟨C₁, hC₁, hB₁⟩ := bump01_normed_bdd
  have hcs : HasCompactSupport (deriv (bump01.normed (volume : Measure ℝ))) :=
    (bump01.hasCompactSupport_normed (μ := volume)).deriv
  have hcd_b : ContDiff ℝ 1 (bump01.normed (volume : Measure ℝ)) := bump01.contDiff_normed
  obtain ⟨B₂, hB₂⟩ := hcs.exists_bound_of_continuous (hcd_b.continuous_deriv le_rfl)
  refine ⟨C₁, max B₂ 1, hC₁, by positivity, fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [(hasDerivAt_unitDecBump s).deriv, abs_neg,
      abs_of_nonneg (bump01.nonneg_normed s)]
    exact hB₁ s
  · have hder : deriv unitDecBump = fun t ↦ -bump01.normed (volume : Measure ℝ) t :=
      funext fun t ↦ (hasDerivAt_unitDecBump t).deriv
    rw [hder]
    change |deriv (-bump01.normed (volume : Measure ℝ)) s| ≤ max B₂ 1
    rw [deriv.neg, abs_neg]
    exact le_trans (by simpa [Real.norm_eq_abs] using hB₂ s) (le_max_left _ _)

/-- Explicit radial spatial cutoff equal to `1` on `closedBall 0 R'` and supported in
`closedBall 0 ((R' + R) / 2)`. -/
def radCut (R' R : ℝ) (x : Vec3) : ℝ :=
  unitDecBump ((‖x‖ ^ 2 - R' ^ 2) / (((R' + R) / 2) ^ 2 - R' ^ 2))

lemma contDiff_radCut (R' R : ℝ) : ContDiff ℝ ∞ (radCut R' R) := by
  have hnorm_sq : ContDiff ℝ ∞ (fun x : Vec3 ↦ ‖x‖ ^ 2) := by
    have heq : (fun x : Vec3 ↦ ‖x‖ ^ 2) = fun x ↦ ⟪x, x⟫ :=
      funext fun x ↦ (real_inner_self_eq_norm_sq x).symm
    rw [heq]; exact contDiff_id.inner ℝ contDiff_id
  exact contDiff_unitDecBump.comp ((hnorm_sq.sub contDiff_const).div_const _)

lemma radCut_nonneg (R' R : ℝ) (x : Vec3) : 0 ≤ radCut R' R x :=
  unitDecBump_nonneg _

lemma radCut_le_one (R' R : ℝ) (x : Vec3) : radCut R' R x ≤ 1 :=
  unitDecBump_le_one _

lemma radCut_eq_one_of_mem_ball {R' R : ℝ} (hR' : 0 ≤ R') (hRR' : R' < R)
    {x : Vec3} (hx : x ∈ euclidBall 0 R') : radCut R' R x = 1 := by
  have hx_le : ‖x‖ ≤ R' := by
    rw [euclidBall_def, mem_ball_zero_iff] at hx; exact hx.le
  have hRmid : R' < (R' + R) / 2 := by linarith
  have hd : 0 < ((R' + R) / 2) ^ 2 - R' ^ 2 := by nlinarith
  have harg : (‖x‖ ^ 2 - R' ^ 2) / (((R' + R) / 2) ^ 2 - R' ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x]) hd.le
  exact unitDecBump_eq_one_of_nonpos harg

lemma radCut_eq_zero_of_norm_ge {R' R : ℝ} (hR' : 0 ≤ R') (hRR' : R' < R)
    {x : Vec3} (hx : (R' + R) / 2 ≤ ‖x‖) : radCut R' R x = 0 := by
  have hRmid : R' < (R' + R) / 2 := by linarith
  have hd : 0 < ((R' + R) / 2) ^ 2 - R' ^ 2 := by nlinarith
  have hnum : ((R' + R) / 2) ^ 2 - R' ^ 2 ≤ ‖x‖ ^ 2 - R' ^ 2 := by nlinarith
  exact unitDecBump_eq_zero_of_one_le ((one_le_div hd).mpr hnum)

lemma tsupport_radCut_subset {R' R : ℝ} (hR' : 0 ≤ R') (hRR' : R' < R) :
    tsupport (radCut R' R) ⊆ euclidBall 0 R := by
  have hmid_lt : (R' + R) / 2 < R := by linarith
  have hsub : Function.support (radCut R' R) ⊆ closedBall 0 ((R' + R) / 2) := by
    intro x hx
    rw [Function.mem_support] at hx
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    rw [not_le] at hlt
    exact hx (radCut_eq_zero_of_norm_ge hR' hRR' hlt.le)
  refine (closure_minimal hsub isClosed_closedBall).trans fun x hx ↦ ?_
  rw [euclidBall_def, mem_ball_zero_iff]
  exact (mem_closedBall_zero_iff.mp hx).trans_lt hmid_lt

lemma hasCompactSupport_radCut {R' R : ℝ} (hR' : 0 ≤ R') (hRR' : R' < R) :
    HasCompactSupport (radCut R' R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
    (subset_closure.trans ((tsupport_radCut_subset hR' hRR').trans (by
      rw [euclidBall_def]; exact ball_subset_closedBall)))

lemma radCut_fderiv_laplacian_bound :
    ∃ C_z : ℝ, 0 < C_z ∧ ∀ {R' R : ℝ}, 1 / 2 ≤ R' → R' < R → R ≤ 3 / 4 →
      (∀ x : Vec3, ‖fderiv ℝ (radCut R' R) x‖ ≤ C_z / (R - R')) ∧
      (∀ x : Vec3, |Δ (fun y ↦ (radCut R' R y) ^ 2) x| ≤ C_z / (R - R') ^ 2) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hD₁, hD₂⟩ := unitDecBump_deriv_bdd
  refine ⟨max (4 * C₁) (12 * C₁ + 32 * C₁ ^ 2 + 32 * C₂), by positivity,
    fun {R' R} hR' hRR' hR ↦ ?_⟩
  let Rmid : ℝ := (R' + R) / 2
  let d : ℝ := Rmid ^ 2 - R' ^ 2
  have hd_pos : 0 < d := by dsimp only [d, Rmid]; nlinarith
  have hd_ge : (R - R') / 2 ≤ d := by dsimp only [d, Rmid]; nlinarith
  have hd_inv : d⁻¹ ≤ 2 / (R - R') := by
    rw [inv_eq_one_div, div_le_div_iff₀ hd_pos (by linarith)]
    linarith
  have hd_inv2 : d⁻¹ ^ 2 ≤ 4 / (R - R') ^ 2 := by
    calc d⁻¹ ^ 2 ≤ (2 / (R - R')) ^ 2 := pow_le_pow_left₀ (by positivity) hd_inv 2
      _ = 4 / (R - R') ^ 2 := by rw [div_pow]; ring
  let g : ℝ → ℝ := fun s ↦ unitDecBump ((s - R' ^ 2) / d)
  let gsq : ℝ → ℝ := fun s ↦ (g s) ^ 2
  have hg_cd : ContDiff ℝ ∞ g :=
    contDiff_unitDecBump.comp ((contDiff_id.sub contDiff_const).div_const d)
  have hgsq_cd : ContDiff ℝ ∞ gsq := hg_cd.pow 2
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (d⁻¹ * deriv unitDecBump ((s - R' ^ 2) / d)) s :=
    fun s ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (t - R' ^ 2) / d) (d⁻¹) s := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id s).sub_const (R' ^ 2)).div_const d
      have hu := ((contDiff_unitDecBump.differentiable (by simp)
        ((s - R' ^ 2) / d)).hasDerivAt).comp s hlin
      exact (hu : HasDerivAt g _ s).congr_deriv (mul_comm _ _)
  have hgsq_deriv : ∀ s : ℝ,
      HasDerivAt gsq (2 * g s * (d⁻¹ * deriv unitDecBump ((s - R' ^ 2) / d))) s := fun s ↦ by
    have h := (hg_deriv s).pow 2
    exact (h : HasDerivAt gsq _ s).congr_deriv (by ring)
  have hg_deriv_bdd : ∀ s : ℝ, |deriv g s| ≤ C₁ * d⁻¹ := fun s ↦ by
    rw [(hg_deriv s).deriv, abs_mul, abs_of_pos (inv_pos.mpr hd_pos), mul_comm d⁻¹]
    exact mul_le_mul_of_nonneg_right (hD₁ _) (inv_pos.mpr hd_pos).le
  have hgsq_deriv_bdd : ∀ s : ℝ, |deriv gsq s| ≤ 2 * C₁ * d⁻¹ := fun s ↦ by
    rw [(hgsq_deriv s).deriv, show 2 * g s * (d⁻¹ * deriv unitDecBump ((s - R' ^ 2) / d)) =
      2 * g s * deriv g s from by rw [(hg_deriv s).deriv]]
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
    have hg0 : 0 ≤ g s := unitDecBump_nonneg _
    have hg1 : g s ≤ 1 := unitDecBump_le_one _
    calc 2 * |g s| * |deriv g s| ≤ 2 * 1 * (C₁ * d⁻¹) := by
          gcongr
          · exact abs_le.mpr ⟨by linarith, hg1⟩
          · exact hg_deriv_bdd s
      _ = 2 * C₁ * d⁻¹ := by ring
  have hg_deriv2_bdd : ∀ s : ℝ, |deriv (deriv g) s| ≤ C₂ * d⁻¹ ^ 2 := fun s ↦ by
    have heq : deriv g = fun t ↦ d⁻¹ * deriv unitDecBump ((t - R' ^ 2) / d) :=
      funext fun t ↦ (hg_deriv t).deriv
    rw [heq]
    have hlin : HasDerivAt (fun t : ℝ ↦ (t - R' ^ 2) / d) d⁻¹ s := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id s).sub_const (R' ^ 2)).div_const d
    have hdu : deriv unitDecBump = fun t ↦ -bump01.normed (volume : Measure ℝ) t :=
      funext fun t ↦ (hasDerivAt_unitDecBump t).deriv
    have hder1 : DifferentiableAt ℝ (deriv unitDecBump) ((s - R' ^ 2) / d) := by
      rw [hdu]; exact ((bump01.contDiff_normed (n := ⊤)).neg.differentiable (by simp) _)
    have hc := (hder1.hasDerivAt.comp s hlin).const_mul d⁻¹
    rw [show (fun t ↦ d⁻¹ * deriv unitDecBump ((t - R' ^ 2) / d)) =
        fun y ↦ d⁻¹ * (deriv unitDecBump ∘ fun t ↦ (t - R' ^ 2) / d) y from rfl,
      hc.deriv, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
    calc d⁻¹ * (|deriv (deriv unitDecBump) ((s - R' ^ 2) / d)| * d⁻¹)
        ≤ d⁻¹ * (C₂ * d⁻¹) := by gcongr; exact hD₂ _
      _ = C₂ * d⁻¹ ^ 2 := by ring
  have hgsq_deriv2_bdd : ∀ s : ℝ,
      |deriv (deriv gsq) s| ≤ 2 * C₁ ^ 2 * d⁻¹ ^ 2 + 2 * C₂ * d⁻¹ ^ 2 := fun s ↦ by
    have heq : deriv gsq = fun t ↦ 2 * g t * deriv g t :=
      funext fun t ↦ by rw [(hgsq_deriv t).deriv, (hg_deriv t).deriv]
    rw [heq]
    have h1 : HasDerivAt (fun t ↦ 2 * g t) (2 * deriv g s) s :=
      ((hg_cd.differentiable (by simp) s).hasDerivAt.const_mul 2)
    have hdu : deriv unitDecBump = fun t ↦ -bump01.normed (volume : Measure ℝ) t :=
      funext fun t ↦ (hasDerivAt_unitDecBump t).deriv
    have hdg_cd : ContDiff ℝ ∞ (deriv g) := by
      have heq_d : deriv g =
          fun t ↦ d⁻¹ * -bump01.normed (volume : Measure ℝ) ((t - R' ^ 2) / d) :=
        funext fun t ↦ by rw [(hg_deriv t).deriv, hdu]
      rw [heq_d]
      exact contDiff_const.mul ((bump01.contDiff_normed (n := ⊤)).neg.comp
        ((contDiff_id.sub contDiff_const).div_const d))
    have h2 : HasDerivAt (deriv g) (deriv (deriv g) s) s :=
      (hdg_cd.differentiable (by simp) s).hasDerivAt
    have hprod : HasDerivAt (fun t ↦ 2 * g t * deriv g t)
        (2 * deriv g s * deriv g s + 2 * g s * deriv (deriv g) s) s :=
      h1.mul h2
    rw [hprod.deriv]
    calc |2 * deriv g s * deriv g s + 2 * g s * deriv (deriv g) s|
        ≤ |2 * deriv g s * deriv g s| + |2 * g s * deriv (deriv g) s| := abs_add_le _ _
      _ = 2 * |deriv g s| ^ 2 + 2 * |g s| * |deriv (deriv g) s| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two]; ring
      _ ≤ 2 * (C₁ * d⁻¹) ^ 2 + 2 * 1 * (C₂ * d⁻¹ ^ 2) := by
          gcongr
          · exact hg_deriv_bdd s
          · exact abs_le.mpr ⟨by linarith [unitDecBump_nonneg ((s - R' ^ 2) / d)],
              unitDecBump_le_one _⟩
          · exact hg_deriv2_bdd s
      _ = 2 * C₁ ^ 2 * d⁻¹ ^ 2 + 2 * C₂ * d⁻¹ ^ 2 := by ring
  have hr_sub : (R - R') ≤ 1 / 4 := by linarith
  have hrr : 1 / (R - R') ≤ 1 / (4 * (R - R') ^ 2) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith [sub_pos.mpr hRR']
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : ‖x‖ < R
    · have hrc : radCut R' R = fun y ↦ g ⟪y, y⟫ :=
        funext fun y ↦ by simp only [radCut, g, Rmid, d, real_inner_self_eq_norm_sq]
      have h_in : HasFDerivAt (fun y : Vec3 ↦ ⟪y, y⟫) ((2 : ℝ) • innerSL ℝ x) x := by
        refine ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
        ext v; simp [real_inner_comm, two_smul]
      have hfd : fderiv ℝ (fun y : Vec3 ↦ g ⟪y, y⟫) x =
          deriv g ⟪x, x⟫ • ((2 : ℝ) • innerSL ℝ x) :=
        ((hg_cd.differentiable (by simp) ⟪x, x⟫).hasDerivAt.comp_hasFDerivAt
          (f := fun y : Vec3 ↦ ⟪y, y⟫) x h_in).fderiv
      rw [hrc, hfd]
      have hnorm_in : ‖innerSL ℝ x‖ ≤ ‖x‖ :=
        (innerSL ℝ x).opNorm_le_bound (norm_nonneg x) fun v ↦ by
          simpa [Real.norm_eq_abs] using abs_real_inner_le_norm x v
      calc ‖deriv g ⟪x, x⟫ • ((2 : ℝ) • innerSL ℝ x)‖
          = |deriv g ⟪x, x⟫| * (2 * ‖innerSL ℝ x‖) := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg zero_le_two]
        _ ≤ (C₁ * d⁻¹) * (2 * ‖x‖) := by
            gcongr; exact hg_deriv_bdd _
        _ ≤ (C₁ * (2 / (R - R'))) * (2 * 1) := by
            gcongr; linarith
        _ = (4 * C₁) / (R - R') := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) (by linarith)
    · have hnot : x ∉ tsupport (radCut R' R) := fun hm ↦
        hx (by simpa [euclidBall_def, mem_ball_zero_iff] using
          (tsupport_radCut_subset (by linarith) hRR' hm))
      have h0 : radCut R' R =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      rw [h0.fderiv_eq]; simp only [fderiv_zero, Pi.zero_apply, norm_zero]
      exact div_nonneg (by positivity) (by linarith)
  · by_cases hx : ‖x‖ < R
    · have hrc2 : (fun y ↦ (radCut R' R y) ^ 2) = fun y ↦ gsq ⟪y, y⟫ :=
        funext fun y ↦ by simp only [radCut, gsq, g, Rmid, d, real_inner_self_eq_norm_sq]
      have hfd_fun : ∀ y : Vec3, fderiv ℝ (fun z ↦ gsq ⟪z, z⟫) y =
          (2 * deriv gsq ⟪y, y⟫) • innerSL ℝ y := fun y ↦ by
        have h_in : HasFDerivAt (fun z : Vec3 ↦ ⟪z, z⟫) ((2 : ℝ) • innerSL ℝ y) y := by
          refine ((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).congr_fderiv ?_
          ext v; simp [real_inner_comm, two_smul]
        have hfd : HasFDerivAt (fun z : Vec3 ↦ gsq ⟪z, z⟫)
            (deriv gsq ⟪y, y⟫ • ((2 : ℝ) • innerSL ℝ y)) y :=
          (hgsq_cd.differentiable (by simp) ⟪y, y⟫).hasDerivAt.comp_hasFDerivAt
            (f := fun z : Vec3 ↦ ⟪z, z⟫) y h_in
        rw [hfd.fderiv, smul_smul, mul_comm (deriv gsq _)]
      have hcomp_cd : ContDiff ℝ ∞ (fun y : Vec3 ↦ gsq ⟪y, y⟫) :=
        hgsq_cd.comp (contDiff_id.inner ℝ contDiff_id)
      have hlap := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
        (EuclideanSpace.basisFun (Fin 3) ℝ)
        ((hcomp_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)
      rw [hrc2, hlap]
      have hterm (j : Fin 3) :
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ gsq ⟪z, z⟫) y (basisFun (Fin 3) ℝ j)) x
              (basisFun (Fin 3) ℝ j) =
            4 * (x j) ^ 2 * deriv (deriv gsq) ⟪x, x⟫ + 2 * deriv gsq ⟪x, x⟫ := by
        have hfn : (fun y ↦ fderiv ℝ (fun z ↦ gsq ⟪z, z⟫) y (basisFun (Fin 3) ℝ j)) =
            fun y ↦ 2 * deriv gsq ⟪y, y⟫ * y j := funext fun y ↦ by
          rw [hfd_fun y, smul_apply, innerSL_apply_apply, basisFun_apply,
            EuclideanSpace.inner_single_right]
          simp only [starRingEnd_apply, star_trivial]
          ring
        rw [hfn]
        have h_in : HasFDerivAt (fun z : Vec3 ↦ ⟪z, z⟫) (2 • innerSL ℝ x) x := by
          refine ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
          ext v; simp [real_inner_comm, two_smul]
        have hdu : deriv unitDecBump = fun t ↦ -bump01.normed (volume : Measure ℝ) t :=
          funext fun t ↦ (hasDerivAt_unitDecBump t).deriv
        have hdgsq_cd : ContDiff ℝ ∞ (deriv gsq) := by
          have heq_d : deriv gsq = fun t ↦
              2 * g t * (d⁻¹ * -bump01.normed (volume : Measure ℝ) ((t - R' ^ 2) / d)) :=
            funext fun t ↦ by rw [(hgsq_deriv t).deriv, hdu]
          rw [heq_d]
          exact (contDiff_const.mul hg_cd).mul (contDiff_const.mul
            ((bump01.contDiff_normed (n := ⊤)).neg.comp
              ((contDiff_id.sub contDiff_const).div_const d)))
        have hd_gsq := (hdgsq_cd.differentiable (by simp) ⟪x, x⟫).hasDerivAt
        have hd1 : HasFDerivAt (fun y : Vec3 ↦ 2 * deriv gsq ⟪y, y⟫)
            ((2 : ℝ) • deriv (deriv gsq) ⟪x, x⟫ • (2 • innerSL ℝ x)) x :=
          (hd_gsq.comp_hasFDerivAt (f := fun z : Vec3 ↦ ⟪z, z⟫) x h_in).const_mul 2
        have hd2 : HasFDerivAt (fun y : Vec3 ↦ y j) (proj j : Vec3 →L[ℝ] ℝ) x :=
          (proj j : Vec3 →L[ℝ] ℝ).hasFDerivAt
        have hprod := hd1.mul hd2
        rw [show (fun y : Vec3 ↦ 2 * deriv gsq ⟪y, y⟫ * y j) =
          (fun y ↦ 2 * deriv gsq ⟪y, y⟫) * (fun y ↦ y j) from rfl, hprod.fderiv]
        simp [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, basisFun_apply,
          EuclideanSpace.inner_single_right]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hsum1 : ∑ j : Fin 3, 4 * (x j) ^ 2 * deriv (deriv gsq) ⟪x, x⟫ =
          4 * (∑ j : Fin 3, (x j) ^ 2) * deriv (deriv gsq) ⟪x, x⟫ := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [hsum1]
      have hsum_sq : ∑ j : Fin 3, (x j) ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [sq]
      rw [hsum_sq, Nat.cast_ofNat,
        show (3 : ℝ) * (2 * deriv gsq ⟪x, x⟫) = 6 * deriv gsq ⟪x, x⟫ by ring]
      calc |4 * ‖x‖ ^ 2 * deriv (deriv gsq) ⟪x, x⟫ + 6 * deriv gsq ⟪x, x⟫|
          ≤ |4 * ‖x‖ ^ 2 * deriv (deriv gsq) ⟪x, x⟫| + |6 * deriv gsq ⟪x, x⟫| :=
            abs_add_le _ _
        _ = 4 * ‖x‖ ^ 2 * |deriv (deriv gsq) ⟪x, x⟫| + 6 * |deriv gsq ⟪x, x⟫| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
              abs_of_nonneg (by positivity), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        _ ≤ 4 * 1 * (2 * C₁ ^ 2 * d⁻¹ ^ 2 + 2 * C₂ * d⁻¹ ^ 2) +
              6 * (2 * C₁ * d⁻¹) := by
            gcongr
            · nlinarith [norm_nonneg x]
            · exact hgsq_deriv2_bdd _
            · exact hgsq_deriv_bdd _
        _ = 4 * (2 * C₁ ^ 2 * d⁻¹ ^ 2 + 2 * C₂ * d⁻¹ ^ 2) +
              6 * (2 * C₁ * d⁻¹) := by ring
        _ ≤ 4 * (2 * C₁ ^ 2 * (4 / (R - R') ^ 2) + 2 * C₂ * (4 / (R - R') ^ 2)) +
              6 * (2 * C₁ * (2 / (R - R'))) := by gcongr
        _ = (32 * C₁ ^ 2 + 32 * C₂) / (R - R') ^ 2 + (24 * C₁) * (1 / (R - R')) := by ring
        _ ≤ (32 * C₁ ^ 2 + 32 * C₂) / (R - R') ^ 2 +
              (24 * C₁) * (1 / (4 * (R - R') ^ 2)) := by
            gcongr
        _ = (6 * C₁ + 32 * C₁ ^ 2 + 32 * C₂) / (R - R') ^ 2 := by
            have hne : R - R' ≠ 0 := sub_ne_zero.mpr hRR'.ne'
            field_simp; ring
        _ ≤ (max (4 * C₁) (12 * C₁ + 32 * C₁ ^ 2 + 32 * C₂)) / (R - R') ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
            exact le_trans (by linarith) (le_max_right _ _)
    · have hnot : x ∉ tsupport (fun y ↦ (radCut R' R y) ^ 2) := fun hm ↦ by
        have hsub : tsupport (fun y ↦ (radCut R' R y) ^ 2) ⊆
            tsupport (radCut R' R) :=
          closure_mono fun y hy ↦ by
            simpa [Function.mem_support, sq_eq_zero_iff] using hy
        exact hx (by simpa [euclidBall_def, mem_ball_zero_iff] using
          tsupport_radCut_subset (by linarith) hRR' (hsub hm))
      have h0 : Δ (fun y ↦ (radCut R' R y) ^ 2) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (TauCeti.tsupport_laplacian_subset _ hm)
      rw [h0, abs_zero]
      exact div_nonneg (by positivity) (sq_nonneg _)

/-- Explicit temporal ramp equal to `0` for `t ≤ -R^2 + (R^2 - R'^2)/4` and `1` for
`t ≥ -(R')^2`. -/
def timeRamp (R' R t : ℝ) : ℝ :=
  1 - unitDecBump ((t - (-R ^ 2 + (R ^ 2 - R' ^ 2) / 4)) / ((3 / 4 : ℝ) * (R ^ 2 - R' ^ 2)))

lemma contDiff_timeRamp (R' R : ℝ) : ContDiff ℝ ∞ (timeRamp R' R) :=
  contDiff_const.sub (contDiff_unitDecBump.comp ((contDiff_id.sub contDiff_const).div_const _))

lemma timeRamp_nonneg (R' R t : ℝ) : 0 ≤ timeRamp R' R t := by
  dsimp only [timeRamp]; linarith [unitDecBump_le_one
    ((t - (-R ^ 2 + (R ^ 2 - R' ^ 2) / 4)) / ((3 / 4 : ℝ) * (R ^ 2 - R' ^ 2)))]

lemma timeRamp_le_one (R' R t : ℝ) : timeRamp R' R t ≤ 1 := by
  dsimp only [timeRamp]; linarith [unitDecBump_nonneg
    ((t - (-R ^ 2 + (R ^ 2 - R' ^ 2) / 4)) / ((3 / 4 : ℝ) * (R ^ 2 - R' ^ 2)))]

lemma timeRamp_eq_zero_of_le {R' R : ℝ} (hR' : 0 ≤ R') (hRR' : R' < R) {t : ℝ}
    (ht : t ≤ -R ^ 2 + (R ^ 2 - R' ^ 2) / 4) : timeRamp R' R t = 0 := by
  have hd : 0 < (3 / 4 : ℝ) * (R ^ 2 - R' ^ 2) := by nlinarith
  have harg : (t - (-R ^ 2 + (R ^ 2 - R' ^ 2) / 4)) / ((3 / 4 : ℝ) * (R ^ 2 - R' ^ 2)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  dsimp only [timeRamp]
  rw [unitDecBump_eq_one_of_nonpos harg, sub_self]

lemma timeRamp_eq_one_of_ge {R' R : ℝ} (hR' : 0 ≤ R') (hRR' : R' < R) {t : ℝ}
    (ht : -R' ^ 2 ≤ t) : timeRamp R' R t = 1 := by
  have hd : 0 < (3 / 4 : ℝ) * (R ^ 2 - R' ^ 2) := by nlinarith
  have hnum : (3 / 4 : ℝ) * (R ^ 2 - R' ^ 2) ≤ t - (-R ^ 2 + (R ^ 2 - R' ^ 2) / 4) := by
    linarith
  dsimp only [timeRamp]
  rw [unitDecBump_eq_zero_of_one_le ((one_le_div hd).mpr hnum), sub_zero]

lemma timeRamp_deriv_bound :
    ∃ C_t : ℝ, 0 < C_t ∧ ∀ {R' R : ℝ}, 1 / 2 ≤ R' → R' < R → R ≤ 3 / 4 →
      ∀ t : ℝ, |deriv (timeRamp R' R) t| ≤ C_t / (R - R') := by
  obtain ⟨C₁, _, hC₁, _, hD₁, _⟩ := unitDecBump_deriv_bdd
  refine ⟨4 / 3 * C₁, by positivity, fun {R' R} hR' hRR' hR t ↦ ?_⟩
  let d : ℝ := (3 / 4 : ℝ) * (R ^ 2 - R' ^ 2)
  have hd_pos : 0 < d := by dsimp only [d]; nlinarith
  have hd_ge : (3 / 4 : ℝ) * (R - R') ≤ d := by
    dsimp only [d]
    have hsum : 1 ≤ R + R' := by linarith
    calc (3 / 4 : ℝ) * (R - R') = (3 / 4 : ℝ) * (1 * (R - R')) := by ring
      _ ≤ (3 / 4 : ℝ) * ((R + R') * (R - R')) := by gcongr
      _ = (3 / 4 : ℝ) * (R ^ 2 - R' ^ 2) := by ring
  have hlin : HasDerivAt (fun s : ℝ ↦ (s - (-R ^ 2 + (R ^ 2 - R' ^ 2) / 4)) / d) d⁻¹ t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const _).div_const d
  have hcomp := (hasDerivAt_const t (1 : ℝ)).sub
    (((contDiff_unitDecBump.differentiable (by simp) _).hasDerivAt).comp t hlin)
  rw [show timeRamp R' R = (fun x ↦ (1 : ℝ)) -
    (unitDecBump ∘ fun s ↦ (s - (-R ^ 2 + (R ^ 2 - R' ^ 2) / 4)) / d) from rfl,
    hcomp.deriv, zero_sub, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hd_pos), mul_comm _ d⁻¹]
  have hd_inv : d⁻¹ ≤ (4 / 3 : ℝ) / (R - R') := by
    rw [inv_eq_one_div, div_le_div_iff₀ hd_pos (by linarith)]
    linarith
  calc d⁻¹ * |deriv unitDecBump _| ≤ ((4 / 3 : ℝ) / (R - R')) * C₁ :=
        mul_le_mul hd_inv (hD₁ _) (abs_nonneg _) (by positivity)
    _ = (4 / 3 * C₁) / (R - R') := by ring

/-! ### 2. $L^2$ convergence helpers -/

lemma tendsto_setIntegral_mul_of_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : MeasurableSet S)
    {f : ℝ → α → ℝ} {f₀ g : α → ℝ}
    (hf_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (f ε) 2 (μ.restrict S))
    (hf₀ : MemLp f₀ 2 (μ.restrict S)) (hg : MemLp g 2 (μ.restrict S))
    (hf_lim : Tendsto (fun ε ↦ ∫ x in S, |f ε x - f₀ x| ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ ∫ x in S, f ε x * g x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x in S, f₀ x * g x ∂μ)) := by
  have h_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |∫ x in S, f ε x * g x ∂μ - ∫ x in S, f₀ x * g x ∂μ| ≤
        (∫ x in S, |f ε x - f₀ x| ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
          (∫ x in S, |g x| ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    filter_upwards [hf_mem] with ε hfε
    have hdiff_mem : MemLp (fun x ↦ f ε x - f₀ x) 2 (μ.restrict S) := hfε.sub hf₀
    have hi1 : Integrable (fun x ↦ f ε x * g x) (μ.restrict S) := hfε.integrable_mul hg
    have hi2 : Integrable (fun x ↦ f₀ x * g x) (μ.restrict S) := hf₀.integrable_mul hg
    have hsub_eq : ∫ x in S, f ε x * g x ∂μ - ∫ x in S, f₀ x * g x ∂μ =
        ∫ x in S, (f ε x - f₀ x) * g x ∂μ := by
      rw [← integral_sub hi1 hi2]
      exact setIntegral_congr_fun hS fun x _ ↦ by ring
    rw [hsub_eq]
    refine (abs_integral_le_integral_abs).trans ?_
    have hcongr_abs : ∫ x in S, |(f ε x - f₀ x) * g x| ∂μ =
        ∫ x in S, |f ε x - f₀ x| * |g x| ∂μ :=
      setIntegral_congr_fun hS fun x _ ↦ abs_mul _ _
    rw [hcongr_abs]
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict S)
      Real.HolderConjugate.two_two (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by simpa [Real.norm_eq_abs] using hdiff_mem.norm)
      (by simpa [Real.norm_eq_abs] using hg.norm)
    simpa only [Real.rpow_two, one_div] using hcs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (h_ev.mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h) ?_
  have hlim0 : Tendsto (fun ε ↦ (∫ x in S, |f ε x - f₀ x| ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
      (∫ x in S, |g x| ^ 2 ∂μ) ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 := ((Real.continuous_rpow_const
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp hf_lim).mul_const
      ((∫ x in S, |g x| ^ 2 ∂μ) ^ (1 / 2 : ℝ))
    simpa only [Function.comp_apply, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
      zero_mul] using h0
  exact hlim0

lemma tendsto_setIntegral_mul_of_l2_both {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : MeasurableSet S)
    {f g : ℝ → α → ℝ} {f₀ g₀ : α → ℝ}
    (hf_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (f ε) 2 (μ.restrict S))
    (hg_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (g ε) 2 (μ.restrict S))
    (hf₀ : MemLp f₀ 2 (μ.restrict S)) (hg₀ : MemLp g₀ 2 (μ.restrict S))
    (hf_lim : Tendsto (fun ε ↦ ∫ x in S, |f ε x - f₀ x| ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0))
    (hg_lim : Tendsto (fun ε ↦ ∫ x in S, |g ε x - g₀ x| ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ ∫ x in S, f ε x * g ε x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x in S, f₀ x * g₀ x ∂μ)) := by
  have hg_bdd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ x in S, |g ε x| ^ 2 ∂μ ≤
      2 * (1 + ∫ x in S, |g₀ x| ^ 2 ∂μ) := by
    filter_upwards [hg_mem, hg_lim.eventually (gt_mem_nhds zero_lt_one)] with ε hgε hlt
    have hi1 : IntegrableOn (fun x ↦ |g ε x - g₀ x| ^ 2) S μ := by
      simpa [IntegrableOn, Real.norm_eq_abs] using (hgε.sub hg₀).integrable_sq
    have hi2 : IntegrableOn (fun x ↦ |g₀ x| ^ 2) S μ := by
      simpa [IntegrableOn, Real.norm_eq_abs] using hg₀.integrable_sq
    have hpt : ∀ x : α, |g ε x| ^ 2 ≤ 2 * (|g ε x - g₀ x| ^ 2 + |g₀ x| ^ 2) :=
      fun x ↦ by
        have htri : |g ε x| ≤ |g ε x - g₀ x| + |g₀ x| := by
          simpa [sub_add_cancel] using abs_add_le (g ε x - g₀ x) (g₀ x)
        nlinarith [sq_nonneg (|g ε x - g₀ x| - |g₀ x|), abs_nonneg (g ε x),
          abs_nonneg (g ε x - g₀ x), abs_nonneg (g₀ x)]
    calc ∫ x in S, |g ε x| ^ 2 ∂μ
        ≤ ∫ x in S, 2 * (|g ε x - g₀ x| ^ 2 + |g₀ x| ^ 2) ∂μ :=
          integral_mono (by simpa [Real.norm_eq_abs] using hgε.integrable_sq)
            ((hi1.add hi2).const_mul 2) hpt
      _ = 2 * ((∫ x in S, |g ε x - g₀ x| ^ 2 ∂μ) + ∫ x in S, |g₀ x| ^ 2 ∂μ) := by
          rw [integral_const_mul, integral_add hi1 hi2]
      _ ≤ 2 * (1 + ∫ x in S, |g₀ x| ^ 2 ∂μ) := by gcongr
  let Cg : ℝ := (2 * (1 + ∫ x in S, |g₀ x| ^ 2 ∂μ)) ^ (1 / 2 : ℝ)
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |∫ x in S, f ε x * g ε x ∂μ - ∫ x in S, f₀ x * g ε x ∂μ| ≤
        (∫ x in S, |f ε x - f₀ x| ^ 2 ∂μ) ^ (1 / 2 : ℝ) * Cg := by
    filter_upwards [hf_mem, hg_mem, hg_bdd] with ε hfε hgε hgb
    have hdiff := hfε.sub hf₀
    have hi1 : Integrable (fun x ↦ f ε x * g ε x) (μ.restrict S) := hfε.integrable_mul hgε
    have hi2 : Integrable (fun x ↦ f₀ x * g ε x) (μ.restrict S) := hf₀.integrable_mul hgε
    have hsub_eq : ∫ x in S, f ε x * g ε x ∂μ - ∫ x in S, f₀ x * g ε x ∂μ =
        ∫ x in S, (f ε x - f₀ x) * g ε x ∂μ := by
      rw [← integral_sub hi1 hi2]
      exact setIntegral_congr_fun hS fun x _ ↦ by ring
    rw [hsub_eq]
    refine (abs_integral_le_integral_abs).trans ?_
    have hcongr_abs : ∫ x in S, |(f ε x - f₀ x) * g ε x| ∂μ =
        ∫ x in S, |f ε x - f₀ x| * |g ε x| ∂μ :=
      setIntegral_congr_fun hS fun x _ ↦ abs_mul _ _
    rw [hcongr_abs]
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict S)
      Real.HolderConjugate.two_two (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by simpa [Real.norm_eq_abs] using hdiff.norm)
      (by simpa [Real.norm_eq_abs] using hgε.norm)
    simp only [Real.rpow_two] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hgb (by norm_num))
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _))
  have h2 : Tendsto (fun ε ↦ ∫ x in S, f₀ x * g ε x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x in S, f₀ x * g₀ x ∂μ)) := by
    have hmul := tendsto_setIntegral_mul_of_l2 hS hg_mem hg₀ hf₀ hg_lim
    refine Tendsto.congr' (Eventually.of_forall fun ε ↦
      setIntegral_congr_fun hS fun x _ ↦ mul_comm _ _) ?_
    simpa only [mul_comm] using hmul
  have hsub_lim : Tendsto
      (fun ε ↦ ∫ x in S, f ε x * g ε x ∂μ - ∫ x in S, f₀ x * g ε x ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (h1.mono fun _ h ↦ by simpa only [Real.norm_eq_abs, sub_zero] using h) ?_
    have h0 := ((Real.continuous_rpow_const
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp hf_lim).mul_const Cg
    simpa only [Function.comp_apply, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
      zero_mul] using h0
  simpa using hsub_lim.add h2

lemma tendsto_setIntegral_lip_comp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : MeasurableSet S) {ϕ : ℝ → ℝ} {L : ℝ} (_hL : 0 ≤ L)
    (hϕ : ∀ y₁ y₂, |ϕ y₁ - ϕ y₂| ≤ L * |y₁ - y₂|)
    {f : ℝ → α → ℝ} {f₀ : α → ℝ}
    (hf_lim : Tendsto (fun ε ↦ ∫ x in S, |f ε x - f₀ x| ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0))
    (hf_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun x ↦ |f ε x - f₀ x| ^ 2) S μ) :
    Tendsto (fun ε ↦ ∫ x in S, |ϕ (f ε x) - ϕ (f₀ x)| ^ 2 ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ x in S, |ϕ (f ε x) - ϕ (f₀ x)| ^ 2 ∂μ ≤
        L ^ 2 * ∫ x in S, |f ε x - f₀ x| ^ 2 ∂μ := by
    filter_upwards [hf_int] with ε hfi
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hfi.const_mul (L ^ 2)) (Eventually.of_forall fun x ↦ ?_)
    calc |ϕ (f ε x) - ϕ (f₀ x)| ^ 2 ≤ (L * |f ε x - f₀ x|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hϕ (f ε x) (f₀ x)) 2
      _ = L ^ 2 * |f ε x - f₀ x| ^ 2 := by ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
      setIntegral_nonneg hS fun _ _ ↦ sq_nonneg _) hle ?_
  simpa using hf_lim.const_mul (L ^ 2)

private lemma tendsto_setIntegral_bdd_lip_sq_part1 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS : MeasurableSet S)
    {θ : α → ℝ} {Cθ' : ℝ} (hθ_m : AEStronglyMeasurable θ (μ.restrict S))
    (hCθ : 0 ≤ Cθ') (hθ_bdd' : ∀ x, |θ x| ≤ Cθ')
    {ϕ : ℝ → ℝ} {Cϕ : ℝ} (hϕ_c : Continuous ϕ) (hϕ_bdd : ∀ y, |ϕ y| ≤ Cϕ)
    {f g : ℝ → α → ℝ} {g₀ : α → ℝ}
    (hf_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (f ε) 2 (μ.restrict S))
    (hg_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (g ε) 2 (μ.restrict S))
    (hg₀ : MemLp g₀ 2 (μ.restrict S))
    (hg_lim : Tendsto (fun ε ↦ ∫ x in S, |g ε x - g₀ x| ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ ∫ x in S, θ x * ϕ (f ε x) * (g ε x) ^ 2 ∂μ -
        ∫ x in S, θ x * ϕ (f ε x) * (g₀ x) ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hdiff_lim : Tendsto (fun ε ↦ ∫ x in S, |(g ε x) ^ 2 - (g₀ x) ^ 2| ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
    have habs_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∫ x in S, |(g ε x) ^ 2 - (g₀ x) ^ 2| ∂μ ≤
          (∫ x in S, |g ε x - g₀ x| ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
            (∫ x in S, |g ε x + g₀ x| ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
      filter_upwards [hg_mem] with ε hgε
      have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict S)
        Real.HolderConjugate.two_two (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using (hgε.sub hg₀).norm)
        (by simpa [Real.norm_eq_abs] using (hgε.add hg₀).norm)
      have hsq : ∫ x in S, |(g ε x) ^ 2 - (g₀ x) ^ 2| ∂μ =
          ∫ x in S, |g ε x - g₀ x| * |g ε x + g₀ x| ∂μ :=
        setIntegral_congr_fun hS fun x _ ↦ by
          rw [← abs_mul, show (g ε x - g₀ x) * (g ε x + g₀ x) =
            (g ε x) ^ 2 - (g₀ x) ^ 2 by ring]
      rw [hsq]
      simpa [Real.rpow_two, ← one_div] using hcs
    have hg_add_bdd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ x in S, |g ε x + g₀ x| ^ 2 ∂μ ≤
        2 * (1 + 4 * ∫ x in S, |g₀ x| ^ 2 ∂μ) := by
      filter_upwards [hg_mem, hg_lim.eventually (gt_mem_nhds zero_lt_one)] with ε hgε hlt
      have hi1 : IntegrableOn (fun x ↦ |g ε x - g₀ x| ^ 2) S μ := by
        simpa [IntegrableOn, Real.norm_eq_abs] using (hgε.sub hg₀).integrable_sq
      have hi2 : IntegrableOn (fun x ↦ (2 * g₀ x) ^ 2) S μ := by
        simpa [IntegrableOn, Real.norm_eq_abs, sq_abs] using (hg₀.const_mul 2).integrable_sq
      have hpt : ∀ x,
          |g ε x + g₀ x| ^ 2 ≤ 2 * (|g ε x - g₀ x| ^ 2 + (2 * g₀ x) ^ 2) := fun x ↦ by
        have htri : |g ε x + g₀ x| ≤ |g ε x - g₀ x| + |2 * g₀ x| := by
          simpa [show g ε x - g₀ x + 2 * g₀ x = g ε x + g₀ x by ring] using
            abs_add_le (g ε x - g₀ x) (2 * g₀ x)
        have hsq2 : |2 * g₀ x| ^ 2 = (2 * g₀ x) ^ 2 := sq_abs _
        nlinarith [sq_nonneg (|g ε x - g₀ x| - |2 * g₀ x|), abs_nonneg (g ε x + g₀ x),
          abs_nonneg (g ε x - g₀ x), abs_nonneg (2 * g₀ x)]
      calc ∫ x in S, |g ε x + g₀ x| ^ 2 ∂μ
          ≤ ∫ x in S, 2 * (|g ε x - g₀ x| ^ 2 + (2 * g₀ x) ^ 2) ∂μ :=
            integral_mono (by simpa [Real.norm_eq_abs] using (hgε.add hg₀).integrable_sq)
              ((hi1.add hi2).const_mul 2) hpt
        _ = 2 * ((∫ x in S, |g ε x - g₀ x| ^ 2 ∂μ) +
              4 * ∫ x in S, |g₀ x| ^ 2 ∂μ) := by
            rw [integral_const_mul, integral_add hi1 hi2]
            congr 2; rw [← integral_const_mul]
            exact setIntegral_congr_fun hS fun x _ ↦ by rw [sq_abs]; ring
        _ ≤ 2 * (1 + 4 * ∫ x in S, |g₀ x| ^ 2 ∂μ) := by gcongr
    refine squeeze_zero'
      (g := fun ε ↦ (∫ x in S, |g ε x - g₀ x| ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (2 * (1 + 4 * ∫ x in S, |g₀ x| ^ 2 ∂μ)) ^ (1 / 2 : ℝ))
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg hS fun _ _ ↦ abs_nonneg _) ?_ ?_
    · filter_upwards [habs_ev, hg_add_bdd] with ε ha hb
      exact ha.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hb (by norm_num))
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _))
    · have h0 := ((Real.continuous_rpow_const
          (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp hg_lim).mul_const
        ((2 * (1 + 4 * ∫ x in S, |g₀ x| ^ 2 ∂μ)) ^ (1 / 2 : ℝ))
      simpa only [Function.comp_apply, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
        zero_mul] using h0
  have hbd1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |∫ x in S, θ x * ϕ (f ε x) * (g ε x) ^ 2 ∂μ -
        ∫ x in S, θ x * ϕ (f ε x) * (g₀ x) ^ 2 ∂μ| ≤
      (Cθ' * Cϕ) * ∫ x in S, |(g ε x) ^ 2 - (g₀ x) ^ 2| ∂μ := by
    filter_upwards [hf_mem, hg_mem] with ε hfε hgε
    have hfm := hfε.aestronglyMeasurable
    have hm_eps : AEStronglyMeasurable
        (fun x ↦ θ x * ϕ (f ε x) * (g ε x) ^ 2) (μ.restrict S) :=
      (hθ_m.mul (hϕ_c.comp_aestronglyMeasurable hfm)).mul (hgε.aestronglyMeasurable.pow 2)
    have hi_eps : IntegrableOn (fun x ↦ θ x * ϕ (f ε x) * (g ε x) ^ 2) S μ := by
      refine (hgε.integrable_sq.norm.const_mul (Cθ' * Cϕ)).mono' hm_eps ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul (hθ_bdd' x) (hϕ_bdd _) (abs_nonneg _) hCθ) (abs_nonneg _)).trans_eq
        (by rw [abs_of_nonneg (sq_nonneg _)])
    have hi_g0 : IntegrableOn (fun x ↦ θ x * ϕ (f ε x) * (g₀ x) ^ 2) S μ := by
      have hm := (hθ_m.mul (hϕ_c.comp_aestronglyMeasurable hfm)).mul
        (hg₀.aestronglyMeasurable.pow 2)
      refine (hg₀.integrable_sq.norm.const_mul (Cθ' * Cϕ)).mono' hm ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul (hθ_bdd' x) (hϕ_bdd _) (abs_nonneg _) hCθ) (abs_nonneg _)).trans_eq
        (by rw [abs_of_nonneg (sq_nonneg _)])
    rw [← integral_sub hi_eps hi_g0]
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    have hi_abs : IntegrableOn (fun x ↦ |(g ε x) ^ 2 - (g₀ x) ^ 2|) S μ :=
      (hgε.integrable_sq.sub hg₀.integrable_sq).abs
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (hi_abs.const_mul (Cθ' * Cϕ)) (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [show θ x * ϕ (f ε x) * (g ε x) ^ 2 - θ x * ϕ (f ε x) * (g₀ x) ^ 2 =
      θ x * ϕ (f ε x) * ((g ε x) ^ 2 - (g₀ x) ^ 2) by ring, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hθ_bdd' x) (hϕ_bdd _) (abs_nonneg _) hCθ)
      (abs_nonneg _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hbd1.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h) ?_
  simpa using hdiff_lim.const_mul (Cθ' * Cϕ)

private lemma tendsto_setIntegral_bdd_lip_sq_part2 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS : MeasurableSet S) (hμS : μ S < ⊤)
    {θ : α → ℝ} {Cθ' : ℝ} (hθ_m : AEStronglyMeasurable θ (μ.restrict S))
    (hCθ : 0 ≤ Cθ') (hθ_bdd' : ∀ x, |θ x| ≤ Cθ')
    {ϕ : ℝ → ℝ} {Cϕ L : ℝ} (hϕ_c : Continuous ϕ) (hϕ_bdd : ∀ y, |ϕ y| ≤ Cϕ)
    (hL : 0 ≤ L) (hϕ_lip : ∀ y₁ y₂, |ϕ y₁ - ϕ y₂| ≤ L * |y₁ - y₂|)
    {f : ℝ → α → ℝ} {f₀ g₀ : α → ℝ}
    (hf_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (f ε) 2 (μ.restrict S))
    (hf₀ : MemLp f₀ 2 (μ.restrict S)) (hg₀ : MemLp g₀ 2 (μ.restrict S))
    (hf_lim : Tendsto (fun ε ↦ ∫ x in S, |f ε x - f₀ x| ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ ∫ x in S, θ x * ϕ (f ε x) * (g₀ x) ^ 2 ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x in S, θ x * ϕ (f₀ x) * (g₀ x) ^ 2 ∂μ)) := by
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simp [hμS]⟩
  have h0_int : IntegrableOn (fun x ↦ θ x * ϕ (f₀ x) * (g₀ x) ^ 2) S μ := by
    have hm : AEStronglyMeasurable (fun x ↦ θ x * ϕ (f₀ x) * (g₀ x) ^ 2) (μ.restrict S) :=
      (hθ_m.mul (hϕ_c.comp_aestronglyMeasurable hf₀.aestronglyMeasurable)).mul
        (hg₀.aestronglyMeasurable.pow 2)
    refine (hg₀.integrable_sq.norm.const_mul (Cθ' * Cϕ)).mono' hm ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul (hθ_bdd' x) (hϕ_bdd _) (abs_nonneg _) hCθ) (abs_nonneg _)).trans_eq
      (by rw [abs_of_nonneg (sq_nonneg _)])
  rw [Metric.tendsto_nhds]
  intro η hη
  let h_sq : α → ℝ := fun x ↦ (g₀ x) ^ 2
  have hh_int : Integrable h_sq (μ.restrict S) := by
    simpa [h_sq, Real.norm_eq_abs, sq_abs] using hg₀.integrable_sq
  have hK_lim : Tendsto (fun K : ℕ ↦
      ∫ x in S, (h_sq x - min (h_sq x) (K : ℝ)) ∂μ) atTop (𝓝 0) := by
    have h0 : ∫ _ in S, (0 : ℝ) ∂μ = 0 := by simp
    conv_rhs => rw [← h0]
    refine tendsto_integral_of_dominated_convergence h_sq ?_ hh_int ?_ ?_
    · intro K
      have hcmin : Continuous fun y : ℝ ↦ min y (K : ℝ) := continuous_id.min continuous_const
      exact hh_int.aestronglyMeasurable.sub
        (hcmin.comp_aestronglyMeasurable hh_int.aestronglyMeasurable)
    · intro K
      refine Eventually.of_forall fun x ↦ ?_
      have hnn : 0 ≤ h_sq x - min (h_sq x) (K : ℝ) := sub_nonneg.mpr (min_le_left _ _)
      rw [Real.norm_of_nonneg hnn]
      have hmin_nn : 0 ≤ min (h_sq x) (K : ℝ) := le_min (sq_nonneg _) (Nat.cast_nonneg K)
      linarith
    · refine Eventually.of_forall fun x ↦ ?_
      obtain ⟨K₀, hK₀⟩ := exists_nat_ge (h_sq x)
      refine tendsto_atTop_of_eventually_const (i₀ := K₀) fun K hK ↦ ?_
      have hle : h_sq x ≤ (K : ℝ) := hK₀.trans (Nat.cast_le.mpr hK)
      rw [min_eq_left hle, sub_self]
  have hrem : ∀ᶠ K : ℕ in atTop,
      Cθ' * (2 * Cϕ) * ∫ x in S, (h_sq x - min (h_sq x) (K : ℝ)) ∂μ < η / 2 := by
    have hmul : Tendsto (fun K : ℕ ↦
        Cθ' * (2 * Cϕ) * ∫ x in S, (h_sq x - min (h_sq x) (K : ℝ)) ∂μ) atTop (𝓝 0) := by
      simpa using hK_lim.const_mul (Cθ' * (2 * Cϕ))
    exact hmul.eventually (gt_mem_nhds (half_pos hη))
  obtain ⟨K, hK⟩ := hrem.exists
  have hmem_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      MemLp (fun x ↦ f ε x - f₀ x) 2 (μ.restrict S) :=
    hf_mem.mono fun _ h ↦ h.sub hf₀
  have hf_l1 : Tendsto (fun ε ↦ ∫ x in S, |f ε x - f₀ x| ∂μ) (𝓝[>] 0) (𝓝 0) := by
    have hcs : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∫ x in S, |f ε x - f₀ x| ∂μ ≤
          (∫ x in S, (1 : ℝ) ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
            (∫ x in S, |f ε x - f₀ x| ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
      filter_upwards [hmem_ev] with ε hmem
      have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict S)
        Real.HolderConjugate.two_two (Eventually.of_forall fun _ ↦ zero_le_one)
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (memLp_const (1 : ℝ)) (by simpa [Real.norm_eq_abs] using hmem.norm)
      simpa [one_mul, Real.rpow_two, one_div] using h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦
        setIntegral_nonneg hS fun _ _ ↦ abs_nonneg _) hcs ?_
    have h0 := ((Real.continuous_rpow_const
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp hf_lim).const_mul
      ((∫ x in S, (1 : ℝ) ^ 2 ∂μ) ^ (1 / 2 : ℝ))
    simpa only [Function.comp_apply, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
      mul_zero] using h0
  have hlead : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Cθ' * L * (K : ℝ) * ∫ x in S, |f ε x - f₀ x| ∂μ < η / 2 := by
    have hmul : Tendsto (fun ε ↦ Cθ' * L * (K : ℝ) * ∫ x in S, |f ε x - f₀ x| ∂μ)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hf_l1.const_mul (Cθ' * L * (K : ℝ))
    exact hmul.eventually (gt_mem_nhds (half_pos hη))
  filter_upwards [hf_mem, hmem_ev, hlead] with ε hfε hmem hε_lt
  have hfm := hfε.aestronglyMeasurable
  have hi_fε : IntegrableOn (fun x ↦ θ x * ϕ (f ε x) * h_sq x) S μ := by
    have hm := (hθ_m.mul (hϕ_c.comp_aestronglyMeasurable hfm)).mul hh_int.aestronglyMeasurable
    refine (hh_int.norm.const_mul (Cθ' * Cϕ)).mono' hm ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul (hθ_bdd' x) (hϕ_bdd _) (abs_nonneg _) hCθ) (abs_nonneg _)).trans_eq
      (by rw [abs_of_nonneg (sq_nonneg _)])
  have hi_abs : IntegrableOn (fun x ↦ |f ε x - f₀ x|) S μ := by
    simpa [IntegrableOn, Real.norm_eq_abs] using (hmem.integrable one_le_two).norm
  have hi_rem : IntegrableOn (fun x ↦ h_sq x - min (h_sq x) (K : ℝ)) S μ :=
    hh_int.sub ((hh_int.norm.add (integrable_const (K : ℝ))).mono'
      ((continuous_id.min (continuous_const : Continuous fun _ : ℝ ↦ (K : ℝ)))
        |>.comp_aestronglyMeasurable hh_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        have hnn : 0 ≤ min (h_sq x) (K : ℝ) := le_min (sq_nonneg _) (Nat.cast_nonneg K)
        rw [Real.norm_of_nonneg hnn]
        change min (h_sq x) (K : ℝ) ≤ ‖h_sq x‖ + (K : ℝ)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle : min (h_sq x) (K : ℝ) ≤ h_sq x := min_le_left _ _
        have hkn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        linarith))
  have hi_dom : IntegrableOn (fun x ↦
      Cθ' * L * (K : ℝ) * |f ε x - f₀ x| +
        Cθ' * (2 * Cϕ) * (h_sq x - min (h_sq x) (K : ℝ))) S μ :=
    (hi_abs.const_mul _).add (hi_rem.const_mul _)
  rw [Real.dist_eq, ← integral_sub hi_fε h0_int]
  refine abs_integral_le_integral_abs.trans_lt ?_
  have hpt : ∀ x, |θ x * ϕ (f ε x) * h_sq x - θ x * ϕ (f₀ x) * h_sq x| ≤
      Cθ' * L * (K : ℝ) * |f ε x - f₀ x| +
        Cθ' * (2 * Cϕ) * (h_sq x - min (h_sq x) (K : ℝ)) := fun x ↦ by
    have heq : θ x * ϕ (f ε x) * h_sq x - θ x * ϕ (f₀ x) * h_sq x =
        θ x * (ϕ (f ε x) - ϕ (f₀ x)) * min (h_sq x) (K : ℝ) +
        θ x * (ϕ (f ε x) - ϕ (f₀ x)) * (h_sq x - min (h_sq x) (K : ℝ)) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul _ (min (h_sq x) (K : ℝ)), abs_mul (θ x),
        abs_of_nonneg (a := min (h_sq x) (K : ℝ)) (le_min (sq_nonneg _) (Nat.cast_nonneg K))]
      have h1 : |θ x| * |ϕ (f ε x) - ϕ (f₀ x)| ≤ Cθ' * (L * |f ε x - f₀ x|) :=
        mul_le_mul (hθ_bdd' x) (hϕ_lip _ _) (abs_nonneg _) hCθ
      have h2 := mul_le_mul h1 (min_le_right (h_sq x) (K : ℝ))
        (le_min (sq_nonneg _) (Nat.cast_nonneg K))
        (mul_nonneg hCθ (mul_nonneg hL (abs_nonneg _)))
      linarith
    · rw [abs_mul _ (h_sq x - min (h_sq x) (K : ℝ)), abs_mul (θ x),
        abs_of_nonneg (a := h_sq x - min (h_sq x) (K : ℝ))
          (sub_nonneg.mpr (min_le_left _ _))]
      have hdiff : |ϕ (f ε x) - ϕ (f₀ x)| ≤ 2 * Cϕ := by
        have htr := abs_sub_le (ϕ (f ε x)) 0 (ϕ (f₀ x))
        simp only [sub_zero, zero_sub, abs_neg] at htr
        linarith [hϕ_bdd (f ε x), hϕ_bdd (f₀ x)]
      have h1 : |θ x| * |ϕ (f ε x) - ϕ (f₀ x)| ≤ Cθ' * (2 * Cϕ) :=
        mul_le_mul (hθ_bdd' x) hdiff (abs_nonneg _) hCθ
      exact mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (min_le_left _ _))
  have hm_le := integral_mono (hi_fε.sub h0_int).abs hi_dom hpt
  rw [integral_add (hi_abs.const_mul _) (hi_rem.const_mul _),
    integral_const_mul, integral_const_mul] at hm_le
  exact hm_le.trans_lt (by linarith)

lemma tendsto_setIntegral_bdd_lip_sq_of_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : MeasurableSet S) (hμS : μ S < ⊤)
    {θ : α → ℝ} {Cθ : ℝ} (hθ_m : AEStronglyMeasurable θ (μ.restrict S))
    (hθ_bdd : ∀ x, |θ x| ≤ Cθ)
    {ϕ : ℝ → ℝ} {Cϕ L : ℝ} (hϕ_c : Continuous ϕ) (hϕ_bdd : ∀ y, |ϕ y| ≤ Cϕ)
    (hϕ_lip : ∀ y₁ y₂, |ϕ y₁ - ϕ y₂| ≤ L * |y₁ - y₂|)
    {f g : ℝ → α → ℝ} {f₀ g₀ : α → ℝ}
    (hf_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (f ε) 2 (μ.restrict S))
    (hg_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (g ε) 2 (μ.restrict S))
    (hf₀ : MemLp f₀ 2 (μ.restrict S)) (hg₀ : MemLp g₀ 2 (μ.restrict S))
    (hf_lim : Tendsto (fun ε ↦ ∫ x in S, |f ε x - f₀ x| ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0))
    (hg_lim : Tendsto (fun ε ↦ ∫ x in S, |g ε x - g₀ x| ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ ∫ x in S, θ x * ϕ (f ε x) * (g ε x) ^ 2 ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x in S, θ x * ϕ (f₀ x) * (g₀ x) ^ 2 ∂μ)) := by
  let Cθ' : ℝ := max Cθ 0
  have hCθ : 0 ≤ Cθ' := le_max_right _ _
  have hθ_bdd' : ∀ x, |θ x| ≤ Cθ' := fun x ↦ (hθ_bdd x).trans (le_max_left _ _)
  have hL : 0 ≤ L := by
    have h := hϕ_lip 0 1
    rw [zero_sub, abs_neg, abs_one, mul_one] at h
    exact (abs_nonneg _).trans h
  have h1 := tendsto_setIntegral_bdd_lip_sq_part1 hS hθ_m hCθ hθ_bdd' hϕ_c hϕ_bdd hf_mem hg_mem
    hg₀ hg_lim
  have h2 := tendsto_setIntegral_bdd_lip_sq_part2 hS hμS hθ_m hCθ hθ_bdd' hϕ_c hϕ_bdd hL
    hϕ_lip hf_mem hf₀ hg₀ hf_lim
  simpa [zero_add, sub_add_cancel] using h1.add h2

/-! ### 3. Vorticity test Lipschitz bounds and $L^2$ restriction helper -/

lemma vortPhi_lipschitz {p : ℝ} (hp : 7 / 5 ≤ p) {M : ℝ} (hM : 0 < M) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ y₁ y₂ : ℝ, |vortPhi p M y₁ - vortPhi p M y₂| ≤ L * |y₁ - y₂| := by
  obtain ⟨Cψ, hCψ, hbd⟩ := vortPsi_bdd hp hM
  refine ⟨Cψ, hCψ, fun y₁ y₂ ↦ ?_⟩
  have hder : ∀ x ∈ univ, HasDerivAt (vortPhi p M) (vortPsi p M x) x :=
    fun x _ ↦ hasDerivAt_vortPhi p M x
  have hnorm : ∀ x ∈ univ, ‖vortPsi p M x‖ ≤ Cψ := fun x _ ↦ by
    simpa [Real.norm_eq_abs] using hbd x
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hder x hx).hasDerivWithinAt) hnorm convex_univ (mem_univ y₂) (mem_univ y₁)

lemma vortHWeight_bdd_lip {p : ℝ} (_hp : 7 / 5 ≤ p) {M : ℝ} (hM : 0 < M) :
    ∃ CH LH : ℝ, 0 ≤ CH ∧ 0 ≤ LH ∧
      (∀ y : ℝ, |vortHWeight p M y| ≤ CH) ∧
      (∀ y₁ y₂ : ℝ,
        |vortHWeight p M y₁ - vortHWeight p M y₂| ≤ LH * |y₁ - y₂|) := by
  have hcd := contDiff_vortHWeight p M
  have hcs : HasCompactSupport (vortHWeight p M) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(2 * M)) (b := 2 * M))
      fun y hy ↦ abs_le.mp (by
        by_contra hlt; rw [not_le] at hlt
        exact hy (vortHWeight_eq_zero_of_le_abs hM hlt.le))
  obtain ⟨CH', hCH'⟩ := hcs.exists_bound_of_continuous hcd.continuous
  obtain ⟨LH', hLH'⟩ := hcs.deriv.exists_bound_of_continuous (hcd.continuous_deriv (by simp))
  refine ⟨max CH' 0, max LH' 0, le_max_right _ _, le_max_right _ _,
    fun y ↦ le_trans (by simpa [Real.norm_eq_abs] using hCH' y) (le_max_left _ _),
    fun y₁ y₂ ↦ ?_⟩
  have hder : ∀ x ∈ univ, HasDerivAt (vortHWeight p M) (deriv (vortHWeight p M) x) x :=
    fun x _ ↦ (hcd.differentiable (by simp) x).hasDerivAt
  have hnorm : ∀ x ∈ univ, ‖deriv (vortHWeight p M) x‖ ≤ max LH' 0 := fun x _ ↦
    le_trans (by simpa [Real.norm_eq_abs] using hLH' x) (le_max_left _ _)
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hder x hx).hasDerivWithinAt) hnorm convex_univ (mem_univ y₂) (mem_univ y₁)

lemma vortPsi_lipschitz {p : ℝ} (hp : 7 / 5 ≤ p) {M : ℝ} (hM : 0 < M) :
    ∃ CH : ℝ, 0 ≤ CH ∧ (∀ y : ℝ, |vortHWeight p M y| ≤ CH) ∧
      ∀ y₁ y₂ : ℝ, |vortPsi p M y₁ - vortPsi p M y₂| ≤ CH * |y₁ - y₂| := by
  obtain ⟨CH, _, hCH, _, hbd, _⟩ := vortHWeight_bdd_lip hp hM
  refine ⟨CH, hCH, hbd, fun y₁ y₂ ↦ ?_⟩
  have hder : ∀ x ∈ univ, HasDerivAt (vortPsi p M) (vortHWeight p M x) x :=
    fun x _ ↦ hasDerivAt_vortPsi p M x
  have hnorm : ∀ x ∈ univ, ‖vortHWeight p M x‖ ≤ CH := fun x _ ↦ by
    simpa [Real.norm_eq_abs] using hbd x
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hder x hx).hasDerivWithinAt) hnorm convex_univ (mem_univ y₂) (mem_univ y₁)

lemma memLp_two_of_continuousOn_subset {f : Spacetime3 → ℝ} (hf : Continuous f)
    {R : ℝ} {I : Set ℝ} (hI_m : MeasurableSet I)
    (hI_sub : I ⊆ Ioo (-(3 / 4 : ℝ) ^ 2) 0) :
    MemLp f 2 (volume.restrict (euclidBall 0 R ×ˢ I)) := by
  let S : Set Spacetime3 := euclidBall 0 R ×ˢ I
  have hS_m : MeasurableSet S := measurableSet_ball.prod hI_m
  have hK : IsCompact (closedBall (0 : Vec3) R ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0) :=
    (isCompact_closedBall 0 R).prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hSK : S ⊆ closedBall (0 : Vec3) R ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0 :=
    Set.prod_mono (by rw [euclidBall_def]; exact ball_subset_closedBall)
      (hI_sub.trans Ioo_subset_Icc_self)
  have hS_fin : volume S < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (by rw [euclidBall_def]; exact measure_ball_lt_top)
      ((measure_mono hI_sub).trans_lt measure_Ioo_lt_top)
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simp [hS_fin]⟩
  refine MemLp.of_bound hf.aestronglyMeasurable (max B 0) ?_
  filter_upwards [ae_restrict_mem hS_m] with z hz
  exact (hB z (hSK hz)).trans (le_max_left _ _)

lemma memLp_sliceConv_on_prod {R r : ℝ} {I : Set ℝ}
    (hI_sub : I ⊆ Ioo (-(3 / 4 : ℝ) ^ 2) 0)
    (hr : 0 < r) {f : Spacetime3 → ℝ}
    (hf : IntegrableOn f (parabolicCyl (0, 0) (3 / 4)) volume)
    (hf_slice : MemLp (fun s ↦ ∫ y in euclidBall 0 (3 / 4), |f (y, s)|) 2
      (volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0))) :
    MemLp (sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f) 2
      (volume.restrict (euclidBall 0 R ×ˢ I)) := by
  let S : Set Spacetime3 := euclidBall 0 R ×ˢ I
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let I₃ : Set ℝ := Ioo (-(3 / 4 : ℝ) ^ 2) 0
  have hQ₃_eq : parabolicCyl (0, 0) (3 / 4) = B₃ ×ˢ I₃ := by
    ext w; simp [parabolicCyl_def, euclidBall_def, B₃, I₃]
  have hprod₃ : (volume : Measure Spacetime3).restrict (parabolicCyl (0, 0) (3 / 4)) =
      (volume.restrict B₃).prod (volume.restrict I₃) := by
    rw [hQ₃_eq, Measure.volume_eq_prod, Measure.prod_restrict]
  have hf_prod : Integrable f ((volume.restrict B₃).prod (volume.restrict I₃)) := by
    rwa [IntegrableOn, hprod₃] at hf
  have hslice_f := ((integrable_prod_iff' hf_prod.aestronglyMeasurable).mp hf_prod).1
  let f' := hf_prod.aestronglyMeasurable.mk f
  have hff' : f =ᵐ[(volume.restrict B₃).prod (volume.restrict I₃)] f' :=
    hf_prod.aestronglyMeasurable.ae_eq_mk
  have hff'_swap : (fun p : ℝ × Vec3 ↦ f (p.2, p.1)) =ᵐ[
      (volume.restrict I₃).prod (volume.restrict B₃)] fun p ↦ f' (p.2, p.1) :=
    (Measure.measurePreserving_swap (μ := volume.restrict I₃)
      (ν := volume.restrict B₃)).quasiMeasurePreserving.ae hff'
  have hff'_slice : ∀ᵐ s ∂volume.restrict I₃, ∀ᵐ y ∂volume.restrict B₃,
      f (y, s) = f' (y, s) := Measure.ae_ae_of_ae_prod hff'_swap
  have hsm_k : StronglyMeasurable (fun p : Spacetime3 × Vec3 ↦
      spatialKer hr (p.1.1 - p.2) * f' (p.2, p.1.2)) :=
    (((contDiff_spatialKer hr).continuous.comp
      ((continuous_fst.comp continuous_fst).sub continuous_snd)).stronglyMeasurable).mul
      (hf_prod.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have hsm_conv : StronglyMeasurable (fun z : Spacetime3 ↦
      ∫ y in B₃, spatialKer hr (z.1 - y) * f' (y, z.2)) :=
    hsm_k.integral_prod_right' (ν := volume.restrict B₃)
  have hprodS : (volume : Measure Spacetime3).restrict S =
      (volume.restrict (euclidBall 0 R)).prod (volume.restrict I) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hqm := Measure.quasiMeasurePreserving_snd (μ := volume.restrict (euclidBall 0 R))
    (ν := volume.restrict I)
  have hsm : AEStronglyMeasurable
      (sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f) (volume.restrict S) := by
    refine hsm_conv.aestronglyMeasurable.congr ?_
    have hprod_ae := hqm.ae (ae_restrict_of_ae_restrict_of_subset hI_sub hff'_slice)
    rw [hprodS]
    filter_upwards [hprod_ae] with z hz
    rw [sliceConv_eq_integral (isOpen_euclidBall 0 (3 / 4)).measurableSet (spatialBump hr) f z]
    exact (integral_congr_ae (hz.mono fun y hy ↦ by rw [hy])).symm
  obtain ⟨Ck, hCk⟩ := (hasCompactSupport_spatialKer hr).exists_bound_of_continuous
    (contDiff_spatialKer hr).continuous
  have hCk' : 0 ≤ Ck := (norm_nonneg _).trans (hCk 0)
  have hg_sq : Integrable (fun s ↦ (Ck * ∫ y in B₃, |f (y, s)|) ^ 2)
      (volume.restrict I) := by
    have hmem := (hf_slice.const_mul Ck).mono_measure (Measure.restrict_mono hI_sub le_rfl)
    simpa [Real.norm_eq_abs] using hmem.integrable_sq
  have hB_fin : volume (euclidBall (0 : Vec3) R) < ⊤ := by
    rw [euclidBall_def]; exact measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict (euclidBall (0 : Vec3) R)) := ⟨by simp [hB_fin]⟩
  refine (memLp_two_iff_integrable_sq hsm).mpr ?_
  rw [hprodS]
  have hint_prod : Integrable (fun z : Spacetime3 ↦ (Ck * ∫ y in B₃, |f (y, z.2)|) ^ 2)
      ((volume.restrict (euclidBall 0 R)).prod (volume.restrict I)) :=
    hg_sq.comp_snd (volume.restrict (euclidBall 0 R))
  refine hint_prod.mono' (show AEStronglyMeasurable
      (fun z ↦ sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f z ^ 2)
      ((volume.restrict (euclidBall 0 R)).prod (volume.restrict I)) by
      rw [← hprodS]; exact hsm.pow 2) ?_
  filter_upwards [hqm.ae (ae_restrict_of_ae_restrict_of_subset hI_sub hslice_f)] with z hfz
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs,
    sliceConv_eq_integral (isOpen_euclidBall 0 (3 / 4)).measurableSet]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (hfz.abs.const_mul Ck) (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hCk (z.1 - y))
    (abs_nonneg _)

lemma memLp_sliceConvDeriv_on_prod {R r : ℝ} {I : Set ℝ}
    (hI_sub : I ⊆ Ioo (-(3 / 4 : ℝ) ^ 2) 0)
    (hr : 0 < r) {f : Spacetime3 → ℝ}
    (hf : IntegrableOn f (parabolicCyl (0, 0) (3 / 4)) volume)
    (hf_slice : MemLp (fun s ↦ ∫ y in euclidBall 0 (3 / 4), |f (y, s)|) 2
      (volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0))) (j : Fin 3) :
    MemLp (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) f j) 2
      (volume.restrict (euclidBall 0 R ×ˢ I)) := by
  let S : Set Spacetime3 := euclidBall 0 R ×ˢ I
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let I₃ : Set ℝ := Ioo (-(3 / 4 : ℝ) ^ 2) 0
  let K : Vec3 → ℝ := fun u ↦ fderiv ℝ (spatialKer hr) u (single j 1)
  have hK_cd : ContDiff ℝ ∞ K :=
    ((contDiff_spatialKer hr).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hK_cs : HasCompactSupport K :=
    hasCompactSupport_fderiv_apply (hasCompactSupport_spatialKer hr) (single j 1)
  have hQ₃_eq : parabolicCyl (0, 0) (3 / 4) = B₃ ×ˢ I₃ := by
    ext w; simp [parabolicCyl_def, euclidBall_def, B₃, I₃]
  have hprod₃ : (volume : Measure Spacetime3).restrict (parabolicCyl (0, 0) (3 / 4)) =
      (volume.restrict B₃).prod (volume.restrict I₃) := by
    rw [hQ₃_eq, Measure.volume_eq_prod, Measure.prod_restrict]
  have hf_prod : Integrable f ((volume.restrict B₃).prod (volume.restrict I₃)) := by
    rwa [IntegrableOn, hprod₃] at hf
  have hslice_f := ((integrable_prod_iff' hf_prod.aestronglyMeasurable).mp hf_prod).1
  let f' := hf_prod.aestronglyMeasurable.mk f
  have hff' : f =ᵐ[(volume.restrict B₃).prod (volume.restrict I₃)] f' :=
    hf_prod.aestronglyMeasurable.ae_eq_mk
  have hff'_swap : (fun p : ℝ × Vec3 ↦ f (p.2, p.1)) =ᵐ[
      (volume.restrict I₃).prod (volume.restrict B₃)] fun p ↦ f' (p.2, p.1) :=
    (Measure.measurePreserving_swap (μ := volume.restrict I₃)
      (ν := volume.restrict B₃)).quasiMeasurePreserving.ae hff'
  have hff'_slice : ∀ᵐ s ∂volume.restrict I₃, ∀ᵐ y ∂volume.restrict B₃,
      f (y, s) = f' (y, s) := Measure.ae_ae_of_ae_prod hff'_swap
  have hsm_k : StronglyMeasurable (fun p : Spacetime3 × Vec3 ↦
      K (p.1.1 - p.2) * f' (p.2, p.1.2)) :=
    ((hK_cd.continuous.comp
      ((continuous_fst.comp continuous_fst).sub continuous_snd)).stronglyMeasurable).mul
      (hf_prod.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have hsm_conv : StronglyMeasurable (fun z : Spacetime3 ↦
      ∫ y in B₃, K (z.1 - y) * f' (y, z.2)) :=
    hsm_k.integral_prod_right' (ν := volume.restrict B₃)
  have hprodS : (volume : Measure Spacetime3).restrict S =
      (volume.restrict (euclidBall 0 R)).prod (volume.restrict I) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hqm := Measure.quasiMeasurePreserving_snd (μ := volume.restrict (euclidBall 0 R))
    (ν := volume.restrict I)
  have hsm : AEStronglyMeasurable
      (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) f j) (volume.restrict S) := by
    refine hsm_conv.aestronglyMeasurable.congr ?_
    have hprod_ae := hqm.ae (ae_restrict_of_ae_restrict_of_subset hI_sub (hslice_f.and hff'_slice))
    rw [hprodS]
    filter_upwards [hprod_ae] with z ⟨hfz, hz⟩
    have hfz' : IntegrableOn (fun y ↦ f (y, z.2)) (euclidBall 0 (3 / 4)) volume := hfz
    rw [sliceConvDeriv_eq_integral (isOpen_euclidBall 0 (3 / 4)).measurableSet
      (spatialBump hr) hfz' j]
    exact (integral_congr_ae (hz.mono fun y hy ↦ by rw [hy])).symm
  obtain ⟨Ck, hCk⟩ := hK_cs.exists_bound_of_continuous hK_cd.continuous
  have hCk' : 0 ≤ Ck := (norm_nonneg _).trans (hCk 0)
  have hg_sq : Integrable (fun s ↦ (Ck * ∫ y in B₃, |f (y, s)|) ^ 2)
      (volume.restrict I) := by
    have hmem := (hf_slice.const_mul Ck).mono_measure (Measure.restrict_mono hI_sub le_rfl)
    simpa [Real.norm_eq_abs] using hmem.integrable_sq
  have hB_fin : volume (euclidBall (0 : Vec3) R) < ⊤ := by
    rw [euclidBall_def]; exact measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict (euclidBall (0 : Vec3) R)) := ⟨by simp [hB_fin]⟩
  refine (memLp_two_iff_integrable_sq hsm).mpr ?_
  rw [hprodS]
  have hint_prod : Integrable (fun z : Spacetime3 ↦ (Ck * ∫ y in B₃, |f (y, z.2)|) ^ 2)
      ((volume.restrict (euclidBall 0 R)).prod (volume.restrict I)) :=
    hg_sq.comp_snd (volume.restrict (euclidBall 0 R))
  refine hint_prod.mono' (show AEStronglyMeasurable
      (fun z ↦ sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) f j z ^ 2)
      ((volume.restrict (euclidBall 0 R)).prod (volume.restrict I)) by
      rw [← hprodS]; exact hsm.pow 2) ?_
  filter_upwards [hqm.ae (ae_restrict_of_ae_restrict_of_subset hI_sub hslice_f)] with z hfz
  have hfz' : IntegrableOn (fun y ↦ f (y, z.2)) (euclidBall 0 (3 / 4)) volume := hfz
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs,
    sliceConvDeriv_eq_integral (isOpen_euclidBall 0 (3 / 4)).measurableSet
      (spatialBump hr) hfz' j]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (hfz'.abs.const_mul Ck) (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hCk (z.1 - y))
    (abs_nonneg _)

lemma integral_deriv_eq_zero_of_hasCompactSupport {g : ℝ → ℝ}
    (hg_cd : ContDiff ℝ 1 g) (hg_cs : HasCompactSupport g) :
    ∫ t : ℝ, deriv g t = 0 := by
  have h0 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (μ := volume) hg_cd hg_cs (1 : ℝ)
  refine (integral_congr_ae (Eventually.of_forall fun t ↦ ?_)).trans h0
  have hd : HasDerivAt g (deriv g t) t := (hg_cd.differentiable one_ne_zero t).hasDerivAt
  rw [hd.hasFDerivAt.fderiv]
  simp

lemma tendsto_sq_stMollify_sub_sliceConv_on {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    {I : Set ℝ} (hI_m : MeasurableSet I) (hI_sub : I ⊆ Ioo (-(3 / 4 : ℝ) ^ 2) 0)
    {f : Spacetime3 → ℝ} (hf : IntegrableOn f (parabolicCyl (0, 0) (3 / 4)) volume)
    (hf_slice : MemLp (fun s ↦ ∫ y in euclidBall 0 (3 / 4), |f (y, s)|) 2
      (volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0))) :
    Tendsto (fun ε : ℝ ↦
        ∫ z in euclidBall 0 R ×ˢ I,
          |(if hε : 0 < ε then
              stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
                ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ f z
            else 0) - sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f z| ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  let _ := hR
  let S : Set Spacetime3 := euclidBall 0 R ×ˢ I
  let S₃ : Set Spacetime3 := euclidBall 0 R ×ˢ Ioo (-(3 / 4 : ℝ) ^ 2) 0
  have hS_m : MeasurableSet S := measurableSet_ball.prod hI_m
  have hS_sub : S ⊆ S₃ := Set.prod_mono Subset.rfl hI_sub
  have hsl_m : MemLp (sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f) 2
      (volume.restrict S₃) :=
    memLp_sliceConv_on_prod Subset.rfl hr hf hf_slice
  have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ z in S, |(if hε : 0 < ε then
          stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
            ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ f z
        else 0) - sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f z| ^ 2 ≤
        ∫ z in S₃, |(if hε : 0 < ε then
          stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
            ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ f z
        else 0) - sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f z| ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hcont : Continuous (fun z ↦ if hε : 0 < ε then
        stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
          ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ f z
        else 0) := by
      simpa [hε] using (contDiff_stMollify (measurableSet_parabolicCyl (0, 0) (3 / 4))
        (spatialBump hr) ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ hf).continuous
    have hm_eps : MemLp (fun z ↦ if hε : 0 < ε then
        stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
          ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ f z
        else 0) 2 (volume.restrict S₃) :=
      memLp_two_of_continuousOn_subset hcont measurableSet_Ioo Subset.rfl
    have hint : IntegrableOn (fun z ↦ |(if hε : 0 < ε then
        stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
          ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ f z
        else 0) - sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f z| ^ 2) S₃ volume := by
      simpa [IntegrableOn, Real.norm_eq_abs] using (hm_eps.sub hsl_m).integrable_sq
    exact setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hS_sub.eventuallySubset
  have hQ₃_eq : parabolicCyl (0, 0) (3 / 4) =
      euclidBall 0 (3 / 4) ×ˢ Ioo (-(3 / 4 : ℝ) ^ 2) 0 := by
    ext w; simp [parabolicCyl_def, euclidBall_def]
  let ψ : ℝ → ContDiffBump (0 : ℝ) := fun ε ↦
    if hε : 0 < ε then ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
    else ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hψ_lim : Tendsto (fun ε ↦ (ψ ε).rOut) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp [ψ, hε]
  have hlim := tendsto_setIntegral_sq_stMollify_sub_sliceConv
    (isOpen_euclidBall 0 (3 / 4)).measurableSet (isOpen_euclidBall 0 R).measurableSet
    measurableSet_Ioo (by rw [euclidBall_def]; exact measure_ball_lt_top)
    (spatialBump hr) ψ hψ_lim (hQ₃_eq ▸ hf) hf_slice
  have hlim' : Tendsto (fun ε : ℝ ↦ ∫ z in S₃,
      |(if hε : 0 < ε then
          stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
            ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ f z
        else 0) - sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f z| ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine setIntegral_congr_fun ((isOpen_euclidBall 0 R).measurableSet.prod measurableSet_Ioo)
      fun z _ ↦ ?_
    simp [ψ, hε, hQ₃_eq]
  exact squeeze_zero'
    (Eventually.of_forall fun _ ↦ setIntegral_nonneg hS_m fun _ _ ↦ sq_nonneg _)
    hle hlim'

lemma tendsto_sq_fderiv_stMollify_sub_sliceConvDeriv_on {R r : ℝ} (hR : 0 < R)
    (hr : 0 < r) {I : Set ℝ} (hI_m : MeasurableSet I) (hI_sub : I ⊆ Ioo (-(3 / 4 : ℝ) ^ 2) 0)
    {f : Spacetime3 → ℝ} (hf : IntegrableOn f (parabolicCyl (0, 0) (3 / 4)) volume)
    (hf_slice : MemLp (fun s ↦ ∫ y in euclidBall 0 (3 / 4), |f (y, s)|) 2
      (volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0))) (j : Fin 3) :
    Tendsto (fun ε : ℝ ↦
        ∫ z in euclidBall 0 R ×ˢ I,
          |(if hε : 0 < ε then
              fderiv ℝ (fun x ↦
                stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
                  ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ f (x, z.2)) z.1 (single j 1)
            else 0) - sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) f j z| ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  let _ := hR
  let S : Set Spacetime3 := euclidBall 0 R ×ˢ I
  let S₃ : Set Spacetime3 := euclidBall 0 R ×ˢ Ioo (-(3 / 4 : ℝ) ^ 2) 0
  have hS_m : MeasurableSet S := measurableSet_ball.prod hI_m
  have hS_sub : S ⊆ S₃ := Set.prod_mono Subset.rfl hI_sub
  have hsl_m : MemLp (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) f j) 2
      (volume.restrict S₃) :=
    memLp_sliceConvDeriv_on_prod Subset.rfl hr hf hf_slice j
  have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ z in S, |(if hε : 0 < ε then
          fderiv ℝ (fun x ↦
            stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
              ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ f (x, z.2)) z.1 (single j 1)
        else 0) - sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) f j z| ^ 2 ≤
        ∫ z in S₃, |(if hε : 0 < ε then
          fderiv ℝ (fun x ↦
            stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
              ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ f (x, z.2)) z.1 (single j 1)
        else 0) - sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) f j z| ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hcont : Continuous (fun z : Spacetime3 ↦ if hε : 0 < ε then
        fderiv ℝ (fun x ↦
          stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
            ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ f (x, z.2)) z.1 (single j 1)
        else 0) := by
      have hu_cd : ContDiff ℝ ∞ (stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
          ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ f) :=
        contDiff_stMollify (measurableSet_parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
          ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ hf
      have heq : (fun z : Spacetime3 ↦
          fderiv ℝ (fun x ↦
            stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
              ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ f (x, z.2)) z.1 (single j 1)) =
          fun z ↦ fderiv ℝ (stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
            ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ f) z (single j 1, 0) := funext fun z ↦ by
        have h1 := (hu_cd.differentiable (by simp) z).hasFDerivAt
        have h2 : HasFDerivAt (fun x : Vec3 ↦ (x, z.2))
            (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
          (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
        change fderiv ℝ (stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
          ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ f ∘ fun x ↦ (x, z.2)) z.1 (single j 1) = _
        rw [(h1.comp z.1 h2).fderiv]; rfl
      have hc : Continuous (fun z : Spacetime3 ↦
          fderiv ℝ (fun x ↦
            stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
              ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ f (x, z.2)) z.1 (single j 1)) := by
        rw [heq]
        exact ((hu_cd.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous
      simpa [hε] using hc
    have hm_eps : MemLp (fun z : Spacetime3 ↦ if hε : 0 < ε then
        fderiv ℝ (fun x ↦
          stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
            ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ f (x, z.2)) z.1 (single j 1)
        else 0) 2 (volume.restrict S₃) :=
      memLp_two_of_continuousOn_subset hcont measurableSet_Ioo Subset.rfl
    have hint : IntegrableOn (fun z ↦ |(if hε : 0 < ε then
        fderiv ℝ (fun x ↦
          stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
            ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ f (x, z.2)) z.1 (single j 1)
        else 0) - sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) f j z| ^ 2)
        S₃ volume := by
      simpa [IntegrableOn, Real.norm_eq_abs] using (hm_eps.sub hsl_m).integrable_sq
    exact setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hS_sub.eventuallySubset
  have hQ₃_eq : parabolicCyl (0, 0) (3 / 4) =
      euclidBall 0 (3 / 4) ×ˢ Ioo (-(3 / 4 : ℝ) ^ 2) 0 := by
    ext w; simp [parabolicCyl_def, euclidBall_def]
  let ψ : ℝ → ContDiffBump (0 : ℝ) := fun ε ↦
    if hε : 0 < ε then ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
    else ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hψ_lim : Tendsto (fun ε ↦ (ψ ε).rOut) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp [ψ, hε]
  have hlim := tendsto_setIntegral_sq_fderiv_fst_stMollify_sub_sliceConvDeriv
    (isOpen_euclidBall 0 (3 / 4)).measurableSet (isOpen_euclidBall 0 R).measurableSet
    measurableSet_Ioo (by rw [euclidBall_def]; exact measure_ball_lt_top)
    (spatialBump hr) ψ hψ_lim (hQ₃_eq ▸ hf) hf_slice j
  have hlim' : Tendsto (fun ε : ℝ ↦ ∫ z in S₃,
      |(if hε : 0 < ε then
          fderiv ℝ (fun x ↦
            stMollify (parabolicCyl (0, 0) (3 / 4)) (spatialBump hr)
              ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ f (x, z.2)) z.1 (single j 1)
        else 0) - sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) f j z| ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine setIntegral_congr_fun ((isOpen_euclidBall 0 R).measurableSet.prod measurableSet_Ioo)
      fun z _ ↦ ?_
    simp [ψ, hε, hQ₃_eq]
  exact squeeze_zero'
    (Eventually.of_forall fun _ ↦ setIntegral_nonneg hS_m fun _ _ ↦ sq_nonneg _)
    hle hlim'

end IncompressibleNavierStokes

end
