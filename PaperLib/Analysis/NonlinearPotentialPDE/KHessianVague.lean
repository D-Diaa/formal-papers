/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Classical
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Measure
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Subharmonic
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianRegularize

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.TietzeExtension

/-!
# Local Integrability, Arzelà–Ascoli, and Diagonal Vague Limits for $k$-Hessian Measures

Provides core analytic and measure-theoretic ingredients for the Phuc–Verbitsky approximation:

1. **Countable dilated ball covers and radial cutoff Lipschitz bounds**.
2. **Local integrability and a.e. finiteness**: any $u \in \Phi^k(\Omega)$ on a connected open
   domain $\Omega \subseteq \mathbb{R}^{n+1}$ is finite a.e. and locally $L^1$ on $\Omega$
   (`locallyIntegrableOn_and_ae_ne_bot_of_isKSubharmonicOn`).
3. **Sequential Arzelà–Ascoli**: bounded equicontinuous sequences on a compact set $K$ admit a
   uniformly convergent subsequence (`exists_subseq_tendstoUniformlyOn_of_equicontinuous`).
4. **Radon–Nikodym continuous approximation and diagonal vague limits**:
   `exists_continuous_rnDeriv_approx` and `exists_diagonal_tendstoVaguelyOn`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped CompactlySupported ContDiff ENNReal NNReal

namespace TauCeti.PDE

section KHessianVague

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
/-! ### 0. Countable Dilated Ball Cover and Smooth Cutoff Helpers -/

/-- Any nonempty open set `Ω ⊆ E` is covered by countably many balls `ball (c i) (r i)` whose
`α`-dilated closed balls `closedBall (c i) (α * r i)` remain inside `Ω`. -/
theorem exists_countable_ball_cover {Ω : Set E} (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {α : ℝ} (hα : 1 < α) :
    ∃ (c : ℕ → E) (r : ℕ → ℝ),
      (∀ i, 0 < r i) ∧ (∀ i, closedBall (c i) (α * r i) ⊆ Ω) ∧ ⋃ i, ball (c i) (r i) = Ω := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  let ℱ : Set (Set E) :=
    {U | ∃ (x : E) (ρ : ℝ), 0 < ρ ∧ closedBall x (α * ρ) ⊆ Ω ∧ U = ball x ρ}
  have hℱ_open : ∀ U ∈ ℱ, IsOpen U := by rintro _ ⟨_, _, _, _, rfl⟩; exact isOpen_ball
  have hℱ_union : ⋃₀ ℱ = Ω := by
    ext x; constructor
    · rintro ⟨U, ⟨y, ρ, hρ, hsub, rfl⟩, hx⟩
      exact hsub (closedBall_subset_closedBall (by nlinarith) (ball_subset_closedBall hx))
    · intro hx
      obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
      refine ⟨ball x (R / (2 * α)), ⟨x, R / (2 * α), by positivity, ?_, rfl⟩,
        mem_ball_self (by positivity)⟩
      have hmul : α * (R / (2 * α)) = R / 2 := by field_simp [hα_pos.ne']
      rw [hmul]
      exact (closedBall_subset_ball (half_lt_self hR)).trans hball
  obtain ⟨𝒢, h𝒢_cnt, h𝒢_sub, h𝒢_union⟩ := TopologicalSpace.isOpen_sUnion_countable ℱ hℱ_open
  rw [hℱ_union] at h𝒢_union
  have h𝒢_ne : 𝒢.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp, sUnion_empty] at h𝒢_union
    exact hΩ_ne.ne_empty h𝒢_union.symm
  obtain ⟨B, hB_range⟩ := h𝒢_cnt.exists_eq_range h𝒢_ne
  have hex : ∀ i, ∃ (x : E) (ρ : ℝ), 0 < ρ ∧ closedBall x (α * ρ) ⊆ Ω ∧ B i = ball x ρ :=
    fun i => h𝒢_sub (hB_range ▸ mem_range_self i)
  choose c r hr_pos hr_sub hB_eq using hex
  refine ⟨c, r, hr_pos, hr_sub, ?_⟩
  calc ⋃ i, ball (c i) (r i) = ⋃ i, B i := by simp_rw [hB_eq]
    _ = ⋃₀ 𝒢 := by rw [← sUnion_range, ← hB_range]
    _ = Ω := h𝒢_union

/-- Smooth cutoff `x ↦ radBump ‖r⁻¹ • (x - c)‖` is globally Lipschitz. -/
theorem exists_lipschitz_radBump_ball (c : E) {r : ℝ} (hr : 0 < r) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : E,
      |radBump ‖r⁻¹ • (x - c)‖ - radBump ‖r⁻¹ • (y - c)‖| ≤ L * ‖x - y‖ := by
  let χ : E → ℝ := fun x => radBump ‖r⁻¹ • (x - c)‖
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ :=
    (contDiff_radBump_norm (n := n)).comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)
  have hχ_supp : ∀ x : E, r ≤ ‖x - c‖ → χ x = 0 := fun x hx => by
    dsimp only [χ]
    refine radBump_eq_zero_of_one_le_abs ?_
    rw [abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_eq_div, one_le_div hr]
    exact hx
  have hfd_cont : Continuous (fderiv ℝ χ) :=
    hχ_cd.continuous_fderiv (by simp)
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall c (2 * r)).exists_bound_of_continuousOn
    hfd_cont.continuousOn
  set L : ℝ := max M0 0
  refine ⟨L, le_max_right _ _, fun x y => ?_⟩
  have hbound : ∀ z : E, ‖fderiv ℝ χ z‖ ≤ L := fun z => by
    by_cases hz : z ∈ closedBall c (2 * r)
    · exact (hM0 z hz).trans (le_max_left _ _)
    · have hzero : fderiv ℝ χ z = 0 := by
        have hloc : χ =ᶠ[𝓝 z] Function.const E (0 : ℝ) := by
          have hgt : 2 * r < ‖z - c‖ := by
            simpa only [mem_closedBall, dist_eq_norm, not_le] using hz
          refine Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hr)) fun w hw => ?_
          have hwc : r ≤ ‖w - c‖ := by
            have hwz : ‖w - z‖ < r := by simpa only [mem_ball, dist_eq_norm] using hw
            have htri : ‖z - c‖ ≤ ‖w - z‖ + ‖w - c‖ := by
              calc ‖z - c‖ = ‖-(w - z) + (w - c)‖ := by abel_nf
                _ ≤ ‖-(w - z)‖ + ‖w - c‖ := norm_add_le _ _
                _ = ‖w - z‖ + ‖w - c‖ := by rw [norm_neg]
            linarith
          exact hχ_supp w hwc
        rw [hloc.fderiv_eq, fderiv_const]
        rfl
      rw [hzero, norm_zero]
      exact le_max_right _ _
  have hdiff : ∀ z ∈ (univ : Set E), DifferentiableAt ℝ χ z := fun z _ =>
    hχ_cd.differentiable (by simp) z
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff (fun z _ => hbound z)
    (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using hmv

/-- Smooth radial mollifier `radMollifier ε` is globally Lipschitz. -/
theorem exists_lipschitz_radMollifier {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : E, |radMollifier (n := n) ε x - radMollifier (n := n) ε y| ≤
      L * ‖x - y‖ := by
  obtain ⟨L0, hL0_nn, hL0⟩ := exists_lipschitz_radBump_ball (0 : E) hε
  set c : ℝ := (radBumpIntegral n)⁻¹ * ε⁻¹ ^ (n + 1)
  have hc_nn : 0 ≤ c := mul_nonneg (inv_nonneg.mpr (radBumpIntegral_pos n).le)
    (pow_nonneg (inv_nonneg.mpr hε.le) _)
  refine ⟨c * L0, mul_nonneg hc_nn hL0_nn, fun x y => ?_⟩
  rw [radMollifier_def, radMollifier_def]
  change |c * radBump ‖ε⁻¹ • x‖ - c * radBump ‖ε⁻¹ • y‖| ≤ c * L0 * ‖x - y‖
  rw [← mul_sub, abs_mul, abs_of_nonneg hc_nn, mul_assoc c L0]
  refine mul_le_mul_of_nonneg_left ?_ hc_nn
  simpa only [sub_zero] using hL0 x y

/-! ### 1. Local Integrability and A.E. Finiteness of Viscosity $k$-Subharmonic Functions -/

/-- Extended nonnegative deficit `M - a` in `ℝ≥0∞`, taking value `⊤` when `a = ⊥`. -/
private def negDeficit (M : ℝ) (a : EReal) : ℝ≥0∞ :=
  if a = ⊥ then ⊤ else ENNReal.ofReal (M - a.toReal)

private lemma negDeficit_eq_iSup_trunc {M : ℝ} (hM : 0 ≤ M) {a : EReal} (ha : a ≤ (M : EReal)) :
    negDeficit M a =
      ⨆ m : ℕ, ENNReal.ofReal (M - (max a (-((m : ℝ) : EReal))).toReal) := by
  unfold negDeficit
  by_cases hbot : a = ⊥
  · simp only [hbot, ↓reduceIte]
    symm
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨m, hm⟩ := exists_nat_ge (r : ℝ)
    refine le_iSup_of_le m ?_
    have htr : (max (⊥ : EReal) (-((m : ℝ) : EReal))).toReal = -(m : ℝ) := by
      rw [max_eq_right bot_le, ← EReal.coe_neg, EReal.toReal_coe]
    rw [htr, sub_neg_eq_add, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · simp only [hbot, ↓reduceIte]
    have ha_top : a ≠ ⊤ := (ha.trans_lt (EReal.coe_lt_top M)).ne
    have ha_coe : a = ((a.toReal : ℝ) : EReal) := (EReal.coe_toReal ha_top hbot).symm
    refine le_antisymm ?_ (iSup_le fun m => ?_)
    · obtain ⟨m, hm⟩ := exists_nat_ge (-a.toReal)
      refine le_iSup_of_le m ?_
      have hmax : max a (-((m : ℝ) : EReal)) = a := by
        rw [max_eq_left]
        rw [ha_coe, ← EReal.coe_neg, EReal.coe_le_coe_iff]
        linarith
      rw [hmax]
    · refine ENNReal.ofReal_le_ofReal (sub_le_sub_left ?_ M)
      have hge : a ≤ max a (-((m : ℝ) : EReal)) := le_max_left _ _
      have htop_m : max a (-((m : ℝ) : EReal)) ≠ ⊤ := by
        refine (max_lt (ha.trans_lt (EReal.coe_lt_top M)) ?_).ne
        rw [← EReal.coe_neg]; exact EReal.coe_lt_top _
      have hbot_m : max a (-((m : ℝ) : EReal)) ≠ ⊥ := by
        intro h; exact hbot (le_bot_iff.mp (hge.trans_eq h))
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal ha_top hbot, EReal.coe_toReal htop_m hbot_m]
      exact hge

private lemma upperSemicontinuousOn_trunc_toReal {Ω : Set E} {u : E → EReal}
    (hu_top : ∀ x ∈ Ω, u x < ⊤) (hu_usc : UpperSemicontinuousOn u Ω) (m : ℕ) :
    UpperSemicontinuousOn (fun y => (max (u y) (-((m : ℝ) : EReal))).toReal) Ω := by
  intro x hx b hb
  have hcoe : ∀ y ∈ Ω,
      (((max (u y) (-((m : ℝ) : EReal))).toReal : ℝ) : EReal) = max (u y) (-((m : ℝ) : EReal)) :=
    fun y hy => EReal.coe_toReal
      (max_lt (hu_top y hy) (by rw [← EReal.coe_neg]; exact EReal.coe_lt_top _)).ne
      (fun h => by
        have hle : (-((m : ℝ) : EReal)) ≤ ⊥ := h ▸ le_max_right _ _
        rw [← EReal.coe_neg] at hle
        exact EReal.coe_ne_bot _ (le_bot_iff.mp hle))
  have hb_e : max (u x) (-((m : ℝ) : EReal)) < (b : EReal) := by
    rw [← hcoe x hx, EReal.coe_lt_coe_iff]; exact hb
  have h1 : u x < (b : EReal) := (le_max_left _ _).trans_lt hb_e
  have h2 : (-((m : ℝ) : EReal)) < (b : EReal) := (le_max_right _ _).trans_lt hb_e
  filter_upwards [hu_usc x hx (b : EReal) h1, self_mem_nhdsWithin] with y hy hyΩ
  rw [← EReal.coe_lt_coe_iff, hcoe y hyΩ]
  exact max_lt hy h2

/-- Any viscosity $k$-subharmonic function $u$ on a connected open set $\Omega \subseteq E$
that is not identically $-\infty$ is finite almost everywhere and locally integrable on
$\Omega$. -/
theorem locallyIntegrableOn_and_ae_ne_bot_of_isKSubharmonicOn {k : ℕ} (hk1 : 1 ≤ k)
    (hkN : k ≤ n + 1) {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {u : E → EReal} (hu : IsKSubharmonicOn k Ω u) (hfin : ∃ x₀ ∈ Ω, u x₀ ≠ ⊥) :
    (∀ᵐ x ∂(volume.restrict Ω), u x ≠ ⊥) ∧
      ∀ K : Set E, IsCompact K → K ⊆ Ω → IntegrableOn (fun x => (u x).toReal) K volume := by
  let trunc : ℕ → E → ℝ := fun m y => (max (u y) (-((m : ℝ) : EReal))).toReal
  have htrunc_usc : ∀ m, UpperSemicontinuousOn (trunc m) Ω := fun m =>
    upperSemicontinuousOn_trunc_toReal (fun y hy => hu.lt_top hy) hu.upperSemicontinuousOn m
  have htrunc_ind_meas : ∀ m, Measurable (Ω.indicator (trunc m)) := fun m =>
    measurable_indicator_of_upperSemicontinuousOn hΩ_open (htrunc_usc m)
  have htrunc_sub : ∀ m, IsKSubharmonicOn k Ω (fun y => max (u y) (-((m : ℝ) : EReal))) := fun m =>
    isKSubharmonicOn_max hu (by
      have hconst := isKSubharmonicOn_of_contDiffOn_isKAdmissible hk1 hkN hΩ_open
        (contDiffOn_const (c := -(m : ℝ)))
        (fun _ _ => by rw [euclidHessian_const]; exact isKAdmissibleMatrix_zero k)
      simpa only [EReal.coe_neg] using hconst)
  have htrunc_coe : ∀ m, ∀ y ∈ Ω, (trunc m y : EReal) = max (u y) (-((m : ℝ) : EReal)) :=
    fun m y hy => EReal.coe_toReal
      (max_lt (hu.lt_top hy) (by rw [← EReal.coe_neg]; exact EReal.coe_lt_top _)).ne
      (fun h => by
        have hle : (-((m : ℝ) : EReal)) ≤ ⊥ := h ▸ le_max_right _ _
        rw [← EReal.coe_neg] at hle
        exact EReal.coe_ne_bot _ (le_bot_iff.mp hle))
  let U₁ : Set E := {x ∈ Ω | ∃ (r M : ℝ), 0 < r ∧ 0 ≤ M ∧ closedBall x r ⊆ Ω ∧
    (∀ y ∈ closedBall x r, u y ≤ (M : EReal)) ∧
    ∫⁻ y in closedBall x r, negDeficit M (u y) < ⊤}
  let U₂ : Set E := {x ∈ Ω | ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ Ω ∧ ∀ y ∈ ball x r, u y = ⊥}
  have hU₁_open : IsOpen U₁ := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxΩ, r, M, hr, hM, hsub, hle, hint⟩
    refine ⟨r / 2, half_pos hr, fun z hz => ?_⟩
    have hball_z : closedBall z (r / 2) ⊆ closedBall x r := fun w hw => by
      rw [mem_closedBall, dist_eq_norm] at hw ⊢
      have hzx : ‖z - x‖ < r / 2 := by simpa only [mem_ball, dist_eq_norm] using hz
      calc ‖w - x‖ = ‖(w - z) + (z - x)‖ := by abel_nf
        _ ≤ ‖w - z‖ + ‖z - x‖ := norm_add_le _ _
        _ ≤ r := by linarith
    exact ⟨hsub (hball_z (mem_closedBall_self (half_pos hr).le)), r / 2, M, half_pos hr, hM,
      hball_z.trans hsub, fun y hy => hle y (hball_z hy),
      (lintegral_mono_set hball_z).trans_lt hint⟩
  have hU₂_open : IsOpen U₂ := by
    rw [Metric.isOpen_iff]
    rintro x ⟨_, r, hr, hsub, hbot⟩
    refine ⟨r / 2, half_pos hr, fun z hz => ?_⟩
    have hball_z : closedBall z (r / 2) ⊆ closedBall x r := fun w hw => by
      rw [mem_closedBall, dist_eq_norm] at hw ⊢
      have hzx : ‖z - x‖ < r / 2 := by simpa only [mem_ball, dist_eq_norm] using hz
      calc ‖w - x‖ = ‖(w - z) + (z - x)‖ := by abel_nf
        _ ≤ ‖w - z‖ + ‖z - x‖ := norm_add_le _ _
        _ ≤ r := by linarith
    have hopen_z : ball z (r / 2) ⊆ ball x r := fun w hw => by
      rw [mem_ball, dist_eq_norm] at hw hz ⊢
      calc ‖w - x‖ = ‖(w - z) + (z - x)‖ := by abel_nf
        _ ≤ ‖w - z‖ + ‖z - x‖ := norm_add_le _ _
        _ < r := by linarith
    exact ⟨hsub (hball_z (mem_closedBall_self (half_pos hr).le)), r / 2, half_pos hr,
      hball_z.trans hsub, fun y hy => hbot y (hopen_z hy)⟩
  have hdisj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    rintro x ⟨_, r₁, M, hr₁, _, _, _, hint⟩ ⟨_, r₂, hr₂, _, hbot⟩
    set ρ : ℝ := min r₁ r₂
    have hρ : 0 < ρ := lt_min hr₁ hr₂
    have hsub : ball x ρ ⊆ closedBall x r₁ :=
      (ball_subset_ball (min_le_left _ _)).trans ball_subset_closedBall
    have htop : ∫⁻ y in closedBall x r₁, negDeficit M (u y) = ⊤ := by
      refine top_unique ?_
      calc (⊤ : ℝ≥0∞) = ⊤ * volume (ball x ρ) :=
            (ENNReal.top_mul (Metric.measure_ball_pos volume x hρ).ne').symm
        _ = ∫⁻ _ in ball x ρ, (⊤ : ℝ≥0∞) := by rw [setLIntegral_const]
        _ = ∫⁻ y in ball x ρ, negDeficit M (u y) := by
            refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
            have hy2 : y ∈ ball x r₂ := ball_subset_ball (min_le_right _ _) hy
            simp only [negDeficit, hbot y hy2, ↓reduceIte]
        _ ≤ ∫⁻ y in closedBall x r₁, negDeficit M (u y) := lintegral_mono_set hsub
    exact hint.ne htop
  have hcover : ∀ x ∈ Ω, x ∈ U₁ ∨ x ∈ U₂ := fun x hx => by
    obtain ⟨R₁, hR₁, hball₁⟩ := Metric.isOpen_iff.mp hΩ_open x hx
    set R : ℝ := R₁ / 2
    have hR : 0 < R := half_pos hR₁
    have hclR : closedBall x R ⊆ Ω := (closedBall_subset_ball (half_lt_self hR₁)).trans hball₁
    obtain ⟨a, ha_cl, hmax⟩ := (hu.upperSemicontinuousOn.mono hclR).exists_isMaxOn
      ⟨x, mem_closedBall_self hR.le⟩ (isCompact_closedBall x R)
    set M : ℝ := max (u a).toReal 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hu_le_M : ∀ y ∈ closedBall x R, u y ≤ (M : EReal) := fun y hy =>
      (hmax hy).trans ((EReal.le_coe_toReal (hu.lt_top (hclR ha_cl)).ne).trans
        (EReal.coe_le_coe_iff.mpr (le_max_left _ _)))
    by_cases hall : ∀ y ∈ ball x (R / 8), u y = ⊥
    · exact Or.inr ⟨hx, R / 8, by positivity,
        (closedBall_subset_closedBall (by linarith)).trans hclR, hall⟩
    · left
      push Not at hall
      obtain ⟨z, hz_ball, hz_ne⟩ := hall
      have hzx : ‖z - x‖ < R / 8 := by simpa only [mem_ball, dist_eq_norm] using hz_ball
      have hball_z : ball z (7 * R / 8) ⊆ closedBall x R := fun w hw => by
        rw [mem_ball, dist_eq_norm] at hw
        rw [mem_closedBall, dist_eq_norm]
        calc ‖w - x‖ = ‖(w - z) + (z - x)‖ := by abel_nf
          _ ≤ ‖w - z‖ + ‖z - x‖ := norm_add_le _ _
          _ ≤ R := by linarith
      set ε : ℝ := 3 * R / 4
      have hε : 0 < ε := by positivity
      have hε_lt : ε < 7 * R / 8 := by dsimp only [ε]; linarith
      set c_ε : ℝ := (radBumpIntegral n)⁻¹ * ε⁻¹ ^ (n + 1)
      have hc_ε_pos : 0 < c_ε := mul_pos (inv_pos.mpr (radBumpIntegral_pos n))
        (pow_pos (inv_pos.mpr hε) _)
      have hsub_r : closedBall x (R / 8) ⊆ ball z (7 * R / 8) := fun y hy => by
        rw [mem_closedBall, dist_eq_norm] at hy
        rw [mem_ball, dist_eq_norm]
        calc ‖y - z‖ = ‖(y - x) - (z - x)‖ := by abel_nf
          _ ≤ ‖y - x‖ + ‖z - x‖ := norm_sub_le _ _
          _ < 7 * R / 8 := by linarith
      have hrad_eq : ∀ y ∈ closedBall x (R / 8), radMollifier (n := n) ε (z - y) = c_ε :=
        fun y hy => by
          rw [radMollifier_def]
          have hnorm : ‖y - x‖ ≤ R / 8 := by simpa only [mem_closedBall, dist_eq_norm] using hy
          have hyz : ‖z - y‖ ≤ ε / 2 := by
            have h1 : ‖z - y‖ ≤ ‖z - x‖ + ‖y - x‖ := by
              calc ‖z - y‖ = ‖(z - x) - (y - x)‖ := by abel_nf
                _ ≤ ‖z - x‖ + ‖y - x‖ := norm_sub_le _ _
            dsimp only [ε]; linarith
          have habs : |‖ε⁻¹ • (z - y)‖| ≤ 1 / 2 := by
            rw [abs_of_nonneg (norm_nonneg _), norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hε.le), inv_mul_eq_div, div_le_iff₀ hε]
            linarith
          rw [radBump_eq_one_of_abs_le_half habs, mul_one]
      have hstep : ∀ m : ℕ, ∫⁻ y in closedBall x (R / 8),
          ENNReal.ofReal (M - Ω.indicator (trunc m) y) ≤
            ENNReal.ofReal ((M - (u z).toReal) / c_ε) := fun m => by
        have hbdd : ∀ y ∈ ball z (7 * R / 8), |trunc m y| ≤ max M (m : ℝ) := fun y hy => by
          rw [abs_le]
          have hy_cl : y ∈ closedBall x R := hball_z hy
          have hhi : trunc m y ≤ M := by
            rw [← EReal.coe_le_coe_iff, htrunc_coe m y (hclR hy_cl)]
            refine max_le (hu_le_M y hy_cl) ?_
            rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; linarith [Nat.cast_nonneg (α := ℝ) m]
          have hlo : -(m : ℝ) ≤ trunc m y := by
            rw [← EReal.coe_le_coe_iff, htrunc_coe m y (hclR hy_cl), EReal.coe_neg]
            exact le_max_right _ _
          exact ⟨by linarith [le_max_right M (m : ℝ)], hhi.trans (le_max_left M (m : ℝ))⟩
        have hzm : (u z).toReal ≤ trunc m z := by
          have hzΩ : z ∈ Ω := hclR (hball_z (mem_ball_self (by positivity)))
          have hz_top : u z ≠ ⊤ := (hu.lt_top hzΩ).ne
          rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hz_top hz_ne, htrunc_coe m z hzΩ]
          exact le_max_left _ _
        have hmoll_ge : (u z).toReal ≤ pvMoll (n := n) ε (Ω.indicator (trunc m)) z := by
          refine hzm.trans ?_
          have hle_m := le_mollify_of_isKSubharmonicOn hk1 hkN hΩ_open (htrunc_sub m)
            hε hε_lt (hball_z.trans hclR)
            (fun y hy => (htrunc_coe m y (hclR (hball_z hy))).symm) hbdd
          refine hle_m.trans_eq ?_
          exact mollify_congr_closedBall hε fun y hy =>
            (indicator_of_mem (hclR (hball_z (closedBall_subset_ball hε_lt hy))) _).symm
        rw [mollify_eq_integral_sub] at hmoll_ge
        have hrm_int : Integrable (fun y : E => radMollifier (n := n) ε (z - y)) volume := by
          have h1 : Integrable (radMollifier (n := n) ε) volume :=
            (contDiff_radMollifier ε).continuous.integrable_of_hasCompactSupport
              (hasCompactSupport_radMollifier hε)
          exact h1.comp_sub_left z
        have hprod_int : Integrable (fun y : E =>
            radMollifier (n := n) ε (z - y) * Ω.indicator (trunc m) y) volume := by
          refine (hrm_int.const_mul (max M (m : ℝ))).mono'
            (((contDiff_radMollifier ε).continuous.comp
              (continuous_const.sub continuous_id)).measurable.mul
              (htrunc_ind_meas m)).aestronglyMeasurable
            (Eventually.of_forall fun y => ?_)
          rw [norm_mul, Real.norm_of_nonneg (radMollifier_nonneg hε _), Real.norm_eq_abs]
          by_cases hy : ‖z - y‖ < ε
          · have hy_ball : y ∈ ball z (7 * R / 8) := by
              rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hy.trans hε_lt
            rw [indicator_of_mem (hclR (hball_z hy_ball))]
            nlinarith [hbdd y hy_ball, radMollifier_nonneg hε (z - y)]
          · rw [radMollifier_eq_zero_of_le_norm hε (not_lt.mp hy), zero_mul, mul_zero]
        have hrm_one : ∫ y : E, radMollifier (n := n) ε (z - y) = 1 := by
          rw [← integral_radMollifier (n := n) hε]
          exact integral_sub_left_eq_self (radMollifier (n := n) ε) volume z
        have hdiff_int : Integrable (fun y : E =>
            radMollifier (n := n) ε (z - y) * (M - Ω.indicator (trunc m) y)) volume := by
          have heq : (fun y : E => radMollifier (n := n) ε (z - y) *
              (M - Ω.indicator (trunc m) y)) = fun y =>
              radMollifier (n := n) ε (z - y) * M -
                radMollifier (n := n) ε (z - y) * Ω.indicator (trunc m) y :=
            funext fun y => by ring
          rw [heq]
          exact (hrm_int.mul_const M).sub hprod_int
        have hdiff_nn : ∀ y : E,
            0 ≤ radMollifier (n := n) ε (z - y) * (M - Ω.indicator (trunc m) y) := fun y => by
          by_cases hy : ‖z - y‖ < ε
          · have hy_ball : y ∈ ball z (7 * R / 8) := by
              rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hy.trans hε_lt
            have hy_cl : y ∈ closedBall x R := hball_z hy_ball
            rw [indicator_of_mem (hclR hy_cl)]
            have hle : trunc m y ≤ M := by
              rw [← EReal.coe_le_coe_iff, htrunc_coe m y (hclR hy_cl)]
              refine max_le (hu_le_M y hy_cl) ?_
              rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; linarith [Nat.cast_nonneg (α := ℝ) m]
            exact mul_nonneg (radMollifier_nonneg hε _) (sub_nonneg.mpr hle)
          · rw [radMollifier_eq_zero_of_le_norm hε (not_lt.mp hy), zero_mul]
        have hdiff_le : ∫ y : E,
            radMollifier (n := n) ε (z - y) * (M - Ω.indicator (trunc m) y) ≤ M - (u z).toReal := by
          have heq : (fun y : E => radMollifier (n := n) ε (z - y) *
              (M - Ω.indicator (trunc m) y)) = fun y =>
              radMollifier (n := n) ε (z - y) * M -
                radMollifier (n := n) ε (z - y) * Ω.indicator (trunc m) y :=
            funext fun y => by ring
          rw [heq, integral_sub (hrm_int.mul_const M) hprod_int, integral_mul_const, hrm_one,
            one_mul]
          linarith
        have hset_le : ∫ y in closedBall x (R / 8),
            c_ε * (M - Ω.indicator (trunc m) y) ≤ M - (u z).toReal := by
          have heq_set : ∫ y in closedBall x (R / 8), c_ε * (M - Ω.indicator (trunc m) y) =
              ∫ y in closedBall x (R / 8),
                radMollifier (n := n) ε (z - y) * (M - Ω.indicator (trunc m) y) :=
            setIntegral_congr_fun measurableSet_closedBall fun y hy => by rw [hrad_eq y hy]
          rw [heq_set]
          exact (setIntegral_le_integral hdiff_int (Eventually.of_forall hdiff_nn)).trans hdiff_le
        have hset_int : IntegrableOn (fun y => M - Ω.indicator (trunc m) y)
            (closedBall x (R / 8)) volume := by
          have h1 : IntegrableOn (fun y => c_ε * (M - Ω.indicator (trunc m) y))
              (closedBall x (R / 8)) volume :=
            hdiff_int.integrableOn.congr_fun (fun y hy => by dsimp only; rw [hrad_eq y hy])
              measurableSet_closedBall
          exact (h1.const_mul c_ε⁻¹).congr
            (Eventually.of_forall fun y => by dsimp only; rw [inv_mul_cancel_left₀ hc_ε_pos.ne'])
        have hset_nn : ∀ y ∈ closedBall x (R / 8), 0 ≤ M - Ω.indicator (trunc m) y := fun y hy => by
          have hy_cl : y ∈ closedBall x R := hball_z (hsub_r hy)
          rw [indicator_of_mem (hclR hy_cl)]
          have hle : trunc m y ≤ M := by
            rw [← EReal.coe_le_coe_iff, htrunc_coe m y (hclR hy_cl)]
            refine max_le (hu_le_M y hy_cl) ?_
            rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; linarith [Nat.cast_nonneg (α := ℝ) m]
          linarith
        rw [integral_const_mul] at hset_le
        have hdiv_le : ∫ y in closedBall x (R / 8), (M - Ω.indicator (trunc m) y) ≤
            (M - (u z).toReal) / c_ε := (le_div_iff₀' hc_ε_pos).mpr hset_le
        rw [← ofReal_integral_eq_lintegral_ofReal hset_int
          ((ae_restrict_iff' measurableSet_closedBall).mpr (Eventually.of_forall hset_nn))]
        exact ENNReal.ofReal_le_ofReal hdiv_le
      refine ⟨hx, R / 8, M, by positivity, hM_nn,
        (closedBall_subset_closedBall (by linarith)).trans hclR,
        fun y hy => hu_le_M y (closedBall_subset_closedBall (by linarith) hy), ?_⟩
      have heq_neg : EqOn (fun y => negDeficit M (u y))
          (fun y => ⨆ m : ℕ, ENNReal.ofReal (M - Ω.indicator (trunc m) y))
          (closedBall x (R / 8)) := fun y hy => by
        have hy_cl : y ∈ closedBall x R := closedBall_subset_closedBall (by linarith) hy
        dsimp only
        rw [negDeficit_eq_iSup_trunc hM_nn (hu_le_M y hy_cl)]
        refine iSup_congr fun m => ?_
        rw [indicator_of_mem (hclR hy_cl)]
      rw [setLIntegral_congr_fun measurableSet_closedBall heq_neg,
        lintegral_iSup (f := fun m y => ENNReal.ofReal (M - Ω.indicator (trunc m) y))
          (fun m => (measurable_const.sub (htrunc_ind_meas m)).ennreal_ofReal)
          (fun m₁ m₂ h12 y => ENNReal.ofReal_le_ofReal (sub_le_sub_left (by
            by_cases hy : y ∈ Ω
            · rw [indicator_of_mem hy, indicator_of_mem hy]
              rw [← EReal.coe_le_coe_iff, htrunc_coe m₁ y hy, htrunc_coe m₂ y hy]
              refine max_le_max le_rfl ?_
              rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_le_coe_iff]
              exact neg_le_neg (Nat.cast_le.mpr h12)
            · simp only [indicator_of_notMem hy, le_rfl]) M))]
      exact (iSup_le hstep).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨x₀, hx₀Ω, hx₀_ne⟩ := hfin
  have hx₀_U₁ : x₀ ∈ U₁ := (hcover x₀ hx₀Ω).resolve_right fun ⟨_, r, hr, _, hbot⟩ =>
    hx₀_ne (hbot x₀ (mem_ball_self hr))
  have hΩ_sub_U₁ : Ω ⊆ U₁ :=
    hΩ_conn.isPreconnected.subset_left_of_subset_union hU₁_open hU₂_open hdisj
      (fun x hx => hcover x hx) ⟨x₀, hx₀Ω, hx₀_U₁⟩
  -- Deduce a.e. finiteness and local integrability from `Ω ⊆ U₁`
  have hloc_ball : ∀ x ∈ Ω, ∃ r > 0, closedBall x r ⊆ Ω ∧
      (∀ᵐ y ∂(volume.restrict (closedBall x r)), u y ≠ ⊥) ∧
      IntegrableOn (fun y => (u y).toReal) (closedBall x r) volume := fun x hx => by
    obtain ⟨_, r, M, hr, hM, hsub, hle, hint⟩ := hΩ_sub_U₁ hx
    have hmeas_def : Measurable (fun y =>
        ⨆ m : ℕ, ENNReal.ofReal (M - Ω.indicator (trunc m) y)) :=
      Measurable.iSup fun m => (measurable_const.sub (htrunc_ind_meas m)).ennreal_ofReal
    have heq_def : EqOn (fun y => negDeficit M (u y))
        (fun y => ⨆ m : ℕ, ENNReal.ofReal (M - Ω.indicator (trunc m) y)) (closedBall x r) :=
      fun y hy => by
        dsimp only
        rw [negDeficit_eq_iSup_trunc hM (hle y hy)]
        exact iSup_congr fun m => by rw [indicator_of_mem (hsub hy)]
    have hae_lt : ∀ᵐ y ∂(volume.restrict (closedBall x r)), negDeficit M (u y) < ⊤ := by
      have h1 : ∀ᵐ y ∂(volume.restrict (closedBall x r)),
          (⨆ m : ℕ, ENNReal.ofReal (M - Ω.indicator (trunc m) y)) < ⊤ :=
        ae_lt_top hmeas_def (by
          rw [← setLIntegral_congr_fun measurableSet_closedBall heq_def]; exact hint.ne)
      filter_upwards [h1, ae_restrict_mem measurableSet_closedBall] with y hy hycl
      have hy_eq := heq_def hycl
      dsimp only at hy_eq
      rwa [hy_eq]
    have hae_ne : ∀ᵐ y ∂(volume.restrict (closedBall x r)), u y ≠ ⊥ := by
      filter_upwards [hae_lt] with y hy hbot
      simp only [negDeficit, hbot, ↓reduceIte, lt_self_iff_false] at hy
    have hmeas_toReal : AEStronglyMeasurable (fun y => (u y).toReal)
        (volume.restrict (closedBall x r)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun m y => Ω.indicator (trunc m) y)
        (fun m => (htrunc_ind_meas m).aestronglyMeasurable) ?_
      filter_upwards [hae_ne, ae_restrict_mem measurableSet_closedBall] with y hy_ne hycl
      have hy_top : u y ≠ ⊤ := (hu.lt_top (hsub hycl)).ne
      obtain ⟨N, hN⟩ := exists_nat_ge (-(u y).toReal)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm => ?_
      rw [indicator_of_mem (hsub hycl)]
      have hmax : max (u y) (-((m : ℝ) : EReal)) = u y := by
        refine max_eq_left ?_
        rw [← EReal.coe_toReal hy_top hy_ne, ← EReal.coe_neg, EReal.coe_le_coe_iff]
        have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      dsimp only [trunc]; rw [hmax]
    have hfin_int : HasFiniteIntegral (fun y => (u y).toReal)
        (volume.restrict (closedBall x r)) := by
      rw [HasFiniteIntegral]
      have hbound : ∫⁻ y in closedBall x r, ‖(u y).toReal‖ₑ ≤
          ∫⁻ y in closedBall x r, (ENNReal.ofReal M + negDeficit M (u y)) := by
        refine setLIntegral_mono' measurableSet_closedBall fun y hy => ?_
        rw [Real.eNorm_eq_ofReal_abs]
        by_cases hbot : u y = ⊥
        · simp only [hbot, EReal.toReal_bot, abs_zero, ENNReal.ofReal_zero, zero_le]
        · have hle_r : (u y).toReal ≤ M := by
            have hy_top : u y ≠ ⊤ := (hu.lt_top (hsub hy)).ne
            rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hy_top hbot]
            exact hle y hy
          simp only [negDeficit, hbot, ↓reduceIte]
          rw [← ENNReal.ofReal_add hM (sub_nonneg.mpr hle_r)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_le]
          constructor <;> linarith
      refine hbound.trans_lt ?_
      rw [lintegral_add_left measurable_const, setLIntegral_const]
      exact ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall x r).measure_lt_top, hint⟩
    exact ⟨r, hr, hsub, hae_ne, ⟨hmeas_toReal, hfin_int⟩⟩
  constructor
  · let ℱ : Set (Set E) := {U | ∃ (x : E) (r : ℝ), 0 < r ∧ closedBall x r ⊆ Ω ∧
      (∀ᵐ y ∂(volume.restrict (closedBall x r)), u y ≠ ⊥) ∧ U = ball x r}
    have hℱ_open : ∀ U ∈ ℱ, IsOpen U := by rintro _ ⟨_, _, _, _, _, rfl⟩; exact isOpen_ball
    have hℱ_union : ⋃₀ ℱ = Ω := by
      ext x; constructor
      · rintro ⟨_, ⟨y, r, _, hsub, _, rfl⟩, hx⟩; exact hsub (ball_subset_closedBall hx)
      · intro hx
        obtain ⟨r, hr, hsub, hae, _⟩ := hloc_ball x hx
        exact ⟨ball x r, ⟨x, r, hr, hsub, hae, rfl⟩, mem_ball_self hr⟩
    obtain ⟨𝒢, h𝒢_cnt, h𝒢_sub, h𝒢_union⟩ := TopologicalSpace.isOpen_sUnion_countable ℱ hℱ_open
    rw [hℱ_union] at h𝒢_union
    rw [← h𝒢_union, ae_restrict_iff' (by rw [h𝒢_union]; exact hΩ_open.measurableSet)]
    have hnull : volume {y | y ∈ ⋃₀ 𝒢 ∧ ¬u y ≠ ⊥} = 0 := by
      have heq : {y | y ∈ ⋃₀ 𝒢 ∧ ¬u y ≠ ⊥} = ⋃ U ∈ 𝒢, {y | y ∈ U ∧ ¬u y ≠ ⊥} := by
        ext y
        simp only [mem_sUnion, mem_iUnion, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨U, hU, hyU⟩, hbot⟩; exact ⟨U, hU, hyU, hbot⟩
        · rintro ⟨U, hU, hyU, hbot⟩; exact ⟨⟨U, hU, hyU⟩, hbot⟩
      rw [heq, measure_biUnion_null_iff h𝒢_cnt]
      intro U hU
      obtain ⟨x, r, _, _, hae, rfl⟩ := h𝒢_sub hU
      have h1 : ∀ᵐ y ∂(volume.restrict (ball x r)), u y ≠ ⊥ :=
        ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hae
      rw [ae_restrict_iff' isOpen_ball.measurableSet, ae_iff] at h1
      simpa only [not_imp] using h1
    rw [ae_iff]
    simpa only [not_imp] using hnull
  · intro K hK hKΩ
    choose rK hrK_pos hrK_sub _ hrK_int using fun x : K => hloc_ball x.1 (hKΩ x.2)
    obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => ball x (rK ⟨x, hx⟩))
      (fun x hx => isOpen_ball.mem_nhds (mem_ball_self (hrK_pos ⟨x, hx⟩)))
    have hsub : K ⊆ ⋃ x ∈ t, closedBall x.1 (rK x) := fun y hy => by
      obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (ht hy)
      exact mem_iUnion₂.mpr ⟨x, hxt, ball_subset_closedBall hyx⟩
    have hint_biUnion : IntegrableOn (fun y => (u y).toReal)
        (⋃ x ∈ t, closedBall x.1 (rK x)) volume := by
      clear ht hsub
      induction t using Finset.induction_on with
      | empty => simp [integrableOn_empty]
      | insert a s _ ih =>
        rw [Finset.set_biUnion_insert]
        exact (hrK_int a).union ih
    exact hint_biUnion.mono_set hsub

/-! ### 2. Diagonal Extraction and Sequential Arzelà–Ascoli -/

/-- Cantor diagonal extraction for a countable family of bounded real sequences. -/
private theorem exists_subseq_tendsto_of_bdd_countable {f : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (hbdd : ∀ i m, |f m i| ≤ B i) :
    ∃ (φ : ℕ → ℕ) (L : ℕ → ℝ),
      StrictMono φ ∧ ∀ i, Tendsto (fun m => f (φ m) i) atTop (𝓝 (L i)) := by
  have hstep : ∀ (i : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (τ : ℕ → ℕ) (l : ℝ),
        StrictMono τ ∧ Tendsto (fun m => f (ψ (τ m)) i) atTop (𝓝 l) := fun i ψ _ => by
    obtain ⟨l, _, τ, hτ_mono, hτ_lim⟩ :=
      (isCompact_Icc (a := -B i) (b := B i)).tendsto_subseq
        (fun m => abs_le.mp (hbdd i (ψ m)))
    exact ⟨τ, l, hτ_mono, hτ_lim⟩
  let next : ℕ → {p : (ℕ → ℕ) × ℝ // StrictMono p.1} → {p : (ℕ → ℕ) × ℝ // StrictMono p.1} :=
    fun i s =>
      let h := hstep i s.1.1 s.2
      ⟨(s.1.1 ∘ Classical.choose h, Classical.choose (Classical.choose_spec h)),
        s.2.comp (Classical.choose_spec (Classical.choose_spec h)).1⟩
  let base : {p : (ℕ → ℕ) × ℝ // StrictMono p.1} :=
    let h := hstep 0 id strictMono_id
    ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h)),
      (Classical.choose_spec (Classical.choose_spec h)).1⟩
  let seq : ℕ → {p : (ℕ → ℕ) × ℝ // StrictMono p.1} :=
    Nat.rec base (fun i prev => next (i + 1) prev)
  have hseq_lim : ∀ i, Tendsto (fun m => f ((seq i).1.1 m) i) atTop (𝓝 (seq i).1.2) := by
    intro i
    cases i with
    | zero => exact (Classical.choose_spec (Classical.choose_spec (hstep 0 id strictMono_id))).2
    | succ k =>
      exact (Classical.choose_spec (Classical.choose_spec (hstep (k + 1) (seq k).1.1 (seq k).2))).2
  have hseq_sub : ∀ i, ∃ τ : ℕ → ℕ, StrictMono τ ∧ (seq (i + 1)).1.1 = (seq i).1.1 ∘ τ := fun i =>
    ⟨Classical.choose (hstep (i + 1) (seq i).1.1 (seq i).2),
      (Classical.choose_spec (Classical.choose_spec (hstep (i + 1) (seq i).1.1 (seq i).2))).1, rfl⟩
  have hsub_le : ∀ i j, i ≤ j →
      ∃ α : ℕ → ℕ, StrictMono α ∧ (seq j).1.1 = (seq i).1.1 ∘ α := by
    intro i j hij
    induction hij with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | step _ ih =>
      obtain ⟨α, hα, heq⟩ := ih
      obtain ⟨τ, hτ, hnext⟩ := hseq_sub _
      exact ⟨α ∘ τ, hα.comp hτ, by rw [hnext, heq]; rfl⟩
  let φ : ℕ → ℕ := fun m => (seq m).1.1 m
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun m => ?_
    obtain ⟨τ, hτ, hnext⟩ := hseq_sub m
    dsimp only [φ]
    rw [hnext, Function.comp_apply]
    exact (seq m).2 (lt_of_lt_of_le (Nat.lt_succ_self m) (hτ.id_le (m + 1)))
  refine ⟨φ, fun i => (seq i).1.2, hφ_mono, fun i => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hseq_lim i) ε hε
  refine ⟨max i N, fun m hm => ?_⟩
  obtain ⟨α, hα, heq⟩ := hsub_le i m (le_of_max_le_left hm)
  dsimp only [φ]
  rw [heq, Function.comp_apply]
  exact hN (α m) ((le_of_max_le_right hm).trans (hα.id_le m))

/-- **Sequential Arzelà–Ascoli theorem**: any uniformly bounded, equicontinuous sequence of real
functions on a compact subset `K ⊆ E` admits a subsequence converging uniformly on `K` to a
continuous function. -/
theorem exists_subseq_tendstoUniformlyOn_of_equicontinuous {K : Set E} (hK : IsCompact K)
    {fSeq : ℕ → E → ℝ}
    (hbdd : ∃ M : ℝ, ∀ m, ∀ x ∈ K, |fSeq m x| ≤ M)
    (hequi : ∀ x ∈ K, ∀ ε > 0, ∃ δ > 0, ∀ m, ∀ y ∈ K, ‖y - x‖ < δ →
      |fSeq m y - fSeq m x| < ε) :
    ∃ (φ : ℕ → ℕ) (f : E → ℝ),
      StrictMono φ ∧ ContinuousOn f K ∧
      TendstoUniformlyOn (fun m => fSeq (φ m)) f atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨id, 0, strictMono_id, continuousOn_empty _, by simp [Metric.tendstoUniformlyOn_iff]⟩
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨D, hD_cnt, hD_sub, hD_cl⟩ := TopologicalSpace.exists_countable_dense_subset K
  have hD_ne : D.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp, closure_empty] at hD_cl
    obtain ⟨x₀, hx₀⟩ := hKne
    exact hD_cl hx₀
  obtain ⟨d, hd_range⟩ := hD_cnt.exists_eq_range hD_ne
  have hd_mem : ∀ i, d i ∈ K := fun i => hD_sub (hd_range ▸ mem_range_self i)
  have hd_dense : ∀ x ∈ K, ∀ δ > 0, ∃ i : ℕ, ‖d i - x‖ < δ := fun x hx δ hδ => by
    obtain ⟨y, hyD, hy_dist⟩ := Metric.mem_closure_iff.mp (hD_cl hx) δ hδ
    rw [hd_range] at hyD
    obtain ⟨i, rfl⟩ := hyD
    exact ⟨i, by rw [← dist_eq_norm, dist_comm]; exact hy_dist⟩
  obtain ⟨φ, L, hφ_mono, hφ_lim⟩ :=
    exists_subseq_tendsto_of_bdd_countable (f := fun m i => fSeq m (d i)) (B := fun _ => M)
      (fun i m => hM m (d i) (hd_mem i))
  have hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N, ∀ y ∈ K,
      |fSeq (φ m) y - fSeq (φ l) y| < ε := fun ε hε => by
    choose δx hδx_pos hδx_eq using fun x : K => hequi x.1 x.2 (ε / 5) (by positivity)
    obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => ball x (δx ⟨x, hx⟩))
      (fun x hx => isOpen_ball.mem_nhds (mem_ball_self (hδx_pos ⟨x, hx⟩)))
    choose idx hidx using fun x : K => hd_dense x.1 x.2 (δx x) (hδx_pos x)
    have hfin_cauchy : ∀ x : K, ∃ Nx : ℕ, ∀ m ≥ Nx, ∀ l ≥ Nx,
        |fSeq (φ m) (d (idx x)) - fSeq (φ l) (d (idx x))| < ε / 5 := fun x => by
      obtain ⟨Nx, hNx⟩ := Metric.tendsto_atTop.mp (hφ_lim (idx x)) (ε / 10) (by positivity)
      refine ⟨Nx, fun m hm l hl => ?_⟩
      have h1 : |fSeq (φ m) (d (idx x)) - L (idx x)| < ε / 10 := by
        simpa only [Real.dist_eq] using hNx m hm
      have h2 : |fSeq (φ l) (d (idx x)) - L (idx x)| < ε / 10 := by
        simpa only [Real.dist_eq] using hNx l hl
      calc |fSeq (φ m) (d (idx x)) - fSeq (φ l) (d (idx x))|
          = |(fSeq (φ m) (d (idx x)) - L (idx x)) - (fSeq (φ l) (d (idx x)) - L (idx x))| := by
            ring_nf
        _ ≤ |fSeq (φ m) (d (idx x)) - L (idx x)| + |fSeq (φ l) (d (idx x)) - L (idx x)| :=
            abs_sub _ _
        _ < ε / 5 := by linarith
    choose Nx hNx using hfin_cauchy
    refine ⟨t.sup Nx, fun m hm l hl y hy => ?_⟩
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (ht hy)
    have hy_dist : ‖y - x.1‖ < δx x := by simpa only [mem_ball, dist_eq_norm] using hyx
    have h1 := hδx_eq x (φ m) y hy hy_dist
    have h2 := hδx_eq x (φ m) (d (idx x)) (hd_mem (idx x)) (hidx x)
    have h3 := hNx x m ((Finset.le_sup hxt).trans hm) l ((Finset.le_sup hxt).trans hl)
    have h4 := hδx_eq x (φ l) (d (idx x)) (hd_mem (idx x)) (hidx x)
    have h5 := hδx_eq x (φ l) y hy hy_dist
    have htri : |fSeq (φ m) y - fSeq (φ l) y| ≤
        |fSeq (φ m) y - fSeq (φ m) x.1| + |fSeq (φ m) x.1 - fSeq (φ m) (d (idx x))| +
        |fSeq (φ m) (d (idx x)) - fSeq (φ l) (d (idx x))| +
        |fSeq (φ l) (d (idx x)) - fSeq (φ l) x.1| + |fSeq (φ l) x.1 - fSeq (φ l) y| := by
      have t1 := abs_sub_le (fSeq (φ m) y) (fSeq (φ m) x.1) (fSeq (φ m) (d (idx x)))
      have t2 := abs_sub_le (fSeq (φ m) y) (fSeq (φ m) (d (idx x))) (fSeq (φ l) (d (idx x)))
      have t3 := abs_sub_le (fSeq (φ m) y) (fSeq (φ l) (d (idx x))) (fSeq (φ l) x.1)
      have t4 := abs_sub_le (fSeq (φ m) y) (fSeq (φ l) x.1) (fSeq (φ l) y)
      linarith
    rw [abs_sub_comm (fSeq (φ m) x.1) (fSeq (φ m) (d (idx x))),
      abs_sub_comm (fSeq (φ l) x.1) (fSeq (φ l) y)] at htri
    linarith
  let f : E → ℝ := fun y => limUnder atTop (fun m => fSeq (φ m) y)
  have hpt : ∀ y ∈ K, Tendsto (fun m => fSeq (φ m) y) atTop (𝓝 (f y)) := fun y hy => by
    have hc : CauchySeq (fun m => fSeq (φ m) y) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy ε hε
      exact ⟨N, fun m hm l hl => by simpa only [Real.dist_eq] using hN m hm l hl y hy⟩
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
    simpa only [f, ha.limUnder_eq] using ha
  have hunif : TendstoUniformlyOn (fun m => fSeq (φ m)) f atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε / 2) (half_pos hε)
    refine eventually_atTop.mpr ⟨N, fun m hm y hy => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hle : |fSeq (φ m) y - f y| ≤ ε / 2 := by
      refine le_of_tendsto
        ((continuous_abs.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.comp
          (hpt y hy)) ?_
      refine eventually_atTop.mpr ⟨N, fun l hl => (hN m hm l hl y hy).le⟩
    linarith
  have hf_cont : ContinuousOn f K := by
    refine hunif.continuousOn ((Eventually.of_forall fun m => ?_).frequently)
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    obtain ⟨δ, hδ, hδ_eq⟩ := hequi x hx ε hε
    exact ⟨δ, hδ, fun y hy hdist => by
      simpa only [Real.dist_eq] using hδ_eq (φ m) y hy (by simpa only [dist_eq_norm] using hdist)⟩
  exact ⟨φ, f, hφ_mono, hf_cont, hunif⟩

/-! ### 4. Radon–Nikodym Continuous Approximation and Diagonal Vague Limits -/

private lemma integral_withDensity_ofReal_mul {Ω : Set E} (hΩ : MeasurableSet Ω)
    {η : Measure E} {g : E → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x) (φ : E → ℝ) :
    ∫ x in Ω, φ x ∂(η.withDensity fun y => ENNReal.ofReal (g y)) =
      ∫ x in Ω, g x * φ x ∂η := by
  rw [restrict_withDensity hΩ,
    integral_withDensity_eq_integral_toReal_smul hg_cont.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hg_nn x), smul_eq_mul]

private lemma integrable_cc_restrict_of_fin {Ω : Set E} {η : Measure E}
    (hη_fin : ∀ K : Set E, IsCompact K → K ⊆ Ω → η K < ⊤)
    (φ : C_c(E, ℝ)) (hφ : tsupport φ ⊆ Ω) :
    Integrable φ (η.restrict Ω) := by
  obtain ⟨M0, hM0⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  set C : ℝ := max M0 0
  refine ⟨φ.continuous.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hpt : ∀ x : E, ‖φ x‖ₑ ≤ (tsupport φ).indicator (fun _ => ENNReal.ofReal C) x := fun x => by
    by_cases hx : x ∈ tsupport φ
    · rw [indicator_of_mem hx, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((hM0 x).trans (le_max_left _ _))
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, eNorm_zero]
  refine ((lintegral_mono_set (subset_univ Ω)).trans (lintegral_mono hpt)).trans_lt ?_
  rw [lintegral_indicator (isClosed_tsupport _).measurableSet, setLIntegral_const,
    Measure.restrict_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hη_fin _ φ.hasCompactSupport hφ)

/-- **Continuous `[0, 1]` Radon–Nikodym approximation**: if `ν.restrict Ω ≤ νBar.restrict Ω` with
`νBar Ω < ⊤`, there exist globally continuous functions `gSeq m : E → ℝ` valued in `[0, 1]` such
that `(gSeq m) dνBar → ν` vaguely on `Ω`. -/
theorem exists_continuous_rnDeriv_approx {Ω : Set E} (hΩ : IsOpen Ω)
    {ν νBar : Measure E} (hνBar_fin : νBar Ω < ⊤) (hν_le : ν.restrict Ω ≤ νBar.restrict Ω) :
    ∃ gSeq : ℕ → E → ℝ,
      (∀ m, Continuous (gSeq m)) ∧
      (∀ m x, 0 ≤ gSeq m x ∧ gSeq m x ≤ 1) ∧
      TendstoVaguelyOn Ω (fun m => νBar.withDensity fun x => ENNReal.ofReal (gSeq m x)) ν := by
  set ν₀ : Measure E := ν.restrict Ω
  set νBar₀ : Measure E := νBar.restrict Ω
  let _ : IsFiniteMeasure νBar₀ := ⟨by rw [Measure.restrict_apply_univ]; exact hνBar_fin⟩
  let _ : IsFiniteMeasure ν₀ := ⟨lt_of_le_of_lt (hν_le univ) (measure_lt_top νBar₀ univ)⟩
  have hν_ac : ν₀ ≪ νBar₀ := Measure.absolutelyContinuous_of_le hν_le
  have hrn_le1 : ν₀.rnDeriv νBar₀ ≤ᵐ[νBar₀] 1 := Measure.rnDeriv_le_one_of_le hν_le
  let f : E → ℝ := fun x => (ν₀.rnDeriv νBar₀ x).toReal
  have hf_meas : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hf_range : ∀ᵐ x ∂νBar₀, 0 ≤ f x ∧ f x ≤ 1 := by
    filter_upwards [hrn_le1] with x hx
    exact ⟨ENNReal.toReal_nonneg,
      (ENNReal.toReal_mono ENNReal.one_ne_top hx).trans_eq ENNReal.toReal_one⟩
  have hf_int : Integrable f νBar₀ := by
    refine (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [hf_range] with x hx
    rw [Real.norm_of_nonneg hx.1]; exact hx.2
  have hex : ∀ m : ℕ, ∃ g : E → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      ∫ x, |g x - f x| ∂νBar₀ ≤ 1 / ((m : ℝ) + 1) := fun m => by
    obtain ⟨h, hh_le, _⟩ := hf_int.exists_boundedContinuous_integral_sub_le
      (ε := 1 / ((m : ℝ) + 1)) (by positivity)
    let g : E → ℝ := fun x => max 0 (min 1 (h x))
    have hg_cont : Continuous g :=
      continuous_const.max (continuous_const.min h.continuous)
    have hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hg_int : Integrable g νBar₀ :=
      (integrable_const (1 : ℝ)).mono' hg_cont.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (hg_range x).1]; exact (hg_range x).2)
    have hclamp : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → |max 0 (min 1 b) - a| ≤ |b - a| :=
      fun a b ha0 ha1 => by
      by_cases hb0 : b ≤ 0
      · have hmin : min 1 b = b := min_eq_right (hb0.trans zero_le_one)
        rw [hmin, max_eq_left hb0, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · push Not at hb0
        by_cases hb1 : 1 ≤ b
        · rw [min_eq_left hb1, max_eq_right zero_le_one,
            abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · push Not at hb1
          rw [min_eq_right hb1.le, max_eq_right hb0.le]
    refine ⟨g, hg_cont, hg_range, ?_⟩
    have hle : ∫ x, |g x - f x| ∂νBar₀ ≤ ∫ x, ‖f x - h x‖ ∂νBar₀ := by
      refine integral_mono_ae (hg_int.sub hf_int).abs
        (hf_int.sub ((integrable_const ‖h‖).mono' h.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x => h.norm_coe_le_norm x))).norm ?_
      filter_upwards [hf_range] with x hx
      rw [Real.norm_eq_abs, abs_sub_comm (f x) (h x)]
      exact hclamp (f x) (h x) hx.1 hx.2
    exact hle.trans hh_le
  choose gSeq hg_cont hg_range hg_l1 using hex
  refine ⟨gSeq, hg_cont, hg_range, ?_⟩
  rw [tendstoVaguelyOn_iff]
  intro φ _
  obtain ⟨M0, hM0⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  set C : ℝ := max M0 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hφ_le : ∀ x, |φ x| ≤ C := fun x => (hM0 x).trans (le_max_left _ _)
  have hν_eq : ∫ x in Ω, φ x ∂ν = ∫ x, f x * φ x ∂νBar₀ := by
    change ∫ x, φ x ∂ν₀ = ∫ x, f x * φ x ∂νBar₀
    rw [← Measure.withDensity_rnDeriv_eq ν₀ νBar₀ hν_ac,
      integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
        (Measure.rnDeriv_lt_top ν₀ νBar₀)]
    rfl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
    (by simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
  rw [integral_withDensity_ofReal_mul hΩ.measurableSet (hg_cont m) (fun x => (hg_range m x).1),
    hν_eq]
  change ‖(∫ x, gSeq m x * φ x ∂νBar₀) - ∫ x, f x * φ x ∂νBar₀‖ ≤ C * (1 / ((m : ℝ) + 1))
  have hint_g : Integrable (fun x => gSeq m x * φ x) νBar₀ :=
    (integrable_const C).mono' ((hg_cont m).mul φ.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_of_nonneg (hg_range m x).1, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (hg_range m x).2 (abs_nonneg _)).trans
          (by rw [one_mul]; exact hφ_le x))
  have hint_f : Integrable (fun x => f x * φ x) νBar₀ :=
    (integrable_const C).mono' (hf_meas.aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable)
      (by
        filter_upwards [hf_range] with x hx
        rw [norm_mul, Real.norm_of_nonneg hx.1, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)).trans
          (by rw [one_mul]; exact hφ_le x))
  rw [← integral_sub hint_g hint_f]
  have heq : (fun x => gSeq m x * φ x - f x * φ x) = fun x => (gSeq m x - f x) * φ x :=
    funext fun x => by ring
  rw [heq]
  have hg_int_m : Integrable (gSeq m) νBar₀ :=
    (integrable_const (1 : ℝ)).mono' (hg_cont m).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hg_range m x).1]; exact (hg_range m x).2)
  calc ‖∫ x, (gSeq m x - f x) * φ x ∂νBar₀‖
      ≤ ∫ x, ‖(gSeq m x - f x) * φ x‖ ∂νBar₀ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, C * |gSeq m x - f x| ∂νBar₀ := by
        refine integral_mono ((hint_g.sub hint_f).congr
          (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)).norm
          ((hg_int_m.sub hf_int).abs.const_mul C)
          fun x => ?_
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hφ_le x) (abs_nonneg _)
    _ = C * ∫ x, |gSeq m x - f x| ∂νBar₀ := integral_const_mul _ _
    _ ≤ C * (1 / ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left (hg_l1 m) hC_nn

/-- **Diagonal vague-limit extraction**: if `νSeq j → νBar` vaguely on `Ω`, `0 ≤ gSeq m ≤ 1` are
continuous, and `(gSeq m) dνBar → ν` vaguely on `Ω`, then there exists `StrictMono jSeq` such that
`(gSeq m) d(νSeq (jSeq m)) → ν` vaguely on `Ω`. -/
theorem exists_diagonal_tendstoVaguelyOn {Ω : Set E} (hΩ : IsOpen Ω)
    {νSeq : ℕ → Measure E} {νBar ν : Measure E}
    (hνSeq_fin : ∀ j, ∀ K : Set E, IsCompact K → K ⊆ Ω → νSeq j K < ⊤)
    (hνBar_fin : ∀ K : Set E, IsCompact K → K ⊆ Ω → νBar K < ⊤)
    (hνSeq_vague : TendstoVaguelyOn Ω νSeq νBar)
    {gSeq : ℕ → E → ℝ} (hg_cont : ∀ m, Continuous (gSeq m))
    (hg_range : ∀ m x, 0 ≤ gSeq m x ∧ gSeq m x ≤ 1)
    (hg_vague : TendstoVaguelyOn Ω
      (fun m => νBar.withDensity fun x => ENNReal.ofReal (gSeq m x)) ν) :
    ∃ jSeq : ℕ → ℕ, StrictMono jSeq ∧
      TendstoVaguelyOn Ω
        (fun m => (νSeq (jSeq m)).withDensity fun x => ENNReal.ofReal (gSeq m x)) ν := by
  classical
  rw [tendstoVaguelyOn_iff] at hνSeq_vague hg_vague
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · refine ⟨id, strictMono_id, ?_⟩
    rw [tendstoVaguelyOn_iff]; intro φ _
    simp only [Measure.restrict_empty, integral_zero_measure, tendsto_const_nhds]
  obtain ⟨c, r, hr_pos, hr_sub, hball_union⟩ :=
    exists_countable_ball_cover hΩ hΩ_ne (by norm_num : (1 : ℝ) < 2)
  let K : ℕ → Set E := fun p => ⋃ i ∈ Finset.range (p + 1), closedBall (c i) (r i)
  let K' : ℕ → Set E := fun p => ⋃ i ∈ Finset.range (p + 1), closedBall (c i) (2 * r i)
  have hK'_comp : ∀ p, IsCompact (K' p) := fun p =>
    (Finset.range (p + 1)).isCompact_biUnion fun i _ => isCompact_closedBall _ _
  have hK'_sub : ∀ p, K' p ⊆ Ω := fun p =>
    iUnion₂_subset fun i _ => hr_sub i
  have hK_sub_K' : ∀ p, K p ⊆ K' p := fun p =>
    iUnion₂_mono fun i _ => closedBall_subset_closedBall (by linarith [hr_pos i])
  -- Smooth compactly supported cutoffs `θ p : C_c(E, ℝ)` equal to `1` on `K p`, supp in `K' p`
  let θFun : ℕ → E → ℝ := fun p x =>
    1 - ∏ i ∈ Finset.range (p + 1), (1 - radBump ‖(2 * r i)⁻¹ • (x - c i)‖)
  have hθ_cont : ∀ p, Continuous (θFun p) := fun p => by
    refine continuous_const.sub ?_
    induction (Finset.range (p + 1)) using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (continuous_const.sub (((contDiff_radBump_norm (n := n)).comp
        ((contDiff_id.sub contDiff_const).const_smul (2 * r a)⁻¹)).continuous)).mul ih
  have hθ_range : ∀ p x, 0 ≤ θFun p x ∧ θFun p x ≤ 1 := fun p x => by
    have hprod_nn : 0 ≤ ∏ i ∈ Finset.range (p + 1), (1 - radBump ‖(2 * r i)⁻¹ • (x - c i)‖) :=
      Finset.prod_nonneg fun i _ => sub_nonneg.mpr (radBump_le_one _)
    have hprod_le : ∏ i ∈ Finset.range (p + 1), (1 - radBump ‖(2 * r i)⁻¹ • (x - c i)‖) ≤ 1 := by
      induction (Finset.range (p + 1)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha0 : 0 ≤ 1 - radBump ‖(2 * r a)⁻¹ • (x - c a)‖ := sub_nonneg.mpr (radBump_le_one _)
        have ha1 : 1 - radBump ‖(2 * r a)⁻¹ • (x - c a)‖ ≤ 1 := by
          linarith [radBump_nonneg ‖(2 * r a)⁻¹ • (x - c a)‖]
        have hs0 : 0 ≤ ∏ i ∈ s, (1 - radBump ‖(2 * r i)⁻¹ • (x - c i)‖) :=
          Finset.prod_nonneg fun i _ => sub_nonneg.mpr (radBump_le_one _)
        nlinarith
    exact ⟨by dsimp only [θFun]; linarith, by dsimp only [θFun]; linarith⟩
  have hθ_one : ∀ p, ∀ x ∈ K p, θFun p x = 1 := fun p x hx => by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    have hzero : 1 - radBump ‖(2 * r i)⁻¹ • (x - c i)‖ = 0 := by
      have hnorm : ‖x - c i‖ ≤ r i := by simpa only [mem_closedBall, dist_eq_norm] using hxi
      have habs : |‖(2 * r i)⁻¹ • (x - c i)‖| ≤ 1 / 2 := by
        rw [abs_of_nonneg (norm_nonneg _), norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hr_pos i])),
          inv_mul_eq_div, div_le_iff₀ (by linarith [hr_pos i])]
        linarith
      rw [radBump_eq_one_of_abs_le_half habs, sub_self]
    dsimp only [θFun]
    rw [Finset.prod_eq_zero hi hzero, sub_zero]
  have hθ_zero : ∀ p, ∀ x, x ∉ K' p → θFun p x = 0 := fun p x hx => by
    have hprod_one : ∏ i ∈ Finset.range (p + 1), (1 - radBump ‖(2 * r i)⁻¹ • (x - c i)‖) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hgt : 2 * r i < ‖x - c i‖ := by
        by_contra hle; push Not at hle
        exact hx (mem_iUnion₂.mpr ⟨i, hi, by rw [mem_closedBall, dist_eq_norm]; exact hle⟩)
      have habs : 1 ≤ |‖(2 * r i)⁻¹ • (x - c i)‖| := by
        rw [abs_of_nonneg (norm_nonneg _), norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hr_pos i])),
          inv_mul_eq_div, one_le_div (by linarith [hr_pos i])]
        exact hgt.le
      rw [radBump_eq_zero_of_one_le_abs habs, sub_zero]
    dsimp only [θFun]; rw [hprod_one, sub_self]
  have hθ_supp : ∀ p, tsupport (θFun p) ⊆ K' p := fun p =>
    closure_minimal (fun x hx => by
      by_contra hnot; exact hx (hθ_zero p x hnot)) (hK'_comp p).isClosed
  have hθ_hasComp : ∀ p, HasCompactSupport (θFun p) := fun p =>
    HasCompactSupport.of_support_subset_isCompact (hK'_comp p) fun x hx => by
      by_contra hnot; exact hx (hθ_zero p x hnot)
  let θCC : ℕ → C_c(E, ℝ) := fun p => ⟨⟨θFun p, hθ_cont p⟩, hθ_hasComp p⟩
  -- Countable dense family `Φ p q : C_c(E, ℝ)` approximating every `φ` with `tsupport φ ⊆ K p`
  have hex_dense : ∀ p : ℕ, ∃ Φp : ℕ → C_c(E, ℝ),
      (∀ q, tsupport (Φp q) ⊆ K' p) ∧
      ∀ (φ : C_c(E, ℝ)), tsupport φ ⊆ K p → ∀ ε > 0, ∃ q : ℕ,
        ∀ x : E, |φ x - Φp q x| ≤ ε * θFun p x := fun p => by
    let _ : CompactSpace (K' p) := isCompact_iff_compactSpace.mp (hK'_comp p)
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(K' p, ℝ)
    have hD_ne : D.Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      rw [hemp, dense_iff_closure_eq, closure_empty] at hD_dense
      have : (0 : C(K' p, ℝ)) ∈ (∅ : Set C(K' p, ℝ)) := hD_dense ▸ mem_univ _
      exact this
    obtain ⟨ξ, hξ_range⟩ := hD_cnt.exists_eq_range hD_ne
    choose ξExt hξExt using fun q => (ξ q).exists_restrict_eq (hK'_comp p).isClosed
    let Φp : ℕ → C_c(E, ℝ) := fun q =>
      ⟨⟨fun x => θFun p x * ξExt q x, (hθ_cont p).mul (ξExt q).continuous⟩,
        (hθ_hasComp p).mul_right⟩
    refine ⟨Φp, fun q => (tsupport_mul_subset_left (f := θFun p) (g := ξExt q)).trans (hθ_supp p),
      fun φ hφ ε hε => ?_⟩
    let φR : C(K' p, ℝ) := φ.toContinuousMap.restrict (K' p)
    obtain ⟨fD, hfD_dist, hfD_mem⟩ :=
      hD_dense.inter_open_nonempty (ball φR ε) isOpen_ball ⟨φR, mem_ball_self hε⟩
    rw [hξ_range] at hfD_mem
    obtain ⟨q, rfl⟩ := hfD_mem
    refine ⟨q, fun x => ?_⟩
    by_cases hx : x ∈ K' p
    · have hφ_mul : φ x = θFun p x * φ x := by
        by_cases hxK : x ∈ K p
        · rw [hθ_one p x hxK, one_mul]
        · have hzero : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxK (hφ h)
          rw [hzero, mul_zero]
      have hξ_eq : ξExt q x = ξ q ⟨x, hx⟩ := by
        have h := congrFun (congrArg DFunLike.coe (hξExt q)) ⟨x, hx⟩
        exact h
      have hdist_pt : |ξ q ⟨x, hx⟩ - φ x| < ε := by
        have h1 : dist (ξ q ⟨x, hx⟩) (φR ⟨x, hx⟩) ≤ dist (ξ q) φR :=
          ContinuousMap.dist_apply_le_dist (⟨x, hx⟩ : K' p)
        have h2 : dist (ξ q) φR < ε := hfD_dist
        change |ξ q ⟨x, hx⟩ - φR ⟨x, hx⟩| < ε
        simpa only [Real.dist_eq] using h1.trans_lt h2
      change |φ x - θFun p x * ξExt q x| ≤ ε * θFun p x
      rw [hφ_mul, ← mul_sub, abs_mul, abs_of_nonneg (hθ_range p x).1, hξ_eq, abs_sub_comm,
        mul_comm]
      exact mul_le_mul_of_nonneg_right hdist_pt.le (hθ_range p x).1
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hK_sub_K' p (hφ h))
      change |φ x - θFun p x * ξExt q x| ≤ ε * θFun p x
      rw [hφ0, hθ_zero p x hx, zero_mul, sub_zero, abs_zero, mul_zero]
  choose Φ hΦ_supp hΦ_app using hex_dense
  -- Recursively choose `StrictMono jSeq` matching finitely many test functions at each step `m`
  have hex_j : ∀ (m prev : ℕ), ∃ j : ℕ, prev < j ∧
      (∀ p ≤ m, |∫ x in Ω, θCC p x ∂(νSeq j) - ∫ x in Ω, θCC p x ∂νBar| < 1) ∧
      (∀ p ≤ m, ∀ q ≤ m,
        |∫ x in Ω, gSeq m x * Φ p q x ∂(νSeq j) - ∫ x in Ω, gSeq m x * Φ p q x ∂νBar| <
          1 / ((m : ℝ) + 1)) := fun m prev => by
    have h1 : ∀ p ∈ Finset.range (m + 1), ∀ᶠ j in atTop,
        |∫ x in Ω, θCC p x ∂(νSeq j) - ∫ x in Ω, θCC p x ∂νBar| < 1 := fun p _ => by
      have ht := Metric.tendsto_atTop.mp
        (hνSeq_vague (θCC p) ((hθ_supp p).trans (hK'_sub p))) 1
        zero_lt_one
      obtain ⟨J, hJ⟩ := ht
      exact eventually_atTop.mpr ⟨J, fun j hj => by simpa only [Real.dist_eq] using hJ j hj⟩
    have h2 : ∀ pq ∈ (Finset.range (m + 1)) ×ˢ (Finset.range (m + 1)), ∀ᶠ j in atTop,
        |∫ x in Ω, gSeq m x * Φ pq.1 pq.2 x ∂(νSeq j) -
          ∫ x in Ω, gSeq m x * Φ pq.1 pq.2 x ∂νBar| < 1 / ((m : ℝ) + 1) := fun pq _ => by
      let ψ : C_c(E, ℝ) := ⟨⟨fun x => gSeq m x * Φ pq.1 pq.2 x,
        (hg_cont m).mul (Φ pq.1 pq.2).continuous⟩, (Φ pq.1 pq.2).hasCompactSupport.mul_left⟩
      have hψ_supp : tsupport ψ ⊆ Ω :=
        (tsupport_mul_subset_right (f := gSeq m) (g := Φ pq.1 pq.2)).trans
          ((hΦ_supp pq.1 pq.2).trans (hK'_sub pq.1))
      have ht := Metric.tendsto_atTop.mp (hνSeq_vague ψ hψ_supp)
        (1 / ((m : ℝ) + 1)) (by positivity)
      obtain ⟨J, hJ⟩ := ht
      exact eventually_atTop.mpr ⟨J, fun j hj => by
        change |∫ x in Ω, ψ x ∂(νSeq j) - ∫ x in Ω, ψ x ∂νBar| < 1 / ((m : ℝ) + 1)
        simpa only [Real.dist_eq] using hJ j hj⟩
    have h1_all : ∀ᶠ j in atTop, ∀ p ∈ Finset.range (m + 1),
        |∫ x in Ω, θCC p x ∂(νSeq j) - ∫ x in Ω, θCC p x ∂νBar| < 1 :=
      (Filter.eventually_all_finset _).mpr h1
    have h2_all : ∀ᶠ j in atTop, ∀ pq ∈ (Finset.range (m + 1)) ×ˢ (Finset.range (m + 1)),
        |∫ x in Ω, gSeq m x * Φ pq.1 pq.2 x ∂(νSeq j) -
          ∫ x in Ω, gSeq m x * Φ pq.1 pq.2 x ∂νBar| < 1 / ((m : ℝ) + 1) :=
      (Filter.eventually_all_finset _).mpr h2
    have hall := (h1_all.and h2_all).and
      (eventually_atTop.mpr ⟨prev + 1, fun j hj => hj⟩)
    obtain ⟨j, ⟨hj1, hj2⟩, hjgt⟩ := hall.exists
    exact ⟨j, hjgt,
      fun p hp => hj1 p (Finset.mem_range.mpr (Nat.lt_succ_of_le hp)),
      fun p hp q hq => hj2 (p, q) (Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp),
         Finset.mem_range.mpr (Nat.lt_succ_of_le hq)⟩)⟩
  let jSeq : ℕ → ℕ := Nat.rec (Classical.choose (hex_j 0 0))
    (fun m prev => Classical.choose (hex_j (m + 1) prev))
  have hjSeq_mono : StrictMono jSeq := strictMono_nat_of_lt_succ fun m =>
    (Classical.choose_spec (hex_j (m + 1) (jSeq m))).1
  have hjSeq_θ : ∀ m, ∀ p ≤ m,
      |∫ x in Ω, θCC p x ∂(νSeq (jSeq m)) - ∫ x in Ω, θCC p x ∂νBar| < 1 := fun m p hp => by
    cases m with
    | zero => exact (Classical.choose_spec (hex_j 0 0)).2.1 p hp
    | succ k => exact (Classical.choose_spec (hex_j (k + 1) (jSeq k))).2.1 p hp
  have hjSeq_Φ : ∀ m, ∀ p ≤ m, ∀ q ≤ m,
      |∫ x in Ω, gSeq m x * Φ p q x ∂(νSeq (jSeq m)) -
        ∫ x in Ω, gSeq m x * Φ p q x ∂νBar| < 1 / ((m : ℝ) + 1) := fun m p hp q hq => by
    cases m with
    | zero => exact (Classical.choose_spec (hex_j 0 0)).2.2 p hp q hq
    | succ k => exact (Classical.choose_spec (hex_j (k + 1) (jSeq k))).2.2 p hp q hq
  refine ⟨jSeq, hjSeq_mono, ?_⟩
  rw [tendstoVaguelyOn_iff]
  intro φ hφ
  rw [Metric.tendsto_atTop]
  intro η hη
  -- Cover `tsupport φ` by finitely many `ball (c i) (r i)` to find `p` with `tsupport φ ⊆ K p`
  obtain ⟨t, ht⟩ := φ.hasCompactSupport.elim_finite_subcover (fun i => ball (c i) (r i))
    (fun _ => isOpen_ball) (by rw [hball_union]; exact hφ)
  set p : ℕ := t.sup id
  have hφ_sub_K : tsupport φ ⊆ K p := fun x hx => by
    obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.mp (ht hx)
    have hip : i ≤ p := Finset.le_sup (f := id) hit
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hip),
      ball_subset_closedBall hxi⟩
  set Mp : ℝ := (∫ x in Ω, θCC p x ∂νBar) + 1
  have hθ_int_nn : 0 ≤ ∫ x in Ω, θCC p x ∂νBar :=
    setIntegral_nonneg hΩ.measurableSet fun x _ => (hθ_range p x).1
  have hMp_pos : 0 < Mp := by dsimp only [Mp]; linarith
  set ε : ℝ := η / (8 * Mp)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨q, hq⟩ := hΦ_app p φ hφ_sub_K ε hε_pos
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp (hg_vague φ hφ) (η / 4) (by positivity)
  obtain ⟨N2, hN2⟩ := exists_nat_one_div_lt (show (0 : ℝ) < η / 4 by positivity)
  refine ⟨max (max p q) (max N1 N2), fun m hm => ?_⟩
  have hpm : p ≤ m := (le_max_left p q).trans ((le_max_left _ _).trans hm)
  have hqm : q ≤ m := (le_max_right p q).trans ((le_max_left _ _).trans hm)
  have hN1m : N1 ≤ m := (le_max_left N1 N2).trans ((le_max_right _ _).trans hm)
  have hN2m : N2 ≤ m := (le_max_right N1 N2).trans ((le_max_right _ _).trans hm)
  rw [Real.dist_eq, integral_withDensity_ofReal_mul hΩ.measurableSet (hg_cont m)
    (fun x => (hg_range m x).1)]
  have hdiff_bound : ∀ (μ : Measure E),
      (∀ L : Set E, IsCompact L → L ⊆ Ω → μ L < ⊤) →
      |∫ x in Ω, gSeq m x * φ x ∂μ - ∫ x in Ω, gSeq m x * Φ p q x ∂μ| ≤
        ε * ∫ x in Ω, θCC p x ∂μ := fun μ hμ_fin => by
    have hint1 : Integrable (fun x => gSeq m x * φ x) (μ.restrict Ω) := by
      let ψ1 : C_c(E, ℝ) := ⟨⟨fun x => gSeq m x * φ x, (hg_cont m).mul φ.continuous⟩,
        φ.hasCompactSupport.mul_left⟩
      exact integrable_cc_restrict_of_fin hμ_fin ψ1
        ((tsupport_mul_subset_right (f := gSeq m) (g := φ)).trans hφ)
    have hint2 : Integrable (fun x => gSeq m x * Φ p q x) (μ.restrict Ω) := by
      let ψ2 : C_c(E, ℝ) := ⟨⟨fun x => gSeq m x * Φ p q x, (hg_cont m).mul (Φ p q).continuous⟩,
        (Φ p q).hasCompactSupport.mul_left⟩
      exact integrable_cc_restrict_of_fin hμ_fin ψ2
        ((tsupport_mul_subset_right (f := gSeq m) (g := Φ p q)).trans
          ((hΦ_supp p q).trans (hK'_sub p)))
    have hint_θ : Integrable (fun x => θCC p x) (μ.restrict Ω) :=
      integrable_cc_restrict_of_fin hμ_fin (θCC p) ((hθ_supp p).trans (hK'_sub p))
    rw [← integral_sub hint1 hint2]
    have heq : (fun x => gSeq m x * φ x - gSeq m x * Φ p q x) =
        fun x => gSeq m x * (φ x - Φ p q x) := funext fun x => by ring
    rw [heq]
    calc |∫ x in Ω, gSeq m x * (φ x - Φ p q x) ∂μ|
        ≤ ∫ x in Ω, ‖gSeq m x * (φ x - Φ p q x)‖ ∂μ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ω, ε * θCC p x ∂μ := by
          refine integral_mono ((hint1.sub hint2).congr
            (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)).norm
            (hint_θ.const_mul ε) fun x => ?_
          rw [norm_mul, Real.norm_of_nonneg (hg_range m x).1, Real.norm_eq_abs]
          calc gSeq m x * |φ x - Φ p q x| ≤ 1 * |φ x - Φ p q x| :=
                mul_le_mul_of_nonneg_right (hg_range m x).2 (abs_nonneg _)
            _ = |φ x - Φ p q x| := one_mul _
            _ ≤ ε * θCC p x := hq x
      _ = ε * ∫ x in Ω, θCC p x ∂μ := integral_const_mul _ _
  have ht1 : |∫ x in Ω, gSeq m x * φ x ∂(νSeq (jSeq m)) -
      ∫ x in Ω, gSeq m x * Φ p q x ∂(νSeq (jSeq m))| ≤ η / 8 := by
    have hθ_le : ∫ x in Ω, θCC p x ∂(νSeq (jSeq m)) ≤ Mp := by
      have h1 := (abs_lt.mp (hjSeq_θ m p hpm)).2
      dsimp only [Mp]; linarith
    calc |∫ x in Ω, gSeq m x * φ x ∂(νSeq (jSeq m)) -
            ∫ x in Ω, gSeq m x * Φ p q x ∂(νSeq (jSeq m))|
        ≤ ε * ∫ x in Ω, θCC p x ∂(νSeq (jSeq m)) := hdiff_bound (νSeq (jSeq m)) (hνSeq_fin (jSeq m))
      _ ≤ ε * Mp := mul_le_mul_of_nonneg_left hθ_le hε_pos.le
      _ = η / 8 := by dsimp only [ε]; field_simp [hMp_pos.ne']
  have ht2 : |∫ x in Ω, gSeq m x * Φ p q x ∂(νSeq (jSeq m)) -
      ∫ x in Ω, gSeq m x * Φ p q x ∂νBar| < η / 4 := by
    have h1 := hjSeq_Φ m p hpm q hqm
    have h2 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N2 : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr hN2m])
    linarith
  have ht3 : |∫ x in Ω, gSeq m x * Φ p q x ∂νBar - ∫ x in Ω, gSeq m x * φ x ∂νBar| ≤ η / 8 := by
    rw [abs_sub_comm]
    calc |∫ x in Ω, gSeq m x * φ x ∂νBar - ∫ x in Ω, gSeq m x * Φ p q x ∂νBar|
        ≤ ε * ∫ x in Ω, θCC p x ∂νBar := hdiff_bound νBar hνBar_fin
      _ ≤ ε * Mp := mul_le_mul_of_nonneg_left (by dsimp only [Mp]; linarith) hε_pos.le
      _ = η / 8 := by dsimp only [ε]; field_simp [hMp_pos.ne']
  have ht4 : |∫ x in Ω, gSeq m x * φ x ∂νBar - ∫ x in Ω, φ x ∂ν| < η / 4 := by
    have h1 := hN1 m hN1m
    rw [Real.dist_eq, integral_withDensity_ofReal_mul hΩ.measurableSet (hg_cont m)
      (fun x => (hg_range m x).1)] at h1
    exact h1
  have htri : |∫ x in Ω, gSeq m x * φ x ∂(νSeq (jSeq m)) - ∫ x in Ω, φ x ∂ν| ≤
      |∫ x in Ω, gSeq m x * φ x ∂(νSeq (jSeq m)) - ∫ x in Ω, gSeq m x * Φ p q x ∂(νSeq (jSeq m))| +
      |∫ x in Ω, gSeq m x * Φ p q x ∂(νSeq (jSeq m)) - ∫ x in Ω, gSeq m x * Φ p q x ∂νBar| +
      |∫ x in Ω, gSeq m x * Φ p q x ∂νBar - ∫ x in Ω, gSeq m x * φ x ∂νBar| +
      |∫ x in Ω, gSeq m x * φ x ∂νBar - ∫ x in Ω, φ x ∂ν| := by
    have s1 := abs_sub_le (∫ x in Ω, gSeq m x * φ x ∂(νSeq (jSeq m)))
      (∫ x in Ω, gSeq m x * Φ p q x ∂(νSeq (jSeq m)))
      (∫ x in Ω, gSeq m x * Φ p q x ∂νBar)
    have s2 := abs_sub_le (∫ x in Ω, gSeq m x * φ x ∂(νSeq (jSeq m)))
      (∫ x in Ω, gSeq m x * Φ p q x ∂νBar)
      (∫ x in Ω, gSeq m x * φ x ∂νBar)
    have s3 := abs_sub_le (∫ x in Ω, gSeq m x * φ x ∂(νSeq (jSeq m)))
      (∫ x in Ω, gSeq m x * φ x ∂νBar)
      (∫ x in Ω, φ x ∂ν)
    linarith
  linarith


end KHessianVague

end TauCeti.PDE
