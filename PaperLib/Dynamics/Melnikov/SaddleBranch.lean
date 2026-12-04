module

public import Mathlib.Analysis.ODE.Basic
public import TauCeti.Analysis.ODE.GlobalSolution
public import TauCeti.Analysis.ODE.LyapunovPerron.Local
public import PaperLib.Dynamics.Melnikov.SaddleDichotomy

import TauCeti.Analysis.ODE.Gronwall.TwoSided
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Perturbed Stable and Unstable Branches at a Planar Hyperbolic Saddle

This module builds the global-vector-field perturbed stable and unstable branch theorems
(`Dynamics.exists_perturbedStableBranch`, `Dynamics.exists_perturbedUnstableBranch`) for planar
second-order systems `z' = y, y' = f z + h c ε (z, y)` from the linear dichotomy, decay, Grönwall,
and transverse crossing machinery in `PaperLib.Dynamics.Melnikov.SaddleDichotomy`.

## Main declarations

* `Dynamics.exists_perturbedStableBranch`: existence, transverse Poincaré section crossing, uniform
  `ω / 2` exponential decay, `O(ε)` homoclinic approximation, `O(ε |c' - c''|)` parameter-Lipschitz
  continuity, and tube-uniqueness for perturbed forward stable branches.
* `Dynamics.exists_perturbedUnstableBranch`: time-reversal counterpart for perturbed backward
  unstable branches.

## References

* C. Chicone, *Ordinary Differential Equations with Applications*, 2nd ed., Springer, 2006, Ch. 4.
* J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Springer, 1983, §4.5.
-/

@[expose] public section

open Filter MeasureTheory Metric NormedSpace Set Topology
open scoped NNReal

namespace Dynamics

/-! ### Full Perturbed Stable and Unstable Branch Theorems -/

section PerturbedBranches

private theorem exists_local_saddle_radius {f : ℝ → ℝ} {z_star ω : ℝ}
    (hω : 0 < ω) (hf_deriv : HasStrictDerivAt f (ω ^ 2) z_star) :
    ∃ ε₀_lip : ℝ≥0, ∃ r : ℝ, 0 < ε₀_lip ∧ 0 < r ∧
      2 * (saddleDichotomyConst ω : ℝ) * (((2 * ε₀_lip : ℝ≥0) : ℝ) * 2) ≤
        ω / (4 * ((saddleDichotomyConst ω : ℝ) + 1)) ∧
      ((2 * ε₀_lip : ℝ≥0) : ℝ) * (max 1 ω) ^ 2 ≤ ω ^ 2 / 8 ∧
      LipschitzOnWith ε₀_lip (fun w : ℝ × ℝ ↦ ((0 : ℝ), f (z_star + w.1) - ω ^ 2 * w.1))
        (closedBall 0 r) := by
  let K : ℝ≥0 := saddleDichotomyConst ω
  let α : ℝ≥0 := Real.toNNReal ω
  have hαpos : 0 < α := Real.toNNReal_pos.2 hω
  let Mω : ℝ≥0 := Real.toNNReal (max 1 ω)
  have hMω : 0 < Mω := Real.toNNReal_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_left 1 ω))
  let ε₀_lip : ℝ≥0 := min (α / (32 * (K + 1) * (K + 1))) (α ^ 2 / (32 * Mω ^ 2))
  have hε₀_pos : 0 < ε₀_lip := lt_min (div_pos hαpos (by positivity))
    (div_pos (pow_pos hαpos 2) (by positivity))
  let N₀ : (ℝ × ℝ) → (ℝ × ℝ) := fun w ↦ (0, f (z_star + w.1) - ω ^ 2 * w.1)
  have hN₀_strict : HasStrictFDerivAt N₀ (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 := by
    have hadd : HasStrictDerivAt (fun u : ℝ ↦ z_star + u) 1 0 := by
      simpa using (hasStrictDerivAt_id 0).const_add z_star
    have hf0 : HasStrictDerivAt f (ω ^ 2) (z_star + 0) := by rwa [add_zero]
    have h1 : HasStrictDerivAt (fun u : ℝ ↦ f (z_star + u)) (ω ^ 2) 0 := by
      simpa [Function.comp_def] using hf0.comp 0 hadd
    have h2 : HasStrictDerivAt (fun u : ℝ ↦ f (z_star + u) - ω ^ 2 * u) 0 0 := by
      convert h1.sub (by simpa using (hasStrictDerivAt_id 0).const_mul (ω ^ 2)) using 1; ring
    simpa [N₀] using (ContinuousLinearMap.inr ℝ ℝ ℝ).hasStrictFDerivAt.comp 0
      (h2.hasStrictFDerivAt.comp 0 (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt)
  obtain ⟨s_nbhd, hs_nbhd, hN₀_lip_nbhd⟩ :=
    hN₀_strict.exists_lipschitzOnWith_of_nnNorm_lt ε₀_lip (by rw [nnNorm_zero]; exact hε₀_pos)
  obtain ⟨r₁, hr₁, hr₁s⟩ := Metric.mem_nhds_iff.1 hs_nbhd
  refine ⟨ε₀_lip, r₁ / 2, hε₀_pos, by positivity, ?_, ?_,
    hN₀_lip_nbhd.mono ((closedBall_subset_ball (by linarith)).trans hr₁s)⟩
  · have hle : (ε₀_lip : ℝ) ≤ ω / (32 * ((K : ℝ) + 1) * ((K : ℝ) + 1)) := by
      have hmin' : (ε₀_lip : ℝ) ≤ ((α / (32 * (K + 1) * (K + 1)) : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.2 (min_le_left _ _)
      push_cast [α] at hmin'; rwa [Real.coe_toNNReal ω hω.le] at hmin'
    rw [show 2 * (K : ℝ) * (((2 * ε₀_lip : ℝ≥0) : ℝ) * 2) = 8 * (K : ℝ) * (ε₀_lip : ℝ) by
      push_cast; ring]
    calc 8 * (K : ℝ) * (ε₀_lip : ℝ)
        ≤ 8 * (K : ℝ) * (ω / (32 * ((K : ℝ) + 1) * ((K : ℝ) + 1))) := by gcongr
      _ = (K : ℝ) / ((K : ℝ) + 1) * (ω / (4 * ((K : ℝ) + 1))) := by field_simp; ring
      _ ≤ 1 * (ω / (4 * ((K : ℝ) + 1))) := by
          gcongr; rw [div_le_one (by positivity)]; linarith [pos_saddleDichotomyConst ω]
      _ = ω / (4 * ((K : ℝ) + 1)) := one_mul _
  · have hmax1 : (0 : ℝ) < max 1 ω := lt_of_lt_of_le zero_lt_one (le_max_left 1 ω)
    have hle : (ε₀_lip : ℝ) ≤ ω ^ 2 / (32 * (max 1 ω) ^ 2) := by
      have hmin' : (ε₀_lip : ℝ) ≤ ((α ^ 2 / (32 * Mω ^ 2) : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.2 (min_le_right _ _)
      push_cast [α, Mω] at hmin'
      rwa [Real.coe_toNNReal ω hω.le, Real.coe_toNNReal (max 1 ω) hmax1.le] at hmin'
    rw [show ((2 * ε₀_lip : ℝ≥0) : ℝ) * (max 1 ω) ^ 2 = 2 * (ε₀_lip : ℝ) * (max 1 ω) ^ 2 by
      push_cast; ring]
    calc 2 * (ε₀_lip : ℝ) * (max 1 ω) ^ 2
        ≤ 2 * (ω ^ 2 / (32 * (max 1 ω) ^ 2)) * (max 1 ω) ^ 2 := by gcongr
      _ = ω ^ 2 / 16 := by field_simp; ring
      _ ≤ ω ^ 2 / 8 := by linarith [sq_nonneg ω]

private theorem exists_transverse_margin_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : E →L[ℝ] ℝ) {V₀ : E → E} {Γ : ℝ → E} (hV₀ : Continuous V₀) (hΓ : Continuous Γ)
    (htrans : ℓ (V₀ (Γ 0)) ≠ 0) :
    ∃ δ > 0, δ ≤ 1 ∧
      ((∀ t ∈ Icc (-δ) δ, (3 / 4) * |ℓ (V₀ (Γ 0))| ≤ ℓ (V₀ (Γ t))) ∨
        (∀ t ∈ Icc (-δ) δ, ℓ (V₀ (Γ t)) ≤ -((3 / 4) * |ℓ (V₀ (Γ 0))|))) := by
  let φ : ℝ → ℝ := fun t ↦ ℓ (V₀ (Γ t))
  have hm0 : 0 < |φ 0| := abs_pos.2 htrans
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.1
    (ℓ.continuous.comp (hV₀.comp hΓ)).continuousAt (|φ 0| / 4) (by positivity)
  let δ := min 1 (δ₀ / 2)
  refine ⟨δ, lt_min zero_lt_one (half_pos hδ₀), min_le_left _ _, ?_⟩
  have hclose : ∀ t ∈ Icc (-δ) δ, |φ t - φ 0| < |φ 0| / 4 := fun t ht ↦ hball (by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1, min_le_right 1 (δ₀ / 2)],
      by linarith [ht.2, min_le_right 1 (δ₀ / 2)]⟩)
  rcases lt_or_gt_of_ne htrans with hneg | hpos
  · exact Or.inr fun t ht ↦ by linarith [(abs_lt.1 (hclose t ht)).2, abs_of_neg hneg]
  · exact Or.inl fun t ht ↦ by linarith [(abs_lt.1 (hclose t ht)).1, abs_of_pos hpos]

private theorem exists_lipschitzOn_Ici_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V₀ : E → E} {Γ : ℝ → E} {p : E} (hV₀ : Continuous V₀)
    (hΓ_sol : ∀ t : ℝ, HasDerivAt Γ (V₀ (Γ t)) t) (hΓ_tend : Tendsto Γ atTop (𝓝 p)) (a : ℝ) :
    ∃ M_Γ ≥ 0, (∀ t ≥ a, ‖V₀ (Γ t)‖ ≤ M_Γ) ∧
      (∀ s ≥ a, ∀ t ≥ a, ‖Γ s - Γ t‖ ≤ M_Γ * |s - t|) := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (((hV₀.tendsto p).comp hΓ_tend).norm.eventually
    (gt_mem_nhds (lt_add_one ‖V₀ p‖)))
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.image_of_continuousOn
    ((hV₀.comp (continuous_iff_continuousAt.2 fun t ↦ (hΓ_sol t).continuousAt)).continuousOn :
      ContinuousOn _ (Icc a (max a T₀)))).isBounded.exists_norm_le
  let M_Γ : ℝ := max 0 (max M₁ (‖V₀ p‖ + 1))
  have hbd : ∀ t ≥ a, ‖V₀ (Γ t)‖ ≤ M_Γ := fun t ht ↦ by
    rcases le_total t (max a T₀) with htb | hbt
    · exact (hM₁ _ ⟨t, ⟨ht, htb⟩, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hT₀ t ((le_max_right a T₀).trans hbt)).le.trans
        ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨M_Γ, le_max_left _ _, hbd, fun s hs t ht ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using (convex_Ici a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hΓ_sol u).hasDerivWithinAt) hbd ht hs

private theorem eqOn_globalSolution_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} {L : ℝ≥0} (hV : LipschitzWith L V) {x : E} {y : ℝ → E}
    (hy0 : y 0 = x) (hy : IsIntegralCurveOn y (fun _ z ↦ V z) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    y t = ODE.globalSolution V hV x t := by
  let γ := ODE.globalSolution V hV x
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
    (f := fun u ↦ y u - γ u) (f' := fun u ↦ V (y u) - V (γ u))
    (a := 0) (b := t) (t₀ := 0) (δ := 0) (K := L) (ε := 0) ⟨le_rfl, ht⟩
    (fun s hs ↦ ((hy s hs.1).mono Icc_subset_Ici_self).sub
      (ODE.hasDerivAt_globalSolution V hV x s).hasDerivWithinAt)
    (by simp [γ, hy0]) (fun s _ ↦ by
      simpa [dist_eq_norm, add_zero] using hV.dist_le_mul (y s) (γ s)) t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0, zero_mul, norm_le_zero_iff, sub_eq_zero] at hgr; exact hgr

private theorem eqOn_globalSolution_of_mem_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {V : E → E} {L : ℝ≥0} (hV : LipschitzWith L V)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {x : E} {y : ℝ → E} (hyt₀ : y t₀ = x)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (V (y t)) t) {t : ℝ} (ht : t ∈ Icc a b) :
    y t = ODE.globalSolution V hV x (t - t₀) := by
  let γ : ℝ → E := fun u ↦ ODE.globalSolution V hV x (u - t₀)
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
    (f := fun u ↦ y u - γ u) (f' := fun u ↦ V (y u) - V (γ u))
    (a := a) (b := b) (t₀ := t₀) (δ := 0) (K := L) (ε := 0) ht₀
    (fun s hs ↦ ((hy s hs).sub (by simpa [γ] using
      (ODE.hasDerivAt_globalSolution V hV x (s - t₀)).comp_sub_const s t₀)).hasDerivWithinAt)
    (by simp [γ, hyt₀]) (fun s _ ↦ by
      simpa [dist_eq_norm, add_zero] using hV.dist_le_mul (y s) (γ s)) t ht
  rw [gronwallBound_ε0, zero_mul, norm_le_zero_iff, sub_eq_zero] at hgr; exact hgr

private theorem exists_stable_matching_time
    {f : ℝ → ℝ} {L_f : ℝ≥0} (hf_lip : LipschitzWith L_f f)
    {z_star ω : ℝ} (hz_eq : f z_star = 0) (hω : 0 < ω)
    {ε₀_lip : ℝ≥0} {r : ℝ} (hr : 0 < r)
    (hN₀_lip : LipschitzOnWith ε₀_lip
      (fun w : ℝ × ℝ ↦ ((0 : ℝ), f (z_star + w.1) - ω ^ 2 * w.1)) (closedBall 0 r))
    (hsmall_eps0 : 2 * saddleDichotomyConst ω * (ε₀_lip * 2) < Real.toNNReal ω)
    {Γ : ℝ → ℝ × ℝ}
    (hΓ_sol : ∀ t : ℝ, HasDerivAt Γ (planarSecondOrderField f (Γ t)) t)
    (hΓ_tend : Tendsto Γ atTop (𝓝 (z_star, 0)))
    (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) (hΓ_trans : ℓ (planarSecondOrderField f (Γ 0)) ≠ 0) :
    ∃ T : ℝ, 1 ≤ T ∧
      (∀ t ≥ T, ‖Γ t - (z_star, 0)‖ ≤ (r / (4 * saddleDichotomyConst ω)) / 4) ∧
      (∀ t ≥ T, ‖saddleStableProj ω (Γ t - (z_star, 0))‖ ≤
        (r / (4 * saddleDichotomyConst ω)) / 4) ∧
      saddleCoord ω (Γ T - (z_star, 0)) ≠ 0 ∧
      (∀ s ≥ 0, Γ (T + s) - (z_star, 0) =
        ContinuousLinearMap.lyapunovPerronSolution (saddleLinearCLM (ω ^ 2)) (saddleStableProj ω)
          ((fun w : ℝ × ℝ ↦ ((0 : ℝ), f (z_star + w.1) - ω ^ 2 * w.1)) ∘
            TauCeti.radialRetraction r)
          (fun _s hs v ↦ norm_exp_saddleLinearCLM_stable_le hω hs v)
          (fun _s hs v ↦ norm_exp_saddleLinearCLM_unstable_le hω hs v)
          (Real.toNNReal_pos.2 hω) (hN₀_lip.comp_radialRetraction hr.le) hsmall_eps0
          (saddleStableProj ω (Γ T - (z_star, 0))) s.toNNReal) := by
  let p : ℝ × ℝ := (z_star, 0)
  let V₀ := planarSecondOrderField f
  have hV₀_lip := lipschitzWith_planarSecondOrderField hf_lip
  let P := saddleStableProj ω
  let ρ : ℝ := r / (4 * saddleDichotomyConst ω)
  have hρ : 0 < ρ := by have := pos_saddleDichotomyConst ω; positivity
  have hρ_le_r2 : ρ ≤ r / 2 := by
    dsimp [ρ]; rw [div_le_div_iff₀ (by have := pos_saddleDichotomyConst ω; positivity) zero_lt_two]
    nlinarith [half_le_saddleDichotomyConst ω]
  have hΓ_diff_p : Tendsto (fun t ↦ Γ t - p) atTop (𝓝 0) := by simpa [p] using hΓ_tend.sub_const p
  have hP_tend : Tendsto (fun t ↦ P (Γ t - p)) atTop (𝓝 0) := by
    have h0 := P.continuous.tendsto 0; rw [map_zero] at h0; exact h0.comp hΓ_diff_p
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hΓ_diff_p.norm.eventually (gt_mem_nhds
    (by simpa only [norm_zero] using (by positivity : 0 < ρ / 4))))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (hP_tend.norm.eventually (gt_mem_nhds
    (by simpa only [norm_zero] using (by positivity : 0 < ρ / 4))))
  let T : ℝ := max 1 (max T₁ T₂)
  have hΓ_small : ∀ t ≥ T, ‖Γ t - p‖ ≤ ρ / 4 := fun t ht ↦
    (hT₁ t ((le_max_left T₁ T₂).trans ((le_max_right 1 _).trans ht))).le
  have hPΓ_small : ∀ t ≥ T, ‖P (Γ t - p)‖ ≤ ρ / 4 := fun t ht ↦
    (hT₂ t ((le_max_right T₁ T₂).trans ((le_max_right 1 _).trans ht))).le
  have hΓ0_ne_p : Γ 0 ≠ p := fun heq ↦ by
    have hV0p : V₀ p = 0 := by simp [V₀, p, hz_eq]
    change ℓ (V₀ (Γ 0)) ≠ 0 at hΓ_trans
    rw [heq, hV0p, map_zero] at hΓ_trans; exact hΓ_trans rfl
  have hΓT_ne_p : Γ T ≠ p := fun heq ↦ by
    have hΓeq := ODE.eq_globalSolution V₀ hV₀_lip hΓ_sol
    have hp_sol : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ p) (V₀ p) t := fun t ↦ by
      convert hasDerivAt_const t p; ext <;> simp [V₀, p, hz_eq]
    have hpeq := ODE.eq_globalSolution V₀ hV₀_lip hp_sol
    have hback := ODE.dist_globalSolution_le V₀ hV₀_lip (Γ T) p (-T)
    have hflow : ODE.globalSolution V₀ hV₀_lip (Γ T) (-T) = Γ 0 := by
      have h2 := ODE.globalSolution_add V₀ hV₀_lip (Γ 0) T (-T)
      rw [add_neg_cancel, ODE.globalSolution_zero, ← congrFun hΓeq T] at h2; exact h2.symm
    rw [hflow, ← congrFun hpeq (-T), heq, dist_self, zero_mul] at hback
    exact hΓ0_ne_p (dist_le_zero.1 hback)
  let N₀ : (ℝ × ℝ) → (ℝ × ℝ) := fun w ↦ (0, f (z_star + w.1) - ω ^ 2 * w.1)
  have hN₀_eq : ∀ w : ℝ × ℝ, saddleLinearCLM (ω ^ 2) w + N₀ w = V₀ (p + w) := fun ⟨w₁, w₂⟩ ↦ by
    simp only [N₀, V₀, p, saddleLinearCLM_apply, planarSecondOrderField_apply, Prod.mk_add_mk,
      add_zero]; ext <;> dsimp <;> ring
  have hΓ_maps : MapsTo (fun s ↦ Γ (T + s) - p) (Ici 0) (closedBall 0 r) := fun s hs ↦ by
    rw [mem_closedBall_zero_iff]; linarith [hΓ_small (T + s) (by linarith [mem_Ici.1 hs]), hρ_le_r2]
  have hy' := (ContinuousLinearMap.isIntegralCurveOn_comp_radialRetraction_iff hΓ_maps).1
    (fun s _ ↦ by
      have hadd := ((hΓ_sol (T + s)).comp_const_add T s).sub_const p
      refine hadd.hasDerivWithinAt.congr_deriv ?_
      change V₀ (Γ (T + s)) = saddleLinearCLM (ω ^ 2) (Γ (T + s) - p) + N₀ (Γ (T + s) - p)
      rw [hN₀_eq, show p + (Γ (T + s) - p) = Γ (T + s) by abel])
  have hsol := ContinuousLinearMap.eqOn_lyapunovPerronSolution_of_isIntegralCurveOn
    (hs := fun _s hs v ↦ norm_exp_saddleLinearCLM_stable_le hω hs v)
    (hu := fun _s hs v ↦ norm_exp_saddleLinearCLM_unstable_le hω hs v)
    (hα := Real.toNNReal_pos.2 hω) (hN := hN₀_lip.comp_radialRetraction hr.le)
    (hsmall := hsmall_eps0) (isIdempotentElem_saddleStableProj hω.ne')
    (commute_saddleLinearCLM_saddleStableProj ω) hy'
    (B := r) (fun s hs ↦ mem_closedBall_zero_iff.1 (hΓ_maps hs))
  have htail : ∀ s ≥ 0, Γ (T + s) - p =
      ContinuousLinearMap.lyapunovPerronSolution (saddleLinearCLM (ω ^ 2)) P
        (N₀ ∘ TauCeti.radialRetraction r)
        (fun _s hs v ↦ norm_exp_saddleLinearCLM_stable_le hω hs v)
        (fun _s hs v ↦ norm_exp_saddleLinearCLM_unstable_le hω hs v)
        (Real.toNNReal_pos.2 hω) (hN₀_lip.comp_radialRetraction hr.le) hsmall_eps0
        (P (Γ T - p)) s.toNNReal := fun s hs ↦ by
    have h1 := hsol hs; rw [add_zero] at h1
    have hmap := ContinuousLinearMap.lyapunovPerronSolution_map
      (hs := fun _s hs v ↦ norm_exp_saddleLinearCLM_stable_le hω hs v)
      (hu := fun _s hs v ↦ norm_exp_saddleLinearCLM_unstable_le hω hs v)
      (hα := Real.toNNReal_pos.2 hω) (hN := hN₀_lip.comp_radialRetraction hr.le)
      (hsmall := hsmall_eps0) (isIdempotentElem_saddleStableProj hω.ne') (Γ T - p)
    exact h1.trans (congrFun (congrArg DFunLike.coe hmap.symm) s.toNNReal)
  have hs₀_ne : saddleCoord ω (Γ T - p) ≠ 0 := fun h0 ↦ by
    have hξ0 : P (Γ T - p) = 0 := by
      dsimp [P]; rw [saddleStableProj_eq_smul hω.ne', h0, zero_smul]
    have h1 := htail 0 le_rfl
    rw [add_zero, Real.toNNReal_zero, hξ0, ContinuousLinearMap.lyapunovPerronSolution_zero
      (hs := fun _s hs v ↦ norm_exp_saddleLinearCLM_stable_le hω hs v)
      (hu := fun _s hs v ↦ norm_exp_saddleLinearCLM_unstable_le hω hs v)
      (hα := Real.toNNReal_pos.2 hω) (hN := hN₀_lip.comp_radialRetraction hr.le)
      (hsmall := hsmall_eps0) (by simp [hz_eq])] at h1
    exact hΓT_ne_p (sub_eq_zero.1 (by simpa using h1))
  exact ⟨T, le_max_left _ _, hΓ_small, hPΓ_small, hs₀_ne, htail⟩

private theorem dist_shiftedGlobalSolution_le {V₁ V₂ : (ℝ × ℝ) → (ℝ × ℝ)} {L₁ L₂ : ℝ≥0}
    (hV₁ : LipschitzWith L₁ V₁) (hV₂ : LipschitzWith L₂ V₂)
    {x₁ x₂ : ℝ × ℝ} {T δ_sec d_T d_V scale : ℝ} (_hδ : -δ_sec ≤ T) (hscale : 0 ≤ scale)
    (hdT : ‖x₁ - x₂‖ ≤ d_T * scale) (hdV : ∀ u, ‖V₁ u - V₂ u‖ ≤ d_V * scale)
    (htail : ∀ s ≥ 0,
      ‖ODE.globalSolution V₁ hV₁ x₁ s - ODE.globalSolution V₂ hV₂ x₂ s‖ ≤ d_T * scale)
    {t : ℝ} (ht : -δ_sec ≤ t) :
    ‖ODE.globalSolution V₁ hV₁ x₁ (t - T) - ODE.globalSolution V₂ hV₂ x₂ (t - T)‖ ≤
      max ((d_T + d_V * (T + δ_sec)) * Real.exp ((L₁ : ℝ) * (T + δ_sec))) d_T * scale := by
  rcases le_total T t with hTt | htT
  · exact (htail (t - T) (sub_nonneg.2 hTt)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hscale)
  · have hdist := dist_globalSolution_le_of_dist_field hV₁ hV₂ hdV x₁ x₂ (t - T)
    have h_abs : |t - T| ≤ T + δ_sec := by rw [abs_of_nonpos (sub_nonpos.2 htT)]; linarith
    have h1 : ‖x₁ - x₂‖ + d_V * scale * |t - T| ≤ (d_T + d_V * (T + δ_sec)) * scale := by
      have hV0 : 0 ≤ d_V * scale := (norm_nonneg _).trans (hdV 0)
      have hmul : d_V * scale * |t - T| ≤ d_V * (T + δ_sec) * scale :=
        (mul_le_mul_of_nonneg_left h_abs hV0).trans_eq (by ring)
      linarith
    have h2 : Real.exp ((L₁ : ℝ) * |t - T|) ≤ Real.exp ((L₁ : ℝ) * (T + δ_sec)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h_abs L₁.coe_nonneg)
    have hnn : 0 ≤ (d_T + d_V * (T + δ_sec)) * scale :=
      (add_nonneg (norm_nonneg _)
        (mul_nonneg ((norm_nonneg _).trans (hdV 0)) (abs_nonneg _))).trans h1
    calc _ ≤ (‖x₁ - x₂‖ + d_V * scale * |t - T|) * Real.exp ((L₁ : ℝ) * |t - T|) := hdist
      _ ≤ (d_T + d_V * (T + δ_sec)) * scale * Real.exp ((L₁ : ℝ) * (T + δ_sec)) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le hnn
      _ ≤ max ((d_T + d_V * (T + δ_sec)) * Real.exp ((L₁ : ℝ) * (T + δ_sec))) d_T * scale :=
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hscale).trans_eq' (by ring)

private noncomputable def reflectVel : (ℝ × ℝ) ≃ₗᵢ[ℝ] (ℝ × ℝ) :=
  { toFun := fun u ↦ (u.1, -u.2)
    invFun := fun u ↦ (u.1, -u.2)
    left_inv := fun ⟨z, y⟩ ↦ by simp
    right_inv := fun ⟨z, y⟩ ↦ by simp
    map_add' := fun ⟨z₁, y₁⟩ ⟨z₂, y₂⟩ ↦ by ext <;> simp [add_comm]
    map_smul' := fun c ⟨z, y⟩ ↦ by ext <;> simp
    norm_map' := fun ⟨z, y⟩ ↦ by simp [Prod.norm_def] }

private lemma reflectVel_apply (u : ℝ × ℝ) : reflectVel u = (u.1, -u.2) := rfl

private lemma saddle_tail_lyapunov_bound
    {ω : ℝ} (hω : 0 < ω) {ε_tot : ℝ≥0} {r : ℝ} (hr : 0 < r)
    (hsmall₁ : 2 * (saddleDichotomyConst ω : ℝ) * ((ε_tot : ℝ) * 2) ≤
      ω / (4 * ((saddleDichotomyConst ω : ℝ) + 1)))
    {N : (ℝ × ℝ) → (ℝ × ℝ)} (hN0 : N 0 = 0) (hN_lip : LipschitzOnWith ε_tot N (closedBall 0 r))
    (ξ₀ : ℝ × ℝ) (hξ₀ : ‖ξ₀‖ ≤ (r / (4 * saddleDichotomyConst ω)) / 4) :
    let K := saddleDichotomyConst ω
    let w := ContinuousLinearMap.lyapunovPerronSolution (saddleLinearCLM (ω ^ 2))
      (saddleStableProj ω) (N ∘ TauCeti.radialRetraction r)
      (fun _s hs v ↦ norm_exp_saddleLinearCLM_stable_le hω hs v)
      (fun _s hs v ↦ norm_exp_saddleLinearCLM_unstable_le hω hs v)
      (Real.toNNReal_pos.2 hω) (hN_lip.comp_radialRetraction hr.le)
      (saddle_small_alpha hω hsmall₁) ξ₀
    ∀ s : ℝ, 0 ≤ s →
      ‖w s.toNNReal‖ ≤ 2 * (K : ℝ) * Real.exp (-(ω / 2) * s) * ‖ξ₀‖ ∧
        w s.toNNReal ∈ closedBall 0 r := by
  intro K w s hs
  have hKpos : (0 : ℝ) < K := pos_saddleDichotomyConst ω
  have h1 : 2 * (K : ℝ) * ((ε_tot : ℝ) * 2) ≤ ω / 4 :=
    hsmall₁.trans (div_le_div_of_nonneg_left hω.le (by norm_num) (by linarith))
  have hsmall_half : 2 * K * (ε_tot * 2) < Real.toNNReal ω / 2 := by
    have h2 : ω / (4 * ((K : ℝ) + 1)) < ω / 2 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith
    rw [← NNReal.coe_lt_coe]; push_cast; rw [Real.coe_toNNReal ω hω.le]
    exact hsmall₁.trans_lt h2
  have hden_half : (1 / 2 : ℝ) ≤ 1 - 2 * (K : ℝ) * ((ε_tot : ℝ) * 2) / (ω / 2) := by
    have h2 : 2 * (K : ℝ) * ((ε_tot : ℝ) * 2) / (ω / 2) ≤ 1 / 2 :=
      (div_le_iff₀ (half_pos hω)).2 (by linarith)
    linarith only [h2]
  have h := norm_lyapunovPerronSolution_saddle_le hω hr.le hN0 hN_lip hsmall_half ξ₀ hs
  have hcoeff : (K : ℝ) / (1 - 2 * (K : ℝ) * ((ε_tot : ℝ) * 2) / (ω / 2)) ≤ 2 * (K : ℝ) := by
    rw [div_le_iff₀ (by linarith only [hden_half])]
    calc (K : ℝ) = (2 * (K : ℝ)) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden_half (by positivity)
  have hbd : ‖w s.toNNReal‖ ≤ 2 * (K : ℝ) * Real.exp (-(ω / 2) * s) * ‖ξ₀‖ :=
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le)
      (norm_nonneg _))
  refine ⟨hbd, ?_⟩
  rw [mem_closedBall_zero_iff]
  have hexp : Real.exp (-(ω / 2) * s) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs)
  have hb1 : ‖w s.toNNReal‖ ≤ 2 * (K : ℝ) * 1 * ‖ξ₀‖ :=
    hbd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity))
      (norm_nonneg _))
  have hKne : (saddleDichotomyConst ω : ℝ) ≠ 0 :=
    (NNReal.coe_pos.2 (pos_saddleDichotomyConst ω)).ne'
  calc ‖w s.toNNReal‖ ≤ 2 * (K : ℝ) * 1 * ((r / (4 * (saddleDichotomyConst ω : ℝ))) / 4) :=
        hb1.trans (mul_le_mul_of_nonneg_left hξ₀ (by positivity))
    _ = r / 8 := by dsimp [K]; field_simp; ring
    _ ≤ r := by linarith

private lemma saddle_tail_lyapunov_dist
    {ω : ℝ} (hω : 0 < ω) {ε_tot : ℝ≥0} {r : ℝ} (hr : 0 < r)
    (hsmall₁ : 2 * (saddleDichotomyConst ω : ℝ) * ((ε_tot : ℝ) * 2) ≤
      ω / (4 * ((saddleDichotomyConst ω : ℝ) + 1)))
    {N₁ N₂ : (ℝ × ℝ) → (ℝ × ℝ)}
    (hN₁_lip : LipschitzOnWith ε_tot N₁ (closedBall 0 r))
    (hN₂_lip : LipschitzOnWith ε_tot N₂ (closedBall 0 r))
    {d : ℝ} (hd : ∀ z, ‖N₁ z - N₂ z‖ ≤ d) (ξ₀ : ℝ × ℝ) (s : ℝ) :
    let K := saddleDichotomyConst ω
    let hα : 0 < Real.toNNReal ω := Real.toNNReal_pos.2 hω
    let hsm := saddle_small_alpha hω hsmall₁
    ‖ContinuousLinearMap.lyapunovPerronSolution (saddleLinearCLM (ω ^ 2)) (saddleStableProj ω)
        (N₁ ∘ TauCeti.radialRetraction r)
        (fun _s hs v ↦ norm_exp_saddleLinearCLM_stable_le hω hs v)
        (fun _s hs v ↦ norm_exp_saddleLinearCLM_unstable_le hω hs v)
        hα (hN₁_lip.comp_radialRetraction hr.le) hsm ξ₀ s.toNNReal -
      ContinuousLinearMap.lyapunovPerronSolution (saddleLinearCLM (ω ^ 2)) (saddleStableProj ω)
        (N₂ ∘ TauCeti.radialRetraction r)
        (fun _s hs v ↦ norm_exp_saddleLinearCLM_stable_le hω hs v)
        (fun _s hs v ↦ norm_exp_saddleLinearCLM_unstable_le hω hs v)
        hα (hN₂_lip.comp_radialRetraction hr.le) hsm ξ₀ s.toNNReal‖ ≤
      4 * (K : ℝ) * d / ω := by
  intro K hα hsm
  have hKpos : (0 : ℝ) < K := pos_saddleDichotomyConst ω
  have h1 : 2 * (K : ℝ) * ((ε_tot : ℝ) * 2) ≤ ω / 4 :=
    hsmall₁.trans (div_le_div_of_nonneg_left hω.le (by norm_num) (by linarith))
  have hden_alpha : (1 / 2 : ℝ) ≤ 1 - 2 * (saddleDichotomyConst ω : ℝ) * ((ε_tot : ℝ) * 2) / ω := by
    have h2 : 2 * (K : ℝ) * ((ε_tot : ℝ) * 2) / ω ≤ 1 / 4 := (div_le_iff₀ hω).2 (by linarith)
    linarith only [h2]
  have hdist := ContinuousLinearMap.dist_lyapunovPerronSolution_le_of_norm_sub_le
    (fun _s hs v ↦ norm_exp_saddleLinearCLM_stable_le hω hs v)
    (fun _s hs v ↦ norm_exp_saddleLinearCLM_unstable_le hω hs v)
    hα (hN₁_lip.comp_radialRetraction hr.le) (hN₂_lip.comp_radialRetraction hr.le) hsm hsm
    (fun z ↦ hd (TauCeti.radialRetraction r z)) ξ₀
  have hd' := (BoundedContinuousFunction.dist_coe_le_dist s.toNNReal).trans hdist
  rw [Real.coe_toNNReal ω hω.le] at hd'
  push_cast at hd'
  refine hd'.trans ?_
  have hden_pos : 0 < 1 - 2 * (saddleDichotomyConst ω : ℝ) * ((ε_tot : ℝ) * 2) / ω := by
    linarith only [hden_alpha]
  rw [div_le_iff₀ hden_pos]
  have hd_nn : 0 ≤ d := (norm_nonneg _).trans (hd 0)
  have hnn : 0 ≤ 2 * (K : ℝ) * d / ω := by positivity
  calc 2 * (K : ℝ) * d / ω = (2 * (K : ℝ) * d / ω) * 1 := by ring
    _ ≤ (2 * (K : ℝ) * d / ω) *
          (2 * (1 - 2 * (saddleDichotomyConst ω : ℝ) * ((ε_tot : ℝ) * 2) / ω)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hden_alpha]) hnn
    _ = (4 * (K : ℝ) * d / ω) *
          (1 - 2 * (saddleDichotomyConst ω : ℝ) * ((ε_tot : ℝ) * 2) / ω) := by ring

private theorem exists_perturbedStablePreBranch
    {f : ℝ → ℝ} {L_f : ℝ≥0} (hf_lip : LipschitzWith L_f f)
    {z_star ω : ℝ} (hz_eq : f z_star = 0) (hω : 0 < ω)
    (hf_deriv : HasStrictDerivAt f (ω ^ 2) z_star)
    {Γ : ℝ → ℝ × ℝ}
    (hΓ_sol : ∀ t : ℝ, HasDerivAt Γ (planarSecondOrderField f (Γ t)) t)
    (hΓ_tend : Tendsto Γ atTop (𝓝 (z_star, 0)))
    (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) (hΓ_trans : ℓ (planarSecondOrderField f (Γ 0)) ≠ 0)
    {h : ℝ → ℝ → (ℝ × ℝ) → ℝ} {c_lo c_hi ε_max C₁ C₂ C₄ : ℝ}
    (_hc : c_lo ≤ c_hi) (hε_max : 0 < ε_max)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₄ : 0 ≤ C₄)
    (hhp : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, h c ε (z_star, 0) = 0)
    (hh_bd : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u, |h c ε u| ≤ C₁ * ε)
    (hh_lip : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u v,
      |h c ε u - h c ε v| ≤ C₂ * ε * ‖u - v‖)
    (hh_param : ∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u,
      |h c' ε u - h c'' ε u| ≤ C₄ * ε * |c' - c''|) :
    ∃ ε_pert > 0, ε_pert ≤ ε_max ∧ ∃ ε_tot : ℝ≥0, ∃ r > 0, ∃ T : ℝ, 1 ≤ T ∧
      ∃ δ_sec > 0, δ_sec ≤ 1 ∧
      ((∀ t ∈ Icc (-δ_sec) δ_sec, (3 / 4) * |ℓ (planarSecondOrderField f (Γ 0))| ≤
          ℓ (planarSecondOrderField f (Γ t))) ∨
        (∀ t ∈ Icc (-δ_sec) δ_sec, ℓ (planarSecondOrderField f (Γ t)) ≤
          -((3 / 4) * |ℓ (planarSecondOrderField f (Γ 0))|))) ∧
      2 * (saddleDichotomyConst ω : ℝ) * ((ε_tot : ℝ) * 2) ≤
        ω / (4 * ((saddleDichotomyConst ω : ℝ) + 1)) ∧
      (ε_tot : ℝ) * (max 1 ω) ^ 2 ≤ ω ^ 2 / 8 ∧
      saddleCoord ω (Γ T - (z_star, 0)) ≠ 0 ∧
      (∀ t ≥ T, ‖Γ t - (z_star, 0)‖ ≤ (r / (4 * saddleDichotomyConst ω)) / 4) ∧
      ∃ C_err_pre > 0, ∃ C_lip_pre > 0, ∃ L_tot : ℝ≥0,
        ∃ η : ℝ → ℝ → ℝ → ℝ × ℝ,
          (∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_pert,
            (∀ t : ℝ, HasDerivAt (η c ε)
              (planarSecondOrderField f (η c ε t) + (0, h c ε (η c ε t))) t) ∧
            LipschitzWith L_tot (fun u ↦ planarSecondOrderField f u + (0, h c ε u)) ∧
            (∀ s ≥ 0, η c ε (T + s) - (z_star, 0) ∈ closedBall 0 r) ∧
            (∀ s ≥ 0, ‖η c ε (T + s) - (z_star, 0)‖ ≤
              2 * (saddleDichotomyConst ω : ℝ) * Real.exp (-(ω / 2) * s) *
                ((r / (4 * saddleDichotomyConst ω)) / 4)) ∧
            (∀ s ≥ 0, ‖η c ε (T + s) - Γ (T + s)‖ ≤
              (4 * (saddleDichotomyConst ω : ℝ) * C₁ / ω) * ε) ∧
            saddleCoord ω (η c ε T - (z_star, 0)) = saddleCoord ω (Γ T - (z_star, 0)) ∧
            Tendsto (η c ε) atTop (𝓝 (z_star, 0)) ∧
            (∀ t ≥ -δ_sec, ‖η c ε t - Γ t‖ ≤ C_err_pre * ε)) ∧
          (∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_pert, ∀ t ≥ -δ_sec,
            ‖η c' ε t - η c'' ε t‖ ≤ C_lip_pre * ε * |c' - c''|) ∧
          (∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_pert,
            LipschitzOnWith ε_tot (fun w : ℝ × ℝ ↦
              ((0 : ℝ), f (z_star + w.1) - ω ^ 2 * w.1) +
                ((0 : ℝ), h c ε ((z_star, 0) + w))) (closedBall 0 r) ∧
            (fun w : ℝ × ℝ ↦
              ((0 : ℝ), f (z_star + w.1) - ω ^ 2 * w.1) +
                ((0 : ℝ), h c ε ((z_star, 0) + w))) 0 = 0) := by
  classical
  let p : ℝ × ℝ := (z_star, 0)
  let V₀ : (ℝ × ℝ) → (ℝ × ℝ) := planarSecondOrderField f
  let L₀ : ℝ≥0 := max 1 L_f
  have hV₀_lip : LipschitzWith L₀ V₀ := lipschitzWith_planarSecondOrderField hf_lip
  let A := saddleLinearCLM (ω ^ 2)
  let P := saddleStableProj ω
  let K := saddleDichotomyConst ω
  let α : ℝ≥0 := Real.toNNReal ω
  have hKpos : (0 : ℝ) < K := pos_saddleDichotomyConst ω
  have hαpos : 0 < α := Real.toNNReal_pos.2 hω
  obtain ⟨ε₀_lip, r, hε₀_lip_pos, hr, hsmall₁, hsmall₂, hN₀_lip⟩ :=
    exists_local_saddle_radius hω hf_deriv
  let ε_tot : ℝ≥0 := 2 * ε₀_lip
  have hε₀_le_tot : ε₀_lip ≤ ε_tot := by
    change (ε₀_lip : ℝ) ≤ 2 * (ε₀_lip : ℝ); linarith [ε₀_lip.coe_nonneg]
  have hsmall_alpha := saddle_small_alpha hω hsmall₁
  have hsmall_eps0 : 2 * K * (ε₀_lip * 2) < α := lt_of_le_of_lt (by gcongr) hsmall_alpha
  obtain ⟨T, hT_ge1, hΓ_small, hPΓ_small, hs₀_ne, hΓ_tail_eq⟩ :=
    exists_stable_matching_time hf_lip hz_eq hω hr hN₀_lip hsmall_eps0 hΓ_sol hΓ_tend ℓ hΓ_trans
  let ξ₀ : ℝ × ℝ := P (Γ T - p)
  have hξ₀_norm : ‖ξ₀‖ ≤ (r / (4 * K)) / 4 := hPΓ_small T le_rfl
  let N₀ : (ℝ × ℝ) → (ℝ × ℝ) := fun w ↦ (0, f (z_star + w.1) - ω ^ 2 * w.1)
  let N : ℝ → ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun c ε w ↦ N₀ w + (0, h c ε (p + w))
  have hN_eq : ∀ c ε w, A w + N c ε w = V₀ (p + w) + (0, h c ε (p + w)) := fun c ε ⟨w₁, w₂⟩ ↦ by
    simp only [A, N, N₀, V₀, p, saddleLinearCLM_apply, planarSecondOrderField_apply, Prod.mk_add_mk,
      add_zero]; ext <;> dsimp <;> ring
  have hN0_eq : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, N c ε 0 = 0 := fun c hc ε hε ↦ by
    simp [N, N₀, hz_eq, p, hhp c hc ε hε]
  let ε_pert : ℝ := min ε_max ((ε₀_lip : ℝ) / (C₂ + 1))
  have hε_pert_pos : 0 < ε_pert := lt_min hε_max (div_pos hε₀_lip_pos (by positivity))
  have hN_lip : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_pert,
      LipschitzOnWith ε_tot (N c ε) (closedBall 0 r) := fun c hc ε hε ↦ by
    have hC2_le : C₂ * ε ≤ ε₀_lip :=
      (mul_le_mul (by linarith) (hε.2.trans (min_le_right _ _)) hε.1 (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    have h_pert_lip : LipschitzWith ε₀_lip (fun w : ℝ × ℝ ↦ ((0 : ℝ), h c ε (p + w))) :=
      LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, Prod.mk_sub_mk, sub_self, Prod.norm_def,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_zero, max_eq_right (abs_nonneg _)]
        exact (hh_lip c hc ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ (p + w₁) (p + w₂)).trans
          (by rw [show (p + w₁) - (p + w₂) = w₁ - w₂ by abel]
              exact mul_le_mul_of_nonneg_right hC2_le (norm_nonneg _))
    have hsum := hN₀_lip.add h_pert_lip.lipschitzOnWith
    change LipschitzOnWith (ε₀_lip + ε₀_lip) (N c ε) (closedBall 0 r) at hsum
    rwa [show ε₀_lip + ε₀_lip = ε_tot by dsimp [ε_tot]; ring] at hsum
  let hs_dich : ∀ _s : ℝ, 0 ≤ _s → ∀ v : ℝ × ℝ,
      ‖NormedSpace.exp (_s • A) (P v)‖ ≤ K * Real.exp (-((α : ℝ≥0) : ℝ) * _s) * ‖v‖ :=
    fun _s hs v ↦ norm_exp_saddleLinearCLM_stable_le hω hs v
  let hu_dich : ∀ _s : ℝ, _s ≤ 0 → ∀ v : ℝ × ℝ,
      ‖NormedSpace.exp (_s • A) (v - P v)‖ ≤ K * Real.exp (((α : ℝ≥0) : ℝ) * _s) * ‖v‖ :=
    fun _s hs v ↦ norm_exp_saddleLinearCLM_unstable_le hω hs v
  obtain ⟨w, hw_def⟩ : ∃ w : ℝ → ℝ → BoundedContinuousFunction ℝ≥0 (ℝ × ℝ),
      ∀ {c ε} (hc : c ∈ Icc c_lo c_hi) (hε : ε ∈ Icc 0 ε_pert),
        w c ε = ContinuousLinearMap.lyapunovPerronSolution A P (N c ε ∘ TauCeti.radialRetraction r)
          hs_dich hu_dich hαpos ((hN_lip c hc ε hε).comp_radialRetraction hr.le) hsmall_alpha ξ₀ :=
    ⟨fun c ε ↦ if hc : c ∈ Icc c_lo c_hi then if hε : ε ∈ Icc 0 ε_pert then
        ContinuousLinearMap.lyapunovPerronSolution A P (N c ε ∘ TauCeti.radialRetraction r)
          hs_dich hu_dich hαpos ((hN_lip c hc ε hε).comp_radialRetraction hr.le) hsmall_alpha ξ₀
      else 0 else 0, fun hc hε ↦ by simp only [hc, hε, ↓reduceDIte]⟩
  let w₀ : BoundedContinuousFunction ℝ≥0 (ℝ × ℝ) := ContinuousLinearMap.lyapunovPerronSolution A P
    (N₀ ∘ TauCeti.radialRetraction r) hs_dich hu_dich hαpos
    ((hN₀_lip.weaken hε₀_le_tot).comp_radialRetraction hr.le) hsmall_alpha ξ₀
  have hw₀_eq : ∀ s ≥ 0, Γ (T + s) - p = w₀ s.toNNReal := fun s hs ↦ by
    rw [hΓ_tail_eq s hs]
    have hcongr := ContinuousLinearMap.dist_lyapunovPerronSolution_le_of_norm_sub_le
      hs_dich hu_dich hαpos (hN₀_lip.comp_radialRetraction hr.le)
      ((hN₀_lip.weaken hε₀_le_tot).comp_radialRetraction hr.le)
      hsmall_eps0 hsmall_alpha (d := 0) (fun z ↦ by simp) ξ₀
    rw [mul_zero, zero_div, zero_div, dist_le_zero] at hcongr
    exact (congrFun (congrArg DFunLike.coe hcongr) s.toNNReal).trans rfl
  have hw_est : ∀ {c ε}, c ∈ Icc c_lo c_hi → ε ∈ Icc 0 ε_pert → ∀ s : ℝ, 0 ≤ s →
      ‖w c ε s.toNNReal‖ ≤ 2 * (K : ℝ) * Real.exp (-(ω / 2) * s) * ‖ξ₀‖ ∧
        w c ε s.toNNReal ∈ closedBall 0 r ∧
        ‖(p + w c ε s.toNNReal) - Γ (T + s)‖ ≤ (4 * (K : ℝ) * C₁ / ω) * ε := by
    intro c ε hc hε s hs
    have hbd := saddle_tail_lyapunov_bound hω hr hsmall₁
      (hN0_eq c hc ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩) (hN_lip c hc ε hε) ξ₀ hξ₀_norm s hs
    have hdst := saddle_tail_lyapunov_dist hω hr hsmall₁ (hN_lip c hc ε hε)
      (hN₀_lip.weaken hε₀_le_tot) (d := C₁ * ε) (fun z ↦ by
        rw [show N c ε z - N₀ z = ((0 : ℝ), h c ε (p + z)) by dsimp [N]; simp,
          Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero,
          max_eq_right (abs_nonneg _)]
        exact hh_bd c hc ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ _) ξ₀ s
    rw [hw_def hc hε]
    refine ⟨hbd.1, hbd.2, ?_⟩
    rw [show p + ContinuousLinearMap.lyapunovPerronSolution A P (N c ε ∘ TauCeti.radialRetraction r)
        hs_dich hu_dich hαpos ((hN_lip c hc ε hε).comp_radialRetraction hr.le) hsmall_alpha ξ₀
        s.toNNReal - Γ (T + s) =
      ContinuousLinearMap.lyapunovPerronSolution A P (N c ε ∘ TauCeti.radialRetraction r)
        hs_dich hu_dich hαpos ((hN_lip c hc ε hε).comp_radialRetraction hr.le) hsmall_alpha ξ₀
        s.toNNReal - w₀ s.toNNReal by rw [← hw₀_eq s hs]; abel]
    exact hdst.trans_eq (by ring)
  have hw_lip : ∀ {c' c'' ε}, c' ∈ Icc c_lo c_hi → c'' ∈ Icc c_lo c_hi → ε ∈ Icc 0 ε_pert →
      ∀ s : ℝ, 0 ≤ s → ‖(p + w c' ε s.toNNReal) - (p + w c'' ε s.toNNReal)‖ ≤
        (4 * (K : ℝ) * C₄ / ω) * ε * |c' - c''| := by
    intro c' c'' ε hc' hc'' hε s _
    rw [add_sub_add_left_eq_sub, hw_def hc' hε, hw_def hc'' hε]
    exact (saddle_tail_lyapunov_dist hω hr hsmall₁ (hN_lip c' hc' ε hε) (hN_lip c'' hc'' ε hε)
      (d := C₄ * ε * |c' - c''|) (fun z ↦ by
        rw [show N c' ε z - N c'' ε z = ((0 : ℝ), h c' ε (p + z) - h c'' ε (p + z)) by
          dsimp [N]; ext <;> simp, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero,
          max_eq_right (abs_nonneg _)]
        exact hh_param c' hc' c'' hc'' ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ _) ξ₀ s).trans_eq
      (by ring)
  let L_tot : ℝ≥0 := L₀ + Real.toNNReal (C₂ * ε_pert)
  let V : ℝ → ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun c ε u ↦ V₀ u + (0, h c ε u)
  have hV_lip : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_pert, LipschitzWith L_tot (V c ε) :=
    fun c hc ε hε ↦ LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm, show V c ε u - V c ε v =
        (V₀ u - V₀ v) + (0, h c ε u - h c ε v) by dsimp [V]; ext <;> simp; ring]
      have h1 : ‖V₀ u - V₀ v‖ ≤ (L₀ : ℝ) * ‖u - v‖ := by
        simpa [dist_eq_norm] using hV₀_lip.dist_le_mul u v
      have h2 : ‖((0 : ℝ), h c ε u - h c ε v)‖ ≤ (C₂ * ε_pert) * ‖u - v‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero,
          max_eq_right (abs_nonneg _)]
        exact (hh_lip c hc ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ u v).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε.2 hC₂) (norm_nonneg _))
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by
        rw [show (L_tot : ℝ) = (L₀ : ℝ) + C₂ * ε_pert by
          simp [L_tot, Real.coe_toNNReal _ (mul_nonneg hC₂ hε_pert_pos.le)]]; ring))
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ → ℝ → ℝ → ℝ × ℝ, ∀ {c ε} (hc : c ∈ Icc c_lo c_hi)
      (hε : ε ∈ Icc 0 ε_pert), η c ε = fun t ↦
        ODE.globalSolution (V c ε) (hV_lip c hc ε hε) (p + w c ε 0) (t - T) :=
    ⟨fun c ε t ↦ if hc : c ∈ Icc c_lo c_hi then if hε : ε ∈ Icc 0 ε_pert then
        ODE.globalSolution (V c ε) (hV_lip c hc ε hε) (p + w c ε 0) (t - T) else (0, 0) else (0, 0),
      fun hc hε ↦ funext fun t ↦ by simp only [hc, hε, ↓reduceDIte]⟩
  have hη_tail : ∀ {c ε} (hc : c ∈ Icc c_lo c_hi) (hε : ε ∈ Icc 0 ε_pert) (s : ℝ), 0 ≤ s →
      η c ε (T + s) = p + w c ε s.toNNReal := fun {c ε} hc hε s hs ↦ by
    have heq := eqOn_globalSolution_Ici (hV_lip c hc ε hε) (x := p + w c ε 0)
      (y := fun r' : ℝ ↦ p + w c ε r'.toNNReal) (by simp) (fun u hu ↦ by
        have hsol_w := ContinuousLinearMap.isIntegralCurveOn_lyapunovPerronSolution hs_dich hu_dich
          hαpos ((hN_lip c hc ε hε).comp_radialRetraction hr.le) hsmall_alpha ξ₀ u hu
        rw [← hw_def hc hε] at hsol_w
        refine ((hasDerivWithinAt_const u (Ici 0) p).add hsol_w).congr_deriv ?_
        simp only [zero_add, Function.comp_apply]
        change A _ + N c ε (TauCeti.radialRetraction r _) = V c ε (p + w c ε u.toNNReal)
        rw [TauCeti.radialRetraction_of_norm_le (mem_closedBall_zero_iff.1 (hw_est hc hε u hu).2.1),
          hN_eq]) hs
    rw [hη_def hc hε]; dsimp only; rw [add_sub_cancel_left]; exact heq.symm
  have hΓ_cont : Continuous Γ := continuous_iff_continuousAt.2 fun t ↦ (hΓ_sol t).continuousAt
  obtain ⟨δ_sec, hδ_sec, hδ_le1, hΓ_margin⟩ :=
    exists_transverse_margin_Icc ℓ hV₀_lip.continuous hΓ_cont hΓ_trans
  have hΓ_flow : ∀ t : ℝ, Γ t = ODE.globalSolution V₀ hV₀_lip (Γ T) (t - T) := fun t ↦ by
    have hΓeq := ODE.eq_globalSolution V₀ hV₀_lip hΓ_sol
    have hadd := ODE.globalSolution_add V₀ hV₀_lip (Γ 0) T (t - T)
    rw [add_sub_cancel, ← congrFun hΓeq T] at hadd; exact (congrFun hΓeq t).trans hadd
  let C_err_pre : ℝ := max
    ((4 * (K : ℝ) * C₁ / ω + C₁ * (T + δ_sec)) * Real.exp ((L₀ : ℝ) * (T + δ_sec)))
    (4 * (K : ℝ) * C₁ / ω) + 1
  let C_lip_pre : ℝ := max
    ((4 * (K : ℝ) * C₄ / ω + C₄ * (T + δ_sec)) * Real.exp ((L_tot : ℝ) * (T + δ_sec)))
    (4 * (K : ℝ) * C₄ / ω) + 1
  have hC_err_pre_pos : 0 < C_err_pre := by
    have h0 : 0 ≤ 4 * (K : ℝ) * C₁ / ω := by positivity
    linarith only [h0, le_max_right ((4 * (K : ℝ) * C₁ / ω + C₁ * (T + δ_sec)) *
      Real.exp ((L₀ : ℝ) * (T + δ_sec))) (4 * (K : ℝ) * C₁ / ω)]
  have hC_lip_pre_pos : 0 < C_lip_pre := by
    have h0 : 0 ≤ 4 * (K : ℝ) * C₄ / ω := by positivity
    linarith only [h0, le_max_right ((4 * (K : ℝ) * C₄ / ω + C₄ * (T + δ_sec)) *
      Real.exp ((L_tot : ℝ) * (T + δ_sec))) (4 * (K : ℝ) * C₄ / ω)]
  refine ⟨ε_pert, hε_pert_pos, min_le_left _ _, ε_tot, r, hr, T, hT_ge1, δ_sec, hδ_sec, hδ_le1,
    hΓ_margin, hsmall₁, hsmall₂, hs₀_ne, hΓ_small, C_err_pre, hC_err_pre_pos, C_lip_pre,
    hC_lip_pre_pos, L_tot, η, ?_, ?_, fun c hc ε hε ↦ ⟨by simpa only [N] using hN_lip c hc ε hε,
      by simpa only [N] using hN0_eq c hc ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩⟩⟩
  · intro c hc ε hε
    refine ⟨fun t ↦ ?_, hV_lip c hc ε hε, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, ?_, ?_,
      fun t ht ↦ ?_⟩
    · rw [hη_def hc hε]; simpa using (ODE.hasDerivAt_globalSolution (V c ε) (hV_lip c hc ε hε)
        (p + w c ε 0) (t - T)).comp_sub_const t T
    · rw [hη_tail hc hε s hs, add_sub_cancel_left]; exact (hw_est hc hε s hs).2.1
    · rw [hη_tail hc hε s hs, add_sub_cancel_left]
      exact (hw_est hc hε s hs).1.trans (mul_le_mul_of_nonneg_left hξ₀_norm (by positivity))
    · rw [hη_tail hc hε s hs]; exact (hw_est hc hε s hs).2.2
    · have hP1 : P (η c ε T - p) = P (Γ T - p) := by
        rw [← add_zero T, hη_tail hc hε 0 le_rfl, add_sub_cancel_left, Real.toNNReal_zero,
          hw_def hc hε]
        have hP0 := ContinuousLinearMap.apply_lyapunovPerronSolution_zero hs_dich hu_dich hαpos
          ((hN_lip c hc ε hε).comp_radialRetraction hr.le) hsmall_alpha
          (isIdempotentElem_saddleStableProj hω.ne') (commute_saddleLinearCLM_saddleStableProj ω) ξ₀
        have hP_id : P ξ₀ = P (Γ (T + 0) - p) := by
          dsimp [ξ₀]
          change (P * P) (Γ T - p) = P (Γ (T + 0) - p)
          rw [(isIdempotentElem_saddleStableProj hω.ne').eq, add_zero]
        exact hP0.trans hP_id
      rw [saddleStableProj_eq_smul hω.ne', saddleStableProj_eq_smul hω.ne'] at hP1
      simpa using congrArg Prod.fst hP1
    · have hbd_exp : ∀ᶠ s in atTop,
          ‖w c ε s.toNNReal‖ ≤ (2 * (K : ℝ) * ‖ξ₀‖) * Real.exp (-(ω / 2) * s) :=
        (eventually_ge_atTop 0).mono fun s hs ↦ (hw_est hc hε s hs).1.trans_eq (by ring)
      have hzero : Tendsto (fun s : ℝ ↦ w c ε s.toNNReal) atTop (𝓝 0) :=
        squeeze_zero_norm' hbd_exp (by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop (half_pos hω))).const_mul (2 * (K : ℝ) * ‖ξ₀‖))
      have hadd : Tendsto (fun s : ℝ ↦ p + w c ε s.toNNReal) atTop (𝓝 p) := by
        simpa using (tendsto_const_nhds (x := p)).add hzero
      refine (hadd.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)).congr'
        ((eventually_ge_atTop T).mono fun t ht ↦ ?_)
      have hη_t := hη_tail hc hε (t - T) (sub_nonneg.2 ht)
      rw [add_sub_cancel] at hη_t
      simp only [Function.comp_def, id_eq, ← sub_eq_add_neg, hη_t]
    · have hd' := dist_shiftedGlobalSolution_le hV₀_lip (hV_lip c hc ε hε)
        (by linarith only [hT_ge1, hδ_sec] : -δ_sec ≤ T) hε.1
        (d_T := 4 * (K : ℝ) * C₁ / ω) (d_V := C₁)
        (by rw [norm_sub_rev]; simpa using (hw_est hc hε 0 le_rfl).2.2)
        (fun u ↦ by
          rw [norm_sub_rev, show V c ε u - V₀ u = ((0 : ℝ), h c ε u) by dsimp [V]; simp,
            Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero,
            max_eq_right (abs_nonneg _)]
          exact hh_bd c hc ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ u)
        (fun s hs ↦ by
          have hgf := hΓ_flow (T + s); rw [add_sub_cancel_left] at hgf
          have h2 := hη_tail hc hε s hs
          rw [hη_def hc hε] at h2; dsimp only at h2; rw [add_sub_cancel_left] at h2
          rw [norm_sub_rev, ← hgf, h2]
          exact (hw_est hc hε s hs).2.2) ht
      rw [norm_sub_rev, ← hΓ_flow t, ← congrFun (hη_def hc hε) t] at hd'
      exact hd'.trans (mul_le_mul_of_nonneg_right (by
        have h1 := le_max_left ((4 * (K : ℝ) * C₁ / ω + C₁ * (T + δ_sec)) *
          Real.exp ((L₀ : ℝ) * (T + δ_sec))) (4 * (K : ℝ) * C₁ / ω)
        dsimp [C_err_pre]; linarith only [h1]) hε.1)
  · intro c' hc' c'' hc'' ε hε t ht
    rw [congrFun (hη_def hc' hε) t, congrFun (hη_def hc'' hε) t]
    have hd := dist_shiftedGlobalSolution_le (hV_lip c' hc' ε hε) (hV_lip c'' hc'' ε hε)
      (by linarith only [hT_ge1, hδ_sec] : -δ_sec ≤ T) (mul_nonneg hε.1 (abs_nonneg _))
      (x₁ := p + w c' ε 0) (x₂ := p + w c'' ε 0)
      (d_T := 4 * (K : ℝ) * C₄ / ω) (d_V := C₄)
      (by simpa only [Real.toNNReal_zero] using (hw_lip hc' hc'' hε 0 le_rfl).trans_eq (by ring))
      (fun u ↦ by
        rw [show V c' ε u - V c'' ε u = ((0 : ℝ), h c' ε u - h c'' ε u) by
          dsimp [V]; ext <;> simp, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero,
          max_eq_right (abs_nonneg _)]
        exact (hh_param c' hc' c'' hc'' ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ u).trans_eq
          (by ring))
      (fun s hs ↦ by
        have ha := hη_tail hc' hε s hs; have hb := hη_tail hc'' hε s hs
        rw [hη_def hc' hε] at ha; rw [hη_def hc'' hε] at hb
        dsimp only at ha hb; rw [add_sub_cancel_left] at ha hb
        rw [ha, hb]; exact (hw_lip hc' hc'' hε s hs).trans_eq (by ring)) ht
    have hle : max ((4 * (K : ℝ) * C₄ / ω + C₄ * (T + δ_sec)) *
        Real.exp ((L_tot : ℝ) * (T + δ_sec))) (4 * (K : ℝ) * C₄ / ω) ≤ C_lip_pre := by
      have h1 := le_max_left ((4 * (K : ℝ) * C₄ / ω + C₄ * (T + δ_sec)) *
        Real.exp ((L_tot : ℝ) * (T + δ_sec))) (4 * (K : ℝ) * C₄ / ω)
      change _ ≤ max _ _ + 1; linarith only [h1]
    exact hd.trans ((mul_le_mul_of_nonneg_right hle (mul_nonneg hε.1 (abs_nonneg _))).trans_eq
      (by ring))

private theorem eq_perturbedBranch_of_tube
    {f : ℝ → ℝ} {z_star ω C₁ ε δ_sec T r ρ_tube τ : ℝ} {ε_tot L_tot : ℝ≥0}
    (hω : 0 < ω) (hT : 1 ≤ T) (hδ : 0 < δ_sec) (hr : 0 < r) (_hε : 0 ≤ ε)
    (hsmall₁ : 2 * (saddleDichotomyConst ω : ℝ) * ((ε_tot : ℝ) * 2) ≤
      ω / (4 * ((saddleDichotomyConst ω : ℝ) + 1)))
    (hsmall₂ : (ε_tot : ℝ) * (max 1 ω) ^ 2 ≤ ω ^ 2 / 8)
    {ℓ : (ℝ × ℝ) →L[ℝ] ℝ} {ℓ₀ : ℝ} {h : (ℝ × ℝ) → ℝ} {Γ η γ' : ℝ → ℝ × ℝ}
    (hη_sol : ∀ t : ℝ, HasDerivAt η (planarSecondOrderField f (η t) + (0, h (η t))) t)
    (hV_lip : LipschitzWith L_tot (fun u ↦ planarSecondOrderField f u + (0, h u)))
    (hη_ball : ∀ s ≥ 0, η (T + s) - (z_star, 0) ∈ closedBall 0 r)
    (hη_err : ∀ s ≥ 0, ‖η (T + s) - Γ (T + s)‖ ≤ (4 * (saddleDichotomyConst ω : ℝ) * C₁ / ω) * ε)
    (hη_coord : saddleCoord ω (η T - (z_star, 0)) = saddleCoord ω (Γ T - (z_star, 0)))
    (hN_lip : LipschitzOnWith ε_tot (fun w : ℝ × ℝ ↦
      ((0 : ℝ), f (z_star + w.1) - ω ^ 2 * w.1) + ((0 : ℝ), h ((z_star, 0) + w))) (closedBall 0 r))
    (hN0 : (fun w : ℝ × ℝ ↦
      ((0 : ℝ), f (z_star + w.1) - ω ^ 2 * w.1) + ((0 : ℝ), h ((z_star, 0) + w))) 0 = 0)
    (hΓ_small : ∀ t ≥ T, ‖Γ t - (z_star, 0)‖ ≤ (r / (4 * saddleDichotomyConst ω)) / 4)
    (hs₀_ne : saddleCoord ω (Γ T - (z_star, 0)) ≠ 0)
    (_hρ_pos : 0 < ρ_tube) (hρ_r : ρ_tube ≤ r / 4)
    (hρ_s1 : ‖saddleCoord ω‖ * ρ_tube ≤ |saddleCoord ω (Γ T - (z_star, 0))| / 4)
    (hρ_s2 : ‖saddleCoord ω‖ * ρ_tube <
      (3 / 8) * ω * |saddleCoord ω (Γ T - (z_star, 0))| * (δ_sec / 4))
    (he_s1 : ‖saddleCoord ω‖ * ((4 * (saddleDichotomyConst ω : ℝ) * C₁ / ω) * ε) ≤
      |saddleCoord ω (Γ T - (z_star, 0))| / 4)
    (he_s2 : ‖saddleCoord ω‖ * ((4 * (saddleDichotomyConst ω : ℝ) * C₁ / ω) * ε) ≤
      (3 / 8) * ω * |saddleCoord ω (Γ T - (z_star, 0))| * (δ_sec / 4))
    (hτ_uniq : ∀ t ∈ Ioo (-δ_sec) δ_sec, ℓ (η t) = ℓ₀ → t = τ)
    (hγ'_sol : ∀ t : ℝ, 0 ≤ t → HasDerivAt γ' (planarSecondOrderField f (γ' t) + (0, h (γ' t))) t)
    (hγ'_sec : ℓ (γ' 0) = ℓ₀) (hγ'_tube : ∀ t : ℝ, 0 ≤ t → ‖γ' t - Γ t‖ ≤ ρ_tube) :
    ∀ t ≥ 0, γ' t = η (t + τ) := by
  let s₀ : ℝ := saddleCoord ω (Γ T - (z_star, 0))
  let N_c : (ℝ × ℝ) → (ℝ × ℝ) := fun w ↦
    ((0 : ℝ), f (z_star + w.1) - ω ^ 2 * w.1) + ((0 : ℝ), h ((z_star, 0) + w))
  have hN_eq : ∀ w, saddleLinearCLM (ω ^ 2) w + N_c w =
      planarSecondOrderField f ((z_star, 0) + w) + (0, h ((z_star, 0) + w)) := fun ⟨w₁, w₂⟩ ↦ by
    simp only [N_c, saddleLinearCLM_apply, planarSecondOrderField_apply, Prod.mk_add_mk, add_zero]
    ext <;> dsimp <;> ring
  let y₁ : ℝ → ℝ × ℝ := fun s ↦ η (T + s) - (z_star, 0)
  let y₂ : ℝ → ℝ × ℝ := fun s ↦ γ' (T + s) - (z_star, 0)
  have hy₁_sol : IsIntegralCurveOn y₁ (fun _ z ↦ saddleLinearCLM (ω ^ 2) z + N_c z) (Ici 0) :=
    fun s _ ↦ by
      refine (((hη_sol (T + s)).comp_const_add T s).sub_const
        (z_star, 0)).hasDerivWithinAt.congr_deriv ?_
      change planarSecondOrderField f (η (T + s)) + (0, h (η (T + s))) =
        saddleLinearCLM (ω ^ 2) (y₁ s) + N_c (y₁ s)
      rw [hN_eq, show (z_star, 0) + y₁ s = η (T + s) by dsimp [y₁]; abel]
  have hy₂_sol : IsIntegralCurveOn y₂ (fun _ z ↦ saddleLinearCLM (ω ^ 2) z + N_c z) (Ici 0) :=
    fun s hs ↦ by
      have hs0 : 0 ≤ T + s := by linarith only [mem_Ici.1 hs, hT]
      refine (((hγ'_sol (T + s) hs0).comp_const_add T s).sub_const
        (z_star, 0)).hasDerivWithinAt.congr_deriv ?_
      change planarSecondOrderField f (γ' (T + s)) + (0, h (γ' (T + s))) =
        saddleLinearCLM (ω ^ 2) (y₂ s) + N_c (y₂ s)
      rw [hN_eq, show (z_star, 0) + y₂ s = γ' (T + s) by dsimp [y₂]; abel]
  have hρ_r2 : (r / (4 * (saddleDichotomyConst ω : ℝ))) / 4 ≤ r / 8 := by
    have h4K : (2 : ℝ) ≤ 4 * (saddleDichotomyConst ω : ℝ) := by
      linarith only [half_le_saddleDichotomyConst ω]
    calc (r / (4 * (saddleDichotomyConst ω : ℝ))) / 4 ≤ (r / 2) / 4 := by gcongr
      _ = r / 8 := by ring
  have hy₂_maps : MapsTo y₂ (Ici 0) (closedBall 0 r) := fun s hs ↦ by
    rw [mem_closedBall_zero_iff, show y₂ s = (γ' (T + s) - Γ (T + s)) + (Γ (T + s) - (z_star, 0)) by
      dsimp [y₂]; abel]
    have h1 := (hγ'_tube (T + s) (by linarith only [mem_Ici.1 hs, hT])).trans hρ_r
    have h2 := (hΓ_small (T + s) (by linarith only [mem_Ici.1 hs, hT])).trans hρ_r2
    exact (norm_add_le _ _).trans (by linarith only [h1, h2, hr])
  have hy₁_coord : saddleCoord ω (y₁ 0) = s₀ := by simpa [y₁, s₀] using hη_coord
  have hdiff_s : |saddleCoord ω (y₂ 0) - s₀| ≤
      ‖saddleCoord ω‖ * ρ_tube +
        ‖saddleCoord ω‖ * ((4 * (saddleDichotomyConst ω : ℝ) * C₁ / ω) * ε) := by
    rw [← hy₁_coord, ← map_sub]
    have hsp : y₂ 0 - y₁ 0 = (γ' T - Γ T) + (Γ T - η T) := by dsimp [y₁, y₂]; rw [add_zero]; abel
    have h2 : ‖Γ T - η T‖ ≤ (4 * (saddleDichotomyConst ω : ℝ) * C₁ / ω) * ε := by
      rw [norm_sub_rev, ← add_zero T]; exact hη_err 0 le_rfl
    have h1 := hγ'_tube T (by linarith only [hT])
    calc |saddleCoord ω (y₂ 0 - y₁ 0)|
        ≤ ‖saddleCoord ω‖ * ‖y₂ 0 - y₁ 0‖ := (saddleCoord ω).le_opNorm _
      _ ≤ ‖saddleCoord ω‖ * (ρ_tube + (4 * (saddleDichotomyConst ω : ℝ) * C₁ / ω) * ε) :=
          mul_le_mul_of_nonneg_left (hsp ▸ (norm_add_le _ _).trans (add_le_add h1 h2))
            (norm_nonneg _)
      _ = _ := by ring
  have hclose : |saddleCoord ω (y₂ 0) - saddleCoord ω (y₁ 0)| ≤ |saddleCoord ω (y₁ 0)| / 2 := by
    rw [hy₁_coord]; exact hdiff_s.trans (by linarith only [hρ_s1, he_s1])
  obtain ⟨s₁, hs₁, s₂, hs₂, hy_eq, hs_dist⟩ := exists_timeShift_eq_of_confined_saddle hω hN0
    hN_lip hsmall₁ hsmall₂ hy₁_sol (fun s hs ↦ hη_ball s hs) hy₂_sol hy₂_maps
    (by rw [hy₁_coord]; exact hs₀_ne) hclose
  have hshift_small : |s₁ - s₂| < δ_sec / 2 := by
    rw [hy₁_coord] at hs_dist
    have hden_pos : 0 < (3 / 8) * ω * |s₀| := mul_pos (mul_pos (by norm_num) hω) (abs_pos.2 hs₀_ne)
    have h_lt : |saddleCoord ω (y₂ 0) - s₀| < (δ_sec / 2) * ((3 / 8) * ω * |s₀|) := by
      rw [show (δ_sec / 2) * ((3 / 8) * ω * |s₀|) =
        (3 / 8) * ω * |s₀| * (δ_sec / 4) + (3 / 8) * ω * |s₀| * (δ_sec / 4) by ring]
      linarith only [hdiff_s, hρ_s2, he_s2]
    exact hs_dist.trans_lt ((div_lt_iff₀ hden_pos).2 h_lt)
  have hη_eq_γ' : η (T + s₁) = γ' (T + s₂) := by
    have := congrArg ((z_star, 0) + ·) hy_eq; simpa [y₁, y₂] using this
  have hγ'0 : γ' 0 = η (s₁ - s₂) := by
    have h1 := eqOn_globalSolution_of_mem_Icc hV_lip
      (t₀ := T + s₂) ⟨by linarith only [hT, hs₂], le_rfl⟩ rfl
      (fun u hu ↦ hγ'_sol u hu.1) (t := 0) ⟨le_rfl, by linarith only [hT, hs₂]⟩
    have h2 := eqOn_globalSolution_of_mem_Icc hV_lip
      (a := -(δ_sec / 2)) (b := T + s₁) (t₀ := T + s₁) (x := γ' (T + s₂))
      ⟨by linarith only [hT, hs₁, hδ], le_rfl⟩ hη_eq_γ' (fun u _ ↦ hη_sol u)
      (t := s₁ - s₂) ⟨by linarith only [(abs_lt.1 hshift_small).1],
        by linarith only [hT, hs₂, (abs_lt.1 hshift_small).2]⟩
    rw [show (s₁ - s₂) - (T + s₁) = 0 - (T + s₂) by ring] at h2
    exact h1.trans h2.symm
  have hτ_eq : s₁ - s₂ = τ :=
    hτ_uniq (s₁ - s₂) (abs_lt.1 (hshift_small.trans (half_lt_self hδ))) (by rw [← hγ'0, hγ'_sec])
  have h0_eq : γ' 0 = η (0 + τ) := by rw [zero_add, ← hτ_eq, hγ'0]
  intro t ht
  have h1 := eqOn_globalSolution_Ici hV_lip h0_eq (fun u hu ↦ (hγ'_sol u hu).hasDerivWithinAt) ht
  have h2 := eqOn_globalSolution_Ici hV_lip rfl (fun u _ ↦
    ((hη_sol (u + τ)).comp_add_const u τ).hasDerivWithinAt) ht
  exact h1.trans h2.symm

/-- **Full Perturbed Stable Branch Theorem (global vector field)**. -/
theorem exists_perturbedStableBranch
    {f : ℝ → ℝ} {L_f : ℝ≥0} (hf_lip : LipschitzWith L_f f)
    {z_star ω : ℝ} (hz_eq : f z_star = 0) (hω : 0 < ω)
    (hf_deriv : HasStrictDerivAt f (ω ^ 2) z_star)
    {Γ : ℝ → ℝ × ℝ}
    (hΓ_sol : ∀ t : ℝ, HasDerivAt Γ (planarSecondOrderField f (Γ t)) t)
    (hΓ_tend : Tendsto Γ atTop (𝓝 (z_star, 0)))
    (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) {ℓ₀ : ℝ}
    (hΓ_sec : ℓ (Γ 0) = ℓ₀) (hΓ_trans : ℓ (planarSecondOrderField f (Γ 0)) ≠ 0)
    {h : ℝ → ℝ → (ℝ × ℝ) → ℝ} {c_lo c_hi ε_max C₁ C₂ C₄ : ℝ}
    (hc : c_lo ≤ c_hi) (hε_max : 0 < ε_max)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₄ : 0 ≤ C₄)
    (_hh0 : ∀ c ∈ Icc c_lo c_hi, ∀ u, h c 0 u = 0)
    (hhp : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, h c ε (z_star, 0) = 0)
    (hh_bd : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u, |h c ε u| ≤ C₁ * ε)
    (hh_lip : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u v,
      |h c ε u - h c ε v| ≤ C₂ * ε * ‖u - v‖)
    (hh_param : ∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u,
      |h c' ε u - h c'' ε u| ≤ C₄ * ε * |c' - c''|) :
    ∃ ε₀ > 0, ε₀ ≤ ε_max ∧ ∃ C_dec > 0, ∃ C_err > 0, ∃ C_lip > 0, ∃ ρ_tube > 0,
      ∃ γ_s : ℝ → ℝ → ℝ → ℝ × ℝ,
        (∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε₀,
          (∀ t : ℝ, HasDerivAt (γ_s c ε)
            (planarSecondOrderField f (γ_s c ε t) + (0, h c ε (γ_s c ε t))) t) ∧
          ℓ (γ_s c ε 0) = ℓ₀ ∧
          Tendsto (γ_s c ε) atTop (𝓝 (z_star, 0)) ∧
          (∀ t : ℝ, 0 ≤ t → ‖γ_s c ε t - (z_star, 0)‖ ≤ C_dec * Real.exp (-(ω / 2) * t)) ∧
          (∀ t : ℝ, 0 ≤ t → ‖γ_s c ε t - Γ t‖ ≤ C_err * ε)) ∧
        (∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε₀, ∀ t : ℝ, 0 ≤ t →
          ‖γ_s c' ε t - γ_s c'' ε t‖ ≤ C_lip * ε * |c' - c''|) ∧
        (∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε₀, ∀ γ' : ℝ → ℝ × ℝ,
          (∀ t : ℝ, 0 ≤ t → HasDerivAt γ'
            (planarSecondOrderField f (γ' t) + (0, h c ε (γ' t))) t) →
          ℓ (γ' 0) = ℓ₀ →
          (∀ t : ℝ, 0 ≤ t → ‖γ' t - Γ t‖ ≤ ρ_tube) →
          ∀ t : ℝ, 0 ≤ t → γ' t = γ_s c ε t) := by
  classical
  let p : ℝ × ℝ := (z_star, 0)
  let V₀ := planarSecondOrderField f
  let L₀ : ℝ≥0 := max 1 L_f
  have hV₀_lip := lipschitzWith_planarSecondOrderField hf_lip
  let K := saddleDichotomyConst ω
  have hKpos : (0 : ℝ) < K := pos_saddleDichotomyConst ω
  obtain ⟨ε_pert, hε_pert, hε_pert_le, ε_tot, r, hr, T, hT_ge1, δ_sec, hδ_sec, hδ_le1,
      hΓ_margin, hsmall₁, hsmall₂, hs₀_ne, hΓ_small, C_err_pre, hC_err_pre, C_lip_pre,
      hC_lip_pre, L_tot, η, hη_prop, hη_lip, hN_prop⟩ :=
    exists_perturbedStablePreBranch hf_lip hz_eq hω hf_deriv hΓ_sol hΓ_tend ℓ hΓ_trans hc
      hε_max hC₁ hC₂ hC₄ hhp hh_bd hh_lip hh_param
  let m₀ : ℝ := |ℓ (V₀ (Γ 0))|
  have hm₀ : 0 < m₀ := abs_pos.2 hΓ_trans
  let s₀ : ℝ := saddleCoord ω (Γ T - p)
  let ρ : ℝ := r / (4 * K)
  let C_τ : ℝ := 2 * (‖ℓ‖ * C_err_pre) / m₀ + 1
  let C_τ_lip : ℝ := 2 * (‖ℓ‖ * C_lip_pre) / m₀
  let ε_slope : ℝ := (m₀ / 4) / (‖ℓ‖ * (C₁ + (L₀ : ℝ) * C_err_pre) + 1)
  let ε_init : ℝ := ((m₀ / 4) * δ_sec) / (‖ℓ‖ * C_err_pre + 1)
  let ε_tau : ℝ := (δ_sec / 2) / (C_τ + 1)
  let ε_uniq1 : ℝ := (|s₀| / 4) / (‖saddleCoord ω‖ * (4 * (K : ℝ) * C₁ / ω) + 1)
  let ε_uniq2 : ℝ := (((3 / 8) * ω * |s₀| * (δ_sec / 4)) /
    (‖saddleCoord ω‖ * (4 * (K : ℝ) * C₁ / ω) + 1))
  let ε₀ : ℝ := min ε_pert (min ε_slope (min ε_init (min ε_tau (min ε_uniq1 ε_uniq2))))
  have hε₀_pos : 0 < ε₀ := by
    have hs0_abs : 0 < |s₀| := abs_pos.2 hs₀_ne
    exact lt_min hε_pert (lt_min (div_pos (by positivity) (by positivity))
      (lt_min (div_pos (by positivity) (by positivity))
      (lt_min (div_pos (by positivity) (by positivity))
      (lt_min (div_pos (by positivity) (by positivity))
        (div_pos (by positivity) (by positivity))))))
  have hε₀_le_pert : ε₀ ≤ ε_pert := min_le_left _ _
  have hε₀_le_max : ε₀ ≤ ε_max := hε₀_le_pert.trans hε_pert_le
  have h_slope_bd : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε₀,
      (∀ t ∈ Icc (-δ_sec) δ_sec, m₀ / 2 ≤ deriv (ℓ ∘ η c ε) t) ∨
      (∀ t ∈ Icc (-δ_sec) δ_sec, deriv (ℓ ∘ η c ε) t ≤ -(m₀ / 2)) := fun c hc ε hε ↦ by
    have hηp := hη_prop c hc ε ⟨hε.1, hε.2.trans hε₀_le_pert⟩
    have hdiff_bd : ∀ t ∈ Icc (-δ_sec) δ_sec, |deriv (ℓ ∘ η c ε) t - ℓ (V₀ (Γ t))| ≤ m₀ / 4 :=
      fun t ht ↦ by
        rw [(ℓ.hasFDerivAt.comp_hasDerivAt t (hηp.1 t)).deriv, ← map_sub]
        have hL : ‖V₀ (η c ε t) - V₀ (Γ t)‖ ≤ (L₀ : ℝ) * (C_err_pre * ε) := by
          have := hV₀_lip.dist_le_mul (η c ε t) (Γ t); rw [dist_eq_norm, dist_eq_norm] at this
          exact this.trans (mul_le_mul_of_nonneg_left (hηp.2.2.2.2.2.2.2 t ht.1) L₀.coe_nonneg)
        have hbd_h : ‖((0 : ℝ), h c ε (η c ε t))‖ ≤ C₁ * ε := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero,
            max_eq_right (abs_nonneg _)]
          exact hh_bd c hc ε ⟨hε.1, hε.2.trans hε₀_le_max⟩ _
        have h1 : ‖(V₀ (η c ε t) + (0, h c ε (η c ε t))) - V₀ (Γ t)‖ ≤
            (C₁ + (L₀ : ℝ) * C_err_pre) * ε := by
          rw [show (V₀ (η c ε t) + (0, h c ε (η c ε t))) - V₀ (Γ t) =
            (V₀ (η c ε t) - V₀ (Γ t)) + (0, h c ε (η c ε t)) by abel]
          exact (norm_add_le _ _).trans ((add_le_add hL hbd_h).trans_eq (by ring))
        have hε_sl : ε ≤ ε_slope := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
        calc |ℓ ((V₀ (η c ε t) + (0, h c ε (η c ε t))) - V₀ (Γ t))|
            ≤ ‖ℓ‖ * ‖(V₀ (η c ε t) + (0, h c ε (η c ε t))) - V₀ (Γ t)‖ := ℓ.le_opNorm _
          _ ≤ (‖ℓ‖ * (C₁ + (L₀ : ℝ) * C_err_pre) + 1) * ε :=
              (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans
                ((mul_assoc _ _ _).symm.trans_le
                  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.1))
          _ ≤ (‖ℓ‖ * (C₁ + (L₀ : ℝ) * C_err_pre) + 1) * ε_slope :=
              mul_le_mul_of_nonneg_left hε_sl (by positivity)
          _ = m₀ / 4 := mul_div_cancel₀ _ (by positivity)
    rcases hΓ_margin with hpos | hneg
    · exact Or.inl fun t ht ↦ by linarith only [(abs_le.1 (hdiff_bd t ht)).1, hpos t ht]
    · exact Or.inr fun t ht ↦ by linarith only [(abs_le.1 (hdiff_bd t ht)).2, hneg t ht]
  have h_init_bd : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε₀,
      |ℓ (η c ε 0) - ℓ₀| < (m₀ / 2) * δ_sec := fun c hc ε hε ↦ by
    have hηp := hη_prop c hc ε ⟨hε.1, hε.2.trans hε₀_le_pert⟩
    rw [← hΓ_sec, ← map_sub]
    have hε_in : ε ≤ ε_init :=
      hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hle : |ℓ (η c ε 0 - Γ 0)| ≤ (m₀ / 4) * δ_sec :=
      calc |ℓ (η c ε 0 - Γ 0)| ≤ ‖ℓ‖ * ‖η c ε 0 - Γ 0‖ := ℓ.le_opNorm _
        _ ≤ (‖ℓ‖ * C_err_pre + 1) * ε :=
            (mul_le_mul_of_nonneg_left (hηp.2.2.2.2.2.2.2 0 (by linarith only [hδ_sec]))
              (norm_nonneg _)).trans ((mul_assoc _ _ _).symm.trans_le
                (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.1))
        _ ≤ (‖ℓ‖ * C_err_pre + 1) * ε_init := mul_le_mul_of_nonneg_left hε_in (by positivity)
        _ = (m₀ / 4) * δ_sec := mul_div_cancel₀ _ (by positivity)
    linarith only [hle, mul_pos hm₀ hδ_sec]
  obtain ⟨τ, hτ_spec, hτ_uniq⟩ : ∃ τ : ℝ → ℝ → ℝ,
      (∀ {c ε}, c ∈ Icc c_lo c_hi → ε ∈ Icc 0 ε₀ →
        τ c ε ∈ Ioo (-δ_sec) δ_sec ∧ ℓ (η c ε (τ c ε)) = ℓ₀ ∧
        |τ c ε| ≤ C_τ * ε ∧ |τ c ε| < δ_sec / 2) ∧
      (∀ {c ε t}, c ∈ Icc c_lo c_hi → ε ∈ Icc 0 ε₀ →
        t ∈ Ioo (-δ_sec) δ_sec → ℓ (η c ε t) = ℓ₀ → t = τ c ε) := by
    have huniq : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε₀,
        ∃! t, t ∈ Ioo (-δ_sec) δ_sec ∧ ℓ (η c ε t) = ℓ₀ := fun c hc ε hε ↦
      existsUnique_transverseCrossing ℓ (by positivity)
        (fun t _ ↦ ((hη_prop c hc ε ⟨hε.1, hε.2.trans hε₀_le_pert⟩).1 t).differentiableAt)
        (h_slope_bd c hc ε hε) (h_init_bd c hc ε hε)
    refine ⟨fun c ε ↦ if hc : c ∈ Icc c_lo c_hi then
        if hε : ε ∈ Icc 0 ε₀ then Classical.choose (huniq c hc ε hε).exists else 0 else 0,
      fun {c ε} hc hε ↦ ?_, fun {c ε t} hc hε ht heq ↦ ?_⟩
    · simp only [hc, hε, ↓reduceDIte]
      obtain ⟨hmem, heq⟩ := Classical.choose_spec (huniq c hc ε hε).exists
      have hηp := hη_prop c hc ε ⟨hε.1, hε.2.trans hε₀_le_pert⟩
      have hbd := abs_transverseCrossing_le ℓ (by positivity)
        (fun t _ ↦ (hηp.1 t).differentiableAt) (h_slope_bd c hc ε hε)
        (Ioo_subset_Icc_self hmem) ⟨by linarith only [hδ_sec], hδ_sec.le⟩ heq
      have hnum : |ℓ (η c ε 0) - ℓ₀| ≤ ‖ℓ‖ * C_err_pre * ε := by
        rw [← hΓ_sec, ← map_sub]
        exact ((ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (hηp.2.2.2.2.2.2.2 0 (by linarith only [hδ_sec])) (norm_nonneg _))).trans_eq (by ring)
      have hbd' : |Classical.choose (huniq c hc ε hε).exists| ≤ C_τ * ε := by
        have h2 : 2 * (‖ℓ‖ * C_err_pre) / m₀ ≤ C_τ := by dsimp [C_τ]; linarith only
        exact hbd.trans ((div_le_div_of_nonneg_right hnum (by positivity)).trans
          ((by ring : ‖ℓ‖ * C_err_pre * ε / (m₀ / 2) =
            (2 * (‖ℓ‖ * C_err_pre) / m₀) * ε) ▸ mul_le_mul_of_nonneg_right h2 hε.1))
      have hε_tau : ε ≤ ε_tau := hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
      have hlt : |Classical.choose (huniq c hc ε hε).exists| < δ_sec / 2 := by
        have hCτ_pos : 0 < C_τ := by positivity
        have hpos : 0 < ε_tau := div_pos (by positivity) (by positivity)
        exact hbd'.trans_lt ((mul_le_mul_of_nonneg_left hε_tau hCτ_pos.le).trans_lt
          ((mul_lt_mul_of_pos_right (by linarith only) hpos).trans_eq
            (mul_div_cancel₀ _ (by positivity))))
      exact ⟨hmem, heq, hbd', hlt⟩
    · simp only [hc, hε, ↓reduceDIte]
      exact (huniq c hc ε hε).unique ⟨ht, heq⟩ (Classical.choose_spec (huniq c hc ε hε).exists)
  have hτ_lip : ∀ {c' c'' ε}, c' ∈ Icc c_lo c_hi → c'' ∈ Icc c_lo c_hi → ε ∈ Icc 0 ε₀ →
      |τ c' ε - τ c'' ε| ≤ C_τ_lip * ε * |c' - c''| := fun {c' c'' ε} hc' hc'' hε ↦ by
    have h1 := hτ_spec hc' hε; have h2 := hτ_spec hc'' hε
    refine (abs_sub_le_of_transverseCrossing ℓ (by positivity)
      (d := ‖ℓ‖ * C_lip_pre * ε * |c' - c''|)
      (fun t _ ↦ ((hη_prop c' hc' ε ⟨hε.1, hε.2.trans hε₀_le_pert⟩).1 t).differentiableAt)
      (h_slope_bd c' hc' ε hε) (Ioo_subset_Icc_self h1.1) (Ioo_subset_Icc_self h2.1)
      h1.2.1 h2.2.1 fun t ht ↦ by
        rw [← map_sub]
        exact ((ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (hη_lip c' hc' c'' hc'' ε ⟨hε.1, hε.2.trans hε₀_le_pert⟩ t ht.1)
          (norm_nonneg _))).trans_eq (by ring)).trans_eq (by dsimp [C_τ_lip]; field_simp)
  let γ_s : ℝ → ℝ → ℝ → ℝ × ℝ := fun c ε t ↦ η c ε (t + τ c ε)
  have hΓ_cont : Continuous Γ := continuous_iff_continuousAt.2 fun t ↦ (hΓ_sol t).continuousAt
  obtain ⟨M_Γ, hM_Γ, hΓ_vel_bd, hΓ_lip⟩ :=
    exists_lipschitzOn_Ici_of_tendsto hV₀_lip.continuous hΓ_sol hΓ_tend (-δ_sec)
  obtain ⟨B_Γ, hB_Γ, hB_Γ_bd⟩ : ∃ B_Γ ≥ 0, ∀ u ∈ Icc (-δ_sec) T, ‖Γ u - p‖ ≤ B_Γ := by
    obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn
      ((hΓ_cont.sub continuous_const).continuousOn)).isBounded.exists_norm_le
    exact ⟨max B 0, le_max_right _ _, fun u hu ↦ (hB _ ⟨u, hu, rfl⟩).trans (le_max_left _ _)⟩
  let C_dec : ℝ := max (2 * (K : ℝ) * (ρ / 4) * Real.exp ((ω / 2) * (T + 1)))
    ((C_err_pre * ε₀ + B_Γ) * Real.exp ((ω / 2) * (T + 1))) + 1
  let C_err : ℝ := C_err_pre + M_Γ * C_τ + 1
  let M_η : ℝ := M_Γ + (L₀ : ℝ) * (C_err_pre * ε₀) + C₁ * ε₀
  let C_lip : ℝ := C_lip_pre + M_η * C_τ_lip + 1
  let ρ_tube : ℝ := min (r / 4) (min (|s₀| / (4 * (‖saddleCoord ω‖ + 1)))
    (((3 / 8) * ω * |s₀| * (δ_sec / 4)) / (‖saddleCoord ω‖ + 1)))
  have hC_dec_pos : 0 < C_dec := by
    have h0 : 0 ≤ 2 * (K : ℝ) * (ρ / 4) * Real.exp ((ω / 2) * (T + 1)) := by positivity
    have h1 := le_max_left (2 * (K : ℝ) * (ρ / 4) * Real.exp ((ω / 2) * (T + 1)))
      ((C_err_pre * ε₀ + B_Γ) * Real.exp ((ω / 2) * (T + 1)))
    change max _ _ + 1 > 0; linarith only [h0, h1]
  have hC_lip_pos : 0 < C_lip := by
    have : 0 ≤ M_η := by positivity
    have : 0 ≤ C_τ_lip := by positivity
    positivity
  have hρ_tube_pos : 0 < ρ_tube := lt_min (by positivity) (lt_min
    (div_pos (abs_pos.2 hs₀_ne) (by positivity))
    (div_pos (by have := abs_pos.2 hs₀_ne; positivity) (by positivity)))
  refine ⟨ε₀, hε₀_pos, hε₀_le_max, C_dec, hC_dec_pos, C_err, by positivity, C_lip, hC_lip_pos,
    ρ_tube, hρ_tube_pos, γ_s, ?_, ?_, ?_⟩
  · intro c hc ε hε
    have hηp := hη_prop c hc ε ⟨hε.1, hε.2.trans hε₀_le_pert⟩
    have hτs := hτ_spec hc hε
    refine ⟨fun t ↦ (hηp.1 (t + τ c ε)).comp_add_const t (τ c ε),
      by dsimp [γ_s]; rw [zero_add]; exact hτs.2.1,
      hηp.2.2.2.2.2.2.1.comp (tendsto_atTop_add_const_right atTop (τ c ε) tendsto_id),
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have ht_ge : -δ_sec ≤ t + τ c ε := by linarith only [hτs.1.1, ht]
      rcases le_total T (t + τ c ε) with hTt | htT
      · have hb := hηp.2.2.2.1 (t + τ c ε - T) (sub_nonneg.2 hTt)
        rw [add_sub_cancel] at hb
        have hτ_le : -(τ c ε) ≤ 1 := by linarith only [hτs.1.1, hδ_le1]
        have hexp_le : Real.exp (-(ω / 2) * (t + τ c ε - T)) ≤
            Real.exp ((ω / 2) * (T + 1)) * Real.exp (-(ω / 2) * t) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
        have hle : 2 * (K : ℝ) * (ρ / 4) * Real.exp ((ω / 2) * (T + 1)) ≤ C_dec := by
          have h1 := le_max_left (2 * (K : ℝ) * (ρ / 4) * Real.exp ((ω / 2) * (T + 1)))
            ((C_err_pre * ε₀ + B_Γ) * Real.exp ((ω / 2) * (T + 1)))
          change _ ≤ max _ _ + 1; linarith only [h1]
        exact (hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le
          (by positivity)) (by positivity))).trans
          ((by ring : 2 * (K : ℝ) * (Real.exp ((ω / 2) * (T + 1)) * Real.exp (-(ω / 2) * t)) *
            (ρ / 4) = (2 * (K : ℝ) * (ρ / 4) * Real.exp ((ω / 2) * (T + 1))) *
              Real.exp (-(ω / 2) * t)) ▸
            mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)
      · have h1 := (hηp.2.2.2.2.2.2.2 _ ht_ge).trans (mul_le_mul_of_nonneg_left hε.2 hC_err_pre.le)
        have h2 := hB_Γ_bd _ ⟨ht_ge, htT⟩
        have hexp_ge : 1 ≤ Real.exp ((ω / 2) * (T + 1)) * Real.exp (-(ω / 2) * t) := by
          rw [← Real.exp_add, Real.one_le_exp_iff,
            show (ω / 2) * (T + 1) + -(ω / 2) * t = (ω / 2) * ((T + 1) - t) by ring]
          exact mul_nonneg (by positivity) (by linarith only [htT, hτs.1.1, hδ_le1])
        have hle : (C_err_pre * ε₀ + B_Γ) * Real.exp ((ω / 2) * (T + 1)) ≤ C_dec := by
          have h1' := le_max_right (2 * (K : ℝ) * (ρ / 4) * Real.exp ((ω / 2) * (T + 1)))
            ((C_err_pre * ε₀ + B_Γ) * Real.exp ((ω / 2) * (T + 1)))
          change _ ≤ max _ _ + 1; linarith only [h1']
        rw [show γ_s c ε t - p = (η c ε (t + τ c ε) - Γ (t + τ c ε)) + (Γ (t + τ c ε) - p) by
          dsimp [γ_s]; abel]
        exact (((norm_add_le _ _).trans (add_le_add h1 h2)).trans
          (le_mul_of_one_le_right (by positivity) hexp_ge)).trans
          ((by ring : (C_err_pre * ε₀ + B_Γ) * (Real.exp ((ω / 2) * (T + 1)) *
            Real.exp (-(ω / 2) * t)) =
            ((C_err_pre * ε₀ + B_Γ) * Real.exp ((ω / 2) * (T + 1))) *
              Real.exp (-(ω / 2) * t)) ▸
            mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)
    · have ht_ge : -δ_sec ≤ t + τ c ε := by linarith only [hτs.1.1, ht]
      rw [show γ_s c ε t - Γ t = (η c ε (t + τ c ε) - Γ (t + τ c ε)) + (Γ (t + τ c ε) - Γ t) by
        dsimp [γ_s]; abel]
      have h1 := hηp.2.2.2.2.2.2.2 (t + τ c ε) ht_ge
      have h2 : ‖Γ (t + τ c ε) - Γ t‖ ≤ M_Γ * (C_τ * ε) := by
        have hlip := hΓ_lip (t + τ c ε) ht_ge t (by linarith only [ht, hδ_sec])
        rw [add_sub_cancel_left] at hlip
        exact hlip.trans (mul_le_mul_of_nonneg_left hτs.2.2.1 hM_Γ)
      have hle : C_err_pre + M_Γ * C_τ ≤ C_err := by
        change _ ≤ C_err_pre + M_Γ * C_τ + 1; linarith only
      exact (((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right hle hε.1)
  · intro c' hc' c'' hc'' ε hε t ht
    have hηp'' := hη_prop c'' hc'' ε ⟨hε.1, hε.2.trans hε₀_le_pert⟩
    have hτ1 := hτ_spec hc' hε; have hτ2 := hτ_spec hc'' hε
    rw [show γ_s c' ε t - γ_s c'' ε t =
      (η c' ε (t + τ c' ε) - η c'' ε (t + τ c' ε)) +
        (η c'' ε (t + τ c' ε) - η c'' ε (t + τ c'' ε)) by dsimp [γ_s]; abel]
    have ht1_ge : -δ_sec ≤ t + τ c' ε := by linarith only [hτ1.1.1, ht]
    have ht2_ge : -δ_sec ≤ t + τ c'' ε := by linarith only [hτ2.1.1, ht]
    have h1 := hη_lip c' hc' c'' hc'' ε ⟨hε.1, hε.2.trans hε₀_le_pert⟩ (t + τ c' ε) ht1_ge
    have hV_bd : ∀ s ≥ -δ_sec, ‖V₀ (η c'' ε s) + (0, h c'' ε (η c'' ε s))‖ ≤ M_η := fun s hs ↦ by
      rw [show V₀ (η c'' ε s) + (0, h c'' ε (η c'' ε s)) =
        V₀ (Γ s) + (V₀ (η c'' ε s) - V₀ (Γ s)) + (0, h c'' ε (η c'' ε s)) by abel]
      have hb : ‖V₀ (η c'' ε s) - V₀ (Γ s)‖ ≤ (L₀ : ℝ) * (C_err_pre * ε₀) := by
        have := hV₀_lip.dist_le_mul (η c'' ε s) (Γ s)
        rw [dist_eq_norm, dist_eq_norm] at this
        exact this.trans (mul_le_mul_of_nonneg_left
          ((hηp''.2.2.2.2.2.2.2 s hs).trans (mul_le_mul_of_nonneg_left hε.2 hC_err_pre.le))
          L₀.coe_nonneg)
      have hc_bd : ‖((0 : ℝ), h c'' ε (η c'' ε s))‖ ≤ C₁ * ε₀ := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero,
          max_eq_right (abs_nonneg _)]
        exact (hh_bd c'' hc'' ε ⟨hε.1, hε.2.trans hε₀_le_max⟩ _).trans
          (mul_le_mul_of_nonneg_left hε.2 hC₁)
      exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (hΓ_vel_bd s hs) hb)) hc_bd)).trans_eq (by dsimp [M_η])
    have h2 : ‖η c'' ε (t + τ c' ε) - η c'' ε (t + τ c'' ε)‖ ≤
        M_η * (C_τ_lip * ε * |c' - c''|) := by
      have hmv := (convex_Ici (-δ_sec)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ ↦ (hηp''.1 s).hasDerivWithinAt) hV_bd ht2_ge ht1_ge
      rw [show t + τ c' ε - (t + τ c'' ε) = τ c' ε - τ c'' ε by ring, Real.norm_eq_abs] at hmv
      exact hmv.trans (mul_le_mul_of_nonneg_left (hτ_lip hc' hc'' hε) (by positivity))
    have hle : C_lip_pre + M_η * C_τ_lip ≤ C_lip := by
      change _ ≤ C_lip_pre + M_η * C_τ_lip + 1; linarith only
    exact (((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq
      (by ring : _ = (C_lip_pre + M_η * C_τ_lip) * (ε * |c' - c''|))).trans
      ((mul_le_mul_of_nonneg_right hle (mul_nonneg hε.1 (abs_nonneg _))).trans_eq (by ring))
  · intro c hc ε hε γ' hγ'_sol hγ'_sec hγ'_tube t ht
    have hηp := hη_prop c hc ε ⟨hε.1, hε.2.trans hε₀_le_pert⟩
    have hNp := hN_prop c hc ε ⟨hε.1, hε.2.trans hε₀_le_pert⟩
    have hτs := hτ_spec hc hε
    have hρ_r : ρ_tube ≤ r / 4 := min_le_left _ _
    have hρ_s1 : ‖saddleCoord ω‖ * ρ_tube ≤ |s₀| / 4 :=
      (mul_le_mul (le_add_of_nonneg_right zero_le_one) ((min_le_right _ _).trans (min_le_left _ _))
        hρ_tube_pos.le (by positivity)).trans_eq (by field_simp)
    have hρ_s2 : ‖saddleCoord ω‖ * ρ_tube < (3 / 8) * ω * |s₀| * (δ_sec / 4) :=
      (mul_lt_mul_of_pos_right (lt_add_one _) hρ_tube_pos).trans_le
        ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
          (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity)))
    have hε_u1 : ε ≤ ε_uniq1 := hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have hε_u2 : ε ≤ ε_uniq2 := hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
    have he_s1 : ‖saddleCoord ω‖ * ((4 * (K : ℝ) * C₁ / ω) * ε) ≤ |s₀| / 4 :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.1).trans'
        (by ring_nf; rfl) |> fun _ ↦
        ((by ring : ‖saddleCoord ω‖ * ((4 * (K : ℝ) * C₁ / ω) * ε) =
          (‖saddleCoord ω‖ * (4 * (K : ℝ) * C₁ / ω)) * ε) ▸
          ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.1).trans
            ((mul_le_mul_of_nonneg_left hε_u1 (by positivity)).trans_eq
              (mul_div_cancel₀ _ (by positivity)))))
    have he_s2 : ‖saddleCoord ω‖ * ((4 * (K : ℝ) * C₁ / ω) * ε) ≤
        (3 / 8) * ω * |s₀| * (δ_sec / 4) :=
      (by ring : ‖saddleCoord ω‖ * ((4 * (K : ℝ) * C₁ / ω) * ε) =
        (‖saddleCoord ω‖ * (4 * (K : ℝ) * C₁ / ω)) * ε) ▸
        ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.1).trans
          ((mul_le_mul_of_nonneg_left hε_u2 (by positivity)).trans_eq
            (mul_div_cancel₀ _ (by positivity))))
    exact eq_perturbedBranch_of_tube hω hT_ge1 hδ_sec hr hε.1 hsmall₁ hsmall₂ hηp.1 hηp.2.1
      hηp.2.2.1 hηp.2.2.2.2.1 hηp.2.2.2.2.2.1 hNp.1 hNp.2 hΓ_small hs₀_ne hρ_tube_pos
      hρ_r hρ_s1 hρ_s2 he_s1 he_s2 (fun t' ht' heq' ↦ hτ_uniq hc hε ht' heq')
      hγ'_sol hγ'_sec hγ'_tube t ht

/-- **Full Perturbed Unstable Branch Theorem (global vector field)**, obtained by time-reversal
symmetry `(z, y) ↦ (z, -y)` from `Dynamics.exists_perturbedStableBranch`. -/
theorem exists_perturbedUnstableBranch
    {f : ℝ → ℝ} {L_f : ℝ≥0} (hf_lip : LipschitzWith L_f f)
    {z_star ω : ℝ} (hz_eq : f z_star = 0) (hω : 0 < ω)
    (hf_deriv : HasStrictDerivAt f (ω ^ 2) z_star)
    {Γ : ℝ → ℝ × ℝ}
    (hΓ_sol : ∀ t : ℝ, HasDerivAt Γ (planarSecondOrderField f (Γ t)) t)
    (hΓ_tend : Tendsto Γ atBot (𝓝 (z_star, 0)))
    (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) {ℓ₀ : ℝ}
    (hΓ_sec : ℓ (Γ 0) = ℓ₀) (hΓ_trans : ℓ (planarSecondOrderField f (Γ 0)) ≠ 0)
    {h : ℝ → ℝ → (ℝ × ℝ) → ℝ} {c_lo c_hi ε_max C₁ C₂ C₄ : ℝ}
    (hc : c_lo ≤ c_hi) (hε_max : 0 < ε_max)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₄ : 0 ≤ C₄)
    (hh0 : ∀ c ∈ Icc c_lo c_hi, ∀ u, h c 0 u = 0)
    (hhp : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, h c ε (z_star, 0) = 0)
    (hh_bd : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u, |h c ε u| ≤ C₁ * ε)
    (hh_lip : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u v,
      |h c ε u - h c ε v| ≤ C₂ * ε * ‖u - v‖)
    (hh_param : ∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u,
      |h c' ε u - h c'' ε u| ≤ C₄ * ε * |c' - c''|) :
    ∃ ε₀ > 0, ε₀ ≤ ε_max ∧ ∃ C_dec > 0, ∃ C_err > 0, ∃ C_lip > 0, ∃ ρ_tube > 0,
      ∃ γ_u : ℝ → ℝ → ℝ → ℝ × ℝ,
        (∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε₀,
          (∀ t : ℝ, HasDerivAt (γ_u c ε)
            (planarSecondOrderField f (γ_u c ε t) + (0, h c ε (γ_u c ε t))) t) ∧
          ℓ (γ_u c ε 0) = ℓ₀ ∧
          Tendsto (γ_u c ε) atBot (𝓝 (z_star, 0)) ∧
          (∀ t : ℝ, t ≤ 0 → ‖γ_u c ε t - (z_star, 0)‖ ≤ C_dec * Real.exp ((ω / 2) * t)) ∧
          (∀ t : ℝ, t ≤ 0 → ‖γ_u c ε t - Γ t‖ ≤ C_err * ε)) ∧
        (∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε₀, ∀ t : ℝ, t ≤ 0 →
          ‖γ_u c' ε t - γ_u c'' ε t‖ ≤ C_lip * ε * |c' - c''|) ∧
        (∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε₀, ∀ γ' : ℝ → ℝ × ℝ,
          (∀ t : ℝ, t ≤ 0 → HasDerivAt γ'
            (planarSecondOrderField f (γ' t) + (0, h c ε (γ' t))) t) →
          ℓ (γ' 0) = ℓ₀ →
          (∀ t : ℝ, t ≤ 0 → ‖γ' t - Γ t‖ ≤ ρ_tube) →
          ∀ t : ℝ, t ≤ 0 → γ' t = γ_u c ε t) := by
  let S_clm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := reflectVel.toContinuousLinearEquiv.toContinuousLinearMap
  let Γ_rev : ℝ → ℝ × ℝ := fun t ↦ reflectVel (Γ (-t))
  let ℓ_rev : (ℝ × ℝ) →L[ℝ] ℝ := ℓ.comp S_clm
  let h_rev : ℝ → ℝ → (ℝ × ℝ) → ℝ := fun c ε u ↦ h c ε (reflectVel u)
  have hS_V₀ : ∀ u : ℝ × ℝ, -S_clm (planarSecondOrderField f u) =
      planarSecondOrderField f (reflectVel u) := fun ⟨z, y⟩ ↦ by simp [S_clm, reflectVel_apply]
  have hΓ_rev_sol : ∀ t : ℝ, HasDerivAt Γ_rev (planarSecondOrderField f (Γ_rev t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ Γ (-s)) (-planarSecondOrderField f (Γ (-t))) t := by
      simpa [Function.comp_def] using (hΓ_sol (-t)).scomp t (hasDerivAt_neg t)
    refine (S_clm.hasFDerivAt.comp_hasDerivAt t h1).congr_deriv ?_
    change S_clm (-planarSecondOrderField f (Γ (-t))) =
      planarSecondOrderField f (reflectVel (Γ (-t)))
    rw [map_neg, hS_V₀]
  have hΓ_rev_tend : Tendsto Γ_rev atTop (𝓝 (z_star, 0)) := by
    have h0 := reflectVel.continuous.tendsto (z_star, 0)
    rw [show reflectVel (z_star, 0) = (z_star, 0) by simp [reflectVel_apply]] at h0
    exact h0.comp (hΓ_tend.comp tendsto_neg_atTop_atBot)
  have hΓ_rev_trans : ℓ_rev (planarSecondOrderField f (Γ_rev 0)) ≠ 0 := by
    have h1 : ℓ_rev (planarSecondOrderField f (Γ_rev 0)) = -ℓ (planarSecondOrderField f (Γ 0)) := by
      simp only [ℓ_rev, ContinuousLinearMap.comp_apply, Γ_rev, neg_zero, ← hS_V₀, map_neg]
      congr 1; simp [S_clm, reflectVel_apply]
    rw [h1]; exact neg_ne_zero.2 hΓ_trans
  obtain ⟨ε₀, hε₀, hε₀_le, C_dec, hC_dec, C_err, hC_err, C_lip, hC_lip, ρ_tube, hρ_tube, γ_s,
      hs_prop, hs_lip, hs_uniq⟩ :=
    exists_perturbedStableBranch hf_lip hz_eq hω hf_deriv hΓ_rev_sol hΓ_rev_tend ℓ_rev (ℓ₀ := ℓ₀)
      (by simp [ℓ_rev, S_clm, Γ_rev, reflectVel_apply, hΓ_sec]) hΓ_rev_trans (h := h_rev)
      hc hε_max hC₁ hC₂ hC₄ (fun c hc u ↦ hh0 c hc _)
      (fun c hc ε hε ↦ by simpa [h_rev, reflectVel_apply] using hhp c hc ε hε)
      (fun c hc ε hε u ↦ hh_bd c hc ε hε _)
      (fun c hc ε hε u v ↦ by
        have h1 := hh_lip c hc ε hε (reflectVel u) (reflectVel v)
        rwa [← map_sub, reflectVel.norm_map] at h1)
      (fun c' hc' c'' hc'' ε hε u ↦ hh_param c' hc' c'' hc'' ε hε _)
  let γ_u : ℝ → ℝ → ℝ → ℝ × ℝ := fun c ε t ↦ reflectVel (γ_s c ε (-t))
  refine ⟨ε₀, hε₀, hε₀_le, C_dec, hC_dec, C_err, hC_err, C_lip, hC_lip, ρ_tube, hρ_tube, γ_u,
    ?_, ?_, ?_⟩
  · intro c hc ε hε
    obtain ⟨hsol, hsec, htend, hdec, herr⟩ := hs_prop c hc ε hε
    refine ⟨fun t ↦ ?_, by simpa [γ_u, ℓ_rev, S_clm] using hsec, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h1 : HasDerivAt (fun s ↦ γ_s c ε (-s))
          (-1 • (planarSecondOrderField f (γ_s c ε (-t)) + (0, h_rev c ε (γ_s c ε (-t))))) t := by
        simpa [Function.comp_def] using (hsol (-t)).scomp t (hasDerivAt_neg t)
      refine (S_clm.hasFDerivAt.comp_hasDerivAt t h1).congr_deriv ?_
      change S_clm (-1 • (planarSecondOrderField f (γ_s c ε (-t)) +
          (0, h_rev c ε (γ_s c ε (-t))))) =
        planarSecondOrderField f (γ_u c ε t) + (0, h c ε (γ_u c ε t))
      ext <;> simp [γ_u, h_rev, S_clm, reflectVel_apply, planarSecondOrderField_def]
    · have h0 := reflectVel.continuous.tendsto (z_star, 0)
      rw [show reflectVel (z_star, 0) = (z_star, 0) by simp [reflectVel_apply]] at h0
      exact h0.comp (htend.comp tendsto_neg_atBot_atTop)
    · rw [show γ_u c ε t - (z_star, 0) = reflectVel (γ_s c ε (-t) - (z_star, 0)) by
        ext <;> simp [γ_u, reflectVel_apply], reflectVel.norm_map,
        show (ω / 2) * t = -(ω / 2) * -t by ring]
      exact hdec (-t) (neg_nonneg.2 ht)
    · rw [show γ_u c ε t - Γ t = reflectVel (γ_s c ε (-t) - Γ_rev (-t)) by
        ext <;> simp [γ_u, Γ_rev, reflectVel_apply]; ring, reflectVel.norm_map]
      exact herr (-t) (neg_nonneg.2 ht)
  · intro c' hc' c'' hc'' ε hε t ht
    rw [show γ_u c' ε t - γ_u c'' ε t = reflectVel (γ_s c' ε (-t) - γ_s c'' ε (-t)) by
      ext <;> simp [γ_u, reflectVel_apply]; ring, reflectVel.norm_map]
    exact hs_lip c' hc' c'' hc'' ε hε (-t) (neg_nonneg.2 ht)
  · intro c hc ε hε γ' hγ'_sol hγ'_sec hγ'_tube t ht
    let γ'_rev : ℝ → ℝ × ℝ := fun s ↦ reflectVel (γ' (-s))
    have hrev_sol : ∀ s : ℝ, 0 ≤ s → HasDerivAt γ'_rev
        (planarSecondOrderField f (γ'_rev s) + (0, h_rev c ε (γ'_rev s))) s := fun s hs ↦ by
      have h1 : HasDerivAt (fun u ↦ γ' (-u))
          (-1 • (planarSecondOrderField f (γ' (-s)) + (0, h c ε (γ' (-s))))) s := by
        simpa [Function.comp_def] using
          (hγ'_sol (-s) (neg_nonpos.2 hs)).scomp s (hasDerivAt_neg s)
      refine (S_clm.hasFDerivAt.comp_hasDerivAt s h1).congr_deriv ?_
      change S_clm (-1 • (planarSecondOrderField f (γ' (-s)) + (0, h c ε (γ' (-s))))) =
        planarSecondOrderField f (γ'_rev s) + (0, h_rev c ε (γ'_rev s))
      ext <;> simp [γ'_rev, h_rev, S_clm, reflectVel_apply, planarSecondOrderField_def]
    have heq := hs_uniq c hc ε hε γ'_rev hrev_sol
      (by simpa [ℓ_rev, S_clm, γ'_rev, reflectVel_apply] using hγ'_sec)
      (fun s hs ↦ by
        rw [show γ'_rev s - Γ_rev s = reflectVel (γ' (-s) - Γ (-s)) by
          ext <;> simp [γ'_rev, Γ_rev, reflectVel_apply]; ring, reflectVel.norm_map]
        exact hγ'_tube (-s) (by simpa using hs)) (-t) (neg_nonneg.2 ht)
    have happly := congrArg reflectVel heq
    simpa [γ'_rev, γ_u, reflectVel_apply] using happly

end PerturbedBranches

end Dynamics
