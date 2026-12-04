/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.ResolventSpaces

import PaperLib.Analysis.StokesOseenExterior.EnergyIdentity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.MeasureTheory.Function.LocallyAEConst

/-!
# Pure-Stokes Exterior Uniqueness (Conjunct 3)

This module proves Conjunct 3 of `TauCeti.PDE.exterior_sobolev_and_helmholtz_stokes_uniqueness`:
every strong homogeneous pure-Stokes ($\lambda = 0$) rotating resolvent solution $(v, p)$ on a
connected $C^{1, 1}$ exterior domain $\Omega \subset \mathbb{R}^3$ with zero Dirichlet trace in
$W^{1, q}(\Omega)$ ($q > 1$) and $v \in L^r(\Omega)$ ($r \ge 1$) vanishes almost everywhere on
$\Omega$ together with its gradient $Dv$, Hessian $D^2 v$, and pressure gradient $Dp$.
-/

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal

section StokesUniquenessProof

open PaperLib.Analysis.StokesOseenExterior

/-! ### Part 1: Smooth radial potential for canceling `a₀ ‖x‖⁻¹` -/

private noncomputable def radialInvIntegrand (s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then 0 else deriv (radialUnitBump : ℝ → ℝ) s / Real.sqrt s

private lemma radialInvIntegrand_eq_zero_of_lt_one {s : ℝ} (hs : s < 1) :
    radialInvIntegrand s = 0 := by
  unfold radialInvIntegrand
  split_ifs with hle
  · rfl
  · push Not at hle
    have hev : (radialUnitBump : ℝ → ℝ) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
      filter_upwards [(isOpen_Ioo (a := (0 : ℝ)) (b := 1)).mem_nhds ⟨by linarith, hs⟩] with t ht
      apply radialUnitBump.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.le
    rw [hev.deriv_eq, deriv_const, zero_div]

private lemma radialInvIntegrand_eq_zero_of_gt_four {s : ℝ} (hs : 4 < s) :
    radialInvIntegrand s = 0 := by
  unfold radialInvIntegrand
  split_ifs with hle
  · rfl
  · have hev : (radialUnitBump : ℝ → ℝ) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
      have ht4 : 4 < t := ht
      apply radialUnitBump.zero_of_le_dist
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < t)]
      exact ht4.le
    rw [hev.deriv_eq, deriv_const, zero_div]

private lemma contDiff_radialInvIntegrand : ContDiff ℝ ∞ radialInvIntegrand := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : s < 1
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hs] with t ht
    exact radialInvIntegrand_eq_zero_of_lt_one ht
  · push Not at hs
    have hd : ContDiffAt ℝ ∞ (deriv (radialUnitBump : ℝ → ℝ)) s :=
      ((contDiff_infty_iff_deriv.1 radialUnitBump.contDiff).2).contDiffAt
    have hsq : ContDiffAt ℝ ∞ Real.sqrt s := Real.contDiffAt_sqrt (by linarith)
    have hdiv : ContDiffAt ℝ ∞ (fun t ↦ deriv (radialUnitBump : ℝ → ℝ) t / Real.sqrt t) s :=
      hd.div hsq (Real.sqrt_pos.2 (by linarith)).ne'
    refine hdiv.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds (by linarith : (1 / 2 : ℝ) < s)] with t ht
    have hnot : ¬ (t ≤ 1 / 2) := not_le.2 ht
    simp only [radialInvIntegrand, hnot, ite_false]

private lemma radialInvIntegrand_eq_zero_of_ge_four {s : ℝ} (hs : 4 ≤ s) :
    radialInvIntegrand s = 0 := by
  by_cases hgt : 4 < s
  · exact radialInvIntegrand_eq_zero_of_gt_four hgt
  · have hs4 : s = 4 := le_antisymm (not_lt.1 hgt) hs
    subst hs4
    have hseq : Tendsto (fun n : ℕ ↦ (4 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 4) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero] using (tendsto_const_nhds (x := (4 : ℝ))).add h0
    have hlim1 := (contDiff_radialInvIntegrand.continuous.tendsto 4).comp hseq
    have hlim0 : Tendsto (fun n : ℕ ↦ radialInvIntegrand (4 + 1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun n ↦ by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact (radialInvIntegrand_eq_zero_of_gt_four (by linarith)).symm
    exact tendsto_nhds_unique hlim1 hlim0

private noncomputable def radialInvProfile (s : ℝ) : ℝ :=
  ∫ t in (5 : ℝ)..s, radialInvIntegrand t

private lemma hasDerivAt_radialInvProfile (s : ℝ) :
    HasDerivAt radialInvProfile (radialInvIntegrand s) s :=
  intervalIntegral.integral_hasDerivAt_right
    (contDiff_radialInvIntegrand.continuous.intervalIntegrable 5 s)
    (contDiff_radialInvIntegrand.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_radialInvIntegrand.continuous.continuousAt

private lemma contDiff_radialInvProfile : ContDiff ℝ ∞ radialInvProfile := by
  refine contDiff_infty_iff_deriv.2 ⟨fun s ↦ (hasDerivAt_radialInvProfile s).differentiableAt, ?_⟩
  have hEq : deriv radialInvProfile = radialInvIntegrand :=
    funext fun s ↦ (hasDerivAt_radialInvProfile s).deriv
  rw [hEq]
  exact contDiff_radialInvIntegrand

private lemma radialInvProfile_eq_zero_of_ge_four {s : ℝ} (hs : 4 ≤ s) :
    radialInvProfile s = 0 := by
  unfold radialInvProfile
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_]
  · simp
  · rw [Set.mem_uIcc] at ht
    exact radialInvIntegrand_eq_zero_of_ge_four (by
      rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith)

private lemma exists_radialInvPotential {R : ℝ} (hR : 0 < R) :
    ∃ ψ : Euclid3 → ℝ,
      IsSmoothCompactSupportedOn (ball (0 : Euclid3) (3 * R)) ψ ∧
      ∀ (k : Fin 3) (x : Euclid3),
        partialDerivReal k ψ x = ‖x‖⁻¹ * partialDerivReal k (radialCutoff R) x := by
  let ψ : Euclid3 → ℝ := fun x ↦ R⁻¹ * radialInvProfile (‖x‖ ^ 2 / R ^ 2)
  refine ⟨ψ, ?_, fun k x ↦ ?_⟩
  · have hts : tsupport ψ ⊆ closedBall (0 : Euclid3) (2 * R) := by
      refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
      rw [mem_closedBall_zero_iff]
      by_contra hlt
      push Not at hlt
      have h4 : 4 ≤ ‖x‖ ^ 2 / R ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have hsq : (2 * R) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hlt.le 2
        linarith
      exact hx (by simp [ψ, radialInvProfile_eq_zero_of_ge_four h4])
    refine ⟨(isCompact_closedBall (0 : Euclid3) (2 * R)).of_isClosed_subset
        (isClosed_tsupport _) hts,
      contDiff_const.mul (contDiff_radialInvProfile.comp
        ((contDiff_id.norm_sq ℝ).div_const (R ^ 2))),
      hts.trans (closedBall_subset_ball (by linarith))⟩
  · have hpd : partialDerivReal k ψ x =
        R⁻¹ * (radialInvIntegrand (‖x‖ ^ 2 / R ^ 2) * (2 * x k / R ^ 2)) := by
      have hg_cd : ContDiff ℝ ∞ (fun y : Euclid3 ↦ radialInvProfile (‖y‖ ^ 2 / R ^ 2)) :=
        contDiff_radialInvProfile.comp ((contDiff_id.norm_sq ℝ).div_const (R ^ 2))
      have h1 : partialDerivReal k (fun y : Euclid3 ↦ R⁻¹ * radialInvProfile (‖y‖ ^ 2 / R ^ 2)) x =
          R⁻¹ * partialDerivReal k (fun y : Euclid3 ↦ radialInvProfile (‖y‖ ^ 2 / R ^ 2)) x := by
        rw [partialDerivReal_mul_eq (f := fun _ ↦ R⁻¹)
          (g := fun y : Euclid3 ↦ radialInvProfile (‖y‖ ^ 2 / R ^ 2)) contDiff_const hg_cd k x]
        have h0 : partialDerivReal k (fun _ : Euclid3 ↦ R⁻¹) x = 0 := by
          simp [partialDerivReal_apply]
        rw [h0, zero_mul, zero_add]
      change partialDerivReal k (fun y : Euclid3 ↦ R⁻¹ * radialInvProfile (‖y‖ ^ 2 / R ^ 2)) x = _
      rw [h1, partialDerivReal_radial_comp contDiff_radialInvProfile R k x,
        (hasDerivAt_radialInvProfile _).deriv]
    rw [hpd]
    by_cases hlt : ‖x‖ < R
    · have hlt1 : ‖x‖ ^ 2 / R ^ 2 < 1 := by
        rw [div_lt_one (by positivity)]
        exact pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
      rw [radialInvIntegrand_eq_zero_of_lt_one hlt1,
        partialDerivReal_radialCutoff_eq_zero_of_lt hR k hlt]
      ring
    · push Not at hlt
      have hge1 : 1 ≤ ‖x‖ ^ 2 / R ^ 2 := by
        rw [one_le_div (by positivity)]
        exact pow_le_pow_left₀ hR.le hlt 2
      have hnot : ¬ (‖x‖ ^ 2 / R ^ 2 ≤ 1 / 2) := by linarith
      have hsqrt : Real.sqrt (‖x‖ ^ 2 / R ^ 2) = ‖x‖ / R := by
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hR.le]
      simp only [radialInvIntegrand, hnot, ite_false, hsqrt, partialDerivReal_radialCutoff]
      have hx_ne : ‖x‖ ≠ 0 := (lt_of_lt_of_le hR hlt).ne'
      have hR_ne : R ≠ 0 := hR.ne'
      field_simp [hx_ne, hR_ne]

/-! ### Part 2: Annulus $O(R^{-1})$ estimate and vanishing of $Dv$ -/

private lemma norm_presRem_gradCutoff_v_le {R₁ R C₁ C_v C_p : ℝ} {x : Euclid3}
    (hR : 0 < R) (hR_ge : R₁ ≤ R) (hC₁ : 0 < C₁) (hCv : 0 < C_v) (hCp : 0 < C_p)
    (hχ_d1 : ∀ k : Fin 3, |partialDerivReal k (radialCutoff R) x| ≤ C₁ / R)
    {pHx c a₀ : ℂ} {vx : Vec3C}
    (hp : R₁ ≤ ‖x‖ → ‖pHx - c - a₀ * ((‖x‖⁻¹ : ℝ) : ℂ)‖ ≤ C_p * ‖x‖ ^ (-2 : ℤ))
    (hv : R₁ ≤ ‖x‖ → ‖vx‖ ≤ C_v * ‖x‖⁻¹) (hlt : R ≤ ‖x‖) :
    ‖(pHx - c - a₀ * ((‖x‖⁻¹ : ℝ) : ℂ)) *
        ∑ j : Fin 3, (partialDerivReal j (radialCutoff R) x : ℂ) * starRingEnd ℂ (vx j)‖ ≤
      3 * (C_p / R ^ 2) * (C₁ / R) * (C_v / R) := by
  have h1 : ‖pHx - c - a₀ * ((‖x‖⁻¹ : ℝ) : ℂ)‖ ≤ C_p / R ^ 2 := by
    refine (hp (hR_ge.trans hlt)).trans ?_
    rw [zpow_neg, zpow_two, ← sq, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hCp.le (by positivity) (pow_le_pow_left₀ hR.le hlt 2)
  have h2 : ‖vx‖ ≤ C_v / R := by
    refine (hv (hR_ge.trans hlt)).trans ?_
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hCv.le hR hlt
  have h3 : ‖∑ j : Fin 3, (partialDerivReal j (radialCutoff R) x : ℂ) * starRingEnd ℂ (vx j)‖ ≤
      3 * (C₁ / R) * (C_v / R) := by
    calc ‖∑ j : Fin 3, (partialDerivReal j (radialCutoff R) x : ℂ) * starRingEnd ℂ (vx j)‖
        ≤ ∑ j : Fin 3, ‖(partialDerivReal j (radialCutoff R) x : ℂ) * starRingEnd ℂ (vx j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, (C₁ / R) * (C_v / R) := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
          exact mul_le_mul (hχ_d1 j) ((norm_proj_le_vec3C vx j).trans h2)
            (norm_nonneg _) (by positivity)
      _ = 3 * (C₁ / R) * (C_v / R) := by simp [Finset.sum_const]; ring
  rw [norm_mul]
  calc ‖pHx - c - a₀ * ((‖x‖⁻¹ : ℝ) : ℂ)‖ *
        ‖∑ j : Fin 3, (partialDerivReal j (radialCutoff R) x : ℂ) * starRingEnd ℂ (vx j)‖
      ≤ (C_p / R ^ 2) * (3 * (C₁ / R) * (C_v / R)) :=
        mul_le_mul h1 h3 (norm_nonneg _) (by positivity)
    _ = 3 * (C_p / R ^ 2) * (C₁ / R) * (C_v / R) := by ring

private lemma abs_laplacian_radialCutoff_mul_sq_le {R₁ R C₂ C_v : ℝ} {x : Euclid3}
    (hR : 0 < R) (hR_ge : R₁ ≤ R) (hC₂ : 0 < C₂) (hCv : 0 < C_v)
    (hχ_d2 : ∀ k : Fin 3,
      |partialDerivReal k (partialDerivReal k (radialCutoff R)) x| ≤ C₂ / R ^ 2)
    {vx : Vec3C} (hv : R₁ ≤ ‖x‖ → ‖vx‖ ≤ C_v * ‖x‖⁻¹) (hlt : R ≤ ‖x‖) :
    |(∑ k : Fin 3, partialDerivReal k (partialDerivReal k (radialCutoff R)) x) * ‖vx‖ ^ 2| ≤
      3 * (C₂ / R ^ 2) * (C_v / R) ^ 2 := by
  have h1 : |∑ k : Fin 3, partialDerivReal k (partialDerivReal k (radialCutoff R)) x| ≤
      3 * (C₂ / R ^ 2) := by
    calc |∑ k : Fin 3, partialDerivReal k (partialDerivReal k (radialCutoff R)) x|
        ≤ ∑ k : Fin 3, |partialDerivReal k (partialDerivReal k (radialCutoff R)) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin 3, C₂ / R ^ 2 := Finset.sum_le_sum fun k _ ↦ hχ_d2 k
      _ = 3 * (C₂ / R ^ 2) := by simp [Finset.sum_const]
  have h2 : ‖vx‖ ≤ C_v / R := by
    refine (hv (hR_ge.trans hlt)).trans ?_
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hCv.le hR hlt
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖vx‖)]
  exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg _) (by positivity)

private lemma grad_ae_eq_zero_of_far_field_decay {Ω : Set Euclid3}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) {q r om s : ℝ}
    (hq1 : 1 < q) (hr1 : 1 ≤ r)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    {p : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C}
    (hsol : IsDistributionalOseenResolventOn Ω 0 om s 0 v p)
    (htrace : HasZeroDirichletTraceOn Ω q v Dv)
    (hhess : HasWeakSpatialHessVec Ω v Dv D2v) (hgradp : HasWeakGradScalarOn Ω p Dp)
    (hD2vq : MemLp D2v (ENNReal.ofReal q) (volume.restrict Ω))
    (hDpq : MemLp Dp (ENNReal.ofReal q) (volume.restrict Ω))
    (hvr : MemLp v (ENNReal.ofReal r) (volume.restrict Ω)) :
    Dv =ᵐ[volume.restrict Ω] 0 := by
  obtain ⟨pH, _, c, a₀, R₁, C_v, C_p, hR₁, hCv, hCp, hcompl, hpH_ae, _, _, hpH_dec, hv_dec⟩ :=
    PaperLib.Analysis.StokesOseenExterior.exterior_stokes_far_field_decay
      hΩ hq1 hr1 hsol htrace hhess hgradp hD2vq hDpq hvr
  obtain ⟨hdiv_ae, _⟩ := strong_oseen_pde_ae hΩ.isOpen hsol hhess hgradp
  obtain ⟨C₁, C₂, hC₁, hC₂, hχ_db⟩ := exists_deriv_bounds_radialCutoff
  let V₁ : ℝ := (volume (ball (0 : Euclid3) 1)).toReal
  have hV₁_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
  let K : ℝ := (12 * C₂ * C_v ^ 2 + 24 * C_p * C₁ * C_v) * V₁
  have hK_nn : 0 ≤ K := by positivity
  have hEnergy_le : ∀ R : ℝ, R₁ ≤ R →
      ∫ x in truncatedDomain Ω (3 * R), radialCutoff R x * ‖Dv x‖ ^ 2 ≤ K / R := by
    intro R hR_ge
    have hR : 0 < R := lt_of_lt_of_le hR₁ hR_ge
    let Ω3R := truncatedDomain Ω (3 * R)
    set μ := volume.restrict Ω3R
    let χ := radialCutoff R
    have hΩ3R_sub : Ω3R ⊆ Ω := fun x hx ↦ (mem_truncatedDomain.1 hx).1
    have hfin3 : IsFiniteMeasure μ := ⟨by
      rw [Measure.restrict_apply_univ]; exact volume_truncatedDomain_lt_top Ω (3 * R)⟩
    have hvol2 : (volume (ball (0 : Euclid3) (2 * R))).toReal = 8 * R ^ 3 * V₁ := by
      have hfd : Module.finrank ℝ Euclid3 = 3 := by simp
      rw [Measure.addHaar_ball_of_pos volume (0 : Euclid3) (by positivity : 0 < 2 * R), hfd,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      dsimp only [V₁]; ring
    have hvol_ann :
        (volume (Ω3R ∩ closedBall (0 : Euclid3) (2 * R))).toReal ≤ 8 * R ^ 3 * V₁ := by
      rw [← hvol2]
      refine ENNReal.toReal_mono measure_ball_lt_top.ne ?_
      exact (measure_mono inter_subset_right).trans
        (le_of_eq (Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : Euclid3) (2 * R)))
    rw [energy_identity_radialCutoff hΩ hq1 hr1 hR₁ hR_ge hcompl hsol htrace hhess hgradp
      hD2vq hDpq hvr hpH_ae (c := c)]
    have hcompl5 : (closedBall (0 : Euclid3) (5 * R))ᶜ ⊆ Ω := fun x hx ↦
      hcompl fun hle ↦ hx (closedBall_subset_closedBall (by linarith) hle)
    obtain ⟨c', hv6_10, _, hp2_10, _, _⟩ := local_L2_regularity_truncatedDomain hΩ
      (by positivity : 0 < 5 * R) hcompl5 hq1 hr1 hsol htrace hhess hgradp hD2vq hDpq hvr
    have hsub3_10 : Ω3R ⊆ truncatedDomain Ω (2 * (5 * R)) := fun x hx ↦
      mem_truncatedDomain.2
        ⟨(mem_truncatedDomain.1 hx).1, by linarith [(mem_truncatedDomain.1 hx).2]⟩
    have hv2_3 : MemLp v 2 μ := by
      have hfin10 : IsFiniteMeasure (volume.restrict (truncatedDomain Ω (2 * (5 * R)))) := ⟨by
        rw [Measure.restrict_apply_univ]; exact volume_truncatedDomain_lt_top Ω _⟩
      exact (hv6_10.mono_exponent (by
        rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal (by norm_num))).mono_measure
        (Measure.restrict_mono hsub3_10 le_rfl)
    have hp2_3 : MemLp (fun x ↦ pH x - c) 2 μ := by
      have h1 : MemLp (fun x ↦ p x - c') 2 μ :=
        hp2_10.mono_measure (Measure.restrict_mono hsub3_10 le_rfl)
      refine (h1.add (memLp_const (c' - c))).ae_eq ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hΩ3R_sub hpH_ae] with x hx
      simp only [Pi.add_apply, hx]; ring
    have hpres_cancel : ∫ x in Ω3R, (pH x - c) *
        ∑ j : Fin 3, (partialDerivReal j χ x : ℂ) * starRingEnd ℂ (v x j) =
        ∫ x in Ω3R, (pH x - c - a₀ * ((‖x‖⁻¹ : ℝ) : ℂ)) *
          ∑ j : Fin 3, (partialDerivReal j χ x : ℂ) * starRingEnd ℂ (v x j) := by
      obtain ⟨ψ, hψ_supp, hψ_pd⟩ := exists_radialInvPotential hR
      have hEq_inv : (fun x ↦ a₀ * ((‖x‖⁻¹ : ℝ) : ℂ) *
          ∑ j : Fin 3, (partialDerivReal j χ x : ℂ) * starRingEnd ℂ (v x j)) =
          fun x ↦ a₀ * starRingEnd ℂ
            (∑ j : Fin 3, v x j * (partialDerivReal j ψ x : ℂ)) := by
        funext x
        rw [map_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hψ_pd j x, map_mul, Complex.conj_ofReal]; push_cast; ring
      have hvψ_int : Integrable (fun x ↦
          ∑ j : Fin 3, v x j * (partialDerivReal j ψ x : ℂ)) μ := by
        refine integrable_finsetSum _ fun j _ ↦ ?_
        have hpd := hψ_supp.partialDerivReal j
        obtain ⟨M, hM⟩ := hpd.2.1.continuous.bounded_above_of_compact_support hpd.1
        exact ((memLp_bounded_real_mul_two (le_max_right M 0)
          hpd.2.1.continuous.aestronglyMeasurable
          (ae_of_all _ fun x ↦ (Real.norm_eq_abs _ ▸ hM x).trans (le_max_left _ _))
          (memLp_piLp_apply hv2_3 j)).ae_eq
          (ae_of_all _ fun x ↦ mul_comm _ _)).integrable one_le_two
      have hzero_inv : ∫ x in Ω3R, a₀ * ((‖x‖⁻¹ : ℝ) : ℂ) *
          ∑ j : Fin 3, (partialDerivReal j χ x : ℂ) * starRingEnd ℂ (v x j) = 0 := by
        rw [hEq_inv, integral_const_mul]
        rw [show (∫ x in Ω3R, starRingEnd ℂ
              (∑ j : Fin 3, v x j * (partialDerivReal j ψ x : ℂ))) =
            starRingEnd ℂ (∫ x in Ω3R,
              ∑ j : Fin 3, v x j * (partialDerivReal j ψ x : ℂ)) from
          Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hvψ_int]
        rw [setIntegral_sum_mul_partialDeriv_eq_zero_of_hasZeroDirichletTraceOn hq1 (by positivity)
          htrace (ae_restrict_of_ae_restrict_of_subset hΩ3R_sub hdiv_ae) hψ_supp]
        simp
      have hint_inv : Integrable (fun x ↦ a₀ * ((‖x‖⁻¹ : ℝ) : ℂ) *
          ∑ j : Fin 3, (partialDerivReal j χ x : ℂ) * starRingEnd ℂ (v x j)) μ := by
        rw [hEq_inv]
        exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp hvψ_int).const_mul a₀
      have hint_rem : Integrable (fun x ↦ (pH x - c - a₀ * ((‖x‖⁻¹ : ℝ) : ℂ)) *
          ∑ j : Fin 3, (partialDerivReal j χ x : ℂ) * starRingEnd ℂ (v x j)) μ := by
        have hmeas_sum : AEStronglyMeasurable (fun x ↦
            ∑ j : Fin 3, (partialDerivReal j χ x : ℂ) * starRingEnd ℂ (v x j)) μ :=
          Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
            (Complex.continuous_ofReal.comp
              ((isSmoothCompactSupportedOn_radialCutoff hR).partialDerivReal
                j).2.1.continuous).aestronglyMeasurable.mul
              (memLp_conj_two (memLp_piLp_apply hv2_3 j)).aestronglyMeasurable
        have hmeas_pH : AEStronglyMeasurable (fun x ↦ pH x - c - a₀ * ((‖x‖⁻¹ : ℝ) : ℂ)) μ :=
          hp2_3.aestronglyMeasurable.sub (aestronglyMeasurable_const.mul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable
              continuous_norm.measurable.inv.aestronglyMeasurable))
        refine (integrable_const (3 * (C_p / R ^ 2) * (C₁ / R) * (C_v / R))).mono'
          (hmeas_pH.mul hmeas_sum) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hΩ3R_sub hv_dec] with x hvx
        by_cases hlt : ‖x‖ < R
        · have h0 : ∑ j : Fin 3, (partialDerivReal j χ x : ℂ) * starRingEnd ℂ (v x j) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              rw [partialDerivReal_radialCutoff_eq_zero_of_lt hR j hlt]; simp
          rw [h0, mul_zero, norm_zero]; positivity
        · exact norm_presRem_gradCutoff_v_le hR hR_ge hC₁ hCv hCp (hχ_db hR x).1
            (hpH_dec x) hvx (not_lt.1 hlt)
      have hadd := integral_add hint_rem hint_inv
      rw [hzero_inv, add_zero] at hadd
      rw [← hadd]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rw [hpres_cancel]
    let A := Ω3R ∩ closedBall (0 : Euclid3) (2 * R)
    have hA_meas : MeasurableSet A :=
      (isOpen_truncatedDomain hΩ.isOpen (3 * R)).measurableSet.inter
        isClosed_closedBall.measurableSet
    have hTermA : (1 / 2 : ℝ) * (∫ x in Ω3R,
        (∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x) * ‖v x‖ ^ 2) ≤
        12 * C₂ * C_v ^ 2 * V₁ / R := by
      have hbd_A : ∀ᵐ x ∂μ,
          (∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x) * ‖v x‖ ^ 2 ≤
            A.indicator (fun _ ↦ 3 * (C₂ / R ^ 2) * (C_v / R) ^ 2) x := by
        filter_upwards [ae_restrict_mem (isOpen_truncatedDomain hΩ.isOpen (3 * R)).measurableSet,
          ae_restrict_of_ae_restrict_of_subset hΩ3R_sub hv_dec] with x hxΩ hvx
        by_cases hlt : ‖x‖ < R
        · have h0 : ∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x = 0 :=
            Finset.sum_eq_zero fun k _ ↦ partialDerivReal_twice_radialCutoff_eq_zero_of_lt hR k hlt
          rw [h0, zero_mul]; exact indicator_nonneg (fun _ _ ↦ by positivity) x
        · by_cases hgt : 2 * R < ‖x‖
          · have h0 : ∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x = 0 :=
              Finset.sum_eq_zero fun k _ ↦
                partialDerivReal_twice_radialCutoff_eq_zero_of_gt hR k hgt
            rw [h0, zero_mul]; exact indicator_nonneg (fun _ _ ↦ by positivity) x
          · rw [indicator_of_mem
              (show x ∈ A from ⟨hxΩ, mem_closedBall_zero_iff.2 (not_lt.1 hgt)⟩)]
            exact (le_abs_self _).trans
              (abs_laplacian_radialCutoff_mul_sq_le hR hR_ge hC₂ hCv (hχ_db hR x).2 hvx
                (not_lt.1 hlt))
      have hint_lhs : Integrable (fun x ↦
          (∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x) * ‖v x‖ ^ 2) μ := by
        have hmeas : AEStronglyMeasurable (fun x ↦
            (∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x) * ‖v x‖ ^ 2) μ :=
          ((continuous_finsetSum _ fun k _ ↦
            (((isSmoothCompactSupportedOn_radialCutoff hR).partialDerivReal k).partialDerivReal
              k).2.1.continuous).aestronglyMeasurable).mul
            (hv2_3.aestronglyMeasurable.norm.pow 2)
        refine (integrable_const (3 * (C₂ / R ^ 2) * (C_v / R) ^ 2)).mono' hmeas ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hΩ3R_sub hv_dec] with x hvx
        by_cases hlt : ‖x‖ < R
        · have h0 : ∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x = 0 :=
            Finset.sum_eq_zero fun k _ ↦ partialDerivReal_twice_radialCutoff_eq_zero_of_lt hR k hlt
          rw [h0, zero_mul, norm_zero]; positivity
        · rw [Real.norm_eq_abs]
          exact abs_laplacian_radialCutoff_mul_sq_le hR hR_ge hC₂ hCv (hχ_db hR x).2 hvx
            (not_lt.1 hlt)
      have hle := integral_mono_ae hint_lhs ((integrable_const _).indicator hA_meas) hbd_A
      rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul, Measure.real_def] at hle
      dsimp only [μ] at hle
      rw [Measure.restrict_apply hA_meas, Set.inter_eq_left.2 inter_subset_left] at hle
      refine (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 2)).trans ?_
      have hle2 : (1 / 2 : ℝ) * ((volume A).toReal * (3 * (C₂ / R ^ 2) * (C_v / R) ^ 2)) ≤
          (1 / 2 : ℝ) * ((8 * R ^ 3 * V₁) * (3 * (C₂ / R ^ 2) * (C_v / R) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hvol_ann (by positivity)) (by positivity)
      refine hle2.trans_eq ?_
      have hR_ne : R ≠ 0 := hR.ne'
      field_simp [hR_ne]; ring
    have hTermB : (∫ x in Ω3R, (pH x - c - a₀ * ((‖x‖⁻¹ : ℝ) : ℂ)) *
        ∑ j : Fin 3, (partialDerivReal j χ x : ℂ) * starRingEnd ℂ (v x j)).re ≤
        24 * C_p * C₁ * C_v * V₁ / R := by
      refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
      have hbd_B : ∀ᵐ x ∂μ,
          ‖(pH x - c - a₀ * ((‖x‖⁻¹ : ℝ) : ℂ)) *
              ∑ j : Fin 3, (partialDerivReal j χ x : ℂ) * starRingEnd ℂ (v x j)‖ ≤
            A.indicator (fun _ ↦ 3 * (C_p / R ^ 2) * (C₁ / R) * (C_v / R)) x := by
        filter_upwards [ae_restrict_mem (isOpen_truncatedDomain hΩ.isOpen (3 * R)).measurableSet,
          ae_restrict_of_ae_restrict_of_subset hΩ3R_sub hv_dec] with x hxΩ hvx
        by_cases hlt : ‖x‖ < R
        · have h0 : ∑ j : Fin 3, (partialDerivReal j χ x : ℂ) * starRingEnd ℂ (v x j) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              rw [partialDerivReal_radialCutoff_eq_zero_of_lt hR j hlt]; simp
          rw [h0, mul_zero, norm_zero]; exact indicator_nonneg (fun _ _ ↦ by positivity) x
        · by_cases hgt : 2 * R < ‖x‖
          · have h0 : ∑ j : Fin 3, (partialDerivReal j χ x : ℂ) * starRingEnd ℂ (v x j) = 0 :=
              Finset.sum_eq_zero fun j _ ↦ by
                rw [partialDerivReal_radialCutoff_eq_zero_of_gt hR j hgt]; simp
            rw [h0, mul_zero, norm_zero]; exact indicator_nonneg (fun _ _ ↦ by positivity) x
          · rw [indicator_of_mem
              (show x ∈ A from ⟨hxΩ, mem_closedBall_zero_iff.2 (not_lt.1 hgt)⟩)]
            exact norm_presRem_gradCutoff_v_le hR hR_ge hC₁ hCv hCp (hχ_db hR x).1
              (hpH_dec x) hvx (not_lt.1 hlt)
      have hle := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        ((integrable_const _).indicator hA_meas) hbd_B
      rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul, Measure.real_def] at hle
      dsimp only [μ] at hle
      rw [Measure.restrict_apply hA_meas, Set.inter_eq_left.2 inter_subset_left] at hle
      refine hle.trans ?_
      have hle2 : (volume A).toReal * (3 * (C_p / R ^ 2) * (C₁ / R) * (C_v / R)) ≤
          (8 * R ^ 3 * V₁) * (3 * (C_p / R ^ 2) * (C₁ / R) * (C_v / R)) :=
        mul_le_mul_of_nonneg_right hvol_ann (by positivity)
      refine hle2.trans_eq ?_
      have hR_ne : R ≠ 0 := hR.ne'
      field_simp [hR_ne]; ring
    calc (1 / 2 : ℝ) * (∫ x in Ω3R,
            (∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x) * ‖v x‖ ^ 2) +
          (∫ x in Ω3R, (pH x - c - a₀ * ((‖x‖⁻¹ : ℝ) : ℂ)) *
            ∑ j : Fin 3, (partialDerivReal j χ x : ℂ) * starRingEnd ℂ (v x j)).re
        ≤ 12 * C₂ * C_v ^ 2 * V₁ / R + 24 * C_p * C₁ * C_v * V₁ / R :=
          add_le_add hTermA hTermB
      _ = K / R := by dsimp only [K]; ring
  have hDv_trunc : ∀ M : ℝ, R₁ ≤ M →
      Dv =ᵐ[volume.restrict (truncatedDomain Ω M)] 0 := by
    intro M hM_ge
    have hM : 0 < M := lt_of_lt_of_le hR₁ hM_ge
    have hDv2_loc (R : ℝ) (hR_ge : R₁ ≤ R) :
        MemLp Dv 2 (volume.restrict (truncatedDomain Ω (3 * R))) := by
      have hR : 0 < R := lt_of_lt_of_le hR₁ hR_ge
      have hcompl5 : (closedBall (0 : Euclid3) (5 * R))ᶜ ⊆ Ω := fun x hx ↦
        hcompl fun hle ↦ hx (closedBall_subset_closedBall (by linarith) hle)
      obtain ⟨_, _, hDv2, _, _, _⟩ := local_L2_regularity_truncatedDomain hΩ
        (by positivity : 0 < 5 * R) hcompl5 hq1 hr1 hsol htrace hhess hgradp hD2vq hDpq hvr
      exact hDv2.mono_measure (Measure.restrict_mono (fun x hx ↦ mem_truncatedDomain.2
        ⟨(mem_truncatedDomain.1 hx).1, by linarith [(mem_truncatedDomain.1 hx).2]⟩) le_rfl)
    have hInt_zero : ∫ x in truncatedDomain Ω M, ‖Dv x‖ ^ 2 = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let R : ℝ := max M (K / ε + 1)
      have hR_ge_M : M ≤ R := le_max_left _ _
      have hR_ge_R₁ : R₁ ≤ R := hM_ge.trans hR_ge_M
      have hR_pos : 0 < R := lt_of_lt_of_le hM hR_ge_M
      have hKR : K / R ≤ ε := by
        rw [div_le_iff₀ hR_pos]
        have h1 : K / ε < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
        have h2 : K < ε * R := by have := (div_lt_iff₀ hε).1 h1; linarith
        exact h2.le
      have hDv2_3R := hDv2_loc R hR_ge_R₁
      have hsub : truncatedDomain Ω M ⊆ truncatedDomain Ω (3 * R) := fun x hx ↦
        mem_truncatedDomain.2 ⟨(mem_truncatedDomain.1 hx).1, by
          linarith [(mem_truncatedDomain.1 hx).2]⟩
      have hint_3R : Integrable (fun x ↦ radialCutoff R x * ‖Dv x‖ ^ 2)
          (volume.restrict (truncatedDomain Ω (3 * R))) :=
        hDv2_3R.norm.integrable_sq.mono'
          ((contDiff_radialCutoff R).continuous.aestronglyMeasurable.mul
            (hDv2_3R.aestronglyMeasurable.norm.pow 2))
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radialCutoff_nonneg R x),
              abs_of_nonneg (sq_nonneg _)]
            exact mul_le_of_le_one_left (sq_nonneg _) (radialCutoff_le_one R x))
      have hmono1 : ∫ x in truncatedDomain Ω M, ‖Dv x‖ ^ 2 =
          ∫ x in truncatedDomain Ω M, radialCutoff R x * ‖Dv x‖ ^ 2 := by
        refine setIntegral_congr_fun (isOpen_truncatedDomain hΩ.isOpen M).measurableSet
          fun x hx ↦ ?_
        rw [radialCutoff_eq_one_of_le hR_pos ((mem_truncatedDomain.1 hx).2.le.trans hR_ge_M),
          one_mul]
      calc ∫ x in truncatedDomain Ω M, ‖Dv x‖ ^ 2
          = ∫ x in truncatedDomain Ω M, radialCutoff R x * ‖Dv x‖ ^ 2 := hmono1
        _ ≤ ∫ x in truncatedDomain Ω (3 * R), radialCutoff R x * ‖Dv x‖ ^ 2 :=
            setIntegral_mono_set hint_3R
              (ae_of_all _ fun x ↦ mul_nonneg (radialCutoff_nonneg R x) (sq_nonneg _))
              (ae_of_all _ hsub)
        _ ≤ K / R := hEnergy_le R hR_ge_R₁
        _ ≤ ε := hKR
    have hDv2_M : MemLp Dv 2 (volume.restrict (truncatedDomain Ω M)) :=
      (hDv2_loc M hM_ge).mono_measure (Measure.restrict_mono (fun x hx ↦ mem_truncatedDomain.2
        ⟨(mem_truncatedDomain.1 hx).1, by linarith [(mem_truncatedDomain.1 hx).2]⟩) le_rfl)
    have hae_sq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      hDv2_M.norm.integrable_sq).1 hInt_zero
    exact hae_sq.mono fun x hx ↦ norm_eq_zero.1 (sq_eq_zero_iff.1 hx)
  have hall : ∀ n : ℕ,
      ∀ᵐ x ∂volume, x ∈ truncatedDomain Ω (max R₁ ((n : ℝ) + 1)) → Dv x = 0 :=
    fun n ↦ (ae_restrict_iff' (isOpen_truncatedDomain hΩ.isOpen _).measurableSet).1
      (hDv_trunc (max R₁ ((n : ℝ) + 1)) (le_max_left _ _))
  change ∀ᵐ x ∂(volume.restrict Ω), Dv x = 0
  rw [ae_restrict_iff' hΩ.isOpen.measurableSet]
  filter_upwards [ae_all_iff.2 hall] with x hx hxΩ
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact hx n (mem_truncatedDomain.2 ⟨hxΩ, lt_of_lt_of_le (lt_trans hn (lt_add_one _))
    (le_max_right _ _)⟩)

/-! ### Part 3: Connected-domain constancy, $L^r$ rigidity, and Conjunct 3 -/

private lemma ae_eq_const_of_hasWeakSpatialGradVec_zero {Ω : Set Euclid3}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) {v : Euclid3 → Vec3C}
    (hgrad : HasWeakSpatialGradVec Ω v 0)
    (hv_loc2 : ∀ x ∈ Ω, ∃ ρ : ℝ, 0 < ρ ∧ ball x ρ ⊆ Ω ∧
      MemLp v 2 (volume.restrict (ball x ρ))) :
    ∃ c_v : Vec3C, v =ᵐ[volume.restrict Ω] fun _ ↦ c_v := by
  have hcomp_const : ∀ (j : Fin 3) (isIm : Bool),
      ∃ c : ℝ, (fun x ↦ if isIm then (v x j).im else (v x j).re) =ᵐ[volume.restrict Ω]
        fun _ ↦ c := by
    intro j isIm
    let u : Euclid3 → ℝ := fun x ↦ if isIm then (v x j).im else (v x j).re
    have hweak_u : ∀ k : Fin 3,
        HasMultiIndexWeakDeriv Ω (unitMultiIndex k) u (fun _ ↦ (0 : ℝ)) :=
      fun k ↦ by
        cases isIm with
        | false => simpa [u] using (hgrad j k).1
        | true => simpa [u] using (hgrad j k).2
    refine hΩ.isConnected.isPreconnected.exists_ae_eq_const_of_forall_nhds
      (HereditarilyLindelofSpace.isLindelof _) fun x hx ↦ ?_
    obtain ⟨ρ, hρ, hball_sub, hv_ball⟩ := hv_loc2 x hx
    let B : TopologicalSpace.Opens Euclid3 := ⟨ball x ρ, isOpen_ball⟩
    have hu2 : MemLp u 2 (volume.restrict (B : Set Euclid3)) := by
      have hvj : MemLp (fun y ↦ v y j) 2 (volume.restrict (B : Set Euclid3)) :=
        memLp_piLp_apply hv_ball j
      cases isIm with
      | false =>
          exact hvj.mono (Complex.continuous_re.comp_aestronglyMeasurable hvj.aestronglyMeasurable)
            (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)
      | true =>
          exact hvj.mono (Complex.continuous_im.comp_aestronglyMeasurable hvj.aestronglyMeasurable)
            (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact Complex.abs_im_le_norm _)
    have hwf : HasWeakFDerivOn volume B u (fun _ ↦ innerSL ℝ (0 : Euclid3)) :=
      PaperLib.Analysis.StokesOseenExterior.hasWeakFDerivOn_of_hasMultiIndexWeakDeriv isOpen_ball
        (g := fun _ ↦ (0 : Euclid3)) fun k ↦ (hweak_u k).mono hball_sub
    have hwf_lp : HasWeakFDerivOn volume B (hu2.toLp u)
        (fun y ↦ innerSL ℝ (((0 : Lp Euclid3 2 (volume.restrict (B : Set Euclid3))) :
          Euclid3 → Euclid3) y)) :=
      (hwf.congr_ae hu2.coeFn_toLp.symm).congr_ae_deriv
        ((Lp.coeFn_zero Euclid3 2 (volume.restrict (B : Set Euclid3))).symm.mono fun y hy ↦ by
          change innerSL ℝ (0 : Euclid3) = innerSL ℝ _; rw [← hy]; rfl)
    let wB : W1p volume B 2 := W1p.mk (hu2.toLp u) 0 hwf_lp
    have hgw0 : W1p.gradient wB = 0 := W1p.gradient_mk _ _ _
    obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero
      (convex_ball x ρ).isPreconnected hgw0
    refine ⟨c, ball x ρ, ball_mem_nhds x hρ, ?_⟩
    filter_upwards [hc, hu2.coeFn_toLp] with y hy1 hy2
    have hv_eq : (W1p.value wB : Euclid3 → ℝ) y = (hu2.toLp u : Euclid3 → ℝ) y :=
      congrFun (congrArg (fun f : Lp ℝ 2 _ ↦ (f : Euclid3 → ℝ)) (W1p.value_mk _ _ _)) y
    change u y = c
    rw [← hy2, ← hv_eq, hy1]
  choose c_re hc_re using fun j ↦ hcomp_const j false
  choose c_im hc_im using fun j ↦ hcomp_const j true
  refine ⟨WithLp.toLp 2 fun j : Fin 3 ↦ (⟨c_re j, c_im j⟩ : ℂ), ?_⟩
  filter_upwards [ae_all_iff.2 hc_re, ae_all_iff.2 hc_im] with x hre him
  ext j
  apply Complex.ext
  · simpa using hre j
  · simpa using him j

/-- **Pure-Stokes ($\lambda = 0$) exterior resolvent uniqueness (Conjunct 3)**:
on any connected $C^{1, 1}$ exterior domain $\Omega \subset \mathbb{R}^3$, every strong
homogeneous $\lambda = 0$ rotating resolvent solution $(v, p)$ with zero Dirichlet trace in
$W^{1, q}(\Omega)$ ($q > 1$) and $v \in L^r(\Omega)$ ($r \ge 1$) vanishes almost everywhere
on $\Omega$ together with $Dv$, $D^2 v$, and $Dp$. -/
public theorem stokes_uniqueness_conjunct3
    {Ω : Set Euclid3} (hΩ : IsExteriorCkHolderDomain 1 1 Ω) :
    ∀ (q r om s : ℝ) (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C)
        (D2v : Euclid3 → Hess3C) (p : Euclid3 → ℂ) (Dp : Euclid3 → Vec3C),
      1 < q → 1 ≤ r → 0 ≤ om →
      IsDistributionalOseenResolventOn Ω 0 om s 0 v p →
      HasZeroDirichletTraceOn Ω q v Dv →
      HasWeakSpatialHessVec Ω v Dv D2v →
      HasWeakGradScalarOn Ω p Dp →
      MemLp D2v (ENNReal.ofReal q) (volume.restrict Ω) →
      MemLp (fun x ↦ (Complex.I * (s : ℂ)) • v x +
        (om : ℂ) • rotationalDriftVal x (v x) (Dv x))
        (ENNReal.ofReal q) (volume.restrict Ω) →
      MemLp Dp (ENNReal.ofReal q) (volume.restrict Ω) →
      MemLp v (ENNReal.ofReal r) (volume.restrict Ω) →
      v =ᵐ[volume.restrict Ω] 0 ∧
      Dv =ᵐ[volume.restrict Ω] 0 ∧
      D2v =ᵐ[volume.restrict Ω] 0 ∧
      Dp =ᵐ[volume.restrict Ω] 0 := by
  intro q r om s v Dv D2v p Dp hq1 hr1 _hom hsol htrace hhess hgradp hD2vq _hdrift hDpq hvr
  have hDv0 : Dv =ᵐ[volume.restrict Ω] 0 :=
    grad_ae_eq_zero_of_far_field_decay hΩ hq1 hr1 hsol htrace hhess hgradp hD2vq hDpq hvr
  obtain ⟨_, _, _, _, R₁, _, _, hR₁, _, _, hcompl, _, _, _, _, _⟩ :=
    PaperLib.Analysis.StokesOseenExterior.exterior_stokes_far_field_decay
      hΩ hq1 hr1 hsol htrace hhess hgradp hD2vq hDpq hvr
  have hv_loc2 : ∀ x ∈ Ω, ∃ ρ : ℝ, 0 < ρ ∧ ball x ρ ⊆ Ω ∧
      MemLp v 2 (volume.restrict (ball x ρ)) := by
    intro x hx
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hΩ.isOpen x hx
    let R : ℝ := max R₁ (‖x‖ + ρ + 1)
    have hR : 0 < R := lt_of_lt_of_le hR₁ (le_max_left _ _)
    have hcomplR : (closedBall (0 : Euclid3) R)ᶜ ⊆ Ω := fun y hy ↦
      hcompl fun hle ↦ hy (closedBall_subset_closedBall (le_max_left _ _) hle)
    obtain ⟨_, hv6, _, _, _, _⟩ := local_L2_regularity_truncatedDomain hΩ hR hcomplR hq1 hr1
      hsol htrace hhess hgradp hD2vq hDpq hvr
    have hfin : IsFiniteMeasure (volume.restrict (truncatedDomain Ω (2 * R))) := ⟨by
      rw [Measure.restrict_apply_univ]; exact volume_truncatedDomain_lt_top Ω (2 * R)⟩
    have hv2_2R : MemLp v 2 (volume.restrict (truncatedDomain Ω (2 * R))) :=
      hv6.mono_exponent (by
        rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal (by norm_num))
    have hsub : ball x ρ ⊆ truncatedDomain Ω (2 * R) := fun y hy ↦ by
      refine mem_truncatedDomain.2 ⟨hball hy, ?_⟩
      have hdist : ‖y - x‖ < ρ := by simpa [dist_eq_norm] using mem_ball.1 hy
      have hnorm : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
      have hle : ‖x‖ + ρ + 1 ≤ R := le_max_right _ _
      linarith
    exact ⟨ρ, hρ, hball, hv2_2R.mono_measure (Measure.restrict_mono hsub le_rfl)⟩
  obtain ⟨c_v, hv_const⟩ :=
    ae_eq_const_of_hasWeakSpatialGradVec_zero hΩ (hhess.1.congr_ae EventuallyEq.rfl hDv0) hv_loc2
  have hv0 : v =ᵐ[volume.restrict Ω] 0 :=
    ae_eq_zero_of_ae_eq_const_of_memLp_exterior (by omega) hΩ.isExteriorOpenSet
      (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top hvr hv_const
  have hD2v0 : D2v =ᵐ[volume.restrict Ω] 0 :=
    ((hhess.congr_ae hv0 EventuallyEq.rfl EventuallyEq.rfl).ae_eq hΩ.isOpen
      (hasWeakSpatialHessVec_zero Ω)).2
  obtain ⟨_, hmom_ae⟩ := strong_oseen_pde_ae hΩ.isOpen hsol hhess hgradp
  have hDp0 : Dp =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [hmom_ae, hv0, hDv0, hD2v0] with x hmom hvx hDvx hD2vx
    simp only [Pi.zero_apply] at hvx hDvx hD2vx ⊢
    simpa [hvx, hDvx, hD2vx] using hmom
  exact ⟨hv0, hDv0, hD2v0, hDp0⟩

end StokesUniquenessProof

end TauCeti.PDE
