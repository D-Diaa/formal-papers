/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PlanarPoisson.CauchyTransform
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Iterated Wirtinger Derivatives and Interior Jet Bootstrap for Exponential Elliptic Systems

This module defines the iterated complex-linear Wirtinger derivative `∂_z^m` and proves the
quantitative interior `C^m` jet bootstrap for exponential elliptic systems on bounded open subsets
of `ℂ`.

## Main declarations

* `PaperLib.PDE.PlanarPoisson.iteratedWirtingerDeriv`: iterated complex-linear Wirtinger
  derivative `∂_z^m F` with `iteratedWirtingerDeriv_def`, `iteratedWirtingerDeriv_zero`, and
  `iteratedWirtingerDeriv_succ`.
* `PaperLib.PDE.PlanarPoisson.interior_bootstrap_exp_elliptic_system`: quantitative interior `C^m`
  jet bootstrap on bounded open domains `Ω ⊆ ℂ`, establishing `C^{m+1}(Ω)` regularity of `U_{k,i}`,
  uniform `C^m(K)` decay of `g_{k,i} = exp (∑_j A_{ij} U_{k,j})`, and uniform compact convergence
  of `iteratedFDeriv ℝ m (∂_z U_{k,i} - H_{k,i})`, `iteratedFDeriv ℝ (m + 1) U_{k,i}`, and
  `iteratedWirtingerDeriv m (∂_z U_{k,i})`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped ComplexConjugate ContDiff ENNReal Real Topology

namespace PaperLib.PDE.PlanarPoisson

/-! ### Iterated Wirtinger derivative and quantitative interior `C^m` jet bootstrap -/

/-- Iterated complex-linear Wirtinger derivative `∂_z^m F` of a function `F : ℂ → ℂ`. -/
def iteratedWirtingerDeriv : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, F => F
  | m + 1, F => fun z ↦ wirtingerDeriv (iteratedWirtingerDeriv m F) z 1

/-- Defining recursion for `PaperLib.PDE.PlanarPoisson.iteratedWirtingerDeriv`. -/
theorem iteratedWirtingerDeriv_def (m : ℕ) (F : ℂ → ℂ) :
    iteratedWirtingerDeriv m F =
      Nat.rec F (fun _ G z ↦ wirtingerDeriv G z 1) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [iteratedWirtingerDeriv, ih]

@[simp]
theorem iteratedWirtingerDeriv_zero (F : ℂ → ℂ) :
    iteratedWirtingerDeriv 0 F = F := by
  rfl

@[simp]
theorem iteratedWirtingerDeriv_succ (m : ℕ) (F : ℂ → ℂ) (z : ℂ) :
    iteratedWirtingerDeriv (m + 1) F z = wirtingerDeriv (iteratedWirtingerDeriv m F) z 1 := by
  rfl

private lemma iteratedDeriv_analyticOnNhd {H : ℂ → ℂ} {U : Set ℂ}
    (hH : AnalyticOnNhd ℂ H U) : ∀ m : ℕ, AnalyticOnNhd ℂ (iteratedDeriv m H) U
  | 0 => by simpa using hH
  | m + 1 => fun z hz ↦ by
    rw [iteratedDeriv_succ]; exact (iteratedDeriv_analyticOnNhd hH m z hz).deriv

private lemma iteratedWirtingerDeriv_eq_iteratedDeriv_of_differentiableOn
    {H : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hH : DifferentiableOn ℂ H U) :
    ∀ m : ℕ, EqOn (iteratedWirtingerDeriv m H) (iteratedDeriv m H) U
  | 0 => fun _ _ ↦ by simp
  | m + 1 => fun z hz ↦ by
    have ih := iteratedWirtingerDeriv_eq_iteratedDeriv_of_differentiableOn hU hH m
    have heq_nhds : iteratedWirtingerDeriv m H =ᶠ[𝓝 z] iteratedDeriv m H :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hw
    have hm_at : DifferentiableAt ℂ (iteratedDeriv m H) z :=
      (iteratedDeriv_analyticOnNhd (hH.analyticOnNhd hU) m z hz).differentiableAt
    rw [iteratedWirtingerDeriv_succ, heq_nhds.wirtingerDeriv_eq, hm_at.wirtingerDeriv_eq_fderiv,
      fderiv_apply_one_eq_deriv, iteratedDeriv_succ]

private lemma wirtingerDerivCLM_exists :
    ∃ L : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ, ‖L‖ ≤ 1 ∧ ∀ F : ℂ → ℂ, ∀ z : ℂ,
      wirtingerDeriv F z 1 = L (fderiv ℝ F z) := by
  let L₁ : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ 1
  let L_I : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ I).comp (ContinuousLinearMap.apply ℝ ℂ I)
  let L : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ := (2⁻¹ : ℝ) • (L₁ - L_I)
  refine ⟨L, ?_, fun F z ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
    have h1 : ‖T 1‖ ≤ ‖T‖ := by simpa using T.le_opNorm (1 : ℂ)
    have h2 : ‖I * T I‖ ≤ ‖T‖ := by
      rw [norm_mul, norm_I, one_mul]
      simpa using T.le_opNorm I
    have hLT : L T = (2⁻¹ : ℝ) • (T 1 - I * T I) := rfl
    rw [hLT, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), one_mul]
    calc 2⁻¹ * ‖T 1 - I * T I‖ ≤ 2⁻¹ * (‖T 1‖ + ‖I * T I‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ 2⁻¹ * (‖T‖ + ‖T‖) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = ‖T‖ := by ring
  · rw [wirtingerDeriv_apply, show I • (1 : ℂ) = I by simp]
    have hLF : L (fderiv ℝ F z) = (2⁻¹ : ℝ) • (fderiv ℝ F z 1 - I * fderiv ℝ F z I) := rfl
    rw [hLF, Complex.real_smul]; simp only [smul_eq_mul]; push_cast; ring

private lemma iteratedWirtingerDeriv_sub_eqOn {U : Set ℂ} (hU : IsOpen U) :
    ∀ m : ℕ, ∀ {F G : ℂ → ℂ}, ContDiffOn ℝ m F U → ContDiffOn ℝ m G U →
      ContDiffOn ℝ 0 (iteratedWirtingerDeriv m F) U ∧
      EqOn (iteratedWirtingerDeriv m (F - G))
        (iteratedWirtingerDeriv m F - iteratedWirtingerDeriv m G) U ∧
      ∀ k : ℕ, ContDiffOn ℝ ((m : ℕ∞ω) + k) F U →
        ContDiffOn ℝ k (iteratedWirtingerDeriv m F) U
  | 0, F, G, hF, _ => ⟨hF, fun _ _ ↦ rfl, fun k hFk ↦ by simpa using hFk⟩
  | m + 1, F, G, hF, hG => by
    obtain ⟨L, _, hL_eq⟩ := wirtingerDerivCLM_exists
    have hFm : ContDiffOn ℝ m F U := hF.of_le (Nat.cast_le.mpr m.le_succ)
    have hGm : ContDiffOn ℝ m G U := hG.of_le (Nat.cast_le.mpr m.le_succ)
    obtain ⟨_, ih_sub, ih_reg⟩ := iteratedWirtingerDeriv_sub_eqOn hU m hFm hGm
    obtain ⟨_, _, ih_regG⟩ := iteratedWirtingerDeriv_sub_eqOn hU m hGm hGm
    have hWF_1 : ContDiffOn ℝ 1 (iteratedWirtingerDeriv m F) U := ih_reg 1 (by simpa using hF)
    have hWG_1 : ContDiffOn ℝ 1 (iteratedWirtingerDeriv m G) U := ih_regG 1 (by simpa using hG)
    have hreg_step : ∀ k : ℕ, ContDiffOn ℝ (((m + 1 : ℕ) : ℕ∞ω) + k) F U →
        ContDiffOn ℝ k (iteratedWirtingerDeriv (m + 1) F) U := fun k hFk ↦ by
      have hmk1 : ContDiffOn ℝ ((m : ℕ∞ω) + (k + 1 : ℕ)) F U := by
        have heq_n : ((m : ℕ∞ω) + ((k + 1 : ℕ) : ℕ∞ω)) = (((m + 1 : ℕ) : ℕ∞ω) + (k : ℕ∞ω)) := by
          exact_mod_cast (by omega : m + (k + 1) = (m + 1) + k)
        rwa [heq_n]
      have hWk1 : ContDiffOn ℝ ((k : ℕ∞ω) + 1) (iteratedWirtingerDeriv m F) U := by
        simpa using ih_reg (k + 1) hmk1
      have hDF : ContDiffOn ℝ k (fderiv ℝ (iteratedWirtingerDeriv m F)) U :=
        hWk1.fderiv_of_isOpen hU le_rfl
      exact (L.contDiff.comp_contDiffOn hDF).congr fun z _ ↦ hL_eq _ z
    refine ⟨hreg_step 0 (by simpa using hF), fun z hz ↦ ?_, hreg_step⟩
    have heq_nhds : iteratedWirtingerDeriv m (F - G) =ᶠ[𝓝 z]
        iteratedWirtingerDeriv m F - iteratedWirtingerDeriv m G :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ ih_sub hw
    rw [iteratedWirtingerDeriv_succ, heq_nhds.wirtingerDeriv_eq,
      wirtingerDeriv_sub ((hWF_1.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
        ((hWG_1.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero),
      sub_apply, Pi.sub_apply, iteratedWirtingerDeriv_succ, iteratedWirtingerDeriv_succ]

private lemma norm_iteratedFDeriv_iteratedWirtingerDeriv_le {U : Set ℂ} (hU : IsOpen U) :
    ∀ m k : ℕ, ∀ {F : ℂ → ℂ}, ContDiffOn ℝ (m + k : ℕ) F U → ∀ z ∈ U,
      ‖iteratedFDeriv ℝ k (iteratedWirtingerDeriv m F) z‖ ≤ ‖iteratedFDeriv ℝ (m + k) F z‖
  | 0, k, F, _, z, _ => by rw [zero_add]; rfl
  | m + 1, k, F, hF, z, hz => by
    obtain ⟨L, hL_norm, hL_eq⟩ := wirtingerDerivCLM_exists
    have hFm : ContDiffOn ℝ m F U := hF.of_le (Nat.cast_le.mpr (by omega))
    obtain ⟨_, _, ih_reg⟩ := iteratedWirtingerDeriv_sub_eqOn hU m hFm hFm
    have hWm_cd : ContDiffOn ℝ (k + 1 : ℕ) (iteratedWirtingerDeriv m F) U :=
      ih_reg (k + 1) (by
        have heq_n : ((m : ℕ∞ω) + ((k + 1 : ℕ) : ℕ∞ω)) = (((m + 1 + k : ℕ) : ℕ∞ω)) := by
          exact_mod_cast (by omega : m + (k + 1) = m + 1 + k)
        rwa [heq_n])
    have hDF_cd : ContDiffOn ℝ k (fderiv ℝ (iteratedWirtingerDeriv m F)) U :=
      (by simpa using hWm_cd : ContDiffOn ℝ ((k : ℕ∞ω) + 1) _ U).fderiv_of_isOpen hU le_rfl
    have heq : iteratedWirtingerDeriv (m + 1) F = L ∘ fderiv ℝ (iteratedWirtingerDeriv m F) := by
      ext w; exact hL_eq _ w
    have hDF_at : ContDiffAt ℝ k (fderiv ℝ (iteratedWirtingerDeriv m F)) z :=
      hDF_cd.contDiffAt (hU.mem_nhds hz)
    have ih := norm_iteratedFDeriv_iteratedWirtingerDeriv_le hU m (k + 1)
      (by convert hF using 2; omega) z hz
    calc ‖iteratedFDeriv ℝ k (iteratedWirtingerDeriv (m + 1) F) z‖
        = ‖iteratedFDeriv ℝ k (L ∘ fderiv ℝ (iteratedWirtingerDeriv m F)) z‖ := by rw [heq]
      _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ (iteratedWirtingerDeriv m F)) z‖ :=
          L.norm_iteratedFDeriv_comp_left hDF_at le_rfl
      _ ≤ 1 * ‖iteratedFDeriv ℝ k (fderiv ℝ (iteratedWirtingerDeriv m F)) z‖ :=
          mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ (k + 1) (iteratedWirtingerDeriv m F) z‖ := by
          rw [one_mul, norm_iteratedFDeriv_fderiv]
      _ ≤ ‖iteratedFDeriv ℝ (m + (k + 1)) F z‖ := ih
      _ = ‖iteratedFDeriv ℝ (m + 1 + k) F z‖ := by rw [show m + (k + 1) = m + 1 + k by omega]

private lemma tendstoLocallyUniformlyOn_iteratedDeriv {H : ℕ → ℂ → ℂ} {H_inf : ℂ → ℂ}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hH : ∀ k, DifferentiableOn ℂ (H k) Ω)
    (htend : TendstoLocallyUniformlyOn H H_inf atTop Ω) :
    ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv m H_inf) Ω ∧
      TendstoLocallyUniformlyOn (fun k ↦ iteratedDeriv m (H k)) (iteratedDeriv m H_inf) atTop Ω
  | 0 => ⟨htend.differentiableOn (Eventually.of_forall hH) hΩ, by simpa using htend⟩
  | m + 1 => by
    obtain ⟨_, htend_m⟩ := tendstoLocallyUniformlyOn_iteratedDeriv hΩ hH htend m
    have hHm : ∀ k, DifferentiableOn ℂ (iteratedDeriv m (H k)) Ω := fun k ↦
      (iteratedDeriv_analyticOnNhd ((hH k).analyticOnNhd hΩ) m).differentiableOn
    have htend_succ : TendstoLocallyUniformlyOn (fun k ↦ iteratedDeriv (m + 1) (H k))
        (iteratedDeriv (m + 1) H_inf) atTop Ω := by
      simpa only [Function.comp_def, ← iteratedDeriv_succ] using
        htend_m.deriv (Eventually.of_forall hHm) hΩ
    exact ⟨htend_succ.differentiableOn
      (Eventually.of_forall fun k ↦
        (iteratedDeriv_analyticOnNhd ((hH k).analyticOnNhd hΩ) (m + 1)).differentiableOn) hΩ,
      htend_succ⟩

private lemma norm_iteratedFDeriv_real_eq_norm_iteratedDeriv_of_differentiableOn
    {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (m : ℕ)
    {z : ℂ} (hz : z ∈ U) :
    ‖iteratedFDeriv ℝ m F z‖ = ‖iteratedDeriv m F z‖ := by
  have hF_cd : ContDiffAt ℂ m F z :=
    ((hF.analyticOnNhd hU) z hz).contDiffAt
  rw [← hF_cd.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv]

private lemma tendsto_setIntegral_zero_of_tight_lp {g : ℕ → ℂ → ℝ} {Ω : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {p : ℝ} (hp : 2 < p)
    (hg_nn : ∀ k, ∀ w ∈ Ω, 0 ≤ g k w)
    (hg_lp : ∀ k, MemLp (g k) (ENNReal.ofReal p) (volume.restrict Ω))
    (hB_lp : ∃ B : ℝ, ∀ k, ∫ w in Ω, (g k w) ^ p ≤ B)
    (hcpt : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun k ↦ ∫ w in K, g k w) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ w in Ω, g k w) atTop (𝓝 0) := by
  have hp1 : 1 < p := by linarith
  have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp1
  set q := Real.conjExponent p; have hq_pos : 0 < q := hpq.symm.pos
  obtain ⟨B, hB⟩ := hB_lp; let M_p : ℝ := (max B 0) ^ (1 / p) + 1
  have hMp_pos : 0 < M_p := by positivity
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hΩ_fin : volume Ω ≠ ⊤ := hΩ_bdd.measure_lt_top.ne
  have hg_int : ∀ k, IntegrableOn (g k) Ω := fun k ↦ by
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ_bdd.measure_lt_top⟩
    exact (hg_lp k).integrable (ENNReal.one_le_ofReal.mpr hp1.le)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η_real : ℝ := (ε / (2 * M_p)) ^ q
  have hη_pos : 0 < η_real := Real.rpow_pos_of_pos (by positivity) q
  obtain ⟨L, hLΩ, hL_cpt, hL_diff⟩ :=
    hΩ_meas.exists_isCompact_sdiff_lt hΩ_fin (ENNReal.ofReal_pos.mpr hη_pos).ne'
  have hlim_L := (hcpt L hLΩ hL_cpt).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hlim_L] with k hkL
  have hnn_int : 0 ≤ ∫ w in Ω, g k w :=
    setIntegral_nonneg hΩ_meas fun w hw ↦ hg_nn k w hw
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_int]
  have hsplit : ∫ w in Ω, g k w = (∫ w in L, g k w) + ∫ w in Ω \ L, g k w := by
    have h1 := setIntegral_union disjoint_sdiff_self_right (hΩ_meas.diff hL_cpt.measurableSet)
      ((hg_int k).mono_set hLΩ) ((hg_int k).mono_set sdiff_subset)
    rwa [Set.union_sdiff_cancel hLΩ] at h1
  have hrem : ∫ w in Ω \ L, g k w ≤ ε / 2 := by
    let S : Set ℂ := Ω \ L; have hS_meas : MeasurableSet S := hΩ_meas.diff hL_cpt.measurableSet
    have hS_fin : volume S < ⊤ := lt_of_le_of_lt (measure_mono sdiff_subset) hΩ_bdd.measure_lt_top
    have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS_fin⟩
    have hgS : MemLp (g k) (ENNReal.ofReal p) (volume.restrict S) :=
      (hg_lp k).mono_measure (Measure.restrict_mono sdiff_subset le_rfl)
    have h1S : MemLp (fun _ : ℂ ↦ (1 : ℝ)) (ENNReal.ofReal q) (volume.restrict S) :=
      memLp_const 1
    have hholder := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict S) hpq hgS h1S
    have h1_int : (∫ _w in S, ‖(1 : ℝ)‖ ^ q) ^ (1 / q) ≤ ε / (2 * M_p) := by
      simp only [norm_one, Real.one_rpow, setIntegral_const, smul_eq_mul, mul_one]
      have hvol_le : volume.real S ≤ η_real := by
        rw [measureReal_def]; exact (ENNReal.toReal_le_of_le_ofReal hη_pos.le hL_diff.le)
      calc (volume.real S) ^ (1 / q)
          ≤ η_real ^ (1 / q) := Real.rpow_le_rpow measureReal_nonneg hvol_le (by positivity)
        _ = ε / (2 * M_p) := by
            dsimp [η_real]
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    have hgp_le : (∫ w in S, ‖g k w‖ ^ p) ^ (1 / p) ≤ M_p := by
      have hg_lp_int : IntegrableOn (fun w ↦ ‖g k w‖ ^ p) Ω := by
        have h := (integrable_norm_rpow_iff (hg_lp k).aestronglyMeasurable
          (by positivity) (by simp)).2 (hg_lp k)
        rw [IntegrableOn]; simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using h
      have hmono : ∫ w in S, ‖g k w‖ ^ p ≤ ∫ w in Ω, ‖g k w‖ ^ p :=
        setIntegral_mono_set hg_lp_int (Eventually.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall sdiff_subset)
      have heq_Ω : ∫ w in Ω, ‖g k w‖ ^ p = ∫ w in Ω, (g k w) ^ p :=
        setIntegral_congr_fun hΩ_meas fun w hw ↦ by
          rw [Real.norm_of_nonneg (hg_nn k w hw)]
      rw [heq_Ω] at hmono
      have hB_nn : 0 ≤ ∫ w in S, ‖g k w‖ ^ p := integral_nonneg fun _ ↦ by positivity
      calc (∫ w in S, ‖g k w‖ ^ p) ^ (1 / p)
          ≤ (max B 0) ^ (1 / p) := Real.rpow_le_rpow hB_nn
              (hmono.trans ((hB k).trans (le_max_left _ _))) (by positivity)
        _ ≤ M_p := by
          dsimp [M_p]
          linarith
    calc ∫ w in S, g k w
        = ∫ w in S, ‖g k w‖ * ‖(1 : ℝ)‖ :=
          setIntegral_congr_fun hS_meas fun w hw ↦ by
            rw [norm_one, mul_one, Real.norm_of_nonneg (hg_nn k w hw.1)]
      _ ≤ (∫ w in S, ‖g k w‖ ^ p) ^ (1 / p) * (∫ _w in S, ‖(1 : ℝ)‖ ^ q) ^ (1 / q) := hholder
      _ ≤ M_p * (ε / (2 * M_p)) :=
          mul_le_mul hgp_le h1_int (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
            hMp_pos.le
      _ = ε / 2 := by field_simp [hMp_pos.ne']
  rw [hsplit]; linarith

private lemma continuous_cauchy_of_compact_support {h : ℂ → ℝ} {R : ℝ}
    (hh_cont : Continuous h) (hh_supp : Function.support h ⊆ closedBall (0 : ℂ) R) :
    Continuous (fun ζ : ℂ ↦ ∫ w : ℂ, (h w : ℂ) / (ζ - w)) := by
  rw [continuous_iff_seqContinuous]
  intro u ζ₀ hu
  have hh_cpt : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hh_supp
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hh_cont.continuousOn
  let M' : ℝ := max M 0; have hM'_nn : 0 ≤ M' := le_max_right _ _
  have hbound : ∀ w : ℂ, |h w| ≤ M' := fun w ↦ by
    by_cases hw : w ∈ closedBall (0 : ℂ) R
    · exact (show |h w| ≤ M by simpa [Real.norm_eq_abs] using hM w hw).trans (le_max_left _ _)
    · have h0 : h w = 0 := Function.notMem_support.mp (fun hs ↦ hw (hh_supp hs))
      simp [h0, hM'_nn]
  have hint : ∀ ζ : ℂ, IntegrableOn (fun w : ℂ ↦ (h w : ℂ) / (ζ - w)) (closedBall (0 : ℂ) R) :=
    fun ζ ↦ ((Complex.locallyIntegrable_sub_inv ζ).integrable_smul_right_of_hasCompactSupport
      (Complex.ofRealCLM.continuous.comp hh_cont)
      (hh_cpt.comp_left Complex.ofReal_zero)).integrableOn.congr_fun
      (fun w _ ↦ by simp [div_eq_inv_mul]) measurableSet_closedBall
  have hset : ∀ ζ : ℂ, (∫ w : ℂ, (h w : ℂ) / (ζ - w)) =
      ∫ w in closedBall (0 : ℂ) R, (h w : ℂ) / (ζ - w) := fun ζ ↦ by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro w hw
    simp [Function.notMem_support.mp (fun hs ↦ hw (hh_supp hs))]
  simp_rw [hset]
  have hker := (tendsto_integral_norm_sub_inv_sub_sub_inv_closedBall hu (0 : ℂ) R).const_mul M'
  rw [mul_zero] at hker; rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hker.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_eq_norm, Function.comp_apply, ← integral_sub (hint (u n)) (hint ζ₀)]
  have hker_int : IntegrableOn (fun w : ℂ ↦ ‖(w - u n)⁻¹ - (w - ζ₀)⁻¹‖)
      (closedBall (0 : ℂ) R) := by
    have h1 : IntegrableOn (fun w : ℂ ↦ (w - u n)⁻¹) (closedBall (0 : ℂ) R) :=
      ((Complex.locallyIntegrable_sub_inv (u n)).integrableOn_isCompact
        (isCompact_closedBall 0 R)).neg.congr_fun
        (fun w _ ↦ by simp only [Pi.neg_apply, ← inv_neg, neg_sub]) measurableSet_closedBall
    have h2 : IntegrableOn (fun w : ℂ ↦ (w - ζ₀)⁻¹) (closedBall (0 : ℂ) R) :=
      ((Complex.locallyIntegrable_sub_inv ζ₀).integrableOn_isCompact
        (isCompact_closedBall 0 R)).neg.congr_fun
        (fun w _ ↦ by simp only [Pi.neg_apply, ← inv_neg, neg_sub]) measurableSet_closedBall
    exact (h1.sub h2).norm
  calc ‖∫ w in closedBall (0 : ℂ) R, ((h w : ℂ) / (u n - w) - (h w : ℂ) / (ζ₀ - w))‖
      ≤ ∫ w in closedBall (0 : ℂ) R, ‖(h w : ℂ) / (u n - w) - (h w : ℂ) / (ζ₀ - w)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ w in closedBall (0 : ℂ) R, M' * ‖(w - u n)⁻¹ - (w - ζ₀)⁻¹‖ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hker_int.const_mul M') (Eventually.of_forall fun w ↦ ?_)
        dsimp only; have halg : (h w : ℂ) / (u n - w) - (h w : ℂ) / (ζ₀ - w) =
            -(h w : ℂ) * ((w - u n)⁻¹ - (w - ζ₀)⁻¹) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, show u n - w = -(w - u n) by ring,
            show ζ₀ - w = -(w - ζ₀) by ring, inv_neg, inv_neg]
          ring
        rw [halg, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hbound w) (norm_nonneg _)
    _ = M' * ∫ w in closedBall (0 : ℂ) R, ‖(w - u n)⁻¹ - (w - ζ₀)⁻¹‖ := integral_const_mul _ _
    _ < ε := hn

private lemma differentiableOn_far_cauchy {Ω : Set ℂ} (hΩ : MeasurableSet Ω)
    {g : ℂ → ℝ} (hg_int : IntegrableOn g Ω) (hg_nn : ∀ w ∈ Ω, 0 ≤ g w)
    {z₀ : ℂ} {R : ℝ} (hR : 0 < R) {χ : ℂ → ℝ} (hχ_cont : Continuous χ)
    (hχ_one : ∀ w ∈ closedBall z₀ R, χ w = 1) (hχ_le : ∀ w, |1 - χ w| ≤ 1) :
    let E : ℂ → ℂ := fun z ↦ -(Real.pi : ℂ)⁻¹ * ∫ w in Ω, (((1 - χ w) * g w : ℝ) : ℂ) / (z - w)
    DifferentiableOn ℂ E (ball z₀ R) ∧
      (∀ z ∈ ball z₀ R, IntegrableOn (fun w ↦ (((1 - χ w) * g w : ℝ) : ℂ) / (z - w)) Ω) ∧
      ∀ z ∈ closedBall z₀ (R / 2), ‖E z‖ ≤ 2 / (Real.pi * R) * ∫ w in Ω, g w := by
  intro E
  have h1χ_zero : ∀ w ∈ closedBall z₀ R, 1 - χ w = 0 := fun w hw ↦ by simp [hχ_one w hw]
  have hdist : ∀ {ρ : ℝ}, ρ < R → ∀ z ∈ ball z₀ ρ, ∀ w : ℂ, 1 - χ w ≠ 0 → R - ρ ≤ ‖z - w‖ :=
    fun {ρ} _ z hz w hw ↦ by
      have hw_out : R < ‖w - z₀‖ := by
        by_contra hle; rw [not_lt] at hle
        exact hw (h1χ_zero w (by rwa [mem_closedBall, dist_eq_norm]))
      have hz_in : ‖z - z₀‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hz
      have htri := norm_sub_norm_le (w - z₀) (z - z₀)
      rw [show (w - z₀) - (z - z₀) = w - z by ring, norm_sub_rev w z] at htri; linarith
  have hcont_quot : ∀ z ∈ ball z₀ R, ∀ p : ℕ,
      Continuous (fun w : ℂ ↦ ((1 - χ w : ℝ) : ℂ) / (z - w) ^ p) := fun z hz p ↦ by
    rw [continuous_iff_continuousAt]; intro w
    by_cases hzw : z = w
    · subst hzw; refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      simp [h1χ_zero y (ball_subset_closedBall hy)]
    · exact (Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.sub hχ_cont.continuousAt)).div
        ((continuousAt_const.sub continuousAt_id).pow p) (pow_ne_zero p (sub_ne_zero.mpr hzw))
  let K : ℂ → ℂ → ℂ := fun z w ↦ (((1 - χ w) * g w : ℝ) : ℂ) / (z - w)
  have hmeasK : ∀ z ∈ ball z₀ R, AEStronglyMeasurable (K z) (volume.restrict Ω) := fun z hz ↦
    (((hcont_quot z hz 1).aestronglyMeasurable.mul
      (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hg_int.aestronglyMeasurable)).congr
      (Eventually.of_forall fun w ↦ by dsimp [K]; simp [pow_one]; ring))
  have hintK : ∀ z₁ ∈ ball z₀ R, IntegrableOn (K z₁) Ω := fun z₁ hz₁ ↦ by
    have hz₁_lt : ‖z₁ - z₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hz₁
    let ρ : ℝ := (R + ‖z₁ - z₀‖) / 2
    have hρ_lt : ρ < R := by dsimp [ρ]; linarith
    have hz₁_ρ : z₁ ∈ ball z₀ ρ := by rw [mem_ball, dist_eq_norm]; dsimp [ρ]; linarith
    have hRρ : 0 < R - ρ := by linarith
    refine (hg_int.const_mul (R - ρ)⁻¹).mono' (hmeasK z₁ hz₁) ?_
    filter_upwards [ae_restrict_mem hΩ] with w hwΩ; dsimp [K]
    by_cases hw : 1 - χ w = 0
    · simp only [hw, zero_mul, Complex.ofReal_zero, zero_div, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hRρ.le) (hg_nn w hwΩ)
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn w hwΩ)]
      calc |1 - χ w| * g w / ‖z₁ - w‖ ≤ 1 * g w / (R - ρ) :=
            div_le_div₀ (mul_nonneg zero_le_one (hg_nn w hwΩ))
              (mul_le_mul_of_nonneg_right (hχ_le w) (hg_nn w hwΩ)) hRρ (hdist hρ_lt z₁ hz₁_ρ w hw)
        _ = (R - ρ)⁻¹ * g w := by ring
  refine ⟨fun z₁ hz₁ ↦ ?_, hintK, fun z hz ↦ ?_⟩
  · have hz₁_lt : ‖z₁ - z₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hz₁
    let ρ : ℝ := (R + ‖z₁ - z₀‖) / 2; have hρ_lt : ρ < R := by dsimp [ρ]; linarith
    have hz₁_ρ : z₁ ∈ ball z₀ ρ := by rw [mem_ball, dist_eq_norm]; dsimp [ρ]; linarith
    have hRρ : 0 < R - ρ := by linarith
    let K' : ℂ → ℂ → ℂ := fun z w ↦ -((((1 - χ w) * g w : ℝ) : ℂ) / (z - w) ^ 2)
    have hmeasK' : AEStronglyMeasurable (K' z₁) (volume.restrict Ω) :=
      (((hcont_quot z₁ hz₁ 2).aestronglyMeasurable.mul
        (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
          hg_int.aestronglyMeasurable)).neg.congr
        (Eventually.of_forall fun w ↦ by dsimp [K']; simp [Complex.ofReal_mul]; ring))
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (hs := isOpen_ball.mem_nhds hz₁_ρ) (F := K) (F' := K')
      (bound := fun w ↦ ((R - ρ) ^ 2)⁻¹ * g w)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₁_ρ) fun z hz ↦
        hmeasK z (ball_subset_ball hρ_lt.le hz)) (hintK z₁ hz₁) hmeasK' (by
        filter_upwards [ae_restrict_mem hΩ] with w hwΩ z hz; dsimp [K']
        by_cases hw : 1 - χ w = 0
        · simp only [hw, zero_mul, Complex.ofReal_zero, zero_div, neg_zero, norm_zero]
          exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (hg_nn w hwΩ)
        · rw [norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (hg_nn w hwΩ)]
          calc |1 - χ w| * g w / ‖z - w‖ ^ 2 ≤ 1 * g w / (R - ρ) ^ 2 :=
                div_le_div₀ (mul_nonneg zero_le_one (hg_nn w hwΩ))
                  (mul_le_mul_of_nonneg_right (hχ_le w) (hg_nn w hwΩ)) (sq_pos_of_pos hRρ)
                  (pow_le_pow_left₀ hRρ.le (hdist hρ_lt z hz w hw) 2)
            _ = ((R - ρ) ^ 2)⁻¹ * g w := by ring)
      (hg_int.const_mul ((R - ρ) ^ 2)⁻¹) (by
        filter_upwards with w z hz; dsimp [K, K']
        by_cases hw : 1 - χ w = 0
        · simp only [hw, zero_mul, Complex.ofReal_zero, zero_div, neg_zero]
          exact hasDerivAt_const z (0 : ℂ)
        · have hzw_ne : z - w ≠ 0 :=
            norm_pos_iff.mp (lt_of_lt_of_le hRρ (hdist hρ_lt z hz w hw))
          exact (((hasDerivAt_id z).sub_const w).inv hzw_ne |>.const_mul
            (((1 - χ w) * g w : ℝ) : ℂ)).congr_deriv (by dsimp only [id]; field_simp [hzw_ne]))).2
    exact (hmain.const_mul (-(Real.pi : ℂ)⁻¹)).differentiableAt.differentiableWithinAt
  · have hz_le : ‖z - z₀‖ ≤ R / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
    dsimp [E]
    rw [norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hint_le : ‖∫ w in Ω, (((1 - χ w) * g w : ℝ) : ℂ) / (z - w)‖ ≤
        (R / 2)⁻¹ * ∫ w in Ω, g w := by
      calc ‖∫ w in Ω, (((1 - χ w) * g w : ℝ) : ℂ) / (z - w)‖
          ≤ ∫ w in Ω, ‖(((1 - χ w) * g w : ℝ) : ℂ) / (z - w)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ w in Ω, (R / 2)⁻¹ * g w := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hg_int.const_mul (R / 2)⁻¹) ?_
            filter_upwards [ae_restrict_mem hΩ] with w hwΩ
            by_cases hw : 1 - χ w = 0
            · simp only [hw, zero_mul, Complex.ofReal_zero, zero_div, norm_zero]
              exact mul_nonneg (by positivity) (hg_nn w hwΩ)
            · have hw_out : R < ‖w - z₀‖ := by
                by_contra hle; rw [not_lt] at hle
                exact hw (h1χ_zero w (by rwa [mem_closedBall, dist_eq_norm]))
              have hzw : R / 2 ≤ ‖z - w‖ := by
                have htri := norm_sub_norm_le (w - z₀) (z - z₀)
                rw [show (w - z₀) - (z - z₀) = w - z by ring, norm_sub_rev w z] at htri; linarith
              rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (hg_nn w hwΩ)]
              calc |1 - χ w| * g w / ‖z - w‖ ≤ 1 * g w / (R / 2) :=
                    div_le_div₀ (mul_nonneg zero_le_one (hg_nn w hwΩ))
                      (mul_le_mul_of_nonneg_right (hχ_le w) (hg_nn w hwΩ)) (half_pos hR) hzw
                _ = (R / 2)⁻¹ * g w := by ring
        _ = (R / 2)⁻¹ * ∫ w in Ω, g w := integral_const_mul _ _
    calc Real.pi⁻¹ * ‖∫ w in Ω, (((1 - χ w) * g w : ℝ) : ℂ) / (z - w)‖
        ≤ Real.pi⁻¹ * ((R / 2)⁻¹ * ∫ w in Ω, g w) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = 2 / (Real.pi * R) * ∫ w in Ω, g w := by field_simp [Real.pi_ne_zero, hR.ne']

private lemma tendstoUniformlyOn_of_locally_closedBall {E : Type*} [SeminormedAddCommGroup E]
    {F : ℕ → ℂ → E} {f : ℂ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hloc : ∀ z₀ ∈ Ω, ∀ R > 0, closedBall z₀ (2 * R) ⊆ Ω →
      TendstoUniformlyOn F f atTop (closedBall z₀ (R / 4)))
    {K : Set ℂ} (hKΩ : K ⊆ Ω) (hK : IsCompact K) :
    TendstoUniformlyOn F f atTop K := by
  refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp ?_
  rw [Metric.tendstoLocallyUniformlyOn_iff]; intro ε hε z₀ hz₀
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds (hKΩ hz₀))
  let R : ℝ := r / 3; have hR : 0 < R := by dsimp [R]; linarith
  have hcb : closedBall z₀ (2 * R) ⊆ Ω :=
    (closedBall_subset_ball (by dsimp [R]; linarith)).trans hball
  refine ⟨K ∩ ball z₀ (R / 4), inter_mem_nhdsWithin K (ball_mem_nhds z₀ (by positivity)), ?_⟩
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hloc z₀ (hKΩ hz₀) R hR hcb)) ε hε] with
    k hk y hy
  exact hk y (ball_subset_closedBall hy.2)

private lemma exists_uniform_bound_of_tendstoUniformlyOn {E : Type*} [SeminormedAddCommGroup E]
    {F : ℕ → ℂ → E} {f : ℂ → E} {L : Set ℂ} (hL : IsCompact L)
    (hF_cont : ∀ k, ContinuousOn (F k) L) (hf_cont : ContinuousOn f L)
    (htend : TendstoUniformlyOn F f atTop L) :
    ∃ C ≥ (0 : ℝ), ∀ k, ∀ z ∈ L, ‖F k z‖ ≤ C := by
  obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn hf_cont
  obtain ⟨K₀, hK₀⟩ :=
    Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp htend) 1 one_pos)
  choose B hB using fun k : Finset.range K₀ ↦ hL.exists_bound_of_continuousOn (hF_cont k.1)
  let B_fin : ℝ := ∑ k ∈ (Finset.range K₀).attach, max (B k) 0
  refine ⟨max B_fin (max M 0 + 1), by positivity, fun k z hz ↦ ?_⟩
  by_cases hk : k < K₀
  · exact ((hB ⟨k, Finset.mem_range.mpr hk⟩ z hz).trans (le_max_left _ 0)).trans
      ((Finset.single_le_sum (fun _ _ ↦ le_max_right _ _)
        (Finset.mem_attach _ ⟨k, Finset.mem_range.mpr hk⟩)).trans (le_max_left _ _))
  · have hd := hK₀ k (le_of_not_gt hk) z hz
    rw [dist_eq_norm, norm_sub_rev] at hd
    have htri := norm_sub_norm_le (F k z) (f z)
    have hMz : ‖f z‖ ≤ max M 0 := (hM z hz).trans (le_max_left _ _)
    exact (by linarith : ‖F k z‖ ≤ max M 0 + 1).trans (le_max_right _ _)

/-- **Quantitative interior `C^m` jet bootstrap for exponential elliptic systems.**
Let `Ω ⊆ ℂ` be a bounded open set, `A : Fin N → Fin N → ℝ` a real matrix, and `2 < p`. Suppose
that for each `k : ℕ` and `i : Fin N`, `U k i : ℂ → ℝ` is `ℝ`-differentiable on `Ω` and satisfies
`∂_z (U k i) z = -π⁻¹ * ∫ w in Ω, (g_{k,i} w : ℂ) / (z - w) + H k i z` on `Ω` where
`g_{k,i} w = exp (∑ j, A i j * U k j w)`, `H k i` is holomorphic on `Ω` converging locally
uniformly on `Ω` to `H_inf i`, `g_{k,i}` is uniformly bounded in `L^p(Ω)`, and `∫_K g_{k,i} → 0`
on every compact `K ⊆ Ω`. Then for every `m : ℕ`, `i : Fin N`, and compact `K ⊆ Ω`:
(i) `U k i` is `C^{m+1}` on `Ω` for every `k : ℕ`;
(ii) `‖iteratedFDeriv ℝ m g_{k,i} z‖ → 0` uniformly on `K`;
(iii) `iteratedFDeriv ℝ m (∂_z U_{k,i} - H_{k,i}) → 0`,
`iteratedFDeriv ℝ (m + 1) (U k i) → iteratedFDeriv ℝ m (Λ ∘ H_inf i)`, and
`iteratedWirtingerDeriv m (∂_z U_{k,i}) → iteratedDeriv m (H_inf i)` uniformly on `K`. -/
theorem interior_bootstrap_exp_elliptic_system {N : ℕ} {Ω : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (A : Fin N → Fin N → ℝ) {p : ℝ} (hp : 2 < p)
    {U : ℕ → Fin N → ℂ → ℝ} {H : ℕ → Fin N → ℂ → ℂ} {H_inf : Fin N → ℂ → ℂ}
    (hU_diff : ∀ k i, DifferentiableOn ℝ (U k i) Ω)
    (hW_eq : ∀ k i, ∀ z ∈ Ω,
      wirtingerDeriv (fun w ↦ (U k i w : ℂ)) z 1 =
        -(Real.pi : ℂ)⁻¹ *
          (∫ w in Ω, (Real.exp (∑ j : Fin N, A i j * U k j w) : ℂ) / (z - w)) + H k i z)
    (hH_holo : ∀ k i, DifferentiableOn ℂ (H k i) Ω)
    (hH_lim : ∀ i, TendstoLocallyUniformlyOn (fun k ↦ H k i) (H_inf i) atTop Ω)
    (hg_lp : ∀ k i,
      MemLp (fun w ↦ Real.exp (∑ j : Fin N, A i j * U k j w))
        (ENNReal.ofReal p) (volume.restrict Ω))
    (hg_bdd : ∀ i, ∃ B : ℝ, ∀ k,
      ∫ w in Ω, (Real.exp (∑ j : Fin N, A i j * U k j w)) ^ p ≤ B)
    (hg_cpt : ∀ i, ∀ K ⊆ Ω, IsCompact K →
      Tendsto (fun k ↦ ∫ w in K, Real.exp (∑ j : Fin N, A i j * U k j w)) atTop (𝓝 0)) :
    let g : ℕ → Fin N → ℂ → ℝ := fun k i w ↦ Real.exp (∑ j : Fin N, A i j * U k j w)
    let W : ℕ → Fin N → ℂ → ℂ := fun k i z ↦ wirtingerDeriv (fun w ↦ (U k i w : ℂ)) z 1
    ∀ m : ℕ,
      (∀ k i, ContDiffOn ℝ (m + 1 : ℕ) (U k i) Ω) ∧
      (∀ i, ∀ K ⊆ Ω, IsCompact K →
        TendstoUniformlyOn (fun k z ↦ ‖iteratedFDeriv ℝ m (g k i) z‖) 0 atTop K) ∧
      (∀ i, ∀ K ⊆ Ω, IsCompact K →
        TendstoUniformlyOn (fun k z ↦ iteratedFDeriv ℝ m (W k i - H k i) z) 0 atTop K ∧
        TendstoUniformlyOn (fun k z ↦ iteratedFDeriv ℝ (m + 1) (U k i) z)
          (fun z ↦ (continuousMultilinearCurryRightEquiv' ℝ m ℂ ℝ).symm
            (iteratedFDeriv ℝ m (wirtingerGradientRecoveryCLM ∘ H_inf i) z)) atTop K ∧
        TendstoUniformlyOn (fun k z ↦ iteratedWirtingerDeriv m (W k i) z)
          (iteratedDeriv m (H_inf i)) atTop K) := by
  intro g W
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet; have hp1 : 1 < p := by linarith
  have hg_nn : ∀ k i, ∀ w ∈ Ω, 0 ≤ g k i w := fun _ _ _ _ ↦ (Real.exp_pos _).le
  have hg_int : ∀ k i, IntegrableOn (g k i) Ω := fun k i ↦ by
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ_bdd.measure_lt_top⟩
    exact (hg_lp k i).integrable (ENNReal.one_le_ofReal.mpr hp1.le)
  have hg_l1_zero : ∀ i, Tendsto (fun k ↦ ∫ w in Ω, g k i w) atTop (𝓝 0) := fun i ↦
    tendsto_setIntegral_zero_of_tight_lp hΩ_open hΩ_bdd hp (hg_nn · i) (hg_lp · i) (hg_bdd i)
      (hg_cpt i)
  have hH_iter : ∀ i n, DifferentiableOn ℂ (iteratedDeriv n (H_inf i)) Ω ∧
      TendstoLocallyUniformlyOn (fun k ↦ iteratedDeriv n (H k i))
        (iteratedDeriv n (H_inf i)) atTop Ω :=
    fun i n ↦ tendstoLocallyUniformlyOn_iteratedDeriv hΩ_open (hH_holo · i) (hH_lim i) n
  have hH_inf_holo : ∀ i, DifferentiableOn ℂ (H_inf i) Ω := fun i ↦ (hH_iter i 0).1
  have hderive_iii : ∀ n : ℕ,
      (∀ k i, ContDiffOn ℝ n (W k i) Ω) →
      (∀ i, ∀ K ⊆ Ω, IsCompact K →
        TendstoUniformlyOn (fun k z ↦ iteratedFDeriv ℝ n (W k i - H k i) z) 0 atTop K) →
      (∀ k i, ContDiffOn ℝ (n + 1 : ℕ) (U k i) Ω) ∧
      (∀ i, ∀ K ⊆ Ω, IsCompact K →
        TendstoUniformlyOn (fun k z ↦ iteratedFDeriv ℝ n (W k i - H k i) z) 0 atTop K ∧
        TendstoUniformlyOn (fun k z ↦ iteratedFDeriv ℝ (n + 1) (U k i) z)
          (fun z ↦ (continuousMultilinearCurryRightEquiv' ℝ n ℂ ℝ).symm
            (iteratedFDeriv ℝ n (wirtingerGradientRecoveryCLM ∘ H_inf i) z)) atTop K ∧
        TendstoUniformlyOn (fun k z ↦ iteratedWirtingerDeriv n (W k i) z)
          (iteratedDeriv n (H_inf i)) atTop K) := by
    intro n hW_cd hWH_unif
    have hU_cd : ∀ k i, ContDiffOn ℝ (n + 1 : ℕ) (U k i) Ω := fun k i ↦
      contDiffOn_succ_of_contDiffOn_wirtingerDeriv hΩ_open (hU_diff k i) (hW_cd k i)
    refine ⟨hU_cd, fun i K hKΩ hK ↦ ⟨hWH_unif i K hKΩ hK, ?_, ?_⟩⟩
    · -- `D^{n+1} U_{k,i} → D^n (Λ ∘ H_inf i)` uniformly on `K`
      let Λ := wirtingerGradientRecoveryCLM
      have hH_cd_at : ∀ k, ∀ z ∈ Ω, ContDiffAt ℝ n (H k i) z := fun k z hz ↦
        (((hH_holo k i).analyticOnNhd hΩ_open z hz).contDiffAt (n := (n : ℕ∞ω))).restrict_scalars ℝ
      have hHinf_cd_at : ∀ z ∈ Ω, ContDiffAt ℝ n (H_inf i) z := fun z hz ↦
        (((hH_inf_holo i).analyticOnNhd hΩ_open z hz).contDiffAt
          (n := (n : ℕ∞ω))).restrict_scalars ℝ
      have hW_cd_at : ∀ k, ∀ z ∈ Ω, ContDiffAt ℝ n (W k i) z := fun k z hz ↦
        (hW_cd k i).contDiffAt (hΩ_open.mem_nhds hz)
      have hH_unif_K : TendstoUniformlyOn (fun k ↦ iteratedDeriv n (H k i))
          (iteratedDeriv n (H_inf i)) atTop K :=
        (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
          ((hH_iter i n).2.mono hKΩ)
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have h1 := (Metric.tendstoUniformlyOn_iff.mp (hWH_unif i K hKΩ hK)) (ε / 4) (by positivity)
      have h2 := (Metric.tendstoUniformlyOn_iff.mp hH_unif_K) (ε / 4) (by positivity)
      filter_upwards [h1, h2] with k hk1 hk2 z hz; have hzΩ : z ∈ Ω := hKΩ hz
      have hfU_eq : fderiv ℝ (U k i) =ᶠ[𝓝 z] Λ ∘ W k i := by
        filter_upwards [hΩ_open.mem_nhds hzΩ] with w hw
        exact fderiv_eq_wirtingerGradientRecoveryCLM ((hU_diff k i).differentiableAt
          (hΩ_open.mem_nhds hw))
      have hDU : iteratedFDeriv ℝ (n + 1) (U k i) z =
          (continuousMultilinearCurryRightEquiv' ℝ n ℂ ℝ).symm
            (iteratedFDeriv ℝ n (Λ ∘ W k i) z) := by
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
        congr 1
        rw [← iteratedFDerivWithin_univ,
          Filter.EventuallyEq.iteratedFDerivWithin_eq (nhdsWithin_le_nhds hfU_eq)
            hfU_eq.eq_of_nhds n, iteratedFDerivWithin_univ]
      have hsub_Λ : iteratedFDeriv ℝ n (Λ ∘ W k i) z - iteratedFDeriv ℝ n (Λ ∘ H_inf i) z =
          iteratedFDeriv ℝ n (Λ ∘ (W k i - H k i)) z +
            iteratedFDeriv ℝ n (Λ ∘ (H k i - H_inf i)) z := by
        have hWH_cd : ContDiffAt ℝ n (W k i - H k i) z := (hW_cd_at k z hzΩ).sub (hH_cd_at k z hzΩ)
        have hsum_fn : (Λ ∘ W k i) = (Λ ∘ (W k i - H k i)) + (Λ ∘ H k i) := by
          ext w v; simp [sub_eq_add_neg]
        have hdiff_fn : (Λ ∘ (H k i - H_inf i)) = (Λ ∘ H k i) - (Λ ∘ H_inf i) := by
          ext w v; simp [sub_eq_add_neg]
        have hA1 : iteratedFDeriv ℝ n (Λ ∘ W k i) z =
            iteratedFDeriv ℝ n (Λ ∘ (W k i - H k i)) z + iteratedFDeriv ℝ n (Λ ∘ H k i) z := by
          rw [hsum_fn, ← iteratedFDerivWithin_univ]
          simpa [iteratedFDerivWithin_univ] using iteratedFDerivWithin_add_apply
            (Λ.contDiff.contDiffAt.comp z hWH_cd).contDiffWithinAt
            (Λ.contDiff.contDiffAt.comp z (hH_cd_at k z hzΩ)).contDiffWithinAt
            uniqueDiffOn_univ (mem_univ z)
        have hA2 : iteratedFDeriv ℝ n (Λ ∘ (H k i - H_inf i)) z =
            iteratedFDeriv ℝ n (Λ ∘ H k i) z - iteratedFDeriv ℝ n (Λ ∘ H_inf i) z := by
          rw [hdiff_fn, ← iteratedFDerivWithin_univ]
          simpa [iteratedFDerivWithin_univ] using iteratedFDerivWithin_sub_apply
            (Λ.contDiff.contDiffAt.comp z (hH_cd_at k z hzΩ)).contDiffWithinAt
            (Λ.contDiff.contDiffAt.comp z (hHinf_cd_at z hzΩ)).contDiffWithinAt
            uniqueDiffOn_univ (mem_univ z)
        rw [hA1, hA2]; abel
      have hb1 : ‖iteratedFDeriv ℝ n (Λ ∘ (W k i - H k i)) z‖ ≤
          2 * ‖iteratedFDeriv ℝ n (W k i - H k i) z‖ :=
        (Λ.norm_iteratedFDeriv_comp_left ((hW_cd_at k z hzΩ).sub (hH_cd_at k z hzΩ)) le_rfl).trans
          (mul_le_mul_of_nonneg_right norm_wirtingerGradientRecoveryCLM_le (norm_nonneg _))
      have hb2 : ‖iteratedFDeriv ℝ n (Λ ∘ (H k i - H_inf i)) z‖ ≤
          2 * ‖iteratedDeriv n (H k i) z - iteratedDeriv n (H_inf i) z‖ := by
        have hHH_holo : DifferentiableOn ℂ (H k i - H_inf i) Ω := (hH_holo k i).sub (hH_inf_holo i)
        have hn_eq := norm_iteratedFDeriv_real_eq_norm_iteratedDeriv_of_differentiableOn
          hΩ_open hHH_holo n hzΩ
        have hiter_sub : iteratedDeriv n (H k i - H_inf i) z =
            iteratedDeriv n (H k i) z - iteratedDeriv n (H_inf i) z := by
          simpa using iteratedDeriv_sub
            ((hH_holo k i).analyticOnNhd hΩ_open z hzΩ).contDiffAt
            ((hH_inf_holo i).analyticOnNhd hΩ_open z hzΩ).contDiffAt
        calc ‖iteratedFDeriv ℝ n (Λ ∘ (H k i - H_inf i)) z‖
            ≤ 2 * ‖iteratedFDeriv ℝ n (H k i - H_inf i) z‖ :=
              (Λ.norm_iteratedFDeriv_comp_left ((hH_cd_at k z hzΩ).sub (hHinf_cd_at z hzΩ))
                le_rfl).trans
                (mul_le_mul_of_nonneg_right norm_wirtingerGradientRecoveryCLM_le (norm_nonneg _))
          _ = 2 * ‖iteratedDeriv n (H k i) z - iteratedDeriv n (H_inf i) z‖ := by
              rw [hn_eq, hiter_sub]
      have hd1 : ‖iteratedFDeriv ℝ n (W k i - H k i) z‖ < ε / 4 := by
        simpa [dist_zero_left] using hk1 z hz
      have hd2 : ‖iteratedDeriv n (H k i) z - iteratedDeriv n (H_inf i) z‖ < ε / 4 := by
        simpa [dist_eq_norm, norm_sub_rev] using hk2 z hz
      rw [dist_eq_norm, norm_sub_rev, hDU]
      have huncurry : ‖(continuousMultilinearCurryRightEquiv' ℝ n ℂ ℝ).symm
          (iteratedFDeriv ℝ n (Λ ∘ W k i) z) -
          (continuousMultilinearCurryRightEquiv' ℝ n ℂ ℝ).symm
            (iteratedFDeriv ℝ n (Λ ∘ H_inf i) z)‖ =
          ‖iteratedFDeriv ℝ n (Λ ∘ W k i) z - iteratedFDeriv ℝ n (Λ ∘ H_inf i) z‖ := by
        rw [← (continuousMultilinearCurryRightEquiv' ℝ n ℂ ℝ).symm.map_sub]
        exact (continuousMultilinearCurryRightEquiv' ℝ n ℂ ℝ).symm.norm_map _
      rw [huncurry, hsub_Λ]
      calc ‖iteratedFDeriv ℝ n (Λ ∘ (W k i - H k i)) z +
            iteratedFDeriv ℝ n (Λ ∘ (H k i - H_inf i)) z‖
          ≤ ‖iteratedFDeriv ℝ n (Λ ∘ (W k i - H k i)) z‖ +
              ‖iteratedFDeriv ℝ n (Λ ∘ (H k i - H_inf i)) z‖ := norm_add_le _ _
        _ ≤ 2 * ‖iteratedFDeriv ℝ n (W k i - H k i) z‖ +
              2 * ‖iteratedDeriv n (H k i) z - iteratedDeriv n (H_inf i) z‖ := add_le_add hb1 hb2
        _ < 2 * (ε / 4) + 2 * (ε / 4) := by linarith
        _ = ε := by ring
    · -- `∂_z^n W_{k,i} → H_inf^{(n)}` uniformly on `K`
      have hH_unif_K : TendstoUniformlyOn (fun k ↦ iteratedDeriv n (H k i))
          (iteratedDeriv n (H_inf i)) atTop K :=
        (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
          ((hH_iter i n).2.mono hKΩ)
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have h1 := (Metric.tendstoUniformlyOn_iff.mp (hWH_unif i K hKΩ hK)) (ε / 2) (half_pos hε)
      have h2 := (Metric.tendstoUniformlyOn_iff.mp hH_unif_K) (ε / 2) (half_pos hε)
      filter_upwards [h1, h2] with k hk1 hk2 z hz; have hzΩ : z ∈ Ω := hKΩ hz
      have hH_cd_on : ContDiffOn ℝ n (H k i) Ω :=
        (((hH_holo k i).analyticOnNhd hΩ_open).contDiffOn (n := (n : ℕ∞ω))
          hΩ_open.uniqueDiffOn).restrict_scalars ℝ
      obtain ⟨_, hsub_eq, _⟩ := iteratedWirtingerDeriv_sub_eqOn hΩ_open n (hW_cd k i) hH_cd_on
      have hH_eq := iteratedWirtingerDeriv_eq_iteratedDeriv_of_differentiableOn hΩ_open
        (hH_holo k i) n hzΩ
      have hle_WH : ‖iteratedWirtingerDeriv n (W k i - H k i) z‖ ≤
          ‖iteratedFDeriv ℝ n (W k i - H k i) z‖ := by
        have hWH_n0 : ContDiffOn ℝ (n + 0 : ℕ) (W k i - H k i) Ω := by
          rw [Nat.add_zero]; exact (hW_cd k i).sub hH_cd_on
        simpa [norm_iteratedFDeriv_zero] using
          norm_iteratedFDeriv_iteratedWirtingerDeriv_le hΩ_open n 0 hWH_n0 z hzΩ
      have hsplit : iteratedWirtingerDeriv n (W k i) z - iteratedDeriv n (H_inf i) z =
          iteratedWirtingerDeriv n (W k i - H k i) z +
            (iteratedDeriv n (H k i) z - iteratedDeriv n (H_inf i) z) := by
        rw [hsub_eq hzΩ, Pi.sub_apply, hH_eq]; ring
      rw [dist_eq_norm, norm_sub_rev, hsplit]
      have hd1 : ‖iteratedFDeriv ℝ n (W k i - H k i) z‖ < ε / 2 := by
        simpa [dist_zero_left] using hk1 z hz
      have hd2 : ‖iteratedDeriv n (H k i) z - iteratedDeriv n (H_inf i) z‖ < ε / 2 := by
        simpa [dist_eq_norm, norm_sub_rev] using hk2 z hz
      calc ‖iteratedWirtingerDeriv n (W k i - H k i) z +
            (iteratedDeriv n (H k i) z - iteratedDeriv n (H_inf i) z)‖
          ≤ ‖iteratedWirtingerDeriv n (W k i - H k i) z‖ +
              ‖iteratedDeriv n (H k i) z - iteratedDeriv n (H_inf i) z‖ := norm_add_le _ _
        _ ≤ ‖iteratedFDeriv ℝ n (W k i - H k i) z‖ +
              ‖iteratedDeriv n (H k i) z - iteratedDeriv n (H_inf i) z‖ :=
            add_le_add hle_WH le_rfl
        _ < ε / 2 + ε / 2 := add_lt_add hd1 hd2
        _ = ε := add_halves ε
  have hlocal_split : ∀ k i z₀ R, ∀ (hR : 0 < R), closedBall z₀ (2 * R) ⊆ Ω →
      let b0 : ContDiffBump (0 : ℂ) := ⟨R, 3 * R / 2, hR, by linarith⟩
      let h_tr : ℂ → ℝ := fun w ↦ b0 w * g k i (z₀ + w)
      let I_tr : ℂ → ℂ := fun ζ ↦ ∫ w : ℂ, (h_tr w : ℂ) / (ζ - w)
      let E_loc : ℂ → ℂ := fun z ↦
        -(Real.pi : ℂ)⁻¹ * ∫ w in Ω, (((1 - b0 (w - z₀)) * g k i w : ℝ) : ℂ) / (z - w)
      DifferentiableOn ℂ E_loc (ball z₀ R) ∧
      (∀ z ∈ closedBall z₀ (R / 2), ‖E_loc z‖ ≤ 2 / (Real.pi * R) * ∫ w in Ω, g k i w) ∧
      Continuous h_tr ∧ Function.support h_tr ⊆ closedBall (0 : ℂ) (2 * R) ∧
      (∀ z ∈ ball z₀ R, W k i z = -(Real.pi : ℂ)⁻¹ * I_tr (z - z₀) + E_loc z + H k i z) := by
    intro k i z₀ R hR hcb_2R b0 h_tr I_tr E_loc
    have hb_one : ∀ w ∈ closedBall z₀ R, b0 (w - z₀) = 1 := fun w hw ↦
      b0.one_of_mem_closedBall (by simpa [mem_closedBall, dist_eq_norm] using hw)
    have hb_le : ∀ w, |1 - b0 (w - z₀)| ≤ 1 := fun w ↦
      abs_le.mpr ⟨by linarith [b0.le_one (x := w - z₀)], by linarith [b0.nonneg (x := w - z₀)]⟩
    obtain ⟨hE_diff, hE_int, hE_le⟩ :=
      differentiableOn_far_cauchy hΩ_meas (hg_int k i) (hg_nn k i)
        hR (χ := fun w ↦ b0 (w - z₀)) (b0.continuous.comp (continuous_id.sub continuous_const))
        hb_one hb_le
    have hg_cont : ContinuousOn (g k i) Ω := Real.continuous_exp.comp_continuousOn
      ((contDiffOn_zero (𝕜 := ℝ)).mp (ContDiffOn.sum fun j _ ↦
        (contDiffOn_const (𝕜 := ℝ)).mul
          ((contDiffOn_zero (𝕜 := ℝ)).mpr (hU_diff k j).continuousOn)))
    have hb_tsupp_tr : tsupport (b0 : ℂ → ℝ) ⊆ {w : ℂ | z₀ + w ∈ Ω} := by
      rw [b0.tsupport_eq]; intro w hw
      exact hcb_2R (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact (mem_closedBall_zero_iff.mp hw).trans (by dsimp [b0]; linarith))
    have hh_tr_cont : Continuous h_tr := by
      simpa [contDiff_zero] using
        (contDiffOn_zero.mpr (hg_cont.comp (continuous_const.add continuous_id).continuousOn
          fun _ hw ↦ hw)).contDiff_smul_of_tsupport_subset
          (hΩ_open.preimage (continuous_const.add continuous_id))
          (contDiffOn_zero.mpr b0.continuous.continuousOn) hb_tsupp_tr
    have hh_tr_supp : Function.support h_tr ⊆ closedBall (0 : ℂ) (2 * R) := fun w hw ↦
      closedBall_subset_closedBall (by dsimp [b0]; linarith)
        (b0.tsupport_eq ▸ subset_tsupport _ (fun h0 ↦ hw (by simp [h_tr, h0])))
    refine ⟨hE_diff, hE_le, hh_tr_cont, hh_tr_supp, fun z hz ↦ ?_⟩
    have hzΩ : z ∈ Ω := hcb_2R (ball_subset_closedBall (ball_subset_ball (by linarith) hz))
    have hI_eq_set : I_tr (z - z₀) = ∫ w in Ω, (b0 (w - z₀) * g k i w : ℂ) / (z - w) := by
      have h1 : I_tr (z - z₀) = ∫ w : ℂ, (b0 (w - z₀) * g k i w : ℂ) / (z - w) := by
        rw [← integral_add_left_eq_self (μ := volume)
          (fun w : ℂ ↦ (b0 (w - z₀) * g k i w : ℂ) / (z - w)) z₀]
        refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        simp only [h_tr, Complex.ofReal_mul, add_sub_cancel_left,
          show z - z₀ - w = z - (z₀ + w) by ring]
      rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro w hw
      have hb0w : b0 (w - z₀) = 0 := by
        by_contra hne; exact hw (by simpa using hb_tsupp_tr (subset_tsupport _ hne))
      simp [hb0w]
    have hint1 : IntegrableOn (fun w : ℂ ↦ (b0 (w - z₀) * g k i w : ℂ) / (z - w)) Ω := by
      have hh_cpt : HasCompactSupport (fun w ↦ b0 (w - z₀) * g k i w) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ (2 * R))
          fun w hw ↦ ?_
        have hmem : w - z₀ ∈ closedBall (0 : ℂ) (2 * R) :=
          closedBall_subset_closedBall (by linarith : 3 * R / 2 ≤ 2 * R)
            (b0.tsupport_eq ▸ subset_tsupport _ (fun h0 ↦ hw (by simp [h0])))
        rwa [mem_closedBall_zero_iff, ← dist_eq_norm, ← mem_closedBall] at hmem
      have hh_cont : Continuous (fun w ↦ b0 (w - z₀) * g k i w) :=
        (hh_tr_cont.comp (continuous_id.sub (continuous_const (y := z₀)))).congr fun w ↦ by
          simp [h_tr]
      exact ((Complex.locallyIntegrable_sub_inv z).integrable_smul_right_of_hasCompactSupport
        (Complex.ofRealCLM.continuous.comp hh_cont)
        (hh_cpt.comp_left Complex.ofReal_zero)).integrableOn.congr_fun
        (fun w _ ↦ by simp [div_eq_inv_mul]) hΩ_meas
    have hsum_int : (∫ w in Ω, (b0 (w - z₀) * g k i w : ℂ) / (z - w)) +
        (∫ w in Ω, (((1 - b0 (w - z₀)) * g k i w : ℝ) : ℂ) / (z - w)) =
        ∫ w in Ω, (g k i w : ℂ) / (z - w) := by
      rw [← integral_add hint1 (hE_int z hz)]
      exact setIntegral_congr_fun hΩ_meas fun w _ ↦ by push_cast; ring
    dsimp only [W, E_loc]; rw [hW_eq k i z hzΩ, hI_eq_set]
    linear_combination -(Real.pi : ℂ)⁻¹ * hsum_int.symm
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | m
    · -- Base case `m = 0`
      have hW_cont : ∀ k i, ContDiffOn ℝ 0 (W k i) Ω := fun k i ↦ by
        rw [contDiffOn_zero]; refine continuousOn_of_forall_continuousAt fun z₀ hz₀ ↦ ?_
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hΩ_open.mem_nhds hz₀)
        let R : ℝ := r / 3; have hR : 0 < R := by dsimp [R]; linarith
        have hcb_2R : closedBall z₀ (2 * R) ⊆ Ω :=
          (closedBall_subset_ball (by dsimp [R]; linarith)).trans hball
        obtain ⟨hE_diff, _, hh_tr_cont, hh_tr_supp, hsplit⟩ := hlocal_split k i z₀ R hR hcb_2R
        have hI_cont := (continuous_cauchy_of_compact_support hh_tr_cont
          hh_tr_supp).comp (continuous_id.sub (continuous_const (y := z₀)))
        refine (((hI_cont.continuousAt.const_mul (-(Real.pi : ℂ)⁻¹)).add
          (hE_diff.continuousOn.continuousAt (ball_mem_nhds z₀ hR))).add
          ((hH_holo k i).continuousOn.continuousAt (hΩ_open.mem_nhds hz₀))).congr ?_
        filter_upwards [ball_mem_nhds z₀ hR] with z hz
        dsimp only [Function.comp_apply]; exact (hsplit z hz).symm
      have hWH_unif_0 : ∀ i, ∀ K ⊆ Ω, IsCompact K →
          TendstoUniformlyOn (fun k z ↦ iteratedFDeriv ℝ 0 (W k i - H k i) z) 0 atTop K := by
        intro i K hKΩ hK
        refine tendstoUniformlyOn_of_locally_closedBall hΩ_open (fun z₀ _ R hR hcb_2R ↦ ?_) hKΩ hK
        obtain ⟨B, hB⟩ := hg_bdd i; let M_p : ℝ := (max B 0) ^ (1 / p) + 1
        let q : ℝ := Real.conjExponent p
        have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
        have hq_lt2 : q < 2 := by
          have h1 : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
          have h2 : 1 / p < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hp
          exact (one_div_lt_one_div zero_lt_two hpq.symm.pos).mp (by linarith)
        have hexp_pos : 0 < (2 - q) / q := div_pos (by linarith) hpq.symm.pos
        let C_p : ℝ := Real.pi⁻¹ * (2 * Real.pi / (2 - q)) ^ (1 / q) * M_p + 1
        have hCp_pos : 0 < C_p := by positivity
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        let δ : ℝ := min R ((ε / (2 * C_p)) ^ (q / (2 - q)))
        have hδ_pos : 0 < δ := lt_min hR (Real.rpow_pos_of_pos (by positivity) _)
        have hδ_le_R : δ ≤ R := min_le_left _ _
        have hδ_pow : Real.pi⁻¹ * (2 * Real.pi * δ ^ (2 - q) / (2 - q)) ^ (1 / q) * M_p ≤
            ε / 2 := by
          have hle : δ ≤ (ε / (2 * C_p)) ^ (q / (2 - q)) := min_le_right _ _
          have hpow : δ ^ ((2 - q) / q) ≤ ε / (2 * C_p) := by
            calc δ ^ ((2 - q) / q)
                ≤ ((ε / (2 * C_p)) ^ (q / (2 - q))) ^ ((2 - q) / q) :=
                  Real.rpow_le_rpow hδ_pos.le hle hexp_pos.le
              _ = ε / (2 * C_p) := by
                  rw [← Real.rpow_mul (by positivity),
                    div_mul_div_cancel₀ (by linarith : 2 - q ≠ 0),
                    div_self hpq.symm.pos.ne', Real.rpow_one]
          have hsplit_rpow : (2 * Real.pi * δ ^ (2 - q) / (2 - q)) ^ (1 / q) =
              (2 * Real.pi / (2 - q)) ^ (1 / q) * δ ^ ((2 - q) / q) := by
            rw [mul_div_right_comm, Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hδ_pos.le, mul_one_div]
          rw [hsplit_rpow]
          calc Real.pi⁻¹ * ((2 * Real.pi / (2 - q)) ^ (1 / q) * δ ^ ((2 - q) / q)) * M_p
              ≤ C_p * δ ^ ((2 - q) / q) := by
                have hd_nn : 0 ≤ δ ^ ((2 - q) / q) := by positivity
                dsimp [C_p]; nlinarith
            _ ≤ C_p * (ε / (2 * C_p)) := mul_le_mul_of_nonneg_left hpow hCp_pos.le
            _ = ε / 2 := by field_simp [hCp_pos.ne']
        have hlim' : ∀ᶠ k in atTop, 2 / (Real.pi * (δ / 2)) * ∫ w in Ω, g k i w < ε / 2 := by
          have h0 := (hg_l1_zero i).const_mul (2 / (Real.pi * (δ / 2)))
          rw [mul_zero] at h0; exact h0.eventually (gt_mem_nhds (half_pos hε))
        filter_upwards [hlim'] with k hk z hz
        have hz_R4 : ‖z - z₀‖ ≤ R / 4 := by simpa [mem_closedBall, dist_eq_norm] using hz
        have hcb_z_Ω : closedBall z δ ⊆ Ω := fun w hw ↦ hcb_2R (by
          rw [mem_closedBall, dist_eq_norm] at hw ⊢
          calc ‖w - z₀‖ = ‖(w - z) + (z - z₀)‖ := by ring_nf
            _ ≤ ‖w - z‖ + ‖z - z₀‖ := norm_add_le _ _
            _ ≤ 2 * R := by linarith)
        obtain ⟨_, hE_le, _, _, hsplit_z⟩ := hlocal_split k i z (δ / 2) (half_pos hδ_pos)
          (by rwa [show 2 * (δ / 2) = δ by ring])
        let b0 : ContDiffBump (0 : ℂ) := ⟨δ / 2, 3 * (δ / 2) / 2, half_pos hδ_pos, by linarith⟩
        have hWH_eq : W k i z - H k i z =
            -(Real.pi : ℂ)⁻¹ * (∫ w in ball z δ, (((b0 (w - z) * g k i w : ℝ) : ℂ)) / (z - w)) +
              (-(Real.pi : ℂ)⁻¹ * ∫ w in Ω, (((1 - b0 (w - z)) * g k i w : ℝ) : ℂ) / (z - w)) := by
          have h1 := hsplit_z z (mem_ball_self (half_pos hδ_pos))
          have hI0 : (∫ w : ℂ, (((b0 w * g k i (z + w) : ℝ) : ℂ)) / ((z - z) - w)) =
              ∫ w in ball z δ, (((b0 (w - z) * g k i w : ℝ) : ℂ)) / (z - w) := by
            have hsub := integral_add_left_eq_self (μ := volume)
              (fun w : ℂ ↦ (((b0 (w - z) * g k i w : ℝ) : ℂ)) / (z - w)) z
            have hset_eq : ∫ w in ball z δ, (((b0 (w - z) * g k i w : ℝ) : ℂ)) / (z - w) =
                ∫ w : ℂ, (((b0 (w - z) * g k i w : ℝ) : ℂ)) / (z - w) := by
              refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ ?_
              have hb0 : b0 (w - z) = 0 := by
                by_contra hne
                have hm := subset_tsupport _ hne
                rw [b0.tsupport_eq, mem_closedBall_zero_iff] at hm
                exact hw (by rw [mem_ball, dist_eq_norm]; dsimp [b0] at hm; linarith)
              simp [hb0]
            rw [hset_eq, ← hsub]; exact integral_congr_ae (ae_of_all _ fun w ↦ by
              simp only [sub_self, add_sub_cancel_left, show (0 : ℂ) - w = z - (z + w) by ring])
          dsimp only at h1; rw [hI0] at h1; linear_combination h1
        have hbg_lp : MemLp (fun w : ℂ ↦ (((b0 (w - z) * g k i w : ℝ) : ℂ))) (ENNReal.ofReal p)
            (volume.restrict (ball z δ)) := by
          have hg_ball : MemLp (g k i) (ENNReal.ofReal p) (volume.restrict (ball z δ)) :=
            (hg_lp k i).mono_measure
              (Measure.restrict_mono (ball_subset_closedBall.trans hcb_z_Ω) le_rfl)
          refine MemLp.mono' hg_ball
            (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
              (((b0.continuous.comp
                (continuous_id.sub (continuous_const (y := z)))).aestronglyMeasurable).mul
                hg_ball.aestronglyMeasurable)) ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
          have hwΩ : w ∈ Ω := hcb_z_Ω (ball_subset_closedBall hw)
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg b0.nonneg, abs_of_nonneg (hg_nn k i w hwΩ)]
          exact mul_le_of_le_one_left (hg_nn k i w hwΩ) b0.le_one
        have hnear := norm_setIntegral_div_sub_le_of_subset_ball measurableSet_ball hp hδ_pos
          (Subset.refl (ball z δ)) hbg_lp
        have hlp_le :
            (∫ w in ball z δ, ‖(((b0 (w - z) * g k i w : ℝ) : ℂ))‖ ^ p) ^ (1 / p) ≤ M_p := by
          have hg_lp_int : IntegrableOn (fun w ↦ ‖g k i w‖ ^ p) Ω := by
            have h := (integrable_norm_rpow_iff (hg_lp k i).aestronglyMeasurable
              (by positivity) (by simp)).2 (hg_lp k i)
            simpa only [IntegrableOn, ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using h
          have hle1 : ∫ w in ball z δ, ‖(((b0 (w - z) * g k i w : ℝ) : ℂ))‖ ^ p ≤
              ∫ w in ball z δ, ‖g k i w‖ ^ p := by
            refine setIntegral_mono_on (by
              have h := (integrable_norm_rpow_iff hbg_lp.aestronglyMeasurable (by positivity)
                (by simp)).2 hbg_lp
              simpa only [IntegrableOn, ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using h)
              (hg_lp_int.mono_set (ball_subset_closedBall.trans hcb_z_Ω)) measurableSet_ball
              fun w hw ↦ Real.rpow_le_rpow (by positivity) (by
                have hwΩ := hcb_z_Ω (ball_subset_closedBall hw)
                rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg b0.nonneg,
                  abs_of_nonneg (hg_nn k i w hwΩ), Real.norm_of_nonneg (hg_nn k i w hwΩ)]
                exact mul_le_of_le_one_left (hg_nn k i w hwΩ) b0.le_one) (by linarith)
          have hle2 := setIntegral_mono_set (s := ball z δ) (t := Ω) hg_lp_int
            (Eventually.of_forall fun _ ↦ by positivity)
            (Eventually.of_forall fun _ hw ↦ hcb_z_Ω (ball_subset_closedBall hw))
          have heqΩ : ∫ w in Ω, ‖g k i w‖ ^ p = ∫ w in Ω, (g k i w) ^ p :=
            setIntegral_congr_fun hΩ_meas fun w hw ↦ by rw [Real.norm_of_nonneg (hg_nn k i w hw)]
          rw [heqΩ] at hle2; exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
            ((hle1.trans hle2).trans ((hB k).trans (le_max_left _ _))) (by positivity)).trans
            (le_add_of_nonneg_right zero_le_one)
        rw [Pi.zero_apply, dist_zero_left, norm_iteratedFDeriv_zero, Pi.sub_apply, hWH_eq]
        have h1_le :
            ‖-(Real.pi : ℂ)⁻¹ * ∫ w in ball z δ, (((b0 (w - z) * g k i w : ℝ) : ℂ)) / (z - w)‖ ≤
            ε / 2 := by
          rw [norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
          calc Real.pi⁻¹ * ‖∫ w in ball z δ, (((b0 (w - z) * g k i w : ℝ) : ℂ)) / (z - w)‖
              ≤ Real.pi⁻¹ * ((2 * Real.pi * δ ^ (2 - q) / (2 - q)) ^ (1 / q) * M_p) :=
                mul_le_mul_of_nonneg_left
                  (hnear.trans (mul_le_mul_of_nonneg_left hlp_le (by positivity))) (by positivity)
            _ = Real.pi⁻¹ * (2 * Real.pi * δ ^ (2 - q) / (2 - q)) ^ (1 / q) * M_p := by ring
            _ ≤ ε / 2 := hδ_pow
        have h2_le := hE_le z (mem_closedBall_self (by positivity))
        calc ‖-(Real.pi : ℂ)⁻¹ * (∫ w in ball z δ, (((b0 (w - z) * g k i w : ℝ) : ℂ)) / (z - w)) +
              -(Real.pi : ℂ)⁻¹ * ∫ w in Ω, (((1 - b0 (w - z)) * g k i w : ℝ) : ℂ) / (z - w)‖
            ≤ ε / 2 + 2 / (Real.pi * (δ / 2)) * ∫ w in Ω, g k i w :=
              (norm_add_le _ _).trans (add_le_add h1_le h2_le)
          _ < ε / 2 + ε / 2 := by linarith
          _ = ε := add_halves ε
      obtain ⟨hU_1, hiii_0⟩ := hderive_iii 0 hW_cont hWH_unif_0
      have hg_unif_0 : ∀ i, ∀ K ⊆ Ω, IsCompact K →
          TendstoUniformlyOn (fun k z ↦ ‖iteratedFDeriv ℝ 0 (g k i) z‖) 0 atTop K := by
        intro i K hKΩ hK
        let u : ℕ → ℂ → ℝ := fun k w ↦ ∑ j : Fin N, A i j * U k j w
        have hu_cd : ∀ k, ContDiffOn ℝ 1 (u k) Ω := fun k ↦
          ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (hU_1 k j)
        have hgrad : ∀ L ⊆ Ω, IsCompact L → ∃ C : ℝ, ∀ k, ∀ z ∈ L, ‖fderiv ℝ (u k) z‖ ≤ C := by
          intro L hLΩ hL
          have hU_grad : ∀ j : Fin N, ∃ Cj : ℝ, ∀ k, ∀ z ∈ L, ‖fderiv ℝ (U k j) z‖ ≤ Cj := by
            intro j
            obtain ⟨M_inf, hM_inf⟩ := hL.exists_bound_of_continuousOn
              ((hH_inf_holo j).continuousOn.mono hLΩ)
            have hunif_j := (Metric.tendstoUniformlyOn_iff.mp (hiii_0 j L hLΩ hL).2.2) 1 one_pos
            obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hunif_j
            let S_fin : Finset ℕ := Finset.range K₀
            have hfin_bdd : ∀ k < K₀, ∃ B_k : ℝ, ∀ z ∈ L, ‖fderiv ℝ (U k j) z‖ ≤ B_k := fun k _ ↦ by
              obtain ⟨Bk, hBk⟩ := hL.exists_bound_of_continuousOn
                (((by simpa using hU_1 k j :
                  ContDiffOn ℝ ((0 : ℕ∞ω) + 1) (U k j) Ω).fderiv_of_isOpen
                  hΩ_open le_rfl).continuousOn.mono hLΩ)
              exact ⟨Bk, hBk⟩
            choose B_fn hB_fn using fun k : S_fin ↦ hfin_bdd k.1 (Finset.mem_range.mp k.2)
            let B_fin : ℝ := ∑ k ∈ S_fin.attach, max (B_fn k) 0
            refine ⟨max B_fin (2 * (M_inf + 1)), fun k z hz ↦ ?_⟩
            by_cases hk : k < K₀
            · have hk_mem : (⟨k, Finset.mem_range.mpr hk⟩ : S_fin) ∈ S_fin.attach :=
                Finset.mem_attach _ _
              exact ((hB_fn ⟨k, Finset.mem_range.mpr hk⟩ z hz).trans (le_max_left _ 0)).trans
                ((Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) hk_mem).trans (le_max_left _ _))
            · have hk_ge : K₀ ≤ k := le_of_not_gt hk
              have hd := hK₀ k hk_ge z hz
              rw [iteratedWirtingerDeriv_zero, iteratedDeriv_zero, dist_eq_norm] at hd
              have hW_le : ‖W k j z‖ ≤ M_inf + 1 := by
                have := norm_sub_norm_le (W k j z) (H_inf j z)
                rw [norm_sub_rev] at hd; linarith [hM_inf z hz]
              exact (norm_fderiv_le_two_mul_norm_wirtingerDeriv
                ((hU_diff k j).differentiableAt (hΩ_open.mem_nhds (hLΩ hz)))).trans
                ((by linarith : 2 * ‖W k j z‖ ≤ 2 * (M_inf + 1)).trans (le_max_right _ _))
          choose Cj hCj using hU_grad
          refine ⟨∑ j : Fin N, |A i j| * max (Cj j) 0, fun k z hz ↦ ?_⟩
          have hfsum : fderiv ℝ (u k) z = ∑ j : Fin N, A i j • fderiv ℝ (U k j) z := by
            have hd : ∀ j : Fin N, HasFDerivAt (fun w ↦ A i j * U k j w)
                (A i j • fderiv ℝ (U k j) z) z := fun j ↦ by
              simpa using (((hU_diff k j).differentiableAt
                (hΩ_open.mem_nhds (hLΩ hz))).hasFDerivAt.const_mul (A i j))
            exact (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hd j).fderiv
          rw [hfsum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((hCj j k z hz).trans (le_max_left _ _)) (abs_nonneg _)
        have hexp := tendstoUniformlyOn_exp_zero_of_isCompact hΩ_open hu_cd hgrad (hg_cpt i) hKΩ hK
        exact hexp.congr (Eventually.of_forall fun k z _ ↦ by
          simp [norm_iteratedFDeriv_zero, g, u, abs_of_pos (Real.exp_pos _)])
      exact ⟨hU_1, hg_unif_0, hiii_0⟩
    · -- Inductive step `m + 1`
      have hU_m1 : ∀ k j, ContDiffOn ℝ (m + 1 : ℕ) (U k j) Ω := (ih m (Nat.lt_succ_self m)).1
      have hg_m1_cd : ∀ k i, ContDiffOn ℝ (m + 1 : ℕ) (g k i) Ω := fun k i ↦
        Real.contDiff_exp.comp_contDiffOn
          (ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (hU_m1 k j))
      have hg_unif_succ : ∀ i, ∀ K ⊆ Ω, IsCompact K →
          TendstoUniformlyOn (fun k z ↦ ‖iteratedFDeriv ℝ (m + 1) (g k i) z‖) 0 atTop K := by
        intro i K hKΩ hK
        refine tendstoUniformlyOn_of_locally_closedBall hΩ_open (fun z₀ _ R hR hcb_2R ↦ ?_) hKΩ hK
        let K_ball : Set ℂ := closedBall z₀ (R / 4)
        have hKb_Ω : K_ball ⊆ Ω := (closedBall_subset_closedBall (by linarith)).trans hcb_2R
        have hKb_cpt : IsCompact K_ball := isCompact_closedBall z₀ (R / 4)
        let Du : ℕ → ℂ → (ℂ →L[ℝ] ℝ) := fun k z ↦ ∑ j : Fin N, A i j • fderiv ℝ (U k j) z
        have hDu_cd : ∀ k, ContDiffOn ℝ m (Du k) Ω := fun k ↦
          ContDiffOn.sum fun j _ ↦ ContDiffOn.smul (contDiffOn_const (c := A i j))
            ((by simpa using hU_m1 k j : ContDiffOn ℝ ((m : ℕ∞ω) + 1) (U k j) Ω).fderiv_of_isOpen
              hΩ_open le_rfl)
        have hDu_bdd : ∀ b ≤ m, ∃ C_b ≥ (0 : ℝ), ∀ k, ∀ z ∈ K_ball,
            ‖iteratedFDeriv ℝ b (Du k) z‖ ≤ C_b := by
          intro b hb
          have hU_b : ∀ j : Fin N, ∃ M_j ≥ (0 : ℝ), ∀ k, ∀ z ∈ K_ball,
              ‖iteratedFDeriv ℝ b (fderiv ℝ (U k j)) z‖ ≤ M_j := by
            intro j
            have hb_ih := (ih b (Nat.lt_succ_of_le hb)).2.2 j K_ball hKb_Ω hKb_cpt
            have hunif_b := (Metric.tendstoUniformlyOn_iff.mp hb_ih.2.1) 1 one_pos
            obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hunif_b
            have hH_cd_inf : ContDiffOn ℝ b (wirtingerGradientRecoveryCLM ∘ H_inf j) Ω :=
              wirtingerGradientRecoveryCLM.contDiff.comp_contDiffOn
                ((((hH_inf_holo j).analyticOnNhd hΩ_open).contDiffOn (n := (b : ℕ∞ω))
                  hΩ_open.uniqueDiffOn).restrict_scalars ℝ)
            obtain ⟨M_inf, hM_inf⟩ := hKb_cpt.exists_bound_of_continuousOn
              (((hH_cd_inf.continuousOn_iteratedFDerivWithin le_rfl hΩ_open.uniqueDiffOn).congr
                fun z hz ↦ (iteratedFDerivWithin_of_isOpen b hΩ_open hz).symm).mono hKb_Ω)
            let S_fin : Finset ℕ := Finset.range K₀
            have hfin_k : ∀ k < K₀, ∃ B_k : ℝ, ∀ z ∈ K_ball,
                ‖iteratedFDeriv ℝ (b + 1) (U k j) z‖ ≤ B_k := fun k _ ↦
              hKb_cpt.exists_bound_of_continuousOn
                (((((ih b (Nat.lt_succ_of_le hb)).1 k j).continuousOn_iteratedFDerivWithin
                  le_rfl hΩ_open.uniqueDiffOn).congr fun z hz ↦
                    (iteratedFDerivWithin_of_isOpen (b + 1) hΩ_open hz).symm).mono hKb_Ω)
            choose B_fn hB_fn using fun k : S_fin ↦ hfin_k k.1 (Finset.mem_range.mp k.2)
            let B_fin : ℝ := ∑ k ∈ S_fin.attach, max (B_fn k) 0
            refine ⟨max B_fin (max M_inf 0 + 1), by positivity, fun k z hz ↦ ?_⟩
            rw [norm_iteratedFDeriv_fderiv]
            by_cases hk : k < K₀
            · have hk_mem : (⟨k, Finset.mem_range.mpr hk⟩ : S_fin) ∈ S_fin.attach :=
                Finset.mem_attach _ _
              exact ((hB_fn ⟨k, Finset.mem_range.mpr hk⟩ z hz).trans (le_max_left _ 0)).trans
                ((Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) hk_mem).trans (le_max_left _ _))
            · have hd := hK₀ k (le_of_not_gt hk) z hz
              rw [dist_eq_norm] at hd
              have htri := norm_sub_norm_le (iteratedFDeriv ℝ (b + 1) (U k j) z)
                ((continuousMultilinearCurryRightEquiv' ℝ b ℂ ℝ).symm
                  (iteratedFDeriv ℝ b (wirtingerGradientRecoveryCLM ∘ H_inf j) z))
              rw [norm_sub_rev] at hd
              have hle_inf : ‖(continuousMultilinearCurryRightEquiv' ℝ b ℂ ℝ).symm
                  (iteratedFDeriv ℝ b (wirtingerGradientRecoveryCLM ∘ H_inf j) z)‖ ≤
                  max M_inf 0 := by
                rw [(continuousMultilinearCurryRightEquiv' ℝ b ℂ ℝ).symm.norm_map]
                exact (hM_inf z hz).trans (le_max_left _ _)
              exact (by linarith : ‖iteratedFDeriv ℝ (b + 1) (U k j) z‖ ≤ max M_inf 0 + 1).trans
                (le_max_right _ _)
          choose M_j hM_j using hU_b
          refine ⟨∑ j : Fin N, |A i j| * M_j j, Finset.sum_nonneg fun j _ ↦
            mul_nonneg (abs_nonneg _) (hM_j j).1, fun k z hz ↦ ?_⟩
          have hzΩ : z ∈ Ω := hKb_Ω hz; have hsum_eq : iteratedFDeriv ℝ b (Du k) z =
              ∑ j : Fin N, iteratedFDeriv ℝ b (fun w ↦ A i j • fderiv ℝ (U k j) w) z :=
            iteratedFDeriv_fun_sum_apply fun j _ ↦
              (ContDiffOn.smul (contDiffOn_const (c := A i j))
                (((ih b (Nat.lt_succ_of_le hb)).1 k j |>.of_le (by norm_cast) :
                  ContDiffOn ℝ ((b : ℕ∞ω) + 1) (U k j) Ω).fderiv_of_isOpen hΩ_open
                  le_rfl)).contDiffAt (hΩ_open.mem_nhds hzΩ)
          rw [hsum_eq]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          have hsmul_norm : ‖iteratedFDeriv ℝ b (fun w ↦ A i j • fderiv ℝ (U k j) w) z‖ ≤
              |A i j| * ‖iteratedFDeriv ℝ b (fderiv ℝ (U k j)) z‖ := by
            let L_s : (ℂ →L[ℝ] ℝ) →L[ℝ] (ℂ →L[ℝ] ℝ) := A i j • ContinuousLinearMap.id ℝ (ℂ →L[ℝ] ℝ)
            have hL_le : ‖L_s‖ ≤ |A i j| :=
              ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun T ↦ by
                simp [L_s, norm_smul]
            have hf_at : ContDiffAt ℝ b (fderiv ℝ (U k j)) z :=
              (((ih b (Nat.lt_succ_of_le hb)).1 k j |>.of_le (by norm_cast) :
                ContDiffOn ℝ ((b : ℕ∞ω) + 1) (U k j) Ω).fderiv_of_isOpen hΩ_open
                le_rfl).contDiffAt (hΩ_open.mem_nhds hzΩ)
            exact (L_s.norm_iteratedFDeriv_comp_left hf_at le_rfl).trans
              (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _))
          exact hsmul_norm.trans (mul_le_mul_of_nonneg_left ((hM_j j).2 k z hz) (abs_nonneg _))
        choose C_fn hC_fn using fun a : Fin (m + 1) ↦ hDu_bdd (m - a.1) (Nat.sub_le m a.1)
        let C_tot : ℝ := ∑ a : Fin (m + 1), (m.choose a.1 : ℝ) * (C_fn a + 1) + 1
        have hCtot_pos : 0 < C_tot :=
          add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun a _ ↦
            mul_nonneg (Nat.cast_nonneg _) (by linarith [(hC_fn a).1])) one_pos
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        have hall : ∀ a : Fin (m + 1), ∀ᶠ k in atTop, ∀ z ∈ K_ball,
            ‖iteratedFDeriv ℝ a.1 (g k i) z‖ < ε / C_tot := fun a ↦ by
          have hunif_a := (Metric.tendstoUniformlyOn_iff.mp
            ((ih a.1 (Fin.is_lt a)).2.1 i K_ball hKb_Ω hKb_cpt)) (ε / C_tot) (by positivity)
          filter_upwards [hunif_a] with k hk z hz; simpa [dist_zero_left] using hk z hz
        rw [← Filter.eventually_all] at hall
        filter_upwards [hall] with k hk z hz; have hzΩ : z ∈ Ω := hKb_Ω hz
        have hfg_eq : fderiv ℝ (g k i) =ᶠ[𝓝 z] fun w ↦ g k i w • Du k w := by
          filter_upwards [hΩ_open.mem_nhds hzΩ] with w hw
          have hd_sum : HasFDerivAt (fun y ↦ ∑ j : Fin N, A i j * U k j y) (Du k w) w :=
            HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ by
              simpa using (((hU_diff k j).differentiableAt
                (hΩ_open.mem_nhds hw)).hasFDerivAt.const_mul (A i j))
          simpa [g, smul_eq_mul] using (hd_sum.exp).fderiv
        have hnorm_eq : ‖iteratedFDeriv ℝ (m + 1) (g k i) z‖ =
            ‖iteratedFDerivWithin ℝ m (fun w ↦ g k i w • Du k w) Ω z‖ := by
          rw [← norm_iteratedFDeriv_fderiv, ← iteratedFDerivWithin_of_isOpen m hΩ_open hzΩ,
            Filter.EventuallyEq.iteratedFDerivWithin_eq (nhdsWithin_le_nhds hfg_eq)
              hfg_eq.eq_of_nhds m]
        have hleib := norm_iteratedFDerivWithin_smul_le
          ((hg_m1_cd k i).of_le (Nat.cast_le.mpr m.le_succ)) (hDu_cd k) hΩ_open.uniqueDiffOn hzΩ
          (le_rfl : (m : ℕ∞ω) ≤ m)
        rw [Pi.zero_apply, dist_zero_left, Real.norm_of_nonneg (norm_nonneg _), hnorm_eq]
        have hsum_rew : (∑ a ∈ Finset.range (m + 1),
            (m.choose a : ℝ) * ‖iteratedFDerivWithin ℝ a (g k i) Ω z‖ *
              ‖iteratedFDerivWithin ℝ (m - a) (Du k) Ω z‖) =
            ∑ a : Fin (m + 1), (m.choose a.1 : ℝ) * ‖iteratedFDeriv ℝ a.1 (g k i) z‖ *
              ‖iteratedFDeriv ℝ (m - a.1) (Du k) z‖ := by
          rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [iteratedFDerivWithin_of_isOpen a hΩ_open hzΩ,
            iteratedFDerivWithin_of_isOpen (m - a) hΩ_open hzΩ]
        calc ‖iteratedFDerivWithin ℝ m (fun w ↦ g k i w • Du k w) Ω z‖
            ≤ ∑ a : Fin (m + 1), (m.choose a.1 : ℝ) * ‖iteratedFDeriv ℝ a.1 (g k i) z‖ *
                ‖iteratedFDeriv ℝ (m - a.1) (Du k) z‖ := hleib.trans_eq hsum_rew
          _ ≤ ∑ a : Fin (m + 1), (m.choose a.1 : ℝ) * (ε / C_tot) * (C_fn a + 1) :=
              Finset.sum_le_sum fun a _ ↦ mul_le_mul
                (mul_le_mul_of_nonneg_left (hk a z hz).le (Nat.cast_nonneg _))
                (by linarith [(hC_fn a).2 k z hz]) (norm_nonneg _) (by positivity)
          _ = (ε / C_tot) * ∑ a : Fin (m + 1), (m.choose a.1 : ℝ) * (C_fn a + 1) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
          _ < (ε / C_tot) * C_tot :=
              mul_lt_mul_of_pos_left (lt_add_of_pos_right _ one_pos) (div_pos hε hCtot_pos)
          _ = ε := div_mul_cancel₀ ε hCtot_pos.ne'
      have hlocal_W_succ : ∀ z₀ ∈ Ω, ∀ R > 0, closedBall z₀ (2 * R) ⊆ Ω →
          (∀ k i, ContDiffOn ℝ (m + 1 : ℕ) (W k i) (ball z₀ R)) ∧
          (∀ i, TendstoUniformlyOn (fun k z ↦ iteratedFDeriv ℝ (m + 1) (W k i - H k i) z) 0
            atTop (closedBall z₀ (R / 4))) := by
        intro z₀ _ R hR hcb_2R
        let b0 : ContDiffBump (0 : ℂ) := ⟨R, 3 * R / 2, hR, by linarith⟩
        have hb0_supp : tsupport (b0 : ℂ → ℝ) ⊆ ball (0 : ℂ) (2 * R) := by
          rw [b0.tsupport_eq]; exact closedBall_subset_ball (by dsimp [b0]; linarith)
        let U_tr : Set ℂ := {w : ℂ | z₀ + w ∈ Ω}
        have hU_tr_open : IsOpen U_tr := hΩ_open.preimage (continuous_const.add continuous_id)
        have hcb_U_tr : closedBall (0 : ℂ) (2 * R) ⊆ U_tr := fun w hw ↦ hcb_2R (by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
          exact mem_closedBall_zero_iff.mp hw)
        have hg_tr_cd : ∀ k i, ContDiffOn ℝ (m + 1 : ℕ) (fun w ↦ g k i (z₀ + w)) U_tr :=
          fun k i ↦ (hg_m1_cd k i).comp (contDiff_const.add contDiff_id).contDiffOn fun _ hw ↦ hw
        have hcutoff := fun k i ↦ contDiff_cutoff_cauchy_integral (by positivity : 0 < 2 * R)
          (m + 1) b0.contDiff hb0_supp hU_tr_open hcb_U_tr (hg_tr_cd k i)
        refine ⟨fun k i ↦ ?_, fun i ↦ ?_⟩
        · obtain ⟨hE_diff, _, _, _, hsplit⟩ := hlocal_split k i z₀ R hR hcb_2R
          have hI_cd : ContDiffOn ℝ (m + 1 : ℕ)
              (fun z ↦ -(Real.pi : ℂ)⁻¹ *
                ∫ w : ℂ, (((b0 w * g k i (z₀ + w) : ℝ) : ℂ)) / ((z - z₀) - w)) (ball z₀ R) :=
            ((contDiff_const (c := -(Real.pi : ℂ)⁻¹)).mul
              ((hcutoff k i).1.comp (contDiff_id.sub (contDiff_const (c := z₀))))).contDiffOn
          have hE_cd : ContDiffOn ℝ (m + 1 : ℕ)
              (fun z ↦ -(Real.pi : ℂ)⁻¹ *
                ∫ w in Ω, (((1 - b0 (w - z₀)) * g k i w : ℝ) : ℂ) / (z - w)) (ball z₀ R) :=
            ((hE_diff.analyticOnNhd isOpen_ball).contDiffOn (n := ((m + 1 : ℕ) : ℕ∞ω))
              isOpen_ball.uniqueDiffOn).restrict_scalars ℝ
          have hH_cd : ContDiffOn ℝ (m + 1 : ℕ) (H k i) (ball z₀ R) :=
            ((((hH_holo k i).analyticOnNhd hΩ_open).contDiffOn (n := ((m + 1 : ℕ) : ℕ∞ω))
              hΩ_open.uniqueDiffOn).restrict_scalars ℝ).mono
              ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans
                hcb_2R)
          exact ((hI_cd.add hE_cd).add hH_cd).congr fun z hz ↦ by
            simpa [Pi.add_apply] using hsplit z hz
        · -- Uniform convergence of `D^{m+1}(W k i - H k i)` on `closedBall z₀ (R / 4)`
          let K_2R : Set ℂ := closedBall z₀ (2 * R)
          have hK2R_cpt : IsCompact K_2R := isCompact_closedBall z₀ (2 * R)
          have hb0_bdd : ∀ a : Fin (m + 2), ∃ Mb ≥ (0 : ℝ), ∀ w ∈ closedBall (0 : ℂ) (2 * R),
              ‖iteratedFDeriv ℝ a.1 (b0 : ℂ → ℝ) w‖ ≤ Mb := fun a ↦ by
            obtain ⟨Mb, hMb⟩ := (isCompact_closedBall (0 : ℂ) (2 * R)).exists_bound_of_continuousOn
              ((b0.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedFDeriv (by simp)).continuousOn
            exact ⟨max Mb 0, le_max_right _ _, fun w hw ↦ (hMb w hw).trans (le_max_left _ _)⟩
          choose Mb hMb using hb0_bdd
          let C_b : ℝ := ∑ a : Fin (m + 2), ((m + 1).choose a.1 : ℝ) * (Mb a + 1) + 1
          have hCb_pos : 0 < C_b :=
            add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun a _ ↦
              mul_nonneg (Nat.cast_nonneg _) (by linarith [(hMb a).1])) one_pos
          have hsup_htr_zero : Tendsto
              (fun k ↦ sSup ((fun y ↦ ‖iteratedFDeriv ℝ (m + 1)
                (fun w ↦ b0 w * g k i (z₀ + w)) y‖) '' closedBall (0 : ℂ) (2 * R)))
              atTop (𝓝 0) := by
            rw [Metric.tendsto_nhds]
            intro ε hε
            have hall_g : ∀ a : Fin (m + 2), ∀ᶠ k in atTop, ∀ z ∈ K_2R,
                ‖iteratedFDeriv ℝ ((m + 1) - a.1) (g k i) z‖ < ε / (2 * C_b) := fun a ↦ by
              rcases Nat.eq_or_lt_of_le (Nat.sub_le (m + 1) a.1) with heq | hlt
              · rw [heq]
                have hu := (Metric.tendstoUniformlyOn_iff.mp
                  (hg_unif_succ i K_2R hcb_2R hK2R_cpt)) (ε / (2 * C_b)) (by positivity)
                filter_upwards [hu] with k hk z hz; simpa [dist_zero_left] using hk z hz
              · have hu := (Metric.tendstoUniformlyOn_iff.mp
                  ((ih ((m + 1) - a.1) hlt).2.1 i K_2R hcb_2R hK2R_cpt))
                  (ε / (2 * C_b)) (by positivity)
                filter_upwards [hu] with k hk z hz; simpa [dist_zero_left] using hk z hz
            rw [← Filter.eventually_all] at hall_g
            filter_upwards [hall_g] with k hk; let h_k : ℂ → ℝ := fun w ↦ b0 w * g k i (z₀ + w)
            have hh_k_cd : ContDiff ℝ (m + 1 : ℕ) h_k :=
              (hg_tr_cd k i).contDiff_smul_of_tsupport_subset hU_tr_open
                ((b0.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)).contDiffOn
                (hb0_supp.trans (ball_subset_closedBall.trans hcb_U_tr))
            have hS_nn : 0 ≤ sSup ((fun y ↦ ‖iteratedFDeriv ℝ (m + 1) h_k y‖) ''
                closedBall (0 : ℂ) (2 * R)) :=
              (norm_nonneg _).trans (le_csSup
                (((isCompact_closedBall (0 : ℂ) (2 * R)).image
                  (continuous_norm.comp (hh_k_cd.continuous_iteratedFDeriv le_rfl))).bddAbove)
                ⟨0, mem_closedBall_self (by positivity), rfl⟩)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hS_nn]
            refine lt_of_le_of_lt (csSup_le ⟨_, ⟨0, mem_closedBall_self (by positivity), rfl⟩⟩ ?_)
              (half_lt_self hε)
            rintro _ ⟨w, hw, rfl⟩
            have hw_in : w ∈ U_tr := hcb_U_tr hw
            have hzw_K2R : z₀ + w ∈ K_2R := by
              rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
              exact mem_closedBall_zero_iff.mp hw
            have hleib := norm_iteratedFDerivWithin_mul_le
              (s := U_tr) ((b0.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)).contDiffOn (hg_tr_cd k i)
              hU_tr_open.uniqueDiffOn hw_in (le_rfl : ((m + 1 : ℕ) : ℕ∞ω) ≤ (m + 1 : ℕ))
            rw [iteratedFDerivWithin_of_isOpen (m + 1) hU_tr_open hw_in] at hleib
            have hsum_rew : (∑ a ∈ Finset.range (m + 2),
                ((m + 1).choose a : ℝ) * ‖iteratedFDerivWithin ℝ a (b0 : ℂ → ℝ) U_tr w‖ *
                  ‖iteratedFDerivWithin ℝ ((m + 1) - a) (fun y ↦ g k i (z₀ + y)) U_tr w‖) =
                ∑ a : Fin (m + 2), ((m + 1).choose a.1 : ℝ) *
                  ‖iteratedFDeriv ℝ a.1 (b0 : ℂ → ℝ) w‖ *
                  ‖iteratedFDeriv ℝ ((m + 1) - a.1) (g k i) (z₀ + w)‖ := by
              rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [iteratedFDerivWithin_of_isOpen a hU_tr_open hw_in,
                iteratedFDerivWithin_of_isOpen ((m + 1) - a) hU_tr_open hw_in,
                iteratedFDeriv_comp_add_left]
            calc ‖iteratedFDeriv ℝ (m + 1) h_k w‖
                ≤ ∑ a : Fin (m + 2), ((m + 1).choose a.1 : ℝ) *
                    ‖iteratedFDeriv ℝ a.1 (b0 : ℂ → ℝ) w‖ *
                    ‖iteratedFDeriv ℝ ((m + 1) - a.1) (g k i) (z₀ + w)‖ :=
                  hleib.trans_eq hsum_rew
              _ ≤ ∑ a : Fin (m + 2), ((m + 1).choose a.1 : ℝ) * (Mb a + 1) * (ε / (2 * C_b)) :=
                  Finset.sum_le_sum fun a _ ↦ mul_le_mul
                    (mul_le_mul_of_nonneg_left (by linarith [(hMb a).2 w hw]) (Nat.cast_nonneg _))
                    (hk a (z₀ + w) hzw_K2R).le (norm_nonneg _)
                    (mul_nonneg (Nat.cast_nonneg _) (by linarith [(hMb a).1]))
              _ = (ε / (2 * C_b)) * ∑ a : Fin (m + 2), ((m + 1).choose a.1 : ℝ) * (Mb a + 1) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
              _ ≤ (ε / (2 * C_b)) * C_b :=
                  mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
              _ = ε / 2 := by field_simp [hCb_pos.ne']
          let C_E : ℝ := (m + 1).factorial * (2 / (Real.pi * R)) / (R / 4) ^ (m + 1)
          rw [Metric.tendstoUniformlyOn_iff]
          intro ε hε
          have hI_ev : ∀ᶠ k in atTop,
              8 * R * sSup ((fun y ↦ ‖iteratedFDeriv ℝ (m + 1)
                (fun w ↦ b0 w * g k i (z₀ + w)) y‖) '' closedBall (0 : ℂ) (2 * R)) < ε / 2 := by
            have h0 := hsup_htr_zero.const_mul (8 * R)
            rw [mul_zero] at h0; exact h0.eventually (gt_mem_nhds (half_pos hε))
          have hE_ev : ∀ᶠ k in atTop, C_E * (∫ w in Ω, g k i w) < ε / 2 := by
            have h0 := (hg_l1_zero i).const_mul C_E
            rw [mul_zero] at h0; exact h0.eventually (gt_mem_nhds (half_pos hε))
          filter_upwards [hI_ev, hE_ev] with k hkI hkE z hz
          obtain ⟨hE_diff, hE_le, _, _, hsplit⟩ := hlocal_split k i z₀ R hR hcb_2R
          let I_tr : ℂ → ℂ := fun ζ ↦ ∫ w : ℂ, (((b0 w * g k i (z₀ + w) : ℝ) : ℂ)) / (ζ - w)
          let E_loc : ℂ → ℂ := fun ζ ↦
            -(Real.pi : ℂ)⁻¹ * ∫ w in Ω, (((1 - b0 (w - z₀)) * g k i w : ℝ) : ℂ) / (ζ - w)
          have hz_ballR : z ∈ ball z₀ R :=
            (closedBall_subset_ball (by linarith : R / 4 < R)) hz
          have hWH_nhds : (W k i - H k i) =ᶠ[𝓝 z]
              (fun ζ ↦ -(Real.pi : ℂ)⁻¹ * I_tr (ζ - z₀)) + E_loc := by
            filter_upwards [isOpen_ball.mem_nhds hz_ballR] with ζ hζ
            simp only [Pi.sub_apply, Pi.add_apply]; dsimp only at hsplit ⊢
            linear_combination hsplit ζ hζ
          have hI_cd := (hcutoff k i).1
          have hI_bound := (hcutoff k i).2.2 (m + 1) le_rfl (z - z₀) (by
            rw [mem_closedBall_zero_iff]
            exact (by simpa [mem_closedBall, dist_eq_norm] using hz : ‖z - z₀‖ ≤ R / 4).trans
              (by linarith))
          have hiter_eq : iteratedFDeriv ℝ (m + 1) (W k i - H k i) z =
              iteratedFDeriv ℝ (m + 1) (fun ζ ↦ -(Real.pi : ℂ)⁻¹ * I_tr (ζ - z₀)) z +
                iteratedFDeriv ℝ (m + 1) E_loc z := by
            rw [← iteratedFDerivWithin_univ,
              Filter.EventuallyEq.iteratedFDerivWithin_eq (nhdsWithin_le_nhds hWH_nhds)
                hWH_nhds.eq_of_nhds (m + 1),
              iteratedFDerivWithin_add_apply
                (show ContDiff ℝ (m + 1 : ℕ) (fun ζ ↦ -(Real.pi : ℂ)⁻¹ * I_tr (ζ - z₀)) from
                  (contDiff_const (c := -(Real.pi : ℂ)⁻¹)).mul
                    (hI_cd.comp
                      (contDiff_id.sub (contDiff_const (c := z₀))))).contDiffAt.contDiffWithinAt
                ((show AnalyticOnNhd ℂ E_loc (ball z₀ R) from
                  hE_diff.analyticOnNhd isOpen_ball) z hz_ballR
                  |>.contDiffAt (n := ((m + 1 : ℕ) : ℕ∞ω)) |>.restrict_scalars ℝ).contDiffWithinAt
                uniqueDiffOn_univ (mem_univ z)]
            simp only [iteratedFDerivWithin_univ]
          have hI_norm : ‖iteratedFDeriv ℝ (m + 1) (fun ζ ↦ -(Real.pi : ℂ)⁻¹ * I_tr (ζ - z₀)) z‖ ≤
              8 * R * sSup ((fun y ↦ ‖iteratedFDeriv ℝ (m + 1)
                (fun w ↦ b0 w * g k i (z₀ + w)) y‖) '' closedBall (0 : ℂ) (2 * R)) := by
            let L_pi : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (-(Real.pi : ℂ)⁻¹)
            have hLpi_le : ‖L_pi‖ ≤ Real.pi⁻¹ := by
              refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
              simp [L_pi, abs_of_pos Real.pi_pos]
            have htr_eq : (fun ζ ↦ I_tr (ζ - z₀)) = fun ζ ↦ I_tr (ζ + (-z₀)) := by
              ext ζ; simp [sub_eq_add_neg]
            have h1 := L_pi.norm_iteratedFDeriv_comp_left
              (show ContDiff ℝ (m + 1 : ℕ) (fun ζ ↦ I_tr (ζ - z₀)) from
                hI_cd.comp (contDiff_id.sub (contDiff_const (c := z₀)))).contDiffAt
              (le_rfl : ((m + 1 : ℕ) : ℕ∞ω) ≤ m + 1) (x := z)
            have h2 : ‖iteratedFDeriv ℝ (m + 1) (fun ζ ↦ I_tr (ζ - z₀)) z‖ =
                ‖iteratedFDeriv ℝ (m + 1) I_tr (z - z₀)‖ := by
              rw [htr_eq, iteratedFDeriv_comp_add_right, ← sub_eq_add_neg]
            calc ‖iteratedFDeriv ℝ (m + 1) (fun ζ ↦ -(Real.pi : ℂ)⁻¹ * I_tr (ζ - z₀)) z‖
                ≤ ‖L_pi‖ * ‖iteratedFDeriv ℝ (m + 1) (fun ζ ↦ I_tr (ζ - z₀)) z‖ := h1
              _ ≤ Real.pi⁻¹ * ‖iteratedFDeriv ℝ (m + 1) I_tr (z - z₀)‖ := by
                  rw [h2]; exact mul_le_mul_of_nonneg_right hLpi_le (norm_nonneg _)
              _ ≤ Real.pi⁻¹ * (4 * Real.pi * (2 * R) * sSup ((fun y ↦ ‖iteratedFDeriv ℝ (m + 1)
                    (fun w ↦ b0 w * g k i (z₀ + w)) y‖) '' closedBall (0 : ℂ) (2 * R))) :=
                  mul_le_mul_of_nonneg_left hI_bound (by positivity)
              _ = 8 * R * sSup ((fun y ↦ ‖iteratedFDeriv ℝ (m + 1)
                    (fun w ↦ b0 w * g k i (z₀ + w)) y‖) '' closedBall (0 : ℂ) (2 * R)) := by
                  field_simp [Real.pi_ne_zero]; ring
          have hE_norm : ‖iteratedFDeriv ℝ (m + 1) E_loc z‖ ≤ C_E * ∫ w in Ω, g k i w := by
            rw [norm_iteratedFDeriv_real_eq_norm_iteratedDeriv_of_differentiableOn isOpen_ball
              hE_diff (m + 1) hz_ballR]
            have hcb_sub : closedBall z (R / 4) ⊆ closedBall z₀ (R / 2) := fun ζ hζ ↦ by
              rw [mem_closedBall, dist_eq_norm] at hz hζ ⊢
              calc ‖ζ - z₀‖ = ‖(ζ - z) + (z - z₀)‖ := by ring_nf
                _ ≤ ‖ζ - z‖ + ‖z - z₀‖ := norm_add_le _ _
                _ ≤ R / 2 := by linarith
            have hdiff_cl : DiffContOnCl ℂ E_loc (ball z (R / 4)) :=
              ((hE_diff.mono (hcb_sub.trans (closedBall_subset_ball (by linarith)))).mono
                closure_ball_subset_closedBall).diffContOnCl
            have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (m + 1)
              (by positivity : 0 < R / 4) hdiff_cl fun ζ hζ ↦
                hE_le ζ (hcb_sub (sphere_subset_closedBall hζ))
            exact hcauchy.trans_eq (by dsimp [C_E]; ring)
          rw [Pi.zero_apply, dist_zero_left, hiter_eq]
          calc ‖iteratedFDeriv ℝ (m + 1) (fun ζ ↦ -(Real.pi : ℂ)⁻¹ * I_tr (ζ - z₀)) z +
                iteratedFDeriv ℝ (m + 1) E_loc z‖
              ≤ ‖iteratedFDeriv ℝ (m + 1) (fun ζ ↦ -(Real.pi : ℂ)⁻¹ * I_tr (ζ - z₀)) z‖ +
                  ‖iteratedFDeriv ℝ (m + 1) E_loc z‖ := norm_add_le _ _
            _ ≤ 8 * R * sSup ((fun y ↦ ‖iteratedFDeriv ℝ (m + 1)
                  (fun w ↦ b0 w * g k i (z₀ + w)) y‖) '' closedBall (0 : ℂ) (2 * R)) +
                  C_E * ∫ w in Ω, g k i w := add_le_add hI_norm hE_norm
            _ < ε / 2 + ε / 2 := add_lt_add hkI hkE
            _ = ε := add_halves ε
      have hW_cd_succ : ∀ k i, ContDiffOn ℝ (m + 1 : ℕ) (W k i) Ω := fun k i z₀ hz₀ ↦ by
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hΩ_open.mem_nhds hz₀)
        have hloc := (hlocal_W_succ z₀ hz₀ (r / 3) (by positivity)
          ((closedBall_subset_ball (by linarith)).trans hball)).1 k i
        exact (hloc.contDiffAt (ball_mem_nhds z₀ (by positivity))).contDiffWithinAt
      have hWH_unif_succ : ∀ i, ∀ K ⊆ Ω, IsCompact K →
          TendstoUniformlyOn (fun k z ↦ iteratedFDeriv ℝ (m + 1) (W k i - H k i) z) 0 atTop K :=
        fun i K hKΩ hK ↦ tendstoUniformlyOn_of_locally_closedBall hΩ_open
          (fun z₀ hz₀ R hR hcb ↦ (hlocal_W_succ z₀ hz₀ R hR hcb).2 i) hKΩ hK
      obtain ⟨hU_m2, hiii_succ⟩ := hderive_iii (m + 1) hW_cd_succ hWH_unif_succ
      exact ⟨hU_m2, hg_unif_succ, hiii_succ⟩

/-! ### Non-vacuity and sharpness witnesses -/

/-- Active `[Nontrivial]` witness for `PaperLib.PDE.PlanarPoisson.iteratedWirtingerDeriv`: the
second iterated complex-linear Wirtinger derivative of `z ↦ z ^ 2` at `1` equals `2`. -/
theorem iteratedWirtingerDeriv_two_sq :
    iteratedWirtingerDeriv 2 (fun z : ℂ ↦ z ^ 2) 1 = 2 := by
  have h := iteratedWirtingerDeriv_eq_iteratedDeriv_of_differentiableOn isOpen_univ
    (show DifferentiableOn ℂ (fun z : ℂ ↦ z ^ 2) univ from
      (differentiable_id.pow 2).differentiableOn)
    2 (mem_univ (1 : ℂ))
  rw [h, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  have hd1 : deriv (fun z : ℂ ↦ z ^ 2) = fun z : ℂ ↦ 2 * z := by
    ext z; simp [(hasDerivAt_pow 2 z).deriv]
  rw [hd1]; simp

/-- Sharpness witness for `tendsto_setIntegral_zero_of_tight_lp` / hypothesis (c) of
`PaperLib.PDE.PlanarPoisson.interior_bootstrap_exp_elliptic_system`: without a uniform `L^p(Ω)`
(`p > 1`) bound, compact `L¹` decay `∫_K g_k → 0` on every compact `K ⊆ ball 0 1` does not imply
`∫_{ball 0 1} g_k → 0`. -/
theorem exists_compact_l1_zero_not_tendsto_ball_l1_zero :
    ∃ g : ℕ → ℂ → ℝ,
      (∀ k, ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ g k w) ∧
      (∀ k, IntegrableOn (g k) (ball (0 : ℂ) 1)) ∧
      (∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → Tendsto (fun k ↦ ∫ w in K, g k w) atTop (𝓝 0)) ∧
      ¬ Tendsto (fun k ↦ ∫ w in ball (0 : ℂ) 1, g k w) atTop (𝓝 0) := by
  classical
  let A_k : ℕ → Set ℂ := fun k ↦ ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (1 - ((k : ℝ) + 2)⁻¹)
  let c_k : ℕ → ℝ := fun k ↦ ((volume : Measure ℂ).real (A_k k))⁻¹
  let g : ℕ → ℂ → ℝ := fun k ↦ (A_k k).indicator fun _ ↦ c_k k
  have hA_meas : ∀ k, MeasurableSet (A_k k) := fun _ ↦
    measurableSet_ball.diff measurableSet_closedBall
  have hA_pos : ∀ k, 0 < (volume : Measure ℂ).real (A_k k) := fun k ↦ by
    let r_k : ℝ := 1 - ((k : ℝ) + 2)⁻¹
    have hr_pos : 0 < r_k := by
      dsimp [r_k]; have : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    have hr_lt : r_k < 1 := by
      dsimp [r_k]; linarith [inv_pos.mpr (by positivity : (0 : ℝ) < k + 2)]
    have hball_sub : ball ((r_k + 1) / 2 : ℂ) ((1 - r_k) / 4) ⊆ A_k k := fun w hw ↦ by
      have hwn : ‖w - ((r_k + 1) / 2 : ℂ)‖ < (1 - r_k) / 4 := by
        simpa [mem_ball, dist_eq_norm] using hw
      have hc : ‖((r_k + 1) / 2 : ℂ)‖ = (r_k + 1) / 2 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_ofNat,
          ← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      refine ⟨?_, fun hcb ↦ ?_⟩
      · rw [mem_ball_zero_iff]
        have := norm_sub_le (w - ((r_k + 1) / 2 : ℂ)) (-((r_k + 1) / 2 : ℂ))
        rw [sub_neg_eq_add, sub_add_cancel, norm_neg, hc] at this; linarith
      · have := norm_sub_norm_le ((r_k + 1) / 2 : ℂ) w
        rw [hc, norm_sub_rev] at this; linarith [mem_closedBall_zero_iff.mp hcb]
    have hpos_enn : 0 < volume (A_k k) :=
      lt_of_lt_of_le (measure_ball_pos volume _ (by linarith)) (measure_mono hball_sub)
    have hfin_enn : volume (A_k k) < ⊤ :=
      lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top
    exact ENNReal.toReal_pos hpos_enn.ne' hfin_enn.ne
  refine ⟨g, fun k w _ ↦ Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr measureReal_nonneg) w,
    fun k ↦ (integrableOn_const (C := c_k k) (hs := measure_ball_lt_top.ne)).indicator
      (hA_meas k), ?_, ?_⟩
  · intro K hK_ball hK_cpt
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · obtain ⟨w₀, hw₀K, hw₀_max⟩ := hK_cpt.exists_isMaxOn hKne continuous_norm.continuousOn
      have hw₀_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp (hK_ball hw₀K)
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 - ‖w₀‖)⁻¹
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N₀] with k hk
      symm; refine setIntegral_eq_zero_of_forall_eq_zero fun w hwK ↦ ?_
      have hw_le : ‖w‖ ≤ ‖w₀‖ := hw₀_max hwK
      have hinv_lt : ((k : ℝ) + 2)⁻¹ < 1 - ‖w₀‖ := by
        have hpos1 : 0 < 1 - ‖w₀‖ := by linarith
        have hk2 : (1 - ‖w₀‖)⁻¹ < (k : ℝ) + 2 :=
          lt_trans hN₀ (by exact_mod_cast (by omega : N₀ < k + 2))
        exact (inv_lt_comm₀ hpos1 (by positivity)).mp hk2
      have hnotA : w ∉ A_k k := fun hwA ↦ hwA.2 (by rw [mem_closedBall_zero_iff]; linarith)
      exact Set.indicator_of_notMem hnotA _
  · intro htend
    have hval : ∀ k, ∫ w in ball (0 : ℂ) 1, g k w = 1 := fun k ↦ by
      dsimp [g]; rw [setIntegral_indicator (hA_meas k), Set.inter_eq_right.mpr sdiff_subset,
        setIntegral_const, smul_eq_mul, mul_inv_cancel₀ (hA_pos k).ne']
    simp_rw [hval] at htend; exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)

end PaperLib.PDE.PlanarPoisson
