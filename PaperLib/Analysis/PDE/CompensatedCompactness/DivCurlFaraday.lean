/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CompensatedCompactness.DistributionalPDE

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.PDE.CompensatedCompactness.FourierCompactness
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Fourier.LpSpace

/-!
# 3D Murat–Tartar Div–Curl and 4D Space-Time Faraday–Gauss Compensated Compactness

This module proves the four-dimensional space-time Faraday–Gauss compensated compactness theorem
with its shear-wave squared-norm counterexample, and deduces the three-dimensional Murat–Tartar
div–curl lemma by time-independent lifting onto $\Omega \times \mathbb{R}$.

## Main declarations

* `PaperLib.CompensatedCompactness.tendsto_integral_inner_of_isDistGaussFaradayOn`
* `PaperLib.CompensatedCompactness.ae_inner_eq_zero_of_isDistGaussFaradayOn`
* `PaperLib.CompensatedCompactness.exists_isDistGaussFaradayOn_norm_one_tendstoWeakStarLInf_zero`
* `PaperLib.CompensatedCompactness.tendsto_integral_inner_of_isDistDivFreeOn_isDistCurlFreeOn`
* `PaperLib.CompensatedCompactness.ae_inner_eq_zero_of_isDistDivFreeOn_isDistCurlFreeOn`

## References

* L. Tartar, *The Compensated Compactness Method Applied to Systems of Conservation Laws*,
  in *Systems of Nonlinear Partial Differential Equations*, Springer, 1983, pp. 263–285,
  DOI `10.1007/978-94-009-7189-9_13`.
* L. C. Evans, *Weak Convergence Methods for Nonlinear Partial Differential Equations*,
  CBMS Regional Conference Series in Mathematics, Vol. 74, AMS, 1990,
  DOI `10.1090/cbms/074`.
* G. Anzellotti, *Pairings between measures and bounded functions and compensated compactness*,
  Annali di Matematica Pura ed Applicata 135 (1983), no. 1, 293–318,
  DOI `10.1007/bf01781073`.
* L. C. Evans, *Partial Differential Equations*, Graduate Studies in Mathematics, Vol. 19,
  AMS, 2010, DOI `10.1090/gsm/019`.
* M. E. Taylor, *Partial Differential Equations I*, Applied Mathematical Sciences, Vol. 115,
  Springer, 2010, DOI `10.1007/978-1-4419-7055-8`.
-/

public section

noncomputable section

namespace PaperLib.CompensatedCompactness

open Filter MeasureTheory PaperLib.Analysis.PDE Set TauCeti.PDE
open scoped FourierTransform InnerProductSpace Real Topology

/-! ### 1. Space-Time Faraday–Gauss Compensated Compactness and Counterexample -/

section FaradayGaussTheorem

private lemma hasCompactSupport_sq {X : Type*} [TopologicalSpace X] [T2Space X] {f : X → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x ↦ (f x) ^ 2) :=
  HasCompactSupport.of_support_subset_isCompact hf fun x hx ↦
    subset_tsupport f fun h0 ↦ hx (by simp [h0])

private lemma integrableOn_sq_mul_inner {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {f : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_s : HasCompactSupport f)
    {u v : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)} {Mu Mv : ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict Ω))
    (hv : AEStronglyMeasurable v (volume.restrict Ω))
    (hMu : ∀ᵐ p ∂volume.restrict Ω, ‖u p‖ ≤ Mu) (hMv : ∀ᵐ p ∂volume.restrict Ω, ‖v p‖ ≤ Mv) :
    IntegrableOn (fun p ↦ (f p) ^ 2 * ⟪u p, v p⟫_ℝ) Ω volume := by
  have hf2 : IntegrableOn (fun p ↦ (f p) ^ 2) Ω volume :=
    ((hf.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hf_s)).integrableOn
  have hmeas : AEStronglyMeasurable (fun p ↦ (f p) ^ 2 * ⟪u p, v p⟫_ℝ) (volume.restrict Ω) :=
    (hf.continuous.pow 2).aestronglyMeasurable.mul
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).continuous₂.comp_aestronglyMeasurable
        (hu.prodMk hv))
  refine (hf2.norm.mul_const (max Mu 0 * max Mv 0)).mono' hmeas ?_
  filter_upwards [hMu, hMv] with p hpu hpv
  rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hpu.trans (le_max_left _ _)) (hpv.trans (le_max_left _ _)) (norm_nonneg _)
      (le_max_right _ _))) (norm_nonneg _)

private lemma tendsto_integral_sq_cutoff_inner_faraday_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {B E : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hB : TendstoWeakStarLInf Ω B (fun _ ↦ 0))
    (hE : TendstoWeakStarLInf Ω E (fun _ ↦ 0))
    (hgf : ∀ n : ℕ, IsDistGaussFaradayOn Ω (B n) (E n))
    {φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    Tendsto (fun n : ℕ ↦ ∫ p in Ω, (φ p) ^ 2 * ⟪B n p, E n p⟫_ℝ) atTop (𝓝 0) := by
  let e := spaceTime3EquivEuclid4
  let S : Set (EuclideanSpace ℝ (Fin 4)) := e '' tsupport φ
  have hS_cpt : IsCompact S := hφ_supp.image e.continuous
  have hS_meas : MeasurableSet S := hS_cpt.isClosed.measurableSet
  have hS_fin : volume S < ⊤ := hS_cpt.measure_lt_top
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  obtain ⟨MB₀, hMB₀⟩ := hB.2.2.1; obtain ⟨ME₀, hME₀⟩ := hE.2.2.1
  let MB : ℝ := max MB₀ 0; let ME : ℝ := max ME₀ 0
  have hMB : 0 ≤ MB := le_max_right _ _; have hME : 0 ≤ ME := le_max_right _ _
  let B' : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) := fun n p ↦
    if ‖(hB.1 n).mk (B n) p‖ ≤ MB then (hB.1 n).mk (B n) p else 0
  let E' : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) := fun n p ↦
    if ‖(hE.1 n).mk (E n) p‖ ≤ ME then (hE.1 n).mk (E n) p else 0
  have hB'_sm : ∀ n, StronglyMeasurable (B' n) := fun n ↦
    (hB.1 n).stronglyMeasurable_mk.ite
      ((hB.1 n).stronglyMeasurable_mk.norm.measurable measurableSet_Iic) stronglyMeasurable_const
  have hE'_sm : ∀ n, StronglyMeasurable (E' n) := fun n ↦
    (hE.1 n).stronglyMeasurable_mk.ite
      ((hE.1 n).stronglyMeasurable_mk.norm.measurable measurableSet_Iic) stronglyMeasurable_const
  have hB'_bdd : ∀ n p, ‖B' n p‖ ≤ MB := fun n p ↦ by
    dsimp only [B']; split_ifs with h
    · exact h
    · simpa using hMB
  have hE'_bdd : ∀ n p, ‖E' n p‖ ≤ ME := fun n p ↦ by
    dsimp only [E']; split_ifs with h
    · exact h
    · simpa using hME
  have hB'_ae : ∀ n, B n =ᵐ[volume.restrict Ω] B' n := fun n ↦ by
    filter_upwards [(hB.1 n).ae_eq_mk, hMB₀ n] with p hmk hbd
    have hle : ‖(hB.1 n).mk (B n) p‖ ≤ MB := by rw [← hmk]; exact hbd.trans (le_max_left _ _)
    simp [B', hle, hmk]
  have hE'_ae : ∀ n, E n =ᵐ[volume.restrict Ω] E' n := fun n ↦ by
    filter_upwards [(hE.1 n).ae_eq_mk, hME₀ n] with p hmk hbd
    have hle : ‖(hE.1 n).mk (E n) p‖ ≤ ME := by rw [← hmk]; exact hbd.trans (le_max_left _ _)
    simp [E', hle, hmk]
  have hB'_ws : TendstoWeakStarLInf Ω B' (fun _ ↦ 0) := hB.congr hB'_ae .rfl
  have hE'_ws : TendstoWeakStarLInf Ω E' (fun _ ↦ 0) := hE.congr hE'_ae .rfl
  have hgf' : ∀ n, IsDistGaussFaradayOn Ω (B' n) (E' n) := fun n ↦
    (hgf n).congr_ae (hB'_ae n) (hE'_ae n)
  have hint_eq : ∀ n, (∫ p in Ω, (φ p) ^ 2 * ⟪B n p, E n p⟫_ℝ) =
      ∫ p in Ω, (φ p) ^ 2 * ⟪B' n p, E' n p⟫_ℝ := fun n ↦
    integral_congr_ae (((hB'_ae n).and (hE'_ae n)).mono fun p ⟨h1, h2⟩ ↦ by
      change (φ p) ^ 2 * ⟪B n p, E n p⟫_ℝ = (φ p) ^ 2 * ⟪B' n p, E' n p⟫_ℝ; rw [h1, h2])
  simp_rw [hint_eq]
  let dφx : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ spatialGrad (fun x ↦ φ (x, p.2)) p.1
  let dφt : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (p.1, s)) p.2
  let b₄ : ℕ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℂ (Fin 3) :=
    fun n y ↦ realToComplex3 (φ (e.symm y) • B' n (e.symm y))
  let e₄ : ℕ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℂ (Fin 3) :=
    fun n y ↦ realToComplex3 (φ (e.symm y) • E' n (e.symm y))
  let g₄ : ℕ → EuclideanSpace ℝ (Fin 4) → ℂ := fun n y ↦ (⟪dφx (e.symm y), B' n (e.symm y)⟫_ℝ : ℂ)
  let h₄ : ℕ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℂ (Fin 3) :=
    fun n y ↦ realToComplex3 (dφt (e.symm y) • B' n (e.symm y) +
      crossVec3 (dφx (e.symm y)) (E' n (e.symm y)))
  obtain ⟨hdφx_cont, hdφt_cont, hdφx_van, hdφt_van⟩ :=
    continuous_and_vanish_grad_deriv_spaceTime hφ1
  have hdφx_supp : HasCompactSupport dφx :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp fun p hp ↦ by
      by_contra hn; exact hp (hdφx_van p hn)
  have hdφt_supp : HasCompactSupport dφt :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp fun p hp ↦ by
      by_contra hn; exact hp (hdφt_van p hn)
  obtain ⟨Cφ₀, hCφ₀⟩ := hφ_supp.exists_bound_of_continuous hφ1.continuous
  obtain ⟨Cdx₀, hCdx₀⟩ := hdφx_supp.exists_bound_of_continuous hdφx_cont
  obtain ⟨Cdt₀, hCdt₀⟩ := hdφt_supp.exists_bound_of_continuous hdφt_cont
  let Cφ := max Cφ₀ 0; let Cdx := max Cdx₀ 0; let Cdt := max Cdt₀ 0
  have hCφ : ∀ p, |φ p| ≤ Cφ := fun p ↦ (Real.norm_eq_abs _ ▸ hCφ₀ p).trans (le_max_left _ _)
  have hCdx : ∀ p, ‖dφx p‖ ≤ Cdx := fun p ↦ (hCdx₀ p).trans (le_max_left _ _)
  have hCdt : ∀ p, |dφt p| ≤ Cdt := fun p ↦ (Real.norm_eq_abs _ ▸ hCdt₀ p).trans (le_max_left _ _)
  have hS_iff : ∀ y ∉ S, e.symm y ∉ tsupport φ := fun y hy hm ↦
    hy ⟨e.symm y, hm, e.apply_symm_apply y⟩
  have hcross_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      crossVec3 p.1 p.2) := by
    refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun i ↦ ?_)
    have hp1 : ∀ j : Fin 3, Continuous
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.1 j) :=
      fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst
    have hp2 : ∀ j : Fin 3, Continuous
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.2 j) :=
      fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd
    fin_cases i
    · exact ((hp1 1).mul (hp2 2)).sub ((hp1 2).mul (hp2 1))
    · exact ((hp1 2).mul (hp2 0)).sub ((hp1 0).mul (hp2 2))
    · exact ((hp1 0).mul (hp2 1)).sub ((hp1 1).mul (hp2 0))
  have hb₄_sm : ∀ n, StronglyMeasurable (b₄ n) := fun n ↦
    realToComplex3.continuous.comp_stronglyMeasurable
      ((hφ1.continuous.comp e.symm.continuous).stronglyMeasurable.smul
        ((hB'_sm n).comp_measurable e.symm.continuous.measurable))
  have he₄_sm : ∀ n, StronglyMeasurable (e₄ n) := fun n ↦
    realToComplex3.continuous.comp_stronglyMeasurable
      ((hφ1.continuous.comp e.symm.continuous).stronglyMeasurable.smul
        ((hE'_sm n).comp_measurable e.symm.continuous.measurable))
  have hg₄_sm : ∀ n, StronglyMeasurable (g₄ n) := fun n ↦
    Complex.continuous_ofReal.comp_stronglyMeasurable
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).continuous₂.comp_stronglyMeasurable
        ((hdφx_cont.comp e.symm.continuous).stronglyMeasurable.prodMk
          ((hB'_sm n).comp_measurable e.symm.continuous.measurable)))
  have hh₄_sm : ∀ n, StronglyMeasurable (h₄ n) := fun n ↦
    realToComplex3.continuous.comp_stronglyMeasurable
      (((hdφt_cont.comp e.symm.continuous).stronglyMeasurable.smul
          ((hB'_sm n).comp_measurable e.symm.continuous.measurable)).add
        (hcross_cont.comp_stronglyMeasurable
          ((hdφx_cont.comp e.symm.continuous).stronglyMeasurable.prodMk
            ((hE'_sm n).comp_measurable e.symm.continuous.measurable))))
  have hb₄_supp : ∀ n y, y ∉ S → b₄ n y = 0 := fun n y hy ↦ by
    simp [b₄, image_eq_zero_of_notMem_tsupport (hS_iff y hy)]
  have he₄_supp : ∀ n y, y ∉ S → e₄ n y = 0 := fun n y hy ↦ by
    simp [e₄, image_eq_zero_of_notMem_tsupport (hS_iff y hy)]
  have hg₄_supp : ∀ n y, y ∉ S → g₄ n y = 0 := fun n y hy ↦ by
    dsimp only [g₄, dφx]; rw [hdφx_van _ (hS_iff y hy)]; simp
  have hh₄_supp : ∀ n y, y ∉ S → h₄ n y = 0 := fun n y hy ↦ by
    dsimp only [h₄, dφt, dφx]; rw [hdφt_van _ (hS_iff y hy), hdφx_van _ (hS_iff y hy)]; simp
  have hb₄_bd : ∀ n y, ‖b₄ n y‖ ≤ Cφ * MB := fun n y ↦ by
    rw [norm_realToComplex3, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hCφ _) (hB'_bdd n _) (norm_nonneg _) (le_max_right _ _)
  have he₄_bd : ∀ n y, ‖e₄ n y‖ ≤ Cφ * ME := fun n y ↦ by
    rw [norm_realToComplex3, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hCφ _) (hE'_bdd n _) (norm_nonneg _) (le_max_right _ _)
  have hg₄_bd : ∀ n y, ‖g₄ n y‖ ≤ Cdx * MB := fun n y ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hCdx _) (hB'_bdd n _) (norm_nonneg _) (le_max_right _ _))
  have hh₄_bd : ∀ n y, ‖h₄ n y‖ ≤ Cdt * MB + Cdx * ME := fun n y ↦ by
    rw [norm_realToComplex3]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hCdt _) (hB'_bdd n _) (norm_nonneg _) (le_max_right _ _)
    · exact (norm_crossVec3_le _ _).trans
        (mul_le_mul (hCdx _) (hE'_bdd n _) (norm_nonneg _) (le_max_right _ _))
  let Mb := max (Cφ * MB) 0 * Real.sqrt (volume.real S)
  let Me := max (Cφ * ME) 0 * Real.sqrt (volume.real S)
  let Mg := max (Cdx * MB) 0 * Real.sqrt (volume.real S)
  let Mh := max (Cdt * MB + Cdx * ME) 0 * Real.sqrt (volume.real S)
  obtain ⟨hb_l12, hb_hm1⟩ := tendsto_integral_fourier_div_one_add_sq hS_meas hS_fin
    (by positivity : 0 ≤ Mb) hb₄_sm hb₄_supp
    (fun n ↦ (integrable_and_l2_of_compact_bound hS_meas hS_fin (hb₄_sm n) (hb₄_supp n)
      (hb₄_bd n)).2)
    (fun ξ ↦ tendsto_fourier_smul_of_weakStar_zero hB'_ws hφ1.continuous hφ_supp hφ_sub ξ)
  obtain ⟨he_l12, _⟩ := tendsto_integral_fourier_div_one_add_sq hS_meas hS_fin
    (by positivity : 0 ≤ Me) he₄_sm he₄_supp
    (fun n ↦ (integrable_and_l2_of_compact_bound hS_meas hS_fin (he₄_sm n) (he₄_supp n)
      (he₄_bd n)).2)
    (fun ξ ↦ tendsto_fourier_smul_of_weakStar_zero hE'_ws hφ1.continuous hφ_supp hφ_sub ξ)
  obtain ⟨hg_l12, hg_hm1⟩ := tendsto_integral_fourier_div_one_add_sq hS_meas hS_fin
    (by positivity : 0 ≤ Mg) hg₄_sm hg₄_supp
    (fun n ↦ (integrable_and_l2_of_compact_bound hS_meas hS_fin (hg₄_sm n) (hg₄_supp n)
      (hg₄_bd n)).2)
    (fun ξ ↦ (tendsto_fourier_g4_and_h4_zero hB'_ws hE'_ws hB'_sm hE'_sm hB'_bdd hE'_bdd
      hφ1 hφ_supp hφ_sub ξ).1)
  obtain ⟨hh_l12, hh_hm1⟩ := tendsto_integral_fourier_div_one_add_sq hS_meas hS_fin
    (by positivity : 0 ≤ Mh) hh₄_sm hh₄_supp
    (fun n ↦ (integrable_and_l2_of_compact_bound hS_meas hS_fin (hh₄_sm n) (hh₄_supp n)
      (hh₄_bd n)).2)
    (fun ξ ↦ (tendsto_fourier_g4_and_h4_zero hB'_ws hE'_ws hB'_sm hE'_sm hB'_bdd hE'_bdd
      hφ1 hφ_supp hφ_sub ξ).2)
  have hmain_bound : ∀ n : ℕ, |∫ p in Ω, (φ p) ^ 2 * ⟪B' n p, E' n p⟫_ℝ| ≤
      Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin 4), ‖𝓕 (b₄ n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)) *
        Me +
      Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin 4), ‖𝓕 (g₄ n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)) *
        Me +
      Mb * Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin 4),
        ‖𝓕 (h₄ n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)) +
      Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin 4), ‖𝓕 (h₄ n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)) *
        Me := fun n ↦ by
    have hparseval : (∫ p in Ω, (φ p) ^ 2 * ⟪B' n p, E' n p⟫_ℝ) =
        ∫ ξ : EuclideanSpace ℝ (Fin 4), (⟪𝓕 (b₄ n) ξ, 𝓕 (e₄ n) ξ⟫_ℂ).re := by
      have h1 : (∫ p in Ω, (φ p) ^ 2 * ⟪B' n p, E' n p⟫_ℝ) =
          ∫ y : EuclideanSpace ℝ (Fin 4), (⟪b₄ n y, e₄ n y⟫_ℂ).re := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦ by
          simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ hp (hφ_sub hm))])]
        have hcomp := measurePreserving_spaceTime3EquivEuclid4.integral_comp
          e.toHomeomorph.measurableEmbedding
          (fun y : EuclideanSpace ℝ (Fin 4) ↦ (⟪b₄ n y, e₄ n y⟫_ℂ).re)
        rw [← hcomp]; congr 1; ext p
        simp only [b₄, e₄, e, ContinuousLinearEquiv.symm_apply_apply, inner_realToComplex3,
          Complex.ofReal_re, real_inner_smul_left, real_inner_smul_right]; ring
      have hint_in : Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦ ⟪b₄ n y, e₄ n y⟫_ℂ) volume :=
        (L2.integrable_inner ((hb_l12 n).2.toLp (b₄ n)) ((he_l12 n).2.toLp (e₄ n))).congr
          (((hb_l12 n).2.coeFn_toLp.and (he_l12 n).2.coeFn_toLp).mono
            fun _ ⟨h1, h2⟩ ↦ congrArg₂ (inner ℂ) h1 h2)
      have hint_ft : Integrable (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
          ⟪𝓕 (b₄ n) ξ, 𝓕 (e₄ n) ξ⟫_ℂ) volume := by
        have hFb := (hb_l12 n).1.memLp_fourier_two (hb_l12 n).2
        have hFe := (he_l12 n).1.memLp_fourier_two (he_l12 n).2
        exact (L2.integrable_inner (hFb.toLp (𝓕 (b₄ n))) (hFe.toLp (𝓕 (e₄ n)))).congr
          ((hFb.coeFn_toLp.and hFe.coeFn_toLp).mono fun _ ⟨h1, h2⟩ ↦ congrArg₂ (inner ℂ) h1 h2)
      rw [h1]
      have hre1 : (∫ y : EuclideanSpace ℝ (Fin 4), (⟪b₄ n y, e₄ n y⟫_ℂ).re) =
          (∫ y : EuclideanSpace ℝ (Fin 4), ⟪b₄ n y, e₄ n y⟫_ℂ).re := integral_re hint_in
      have hre2 : (∫ ξ : EuclideanSpace ℝ (Fin 4), (⟪𝓕 (b₄ n) ξ, 𝓕 (e₄ n) ξ⟫_ℂ).re) =
          (∫ ξ : EuclideanSpace ℝ (Fin 4), ⟪𝓕 (b₄ n) ξ, 𝓕 (e₄ n) ξ⟫_ℂ).re := integral_re hint_ft
      rw [hre1, hre2, parseval_inner (hb_l12 n).1 (hb_l12 n).2 (he_l12 n).1 (he_l12 n).2]
    rw [hparseval]
    let Rfn : EuclideanSpace ℝ (Fin 4) → ℝ := fun ξ ↦ Real.sqrt (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)
    have hRfn_pos : ∀ ξ, 0 < Rfn ξ := fun ξ ↦ Real.sqrt_pos.mpr (by positivity)
    have hRfn_sq : ∀ ξ, Rfn ξ ^ 2 = 1 + 4 * π ^ 2 * ‖ξ‖ ^ 2 := fun ξ ↦ Real.sq_sqrt (by positivity)
    have hpt_bd : ∀ ξ : EuclideanSpace ℝ (Fin 4),
        |(⟪𝓕 (b₄ n) ξ, 𝓕 (e₄ n) ξ⟫_ℂ).re| ≤
          (‖𝓕 (b₄ n) ξ‖ / Rfn ξ) * ‖𝓕 (e₄ n) ξ‖ + (‖𝓕 (g₄ n) ξ‖ / Rfn ξ) * ‖𝓕 (e₄ n) ξ‖ +
          ‖𝓕 (b₄ n) ξ‖ * (‖𝓕 (h₄ n) ξ‖ / Rfn ξ) + (‖𝓕 (h₄ n) ξ‖ / Rfn ξ) * ‖𝓕 (e₄ n) ξ‖ :=
      fun ξ ↦ by
        obtain ⟨hfg, hfh⟩ := fourier_gauss_faraday_identities (hgf' n) hφ hφ_supp hφ_sub ξ
        let k : EuclideanSpace ℝ (Fin 3) := (2 * π : ℝ) • (e.symm ξ).1
        let ω : ℝ := 2 * π * (e.symm ξ).2
        have hR_eq : Real.sqrt (1 + ‖k‖ ^ 2 + ω ^ 2) = Rfn ξ := by
          congr 1
          have hξ4 : ‖ξ‖ ^ 2 = ‖(e.symm ξ).1‖ ^ 2 + (e.symm ξ).2 ^ 2 := by
            simpa [e] using norm_sq_spaceTime3EquivEuclid4 (e.symm ξ)
          rw [hξ4, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * π)]; ring
        have hgn : ‖∑ i : Fin 3, (k i : ℂ) * 𝓕 (b₄ n) ξ i‖ = ‖𝓕 (g₄ n) ξ‖ := by
          rw [← hfg, norm_mul, Complex.norm_I, one_mul]
        have hhn : ‖(ω : ℂ) • 𝓕 (b₄ n) ξ + crossC k (𝓕 (e₄ n) ξ)‖ = ‖𝓕 (h₄ n) ξ‖ := by
          rw [← hfh, norm_smul, Complex.norm_I, one_mul]
        simpa only [hR_eq, hgn, hhn] using
          complex_faraday_pointwise_bound k ω (𝓕 (b₄ n) ξ) (𝓕 (e₄ n) ξ)
    have hR_c : Continuous Rfn := Real.continuous_sqrt.comp
      (continuous_const.add (continuous_const.mul (continuous_norm.pow 2)))
    have hL2_norm : ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        {u : EuclideanSpace ℝ (Fin 4) → F}, Integrable u volume → MemLp u 2 volume →
        Integrable (fun ξ : EuclideanSpace ℝ (Fin 4) ↦ ‖𝓕 u ξ‖ ^ 2) volume ∧
        Integrable (fun ξ : EuclideanSpace ℝ (Fin 4) ↦ (‖𝓕 u ξ‖ / Rfn ξ) ^ 2) volume := by
      intro F _ _ _ u hu hu₂
      have h2 := (memLp_two_iff_integrable_sq_norm
        (hu.memLp_fourier_two hu₂).aestronglyMeasurable).mp (hu.memLp_fourier_two hu₂)
      refine ⟨h2, h2.mono' ((hu.continuous_fourier.norm.div hR_c
        fun ξ ↦ (hRfn_pos ξ).ne').pow 2).aestronglyMeasurable (.of_forall fun ξ ↦ ?_)⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow, hRfn_sq]
      exact div_le_self (sq_nonneg _) (by nlinarith [sq_nonneg π, sq_nonneg ‖ξ‖])
    obtain ⟨hFb2, hFbR2⟩ := hL2_norm (hb_l12 n).1 (hb_l12 n).2
    obtain ⟨hFe2, _⟩ := hL2_norm (he_l12 n).1 (he_l12 n).2
    obtain ⟨_, hFgR2⟩ := hL2_norm (hg_l12 n).1 (hg_l12 n).2
    obtain ⟨_, hFhR2⟩ := hL2_norm (hh_l12 n).1 (hh_l12 n).2
    obtain ⟨ht1_int, ht1_le⟩ := integral_mul_le_sqrt_mul_sqrt
      (a := fun ξ ↦ ‖𝓕 (b₄ n) ξ‖ / Rfn ξ) (b := fun ξ ↦ ‖𝓕 (e₄ n) ξ‖)
      ((hb_l12 n).1.continuous_fourier.norm.div hR_c fun ξ ↦ (hRfn_pos ξ).ne').aestronglyMeasurable
      (he_l12 n).1.continuous_fourier.norm.aestronglyMeasurable
      (fun ξ ↦ div_nonneg (norm_nonneg _) (hRfn_pos ξ).le) (fun _ ↦ norm_nonneg _) hFbR2 hFe2
    obtain ⟨ht2_int, ht2_le⟩ := integral_mul_le_sqrt_mul_sqrt
      (a := fun ξ ↦ ‖𝓕 (g₄ n) ξ‖ / Rfn ξ) (b := fun ξ ↦ ‖𝓕 (e₄ n) ξ‖)
      ((hg_l12 n).1.continuous_fourier.norm.div hR_c fun ξ ↦ (hRfn_pos ξ).ne').aestronglyMeasurable
      (he_l12 n).1.continuous_fourier.norm.aestronglyMeasurable
      (fun ξ ↦ div_nonneg (norm_nonneg _) (hRfn_pos ξ).le) (fun _ ↦ norm_nonneg _) hFgR2 hFe2
    obtain ⟨ht3_int, ht3_le⟩ := integral_mul_le_sqrt_mul_sqrt
      (a := fun ξ ↦ ‖𝓕 (b₄ n) ξ‖) (b := fun ξ ↦ ‖𝓕 (h₄ n) ξ‖ / Rfn ξ)
      (hb_l12 n).1.continuous_fourier.norm.aestronglyMeasurable
      ((hh_l12 n).1.continuous_fourier.norm.div hR_c fun ξ ↦ (hRfn_pos ξ).ne').aestronglyMeasurable
      (fun _ ↦ norm_nonneg _) (fun ξ ↦ div_nonneg (norm_nonneg _) (hRfn_pos ξ).le) hFb2 hFhR2
    obtain ⟨ht4_int, ht4_le⟩ := integral_mul_le_sqrt_mul_sqrt
      (a := fun ξ ↦ ‖𝓕 (h₄ n) ξ‖ / Rfn ξ) (b := fun ξ ↦ ‖𝓕 (e₄ n) ξ‖)
      ((hh_l12 n).1.continuous_fourier.norm.div hR_c fun ξ ↦ (hRfn_pos ξ).ne').aestronglyMeasurable
      (he_l12 n).1.continuous_fourier.norm.aestronglyMeasurable
      (fun ξ ↦ div_nonneg (norm_nonneg _) (hRfn_pos ξ).le) (fun _ ↦ norm_nonneg _) hFhR2 hFe2
    have hMb_le : Real.sqrt (∫ ξ, ‖𝓕 (b₄ n) ξ‖ ^ 2) ≤ Mb := by
      rw [plancherel_norm_sq (hb_l12 n).1 (hb_l12 n).2]
      refine (Real.sqrt_le_sqrt
        (integrable_and_l2_of_compact_bound hS_meas hS_fin (hb₄_sm n) (hb₄_supp n)
          (hb₄_bd n)).2.2).trans_eq (Real.sqrt_sq (by positivity))
    have hMe_le : Real.sqrt (∫ ξ, ‖𝓕 (e₄ n) ξ‖ ^ 2) ≤ Me := by
      rw [plancherel_norm_sq (he_l12 n).1 (he_l12 n).2]
      refine (Real.sqrt_le_sqrt
        (integrable_and_l2_of_compact_bound hS_meas hS_fin (he₄_sm n) (he₄_supp n)
          (he₄_bd n)).2.2).trans_eq (Real.sqrt_sq (by positivity))
    have hsq_eq : ∀ {F : Type} [NormedAddCommGroup F] (f : EuclideanSpace ℝ (Fin 4) → F),
        (fun ξ ↦ (‖f ξ‖ / Rfn ξ) ^ 2) = fun ξ ↦ ‖f ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) :=
      fun _ ↦ funext fun ξ ↦ by rw [div_pow, hRfn_sq]
    rw [hsq_eq] at ht1_le ht2_le ht3_le ht4_le
    have h12 : Integrable (fun ξ ↦ (‖𝓕 (b₄ n) ξ‖ / Rfn ξ) * ‖𝓕 (e₄ n) ξ‖ +
        (‖𝓕 (g₄ n) ξ‖ / Rfn ξ) * ‖𝓕 (e₄ n) ξ‖) volume := ht1_int.add ht2_int
    have h123 : Integrable (fun ξ ↦ (‖𝓕 (b₄ n) ξ‖ / Rfn ξ) * ‖𝓕 (e₄ n) ξ‖ +
        (‖𝓕 (g₄ n) ξ‖ / Rfn ξ) * ‖𝓕 (e₄ n) ξ‖ +
        ‖𝓕 (b₄ n) ξ‖ * (‖𝓕 (h₄ n) ξ‖ / Rfn ξ)) volume := h12.add ht3_int
    calc |∫ ξ : EuclideanSpace ℝ (Fin 4), (⟪𝓕 (b₄ n) ξ, 𝓕 (e₄ n) ξ⟫_ℂ).re|
        ≤ ∫ ξ : EuclideanSpace ℝ (Fin 4), |(⟪𝓕 (b₄ n) ξ, 𝓕 (e₄ n) ξ⟫_ℂ).re| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ξ ↦ (⟪𝓕 (b₄ n) ξ, 𝓕 (e₄ n) ξ⟫_ℂ).re)
      _ ≤ ∫ ξ : EuclideanSpace ℝ (Fin 4),
            ((‖𝓕 (b₄ n) ξ‖ / Rfn ξ) * ‖𝓕 (e₄ n) ξ‖ + (‖𝓕 (g₄ n) ξ‖ / Rfn ξ) * ‖𝓕 (e₄ n) ξ‖ +
             ‖𝓕 (b₄ n) ξ‖ * (‖𝓕 (h₄ n) ξ‖ / Rfn ξ) + (‖𝓕 (h₄ n) ξ‖ / Rfn ξ) * ‖𝓕 (e₄ n) ξ‖) :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (h123.add ht4_int)
            (.of_forall hpt_bd)
      _ = (∫ ξ, (‖𝓕 (b₄ n) ξ‖ / Rfn ξ) * ‖𝓕 (e₄ n) ξ‖) +
          (∫ ξ, (‖𝓕 (g₄ n) ξ‖ / Rfn ξ) * ‖𝓕 (e₄ n) ξ‖) +
          (∫ ξ, ‖𝓕 (b₄ n) ξ‖ * (‖𝓕 (h₄ n) ξ‖ / Rfn ξ)) +
          (∫ ξ, (‖𝓕 (h₄ n) ξ‖ / Rfn ξ) * ‖𝓕 (e₄ n) ξ‖) := by
          rw [integral_add h123 ht4_int, integral_add h12 ht3_int, integral_add ht1_int ht2_int]
      _ ≤ Real.sqrt (∫ ξ, ‖𝓕 (b₄ n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)) * Me +
          Real.sqrt (∫ ξ, ‖𝓕 (g₄ n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)) * Me +
          Mb * Real.sqrt (∫ ξ, ‖𝓕 (h₄ n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)) +
          Real.sqrt (∫ ξ, ‖𝓕 (h₄ n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)) * Me := by
          have hb1 := ht1_le.trans (mul_le_mul_of_nonneg_left hMe_le (Real.sqrt_nonneg _))
          have hb2 := ht2_le.trans (mul_le_mul_of_nonneg_left hMe_le (Real.sqrt_nonneg _))
          have hb3 := ht3_le.trans (mul_le_mul_of_nonneg_right hMb_le (Real.sqrt_nonneg _))
          have hb4 := ht4_le.trans (mul_le_mul_of_nonneg_left hMe_le (Real.sqrt_nonneg _))
          linarith
  have hrhs_tend : Tendsto (fun n : ℕ ↦
      Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin 4), ‖𝓕 (b₄ n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)) *
        Me +
      Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin 4), ‖𝓕 (g₄ n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)) *
        Me +
      Mb * Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin 4),
        ‖𝓕 (h₄ n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)) +
      Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin 4), ‖𝓕 (h₄ n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)) *
        Me) atTop (𝓝 0) := by
    have hb_sq : Tendsto (fun n ↦ Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin 4),
        ‖𝓕 (b₄ n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hb_hm1
    have hg_sq : Tendsto (fun n ↦ Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin 4),
        ‖𝓕 (g₄ n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hg_hm1
    have hh_sq : Tendsto (fun n ↦ Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin 4),
        ‖𝓕 (h₄ n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hh_hm1
    simpa using (((hb_sq.mul_const Me).add (hg_sq.mul_const Me)).add
      (hh_sq.const_mul Mb)).add (hh_sq.mul_const Me)
  exact squeeze_zero_norm (fun n ↦ by simpa only [Real.norm_eq_abs] using hmain_bound n) hrhs_tend

private lemma tendsto_integral_sq_cutoff_inner_faraday
    {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {B E : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {B₀ E₀ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hB : TendstoWeakStarLInf Ω B B₀) (hE : TendstoWeakStarLInf Ω E E₀)
    (hgf : ∀ n : ℕ, IsDistGaussFaradayOn Ω (B n) (E n))
    {φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    Tendsto (fun n : ℕ ↦ ∫ p in Ω, (φ p) ^ 2 * ⟪B n p, E n p⟫_ℝ) atTop
      (𝓝 (∫ p in Ω, (φ p) ^ 2 * ⟪B₀ p, E₀ p⟫_ℝ)) := by
  have hgf₀ : IsDistGaussFaradayOn Ω B₀ E₀ := hB.isDistGaussFaradayOn hE hgf
  have hB' : TendstoWeakStarLInf Ω (fun n p ↦ B n p - B₀ p) (fun _ ↦ 0) := by
    simpa using hB.sub (tendstoWeakStarLInf_const hB.2.1
      (let ⟨M, _, hM⟩ := hB.exists_ae_norm_le; ⟨M, hM⟩))
  have hE' : TendstoWeakStarLInf Ω (fun n p ↦ E n p - E₀ p) (fun _ ↦ 0) := by
    simpa using hE.sub (tendstoWeakStarLInf_const hE.2.1
      (let ⟨M, _, hM⟩ := hE.exists_ae_norm_le; ⟨M, hM⟩))
  have hgf' : ∀ n, IsDistGaussFaradayOn Ω (fun p ↦ B n p - B₀ p) (fun p ↦ E n p - E₀ p) :=
    fun n ↦ (hgf n).sub hgf₀
  have h0_tend := tendsto_integral_sq_cutoff_inner_faraday_zero hB' hE' hgf' hφ hφ_supp hφ_sub
  have hφ2_int : IntegrableOn (fun p ↦ (φ p) ^ 2) Ω volume :=
    ((hφ.continuous.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq hφ_supp)).integrableOn
  have hφ2E₀ : IntegrableOn (fun p ↦ (φ p) ^ 2 • E₀ p) Ω volume := (hE.integrableOn_smul hφ2_int).2
  have hφ2B₀ : IntegrableOn (fun p ↦ (φ p) ^ 2 • B₀ p) Ω volume := (hB.integrableOn_smul hφ2_int).2
  have hcrossB : Tendsto (fun n ↦ ∫ p in Ω, ⟪B n p - B₀ p, (φ p) ^ 2 • E₀ p⟫_ℝ) atTop (𝓝 0) := by
    simpa using hB'.tendsto_integral_inner hφ2E₀
  have hcrossE : Tendsto (fun n ↦ ∫ p in Ω, ⟪E n p - E₀ p, (φ p) ^ 2 • B₀ p⟫_ℝ) atTop (𝓝 0) := by
    simpa using hE'.tendsto_integral_inner hφ2B₀
  obtain ⟨MB₀, _, hMB₀⟩ := hB.exists_ae_norm_le; obtain ⟨ME₀, _, hME₀⟩ := hE.exists_ae_norm_le
  obtain ⟨MB', hMB'⟩ := hB'.2.2.1; obtain ⟨ME', hME'⟩ := hE'.2.2.1
  have hrew : ∀ n, (∫ p in Ω, (φ p) ^ 2 * ⟪B n p, E n p⟫_ℝ) =
      (∫ p in Ω, (φ p) ^ 2 * ⟪B n p - B₀ p, E n p - E₀ p⟫_ℝ) +
      (∫ p in Ω, ⟪B n p - B₀ p, (φ p) ^ 2 • E₀ p⟫_ℝ) +
      (∫ p in Ω, ⟪E n p - E₀ p, (φ p) ^ 2 • B₀ p⟫_ℝ) +
      (∫ p in Ω, (φ p) ^ 2 * ⟪B₀ p, E₀ p⟫_ℝ) := fun n ↦ by
    have h1 := integrableOn_sq_mul_inner hφ hφ_supp (hB'.1 n) (hE'.1 n) (hMB' n) (hME' n)
    have h2 : IntegrableOn (fun p ↦ ⟪B n p - B₀ p, (φ p) ^ 2 • E₀ p⟫_ℝ) Ω volume := by
      simpa only [real_inner_smul_right] using
        integrableOn_sq_mul_inner hφ hφ_supp (hB'.1 n) hE.2.1 (hMB' n) hME₀
    have h3 : IntegrableOn (fun p ↦ ⟪E n p - E₀ p, (φ p) ^ 2 • B₀ p⟫_ℝ) Ω volume := by
      simpa only [real_inner_smul_right] using
        integrableOn_sq_mul_inner hφ hφ_supp (hE'.1 n) hB.2.1 (hME' n) hMB₀
    have h4 := integrableOn_sq_mul_inner hφ hφ_supp hB.2.1 hE.2.1 hMB₀ hME₀
    have h12 : IntegrableOn (fun p ↦ (φ p) ^ 2 * ⟪B n p - B₀ p, E n p - E₀ p⟫_ℝ +
        ⟪B n p - B₀ p, (φ p) ^ 2 • E₀ p⟫_ℝ) Ω volume := h1.add h2
    have h123 : IntegrableOn (fun p ↦ (φ p) ^ 2 * ⟪B n p - B₀ p, E n p - E₀ p⟫_ℝ +
        ⟪B n p - B₀ p, (φ p) ^ 2 • E₀ p⟫_ℝ + ⟪E n p - E₀ p, (φ p) ^ 2 • B₀ p⟫_ℝ) Ω volume :=
      h12.add h3
    have hpt : (fun p ↦ (φ p) ^ 2 * ⟪B n p, E n p⟫_ℝ) = fun p ↦
        ((φ p) ^ 2 * ⟪B n p - B₀ p, E n p - E₀ p⟫_ℝ + ⟪B n p - B₀ p, (φ p) ^ 2 • E₀ p⟫_ℝ +
         ⟪E n p - E₀ p, (φ p) ^ 2 • B₀ p⟫_ℝ) + (φ p) ^ 2 * ⟪B₀ p, E₀ p⟫_ℝ := by
      ext p
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_right,
        real_inner_comm (E n p) (B₀ p), real_inner_comm (E₀ p) (B₀ p)]; ring
    rw [hpt, integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]
  simp_rw [hrew]
  simpa using ((h0_tend.add hcrossB).add hcrossE).add tendsto_const_nhds

/-- **Space-time Faraday–Gauss compensated compactness** (`\label{thm:cc-faraday-gauss}`(i)):
if `(B_n, E_n)` solves the distributional Gauss–Faraday system on an open space-time domain
`Ω ⊆ ℝ³ × ℝ` and converges weakly-$*$ in `L^∞(Ω)` to `(B_0, E_0)`, then
`∫_Ω ψ ⟪B_n, E_n⟫ → ∫_Ω ψ ⟪B_0, E_0⟫` for every `ψ ∈ C_c^∞(Ω; ℝ)`. -/
theorem tendsto_integral_inner_of_isDistGaussFaradayOn
    {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (hΩ : IsOpen Ω)
    {B E : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {B₀ E₀ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hB : TendstoWeakStarLInf Ω B B₀) (hE : TendstoWeakStarLInf Ω E E₀)
    (hgf : ∀ n : ℕ, IsDistGaussFaradayOn Ω (B n) (E n))
    {ψ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ Ω) :
    Tendsto (fun n : ℕ ↦ ∫ p in Ω, ψ p * ⟪B n p, E n p⟫_ℝ) atTop
      (𝓝 (∫ p in Ω, ψ p * ⟪B₀ p, E₀ p⟫_ℝ)) := by
  obtain ⟨χ, hχ, _, hχ1, hχ_supp, hχ_sub⟩ := hψ_supp.exists_contDiff_cutoff hΩ hψ_sub
  have hpol : ∀ p, ψ p = (2⁻¹ : ℝ) * (((ψ p + χ p) ^ 2 - (ψ p) ^ 2) - (χ p) ^ 2) := fun p ↦ by
    by_cases hp : p ∈ tsupport ψ
    · have h1 : χ p = 1 := interior_subset (hχ1 hp); rw [h1]; ring
    · rw [image_eq_zero_of_notMem_tsupport hp]; ring
  have h1 := tendsto_integral_sq_cutoff_inner_faraday hB hE hgf (hψ.add hχ) (hψ_supp.add hχ_supp)
    ((tsupport_add (f := ψ) (g := χ)).trans (union_subset hψ_sub hχ_sub))
  have h2 := tendsto_integral_sq_cutoff_inner_faraday hB hE hgf hψ hψ_supp hψ_sub
  have h3 := tendsto_integral_sq_cutoff_inner_faraday hB hE hgf hχ hχ_supp hχ_sub
  have hrew : ∀ {u v : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)} {Mu Mv : ℝ},
      AEStronglyMeasurable u (volume.restrict Ω) → AEStronglyMeasurable v (volume.restrict Ω) →
      (∀ᵐ p ∂volume.restrict Ω, ‖u p‖ ≤ Mu) → (∀ᵐ p ∂volume.restrict Ω, ‖v p‖ ≤ Mv) →
      (∫ p in Ω, ψ p * ⟪u p, v p⟫_ℝ) =
        (2⁻¹ : ℝ) * (((∫ p in Ω, (ψ p + χ p) ^ 2 * ⟪u p, v p⟫_ℝ) -
          (∫ p in Ω, (ψ p) ^ 2 * ⟪u p, v p⟫_ℝ)) -
          (∫ p in Ω, (χ p) ^ 2 * ⟪u p, v p⟫_ℝ)) := by
    intro u v Mu Mv hu hv hMu hMv
    have hi1 := integrableOn_sq_mul_inner (hψ.add hχ) (hψ_supp.add hχ_supp) hu hv hMu hMv
    have hi2 := integrableOn_sq_mul_inner hψ hψ_supp hu hv hMu hMv
    have hi3 := integrableOn_sq_mul_inner hχ hχ_supp hu hv hMu hMv
    have hi12 : IntegrableOn (fun p ↦ (ψ p + χ p) ^ 2 * ⟪u p, v p⟫_ℝ -
        (ψ p) ^ 2 * ⟪u p, v p⟫_ℝ) Ω volume := hi1.sub hi2
    have heq : (fun p ↦ ψ p * ⟪u p, v p⟫_ℝ) = fun p ↦
        (2⁻¹ : ℝ) * (((ψ p + χ p) ^ 2 * ⟪u p, v p⟫_ℝ - (ψ p) ^ 2 * ⟪u p, v p⟫_ℝ) -
          (χ p) ^ 2 * ⟪u p, v p⟫_ℝ) := by
      ext p; linear_combination (hpol p) * ⟪u p, v p⟫_ℝ
    rw [heq, integral_const_mul, integral_sub hi12 hi3, integral_sub hi1 hi2]
  obtain ⟨MB, hMB⟩ := hB.2.2.1; obtain ⟨ME, hME⟩ := hE.2.2.1
  obtain ⟨MB₀, _, hMB₀⟩ := hB.exists_ae_norm_le; obtain ⟨ME₀, _, hME₀⟩ := hE.exists_ae_norm_le
  simp_rw [fun n ↦ hrew (hB.1 n) (hE.1 n) (hMB n) (hME n), hrew hB.2.1 hE.2.1 hMB₀ hME₀]
  exact ((h1.sub h2).sub h3).const_mul (2⁻¹ : ℝ)

private lemma locallyIntegrableOn_inner_of_weakStar {X : Type*}
    [TopologicalSpace X]
    [MeasureSpace X] [IsLocallyFiniteMeasure (volume (α := X))]
    [SigmaFinite (volume (α := X))]
    {Ω : Set X} {B E : ℕ → X → EuclideanSpace ℝ (Fin 3)}
    {B₀ E₀ : X → EuclideanSpace ℝ (Fin 3)}
    (hB : TendstoWeakStarLInf Ω B B₀) (hE : TendstoWeakStarLInf Ω E E₀) :
    LocallyIntegrableOn (fun x ↦ ⟪B₀ x, E₀ x⟫_ℝ) Ω volume := by
  obtain ⟨MB₀, hMB₀_nn, hMB₀⟩ := hB.exists_ae_norm_le
  obtain ⟨ME₀, _, hME₀⟩ := hE.exists_ae_norm_le
  intro x _
  obtain ⟨U, hU_nhds, hU_lt⟩ := (volume (α := X)).finiteAt_nhds x
  refine ⟨U ∩ Ω, inter_mem (nhdsWithin_le_nhds hU_nhds) self_mem_nhdsWithin, ?_⟩
  have hle : volume.restrict (U ∩ Ω) ≤ volume.restrict Ω :=
    Measure.restrict_mono inter_subset_right le_rfl
  have _ : IsFiniteMeasure (volume.restrict (U ∩ Ω)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono inter_subset_left).trans_lt hU_lt⟩
  refine (integrable_const (MB₀ * ME₀)).mono'
    ((innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).continuous₂.comp_aestronglyMeasurable
      ((hB.2.1.mono_measure hle).prodMk (hE.2.1.mono_measure hle))) ?_
  filter_upwards [hMB₀.filter_mono (ae_mono hle), hME₀.filter_mono (ae_mono hle)] with y hyB hyE
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hyB hyE (norm_nonneg _) hMB₀_nn)

/-- **Orthogonality stability under Faraday–Gauss compensated compactness**
(`\label{thm:cc-faraday-gauss}`(ii)): if `⟪B_n, E_n⟫ = 0` a.e. on open `Ω ⊆ ℝ³ × ℝ`, then
`⟪B_0, E_0⟫ = 0` a.e. on `Ω`. -/
theorem ae_inner_eq_zero_of_isDistGaussFaradayOn
    {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (hΩ : IsOpen Ω)
    {B E : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {B₀ E₀ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hB : TendstoWeakStarLInf Ω B B₀) (hE : TendstoWeakStarLInf Ω E E₀)
    (hgf : ∀ n : ℕ, IsDistGaussFaradayOn Ω (B n) (E n))
    (horth : ∀ n : ℕ, ∀ᵐ p ∂volume.restrict Ω, ⟪B n p, E n p⟫_ℝ = 0) :
    ∀ᵐ p ∂volume.restrict Ω, ⟪B₀ p, E₀ p⟫_ℝ = 0 := by
  have hzero_all : ∀ ψ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ p, ψ p • ⟪B₀ p, E₀ p⟫_ℝ = 0 := fun ψ hψ hsupp hsub ↦ by
    have htend := tendsto_integral_inner_of_isDistGaussFaradayOn hΩ hB hE hgf hψ hsupp hsub
    have hn0 : (fun n : ℕ ↦ ∫ p in Ω, ψ p * ⟪B n p, E n p⟫_ℝ) = fun _ ↦ 0 := funext fun n ↦
      integral_eq_zero_of_ae ((horth n).mono fun _ hp ↦ by simp [hp])
    rw [hn0] at htend
    have hset0 := tendsto_nhds_unique htend tendsto_const_nhds
    rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦ by
      simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ hp (hsub hm))])] at hset0
  have hae := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (locallyIntegrableOn_inner_of_weakStar hB hE) hzero_all
  rwa [ae_restrict_iff' hΩ.measurableSet]

/-- **Failure of weak-$*$ continuity for squared norms** (`\label{thm:cc-faraday-gauss}`(iii)):
on any nonempty open space-time domain `Ω ⊆ ℝ³ × ℝ`, there exists a sequence of distributional
Gauss–Faraday solutions `(B_n, E_n)` with `‖B_n(p)‖ = 1` and `E_n(p) = 0` everywhere that
converges weakly-$*$ in `L^∞(Ω)` to `(0, 0)`, together with a smooth test function `ψ ∈ C_c^∞(Ω)`
witnessing `∫_Ω ψ ‖B_n‖² ≠ ∫_Ω ψ ‖0‖²`. -/
theorem exists_isDistGaussFaradayOn_norm_one_tendstoWeakStarLInf_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ B E : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ n : ℕ, IsDistGaussFaradayOn Ω (B n) (E n)) ∧
      (∀ (n : ℕ) (p : EuclideanSpace ℝ (Fin 3) × ℝ), ‖B n p‖ = 1 ∧ E n p = 0) ∧
      TendstoWeakStarLInf Ω B (fun _ ↦ 0) ∧
      TendstoWeakStarLInf Ω E (fun _ ↦ 0) ∧
      ∃ ψ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω ∧
        ¬ Tendsto (fun n : ℕ ↦ ∫ p in Ω, ψ p * ‖B n p‖ ^ 2) atTop
          (𝓝 (∫ p in Ω, ψ p * ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2)) := by
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e := spaceTime3EquivEuclid4
  let ξ₄ : EuclideanSpace ℝ (Fin 4) := e (e₂, 0)
  let B : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun n p ↦ laminatePlaneWave e₁ (-e₁) (2⁻¹ : ℝ) ξ₄ n (e p)
  let E : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ 0
  have hξ₄ : ξ₄ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) h0
    simp [ξ₄, e, e₂] at h1
  have hB_gf : ∀ n : ℕ, IsDistGaussFaradayOn Ω (B n) (E n) := fun n ↦ by
    have hgauss : ⟪e₁ - (-e₁), e₂⟫_ℝ = 0 := by
      simp [e₁, e₂, EuclideanSpace.inner_single_right]
    have hfar : (0 : ℝ) • (e₁ - (-e₁)) + crossVec3 e₂ (0 - 0) = 0 := by simp
    have hgf := isDistGaussFaradayOn_laminatePlaneWave (Ω := Ω) hgauss hfar (2⁻¹ : ℝ) n
    have hE_eq : (fun p ↦ laminatePlaneWave (0 : EuclideanSpace ℝ (Fin 3)) 0 (2⁻¹ : ℝ) ξ₄ n (e p)) =
        E n := by ext p; simp [E]
    rwa [hE_eq] at hgf
  have hBE_pt : ∀ (n : ℕ) (p : EuclideanSpace ℝ (Fin 3) × ℝ), ‖B n p‖ = 1 ∧ E n p = 0 := by
    intro n p; refine ⟨?_, rfl⟩
    rcases laminatePlaneWave_mem_pair e₁ (-e₁) (2⁻¹ : ℝ) ξ₄ n (e p) with h | h
    · rw [show B n p = e₁ from h]; simp [e₁]
    · rw [show B n p = -e₁ from mem_singleton_iff.mp h, norm_neg]; simp [e₁]
  have hB_ws : TendstoWeakStarLInf Ω B (fun _ ↦ 0) := by
    have hΩ₄ : MeasurableSet (e.symm ⁻¹' Ω) := (hΩ.preimage e.symm.continuous).measurableSet
    have h4 := tendstoWeakStarLInf_laminatePlaneWave hΩ₄ e₁ (-e₁)
      (⟨by norm_num, by norm_num⟩ : (2⁻¹ : ℝ) ∈ Icc 0 1) hξ₄
    have h0_eq : (2⁻¹ : ℝ) • e₁ + (1 - (2⁻¹ : ℝ)) • (-e₁) = 0 := by rw [smul_neg]; norm_num
    rw [h0_eq] at h4
    have hpull := h4.comp_measurePreserving e.toHomeomorph.toMeasurableEquiv
      measurePreserving_spaceTime3EquivEuclid4
    have hpre : e.toHomeomorph.toMeasurableEquiv ⁻¹' (e.symm ⁻¹' Ω) = Ω := by ext p; simp [e]
    rwa [hpre] at hpull
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ p₀ hp₀
  let b : ContDiffBump p₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let ψ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := b.normed volume
  have hψ_sub : tsupport ψ ⊆ Ω := by
    rw [b.tsupport_normed_eq]
    exact (Metric.closedBall_subset_ball (by dsimp [b]; linarith)).trans hr_sub
  refine ⟨B, E, hB_gf, hBE_pt, hB_ws, tendstoWeakStarLInf_const_fun Ω 0,
    ψ, b.contDiff_normed, b.hasCompactSupport_normed, hψ_sub, ?_⟩
  have hlhs : (fun n : ℕ ↦ ∫ p in Ω, ψ p * ‖B n p‖ ^ 2) = fun _ ↦ 1 := funext fun n ↦ by
    simp_rw [(hBE_pt n _).1, one_pow, mul_one]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦
      image_eq_zero_of_notMem_tsupport (fun hm ↦ hp (hψ_sub hm)))]
    exact b.integral_normed
  rw [hlhs]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    integral_zero]
  intro htend
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  norm_num at h10

end FaradayGaussTheorem

/-! ### 2. Three-Dimensional Murat–Tartar Div–Curl Lemma -/

section DivCurl3D

/-- **Three-dimensional Murat–Tartar div–curl lemma** (`\label{thm:cc-div-curl-3d}`(i)):
if `B_n ⇀* B_0` and `E_n ⇀* E_0` in `L^∞(Ω; ℝ³)` on an open set `Ω ⊆ ℝ³` with `B_n`
distributionally divergence-free and `E_n` distributionally curl-free on `Ω`, then
`∫_Ω ψ ⟪B_n, E_n⟫ → ∫_Ω ψ ⟪B_0, E_0⟫` for every `ψ ∈ C_c^∞(Ω; ℝ)`. -/
theorem tendsto_integral_inner_of_isDistDivFreeOn_isDistCurlFreeOn
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω)
    {B E : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {B₀ E₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB : TendstoWeakStarLInf Ω B B₀) (hE : TendstoWeakStarLInf Ω E E₀)
    (hdiv : ∀ n : ℕ, IsDistDivFreeOn Ω (B n)) (hcurl : ∀ n : ℕ, IsDistCurlFreeOn Ω (E n))
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ Ω) :
    Tendsto (fun n : ℕ ↦ ∫ x in Ω, ψ x * ⟪B n x, E n x⟫_ℝ) atTop
      (𝓝 (∫ x in Ω, ψ x * ⟪B₀ x, E₀ x⟫_ℝ)) := by
  have hvol_prod : (volume : Measure (EuclideanSpace ℝ (Fin 3) × ℝ)).restrict
      (Ω ×ˢ (univ : Set ℝ)) = (volume.restrict Ω).prod volume := by
    rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  have hlift_ws : ∀ {u : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
      {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      TendstoWeakStarLInf Ω u u₀ →
      TendstoWeakStarLInf (Ω ×ˢ (univ : Set ℝ)) (fun n p ↦ u n p.1) (fun p ↦ u₀ p.1) := by
    intro u u₀ hu
    obtain ⟨M₀, _, hM₀⟩ := hu.exists_ae_norm_le
    obtain ⟨hmeas, hmeas₀, ⟨M, hM⟩, htend⟩ := hu
    have hqmp : QuasiMeasurePreserving (Prod.fst : EuclideanSpace ℝ (Fin 3) × ℝ → _)
        ((volume.restrict Ω).prod (volume : Measure ℝ)) (volume.restrict Ω) :=
      Measure.quasiMeasurePreserving_fst
    refine ⟨fun n ↦ by rw [hvol_prod]; exact (hmeas n).comp_quasiMeasurePreserving hqmp,
      by rw [hvol_prod]; exact hmeas₀.comp_quasiMeasurePreserving hqmp,
      ⟨M, fun n ↦ by rw [hvol_prod]; exact hqmp.ae (hM n)⟩, fun φ hφ ↦ ?_⟩
    rw [IntegrableOn, hvol_prod] at hφ
    let φx : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ∫ t : ℝ, φ (x, t)
    have hφx_int : IntegrableOn φx Ω volume := hφ.integral_prod_left
    have hrew : ∀ {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {Mw : ℝ},
        AEStronglyMeasurable w (volume.restrict Ω) → (∀ᵐ x ∂volume.restrict Ω, ‖w x‖ ≤ Mw) →
        (∫ p in Ω ×ˢ (univ : Set ℝ), φ p • w p.1) = ∫ x in Ω, φx x • w x := by
      intro w Mw hw hMw
      have hint : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ φ p • w p.1)
          ((volume.restrict Ω).prod volume) := by
        refine (hφ.norm.mul_const (max Mw 0)).mono'
          (hφ.aestronglyMeasurable.smul (hw.comp_quasiMeasurePreserving hqmp)) ?_
        filter_upwards [hqmp.ae hMw] with p hp
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hp.trans (le_max_left _ _)) (norm_nonneg (φ p))
      rw [hvol_prod, integral_prod _ hint]
      exact integral_congr_ae (.of_forall fun x ↦ integral_smul_const (fun t ↦ φ (x, t)) (w x))
    simp_rw [fun n ↦ hrew (hmeas n) (hM n), hrew hmeas₀ hM₀]
    exact htend φx hφx_int
  have hB4 := hlift_ws hB; have hE4 := hlift_ws hE
  have hgf4 : ∀ n : ℕ, IsDistGaussFaradayOn (Ω ×ˢ (univ : Set ℝ))
      (fun p ↦ B n p.1) (fun p ↦ E n p.1) := fun n ↦
    isDistGaussFaradayOn_comp_fst (hdiv n) (hcurl n)
  let bt : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let η : ℝ → ℝ := bt.normed volume
  let Ψ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦ ψ p.1 * η p.2
  have hΨ_sm : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
    (hψ.comp contDiff_fst).mul (bt.contDiff_normed.comp contDiff_snd)
  have hΨ_supp : HasCompactSupport Ψ := by
    have hK_cpt : IsCompact (tsupport ψ ×ˢ tsupport η) := hψ_supp.prod bt.hasCompactSupport_normed
    exact HasCompactSupport.of_support_subset_isCompact hK_cpt fun p hp ↦
      ⟨subset_tsupport ψ fun h0 ↦ hp (by simp [Ψ, h0]),
        subset_tsupport η fun h0 ↦ hp (by simp [Ψ, h0])⟩
  have hΨ_sub : tsupport Ψ ⊆ Ω ×ˢ (univ : Set ℝ) :=
    (closure_minimal (s := Function.support Ψ)
      (fun p (hp : Ψ p ≠ 0) ↦
        (⟨subset_tsupport ψ fun h0 ↦ hp (by simp [Ψ, h0]), mem_univ _⟩ :
          p ∈ tsupport ψ ×ˢ (univ : Set ℝ)))
      ((isClosed_tsupport ψ).prod isClosed_univ)).trans (prod_mono hψ_sub subset_rfl)
  have htend4 := tendsto_integral_inner_of_isDistGaussFaradayOn (hΩ.prod isOpen_univ) hB4 hE4 hgf4
    hΨ_sm hΨ_supp hΨ_sub
  have hfubini : ∀ {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      (∫ p in Ω ×ˢ (univ : Set ℝ), Ψ p * ⟪u p.1, v p.1⟫_ℝ) =
        ∫ x in Ω, ψ x * ⟪u x, v x⟫_ℝ := by
    intro u v
    rw [hvol_prod]
    have hsep : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ Ψ p * ⟪u p.1, v p.1⟫_ℝ) =
        fun p ↦ (ψ p.1 * ⟪u p.1, v p.1⟫_ℝ) * η p.2 := by ext p; simp [Ψ]; ring
    rw [hsep, integral_prod_mul (f := fun x ↦ ψ x * ⟪u x, v x⟫_ℝ) (g := η),
      bt.integral_normed, mul_one]
  simpa only [hfubini] using htend4

/-- **3D div–curl orthogonality stability** (`\label{thm:cc-div-curl-3d}`(ii)):
if `B_n ⇀* B_0`, `E_n ⇀* E_0` in `L^∞(Ω; ℝ³)` on open `Ω ⊆ ℝ³` with `B_n` distributionally
divergence-free, `E_n` distributionally curl-free, and `⟪B_n, E_n⟫ = 0` a.e. on `Ω`, then
`⟪B_0, E_0⟫ = 0` a.e. on `Ω`. -/
theorem ae_inner_eq_zero_of_isDistDivFreeOn_isDistCurlFreeOn
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω)
    {B E : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {B₀ E₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB : TendstoWeakStarLInf Ω B B₀) (hE : TendstoWeakStarLInf Ω E E₀)
    (hdiv : ∀ n : ℕ, IsDistDivFreeOn Ω (B n)) (hcurl : ∀ n : ℕ, IsDistCurlFreeOn Ω (E n))
    (horth : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict Ω, ⟪B n x, E n x⟫_ℝ = 0) :
    ∀ᵐ x ∂volume.restrict Ω, ⟪B₀ x, E₀ x⟫_ℝ = 0 := by
  have hzero_all : ∀ ψ : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x, ψ x • ⟪B₀ x, E₀ x⟫_ℝ = 0 := fun ψ hψ hsupp hsub ↦ by
    have htend := tendsto_integral_inner_of_isDistDivFreeOn_isDistCurlFreeOn hΩ hB hE hdiv hcurl
      hψ hsupp hsub
    have hn0 : (fun n : ℕ ↦ ∫ x in Ω, ψ x * ⟪B n x, E n x⟫_ℝ) = fun _ ↦ 0 := funext fun n ↦
      integral_eq_zero_of_ae ((horth n).mono fun _ hx ↦ by simp [hx])
    rw [hn0] at htend
    have hset0 := tendsto_nhds_unique htend tendsto_const_nhds
    rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hsub hm))])] at hset0
  have hae := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (locallyIntegrableOn_inner_of_weakStar hB hE) hzero_all
  rwa [ae_restrict_iff' hΩ.measurableSet]

end DivCurl3D

end PaperLib.CompensatedCompactness
