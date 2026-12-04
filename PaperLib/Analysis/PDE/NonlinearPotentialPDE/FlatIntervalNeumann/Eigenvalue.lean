/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.FlatIntervalNeumann.Metric

import TauCeti.Analysis.Fourier.Wirtinger
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Wirtinger Inequality and Exact First Neumann `2`-Laplace Eigenvalue on a Flat Interval

This module under standard Lean axioms establishes the sharp Neumann Wirtinger--Poincaré
inequality for `W^{1,2}` functions of zero mean on the flat compact Riemannian interval `[0, L]`
(`0 < L`), proves that the cosine modes `x ↦ cos (k π x / L)` belong to `neumannZeroMeanCone` and
solve the weak Neumann `2`-Laplace eigenproblem with eigenvalue `(k π / L)^2`, and computes the
exact first positive Neumann `2`-Laplace eigenvalue
`firstNeumannPLaplaceEigenvalue (𝓡∂ 1) 2 = (π / L)^2`.

## Main results

* `PaperLib.PDE.neumann_wirtinger_flatIcc_weak`: sharp `W^{1,2}` Neumann Wirtinger--Poincaré
  inequality on `[0, L]`.
* `PaperLib.PDE.cos_mode_mem_neumannZeroMeanCone_and_eigenpair`: cosine eigenmodes on `[0, L]`
  in `neumannZeroMeanCone` with weak eigenpair and Rayleigh quotient `(k π / L)^2`.
* `PaperLib.PDE.firstNeumannPLaplaceEigenvalue_flatIcc_two`: exact first positive Neumann
  `2`-Laplace eigenvalue `(π / L)^2` on `[0, L]`.

## References

* G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, 2nd ed., Cambridge University Press,
  1952, §7.7.
* P. Lindqvist, *Notes on the Stationary $p$-Laplace Equation*, SpringerBriefs in Mathematics,
  Springer, 2019, ISBN 978-3-030-14500-2.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set Topology Fact.Manifold TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace PaperLib.PDE

private lemma integral_abs_rpow_pos_of_continuous {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {μ : Measure M}
    [Measure.IsOpenPosMeasure μ] [IsFiniteMeasure μ] {p : ℝ} (hp : 0 < p) {u : M → ℝ}
    (hu : Continuous u) {x₀ : M} (hx₀ : u x₀ ≠ 0) : 0 < ∫ x, |u x| ^ p ∂μ := by
  have hint : Integrable (fun x ↦ |u x| ^ p) μ :=
    (hu.abs.rpow_const fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  by_contra! hle
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint).mp
    (le_antisymm hle (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
  have hsub : {x : M | 0 < |u x|} ⊆ {x : M | ¬ |u x| ^ p = 0} :=
    fun _ hx h0 ↦ (Real.rpow_pos_of_pos hx p).ne' h0
  exact ((isOpen_lt (continuous_const (y := (0 : ℝ))) hu.abs).measure_pos μ
    ⟨x₀, abs_pos.mpr hx₀⟩).ne' (measure_mono_null hsub (ae_iff.mp hae))

/-! ### Wirtinger Inequality and Exact First Neumann Eigenvalue on `[0, L]` -/

section FlatIntervalEigenvalue

private lemma exists_subseq_ae_tendsto_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (hnn : ∀ k x, 0 ≤ f k x) (hint : ∀ k, Integrable (f k) μ)
    (htend : Tendsto (fun k ↦ ∫ x, f k x ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, ∀ᵐ x ∂μ, Tendsto (fun j ↦ f (φ j) x) atTop (𝓝 0) := by
  have hex : ∀ j : ℕ, ∃ N : ℕ, ∫ x, f N x ∂μ < (2 : ℝ)⁻¹ ^ j := fun j ↦ by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ((2 : ℝ)⁻¹ ^ j) (by positivity)
    have hnn_int : 0 ≤ ∫ x, f N x ∂μ := integral_nonneg (f := f N) (hnn N)
    exact ⟨N, by simpa [Real.dist_eq, abs_of_nonneg hnn_int] using hN N le_rfl⟩
  choose φ hφ using hex
  have htsum_lt : ∫⁻ x, ∑' j, ENNReal.ofReal (f (φ j) x) ∂μ < ⊤ := by
    rw [lintegral_tsum fun j ↦ (hint (φ j)).aemeasurable.ennreal_ofReal]
    refine (tsum_le_tsum (g := fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j)) fun j ↦ ?_).trans_lt (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_geometric_of_lt_one (by positivity) (by norm_num))]
      exact ENNReal.ofReal_lt_top)
    rw [← ofReal_integral_eq_lintegral_ofReal (hint (φ j)) (Eventually.of_forall (hnn (φ j)))]
    exact ENNReal.ofReal_le_ofReal (hφ j).le
  refine ⟨φ, ?_⟩
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun j ↦
    (hint (φ j)).aemeasurable.ennreal_ofReal) htsum_lt.ne] with x hx
  simpa only [Function.comp_def, ENNReal.toReal_ofReal (hnn (φ _) x), ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne)

private lemma integrable_mul_and_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_sq : Integrable (fun x ↦ f x ^ (2 : ℝ)) μ) (hg_sq : Integrable (fun x ↦ g x ^ (2 : ℝ)) μ) :
    Integrable (fun x ↦ f x * g x) μ ∧
      ∫ x, f x * g x ∂μ ≤
        Real.sqrt (∫ x, f x ^ (2 : ℝ) ∂μ) * Real.sqrt (∫ x, g x ^ (2 : ℝ) ∂μ) := by
  have hlp : ∀ {h : α → ℝ}, (∀ x, 0 ≤ h x) → Integrable (fun x ↦ h x ^ (2 : ℝ)) μ →
      MemLp h 2 μ := fun hnn hsq ↦
    (memLp_two_iff_integrable_sq ((Real.continuous_sqrt.comp_aestronglyMeasurable
      hsq.aestronglyMeasurable).congr (Eventually.of_forall fun x ↦ by
        simp [Real.sqrt_sq (hnn x)]))).mpr (by simpa only [Real.rpow_two] using hsq)
  have h1 := hlp hf_nn hf_sq; have h2 := hlp hg_nn hg_sq
  exact ⟨h1.integrable_mul h2, by
    simpa only [← Real.sqrt_eq_rpow] using MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      Real.HolderConjugate.two_two (Eventually.of_forall hf_nn) (Eventually.of_forall hg_nn)
      (by simpa [ENNReal.ofReal_ofNat] using h1) (by simpa [ENNReal.ofReal_ofNat] using h2)⟩

private lemma tendsto_integral_sq_of_le_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : ℕ → α → ℝ} {b : α → ℝ} {d : ℕ → α → ℝ} (hb_nn : ∀ x, 0 ≤ b x) (hd_nn : ∀ k x, 0 ≤ d k x)
    (ha_sq : ∀ k, Integrable (fun x ↦ a k x ^ (2 : ℝ)) μ)
    (hb_sq : Integrable (fun x ↦ b x ^ (2 : ℝ)) μ)
    (hd : ∀ k, Integrable (fun x ↦ d k x ^ (2 : ℝ)) μ) (hdom : ∀ k x, |a k x - b x| ≤ d k x)
    (htend : Tendsto (fun k ↦ ∫ x, d k x ^ (2 : ℝ) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, a k x ^ (2 : ℝ) ∂μ) atTop (𝓝 (∫ x, b x ^ (2 : ℝ) ∂μ)) := by
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (∫ x, d k x ^ (2 : ℝ) ∂μ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp htend
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa only [mul_zero, zero_mul, add_zero] using
      htend.add ((hsqrt.const_mul 2).mul_const (Real.sqrt (∫ x, b x ^ (2 : ℝ) ∂μ))))
  obtain ⟨hprod, hcs⟩ := integrable_mul_and_le_sqrt (hd_nn k) hb_nn (hd k) hb_sq
  rw [Real.norm_eq_abs, ← integral_sub (ha_sq k) hb_sq]
  have hmono : ∫ x, |a k x ^ (2 : ℝ) - b x ^ (2 : ℝ)| ∂μ ≤
      ∫ x, (d k x ^ (2 : ℝ) + 2 * (d k x * b x)) ∂μ :=
    integral_mono ((ha_sq k).sub hb_sq).abs ((hd k).add (hprod.const_mul 2)) fun x ↦ by
      rw [Real.rpow_two, Real.rpow_two, Real.rpow_two,
        show a k x ^ 2 - b x ^ 2 = (a k x - b x) ^ 2 + 2 * (a k x - b x) * b x by ring]
      refine (abs_add_le _ _).trans (add_le_add (by rw [abs_pow]; gcongr; exact hdom k x) ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (hb_nn x),
        mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hdom k x) (hb_nn x)) (by norm_num)
  rw [integral_add (hd k) (hprod.const_mul 2), integral_const_mul] at hmono
  linarith [abs_integral_le_integral_abs (f := fun x ↦ a k x ^ (2 : ℝ) - b x ^ (2 : ℝ)) (μ := μ)]

private lemma tendsto_integral_of_abs_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {g b : α → ℝ} {d : ℕ → α → ℝ}
    (hf : ∀ k, Integrable (f k) μ) (hg : Integrable g μ) (hb_nn : ∀ x, 0 ≤ b x)
    (hd_nn : ∀ k x, 0 ≤ d k x) (hb_sq : Integrable (fun x ↦ b x ^ (2 : ℝ)) μ)
    (hd_sq : ∀ k, Integrable (fun x ↦ d k x ^ (2 : ℝ)) μ)
    (hbound : ∀ k x, |f k x - g x| ≤ b x * d k x)
    (htend : Tendsto (fun k ↦ ∫ x, d k x ^ (2 : ℝ) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, f k x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (∫ x, d k x ^ (2 : ℝ) ∂μ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp htend
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa only [mul_zero] using Tendsto.const_mul (Real.sqrt (∫ x, b x ^ (2 : ℝ) ∂μ)) hsqrt)
  obtain ⟨hprod, hcs⟩ := integrable_mul_and_le_sqrt hb_nn (hd_nn k) hb_sq (hd_sq k)
  rw [Real.norm_eq_abs, ← integral_sub (hf k) hg]
  exact (abs_integral_le_integral_abs.trans
    (integral_mono ((hf k).sub hg).abs hprod (hbound k))).trans hcs

private lemma isWeakNeumannPLaplaceEigenpair_two_of_ode {a b : ℝ} [hab : Fact (a < b)]
    {h : ℝ → ℝ} {lam : ℝ}
    (hh : ContDiff ℝ 2 h) (hode : ∀ t ∈ Icc a b, deriv (deriv h) t = -lam * h t)
    (ha : deriv h a = 0) (hb : deriv h b = 0) :
    IsWeakNeumannPLaplaceEigenpair (𝓡∂ 1) 2 lam (h ∘ flatIccCoord a b)
      (mgradient (𝓡∂ 1) (h ∘ flatIccCoord a b)) := by
  let M := WithMetric (flatIccMetric a b)
  let μ := TauCeti.riemannianVolume (𝓡∂ 1) M
  let u : M → ℝ := h ∘ flatIccCoord a b
  have hu_c1 : ContMDiff (𝓡∂ 1) 𝓘(ℝ) 1 u :=
    (hh.of_le one_le_two).contMDiff.comp contMDiff_flatIccCoord
  have hhd1 : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv.mp hh).2.2
  rw [isWeakNeumannPLaplaceEigenpair_iff]
  refine ⟨hasWeakMGradientLp_of_contMDiff two_pos hu_c1, fun φ gφ hφ ↦ ?_⟩
  have hinner_eq : ∀ (ψ : M → ℝ), ContMDiff (𝓡∂ 1) 𝓘(ℝ) 1 ψ →
      (∫ x, inner ℝ (TauCeti.PDE.pLaplaceVec 2 (mgradient (𝓡∂ 1) u x))
          (mgradient (𝓡∂ 1) ψ x) ∂μ) = lam * ∫ x, signedPower 2 (u x) * ψ x ∂μ := fun ψ hψ ↦ by
    let Ψ : ℝ → ℝ := ψ ∘ flatIccClamp
    let Ψ' : ℝ → ℝ := fun t ↦
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 (mgradient (𝓡∂ 1) ψ (flatIccClamp t))
    have hlhs : (∫ x, inner ℝ (TauCeti.PDE.pLaplaceVec 2 (mgradient (𝓡∂ 1) u x))
        (mgradient (𝓡∂ 1) ψ x) ∂μ) = ∫ t in a..b, deriv h t * Ψ' t := by
      rw [integral_flatIcc_eq_intervalIntegral (by
        simp only [TauCeti.PDE.pLaplaceVec_two]
        exact (continuous_inner_mgradient hu_c1 hψ).aestronglyMeasurable)]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
      rw [uIoc_of_le hab.out.le] at ht
      simp only [TauCeti.PDE.pLaplaceVec_two, u]
      rw [inner_mgradient_comp_flatIccCoord (hh.differentiable two_ne_zero _),
        flatIccCoord_flatIccClamp (Ioc_subset_Icc_self ht)]
      rcases eq_or_lt_of_le ht.2 with htb | hlt
      · rw [htb]; simp [hb, Ψ']
      · simp [hlt, Ψ']
    have hrhs : (∫ x, signedPower 2 (u x) * ψ x ∂μ) = ∫ t in a..b, h t * Ψ t := by
      rw [integral_flatIcc_eq_intervalIntegral (by
        simp only [signedPower_two]
        exact (hu_c1.continuous.mul hψ.continuous).aestronglyMeasurable)]
      exact intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hab.out.le] at ht
        simp only [signedPower_two, u, Ψ, Function.comp_apply, flatIccCoord_flatIccClamp ht]
    rw [hlhs, hrhs]
    have hΨ'_int : IntervalIntegrable Ψ' volume a b := by
      obtain ⟨xm, -, hxm⟩ := isCompact_univ.exists_isMaxOn
        ⟨WithMetric.toWithMetric (flatIccMetric a b) ⊥, mem_univ _⟩
        (continuous_norm_mgradient hψ).continuousOn
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.out.le]
      exact (integrableOn_const (C := ‖mgradient (𝓡∂ 1) ψ xm‖) measure_Ioo_lt_top.ne).mono'
        ((aestronglyMeasurable_deriv Ψ _).congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact (hasDerivAt_comp_flatIccClamp hψ ht).deriv))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
            rw [Real.norm_eq_abs, ← norm_flatIcc_eq]; exact hxm (mem_univ _))
    have hΨ_cont : Continuous Ψ := hψ.continuous.comp continuous_flatIccClamp
    have hint1 : IntervalIntegrable (fun t ↦ deriv (deriv h) t * Ψ t) volume a b :=
      ((hhd1.continuous_deriv le_rfl).mul hΨ_cont).intervalIntegrable a b
    have hint2 : IntervalIntegrable (fun t ↦ deriv h t * Ψ' t) volume a b :=
      hΨ'_int.continuousOn_mul (hh.continuous_deriv one_le_two).continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.out.le
      ((hh.continuous_deriv one_le_two).mul hΨ_cont).continuousOn
      (fun t ht ↦ (hhd1.differentiable one_ne_zero t).hasDerivAt.mul
        (hasDerivAt_comp_flatIccClamp hψ ht)) (hint1.add hint2)
    simp only [Pi.mul_apply, hb, ha, zero_mul, sub_self] at hftc
    rw [intervalIntegral.integral_add hint1 hint2,
      show (∫ t in a..b, deriv (deriv h) t * Ψ t) = -lam * ∫ t in a..b, h t * Ψ t by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hab.out.le] at ht; rw [hode t ht]; ring] at hftc
    linarith
  obtain ⟨hφ_lp, hgφ_lp, uSeq, huSeq, hint_u, hint_g, hconv_u, hconv_g⟩ :=
    (hasWeakMGradientLp_iff _ _ _ _).mp hφ
  have h1 : Integrable (fun x ↦ inner ℝ (TauCeti.PDE.pLaplaceVec 2 (mgradient (𝓡∂ 1) u x)) (gφ x))
      μ := by
    obtain ⟨sub, hsub⟩ := exists_subseq_ae_tendsto_zero
      (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hint_g hconv_g
    have hae : AEStronglyMeasurable
        (fun x ↦ inner ℝ (TauCeti.PDE.pLaplaceVec 2 (mgradient (𝓡∂ 1) u x)) (gφ x)) μ := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (fun j ↦ (continuous_inner_mgradient hu_c1 (huSeq (sub j))).aestronglyMeasurable) ?_
      filter_upwards [hsub] with x hx
      rw [TauCeti.PDE.pLaplaceVec_two, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun j ↦
          ‖mgradient (𝓡∂ 1) u x‖ * ‖mgradient (𝓡∂ 1) (uSeq (sub j)) x - gφ x‖)
        (fun _ ↦ norm_nonneg _) (fun j ↦ by
          rw [Real.norm_eq_abs, ← inner_sub_right]; exact abs_real_inner_le_norm _ _)
        (by simpa only [mul_zero, Function.comp_def, Real.rpow_two, Real.sqrt_sq (norm_nonneg _),
            Real.sqrt_zero] using
          Tendsto.const_mul ‖mgradient (𝓡∂ 1) u x‖ ((Real.continuous_sqrt.tendsto 0).comp hx))
    exact (((continuous_norm_mgradient hu_c1).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) : MemLp _ 2 μ).integrable_mul
      (by simpa [ENNReal.ofReal_ofNat] using hgφ_lp)).mono' hae (Eventually.of_forall fun x ↦ by
        simp only [TauCeti.PDE.pLaplaceVec_two, Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have h2 : Integrable (fun x ↦ signedPower 2 (u x) * φ x) μ :=
    ((hu_c1.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) :
      MemLp u 2 μ).integrable_mul (by simpa [ENNReal.ofReal_ofNat] using hφ_lp)).congr
      (Eventually.of_forall fun _ ↦ by simp [signedPower_two])
  refine ⟨h1, h2, ?_⟩
  have htend_lhs := tendsto_integral_of_abs_sub_le
    (f := fun k x ↦ inner ℝ (TauCeti.PDE.pLaplaceVec 2 (mgradient (𝓡∂ 1) u x))
      (mgradient (𝓡∂ 1) (uSeq k) x))
    (fun k ↦ by
      simp only [TauCeti.PDE.pLaplaceVec_two]
      exact (continuous_inner_mgradient hu_c1 (huSeq k)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    h1 (fun _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
    ((hasWeakMGradientLp_of_contMDiff two_pos hu_c1).integrable_norm_rpow two_pos) hint_g
    (fun k x ↦ by
      simp only [TauCeti.PDE.pLaplaceVec_two, ← inner_sub_right]; exact abs_real_inner_le_norm _ _)
    hconv_g
  have htend_rhs := Tendsto.const_mul lam <| tendsto_integral_of_abs_sub_le
    (f := fun k x ↦ signedPower 2 (u x) * uSeq k x)
    (fun k ↦ by
      simp only [signedPower_two]
      exact (hu_c1.continuous.mul (huSeq k).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    h2 (fun _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)
    ((hasWeakMGradientLp_of_contMDiff two_pos hu_c1).integrable_abs_rpow two_pos) hint_u
    (fun k x ↦ by rw [signedPower_two, ← mul_sub, abs_mul]) hconv_u
  rw [show (fun k ↦ ∫ x, inner ℝ (TauCeti.PDE.pLaplaceVec 2 (mgradient (𝓡∂ 1) u x))
      (mgradient (𝓡∂ 1) (uSeq k) x) ∂μ) =
      fun k ↦ lam * ∫ x, signedPower 2 (u x) * uSeq k x ∂μ from
      funext fun k ↦ hinner_eq (uSeq k) (huSeq k)] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

private lemma integral_even_symm {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-L) L) (heven : ∀ t ∈ Ioo (0 : ℝ) L, g (-t) = g t) :
    ∫ t in (-L)..L, g t = 2 * ∫ t in (0 : ℝ)..L, g t := by
  have h0 : (0 : ℝ) ∈ uIcc (-L) L := by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hL.le⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc h0))
    (hg.mono_set (uIcc_subset_uIcc h0 right_mem_uIcc)),
    show ∫ t in (-L)..0, g t = ∫ t in (0 : ℝ)..L, g t by
      have hc := intervalIntegral.integral_comp_neg g (a := -L) (b := 0)
      simp only [neg_zero, neg_neg] at hc; rw [← hc]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton 0] with t ht hmem
      rw [uIoc_of_le (by linarith)] at hmem
      simpa only [neg_neg] using
        heven (-t) ⟨neg_pos.mpr (lt_of_le_of_ne hmem.2 ht), by linarith [hmem.1]⟩]
  ring

private lemma neumann_wirtinger_flatIcc_contMDiff {L : ℝ} [hL : Fact (0 < L)]
    {u : WithMetric (flatIccMetric 0 L) → ℝ} (hu : ContMDiff (𝓡∂ 1) 𝓘(ℝ) 1 u) :
    (Real.pi / L) ^ 2 *
        (∫ x, (u x - L⁻¹ * ∫ y, u y
            ∂(TauCeti.riemannianVolume (𝓡∂ 1) (WithMetric (flatIccMetric 0 L)))) ^ 2
          ∂(TauCeti.riemannianVolume (𝓡∂ 1) (WithMetric (flatIccMetric 0 L)))) ≤
      ∫ x, ‖mgradient (𝓡∂ 1) u x‖ ^ (2 : ℝ)
        ∂(TauCeti.riemannianVolume (𝓡∂ 1) (WithMetric (flatIccMetric 0 L))) := by
  let M := WithMetric (flatIccMetric 0 L)
  let μ := TauCeti.riemannianVolume (𝓡∂ 1) M
  let f : ℝ → ℝ := u ∘ flatIccClamp; let F : ℝ → ℝ := fun t ↦ f |t|
  let f' : ℝ → ℝ := fun t ↦
    EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 (mgradient (𝓡∂ 1) u (flatIccClamp t))
  let F' : ℝ → ℝ := fun t ↦ if t < 0 then -f' (-t) else f' t
  have hf_cont : Continuous f := hu.continuous.comp continuous_flatIccClamp
  have hf_deriv : ∀ t ∈ Ioo (0 : ℝ) L, HasDerivAt f (f' t) t := fun _ ht ↦
    hasDerivAt_comp_flatIccClamp hu ht
  obtain ⟨xm, -, hxm⟩ := isCompact_univ.exists_isMaxOn
    ⟨WithMetric.toWithMetric (flatIccMetric 0 L) ⊥, mem_univ _⟩
    (continuous_norm_mgradient hu).continuousOn
  set C : ℝ≥0 := ⟨‖mgradient (𝓡∂ 1) u xm‖, norm_nonneg _⟩
  have hf_lip : LipschitzOnWith C f (Icc (0 : ℝ) L) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm, dist_comm x y]; exact this y hy x hx (le_of_not_ge hxy)
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (hf_cont.continuousOn.mono (Icc_subset_Icc hx.1 hy.2))
        (fun t ht ↦ hf_deriv t ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩)
      rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hlt), neg_sub,
        show f x - f y = -f' c * (y - x) by
          have := congrArg (· * (y - x)) hslope
          rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at this; linarith,
        abs_mul, abs_neg, abs_of_pos (sub_pos.mpr hlt)]
      refine mul_le_mul_of_nonneg_right ?_ (sub_pos.mpr hlt).le
      rw [← norm_flatIcc_eq]; exact hxm (mem_univ _)
  have hF_lip : LipschitzOnWith C F (uIcc (-L) L) := by
    rw [uIcc_of_le (by linarith [hL.out])]
    exact fun x hx y hy ↦ (hf_lip ⟨abs_nonneg x, abs_le.mpr hx⟩
      ⟨abs_nonneg y, abs_le.mpr hy⟩).trans (by
        gcongr; rw [edist_dist, edist_dist]
        exact ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le_abs_sub x y))
  have hF_deriv : ∀ᵐ t, t ∈ uIoc (-L) L → HasDerivAt F (F' t) t := by
    filter_upwards [show ({(0 : ℝ), L} : Set ℝ)ᶜ ∈ ae volume by
      rw [mem_ae_iff, compl_compl]; exact (Set.toFinite _).measure_zero volume] with t ht hmem
    rw [uIoc_of_le (by linarith [hL.out])] at hmem
    rcases lt_or_gt_of_ne (fun h ↦ ht (Or.inl h)) with hneg | hpos
    · simpa [F', hneg, mul_neg_one] using
        ((hf_deriv (-t) ⟨neg_pos.mpr hneg, by linarith [hmem.1]⟩).comp t
          (hasDerivAt_neg t)).congr_of_eventuallyEq (by
            filter_upwards [Iio_mem_nhds hneg] with s hs; simp [F, abs_of_neg hs])
    · simpa [F', not_lt.mpr hpos.le] using
        (hf_deriv t ⟨hpos, lt_of_le_of_ne hmem.2 (fun h ↦ ht (Or.inr h))⟩).congr_of_eventuallyEq (by
          filter_upwards [Ioi_mem_nhds hpos] with s hs; simp [F, abs_of_pos hs])
  have hF'_memLp : MemLp F' 2 (volume.restrict (Ioc (-L) L)) :=
    MemLp.of_bound ((aestronglyMeasurable_deriv F _).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hF_deriv] with t ht hd
      exact (hd (by rwa [uIoc_of_le (by linarith [hL.out])])).deriv)) C (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
      by_cases ht : t < 0 <;> simp only [F', ht, ↓reduceIte, norm_neg, Real.norm_eq_abs, f'] <;>
        rw [← norm_flatIcc_eq] <;> exact hxm (mem_univ _))
  have hwirt := TauCeti.integral_norm_sub_average_sq_le (by linarith [hL.out] : -L < L)
    hF_lip.absolutelyContinuousOnInterval hF_deriv (by simp [F]) hF'_memLp
  set m := L⁻¹ * ∫ y, u y ∂μ
  have hmean_F : (⨍ y in (-L)..L, F y) = m := by
    rw [interval_average_eq, integral_even_symm hL.out (g := F)
        ((hf_cont.comp continuous_abs).intervalIntegrable _ _) (fun _ _ ↦ by simp [F]),
      smul_eq_mul, show (∫ t in (0 : ℝ)..L, F t) = ∫ t in (0 : ℝ)..L, u (flatIccClamp t) from
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hL.out.le] at ht; simp [F, f, abs_of_nonneg ht.1]]
    have hLne := hL.out.ne'
    dsimp only [m]
    rw [integral_flatIcc_eq_intervalIntegral hu.continuous.aestronglyMeasurable]
    field_simp [hLne]; ring
  have hnorm_F : (∫ t in (-L)..L, ‖F t - m‖ ^ 2) = 2 * ∫ x, (u x - m) ^ 2 ∂μ := by
    rw [show (fun t ↦ ‖F t - m‖ ^ 2) = fun t ↦ (F t - m) ^ 2 from
        funext fun _ ↦ by simp [Real.norm_eq_abs, sq_abs],
      integral_even_symm hL.out (g := fun t ↦ (F t - m) ^ 2)
        ((((hf_cont.comp continuous_abs).sub continuous_const).pow 2).intervalIntegrable _ _)
        (fun _ _ ↦ by simp [F]),
      integral_flatIcc_eq_intervalIntegral (f := fun x ↦ (u x - m) ^ 2)
        ((hu.continuous.sub continuous_const).pow 2).aestronglyMeasurable]
    congr 1; exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hL.out.le] at ht; simp [F, f, abs_of_nonneg ht.1]
  have hgrad_F : (∫ t in (-L)..L, ‖F' t‖ ^ 2) = 2 * ∫ x, ‖mgradient (𝓡∂ 1) u x‖ ^ (2 : ℝ) ∂μ := by
    rw [integral_even_symm hL.out (by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hL.out])]
          simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using hF'_memLp.integrable_sq)
        (fun t ht ↦ by simp [F', neg_lt_zero.mpr ht.1, not_lt.mpr ht.1.le]),
      integral_flatIcc_eq_intervalIntegral
        ((continuous_norm_mgradient hu).rpow_const fun _ ↦ Or.inr two_pos.le).aestronglyMeasurable]
    congr 1; refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [uIoc_of_le hL.out.le] at ht
    simp only [F', not_lt.mpr ht.1.le, ↓reduceIte, Real.norm_eq_abs, Real.rpow_two, f',
      ← norm_flatIcc_eq]
  rw [hmean_F, hnorm_F, hgrad_F, show ((L - -L) / (2 * Real.pi)) ^ 2 = (L / Real.pi) ^ 2 by
    congr 1; field_simp [Real.pi_ne_zero]; ring] at hwirt
  have hmul := mul_le_mul_of_nonneg_left hwirt (sq_nonneg (Real.pi / L))
  rw [show (Real.pi / L) ^ 2 * ((L / Real.pi) ^ 2 *
      (2 * ∫ x, ‖mgradient (𝓡∂ 1) u x‖ ^ (2 : ℝ) ∂μ)) =
      2 * ∫ x, ‖mgradient (𝓡∂ 1) u x‖ ^ (2 : ℝ) ∂μ by
    have hLne := hL.out.ne'; have hpine := Real.pi_ne_zero; field_simp [hLne, hpine]] at hmul
  linarith

/-- **Sharp Neumann Wirtinger--Poincaré inequality on `[0, L]` (under standard Lean axioms)**:
every `W^{1,2}`
function `u` with weak gradient `g` and zero mean on `WithMetric (flatIccMetric 0 L)` (`0 < L`)
satisfies `(π / L)^2 * ∫ |u|^2 ≤ ∫ ‖g‖^2`. -/
theorem neumann_wirtinger_flatIcc_weak {L : ℝ} [hL : Fact (0 < L)]
    {u : WithMetric (flatIccMetric 0 L) → ℝ}
    {g : (x : WithMetric (flatIccMetric 0 L)) → TangentSpace (𝓡∂ 1) x}
    (hg : HasWeakMGradientLp (𝓡∂ 1) 2 u g)
    (hmean : (∫ x, signedPower 2 (u x)
      ∂(TauCeti.riemannianVolume (𝓡∂ 1) (WithMetric (flatIccMetric 0 L)))) = 0) :
    (Real.pi / L) ^ 2 *
        (∫ x, |u x| ^ (2 : ℝ)
          ∂(TauCeti.riemannianVolume (𝓡∂ 1) (WithMetric (flatIccMetric 0 L)))) ≤
      ∫ x, ‖g x‖ ^ (2 : ℝ)
        ∂(TauCeti.riemannianVolume (𝓡∂ 1) (WithMetric (flatIccMetric 0 L))) := by
  let M := WithMetric (flatIccMetric 0 L)
  let μ := TauCeti.riemannianVolume (𝓡∂ 1) M
  obtain ⟨_, _, uSeq, huSeq, hint_u, hint_g, hconv_u, hconv_g⟩ :=
    (hasWeakMGradientLp_iff _ _ _ _).mp hg
  have hvol : ∫ _ : M, (1 : ℝ) ∂μ = L := by
    simpa [integral_const, smul_eq_mul] using
      (integral_comp_flatIccCoord (a := 0) (b := L) (fun _ ↦ (1 : ℝ)) continuousOn_const)
  have hmean0 : ∫ x, u x ∂μ = 0 := by simpa only [signedPower_two] using hmean
  have hmean_tend : Tendsto (fun k ↦ ∫ x, uSeq k x ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_abs_sub_le (μ := μ) (f := uSeq) (g := u) (b := fun _ ↦ (1 : ℝ))
      (fun k ↦ (huSeq k).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (by simpa only [signedPower_two] using hg.integrable_signedPower one_lt_two)
      (fun _ ↦ zero_le_one) (fun _ _ ↦ abs_nonneg _) (integrable_const _) hint_u
      (fun _ _ ↦ by rw [one_mul]) hconv_u
    rwa [hmean0] at h
  have hu_sq_tend : Tendsto (fun k ↦ ∫ x, |uSeq k x| ^ (2 : ℝ) ∂μ) atTop
      (𝓝 (∫ x, |u x| ^ (2 : ℝ) ∂μ)) :=
    tendsto_integral_sq_of_le_sub (fun _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)
      (fun k ↦ (hasWeakMGradientLp_of_contMDiff two_pos (huSeq k)).integrable_abs_rpow two_pos)
      (hg.integrable_abs_rpow two_pos) hint_u (fun _ _ ↦ abs_abs_sub_abs_le_abs_sub _ _) hconv_u
  have hg_sq_tend : Tendsto (fun k ↦ ∫ x, ‖mgradient (𝓡∂ 1) (uSeq k) x‖ ^ (2 : ℝ) ∂μ) atTop
      (𝓝 (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ)) :=
    tendsto_integral_sq_of_le_sub (fun _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
      (fun k ↦ (hasWeakMGradientLp_of_contMDiff two_pos (huSeq k)).integrable_norm_rpow two_pos)
      (hg.integrable_norm_rpow two_pos) hint_g (fun _ _ ↦ abs_norm_sub_norm_le _ _) hconv_g
  have hlhs_tend : Tendsto (fun k ↦ (Real.pi / L) ^ 2 *
      (∫ x, (uSeq k x - L⁻¹ * ∫ y, uSeq k y ∂μ) ^ 2 ∂μ)) atTop
      (𝓝 ((Real.pi / L) ^ 2 * ∫ x, |u x| ^ (2 : ℝ) ∂μ)) := by
    refine Tendsto.const_mul ((Real.pi / L) ^ 2) ?_
    have hexpand : ∀ k, (∫ x, (uSeq k x - L⁻¹ * ∫ y, uSeq k y ∂μ) ^ 2 ∂μ) =
        (∫ x, |uSeq k x| ^ (2 : ℝ) ∂μ) - L⁻¹ * (∫ y, uSeq k y ∂μ) ^ 2 := fun k ↦ by
      set mk := L⁻¹ * ∫ y, uSeq k y ∂μ
      have h1 : Integrable (fun x ↦ uSeq k x ^ 2) μ :=
        ((huSeq k).continuous.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable (fun x ↦ 2 * mk * uSeq k x) μ :=
        ((huSeq k).continuous.const_mul _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h12 : Integrable (fun x ↦ uSeq k x ^ 2 - 2 * mk * uSeq k x) μ := h1.sub h2
      rw [show (fun x ↦ (uSeq k x - mk) ^ 2) = fun x ↦ uSeq k x ^ 2 - 2 * mk * uSeq k x + mk ^ 2
          from funext fun _ ↦ by ring,
        integral_add h12 (integrable_const _), integral_sub h1 h2, integral_const_mul,
        show (∫ _ : M, mk ^ 2 ∂μ) = mk ^ 2 * L by
          simpa only [mul_one, hvol] using
            integral_const_mul (μ := μ) (mk ^ 2) (fun _ : M ↦ (1 : ℝ)),
        show (∫ x, uSeq k x ^ 2 ∂μ) = ∫ x, |uSeq k x| ^ (2 : ℝ) ∂μ from
          integral_congr_ae (Eventually.of_forall fun _ ↦ by
            dsimp only; rw [Real.rpow_two, sq_abs])]
      dsimp only [mk]; have hLne := hL.out.ne'; field_simp [hLne]; ring
    simp_rw [hexpand]
    simpa only [zero_pow two_ne_zero, mul_zero, sub_zero] using
      hu_sq_tend.sub ((hmean_tend.pow 2).const_mul L⁻¹)
  exact le_of_tendsto_of_tendsto hlhs_tend hg_sq_tend
    (Eventually.of_forall fun k ↦ neumann_wirtinger_flatIcc_contMDiff (huSeq k))

private lemma deriv_cos_mul (freq t : ℝ) :
    deriv (fun s ↦ Real.cos (freq * s)) t = -freq * Real.sin (freq * t) ∧
      deriv (deriv (fun s ↦ Real.cos (freq * s))) t = -(freq ^ 2) * Real.cos (freq * t) := by
  have hd1 : ∀ s, deriv (fun r ↦ Real.cos (freq * r)) s = -freq * Real.sin (freq * s) := fun s ↦ by
    rw [(show HasDerivAt (fun r ↦ Real.cos (freq * r)) (-Real.sin (freq * s) * freq) s by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_cos (freq * s)).comp s ((hasDerivAt_id s).const_mul freq)).deriv]; ring
  refine ⟨hd1 t, ?_⟩
  rw [show deriv (fun s ↦ Real.cos (freq * s)) = fun s ↦ -freq * Real.sin (freq * s) from
      funext hd1,
    (show HasDerivAt (fun s ↦ -freq * Real.sin (freq * s)) (-freq * (Real.cos (freq * t) * freq)) t
      by simpa only [Function.comp_def, mul_one] using
        ((Real.hasDerivAt_sin (freq * t)).comp t ((hasDerivAt_id t).const_mul freq)).const_mul
          (-freq)).deriv]
  ring

/-- For every `k > 0`, the cosine mode `x ↦ cos (k π x / L)` on `[0, L]` (`0 < L`) belongs to
`neumannZeroMeanCone`, forms a weak Neumann `2`-Laplace eigenpair with eigenvalue `(k π / L)^2`,
and has `2`-Rayleigh quotient `(k π / L)^2`. -/
theorem cos_mode_mem_neumannZeroMeanCone_and_eigenpair {L : ℝ} [hL : Fact (0 < L)]
    {k : ℕ} (hk : 0 < k) :
    let u : WithMetric (flatIccMetric 0 L) → ℝ :=
      fun x ↦ Real.cos ((k : ℝ) * Real.pi * flatIccCoord 0 L x / L)
    u ∈ neumannZeroMeanCone (M := WithMetric (flatIccMetric 0 L)) (𝓡∂ 1) 2 ∧
      IsWeakNeumannPLaplaceEigenpair (𝓡∂ 1) 2 (((k : ℝ) * Real.pi / L) ^ 2) u
        (mgradient (𝓡∂ 1) u) ∧
      pRayleighQuotientOf (𝓡∂ 1) 2 u (mgradient (𝓡∂ 1) u) = ((k : ℝ) * Real.pi / L) ^ 2 := by
  intro u
  let freq : ℝ := (k : ℝ) * Real.pi / L
  have hfreq_pos : 0 < freq := div_pos (mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos) hL.out
  let h : ℝ → ℝ := fun t ↦ Real.cos (freq * t)
  have hu_eq : u = h ∘ flatIccCoord 0 L := by
    ext x; simp only [u, h, freq, Function.comp_apply]; congr 1; ring
  have hh_smooth : ContDiff ℝ 2 h := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have heig : IsWeakNeumannPLaplaceEigenpair (𝓡∂ 1) 2 (freq ^ 2) u (mgradient (𝓡∂ 1) u) := by
    rw [hu_eq]
    refine isWeakNeumannPLaplaceEigenpair_two_of_ode hh_smooth
      (fun t _ ↦ (deriv_cos_mul freq t).2) (by rw [(deriv_cos_mul freq 0).1]; simp) ?_
    rw [(deriv_cos_mul freq L).1,
      show freq * L = (k : ℝ) * Real.pi from div_mul_cancel₀ _ hL.out.ne',
      Real.sin_nat_mul_pi, mul_zero]
  have hu_pos : 0 < ∫ x, |u x| ^ (2 : ℝ)
      ∂(TauCeti.riemannianVolume (𝓡∂ 1) (WithMetric (flatIccMetric 0 L))) :=
    integral_abs_rpow_pos_of_continuous two_pos
      (hu_eq ▸ hh_smooth.continuous.comp (contMDiff_flatIccCoord (k := 1)).continuous)
      (x₀ := WithMetric.toWithMetric (flatIccMetric 0 L) ⊥) (by simp [u])
  exact ⟨((isWeakNeumannPLaplaceEigenfunction_iff _ _ _ _).mpr ⟨_, heig⟩).mem_neumannZeroMeanCone
      one_lt_two (sq_pos_of_pos hfreq_pos).ne' hu_pos,
    heig, heig.pRayleighQuotientOf_eq one_lt_two hu_pos⟩

/-- **Exact first positive Neumann `2`-Laplace eigenvalue on `[0, L]` (under standard Lean
axioms)**: on the flat compact Riemannian interval `[0, L]` (`0 < L`),
`firstNeumannPLaplaceEigenvalue (𝓡∂ 1) 2 = (π / L) ^ 2`. -/
theorem firstNeumannPLaplaceEigenvalue_flatIcc_two (L : ℝ) [hL : Fact (0 < L)] :
    firstNeumannPLaplaceEigenvalue (M := WithMetric (flatIccMetric 0 L)) (𝓡∂ 1) 2 =
      (Real.pi / L) ^ 2 := by
  obtain ⟨hcone, heig, hray⟩ :=
    cos_mode_mem_neumannZeroMeanCone_and_eigenpair (L := L) (k := 1) one_pos
  simp only [Nat.cast_one, one_mul] at hcone heig hray
  refine le_antisymm (hray ▸ firstNeumannPLaplaceEigenvalue_le_pRayleighQuotientOf hcone
    ((isWeakNeumannPLaplaceEigenpair_iff _ _ _ _ _).mp heig).1) ?_
  rw [firstNeumannPLaplaceEigenvalue_def]
  refine le_csInf
    ⟨_, _, hcone, _, ((isWeakNeumannPLaplaceEigenpair_iff _ _ _ _ _).mp heig).1, rfl⟩ ?_
  rintro _ ⟨u, hu_cone, g, hg, rfl⟩
  obtain ⟨_, hpos, _, hmean⟩ := (mem_neumannZeroMeanCone_iff _ _ _).mp hu_cone
  rw [pRayleighQuotientOf_def, le_div_iff₀ hpos]; exact neumann_wirtinger_flatIcc_weak hg hmean

end FlatIntervalEigenvalue

end PaperLib.PDE

end
