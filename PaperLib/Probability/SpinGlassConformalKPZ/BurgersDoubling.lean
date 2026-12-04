/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SpinGlassConformalKPZ.KPZSpaces

import PaperLib.Probability.SpinGlassConformalKPZ.BurgersTrace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Kruzhkov Doubling of Variables for 1D Inviscid Burgers

This module proves almost-everywhere uniqueness of bounded Kruzhkov entropy weak solutions of
$\partial_t \rho + \partial_u(\rho(1 - \rho)) = 0$ on $(0, \infty) \times \mathbb{R}$ with
prescribed measurable initial datum $\rho_0 : \mathbb{R} \to [0, 1]$.

## Main results

- `ProbabilityTheory.kruzhkov_doubled_ineq`: Kruzhkov's doubled-variable entropy inequality
  for any two entropy solutions with the same initial datum.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Kruzhkov Doubling of Variables -/

section DoublingOfVariables

lemma contDiff_partial_fst {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) =
      fun p ↦ (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) (fderiv ℝ φ p) := funext fun p ↦ by
    have hd := (hφ.differentiable (by simp) p).hasFDerivAt
    have h1 := (hasDerivAt_id p.1).hasFDerivAt.prodMk (hasDerivAt_const p.1 p.2).hasFDerivAt
    have h2 : HasDerivAt (fun s ↦ φ (s, p.2)) (fderiv ℝ φ p (1, 0)) p.1 := by
      simpa [Function.comp_def] using (hd.comp p.1 h1).hasDerivAt
    exact h2.deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hφ.fderiv_right (by simp))

lemma contDiff_partial_snd {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ deriv (fun v ↦ φ (p.1, v)) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun v ↦ φ (p.1, v)) p.2) =
      fun p ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) (fderiv ℝ φ p) := funext fun p ↦ by
    have hd := (hφ.differentiable (by simp) p).hasFDerivAt
    have h1 := (hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk (hasDerivAt_id p.2).hasFDerivAt
    have h2 : HasDerivAt (fun v ↦ φ (p.1, v)) (fderiv ℝ φ p (0, 1)) p.2 := by
      simpa [Function.comp_def] using (hd.comp p.2 h1).hasDerivAt
    exact h2.deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hφ.fderiv_right (by simp))

private lemma kruzhkov_box_zero_init {ρ₀ : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
    (hsol : IsKruzhkovEntropySolution ρ₀ ρ) {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1)
    {a b R : ℝ} (ha : 0 < a) (_hR : 0 < R)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψ_nn : ∀ p, 0 ≤ ψ p)
    (hsupp : ∀ p : ℝ × ℝ, p ∉ Icc a b ×ˢ Icc (-R) R → ψ p = 0) :
    0 ≤ ∫ p in Ioc (0 : ℝ) (b + 1) ×ˢ Icc (-(R + 1)) (R + 1),
      (|ρ p.1 p.2 - k| * deriv (fun s ↦ ψ (s, p.2)) p.1 +
        kruzhkovEntropyFlux k (ρ p.1 p.2) * deriv (fun v ↦ ψ (p.1, v)) p.2) := by
  set Q : Set (ℝ × ℝ) := Ioc (0 : ℝ) (b + 1) ×ˢ Icc (-(R + 1)) (R + 1)
  have hQ_meas : MeasurableSet Q := measurableSet_Ioc.prod measurableSet_Icc
  have hQ_fin : (volume : Measure (ℝ × ℝ)) Q < ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Icc_lt_top
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
      fun p hp ↦ by by_contra hnot; exact hp (hsupp p hnot)
  have hineq := kruzhkov_ineq_swap hsol hk hψ hψ_cs hψ_nn
  have ht0 : (∫ u : ℝ, |ρ₀ u - k| * ψ (0, u)) = 0 := by
    have : (fun u : ℝ ↦ |ρ₀ u - k| * ψ (0, u)) = fun _ ↦ 0 := funext fun u ↦ by
      rw [hsupp (0, u) (fun h ↦ by linarith [h.1.1]), mul_zero]
    rw [this, integral_zero]
  rw [ht0, add_zero] at hineq
  have hout_d : ∀ p : ℝ × ℝ, 0 < p.1 → p ∉ Q →
      deriv (fun s ↦ ψ (s, p.2)) p.1 = 0 ∧ deriv (fun v ↦ ψ (p.1, v)) p.2 = 0 := fun p hp0 hpQ ↦ by
    have hor : b + 1 < p.1 ∨ R + 1 < |p.2| := by
      by_contra hnot; push Not at hnot; exact hpQ ⟨⟨hp0, hnot.1⟩, abs_le.mp hnot.2⟩
    rcases hor with h1 | h2
    · constructor
      · have hev : (fun s ↦ ψ (s, p.2)) =ᶠ[nhds p.1] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Metric.ball_mem_nhds p.1 zero_lt_one] with s hs
          have hs' : |s - p.1| < 1 := by simpa [Real.dist_eq] using hs
          exact hsupp (s, p.2) fun h ↦ by linarith [(abs_lt.mp hs').1, h.1.2]
        rw [hev.deriv_eq, deriv_const]
      · have heq : (fun v ↦ ψ (p.1, v)) = fun _ ↦ (0 : ℝ) := funext fun v ↦
          hsupp (p.1, v) fun h ↦ by linarith [h.1.2]
        rw [heq, deriv_const]
    · constructor
      · have heq : (fun s ↦ ψ (s, p.2)) = fun _ ↦ (0 : ℝ) := funext fun s ↦
          hsupp (s, p.2) fun h ↦ by linarith [abs_le.mpr h.2]
        rw [heq, deriv_const]
      · have hev : (fun v ↦ ψ (p.1, v)) =ᶠ[nhds p.2] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Metric.ball_mem_nhds p.2 zero_lt_one] with v hv
          have hv' : |v - p.2| < 1 := by simpa [Real.dist_eq] using hv
          have htri : |p.2| ≤ |v| + |v - p.2| := by
            have := abs_add_le v (p.2 - v)
            rw [add_sub_cancel, abs_sub_comm] at this; exact this
          exact hsupp (p.1, v) fun h ↦ by linarith [abs_le.mpr h.2]
        rw [hev.deriv_eq, deriv_const]
  have hψt_c := (contDiff_partial_fst hψ).continuous
  have hψu_c := (contDiff_partial_snd hψ).continuous
  have hK_comp : IsCompact (Icc (0 : ℝ) (b + 1) ×ˢ Icc (-(R + 1)) (R + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M1, hM1⟩ := hK_comp.exists_bound_of_continuousOn hψt_c.continuousOn
  obtain ⟨M2, hM2⟩ := hK_comp.exists_bound_of_continuousOn hψu_c.continuousOn
  have hInt1_Q : IntegrableOn (fun p : ℝ × ℝ ↦ |ρ p.1 p.2 - k| * deriv (fun s ↦ ψ (s, p.2)) p.1)
      Q volume := by
    refine (integrableOn_const (C := max M1 0) (hs := hQ_fin.ne)).mono'
      ((continuous_abs.measurable.comp (hsol.2.2.1.sub measurable_const)).mul
        hψt_c.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hQ_meas] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    have hrm := hsol.2.2.2.1 p.1 p.2 hp.1.1.le
    have h1 : |ρ p.1 p.2 - k| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hrm.1, hk.2], by linarith [hrm.2, hk.1]⟩
    have h2' := hM1 p ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2⟩
    rw [Real.norm_eq_abs] at h2'
    have h2 : |deriv (fun s ↦ ψ (s, p.2)) p.1| ≤ max M1 0 := h2'.trans (le_max_left _ _)
    nlinarith [abs_nonneg (deriv (fun s ↦ ψ (s, p.2)) p.1)]
  have hInt2_Q : IntegrableOn (fun p : ℝ × ℝ ↦
      kruzhkovEntropyFlux k (ρ p.1 p.2) * deriv (fun v ↦ ψ (p.1, v)) p.2) Q volume := by
    refine (integrableOn_const (C := max M2 0) (hs := hQ_fin.ne)).mono' ?_ ?_
    · have hqm : Measurable (fun p : ℝ × ℝ ↦ kruzhkovEntropyFlux k (ρ p.1 p.2)) := by
        have : (fun p : ℝ × ℝ ↦ kruzhkovEntropyFlux k (ρ p.1 p.2)) =
            fun p ↦ if k ≤ ρ p.1 p.2 then tasepFlux (ρ p.1 p.2) - tasepFlux k
              else tasepFlux k - tasepFlux (ρ p.1 p.2) :=
          funext fun p ↦ kruzhkovEntropyFlux_def k (ρ p.1 p.2)
        rw [this]
        have hf : Measurable (fun p : ℝ × ℝ ↦ tasepFlux (ρ p.1 p.2)) :=
          hsol.2.2.1.mul (measurable_const.sub hsol.2.2.1)
        exact Measurable.ite (measurableSet_le measurable_const hsol.2.2.1)
          (hf.sub measurable_const) (measurable_const.sub hf)
      exact (hqm.mul hψu_c.measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hQ_meas] with p hp
      rw [Real.norm_eq_abs, abs_mul]
      have hrm := hsol.2.2.2.1 p.1 p.2 hp.1.1.le
      have h1 : |kruzhkovEntropyFlux k (ρ p.1 p.2)| ≤ 1 :=
        (abs_kruzhkovEntropyFlux_le hk hrm).trans
          (abs_le.mpr ⟨by linarith [hrm.1, hk.2], by linarith [hrm.2, hk.1]⟩)
      have h2' := hM2 p ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2⟩
      rw [Real.norm_eq_abs] at h2'
      have h2 : |deriv (fun v ↦ ψ (p.1, v)) p.2| ≤ max M2 0 := h2'.trans (le_max_left _ _)
      nlinarith [abs_nonneg (deriv (fun v ↦ ψ (p.1, v)) p.2)]
  have hQ_sub : Q ⊆ Ioi (0 : ℝ) ×ˢ univ := fun p hp ↦ ⟨hp.1.1, trivial⟩
  have hmeas : ((volume.restrict (Ioi (0 : ℝ))).prod volume : Measure (ℝ × ℝ)) =
      (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ univ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hInt1_half : Integrable (fun p : ℝ × ℝ ↦ |ρ p.1 p.2 - k| * deriv (fun s ↦ ψ (s, p.2)) p.1)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [hmeas]
    have hsdiff : IntegrableOn (fun p : ℝ × ℝ ↦ |ρ p.1 p.2 - k| * deriv (fun s ↦ ψ (s, p.2)) p.1)
        ((Ioi (0 : ℝ) ×ˢ univ) \ Q) volume :=
      (integrableOn_zero (μ := volume)).congr_fun
        (fun p hp ↦ by rw [(hout_d p hp.1.1 hp.2).1, mul_zero])
        ((measurableSet_Ioi.prod MeasurableSet.univ).diff hQ_meas)
    have hu := hInt1_Q.union hsdiff
    rw [union_sdiff_cancel hQ_sub] at hu
    exact hu
  have hInt2_half : Integrable (fun p : ℝ × ℝ ↦
      kruzhkovEntropyFlux k (ρ p.1 p.2) * deriv (fun v ↦ ψ (p.1, v)) p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [hmeas]
    have hsdiff : IntegrableOn (fun p : ℝ × ℝ ↦
        kruzhkovEntropyFlux k (ρ p.1 p.2) * deriv (fun v ↦ ψ (p.1, v)) p.2)
        ((Ioi (0 : ℝ) ×ˢ univ) \ Q) volume :=
      (integrableOn_zero (μ := volume)).congr_fun
        (fun p hp ↦ by rw [(hout_d p hp.1.1 hp.2).2, mul_zero])
        ((measurableSet_Ioi.prod MeasurableSet.univ).diff hQ_meas)
    have hu := hInt2_Q.union hsdiff
    rw [union_sdiff_cancel hQ_sub] at hu
    exact hu
  have heq1 : (∫ t in Ioi (0 : ℝ), ∫ u : ℝ, |ρ t u - k| * deriv (fun s ↦ ψ (s, u)) t) =
      ∫ p in Q, |ρ p.1 p.2 - k| * deriv (fun s ↦ ψ (s, p.2)) p.1 := by
    rw [← MeasureTheory.integral_prod _ hInt1_half, hmeas]
    exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_Ioi.prod MeasurableSet.univ).nullMeasurableSet hQ_sub
      (ae_of_all _ fun p hp ↦ by rw [(hout_d p hp.1.1 hp.2).1, mul_zero])
  have heq2 : (∫ t in Ioi (0 : ℝ), ∫ u : ℝ,
      kruzhkovEntropyFlux k (ρ t u) * deriv (fun v ↦ ψ (t, v)) u) =
      ∫ p in Q, kruzhkovEntropyFlux k (ρ p.1 p.2) * deriv (fun v ↦ ψ (p.1, v)) p.2 := by
    rw [← MeasureTheory.integral_prod _ hInt2_half, hmeas]
    exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_Ioi.prod MeasurableSet.univ).nullMeasurableSet hQ_sub
      (ae_of_all _ fun p hp ↦ by rw [(hout_d p hp.1.1 hp.2).2, mul_zero])
  rw [heq1, heq2, ← integral_add hInt1_Q hInt2_Q] at hineq
  exact hineq

private lemma kruzhkov_doubled_mollified {ρ₀ : ℝ → ℝ} {ρ₁ ρ₂ : ℝ → ℝ → ℝ}
    (h₁ : IsKruzhkovEntropySolution ρ₀ ρ₁) (h₂ : IsKruzhkovEntropySolution ρ₀ ρ₂)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) (hΦ_nn : ∀ p, 0 ≤ Φ p)
    {t₁ B : ℝ} (ht₁ : 0 < t₁) (hB_pos : 0 < B) (h1_lt : 1 < B)
    (hΦ_t₁ : ∀ t u : ℝ, t ≤ t₁ → Φ (t, u) = 0)
    (hΦ_out : ∀ p : ℝ × ℝ, B ≤ |p.1| ∨ B ≤ |p.2| → Φ p = 0)
    {δ : ℝ} (hδ : 0 < δ) (hδ_lt : δ < min t₁ 1) :
    0 ≤ ∫ p in Ioc (0 : ℝ) (3 * B / 2 + 1) ×ˢ Icc (-(3 * B / 2 + 1)) (3 * B / 2 + 1),
      ∫ q in Ioc (0 : ℝ) (3 * B / 2 + 1) ×ˢ Icc (-(3 * B / 2 + 1)) (3 * B / 2 + 1),
        (|ρ₁ p.1 p.2 - ρ₂ q.1 q.2| *
            deriv (fun s ↦ Φ (s, (p.2 + q.2) / 2)) ((p.1 + q.1) / 2) +
          kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) *
            deriv (fun v ↦ Φ ((p.1 + q.1) / 2, v)) ((p.2 + q.2) / 2)) *
        (mol δ (p.1 - q.1) * mol δ (p.2 - q.2)) := by
  let Φt : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ Φ (s, p.2)) p.1
  let Φu : ℝ × ℝ → ℝ := fun p ↦ deriv (fun v ↦ Φ (p.1, v)) p.2
  set Q : Set (ℝ × ℝ) := Ioc (0 : ℝ) (3 * B / 2 + 1) ×ˢ Icc (-(3 * B / 2 + 1)) (3 * B / 2 + 1)
  set K₀ : Set (ℝ × ℝ) := Icc (t₁ / 2) (3 * B / 2) ×ˢ Icc (-(3 * B / 2)) (3 * B / 2)
  have hQ_meas : MeasurableSet Q := measurableSet_Ioc.prod measurableSet_Icc
  have hQ_fin : (volume : Measure (ℝ × ℝ)) Q < ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Icc_lt_top
  have hδ_t₁ : δ < t₁ := hδ_lt.trans_le (min_le_left _ _)
  have hδ_1 : δ < 1 := hδ_lt.trans_le (min_le_right _ _)
  let Ψ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun p q ↦
    Φ ((p.1 + q.1) / 2, (p.2 + q.2) / 2) * (mol δ (p.1 - q.1) * mol δ (p.2 - q.2))
  have hΨ_sym : ∀ p q, Ψ p q = Ψ q p := fun p q ↦ by
    dsimp only [Ψ]
    have h1 : p.1 - q.1 = -(q.1 - p.1) := by ring
    have h2 : p.2 - q.2 = -(q.2 - p.2) := by ring
    rw [h1, h2, mol_even, mol_even, add_comm p.1 q.1, add_comm p.2 q.2]
  have hΨ_supp_fst : ∀ q p : ℝ × ℝ, p ∉ K₀ → Ψ p q = 0 := fun q p hp ↦ by
    dsimp only [Ψ]
    by_cases h1 : δ / 2 ≤ |p.1 - q.1|
    · rw [mol_eq_zero_of_abs hδ h1, zero_mul, mul_zero]
    · by_cases h2 : δ / 2 ≤ |p.2 - q.2|
      · rw [mol_eq_zero_of_abs hδ h2, mul_zero, mul_zero]
      · have h1' := abs_lt.mp (not_le.mp h1)
        have h2' := abs_lt.mp (not_le.mp h2)
        by_cases hlt : p.1 < t₁ / 2
        · rw [hΦ_t₁ _ _ (by linarith), zero_mul]
        · have hor : 3 * B / 2 < p.1 ∨ 3 * B / 2 < |p.2| := by
            by_contra hnot; push Not at hnot
            exact hp ⟨⟨not_lt.mp hlt, hnot.1⟩, abs_le.mp hnot.2⟩
          rcases hor with ha | ha
          · have hge : B ≤ |(p.1 + q.1) / 2| :=
              (by linarith : B ≤ (p.1 + q.1) / 2).trans (le_abs_self _)
            rw [hΦ_out _ (Or.inl hge), zero_mul]
          · have htri : |p.2| ≤ |(p.2 + q.2) / 2| + |(p.2 - q.2) / 2| := by
              have := abs_add_le ((p.2 + q.2) / 2) ((p.2 - q.2) / 2)
              have heq : (p.2 + q.2) / 2 + (p.2 - q.2) / 2 = p.2 := by ring
              rwa [heq] at this
            rw [abs_div (p.2 - q.2), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
            have hge : B ≤ |(p.2 + q.2) / 2| := by linarith [not_le.mp h2, hδ_1, h1_lt]
            rw [hΦ_out _ (Or.inr hge), zero_mul]
  have hΨ_cd_fst : ∀ q : ℝ × ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ Ψ p q) := fun q ↦
    (hΦ.comp (((contDiff_fst.add contDiff_const).div_const 2).prodMk
      ((contDiff_snd.add contDiff_const).div_const 2))).mul
      (((contDiff_mol δ).comp (contDiff_fst.sub contDiff_const)).mul
        ((contDiff_mol δ).comp (contDiff_snd.sub contDiff_const)))
  have hΨ_nn : ∀ p q, 0 ≤ Ψ p q := fun p q ↦
    mul_nonneg (hΦ_nn _) (mul_nonneg (mol_nonneg hδ _) (mol_nonneg hδ _))
  have hineq1 : ∀ q ∈ Q,
      0 ≤ ∫ p in Q, (|ρ₁ p.1 p.2 - ρ₂ q.1 q.2| * deriv (fun s ↦ Ψ (s, p.2) q) p.1 +
        kruzhkovEntropyFlux (ρ₂ q.1 q.2) (ρ₁ p.1 p.2) * deriv (fun v ↦ Ψ (p.1, v) q) p.2) :=
    fun q hq ↦ kruzhkov_box_zero_init h₁ (h₂.2.2.2.1 q.1 q.2 hq.1.1.le)
      (by positivity : 0 < t₁ / 2) (by positivity : 0 < 3 * B / 2)
      (hΨ_cd_fst q) (fun p ↦ hΨ_nn p q) (hΨ_supp_fst q)
  have hineq2 : ∀ p ∈ Q,
      0 ≤ ∫ q in Q, (|ρ₂ q.1 q.2 - ρ₁ p.1 p.2| * deriv (fun s ↦ Ψ p (s, q.2)) q.1 +
        kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) * deriv (fun v ↦ Ψ p (q.1, v)) q.2) :=
    fun p hp ↦ by
      have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q ↦ Ψ p q) := by
        have : (fun q ↦ Ψ p q) = fun q ↦ Ψ q p := funext fun q ↦ hΨ_sym p q
        rw [this]; exact hΨ_cd_fst p
      exact kruzhkov_box_zero_init h₂ (h₁.2.2.2.1 p.1 p.2 hp.1.1.le)
        (by positivity : 0 < t₁ / 2) (by positivity : 0 < 3 * B / 2)
        hcd (fun q ↦ hΨ_nn p q) (fun q hq ↦ by rw [hΨ_sym]; exact hΨ_supp_fst p q hq)
  -- Exact derivative identities for Ψ
  have hd_t : ∀ p q : ℝ × ℝ,
      deriv (fun s ↦ Ψ (s, p.2) q) p.1 + deriv (fun s ↦ Ψ p (s, q.2)) q.1 =
      Φt ((p.1 + q.1) / 2, (p.2 + q.2) / 2) * (mol δ (p.1 - q.1) * mol δ (p.2 - q.2)) :=
    fun p q ↦ by
      have hΦa : HasDerivAt (fun x ↦ Φ (x, (p.2 + q.2) / 2))
          (Φt ((p.1 + q.1) / 2, (p.2 + q.2) / 2)) ((p.1 + q.1) / 2) :=
        ((hΦ.differentiable (by simp)).comp
          (differentiable_id.prodMk (differentiable_const _)) ((p.1 + q.1) / 2)).hasDerivAt
      have hΦ1 : HasDerivAt (fun s ↦ Φ ((s + q.1) / 2, (p.2 + q.2) / 2))
          ((1 / 2) * Φt ((p.1 + q.1) / 2, (p.2 + q.2) / 2)) p.1 := by
        simpa [Function.comp_def, mul_comm] using
          hΦa.comp p.1 (((hasDerivAt_id p.1).add_const q.1).div_const 2)
      have hΦ2 : HasDerivAt (fun s ↦ Φ ((p.1 + s) / 2, (p.2 + q.2) / 2))
          ((1 / 2) * Φt ((p.1 + q.1) / 2, (p.2 + q.2) / 2)) q.1 := by
        simpa [Function.comp_def, mul_comm] using
          hΦa.comp q.1 (((hasDerivAt_id q.1).const_add p.1).div_const 2)
      have hma := ((contDiff_mol δ).differentiable (by simp) (p.1 - q.1)).hasDerivAt
      have hm1 : HasDerivAt (fun s ↦ mol δ (s - q.1)) (deriv (mol δ) (p.1 - q.1)) p.1 := by
        simpa [Function.comp_def] using hma.comp p.1 ((hasDerivAt_id p.1).sub_const q.1)
      have hm2 : HasDerivAt (fun s ↦ mol δ (p.1 - s)) (-deriv (mol δ) (p.1 - q.1)) q.1 := by
        simpa [Function.comp_def] using hma.comp q.1 ((hasDerivAt_id q.1).const_sub p.1)
      have hΨ1 : HasDerivAt (fun s ↦ Ψ (s, p.2) q)
          (((1 / 2) * Φt ((p.1 + q.1) / 2, (p.2 + q.2) / 2) * mol δ (p.1 - q.1) +
            Φ ((p.1 + q.1) / 2, (p.2 + q.2) / 2) * deriv (mol δ) (p.1 - q.1)) *
            mol δ (p.2 - q.2)) p.1 := by
        simpa [Ψ, mul_assoc] using (hΦ1.mul hm1).mul_const (mol δ (p.2 - q.2))
      have hΨ2 : HasDerivAt (fun s ↦ Ψ p (s, q.2))
          (((1 / 2) * Φt ((p.1 + q.1) / 2, (p.2 + q.2) / 2) * mol δ (p.1 - q.1) +
            Φ ((p.1 + q.1) / 2, (p.2 + q.2) / 2) * (-deriv (mol δ) (p.1 - q.1))) *
            mol δ (p.2 - q.2)) q.1 := by
        simpa [Ψ, mul_assoc] using (hΦ2.mul hm2).mul_const (mol δ (p.2 - q.2))
      rw [hΨ1.deriv, hΨ2.deriv]; ring
  have hd_u : ∀ p q : ℝ × ℝ,
      deriv (fun v ↦ Ψ (p.1, v) q) p.2 + deriv (fun v ↦ Ψ p (q.1, v)) q.2 =
      Φu ((p.1 + q.1) / 2, (p.2 + q.2) / 2) * (mol δ (p.1 - q.1) * mol δ (p.2 - q.2)) :=
    fun p q ↦ by
      have hΦa : HasDerivAt (fun x ↦ Φ ((p.1 + q.1) / 2, x))
          (Φu ((p.1 + q.1) / 2, (p.2 + q.2) / 2)) ((p.2 + q.2) / 2) :=
        ((hΦ.differentiable (by simp)).comp
          ((differentiable_const _).prodMk differentiable_id) ((p.2 + q.2) / 2)).hasDerivAt
      have hΦ1 : HasDerivAt (fun v ↦ Φ ((p.1 + q.1) / 2, (v + q.2) / 2))
          ((1 / 2) * Φu ((p.1 + q.1) / 2, (p.2 + q.2) / 2)) p.2 := by
        simpa [Function.comp_def, mul_comm] using
          hΦa.comp p.2 (((hasDerivAt_id p.2).add_const q.2).div_const 2)
      have hΦ2 : HasDerivAt (fun v ↦ Φ ((p.1 + q.1) / 2, (p.2 + v) / 2))
          ((1 / 2) * Φu ((p.1 + q.1) / 2, (p.2 + q.2) / 2)) q.2 := by
        simpa [Function.comp_def, mul_comm] using
          hΦa.comp q.2 (((hasDerivAt_id q.2).const_add p.2).div_const 2)
      have hma := ((contDiff_mol δ).differentiable (by simp) (p.2 - q.2)).hasDerivAt
      have hm1 : HasDerivAt (fun v ↦ mol δ (v - q.2)) (deriv (mol δ) (p.2 - q.2)) p.2 := by
        simpa [Function.comp_def] using hma.comp p.2 ((hasDerivAt_id p.2).sub_const q.2)
      have hm2 : HasDerivAt (fun v ↦ mol δ (p.2 - v)) (-deriv (mol δ) (p.2 - q.2)) q.2 := by
        simpa [Function.comp_def] using hma.comp q.2 ((hasDerivAt_id q.2).const_sub p.2)
      have hΨ1 : HasDerivAt (fun v ↦ Ψ (p.1, v) q)
          (mol δ (p.1 - q.1) *
            ((1 / 2) * Φu ((p.1 + q.1) / 2, (p.2 + q.2) / 2) * mol δ (p.2 - q.2) +
              Φ ((p.1 + q.1) / 2, (p.2 + q.2) / 2) * deriv (mol δ) (p.2 - q.2))) p.2 := by
        have h := (hΦ1.mul hm1).const_mul (mol δ (p.1 - q.1))
        simp only [Pi.mul_apply] at h
        have heq : (fun v ↦ mol δ (p.1 - q.1) *
            (Φ ((p.1 + q.1) / 2, (v + q.2) / 2) * mol δ (v - q.2))) =
            fun v ↦ Ψ (p.1, v) q := funext fun v ↦ by dsimp only [Ψ]; ring
        rwa [heq] at h
      have hΨ2 : HasDerivAt (fun v ↦ Ψ p (q.1, v))
          (mol δ (p.1 - q.1) *
            ((1 / 2) * Φu ((p.1 + q.1) / 2, (p.2 + q.2) / 2) * mol δ (p.2 - q.2) +
              Φ ((p.1 + q.1) / 2, (p.2 + q.2) / 2) * (-deriv (mol δ) (p.2 - q.2)))) q.2 := by
        have h := (hΦ2.mul hm2).const_mul (mol δ (p.1 - q.1))
        simp only [Pi.mul_apply] at h
        have heq : (fun v ↦ mol δ (p.1 - q.1) *
            (Φ ((p.1 + q.1) / 2, (p.2 + v) / 2) * mol δ (p.2 - v))) =
            fun v ↦ Ψ p (q.1, v) := funext fun v ↦ by dsimp only [Ψ]; ring
        rwa [heq] at h
      rw [hΨ1.deriv, hΨ2.deriv]; ring
  -- Integrability on Q × Q for Fubini swap
  have hΨ_all_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
    Ψ pq.1 pq.2) :=
    (hΦ.comp ((((contDiff_fst.comp contDiff_fst).add (contDiff_fst.comp contDiff_snd)).div_const
      2).prodMk
      (((contDiff_snd.comp contDiff_fst).add (contDiff_snd.comp contDiff_snd)).div_const 2))).mul
      (((contDiff_mol δ).comp ((contDiff_fst.comp contDiff_fst).sub (contDiff_fst.comp
        contDiff_snd))).mul
        ((contDiff_mol δ).comp ((contDiff_snd.comp contDiff_fst).sub (contDiff_snd.comp
          contDiff_snd))))
  have hΨd_c :
      Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ deriv (fun s ↦ Ψ (s, pq.1.2) pq.2) pq.1.1) ∧
      Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ deriv (fun v ↦ Ψ (pq.1.1, v) pq.2) pq.1.2) ∧
      Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ deriv (fun s ↦ Ψ pq.1 (s, pq.2.2)) pq.2.1) ∧
      Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ deriv (fun v ↦ Ψ pq.1 (pq.2.1, v)) pq.2.2) := by
    have hfd := (hΨ_all_cd.fderiv_right (m := 0) (by simp)).continuous
    have hcomp : ∀ (v : (ℝ × ℝ) × (ℝ × ℝ)),
        Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ fderiv ℝ (fun x ↦ Ψ x.1 x.2) pq v) := fun v ↦
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp hfd
    have h1 : (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ deriv (fun s ↦ Ψ (s, pq.1.2) pq.2) pq.1.1) =
        fun pq ↦ fderiv ℝ (fun x ↦ Ψ x.1 x.2) pq ((1, 0), (0, 0)) := funext fun pq ↦ by
      have hd := (hΨ_all_cd.differentiable (by simp) pq).hasFDerivAt
      have hc := ((hasDerivAt_id pq.1.1).hasFDerivAt.prodMk
        (hasDerivAt_const pq.1.1 pq.1.2).hasFDerivAt).prodMk
        (hasDerivAt_const pq.1.1 pq.2).hasFDerivAt
      have h : HasDerivAt (fun s ↦ Ψ (s, pq.1.2) pq.2)
          (fderiv ℝ (fun x ↦ Ψ x.1 x.2) pq ((1, 0), (0, 0))) pq.1.1 := by
        simpa [Function.comp_def, Prod.mk_zero_zero] using (hd.comp pq.1.1 hc).hasDerivAt
      exact h.deriv
    have h2 : (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ deriv (fun v ↦ Ψ (pq.1.1, v) pq.2) pq.1.2) =
        fun pq ↦ fderiv ℝ (fun x ↦ Ψ x.1 x.2) pq ((0, 1), (0, 0)) := funext fun pq ↦ by
      have hd := (hΨ_all_cd.differentiable (by simp) pq).hasFDerivAt
      have hc := ((hasDerivAt_const pq.1.2 pq.1.1).hasFDerivAt.prodMk
        (hasDerivAt_id pq.1.2).hasFDerivAt).prodMk
        (hasDerivAt_const pq.1.2 pq.2).hasFDerivAt
      have h : HasDerivAt (fun v ↦ Ψ (pq.1.1, v) pq.2)
          (fderiv ℝ (fun x ↦ Ψ x.1 x.2) pq ((0, 1), (0, 0))) pq.1.2 := by
        simpa [Function.comp_def, Prod.mk_zero_zero] using (hd.comp pq.1.2 hc).hasDerivAt
      exact h.deriv
    have h3 : (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ deriv (fun s ↦ Ψ pq.1 (s, pq.2.2)) pq.2.1) =
        fun pq ↦ fderiv ℝ (fun x ↦ Ψ x.1 x.2) pq ((0, 0), (1, 0)) := funext fun pq ↦ by
      have hd := (hΨ_all_cd.differentiable (by simp) pq).hasFDerivAt
      have hc := (hasDerivAt_const pq.2.1 pq.1).hasFDerivAt.prodMk
        ((hasDerivAt_id pq.2.1).hasFDerivAt.prodMk
          (hasDerivAt_const pq.2.1 pq.2.2).hasFDerivAt)
      have h : HasDerivAt (fun s ↦ Ψ pq.1 (s, pq.2.2))
          (fderiv ℝ (fun x ↦ Ψ x.1 x.2) pq ((0, 0), (1, 0))) pq.2.1 := by
        simpa [Function.comp_def, Prod.mk_zero_zero] using (hd.comp pq.2.1 hc).hasDerivAt
      exact h.deriv
    have h4 : (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ deriv (fun v ↦ Ψ pq.1 (pq.2.1, v)) pq.2.2) =
        fun pq ↦ fderiv ℝ (fun x ↦ Ψ x.1 x.2) pq ((0, 0), (0, 1)) := funext fun pq ↦ by
      have hd := (hΨ_all_cd.differentiable (by simp) pq).hasFDerivAt
      have hc := (hasDerivAt_const pq.2.2 pq.1).hasFDerivAt.prodMk
        ((hasDerivAt_const pq.2.2 pq.2.1).hasFDerivAt.prodMk
          (hasDerivAt_id pq.2.2).hasFDerivAt)
      have h : HasDerivAt (fun v ↦ Ψ pq.1 (pq.2.1, v))
          (fderiv ℝ (fun x ↦ Ψ x.1 x.2) pq ((0, 0), (0, 1))) pq.2.2 := by
        simpa [Function.comp_def, Prod.mk_zero_zero] using (hd.comp pq.2.2 hc).hasDerivAt
      exact h.deriv
    rw [h1, h2, h3, h4]
    exact ⟨hcomp _, hcomp _, hcomp _, hcomp _⟩
  have hQQ_fin : ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))) (Q ×ˢ Q) < ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top hQ_fin hQ_fin
  have hK_bar : IsCompact ((Icc (0 : ℝ) (3 * B / 2 + 1) ×ˢ Icc (-(3 * B / 2 + 1)) (3 * B / 2 +
    1)) ×ˢ
      (Icc (0 : ℝ) (3 * B / 2 + 1) ×ˢ Icc (-(3 * B / 2 + 1)) (3 * B / 2 + 1))) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C1, hC1⟩ := hK_bar.exists_bound_of_continuousOn hΨd_c.1.continuousOn
  obtain ⟨C2, hC2⟩ := hK_bar.exists_bound_of_continuousOn hΨd_c.2.1.continuousOn
  obtain ⟨C3, hC3⟩ := hK_bar.exists_bound_of_continuousOn hΨd_c.2.2.1.continuousOn
  obtain ⟨C4, hC4⟩ := hK_bar.exists_bound_of_continuousOn hΨd_c.2.2.2.continuousOn
  have hqm : Measurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
      kruzhkovEntropyFlux (ρ₁ pq.1.1 pq.1.2) (ρ₂ pq.2.1 pq.2.2)) := by
    have : (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
        kruzhkovEntropyFlux (ρ₁ pq.1.1 pq.1.2) (ρ₂ pq.2.1 pq.2.2)) =
        fun pq ↦ if ρ₁ pq.1.1 pq.1.2 ≤ ρ₂ pq.2.1 pq.2.2 then
          tasepFlux (ρ₂ pq.2.1 pq.2.2) - tasepFlux (ρ₁ pq.1.1 pq.1.2)
        else tasepFlux (ρ₁ pq.1.1 pq.1.2) - tasepFlux (ρ₂ pq.2.1 pq.2.2) :=
      funext fun pq ↦ kruzhkovEntropyFlux_def _ _
    rw [this]
    have hm1 : Measurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ ρ₁ pq.1.1 pq.1.2) :=
      h₁.2.2.1.comp measurable_fst
    have hm2 : Measurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ ρ₂ pq.2.1 pq.2.2) :=
      h₂.2.2.1.comp measurable_snd
    have hf1 : Measurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ tasepFlux (ρ₁ pq.1.1 pq.1.2)) :=
      hm1.mul (measurable_const.sub hm1)
    have hf2 : Measurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ tasepFlux (ρ₂ pq.2.1 pq.2.2)) :=
      hm2.mul (measurable_const.sub hm2)
    exact Measurable.ite (measurableSet_le hm1 hm2) (hf2.sub hf1) (hf1.sub hf2)
  have hIntF1 : Integrable (Function.uncurry fun p q : ℝ × ℝ ↦
      |ρ₁ p.1 p.2 - ρ₂ q.1 q.2| * deriv (fun s ↦ Ψ (s, p.2) q) p.1 +
        kruzhkovEntropyFlux (ρ₂ q.1 q.2) (ρ₁ p.1 p.2) *
          deriv (fun v ↦ Ψ (p.1, v) q) p.2)
      ((volume.restrict Q).prod (volume.restrict Q)) := by
    have hqm' : Measurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
        kruzhkovEntropyFlux (ρ₂ pq.2.1 pq.2.2) (ρ₁ pq.1.1 pq.1.2)) := by
      simpa only [kruzhkovEntropyFlux_symm] using hqm
    rw [Measure.prod_restrict]
    refine (integrableOn_const (C := max C1 0 + max C2 0) (hs := hQQ_fin.ne)).mono' ?_ ?_
    · exact (((continuous_abs.measurable.comp
          ((h₁.2.2.1.comp measurable_fst).sub (h₂.2.2.1.comp measurable_snd))).mul
          hΨd_c.1.measurable).add (hqm'.mul hΨd_c.2.1.measurable)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (hQ_meas.prod hQ_meas)] with pq hpq
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs]
      have hr1 := h₁.2.2.2.1 pq.1.1 pq.1.2 hpq.1.1.1.le
      have hr2 := h₂.2.2.2.1 pq.2.1 pq.2.2 hpq.2.1.1.le
      have hdiff : |ρ₁ pq.1.1 pq.1.2 - ρ₂ pq.2.1 pq.2.2| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hr1.1, hr2.2], by linarith [hr1.2, hr2.1]⟩
      have hqbd : |kruzhkovEntropyFlux (ρ₂ pq.2.1 pq.2.2) (ρ₁ pq.1.1 pq.1.2)| ≤ 1 :=
        (abs_kruzhkovEntropyFlux_le hr2 hr1).trans hdiff
      have hmem : pq ∈ (Icc (0 : ℝ) (3 * B / 2 + 1) ×ˢ Icc (-(3 * B / 2 + 1)) (3 * B / 2 + 1)) ×ˢ
          (Icc (0 : ℝ) (3 * B / 2 + 1) ×ˢ Icc (-(3 * B / 2 + 1)) (3 * B / 2 + 1)) :=
        ⟨⟨⟨hpq.1.1.1.le, hpq.1.1.2⟩, hpq.1.2⟩, ⟨⟨hpq.2.1.1.le, hpq.2.1.2⟩, hpq.2.2⟩⟩
      have hb1' := hC1 pq hmem; rw [Real.norm_eq_abs] at hb1'
      have hb1 : |deriv (fun s ↦ Ψ (s, pq.1.2) pq.2) pq.1.1| ≤ max C1 0 :=
        hb1'.trans (le_max_left _ _)
      have hb2' := hC2 pq hmem; rw [Real.norm_eq_abs] at hb2'
      have hb2 : |deriv (fun v ↦ Ψ (pq.1.1, v) pq.2) pq.1.2| ≤ max C2 0 :=
        hb2'.trans (le_max_left _ _)
      have hadd := abs_add_le
        (|ρ₁ pq.1.1 pq.1.2 - ρ₂ pq.2.1 pq.2.2| * deriv (fun s ↦ Ψ (s, pq.1.2) pq.2) pq.1.1)
        (kruzhkovEntropyFlux (ρ₂ pq.2.1 pq.2.2) (ρ₁ pq.1.1 pq.1.2) *
          deriv (fun v ↦ Ψ (pq.1.1, v) pq.2) pq.1.2)
      rw [abs_mul, abs_abs, abs_mul] at hadd
      nlinarith [abs_nonneg (deriv (fun s ↦ Ψ (s, pq.1.2) pq.2) pq.1.1),
        abs_nonneg (deriv (fun v ↦ Ψ (pq.1.1, v) pq.2) pq.1.2)]
  have hIntF2 : Integrable (Function.uncurry fun p q : ℝ × ℝ ↦
      |ρ₂ q.1 q.2 - ρ₁ p.1 p.2| * deriv (fun s ↦ Ψ p (s, q.2)) q.1 +
        kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) *
          deriv (fun v ↦ Ψ p (q.1, v)) q.2)
      ((volume.restrict Q).prod (volume.restrict Q)) := by
    rw [Measure.prod_restrict]
    refine (integrableOn_const (C := max C3 0 + max C4 0) (hs := hQQ_fin.ne)).mono' ?_ ?_
    · exact (((continuous_abs.measurable.comp
          ((h₂.2.2.1.comp measurable_snd).sub (h₁.2.2.1.comp measurable_fst))).mul
          hΨd_c.2.2.1.measurable).add (hqm.mul hΨd_c.2.2.2.measurable)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (hQ_meas.prod hQ_meas)] with pq hpq
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs]
      have hr1 := h₁.2.2.2.1 pq.1.1 pq.1.2 hpq.1.1.1.le
      have hr2 := h₂.2.2.2.1 pq.2.1 pq.2.2 hpq.2.1.1.le
      have hdiff : |ρ₂ pq.2.1 pq.2.2 - ρ₁ pq.1.1 pq.1.2| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hr2.1, hr1.2], by linarith [hr2.2, hr1.1]⟩
      have hqbd : |kruzhkovEntropyFlux (ρ₁ pq.1.1 pq.1.2) (ρ₂ pq.2.1 pq.2.2)| ≤ 1 :=
        (abs_kruzhkovEntropyFlux_le hr1 hr2).trans hdiff
      have hmem : pq ∈ (Icc (0 : ℝ) (3 * B / 2 + 1) ×ˢ Icc (-(3 * B / 2 + 1)) (3 * B / 2 + 1)) ×ˢ
          (Icc (0 : ℝ) (3 * B / 2 + 1) ×ˢ Icc (-(3 * B / 2 + 1)) (3 * B / 2 + 1)) :=
        ⟨⟨⟨hpq.1.1.1.le, hpq.1.1.2⟩, hpq.1.2⟩, ⟨⟨hpq.2.1.1.le, hpq.2.1.2⟩, hpq.2.2⟩⟩
      have hb3' := hC3 pq hmem; rw [Real.norm_eq_abs] at hb3'
      have hb3 : |deriv (fun s ↦ Ψ pq.1 (s, pq.2.2)) pq.2.1| ≤ max C3 0 :=
        hb3'.trans (le_max_left _ _)
      have hb4' := hC4 pq hmem; rw [Real.norm_eq_abs] at hb4'
      have hb4 : |deriv (fun v ↦ Ψ pq.1 (pq.2.1, v)) pq.2.2| ≤ max C4 0 :=
        hb4'.trans (le_max_left _ _)
      have hadd := abs_add_le
        (|ρ₂ pq.2.1 pq.2.2 - ρ₁ pq.1.1 pq.1.2| * deriv (fun s ↦ Ψ pq.1 (s, pq.2.2)) pq.2.1)
        (kruzhkovEntropyFlux (ρ₁ pq.1.1 pq.1.2) (ρ₂ pq.2.1 pq.2.2) *
          deriv (fun v ↦ Ψ pq.1 (pq.2.1, v)) pq.2.2)
      rw [abs_mul, abs_abs, abs_mul] at hadd
      nlinarith [abs_nonneg (deriv (fun s ↦ Ψ pq.1 (s, pq.2.2)) pq.2.1),
        abs_nonneg (deriv (fun v ↦ Ψ pq.1 (pq.2.1, v)) pq.2.2)]
  have hsum1 : 0 ≤ ∫ p in Q, ∫ q in Q,
      (|ρ₁ p.1 p.2 - ρ₂ q.1 q.2| * deriv (fun s ↦ Ψ (s, p.2) q) p.1 +
        kruzhkovEntropyFlux (ρ₂ q.1 q.2) (ρ₁ p.1 p.2) * deriv (fun v ↦ Ψ (p.1, v) q) p.2) := by
    rw [MeasureTheory.integral_integral_swap hIntF1]
    exact setIntegral_nonneg hQ_meas hineq1
  have hsum2 : 0 ≤ ∫ p in Q, ∫ q in Q,
      (|ρ₂ q.1 q.2 - ρ₁ p.1 p.2| * deriv (fun s ↦ Ψ p (s, q.2)) q.1 +
        kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) * deriv (fun v ↦ Ψ p (q.1, v)) q.2) :=
    setIntegral_nonneg hQ_meas hineq2
  have htot := add_nonneg hsum1 hsum2
  have hp1 := MeasureTheory.integral_prod _ hIntF1
  have hp2 := MeasureTheory.integral_prod _ hIntF2
  have hadd_int := integral_add hIntF1 hIntF2
  have hprod_add := MeasureTheory.integral_prod _ (hIntF1.add hIntF2)
  dsimp only [Function.uncurry, Pi.add_apply] at hp1 hp2 hadd_int hprod_add
  rw [← hp1, ← hp2, ← hadd_int, hprod_add] at htot
  refine htot.trans_eq ?_
  congr 1; ext p; congr 1; ext q
  rw [abs_sub_comm (ρ₂ q.1 q.2) (ρ₁ p.1 p.2), kruzhkovEntropyFlux_symm (ρ₂ q.1 q.2) (ρ₁ p.1 p.2)]
  have ht := hd_t p q
  have hu := hd_u p q
  calc (|ρ₁ p.1 p.2 - ρ₂ q.1 q.2| * deriv (fun s ↦ Ψ (s, p.2) q) p.1 +
          kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) * deriv (fun v ↦ Ψ (p.1, v) q) p.2) +
        (|ρ₁ p.1 p.2 - ρ₂ q.1 q.2| * deriv (fun s ↦ Ψ p (s, q.2)) q.1 +
          kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) * deriv (fun v ↦ Ψ p (q.1, v)) q.2)
      = |ρ₁ p.1 p.2 - ρ₂ q.1 q.2| *
          (deriv (fun s ↦ Ψ (s, p.2) q) p.1 + deriv (fun s ↦ Ψ p (s, q.2)) q.1) +
        kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) *
          (deriv (fun v ↦ Ψ (p.1, v) q) p.2 + deriv (fun v ↦ Ψ p (q.1, v)) q.2) := by ring
    _ = (|ρ₁ p.1 p.2 - ρ₂ q.1 q.2| * Φt ((p.1 + q.1) / 2, (p.2 + q.2) / 2) +
          kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) *
            Φu ((p.1 + q.1) / 2, (p.2 + q.2) / 2)) *
        (mol δ (p.1 - q.1) * mol δ (p.2 - q.2)) := by rw [ht, hu]; ring

lemma kruzhkov_doubled_ineq {ρ₀ : ℝ → ℝ} {ρ₁ ρ₂ : ℝ → ℝ → ℝ}
    (h₁ : IsKruzhkovEntropySolution ρ₀ ρ₁) (h₂ : IsKruzhkovEntropySolution ρ₀ ρ₂)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ)
    (hΦ_supp : HasCompactSupport Φ) (hΦ_nn : ∀ p, 0 ≤ Φ p)
    {t₁ : ℝ} (ht₁ : 0 < t₁) (hΦ_t₁ : ∀ t u : ℝ, t ≤ t₁ → Φ (t, u) = 0) :
    0 ≤ (∫ t in Ioi (0 : ℝ), ∫ u : ℝ, |ρ₁ t u - ρ₂ t u| * deriv (fun s ↦ Φ (s, u)) t) +
        (∫ t in Ioi (0 : ℝ), ∫ u : ℝ,
          kruzhkovEntropyFlux (ρ₁ t u) (ρ₂ t u) * deriv (fun v ↦ Φ (t, v)) u) := by
  let Φt : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ Φ (s, p.2)) p.1
  let Φu : ℝ × ℝ → ℝ := fun p ↦ deriv (fun v ↦ Φ (p.1, v)) p.2
  have hΦt_c : Continuous Φt := (contDiff_partial_fst hΦ).continuous
  have hΦu_c : Continuous Φu := (contDiff_partial_snd hΦ).continuous
  obtain ⟨R₀, hR₀⟩ := hΦ_supp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  set B : ℝ := max (max R₀ t₁) 1 + 1
  have hB_pos : 0 < B := by positivity
  have hR₀_lt : R₀ < B := by dsimp only [B]; linarith [le_max_left R₀ t₁, le_max_left (max R₀ t₁) 1]
  have ht₁_lt : t₁ < B := by
    dsimp only [B]; linarith [le_max_right R₀ t₁, le_max_left (max R₀ t₁) 1]
  have h1_lt : 1 < B := by dsimp only [B]; linarith [le_max_right (max R₀ t₁) 1]
  have hΦ_out : ∀ p : ℝ × ℝ, B ≤ |p.1| ∨ B ≤ |p.2| → Φ p = 0 := fun p hp ↦ by
    by_contra hne
    have hmem := hR₀ (subset_tsupport Φ hne)
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hmem
    rcases hp with h | h
    · have h1 : |p.1| ≤ max ‖p.1‖ ‖p.2‖ := by simp [Real.norm_eq_abs]
      linarith
    · have h1 : |p.2| ≤ max ‖p.1‖ ‖p.2‖ := by simp [Real.norm_eq_abs]
      linarith
  have hΦd_out : ∀ p : ℝ × ℝ, B < |p.1| ∨ B < |p.2| → Φt p = 0 ∧ Φu p = 0 := fun p hp ↦ by
    have hgt : R₀ < ‖p‖ := by
      rcases hp with h | h
      · exact (hR₀_lt.trans h).trans_le (by simp [Prod.norm_def])
      · exact (hR₀_lt.trans h).trans_le (by simp [Prod.norm_def])
    constructor
    · have hev : (fun s ↦ Φ (s, p.2)) =ᶠ[nhds p.1] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds p.1 (sub_pos.mpr hgt)] with s hs
        by_contra hne
        have hmem := hR₀ (subset_tsupport Φ hne)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        have hd : dist (s, p.2) p < ‖p‖ - R₀ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hs
        have htri : ‖p‖ ≤ dist (s, p.2) p + ‖(s, p.2)‖ := by
          simpa [dist_zero_right, dist_comm] using dist_triangle p (s, p.2) (0 : ℝ × ℝ)
        linarith
      dsimp only [Φt]; rw [hev.deriv_eq, deriv_const]
    · have hev : (fun v ↦ Φ (p.1, v)) =ᶠ[nhds p.2] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds p.2 (sub_pos.mpr hgt)] with v hv
        by_contra hne
        have hmem := hR₀ (subset_tsupport Φ hne)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        have hd : dist (p.1, v) p < ‖p‖ - R₀ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hv
        have htri : ‖p‖ ≤ dist (p.1, v) p + ‖(p.1, v)‖ := by
          simpa [dist_zero_right, dist_comm] using dist_triangle p (p.1, v) (0 : ℝ × ℝ)
        linarith
      dsimp only [Φu]; rw [hev.deriv_eq, deriv_const]
  have hΦd_lt : ∀ p : ℝ × ℝ, p.1 < t₁ → Φt p = 0 ∧ Φu p = 0 := fun p hp ↦ by
    constructor
    · have hev : (fun s ↦ Φ (s, p.2)) =ᶠ[nhds p.1] fun _ ↦ (0 : ℝ) := by
        filter_upwards [gt_mem_nhds hp] with s hs; exact hΦ_t₁ s p.2 hs.le
      dsimp only [Φt]; rw [hev.deriv_eq, deriv_const]
    · have heq : (fun v ↦ Φ (p.1, v)) = fun _ ↦ (0 : ℝ) := funext fun v ↦ hΦ_t₁ p.1 v hp.le
      dsimp only [Φu]; rw [heq, deriv_const]
  set Q : Set (ℝ × ℝ) := Ioc (0 : ℝ) (3 * B / 2 + 1) ×ˢ Icc (-(3 * B / 2 + 1)) (3 * B / 2 + 1)
  set K₀ : Set (ℝ × ℝ) := Icc (t₁ / 2) (3 * B / 2) ×ˢ Icc (-(3 * B / 2)) (3 * B / 2)
  have hQ_meas : MeasurableSet Q := measurableSet_Ioc.prod measurableSet_Icc
  have hQ_fin : (volume : Measure (ℝ × ℝ)) Q < ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Icc_lt_top
  have hΦd_K₀ : ∀ p : ℝ × ℝ, p ∉ K₀ → Φt p = 0 ∧ Φu p = 0 := fun p hp ↦ by
    by_cases h1 : p.1 < t₁ / 2
    · exact hΦd_lt p (by linarith)
    · have hor : 3 * B / 2 < p.1 ∨ 3 * B / 2 < |p.2| := by
        by_contra hnot; push Not at hnot
        exact hp ⟨⟨not_lt.mp h1, hnot.1⟩, abs_le.mp hnot.2⟩
      rcases hor with ha | ha
      · exact hΦd_out p (Or.inl ((by linarith : B < p.1).trans_le (le_abs_self p.1)))
      · exact hΦd_out p (Or.inr (by linarith))
  -- Step A: For every δ ∈ (0, min t₁ 1), apply the mollified doubled inequality
  have hdoubled : ∀ δ : ℝ, 0 < δ → δ < min t₁ 1 →
      0 ≤ ∫ p in Q, ∫ q in Q,
        (|ρ₁ p.1 p.2 - ρ₂ q.1 q.2| * Φt ((p.1 + q.1) / 2, (p.2 + q.2) / 2) +
          kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) *
            Φu ((p.1 + q.1) / 2, (p.2 + q.2) / 2)) *
        (mol δ (p.1 - q.1) * mol δ (p.2 - q.2)) := fun δ hδ hδ_lt ↦
    kruzhkov_doubled_mollified h₁ h₂ hΦ hΦ_nn ht₁ hB_pos h1_lt hΦ_t₁ hΦ_out hδ hδ_lt
  -- Step B: Pass to the limit δ ↓ 0
  have hK₀_comp : IsCompact K₀ := isCompact_Icc.prod isCompact_Icc
  have hΦt_cs : HasCompactSupport Φt :=
    HasCompactSupport.of_support_subset_isCompact hK₀_comp
      fun p hp ↦ by by_contra hnot; exact hp (hΦd_K₀ p hnot).1
  have hΦu_cs : HasCompactSupport Φu :=
    HasCompactSupport.of_support_subset_isCompact hK₀_comp
      fun p hp ↦ by by_contra hnot; exact hp (hΦd_K₀ p hnot).2
  have hΦt_uc : UniformContinuous Φt := hΦt_cs.uniformContinuous_of_continuous hΦt_c
  have hΦu_uc : UniformContinuous Φu := hΦu_cs.uniformContinuous_of_continuous hΦu_c
  obtain ⟨Mt, hMt⟩ := hK₀_comp.exists_bound_of_continuousOn hΦt_c.continuousOn
  obtain ⟨Mu, hMu⟩ := hK₀_comp.exists_bound_of_continuousOn hΦu_c.continuousOn
  set MΦ : ℝ := max (max Mt Mu) 0
  have hMΦ0 : 0 ≤ MΦ := le_max_right _ _
  have hΦ_bd : ∀ p : ℝ × ℝ, |Φt p| ≤ MΦ ∧ |Φu p| ≤ MΦ := fun p ↦ by
    by_cases hp : p ∈ K₀
    · have ht := hMt p hp; rw [Real.norm_eq_abs] at ht
      have hu := hMu p hp; rw [Real.norm_eq_abs] at hu
      exact ⟨ht.trans ((le_max_left Mt Mu).trans (le_max_left _ _)),
        hu.trans ((le_max_right Mt Mu).trans (le_max_left _ _))⟩
    · rw [(hΦd_K₀ p hp).1, (hΦd_K₀ p hp).2, abs_zero]
      exact ⟨hMΦ0, hMΦ0⟩
  let ρ₂c : ℝ × ℝ → ℝ := fun p ↦ if p ∈ Q then ρ₂ p.1 p.2 else 0
  have hρ₂c_m : Measurable ρ₂c := Measurable.ite hQ_meas h₂.2.2.1 measurable_const
  have hρ₂c_bd : ∀ p : ℝ × ℝ, |ρ₂c p| ≤ 1 := fun p ↦ by
    dsimp only [ρ₂c]; split_ifs with hp
    · rw [abs_of_nonneg (h₂.2.2.2.1 p.1 p.2 hp.1.1.le).1]
      exact (h₂.2.2.2.1 p.1 p.2 hp.1.1.le).2
    · simp
  have hρ₂c_out : ∀ p : ℝ × ℝ,
      3 * B / 2 + 1 < |p.1| ∨ 3 * B / 2 + 1 < |p.2| → ρ₂c p = 0 := fun p hp ↦ by
    have hnot : p ∉ Q := fun hmem ↦ by
      rcases hp with h | h
      · rw [abs_of_pos hmem.1.1] at h; linarith [hmem.1.2]
      · linarith [abs_le.mpr hmem.2]
    dsimp only [ρ₂c]; simp only [hnot, ↓reduceIte]
  have hmol_lim := tendsto_L1_mol_prod (by positivity : 0 < 3 * B / 2 + 1)
    hρ₂c_m hρ₂c_bd hρ₂c_out
  let g : ℝ × ℝ → ℝ := fun p ↦
    |ρ₁ p.1 p.2 - ρ₂ p.1 p.2| * Φt p + kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ p.1 p.2) * Φu p
  have hq_diag_m : Measurable (fun p : ℝ × ℝ ↦ kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ p.1 p.2)) := by
    have : (fun p : ℝ × ℝ ↦ kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ p.1 p.2)) =
        fun p ↦ if ρ₁ p.1 p.2 ≤ ρ₂ p.1 p.2 then tasepFlux (ρ₂ p.1 p.2) - tasepFlux (ρ₁ p.1 p.2)
          else tasepFlux (ρ₁ p.1 p.2) - tasepFlux (ρ₂ p.1 p.2) :=
      funext fun p ↦ kruzhkovEntropyFlux_def _ _
    rw [this]
    have hf1 : Measurable (fun p : ℝ × ℝ ↦ tasepFlux (ρ₁ p.1 p.2)) :=
      h₁.2.2.1.mul (measurable_const.sub h₁.2.2.1)
    have hf2 : Measurable (fun p : ℝ × ℝ ↦ tasepFlux (ρ₂ p.1 p.2)) :=
      h₂.2.2.1.mul (measurable_const.sub h₂.2.2.1)
    exact Measurable.ite (measurableSet_le h₁.2.2.1 h₂.2.2.1) (hf2.sub hf1) (hf1.sub hf2)
  have hg_int : IntegrableOn g Q volume := by
    refine (integrableOn_const (C := 2 * MΦ) (hs := hQ_fin.ne)).mono' ?_ ?_
    · exact (((continuous_abs.measurable.comp (h₁.2.2.1.sub h₂.2.2.1)).mul hΦt_c.measurable).add
        (hq_diag_m.mul hΦu_c.measurable)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hQ_meas] with p hp
      dsimp only [g]; rw [Real.norm_eq_abs]
      have hr1 := h₁.2.2.2.1 p.1 p.2 hp.1.1.le
      have hr2 := h₂.2.2.2.1 p.1 p.2 hp.1.1.le
      have hd : |ρ₁ p.1 p.2 - ρ₂ p.1 p.2| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hr1.1, hr2.2], by linarith [hr1.2, hr2.1]⟩
      have hq : |kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ p.1 p.2)| ≤ 1 :=
        (abs_kruzhkovEntropyFlux_le hr1 hr2).trans (by rwa [abs_sub_comm])
      have hadd := abs_add_le (|ρ₁ p.1 p.2 - ρ₂ p.1 p.2| * Φt p)
        (kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ p.1 p.2) * Φu p)
      rw [abs_mul, abs_abs, abs_mul] at hadd
      nlinarith [(hΦ_bd p).1, (hΦ_bd p).2, abs_nonneg (Φt p), abs_nonneg (Φu p)]
  have hL_nn : 0 ≤ ∫ p in Q, g p := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set V : ℝ := (volume Q).toReal + 1
    have hV_pos : 0 < V := by dsimp only [V]; linarith [ENNReal.toReal_nonneg (a := volume Q)]
    obtain ⟨η₁, hη₁_pos, hη₁⟩ :=
      Metric.uniformContinuous_iff.mp hΦt_uc (ε / (4 * V)) (by positivity)
    obtain ⟨η₂, hη₂_pos, hη₂⟩ :=
      Metric.uniformContinuous_iff.mp hΦu_uc (ε / (4 * V)) (by positivity)
    obtain ⟨η₃, hη₃_pos, hη₃⟩ := Metric.tendsto_nhdsWithin_nhds.mp hmol_lim
      (ε / (4 * (MΦ + 1))) (by positivity)
    set δ : ℝ := min (min (min t₁ 1) (min η₁ η₂)) η₃ / 2
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      exact half_pos (lt_min (lt_min (lt_min ht₁ zero_lt_one) (lt_min hη₁_pos hη₂_pos)) hη₃_pos)
    have hδ_lt_min : δ < min (min (min t₁ 1) (min η₁ η₂)) η₃ :=
      half_lt_self (lt_min (lt_min (lt_min ht₁ zero_lt_one) (lt_min hη₁_pos hη₂_pos)) hη₃_pos)
    have hδ_t₁1 : δ < min t₁ 1 :=
      hδ_lt_min.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hδ_η₁ : δ < η₁ :=
      hδ_lt_min.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have hδ_η₂ : δ < η₂ :=
      hδ_lt_min.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    have hδ_η₃ : δ < η₃ := hδ_lt_min.trans_le (min_le_right _ _)
    have hδ_t₁ : δ < t₁ := hδ_t₁1.trans_le (min_le_left _ _)
    have hδ_1 : δ < 1 := hδ_t₁1.trans_le (min_le_right _ _)
    obtain ⟨Cm, hCm0, hmol_le⟩ := exists_mol_bound hδ_pos
    have hmol2_int_one : ∀ p : ℝ × ℝ,
        ∫ q : ℝ × ℝ, mol δ (p.1 - q.1) * mol δ (p.2 - q.2) = 1 := fun p ↦ by
      rw [Measure.volume_eq_prod,
        MeasureTheory.integral_prod_mul (f := fun x ↦ mol δ (p.1 - x))
          (g := fun y ↦ mol δ (p.2 - y)),
        integral_sub_left_eq_self (mol δ) volume p.1,
        integral_sub_left_eq_self (mol δ) volume p.2,
        integral_mol hδ_pos, one_mul]
    have hmol2_int_Q : ∀ p ∈ K₀,
        ∫ q in Q, mol δ (p.1 - q.1) * mol δ (p.2 - q.2) = 1 := fun p hp ↦ by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq ↦ ?_), hmol2_int_one p]
      by_cases h1 : δ / 2 ≤ |p.1 - q.1|
      · rw [mol_eq_zero_of_abs hδ_pos h1, zero_mul]
      · by_cases h2 : δ / 2 ≤ |p.2 - q.2|
        · rw [mol_eq_zero_of_abs hδ_pos h2, mul_zero]
        · exfalso
          have h1' := abs_lt.mp (not_le.mp h1)
          have h2' := abs_lt.mp (not_le.mp h2)
          exact hq ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
            ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have hg_eq : ∀ p ∈ Q,
        g p = ∫ q in Q, g p * (mol δ (p.1 - q.1) * mol δ (p.2 - q.2)) := fun p _ ↦ by
      rw [integral_const_mul]
      by_cases hpK : p ∈ K₀
      · rw [hmol2_int_Q p hpK, mul_one]
      · have hgz : g p = 0 := by dsimp only [g]; rw [(hΦd_K₀ p hpK).1, (hΦd_K₀ p hpK).2]; ring
        rw [hgz, zero_mul]
    have hmol_err : (∫ p : ℝ × ℝ, ∫ q : ℝ × ℝ,
        mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |ρ₂c p - ρ₂c q|) < ε / (4 * (MΦ + 1)) := by
      have h1 := hη₃ hδ_pos (by
        simpa [dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ_pos] using hδ_η₃)
      have hnn : 0 ≤ ∫ p : ℝ × ℝ, ∫ q : ℝ × ℝ,
          mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |ρ₂c p - ρ₂c q| :=
        integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
          mul_nonneg (mul_nonneg (mol_nonneg hδ_pos _) (mol_nonneg hδ_pos _)) (abs_nonneg _)
      simpa [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnn] using h1
    have hpt : ∀ p ∈ Q, ∀ q ∈ Q,
        (|ρ₁ p.1 p.2 - ρ₂ q.1 q.2| * Φt ((p.1 + q.1) / 2, (p.2 + q.2) / 2) +
          kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) *
            Φu ((p.1 + q.1) / 2, (p.2 + q.2) / 2)) *
          (mol δ (p.1 - q.1) * mol δ (p.2 - q.2)) ≤
        g p * (mol δ (p.1 - q.1) * mol δ (p.2 - q.2)) +
          2 * MΦ * (mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |ρ₂c p - ρ₂c q|) +
          (ε / (2 * V)) * (mol δ (p.1 - q.1) * mol δ (p.2 - q.2)) := fun p hp q hq ↦ by
      set w := mol δ (p.1 - q.1) * mol δ (p.2 - q.2)
      have hw_nn : 0 ≤ w := mul_nonneg (mol_nonneg hδ_pos _) (mol_nonneg hδ_pos _)
      by_cases h1 : δ / 2 ≤ |p.1 - q.1|
      · have hw0 : w = 0 := by dsimp only [w]; rw [mol_eq_zero_of_abs hδ_pos h1, zero_mul]
        rw [hw0]; simp
      · by_cases h2 : δ / 2 ≤ |p.2 - q.2|
        · have hw0 : w = 0 := by dsimp only [w]; rw [mol_eq_zero_of_abs hδ_pos h2, mul_zero]
          rw [hw0]; simp
        · have h1lt : |p.1 - q.1| < δ / 2 := not_le.mp h1
          have h2lt : |p.2 - q.2| < δ / 2 := not_le.mp h2
          set m : ℝ × ℝ := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)
          have hdist : dist m p < δ / 2 := by
            rw [Prod.dist_eq, max_lt_iff]
            have d1 : dist m.1 p.1 = |p.1 - q.1| / 2 := by
              rw [Real.dist_eq]; dsimp only [m]
              have : (p.1 + q.1) / 2 - p.1 = -(p.1 - q.1) / 2 := by ring
              rw [this, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have d2 : dist m.2 p.2 = |p.2 - q.2| / 2 := by
              rw [Real.dist_eq]; dsimp only [m]
              have : (p.2 + q.2) / 2 - p.2 = -(p.2 - q.2) / 2 := by ring
              rw [this, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact ⟨by linarith, by linarith⟩
          have hdt : |Φt m - Φt p| < ε / (4 * V) := by
            simpa [Real.dist_eq] using hη₁ (hdist.trans (by linarith))
          have hdu : |Φu m - Φu p| < ε / (4 * V) := by
            simpa [Real.dist_eq] using hη₂ (hdist.trans (by linarith))
          have hr1 := h₁.2.2.2.1 p.1 p.2 hp.1.1.le
          have hr2p := h₂.2.2.2.1 p.1 p.2 hp.1.1.le
          have hr2q := h₂.2.2.2.1 q.1 q.2 hq.1.1.le
          have hρc : |ρ₂c p - ρ₂c q| = |ρ₂ p.1 p.2 - ρ₂ q.1 q.2| := by
            dsimp only [ρ₂c]; simp only [hp, hq, ↓reduceIte]
          have hd_le : |ρ₁ p.1 p.2 - ρ₂ q.1 q.2| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hr1.1, hr2q.2], by linarith [hr1.2, hr2q.1]⟩
          have hq_le : |kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2)| ≤ 1 :=
            (abs_kruzhkovEntropyFlux_le hr1 hr2q).trans (by rwa [abs_sub_comm])
          have ht1 : (|ρ₁ p.1 p.2 - ρ₂ q.1 q.2| - |ρ₁ p.1 p.2 - ρ₂ p.1 p.2|) * Φt p ≤
              MΦ * |ρ₂ p.1 p.2 - ρ₂ q.1 q.2| := by
            have htri : |(|ρ₁ p.1 p.2 - ρ₂ q.1 q.2| - |ρ₁ p.1 p.2 - ρ₂ p.1 p.2|)| ≤
                |ρ₂ p.1 p.2 - ρ₂ q.1 q.2| := by
              have h :=
                abs_abs_sub_abs_le_abs_sub (ρ₁ p.1 p.2 - ρ₂ q.1 q.2) (ρ₁ p.1 p.2 - ρ₂ p.1 p.2)
              have heq : (ρ₁ p.1 p.2 - ρ₂ q.1 q.2) - (ρ₁ p.1 p.2 - ρ₂ p.1 p.2) =
                  ρ₂ p.1 p.2 - ρ₂ q.1 q.2 := by ring
              rwa [heq] at h
            calc (|ρ₁ p.1 p.2 - ρ₂ q.1 q.2| - |ρ₁ p.1 p.2 - ρ₂ p.1 p.2|) * Φt p
                ≤ |(|ρ₁ p.1 p.2 - ρ₂ q.1 q.2| - |ρ₁ p.1 p.2 - ρ₂ p.1 p.2|) * Φt p| := le_abs_self _
              _ = |(|ρ₁ p.1 p.2 - ρ₂ q.1 q.2| - |ρ₁ p.1 p.2 - ρ₂ p.1 p.2|)| * |Φt p| := abs_mul _ _
              _ ≤ |ρ₂ p.1 p.2 - ρ₂ q.1 q.2| * MΦ :=
                  mul_le_mul htri (hΦ_bd p).1 (abs_nonneg _) (abs_nonneg _)
              _ = MΦ * |ρ₂ p.1 p.2 - ρ₂ q.1 q.2| := mul_comm _ _
          have ht2 : |ρ₁ p.1 p.2 - ρ₂ q.1 q.2| * (Φt m - Φt p) ≤ ε / (4 * V) := by
            calc |ρ₁ p.1 p.2 - ρ₂ q.1 q.2| * (Φt m - Φt p)
                ≤ |ρ₁ p.1 p.2 - ρ₂ q.1 q.2| * |Φt m - Φt p| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
              _ ≤ 1 * (ε / (4 * V)) :=
                  mul_le_mul hd_le hdt.le (abs_nonneg _) zero_le_one
              _ = ε / (4 * V) := one_mul _
          have hu1 : (kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) -
                kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ p.1 p.2)) * Φu p ≤
              MΦ * |ρ₂ p.1 p.2 - ρ₂ q.1 q.2| := by
            have hqdiff := abs_kruzhkovEntropyFlux_sub_le hr1 hr2q hr2p
            rw [abs_sub_comm (ρ₂ q.1 q.2) (ρ₂ p.1 p.2)] at hqdiff
            calc (kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) -
                    kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ p.1 p.2)) * Φu p
                ≤ |(kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) -
                    kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ p.1 p.2)) * Φu p| := le_abs_self _
              _ = |kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) -
                    kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ p.1 p.2)| * |Φu p| := abs_mul _ _
              _ ≤ |ρ₂ p.1 p.2 - ρ₂ q.1 q.2| * MΦ :=
                  mul_le_mul hqdiff (hΦ_bd p).2 (abs_nonneg _) (abs_nonneg _)
              _ = MΦ * |ρ₂ p.1 p.2 - ρ₂ q.1 q.2| := mul_comm _ _
          have hu2 : kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) * (Φu m - Φu p) ≤
              ε / (4 * V) := by
            calc kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) * (Φu m - Φu p)
                ≤ |kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) * (Φu m - Φu p)| := le_abs_self _
              _ = |kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2)| * |Φu m - Φu p| := abs_mul _ _
              _ ≤ 1 * (ε / (4 * V)) :=
                  mul_le_mul hq_le hdu.le (abs_nonneg _) zero_le_one
              _ = ε / (4 * V) := one_mul _
          have hcore : |ρ₁ p.1 p.2 - ρ₂ q.1 q.2| * Φt m +
                kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) * Φu m ≤
              g p + 2 * MΦ * |ρ₂c p - ρ₂c q| + ε / (2 * V) := by
            have htd : |ρ₁ p.1 p.2 - ρ₂ q.1 q.2| * Φt m =
                |ρ₁ p.1 p.2 - ρ₂ p.1 p.2| * Φt p +
                  (|ρ₁ p.1 p.2 - ρ₂ q.1 q.2| - |ρ₁ p.1 p.2 - ρ₂ p.1 p.2|) * Φt p +
                  |ρ₁ p.1 p.2 - ρ₂ q.1 q.2| * (Φt m - Φt p) := by ring
            have hud : kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) * Φu m =
                kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ p.1 p.2) * Φu p +
                  (kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) -
                    kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ p.1 p.2)) * Φu p +
                  kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) * (Φu m - Φu p) := by ring
            have hV2 : ε / (4 * V) + ε / (4 * V) = ε / (2 * V) := by ring_nf
            dsimp only [g]; rw [hρc]; linarith
          calc (|ρ₁ p.1 p.2 - ρ₂ q.1 q.2| * Φt m +
                  kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) * Φu m) * w
              ≤ (g p + 2 * MΦ * |ρ₂c p - ρ₂c q| + ε / (2 * V)) * w :=
                mul_le_mul_of_nonneg_right hcore hw_nn
            _ = g p * w + 2 * MΦ * (w * |ρ₂c p - ρ₂c q|) + (ε / (2 * V)) * w := by ring
    have hq_mol_int : ∀ p : ℝ × ℝ,
        Integrable (fun q : ℝ × ℝ ↦ mol δ (p.1 - q.1) * mol δ (p.2 - q.2)) volume := fun p ↦ by
      refine integrable_of_bounded_support
        ((isCompact_Icc (a := p.1 - δ / 2) (b := p.1 + δ / 2)).prod
          (isCompact_Icc (a := p.2 - δ / 2) (b := p.2 + δ / 2))) (Cm * Cm)
        ((((contDiff_mol δ).continuous.measurable.comp (measurable_const.sub measurable_fst)).mul
          ((contDiff_mol δ).continuous.measurable.comp
            (measurable_const.sub measurable_snd))).aestronglyMeasurable)
        (fun q ↦ by
          rw [abs_mul, abs_of_nonneg (mol_nonneg hδ_pos _), abs_of_nonneg (mol_nonneg hδ_pos _)]
          exact mul_le_mul (hmol_le _) (hmol_le _) (mol_nonneg hδ_pos _) hCm0)
        (fun q hq ↦ by
          by_cases h1 : δ / 2 ≤ |p.1 - q.1|
          · rw [mol_eq_zero_of_abs hδ_pos h1, zero_mul]
          · by_cases h2 : δ / 2 ≤ |p.2 - q.2|
            · rw [mol_eq_zero_of_abs hδ_pos h2, mul_zero]
            · exfalso
              have h1' := abs_lt.mp (not_le.mp h1)
              have h2' := abs_lt.mp (not_le.mp h2)
              exact hq ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    have hq_diff_int : ∀ p : ℝ × ℝ,
        Integrable (fun q : ℝ × ℝ ↦
          mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |ρ₂c p - ρ₂c q|) volume := fun p ↦ by
      refine ((hq_mol_int p).mul_const 2).mono' ?_ (ae_of_all _ fun q ↦ ?_)
      · exact ((((contDiff_mol δ).continuous.measurable.comp
            (measurable_const.sub measurable_fst)).mul
          ((contDiff_mol δ).continuous.measurable.comp
            (measurable_const.sub measurable_snd))).mul
          (continuous_abs.measurable.comp (measurable_const.sub hρ₂c_m))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mol_nonneg hδ_pos _) (mol_nonneg hδ_pos _))
          (abs_nonneg _))]
        have hdiff : |ρ₂c p - ρ₂c q| ≤ 2 := by
          linarith [abs_sub (ρ₂c p) (ρ₂c q), hρ₂c_bd p, hρ₂c_bd q]
        exact mul_le_mul_of_nonneg_left hdiff (mul_nonneg (mol_nonneg hδ_pos _) (mol_nonneg hδ_pos
          _))
    have hp_diff_int : Integrable (fun p : ℝ × ℝ ↦
        ∫ q : ℝ × ℝ, mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |ρ₂c p - ρ₂c q|) volume := by
      refine integrable_of_bounded_support
        ((isCompact_Icc (a := -(3 * B / 2 + 2)) (b := 3 * B / 2 + 2)).prod
          (isCompact_Icc (a := -(3 * B / 2 + 2)) (b := 3 * B / 2 + 2))) 2 ?_ ?_ ?_
      · have hsm : StronglyMeasurable (Function.uncurry fun p q : ℝ × ℝ ↦
            mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |ρ₂c p - ρ₂c q|) :=
          ((((contDiff_mol δ).continuous.measurable.comp
              ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))).mul
            ((contDiff_mol δ).continuous.measurable.comp
              ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)))).mul
            (continuous_abs.measurable.comp
              ((hρ₂c_m.comp measurable_fst).sub (hρ₂c_m.comp measurable_snd)))).stronglyMeasurable
        exact hsm.integral_prod_right.aestronglyMeasurable
      · intro p
        rw [abs_of_nonneg (integral_nonneg fun _ ↦
          mul_nonneg (mul_nonneg (mol_nonneg hδ_pos _) (mol_nonneg hδ_pos _)) (abs_nonneg _))]
        calc (∫ q : ℝ × ℝ, mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |ρ₂c p - ρ₂c q|)
            ≤ ∫ q : ℝ × ℝ, mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * 2 :=
              integral_mono (hq_diff_int p) ((hq_mol_int p).mul_const 2) fun q ↦
                mul_le_mul_of_nonneg_left
                  (by linarith [abs_sub (ρ₂c p) (ρ₂c q), hρ₂c_bd p, hρ₂c_bd q])
                  (mul_nonneg (mol_nonneg hδ_pos _) (mol_nonneg hδ_pos _))
          _ = 2 := by rw [integral_mul_const, hmol2_int_one p, one_mul]
      · intro p hp
        have hor : 3 * B / 2 + 2 < |p.1| ∨ 3 * B / 2 + 2 < |p.2| := by
          by_contra hnot; push Not at hnot
          exact hp ⟨abs_le.mp hnot.1, abs_le.mp hnot.2⟩
        have hzero : (fun q : ℝ × ℝ ↦
            mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |ρ₂c p - ρ₂c q|) = fun _ ↦ 0 :=
          funext fun q ↦ by
            by_cases h1 : δ / 2 ≤ |p.1 - q.1|
            · rw [mol_eq_zero_of_abs hδ_pos h1, zero_mul, zero_mul]
            · by_cases h2 : δ / 2 ≤ |p.2 - q.2|
              · rw [mol_eq_zero_of_abs hδ_pos h2, mul_zero, zero_mul]
              · have hp0 : ρ₂c p = 0 := hρ₂c_out p (by
                  rcases hor with h | h <;> [left; right] <;> linarith)
                have hq0 : ρ₂c q = 0 := by
                  refine hρ₂c_out q ?_
                  rcases hor with h | h
                  · left
                    have htri : |p.1| ≤ |q.1| + |p.1 - q.1| := by
                      have := abs_add_le q.1 (p.1 - q.1); rwa [add_sub_cancel] at this
                    linarith [not_le.mp h1]
                  · right
                    have htri : |p.2| ≤ |q.2| + |p.2 - q.2| := by
                      have := abs_add_le q.2 (p.2 - q.2); rwa [add_sub_cancel] at this
                    linarith [not_le.mp h2]
                rw [hp0, hq0, sub_self, abs_zero, mul_zero]
        rw [hzero, integral_zero]
    have hq_lhs_int : ∀ p ∈ Q, IntegrableOn (fun q : ℝ × ℝ ↦
        (|ρ₁ p.1 p.2 - ρ₂ q.1 q.2| * Φt ((p.1 + q.1) / 2, (p.2 + q.2) / 2) +
          kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) *
            Φu ((p.1 + q.1) / 2, (p.2 + q.2) / 2)) *
        (mol δ (p.1 - q.1) * mol δ (p.2 - q.2))) Q volume := fun p hp ↦ by
      refine (integrableOn_const (C := 2 * MΦ * (Cm * Cm)) (hs := hQ_fin.ne)).mono' ?_ ?_
      · have hqm_p : Measurable (fun q : ℝ × ℝ ↦
            kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2)) := by
          have : (fun q : ℝ × ℝ ↦ kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2)) =
              fun q ↦
                if ρ₁ p.1 p.2 ≤ ρ₂ q.1 q.2 then tasepFlux (ρ₂ q.1 q.2) - tasepFlux (ρ₁ p.1 p.2)
                else tasepFlux (ρ₁ p.1 p.2) - tasepFlux (ρ₂ q.1 q.2) :=
            funext fun q ↦ kruzhkovEntropyFlux_def _ _
          rw [this]
          have hf2 : Measurable (fun q : ℝ × ℝ ↦ tasepFlux (ρ₂ q.1 q.2)) :=
            h₂.2.2.1.mul (measurable_const.sub h₂.2.2.1)
          exact Measurable.ite (measurableSet_le measurable_const h₂.2.2.1)
            (hf2.sub measurable_const) (measurable_const.sub hf2)
        have hmid_m : Measurable (fun q : ℝ × ℝ ↦ ((p.1 + q.1) / 2, (p.2 + q.2) / 2)) :=
          ((measurable_const.add measurable_fst).div_const 2).prodMk
            ((measurable_const.add measurable_snd).div_const 2)
        exact ((((continuous_abs.measurable.comp (measurable_const.sub h₂.2.2.1)).mul
            (hΦt_c.measurable.comp hmid_m)).add
          (hqm_p.mul (hΦu_c.measurable.comp hmid_m))).mul
          (((contDiff_mol δ).continuous.measurable.comp (measurable_const.sub measurable_fst)).mul
            ((contDiff_mol δ).continuous.measurable.comp
              (measurable_const.sub measurable_snd)))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hQ_meas] with q hq
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (mol_nonneg hδ_pos _), abs_of_nonneg (mol_nonneg hδ_pos _)]
        have hr1 := h₁.2.2.2.1 p.1 p.2 hp.1.1.le
        have hr2 := h₂.2.2.2.1 q.1 q.2 hq.1.1.le
        have hd : |ρ₁ p.1 p.2 - ρ₂ q.1 q.2| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hr1.1, hr2.2], by linarith [hr1.2, hr2.1]⟩
        have hq' : |kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2)| ≤ 1 :=
          (abs_kruzhkovEntropyFlux_le hr1 hr2).trans (by rwa [abs_sub_comm])
        set m : ℝ × ℝ := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)
        have h1' : |(|ρ₁ p.1 p.2 - ρ₂ q.1 q.2| * Φt m +
            kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) * Φu m)| ≤ 2 * MΦ := by
          have hadd := abs_add_le (|ρ₁ p.1 p.2 - ρ₂ q.1 q.2| * Φt m)
            (kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) * Φu m)
          rw [abs_mul, abs_abs, abs_mul] at hadd
          nlinarith [(hΦ_bd m).1, (hΦ_bd m).2, abs_nonneg (Φt m), abs_nonneg (Φu m)]
        have h2' : mol δ (p.1 - q.1) * mol δ (p.2 - q.2) ≤ Cm * Cm :=
          mul_le_mul (hmol_le _) (hmol_le _) (mol_nonneg hδ_pos _) hCm0
        exact mul_le_mul h1' h2' (mul_nonneg (mol_nonneg hδ_pos _) (mol_nonneg hδ_pos _))
          (by positivity)
    have hinner_le : ∀ p ∈ Q,
        (∫ q in Q, (|ρ₁ p.1 p.2 - ρ₂ q.1 q.2| * Φt ((p.1 + q.1) / 2, (p.2 + q.2) / 2) +
            kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) *
              Φu ((p.1 + q.1) / 2, (p.2 + q.2) / 2)) *
          (mol δ (p.1 - q.1) * mol δ (p.2 - q.2))) ≤
        g p + 2 * MΦ * (∫ q : ℝ × ℝ, mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |ρ₂c p - ρ₂c q|) +
          ε / (2 * V) := fun p hp ↦ by
      have hi1 : IntegrableOn (fun q : ℝ × ℝ ↦ g p * (mol δ (p.1 - q.1) * mol δ (p.2 - q.2)))
          Q volume := ((hq_mol_int p).const_mul (g p)).integrableOn
      have hi2 : IntegrableOn (fun q : ℝ × ℝ ↦
          2 * MΦ * (mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |ρ₂c p - ρ₂c q|)) Q volume :=
        ((hq_diff_int p).const_mul (2 * MΦ)).integrableOn
      have hi3 : IntegrableOn (fun q : ℝ × ℝ ↦
          (ε / (2 * V)) * (mol δ (p.1 - q.1) * mol δ (p.2 - q.2))) Q volume :=
        ((hq_mol_int p).const_mul (ε / (2 * V))).integrableOn
      have hstep := setIntegral_mono_on (hq_lhs_int p hp) ((hi1.add hi2).add hi3) hQ_meas (hpt p hp)
      have hstep' : (∫ q in Q,
            (g p * (mol δ (p.1 - q.1) * mol δ (p.2 - q.2)) +
              2 * MΦ * (mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |ρ₂c p - ρ₂c q|)) +
            (ε / (2 * V)) * (mol δ (p.1 - q.1) * mol δ (p.2 - q.2))) =
          g p + 2 * MΦ * (∫ q in Q, mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |ρ₂c p - ρ₂c q|) +
            (ε / (2 * V)) * (∫ q in Q, mol δ (p.1 - q.1) * mol δ (p.2 - q.2)) := by
        have h12 := integral_add (hi1.add hi2) hi3
        have h1 := integral_add hi1 hi2
        simp only [Pi.add_apply] at h12 h1
        rw [h12, h1, ← hg_eq p hp, integral_const_mul, integral_const_mul]
      simp only [Pi.add_apply] at hstep
      rw [hstep'] at hstep
      have hsub_diff : (∫ q in Q, mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |ρ₂c p - ρ₂c q|) ≤
          ∫ q : ℝ × ℝ, mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |ρ₂c p - ρ₂c q| :=
        setIntegral_le_integral (hq_diff_int p) (ae_of_all _ fun _ ↦
          mul_nonneg (mul_nonneg (mol_nonneg hδ_pos _) (mol_nonneg hδ_pos _)) (abs_nonneg _))
      have hsub_mol : (∫ q in Q, mol δ (p.1 - q.1) * mol δ (p.2 - q.2)) ≤ 1 := by
        rw [← hmol2_int_one p]
        exact setIntegral_le_integral (hq_mol_int p) (ae_of_all _ fun _ ↦
          mul_nonneg (mol_nonneg hδ_pos _) (mol_nonneg hδ_pos _))
      have h2m : 2 * MΦ * (∫ q in Q, mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |ρ₂c p - ρ₂c q|) ≤
          2 * MΦ * (∫ q : ℝ × ℝ, mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |ρ₂c p - ρ₂c q|) :=
        mul_le_mul_of_nonneg_left hsub_diff (by positivity)
      have h3m : (ε / (2 * V)) * (∫ q in Q, mol δ (p.1 - q.1) * mol δ (p.2 - q.2)) ≤ ε / (2 * V) :=
        by nlinarith [div_pos hε (by positivity : 0 < 2 * V)]
      linarith
    have hp_lhs_int : IntegrableOn (fun p : ℝ × ℝ ↦
        ∫ q in Q, (|ρ₁ p.1 p.2 - ρ₂ q.1 q.2| * Φt ((p.1 + q.1) / 2, (p.2 + q.2) / 2) +
            kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) *
              Φu ((p.1 + q.1) / 2, (p.2 + q.2) / 2)) *
          (mol δ (p.1 - q.1) * mol δ (p.2 - q.2))) Q volume := by
      have hQQ_fin : ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))) (Q ×ˢ Q) < ∞ := by
        rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hQ_fin hQ_fin
      have hqm2 : Measurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
          kruzhkovEntropyFlux (ρ₁ pq.1.1 pq.1.2) (ρ₂ pq.2.1 pq.2.2)) := by
        have : (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
            kruzhkovEntropyFlux (ρ₁ pq.1.1 pq.1.2) (ρ₂ pq.2.1 pq.2.2)) =
            fun pq ↦ if ρ₁ pq.1.1 pq.1.2 ≤ ρ₂ pq.2.1 pq.2.2 then
              tasepFlux (ρ₂ pq.2.1 pq.2.2) - tasepFlux (ρ₁ pq.1.1 pq.1.2)
            else tasepFlux (ρ₁ pq.1.1 pq.1.2) - tasepFlux (ρ₂ pq.2.1 pq.2.2) :=
          funext fun pq ↦ kruzhkovEntropyFlux_def _ _
        rw [this]
        have hm1 : Measurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ ρ₁ pq.1.1 pq.1.2) :=
          h₁.2.2.1.comp measurable_fst
        have hm2 : Measurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ ρ₂ pq.2.1 pq.2.2) :=
          h₂.2.2.1.comp measurable_snd
        exact Measurable.ite (measurableSet_le hm1 hm2)
          ((hm2.mul (measurable_const.sub hm2)).sub (hm1.mul (measurable_const.sub hm1)))
          ((hm1.mul (measurable_const.sub hm1)).sub (hm2.mul (measurable_const.sub hm2)))
      have hprod : Integrable (Function.uncurry fun p q : ℝ × ℝ ↦
          (|ρ₁ p.1 p.2 - ρ₂ q.1 q.2| * Φt ((p.1 + q.1) / 2, (p.2 + q.2) / 2) +
            kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ q.1 q.2) *
              Φu ((p.1 + q.1) / 2, (p.2 + q.2) / 2)) *
          (mol δ (p.1 - q.1) * mol δ (p.2 - q.2)))
          ((volume.restrict Q).prod (volume.restrict Q)) := by
        rw [Measure.prod_restrict]
        refine (integrableOn_const (C := 2 * MΦ * (Cm * Cm)) (hs := hQQ_fin.ne)).mono' ?_ ?_
        · have hmid : Measurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
              ((pq.1.1 + pq.2.1) / 2, (pq.1.2 + pq.2.2) / 2)) :=
            (((measurable_fst.comp measurable_fst).add (measurable_fst.comp
              measurable_snd)).div_const 2).prodMk
              (((measurable_snd.comp measurable_fst).add (measurable_snd.comp
                measurable_snd)).div_const 2)
          exact ((((continuous_abs.measurable.comp
              ((h₁.2.2.1.comp measurable_fst).sub (h₂.2.2.1.comp measurable_snd))).mul
              (hΦt_c.measurable.comp hmid)).add (hqm2.mul (hΦu_c.measurable.comp hmid))).mul
            (((contDiff_mol δ).continuous.measurable.comp
                ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))).mul
              ((contDiff_mol δ).continuous.measurable.comp
                ((measurable_snd.comp measurable_fst).sub
                  (measurable_snd.comp measurable_snd))))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem (hQ_meas.prod hQ_meas)] with pq hpq
          dsimp only [Function.uncurry]
          rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (mol_nonneg hδ_pos _), abs_of_nonneg (mol_nonneg hδ_pos _)]
          have hr1 := h₁.2.2.2.1 pq.1.1 pq.1.2 hpq.1.1.1.le
          have hr2 := h₂.2.2.2.1 pq.2.1 pq.2.2 hpq.2.1.1.le
          have hd : |ρ₁ pq.1.1 pq.1.2 - ρ₂ pq.2.1 pq.2.2| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hr1.1, hr2.2], by linarith [hr1.2, hr2.1]⟩
          have hq' : |kruzhkovEntropyFlux (ρ₁ pq.1.1 pq.1.2) (ρ₂ pq.2.1 pq.2.2)| ≤ 1 :=
            (abs_kruzhkovEntropyFlux_le hr1 hr2).trans (by rwa [abs_sub_comm])
          set m : ℝ × ℝ := ((pq.1.1 + pq.2.1) / 2, (pq.1.2 + pq.2.2) / 2)
          have h1' : |(|ρ₁ pq.1.1 pq.1.2 - ρ₂ pq.2.1 pq.2.2| * Φt m +
              kruzhkovEntropyFlux (ρ₁ pq.1.1 pq.1.2) (ρ₂ pq.2.1 pq.2.2) * Φu m)| ≤ 2 * MΦ := by
            have hadd := abs_add_le (|ρ₁ pq.1.1 pq.1.2 - ρ₂ pq.2.1 pq.2.2| * Φt m)
              (kruzhkovEntropyFlux (ρ₁ pq.1.1 pq.1.2) (ρ₂ pq.2.1 pq.2.2) * Φu m)
            rw [abs_mul, abs_abs, abs_mul] at hadd
            nlinarith [(hΦ_bd m).1, (hΦ_bd m).2, abs_nonneg (Φt m), abs_nonneg (Φu m)]
          have h2' : mol δ (pq.1.1 - pq.2.1) * mol δ (pq.1.2 - pq.2.2) ≤ Cm * Cm :=
            mul_le_mul (hmol_le _) (hmol_le _) (mol_nonneg hδ_pos _) hCm0
          exact mul_le_mul h1' h2' (mul_nonneg (mol_nonneg hδ_pos _) (mol_nonneg hδ_pos _))
            (by positivity)
      exact hprod.integral_prod_left
    have houter := setIntegral_mono_on hp_lhs_int
      ((hg_int.add (hp_diff_int.const_mul (2 * MΦ)).integrableOn).add
        (integrableOn_const (C := ε / (2 * V)) (hs := hQ_fin.ne)))
      hQ_meas hinner_le
    have houter' : (∫ p in Q,
          (g p + 2 * MΦ * (∫ q : ℝ × ℝ,
            mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |ρ₂c p - ρ₂c q|)) + ε / (2 * V)) =
        (∫ p in Q, g p) +
          2 * MΦ * (∫ p in Q, ∫ q : ℝ × ℝ,
            mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |ρ₂c p - ρ₂c q|) +
          (volume Q).toReal * (ε / (2 * V)) := by
      have h12 := integral_add (hg_int.add (hp_diff_int.const_mul (2 * MΦ)).integrableOn)
        (integrableOn_const (C := ε / (2 * V)) (hs := hQ_fin.ne))
      have h1 := integral_add hg_int (hp_diff_int.const_mul (2 * MΦ)).integrableOn
      simp only [Pi.add_apply] at h12 h1
      rw [h12, h1, integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def]
    simp only [Pi.add_apply] at houter
    rw [houter'] at houter
    have hdiff_sub : (∫ p in Q, ∫ q : ℝ × ℝ,
        mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |ρ₂c p - ρ₂c q|) ≤
        ∫ p : ℝ × ℝ, ∫ q : ℝ × ℝ,
        mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |ρ₂c p - ρ₂c q| :=
      setIntegral_le_integral hp_diff_int (ae_of_all _ fun _ ↦
        integral_nonneg fun _ ↦
          mul_nonneg (mul_nonneg (mol_nonneg hδ_pos _) (mol_nonneg hδ_pos _)) (abs_nonneg _))
    have hterm_mol : 2 * MΦ * (∫ p in Q, ∫ q : ℝ × ℝ,
        mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |ρ₂c p - ρ₂c q|) ≤ ε / 2 := by
      have h1 : 2 * MΦ * (∫ p in Q, ∫ q : ℝ × ℝ,
          mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |ρ₂c p - ρ₂c q|) ≤
          2 * MΦ * (ε / (4 * (MΦ + 1))) :=
        mul_le_mul_of_nonneg_left (hdiff_sub.trans hmol_err.le) (by positivity)
      have h2 : 2 * MΦ * (ε / (4 * (MΦ + 1))) ≤ ε / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      exact h1.trans h2
    have hterm_vol : (volume Q).toReal * (ε / (2 * V)) ≤ ε / 2 := by
      have hleV : (volume Q).toReal ≤ V := by dsimp only [V]; linarith
      calc (volume Q).toReal * (ε / (2 * V))
          ≤ V * (ε / (2 * V)) := mul_le_mul_of_nonneg_right hleV (by positivity)
        _ = ε / 2 := by field_simp [hV_pos.ne']
    have hd_nn := hdoubled δ hδ_pos hδ_t₁1
    linarith
  -- Step C: Rewrite ∫ p in Q, g p to the target iterated integrals on Ioi 0 × ℝ
  have hQ_sub : Q ⊆ Ioi (0 : ℝ) ×ˢ univ := fun p hp ↦ ⟨hp.1.1, trivial⟩
  have hK₀_sub_Q : K₀ ⊆ Q := fun p hp ↦
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hmeas : ((volume.restrict (Ioi (0 : ℝ))).prod volume : Measure (ℝ × ℝ)) =
      (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ univ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hInt1_Q : IntegrableOn (fun p : ℝ × ℝ ↦ |ρ₁ p.1 p.2 - ρ₂ p.1 p.2| * Φt p) Q volume := by
    refine (integrableOn_const (C := MΦ) (hs := hQ_fin.ne)).mono'
      ((continuous_abs.measurable.comp (h₁.2.2.1.sub h₂.2.2.1)).mul
        hΦt_c.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hQ_meas] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    have hr1 := h₁.2.2.2.1 p.1 p.2 hp.1.1.le
    have hr2 := h₂.2.2.2.1 p.1 p.2 hp.1.1.le
    have hd : |ρ₁ p.1 p.2 - ρ₂ p.1 p.2| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hr1.1, hr2.2], by linarith [hr1.2, hr2.1]⟩
    nlinarith [(hΦ_bd p).1, abs_nonneg (Φt p)]
  have hInt2_Q : IntegrableOn (fun p : ℝ × ℝ ↦
      kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ p.1 p.2) * Φu p) Q volume := by
    refine (integrableOn_const (C := MΦ) (hs := hQ_fin.ne)).mono'
      (hq_diag_m.mul hΦu_c.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hQ_meas] with p hp
    rw [Real.norm_eq_abs, abs_mul]
    have hr1 := h₁.2.2.2.1 p.1 p.2 hp.1.1.le
    have hr2 := h₂.2.2.2.1 p.1 p.2 hp.1.1.le
    have hq : |kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ p.1 p.2)| ≤ 1 :=
      (abs_kruzhkovEntropyFlux_le hr1 hr2).trans
        (abs_le.mpr ⟨by linarith [hr2.1, hr1.2], by linarith [hr2.2, hr1.1]⟩)
    nlinarith [(hΦ_bd p).2, abs_nonneg (Φu p)]
  have hInt1_half : Integrable (fun p : ℝ × ℝ ↦ |ρ₁ p.1 p.2 - ρ₂ p.1 p.2| * Φt p)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [hmeas]
    have hsdiff : IntegrableOn (fun p : ℝ × ℝ ↦ |ρ₁ p.1 p.2 - ρ₂ p.1 p.2| * Φt p)
        ((Ioi (0 : ℝ) ×ˢ univ) \ Q) volume :=
      (integrableOn_zero (μ := volume)).congr_fun
        (fun p hp ↦ by rw [(hΦd_K₀ p (fun h ↦ hp.2 (hK₀_sub_Q h))).1, mul_zero])
        ((measurableSet_Ioi.prod MeasurableSet.univ).diff hQ_meas)
    have hu := hInt1_Q.union hsdiff
    rw [union_sdiff_cancel hQ_sub] at hu
    exact hu
  have hInt2_half : Integrable (fun p : ℝ × ℝ ↦
      kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ p.1 p.2) * Φu p)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [hmeas]
    have hsdiff : IntegrableOn (fun p : ℝ × ℝ ↦
        kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ p.1 p.2) * Φu p)
        ((Ioi (0 : ℝ) ×ˢ univ) \ Q) volume :=
      (integrableOn_zero (μ := volume)).congr_fun
        (fun p hp ↦ by rw [(hΦd_K₀ p (fun h ↦ hp.2 (hK₀_sub_Q h))).2, mul_zero])
        ((measurableSet_Ioi.prod MeasurableSet.univ).diff hQ_meas)
    have hu := hInt2_Q.union hsdiff
    rw [union_sdiff_cancel hQ_sub] at hu
    exact hu
  have heq1 : (∫ p in Q, |ρ₁ p.1 p.2 - ρ₂ p.1 p.2| * Φt p) =
      ∫ t in Ioi (0 : ℝ), ∫ u : ℝ, |ρ₁ t u - ρ₂ t u| * Φt (t, u) := by
    rw [← MeasureTheory.integral_prod _ hInt1_half, hmeas]
    exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_Ioi.prod MeasurableSet.univ).nullMeasurableSet hQ_sub
      (ae_of_all _ fun p hp ↦ by
        rw [(hΦd_K₀ p (fun h ↦ hp.2 (hK₀_sub_Q h))).1, mul_zero])).symm
  have heq2 : (∫ p in Q, kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ p.1 p.2) * Φu p) =
      ∫ t in Ioi (0 : ℝ), ∫ u : ℝ, kruzhkovEntropyFlux (ρ₁ t u) (ρ₂ t u) * Φu (t, u) := by
    rw [← MeasureTheory.integral_prod _ hInt2_half, hmeas]
    exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_Ioi.prod MeasurableSet.univ).nullMeasurableSet hQ_sub
      (ae_of_all _ fun p hp ↦ by
        rw [(hΦd_K₀ p (fun h ↦ hp.2 (hK₀_sub_Q h))).2, mul_zero])).symm
  rw [show (∫ p in Q, g p) =
      (∫ p in Q, |ρ₁ p.1 p.2 - ρ₂ p.1 p.2| * Φt p) +
        (∫ p in Q, kruzhkovEntropyFlux (ρ₁ p.1 p.2) (ρ₂ p.1 p.2) * Φu p) from
    integral_add hInt1_Q hInt2_Q, heq1, heq2] at hL_nn
  exact hL_nn

end DoublingOfVariables

end ProbabilityTheory
