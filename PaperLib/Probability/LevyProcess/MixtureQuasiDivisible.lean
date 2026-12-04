/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.KreinBerger
public import PaperLib.Probability.LevyProcess.DiscreteQuasiDivisible

import PaperLib.Analysis.Fourier.BohrTorusLog
import PaperLib.Analysis.Fourier.ComplexMeasureDecomposition
import PaperLib.Analysis.Fourier.MeasureConvolutionAlgebra
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Berger–Kutlu Criterion for Mixtures of Purely Atomic and Absolutely Continuous Distributions

Formalizes the separation lemma for discrete components of class-`Q` mixtures and the full
Berger–Kutlu characterization theorem for convex mixtures `μ = c_d μ_d + c_a μ_a` (`c_d > 0`,
`c_a ≥ 0`, `c_d + c_a = 1`) where `μ_d` is purely atomic and `μ_a ≪ volume`, all proved under
standard Lean axioms.

## Main declarations

* `ProbabilityTheory.discrete_charFun_inf_pos_of_mixture`: if a convex mixture
  `μ = c_d μ_d + c_a μ_a` with `c_d > 0` belongs to `Q`, then `0 < ⨅ t, ‖charFun μ_d t‖`.
* `ProbabilityTheory.isRationallyInfinitelyDivisible_iff_discrete_add_ac`: equivalence of
  `μ ∈ Q`, `0 < ⨅ t, ‖charFun μ t‖`, and `(∀ t, charFun μ t ≠ 0) ∧ 0 < ⨅ t, ‖charFun μ_d t‖`,
  together with the explicit Krein–Berger + Alexeev–Khartov exponential representation.
-/

public section

noncomputable section

open Complex DiscreteConvolution Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory
  Set Topology
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

/-! ### 1. Private helpers for mixtures, Bohr zeros, and Lévy integrability -/

section Helpers

private lemma isFiniteMeasure_ofReal_smul_local {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (c : ℝ) : IsFiniteMeasure (ENNReal.ofReal c • ρ) :=
  ⟨by rw [smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩

private lemma isProbabilityMeasure_mixture {μ μd μa : Measure ℝ}
    [IsProbabilityMeasure μd] [IsProbabilityMeasure μa]
    {cd ca : ℝ} (hcd : 0 ≤ cd) (hca : 0 ≤ ca) (hsum : cd + ca = 1)
    (hdecomp : μ = ENNReal.ofReal cd • μd + ENNReal.ofReal ca • μa) :
    IsProbabilityMeasure μ := by
  refine ⟨?_⟩
  rw [hdecomp, add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hcd hca, hsum, ENNReal.ofReal_one]

private lemma charFun_mixture_eq {μ μd μa : Measure ℝ}
    [IsProbabilityMeasure μd] [IsProbabilityMeasure μa]
    {cd ca : ℝ} (hcd : 0 ≤ cd) (hca : 0 ≤ ca)
    (hdecomp : μ = ENNReal.ofReal cd • μd + ENNReal.ofReal ca • μa) (t : ℝ) :
    charFun μ t = (cd : ℂ) * charFun μd t + (ca : ℂ) * charFun μa t := by
  have : IsFiniteMeasure (ENNReal.ofReal cd • μd) := isFiniteMeasure_ofReal_smul_local cd
  have : IsFiniteMeasure (ENNReal.ofReal ca • μa) := isFiniteMeasure_ofReal_smul_local ca
  let g : ℝ → ℂ := fun x ↦ Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)
  have hg_int (ν : Measure ℝ) [IsFiniteMeasure ν] : Integrable g ν :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦
      (Complex.norm_exp_ofReal_mul_I (t * x)).le)
  have hconv (ν : Measure ℝ) : charFun ν t = ∫ x, g x ∂ν := by
    simp only [charFun_apply_real, g]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by push_cast; ring_nf)
  conv_lhs => rw [hconv μ, hdecomp]
  rw [integral_add_measure (hg_int _) (hg_int _), ← hconv _, ← hconv _]
  simp only [charFun_apply_real, integral_smul_measure, ENNReal.toReal_ofReal hcd,
    ENNReal.toReal_ofReal hca, Complex.real_smul]

private lemma exists_bohrCharFun_eq_zero_of_iInf_eq_zero {μd : Measure ℝ}
    [IsProbabilityMeasure μd] (hd : IsPurelyAtomicMeasure μd)
    (h0 : (⨅ t : ℝ, ‖charFun μd t‖) = 0) :
    ∃ χ₀ : BohrReal, bohrCharFun μd χ₀ = 0 := by
  obtain ⟨χ₀, -, hχ₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_bohrCharFun hd).norm.continuousOn
  have hle : ‖bohrCharFun μd χ₀‖ ≤ ⨅ t : ℝ, ‖charFun μd t‖ := by
    refine le_ciInf fun t ↦ ?_
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have heq : bohrCharFun μd (BohrReal.realToBohr (t / (2 * Real.pi))) = charFun μd t := by
      rw [bohrCharFun_realToBohr hd, mul_div_cancel₀ _ hpi]
    exact (hχ₀ (Set.mem_univ _)).trans_eq (congrArg norm heq)
  rw [h0] at hle
  exact ⟨χ₀, norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))⟩

private lemma exists_radius_forall_norm_charFun_lt {μa : Measure ℝ} [IsFiniteMeasure μa]
    (ha : μa ≪ volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T < |t| → ‖charFun μa t‖ < ε := by
  have htend := tendsto_charFun_cocompact_of_absolutelyContinuous μa ha
  obtain ⟨K, hKc, hK⟩ := Filter.mem_cocompact.mp (htend (Metric.ball_mem_nhds 0 hε))
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max R 1, by positivity, fun t ht ↦ ?_⟩
  have htK : t ∉ K := fun hmem ↦ by
    have hball := hR hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
    linarith [le_max_left R 1]
  simpa [Metric.mem_ball, dist_zero_right] using hK htK

private lemma false_of_midpoint_convex_open_neg_pos {V : Set ℝ} (hVo : IsOpen V)
    (h0 : (0 : ℝ) ∉ V) (hmid : ∀ x ∈ V, ∀ y ∈ V, (x + y) / 2 ∈ V)
    {u v : ℝ} (hu : u ∈ V) (huneg : u < 0) (hv : v ∈ V) (hvpos : 0 < v) : False := by
  have hdyad : ∀ n : ℕ, ∀ k : ℕ, k ≤ 2 ^ n → ∀ x ∈ V, ∀ y ∈ V,
      (1 - (k : ℝ) / (2 : ℝ) ^ n) * x + ((k : ℝ) / (2 : ℝ) ^ n) * y ∈ V := by
    intro n
    induction n with
    | zero =>
      intro k hk x hx y hy
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hk) with rfl | rfl <;>
        [simpa using hx; simpa using hy]
    | succ n ih =>
      intro k hk x hx y hy
      have hp2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      by_cases hkn : k ≤ 2 ^ n
      · have hm := ih k hkn x hx y hy
        have heq : (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) * x + ((k : ℝ) / (2 : ℝ) ^ (n + 1)) * y =
            (x + ((1 - (k : ℝ) / (2 : ℝ) ^ n) * x + ((k : ℝ) / (2 : ℝ) ^ n) * y)) / 2 := by
          rw [pow_succ]; field_simp [hp2.ne']; ring
        rw [heq]; exact hmid x hx _ hm
      · have hk2 : 2 ^ n ≤ k := (Nat.lt_of_not_ge hkn).le
        have hkn' : k - 2 ^ n ≤ 2 ^ n := by
          have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
          omega
        have hm := ih (k - 2 ^ n) hkn' x hx y hy
        have hkcast : ((k - 2 ^ n : ℕ) : ℝ) = (k : ℝ) - (2 : ℝ) ^ n := by
          rw [Nat.cast_sub hk2]; push_cast; rfl
        have heq : (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) * x + ((k : ℝ) / (2 : ℝ) ^ (n + 1)) * y =
            (y + ((1 - ((k - 2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n) * x +
              (((k - 2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n) * y)) / 2 := by
          rw [hkcast, pow_succ]; field_simp [hp2.ne']; ring
        rw [heq]; exact hmid y hy _ hm
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVo u hu
  have hvu : 0 < v - u := by linarith
  let t₀ : ℝ := (-u) / (v - u)
  have ht₀_pos : 0 < t₀ := div_pos (neg_pos.mpr huneg) hvu
  have ht₀_lt : t₀ < 1 := (div_lt_one hvu).mpr (by linarith)
  have h1t₀ : 0 < 1 - t₀ := sub_pos.mpr ht₀_lt
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / t₀) ((v - u) / ((1 - t₀) * r)))
  have hn_two : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2n_gt1 : 1 / t₀ < (2 : ℝ) ^ n := (le_max_left _ _).trans_lt (hn.trans hn_two)
  have h2n_gt2 : (v - u) / ((1 - t₀) * r) < (2 : ℝ) ^ n :=
    (le_max_right _ _).trans_lt (hn.trans hn_two)
  have ht₀_mul : 1 < t₀ * (2 : ℝ) ^ n := by rwa [div_lt_iff₀' ht₀_pos] at h2n_gt1
  let k : ℕ := Nat.floor (t₀ * (2 : ℝ) ^ n)
  have hk_ge1 : 1 ≤ k := Nat.floor_pos.mpr ht₀_mul.le
  have hk_le : k ≤ 2 ^ n := by
    have hk_real : (k : ℝ) ≤ (2 : ℝ) ^ n :=
      (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left h2n_pos.le ht₀_lt.le)
    exact_mod_cast hk_real
  let t : ℝ := (k : ℝ) / (2 : ℝ) ^ n
  have ht_pos : 0 < t := div_pos (by exact_mod_cast hk_ge1) h2n_pos
  have ht_le : t ≤ t₀ := (div_le_iff₀ h2n_pos).mpr (Nat.floor_le (by positivity))
  have ht_sub : t₀ - t < 1 / (2 : ℝ) ^ n := by
    have hlt := (lt_div_iff₀ h2n_pos).mpr (Nat.lt_floor_add_one (t₀ * (2 : ℝ) ^ n))
    rw [add_div] at hlt
    change t₀ < t + 1 / (2 : ℝ) ^ n at hlt
    linarith
  have h1t : 0 < 1 - t := by linarith
  let u' : ℝ := -(t / (1 - t)) * v
  have hcomb0 : (1 - t) * u' + t * v = 0 := by
    dsimp [u']; field_simp [h1t.ne']; ring
  have ht₀_comb : (1 - t₀) * u + t₀ * v = 0 := by
    dsimp [t₀]; field_simp [hvu.ne']; ring
  have hdiff_id : (u' - u) * (1 - t) = (t₀ - t) * (v - u) := by
    dsimp [u', t₀]; field_simp [h1t.ne', hvu.ne']; ring
  have hdist : dist u' u < r := by
    rw [Real.dist_eq]
    have hdiv : u' - u = (t₀ - t) * (v - u) / (1 - t) := (eq_div_iff h1t.ne').mpr hdiff_id
    have hnonneg : 0 ≤ u' - u := by
      rw [hdiv]; exact div_nonneg (mul_nonneg (by linarith) hvu.le) h1t.le
    rw [abs_of_nonneg hnonneg, hdiv]
    calc (t₀ - t) * (v - u) / (1 - t)
        < (1 / (2 : ℝ) ^ n) * (v - u) / (1 - t) :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_right ht_sub hvu) h1t
      _ ≤ (1 / (2 : ℝ) ^ n) * (v - u) / (1 - t₀) :=
          div_le_div_of_nonneg_left (by positivity) h1t₀ (by linarith)
      _ = (v - u) / ((1 - t₀) * (2 : ℝ) ^ n) := by
          rw [one_div_mul_eq_div, div_div, mul_comm ((2 : ℝ) ^ n)]
      _ < r := by
          rw [div_lt_iff₀ (mul_pos h1t₀ h2n_pos)]
          have hgt := (div_lt_iff₀ (mul_pos h1t₀ hr)).mp h2n_gt2
          linarith
  exact h0 (hcomb0 ▸ hdyad n k hk_le u' (hball (Metric.mem_ball.mpr hdist)) v hv)

private lemma integrable_exp_neg_abs_mix : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) volume := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_exp_Iic 0).congr_fun
    (fun x (hx : x ≤ 0) ↦ by simp [abs_of_nonpos hx]) measurableSet_Iic).union
    ((integrableOn_exp_neg_Ioi 0).congr_fun
      (fun x (hx : 0 < x) ↦ by simp [abs_of_pos hx]) measurableSet_Ioi)

private lemma measurable_kreinIndexDensity_mix : Measurable MeasureTheory.kreinIndexDensity := by
  rw [show MeasureTheory.kreinIndexDensity = fun x : ℝ ↦ if x = 0 then 0 else Real.exp (-|x|) / x
    from funext MeasureTheory.kreinIndexDensity_apply]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

private lemma min_one_sq_mul_abs_krein_le (x : ℝ) :
    min (1 : ℝ) (x ^ 2) * |MeasureTheory.kreinIndexDensity x| ≤ Real.exp (-|x|) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [MeasureTheory.kreinIndexDensity_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx,
      abs_div, abs_of_pos (Real.exp_pos _)]
    rcases le_or_gt |x| 1 with hx1 | hx1
    · have h2 : x ^ 2 / |x| = |x| := by
        rw [← sq_abs, sq, mul_div_cancel_right₀ _ (abs_pos.mpr hx).ne']
      calc min (1 : ℝ) (x ^ 2) * (Real.exp (-|x|) / |x|)
          ≤ x ^ 2 * (Real.exp (-|x|) / |x|) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = (x ^ 2 / |x|) * Real.exp (-|x|) := by ring
        _ = |x| * Real.exp (-|x|) := by rw [h2]
        _ ≤ 1 * Real.exp (-|x|) := mul_le_mul_of_nonneg_right hx1 (Real.exp_pos _).le
        _ = Real.exp (-|x|) := one_mul _
    · exact (mul_le_mul (min_le_left _ _) (div_le_self (Real.exp_pos _).le hx1.le)
        (by positivity) zero_le_one).trans_eq (one_mul _)

private lemma abs_div_one_add_sq_mul_krein_le (x : ℝ) :
    |x / (1 + x ^ 2) * MeasureTheory.kreinIndexDensity x| ≤ Real.exp (-|x|) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [MeasureTheory.kreinIndexDensity_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    have hden : (0 : ℝ) < 1 + x ^ 2 := by positivity
    rw [show x / (1 + x ^ 2) * (Real.exp (-|x|) / x) = Real.exp (-|x|) / (1 + x ^ 2) by
        field_simp [hx, hden.ne'],
      abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hden]
    exact div_le_self (Real.exp_pos _).le (by linarith [sq_nonneg x])

private lemma abs_div_one_add_sq_le_one (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + x ^ 2)]
  refine div_le_one_of_le₀ ?_ (by positivity)
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

private lemma isLevyMeasure_withDensity_pos {g : ℝ → ℝ} (hg : Measurable g)
    (hint : Integrable (fun x : ℝ ↦ min (1 : ℝ) (x ^ 2) * |g x|) volume) :
    IsLevyMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (max (g x) 0))) := by
  refine ⟨?_, ?_⟩
  · rw [withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]
  · have hm : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (max (g x) 0)) volume :=
      (hg.max measurable_const).ennreal_ofReal.aemeasurable
    have hm_fun : AEMeasurable (fun a : ℝ ↦ ENNReal.ofReal (min (‖a‖ ^ 2) 1)) volume :=
      ((continuous_norm.pow 2).min continuous_const).measurable.ennreal_ofReal.aemeasurable
    rw [lintegral_withDensity_eq_lintegral_mul₀ hm hm_fun]
    simp only [Pi.mul_apply]
    have hle : (∫⁻ a : ℝ, ENNReal.ofReal (max (g a) 0) * ENNReal.ofReal (min (‖a‖ ^ 2) 1)) ≤
        ∫⁻ a : ℝ, ‖min (1 : ℝ) (a ^ 2) * |g a|‖ₑ := by
      refine lintegral_mono fun a ↦ ?_
      rw [← ENNReal.ofReal_mul (le_max_right _ _), Real.eNorm_eq_ofReal
        (mul_nonneg (le_min zero_le_one (sq_nonneg a)) (abs_nonneg _))]
      exact ENNReal.ofReal_le_ofReal <| by
        rw [Real.norm_eq_abs, sq_abs, min_comm, mul_comm]
        exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _))
          (le_min zero_le_one (sq_nonneg a))
    exact hle.trans_lt hint.2

private lemma isLevyMeasure_withDensity_integrable {g : ℝ → ℝ} (hg : Measurable g)
    (hint : Integrable g volume) :
    IsLevyMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (max (g x) 0))) := by
  refine isLevyMeasure_withDensity_pos hg ((hint.norm).mono'
    ((continuous_const.min (continuous_pow 2)).aestronglyMeasurable.mul
      (continuous_abs.measurable.comp hg).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_min zero_le_one (sq_nonneg x)), abs_abs,
    Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _)

private lemma integral_levyKernel1D_withDensity_sub {g : ℝ → ℝ} (t : ℝ) (hg : Measurable g)
    (hcomp : Integrable (fun x : ℝ ↦ (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1) *
      (g x : ℂ)) volume)
    (hdrift : Integrable (fun x : ℝ ↦ g x * (x / (1 + x ^ 2))) volume) :
    (∫ x, levyKernel1D t x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (max (g x) 0)))) -
        (∫ x, levyKernel1D t x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (max (-g x) 0)))) =
      (∫ x, (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1) * (g x : ℂ)) -
        Complex.ofReal (∫ x, g x * (x / (1 + x ^ 2))) * (t : ℂ) * Complex.I := by
  let gp : ℝ → ℝ := fun x ↦ max (g x) 0
  let gm : ℝ → ℝ := fun x ↦ max (-g x) 0
  have hgp_m : Measurable gp := hg.max measurable_const
  have hgm_m : Measurable gm := hg.neg.max measurable_const
  have hker_int (f : ℝ → ℝ) (hf_m : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
      ∫ x, levyKernel1D t x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) =
        ∫ x, (f x : ℂ) * levyKernel1D t x := by
    have hfin : ∀ᵐ x ∂volume, ENNReal.ofReal (f x) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul (hf_m.ennreal_ofReal) hfin]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hf0 x), Complex.real_smul]
  rw [hker_int gp hgp_m (fun x ↦ le_max_right _ _),
    hker_int gm hgm_m (fun x ↦ le_max_right _ _)]
  have hg_ker_int : Integrable (fun x : ℝ ↦ (g x : ℂ) * levyKernel1D t x) volume := by
    refine ((hcomp).sub (((hdrift.ofReal).mul_const (t : ℂ)).mul_const Complex.I)).congr
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.sub_apply]; rw [levyKernel1D_def]; push_cast
    simp only [sub_mul, one_mul, mul_sub, mul_one, div_eq_mul_inv]
    simp only [mul_assoc, mul_left_comm, mul_comm]; rfl
  have hgp_ker_int : Integrable (fun x : ℝ ↦ (gp x : ℂ) * levyKernel1D t x) volume := by
    refine hg_ker_int.norm.mono'
      (((Complex.continuous_ofReal.measurable.comp hgp_m).mul
        (continuous_levyKernel1D t).measurable).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    dsimp [gp]; rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hgm_ker_int : Integrable (fun x : ℝ ↦ (gm x : ℂ) * levyKernel1D t x) volume := by
    refine hg_ker_int.norm.mono'
      (((Complex.continuous_ofReal.measurable.comp hgm_m).mul
        (continuous_levyKernel1D t).measurable).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    dsimp [gm]; rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  rw [← integral_sub hgp_ker_int hgm_ker_int]
  have hdiff_fun : (fun x : ℝ ↦ (gp x : ℂ) * levyKernel1D t x - (gm x : ℂ) * levyKernel1D t x) =
      fun x : ℝ ↦ (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1) * (g x : ℂ) -
        (((g x * (x / (1 + x ^ 2)) : ℝ) : ℂ) * (t : ℂ) * Complex.I) := funext fun x ↦ by
    have hg_eq : gp x - gm x = g x := by
      rcases le_or_gt 0 (g x) with hx | hx
      · simp [gp, gm, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
      · simp [gp, gm, max_eq_right hx.le, max_eq_left (neg_pos.mpr hx).le]
    rw [← sub_mul, ← Complex.ofReal_sub, hg_eq, levyKernel1D_def]; push_cast; ring
  have h_driftC : Integrable (fun x : ℝ ↦
      ((g x * (x / (1 + x ^ 2)) : ℝ) : ℂ) * (t : ℂ) * Complex.I) volume :=
    ((hdrift.ofReal).mul_const (t : ℂ)).mul_const Complex.I
  rw [hdiff_fun, show (∫ x, (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1) * (g x : ℂ) -
      ((g x * (x / (1 + x ^ 2)) : ℝ) : ℂ) * (t : ℂ) * Complex.I) =
      (∫ x, (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1) * (g x : ℂ)) -
        ∫ x, ((g x * (x / (1 + x ^ 2)) : ℝ) : ℂ) * (t : ℂ) * Complex.I from
      integral_sub hcomp h_driftC]
  congr 1
  rw [integral_mul_const, integral_mul_const]
  have hofR : ∫ x : ℝ, ((g x * (x / (1 + x ^ 2)) : ℝ) : ℂ) =
      Complex.ofReal (∫ x : ℝ, g x * (x / (1 + x ^ 2))) := by
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hdrift
  rw [hofR]

private lemma ae_eq_zero_of_withDensity_pos_eq_neg {f : ℝ → ℝ} (hf_m : Measurable f)
    (hf_int : Integrable f volume)
    (heq : volume.withDensity (fun x ↦ ENNReal.ofReal (max (f x) 0)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (max (-f x) 0))) :
    f =ᵐ[volume] 0 := by
  refine hf_int.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs hvols ↦ ?_
  let fp : ℝ → ℝ := fun x ↦ max (f x) 0
  let fm : ℝ → ℝ := fun x ↦ max (-f x) 0
  have hfp_int : Integrable fp volume := by
    refine hf_int.norm.mono' (hf_m.max measurable_const).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    change |max (f x) 0| ≤ |f x|
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hfm_int : Integrable fm volume := by
    refine hf_int.norm.mono' (hf_m.neg.max measurable_const).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    change |max (-f x) 0| ≤ |f x|
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have hset_eq : (∫ x in s, fp x) = ∫ x in s, fm x := by
    have hL : ENNReal.ofReal (∫ x in s, fp x) =
        (volume.withDensity (fun x ↦ ENNReal.ofReal (fp x))) s := by
      rw [ofReal_integral_eq_lintegral_ofReal hfp_int.integrableOn
        (ae_of_all _ fun _ ↦ le_max_right _ _), withDensity_apply _ hs]
    have hR : ENNReal.ofReal (∫ x in s, fm x) =
        (volume.withDensity (fun x ↦ ENNReal.ofReal (fm x))) s := by
      rw [ofReal_integral_eq_lintegral_ofReal hfm_int.integrableOn
        (ae_of_all _ fun _ ↦ le_max_right _ _), withDensity_apply _ hs]
    have hLR : ENNReal.ofReal (∫ x in s, fp x) = ENNReal.ofReal (∫ x in s, fm x) := by
      rw [hL, hR, heq]
    have hp0 : 0 ≤ ∫ x in s, fp x := setIntegral_nonneg hs fun _ _ ↦ le_max_right _ _
    have hm0 : 0 ≤ ∫ x in s, fm x := setIntegral_nonneg hs fun _ _ ↦ le_max_right _ _
    exact (ENNReal.ofReal_eq_ofReal_iff hp0 hm0).mp hLR
  have hf_split : f = fun x ↦ fp x - fm x := funext fun x ↦ by
    rcases le_or_gt 0 (f x) with hx | hx
    · simp [fp, fm, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · simp [fp, fm, max_eq_right hx.le, max_eq_left (neg_pos.mpr hx).le]
  rw [hf_split, integral_sub hfp_int.integrableOn hfm_int.integrableOn, hset_eq, sub_self]

end Helpers

/-! ### 2. Separation lemma for discrete parts of class-`Q` mixtures -/

/-- **Separation of the discrete component in a class-`Q` mixture**: if
`μ = c_d • μ_d + c_a • μ_a` with `c_d > 0`, `c_a ≥ 0`, `c_d + c_a = 1`, `μ_d` purely atomic,
`μ_a ≪ volume`, and `μ ∈ Q`, then `0 < ⨅ t : ℝ, ‖charFun μ_d t‖`. -/
theorem discrete_charFun_inf_pos_of_mixture
    {μ μd μa : Measure ℝ} [IsProbabilityMeasure μd] [IsProbabilityMeasure μa]
    {cd ca : ℝ} (hcd : 0 < cd) (hca : 0 ≤ ca) (hsum : cd + ca = 1)
    (hdecomp : μ = ENNReal.ofReal cd • μd + ENNReal.ofReal ca • μa)
    (hd : IsPurelyAtomicMeasure μd) (ha : μa ≪ volume)
    (hQ : IsRationallyInfinitelyDivisible μ) :
    0 < ⨅ t : ℝ, ‖charFun μd t‖ := by
  have : IsProbabilityMeasure μ := isProbabilityMeasure_mixture hcd.le hca hsum hdecomp
  by_contra hnot
  have hinf0 : (⨅ t : ℝ, ‖charFun μd t‖) = 0 :=
    le_antisymm (not_lt.mp hnot) (Real.iInf_nonneg fun _ ↦ norm_nonneg _)
  obtain ⟨χ₀, hχ₀⟩ := exists_bohrCharFun_eq_zero_of_iInf_eq_zero hd hinf0
  let ψ : ℝ → ℂ := fun s ↦ bohrCharFun μd (χ₀ * BohrReal.realToBohr s)
  let V : Set ℝ := {s : ℝ | ψ s ≠ 0}
  have hψ_cont : Continuous ψ :=
    (continuous_bohrCharFun hd).comp (continuous_const.mul BohrReal.continuous_realToBohr)
  have hV_open : IsOpen V := isOpen_ne.preimage hψ_cont
  have h0_notV : (0 : ℝ) ∉ V := by
    change ¬ (ψ 0 ≠ 0)
    rw [not_not]
    change bohrCharFun μd (χ₀ * BohrReal.realToBohr 0) = 0
    rw [BohrReal.realToBohr_zero, mul_one, hχ₀]
  have hV_ne : V.Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    have hψ0 : ∀ s : ℝ, ψ s = 0 := fun s ↦ by
      by_contra hne
      have hs : s ∈ V := hne
      rw [hEmpty] at hs; exact hs
    let T_set : Set BohrReal := {χ : BohrReal | bohrCharFun μd χ = 0}
    have hT_closed : IsClosed T_set := isClosed_eq (continuous_bohrCharFun hd) continuous_const
    have hDense : Dense (Set.range fun s : ℝ ↦ χ₀ * BohrReal.realToBohr s) :=
      ((Homeomorph.mulLeft χ₀).surjective.denseRange.comp BohrReal.denseRange_realToBohr
        (Homeomorph.mulLeft χ₀).continuous)
    have hSub : (Set.range fun s : ℝ ↦ χ₀ * BohrReal.realToBohr s) ⊆ T_set := by
      rintro _ ⟨s, rfl⟩; exact hψ0 s
    have h1 : (1 : BohrReal) ∈ T_set := hT_closed.closure_subset_iff.mpr hSub (hDense 1)
    change bohrCharFun μd 1 = 0 at h1
    rw [bohrCharFun_one hd] at h1
    exact one_ne_zero h1
  obtain ⟨s₁, hs₁⟩ := hV_ne
  let Upos : Set BohrReal := {φ : BohrReal | bohrCharFun μd (χ₀ * φ) ≠ 0}
  have hUpos_open : IsOpen Upos :=
    isOpen_ne.preimage ((continuous_bohrCharFun hd).comp (continuous_const.mul continuous_id))
  obtain ⟨v, hv_pos, hv_mem⟩ :=
    exists_gt_realToBohr_mem (BohrReal.realToBohr s₁) hUpos_open hs₁ 0
  let Uneg : Set BohrReal := {φ : BohrReal | bohrCharFun μd (χ₀ * φ⁻¹) ≠ 0}
  have hUneg_open : IsOpen Uneg := isOpen_ne.preimage
    ((continuous_bohrCharFun hd).comp (continuous_const.mul continuous_inv))
  have hs₁_neg : BohrReal.realToBohr (-s₁) ∈ Uneg := by
    change bohrCharFun μd (χ₀ * (BohrReal.realToBohr (-s₁))⁻¹) ≠ 0
    rwa [BohrReal.realToBohr_neg, inv_inv]
  obtain ⟨w, hw_pos, hw_mem⟩ :=
    exists_gt_realToBohr_mem (BohrReal.realToBohr (-s₁)) hUneg_open hs₁_neg 0
  have hu_mem : -w ∈ V := by
    change bohrCharFun μd (χ₀ * BohrReal.realToBohr (-w)) ≠ 0
    rw [BohrReal.realToBohr_neg]; exact hw_mem
  have hex_jump : ∃ s₀ ∉ V, ∃ τ : ℝ, s₀ - τ ∈ V ∧ s₀ + τ ∈ V := by
    by_contra hno
    push Not at hno
    have hmid : ∀ x ∈ V, ∀ y ∈ V, (x + y) / 2 ∈ V := fun x hx y hy ↦ by
      by_contra hnotm
      have hbad := hno ((x + y) / 2) hnotm ((y - x) / 2)
      rw [show (x + y) / 2 - (y - x) / 2 = x by ring,
        show (x + y) / 2 + (y - x) / 2 = y by ring] at hbad
      exact (hbad hx) hy
    exact false_of_midpoint_convex_open_neg_pos hV_open h0_notV hmid hu_mem
      (neg_lt_zero.mpr hw_pos) hv_mem hv_pos
  obtain ⟨s₀, hs₀, τ, hm_sub, hm_add⟩ := hex_jump
  let χ₁ : BohrReal := χ₀ * BohrReal.realToBohr s₀
  have hχ₁_0 : bohrCharFun μd χ₁ = 0 := not_not.mp hs₀
  have hχ₁_sub : bohrCharFun μd (χ₁ * (BohrReal.realToBohr τ)⁻¹) ≠ 0 := by
    change bohrCharFun μd ((χ₀ * BohrReal.realToBohr s₀) * (BohrReal.realToBohr τ)⁻¹) ≠ 0
    rw [mul_assoc, ← BohrReal.realToBohr_neg, ← BohrReal.realToBohr_add, ← sub_eq_add_neg]
    exact hm_sub
  have hχ₁_add : bohrCharFun μd (χ₁ * BohrReal.realToBohr τ) ≠ 0 := by
    change bohrCharFun μd ((χ₀ * BohrReal.realToBohr s₀) * BohrReal.realToBohr τ) ≠ 0
    rw [mul_assoc, ← BohrReal.realToBohr_add]
    exact hm_add
  let A : ℝ := min ‖bohrCharFun μd (χ₁ * (BohrReal.realToBohr τ)⁻¹)‖
    ‖bohrCharFun μd (χ₁ * BohrReal.realToBohr τ)‖
  have hA_pos : 0 < A := lt_min (norm_pos_iff.mpr hχ₁_sub) (norm_pos_iff.mpr hχ₁_add)
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_bound_charFun_sub_mul_add_div_sq hQ (2 * Real.pi * τ)
  let r₁ : ℝ := min (A / 2) (cd * A / (4 * (ca + 1)))
  let r₂ : ℝ := (cd * A / 4) / (Real.sqrt C * (cd + ca) + 1)
  let η : ℝ := min r₁ r₂
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  obtain ⟨R₁, -, hR₁⟩ := exists_radius_forall_norm_charFun_lt ha hη_pos
  let U : Set BohrReal :=
    {χ : BohrReal | ‖bohrCharFun μd χ‖ < η} ∩
      {χ : BohrReal | A / 2 < ‖bohrCharFun μd (χ * (BohrReal.realToBohr τ)⁻¹)‖} ∩
      {χ : BohrReal | A / 2 < ‖bohrCharFun μd (χ * BohrReal.realToBohr τ)‖}
  have hUo : IsOpen U :=
    ((isOpen_lt (continuous_bohrCharFun hd).norm continuous_const).inter
      (isOpen_lt continuous_const ((continuous_bohrCharFun hd).comp
        (continuous_id.mul continuous_const)).norm)).inter
      (isOpen_lt continuous_const ((continuous_bohrCharFun hd).comp
        (continuous_id.mul continuous_const)).norm)
  have hUmem : χ₁ ∈ U := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change ‖bohrCharFun μd χ₁‖ < η; rw [hχ₁_0, norm_zero]; exact hη_pos
    · change A / 2 < ‖bohrCharFun μd (χ₁ * (BohrReal.realToBohr τ)⁻¹)‖
      exact lt_of_lt_of_le (half_lt_self hA_pos) (min_le_left _ _)
    · change A / 2 < ‖bohrCharFun μd (χ₁ * BohrReal.realToBohr τ)‖
      exact lt_of_lt_of_le (half_lt_self hA_pos) (min_le_right _ _)
  let R : ℝ := (R₁ + 2 * Real.pi * |τ|) / (2 * Real.pi) + 1
  obtain ⟨q, hq_gt, hq_mem⟩ := exists_gt_realToBohr_mem χ₁ hUo hUmem R
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2piq : R₁ + 2 * Real.pi * |τ| < 2 * Real.pi * q := by
    have := (div_lt_iff₀' h2pi_pos).mp (lt_trans (lt_add_one _) hq_gt)
    linarith
  have ha0 : ‖charFun μa (2 * Real.pi * q)‖ < η :=
    hR₁ _ (by
      have h2p_neg : 0 ≤ 2 * Real.pi * |τ| := by positivity
      exact lt_of_le_of_lt (by linarith) (h2piq.trans_le (le_abs_self (2 * Real.pi * q))))
  have ha_sub : ‖charFun μa (2 * Real.pi * q - 2 * Real.pi * τ)‖ < η :=
    hR₁ _ (by
      have hle1 : 2 * Real.pi * (-|τ|) ≤ -(2 * Real.pi * τ) := by
        nlinarith [abs_le.mp (le_refl |τ|), le_abs_self τ, neg_le_abs τ, Real.pi_pos]
      have hpos : R₁ < 2 * Real.pi * q - 2 * Real.pi * τ := by
        have := neg_le_abs τ
        nlinarith [Real.pi_pos]
      exact hpos.trans_le (le_abs_self _))
  have ha_add : ‖charFun μa (2 * Real.pi * q + 2 * Real.pi * τ)‖ < η :=
    hR₁ _ (by
      have hpos : R₁ < 2 * Real.pi * q + 2 * Real.pi * τ := by
        have := neg_le_abs τ
        nlinarith [Real.pi_pos]
      exact hpos.trans_le (le_abs_self _))
  have hd0 : ‖charFun μd (2 * Real.pi * q)‖ < η := by
    rw [← bohrCharFun_realToBohr hd]; exact hq_mem.1.1
  have hd_sub : A / 2 < ‖charFun μd (2 * Real.pi * q - 2 * Real.pi * τ)‖ := by
    have heq : charFun μd (2 * Real.pi * q - 2 * Real.pi * τ) =
        bohrCharFun μd (BohrReal.realToBohr q * (BohrReal.realToBohr τ)⁻¹) := by
      rw [← BohrReal.realToBohr_neg, ← BohrReal.realToBohr_add, bohrCharFun_realToBohr hd]
      congr 1; ring
    rw [heq]; exact hq_mem.1.2
  have hd_add : A / 2 < ‖charFun μd (2 * Real.pi * q + 2 * Real.pi * τ)‖ := by
    have heq : charFun μd (2 * Real.pi * q + 2 * Real.pi * τ) =
        bohrCharFun μd (BohrReal.realToBohr q * BohrReal.realToBohr τ) := by
      rw [← BohrReal.realToBohr_add, bohrCharFun_realToBohr hd]
      congr 1; ring
    rw [heq]; exact hq_mem.2
  have hcaη : ca * η < cd * A / 4 := by
    have hη1 : η ≤ cd * A / (4 * (ca + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    calc ca * η ≤ ca * (cd * A / (4 * (ca + 1))) := mul_le_mul_of_nonneg_left hη1 hca
      _ < (ca + 1) * (cd * A / (4 * (ca + 1))) :=
          mul_lt_mul_of_pos_right (lt_add_one ca) (by positivity)
      _ = cd * A / 4 := by field_simp [(by linarith : ca + 1 ≠ 0)]
  have hμ0 : ‖charFun μ (2 * Real.pi * q)‖ ≤ (cd + ca) * η := by
    rw [charFun_mixture_eq hcd.le hca hdecomp]
    calc ‖(cd : ℂ) * charFun μd (2 * Real.pi * q) + (ca : ℂ) * charFun μa (2 * Real.pi * q)‖
        ≤ ‖(cd : ℂ) * charFun μd (2 * Real.pi * q)‖ +
            ‖(ca : ℂ) * charFun μa (2 * Real.pi * q)‖ := norm_add_le _ _
      _ = cd * ‖charFun μd (2 * Real.pi * q)‖ + ca * ‖charFun μa (2 * Real.pi * q)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hcd.le, Real.norm_of_nonneg hca]
      _ ≤ cd * η + ca * η := add_le_add
            (mul_le_mul_of_nonneg_left hd0.le hcd.le) (mul_le_mul_of_nonneg_left ha0.le hca)
      _ = (cd + ca) * η := by ring
  have hμ_sub : cd * A / 4 ≤ ‖charFun μ (2 * Real.pi * q - 2 * Real.pi * τ)‖ := by
    rw [charFun_mixture_eq hcd.le hca hdecomp]
    have htri := norm_sub_norm_le ((cd : ℂ) * charFun μd (2 * Real.pi * q - 2 * Real.pi * τ))
      (-((ca : ℂ) * charFun μa (2 * Real.pi * q - 2 * Real.pi * τ)))
    rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hcd.le, Real.norm_of_nonneg hca] at htri
    have hlow : cd * (A / 2) - ca * η ≤
        cd * ‖charFun μd (2 * Real.pi * q - 2 * Real.pi * τ)‖ -
          ca * ‖charFun μa (2 * Real.pi * q - 2 * Real.pi * τ)‖ := by
      linarith [mul_le_mul_of_nonneg_left hd_sub.le hcd.le,
        mul_le_mul_of_nonneg_left ha_sub.le hca]
    linarith [htri, hlow]
  have hμ_add : cd * A / 4 ≤ ‖charFun μ (2 * Real.pi * q + 2 * Real.pi * τ)‖ := by
    rw [charFun_mixture_eq hcd.le hca hdecomp]
    have htri := norm_sub_norm_le ((cd : ℂ) * charFun μd (2 * Real.pi * q + 2 * Real.pi * τ))
      (-((ca : ℂ) * charFun μa (2 * Real.pi * q + 2 * Real.pi * τ)))
    rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hcd.le, Real.norm_of_nonneg hca] at htri
    have hlow : cd * (A / 2) - ca * η ≤
        cd * ‖charFun μd (2 * Real.pi * q + 2 * Real.pi * τ)‖ -
          ca * ‖charFun μa (2 * Real.pi * q + 2 * Real.pi * τ)‖ := by
      linarith [mul_le_mul_of_nonneg_left hd_add.le hcd.le,
        mul_le_mul_of_nonneg_left ha_add.le hca]
    linarith [htri, hlow]
  have hratio := hC_bd (2 * Real.pi * q)
  have hne0 : charFun μ (2 * Real.pi * q) ≠ 0 :=
    hQ.charFun_ne_zero (2 * Real.pi * q)
  rw [norm_div, norm_mul, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hne0) 2)] at hratio
  have hprod_ge : (cd * A / 4) ^ 2 ≤
      ‖charFun μ (2 * Real.pi * q - 2 * Real.pi * τ)‖ *
        ‖charFun μ (2 * Real.pi * q + 2 * Real.pi * τ)‖ := by
    rw [sq]; exact mul_le_mul hμ_sub hμ_add (by positivity) (norm_nonneg _)
  have hsq_le : ‖charFun μ (2 * Real.pi * q)‖ ^ 2 ≤ ((cd + ca) * η) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hμ0 2
  have hbig : C * ((cd + ca) * η) ^ 2 < (cd * A / 4) ^ 2 := by
    have hη2 : η ≤ r₂ := min_le_right _ _
    have hr2_lt : (cd + ca) * η * Real.sqrt C < cd * A / 4 := by
      have hden : (0 : ℝ) < Real.sqrt C * (cd + ca) + 1 := by positivity
      calc (cd + ca) * η * Real.sqrt C
          ≤ (cd + ca) * r₂ * Real.sqrt C := by gcongr
        _ = (cd * A / 4) * ((Real.sqrt C * (cd + ca)) / (Real.sqrt C * (cd + ca) + 1)) := by
            dsimp [r₂]; ring
        _ < (cd * A / 4) * 1 := by
            gcongr; rw [div_lt_one hden]; linarith
        _ = cd * A / 4 := mul_one _
    have hsq := pow_lt_pow_left₀ hr2_lt (by positivity) (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt hC_pos.le] at hsq
    linarith
  nlinarith

/-! ### 3. Berger–Kutlu criterion for discrete + absolutely continuous mixtures -/

section BergerKutlu

private lemma discrete_add_ac_repr_and_Q_of_ne_zero_and_inf_pos
    {μ μd μa : Measure ℝ} [IsProbabilityMeasure μd] [IsProbabilityMeasure μa]
    {cd ca : ℝ} (hcd : 0 < cd) (hca : 0 ≤ ca) (hsum : cd + ca = 1)
    (hdecomp : μ = ENNReal.ofReal cd • μd + ENNReal.ofReal ca • μa)
    (hd : IsPurelyAtomicMeasure μd) (ha : μa ≪ volume)
    (hne : ∀ t : ℝ, charFun μ t ≠ 0) (hinf_d : 0 < ⨅ t : ℝ, ‖charFun μd t‖) :
    IsRationallyInfinitelyDivisible μ ∧
      ∃ γ₀ ∈ AddSubgroup.closure {x : ℝ | μd {x} ≠ 0},
        ∃ lam : ℝ → ℝ,
          (∀ u ∉ (AddSubgroup.closure {x : ℝ | μd {x} ≠ 0} : Set ℝ) \ {0}, lam u = 0) ∧
          Summable (fun u ↦ |lam u|) ∧
          ∃ v : ℝ → ℝ, Integrable v volume ∧ (ca = 0 → v = 0) ∧
            ∃ m : ℤ, (ca = 0 → m = 0) ∧
              ∀ t : ℝ, charFun μ t = Complex.exp (
                (γ₀ : ℂ) * (t : ℂ) * Complex.I +
                  ∑' u : ℝ, (lam u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1) +
                  ∫ x : ℝ, (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1) *
                    ((v x : ℂ) + (m : ℂ) * MeasureTheory.kreinIndexDensity x)) := by
  have : IsProbabilityMeasure μ := isProbabilityMeasure_mixture hcd.le hca hsum hdecomp
  have hAK := isRationallyInfinitelyDivisible_iff_discrete_levy hd
  obtain ⟨γ₀, hγ₀, lam, hlam_supp, hlam_sum, hfd_cf⟩ := hAK.2 (hAK.1.mpr hinf_d)
  have hlam0 : lam 0 = 0 := hlam_supp 0 (fun h ↦ h.2 rfl)
  rcases eq_or_lt_of_le hca with hca0 | hca_pos
  · have hμ_eq : μ = μd := by
      have hcd1 : cd = 1 := by linarith
      rw [hdecomp, hca0.symm, hcd1, ENNReal.ofReal_zero, ENNReal.ofReal_one, zero_smul, one_smul,
        add_zero]
    have hQ : IsRationallyInfinitelyDivisible μ := by
      rw [hμ_eq]
      exact isRationallyInfinitelyDivisible_of_discrete_levy γ₀ lam hlam0 hlam_sum hfd_cf
    refine ⟨hQ, γ₀, hγ₀, lam, hlam_supp, hlam_sum, 0, integrable_zero _ _ _, fun _ ↦ rfl, 0,
      fun _ ↦ rfl, fun t ↦ ?_⟩
    rw [hμ_eq, hfd_cf t]
    simp
  · have hlam_mem : Memℓp (fun u : ℝ ↦ (lam u : ℂ)) 1 := memℓp_gen <| by
      simpa [ENNReal.toReal_one, Real.rpow_one, Complex.norm_real] using hlam_sum
    let lamElem : AddLpOneAlgebra ℝ := AddLpOneAlgebra.toConv ⟨fun u ↦ (lam u : ℂ), hlam_mem⟩
    let lamSum : ℂ := ∑' u : ℝ, (lam u : ℂ)
    let gd : AddLpOneAlgebra ℝ :=
      AddLpOneAlgebra.single (-γ₀) (Complex.exp lamSum) * NormedSpace.exp (-lamElem)
    have hsum_lamC : Summable fun u : ℝ ↦ (lam u : ℂ) := by
      simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.summable
        (Summable.of_norm_bounded hlam_sum fun u ↦ (Real.norm_eq_abs _).le)
    let Φ (t : ℝ) : AddLpOneAlgebra ℝ →ₐ[ℂ] ℂ :=
      (ConvMeasureAlgebra.fourierStieltjesAlgHom t).comp
        ConvMeasureAlgebra.discreteToConvMeasureAlgebra
    have hΦ_norm (t : ℝ) (b : AddLpOneAlgebra ℝ) : ‖Φ t b‖ ≤ ‖b‖ := by
      change ‖ConvMeasureAlgebra.fourierStieltjesAlgHom t
        (ConvMeasureAlgebra.discreteToConvMeasureAlgebra b)‖ ≤ ‖b‖
      exact (ConvMeasureAlgebra.norm_fourierStieltjesAlgHom_le t _).trans_eq
        (ConvMeasureAlgebra.norm_discreteToConvMeasureAlgebra b)
    have hgd_ft (t : ℝ) : Φ t gd = (charFun μd t)⁻¹ := by
      have hlam_t : Summable fun u : ℝ ↦ (lam u : ℂ) * Complex.exp ((t * u : ℝ) * Complex.I) := by
        refine Summable.of_norm_bounded hlam_sum fun u ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hφ_exp : Φ t (NormedSpace.exp (-lamElem)) =
          Complex.exp (-∑' u : ℝ, (lam u : ℂ) * Complex.exp ((t * u : ℝ) * Complex.I)) := by
        let AlgebraQ : Algebra ℚ (AddLpOneAlgebra ℝ) := Algebra.restrictScalars ℚ ℂ _
        let ScalarQ : IsScalarTower ℚ ℂ (AddLpOneAlgebra ℝ) :=
          IsScalarTower.restrictScalars ℚ ℂ _
        let NormedQ : NormedAlgebra ℚ (AddLpOneAlgebra ℝ) :=
          NormedAlgebra.restrictScalars ℚ ℂ _
        rw [NormedSpace.map_exp (Φ t)
          (AddMonoidHomClass.continuous_of_bound (Φ t).toAddMonoidHom 1
            (fun b ↦ (hΦ_norm t b).trans_eq (one_mul _).symm)) (-lamElem),
          ← Complex.exp_eq_exp_ℂ, map_neg]
        change Complex.exp (-(ConvMeasureAlgebra.fourierStieltjesAlgHom t
          (ConvMeasureAlgebra.discreteToConvMeasureAlgebra lamElem))) = _
        rw [ConvMeasureAlgebra.fourierStieltjesAlgHom_apply,
          ConvMeasureAlgebra.fourierStieltjesReal_discreteToConvMeasureAlgebra]
      have hφ_sin : Φ t (AddLpOneAlgebra.single (-γ₀) (Complex.exp lamSum)) =
          Complex.exp (lamSum - (γ₀ : ℂ) * (t : ℂ) * Complex.I) := by
        change ConvMeasureAlgebra.fourierStieltjesAlgHom t
          (ConvMeasureAlgebra.discreteToConvMeasureAlgebra
            (AddLpOneAlgebra.single (-γ₀) (Complex.exp lamSum))) = _
        rw [ConvMeasureAlgebra.discreteToConvMeasureAlgebra_single,
          ConvMeasureAlgebra.fourierStieltjesAlgHom_apply, ConvMeasureAlgebra.toMeasure_dirac,
          fourierStieltjesReal_dirac, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
        congr 1; push_cast; ring_nf
      have hprod : Φ t gd * charFun μd t = 1 := by
        dsimp only [gd]
        rw [map_mul, hφ_sin, hφ_exp, ← Complex.exp_add, hfd_cf t, ← Complex.exp_add]
        have hsum_diff :
            (∑' u : ℝ, (lam u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1)) =
              (∑' u : ℝ, (lam u : ℂ) * Complex.exp ((t * u : ℝ) * Complex.I)) - lamSum := by
          rw [← hlam_t.tsum_sub hsum_lamC]
          refine tsum_congr fun u ↦ ?_; push_cast; ring
        have hexp0 : (lamSum - (γ₀ : ℂ) * (t : ℂ) * Complex.I +
            -(∑' u : ℝ, (lam u : ℂ) * Complex.exp ((t * u : ℝ) * Complex.I))) +
            ((γ₀ : ℂ) * (t : ℂ) * Complex.I +
              ∑' u : ℝ, (lam u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1)) = 0 := by
          rw [hsum_diff]; ring
        rw [hexp0, Complex.exp_zero]
      exact (eq_inv_of_mul_eq_one_left hprod)
    let pa : ℝ → ℂ := fun x ↦ ((μa.rnDeriv volume x).toReal : ℂ)
    have hpa_int : Integrable pa volume := Measure.integrable_toReal_rnDeriv.ofReal
    have hpa_ft (t : ℝ) :
        ConvMeasureAlgebra.fourierStieltjesAlgHom t (ConvMeasureAlgebra.ofIntegrable pa) =
          charFun μa t := by
      rw [ConvMeasureAlgebra.fourierStieltjesAlgHom_apply,
        ConvMeasureAlgebra.fourierStieltjesReal_ofIntegrable hpa_int t]
      have hdec : μa = volume.withDensity (μa.rnDeriv volume) :=
        (Measure.withDensity_rnDeriv_eq μa volume ha).symm
      conv_rhs => rw [hdec, charFun_apply_real, integral_withDensity_eq_integral_toReal_smul
        (Measure.measurable_rnDeriv μa volume) (Measure.rnDeriv_lt_top μa volume)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [pa, Complex.real_smul]
      congr 2; push_cast; ring
    let elem_u : ConvMeasureAlgebra ℝ :=
      (ca : ℂ) • (ConvMeasureAlgebra.ofIntegrable pa *
        ConvMeasureAlgebra.discreteToConvMeasureAlgebra gd)
    have helem_u_mem : elem_u ∈ ConvMeasureAlgebra.absContIdeal := by
      dsimp only [elem_u]; rw [Algebra.smul_def]
      exact ConvMeasureAlgebra.absContIdeal.mul_mem_left _
        (ConvMeasureAlgebra.ofIntegrable_mul_mem_absContIdeal pa _)
    obtain ⟨f_L1, hf_L1⟩ := (ConvMeasureAlgebra.mem_range_lpToConvMeasureAlgebra_iff elem_u).mpr
      ((ConvMeasureAlgebra.mem_absContIdeal_iff elem_u).mp helem_u_mem)
    let u : ℝ → ℂ := ⇑f_L1
    have hu_int : Integrable u volume := L1.integrable_coeFn f_L1
    have hu_ft (t : ℝ) : ∫ x : ℝ, u x * Complex.exp ((t * x : ℝ) * Complex.I) =
        (ca : ℂ) * charFun μa t * (charFun μd t)⁻¹ := by
      have hof : ConvMeasureAlgebra.ofIntegrable u = elem_u := by
        simpa [ConvMeasureAlgebra.lpToConvMeasureAlgebra_apply] using hf_L1
      have hft := congrArg (ConvMeasureAlgebra.fourierStieltjesAlgHom t) hof
      rw [ConvMeasureAlgebra.fourierStieltjesAlgHom_apply,
        ConvMeasureAlgebra.fourierStieltjesReal_ofIntegrable hu_int t] at hft
      rw [hft]; dsimp only [elem_u]
      rw [map_smul, map_mul, smul_eq_mul, hpa_ft t, show ConvMeasureAlgebra.fourierStieltjesAlgHom t
        (ConvMeasureAlgebra.discreteToConvMeasureAlgebra gd) = Φ t gd from rfl, hgd_ft t]
      ring
    let h_fn : ℝ → ℂ := fun t ↦ (cd : ℂ) + ∫ x : ℝ, u x * Complex.exp ((t * x : ℝ) * Complex.I)
    have hh_eq (t : ℝ) : h_fn t = charFun μ t / charFun μd t := by
      have hfd_ne : charFun μd t ≠ 0 := by rw [hfd_cf t]; exact Complex.exp_ne_zero _
      dsimp only [h_fn]
      rw [hu_ft t, charFun_mixture_eq hcd.le hca hdecomp t, eq_div_iff hfd_ne]
      rw [add_mul, mul_assoc ((ca : ℂ) * charFun μa t), inv_mul_cancel₀ hfd_ne, mul_one, mul_comm]
    have hh_ne (t : ℝ) : h_fn t ≠ 0 := by
      rw [hh_eq t]; exact div_ne_zero (hne t) (by rw [hfd_cf t]; exact Complex.exp_ne_zero _)
    have hh_0 : (cd : ℂ) + ∫ x : ℝ, u x = 1 := by
      have h0 := hh_eq 0
      simpa [h_fn] using h0
    have hcd_ne : (cd : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcd.ne'
    obtain ⟨vC_raw, hvC_raw_int, hKB_raw⟩ :=
      MeasureTheory.kreinBerger_exponential_representation_of_eval_zero_eq_one
        hcd_ne hu_int hh_ne hh_0
    let vC : ℝ → ℂ := hvC_raw_int.aestronglyMeasurable.mk vC_raw
    have hvC_ae : vC_raw =ᵐ[volume] vC := hvC_raw_int.aestronglyMeasurable.ae_eq_mk
    have hvC_meas : Measurable vC :=
      hvC_raw_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hvC_int : Integrable vC volume := hvC_raw_int.congr hvC_ae
    let m : ℤ := MeasureTheory.kreinBergerIndex h_fn
    have hKB (t : ℝ) : h_fn t = Complex.exp (∫ x : ℝ,
        (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1) *
          (vC x + (m : ℂ) * MeasureTheory.kreinIndexDensity x)) := by
      refine (hKB_raw t).trans (congrArg Complex.exp (integral_congr_ae ?_))
      filter_upwards [hvC_ae] with x hx
      rw [hx]
    let vr : ℝ → ℝ := fun x ↦ (vC x).re
    let vi : ℝ → ℝ := fun x ↦ (vC x).im
    have hvr_m : Measurable vr := Complex.continuous_re.measurable.comp hvC_meas
    have hvi_m : Measurable vi := Complex.continuous_im.measurable.comp hvC_meas
    have hvr_int : Integrable vr volume := hvC_int.re
    have hvi_int : Integrable vi volume := hvC_int.im
    let ga : ℝ → ℝ := fun x ↦ vr x + (m : ℝ) * MeasureTheory.kreinIndexDensity x
    have hga_m : Measurable ga := hvr_m.add (measurable_kreinIndexDensity_mix.const_mul (m : ℝ))
    have hga_min_int : Integrable (fun x : ℝ ↦ min (1 : ℝ) (x ^ 2) * |ga x|) volume := by
      refine (hvr_int.norm.add (integrable_exp_neg_abs_mix.const_mul |(m : ℝ)|)).mono'
        ((continuous_const.min (continuous_pow 2)).aestronglyMeasurable.mul
          (continuous_abs.measurable.comp hga_m).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (le_min zero_le_one (sq_nonneg x)), abs_abs]
      have htri : |ga x| ≤ |vr x| + |(m : ℝ)| * |MeasureTheory.kreinIndexDensity x| := by
        simpa only [ga, abs_mul] using
          abs_add_le (vr x) ((m : ℝ) * MeasureTheory.kreinIndexDensity x)
      calc min (1 : ℝ) (x ^ 2) * |ga x|
          ≤ min (1 : ℝ) (x ^ 2) * (|vr x| + |(m : ℝ)| * |MeasureTheory.kreinIndexDensity x|) :=
            mul_le_mul_of_nonneg_left htri (le_min zero_le_one (sq_nonneg x))
        _ = min (1 : ℝ) (x ^ 2) * |vr x| +
            |(m : ℝ)| * (min (1 : ℝ) (x ^ 2) * |MeasureTheory.kreinIndexDensity x|) := by ring
        _ ≤ 1 * |vr x| + |(m : ℝ)| * Real.exp (-|x|) := add_le_add
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (min_one_sq_mul_abs_krein_le x) (abs_nonneg _))
        _ = |vr x| + |(m : ℝ)| * Real.exp (-|x|) := by rw [one_mul]
    have hga_comp_int (t : ℝ) : Integrable (fun x : ℝ ↦
        (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1) * (ga x : ℂ)) volume := by
      have h1 : Integrable (fun x : ℝ ↦
          (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1) * (vr x : ℂ)) volume := by
        refine (hvr_int.norm.const_mul 2).mono'
          (((by fun_prop : Continuous fun x : ℝ ↦
            Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1).aestronglyMeasurable).mul
            (Complex.continuous_ofReal.measurable.comp hvr_m).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ ?_)
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans_eq (by
          rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)) (norm_nonneg _)
      have h2 := (MeasureTheory.integrable_cexp_sub_one_mul_kreinIndexDensity t).const_mul (m : ℂ)
      refine (h1.add h2).congr (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.add_apply, ga, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast]
      ring
    have hga_drift_int : Integrable (fun x : ℝ ↦ ga x * (x / (1 + x ^ 2))) volume := by
      refine (hvr_int.norm.add (integrable_exp_neg_abs_mix.const_mul |(m : ℝ)|)).mono'
        ((hga_m.mul (by fun_prop : Measurable fun x : ℝ ↦ x / (1 + x ^ 2))).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
      have htri : |ga x| ≤ |vr x| + |(m : ℝ)| * |MeasureTheory.kreinIndexDensity x| := by
        simpa only [ga, abs_mul] using
          abs_add_le (vr x) ((m : ℝ) * MeasureTheory.kreinIndexDensity x)
      calc |ga x| * |x / (1 + x ^ 2)|
          ≤ (|vr x| + |(m : ℝ)| * |MeasureTheory.kreinIndexDensity x|) * |x / (1 + x ^ 2)| :=
            mul_le_mul_of_nonneg_right htri (abs_nonneg _)
        _ = |vr x| * |x / (1 + x ^ 2)| +
            |(m : ℝ)| * |x / (1 + x ^ 2) * MeasureTheory.kreinIndexDensity x| := by
            rw [abs_mul]; ring
        _ ≤ |vr x| * 1 + |(m : ℝ)| * Real.exp (-|x|) := add_le_add
            (mul_le_mul_of_nonneg_left (abs_div_one_add_sq_le_one x) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (abs_div_one_add_sq_mul_krein_le x) (abs_nonneg _))
        _ = |vr x| + |(m : ℝ)| * Real.exp (-|x|) := by rw [mul_one]
    have hvi_comp_int (t : ℝ) : Integrable (fun x : ℝ ↦
        (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1) * (vi x : ℂ)) volume := by
      refine (hvi_int.norm.const_mul 2).mono'
        (((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1).aestronglyMeasurable).mul
          (Complex.continuous_ofReal.measurable.comp hvi_m).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans_eq (by
        rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)) (norm_nonneg _)
    have hvi_drift_int : Integrable (fun x : ℝ ↦ vi x * (x / (1 + x ^ 2))) volume := by
      refine hvi_int.norm.mono'
        ((hvi_m.mul (by fun_prop : Measurable fun x : ℝ ↦ x / (1 + x ^ 2))).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_div_one_add_sq_le_one x)
    let wp : ℝ → ℝ := fun u ↦ max (lam u) 0
    let wm : ℝ → ℝ := fun u ↦ max (-lam u) 0
    have hwp0 : ∀ u, 0 ≤ wp u := fun u ↦ le_max_right _ _
    have hwm0 : ∀ u, 0 ≤ wm u := fun u ↦ le_max_right _ _
    have hwp00 : wp 0 = 0 := by simp [wp, hlam0]
    have hwm00 : wm 0 = 0 := by simp [wm, hlam0]
    have hwp_sum : Summable wp :=
      Summable.of_nonneg_of_le hwp0 (fun u ↦ max_le (le_abs_self _) (abs_nonneg _)) hlam_sum
    have hwm_sum : Summable wm :=
      Summable.of_nonneg_of_le hwm0 (fun u ↦ max_le (neg_le_abs _) (abs_nonneg _)) hlam_sum
    let νdp : Measure ℝ := Measure.sum fun u : ℝ ↦ ENNReal.ofReal (wp u) • Measure.dirac u
    let νdm : Measure ℝ := Measure.sum fun u : ℝ ↦ ENNReal.ofReal (wm u) • Measure.dirac u
    have hνdp := isLevyMeasure_sum_dirac hwp0 hwp00 hwp_sum
    have hνdm := isLevyMeasure_sum_dirac hwm0 hwm00 hwm_sum
    let νap : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (max (ga x) 0))
    let νam : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (max (-ga x) 0))
    have hνap := isLevyMeasure_withDensity_pos hga_m hga_min_int
    have hνam := isLevyMeasure_withDensity_pos hga_m.neg
      (hga_min_int.congr (ae_of_all _ fun x ↦ by simp only [Pi.neg_apply, abs_neg]))
    let νip : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (max (vi x) 0))
    let νim : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (max (-vi x) 0))
    have hνip := isLevyMeasure_withDensity_integrable hvi_m hvi_int
    have hνim := isLevyMeasure_withDensity_integrable hvi_m.neg hvi_int.neg
    let νp : Measure ℝ := νdp + νap
    let νm : Measure ℝ := νdm + νam
    have hνp : IsLevyMeasure νp := hνdp.add hνap
    have hνm : IsLevyMeasure νm := hνdm.add hνam
    let dp : ℝ := ∑' u : ℝ, wp u * (u / (1 + u ^ 2))
    let dm : ℝ := ∑' u : ℝ, wm u * (u / (1 + u ^ 2))
    let dr : ℝ := ∫ x : ℝ, ga x * (x / (1 + x ^ 2))
    let di : ℝ := ∫ x : ℝ, vi x * (x / (1 + x ^ 2))
    let γ₁ : ℂ := ((γ₀ + (dp - dm) + dr : ℝ) : ℂ) + Complex.I * (di : ℂ)
    have hcf_exp (t : ℝ) :
        charFun μ t = Complex.exp (levyExponent1D γ₁ 0 νp νm νip νim t) := by
      have hmul_cf : charFun μ t = charFun μd t * h_fn t := by
        have hfd_ne : charFun μd t ≠ 0 := by rw [hfd_cf t]; exact Complex.exp_ne_zero _
        rw [hh_eq t, mul_div_cancel₀ _ hfd_ne]
      rw [hmul_cf, hfd_cf t, hKB t, ← Complex.exp_add]
      congr 1
      rw [levyExponent1D_def]
      simp only [mul_zero, zero_mul, sub_zero]
      have hνp_int : ∫ x, levyKernel1D t x ∂νp =
          (∫ x, levyKernel1D t x ∂νdp) + ∫ x, levyKernel1D t x ∂νap :=
        integral_add_measure (integrable_levyKernel1D hνdp t) (integrable_levyKernel1D hνap t)
      have hνm_int : ∫ x, levyKernel1D t x ∂νm =
          (∫ x, levyKernel1D t x ∂νdm) + ∫ x, levyKernel1D t x ∂νam :=
        integral_add_measure (integrable_levyKernel1D hνdm t) (integrable_levyKernel1D hνam t)
      have hdisc_sub :
          (∫ x, levyKernel1D t x ∂νdp) - (∫ x, levyKernel1D t x ∂νdm) =
            (∑' u : ℝ, (lam u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1)) -
              ((dp - dm : ℝ) : ℂ) * (t : ℂ) * Complex.I := by
        rw [integral_levyKernel1D_sum_dirac hwp0 hwp00 hwp_sum t,
          integral_levyKernel1D_sum_dirac hwm0 hwm00 hwm_sum t]
        have hsum_p : Summable fun u : ℝ ↦
            (wp u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1) := by
          refine Summable.of_norm_bounded (hwp_sum.mul_left 2) fun u ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwp0 u), mul_comm 2]
          exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq (by
            rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)) (hwp0 u)
        have hsum_m : Summable fun u : ℝ ↦
            (wm u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1) := by
          refine Summable.of_norm_bounded (hwm_sum.mul_left 2) fun u ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwm0 u), mul_comm 2]
          exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq (by
            rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)) (hwm0 u)
        have hts : (∑' u : ℝ, (wp u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1)) -
            (∑' u : ℝ, (wm u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1)) =
            ∑' u : ℝ, (lam u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1) := by
          rw [← hsum_p.tsum_sub hsum_m]
          refine tsum_congr fun u ↦ ?_
          have hw_eq : wp u - wm u = lam u := by
            rcases le_or_gt 0 (lam u) with hu | hu
            · simp [wp, wm, max_eq_left hu, max_eq_right (neg_nonpos.mpr hu)]
            · simp [wp, wm, max_eq_right hu.le, max_eq_left (neg_pos.mpr hu).le]
          rw [← hw_eq, Complex.ofReal_sub]; ring
        rw [← hts]
        change (_ - (dp : ℂ) * (t : ℂ) * Complex.I) - (_ - (dm : ℂ) * (t : ℂ) * Complex.I) = _
        push_cast; ring
      have hga_sub := integral_levyKernel1D_withDensity_sub t hga_m (hga_comp_int t)
        hga_drift_int
      have hvi_sub := integral_levyKernel1D_withDensity_sub t hvi_m (hvi_comp_int t)
        hvi_drift_int
      have hvC_split :
          (∫ x : ℝ, (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1) *
              (vC x + (m : ℂ) * MeasureTheory.kreinIndexDensity x)) =
            (∫ x : ℝ, (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1) * (ga x : ℂ)) +
              Complex.I * ∫ x : ℝ,
                (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1) * (vi x : ℂ) := by
        rw [← integral_const_mul, ← integral_add (hga_comp_int t)
          ((hvi_comp_int t).const_mul Complex.I)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        have hv_eq : vC x = (vr x : ℂ) + Complex.I * (vi x : ℂ) := by
          simpa only [vr, vi, mul_comm Complex.I _] using (Complex.re_add_im (vC x)).symm
        simp only [ga, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, hv_eq]
        ring
      rw [hνp_int, hνm_int, show (∫ x, levyKernel1D t x ∂νdp + ∫ x, levyKernel1D t x ∂νap) -
          (∫ x, levyKernel1D t x ∂νdm + ∫ x, levyKernel1D t x ∂νam) =
          (∫ x, levyKernel1D t x ∂νdp - ∫ x, levyKernel1D t x ∂νdm) +
            (∫ x, levyKernel1D t x ∂νap - ∫ x, levyKernel1D t x ∂νam) by ring,
        hdisc_sub, hga_sub, hvi_sub, hvC_split]
      dsimp only [γ₁, dr, di]
      push_cast; ring_nf
    obtain ⟨-, -, -, hνip_eq, hQ⟩ :=
      berger_real_of_complex_levyExponent1D hνp hνm hνip hνim hcf_exp
    have hvi_ae0 : vi =ᵐ[volume] 0 := ae_eq_zero_of_withDensity_pos_eq_neg hvi_m hvi_int hνip_eq
    refine ⟨hQ, γ₀, hγ₀, lam, hlam_supp, hlam_sum, vr, hvr_int,
      fun h ↦ absurd h hca_pos.ne', m, fun h ↦ absurd h hca_pos.ne', fun t ↦ ?_⟩
    have hmul_cf : charFun μ t = charFun μd t * h_fn t := by
      have hfd_ne : charFun μd t ≠ 0 := by rw [hfd_cf t]; exact Complex.exp_ne_zero _
      rw [hh_eq t, mul_div_cancel₀ _ hfd_ne]
    rw [hmul_cf, hfd_cf t, hKB t, ← Complex.exp_add]
    congr 1
    have hint_ae :
        (∫ x : ℝ, (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1) *
            (vC x + (m : ℂ) * MeasureTheory.kreinIndexDensity x)) =
          ∫ x : ℝ, (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1) *
            ((vr x : ℂ) + (m : ℂ) * MeasureTheory.kreinIndexDensity x) := by
      refine integral_congr_ae ?_
      filter_upwards [hvi_ae0] with x hx
      have hv_eq : vC x = (vr x : ℂ) := by
        refine Complex.ext rfl ?_
        simpa [vi] using hx
      rw [hv_eq]
    rw [hint_ae, add_assoc]

end BergerKutlu

/-- **Berger–Kutlu criterion**: for a convex mixture `μ = c_d • μ_d + c_a • μ_a` with `c_d > 0`,
`c_a ≥ 0`, `c_d + c_a = 1`, `μ_d` purely atomic, and `μ_a ≪ volume`, membership `μ ∈ Q` is
equivalent to `0 < ⨅ t, ‖charFun μ t‖` and to `(∀ t, charFun μ t ≠ 0) ∧ 0 < ⨅ t, ‖charFun μ_d t‖`,
and implies the Krein–Berger + Alexeev–Khartov exponential representation. -/
theorem isRationallyInfinitelyDivisible_iff_discrete_add_ac
    {μ μd μa : Measure ℝ} [IsProbabilityMeasure μd] [IsProbabilityMeasure μa]
    {cd ca : ℝ} (hcd : 0 < cd) (hca : 0 ≤ ca) (hsum : cd + ca = 1)
    (hdecomp : μ = ENNReal.ofReal cd • μd + ENNReal.ofReal ca • μa)
    (hd : IsPurelyAtomicMeasure μd) (ha : μa ≪ volume) :
    ((IsRationallyInfinitelyDivisible μ ↔ 0 < ⨅ t : ℝ, ‖charFun μ t‖) ∧
      (IsRationallyInfinitelyDivisible μ ↔
        (∀ t : ℝ, charFun μ t ≠ 0) ∧ 0 < ⨅ t : ℝ, ‖charFun μd t‖)) ∧
    (IsRationallyInfinitelyDivisible μ →
      ∃ γ₀ ∈ AddSubgroup.closure {x : ℝ | μd {x} ≠ 0},
        ∃ lam : ℝ → ℝ,
          (∀ u ∉ (AddSubgroup.closure {x : ℝ | μd {x} ≠ 0} : Set ℝ) \ {0}, lam u = 0) ∧
          Summable (fun u ↦ |lam u|) ∧
          ∃ v : ℝ → ℝ, Integrable v volume ∧ (ca = 0 → v = 0) ∧
            ∃ m : ℤ, (ca = 0 → m = 0) ∧
              ∀ t : ℝ, charFun μ t = Complex.exp (
                (γ₀ : ℂ) * (t : ℂ) * Complex.I +
                  ∑' u : ℝ, (lam u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1) +
                  ∫ x : ℝ, (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1) *
                    ((v x : ℂ) + (m : ℂ) * MeasureTheory.kreinIndexDensity x))) := by
  have : IsProbabilityMeasure μ := isProbabilityMeasure_mixture hcd.le hca hsum hdecomp
  have h13 : IsRationallyInfinitelyDivisible μ →
      (∀ t : ℝ, charFun μ t ≠ 0) ∧ 0 < ⨅ t : ℝ, ‖charFun μd t‖ := fun hQ ↦
    ⟨hQ.charFun_ne_zero,
      discrete_charFun_inf_pos_of_mixture hcd hca hsum hdecomp hd ha hQ⟩
  have h31 : (∀ t : ℝ, charFun μ t ≠ 0) ∧ 0 < ⨅ t : ℝ, ‖charFun μd t‖ →
      IsRationallyInfinitelyDivisible μ := fun ⟨hne, hinf_d⟩ ↦
    (discrete_add_ac_repr_and_Q_of_ne_zero_and_inf_pos hcd hca hsum hdecomp hd ha hne hinf_d).1
  have hiff13 : IsRationallyInfinitelyDivisible μ ↔
      (∀ t : ℝ, charFun μ t ≠ 0) ∧ 0 < ⨅ t : ℝ, ‖charFun μd t‖ := ⟨h13, h31⟩
  have h32 : (∀ t : ℝ, charFun μ t ≠ 0) ∧ 0 < ⨅ t : ℝ, ‖charFun μd t‖ →
      0 < ⨅ t : ℝ, ‖charFun μ t‖ := by
    rintro ⟨hne, hinf_d⟩
    let δ : ℝ := ⨅ t : ℝ, ‖charFun μd t‖
    have hδ_pos : 0 < δ := hinf_d
    let ε : ℝ := cd * δ / (2 * (ca + 1))
    have hε_pos : 0 < ε := by positivity
    obtain ⟨T, hT_pos, hT_bd⟩ := exists_radius_forall_norm_charFun_lt ha hε_pos
    let K : Set ℝ := Set.Icc (-T) T
    have hKc : IsCompact K := isCompact_Icc
    have hKne : K.Nonempty := ⟨0, by simp [K, hT_pos.le]⟩
    obtain ⟨tm, _, htm⟩ := hKc.exists_isMinOn hKne (continuous_charFun (μ := μ)).norm.continuousOn
    let c₀ : ℝ := min (cd * δ / 2) ‖charFun μ tm‖
    have hc₀_pos : 0 < c₀ := lt_min (by positivity) (norm_pos_iff.mpr (hne tm))
    refine lt_of_lt_of_le hc₀_pos (le_ciInf fun t ↦ ?_)
    by_cases htK : t ∈ K
    · exact (min_le_right _ _).trans (htm htK)
    · have hT_lt : T < |t| := by
        by_contra hle; push Not at hle; exact htK (abs_le.mp hle)
      have hμa_lt : ‖charFun μa t‖ < ε := hT_bd t hT_lt
      have hμd_ge : δ ≤ ‖charFun μd t‖ :=
        ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact norm_nonneg _⟩ t
      have hcaε : ca * ε < cd * δ / 2 := by
        calc ca * ε ≤ ca * (cd * δ / (2 * (ca + 1))) := rfl.le
          _ < (ca + 1) * (cd * δ / (2 * (ca + 1))) :=
              mul_lt_mul_of_pos_right (lt_add_one ca) (by positivity)
          _ = cd * δ / 2 := by field_simp [(by linarith : ca + 1 ≠ 0)]
      have hlow : cd * δ / 2 ≤ ‖charFun μ t‖ := by
        rw [charFun_mixture_eq hcd.le hca hdecomp]
        have htri := norm_sub_norm_le ((cd : ℂ) * charFun μd t) (-((ca : ℂ) * charFun μa t))
        rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hcd.le, Real.norm_of_nonneg hca] at htri
        linarith [mul_le_mul_of_nonneg_left hμd_ge hcd.le,
          mul_le_mul_of_nonneg_left hμa_lt.le hca]
      exact (min_le_left _ _).trans hlow
  have h23 : 0 < ⨅ t : ℝ, ‖charFun μ t‖ →
      (∀ t : ℝ, charFun μ t ≠ 0) ∧ 0 < ⨅ t : ℝ, ‖charFun μd t‖ := by
    intro hinf
    let η : ℝ := ⨅ t : ℝ, ‖charFun μ t‖
    have hη_pos : 0 < η := hinf
    have hne : ∀ t : ℝ, charFun μ t ≠ 0 := fun t ↦ by
      have hge : η ≤ ‖charFun μ t‖ :=
        ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact norm_nonneg _⟩ t
      exact norm_pos_iff.mp (hη_pos.trans_le hge)
    refine ⟨hne, ?_⟩
    by_contra hnot
    have hinf0 : (⨅ t : ℝ, ‖charFun μd t‖) = 0 :=
      le_antisymm (not_lt.mp hnot) (Real.iInf_nonneg fun _ ↦ norm_nonneg _)
    obtain ⟨χ₀, hχ₀⟩ := exists_bohrCharFun_eq_zero_of_iInf_eq_zero hd hinf0
    obtain ⟨T, -, hT_bd⟩ :=
      exists_radius_forall_norm_charFun_lt ha (by positivity : 0 < η / (3 * (ca + 1)))
    let U : Set BohrReal := {χ : BohrReal | cd * ‖bohrCharFun μd χ‖ < η / 3}
    have hUo : IsOpen U := isOpen_lt (continuous_const.mul (continuous_bohrCharFun hd).norm)
      continuous_const
    have hUmem : χ₀ ∈ U := by
      change cd * ‖bohrCharFun μd χ₀‖ < η / 3
      rw [hχ₀, norm_zero, mul_zero]; positivity
    obtain ⟨q, hq_gt, hq_mem⟩ := exists_gt_realToBohr_mem χ₀ hUo hUmem (T / (2 * Real.pi) + 1)
    have h2piq : T < |2 * Real.pi * q| := by
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have hlt := (div_lt_iff₀' h2pi_pos).mp (lt_trans (lt_add_one _) hq_gt)
      exact hlt.trans_le (le_abs_self _)
    have ha_lt := hT_bd _ h2piq
    have hd_lt : cd * ‖charFun μd (2 * Real.pi * q)‖ < η / 3 := by
      rw [← bohrCharFun_realToBohr hd]; exact hq_mem
    have hca_lt : ca * ‖charFun μa (2 * Real.pi * q)‖ < η / 3 := by
      calc ca * ‖charFun μa (2 * Real.pi * q)‖
          ≤ ca * (η / (3 * (ca + 1))) := mul_le_mul_of_nonneg_left ha_lt.le hca
        _ < (ca + 1) * (η / (3 * (ca + 1))) :=
            mul_lt_mul_of_pos_right (lt_add_one ca) (by positivity)
        _ = η / 3 := by field_simp [(by linarith : ca + 1 ≠ 0)]
    have hnorm_lt : ‖charFun μ (2 * Real.pi * q)‖ < η := by
      rw [charFun_mixture_eq hcd.le hca hdecomp]
      calc ‖(cd : ℂ) * charFun μd (2 * Real.pi * q) + (ca : ℂ) * charFun μa (2 * Real.pi * q)‖
          ≤ ‖(cd : ℂ) * charFun μd (2 * Real.pi * q)‖ +
              ‖(ca : ℂ) * charFun μa (2 * Real.pi * q)‖ := norm_add_le _ _
        _ = cd * ‖charFun μd (2 * Real.pi * q)‖ + ca * ‖charFun μa (2 * Real.pi * q)‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg hcd.le, Real.norm_of_nonneg hca]
        _ < η / 3 + η / 3 := add_lt_add hd_lt hca_lt
        _ < η := by linarith
    have hge : η ≤ ‖charFun μ (2 * Real.pi * q)‖ :=
      ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact norm_nonneg _⟩ (2 * Real.pi * q)
    linarith
  refine ⟨⟨⟨fun hQ ↦ h32 (h13 hQ), fun hinf ↦ h31 (h23 hinf)⟩, hiff13⟩, fun hQ ↦ ?_⟩
  obtain ⟨hne, hinf_d⟩ := h13 hQ
  exact (discrete_add_ac_repr_and_Q_of_ne_zero_and_inf_pos hcd hca hsum hdecomp hd ha hne hinf_d).2

end ProbabilityTheory

end
