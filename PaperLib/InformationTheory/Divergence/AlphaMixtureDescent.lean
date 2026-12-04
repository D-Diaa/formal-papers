/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.Divergence.AlphaSurrogateDescent
public import PaperLib.Probability.Kernel.Mixture
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Finite-Mixture Jensen Decoupling and Simplex Power Updates for $\alpha$-Divergence

This module develops finite-mixture Jensen decoupling for the extended-real log-ratio surrogate
`InformationTheory.alphaLogSurrogate` together with power-like simplex weight updates preserving
positivity, normalization, and nonnegativity of the weighted log-ratio objective. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `InformationTheory.simplexPowerUpdate`: power-like probability-simplex weight update
  `w_j (r_j + c) ^ η / ∑ l, w_l (r_l + c) ^ η`.

## Main results

* `InformationTheory.mixture_logRatio_le_sum_weighted`,
  `InformationTheory.alphaLogSurrogate_mixture_le`,
  `InformationTheory.alphaLogSurrogate_mixture_nonpos`: pointwise and integrated extended-real
  Jensen decoupling of the mixture log-ratio surrogate into a weight-update term and weighted
  component-kernel surrogates.
* `InformationTheory.simplexPowerUpdate_def`, `InformationTheory.simplexPowerUpdate_apply`,
  `InformationTheory.simplexPowerUpdate_pos`, `InformationTheory.sum_simplexPowerUpdate`,
  `InformationTheory.isProbDist_simplexPowerUpdate`,
  `InformationTheory.sum_weighted_log_simplexPowerUpdate_nonneg`: definitional unfolding,
  strict positivity, probability-simplex normalization, and weighted log-ratio monotonicity for
  exponents `η ∈ (0, 1]` and damping `c ≥ 0`.
* `InformationTheory.exists_fin_two_simplexPowerUpdate_witness`: explicit two-component example on
  `Fin 2` demonstrating strict positivity, normalization, and a strictly positive weighted
  log-ratio.

## References

* S. Amari, *Information Geometry and Its Applications*, Applied Mathematical Sciences 194,
  Springer, Tokyo, 2016. `doi:10.1007/978-4-431-55978-8`.
* S. Amari, "$\alpha$-Divergence Is Unique, Belonging to Both $f$-Divergence and Bregman
  Divergence Classes", *IEEE Transactions on Information Theory* **55** (2009), no. 11,
  4925–4931. `doi:10.1109/tit.2009.2030485`.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004.
  `doi:10.1017/cbo9780511804441`.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006. `doi:10.1002/047174882x`.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace InformationTheory

/-! ### Finite-mixture Jensen decoupling -/

section MixtureDecoupling

variable {Y : Type*}

private lemma nonempty_fin_of_sum_eq_one {J : ℕ} {w : Fin J → ℝ} (hw1 : ∑ j, w j = 1) :
    Nonempty (Fin J) := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp at hw1
  · exact ⟨⟨0, hJ⟩⟩

private lemma mixtureDensity_pos {J : ℕ} {w : Fin J → ℝ} {k : Fin J → Y → ℝ}
    (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1) (hk : ∀ j y, 0 < k j y) (y : Y) :
    0 < mixtureDensity w k y := by
  have : Nonempty (Fin J) := nonempty_fin_of_sum_eq_one hw1
  rw [mixtureDensity_apply]
  exact Finset.sum_pos (fun j _ ↦ mul_pos (hw j) (hk j y)) Finset.univ_nonempty

private lemma alphaGeoTilt_mul_resp_eq_mixtureTilt {α : ℝ} (hα₁ : α < 1) {J : ℕ}
    {w' : Fin J → ℝ} {k' : Fin J → Y → ℝ} {p : Y → ℝ}
    (hw' : ∀ j, 0 < w' j) (hw'1 : ∑ j, w' j = 1) (hk' : ∀ j y, 0 < k' j y)
    (hp : ∀ y, 0 ≤ p y) (j : Fin J) (y : Y) :
    alphaGeoTilt α (mixtureDensity w' k') p y *
        (w' j * k' j y / mixtureDensity w' k' y) =
      w' j * alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y := by
  have hm' : 0 < mixtureDensity w' k' y := mixtureDensity_pos hw' hw'1 hk' y
  rw [alphaGeoTilt_apply,
    alphaMixtureTilt_eq_mul_div_rpow (k' j) (mixtureDensity w' k') p hm'.le (hp y) hα₁,
    Real.div_rpow (hp y) hm'.le]
  set m' := mixtureDensity w' k' y
  have hpow : m' ^ α / m' = (m' ^ (1 - α))⁻¹ := by
    rw [← Real.rpow_neg hm'.le, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hm']
    congr 1
    ring
  calc m' ^ α * p y ^ (1 - α) * (w' j * k' j y / m')
      = w' j * k' j y * p y ^ (1 - α) * (m' ^ α / m') := by ring
    _ = w' j * k' j y * p y ^ (1 - α) * (m' ^ (1 - α))⁻¹ := by rw [hpow]
    _ = w' j * (k' j y * (p y ^ (1 - α) / m' ^ (1 - α))) := by ring

/-- Pointwise Jensen decoupling of the log-ratio surrogate integrand for finite mixtures into a
weight term and a component-kernel term. -/
theorem mixture_logRatio_le_sum_weighted {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {J : ℕ}
    {w w' : Fin J → ℝ} {k k' : Fin J → Y → ℝ} {p : Y → ℝ}
    (hw : ∀ j, 0 < w j)
    (hw' : ∀ j, 0 < w' j) (hw'1 : ∑ j, w' j = 1)
    (hk : ∀ j y, 0 < k j y) (hk' : ∀ j y, 0 < k' j y) (hp : ∀ y, 0 ≤ p y) (y : Y) :
    ((mixtureDensity w' k' y) ^ α * p y ^ (1 - α) / (α - 1)) *
        Real.log (mixtureDensity w k y / mixtureDensity w' k' y) ≤
      (∑ j, w' j * (alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y / (α - 1)) *
          Real.log (w j / w' j)) +
        ∑ j, w' j * (alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y / (α - 1)) *
          Real.log (k j y / k' j y) := by
  -- Step 1: Apply concavity of `Real.log` to the responsibility weights `lam` and ratios `r`.
  set m := mixtureDensity w k y
  set m' := mixtureDensity w' k' y
  have hm' : 0 < m' := mixtureDensity_pos hw' hw'1 hk' y
  let lam : Fin J → ℝ := fun j ↦ w' j * k' j y / m'
  let r : Fin J → ℝ := fun j ↦ (w j * k j y) / (w' j * k' j y)
  have hlam_nn : ∀ j ∈ (Finset.univ : Finset (Fin J)), 0 ≤ lam j := fun j _ ↦
    (div_pos (mul_pos (hw' j) (hk' j y)) hm').le
  have hlam_sum : ∑ j ∈ (Finset.univ : Finset (Fin J)), lam j = 1 := by
    simp only [lam, ← Finset.sum_div]
    exact div_self hm'.ne'
  have hr_pos : ∀ j ∈ (Finset.univ : Finset (Fin J)), r j ∈ Set.Ioi (0 : ℝ) := fun j _ ↦
    div_pos (mul_pos (hw j) (hk j y)) (mul_pos (hw' j) (hk' j y))
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum hlam_nn hlam_sum hr_pos
  have hcomb : ∑ j : Fin J, lam j • r j = m / m' := by
    simp only [smul_eq_mul, lam, r]
    have hterm : ∀ j : Fin J,
        w' j * k' j y / m' * (w j * k j y / (w' j * k' j y)) = w j * k j y / m' := fun j ↦ by
      field_simp [(hw' j).ne', (hk' j y).ne', hm'.ne']
    simp_rw [hterm, ← Finset.sum_div]
    rfl
  rw [hcomb] at hjensen
  -- Step 2: Multiply by the nonpositive tilted prefactor and split each component logarithm.
  have hcoeff_nonpos : m' ^ α * p y ^ (1 - α) / (α - 1) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.rpow_nonneg hm'.le _) (Real.rpow_nonneg (hp y) _))
      (sub_neg.2 hα.2).le
  refine (mul_le_mul_of_nonpos_left hjensen hcoeff_nonpos).trans_eq ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_eq_mul, r]
  have hlog_split : Real.log ((w j * k j y) / (w' j * k' j y)) =
      Real.log (w j / w' j) + Real.log (k j y / k' j y) := by
    rw [mul_div_mul_comm, Real.log_mul (div_pos (hw j) (hw' j)).ne'
      (div_pos (hk j y) (hk' j y)).ne']
  rw [hlog_split]
  have hresp := alphaGeoTilt_mul_resp_eq_mixtureTilt hα.2 hw' hw'1 hk' hp j y
  rw [alphaGeoTilt_apply] at hresp
  have hfactor : m' ^ α * p y ^ (1 - α) / (α - 1) * lam j =
      w' j * (alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y / (α - 1)) := by
    dsimp [lam]
    calc m' ^ α * p y ^ (1 - α) / (α - 1) * (w' j * k' j y / m')
        = (m' ^ α * p y ^ (1 - α) * (w' j * k' j y / m')) / (α - 1) := by ring
      _ = (w' j * alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y) / (α - 1) := by
            rw [hresp]
      _ = w' j * (alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y / (α - 1)) := by ring
  calc m' ^ α * p y ^ (1 - α) / (α - 1) *
        (lam j * (Real.log (w j / w' j) + Real.log (k j y / k' j y)))
      = (m' ^ α * p y ^ (1 - α) / (α - 1) * lam j) *
          (Real.log (w j / w' j) + Real.log (k j y / k' j y)) := by ring
    _ = w' j * (alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y / (α - 1)) *
          (Real.log (w j / w' j) + Real.log (k j y / k' j y)) := by rw [hfactor]
    _ = w' j * (alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y / (α - 1)) *
          Real.log (w j / w' j) +
        w' j * (alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y / (α - 1)) *
          Real.log (k j y / k' j y) := by ring

/-- Pointwise upper bound on `lam * log (k j y / k' j y)` in terms of the weight ratio and the
positive part of the mixture log-ratio, used to dominate the negative part of each component
surrogate integrand. -/
private lemma responsibility_mul_log_component_ratio_le {J : ℕ}
    {w w' : Fin J → ℝ} {k k' : Fin J → Y → ℝ}
    (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1)
    (hw' : ∀ j, 0 < w' j) (hw'1 : ∑ j, w' j = 1)
    (hk : ∀ j y, 0 < k j y) (hk' : ∀ j y, 0 < k' j y) (j : Fin J) (y : Y) :
    (w' j * k' j y / mixtureDensity w' k' y) * Real.log (k j y / k' j y) ≤
      (|Real.log (w' j / w j)| + 1) +
        max (Real.log (mixtureDensity w k y / mixtureDensity w' k' y)) 0 := by
  set m := mixtureDensity w k y
  set m' := mixtureDensity w' k' y
  set lam := w' j * k' j y / m'
  have hm_pos : 0 < m := mixtureDensity_pos hw hw1 hk y
  have hm'_pos : 0 < m' := mixtureDensity_pos hw' hw'1 hk' y
  have hlam_pos : 0 < lam := div_pos (mul_pos (hw' j) (hk' j y)) hm'_pos
  have hlam_le : lam ≤ 1 := by
    refine (div_le_one hm'_pos).2 ?_
    dsimp only [m']
    rw [mixtureDensity_apply]
    exact Finset.single_le_sum (fun l _ ↦ (mul_pos (hw' l) (hk' l y)).le) (mem_univ j)
  have hwk_le : w j * k j y ≤ m := by
    dsimp only [m]
    rw [mixtureDensity_apply]
    exact Finset.single_le_sum (fun l _ ↦ (mul_pos (hw l) (hk l y)).le) (mem_univ j)
  have hratio : k j y / k' j y ≤ (w' j / w j) * (m / m') * lam⁻¹ := by
    have h1 : k j y / k' j y = (w' j / w j) * ((w j * k j y) / m') * lam⁻¹ := by
      dsimp [lam]
      field_simp [(hw j).ne', (hw' j).ne', (hk' j y).ne', hm'_pos.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hwk_le hm'_pos.le)
        (div_pos (hw' j) (hw j)).le)
      (inv_pos.2 hlam_pos).le
  have hlog_le : Real.log (k j y / k' j y) ≤
      Real.log (w' j / w j) + Real.log (m / m') + Real.log lam⁻¹ := by
    have h1 := Real.log_le_log (div_pos (hk j y) (hk' j y)) hratio
    rw [Real.log_mul (mul_pos (div_pos (hw' j) (hw j)) (div_pos hm_pos hm'_pos)).ne'
        (inv_pos.2 hlam_pos).ne',
      Real.log_mul (div_pos (hw' j) (hw j)).ne' (div_pos hm_pos hm'_pos).ne'] at h1
    exact h1
  have hlam_log_inv : lam * Real.log lam⁻¹ ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 hlam_pos))
      hlam_pos.le
    have h2 : lam * (lam⁻¹ - 1) = 1 - lam := by
      field_simp [hlam_pos.ne']
    linarith
  have hlam_log_w : lam * Real.log (w' j / w j) ≤ |Real.log (w' j / w j)| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hlam_pos.le).trans
      (mul_le_of_le_one_left (abs_nonneg _) hlam_le)
  have hlam_log_m : lam * Real.log (m / m') ≤ max (Real.log (m / m')) 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hlam_pos.le).trans
      (mul_le_of_le_one_left (le_max_right _ _) hlam_le)
  have hmul := mul_le_mul_of_nonneg_left hlog_le hlam_pos.le
  linarith

variable [MeasurableSpace Y]

private lemma lintegral_ofReal_lt_top_of_integrable {f : Y → ℝ} {ν : Measure Y}
    (hf : Integrable f ν) : ∫⁻ y, ENNReal.ofReal (f y) ∂ν < ⊤ :=
  (lintegral_mono fun y ↦ by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt hf.hasFiniteIntegral

private lemma measurable_mixtureDensity {J : ℕ} (w : Fin J → ℝ) {k : Fin J → Y → ℝ}
    (hk : ∀ j, Measurable (k j)) : Measurable (mixtureDensity w k) := by
  rw [mixtureDensity_def]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (hk j)

private lemma integrable_mixtureDensity {J : ℕ} (w : Fin J → ℝ) {k : Fin J → Y → ℝ}
    {ν : Measure Y} (hk : ∀ j, Integrable (k j) ν) :
    Integrable (mixtureDensity w k) ν := by
  rw [mixtureDensity_def]
  exact integrable_finsetSum Finset.univ fun j _ ↦ (hk j).const_mul (w j)

private lemma lintegral_neg_mixture_component_lt_top {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {J : ℕ}
    {w w' : Fin J → ℝ} {k k' : Fin J → Y → ℝ} {p : Y → ℝ} {ν : Measure Y}
    (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1)
    (hw' : ∀ j, 0 < w' j) (hw'1 : ∑ j, w' j = 1)
    (hk'm : ∀ j, Measurable (k' j)) (hpm : Measurable p)
    (hk : ∀ j y, 0 < k j y) (hk' : ∀ j y, 0 < k' j y) (hp : ∀ y, 0 ≤ p y)
    (hk_int : ∀ j, Integrable (k j) ν) (hk'_int : ∀ j, Integrable (k' j) ν)
    (hp_int : Integrable p ν)
    (hfin : unnormAlphaDiv α (mixtureDensity w' k') p ν < ⊤) (j : Fin J) :
    ∫⁻ y, ENNReal.ofReal (-(w' j *
        (alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y / (α - 1)) *
        Real.log (k j y / k' j y))) ∂ν < ⊤ := by
  have hm'_m := measurable_mixtureDensity w' hk'm
  have hm_pos := mixtureDensity_pos hw hw1 hk
  have hm'_pos := mixtureDensity_pos hw' hw'1 hk'
  have hm_int := integrable_mixtureDensity w hk_int
  have hm'_int := integrable_mixtureDensity w' hk'_int
  have hsurr_neg := lintegral_neg_alphaLogSurrogateIntegrand_lt_top hα hm'_m hpm
    hm_pos hm'_pos hp hm_int hm'_int hp_int hfin
  have htilt_int : Integrable (alphaGeoTilt α (mixtureDensity w' k') p) ν :=
    integrable_alphaGeoTilt hα (Filter.Eventually.of_forall fun y ↦ (hm'_pos y).le)
      (Filter.Eventually.of_forall hp) hm'_int hp_int
  have h1mα : 0 < 1 - α := sub_pos.2 hα.2
  let C : ℝ := (|Real.log (w' j / w j)| + 1) / (1 - α)
  have hC_int : Integrable (fun y ↦ C * alphaGeoTilt α (mixtureDensity w' k') p y) ν :=
    htilt_int.const_mul C
  -- Step 1: Pointwise domination by an integrable tilt multiple plus the surrogate negative part.
  have hpt : ∀ y, ENNReal.ofReal (-(w' j *
      (alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y / (α - 1)) *
      Real.log (k j y / k' j y))) ≤
      ENNReal.ofReal (C * alphaGeoTilt α (mixtureDensity w' k') p y) +
      ENNReal.ofReal (-alphaLogSurrogateIntegrand α (mixtureDensity w k)
        (mixtureDensity w' k') p y) := by
    intro y
    set lam := w' j * k' j y / mixtureDensity w' k' y
    have hlam_sum := responsibility_mul_log_component_ratio_le hw hw1 hw' hw'1 hk hk' j y
    have hresp := alphaGeoTilt_mul_resp_eq_mixtureTilt hα.2 hw' hw'1 hk' hp j y
    have hneg_eq : -(w' j *
        (alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y / (α - 1)) *
        Real.log (k j y / k' j y)) =
        (alphaGeoTilt α (mixtureDensity w' k') p y / (1 - α)) *
          (lam * Real.log (k j y / k' j y)) := by
      calc -(w' j * (alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y / (α - 1)) *
            Real.log (k j y / k' j y))
          = (w' j * alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y / (1 - α)) *
              Real.log (k j y / k' j y) := by
            field_simp [h1mα.ne', sub_ne_zero.2 hα.2.ne]
            ring
        _ = (alphaGeoTilt α (mixtureDensity w' k') p y * lam / (1 - α)) *
              Real.log (k j y / k' j y) := by rw [← hresp]
        _ = (alphaGeoTilt α (mixtureDensity w' k') p y / (1 - α)) *
              (lam * Real.log (k j y / k' j y)) := by ring
    have hcoeff_nn : 0 ≤ alphaGeoTilt α (mixtureDensity w' k') p y / (1 - α) :=
      div_nonneg (alphaGeoTilt_nonneg α (hm'_pos y).le (hp y)) h1mα.le
    have hbound := mul_le_mul_of_nonneg_left hlam_sum hcoeff_nn
    have hsurr_eq : (alphaGeoTilt α (mixtureDensity w' k') p y / (1 - α)) *
        max (Real.log (mixtureDensity w k y / mixtureDensity w' k' y)) 0 =
        max (-alphaLogSurrogateIntegrand α (mixtureDensity w k) (mixtureDensity w' k') p y) 0 := by
      rw [mul_max_of_nonneg _ _ hcoeff_nn, mul_zero, alphaLogSurrogateIntegrand_apply]
      congr 1
      field_simp [h1mα.ne', sub_ne_zero.2 hα.2.ne]
      ring
    rw [hneg_eq]
    have hle_real : (alphaGeoTilt α (mixtureDensity w' k') p y / (1 - α)) *
        (lam * Real.log (k j y / k' j y)) ≤
        C * alphaGeoTilt α (mixtureDensity w' k') p y +
        max (-alphaLogSurrogateIntegrand α (mixtureDensity w k) (mixtureDensity w' k') p y) 0 := by
      have hC_eq : (alphaGeoTilt α (mixtureDensity w' k') p y / (1 - α)) *
          (|Real.log (w' j / w j)| + 1) = C * alphaGeoTilt α (mixtureDensity w' k') p y := by
        dsimp [C]
        ring
      linarith
    refine (ENNReal.ofReal_le_ofReal hle_real).trans ?_
    refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
    rcases le_total 0
        (-alphaLogSurrogateIntegrand α (mixtureDensity w k) (mixtureDensity w' k') p y)
      with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  -- Step 2: Integrate the dominating sum against `ν`.
  refine (lintegral_mono hpt).trans_lt ?_
  have hCm : AEMeasurable (fun y ↦ ENNReal.ofReal (C * alphaGeoTilt α (mixtureDensity w' k') p y))
      ν := ENNReal.measurable_ofReal.comp_aemeasurable hC_int.aemeasurable
  rw [lintegral_add_left' hCm]
  exact ENNReal.add_lt_top.2 ⟨lintegral_ofReal_lt_top_of_integrable hC_int, hsurr_neg⟩

/-- Integrated extended-real Jensen decoupling for finite mixtures: the mixture log-ratio
surrogate is bounded above by the sum of the weight-update term and the weighted sum of component
kernel surrogates. -/
theorem alphaLogSurrogate_mixture_le {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {J : ℕ}
    {w w' : Fin J → ℝ} {k k' : Fin J → Y → ℝ} {p : Y → ℝ} {ν : Measure Y}
    (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1)
    (hw' : ∀ j, 0 < w' j) (hw'1 : ∑ j, w' j = 1)
    (hkm : ∀ j, Measurable (k j)) (hk'm : ∀ j, Measurable (k' j)) (hpm : Measurable p)
    (hk : ∀ j y, 0 < k j y) (hk' : ∀ j y, 0 < k' j y) (hp : ∀ y, 0 ≤ p y)
    (hk_int : ∀ j, Integrable (k j) ν) (hk'_int : ∀ j, Integrable (k' j) ν)
    (hp_int : Integrable p ν)
    (hfin : unnormAlphaDiv α (mixtureDensity w' k') p ν < ⊤) :
    alphaLogSurrogate α (mixtureDensity w k) (mixtureDensity w' k') p ν ≤
      ((∑ j, (w' j * Real.log (w j / w' j) / (α - 1)) *
          ∫ y, alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y ∂ν : ℝ) : EReal) +
        ∑ j, ((w' j : ℝ) : EReal) *
          erealIntegral (fun y ↦
            (alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y / (α - 1)) *
              Real.log (k j y / k' j y)) ν := by
  -- Step 1: Establish integrability of the weight-update term and negative-part finiteness of
  -- each component-kernel integrand.
  have hm'_m := measurable_mixtureDensity w' hk'm
  have hm_pos := mixtureDensity_pos hw hw1 hk
  have hm'_pos := mixtureDensity_pos hw' hw'1 hk'
  have hm_int := integrable_mixtureDensity w hk_int
  have hm'_int := integrable_mixtureDensity w' hk'_int
  have hsurr_neg := lintegral_neg_alphaLogSurrogateIntegrand_lt_top hα hm'_m hpm
    hm_pos hm'_pos hp hm_int hm'_int hp_int hfin
  let g₁ : Y → ℝ := fun y ↦ ∑ j, w' j *
    (alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y / (α - 1)) * Real.log (w j / w' j)
  let g₂ : Fin J → Y → ℝ := fun j y ↦ w' j *
    (alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y / (α - 1)) * Real.log (k j y / k' j y)
  have hm_tilt_int : ∀ j, Integrable (alphaMixtureTilt α (k' j) (mixtureDensity w' k') p) ν :=
    fun j ↦ integrable_alphaMixtureTilt hα (hw' j) (hk'm j).aemeasurable
      (Filter.Eventually.of_forall fun y ↦ (hk' j y).le)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [mixtureDensity_apply]
        exact Finset.single_le_sum (fun l _ ↦ (mul_pos (hw' l) (hk' l y)).le) (mem_univ j))
      (Filter.Eventually.of_forall fun y ↦ (hm'_pos y).le) (Filter.Eventually.of_forall hp)
      hm'_int hp_int
  have hg₁_term (j : Fin J) :
      (fun y ↦ w' j * (alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y / (α - 1)) *
        Real.log (w j / w' j)) =
      fun y ↦ (w' j * Real.log (w j / w' j) / (α - 1)) *
        alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y :=
    funext fun y ↦ by ring
  have hg₁_term_int (j : Fin J) :
      Integrable (fun y ↦ w' j * (alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y / (α - 1)) *
        Real.log (w j / w' j)) ν := by
    rw [hg₁_term j]
    exact (hm_tilt_int j).const_mul _
  have hg₁_int : Integrable g₁ ν :=
    integrable_finsetSum Finset.univ fun j _ ↦ hg₁_term_int j
  have hg₂_meas : ∀ j ∈ (Finset.univ : Finset (Fin J)), AEMeasurable (g₂ j) ν := fun j _ ↦
    ((measurable_const.mul ((measurable_alphaMixtureTilt α (hk'm j) hm'_m hpm).div_const _)).mul
      ((hkm j).div (hk'm j)).log).aemeasurable
  have hg₂_neg : ∀ j ∈ (Finset.univ : Finset (Fin J)),
      ∫⁻ y, ENNReal.ofReal (-g₂ j y) ∂ν < ⊤ := fun j _ ↦
    lintegral_neg_mixture_component_lt_top hα hw hw1 hw' hw'1 hk'm hpm hk hk' hp
      hk_int hk'_int hp_int hfin j
  -- Step 2: Apply extended-real monotonicity and split the resulting integral into weight and
  -- component terms.
  rw [alphaLogSurrogate_def]
  have hmono : erealIntegral (alphaLogSurrogateIntegrand α (mixtureDensity w k)
      (mixtureDensity w' k') p) ν ≤ erealIntegral (fun y ↦ g₁ y + ∑ j, g₂ j y) ν := by
    refine erealIntegral_mono_ae (Filter.Eventually.of_forall fun y ↦ ?_) (Or.inl hsurr_neg)
    rw [alphaLogSurrogateIntegrand_apply, alphaGeoTilt_apply]
    exact mixture_logRatio_le_sum_weighted hα hw hw' hw'1 hk hk' hp y
  refine hmono.trans_eq ?_
  rw [erealIntegral_add_of_integrable_left hg₁_int (Finset.aemeasurable_fun_sum _ hg₂_meas),
    erealIntegral_eq_coe_integral hg₁_int, erealIntegral_finset_sum Finset.univ hg₂_meas hg₂_neg]
  congr 1
  · congr 1
    dsimp [g₁]
    rw [integral_finsetSum Finset.univ fun j _ ↦ hg₁_term_int j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hg₁_term j, integral_const_mul]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : g₂ j = fun y ↦ w' j *
        ((alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y / (α - 1)) *
          Real.log (k j y / k' j y)) :=
      funext fun y ↦ by dsimp [g₂]; ring
    rw [hterm, erealIntegral_const_mul (hw' j).le]

/-- Sufficient descent condition for finite mixtures: if the weight-update sum is nonpositive and
the weighted sum of component kernel surrogates is nonpositive, then the mixture log-ratio
surrogate is nonpositive. -/
theorem alphaLogSurrogate_mixture_nonpos {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {J : ℕ}
    {w w' : Fin J → ℝ} {k k' : Fin J → Y → ℝ} {p : Y → ℝ} {ν : Measure Y}
    (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1)
    (hw' : ∀ j, 0 < w' j) (hw'1 : ∑ j, w' j = 1)
    (hkm : ∀ j, Measurable (k j)) (hk'm : ∀ j, Measurable (k' j)) (hpm : Measurable p)
    (hk : ∀ j y, 0 < k j y) (hk' : ∀ j y, 0 < k' j y) (hp : ∀ y, 0 ≤ p y)
    (hk_int : ∀ j, Integrable (k j) ν) (hk'_int : ∀ j, Integrable (k' j) ν)
    (hp_int : Integrable p ν)
    (hfin : unnormAlphaDiv α (mixtureDensity w' k') p ν < ⊤)
    (hw_le : ∑ j, (w' j * Real.log (w j / w' j) / (α - 1)) *
      ∫ y, alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y ∂ν ≤ 0)
    (hk_le : ∑ j, ((w' j : ℝ) : EReal) *
      erealIntegral (fun y ↦
        (alphaMixtureTilt α (k' j) (mixtureDensity w' k') p y / (α - 1)) *
          Real.log (k j y / k' j y)) ν ≤ 0) :
    alphaLogSurrogate α (mixtureDensity w k) (mixtureDensity w' k') p ν ≤ 0 := by
  have h := alphaLogSurrogate_mixture_le hα hw hw1 hw' hw'1 hkm hk'm hpm hk hk' hp
    hk_int hk'_int hp_int hfin
  exact h.trans (by simpa using add_le_add (EReal.coe_nonpos.2 hw_le) hk_le)

end MixtureDecoupling

/-! ### Power-like simplex weight updates -/

section SimplexPowerUpdate

/-- Power-like simplex weight update
$w_j^{\mathrm{new}} = \frac{w_j (r_j + c)^\eta}{\sum_l w_l (r_l + c)^\eta}$. -/
noncomputable def simplexPowerUpdate {J : ℕ} (w r : Fin J → ℝ) (η c : ℝ) (j : Fin J) : ℝ :=
  w j * (r j + c) ^ η / ∑ l, w l * (r l + c) ^ η

/-- Definitional unfolding of `simplexPowerUpdate`. -/
theorem simplexPowerUpdate_def {J : ℕ} (w r : Fin J → ℝ) (η c : ℝ) :
    simplexPowerUpdate w r η c =
      fun j ↦ w j * (r j + c) ^ η / ∑ l, w l * (r l + c) ^ η := by
  rfl

/-- Pointwise evaluation of `simplexPowerUpdate`. -/
@[simp, grind =]
theorem simplexPowerUpdate_apply {J : ℕ} (w r : Fin J → ℝ) (η c : ℝ) (j : Fin J) :
    simplexPowerUpdate w r η c j =
      w j * (r j + c) ^ η / ∑ l, w l * (r l + c) ^ η := by
  rfl

private lemma sum_simplexPowerUpdate_denom_pos {J : ℕ} {w r : Fin J → ℝ} {η c : ℝ}
    (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1) (hr : ∀ j, 0 < r j) (hc : 0 ≤ c) :
    0 < ∑ l, w l * (r l + c) ^ η := by
  have : Nonempty (Fin J) := nonempty_fin_of_sum_eq_one hw1
  exact Finset.sum_pos
    (fun l _ ↦ mul_pos (hw l) (Real.rpow_pos_of_pos (by linarith [hr l]) η))
    Finset.univ_nonempty

/-- Discrete Gibbs inequality for strictly positive probability weights on `Fin J`. -/
private lemma sum_mul_log_div_nonpos {J : ℕ} {p q : Fin J → ℝ}
    (hp : ∀ j, 0 < p j) (hp1 : ∑ j, p j = 1)
    (hq : ∀ j, 0 < q j) (hq1 : ∑ j, q j = 1) :
    ∑ j, p j * Real.log (q j / p j) ≤ 0 := by
  calc ∑ j, p j * Real.log (q j / p j)
      ≤ ∑ j, p j * (q j / p j - 1) := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hq j) (hp j))) (hp j).le
    _ = ∑ j, (q j - p j) := Finset.sum_congr rfl fun j _ ↦ by field_simp [(hp j).ne']
    _ = 0 := by rw [Finset.sum_sub_distrib, hq1, hp1, sub_self]

/-- Sub-unit exponent case (`η ∈ (0, 1)`) of weighted log-ratio nonnegativity via
`log u ≥ (1 - u ^ (-ε)) / ε` and Jensen's inequality for `x ↦ x ^ η⁻¹`. -/
private lemma sum_weighted_log_rpow_div_nonneg_of_lt_one {J : ℕ} {w a : Fin J → ℝ} {η : ℝ}
    (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1) (ha : ∀ j, 0 < a j)
    (hη0 : 0 < η) (hη1 : η < 1) :
    0 ≤ ∑ j, w j * a j * Real.log (a j ^ η / ∑ l, w l * a l ^ η) := by
  set Z := ∑ l, w l * a l ^ η
  have hZ : 0 < Z := by
    have : Nonempty (Fin J) := nonempty_fin_of_sum_eq_one hw1
    exact Finset.sum_pos (fun l _ ↦ mul_pos (hw l) (Real.rpow_pos_of_pos (ha l) η))
      Finset.univ_nonempty
  let ε : ℝ := η⁻¹ - 1
  have hinv_gt : 1 < η⁻¹ := (one_lt_inv₀ hη0).2 hη1
  have hε : 0 < ε := sub_pos.2 hinv_gt
  -- Step 1: Pointwise lower bound `w_j a_j log(a_j^η / Z) ≥ (w_j a_j - w_j a_j^η Z^ε) / ε`.
  have hpt : ∀ j : Fin J,
      (1 / ε) * (w j * a j - w j * a j ^ η * Z ^ ε) ≤
        w j * a j * Real.log (a j ^ η / Z) := fun j ↦ by
    set u := a j ^ η / Z
    have hu : 0 < u := div_pos (Real.rpow_pos_of_pos (ha j) η) hZ
    have hlog_lb : (1 - u ^ (-ε)) / ε ≤ Real.log u := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (-ε))
      rw [Real.log_rpow hu] at h1
      rw [div_le_iff₀ hε]
      linarith
    have hupow : u ^ (-ε) = a j ^ (η - 1) * Z ^ ε := by
      dsimp [u]
      rw [Real.div_rpow (Real.rpow_nonneg (ha j).le _) hZ.le, ← Real.rpow_mul (ha j).le,
        Real.rpow_neg hZ.le, div_inv_eq_mul]
      congr 2
      dsimp [ε]
      field_simp [hη0.ne']
      ring
    have hmul := mul_le_mul_of_nonneg_left hlog_lb (mul_pos (hw j) (ha j)).le
    refine (le_of_eq ?_).trans hmul
    rw [hupow]
    have hap : a j * a j ^ (η - 1) = a j ^ η := by
      calc a j * a j ^ (η - 1) = a j ^ (1 : ℝ) * a j ^ (η - 1) := by rw [Real.rpow_one]
        _ = a j ^ (1 + (η - 1)) := (Real.rpow_add (ha j) 1 (η - 1)).symm
        _ = a j ^ η := by ring_nf
    calc (1 / ε) * (w j * a j - w j * a j ^ η * Z ^ ε)
        = (1 / ε) * (w j * a j - w j * (a j * a j ^ (η - 1)) * Z ^ ε) := by rw [hap]
      _ = w j * a j * ((1 - a j ^ (η - 1) * Z ^ ε) / ε) := by ring
  -- Step 2: Sum over `j` and apply Jensen's inequality to the convex map `x ↦ x ^ η⁻¹`.
  have hsum_lb : (1 / ε) * ((∑ j, w j * a j) - Z ^ η⁻¹) ≤
      ∑ j, w j * a j * Real.log (a j ^ η / Z) := by
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpt j
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul] at h1
    have hZpow : Z * Z ^ ε = Z ^ η⁻¹ := by
      calc Z * Z ^ ε = Z ^ (1 : ℝ) * Z ^ ε := by rw [Real.rpow_one]
        _ = Z ^ (1 + ε) := (Real.rpow_add hZ 1 ε).symm
        _ = Z ^ η⁻¹ := by congr 1; dsimp [ε]; ring
    rwa [hZpow] at h1
  have hjensen : Z ^ η⁻¹ ≤ ∑ j, w j * a j := by
    have h2 := (convexOn_rpow hinv_gt.le).map_sum_le (t := Finset.univ) (w := w)
      (p := fun j ↦ a j ^ η) (fun j _ ↦ (hw j).le) hw1
      (fun j _ ↦ Real.rpow_nonneg (ha j).le _)
    simp only [smul_eq_mul] at h2
    refine h2.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [← Real.rpow_mul (ha j).le, mul_inv_cancel₀ hη0.ne', Real.rpow_one]
  exact (mul_nonneg (one_div_pos.2 hε).le (sub_nonneg.2 hjensen)).trans hsum_lb

/-- Every coordinate of `simplexPowerUpdate` is strictly positive. -/
theorem simplexPowerUpdate_pos {J : ℕ} {w r : Fin J → ℝ} {η c : ℝ}
    (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1) (hr : ∀ j, 0 < r j) (hc : 0 ≤ c) (j : Fin J) :
    0 < simplexPowerUpdate w r η c j := by
  rw [simplexPowerUpdate_apply]
  exact div_pos (mul_pos (hw j) (Real.rpow_pos_of_pos (by linarith [hr j]) η))
    (sum_simplexPowerUpdate_denom_pos hw hw1 hr hc)

/-- The coordinates of `simplexPowerUpdate` sum to `1`. -/
theorem sum_simplexPowerUpdate {J : ℕ} {w r : Fin J → ℝ} {η c : ℝ}
    (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1) (hr : ∀ j, 0 < r j) (hc : 0 ≤ c) :
    ∑ j, simplexPowerUpdate w r η c j = 1 := by
  simp_rw [simplexPowerUpdate_apply, ← Finset.sum_div]
  exact div_self (sum_simplexPowerUpdate_denom_pos hw hw1 hr hc).ne'

/-- `simplexPowerUpdate` defines a discrete probability distribution on `Fin J`. -/
theorem isProbDist_simplexPowerUpdate {J : ℕ} {w r : Fin J → ℝ} {η c : ℝ}
    (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1) (hr : ∀ j, 0 < r j) (hc : 0 ≤ c) :
    IsProbDist (simplexPowerUpdate w r η c) :=
  isProbDist_iff.2 ⟨fun j ↦ (simplexPowerUpdate_pos hw hw1 hr hc j).le,
    sum_simplexPowerUpdate hw hw1 hr hc⟩

/-- Nonnegativity of the weighted log-ratio for the power-like simplex weight update with
$\eta \in (0, 1]$ and $c \ge 0$:
$0 \le \sum_j w_j r_j \log (w_j^{\mathrm{new}} / w_j)$. -/
theorem sum_weighted_log_simplexPowerUpdate_nonneg {J : ℕ} {w r : Fin J → ℝ} {η c : ℝ}
    (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1) (hr : ∀ j, 0 < r j) (hc : 0 ≤ c)
    (hη : η ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ ∑ j, w j * r j * Real.log (simplexPowerUpdate w r η c j / w j) := by
  let w' : Fin J → ℝ := simplexPowerUpdate w r η c
  have hw'_pos : ∀ j, 0 < w' j := simplexPowerUpdate_pos hw hw1 hr hc
  have hw'1 : ∑ j, w' j = 1 := sum_simplexPowerUpdate hw hw1 hr hc
  have hgibbs_w : ∑ j, w j * Real.log (w' j / w j) ≤ 0 :=
    sum_mul_log_div_nonpos hw hw1 hw'_pos hw'1
  let a : Fin J → ℝ := fun j ↦ r j + c
  have ha : ∀ j, 0 < a j := fun j ↦ by
    dsimp [a]
    linarith [hr j]
  set Z := ∑ l, w l * a l ^ η
  have hZ : 0 < Z := sum_simplexPowerUpdate_denom_pos hw hw1 hr hc
  have hratio : ∀ j, w' j / w j = a j ^ η / Z := fun j ↦ by
    dsimp [w', a]
    rw [simplexPowerUpdate_apply]
    have hZ_eq : ∑ l, w l * (r l + c) ^ η = Z := rfl
    rw [hZ_eq]
    field_simp [(hw j).ne', hZ.ne']
  -- Step 1: Establish nonnegativity for the shifted scores `a_j = r_j + c`.
  have hmain : 0 ≤ ∑ j, w j * a j * Real.log (a j ^ η / Z) := by
    rcases hη.2.eq_or_lt with rfl | hη_lt
    · simp only [Real.rpow_one]
      let β : Fin J → ℝ := fun j ↦ w j * a j / Z
      have hβ_pos : ∀ j, 0 < β j := fun j ↦ div_pos (mul_pos (hw j) (ha j)) hZ
      have hβ1 : ∑ j, β j = 1 := by
        simp only [β, ← Finset.sum_div]
        have hZ1 : Z = ∑ l, w l * a l := by simp [Z]
        rw [← hZ1, div_self hZ.ne']
      have hgibbs_β : ∑ j, β j * Real.log (w j / β j) ≤ 0 :=
        sum_mul_log_div_nonpos hβ_pos hβ1 hw hw1
      have hrew : ∑ j, w j * a j * Real.log (a j / Z) =
          -Z * ∑ j, β j * Real.log (w j / β j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hdiv : w j / β j = (a j / Z)⁻¹ := by
          dsimp [β]
          field_simp [(hw j).ne', (ha j).ne', hZ.ne']
        rw [hdiv, Real.log_inv]
        dsimp [β]
        field_simp [hZ.ne']
      rw [hrew]
      nlinarith
    · exact sum_weighted_log_rpow_div_nonneg_of_lt_one hw hw1 ha hη.1 hη_lt
  -- Step 2: Subtract the damping term `c * ∑ w_j log(w'_j / w_j) ≤ 0`.
  have hsplit : ∑ j, w j * r j * Real.log (w' j / w j) =
      (∑ j, w j * a j * Real.log (a j ^ η / Z)) - c * ∑ j, w j * Real.log (w' j / w j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hratio j]
    dsimp [a]
    ring
  rw [hsplit]
  nlinarith

end SimplexPowerUpdate

/-! ### Non-vacuity witness -/

section Witnesses

/-- Explicit two-component witness on `Fin 2` demonstrating strict positivity, simplex
normalization, and a strictly positive weighted log-ratio for `simplexPowerUpdate`. -/
theorem exists_fin_two_simplexPowerUpdate_witness :
    ∃ (w r : Fin 2 → ℝ) (η c : ℝ),
      (∀ j, 0 < w j) ∧ (∑ j, w j = 1) ∧ (∀ j, 0 < r j) ∧ 0 ≤ c ∧ η ∈ Set.Ioc (0 : ℝ) 1 ∧
      (∀ j, 0 < simplexPowerUpdate w r η c j) ∧
      (∑ j, simplexPowerUpdate w r η c j = 1) ∧
      0 < ∑ j, w j * r j * Real.log (simplexPowerUpdate w r η c j / w j) := by
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let r : Fin 2 → ℝ := ![1, 4]
  have hw : ∀ j, 0 < w j := fun j ↦ by fin_cases j <;> norm_num [w]
  have hw1 : ∑ j, w j = 1 := by
    simp [Fin.sum_univ_two, w]
    norm_num
  have hr : ∀ j, 0 < r j := fun j ↦ by fin_cases j <;> norm_num [r]
  refine ⟨w, r, 1 / 2, 0, hw, hw1, hr, le_rfl, by norm_num,
    simplexPowerUpdate_pos hw hw1 hr le_rfl, sum_simplexPowerUpdate hw hw1 hr le_rfl, ?_⟩
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h0 : simplexPowerUpdate w r (1 / 2) 0 0 = 1 / 3 := by
    simp only [simplexPowerUpdate_apply, Fin.sum_univ_two, w, r, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero, Real.one_rpow, h4]
    norm_num
  have h1 : simplexPowerUpdate w r (1 / 2) 0 1 = 2 / 3 := by
    simp only [simplexPowerUpdate_apply, Fin.sum_univ_two, w, r, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero, Real.one_rpow, h4]
    norm_num
  rw [Fin.sum_univ_two, h0, h1]
  simp only [w, r, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcalc : 1 / 2 * 1 * Real.log (1 / 3 / (1 / 2)) + 1 / 2 * 4 * Real.log (2 / 3 / (1 / 2)) =
      1 / 2 * Real.log (512 / 243) := by
    have hlog : Real.log (512 / 243 : ℝ) = Real.log (2 / 3) + 4 * Real.log (4 / 3) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
        ← Real.log_mul (by norm_num) (by norm_num)]
      congr 1
      norm_num
    have ha : (1 / 3 / (1 / 2) : ℝ) = 2 / 3 := by norm_num
    have hb : (2 / 3 / (1 / 2) : ℝ) = 4 / 3 := by norm_num
    rw [ha, hb, hlog]
    ring
  rw [hcalc]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

end Witnesses

end InformationTheory
