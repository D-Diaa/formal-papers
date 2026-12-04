module

public import PaperLib.Probability.Concentration.InhomogeneousMaximal.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Inhomogeneous Sub-Gamma Maximal Inequalities and Witnesses

This module develops inhomogeneous sub-gamma maximal inequalities and nontrivial witnesses
building on `PaperLib.Probability.Concentration.InhomogeneousMaximal.Basic`:

1. **Sub-gamma maximal inequalities**: `12 * V + 16 * A` expectation and integrability bounds for
   `⨆ i ∈ I, max (Y i ω) 0` under `ProbabilityTheory.HasSubGammaMGF`, guarded `ℝ≥0` rational
   Bernstein tails, positive `ℝ` rational Bernstein tails, `Set.univ` specializations, and
   two-sided `HasTwoSidedSubGammaMGF` bounds.
2. **Non-vacuity and sharpness witnesses**: nontrivial `[Nontrivial]` infinite-product Rademacher
   (inhomogeneous sub-Gaussian) and Laplace (inhomogeneous non-sub-Gaussian sub-gamma) positive
   witnesses, plus an i.i.d. Gaussian sharpness witness showing that the `Real.log (i + 2)` growth
   weight cannot be omitted.

## Main declarations

* `ProbabilityTheory.lintegral_iSup_ofReal_le_inhomSubGamma_of_tail`,
  `ProbabilityTheory.lintegral_iSup_ofReal_le_inhomSubGamma_of_tail_univ`,
  `ProbabilityTheory.integrable_iSup_posPart_of_inhomSubGamma_tail`,
  `ProbabilityTheory.integrable_iSup_posPart_of_inhomSubGamma_tail_univ`,
  `ProbabilityTheory.integral_iSup_posPart_le_inhomSubGamma_of_tail`,
  `ProbabilityTheory.integral_iSup_posPart_le_inhomSubGamma_of_tail_univ`,
  `ProbabilityTheory.integral_iSup_posPart_le_inhomSubGamma_of_pos_tail`,
  `ProbabilityTheory.integral_iSup_posPart_le_inhomSubGamma_of_pos_tail_univ`,
  `ProbabilityTheory.integrable_iSup_posPart_of_hasSubGammaMGF`,
  `ProbabilityTheory.integrable_iSup_posPart_of_hasSubGammaMGF_univ`,
  `ProbabilityTheory.integral_iSup_posPart_le_inhomSubGamma_of_hasSubGammaMGF`,
  `ProbabilityTheory.integral_iSup_posPart_le_inhomSubGamma_of_hasSubGammaMGF_univ`,
  `ProbabilityTheory.integrable_iSup_abs_of_hasTwoSidedSubGammaMGF`,
  `ProbabilityTheory.integrable_iSup_abs_of_hasTwoSidedSubGammaMGF_univ`,
  `ProbabilityTheory.integral_iSup_abs_le_two_mul_inhomSubGamma_of_hasTwoSidedSubGammaMGF`,
  `ProbabilityTheory.integral_iSup_abs_le_two_mul_inhomSubGamma_of_hasTwoSidedSubGammaMGF_univ`
* `ProbabilityTheory.exists_nontrivial_inhomSubgaussian_witness`,
  `ProbabilityTheory.exists_nontrivial_inhomSubGamma_nonSubgaussian_witness`,
  `ProbabilityTheory.exists_nontrivial_inhomMaximal_log_sharpness_witness`
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Sub-gamma inhomogeneous maximal inequalities -/

section SubGammaMaximal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]

private lemma log_two_le_log_nat_add_two' (i : ℕ) : Real.log 2 ≤ Real.log ((i : ℝ) + 2) :=
  Real.log_le_log zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) i])

private lemma log_nat_add_two_pos' (i : ℕ) : 0 < Real.log ((i : ℝ) + 2) :=
  (Real.log_pos one_lt_two).trans_le (log_two_le_log_nat_add_two' i)

private lemma sqrt_add_le_sqrt_add_sqrt' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y]

private lemma hasSum_one_div_add_one_mul_add_two' :
    HasSum (fun i : ℕ ↦ (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  have htele : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) =
        1 - 1 / ((n : ℝ) + 1) := by
    intro n
    have hterm : ∀ i : ℕ, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) =
        1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2) := fun i ↦ by field_simp; ring
    simp_rw [hterm]
    convert Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) n using 2 <;>
      simp [Nat.cast_add, add_assoc, one_add_one_eq_two]
  simp_rw [htele]
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.sub hinv

private lemma integral_comp_add_right_Ioi_sub (f : ℝ → ℝ) (a d : ℝ) :
    ∫ x in Ioi a, f (x + d) = ∫ x in Ioi (a + d), f x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have hrew : (Ioi a).indicator (fun x ↦ f (x + d)) =
      fun x ↦ (Ioi (a + d)).indicator f (x + d) := by
    ext x; simp only [Set.indicator, mem_Ioi]; split_ifs <;> first | rfl | linarith
  rw [hrew]; exact MeasureTheory.integral_add_right_eq_self _ d

private lemma integrableOn_comp_sub_right_Ioi_iff' {f : ℝ → ℝ} {a : ℝ} :
    IntegrableOn (fun x ↦ f (x - a)) (Ioi a) ↔ IntegrableOn f (Ioi (0 : ℝ)) := by
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integrable_indicator_iff measurableSet_Ioi]
  have hrew : (Ioi a).indicator (fun x ↦ f (x - a)) =
      fun x ↦ (Ioi (0 : ℝ)).indicator f (x - a) := by
    ext x; simp only [Set.indicator, mem_Ioi]; split_ifs <;> first | rfl | linarith
  rw [hrew]
  exact ⟨fun h ↦ by simpa using h.comp_add_right a, fun h ↦ h.comp_sub_right a⟩

private lemma subGamma_tail_of_hasSubGammaMGF
    {Y : Ω → ℝ} {v a : ℝ≥0} (hsg : HasSubGammaMGF Y v a μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ Y ω} ≤
      if v = 0 ∧ a = 0 then (if ε = 0 then 1 else 0)
      else Real.exp (-ε ^ 2 / (2 * ((v : ℝ) + (a : ℝ) * ε))) := by
  split_ifs with hva hε0
  · rw [hε0]; exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  · rcases hva with ⟨rfl, rfl⟩
    exact (hsg.measureReal_ge_eq_zero_of_zero_of_pos (lt_of_le_of_ne hε (Ne.symm hε0))).le
  · exact hsg.measureReal_ge_le hε

private lemma subGamma_envelope_integral_le {V A : ℝ} (hV0 : 0 ≤ V) (hA0 : 0 ≤ A) :
    let vStar : ℝ := V ^ 2 / Real.log 2
    let aStar : ℝ := A / Real.log 2
    let h_env : ℝ → ℝ := fun ε ↦
      (if V = 0 then 0 else Real.exp (-ε ^ 2 / (8 * vStar))) +
        (if A = 0 then 0 else Real.exp (-ε / (4 * aStar)))
    (∀ ε, 0 ≤ h_env ε) ∧ IntegrableOn h_env (Ioi (0 : ℝ)) ∧
      ∫ ε in Ioi (0 : ℝ), h_env ε ≤ 4 * V + 8 * A := by
  intro vStar aStar h_env
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  let f₁ : ℝ → ℝ := fun ε ↦ if V = 0 then 0 else Real.exp (-ε ^ 2 / (8 * vStar))
  let f₂ : ℝ → ℝ := fun ε ↦ if A = 0 then 0 else Real.exp (-ε / (4 * aStar))
  have hf₁_int : IntegrableOn f₁ (Ioi (0 : ℝ)) := by
    by_cases hV : V = 0
    · simp only [f₁, hV, ↓reduceIte]; exact integrableOn_zero
    · simp only [f₁, hV, ↓reduceIte]
      have hV_pos : 0 < V := lt_of_le_of_ne hV0 (Ne.symm hV)
      have hvStar_pos : 0 < vStar := by dsimp [vStar]; positivity
      rw [show (fun ε : ℝ ↦ Real.exp (-ε ^ 2 / (8 * vStar))) =
          fun ε : ℝ ↦ Real.exp (-(1 / (8 * vStar)) * ε ^ 2) by ext ε; congr 1; ring]
      exact (integrable_exp_neg_mul_sq (by positivity)).integrableOn
  have hf₂_int : IntegrableOn f₂ (Ioi (0 : ℝ)) := by
    by_cases hA : A = 0
    · simp only [f₂, hA, ↓reduceIte]; exact integrableOn_zero
    · simp only [f₂, hA, ↓reduceIte]
      have hA_pos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
      have haStar_pos : 0 < aStar := by dsimp [aStar]; positivity
      rw [show (fun ε : ℝ ↦ Real.exp (-ε / (4 * aStar))) =
          fun ε : ℝ ↦ Real.exp (-(1 / (4 * aStar)) * ε) by ext ε; congr 1; ring]
      exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 0
  have hf₁_le : ∫ ε in Ioi (0 : ℝ), f₁ ε ≤ 4 * V := by
    by_cases hV : V = 0
    · simp [f₁, hV]
    · simp only [f₁, hV, ↓reduceIte]
      have hV_pos : 0 < V := lt_of_le_of_ne hV0 (Ne.symm hV)
      have hvStar_pos : 0 < vStar := by dsimp [vStar]; positivity
      rw [show (fun ε : ℝ ↦ Real.exp (-ε ^ 2 / (8 * vStar))) =
          fun ε : ℝ ↦ Real.exp (-(1 / (8 * vStar)) * ε ^ 2) by ext ε; congr 1; ring,
        integral_gaussian_Ioi (1 / (8 * vStar)),
        show Real.sqrt (Real.pi / (1 / (8 * vStar))) / 2 = Real.sqrt (2 * Real.pi * vStar) by
          rw [div_div_eq_mul_div, div_one,
            show Real.pi * (8 * vStar) = 2 ^ 2 * (2 * Real.pi * vStar) by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have hfrac : 2 * Real.pi / Real.log 2 < 16 := by rw [div_lt_iff₀ hlog2_pos]; linarith
      have hv_bd : 2 * Real.pi * vStar ≤ 16 * V ^ 2 := by
        dsimp [vStar]
        rw [show 2 * Real.pi * (V ^ 2 / Real.log 2) = (2 * Real.pi / Real.log 2) * V ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hfrac.le (sq_nonneg V)
      linarith [show (4 * V) ^ 2 = 16 * V ^ 2 by ring]
  have hf₂_le : ∫ ε in Ioi (0 : ℝ), f₂ ε ≤ 8 * A := by
    by_cases hA : A = 0
    · simp [f₂, hA]
    · simp only [f₂, hA, ↓reduceIte]
      have hA_pos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
      have haStar_pos : 0 < aStar := by dsimp [aStar]; positivity
      rw [show (fun ε : ℝ ↦ Real.exp (-ε / (4 * aStar))) =
          fun ε : ℝ ↦ Real.exp (-(1 / (4 * aStar)) * ε) by ext ε; congr 1; ring,
        integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 0,
        show -Real.exp (-(1 / (4 * aStar)) * 0) / -(1 / (4 * aStar)) = 4 * aStar by
          simp only [mul_zero, Real.exp_zero]; field_simp]
      have hfrac : 4 / Real.log 2 < 8 := by rw [div_lt_iff₀ hlog2_pos]; linarith
      dsimp [aStar]; rw [show 4 * (A / Real.log 2) = (4 / Real.log 2) * A by ring]
      exact mul_le_mul_of_nonneg_right hfrac.le hA0
  refine ⟨fun ε ↦ add_nonneg (by split_ifs <;> positivity)
    (by split_ifs <;> positivity), hf₁_int.add hf₂_int, ?_⟩
  linarith [integral_add hf₁_int hf₂_int]

private lemma subGamma_tail_at_add_le
    {Y : ℕ → Ω → ℝ} {v a : ℕ → ℝ≥0} {I : Set ℕ} {V A : ℝ}
    (hV0 : 0 ≤ V) (hV : ∀ i ∈ I, Real.sqrt ((v i : ℝ) * Real.log ((i : ℝ) + 2)) ≤ V)
    (hA0 : 0 ≤ A) (hA : ∀ i ∈ I, (a i : ℝ) * Real.log ((i : ℝ) + 2) ≤ A)
    (hv_le_star : ∀ i ∈ I, (v i : ℝ) ≤ V ^ 2 / Real.log 2)
    (ha_le_star : ∀ i ∈ I, (a i : ℝ) ≤ A / Real.log 2)
    (htail : ∀ i ∈ I, ∀ ε : ℝ, 0 ≤ ε → μ.real {ω | ε ≤ Y i ω} ≤
      if v i = 0 ∧ a i = 0 then (if ε = 0 then 1 else 0)
      else Real.exp (-ε ^ 2 / (2 * ((v i : ℝ) + (a i : ℝ) * ε))))
    {ε r : ℝ} (hε : 0 < ε) (hr_pos : 0 < r)
    (hv_sqrt_le : Real.sqrt (2 * (V ^ 2 / Real.log 2) * r) ≤ ε / 2)
    (ha_mul_le : 2 * (A / Real.log 2) * r ≤ ε / 2) (i : I) :
    μ {ω | (2 * V + 4 * A) + ε ≤ Y i.1 ω} ≤
      ENNReal.ofReal (Real.exp (-r) / (((i.1 : ℝ) + 1) * ((i.1 : ℝ) + 2))) := by
  rcases i with ⟨i, hi⟩
  set t : ℝ := (2 * V + 4 * A) + ε
  set δ : ℝ := Real.exp (-r)
  have hδ_pos : 0 < δ := Real.exp_pos (-r)
  have hδ_lt_one : δ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr_pos)
  have ht_pos : 0 < t := by dsimp [t]; linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  change μ.real {ω | t ≤ Y i ω} ≤ δ / (((i : ℝ) + 1) * ((i : ℝ) + 2))
  by_cases hva : v i = 0 ∧ a i = 0
  · exact (by simpa [hva, ht_pos.ne'] using htail i hi t ht_pos.le :
      μ.real {ω | t ≤ Y i ω} ≤ 0).trans (by positivity)
  · have hden_ge : (2 : ℝ) ≤ ((i : ℝ) + 1) * ((i : ℝ) + 2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    set s : ℝ := Real.log ((((i : ℝ) + 1) * ((i : ℝ) + 2)) / δ)
    have hs_pos : 0 < s := Real.log_pos ((one_lt_div hδ_pos).mpr (by linarith))
    have hs_le : s ≤ 2 * Real.log ((i : ℝ) + 2) + r := by
      have hprod_le : ((i : ℝ) + 1) * ((i : ℝ) + 2) ≤ ((i : ℝ) + 2) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) i]
      refine (Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right hprod_le hδ_pos.le)).trans_eq ?_
      rw [Real.log_div (by positivity) hδ_pos.ne', Real.log_pow, Nat.cast_ofNat, Real.log_exp]; ring
    set q : ℝ := Real.sqrt (2 * (v i : ℝ) * s) + 2 * (a i : ℝ) * s
    have hq_pos : 0 < q := by
      by_cases hv0 : v i = 0
      · have ha_pos : 0 < (a i : ℝ) := NNReal.coe_pos.mpr
          (pos_iff_ne_zero.mpr fun ha ↦ hva ⟨hv0, ha⟩)
        dsimp [q]; positivity
      · have hv_pos : 0 < (v i : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0)
        have hsq_pos : 0 < Real.sqrt (2 * (v i : ℝ) * s) := Real.sqrt_pos.mpr (by positivity)
        dsimp [q]; positivity
    have hsqrt_q : Real.sqrt (2 * (v i : ℝ) * s) ≤ 2 * V + ε / 2 := by
      calc Real.sqrt (2 * (v i : ℝ) * s)
          ≤ Real.sqrt (4 * ((v i : ℝ) * Real.log ((i : ℝ) + 2)) + 2 * (v i : ℝ) * r) := by
            refine Real.sqrt_le_sqrt ?_
            have hmul := mul_le_mul_of_nonneg_left hs_le (by positivity : 0 ≤ 2 * (v i : ℝ))
            linarith
        _ ≤ Real.sqrt (4 * ((v i : ℝ) * Real.log ((i : ℝ) + 2))) + Real.sqrt (2 * (v i : ℝ) * r) :=
            sqrt_add_le_sqrt_add_sqrt'
              (mul_nonneg (by norm_num) (mul_nonneg (v i).coe_nonneg (log_nat_add_two_pos' i).le))
              (mul_nonneg (mul_nonneg zero_le_two (v i).coe_nonneg) hr_pos.le)
        _ ≤ 2 * V + Real.sqrt (2 * (V ^ 2 / Real.log 2) * r) := by
            refine add_le_add ?_ (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hv_le_star i hi) zero_le_two) hr_pos.le))
            rw [show 4 * ((v i : ℝ) * Real.log ((i : ℝ) + 2)) =
                2 ^ 2 * ((v i : ℝ) * Real.log ((i : ℝ) + 2)) by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
            exact mul_le_mul_of_nonneg_left (hV i hi) zero_le_two
        _ ≤ 2 * V + ε / 2 := add_le_add le_rfl hv_sqrt_le
    have ha_q : 2 * (a i : ℝ) * s ≤ 4 * A + ε / 2 := by
      calc 2 * (a i : ℝ) * s
          ≤ 2 * (a i : ℝ) * (2 * Real.log ((i : ℝ) + 2) + r) :=
            mul_le_mul_of_nonneg_left hs_le (by positivity)
        _ = 4 * ((a i : ℝ) * Real.log ((i : ℝ) + 2)) + 2 * (a i : ℝ) * r := by ring
        _ ≤ 4 * A + 2 * (A / Real.log 2) * r :=
            add_le_add (mul_le_mul_of_nonneg_left (hA i hi) (by norm_num))
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (ha_le_star i hi) zero_le_two) hr_pos.le)
        _ ≤ 4 * A + ε / 2 := add_le_add le_rfl ha_mul_le
    have hq_le_t : q ≤ t := by dsimp [q, t]; linarith
    have htail_q : μ.real {ω | q ≤ Y i ω} ≤
        Real.exp (-q ^ 2 / (2 * ((v i : ℝ) + (a i : ℝ) * q))) := by
      simpa [hva] using htail i hi q hq_pos.le
    have hexp_le : Real.exp (-q ^ 2 / (2 * ((v i : ℝ) + (a i : ℝ) * q))) ≤ Real.exp (-s) := by
      refine Real.exp_le_exp.mpr ?_
      have hden_pos : 0 < 2 * ((v i : ℝ) + (a i : ℝ) * q) := by
        by_cases hv0 : v i = 0
        · have ha_pos : 0 < (a i : ℝ) := NNReal.coe_pos.mpr
            (pos_iff_ne_zero.mpr fun ha ↦ hva ⟨hv0, ha⟩)
          positivity
        · have hv_pos : 0 < (v i : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0)
          positivity
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos]
      have hsq_vs : Real.sqrt (2 * (v i : ℝ) * s) ^ 2 = 2 * (v i : ℝ) * s :=
        Real.sq_sqrt (by positivity)
      have hcross_nn : 0 ≤ (a i : ℝ) * s * Real.sqrt (2 * (v i : ℝ) * s) := by positivity
      dsimp [q]; nlinarith [hsq_vs, hcross_nn]
    have hexp_eq : Real.exp (-s) = δ / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
      dsimp [s]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    exact (measureReal_mono fun _ hω ↦ hq_le_t.trans hω).trans (htail_q.trans (hexp_le.trans_eq
      hexp_eq))

/-- **`ℝ≥0∞` sub-gamma inhomogeneous maximal inequality**: under rational Bernstein tails with
`Real.sqrt ((v i : ℝ) * Real.log (i + 2)) ≤ V` and `(a i : ℝ) * Real.log (i + 2) ≤ A`,
`∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal (Y i ω)) ∂μ ≤ ENNReal.ofReal (12 * V + 16 * A)`. -/
theorem lintegral_iSup_ofReal_le_inhomSubGamma_of_tail
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v a : ℕ → ℝ≥0} {I : Set ℕ} {V A : ℝ}
    (hV0 : 0 ≤ V) (hV : ∀ i ∈ I, Real.sqrt ((v i : ℝ) * Real.log ((i : ℝ) + 2)) ≤ V)
    (hA0 : 0 ≤ A) (hA : ∀ i ∈ I, (a i : ℝ) * Real.log ((i : ℝ) + 2) ≤ A)
    (htail : ∀ i ∈ I, ∀ ε : ℝ, 0 ≤ ε → μ.real {ω | ε ≤ Y i ω} ≤
      if v i = 0 ∧ a i = 0 then (if ε = 0 then 1 else 0)
      else Real.exp (-ε ^ 2 / (2 * ((v i : ℝ) + (a i : ℝ) * ε)))) :
    ∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal (Y i ω)) ∂μ ≤ ENNReal.ofReal (12 * V + 16 * A) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set vStar : ℝ := V ^ 2 / Real.log 2
  set aStar : ℝ := A / Real.log 2
  have hv_sq_le : ∀ i ∈ I, (v i : ℝ) * Real.log ((i : ℝ) + 2) ≤ V ^ 2 := fun i hi ↦ by
    have hnn := mul_nonneg (v i).coe_nonneg (log_nat_add_two_pos' i).le
    calc (v i : ℝ) * Real.log ((i : ℝ) + 2) =
          (Real.sqrt ((v i : ℝ) * Real.log ((i : ℝ) + 2))) ^ 2 := (Real.sq_sqrt hnn).symm
      _ ≤ V ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hV i hi) 2
  have hv_le_star : ∀ i ∈ I, (v i : ℝ) ≤ vStar := fun i hi ↦
    ((le_div_iff₀ (log_nat_add_two_pos' i)).mpr (hv_sq_le i hi)).trans
      (div_le_div_of_nonneg_left (sq_nonneg V) hlog2_pos (log_two_le_log_nat_add_two' i))
  have ha_le_star : ∀ i ∈ I, (a i : ℝ) ≤ aStar := fun i hi ↦
    ((le_div_iff₀ (log_nat_add_two_pos' i)).mpr (hA i hi)).trans
      (div_le_div_of_nonneg_left hA0 hlog2_pos (log_two_le_log_nat_add_two' i))
  by_cases hVA0 : V = 0 ∧ A = 0
  · have h_zero : ∀ i ∈ I, ∀ ε : ℝ, 0 < ε → μ.real {ω | ε ≤ Y i ω} ≤ 0 := by
      intro i hi ε hε
      have hlog_pos := log_nat_add_two_pos' i
      have hv0 : v i = 0 := NNReal.coe_eq_zero.mp (le_antisymm
        (nonpos_of_mul_nonpos_left (by simpa [hVA0.1] using hv_sq_le i hi) hlog_pos)
        (v i).coe_nonneg)
      have ha0 : a i = 0 := NNReal.coe_eq_zero.mp (le_antisymm
        (nonpos_of_mul_nonpos_left (by simpa [hVA0.2] using hA i hi) hlog_pos)
        (a i).coe_nonneg)
      simpa [hv0, ha0, hε.ne'] using htail i hi ε hε.le
    rw [lintegral_iSup_ofReal_eq_zero_of_ae_le_zero μ h_zero]; exact bot_le
  · set C₀ : ℝ := 2 * V + 4 * A
    let h_env : ℝ → ℝ := fun ε ↦
      (if V = 0 then 0 else Real.exp (-ε ^ 2 / (8 * vStar))) +
        (if A = 0 then 0 else Real.exp (-ε / (4 * aStar)))
    obtain ⟨hh_nn, hh_int, hh_le⟩ := subGamma_envelope_integral_le hV0 hA0
    let g : ℝ → ℝ := fun t ↦ h_env (t - C₀)
    have hg_le : ∫ t in Ioi C₀, g t ≤ 4 * V + 8 * A := by
      rw [show (∫ t in Ioi C₀, g t) = ∫ ε in Ioi (0 : ℝ), h_env ε from by
        simpa [g] using (integral_comp_add_right_Ioi_sub g 0 C₀).symm]
      exact hh_le
    have htail_env : ∀ t : ℝ, C₀ < t →
        (∑' i : I, μ {ω | t ≤ Y i.1 ω}) ≤ ENNReal.ofReal (g t) := by
      intro t ht
      set ε : ℝ := t - C₀
      have hε : 0 < ε := sub_pos.mpr ht
      let r₁ : ℝ := ε ^ 2 / (8 * vStar)
      let r₂ : ℝ := ε / (4 * aStar)
      let r : ℝ := if V = 0 then r₂ else if A = 0 then r₁ else min r₁ r₂
      have hr_pos : 0 < r := by
        dsimp [r, r₁, r₂]
        by_cases hV : V = 0
        · have hA_pos : 0 < A := lt_of_le_of_ne hA0 (fun h ↦ hVA0 ⟨hV, h.symm⟩)
          have haStar_pos : 0 < aStar := by dsimp [aStar]; positivity
          simp only [hV, ↓reduceIte]; positivity
        · have hV_pos : 0 < V := lt_of_le_of_ne hV0 (Ne.symm hV)
          have hvStar_pos : 0 < vStar := by dsimp [vStar]; positivity
          by_cases hA : A = 0
          · simp only [hV, ↓reduceIte, hA]; positivity
          · have hA_pos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
            have haStar_pos : 0 < aStar := by dsimp [aStar]; positivity
            simp only [hV, ↓reduceIte, hA]; exact lt_min (by positivity) (by positivity)
      have hv_sqrt_le : Real.sqrt (2 * vStar * r) ≤ ε / 2 := by
        by_cases hV : V = 0
        · simp [vStar, hV]; linarith
        · have hV_pos : 0 < V := lt_of_le_of_ne hV0 (Ne.symm hV)
          have hvStar_pos : 0 < vStar := by dsimp [vStar]; positivity
          have hr_le : r ≤ r₁ := by
            dsimp [r]; simp only [hV, ↓reduceIte]
            split_ifs
            · exact le_rfl
            · exact min_le_left _ _
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          have hmul : 2 * vStar * r ≤ ε ^ 2 / 4 :=
            (mul_le_mul_of_nonneg_left hr_le (by positivity)).trans_eq
              (by dsimp [r₁]; field_simp; ring)
          linarith [show (ε / 2) ^ 2 = ε ^ 2 / 4 by ring]
      have ha_mul_le : 2 * aStar * r ≤ ε / 2 := by
        by_cases hA : A = 0
        · simp [aStar, hA]; linarith
        · have hA_pos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
          have haStar_pos : 0 < aStar := by dsimp [aStar]; positivity
          have hr_le : r ≤ r₂ := by
            dsimp [r]; split_ifs <;> [exact le_rfl; exact min_le_right _ _]
          exact (mul_le_mul_of_nonneg_left hr_le (by positivity)).trans_eq
            (by dsimp [r₂]; field_simp; ring)
      have hexp_r : Real.exp (-r) ≤ h_env ε := by
        dsimp [r, h_env, r₁, r₂]
        by_cases hV : V = 0
        · have hA_ne : A ≠ 0 := fun hA ↦ hVA0 ⟨hV, hA⟩
          simp only [hV, ↓reduceIte, hA_ne, zero_add]
          exact le_of_eq (by congr 1; ring)
        · by_cases hA : A = 0
          · simp only [hV, ↓reduceIte, hA, add_zero]
            exact le_of_eq (by congr 1; ring)
          · simp only [hV, ↓reduceIte, hA]
            have hmin : Real.exp (-min r₁ r₂) = max (Real.exp (-r₁)) (Real.exp (-r₂)) := by
              rcases le_total r₁ r₂ with h | h
              · simp [min_eq_left h, max_eq_left (Real.exp_le_exp.mpr (neg_le_neg h))]
              · simp [min_eq_right h, max_eq_right (Real.exp_le_exp.mpr (neg_le_neg h))]
            rw [hmin, show -r₁ = -ε ^ 2 / (8 * vStar) by dsimp [r₁]; ring,
              show -r₂ = -ε / (4 * aStar) by dsimp [r₂]; ring]
            exact max_le (le_add_of_le_of_nonneg le_rfl (Real.exp_pos _).le)
              (le_add_of_nonneg_of_le (Real.exp_pos _).le le_rfl)
      have ht_eq : t = C₀ + ε := by dsimp [ε]; ring
      have hterm : ∀ i : I, μ {ω | t ≤ Y i.1 ω} ≤
          ENNReal.ofReal (Real.exp (-r) / (((i.1 : ℝ) + 1) * ((i.1 : ℝ) + 2))) := fun i ↦
        ht_eq ▸ subGamma_tail_at_add_le μ hV0 hV hA0 hA hv_le_star ha_le_star htail hε hr_pos
          hv_sqrt_le ha_mul_le i
      let b : ℕ → ℝ := fun i ↦ Real.exp (-r) / (((i : ℝ) + 1) * ((i : ℝ) + 2))
      have htsum_sub : (∑' i : I, ENNReal.ofReal (b i.1)) ≤ ∑' i : ℕ, ENNReal.ofReal (b i) := by
        rw [tsum_subtype I (fun i ↦ ENNReal.ofReal (b i))]
        exact tsum_le_tsum fun i ↦ by by_cases hi : i ∈ I <;> simp [hi]
      calc (∑' i : I, μ {ω | t ≤ Y i.1 ω})
          ≤ ∑' i : I, ENNReal.ofReal (b i.1) := tsum_le_tsum hterm
        _ ≤ ∑' i : ℕ, ENNReal.ofReal (b i) := htsum_sub
        _ = ENNReal.ofReal (∑' i : ℕ, b i) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
              (hasSum_one_div_add_one_mul_add_two'.summable.mul_left (Real.exp (-r)) |>.congr
                fun i ↦ by dsimp [b]; ring)).symm
        _ = ENNReal.ofReal (Real.exp (-r)) := by
            congr 1; simp_rw [b, div_eq_mul_inv, ← one_div]
            rw [tsum_mul_left, hasSum_one_div_add_one_mul_add_two'.tsum_eq, mul_one]
        _ ≤ ENNReal.ofReal (g t) := ENNReal.ofReal_le_ofReal (by simpa [g, ε] using hexp_r)
    have hmain := lintegral_iSup_ofReal_le_of_tail_envelope μ hY (by dsimp [C₀]; positivity)
      (by positivity : 0 ≤ 4 * V + 8 * A) (fun t _ ↦ hh_nn (t - C₀))
      (integrableOn_comp_sub_right_Ioi_iff'.mpr hh_int) hg_le htail_env
    exact hmain.trans (ENNReal.ofReal_le_ofReal (by dsimp [C₀]; linarith))

/-- **`ℝ≥0∞` sub-gamma inhomogeneous maximal inequality** over all indices `ℕ`. -/
theorem lintegral_iSup_ofReal_le_inhomSubGamma_of_tail_univ
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v a : ℕ → ℝ≥0} {V A : ℝ}
    (hV0 : 0 ≤ V) (hV : ∀ i, Real.sqrt ((v i : ℝ) * Real.log ((i : ℝ) + 2)) ≤ V)
    (hA0 : 0 ≤ A) (hA : ∀ i, (a i : ℝ) * Real.log ((i : ℝ) + 2) ≤ A)
    (htail : ∀ i, ∀ ε : ℝ, 0 ≤ ε → μ.real {ω | ε ≤ Y i ω} ≤
      if v i = 0 ∧ a i = 0 then (if ε = 0 then 1 else 0)
      else Real.exp (-ε ^ 2 / (2 * ((v i : ℝ) + (a i : ℝ) * ε)))) :
    ∫⁻ ω, (⨆ i, ENNReal.ofReal (Y i ω)) ∂μ ≤ ENNReal.ofReal (12 * V + 16 * A) := by
  simpa only [Set.mem_univ, ciSup_pos] using
    lintegral_iSup_ofReal_le_inhomSubGamma_of_tail μ hY (I := Set.univ) hV0 (fun i _ ↦ hV i) hA0
      (fun i _ ↦ hA i) (fun i _ ↦ htail i)

/-- **Integrability** of `⨆ i ∈ I, max (Y i ω) 0` under rational Bernstein tails. -/
theorem integrable_iSup_posPart_of_inhomSubGamma_tail
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v a : ℕ → ℝ≥0} {I : Set ℕ} {V A : ℝ}
    (hV0 : 0 ≤ V) (hV : ∀ i ∈ I, Real.sqrt ((v i : ℝ) * Real.log ((i : ℝ) + 2)) ≤ V)
    (hA0 : 0 ≤ A) (hA : ∀ i ∈ I, (a i : ℝ) * Real.log ((i : ℝ) + 2) ≤ A)
    (htail : ∀ i ∈ I, ∀ ε : ℝ, 0 ≤ ε → μ.real {ω | ε ≤ Y i ω} ≤
      if v i = 0 ∧ a i = 0 then (if ε = 0 then 1 else 0)
      else Real.exp (-ε ^ 2 / (2 * ((v i : ℝ) + (a i : ℝ) * ε)))) :
    Integrable (fun ω ↦ ⨆ i ∈ I, max (Y i ω) 0) μ :=
  (integrable_and_integral_iSup_posPart_le_of_lintegral_le hY (by positivity)
    (lintegral_iSup_ofReal_le_inhomSubGamma_of_tail μ hY hV0 hV hA0 hA htail)).1

/-- **Integrability** of `⨆ i, max (Y i ω) 0` under rational Bernstein tails over `ℕ`. -/
theorem integrable_iSup_posPart_of_inhomSubGamma_tail_univ
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v a : ℕ → ℝ≥0} {V A : ℝ}
    (hV0 : 0 ≤ V) (hV : ∀ i, Real.sqrt ((v i : ℝ) * Real.log ((i : ℝ) + 2)) ≤ V)
    (hA0 : 0 ≤ A) (hA : ∀ i, (a i : ℝ) * Real.log ((i : ℝ) + 2) ≤ A)
    (htail : ∀ i, ∀ ε : ℝ, 0 ≤ ε → μ.real {ω | ε ≤ Y i ω} ≤
      if v i = 0 ∧ a i = 0 then (if ε = 0 then 1 else 0)
      else Real.exp (-ε ^ 2 / (2 * ((v i : ℝ) + (a i : ℝ) * ε)))) :
    Integrable (fun ω ↦ ⨆ i, max (Y i ω) 0) μ := by
  simpa only [Set.mem_univ, ciSup_pos] using
    integrable_iSup_posPart_of_inhomSubGamma_tail μ hY (I := Set.univ) hV0 (fun i _ ↦ hV i) hA0
      (fun i _ ↦ hA i) (fun i _ ↦ htail i)

/-- **Inhomogeneous sub-gamma maximal inequality from rational Bernstein tails**:
`∫ ω, (⨆ i ∈ I, max (Y i ω) 0) ∂μ ≤ 12 * V + 16 * A`. -/
theorem integral_iSup_posPart_le_inhomSubGamma_of_tail
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v a : ℕ → ℝ≥0} {I : Set ℕ} {V A : ℝ}
    (hV0 : 0 ≤ V) (hV : ∀ i ∈ I, Real.sqrt ((v i : ℝ) * Real.log ((i : ℝ) + 2)) ≤ V)
    (hA0 : 0 ≤ A) (hA : ∀ i ∈ I, (a i : ℝ) * Real.log ((i : ℝ) + 2) ≤ A)
    (htail : ∀ i ∈ I, ∀ ε : ℝ, 0 ≤ ε → μ.real {ω | ε ≤ Y i ω} ≤
      if v i = 0 ∧ a i = 0 then (if ε = 0 then 1 else 0)
      else Real.exp (-ε ^ 2 / (2 * ((v i : ℝ) + (a i : ℝ) * ε)))) :
    ∫ ω, (⨆ i ∈ I, max (Y i ω) 0) ∂μ ≤ 12 * V + 16 * A :=
  (integrable_and_integral_iSup_posPart_le_of_lintegral_le hY (by positivity)
    (lintegral_iSup_ofReal_le_inhomSubGamma_of_tail μ hY hV0 hV hA0 hA htail)).2.1

/-- **Inhomogeneous sub-gamma maximal inequality from rational Bernstein tails** over `ℕ`. -/
theorem integral_iSup_posPart_le_inhomSubGamma_of_tail_univ
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v a : ℕ → ℝ≥0} {V A : ℝ}
    (hV0 : 0 ≤ V) (hV : ∀ i, Real.sqrt ((v i : ℝ) * Real.log ((i : ℝ) + 2)) ≤ V)
    (hA0 : 0 ≤ A) (hA : ∀ i, (a i : ℝ) * Real.log ((i : ℝ) + 2) ≤ A)
    (htail : ∀ i, ∀ ε : ℝ, 0 ≤ ε → μ.real {ω | ε ≤ Y i ω} ≤
      if v i = 0 ∧ a i = 0 then (if ε = 0 then 1 else 0)
      else Real.exp (-ε ^ 2 / (2 * ((v i : ℝ) + (a i : ℝ) * ε)))) :
    ∫ ω, (⨆ i, max (Y i ω) 0) ∂μ ≤ 12 * V + 16 * A := by
  simpa only [Set.mem_univ, ciSup_pos] using
    integral_iSup_posPart_le_inhomSubGamma_of_tail μ hY (I := Set.univ) hV0 (fun i _ ↦ hV i) hA0
      (fun i _ ↦ hA i) (fun i _ ↦ htail i)

/-- **Positive-variance inhomogeneous sub-gamma maximal inequality** for real parameters
`v a : ℕ → ℝ` (`0 < v i`, `0 ≤ a i` on `I`) under raw rational Bernstein tails. -/
theorem integral_iSup_posPart_le_inhomSubGamma_of_pos_tail
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v a : ℕ → ℝ} {I : Set ℕ}
    (hv_pos : ∀ i ∈ I, 0 < v i) (ha_nn : ∀ i ∈ I, 0 ≤ a i) {V A : ℝ}
    (hV0 : 0 ≤ V) (hV : ∀ i ∈ I, Real.sqrt (v i * Real.log ((i : ℝ) + 2)) ≤ V)
    (hA0 : 0 ≤ A) (hA : ∀ i ∈ I, a i * Real.log ((i : ℝ) + 2) ≤ A)
    (htail : ∀ i ∈ I, ∀ ε : ℝ, 0 ≤ ε →
      μ.real {ω | ε ≤ Y i ω} ≤ Real.exp (-ε ^ 2 / (2 * (v i + a i * ε)))) :
    ∫ ω, (⨆ i ∈ I, max (Y i ω) 0) ∂μ ≤ 12 * V + 16 * A := by
  let v' : ℕ → ℝ≥0 := fun i ↦ Real.toNNReal (v i)
  let a' : ℕ → ℝ≥0 := fun i ↦ Real.toNNReal (a i)
  have hv'_coe : ∀ i ∈ I, (v' i : ℝ) = v i := fun i hi ↦ Real.coe_toNNReal _ (hv_pos i hi).le
  have ha'_coe : ∀ i ∈ I, (a' i : ℝ) = a i := fun i hi ↦ Real.coe_toNNReal _ (ha_nn i hi)
  have hv'_ne : ∀ i ∈ I, v' i ≠ 0 := fun i hi ↦ by
    rw [← NNReal.coe_ne_zero, hv'_coe i hi]; exact (hv_pos i hi).ne'
  refine integral_iSup_posPart_le_inhomSubGamma_of_tail μ hY (v := v') (a := a') hV0
    (fun i hi ↦ by simpa [hv'_coe i hi] using hV i hi) hA0
    (fun i hi ↦ by simpa [ha'_coe i hi] using hA i hi) (fun i hi ε hε ↦ ?_)
  simpa [hv'_ne i hi, hv'_coe i hi, ha'_coe i hi] using htail i hi ε hε

/-- **Positive-variance inhomogeneous sub-gamma maximal inequality** over `ℕ`. -/
theorem integral_iSup_posPart_le_inhomSubGamma_of_pos_tail_univ
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v a : ℕ → ℝ}
    (hv_pos : ∀ i, 0 < v i) (ha_nn : ∀ i, 0 ≤ a i) {V A : ℝ}
    (hV0 : 0 ≤ V) (hV : ∀ i, Real.sqrt (v i * Real.log ((i : ℝ) + 2)) ≤ V)
    (hA0 : 0 ≤ A) (hA : ∀ i, a i * Real.log ((i : ℝ) + 2) ≤ A)
    (htail : ∀ i, ∀ ε : ℝ, 0 ≤ ε →
      μ.real {ω | ε ≤ Y i ω} ≤ Real.exp (-ε ^ 2 / (2 * (v i + a i * ε)))) :
    ∫ ω, (⨆ i, max (Y i ω) 0) ∂μ ≤ 12 * V + 16 * A := by
  simpa only [Set.mem_univ, ciSup_pos] using
    integral_iSup_posPart_le_inhomSubGamma_of_pos_tail μ hY (I := Set.univ)
      (fun i _ ↦ hv_pos i) (fun i _ ↦ ha_nn i) hV0 (fun i _ ↦ hV i) hA0
      (fun i _ ↦ hA i) (fun i _ ↦ htail i)

/-- **Integrability** of `⨆ i ∈ I, max (Y i ω) 0` for inhomogeneous `HasSubGammaMGF`
variables. -/
theorem integrable_iSup_posPart_of_hasSubGammaMGF
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v a : ℕ → ℝ≥0} {I : Set ℕ}
    (hsg : ∀ i ∈ I, HasSubGammaMGF (Y i) (v i) (a i) μ) {V A : ℝ}
    (hV0 : 0 ≤ V) (hV : ∀ i ∈ I, Real.sqrt ((v i : ℝ) * Real.log ((i : ℝ) + 2)) ≤ V)
    (hA0 : 0 ≤ A) (hA : ∀ i ∈ I, (a i : ℝ) * Real.log ((i : ℝ) + 2) ≤ A) :
    Integrable (fun ω ↦ ⨆ i ∈ I, max (Y i ω) 0) μ :=
  integrable_iSup_posPart_of_inhomSubGamma_tail μ hY hV0 hV hA0 hA
    fun i hi _ hε ↦ subGamma_tail_of_hasSubGammaMGF μ (hsg i hi) hε

/-- **Integrability** of `⨆ i, max (Y i ω) 0` under `HasSubGammaMGF` over `ℕ`. -/
theorem integrable_iSup_posPart_of_hasSubGammaMGF_univ
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v a : ℕ → ℝ≥0}
    (hsg : ∀ i, HasSubGammaMGF (Y i) (v i) (a i) μ) {V A : ℝ}
    (hV0 : 0 ≤ V) (hV : ∀ i, Real.sqrt ((v i : ℝ) * Real.log ((i : ℝ) + 2)) ≤ V)
    (hA0 : 0 ≤ A) (hA : ∀ i, (a i : ℝ) * Real.log ((i : ℝ) + 2) ≤ A) :
    Integrable (fun ω ↦ ⨆ i, max (Y i ω) 0) μ := by
  simpa only [Set.mem_univ, ciSup_pos] using
    integrable_iSup_posPart_of_hasSubGammaMGF μ hY (I := Set.univ) (fun i _ ↦ hsg i) hV0
      (fun i _ ↦ hV i) hA0 (fun i _ ↦ hA i)

/-- **Inhomogeneous sub-gamma maximal inequality under `HasSubGammaMGF`**:
`∫ ω, (⨆ i ∈ I, max (Y i ω) 0) ∂μ ≤ 12 * V + 16 * A`. -/
theorem integral_iSup_posPart_le_inhomSubGamma_of_hasSubGammaMGF
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v a : ℕ → ℝ≥0} {I : Set ℕ}
    (hsg : ∀ i ∈ I, HasSubGammaMGF (Y i) (v i) (a i) μ) {V A : ℝ}
    (hV0 : 0 ≤ V) (hV : ∀ i ∈ I, Real.sqrt ((v i : ℝ) * Real.log ((i : ℝ) + 2)) ≤ V)
    (hA0 : 0 ≤ A) (hA : ∀ i ∈ I, (a i : ℝ) * Real.log ((i : ℝ) + 2) ≤ A) :
    ∫ ω, (⨆ i ∈ I, max (Y i ω) 0) ∂μ ≤ 12 * V + 16 * A :=
  integral_iSup_posPart_le_inhomSubGamma_of_tail μ hY hV0 hV hA0 hA
    fun i hi _ hε ↦ subGamma_tail_of_hasSubGammaMGF μ (hsg i hi) hε

/-- **Inhomogeneous sub-gamma maximal inequality under `HasSubGammaMGF`** over `ℕ`. -/
theorem integral_iSup_posPart_le_inhomSubGamma_of_hasSubGammaMGF_univ
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v a : ℕ → ℝ≥0}
    (hsg : ∀ i, HasSubGammaMGF (Y i) (v i) (a i) μ) {V A : ℝ}
    (hV0 : 0 ≤ V) (hV : ∀ i, Real.sqrt ((v i : ℝ) * Real.log ((i : ℝ) + 2)) ≤ V)
    (hA0 : 0 ≤ A) (hA : ∀ i, (a i : ℝ) * Real.log ((i : ℝ) + 2) ≤ A) :
    ∫ ω, (⨆ i, max (Y i ω) 0) ∂μ ≤ 12 * V + 16 * A := by
  simpa only [Set.mem_univ, ciSup_pos] using
    integral_iSup_posPart_le_inhomSubGamma_of_hasSubGammaMGF μ hY (I := Set.univ)
      (fun i _ ↦ hsg i) hV0 (fun i _ ↦ hV i) hA0 (fun i _ ↦ hA i)

private lemma lintegral_iSup_abs_le_two_mul_inhomSubGamma_of_hasTwoSidedSubGammaMGF
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v a : ℕ → ℝ≥0} {I : Set ℕ}
    (hsg : ∀ i ∈ I, HasTwoSidedSubGammaMGF (Y i) (v i) (a i) μ) {V A : ℝ}
    (hV0 : 0 ≤ V) (hV : ∀ i ∈ I, Real.sqrt ((v i : ℝ) * Real.log ((i : ℝ) + 2)) ≤ V)
    (hA0 : 0 ≤ A) (hA : ∀ i ∈ I, (a i : ℝ) * Real.log ((i : ℝ) + 2) ≤ A) :
    ∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal |Y i ω|) ∂μ ≤ ENNReal.ofReal (2 * (12 * V + 16 * A)) := by
  have h1 := lintegral_iSup_ofReal_le_inhomSubGamma_of_tail μ hY hV0 hV hA0 hA
    fun i hi _ hε ↦ subGamma_tail_of_hasSubGammaMGF μ (hsg i hi).right hε
  have h2 := lintegral_iSup_ofReal_le_inhomSubGamma_of_tail μ (fun i ↦ (hY i).neg) hV0 hV hA0 hA
    fun i hi _ hε ↦ subGamma_tail_of_hasSubGammaMGF μ (hsg i hi).neg_right hε
  calc ∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal |Y i ω|) ∂μ
      ≤ (∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal (Y i ω)) ∂μ) +
          ∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal (-Y i ω)) ∂μ := lintegral_iSup_abs_ofReal_le_add μ hY I
    _ ≤ ENNReal.ofReal (12 * V + 16 * A) + ENNReal.ofReal (12 * V + 16 * A) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * (12 * V + 16 * A)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- **Integrability of two-sided supremum** `⨆ i ∈ I, |Y i ω|` under
`HasTwoSidedSubGammaMGF`. -/
theorem integrable_iSup_abs_of_hasTwoSidedSubGammaMGF
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v a : ℕ → ℝ≥0} {I : Set ℕ}
    (hsg : ∀ i ∈ I, HasTwoSidedSubGammaMGF (Y i) (v i) (a i) μ) {V A : ℝ}
    (hV0 : 0 ≤ V) (hV : ∀ i ∈ I, Real.sqrt ((v i : ℝ) * Real.log ((i : ℝ) + 2)) ≤ V)
    (hA0 : 0 ≤ A) (hA : ∀ i ∈ I, (a i : ℝ) * Real.log ((i : ℝ) + 2) ≤ A) :
    Integrable (fun ω ↦ ⨆ i ∈ I, |Y i ω|) μ := by
  have h := (integrable_and_integral_iSup_posPart_le_of_lintegral_le
    (Y := fun i ω ↦ |Y i ω|) (fun i ↦ continuous_abs.measurable.comp (hY i)) (by positivity)
    (lintegral_iSup_abs_le_two_mul_inhomSubGamma_of_hasTwoSidedSubGammaMGF μ hY hsg hV0 hV
      hA0 hA)).1
  simpa only [abs_nonneg, max_eq_left] using h

/-- **Integrability of two-sided supremum** `⨆ i, |Y i ω|` under `HasTwoSidedSubGammaMGF`
over `ℕ`. -/
theorem integrable_iSup_abs_of_hasTwoSidedSubGammaMGF_univ
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v a : ℕ → ℝ≥0}
    (hsg : ∀ i, HasTwoSidedSubGammaMGF (Y i) (v i) (a i) μ) {V A : ℝ}
    (hV0 : 0 ≤ V) (hV : ∀ i, Real.sqrt ((v i : ℝ) * Real.log ((i : ℝ) + 2)) ≤ V)
    (hA0 : 0 ≤ A) (hA : ∀ i, (a i : ℝ) * Real.log ((i : ℝ) + 2) ≤ A) :
    Integrable (fun ω ↦ ⨆ i, |Y i ω|) μ := by
  simpa only [Set.mem_univ, ciSup_pos] using
    integrable_iSup_abs_of_hasTwoSidedSubGammaMGF μ hY (I := Set.univ) (fun i _ ↦ hsg i) hV0
      (fun i _ ↦ hV i) hA0 (fun i _ ↦ hA i)

/-- **Two-sided inhomogeneous sub-gamma maximal inequality**:
`∫ ω, (⨆ i ∈ I, |Y i ω|) ∂μ ≤ 2 * (12 * V + 16 * A)`. -/
theorem integral_iSup_abs_le_two_mul_inhomSubGamma_of_hasTwoSidedSubGammaMGF
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v a : ℕ → ℝ≥0} {I : Set ℕ}
    (hsg : ∀ i ∈ I, HasTwoSidedSubGammaMGF (Y i) (v i) (a i) μ) {V A : ℝ}
    (hV0 : 0 ≤ V) (hV : ∀ i ∈ I, Real.sqrt ((v i : ℝ) * Real.log ((i : ℝ) + 2)) ≤ V)
    (hA0 : 0 ≤ A) (hA : ∀ i ∈ I, (a i : ℝ) * Real.log ((i : ℝ) + 2) ≤ A) :
    ∫ ω, (⨆ i ∈ I, |Y i ω|) ∂μ ≤ 2 * (12 * V + 16 * A) := by
  have h := (integrable_and_integral_iSup_posPart_le_of_lintegral_le
    (Y := fun i ω ↦ |Y i ω|) (fun i ↦ continuous_abs.measurable.comp (hY i)) (by positivity)
    (lintegral_iSup_abs_le_two_mul_inhomSubGamma_of_hasTwoSidedSubGammaMGF μ hY hsg hV0 hV
      hA0 hA)).2.1
  simpa only [abs_nonneg, max_eq_left] using h

/-- **Two-sided inhomogeneous sub-gamma maximal inequality** over `ℕ`. -/
theorem integral_iSup_abs_le_two_mul_inhomSubGamma_of_hasTwoSidedSubGammaMGF_univ
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v a : ℕ → ℝ≥0}
    (hsg : ∀ i, HasTwoSidedSubGammaMGF (Y i) (v i) (a i) μ) {V A : ℝ}
    (hV0 : 0 ≤ V) (hV : ∀ i, Real.sqrt ((v i : ℝ) * Real.log ((i : ℝ) + 2)) ≤ V)
    (hA0 : 0 ≤ A) (hA : ∀ i, (a i : ℝ) * Real.log ((i : ℝ) + 2) ≤ A) :
    ∫ ω, (⨆ i, |Y i ω|) ∂μ ≤ 2 * (12 * V + 16 * A) := by
  simpa only [Set.mem_univ, ciSup_pos] using
    integral_iSup_abs_le_two_mul_inhomSubGamma_of_hasTwoSidedSubGammaMGF μ hY (I := Set.univ)
      (fun i _ ↦ hsg i) hV0 (fun i _ ↦ hV i) hA0 (fun i _ ↦ hA i)

end SubGammaMaximal

/-! ### 2. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma integral_iSup_posPart_pos_of_lintegral_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {B : ℝ} (hB : 0 ≤ B)
    (hlint : ∫⁻ ω, (⨆ i, ENNReal.ofReal (Y i ω)) ∂μ ≤ ENNReal.ofReal B)
    {c : ℝ} (hc : 0 < c) (hpos : 0 < μ.real {ω | c ≤ Y 0 ω}) :
    0 < ∫ ω, (⨆ i, max (Y i ω) 0) ∂μ := by
  have heq := (integrable_and_integral_iSup_posPart_le_of_lintegral_le hY hB
    (I := Set.univ) (by simpa only [Set.mem_univ, ciSup_pos] using hlint)).2.2
  have heq' : ∫⁻ ω, (⨆ i, ENNReal.ofReal (Y i ω)) ∂μ =
      ENNReal.ofReal (∫ ω, (⨆ i, max (Y i ω) 0) ∂μ) := by
    simpa only [Set.mem_univ, ciSup_pos] using heq
  have hmeas_pos : 0 < μ {ω | c ≤ Y 0 ω} := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ENNReal.ofReal_pos]; exact hpos
  have hle_lint : ENNReal.ofReal c * μ {ω | c ≤ Y 0 ω} ≤
      ∫⁻ ω, (⨆ i, ENNReal.ofReal (Y i ω)) ∂μ := by
    calc ENNReal.ofReal c * μ {ω | c ≤ Y 0 ω}
        ≤ ENNReal.ofReal c * μ {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (Y 0 ω)} := by
          gcongr with ω; exact fun hω ↦ ENNReal.ofReal_le_ofReal hω
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Y 0 ω) ∂μ :=
          mul_meas_ge_le_lintegral₀ (hY 0).ennreal_ofReal.aemeasurable _
      _ ≤ ∫⁻ ω, (⨆ i, ENNReal.ofReal (Y i ω)) ∂μ :=
          lintegral_mono fun ω ↦ le_iSup (fun i ↦ ENNReal.ofReal (Y i ω)) 0
  exact ENNReal.ofReal_pos.mp (heq' ▸
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne' hmeas_pos.ne').trans_le hle_lint)

private lemma bddAbove_range_finset_posPart {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    BddAbove (Set.range fun i : ℕ ↦ ⨆ (_ : i ∈ (Finset.range n : Set ℕ)), max (Y i ω) 0) := by
  refine ⟨∑ i ∈ Finset.range n, |Y i ω|, Set.forall_mem_range.mpr fun i ↦ ?_⟩
  by_cases hi : i ∈ Finset.range n
  · rw [ciSup_pos (Finset.mem_coe.mpr hi)]
    exact (max_le (le_abs_self _) (abs_nonneg _)).trans
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (Y j ω)) hi)
  · simp only [ciSup_neg (Finset.mem_coe.not.mpr hi), Real.sSup_empty]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- **Positive inhomogeneous sub-Gaussian witness**: on the infinite Rademacher product space
`ℕ → ℝ`, `Y i ω = (1 / √(Real.log (i + 2))) * ω i` satisfies `HasSubgaussianMGF` with
`(v i : ℝ) * Real.log (i + 2) ≤ 1` and
`0 < ∫ ω, (⨆ i, max (Y i ω) 0) ∂P ≤ inhomSubgaussianConst < 4`. -/
theorem exists_nontrivial_inhomSubgaussian_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ≥0),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (Y i)) ∧
        (∀ i, HasSubgaussianMGF (Y i) (v i) P) ∧
        (∀ i, (v i : ℝ) * Real.log ((i : ℝ) + 2) ≤ 1) ∧
        0 < ∫ ω, (⨆ i, max (Y i ω) 0) ∂P ∧
        ∫ ω, (⨆ i, max (Y i ω) 0) ∂P ≤ inhomSubgaussianConst ∧
        inhomSubgaussianConst < 4 := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let c : ℕ → ℝ := fun i ↦ 1 / Real.sqrt (Real.log ((i : ℝ) + 2))
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ c i * ω i
  let v : ℕ → ℝ≥0 := fun i ↦ Real.toNNReal (1 / Real.log ((i : ℝ) + 2))
  have hrad_sg : HasSubgaussianMGF id 1 TauCeti.Probability.rademacherMeasure := by
    have hae_icc : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, x ∈ Set.Icc (-1 : ℝ) 1 :=
      (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id).mono
          fun _ hx ↦ by rcases hx with rfl | rfl <;> simp
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero measurable_id.aemeasurable hae_icc
      TauCeti.Probability.integral_id_rademacherMeasure
    rwa [show ((‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) = 1 by ext; simp; norm_num] at h
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ measurable_const.mul (measurable_pi_apply i)
  have hY_sg : ∀ i, HasSubgaussianMGF (Y i) (v i) P := fun i ↦ by
    have hev := measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) i
    have hrad_map : HasSubgaussianMGF id 1 (P.map (fun ω : ℕ → ℝ ↦ ω i)) := by
      rw [hev.map_eq]; exact hrad_sg
    have hcoord : HasSubgaussianMGF (fun ω : ℕ → ℝ ↦ ω i) 1 P :=
      (HasSubgaussianMGF.id_map_iff (measurable_pi_apply i).aemeasurable).mp hrad_map
    have hmul := hcoord.const_mul (c i)
    have hmul' : HasSubgaussianMGF (Y i) (Real.toNNReal ((c i) ^ 2) * 1) P := by
      have hsub : (⟨(c i) ^ 2, sq_nonneg (c i)⟩ : ℝ≥0) = Real.toNNReal ((c i) ^ 2) := by
        ext; simp [Real.coe_toNNReal _ (sq_nonneg (c i))]
      simpa [Y, hsub] using hmul
    have hv_eq : Real.toNNReal ((c i) ^ 2) * (1 : ℝ≥0) = v i := by
      ext; simp only [mul_one]; dsimp only [c, v]
      rw [Real.coe_toNNReal _ (sq_nonneg _), div_pow, one_pow,
        Real.sq_sqrt (log_nat_add_two_pos' i).le,
        Real.coe_toNNReal _ (div_nonneg zero_le_one (log_nat_add_two_pos' i).le)]
    exact hv_eq ▸ hmul'
  have hv_bound : ∀ i, (v i : ℝ) * Real.log ((i : ℝ) + 2) ≤ 1 := fun i ↦ by
    dsimp only [v]
    rw [Real.coe_toNNReal _ (div_nonneg zero_le_one (log_nat_add_two_pos' i).le),
      div_mul_cancel₀ _ (log_nat_add_two_pos' i).ne']
  have hpos_meas : 0 < P.real {ω | c 0 ≤ Y 0 ω} := by
    have hev0 := measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) 0
    have hsub : (Function.eval (β := fun _ : ℕ ↦ ℝ) 0) ⁻¹' {(1 : ℝ)} ⊆ {ω | c 0 ≤ Y 0 ω} :=
      fun ω hω ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.eval] at hω; simp [Y, hω]
    have h1 : P.real ((Function.eval (β := fun _ : ℕ ↦ ℝ) 0) ⁻¹' {(1 : ℝ)}) = (1 / 2 : ℝ) := by
      rw [measureReal_def, hev0.measure_preimage (measurableSet_singleton 1).nullMeasurableSet,
        TauCeti.Probability.rademacherMeasure_singleton]
      simp
    linarith [h1 ▸ measureReal_mono (μ := P) hsub]
  have hlint_bd : ∫⁻ ω, (⨆ i, ENNReal.ofReal (Y i ω)) ∂P ≤
      ENNReal.ofReal inhomSubgaussianConst := by
    simpa using lintegral_iSup_ofReal_le_inhomSubgaussianConst_of_tail_univ P hY_meas
      (σ := fun i ↦ NNReal.sqrt (v i)) zero_le_one
      (fun i ↦ by rw [← NNReal.coe_pow, NNReal.sq_sqrt]; exact hv_bound i)
      (fun i _ ht ↦ (hY_sg i).measureReal_ge_le_guarded ht)
  have hupper : ∫ ω, (⨆ i, max (Y i ω) 0) ∂P ≤ inhomSubgaussianConst := by
    simpa using integral_iSup_posPart_le_inhomSubgaussianConst_of_hasSubgaussianMGF_univ
      P hY_meas zero_le_one hY_sg hv_bound
  exact ⟨ℕ → ℝ, inferInstance, inferInstance, P, Y, v, inferInstance, hY_meas, hY_sg, hv_bound,
    integral_iSup_posPart_pos_of_lintegral_le hY_meas inhomSubgaussianConst_pos.le hlint_bd
      (one_div_pos.mpr (Real.sqrt_pos.mpr (log_nat_add_two_pos' 0))) hpos_meas,
    hupper, inhomSubgaussianConst_lt_four⟩

/-- **Positive inhomogeneous sub-gamma non-sub-Gaussian witness**: on the infinite Laplace product
space `ℕ → ℝ`, `Y i ω = (1 / Real.log (i + 2)) * ω i` satisfies `HasSubGammaMGF` at every
coordinate, fails `HasSubgaussianMGF` for every variance proxy, and satisfies
`0 < ∫ ω, (⨆ i, max (Y i ω) 0) ∂P ≤ 12 * 2 + 16 * 1`. -/
theorem exists_nontrivial_inhomSubGamma_nonSubgaussian_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (Y : ℕ → Ω → ℝ) (v a : ℕ → ℝ≥0),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (Y i)) ∧
        (∀ i, HasSubGammaMGF (Y i) (v i) (a i) P) ∧
        (∀ i (σ : ℝ≥0), ¬ HasSubgaussianMGF (Y i) σ P) ∧
        (∀ i, Real.sqrt ((v i : ℝ) * Real.log ((i : ℝ) + 2)) ≤ 2) ∧
        (∀ i, (a i : ℝ) * Real.log ((i : ℝ) + 2) ≤ 1) ∧
        0 < ∫ ω, (⨆ i, max (Y i ω) 0) ∂P ∧
        ∫ ω, (⨆ i, max (Y i ω) 0) ∂P ≤ 12 * 2 + 16 * 1 := by
  have _inst_lap : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.laplaceMeasure 0 1
  let c : ℕ → ℝ := fun i ↦ 1 / Real.log ((i : ℝ) + 2)
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ c i * ω i
  let v : ℕ → ℝ≥0 := fun i ↦ Real.toNNReal (2 / (Real.log ((i : ℝ) + 2)) ^ 2)
  let a : ℕ → ℝ≥0 := fun i ↦ Real.toNNReal (1 / Real.log ((i : ℝ) + 2))
  have hc_pos : ∀ i, 0 < c i := fun i ↦ one_div_pos.mpr (log_nat_add_two_pos' i)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ measurable_const.mul (measurable_pi_apply i)
  have hlap_sg :
      HasTwoSidedSubGammaMGF (fun x : ℝ ↦ x) 2 1 (TauCeti.Probability.laplaceMeasure 0 1) := by
    simpa only [sub_zero, one_pow, mul_one, NNReal.coe_one] using
      hasTwoSidedSubGammaMGF_sub_laplaceMeasure 0 (b := 1) zero_lt_one
  have hev (i : ℕ) :
      MeasurePreserving (Function.eval (β := fun _ : ℕ ↦ ℝ) i) P
        (TauCeti.Probability.laplaceMeasure 0 1) :=
    measurePreserving_eval_infinitePi _ i
  have hY_sg : ∀ i, HasSubGammaMGF (Y i) (v i) (a i) P := fun i ↦ by
    have hmap : HasTwoSidedSubGammaMGF (fun x : ℝ ↦ x) 2 1
        (P.map (Function.eval (β := fun _ : ℕ ↦ ℝ) i)) := by
      rw [(hev i).map_eq]; exact hlap_sg
    have hcoord : HasTwoSidedSubGammaMGF (fun ω : ℕ → ℝ ↦ ω i) 2 1 P :=
      HasTwoSidedSubGammaMGF.of_map (X := fun x : ℝ ↦ x)
        (measurable_pi_apply i).aemeasurable hmap
    have hscaled := hcoord.const_mul (c i)
    have hv_eq : ‖c i‖₊ ^ 2 * (2 : ℝ≥0) = v i := by
      ext; dsimp only [v]; rw [Real.coe_toNNReal _ (div_nonneg zero_le_two
        (sq_nonneg (Real.log ((i : ℝ) + 2))))]
      dsimp only [c]; push_cast
      rw [Real.norm_of_nonneg (hc_pos i).le, div_pow, one_pow]; ring
    have ha_eq : ‖c i‖₊ * (1 : ℝ≥0) = a i := by
      ext; dsimp only [a]
      rw [Real.coe_toNNReal _ (div_nonneg zero_le_one (log_nat_add_two_pos' i).le)]
      dsimp only [c]; push_cast
      rw [Real.norm_of_nonneg (hc_pos i).le, mul_one]
    rw [hv_eq, ha_eq] at hscaled; exact hscaled.right
  have hY_not_subG : ∀ i (σ : ℝ≥0), ¬ HasSubgaussianMGF (Y i) σ P := fun i σ hsub ↦ by
    have hcoord : HasSubgaussianMGF (fun ω : ℕ → ℝ ↦ ω i)
        (NNReal.mk ((c i)⁻¹ ^ 2) (sq_nonneg _) * σ) P :=
      (hsub.const_mul (c i)⁻¹).congr (.of_forall fun ω ↦ by
        dsimp [Y]; rw [← mul_assoc, inv_mul_cancel₀ (hc_pos i).ne', one_mul])
    have hid : HasSubgaussianMGF id (NNReal.mk ((c i)⁻¹ ^ 2) (sq_nonneg _) * σ)
        (TauCeti.Probability.laplaceMeasure 0 1) := by
      rw [← (hev i).map_eq]
      exact (HasSubgaussianMGF.id_map_iff (measurable_pi_apply i).aemeasurable).mpr hcoord
    exact not_hasSubgaussianMGF_sub_laplaceMeasure 0 (b := 1) zero_lt_one _
      (hid.congr (.of_forall fun x ↦ (sub_zero x).symm))
  have hv_bound : ∀ i, Real.sqrt ((v i : ℝ) * Real.log ((i : ℝ) + 2)) ≤ 2 := fun i ↦ by
    have hlog_pos := log_nat_add_two_pos' i
    have hlog_half : (1 / 2 : ℝ) < Real.log ((i : ℝ) + 2) :=
      lt_of_lt_of_le (lt_trans (by norm_num) Real.log_two_gt_d9) (log_two_le_log_nat_add_two' i)
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    dsimp only [v]
    rw [Real.coe_toNNReal _ (div_nonneg zero_le_two (sq_nonneg (Real.log ((i : ℝ) + 2)))),
      show (2 / (Real.log ((i : ℝ) + 2)) ^ 2) * Real.log ((i : ℝ) + 2) =
        2 / Real.log ((i : ℝ) + 2) by field_simp, div_le_iff₀ hlog_pos]
    linarith
  have ha_bound : ∀ i, (a i : ℝ) * Real.log ((i : ℝ) + 2) ≤ 1 := fun i ↦ by
    dsimp only [a]
    rw [Real.coe_toNNReal _ (div_nonneg zero_le_one (log_nat_add_two_pos' i).le),
      div_mul_cancel₀ _ (log_nat_add_two_pos' i).ne']
  have hpos_meas : 0 < P.real {ω | c 0 ≤ Y 0 ω} := by
    have hsub : (Function.eval (β := fun _ : ℕ ↦ ℝ) 0) ⁻¹' Ioi (1 : ℝ) ⊆ {ω | c 0 ≤ Y 0 ω} :=
      fun ω hω ↦ by
        simp only [Set.mem_preimage, Set.mem_Ioi, Function.eval] at hω
        change c 0 ≤ c 0 * ω 0; nlinarith [hc_pos 0]
    have h1 : P.real ((Function.eval (β := fun _ : ℕ ↦ ℝ) 0) ⁻¹' Ioi (1 : ℝ)) =
        Real.exp (-1) / 2 := by
      rw [measureReal_def, (hev 0).measure_preimage measurableSet_Ioi.nullMeasurableSet,
        ← measureReal_def, TauCeti.Probability.measureReal_Ioi_laplaceMeasure zero_lt_one
          (by norm_num)]
      simp
    exact lt_of_lt_of_le (by positivity) (h1 ▸ measureReal_mono hsub)
  have hlint_bd : ∫⁻ ω, (⨆ i, ENNReal.ofReal (Y i ω)) ∂P ≤ ENNReal.ofReal (12 * 2 + 16 * 1) :=
    lintegral_iSup_ofReal_le_inhomSubGamma_of_tail_univ P hY_meas (by norm_num) hv_bound zero_le_one
      ha_bound fun i _ hε ↦ subGamma_tail_of_hasSubGammaMGF P (hY_sg i) hε
  exact ⟨ℕ → ℝ, inferInstance, inferInstance, P, Y, v, a, inferInstance, hY_meas, hY_sg,
    hY_not_subG, hv_bound, ha_bound,
    integral_iSup_posPart_pos_of_lintegral_le hY_meas (by norm_num) hlint_bd (hc_pos 0) hpos_meas,
    integral_iSup_posPart_le_inhomSubGamma_of_hasSubGammaMGF_univ P hY_meas hY_sg
      (by norm_num) hv_bound zero_le_one ha_bound⟩

/-- **Sharpness witness for the logarithmic growth weight**: on `(ℕ → ℝ, (gaussianReal 0 1)^ℕ)`,
every `Y i ω = ω i` has uniform `HasSubgaussianMGF (Y i) 1 P` and `HasSubGammaMGF (Y i) 1 0 P`,
yet without `Real.log (i + 2)` we have `∫⁻ ω, (⨆ i, ENNReal.ofReal (Y i ω)) ∂P = ⊤` and the
finite-prefix maximal expectations are unbounded. -/
theorem exists_nontrivial_inhomMaximal_log_sharpness_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω) (Y : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (Y i)) ∧
        (∀ i, HasSubgaussianMGF (Y i) 1 P) ∧ (∀ i, HasSubGammaMGF (Y i) 1 0 P) ∧
        ∫⁻ ω, (⨆ i, ENNReal.ofReal (Y i ω)) ∂P = ⊤ ∧
        ∀ C : ℝ, ∃ n : ℕ, C < ∫ ω, (⨆ i ∈ (Finset.range n : Set ℕ), max (Y i ω) 0) ∂P := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ measurable_pi_apply i
  have hgauss_sg : HasSubgaussianMGF id 1 (gaussianReal 0 1) :=
    ⟨integrable_exp_mul_gaussianReal, fun t ↦ by rw [mgf_id_gaussianReal]; simp⟩
  have hev (i : ℕ) : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω i) P (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi _ i
  have hY_sg : ∀ i, HasSubgaussianMGF (Y i) 1 P := fun i ↦ by
    have hmap : HasSubgaussianMGF id 1 (P.map (Y i)) := by rw [(hev i).map_eq]; exact hgauss_sg
    exact (HasSubgaussianMGF.id_map_iff (hY_meas i).aemeasurable).mp hmap
  have hindep : iIndepFun Y P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hIic_lt_one : ∀ M : ℝ, (gaussianReal 0 1) (Iic M) < 1 := fun M ↦ by
    have hIoi_ne : (gaussianReal 0 1) (Ioi M) ≠ 0 := fun h0 ↦
      (by simp : volume (Ioi M) ≠ 0) (gaussianReal_absolutelyContinuous' 0 one_ne_zero h0)
    have hsum : (gaussianReal 0 1) (Iic M) + (gaussianReal 0 1) (Ioi M) = 1 := by
      rw [← compl_Iic, measure_add_measure_compl measurableSet_Iic, measure_univ]
    exact hsum ▸ ENNReal.lt_add_right (measure_ne_top _ _) hIoi_ne
  have hinter_eq : ∀ (M : ℝ) (n : ℕ),
      P (⋂ i ∈ Finset.range n, Y i ⁻¹' Iic M) = ((gaussianReal 0 1) (Iic M)) ^ n := by
    intro M n
    rw [hindep.measure_inter_preimage_eq_mul (Finset.range n) fun _ _ ↦ measurableSet_Iic]
    simp_rw [show ∀ i : ℕ, P (Y i ⁻¹' Iic M) = (gaussianReal 0 1) (Iic M) from fun i ↦
      (hev i).measure_preimage measurableSet_Iic.nullMeasurableSet]
    simp
  have hlint_top : ∫⁻ ω, (⨆ i, ENNReal.ofReal (Y i ω)) ∂P = ⊤ := by
    rw [eq_top_iff]; refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    obtain ⟨M : ℕ, hM⟩ := exists_nat_gt a.toReal
    refine ((ENNReal.ofReal_toReal ha.ne ▸ ENNReal.ofReal_le_ofReal hM.le) :
      a ≤ ENNReal.ofReal (M : ℝ)).trans ?_
    have hnull : P {ω | (⨆ i, ENNReal.ofReal (Y i ω)) ≤ ENNReal.ofReal (M : ℝ)} = 0 := by
      refine le_antisymm (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (hIic_lt_one (M : ℝ))) (Eventually.of_forall fun n ↦ ?_)) bot_le
      rw [← hinter_eq (M : ℝ) n]
      refine measure_mono fun ω hω ↦ ?_
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_preimage, Set.mem_Iic]
      intro i _; by_contra hgt; push Not at hgt
      exact ((ENNReal.ofReal_lt_ofReal_iff ((Nat.cast_nonneg M).trans_lt hgt)).mpr hgt).not_ge
        ((le_iSup (fun j ↦ ENNReal.ofReal (Y j ω)) i).trans hω)
    have hmeas_le : MeasurableSet {ω | (⨆ i, ENNReal.ofReal (Y i ω)) ≤ ENNReal.ofReal (M : ℝ)} :=
      measurableSet_le (Measurable.iSup fun i ↦ (hY_meas i).ennreal_ofReal) measurable_const
    have hfull : P {ω | ENNReal.ofReal (M : ℝ) < ⨆ i, ENNReal.ofReal (Y i ω)} = 1 := by
      rw [show {ω | ENNReal.ofReal (M : ℝ) < ⨆ i, ENNReal.ofReal (Y i ω)} =
          {ω | (⨆ i, ENNReal.ofReal (Y i ω)) ≤ ENNReal.ofReal (M : ℝ)}ᶜ by
          ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le],
        measure_compl hmeas_le (measure_ne_top P _), hnull, measure_univ, tsub_zero]
    calc ENNReal.ofReal (M : ℝ)
        = ENNReal.ofReal (M : ℝ) * P {ω | ENNReal.ofReal (M : ℝ) < ⨆ i, ENNReal.ofReal (Y i ω)} :=
          by rw [hfull, mul_one]
      _ ≤ ENNReal.ofReal (M : ℝ) * P {ω | ENNReal.ofReal (M : ℝ) ≤
            ⨆ i, ENNReal.ofReal (Y i ω)} := by
          gcongr with ω; exact fun hω ↦ hω.le
      _ ≤ ∫⁻ ω, (⨆ i, ENNReal.ofReal (Y i ω)) ∂P :=
          mul_meas_ge_le_lintegral₀
            (Measurable.iSup fun i ↦ (hY_meas i).ennreal_ofReal).aemeasurable _
  have hunbdd : ∀ C : ℝ, ∃ n : ℕ,
      C < ∫ ω, (⨆ i ∈ (Finset.range n : Set ℕ), max (Y i ω) 0) ∂P := by
    intro C
    set M : ℝ := 2 * max C 0 + 2
    have hM_pos : 0 < M := by dsimp [M]; linarith [le_max_right C 0]
    have htend : Tendsto (fun n : ℕ ↦ ((gaussianReal 0 1).real (Iic M)) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one measureReal_nonneg (by
        rw [measureReal_def, ← ENNReal.toReal_one]
        exact ENNReal.toReal_strict_mono ENNReal.one_ne_top (hIic_lt_one M))
    obtain ⟨N, hN⟩ := (htend.eventually (Iic_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
    let n : ℕ := max N 1
    have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let G : (ℕ → ℝ) → ℝ := fun ω ↦ ⨆ i ∈ (Finset.range n : Set ℕ), max (Y i ω) 0
    have hG_nn : ∀ ω, 0 ≤ G ω := fun ω ↦ (le_max_right _ _).trans
      ((ciSup_pos (f := fun _ : (0 : ℕ) ∈ (Finset.range n : Set ℕ) ↦ max (Y 0 ω) 0)
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hn_pos))) ▸
          le_ciSup (bddAbove_range_finset_posPart Y n ω) 0)
    have hG_int : Integrable G P :=
      integrable_iSup_posPart_of_hasSubgaussianMGF P hY_meas (I := (Finset.range n : Set ℕ))
        (T := Real.log ((n : ℝ) + 2)) (log_nat_add_two_pos' n).le
        (fun i _ ↦ hY_sg i) (fun i hi ↦ by
          have hi_lt : (i : ℝ) < (n : ℝ) :=
            Nat.cast_lt.mpr (Finset.mem_range.mp (Finset.mem_coe.mp hi))
          simpa using Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by linarith))
    have hp_pow : P.real (⋂ i ∈ Finset.range n, Y i ⁻¹' Iic M) ≤ 1 / 2 := by
      rw [measureReal_def, hinter_eq M n, ENNReal.toReal_pow]; exact hN n (le_max_left _ _)
    have hG_ge : (1 / 2 : ℝ) ≤ P.real {ω | M ≤ G ω} := by
      have hsub : (⋂ i ∈ Finset.range n, Y i ⁻¹' Iic M)ᶜ ⊆ {ω | M ≤ G ω} := by
        intro ω hω
        simp only [Set.mem_compl_iff, Set.mem_iInter, Finset.mem_range, Set.mem_preimage,
          Set.mem_Iic, not_forall, not_le] at hω
        obtain ⟨i, hi, hlt⟩ := hω
        have hle_G : max (Y i ω) 0 ≤ G ω := by
          rw [← ciSup_pos (f := fun _ : i ∈ (Finset.range n : Set ℕ) ↦ max (Y i ω) 0)
            (Finset.mem_coe.mpr (Finset.mem_range.mpr hi))]
          exact le_ciSup (bddAbove_range_finset_posPart Y n ω) i
        exact hlt.le.trans ((le_max_left _ _).trans hle_G)
      have hmeas_inter : MeasurableSet (⋂ i ∈ Finset.range n, Y i ⁻¹' Iic M) :=
        MeasurableSet.biInter (Set.to_countable _) fun i _ ↦
          measurableSet_Iic.preimage (hY_meas i)
      calc (1 / 2 : ℝ) ≤ 1 - P.real (⋂ i ∈ Finset.range n, Y i ⁻¹' Iic M) := by linarith
        _ = P.real (⋂ i ∈ Finset.range n, Y i ⁻¹' Iic M)ᶜ :=
            (probReal_compl_eq_one_sub hmeas_inter).symm
        _ ≤ P.real {ω | M ≤ G ω} := measureReal_mono hsub
    refine ⟨n, (by dsimp [M]; linarith [le_max_left C 0] : C < M * (1 / 2 : ℝ)).trans_le ?_⟩
    exact (mul_le_mul_of_nonneg_left hG_ge hM_pos.le).trans
      (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hG_nn) hG_int M)
  exact ⟨ℕ → ℝ, inferInstance, inferInstance, P, Y, inferInstance, hY_meas, hY_sg,
    fun i ↦ (hY_sg i).hasSubGammaMGF, hlint_top, hunbdd⟩

end Witnesses

end ProbabilityTheory
