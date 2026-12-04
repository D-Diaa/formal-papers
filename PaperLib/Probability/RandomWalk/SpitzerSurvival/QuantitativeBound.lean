module

public import PaperLib.Probability.RandomWalk.SpitzerSurvival.Laplace
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Quantitative Berry–Esseen Survival Bounds for I.I.D. Random Walks

Non-asymptotic `O(m⁻¹/²)` upper bounds for the weak non-positivity survival probability and the
running-maximum survival probability `P(walkMax B m ≤ a)` (at arbitrary threshold `a ≥ 0`) of
i.i.d. real-valued random walks with finite third absolute moment and positive variance, both with
arbitrary linear drift and in the centered case.

## Main declarations

- `ProbabilityTheory.exists_weakSurvivalProb_le_of_iid_drift`: quantitative survival bound for
  general i.i.d. real increments with finite third moment, positive variance, and arbitrary mean.
- `ProbabilityTheory.exists_weakSurvivalProb_le_of_iid`: quantitative survival bound for centered
  i.i.d. real increments with positive second moment and finite third absolute moment.
- `ProbabilityTheory.exists_prob_walkMax_le_of_iid_drift`: quantitative running-maximum survival
  bound `P(walkMax B m ≤ a) ≤`
  `C * min 1 ((a + m3c / Var) / (√Var * √(m + 1))) * exp (C * |μ| * √m / √Var)`
  for arbitrary threshold `a ≥ 0` and horizon `m : ℕ`.
-/

@[expose] public section

open Finset MeasureTheory PaperLib.Probability Real
open scoped ENNReal MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Elementary telescoping bounds and Berry–Esseen half-line estimates -/

section AuxBounds

private lemma inv_nat_le_log_div {j : ℕ} (hj : 2 ≤ j) :
    (j : ℝ)⁻¹ ≤ Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ) := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hjm_pos : (0 : ℝ) < (j - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h1 : ((j - 1 : ℕ) : ℝ) / (j : ℝ) ≤ Real.exp (-(j : ℝ)⁻¹) := by
    rw [hcast, sub_div, div_self hj_pos.ne', one_div]
    linarith [Real.add_one_le_exp (-(j : ℝ)⁻¹)]
  have hlog := Real.log_le_log (div_pos hjm_pos hj_pos) h1
  rw [Real.log_div hjm_pos.ne' hj_pos.ne', Real.log_exp] at hlog; linarith

/-- Telescoping upper bound `((j : ℝ) * √j)⁻¹ ≤ 2 * ((√(j - 1))⁻¹ - (√j)⁻¹)` for `j ≥ 2`. -/
theorem inv_mul_sqrt_le_two_sub_inv_sqrt {j : ℕ} (hj : 2 ≤ j) :
    ((j : ℝ) * √(j : ℝ))⁻¹ ≤ 2 * ((√((j - 1 : ℕ) : ℝ))⁻¹ - (√(j : ℝ))⁻¹) := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hjm_pos : (0 : ℝ) < (j - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hsq : √(j : ℝ) * √(j : ℝ) = (j : ℝ) := Real.mul_self_sqrt hj_pos.le
  have hsqm : √((j - 1 : ℕ) : ℝ) * √((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Real.mul_self_sqrt hjm_pos.le, hcast]
  have hle : √((j - 1 : ℕ) : ℝ) ≤ √(j : ℝ) := Real.sqrt_le_sqrt (by rw [hcast]; linarith)
  have hdiff : (√(j : ℝ) - √((j - 1 : ℕ) : ℝ)) * (√(j : ℝ) + √((j - 1 : ℕ) : ℝ)) = 1 := by
    nlinarith [hsq, hsqm]
  have h1 : (2 * √(j : ℝ))⁻¹ ≤ √(j : ℝ) - √((j - 1 : ℕ) : ℝ) := by
    rw [inv_le_iff_one_le_mul₀' (by positivity)]; nlinarith [hdiff, hle]
  have hden : √((j - 1 : ℕ) : ℝ) * √(j : ℝ) ≤ (j : ℝ) := by
    calc √((j - 1 : ℕ) : ℝ) * √(j : ℝ) ≤ √(j : ℝ) * √(j : ℝ) := by gcongr
      _ = (j : ℝ) := hsq
  have hnum_nn : 0 ≤ √(j : ℝ) - √((j - 1 : ℕ) : ℝ) := by linarith
  rw [show (√((j - 1 : ℕ) : ℝ))⁻¹ - (√(j : ℝ))⁻¹ =
    (√(j : ℝ) - √((j - 1 : ℕ) : ℝ)) / (√((j - 1 : ℕ) : ℝ) * √(j : ℝ)) by
      field_simp [hjm_pos.ne', hj_pos.ne']]
  calc ((j : ℝ) * √(j : ℝ))⁻¹ = 2 * ((2 * √(j : ℝ))⁻¹ / (j : ℝ)) := by field_simp [hj_pos.ne']
    _ ≤ 2 * ((√(j : ℝ) - √((j - 1 : ℕ) : ℝ)) / (j : ℝ)) := by gcongr
    _ ≤ 2 * ((√(j : ℝ) - √((j - 1 : ℕ) : ℝ)) / (√((j - 1 : ℕ) : ℝ) * √(j : ℝ))) := by gcongr

/-- Telescoping upper bound `(√j)⁻¹ ≤ 2 * (√j - √(j - 1))` for `j ≥ 1`. -/
theorem inv_sqrt_le_two_sub_sqrt {j : ℕ} (hj : 1 ≤ j) :
    (√(j : ℝ))⁻¹ ≤ 2 * (√(j : ℝ) - √((j - 1 : ℕ) : ℝ)) := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj, Nat.cast_one]
  have hsq : √(j : ℝ) * √(j : ℝ) = (j : ℝ) := Real.mul_self_sqrt hj_pos.le
  have hsqm : √((j - 1 : ℕ) : ℝ) * √((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _), hcast]
  have hle : √((j - 1 : ℕ) : ℝ) ≤ √(j : ℝ) := Real.sqrt_le_sqrt (by rw [hcast]; linarith)
  rw [inv_le_iff_one_le_mul₀' (Real.sqrt_pos.mpr hj_pos)]
  nlinarith [show (√(j : ℝ) - √((j - 1 : ℕ) : ℝ)) * (√(j : ℝ) + √((j - 1 : ℕ) : ℝ)) = 1 by
    nlinarith [hsq, hsqm], hle]

/-- Summability of `((k + 1) * √(k + 1))⁻¹`. -/
theorem summable_inv_nat_mul_sqrt :
    Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ))⁻¹) := by
  refine summable_of_sum_range_le (c := 3) (fun _ ↦ by positivity) fun n ↦ ?_
  rcases n with _ | n
  · simp
  · rw [Finset.sum_range_succ']
    simp only [Nat.zero_add, Nat.cast_one, Real.sqrt_one, mul_one, inv_one]
    have htele : ∑ k ∈ Finset.range n,
        (((k + 1 + 1 : ℕ) : ℝ) * √((k + 1 + 1 : ℕ) : ℝ))⁻¹ ≤ 2 := by
      calc ∑ k ∈ Finset.range n, (((k + 1 + 1 : ℕ) : ℝ) * √((k + 1 + 1 : ℕ) : ℝ))⁻¹
          ≤ ∑ k ∈ Finset.range n, 2 * ((√((k + 1 : ℕ) : ℝ))⁻¹ - (√((k + 2 : ℕ) : ℝ))⁻¹) :=
            Finset.sum_le_sum fun k _ ↦ by
              have h := inv_mul_sqrt_le_two_sub_inv_sqrt (j := k + 2) (by omega)
              rwa [show k + 2 - 1 = k + 1 by omega] at h
        _ = 2 * ((√(1 : ℝ))⁻¹ - (√((n + 1 : ℕ) : ℝ))⁻¹) := by
            rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ (√((k + 1 : ℕ) : ℝ))⁻¹) n]; simp
        _ ≤ 2 := by
            rw [Real.sqrt_one, inv_one]
            linarith [show 0 ≤ (√((n + 1 : ℕ) : ℝ))⁻¹ by positivity]
    linarith

private lemma tsum_tail_inv_nat_mul_sqrt_le {N : ℕ} (hN : 1 ≤ N) :
    ∑' k : ℕ, (((N + k + 1 : ℕ) : ℝ) * √((N + k + 1 : ℕ) : ℝ))⁻¹ ≤ 2 / √(N : ℝ) := by
  have hsum : Summable (fun k : ℕ ↦ (((N + k + 1 : ℕ) : ℝ) * √((N + k + 1 : ℕ) : ℝ))⁻¹) :=
    ((summable_nat_add_iff N).mpr summable_inv_nat_mul_sqrt).congr fun k ↦ by
      rw [show k + N + 1 = N + k + 1 by omega]
  refine hsum.tsum_le_of_sum_range_le fun n ↦ ?_
  calc ∑ k ∈ Finset.range n, (((N + k + 1 : ℕ) : ℝ) * √((N + k + 1 : ℕ) : ℝ))⁻¹
      ≤ ∑ k ∈ Finset.range n,
          2 * ((√((N + k : ℕ) : ℝ))⁻¹ - (√((N + (k + 1) : ℕ) : ℝ))⁻¹) :=
        Finset.sum_le_sum fun k _ ↦ by
          have h := inv_mul_sqrt_le_two_sub_inv_sqrt (j := N + k + 1) (by omega)
          rwa [show N + k + 1 - 1 = N + k by omega,
            show N + k + 1 = N + (k + 1) by omega] at h
    _ = 2 * ((√(N : ℝ))⁻¹ - (√((N + n : ℕ) : ℝ))⁻¹) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ (√((N + k : ℕ) : ℝ))⁻¹) n]; simp
    _ ≤ 2 / √(N : ℝ) := by
        rw [div_eq_mul_inv]; linarith [show 0 ≤ (√((N + n : ℕ) : ℝ))⁻¹ by positivity]

private lemma sum_Icc_inv_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹ ≤ 1 + Real.log (N : ℝ) := by
  have hsplit : ∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹ =
      1 + ∑ k ∈ Finset.range (N - 1), (((k + 2 : ℕ) : ℝ))⁻¹ := by
    rw [show Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Nat.cast_one, inv_one]
    refine congrArg (1 + ·) (Finset.sum_nbij (fun j ↦ j - 2)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun j₁ h₁ j₂ h₂ h ↦ by
        have := (Finset.mem_Icc.mp h₁).1; have := (Finset.mem_Icc.mp h₂).1; dsimp at h; omega)
      (fun k hk ↦ ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
        by dsimp; omega⟩)
      (fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; rw [show j - 2 + 2 = j by omega]))
  rw [hsplit]
  have htele : ∑ k ∈ Finset.range (N - 1), (((k + 2 : ℕ) : ℝ))⁻¹ ≤ Real.log (N : ℝ) := by
    calc ∑ k ∈ Finset.range (N - 1), (((k + 2 : ℕ) : ℝ))⁻¹
        ≤ ∑ k ∈ Finset.range (N - 1),
            (Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ by
            simpa [show k + 2 - 1 = k + 1 by omega] using
              inv_nat_le_log_div (j := k + 2) (by omega)
      _ = Real.log (((N - 1 + 1 : ℕ) : ℝ)) - Real.log ((1 : ℕ) : ℝ) :=
          Finset.sum_range_sub (fun k ↦ Real.log ((k + 1 : ℕ) : ℝ)) (N - 1)
      _ = Real.log (N : ℝ) := by rw [Nat.sub_add_cancel hN, Nat.cast_one, Real.log_one, sub_zero]
  linarith

/-- Standard normal CDF at zero equals `1 / 2`. -/
theorem cdf_gaussianReal_zero_one_zero : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
  have h := TauCeti.Probability.cdf_gaussianReal_zero_one_neg 0; rw [neg_zero] at h; linarith

/-- Coarse 1-Lipschitz bound for the standard normal CDF around zero. -/
theorem abs_cdf_gaussianReal_zero_one_sub_half_le (x : ℝ) :
    |cdf (gaussianReal 0 1) x - 1 / 2| ≤ |x| := by
  have hlip := abs_cdf_gaussianReal_sub_le 0 one_ne_zero x 0
  rw [cdf_gaussianReal_zero_one_zero, sub_zero] at hlip
  have hinv_le : (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (Real.one_le_sqrt.mpr (by rw [NNReal.coe_one, mul_one]; linarith [Real.pi_gt_three]))
  exact hlip.trans ((mul_le_mul_of_nonneg_right hinv_le (abs_nonneg x)).trans_eq (one_mul |x|))

/-- Pointwise i.i.d. Berry–Esseen estimate for `walkSum X k`. -/
theorem abs_measureReal_walkSum_le_sub_cdf_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P) (hvar : 0 < Var[X 0; P])
    {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    |P.real {ω | walkSum X k ω ≤ x} -
      cdf (gaussianReal 0 1) ((x - (k : ℝ) * P[X 0]) / (√Var[X 0; P] * √(k : ℝ)))| ≤
      27 * (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / ((√Var[X 0; P]) ^ 3 * √(k : ℝ)) := by
  let s : ℝ := √Var[X 0; P] * √(k : ℝ)
  have hs_pos : 0 < s := mul_pos (Real.sqrt_pos.mpr hvar) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk))
  let y : ℝ := (x - (k : ℝ) * P[X 0]) / s
  have hset : {ω | walkSum X k ω ≤ x} =
      {ω | s⁻¹ * ∑ j ∈ Finset.range k, (X j ω - P[X 0]) ≤ y} := by
    ext ω
    simp only [Set.mem_ofPred_eq, walkSum_def, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, y]
    rw [inv_mul_le_iff₀ hs_pos, mul_div_cancel₀ _ hs_pos.ne', sub_le_iff_le_add, sub_add_cancel]
  rw [hset]
  have hbe := sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le hind hident hint3 hvar hk
  have hbdd : BddAbove (Set.range fun z : ℝ ↦
      |P.real {ω | s⁻¹ * ∑ j ∈ Finset.range k, (X j ω - P[X 0]) ≤ z} -
        cdf (gaussianReal 0 1) z|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hp_le : P.real {ω | s⁻¹ * ∑ j ∈ Finset.range k, (X j ω - P[X 0]) ≤ z} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    exact abs_le.mpr
      ⟨by linarith [measureReal_nonneg (μ := P)
            (s := {ω | s⁻¹ * ∑ j ∈ Finset.range k, (X j ω - P[X 0]) ≤ z}),
          cdf_le_one (gaussianReal 0 1) z],
        by linarith [hp_le, cdf_nonneg (gaussianReal 0 1) z]⟩
  exact (le_csSup hbdd (Set.mem_range_self y)).trans hbe

private lemma one_le_centered_cube_div_sqrt_var_pow_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (haem : AEMeasurable Y P) (hint3 : Integrable (fun ω ↦ |Y ω| ^ 3) P)
    (hvar : 0 < Var[Y; P]) :
    1 ≤ (∫ ω, |Y ω - P[Y]| ^ 3 ∂P) / (√Var[Y; P]) ^ 3 := by
  let ξ : Ω → ℝ := fun ω ↦ Y ω - P[Y]
  have hξ_ae : AEMeasurable ξ P := haem.sub_const _
  let μ : Measure ℝ := P.map ξ
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hξ_ae).mpr inferInstance
  have hξ_int3 : Integrable (fun ω ↦ |ξ ω| ^ 3) P := by
    refine ((hint3.add (integrable_const (|P[Y]| ^ 3))).const_mul 4).mono'
      ((continuous_abs.pow 3).measurable.comp_aemeasurable hξ_ae).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow, abs_abs, ξ]
    linarith [pow_le_pow_left₀ (abs_nonneg _) (abs_sub (Y ω) P[Y]) 3,
      mul_nonneg (by positivity : 0 ≤ 3 * (|Y ω| + |P[Y]|)) (sq_nonneg (|Y ω| - |P[Y]|))]
  have hμ_int3 : Integrable (fun u : ℝ ↦ |u| ^ 3) μ :=
    (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable hξ_ae).mpr
      hξ_int3
  have hlyap := sqrt_integral_sq_pow_three_le (μ := μ) hμ_int3
  have hsq : ∫ u : ℝ, u ^ 2 ∂μ = Var[Y; P] :=
    (integral_map hξ_ae (measurable_id.pow_const 2).aestronglyMeasurable).trans
      (variance_eq_integral haem).symm
  have hcube : ∫ u : ℝ, |u| ^ 3 ∂μ = ∫ ω, |Y ω - P[Y]| ^ 3 ∂P :=
    integral_map hξ_ae (continuous_abs.pow 3).measurable.aestronglyMeasurable
  rw [hsq, hcube] at hlyap
  exact (one_le_div (pow_pos (Real.sqrt_pos.mpr hvar) 3)).mpr hlyap

private lemma one_sub_exp_neg_inv_ge {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) / (2 * (m : ℝ)) ≤ 1 - Real.exp (-(1 / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hexp : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (m : ℝ))]
  have hz_le : Real.exp (-(1 / (m : ℝ))) ≤ (1 + 1 / (m : ℝ))⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by positivity) hexp
  have hcalc : 1 - (1 + 1 / (m : ℝ))⁻¹ = 1 / ((m : ℝ) + 1) := by
    field_simp [hm_pos.ne']; ring
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have h2 : 1 / (2 * (m : ℝ)) ≤ 1 / ((m : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

private lemma tsum_pow_div_sqrt_le {m : ℕ} (hm : 1 ≤ m) :
    ∑' k : ℕ, (Real.exp (-(1 / (m : ℝ)))) ^ (k + 1) / √((k + 1 : ℕ) : ℝ) ≤
      4 * √(m : ℝ) := by
  let z : ℝ := Real.exp (-(1 / (m : ℝ)))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hz_pos : 0 < z := Real.exp_pos _
  have hz_lt1 : z < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have h1z_ge : (1 : ℝ) / (2 * (m : ℝ)) ≤ 1 - z := one_sub_exp_neg_inv_ge hm
  have hsum_all : Summable (fun k : ℕ ↦ z ^ (k + 1) / √((k + 1 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hz_pos.le hz_lt1).mul_left z)
    rw [pow_succ']
    have hge1 : (1 : ℝ) ≤ √((k + 1 : ℕ) : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos k)
    exact div_le_self (by positivity) hge1
  rw [← hsum_all.sum_add_tsum_nat_add m]
  have hhead : ∑ k ∈ Finset.range m, z ^ (k + 1) / √((k + 1 : ℕ) : ℝ) ≤ 2 * √(m : ℝ) := by
    calc ∑ k ∈ Finset.range m, z ^ (k + 1) / √((k + 1 : ℕ) : ℝ)
        ≤ ∑ k ∈ Finset.range m, (√((k + 1 : ℕ) : ℝ))⁻¹ := Finset.sum_le_sum fun k _ ↦ by
          rw [div_eq_mul_inv]
          exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hz_pos.le hz_lt1.le)
      _ ≤ ∑ k ∈ Finset.range m, 2 * (√((k + 1 : ℕ) : ℝ) - √(k : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ by
            simpa only [Nat.add_sub_cancel] using inv_sqrt_le_two_sub_sqrt (j := k + 1) (by omega)
      _ = 2 * (√(m : ℝ) - √((0 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ √(k : ℝ)) m]
      _ = 2 * √(m : ℝ) := by simp
  have htail : ∑' k : ℕ, z ^ (k + m + 1) / √((k + m + 1 : ℕ) : ℝ) ≤ 2 * √(m : ℝ) := by
    have htail_sum : Summable (fun k : ℕ ↦ z ^ (k + m + 1) / √((k + m + 1 : ℕ) : ℝ)) :=
      (summable_nat_add_iff m).mpr hsum_all
    have hgeo : Summable (fun k : ℕ ↦ (√(m : ℝ))⁻¹ * z ^ k) :=
      (summable_geometric_of_lt_one hz_pos.le hz_lt1).mul_left _
    have hle : ∑' k : ℕ, z ^ (k + m + 1) / √((k + m + 1 : ℕ) : ℝ) ≤
        ∑' k : ℕ, (√(m : ℝ))⁻¹ * z ^ k := by
      refine htail_sum.tsum_le_tsum (fun k ↦ ?_) hgeo
      rw [div_eq_mul_inv, mul_comm (√(m : ℝ))⁻¹]
      have hsqrt_le : √(m : ℝ) ≤ √((k + m + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m ≤ k + m + 1))
      have hpow_le : z ^ (k + m + 1) ≤ z ^ k := by
        rw [show k + m + 1 = k + (m + 1) by omega, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hz_pos.le k) (pow_le_one₀ hz_pos.le hz_lt1.le)
      exact mul_le_mul hpow_le (inv_anti₀ (Real.sqrt_pos.mpr hm_pos) hsqrt_le)
        (by positivity) (pow_nonneg hz_pos.le k)
    refine hle.trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hz_pos.le hz_lt1]
    have hinv_le : (1 - z)⁻¹ ≤ 2 * (m : ℝ) := by
      calc (1 - z)⁻¹ ≤ (1 / (2 * (m : ℝ)))⁻¹ := inv_anti₀ (by positivity) h1z_ge
        _ = 2 * (m : ℝ) := by rw [one_div, inv_inv]
    calc (√(m : ℝ))⁻¹ * (1 - z)⁻¹ ≤ (√(m : ℝ))⁻¹ * (2 * (m : ℝ)) := by gcongr
      _ = 2 * √(m : ℝ) := by
          have hsq : √(m : ℝ) * √(m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
          field_simp [(Real.sqrt_pos.mpr hm_pos).ne']; linarith
  linarith

end AuxBounds

/-! ### 2. Laplace-transform survival bound and general threshold `a ≥ 0` -/

section LaplaceSurvival

private lemma integral_exp_neg_mul_Ioi {s : ℝ} (hs : 0 < s) (c : ℝ) :
    ∫ t in Set.Ioi c, s * Real.exp (-s * t) = Real.exp (-s * c) := by
  rw [integral_const_mul, integral_exp_mul_Ioi (show -s < 0 by linarith) c]; field_simp [hs.ne']

private lemma integrableOn_mul_exp_neg_mul_Ioi {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-s * t)) (Set.Ioi 0) volume := by
  have hdom : IntegrableOn (fun t : ℝ ↦ (2 / s) * Real.exp (-(s / 2) * t)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (show -(s / 2) < 0 by linarith) 0).const_mul (2 / s)
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (Set.mem_Ioi.mp ht).le (Real.exp_nonneg _))]
  have hexp : s / 2 * t ≤ Real.exp (s / 2 * t) := by linarith [Real.add_one_le_exp (s / 2 * t)]
  have hsplit : Real.exp (-s * t) = Real.exp (-(s / 2) * t) * Real.exp (-(s / 2 * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, Real.exp_neg]
  have hmul : t * (Real.exp (s / 2 * t))⁻¹ ≤ 2 / s := by
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h2 : (2 / s) * (s / 2 * t) = t := by field_simp [hs.ne']
    nlinarith [mul_le_mul_of_nonneg_left hexp (show 0 ≤ 2 / s by positivity)]
  nlinarith [Real.exp_pos (-(s / 2) * t)]

private lemma integrable_exp_neg_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hnn : ∀ ω, 0 ≤ Y ω)
    {s : ℝ} (hs : 0 ≤ s) : Integrable (fun ω ↦ Real.exp (-s * Y ω)) P :=
  Integrable.of_bound
    (((by fun_prop : Measurable fun u : ℝ ↦ Real.exp (-s * u)).comp_aemeasurable
      hY)).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hnn ω]))

private lemma integral_exp_neg_posPart_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) {s : ℝ} (hs : 0 < s) :
    ∫ ω, Real.exp (-s * max (Y ω) 0) ∂P =
      ∫ t in Set.Ioi (0 : ℝ), s * Real.exp (-s * t) * P.real {ω | Y ω ≤ t} := by
  have hpt : ∀ y : ℝ, Real.exp (-s * max y 0) =
      ∫ t in Set.Ioi (0 : ℝ), s * Real.exp (-s * t) * (if y ≤ t then 1 else 0) := fun y ↦ by
    rcases le_or_gt y 0 with hy | hy
    · rw [max_eq_right hy, mul_zero, Real.exp_zero]
      have hcongr : ∫ t in Set.Ioi (0 : ℝ), s * Real.exp (-s * t) * (if y ≤ t then 1 else 0) =
          ∫ t in Set.Ioi (0 : ℝ), s * Real.exp (-s * t) :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
          simp [hy.trans (Set.mem_Ioi.mp ht).le]
      rw [hcongr, integral_exp_neg_mul_Ioi hs 0, mul_zero, Real.exp_zero]
    · rw [max_eq_left hy.le]
      have hcongr : ∫ t in Set.Ioi (0 : ℝ), s * Real.exp (-s * t) * (if y ≤ t then 1 else 0) =
          ∫ t in Set.Ioi y, s * Real.exp (-s * t) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae ?_
        filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ y by rw [ae_iff]; simp] with t hne
        by_cases ht : y < t
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (hy.trans ht)),
            Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]; simp [ht.le]
        · have hty : ¬ y ≤ t := fun hle ↦ ht (lt_of_le_of_ne hle (Ne.symm hne))
          rw [Set.indicator_of_notMem (show t ∉ Set.Ioi y from ht)]
          by_cases ht0 : 0 < t
          · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht0)]; simp [hty]
          · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi 0 from ht0)]
      rw [hcongr, integral_exp_neg_mul_Ioi hs y]
  simp_rw [hpt]
  let ν : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F : Ω × ℝ → ℝ := fun p ↦ s * Real.exp (-s * p.2) * (if Y p.1 ≤ p.2 then 1 else 0)
  have hν_int : Integrable (fun t : ℝ ↦ s * Real.exp (-s * t)) ν :=
    (integrableOn_exp_mul_Ioi (show -s < 0 by linarith) 0).const_mul s
  have hF_meas : AEStronglyMeasurable F (P.prod ν) := by
    have hset : NullMeasurableSet {p : Ω × ℝ | Y p.1 ≤ p.2} (P.prod ν) :=
      ((hY.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        measurable_snd.aemeasurable).nullMeasurableSet_preimage
          (measurableSet_le measurable_fst measurable_snd)
    have heq : F = {p : Ω × ℝ | Y p.1 ≤ p.2}.indicator
        (fun p : Ω × ℝ ↦ s * Real.exp (-s * p.2)) := by
      ext ⟨ω, t⟩; dsimp only [F]; by_cases h : Y ω ≤ t <;> simp [h]
    rw [heq]
    exact (((by fun_prop : Measurable fun t : ℝ ↦ s * Real.exp (-s * t)).comp
      measurable_snd).aestronglyMeasurable).indicator₀ hset
  have hF_int : Integrable F (P.prod ν) := by
    refine (hν_int.comp_snd P).mono' hF_meas (ae_of_all _ fun ⟨ω, t⟩ ↦ ?_)
    dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    split_ifs with h
    · simp
    · simp only [abs_zero, mul_zero]; positivity
  rw [← integral_prod F hF_int, integral_prod_symm F hF_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  dsimp only [F]; rw [integral_const_mul]; congr 1
  have hnull : NullMeasurableSet {ω | Y ω ≤ t} P := hY.nullMeasurableSet_preimage measurableSet_Iic
  have hind_eq : (fun ω ↦ if Y ω ≤ t then (1 : ℝ) else 0) =
      {ω | Y ω ≤ t}.indicator (fun _ ↦ 1) := by ext ω; by_cases h : Y ω ≤ t <;> simp [h]
  rw [hind_eq, integral_indicator₀ hnull, integral_const, smul_eq_mul, mul_one,
    Measure.real, Measure.restrict_apply_univ, ← measureReal_def]

private lemma integral_exp_neg_mul_cdf_gaussian_le {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    ∫ t in Set.Ioi (0 : ℝ), s * Real.exp (-s * t) * cdf (gaussianReal 0 1) (t / σ) ≤
      1 / 2 + (s * σ)⁻¹ := by
  have hcdf_le : ∀ t : ℝ, 0 < t →
      cdf (gaussianReal 0 1) (t / σ) ≤ 1 / 2 + t / σ := fun t ht ↦ by
    have hle := abs_cdf_gaussianReal_zero_one_sub_half_le (t / σ)
    rw [abs_of_pos (div_pos ht hσ)] at hle; linarith [(abs_le.mp hle).2]
  have hint_e : IntegrableOn (fun t : ℝ ↦ s * Real.exp (-s * t)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (show -s < 0 by linarith) 0).const_mul s
  have hint_te : IntegrableOn (fun t : ℝ ↦ s * Real.exp (-s * t) * (t / σ))
      (Set.Ioi 0) volume :=
    IntegrableOn.congr_fun ((integrableOn_mul_exp_neg_mul_Ioi hs).const_mul (s / σ))
      (fun t _ ↦ by ring) measurableSet_Ioi
  have hint_lhs : IntegrableOn (fun t : ℝ ↦ s * Real.exp (-s * t) * cdf (gaussianReal 0 1) (t / σ))
      (Set.Ioi 0) volume := by
    refine hint_e.mono' ?_ (ae_of_all _ fun t ↦ ?_)
    · exact ((by fun_prop : Measurable fun t : ℝ ↦ s * Real.exp (-s * t)).mul
        ((cdf (gaussianReal 0 1)).mono.measurable.comp
          (measurable_id.div_const σ))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (cdf_nonneg _ _)]
      exact mul_le_of_le_one_right (by positivity) (cdf_le_one _ _)
  calc ∫ t in Set.Ioi (0 : ℝ), s * Real.exp (-s * t) * cdf (gaussianReal 0 1) (t / σ)
      ≤ ∫ t in Set.Ioi (0 : ℝ), (s * Real.exp (-s * t) * (1 / 2) +
          s * Real.exp (-s * t) * (t / σ)) :=
        setIntegral_mono_on hint_lhs ((hint_e.mul_const (1 / 2)).add hint_te)
          measurableSet_Ioi fun t ht ↦ by
            nlinarith [hcdf_le t (Set.mem_Ioi.mp ht), mul_nonneg hs.le (Real.exp_nonneg (-s * t))]
    _ = (∫ t in Set.Ioi (0 : ℝ), s * Real.exp (-s * t) * (1 / 2)) +
        (∫ t in Set.Ioi (0 : ℝ), s * Real.exp (-s * t) * (t / σ)) :=
        integral_add (hint_e.mul_const _) hint_te
    _ = 1 / 2 + (s * σ)⁻¹ := by
        have hI1 : ∫ t in Set.Ioi (0 : ℝ), s * Real.exp (-s * t) * (1 / 2) = 1 / 2 := by
          rw [integral_mul_const, integral_exp_neg_mul_Ioi hs 0, mul_zero, Real.exp_zero, one_mul]
        have hI2 : ∫ t in Set.Ioi (0 : ℝ), s * Real.exp (-s * t) * (t / σ) = (s * σ)⁻¹ := by
          rw [setIntegral_congr_fun measurableSet_Ioi
            (fun t _ ↦ show s * Real.exp (-s * t) * (t / σ) = (s / σ) * (t * Real.exp (-s * t)) by
              ring), integral_const_mul]
          have hIBP : ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-s * t) = (s ^ 2)⁻¹ := by
            have hd : ∀ t ∈ Set.Ici (0 : ℝ),
                HasDerivAt (fun x : ℝ ↦ -(x / s + 1 / s ^ 2) * Real.exp (-s * x))
                  (t * Real.exp (-s * t)) t := fun t _ ↦ by
              have h1 : HasDerivAt (fun x : ℝ ↦ -(x / s + 1 / s ^ 2)) (-s⁻¹) t :=
                ((((hasDerivAt_id' t).div_const s).add_const (1 / s ^ 2)).neg).congr_deriv
                  (by rw [one_div])
              have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-s * x)) (-s * Real.exp (-s * t)) t :=
                (((hasDerivAt_id' t).const_mul (-s)).exp).congr_deriv (by ring)
              exact (h1.mul h2).congr_deriv (by field_simp [hs.ne']; ring)
            have hlim : Filter.Tendsto (fun x : ℝ ↦ -(x / s + 1 / s ^ 2) * Real.exp (-s * x))
                Filter.atTop (nhds 0) := by
              have hpol : Filter.Tendsto (fun x : ℝ ↦ x * Real.exp (-s * x))
                  Filter.atTop (nhds 0) := by
                have hdiv := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
                  (Filter.tendsto_id.const_mul_atTop hs)).div_const s
                simp only [zero_div, pow_one] at hdiv
                exact hdiv.congr fun x ↦ by
                  simp only [Function.comp_apply, id_eq]; field_simp [hs.ne']
              have hexp : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-s * x)) Filter.atTop (nhds 0) :=
                (Real.tendsto_exp_neg_atTop_nhds_zero.comp
                  (Filter.tendsto_id.const_mul_atTop hs)).congr fun x ↦ by
                    simp only [Function.comp_apply, id_eq, neg_mul]
              have hcomb := ((hpol.div_const s).add (hexp.const_mul (1 / s ^ 2))).neg
              simp only [zero_div, mul_zero, add_zero, neg_zero] at hcomb
              exact hcomb.congr fun x ↦ by ring
            have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hd
              (integrableOn_mul_exp_neg_mul_Ioi hs) hlim
            simp only [zero_div, zero_add, mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add,
              zero_add, one_div] at hval
            exact hval
          rw [hIBP]; field_simp [hs.ne', hσ.ne']
        rw [hI1, hI2]

private lemma laplace_walkMax_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ → Ω → ℝ} (hind : iIndepFun B P)
    (hident : ∀ j, IdentDistrib (B j) (B 0) P P)
    (hint3 : Integrable (fun ω ↦ |B 0 ω| ^ 3) P) (hvar : 0 < Var[B 0; P])
    {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s) :
    ∫ ω, Real.exp (-s * walkMax B m ω) ∂P ≤
      (55 * √2 * Real.exp (5 / 2 : ℝ)) *
        ((27 * ((∫ ω, |B 0 ω - P[B 0]| ^ 3 ∂P) / (√Var[B 0; P]) ^ 3) +
          (s * √Var[B 0; P])⁻¹) / √(m : ℝ)) *
        Real.exp (4 * (|P[B 0]| * √(m : ℝ) / √Var[B 0; P])) := by
  let τ : ℝ := √Var[B 0; P]
  let μ0 : ℝ := P[B 0]
  let m3c : ℝ := ∫ ω, |B 0 ω - μ0| ^ 3 ∂P
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr hvar
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm3_ge : 1 ≤ m3c / τ ^ 3 :=
    one_le_centered_cube_div_sqrt_var_pow_three (hident 0).aemeasurable_fst hint3 hvar
  let R : ℝ := 27 * (m3c / τ ^ 3) + (s * τ)⁻¹
  have hR_ge1 : 1 ≤ R := by dsimp only [R]; linarith [show 0 < (s * τ)⁻¹ by positivity]
  have hR_pos : 0 < R := by linarith
  let z : ℝ := Real.exp (-(1 / (m : ℝ)))
  have hz_pos : 0 < z := Real.exp_pos _
  have hz_lt1 : z < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hz_mem : z ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hz_lt1⟩
  have haeB : ∀ j, AEMeasurable (B j) P := fun j ↦ (hident j).aemeasurable_fst
  have haeS : ∀ k, AEMeasurable (walkSum B k) P := fun k ↦
    Finset.aemeasurable_fun_sum _ fun i _ ↦ haeB i
  have haePos : ∀ k, AEMeasurable (fun ω ↦ max (walkSum B k ω) 0) P := fun k ↦
    (continuous_id.max continuous_const).measurable.comp_aemeasurable (haeS k)
  have hstep : ∀ k : ℕ,
      ∫ ω, Real.exp (-s * max (walkSum B (k + 1) ω) 0) ∂P ≤
        1 / 2 + min (1 / 2 : ℝ) (R / √((k + 1 : ℕ) : ℝ)) +
          (|μ0| / τ) * √((k + 1 : ℕ) : ℝ) := by
    intro k
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr hk1
    have hle1 : ∫ ω, Real.exp (-s * max (walkSum B (k + 1) ω) 0) ∂P ≤ 1 :=
      (integral_mono (integrable_exp_neg_of_nonneg (haePos (k + 1))
        (fun ω ↦ le_max_right _ _) hs.le) (integrable_const 1) fun ω ↦
          Real.exp_le_one_iff.mpr (by nlinarith [le_max_right (walkSum B (k + 1) ω) 0])).trans_eq
        (by simp)
    rcases le_or_gt (1 / 2 : ℝ) (R / √((k + 1 : ℕ) : ℝ)) with hge | hlt
    · rw [min_eq_left hge]; linarith [show 0 ≤ (|μ0| / τ) * √((k + 1 : ℕ) : ℝ) by positivity]
    · rw [min_eq_right hlt.le, integral_exp_neg_posPart_eq (haeS (k + 1)) hs]
      let σk : ℝ := τ * √((k + 1 : ℕ) : ℝ)
      have hσk_pos : 0 < σk := mul_pos hτ_pos (Real.sqrt_pos.mpr hk_pos)
      let err : ℝ := 27 * m3c / (τ ^ 3 * √((k + 1 : ℕ) : ℝ)) + (|μ0| / τ) * √((k + 1 : ℕ) : ℝ)
      have hpt_cdf : ∀ t : ℝ, P.real {ω | walkSum B (k + 1) ω ≤ t} ≤
          cdf (gaussianReal 0 1) (t / σk) + err := fun t ↦ by
        have hbe := abs_measureReal_walkSum_le_sub_cdf_le hind hident hint3 hvar hk1 t
        have hlip := abs_cdf_gaussianReal_sub_le 0 one_ne_zero
          ((t - ((k + 1 : ℕ) : ℝ) * μ0) / σk) (t / σk)
        have hinv1 : (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀
          (Real.one_le_sqrt.mpr (by rw [NNReal.coe_one, mul_one]; linarith [Real.pi_gt_three]))
        have hdiff : |(t - ((k + 1 : ℕ) : ℝ) * μ0) / σk - t / σk| =
            (|μ0| / τ) * √((k + 1 : ℕ) : ℝ) := by
          rw [← sub_div, sub_sub_cancel_left, abs_div, abs_neg, abs_mul,
            abs_of_pos hk_pos, abs_of_pos hσk_pos]
          dsimp only [σk]
          have hsq : √((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt hk_pos.le
          field_simp [hτ_pos.ne', (Real.sqrt_pos.mpr hk_pos).ne']; rw [hsq]; ring
        have hlip' : |cdf (gaussianReal 0 1) ((t - ((k + 1 : ℕ) : ℝ) * μ0) / σk) -
            cdf (gaussianReal 0 1) (t / σk)| ≤ (|μ0| / τ) * √((k + 1 : ℕ) : ℝ) := by
          rw [hdiff] at hlip; exact hlip.trans (mul_le_of_le_one_left (by positivity) hinv1)
        linarith [(abs_le.mp hbe).2, (abs_le.mp hlip').2]
      have hint_e : IntegrableOn (fun t : ℝ ↦ s * Real.exp (-s * t)) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (show -s < 0 by linarith) 0).const_mul s
      have hint_lhs : IntegrableOn (fun t : ℝ ↦ s * Real.exp (-s * t) *
          P.real {ω | walkSum B (k + 1) ω ≤ t}) (Set.Ioi 0) volume := by
        refine hint_e.mono' ?_ (ae_of_all _ fun t ↦ ?_)
        · have hmono : Monotone (fun t : ℝ ↦ P.real {ω | walkSum B (k + 1) ω ≤ t}) :=
            fun _ _ hxy ↦ measureReal_mono fun _ hω ↦ hω.trans hxy
          exact ((by fun_prop : Measurable fun t : ℝ ↦ s * Real.exp (-s * t)).mul
            hmono.measurable).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
            abs_of_nonneg measureReal_nonneg]
          exact mul_le_of_le_one_right (by positivity)
            ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
      have hint_cdf : IntegrableOn (fun t : ℝ ↦ s * Real.exp (-s * t) *
          cdf (gaussianReal 0 1) (t / σk)) (Set.Ioi 0) volume := by
        refine hint_e.mono' ?_ (ae_of_all _ fun t ↦ ?_)
        · exact ((by fun_prop : Measurable fun t : ℝ ↦ s * Real.exp (-s * t)).mul
            ((cdf (gaussianReal 0 1)).mono.measurable.comp
              (measurable_id.div_const σk))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
            abs_of_nonneg (cdf_nonneg _ _)]
          exact mul_le_of_le_one_right (by positivity) (cdf_le_one _ _)
      calc ∫ t in Set.Ioi (0 : ℝ), s * Real.exp (-s * t) * P.real {ω | walkSum B (k + 1) ω ≤ t}
          ≤ ∫ t in Set.Ioi (0 : ℝ), (s * Real.exp (-s * t) * cdf (gaussianReal 0 1) (t / σk) +
              s * Real.exp (-s * t) * err) :=
            setIntegral_mono_on hint_lhs (hint_cdf.add (hint_e.mul_const err))
              measurableSet_Ioi fun t _ ↦ by
                nlinarith [hpt_cdf t, mul_nonneg hs.le (Real.exp_nonneg (-s * t))]
        _ = (∫ t in Set.Ioi (0 : ℝ), s * Real.exp (-s * t) * cdf (gaussianReal 0 1) (t / σk)) +
              (∫ t in Set.Ioi (0 : ℝ), s * Real.exp (-s * t) * err) :=
            integral_add hint_cdf (hint_e.mul_const err)
        _ ≤ (1 / 2 + (s * σk)⁻¹) + err := by
            gcongr
            · exact integral_exp_neg_mul_cdf_gaussian_le hs hσk_pos
            · rw [integral_mul_const, integral_exp_neg_mul_Ioi hs 0, mul_zero, Real.exp_zero,
                one_mul]
        _ = 1 / 2 + R / √((k + 1 : ℕ) : ℝ) + (|μ0| / τ) * √((k + 1 : ℕ) : ℝ) := by
            dsimp only [R, err, σk]
            field_simp [hs.ne', hτ_pos.ne', (Real.sqrt_pos.mpr hk_pos).ne']; ring
  have hspitz := tsum_pow_mul_integral_exp_neg_walkMax_eq_exp hind hident hs hz_mem
  have hint_max : ∀ j, Integrable (fun ω ↦ Real.exp (-s * walkMax B j ω)) P := fun j ↦
    integrable_exp_neg_of_nonneg (aemeasurable_walkMax haeB j) (walkMax_nonneg B j) hs.le
  have hsum_lhs : Summable (fun j : ℕ ↦ z ^ j * ∫ ω, Real.exp (-s * walkMax B j ω) ∂P) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (pow_nonneg hz_pos.le j)
      (integral_nonneg fun _ ↦ Real.exp_nonneg _)) (fun j ↦
        mul_le_of_le_one_right (pow_nonneg hz_pos.le j)
          ((integral_mono (hint_max j) (integrable_const 1) fun ω ↦
            Real.exp_le_one_iff.mpr (by nlinarith [walkMax_nonneg B j ω])).trans_eq (by simp)))
      (summable_geometric_of_lt_one hz_pos.le hz_lt1)
  have hgf_lower : (m : ℝ) * Real.exp (-1) * ∫ ω, Real.exp (-s * walkMax B m ω) ∂P ≤
      ∑' j : ℕ, z ^ j * ∫ ω, Real.exp (-s * walkMax B j ω) ∂P := by
    refine le_trans ?_ (hsum_lhs.sum_le_tsum (Finset.range m) fun j _ ↦
      mul_nonneg (pow_nonneg hz_pos.le j) (integral_nonneg fun _ ↦ Real.exp_nonneg _))
    have hterm : ∀ j ∈ Finset.range m,
        Real.exp (-1) * ∫ ω, Real.exp (-s * walkMax B m ω) ∂P ≤
          z ^ j * ∫ ω, Real.exp (-s * walkMax B j ω) ∂P := fun j hj ↦ by
      have hjm : j ≤ m := (Finset.mem_range.mp hj).le
      have hpow_ge : Real.exp (-1) ≤ z ^ j := by
        dsimp only [z]; rw [← Real.exp_nat_mul]
        have hdiv : (j : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hjm)
        exact Real.exp_le_exp.mpr
          (by linarith [show (j : ℝ) * -(1 / (m : ℝ)) = -((j : ℝ) / (m : ℝ)) by ring])
      have hint_ge : ∫ ω, Real.exp (-s * walkMax B m ω) ∂P ≤
          ∫ ω, Real.exp (-s * walkMax B j ω) ∂P :=
        integral_mono (hint_max m) (hint_max j) fun ω ↦ Real.exp_le_exp.mpr (by
          have hmono : walkMax B j ω ≤ walkMax B m ω := by
            rw [walkMax_def, walkMax_def]
            exact Finset.sup'_le _ _ fun r hr ↦ Finset.le_sup' (fun r ↦ walkSum B r ω)
              (Finset.mem_range.mpr
                (lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.succ_le_succ hjm)))
          nlinarith)
      exact mul_le_mul hpow_ge hint_ge (integral_nonneg fun _ ↦ Real.exp_nonneg _)
        (pow_nonneg hz_pos.le j)
    calc (m : ℝ) * Real.exp (-1) * ∫ ω, Real.exp (-s * walkMax B m ω) ∂P
        = ∑ _ ∈ Finset.range m, Real.exp (-1) * ∫ ω, Real.exp (-s * walkMax B m ω) ∂P := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ j ∈ Finset.range m, z ^ j * ∫ ω, Real.exp (-s * walkMax B j ω) ∂P :=
          Finset.sum_le_sum hterm
  let a1 (k : ℕ) : ℝ := (1 / 2 : ℝ) * (z ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
  let a2 (k : ℕ) : ℝ := z ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * min (1 / 2 : ℝ) (R / √((k + 1 : ℕ) : ℝ))
  let a3 (k : ℕ) : ℝ := (|μ0| / τ) * (z ^ (k + 1) / √((k + 1 : ℕ) : ℝ))
  have hlog_sum : HasSum (fun k : ℕ ↦ z ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (-Real.log (1 - z)) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      Real.hasSum_pow_div_log_of_abs_lt_one (x := z) (by rw [abs_of_pos hz_pos]; exact hz_lt1)
  have ha1_sum : Summable a1 := hlog_sum.summable.mul_left (1 / 2 : ℝ)
  have ha2_sum : Summable a2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
      dsimp only [a2, a1]
      nlinarith [min_le_left (1 / 2 : ℝ) (R / √((k + 1 : ℕ) : ℝ)),
        show 0 ≤ z ^ (k + 1) / ((k + 1 : ℕ) : ℝ) by positivity]) ha1_sum
  have ha3_sum : Summable a3 :=
    (Summable.of_nonneg_of_le
      (fun k ↦ div_nonneg (pow_nonneg hz_pos.le _) (Real.sqrt_nonneg _)) (fun k ↦
        div_le_self (pow_nonneg hz_pos.le _)
          (Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos k)))
      ((summable_geometric_of_lt_one hz_pos.le hz_lt1).comp_injective
        Nat.succ_injective)).mul_left _
  have horig_sum : Summable (fun k : ℕ ↦ z ^ (k + 1) / ((k : ℝ) + 1) *
      ∫ ω, Real.exp (-s * max (walkSum B (k + 1) ω) 0) ∂P) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ Real.exp_nonneg _)) (fun k ↦
        mul_le_of_le_one_right (by positivity)
          ((integral_mono (integrable_exp_neg_of_nonneg (haePos (k + 1))
            (fun ω ↦ le_max_right _ _) hs.le) (integrable_const 1) fun ω ↦
              Real.exp_le_one_iff.mpr
                (by nlinarith [le_max_right (walkSum B (k + 1) ω) 0])).trans_eq (by simp)))
      (by simpa [Nat.cast_add, Nat.cast_one] using hlog_sum.summable)
  have hexp_sum_le : (∑' k : ℕ, z ^ (k + 1) / ((k : ℝ) + 1) *
      ∫ ω, Real.exp (-s * max (walkSum B (k + 1) ω) 0) ∂P) ≤
      (∑' k, a1 k) + (∑' k, a2 k) + (∑' k, a3 k) := by
    rw [← ha1_sum.tsum_add ha2_sum, ← (ha1_sum.add ha2_sum).tsum_add ha3_sum]
    refine horig_sum.tsum_le_tsum (fun k ↦ ?_) ((ha1_sum.add ha2_sum).add ha3_sum)
    have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hcast : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; rfl
    have hsqrt_div : √((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) = (√((k + 1 : ℕ) : ℝ))⁻¹ := by
      rw [div_eq_iff hk_pos.ne']
      have hsq : √((k + 1 : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) :=
        Real.mul_self_sqrt hk_pos.le
      field_simp [(Real.sqrt_pos.mpr hk_pos).ne']; linarith
    rw [hcast]
    calc z ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * ∫ ω, Real.exp (-s * max (walkSum B (k + 1) ω) 0) ∂P
        ≤ z ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
            (1 / 2 + min (1 / 2 : ℝ) (R / √((k + 1 : ℕ) : ℝ)) +
              (|μ0| / τ) * √((k + 1 : ℕ) : ℝ)) := by gcongr; exact hstep k
      _ = (a1 k + a2 k) + a3 k := by
          dsimp only [a1, a2, a3]
          have h3 : z ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * ((|μ0| / τ) * √((k + 1 : ℕ) : ℝ)) =
              (|μ0| / τ) * (z ^ (k + 1) / √((k + 1 : ℕ) : ℝ)) := by
            rw [div_eq_mul_inv (z ^ (k + 1)) (√((k + 1 : ℕ) : ℝ)), ← hsqrt_div]; ring
          linarith
  have hb1 : ∑' k, a1 k ≤ Real.log (√(2 * (m : ℝ))) := by
    dsimp only [a1]; rw [tsum_mul_left, hlog_sum.tsum_eq]
    have h1z_ge : (1 : ℝ) / (2 * (m : ℝ)) ≤ 1 - z := one_sub_exp_neg_inv_ge hm
    have hlog_le : -Real.log (1 - z) ≤ Real.log (2 * (m : ℝ)) := by
      have h := Real.log_le_log (by positivity) h1z_ge
      rw [one_div, Real.log_inv] at h; linarith
    rw [Real.log_sqrt (by positivity)]; linarith
  have hb2 : ∑' k, a2 k ≤ (3 / 2 : ℝ) + Real.log (55 * R) := by
    let N : ℕ := Nat.ceil ((2 * R) ^ 2)
    have hN_ge : (2 * R) ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
    have hN_pos : 1 ≤ N := by
      have h1 : (1 : ℝ) < (2 * R) ^ 2 := by nlinarith
      exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by rw [h0, Nat.cast_zero] at hN_ge; linarith
    have hN_le : (N : ℝ) ≤ (55 * R) ^ 2 := by
      nlinarith [Nat.ceil_lt_add_one (sq_nonneg (2 * R)), show (1 : ℝ) ≤ R ^ 2 by nlinarith]
    rw [← ha2_sum.sum_add_tsum_nat_add N]
    have hhead : ∑ k ∈ Finset.range N, a2 k ≤ (1 / 2 : ℝ) * (1 + Real.log (N : ℝ)) := by
      calc ∑ k ∈ Finset.range N, a2 k
          ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ))⁻¹ :=
            Finset.sum_le_sum fun k _ ↦ by
              dsimp only [a2]
              have hpow : z ^ (k + 1) ≤ 1 := pow_le_one₀ hz_pos.le hz_lt1.le
              calc z ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
                      min (1 / 2 : ℝ) (R / √((k + 1 : ℕ) : ℝ))
                  ≤ 1 / ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) := by gcongr; exact min_le_left _ _
                _ = (1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ))⁻¹ := by ring
        _ = (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹ := by
            rw [← Finset.mul_sum]; congr 1
            refine Finset.sum_nbij (fun k ↦ k + 1)
              (fun k hk ↦ Finset.mem_Icc.mpr
                ⟨Nat.succ_pos k, by have := Finset.mem_range.mp hk; omega⟩)
              (fun _ _ _ _ h ↦ by dsimp at h; omega)
              (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
                by dsimp; have := Finset.mem_Icc.mp hj; omega⟩) (fun _ _ ↦ rfl)
        _ ≤ (1 / 2 : ℝ) * (1 + Real.log (N : ℝ)) := by
            gcongr; exact sum_Icc_inv_le_one_add_log hN_pos
    have htail : ∑' k : ℕ, a2 (k + N) ≤ 1 := by
      have ha2_shift : Summable (fun k : ℕ ↦ a2 (k + N)) := (summable_nat_add_iff N).mpr ha2_sum
      have hdom : Summable (fun k : ℕ ↦
          R * (((N + k + 1 : ℕ) : ℝ) * √((N + k + 1 : ℕ) : ℝ))⁻¹) :=
        (((summable_nat_add_iff N).mpr summable_inv_nat_mul_sqrt).congr
          fun k ↦ by rw [show k + N + 1 = N + k + 1 by omega]).mul_left R
      have hle : ∑' k : ℕ, a2 (k + N) ≤
          ∑' k : ℕ, R * (((N + k + 1 : ℕ) : ℝ) * √((N + k + 1 : ℕ) : ℝ))⁻¹ := by
        refine ha2_shift.tsum_le_tsum (fun k ↦ ?_) hdom
        dsimp only [a2]; rw [show k + N + 1 = N + k + 1 by omega]
        have hpow : z ^ (N + k + 1) ≤ 1 := pow_le_one₀ hz_pos.le hz_lt1.le
        calc z ^ (N + k + 1) / ((N + k + 1 : ℕ) : ℝ) *
                min (1 / 2 : ℝ) (R / √((N + k + 1 : ℕ) : ℝ))
            ≤ 1 / ((N + k + 1 : ℕ) : ℝ) * (R / √((N + k + 1 : ℕ) : ℝ)) := by
              gcongr; exact min_le_right _ _
          _ = R * (((N + k + 1 : ℕ) : ℝ) * √((N + k + 1 : ℕ) : ℝ))⁻¹ := by
              have hk_pos : (0 : ℝ) < (N + k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
              field_simp [hk_pos.ne', (Real.sqrt_pos.mpr hk_pos).ne']
      refine hle.trans ?_
      rw [tsum_mul_left]
      have hsqrtN : 2 * R ≤ √(N : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * R)]; exact Real.sqrt_le_sqrt hN_ge
      calc R * ∑' k : ℕ, (((N + k + 1 : ℕ) : ℝ) * √((N + k + 1 : ℕ) : ℝ))⁻¹
          ≤ R * (2 / √(N : ℝ)) := by gcongr; exact tsum_tail_inv_nat_mul_sqrt_le hN_pos
        _ = (2 * R) / √(N : ℝ) := by ring
        _ ≤ 1 := (div_le_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN_pos))).mpr hsqrtN
    have hlogN : Real.log (N : ℝ) ≤ 2 * Real.log (55 * R) := by
      have h1 := Real.log_le_log (Nat.cast_pos.mpr hN_pos) hN_le
      rw [Real.log_pow] at h1; push_cast at h1; exact h1
    linarith
  have hb3 : ∑' k, a3 k ≤ 4 * (|μ0| * √(m : ℝ) / τ) := by
    dsimp only [a3]; rw [tsum_mul_left]
    calc (|μ0| / τ) * ∑' k : ℕ, z ^ (k + 1) / √((k + 1 : ℕ) : ℝ)
        ≤ (|μ0| / τ) * (4 * √(m : ℝ)) := by gcongr; exact tsum_pow_div_sqrt_le hm
      _ = 4 * (|μ0| * √(m : ℝ) / τ) := by ring
  have hmain : (m : ℝ) * Real.exp (-1) * ∫ ω, Real.exp (-s * walkMax B m ω) ∂P ≤
      √(2 * (m : ℝ)) * (55 * R * Real.exp (3 / 2 : ℝ)) *
        Real.exp (4 * (|μ0| * √(m : ℝ) / τ)) := by
    calc (m : ℝ) * Real.exp (-1) * ∫ ω, Real.exp (-s * walkMax B m ω) ∂P
        ≤ ∑' j : ℕ, z ^ j * ∫ ω, Real.exp (-s * walkMax B j ω) ∂P := hgf_lower
      _ = Real.exp (∑' k : ℕ, z ^ (k + 1) / ((k : ℝ) + 1) *
            ∫ ω, Real.exp (-s * max (walkSum B (k + 1) ω) 0) ∂P) := hspitz
      _ ≤ Real.exp ((∑' k, a1 k) + (∑' k, a2 k) + (∑' k, a3 k)) := Real.exp_le_exp.mpr hexp_sum_le
      _ ≤ Real.exp (Real.log (√(2 * (m : ℝ))) + ((3 / 2 : ℝ) + Real.log (55 * R)) +
            4 * (|μ0| * √(m : ℝ) / τ)) := Real.exp_le_exp.mpr (by linarith)
      _ = √(2 * (m : ℝ)) * (55 * R * Real.exp (3 / 2 : ℝ)) *
            Real.exp (4 * (|μ0| * √(m : ℝ) / τ)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by positivity),
            Real.exp_log (by positivity)]; ring
  have hden_pos : 0 < (m : ℝ) * Real.exp (-1) := by positivity
  rw [← mul_le_mul_iff_right₀ hden_pos]
  refine hmain.trans_eq ?_
  have hsq : √(m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  have hexp_comb : Real.exp (-1 : ℝ) * Real.exp (5 / 2 : ℝ) = Real.exp (3 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [Real.sqrt_mul zero_le_two]
  dsimp only [R, τ, μ0, m3c]
  field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
  rw [hsq, ← hexp_comb]; ring

/-- **Quantitative running-maximum survival bound (arbitrary threshold `a ≥ 0` and drift)**:
there exists an absolute constant `C > 0` such that for any probability space `(Ω, P)`, i.i.d.
real random variables `B : ℕ → Ω → ℝ` with `Integrable (fun ω ↦ |B 0 ω| ^ 3) P` and
`0 < Var[B 0; P]`, every `m : ℕ`, and every `a ≥ 0`,
`P(walkMax B m ≤ a) ≤ C * min 1 ((a + m3c / Var) / (√Var * √(m + 1))) * exp (C * |μ| * √m / √Var)`.
-/
theorem exists_prob_walkMax_le_of_iid_drift :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {B : ℕ → Ω → ℝ}, iIndepFun B P → (∀ j : ℕ, IdentDistrib (B j) (B 0) P P) →
      Integrable (fun ω ↦ |B 0 ω| ^ 3) P → 0 < Var[B 0; P] →
      ∀ (m : ℕ) {a : ℝ}, 0 ≤ a →
      P.real {ω | walkMax B m ω ≤ a} ≤
        C * min 1 ((a + (∫ ω, |B 0 ω - P[B 0]| ^ 3 ∂P) / Var[B 0; P]) /
            (√Var[B 0; P] * √((m + 1 : ℕ) : ℝ))) *
          Real.exp (C * (|P[B 0]| * √(m : ℝ) / √Var[B 0; P])) := by
  let C0 : ℝ := 55 * √2 * Real.exp (5 / 2 : ℝ)
  let C : ℝ := 28 * Real.exp 1 * √2 * C0
  have hC0_pos : 0 < C0 := by positivity
  have hC_pos : 0 < C := by positivity
  have hC_ge4 : 4 ≤ C := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he52 : (1 : ℝ) ≤ Real.exp (5 / 2 : ℝ) := Real.one_le_exp (by norm_num)
    have hs2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
    dsimp only [C, C0]
    calc (4 : ℝ) ≤ 28 * 2 * 1 * (55 * 1 * 1) := by norm_num
      _ ≤ 28 * Real.exp 1 * √2 * (55 * √2 * Real.exp (5 / 2 : ℝ)) := by gcongr
  have hC_ge1 : 1 ≤ C := by linarith
  refine ⟨C, hC_pos, fun {Ω} _ {P} _ {B} hind hident hint3 hvar m {a} ha ↦ ?_⟩
  let τ : ℝ := √Var[B 0; P]
  let μ0 : ℝ := P[B 0]
  let m3c : ℝ := ∫ ω, |B 0 ω - μ0| ^ 3 ∂P
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr hvar
  have hτ_sq : τ ^ 2 = Var[B 0; P] := Real.sq_sqrt hvar.le
  have hm3_ge : 1 ≤ m3c / τ ^ 3 :=
    one_le_centered_cube_div_sqrt_var_pow_three (hident 0).aemeasurable_fst hint3 hvar
  have hdrift_nn : 0 ≤ |μ0| * √(m : ℝ) / τ := by positivity
  have hexp_ge1 : 1 ≤ Real.exp (C * (|μ0| * √(m : ℝ) / τ)) :=
    Real.one_le_exp (mul_nonneg hC_pos.le hdrift_nn)
  have hprob_le1 : P.real {ω | walkMax B m ω ≤ a} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hge1 : 1 ≤ (a + m3c / Var[B 0; P]) / (τ * √((0 + 1 : ℕ) : ℝ)) := by
      have h1 : 1 ≤ m3c / Var[B 0; P] / τ := by
        rw [div_div, ← hτ_sq, show τ ^ 2 * τ = τ ^ 3 by ring]; exact hm3_ge
      rw [Nat.zero_add, Nat.cast_one, Real.sqrt_one, mul_one, one_le_div hτ_pos]
      rw [one_le_div hτ_pos] at h1; linarith
    rw [min_eq_left hge1, mul_one]
    exact hprob_le1.trans (by nlinarith [hC_ge1, hexp_ge1])
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rcases le_or_gt 1 ((a + m3c / Var[B 0; P]) / (τ * √((m + 1 : ℕ) : ℝ))) with hge1 | hlt1
  · rw [min_eq_left hge1, mul_one]
    exact hprob_le1.trans (by nlinarith [hC_ge1, hexp_ge1])
  · rw [min_eq_right hlt1.le]
    have hmarkov : ∀ {s : ℝ}, 0 < s →
        P.real {ω | walkMax B m ω ≤ a} ≤
          Real.exp (s * a) * ∫ ω, Real.exp (-s * walkMax B m ω) ∂P := fun {s} hs ↦ by
      have hnull : NullMeasurableSet {ω | walkMax B m ω ≤ a} P :=
        (aemeasurable_walkMax (fun j ↦ (hident j).aemeasurable_fst) m).nullMeasurableSet_preimage
          measurableSet_Iic
      have hint : Integrable (fun ω ↦ Real.exp (-s * walkMax B m ω)) P :=
        integrable_exp_neg_of_nonneg (aemeasurable_walkMax (fun j ↦ (hident j).aemeasurable_fst) m)
          (walkMax_nonneg B m) hs.le
      have hle : Real.exp (-s * a) * P.real {ω | walkMax B m ω ≤ a} ≤
          ∫ ω, Real.exp (-s * walkMax B m ω) ∂P := by
        calc Real.exp (-s * a) * P.real {ω | walkMax B m ω ≤ a}
            = ∫ _ in {ω | walkMax B m ω ≤ a}, Real.exp (-s * a) ∂P := by simp [mul_comm]
          _ ≤ ∫ ω in {ω | walkMax B m ω ≤ a}, Real.exp (-s * walkMax B m ω) ∂P := by
              refine setIntegral_mono_ae_restrict (integrableOn_const (measure_ne_top _ _))
                hint.integrableOn ?_
              filter_upwards [ae_restrict_mem₀ hnull] with ω hω
              exact Real.exp_le_exp.mpr (by nlinarith [Set.mem_ofPred_eq.mp hω])
          _ ≤ ∫ ω, Real.exp (-s * walkMax B m ω) ∂P :=
              setIntegral_le_integral hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      calc P.real {ω | walkMax B m ω ≤ a}
          = Real.exp (s * a) * (Real.exp (-s * a) * P.real {ω | walkMax B m ω ≤ a}) := by
            rw [← mul_assoc, ← Real.exp_add, show s * a + -s * a = 0 by ring, Real.exp_zero,
              one_mul]
        _ ≤ Real.exp (s * a) * ∫ ω, Real.exp (-s * walkMax B m ω) ∂P :=
            mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
    have hsqrt_cmp : √((m + 1 : ℕ) : ℝ) ≤ √2 * √(m : ℝ) := by
      rw [← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt (by push_cast; linarith [Nat.one_le_cast (α := ℝ).mpr hm])
    have hm3_nn : 0 ≤ m3c := integral_nonneg fun _ ↦ by positivity
    have hchoose : ∃ s > 0, s * a ≤ 1 ∧ (s * τ)⁻¹ ≤ (a + m3c / Var[B 0; P]) / τ := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · refine ⟨(m3c / Var[B 0; P])⁻¹, ?_, by simp, ?_⟩
        · have hm3_pos : 0 < m3c := by
            have hmul : τ ^ 3 ≤ m3c := (one_le_div (pow_pos hτ_pos 3)).mp hm3_ge
            exact lt_of_lt_of_le (pow_pos hτ_pos 3) hmul
          exact inv_pos.mpr (div_pos hm3_pos hvar)
        · rw [zero_add, mul_inv, inv_inv, div_eq_mul_inv, div_eq_mul_inv]
      · refine ⟨a⁻¹, inv_pos.mpr ha_pos, by rw [inv_mul_cancel₀ ha_pos.ne'], ?_⟩
        rw [mul_inv, inv_inv, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right
          (le_add_of_nonneg_right (div_nonneg hm3_nn hvar.le)) hτ_pos.le
    obtain ⟨s, hs_pos, hsa, hst⟩ := hchoose
    have h1 := (hmarkov hs_pos).trans
      (mul_le_mul_of_nonneg_left (laplace_walkMax_le hind hident hint3 hvar hm hs_pos)
        (Real.exp_nonneg _))
    have hR_le : 27 * (m3c / τ ^ 3) + (s * τ)⁻¹ ≤ 28 * ((a + m3c / Var[B 0; P]) / τ) := by
      have hm3_eq : m3c / τ ^ 3 = (m3c / Var[B 0; P]) / τ := by
        rw [div_div, ← hτ_sq, pow_succ]
      have hterm1 : m3c / τ ^ 3 ≤ (a + m3c / Var[B 0; P]) / τ := by
        rw [hm3_eq]; exact div_le_div_of_nonneg_right (by linarith) hτ_pos.le
      linarith
    have hinv_sqrt : (√(m : ℝ))⁻¹ ≤ √2 * (√((m + 1 : ℕ) : ℝ))⁻¹ := by
      have hpos1 : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hpos2 : 0 < √((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos m))
      rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀' hpos1, mul_div_assoc', one_le_div hpos2,
        mul_comm]
      exact hsqrt_cmp
    have hR_div : (27 * (m3c / τ ^ 3) + (s * τ)⁻¹) / √(m : ℝ) ≤
        28 * √2 * ((a + m3c / Var[B 0; P]) / (τ * √((m + 1 : ℕ) : ℝ))) := by
      calc (27 * (m3c / τ ^ 3) + (s * τ)⁻¹) / √(m : ℝ)
          = (27 * (m3c / τ ^ 3) + (s * τ)⁻¹) * (√(m : ℝ))⁻¹ := div_eq_mul_inv _ _
        _ ≤ (28 * ((a + m3c / Var[B 0; P]) / τ)) * (√2 * (√((m + 1 : ℕ) : ℝ))⁻¹) := by
            gcongr
        _ = 28 * √2 * ((a + m3c / Var[B 0; P]) / (τ * √((m + 1 : ℕ) : ℝ))) := by
            rw [div_mul_eq_div_div, div_eq_mul_inv]; ring
    have hexp_sa : Real.exp (s * a) ≤ Real.exp 1 := Real.exp_le_exp.mpr hsa
    have hexp_drift : Real.exp (4 * (|μ0| * √(m : ℝ) / τ)) ≤
        Real.exp (C * (|μ0| * √(m : ℝ) / τ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC_ge4 hdrift_nn)
    calc P.real {ω | walkMax B m ω ≤ a}
        ≤ Real.exp (s * a) * (C0 * ((27 * (m3c / τ ^ 3) + (s * τ)⁻¹) / √(m : ℝ)) *
            Real.exp (4 * (|μ0| * √(m : ℝ) / τ))) := h1
      _ ≤ Real.exp 1 * (C0 * (28 * √2 * ((a + m3c / Var[B 0; P]) / (τ * √((m + 1 : ℕ) : ℝ)))) *
            Real.exp (C * (|μ0| * √(m : ℝ) / τ))) := by gcongr
      _ = C * ((a + m3c / Var[B 0; P]) / (τ * √((m + 1 : ℕ) : ℝ))) *
            Real.exp (C * (|μ0| * √(m : ℝ) / τ)) := by dsimp only [C]; ring

end LaplaceSurvival

/-! ### 3. Weak survival specializations (`a = 0`) -/

section QuantitativeSurvival

/-- **Quantitative weak survival upper bound (with arbitrary drift)**: there exists an absolute
constant `C > 0` such that for any probability space `(Ω, P)`, i.i.d. real random variables
`X : ℕ → Ω → ℝ` with `Integrable (fun ω ↦ |X 0 ω| ^ 3) P` and `0 < Var[X 0; P]`, and any horizon
`m ≥ 1`, `weakSurvivalProb P X m` is bounded above by
`C * (E[|X 0 - P[X 0]| ^ 3] / ((√Var[X 0; P]) ^ 3 * √m)) * exp (C * |P[X 0]| * √m / √Var[X 0; P])`.
-/
theorem exists_weakSurvivalProb_le_of_iid_drift :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : ℕ → Ω → ℝ}, iIndepFun X P → (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) →
      Integrable (fun ω ↦ |X 0 ω| ^ 3) P → 0 < Var[X 0; P] → ∀ {m : ℕ}, 1 ≤ m →
      weakSurvivalProb P X m ≤
        C * ((∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / ((√Var[X 0; P]) ^ 3 * √(m : ℝ))) *
          Real.exp (C * (|P[X 0]| * √(m : ℝ) / √Var[X 0; P])) := by
  obtain ⟨C, hC_pos, hmax⟩ := exists_prob_walkMax_le_of_iid_drift
  refine ⟨C, hC_pos, fun {Ω} _ {P} _ {X} hind hident hint3 hvar {m} hm ↦ ?_⟩
  rw [weakSurvivalProb_eq_walkMax_le_zero]
  have h := hmax hind hident hint3 hvar m le_rfl
  refine h.trans ?_
  have hmin_le : min 1 ((0 + (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / Var[X 0; P]) /
      (√Var[X 0; P] * √((m + 1 : ℕ) : ℝ))) ≤
      (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / ((√Var[X 0; P]) ^ 3 * √(m : ℝ)) := by
    refine (min_le_right _ _).trans ?_
    rw [zero_add, div_div, show Var[X 0; P] * (√Var[X 0; P] * √((m + 1 : ℕ) : ℝ)) =
      (√Var[X 0; P]) ^ 3 * √((m + 1 : ℕ) : ℝ) by
        rw [show (√Var[X 0; P]) ^ 3 = (√Var[X 0; P]) ^ 2 * √Var[X 0; P] by ring,
          Real.sq_sqrt hvar.le]; ring]
    have hnum_nn : 0 ≤ ∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P := integral_nonneg fun _ ↦ by positivity
    have hsqrt_le : √(m : ℝ) ≤ √((m + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
    exact div_le_div_of_nonneg_left hnum_nn
      (mul_pos (pow_pos (Real.sqrt_pos.mpr hvar) 3) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)))
      (mul_le_mul_of_nonneg_left hsqrt_le (pow_nonneg (Real.sqrt_nonneg _) 3))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmin_le hC_pos.le) (Real.exp_nonneg _)

/-- **Quantitative weak survival upper bound (centered i.i.d. case)**: there exists an absolute
constant `C > 0` such that for any probability space `(Ω, P)`, i.i.d. real random variables
`X : ℕ → Ω → ℝ` with zero mean `∫ ω, X 0 ω ∂P = 0`, positive second moment
`0 < ∫ ω, X 0 ω ^ 2 ∂P`, integrable third absolute moment `Integrable (fun ω ↦ |X 0 ω| ^ 3) P`,
and horizon `m ≥ 1`,
`weakSurvivalProb P X m ≤ C * (1 / √m + (∫ |X 0| ^ 3 ∂P) / ((√(∫ X 0 ^ 2 ∂P)) ^ 3 * √m))`. -/
theorem exists_weakSurvivalProb_le_of_iid :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : ℕ → Ω → ℝ}, iIndepFun X P → (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) →
      ∫ ω, X 0 ω ∂P = 0 → 0 < ∫ ω, X 0 ω ^ 2 ∂P → Integrable (fun ω ↦ |X 0 ω| ^ 3) P →
      ∀ {m : ℕ}, 1 ≤ m →
      weakSurvivalProb P X m ≤
        C * (1 / √(m : ℝ) +
          (∫ ω, |X 0 ω| ^ 3 ∂P) / ((√(∫ ω, X 0 ω ^ 2 ∂P)) ^ 3 * √(m : ℝ))) := by
  obtain ⟨C, hC_pos, hdrift⟩ := exists_weakSurvivalProb_le_of_iid_drift
  refine ⟨C, hC_pos, fun {Ω} _ {P} _ {X} hind hident hmean hsq hint3 {m} hm ↦ ?_⟩
  have hvar_eq : Var[X 0; P] = ∫ ω, X 0 ω ^ 2 ∂P := by
    rw [variance_eq_integral (hident 0).aemeasurable_fst, hmean]; simp only [sub_zero]
  have hvar_pos : 0 < Var[X 0; P] := hvar_eq.symm ▸ hsq
  have h := hdrift hind hident hint3 hvar_pos hm
  rw [hmean, hvar_eq] at h
  simp only [sub_zero, abs_zero, zero_mul, zero_div, mul_zero, Real.exp_zero, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (by positivity)) hC_pos.le)

end QuantitativeSurvival

end ProbabilityTheory
