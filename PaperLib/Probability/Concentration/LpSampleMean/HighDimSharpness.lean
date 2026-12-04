module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# High-Dimensional `L^∞` Sharpness Lower Bounds for Finite Sample Means

This module establishes high-dimensional Rademacher-coordinate lower bounds in
`PiLp ⊤ (fun _ : Fin d ↦ ℝ)` demonstrating dimension dependence and tightness of the
logarithmic factor `Real.sqrt (Real.log (2 * d))` in `L^∞` sample-mean bounds:

- Exponential-dimension failure `1 - Real.exp (-2)` when `d = 2 ^ m` (`m ≥ 1`), refuting any
  dimension-independent rate.
- Logarithmic lower bound `((1 - Real.exp (-1)) / 4) * Real.sqrt (Real.log (2 * d) / m)` for
  `d ≥ 2 ^ 16` and even `m = 2 * n` in `[8 * log d, sqrt d - 1]`.
- Concrete `d = m = 2` ensemble attaining exact expected norm `3 / 4 > 1 / Real.sqrt 2`.

## Main results

- `PaperLib.ProbabilityTheory.exists_rademacher_lpSampleMean_top_exp_dim_ge_of_pow_le`:
  high-dimensional `L^∞` lower bound `1 - Real.exp (-2)` for `d ≥ 2 ^ m`.
- `PaperLib.ProbabilityTheory.exists_rademacher_lpSampleMean_top_exp_dim_ge`: high-dimensional
  `L^∞` lower bound `1 - Real.exp (-2)` at `d = 2 ^ m`.
- `PaperLib.ProbabilityTheory.exists_rademacher_lpSampleMean_top_log_lower`: high-dimensional
  `L^∞` logarithmic lower bound `((1 - Real.exp (-1)) / 4) * Real.sqrt (Real.log (2 * d) / m)`.
- `PaperLib.ProbabilityTheory.exists_rademacher_lpSampleMean_top_two_by_two_eq`: `d = m = 2`
  ensemble attaining `3 / 4 > 1 / Real.sqrt 2`.

## References

- Bengt von Bahr and Carl-Gustav Esseen, *Inequalities for the rth Absolute Moment of a Sum of
  Random Variables, 1 ≤ r ≤ 2*, The Annals of Mathematical Statistics **36** (1965), no. 1,
  299–303, DOI `10.1214/aoms/1177700291`.
- Michel Ledoux and Michel Talagrand, *Probability in Banach Spaces*, Springer, 1991,
  DOI `10.1007/978-3-642-20212-4`.
- Iosif Pinelis, *Optimum Bounds for the Distributions of Martingales in Banach Spaces*,
  The Annals of Probability **22** (1994), no. 4, 1679–1706, DOI `10.1214/aop/1176988477`.
- Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge University Press, 2018, DOI `10.1017/9781108231596`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section RademacherHelpers

private def fairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_fairCoinMeasure : IsProbabilityMeasure fairCoinMeasure where
  measure_univ := by
    simp only [fairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma fairCoinMeasure_singleton (b : Bool) : fairCoinMeasure {b} = 2⁻¹ := by
  cases b <;> simp [fairCoinMeasure, Measure.dirac_apply']

private lemma integral_fairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [fairCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

private def rademacherVal (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma abs_rademacherVal (b : Bool) : |rademacherVal b| = 1 := by
  cases b <;> norm_num [rademacherVal]

private lemma integral_rademacherVal : ∫ b, rademacherVal b ∂fairCoinMeasure = 0 := by
  rw [integral_fairCoinMeasure]; norm_num [rademacherVal]

private lemma pi_fairCoinMeasure_singleton {n : ℕ} (ω : Fin n → Bool) :
    (Measure.pi (fun _ : Fin n ↦ fairCoinMeasure)).real {ω} = (1 / 2 : ℝ) ^ n := by
  let : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  rw [Measure.real_def, Measure.pi_singleton]
  simp_rw [fairCoinMeasure_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_inv]
  norm_num

private lemma integral_rademacherVal_pi (m : ℕ) (i : Fin m) :
    ∫ ω : Fin m → Bool, rademacherVal (ω i)
      ∂Measure.pi (fun _ : Fin m ↦ fairCoinMeasure) = 0 := by
  let : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  have hmap : Measure.map (fun ω : Fin m → Bool ↦ ω i)
      (Measure.pi fun _ : Fin m ↦ fairCoinMeasure) = fairCoinMeasure :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ fairCoinMeasure) i).map_eq
  have hm_r : Measurable rademacherVal := Measurable.of_discrete
  have h_eq : ∫ ω : Fin m → Bool, rademacherVal (ω i)
      ∂Measure.pi (fun _ : Fin m ↦ fairCoinMeasure) =
      ∫ b, rademacherVal b ∂fairCoinMeasure := by
    conv_rhs => rw [← hmap]
    rw [integral_map (measurable_pi_apply i).aemeasurable hm_r.aestronglyMeasurable]
  rw [h_eq, integral_rademacherVal]

end RademacherHelpers

section HighDimSharpness

private lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1u : 0 < 1 - u := by linarith
  rw [← Real.exp_log h1u]
  refine Real.exp_le_exp.mpr ?_
  let f : ℝ → ℝ := fun t ↦ Real.log (1 - t) + 2 * t
  have hderiv : ∀ t ∈ Icc (0 : ℝ) u, HasDerivAt f ((1 - 2 * t) / (1 - t)) t := fun t ht ↦ by
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    convert (hd1.log h1t).fun_add ((hasDerivAt_id' t).const_mul 2) using 1
    field_simp [h1t]; ring
  have hmono : MonotoneOn f (Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(hderiv t ht').deriv]
    exact div_nonneg (by linarith [ht'.2]) (by linarith [ht'.2])
  have h0u := hmono (left_mem_Icc.mpr hu0) (right_mem_Icc.mpr hu0) hu0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0u
  dsimp only [f] at h0u
  linarith

private lemma choose_central_ge (n : ℕ) :
    (2 * (n : ℝ) + 1)⁻¹ ≤ (1 / 2 : ℝ) ^ (2 * n) * ((2 * n).choose n : ℝ) := by
  have h_sum : ∑ r ∈ Finset.range (2 * n + 1), (2 * n).choose r = 2 ^ (2 * n) :=
    Nat.sum_range_choose (2 * n)
  have h_le : ∑ r ∈ Finset.range (2 * n + 1), (2 * n).choose r ≤
      (2 * n + 1) * (2 * n).choose n := by
    calc ∑ r ∈ Finset.range (2 * n + 1), (2 * n).choose r
      _ ≤ ∑ _r ∈ Finset.range (2 * n + 1), (2 * n).choose n :=
          Finset.sum_le_sum fun r _ ↦ by
            simpa [Nat.mul_div_right n two_pos] using Nat.choose_le_middle r (2 * n)
      _ = (2 * n + 1) * (2 * n).choose n := by simp
  have h_nat : (2 : ℝ) ^ (2 * n) ≤ (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) := by
    exact_mod_cast h_sum ▸ h_le
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
  have h2n1 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  refine le_of_mul_le_mul_left ?_ h2n1
  calc (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1)⁻¹
    _ = 1 := mul_inv_cancel₀ h2n1.ne'
    _ = ((1 / 2 : ℝ) ^ (2 * n)) * ((2 : ℝ) ^ (2 * n)) := by
        rw [one_div, inv_pow, inv_mul_cancel₀ h2pow.ne']
    _ ≤ ((1 / 2 : ℝ) ^ (2 * n)) * ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) :=
        mul_le_mul_of_nonneg_left h_nat (by positivity)
    _ = (2 * (n : ℝ) + 1) * ((1 / 2 : ℝ) ^ (2 * n) * ((2 * n).choose n : ℝ)) := by ring

private lemma prod_choose_ratio_eq (n k : ℕ) (hk : 2 * k ≤ n) :
    ((2 * n).choose n : ℝ) *
        ∏ r ∈ Finset.range k, (((n : ℝ) - (r : ℝ)) / ((n : ℝ) + (r : ℝ) + 1)) =
      ((2 * n).choose (n + k) : ℝ) := by
  induction k with
  | zero => simp
  | succ k' ih =>
    have hk' : 2 * k' ≤ n := by omega
    have hch := Nat.choose_succ_right_eq (2 * n) (n + k')
    have hch_r : ((2 * n).choose (n + k' + 1) : ℝ) * ((n + k' + 1 : ℕ) : ℝ) =
        ((2 * n).choose (n + k') : ℝ) * ((2 * n - (n + k') : ℕ) : ℝ) := by
      exact_mod_cast hch
    have h2sub : ((2 * n - (n + k') : ℕ) : ℝ) = (n : ℝ) - (k' : ℝ) := by
      have : 2 * n - (n + k') = n - k' := by omega
      rw [this, Nat.cast_sub (by omega : k' ≤ n)]
    rw [h2sub, Nat.cast_add, Nat.cast_add, Nat.cast_one] at hch_r
    have hden : (n : ℝ) + (k' : ℝ) + 1 ≠ 0 := by positivity
    have hratio : ((2 * n).choose (n + k') : ℝ) *
        (((n : ℝ) - (k' : ℝ)) / ((n : ℝ) + (k' : ℝ) + 1)) =
        ((2 * n).choose (n + (k' + 1)) : ℝ) := by
      rw [show n + (k' + 1) = n + k' + 1 by omega, mul_div_assoc', div_eq_iff hden]
      linarith
    rw [Finset.prod_range_succ, ← mul_assoc, ih hk', hratio]

private lemma choose_add_ge_exp {n k : ℕ} (hk : 2 * k ≤ n / 2) :
    ((2 * n).choose n : ℝ) * Real.exp (-2 * ((k : ℝ) ^ 2 / (n : ℝ))) ≤
      ((2 * n).choose (n + k) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have : k = 0 := by omega
    subst this; simp
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hterm : ∀ r ∈ Finset.range k,
      Real.exp (-2 * ((2 * (r : ℝ) + 1) / (n : ℝ))) ≤
        ((n : ℝ) - (r : ℝ)) / ((n : ℝ) + (r : ℝ) + 1) := fun r hr ↦ by
    have hr_lt : r < k := Finset.mem_range.mp hr
    let u : ℝ := (2 * (r : ℝ) + 1) / ((n : ℝ) + (r : ℝ) + 1)
    have hden : (n : ℝ) + (r : ℝ) + 1 ≠ 0 := by positivity
    have hu_eq : 1 - u = ((n : ℝ) - (r : ℝ)) / ((n : ℝ) + (r : ℝ) + 1) := by
      dsimp only [u]; field_simp [hden]; ring
    have hu0 : 0 ≤ u := by dsimp only [u]; positivity
    have hu1 : u ≤ 1 / 2 := by
      dsimp only [u]; rw [div_le_div_iff₀ (by positivity) two_pos]
      have h4r : 4 * (r : ℝ) + 2 ≤ (n : ℝ) + (r : ℝ) + 1 := by
        exact_mod_cast (by omega : 4 * r + 2 ≤ n + r + 1)
      linarith
    have h_u_le : u ≤ (2 * (r : ℝ) + 1) / (n : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hn_real
        (by linarith : (n : ℝ) ≤ (n : ℝ) + (r : ℝ) + 1)
    calc Real.exp (-2 * ((2 * (r : ℝ) + 1) / (n : ℝ)))
      _ ≤ Real.exp (-2 * u) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 - u := exp_neg_two_mul_le_one_sub hu0 hu1
      _ = ((n : ℝ) - (r : ℝ)) / ((n : ℝ) + (r : ℝ) + 1) := hu_eq
  have h_sum_2r : ∀ t : ℕ, ∑ r ∈ Finset.range t, (2 * (r : ℝ) + 1) = (t : ℝ) ^ 2 := fun t ↦ by
    induction t with
    | zero => simp
    | succ t' iht => rw [Finset.sum_range_succ, iht, Nat.cast_succ]; ring
  have h_prod_ge : Real.exp (-2 * ((k : ℝ) ^ 2 / (n : ℝ))) ≤
      ∏ r ∈ Finset.range k, (((n : ℝ) - (r : ℝ)) / ((n : ℝ) + (r : ℝ) + 1)) := by
    calc Real.exp (-2 * ((k : ℝ) ^ 2 / (n : ℝ)))
      _ = Real.exp (∑ r ∈ Finset.range k, (-2 * ((2 * (r : ℝ) + 1) / (n : ℝ)))) := by
          rw [← Finset.mul_sum, ← Finset.sum_div, h_sum_2r k]
      _ = ∏ r ∈ Finset.range k, Real.exp (-2 * ((2 * (r : ℝ) + 1) / (n : ℝ))) :=
          Real.exp_sum (Finset.range k) _
      _ ≤ ∏ r ∈ Finset.range k, (((n : ℝ) - (r : ℝ)) / ((n : ℝ) + (r : ℝ) + 1)) :=
          Finset.prod_le_prod₀ (fun r _ ↦ (Real.exp_pos _).le) (fun r hr ↦ hterm r hr)
  rw [← prod_choose_ratio_eq n k (by omega)]
  exact mul_le_mul_of_nonneg_left h_prod_ge (Nat.cast_nonneg _)

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) < (Real.exp (1 / 6 : ℝ))⁻¹ := by
    rw [← Real.exp_neg, show -(1 / 6 : ℝ) = -1 / 6 by ring]
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)]
  have h2 : Real.exp (1 / 6 : ℝ) < 6 / 5 := by
    have h := (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 5 / 6) (Real.exp_pos _)).mp h1
    linarith
  have h_eq : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h_eq]
  have hpow := pow_lt_pow_left₀ h2 (Real.exp_pos _).le (by norm_num : 6 ≠ 0)
  linarith [hpow]

private lemma rademacher_bin_prob_choose (n k : ℕ) :
    let μ := Measure.pi (fun _ : Fin (2 * n) ↦ fairCoinMeasure)
    μ.real {ω : Fin (2 * n) → Bool |
        Finset.card (Finset.univ.filter fun i ↦ ω i = true) = n + k} =
      (1 / 2 : ℝ) ^ (2 * n) * ((2 * n).choose (n + k) : ℝ) := by
  intro μ
  let : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  let S : Finset (Fin (2 * n) → Bool) :=
    Finset.univ.filter fun ω ↦ Finset.card (Finset.univ.filter fun i ↦ ω i = true) = n + k
  have hS_set : {ω : Fin (2 * n) → Bool |
      Finset.card (Finset.univ.filter fun i ↦ ω i = true) = n + k} =
      (S : Set (Fin (2 * n) → Bool)) := by ext ω; simp [S]
  have h_sum_real :
      μ.real (S : Set (Fin (2 * n) → Bool)) = (S.card : ℝ) * (1 / 2 : ℝ) ^ (2 * n) := by
    rw [Measure.real_def, show (S : Set (Fin (2 * n) → Bool)) = ⋃ ω ∈ S, ({ω} : Set _) by
        ext ω; simp,
      measure_biUnion_finset (fun ω₁ _ ω₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun _ _ ↦ MeasurableSet.singleton _),
      ENNReal.toReal_sum (fun ω _ ↦ measure_ne_top _ _)]
    have hpt : ∀ ω ∈ S, (μ {ω}).toReal = (1 / 2 : ℝ) ^ (2 * n) := fun ω _ ↦ by
      rw [← Measure.real_def]
      exact pi_fairCoinMeasure_singleton ω
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
  have h_card : S.card = (2 * n).choose (n + k) := by
    let P := (Finset.univ : Finset (Fin (2 * n))).powersetCard (n + k)
    let e : S ≃ P :=
      { toFun := fun ω ↦ ⟨Finset.univ.filter fun i ↦ ω.1 i = true,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp ω.2).2⟩⟩
        invFun := fun A ↦ ⟨fun i ↦ decide (i ∈ A.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hmemA := (Finset.mem_powersetCard.mp A.2).2
          simpa using hmemA⟩⟩
        left_inv := fun ω ↦ by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases ω.1 i <;> simp
        right_inv := fun A ↦ by ext i; simp }
    rw [← Fintype.card_coe S, Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_fin]
  rw [hS_set, h_sum_real, h_card, mul_comm]

private lemma rademacher_sum_eq_two_mul_card_sub {m : ℕ} (v : Fin m → Bool) :
    ∑ i : Fin m, rademacherVal (v i) =
      2 * ((Finset.univ.filter fun i : Fin m ↦ v i = true).card : ℝ) - (m : ℝ) := by
  let T : Finset (Fin m) := Finset.univ.filter fun i ↦ v i = true
  have h_split := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
    (fun i ↦ v i = true) (fun i ↦ rademacherVal (v i))
  have hT : ∑ i ∈ T, rademacherVal (v i) = (T.card : ℝ) := by
    have h1 : ∀ i ∈ T, rademacherVal (v i) = 1 := fun i hi ↦ by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [rademacherVal, hi]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hTc : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬(v i = true)), rademacherVal (v i) =
      -((Finset.univ.filter (fun i ↦ ¬(v i = true))).card : ℝ) := by
    have h1 : ∀ i ∈ Finset.univ.filter (fun i ↦ ¬(v i = true)), rademacherVal (v i) = -1 :=
      fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [rademacherVal, hi]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have hcard : T.card + (Finset.univ.filter (fun i : Fin m ↦ ¬(v i = true))).card = m := by
    simpa [T, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun i ↦ v i = true)
  have hcard_r : (T.card : ℝ) + ((Finset.univ.filter (fun i ↦ ¬(v i = true))).card : ℝ) =
      (m : ℝ) := by exact_mod_cast hcard
  dsimp only [T] at hT hcard_r
  linarith [h_split, hT, hTc, hcard_r]

private lemma pi_swap_measurePreserving (m d : ℕ) :
    let μ := Measure.pi (fun _ : Fin m ↦ Measure.pi fun _ : Fin d ↦ fairCoinMeasure)
    let μ_col := Measure.pi (fun _ : Fin d ↦ Measure.pi fun _ : Fin m ↦ fairCoinMeasure)
    Measure.map (fun (ω : Fin m → Fin d → Bool) (j : Fin d) (i : Fin m) ↦ ω i j) μ = μ_col := by
  intro μ μ_col
  let : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  let μ_row : Measure (Fin d → Bool) := Measure.pi fun _ : Fin d ↦ fairCoinMeasure
  let μ_c : Measure (Fin m → Bool) := Measure.pi fun _ : Fin m ↦ fairCoinMeasure
  let swap : (Fin m → Fin d → Bool) → (Fin d → Fin m → Bool) := fun ω j i ↦ ω i j
  refine Measure.ext_of_singleton fun η ↦ ?_
  have hpre : swap ⁻¹' {η} = {fun i j ↦ η j i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, swap]
    exact ⟨fun h i j ↦ h j i, fun h j i ↦ h i j⟩
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton η), hpre,
    Measure.pi_singleton, Measure.pi_singleton]
  have hrow_sing : ∀ i : Fin m, μ_row {fun j ↦ η j i} = (2⁻¹ : ℝ≥0∞) ^ d := fun i ↦ by
    rw [Measure.pi_singleton]
    simp only [fairCoinMeasure_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcol_sing : ∀ j : Fin d, μ_c {η j} = (2⁻¹ : ℝ≥0∞) ^ m := fun j ↦ by
    rw [Measure.pi_singleton]
    simp only [fairCoinMeasure_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  dsimp only [μ_row, μ_c] at hrow_sing hcol_sing
  rw [Finset.prod_congr rfl fun i _ ↦ hrow_sing i, Finset.prod_congr rfl fun j _ ↦ hcol_sing j,
    Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul, mul_comm d m]

private lemma top_coord_threshold_integral_ge (m d : ℕ) (hm : 1 ≤ m)
    {c : ℝ} (hc : 0 ≤ c) (p₀ : ℝ) (hp₀_le : p₀ ≤
      (Measure.pi (fun _ : Fin m ↦ fairCoinMeasure)).real
        {v : Fin m → Bool | c ≤ |(m : ℝ)⁻¹ * ∑ i : Fin m, rademacherVal (v i)|}) :
    let μ := Measure.pi (fun _ : Fin m ↦ Measure.pi fun _ : Fin d ↦ fairCoinMeasure)
    let X : Fin m → (Fin m → Fin d → Bool) → PiLp ⊤ (fun _ : Fin d ↦ ℝ) :=
      fun i ω ↦ WithLp.toLp ⊤ fun j ↦ rademacherVal (ω i j)
    c * (1 - Real.exp (-((d : ℝ) * p₀))) ≤ ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ := by
  intro μ X
  let : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  let μ_c : Measure (Fin m → Bool) := Measure.pi fun _ : Fin m ↦ fairCoinMeasure
  let μ_col : Measure (Fin d → Fin m → Bool) := Measure.pi fun _ : Fin d ↦ μ_c
  let swap : (Fin m → Fin d → Bool) → (Fin d → Fin m → Bool) := fun ω j i ↦ ω i j
  have hswap_map : Measure.map swap μ = μ_col := pi_swap_measurePreserving m d
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let A : Set (Fin m → Bool) :=
    {v | c ≤ |(m : ℝ)⁻¹ * ∑ i : Fin m, rademacherVal (v i)|}
  let E_good : Set (Fin m → Fin d → Bool) :=
    {ω | c ≤ ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖}
  let E_bad : Set (Fin d → Fin m → Bool) :=
    Set.univ.pi (fun _ : Fin d ↦ Aᶜ)
  have h_compl_sub : E_goodᶜ ⊆ swap ⁻¹' E_bad := by
    intro ω hnot_good
    simp only [Set.mem_compl_iff, E_good, Set.mem_ofPred_eq, not_le] at hnot_good
    simp only [Set.mem_preimage, E_bad, Set.mem_pi, Set.mem_univ, Set.mem_compl_iff,
      forall_const, A, Set.mem_ofPred_eq, not_le]
    intro j
    have hj_le : |(m : ℝ)⁻¹ * ∑ i : Fin m, rademacherVal (ω i j)| ≤
        ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos), PiLp.norm_eq_ciSup]
      have hsum_j : (∑ i : Fin m, X i ω) j = ∑ i : Fin m, rademacherVal (ω i j) := by
        simp [X]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hm_pos), ← Real.norm_eq_abs, ← hsum_j]
      exact mul_le_mul_of_nonneg_left
        (le_ciSup (f := fun k : Fin d ↦ ‖(∑ i : Fin m, X i ω) k‖)
          (Set.Finite.bddAbove (Set.finite_range _)) j)
        (inv_nonneg.mpr hm_pos.le)
    exact lt_of_le_of_lt hj_le hnot_good
  have hμ_bad : μ.real E_goodᶜ ≤ (1 - μ_c.real A) ^ d := by
    have hμ_bad_pre : μ.real (swap ⁻¹' E_bad) = μ_col.real E_bad := by
      rw [Measure.real_def, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
        hswap_map, ← Measure.real_def]
    have hμ_col_bad : μ_col.real E_bad = (μ_c.real Aᶜ) ^ d := by
      rw [Measure.real_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.toReal_pow, ← Measure.real_def]
    have h_compl_real : μ_c.real Aᶜ = 1 - μ_c.real A := by
      rw [Measure.real_def, measure_compl MeasurableSet.of_discrete (measure_ne_top _ _),
        measure_univ, ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ _) |>.trans_eq
          measure_univ) ENNReal.one_ne_top, ENNReal.toReal_one, ← Measure.real_def]
    calc μ.real E_goodᶜ ≤ μ.real (swap ⁻¹' E_bad) :=
          measureReal_mono h_compl_sub (measure_ne_top _ _)
      _ = (μ_c.real Aᶜ) ^ d := by rw [hμ_bad_pre, hμ_col_bad]
      _ = (1 - μ_c.real A) ^ d := by rw [h_compl_real]
  have hμ_bad_exp : (1 - μ_c.real A) ^ d ≤ Real.exp (-((d : ℝ) * p₀)) := by
    have hA_le_one : μ_c.real A ≤ 1 := by
      rw [Measure.real_def, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (measure_mono (Set.subset_univ _) |>.trans_eq
        measure_univ)
    have h_exp : 1 - μ_c.real A ≤ Real.exp (-p₀) := by
      calc 1 - μ_c.real A ≤ 1 - p₀ := by linarith
        _ ≤ Real.exp (-p₀) := by linarith [Real.add_one_le_exp (-p₀)]
    calc (1 - μ_c.real A) ^ d
      _ ≤ (Real.exp (-p₀)) ^ d := pow_le_pow_left₀ (sub_nonneg.mpr hA_le_one) h_exp d
      _ = Real.exp (-((d : ℝ) * p₀)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hμ_good : 1 - Real.exp (-((d : ℝ) * p₀)) ≤ μ.real E_good := by
    have h_compl_good : μ.real E_good = 1 - μ.real E_goodᶜ := by
      rw [Measure.real_def, ← compl_compl E_good,
        measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ,
        ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ _) |>.trans_eq measure_univ)
          ENNReal.one_ne_top, ENNReal.toReal_one, ← Measure.real_def, compl_compl]
    linarith [hμ_bad, hμ_bad_exp]
  have h_markov : c * μ.real E_good ≤ ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ := by
    simpa [E_good] using mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (f := fun ω ↦ ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖)
      (.of_forall fun ω ↦ norm_nonneg _) Integrable.of_finite c
  calc c * (1 - Real.exp (-((d : ℝ) * p₀)))
    _ ≤ c * μ.real E_good := mul_le_mul_of_nonneg_left hμ_good hc
    _ ≤ ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ := h_markov

private lemma iIndepFun_rademacher_top_matrix (d m : ℕ) (hd : 1 ≤ d) :
    let μ := Measure.pi (fun _ : Fin m ↦ Measure.pi fun _ : Fin d ↦ fairCoinMeasure)
    let X : Fin m → (Fin m → Fin d → Bool) → PiLp ⊤ (fun _ : Fin d ↦ ℝ) :=
      fun i ω ↦ WithLp.toLp ⊤ fun j ↦ rademacherVal (ω i j)
    IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i, MemLp (X i) 2 μ) ∧
      (∀ i, ∫ ω, X i ω ∂μ = 0) ∧ (∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ = 1) := by
  intro μ X
  let : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  let μ₀ : Measure (Fin d → Bool) := Measure.pi fun _ : Fin d ↦ fairCoinMeasure
  have h_prob : IsProbabilityMeasure μ := inferInstance
  have hind : iIndepFun X μ :=
    iIndepFun_pi (X := fun (_ : Fin m) (v : Fin d → Bool) ↦
      WithLp.toLp ⊤ fun j ↦ rademacherVal (v j))
      fun _ ↦ (Measurable.of_discrete : Measurable _).aemeasurable
  have hmem : ∀ i, MemLp (X i) 2 μ := fun _ ↦ MemLp.of_discrete
  have hmean : ∀ i, ∫ ω, X i ω ∂μ = 0 := fun i ↦ by
    have hX_int : Integrable (X i) μ := ((hmem i).mono_exponent one_le_two).integrable le_rfl
    have hmap_i : Measure.map (fun ω : Fin m → Fin d → Bool ↦ ω i) μ = μ₀ :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ μ₀) i).map_eq
    refine PiLp.ext fun j ↦ ?_
    have hcoord : ∫ ω, X i ω j ∂μ = 0 := by
      have hm1 : Measurable (fun v : Fin d → Bool ↦ rademacherVal (v j)) := Measurable.of_discrete
      have h1 : ∫ ω, X i ω j ∂μ = ∫ v, rademacherVal (v j) ∂μ₀ := by
        rw [← hmap_i, integral_map (measurable_pi_apply i).aemeasurable hm1.aestronglyMeasurable]
      rw [h1, integral_rademacherVal_pi d j]
    simpa [PiLp.proj_apply] using
      ((PiLp.proj ⊤ (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) j).integral_comp_comm hX_int).symm.trans hcoord
  have hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ = 1 := fun i ↦ by
    let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hnorm_pt : ∀ ω : Fin m → Fin d → Bool, ‖X i ω‖ = 1 := fun ω ↦ by
      rw [PiLp.norm_eq_ciSup]
      refine le_antisymm (ciSup_le fun j ↦ by simp [X, Real.norm_eq_abs, abs_rademacherVal]) ?_
      have hle := le_ciSup (f := fun j : Fin d ↦ ‖(X i ω) j‖)
        (Set.Finite.bddAbove (Set.finite_range _)) ⟨0, hd⟩
      simp [X, Real.norm_eq_abs, abs_rademacherVal] at hle ⊢
    simp_rw [hnorm_pt, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one]
  exact ⟨h_prob, hind, hmem, hmean, hvar⟩

/-- Exponential-dimension lower bound for `p = ∞`: for every `m ≥ 1` and `d = 2 ^ m`,
independent Rademacher-coordinate vectors on `Fin m → Fin d → Bool` in
`PiLp ⊤ (fun _ : Fin d ↦ ℝ)` satisfy `∫ ω, ‖(m : ℝ)⁻¹ • ∑ i, X i ω‖ ∂μ ≥ 1 - Real.exp (-2) > 0`,
refuting any dimension-independent decay in `m`. -/
theorem exists_rademacher_lpSampleMean_top_exp_dim_ge (d m : ℕ) (hm : 1 ≤ m) (hd : d = 2 ^ m) :
    ∃ (μ : Measure (Fin m → Fin d → Bool))
      (X : Fin m → (Fin m → Fin d → Bool) → PiLp ⊤ (fun _ : Fin d ↦ ℝ)),
      Nontrivial (Fin m → Fin d → Bool) ∧ IsProbabilityMeasure μ ∧ iIndepFun X μ ∧
      (∀ i, MemLp (X i) 2 μ) ∧ (∀ i, ∫ ω, X i ω ∂μ = 0) ∧
      (∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ = 1) ∧
      1 - Real.exp (-2 : ℝ) ≤ ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ ∧
      0 < 1 - Real.exp (-2 : ℝ) := by
  let : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  have hd_pos : 1 ≤ d := hd ▸ Nat.one_le_pow m 2 two_pos
  let μ_c : Measure (Fin m → Bool) := Measure.pi fun _ : Fin m ↦ fairCoinMeasure
  let v_t : Fin m → Bool := fun _ ↦ true
  let v_f : Fin m → Bool := fun _ ↦ false
  have hvf_ne : v_t ≠ v_f := fun h ↦ by simpa [v_t, v_f] using congr_fun h ⟨0, hm⟩
  let A : Set (Fin m → Bool) :=
    {v | (1 : ℝ) ≤ |(m : ℝ)⁻¹ * ∑ i : Fin m, rademacherVal (v i)|}
  have hsub : {v_t, v_f} ⊆ A := by
    intro v hv
    simp only [A, Set.mem_ofPred_eq]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rcases hv with rfl | rfl
    · simp [v_t, rademacherVal, inv_mul_cancel₀ hm_pos.ne']
    · simp [v_f, rademacherVal, abs_neg, inv_mul_cancel₀ hm_pos.ne']
  have hp₀_le : 2 * (1 / 2 : ℝ) ^ m ≤ μ_c.real A := by
    have h_two : μ_c.real {v_t, v_f} = 2 * (1 / 2 : ℝ) ^ m := by
      have hset : ({v_t, v_f} : Set (Fin m → Bool)) = {v_t} ∪ {v_f} := by
        ext x; simp [or_comm]
      rw [hset, Measure.real_def,
        measure_union (Set.disjoint_singleton.mpr hvf_ne) (MeasurableSet.singleton _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ← Measure.real_def, ← Measure.real_def, pi_fairCoinMeasure_singleton v_t,
        pi_fairCoinMeasure_singleton v_f]
      ring
    exact h_two ▸ measureReal_mono hsub (measure_ne_top _ _)
  have hd_p0 : (d : ℝ) * (2 * (1 / 2 : ℝ) ^ m) = 2 := by
    rw [hd, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h2]
  let μ := Measure.pi (fun _ : Fin m ↦ Measure.pi fun _ : Fin d ↦ fairCoinMeasure)
  let X : Fin m → (Fin m → Fin d → Bool) → PiLp ⊤ (fun _ : Fin d ↦ ℝ) :=
    fun i ω ↦ WithLp.toLp ⊤ fun j ↦ rademacherVal (ω i j)
  have hnt : Nontrivial (Fin m → Fin d → Bool) :=
    ⟨⟨fun _ _ ↦ true, fun _ _ ↦ false, fun h ↦ by
      simpa using congr_fun (congr_fun h ⟨0, hm⟩) ⟨0, hd_pos⟩⟩⟩
  have ⟨h_prob, hind, hmem, hmean, hvar⟩ := iIndepFun_rademacher_top_matrix d m hd_pos
  have h_lower := top_coord_threshold_integral_ge m d hm zero_le_one (2 * (1 / 2 : ℝ) ^ m) hp₀_le
  rw [one_mul, hd_p0] at h_lower
  have hpos : (0 : ℝ) < 1 - Real.exp (-2 : ℝ) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
  exact ⟨μ, X, hnt, h_prob, hind, hmem, hmean, hvar, h_lower, hpos⟩

/-- High-dimensional logarithmic `L^∞` sharpness lower bound: when `d ≥ 2 ^ 16` and `m = 2 * n`
is even with `8 * log d ≤ m ≤ sqrt d - 1`, independent Rademacher-coordinate vectors in
`PiLp ⊤ (fun _ : Fin d ↦ ℝ)` satisfy
`∫ ω, ‖(m : ℝ)⁻¹ • ∑ i, X i ω‖ ∂μ ≥ ((1 - Real.exp (-1)) / 4) * Real.sqrt (Real.log (2 * d) / m)`,
matching the `O(Real.sqrt (Real.log (2 * d) / m))` upper bound up to a universal constant. -/
theorem exists_rademacher_lpSampleMean_top_log_lower (d n : ℕ) (hd : 2 ^ 16 ≤ d)
    (hm_lo : 8 * Real.log (d : ℝ) ≤ (2 * n : ℕ))
    (hm_hi : ((2 * n : ℕ) : ℝ) ≤ Real.sqrt (d : ℝ) - 1) :
    ∃ (μ : Measure (Fin (2 * n) → Fin d → Bool))
      (X : Fin (2 * n) → (Fin (2 * n) → Fin d → Bool) → PiLp ⊤ (fun _ : Fin d ↦ ℝ)),
      Nontrivial (Fin (2 * n) → Fin d → Bool) ∧ IsProbabilityMeasure μ ∧ iIndepFun X μ ∧
      (∀ i, MemLp (X i) 2 μ) ∧ (∀ i, ∫ ω, X i ω ∂μ = 0) ∧
      (∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ = 1) ∧
      ((1 - Real.exp (-1 : ℝ)) / 4) * Real.sqrt (Real.log (2 * (d : ℝ)) / ((2 * n : ℕ) : ℝ)) ≤
        ∫ ω, ‖((2 * n : ℕ) : ℝ)⁻¹ • ∑ i : Fin (2 * n), X i ω‖ ∂μ := by
  have hd_pos : 1 ≤ d := le_trans (by norm_num) hd
  have hd_ge_81 : (81 : ℝ) < (d : ℝ) := by
    have : (81 : ℝ) < ((2 ^ 16 : ℕ) : ℝ) := by norm_num
    exact lt_of_lt_of_le this (by exact_mod_cast hd)
  have hexp4_lt_d : Real.exp 4 < (d : ℝ) := by
    have h34 : Real.exp 4 < (81 : ℝ) := by
      have : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc (Real.exp 1) ^ 4 < (3 : ℝ) ^ 4 :=
            pow_lt_pow_left₀ exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
        _ = 81 := by norm_num
    exact h34.trans hd_ge_81
  have hlogd_gt4 : 4 < Real.log (d : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos 4) hexp4_lt_d
    rwa [Real.log_exp] at this
  have hn_gt16 : 16 < (n : ℝ) := by
    have : 32 < (2 * n : ℝ) := by
      have hm_r : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; rfl
      linarith [hm_lo, hlogd_gt4]
    linarith
  have hn_pos : (0 : ℝ) < n := by linarith
  have hm_ge1 : 1 ≤ 2 * n := by
    have : (16 : ℕ) < n := by exact_mod_cast hn_gt16
    omega
  have h2n1_le_sqrt : 2 * (n : ℝ) + 1 ≤ Real.sqrt (d : ℝ) := by
    have hm_r : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; rfl
    linarith [hm_hi]
  let k : ℕ := Nat.floor (Real.sqrt ((n : ℝ) * Real.log (d : ℝ) / 4))
  have hinside_gt4 : 4 < Real.sqrt ((n : ℝ) * Real.log (d : ℝ) / 4) := by
    have h_sq : (16 : ℝ) < (n : ℝ) * Real.log (d : ℝ) / 4 := by nlinarith
    have h_s : Real.sqrt (4 ^ 2) < Real.sqrt ((n : ℝ) * Real.log (d : ℝ) / 4) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num; exact h_sq)
    rwa [Real.sqrt_sq (by norm_num)] at h_s
  have hk_gt_half : (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (d : ℝ) / 4) < (k : ℝ) := by
    have h1 : Real.sqrt ((n : ℝ) * Real.log (d : ℝ) / 4) - 1 < (k : ℝ) := by
      dsimp only [k]; exact Nat.sub_one_lt_floor _
    linarith
  have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (d : ℝ) / 4) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have hk_sq_le : (k : ℝ) ^ 2 ≤ (n : ℝ) * Real.log (d : ℝ) / 4 := by
    have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have h_prod := mul_self_le_mul_self hk_nn hk_le_sqrt
    rw [Real.mul_self_sqrt (by positivity)] at h_prod
    linarith
  have h2k_le_half_n : 2 * k ≤ n / 2 := by
    have hlogd_le_n4 : Real.log (d : ℝ) ≤ (n : ℝ) / 4 := by
      have hm_r : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; rfl
      linarith [hm_lo]
    have hk_le_n4 : (k : ℝ) ≤ (n : ℝ) / 4 := by
      have hsq : (n : ℝ) * Real.log (d : ℝ) / 4 ≤ ((n : ℝ) / 4) ^ 2 := by
        nlinarith [hn_pos]
      calc (k : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (d : ℝ) / 4) := hk_le_sqrt
        _ ≤ Real.sqrt (((n : ℝ) / 4) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (n : ℝ) / 4 := Real.sqrt_sq (by positivity)
    have h4k : (4 * k : ℝ) ≤ (n : ℝ) := by linarith
    have h4k_nat : 4 * k ≤ n := by exact_mod_cast h4k
    omega
  let p₀ : ℝ := (1 / 2 : ℝ) ^ (2 * n) * ((2 * n).choose (n + k) : ℝ)
  have hp₀_ge : 1 / ((2 * (n : ℝ) + 1) * Real.sqrt (d : ℝ)) ≤ p₀ := by
    have hexp_k : 1 / Real.sqrt (d : ℝ) ≤ Real.exp (-2 * ((k : ℝ) ^ 2 / (n : ℝ))) := by
      have hdiv : (k : ℝ) ^ 2 / (n : ℝ) ≤ Real.log (d : ℝ) / 4 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
      have harg : -(1 / 2 : ℝ) * Real.log (d : ℝ) ≤ -2 * ((k : ℝ) ^ 2 / (n : ℝ)) := by linarith
      calc 1 / Real.sqrt (d : ℝ)
        _ = ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by rw [one_div, Real.sqrt_eq_rpow]
        _ = Real.exp (-(1 / 2 : ℝ) * Real.log (d : ℝ)) := by
            rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_neg]; ring_nf
        _ ≤ Real.exp (-2 * ((k : ℝ) ^ 2 / (n : ℝ))) := Real.exp_le_exp.mpr harg
    calc 1 / ((2 * (n : ℝ) + 1) * Real.sqrt (d : ℝ))
      _ = (2 * (n : ℝ) + 1)⁻¹ * (1 / Real.sqrt (d : ℝ)) := by
          have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
          have h2 : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp [h1, h2]
      _ ≤ ((1 / 2 : ℝ) ^ (2 * n) * ((2 * n).choose n : ℝ)) *
            Real.exp (-2 * ((k : ℝ) ^ 2 / (n : ℝ))) :=
          mul_le_mul (choose_central_ge n) hexp_k (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) ^ (2 * n) * (((2 * n).choose n : ℝ) *
            Real.exp (-2 * ((k : ℝ) ^ 2 / (n : ℝ)))) := by ring
      _ ≤ p₀ := mul_le_mul_of_nonneg_left (choose_add_ge_exp h2k_le_half_n) (by positivity)
  let : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  let μ_c : Measure (Fin (2 * n) → Bool) := Measure.pi fun _ : Fin (2 * n) ↦ fairCoinMeasure
  let A : Set (Fin (2 * n) → Bool) :=
    {v | (k : ℝ) / (n : ℝ) ≤ |((2 * n : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 * n), rademacherVal (v i)|}
  have hp₀_le_meas : p₀ ≤ μ_c.real A := by
    let S : Set (Fin (2 * n) → Bool) :=
      {v | Finset.card (Finset.univ.filter fun i : Fin (2 * n) ↦ v i = true) = n + k}
    have hS_sub : S ⊆ A := by
      intro v hv
      simp only [S, Set.mem_ofPred_eq] at hv
      simp only [A, Set.mem_ofPred_eq]
      rw [rademacher_sum_eq_two_mul_card_sub v, hv, Nat.cast_add]
      have h_eq : ((2 * n : ℕ) : ℝ)⁻¹ * (2 * ((n : ℝ) + (k : ℝ)) - ((2 * n : ℕ) : ℝ)) =
          (k : ℝ) / (n : ℝ) := by
        push_cast; field_simp [hn_pos.ne']; ring
      rw [h_eq, abs_of_nonneg (by positivity)]
    have h_prob_S : μ_c.real S = p₀ := rademacher_bin_prob_choose n k
    exact h_prob_S ▸ measureReal_mono hS_sub (measure_ne_top _ _)
  have hd_p0_ge1 : 1 ≤ (d : ℝ) * p₀ := by
    have hsq : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    calc (1 : ℝ) ≤ Real.sqrt (d : ℝ) / (2 * (n : ℝ) + 1) := by
          rw [one_le_div (by positivity)]; exact h2n1_le_sqrt
      _ = (d : ℝ) * (1 / ((2 * (n : ℝ) + 1) * Real.sqrt (d : ℝ))) := by
          conv_rhs => lhs; rw [← Real.mul_self_sqrt (Nat.cast_nonneg d)]
          field_simp [hsq, h2n1]
      _ ≤ (d : ℝ) * p₀ := mul_le_mul_of_nonneg_left hp₀_ge (by positivity)
  let μ := Measure.pi (fun _ : Fin (2 * n) ↦ Measure.pi fun _ : Fin d ↦ fairCoinMeasure)
  let X : Fin (2 * n) → (Fin (2 * n) → Fin d → Bool) → PiLp ⊤ (fun _ : Fin d ↦ ℝ) :=
    fun i ω ↦ WithLp.toLp ⊤ fun j ↦ rademacherVal (ω i j)
  have hnt : Nontrivial (Fin (2 * n) → Fin d → Bool) :=
    ⟨⟨fun _ _ ↦ true, fun _ _ ↦ false, fun h ↦ by
      simpa using congr_fun (congr_fun h ⟨0, hm_ge1⟩) ⟨0, hd_pos⟩⟩⟩
  have ⟨h_prob, hind, hmem, hmean, hvar⟩ := iIndepFun_rademacher_top_matrix d (2 * n) hd_pos
  have h_lower := top_coord_threshold_integral_ge (2 * n) d hm_ge1 (by positivity) p₀ hp₀_le_meas
  have hexp_ge : 1 - Real.exp (-1 : ℝ) ≤ 1 - Real.exp (-((d : ℝ) * p₀)) := by
    linarith [Real.exp_le_exp.mpr (by linarith : -((d : ℝ) * p₀) ≤ -1)]
  have hk_lower : ((1 - Real.exp (-1 : ℝ)) / 4) *
      Real.sqrt (Real.log (2 * (d : ℝ)) / ((2 * n : ℕ) : ℝ)) ≤
      ((k : ℝ) / (n : ℝ)) * (1 - Real.exp (-1 : ℝ)) := by
    have hlog2d : Real.log (2 * (d : ℝ)) ≤ 2 * Real.log (d : ℝ) := by
      have hd2 : 2 * (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith [hd_ge_81]
      calc Real.log (2 * (d : ℝ)) ≤ Real.log ((d : ℝ) ^ 2) := Real.log_le_log (by positivity) hd2
        _ = 2 * Real.log (d : ℝ) := by rw [Real.log_pow]; norm_num
    have hsqrt_le : Real.sqrt (Real.log (2 * (d : ℝ)) / ((2 * n : ℕ) : ℝ)) ≤
        Real.sqrt (Real.log (d : ℝ) / (n : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      have hm_r : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; rfl
      rw [hm_r, div_le_div_iff₀ (by positivity) hn_pos]
      nlinarith [hlog2d]
    have hsqrt_kn : (1 / 4 : ℝ) * Real.sqrt (Real.log (d : ℝ) / (n : ℝ)) ≤ (k : ℝ) / (n : ℝ) := by
      have h_eq : Real.sqrt ((n : ℝ) * Real.log (d : ℝ) / 4) / (n : ℝ) =
          (1 / 2 : ℝ) * Real.sqrt (Real.log (d : ℝ) / (n : ℝ)) := by
        rw [show (n : ℝ) * Real.log (d : ℝ) / 4 =
            ((n : ℝ) ^ 2 / 4) * (Real.log (d : ℝ) / (n : ℝ)) by field_simp [hn_pos.ne'],
          Real.sqrt_mul (by positivity),
          show (n : ℝ) ^ 2 / 4 = ((n : ℝ) / 2) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
        field_simp [hn_pos.ne']
      calc (1 / 4 : ℝ) * Real.sqrt (Real.log (d : ℝ) / (n : ℝ))
        _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.sqrt (Real.log (d : ℝ) / (n : ℝ))) := by ring
        _ = ((1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (d : ℝ) / 4)) / (n : ℝ) := by
            rw [← h_eq]; ring
        _ ≤ (k : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hk_gt_half.le hn_pos.le
    have h1e_pos : 0 ≤ 1 - Real.exp (-1 : ℝ) := by
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
    calc ((1 - Real.exp (-1 : ℝ)) / 4) *
          Real.sqrt (Real.log (2 * (d : ℝ)) / ((2 * n : ℕ) : ℝ))
      _ = ((1 / 4 : ℝ) * Real.sqrt (Real.log (2 * (d : ℝ)) / ((2 * n : ℕ) : ℝ))) *
            (1 - Real.exp (-1 : ℝ)) := by ring
      _ ≤ ((1 / 4 : ℝ) * Real.sqrt (Real.log (d : ℝ) / (n : ℝ))) * (1 - Real.exp (-1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) h1e_pos
      _ ≤ ((k : ℝ) / (n : ℝ)) * (1 - Real.exp (-1 : ℝ)) :=
          mul_le_mul_of_nonneg_right hsqrt_kn h1e_pos
  have hfinal : ((k : ℝ) / (n : ℝ)) * (1 - Real.exp (-1 : ℝ)) ≤
      ∫ ω, ‖((2 * n : ℕ) : ℝ)⁻¹ • ∑ i : Fin (2 * n), X i ω‖ ∂μ := by
    calc ((k : ℝ) / (n : ℝ)) * (1 - Real.exp (-1 : ℝ))
      _ ≤ ((k : ℝ) / (n : ℝ)) * (1 - Real.exp (-((d : ℝ) * p₀))) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      _ ≤ ∫ ω, ‖((2 * n : ℕ) : ℝ)⁻¹ • ∑ i : Fin (2 * n), X i ω‖ ∂μ := h_lower
  exact ⟨μ, X, hnt, h_prob, hind, hmem, hmean, hvar, hk_lower.trans hfinal⟩

/-- Exact two-by-two evaluation showing `C_∞ > 1` in `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)`: two i.i.d.
uniform random vectors on `{±1}^2` have zero mean and unit second moment, yet their sample mean
has expected `L^∞` norm equal to `3 / 4 > 1 / Real.sqrt 2`. -/
theorem exists_rademacher_lpSampleMean_top_two_by_two_eq :
    ∃ (μ : Measure (Fin 2 → Fin 2 → Bool))
      (X : Fin 2 → (Fin 2 → Fin 2 → Bool) → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)),
      Nontrivial (Fin 2 → Fin 2 → Bool) ∧ IsProbabilityMeasure μ ∧ iIndepFun X μ ∧
      (∀ i, MemLp (X i) 2 μ) ∧ (∀ i, ∫ ω, X i ω ∂μ = 0) ∧
      (∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ = 1) ∧
      ∫ ω, ‖(2 : ℝ)⁻¹ • ∑ i : Fin 2, X i ω‖ ∂μ = 3 / 4 ∧
      (1 : ℝ) / Real.sqrt 2 < ∫ ω, ‖(2 : ℝ)⁻¹ • ∑ i : Fin 2, X i ω‖ ∂μ := by
  let : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  let μ₀ : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ fairCoinMeasure
  let μ : Measure (Fin 2 → Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ μ₀
  let X : Fin 2 → (Fin 2 → Fin 2 → Bool) → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
    fun i ω ↦ WithLp.toLp ⊤ fun j ↦ rademacherVal (ω i j)
  have ⟨h_prob, hind, hmem, hmean, hvar⟩ := iIndepFun_rademacher_top_matrix 2 2 (by norm_num)
  have havg_eq : ∫ ω, ‖(2 : ℝ)⁻¹ • ∑ i : Fin 2, X i ω‖ ∂μ = 3 / 4 := by
    rw [integral_fintype Integrable.of_finite]
    have hpt : ∀ ω : Fin 2 → Fin 2 → Bool, μ.real {ω} = 1 / 16 := fun ω ↦ by
      rw [Measure.real_def, Measure.pi_singleton, Fin.prod_univ_two, ENNReal.toReal_mul,
        ← Measure.real_def, ← Measure.real_def,
        pi_fairCoinMeasure_singleton (ω 0), pi_fairCoinMeasure_singleton (ω 1)]
      norm_num
    simp_rw [hpt, smul_eq_mul]
    have h_norm_sum : ∀ ω : Fin 2 → Fin 2 → Bool,
        ‖(2 : ℝ)⁻¹ • ∑ i : Fin 2, X i ω‖ =
          (2 : ℝ)⁻¹ * max |rademacherVal (ω 0 0) + rademacherVal (ω 1 0)|
              |rademacherVal (ω 0 1) + rademacherVal (ω 1 1)| := fun ω ↦ by
      have hsup : (⨆ j : Fin 2, ‖(∑ i : Fin 2, X i ω) j‖) =
          max ‖(∑ i : Fin 2, X i ω) 0‖ ‖(∑ i : Fin 2, X i ω) 1‖ := by
        refine le_antisymm (ciSup_le fun j ↦ ?_) (max_le ?_ ?_)
        · fin_cases j <;> [exact le_max_left _ _; exact le_max_right _ _]
        · exact le_ciSup (f := fun j : Fin 2 ↦ ‖(∑ i : Fin 2, X i ω) j‖)
            (Set.Finite.bddAbove (Set.finite_range _)) 0
        · exact le_ciSup (f := fun j : Fin 2 ↦ ‖(∑ i : Fin 2, X i ω) j‖)
            (Set.Finite.bddAbove (Set.finite_range _)) 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
        PiLp.norm_eq_ciSup, hsup]
      simp only [Fin.sum_univ_two, PiLp.add_apply, X, Real.norm_eq_abs]
    simp_rw [h_norm_sum]
    let e : ((Bool × Bool) × (Bool × Bool)) ≃ (Fin 2 → Fin 2 → Bool) :=
      { toFun := fun q ↦ ![ ![q.1.1, q.1.2], ![q.2.1, q.2.2] ]
        invFun := fun ω ↦ ((ω 0 0, ω 0 1), (ω 1 0, ω 1 1))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ω ↦ by ext i j; fin_cases i <;> fin_cases j <;> rfl }
    rw [← Fintype.sum_equiv e
      (fun q : (Bool × Bool) × (Bool × Bool) ↦
        (1 / 16 : ℝ) * ((2 : ℝ)⁻¹ * max |rademacherVal q.1.1 + rademacherVal q.2.1|
          |rademacherVal q.1.2 + rademacherVal q.2.2|))
      (fun ω : Fin 2 → Fin 2 → Bool ↦
        (1 / 16 : ℝ) * ((2 : ℝ)⁻¹ * max |rademacherVal (ω 0 0) + rademacherVal (ω 1 0)|
          |rademacherVal (ω 0 1) + rademacherVal (ω 1 1)|))
      (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, rademacherVal]
    norm_num
  have hgt : (1 : ℝ) / Real.sqrt 2 < 3 / 4 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr two_pos),
      ← Real.sqrt_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (Real.sqrt_nonneg 2))]
    have hsq : (1 : ℝ) ^ 2 < ((3 / 4 : ℝ) * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
    simpa only [one_pow] using Real.lt_sqrt_of_sq_lt hsq
  refine ⟨μ, X, inferInstance, h_prob, hind, hmem, hmean, hvar, havg_eq, ?_⟩
  rw [havg_eq]
  exact hgt

end HighDimSharpness

end PaperLib.ProbabilityTheory

end
