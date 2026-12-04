module

public import PaperLib.Probability.Combinatorics.Birthday.Occupancy
public import PaperLib.Probability.Concentration.BoundedDifferences
public import Mathlib.Probability.UniformOn

import PaperLib.Probability.Combinatorics.Birthday.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Exponential Balls-into-Bins Occupancy Tails and Distinct-Image MGF

This module develops exponential tail bounds, Stirling–binomial union bounds, coupon-collector
surjectivity bounds, and McDiarmid sub-Gaussian concentration and exponential moments for the
distinct occupancy count `distinctCount` (the number of nonempty bins when placing `|ι|` balls
independently and uniformly at random into `|κ|` bins).

Whereas `PaperLib.Probability.Combinatorics.Birthday.Occupancy` establishes variance bounds
(`≤ |κ| / 4`) and polynomial Chebyshev tails, this module establishes exponential occupancy
concentration via two complementary mechanisms:

1. **Subset-containment binomial union bounds**: upper-bounding
   `ℙ(distinctCount w ≤ s) ≤ C(|κ|, s) * (s / |κ|) ^ |ι|`, together with Stirling's inequality
   `C(n, s) ≤ (e * n / s) ^ s`, yielding:
   - the half-sample exponential tail `ℙ(distinctCount ≤ |ι| / 2) ≤ exp (-|ι| / 2)` when
     `|ι| ≤ (4 / 15) * |κ|`,
   - the `k / 3` tail `ℙ(distinctCount ≤ k / 3) ≤ exp (-k / 3)` whenever `k ≤ |ι|` and
     `k ≤ |κ|`, and
   - the coupon-collector bound `ℙ(Function.Surjective w) ≥ 1 - δ` whenever
     `|ι| ≥ |κ| * log (|κ| / δ)`.
2. **McDiarmid bounded-differences concentration and exponential moments**: proving
   `HasBoundedDifferences (fun w ↦ (distinctCount w : ℝ)) (fun _ ↦ 1)` to obtain the
   ball-count variance bound `Var(distinctCount) ≤ |ι| / 4`, the sub-Gaussian deviation tail
   `ℙ(|distinctCount - 𝔼[distinctCount]| ≥ ε) ≤ 2 * exp (-2 * ε ^ 2 / |ι|)`, and the exponential
   occupancy moment bound `𝔼[2 ^ (-distinctCount)] ≤ 2 ^ (-|ι| / 2)` for `|ι| ≤ |κ|`.

## Main declarations

- `PaperLib.ProbabilityTheory.uniformOn_image_subset_real`: exact probability that a uniform sample
  map `ι → κ` lands inside a fixed subset `S : Finset κ`.
- `PaperLib.ProbabilityTheory.uniformOn_distinctCount_le_real`: binomial subset union bound for
  `distinctCount ≤ s`.
- `PaperLib.ProbabilityTheory.nat_choose_le_exp_div_pow`: Stirling-type upper bound
  `n.choose s ≤ (exp 1 * n / s) ^ s`.
- `PaperLib.ProbabilityTheory.uniformOn_distinctCount_le_half_le_exp`,
  `PaperLib.ProbabilityTheory.uniformOn_distinctCount_lt_half_le_exp`: exponential lower-tail
  bounds on `distinctCount` when `|ι| ≤ (4 / 15) * |κ|`.
- `PaperLib.ProbabilityTheory.uniformOn_distinctCount_le_third_le_exp`,
  `PaperLib.ProbabilityTheory.uniformOn_distinctCount_lt_third_le_exp`: exponential lower-tail
  bounds at threshold `k / 3` for `k ≤ |ι|` and `k ≤ |κ|`.
- `PaperLib.ProbabilityTheory.uniformOn_not_surjective_le_mul_exp`,
  `PaperLib.ProbabilityTheory.one_sub_le_uniformOn_surjective_of_log_le`,
  `PaperLib.ProbabilityTheory.one_sub_le_uniformOn_distinctCount_eq_of_log_le`: coupon-collector
  empty-bin and full-coverage bounds.
- `PaperLib.ProbabilityTheory.hasBoundedDifferences_distinctCount`,
  `PaperLib.ProbabilityTheory.variance_distinctCount_uniformOn_le_card_domain_div_four`,
  `PaperLib.ProbabilityTheory.uniformOn_distinctCount_sub_mean_ge_le_exp`,
  `PaperLib.ProbabilityTheory.integral_two_pow_neg_distinctCount_uniformOn_le`: McDiarmid variance,
  exponential deviation tail, and `2 ^ (-distinctCount)` moment bound.
- `PaperLib.ProbabilityTheory.distinctCount_le_half_le_exp_of_iIndepFun`,
  `PaperLib.ProbabilityTheory.distinctCount_lt_half_le_exp_of_iIndepFun`,
  `PaperLib.ProbabilityTheory.distinctCount_le_third_le_exp_of_iIndepFun`,
  `PaperLib.ProbabilityTheory.distinctCount_lt_third_le_exp_of_iIndepFun`,
  `PaperLib.ProbabilityTheory.one_sub_le_surjective_of_log_le_of_iIndepFun`,
  `PaperLib.ProbabilityTheory.integral_two_pow_neg_distinctCount_of_iIndepFun_le`: pushforward and
  i.i.d. uniform-coordinate transfer theorems for general probability spaces.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Subset-Containment and Binomial Union Bounds -/

section UnionBounds

private theorem uniformOn_univ_eq_pi {ι κ : Type*} [Fintype ι] [Finite κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] :
    uniformOn (Set.univ : Set (ι → κ)) =
      Measure.pi (fun _ : ι ↦ uniformOn (Set.univ : Set κ)) := by
  have hpi : (Set.univ : Set (ι → κ)) = Set.univ.pi (fun _ : ι ↦ (Set.univ : Set κ)) := by
    ext f
    simp
  rw [hpi, uniformOn_pi]

/-- Exact probability that a uniform random map `w : ι → κ` takes all its values inside a fixed
subset `S : Finset κ`: `ℙ(image w ⊆ S) = (|S| / |κ|) ^ |ι|`. -/
theorem uniformOn_image_subset_real {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] (S : Finset κ) :
    (uniformOn (Set.univ : Set (ι → κ))).real {w | Finset.univ.image w ⊆ S} =
      ((S.card : ℝ) / (Fintype.card κ : ℝ)) ^ Fintype.card ι := by
  have hset :
      {w : ι → κ | Finset.univ.image w ⊆ S} = Set.univ.pi (fun _ : ι ↦ (S : Set κ)) := by
    ext w
    simp [Finset.image_subset_iff]
  have hsingle :
      uniformOn (Set.univ : Set κ) (S : Set κ) =
        (S.card : ℝ≥0∞) / (Fintype.card κ : ℝ≥0∞) := by
    rw [uniformOn_univ, Measure.count_apply_finite _ S.finite_toSet]
    have hcard : S.finite_toSet.toFinset.card = S.card := by
      congr 1
      ext x
      simp
    rw [hcard]
  rw [Measure.real_def, hset, uniformOn_univ_eq_pi, Measure.pi_pi]
  simp only [hsingle, Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow,
    ENNReal.toReal_div, ENNReal.toReal_natCast]

/-- Binomial union bound on the lower tail of `distinctCount` under `uniformOn Set.univ`: for any
`s ≤ |κ|`, `ℙ(distinctCount w ≤ s) ≤ C(|κ|, s) * (s / |κ|) ^ |ι|`. -/
theorem uniformOn_distinctCount_le_real {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {s : ℕ} (hs : s ≤ Fintype.card κ) :
    (uniformOn (Set.univ : Set (ι → κ))).real {w | distinctCount w ≤ s} ≤
      ((Fintype.card κ).choose s : ℝ) * ((s : ℝ) / (Fintype.card κ : ℝ)) ^ Fintype.card ι := by
  set μ := uniformOn (Set.univ : Set (ι → κ))
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  set T : Finset (Finset κ) := (Finset.univ : Finset κ).powersetCard s
  have hsub :
      {w : ι → κ | distinctCount w ≤ s} ⊆ ⋃ S ∈ T, {w | Finset.univ.image w ⊆ S} := by
    intro w hw
    have hw' : (Finset.univ.image w).card ≤ s := by
      simpa only [Set.mem_ofPred_eq, distinctCount_def] using hw
    obtain ⟨S, himg, hScard⟩ := Finset.exists_superset_card_eq hw' hs
    refine Set.mem_iUnion₂.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, himg⟩
  have hunion :
      μ.real (⋃ S ∈ T, {w : ι → κ | Finset.univ.image w ⊆ S}) ≤
        ∑ S ∈ T, μ.real {w : ι → κ | Finset.univ.image w ⊆ S} :=
    measureReal_biUnion_finset_le T fun S ↦ {w : ι → κ | Finset.univ.image w ⊆ S}
  have hsum :
      ∑ S ∈ T, μ.real {w : ι → κ | Finset.univ.image w ⊆ S} =
        ((Fintype.card κ).choose s : ℝ) * ((s : ℝ) / (Fintype.card κ : ℝ)) ^ Fintype.card ι := by
    have hcongr :
        ∑ S ∈ T, μ.real {w : ι → κ | Finset.univ.image w ⊆ S} =
          ∑ _S ∈ T, ((s : ℝ) / (Fintype.card κ : ℝ)) ^ Fintype.card ι := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [uniformOn_image_subset_real S, (Finset.mem_powersetCard.mp hS).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ]
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans (hunion.trans_eq hsum)

/-- Stirling-type upper bound on binomial coefficients: for all `n s : ℕ`,
`(n.choose s : ℝ) ≤ (exp 1 * n / s) ^ s` (interpreted at `s = 0` via `x ^ 0 = 1`). -/
theorem nat_choose_le_exp_div_pow (n s : ℕ) :
    (n.choose s : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    have hfact_pos : (0 : ℝ) < (Nat.factorial s : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos s)
    have hdesc : n.choose s * Nat.factorial s ≤ n ^ s := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n s
    have hdescR : (n.choose s : ℝ) * (Nat.factorial s : ℝ) ≤ (n : ℝ) ^ s := by
      exact_mod_cast hdesc
    have hchoose : (n.choose s : ℝ) ≤ (n : ℝ) ^ s / (Nat.factorial s : ℝ) :=
      (le_div_iff₀ hfact_pos).mpr hdescR
    have hexp : (s : ℝ) ^ s / (Nat.factorial s : ℝ) ≤ (Real.exp 1) ^ s := by
      calc
        (s : ℝ) ^ s / (Nat.factorial s : ℝ) ≤ Real.exp (s : ℝ) :=
          Real.pow_div_factorial_le_exp (s : ℝ) hspos.le s
        _ = Real.exp ((s : ℕ) * (1 : ℝ)) := by rw [mul_one]
        _ = (Real.exp 1) ^ s := Real.exp_nat_mul 1 s
    calc
      (n.choose s : ℝ) ≤ (n : ℝ) ^ s / (Nat.factorial s : ℝ) := hchoose
      _ = ((n : ℝ) / (s : ℝ)) ^ s * ((s : ℝ) ^ s / (Nat.factorial s : ℝ)) := by
          rw [div_pow]
          field_simp [hspos.ne', hfact_pos.ne']
      _ ≤ ((n : ℝ) / (s : ℝ)) ^ s * (Real.exp 1) ^ s :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s := by
          rw [← mul_pow]
          congr 1
          ring

end UnionBounds

/-! ### Exponential Occupancy Tails and Coupon-Collector Bounds -/

section ExponentialTails

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq κ]
  [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- Exponential balls-into-bins lower tail for small ball counts: when `|ι| ≤ (4 / 15) * |κ|`,
`ℙ(distinctCount w ≤ |ι| / 2) ≤ exp (-|ι| / 2)` under `uniformOn Set.univ`. -/
theorem uniformOn_distinctCount_le_half_le_exp
    (hcard : (Fintype.card ι : ℝ) ≤ (4 / 15 : ℝ) * (Fintype.card κ : ℝ)) :
    (uniformOn (Set.univ : Set (ι → κ))).real
        {w | (distinctCount w : ℝ) ≤ (Fintype.card ι : ℝ) / 2} ≤
      Real.exp (-(Fintype.card ι : ℝ) / 2) := by
  set μ := uniformOn (Set.univ : Set (ι → κ))
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  set m : ℕ := Fintype.card ι
  set n : ℕ := Fintype.card κ
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · rcases Nat.eq_zero_or_pos m with hm0 | hm1
    · have hm0' : (Fintype.card ι : ℝ) = 0 := by
        change (m : ℝ) = 0
        rw [hm0, Nat.cast_zero]
      rw [hm0', neg_zero, zero_div, Real.exp_zero]
      exact measureReal_le_one
    · have hm_eq : m = 1 := by omega
      have hne : Nonempty ι := Fintype.card_pos_iff.mp hm1
      have hempty : {w : ι → κ | (distinctCount w : ℝ) ≤ (m : ℝ) / 2} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hd : (1 : ℝ) ≤ (distinctCount w : ℝ) := by
          exact_mod_cast (distinctCount_pos_iff w).mpr hne
        have hmR : (m : ℝ) / 2 = 1 / 2 := by rw [hm_eq]; norm_num
        linarith
      rw [show {w : ι → κ | (distinctCount w : ℝ) ≤ (Fintype.card ι : ℝ) / 2} = ∅ from hempty]
      simp only [measureReal_empty]
      exact (Real.exp_pos _).le
  · set s : ℕ := m / 2
    set r : ℕ := m % 2
    have hm_split : m = 2 * s + r := by
      have := Nat.div_add_mod m 2
      omega
    have hs_pos : 0 < s := by omega
    have hsR_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h2s_le_m : (2 * s : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (by omega : 2 * s ≤ m)
    have hsn_le : (s : ℝ) / (n : ℝ) ≤ 2 / 15 := by
      rw [div_le_iff₀ hnR_pos]
      have hcard' : (m : ℝ) ≤ (4 / 15 : ℝ) * (n : ℝ) := hcard
      linarith
    have hs_le_n : s ≤ n := by
      have hsn_lt1 : (s : ℝ) < (n : ℝ) := by
        have : (s : ℝ) ≤ (2 / 15 : ℝ) * (n : ℝ) := (div_le_iff₀ hnR_pos).mp hsn_le
        linarith
      exact_mod_cast hsn_lt1.le
    have hsub :
        {w : ι → κ | (distinctCount w : ℝ) ≤ (Fintype.card ι : ℝ) / 2} ⊆
          {w : ι → κ | distinctCount w ≤ s} := by
      intro w hw
      have hw' : 2 * (distinctCount w : ℝ) ≤ (m : ℝ) := by
        have : (distinctCount w : ℝ) ≤ (m : ℝ) / 2 := hw
        linarith
      have hwN : 2 * distinctCount w ≤ m := by exact_mod_cast hw'
      change distinctCount w ≤ s
      omega
    have hbin := (measureReal_mono hsub).trans (uniformOn_distinctCount_le_real (ι := ι) hs_le_n)
    have hpow_eq :
        (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s * ((s : ℝ) / (n : ℝ)) ^ m =
          (Real.exp 1 * ((s : ℝ) / (n : ℝ))) ^ s * ((s : ℝ) / (n : ℝ)) ^ r := by
      rw [hm_split, pow_add, two_mul, pow_add]
      have hcancel :
          (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s * (((s : ℝ) / (n : ℝ)) ^ s *
              ((s : ℝ) / (n : ℝ)) ^ s) =
            (Real.exp 1 * ((s : ℝ) / (n : ℝ))) ^ s := by
        rw [← mul_assoc, ← mul_pow]
        have h1 : (Real.exp 1 * (n : ℝ) / (s : ℝ)) * ((s : ℝ) / (n : ℝ)) = Real.exp 1 := by
          field_simp [hsR_pos.ne', hnR_pos.ne']
        rw [h1, ← mul_pow]
      rw [← mul_assoc, hcancel]
    have hbase1 : Real.exp 1 * ((s : ℝ) / (n : ℝ)) ≤ Real.exp (-1) := by
      have h1 : Real.exp 1 * ((s : ℝ) / (n : ℝ)) ≤ Real.exp 1 * (2 / 15 : ℝ) :=
        mul_le_mul_of_nonneg_left hsn_le (Real.exp_pos _).le
      have h2 : Real.exp 1 * (2 / 15 : ℝ) ≤ Real.exp (-1) := by
        nlinarith [Real.exp_one_lt_d9, Real.exp_neg_one_gt_d9]
      exact h1.trans h2
    have hfac1 : (Real.exp 1 * ((s : ℝ) / (n : ℝ))) ^ s ≤ Real.exp (-(s : ℝ)) := by
      calc
        (Real.exp 1 * ((s : ℝ) / (n : ℝ))) ^ s ≤ (Real.exp (-1)) ^ s :=
          pow_le_pow_left₀ (by positivity) hbase1 s
        _ = Real.exp ((s : ℕ) * (-1 : ℝ)) := (Real.exp_nat_mul (-1) s).symm
        _ = Real.exp (-(s : ℝ)) := by congr 1; ring
    have hbase2 : (s : ℝ) / (n : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have h1 : (2 / 15 : ℝ) ≤ Real.exp (-1) := by linarith [Real.exp_neg_one_gt_d9]
      have h2 : Real.exp (-1) ≤ Real.exp (-(1 / 2 : ℝ)) := Real.exp_le_exp.mpr (by norm_num)
      exact hsn_le.trans (h1.trans h2)
    have hfac2 : ((s : ℝ) / (n : ℝ)) ^ r ≤ Real.exp (-(r : ℝ) / 2) := by
      calc
        ((s : ℝ) / (n : ℝ)) ^ r ≤ (Real.exp (-(1 / 2 : ℝ))) ^ r :=
          pow_le_pow_left₀ (by positivity) hbase2 r
        _ = Real.exp ((r : ℕ) * (-(1 / 2 : ℝ))) := (Real.exp_nat_mul (-(1 / 2)) r).symm
        _ = Real.exp (-(r : ℝ) / 2) := by congr 1; ring
    have hcomb :
        (n.choose s : ℝ) * ((s : ℝ) / (n : ℝ)) ^ m ≤ Real.exp (-(m : ℝ) / 2) := by
      calc
        (n.choose s : ℝ) * ((s : ℝ) / (n : ℝ)) ^ m
            ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s * ((s : ℝ) / (n : ℝ)) ^ m :=
              mul_le_mul_of_nonneg_right (nat_choose_le_exp_div_pow n s) (by positivity)
        _ = (Real.exp 1 * ((s : ℝ) / (n : ℝ))) ^ s * ((s : ℝ) / (n : ℝ)) ^ r := hpow_eq
        _ ≤ Real.exp (-(s : ℝ)) * Real.exp (-(r : ℝ) / 2) :=
              mul_le_mul hfac1 hfac2 (by positivity) (Real.exp_pos _).le
        _ = Real.exp (-(s : ℝ) + -(r : ℝ) / 2) := (Real.exp_add _ _).symm
        _ = Real.exp (-(m : ℝ) / 2) := by
            congr 1
            have hmR : (m : ℝ) = 2 * (s : ℝ) + (r : ℝ) := by exact_mod_cast hm_split
            linarith
    exact hbin.trans hcomb

/-- Strict-threshold version of `uniformOn_distinctCount_le_half_le_exp`: when
`|ι| ≤ (4 / 15) * |κ|`, `ℙ(distinctCount w < |ι| / 2) ≤ exp (-|ι| / 2)`. -/
theorem uniformOn_distinctCount_lt_half_le_exp
    (hcard : (Fintype.card ι : ℝ) ≤ (4 / 15 : ℝ) * (Fintype.card κ : ℝ)) :
    (uniformOn (Set.univ : Set (ι → κ))).real
        {w | (distinctCount w : ℝ) < (Fintype.card ι : ℝ) / 2} ≤
      Real.exp (-(Fintype.card ι : ℝ) / 2) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (ι → κ))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hsub : {w : ι → κ | (distinctCount w : ℝ) < (Fintype.card ι : ℝ) / 2} ⊆
      {w | (distinctCount w : ℝ) ≤ (Fintype.card ι : ℝ) / 2} := by
    intro w hw
    rw [Set.mem_ofPred_eq] at hw ⊢
    exact hw.le
  exact (measureReal_mono hsub).trans (uniformOn_distinctCount_le_half_le_exp hcard)

/-- Exponential balls-into-bins lower tail at threshold `k / 3`: for any `k ≤ |ι|` and `k ≤ |κ|`,
`ℙ(distinctCount w ≤ k / 3) ≤ exp (-k / 3)` under `uniformOn Set.univ`. -/
theorem uniformOn_distinctCount_le_third_le_exp {k : ℕ}
    (hkm : k ≤ Fintype.card ι) (hkn : k ≤ Fintype.card κ) :
    (uniformOn (Set.univ : Set (ι → κ))).real {w | (distinctCount w : ℝ) ≤ (k : ℝ) / 3} ≤
      Real.exp (-(k : ℝ) / 3) := by
  set μ := uniformOn (Set.univ : Set (ι → κ))
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  set m : ℕ := Fintype.card ι
  set n : ℕ := Fintype.card κ
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp only [Nat.cast_zero, zero_div, neg_zero, Real.exp_zero]
      exact measureReal_le_one
    · have hne : Nonempty ι := Fintype.card_pos_iff.mp (lt_of_lt_of_le hk1 hkm)
      have hempty : {w : ι → κ | (distinctCount w : ℝ) ≤ (k : ℝ) / 3} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hd : (1 : ℝ) ≤ (distinctCount w : ℝ) := by
          exact_mod_cast (distinctCount_pos_iff w).mpr hne
        have hkR : (k : ℝ) ≤ 2 := by exact_mod_cast (by omega : k ≤ 2)
        linarith
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le
  · set s : ℕ := k / 3
    set r : ℕ := k % 3
    have hk_split : k = 3 * s + r := by
      have := Nat.div_add_mod k 3
      omega
    have hs_pos : 0 < s := by omega
    have hsR_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsn_le : (s : ℝ) / (n : ℝ) ≤ 1 / 3 := by
      rw [div_le_iff₀ hnR_pos]
      have hknR : (3 * s : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : 3 * s ≤ n)
      linarith
    have hs_le_n : s ≤ n := by omega
    have hsub :
        {w : ι → κ | (distinctCount w : ℝ) ≤ (k : ℝ) / 3} ⊆
          {w : ι → κ | distinctCount w ≤ s} := by
      intro w hw
      have hw' : 3 * (distinctCount w : ℝ) ≤ (k : ℝ) := by
        have : (distinctCount w : ℝ) ≤ (k : ℝ) / 3 := hw
        linarith
      have hwN : 3 * distinctCount w ≤ k := by exact_mod_cast hw'
      change distinctCount w ≤ s
      omega
    have hbin := (measureReal_mono hsub).trans (uniformOn_distinctCount_le_real (ι := ι) hs_le_n)
    have hsn_le1 : (s : ℝ) / (n : ℝ) ≤ 1 := by linarith
    have hpow_mono : ((s : ℝ) / (n : ℝ)) ^ m ≤ ((s : ℝ) / (n : ℝ)) ^ k :=
      pow_le_pow_of_le_one (by positivity) hsn_le1 hkm
    have hpow_eq :
        (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s * ((s : ℝ) / (n : ℝ)) ^ k =
          (Real.exp 1 * ((s : ℝ) / (n : ℝ)) ^ 2) ^ s * ((s : ℝ) / (n : ℝ)) ^ r := by
      have hk_split' : k = s + (2 * s + r) := by omega
      rw [hk_split', pow_add, pow_add, pow_mul]
      have hcancel :
          (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s * (((s : ℝ) / (n : ℝ)) ^ s) *
              (((s : ℝ) / (n : ℝ)) ^ 2) ^ s =
            (Real.exp 1 * ((s : ℝ) / (n : ℝ)) ^ 2) ^ s := by
        rw [← mul_pow]
        have h1 : (Real.exp 1 * (n : ℝ) / (s : ℝ)) * ((s : ℝ) / (n : ℝ)) = Real.exp 1 := by
          field_simp [hsR_pos.ne', hnR_pos.ne']
        rw [h1, ← mul_pow]
      calc
        (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s *
            (((s : ℝ) / (n : ℝ)) ^ s * ((((s : ℝ) / (n : ℝ)) ^ 2) ^ s *
              ((s : ℝ) / (n : ℝ)) ^ r))
            = ((Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s * ((s : ℝ) / (n : ℝ)) ^ s *
                (((s : ℝ) / (n : ℝ)) ^ 2) ^ s) * ((s : ℝ) / (n : ℝ)) ^ r := by ring
        _ = (Real.exp 1 * ((s : ℝ) / (n : ℝ)) ^ 2) ^ s * ((s : ℝ) / (n : ℝ)) ^ r := by
            rw [hcancel]
    have hsq_le : ((s : ℝ) / (n : ℝ)) ^ 2 ≤ 1 / 9 := by
      have h := pow_le_pow_left₀ (by positivity) hsn_le 2
      norm_num at h ⊢
      exact h
    have hbase1 : Real.exp 1 * ((s : ℝ) / (n : ℝ)) ^ 2 ≤ Real.exp (-1) := by
      have h1 : Real.exp 1 * ((s : ℝ) / (n : ℝ)) ^ 2 ≤ Real.exp 1 * (1 / 9 : ℝ) :=
        mul_le_mul_of_nonneg_left hsq_le (Real.exp_pos _).le
      have h2 : Real.exp 1 * (1 / 9 : ℝ) ≤ Real.exp (-1) := by
        nlinarith [Real.exp_one_lt_d9, Real.exp_neg_one_gt_d9]
      exact h1.trans h2
    have hfac1 : (Real.exp 1 * ((s : ℝ) / (n : ℝ)) ^ 2) ^ s ≤ Real.exp (-(s : ℝ)) := by
      calc
        (Real.exp 1 * ((s : ℝ) / (n : ℝ)) ^ 2) ^ s ≤ (Real.exp (-1)) ^ s :=
          pow_le_pow_left₀ (by positivity) hbase1 s
        _ = Real.exp ((s : ℕ) * (-1 : ℝ)) := (Real.exp_nat_mul (-1) s).symm
        _ = Real.exp (-(s : ℝ)) := by congr 1; ring
    have hbase2 : (s : ℝ) / (n : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
      have h1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by linarith [Real.exp_neg_one_gt_d9]
      have h2 : Real.exp (-1) ≤ Real.exp (-(1 / 3 : ℝ)) := Real.exp_le_exp.mpr (by norm_num)
      exact hsn_le.trans (h1.trans h2)
    have hfac2 : ((s : ℝ) / (n : ℝ)) ^ r ≤ Real.exp (-(r : ℝ) / 3) := by
      calc
        ((s : ℝ) / (n : ℝ)) ^ r ≤ (Real.exp (-(1 / 3 : ℝ))) ^ r :=
          pow_le_pow_left₀ (by positivity) hbase2 r
        _ = Real.exp ((r : ℕ) * (-(1 / 3 : ℝ))) := (Real.exp_nat_mul (-(1 / 3)) r).symm
        _ = Real.exp (-(r : ℝ) / 3) := by congr 1; ring
    have hcomb :
        (n.choose s : ℝ) * ((s : ℝ) / (n : ℝ)) ^ m ≤ Real.exp (-(k : ℝ) / 3) := by
      calc
        (n.choose s : ℝ) * ((s : ℝ) / (n : ℝ)) ^ m
            ≤ (n.choose s : ℝ) * ((s : ℝ) / (n : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_left hpow_mono (Nat.cast_nonneg _)
        _ ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s * ((s : ℝ) / (n : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_right (nat_choose_le_exp_div_pow n s) (by positivity)
        _ = (Real.exp 1 * ((s : ℝ) / (n : ℝ)) ^ 2) ^ s * ((s : ℝ) / (n : ℝ)) ^ r := hpow_eq
        _ ≤ Real.exp (-(s : ℝ)) * Real.exp (-(r : ℝ) / 3) :=
              mul_le_mul hfac1 hfac2 (by positivity) (Real.exp_pos _).le
        _ = Real.exp (-(s : ℝ) + -(r : ℝ) / 3) := (Real.exp_add _ _).symm
        _ = Real.exp (-(k : ℝ) / 3) := by
            congr 1
            have hkR : (k : ℝ) = 3 * (s : ℝ) + (r : ℝ) := by exact_mod_cast hk_split
            linarith
    exact hbin.trans hcomb

/-- Strict-threshold version of `uniformOn_distinctCount_le_third_le_exp`: for `k ≤ |ι|` and
`k ≤ |κ|`, `ℙ(distinctCount w < k / 3) ≤ exp (-k / 3)`. -/
theorem uniformOn_distinctCount_lt_third_le_exp {k : ℕ}
    (hkm : k ≤ Fintype.card ι) (hkn : k ≤ Fintype.card κ) :
    (uniformOn (Set.univ : Set (ι → κ))).real {w | (distinctCount w : ℝ) < (k : ℝ) / 3} ≤
      Real.exp (-(k : ℝ) / 3) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (ι → κ))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hsub : {w : ι → κ | (distinctCount w : ℝ) < (k : ℝ) / 3} ⊆
      {w | (distinctCount w : ℝ) ≤ (k : ℝ) / 3} := by
    intro w hw
    rw [Set.mem_ofPred_eq] at hw ⊢
    exact hw.le
  exact (measureReal_mono hsub).trans (uniformOn_distinctCount_le_third_le_exp hkm hkn)

omit [DecidableEq κ] in
/-- Empty-bin union bound for coupon-collector sampling:
`ℙ(¬ Function.Surjective w) ≤ |κ| * exp (-|ι| / |κ|)`. -/
theorem uniformOn_not_surjective_le_mul_exp :
    (uniformOn (Set.univ : Set (ι → κ))).real {w | ¬ Function.Surjective w} ≤
      (Fintype.card κ : ℝ) * Real.exp (-(Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) := by
  classical
  set μ := uniformOn (Set.univ : Set (ι → κ))
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  set m : ℕ := Fintype.card ι
  set n : ℕ := Fintype.card κ
  have hcov :
      {w : ι → κ | ¬ Function.Surjective w} = ⋃ j : κ, {w | j ∉ Finset.univ.image w} := by
    ext w
    simp [Function.Surjective]
  have hunion :
      μ.real (⋃ j : κ, {w : ι → κ | j ∉ Finset.univ.image w}) ≤
        ∑ j : κ, μ.real {w : ι → κ | j ∉ Finset.univ.image w} :=
    measureReal_iUnion_fintype_le fun j ↦ {w : ι → κ | j ∉ Finset.univ.image w}
  have hsum :
      ∑ j : κ, μ.real {w : ι → κ | j ∉ Finset.univ.image w} =
        (n : ℝ) * (1 - 1 / (n : ℝ)) ^ m := by
    have hcongr :
        ∑ j : κ, μ.real {w : ι → κ | j ∉ Finset.univ.image w} =
          ∑ _j : κ, (1 - 1 / (n : ℝ)) ^ m := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact uniformOn_not_mem_image_univ_real j
    rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hbase_nn : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hnR_pos]
    exact_mod_cast (Fintype.card_pos (α := κ))
  have hpow : (1 - 1 / (n : ℝ)) ^ m ≤ Real.exp (-(m : ℝ) / (n : ℝ)) := by
    calc
      (1 - 1 / (n : ℝ)) ^ m ≤ (Real.exp (-(1 / (n : ℝ)))) ^ m :=
        pow_le_pow_left₀ hbase_nn (by linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]) m
      _ = Real.exp ((m : ℕ) * (-(1 / (n : ℝ)))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (-(m : ℝ) / (n : ℝ)) := by congr 1; ring
  rw [hcov]
  exact hunion.trans (hsum.le.trans (mul_le_mul_of_nonneg_left hpow hnR_pos.le))

omit [DecidableEq κ] in
/-- Coupon-collector full-coverage bound: for any `δ > 0`, if `|κ| * log (|κ| / δ) ≤ |ι|`, then
`ℙ(Function.Surjective w) ≥ 1 - δ` under `uniformOn Set.univ`. -/
theorem one_sub_le_uniformOn_surjective_of_log_le {δ : ℝ} (hδ : 0 < δ)
    (hlog : (Fintype.card κ : ℝ) * Real.log ((Fintype.card κ : ℝ) / δ) ≤
      (Fintype.card ι : ℝ)) :
    1 - δ ≤ (uniformOn (Set.univ : Set (ι → κ))).real {w | Function.Surjective w} := by
  set μ := uniformOn (Set.univ : Set (ι → κ))
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  set m : ℕ := Fintype.card ι
  set n : ℕ := Fintype.card κ
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have harg : -(m : ℝ) / (n : ℝ) ≤ Real.log (δ / (n : ℝ)) := by
    have hdiv : Real.log ((n : ℝ) / δ) ≤ (m : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hnR_pos, mul_comm]
      exact hlog
    rw [Real.log_div hnR_pos.ne' hδ.ne'] at hdiv
    rw [Real.log_div hδ.ne' hnR_pos.ne', neg_div]
    linarith
  have hexp_le : (n : ℝ) * Real.exp (-(m : ℝ) / (n : ℝ)) ≤ δ := by
    calc
      (n : ℝ) * Real.exp (-(m : ℝ) / (n : ℝ)) ≤
          (n : ℝ) * Real.exp (Real.log (δ / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hnR_pos.le
      _ = (n : ℝ) * (δ / (n : ℝ)) := by
        rw [Real.exp_log (div_pos hδ hnR_pos)]
      _ = δ := mul_div_cancel₀ δ hnR_pos.ne'
  have hcompl :
      {w : ι → κ | Function.Surjective w} = {w : ι → κ | ¬ Function.Surjective w}ᶜ := by
    ext w
    simp
  rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  linarith [uniformOn_not_surjective_le_mul_exp (ι := ι) (κ := κ)]

/-- Equivalent `distinctCount = |κ|` coupon-collector bound: for `δ > 0`, if
`|κ| * log (|κ| / δ) ≤ |ι|`, then `ℙ(distinctCount w = |κ|) ≥ 1 - δ`. -/
theorem one_sub_le_uniformOn_distinctCount_eq_of_log_le {δ : ℝ} (hδ : 0 < δ)
    (hlog : (Fintype.card κ : ℝ) * Real.log ((Fintype.card κ : ℝ) / δ) ≤
      (Fintype.card ι : ℝ)) :
    1 - δ ≤ (uniformOn (Set.univ : Set (ι → κ))).real {w | distinctCount w = Fintype.card κ} := by
  have heq : {w : ι → κ | distinctCount w = Fintype.card κ} = {w | Function.Surjective w} := by
    ext w
    exact distinctCount_eq_card_codomain_iff w
  rw [heq]
  exact one_sub_le_uniformOn_surjective_of_log_le hδ hlog

end ExponentialTails

/-! ### McDiarmid Concentration and Exponential Occupancy Moment -/

section McDiarmidOccupancy

/-- Changing any single ball assignment changes `(distinctCount w : ℝ)` by at most `1`, so
`distinctCount` satisfies coordinatewise bounded differences with constants `fun _ ↦ 1`. -/
theorem hasBoundedDifferences_distinctCount {ι κ : Type*} [Fintype ι] [DecidableEq κ] :
    HasBoundedDifferences (fun w : ι → κ ↦ (distinctCount w : ℝ)) (fun _ : ι ↦ (1 : ℝ)) := by
  classical
  rw [hasBoundedDifferences_iff]
  intro i w w' hww'
  set S : Finset κ := (Finset.univ.erase i).image w
  have hw_eq : Finset.univ.image w = insert (w i) S := by
    calc
      Finset.univ.image w = (insert i (Finset.univ.erase i)).image w := by
        rw [Finset.insert_erase (Finset.mem_univ i)]
      _ = insert (w i) S := Finset.image_insert w i (Finset.univ.erase i)
  have hcongr : (Finset.univ.erase i).image w' = S :=
    Finset.image_congr fun j hj ↦ (hww' j (Finset.mem_erase.mp hj).1).symm
  have hw'_eq : Finset.univ.image w' = insert (w' i) S := by
    calc
      Finset.univ.image w' = (insert i (Finset.univ.erase i)).image w' := by
        rw [Finset.insert_erase (Finset.mem_univ i)]
      _ = insert (w' i) ((Finset.univ.erase i).image w') :=
        Finset.image_insert w' i (Finset.univ.erase i)
      _ = insert (w' i) S := by rw [hcongr]
  have hw_lo : S.card ≤ distinctCount w := by
    rw [distinctCount_def, hw_eq]
    exact Finset.card_le_card (Finset.subset_insert _ _)
  have hw_hi : distinctCount w ≤ S.card + 1 := by
    rw [distinctCount_def, hw_eq]
    exact Finset.card_insert_le _ _
  have hw'_lo : S.card ≤ distinctCount w' := by
    rw [distinctCount_def, hw'_eq]
    exact Finset.card_le_card (Finset.subset_insert _ _)
  have hw'_hi : distinctCount w' ≤ S.card + 1 := by
    rw [distinctCount_def, hw'_eq]
    exact Finset.card_insert_le _ _
  have hw_loR : (S.card : ℝ) ≤ (distinctCount w : ℝ) := by exact_mod_cast hw_lo
  have hw_hiR : (distinctCount w : ℝ) ≤ (S.card : ℝ) + 1 := by exact_mod_cast hw_hi
  have hw'_loR : (S.card : ℝ) ≤ (distinctCount w' : ℝ) := by exact_mod_cast hw'_lo
  have hw'_hiR : (distinctCount w' : ℝ) ≤ (S.card : ℝ) + 1 := by exact_mod_cast hw'_hi
  rw [abs_le]
  constructor <;> linarith

section McDiarmidVariance

variable {ι κ : Type*} [Fintype ι] [Finite κ] [Nonempty κ] [DecidableEq κ]
  [MeasurableSpace κ] [MeasurableSingletonClass κ]

omit [Nonempty κ] in
private theorem measurable_distinctCount_cast :
    Measurable (fun w : ι → κ ↦ (distinctCount w : ℝ)) :=
  fun s _ ↦ (Set.finite_univ.subset (Set.subset_univ (_ ⁻¹' s))).measurableSet

/-- Ball-count variance bound via Efron–Stein / bounded differences:
`Var(distinctCount) ≤ |ι| / 4`, complementing the bin-count bound `≤ |κ| / 4`. -/
theorem variance_distinctCount_uniformOn_le_card_domain_div_four :
    variance (fun w : ι → κ ↦ (distinctCount w : ℝ)) (uniformOn (Set.univ : Set (ι → κ))) ≤
      (Fintype.card ι : ℝ) / 4 := by
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set κ)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [uniformOn_univ_eq_pi]
  have h := (hasBoundedDifferences_distinctCount (ι := ι) (κ := κ)).variance_le
    (fun _ : ι ↦ uniformOn (Set.univ : Set κ)) measurable_distinctCount_cast
  simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  linarith

end McDiarmidVariance

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq κ]
  [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- McDiarmid sub-Gaussian tail bound for `distinctCount` around its exact mean under
`uniformOn Set.univ`: for all `ε ≥ 0`,
`ℙ(|distinctCount - 𝔼[distinctCount]| ≥ ε) ≤ 2 * exp (-2 * ε ^ 2 / |ι|)`. -/
theorem uniformOn_distinctCount_sub_mean_ge_le_exp {ε : ℝ} (hε : 0 ≤ ε) :
    (uniformOn (Set.univ : Set (ι → κ))).real
        {w | ε ≤ |(distinctCount w : ℝ) -
          (Fintype.card κ : ℝ) * (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι)|} ≤
      2 * Real.exp (-2 * ε ^ 2 / (Fintype.card ι : ℝ)) := by
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set κ)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hpi := uniformOn_univ_eq_pi (ι := ι) (κ := κ)
  have hmean :
      ∫ w : ι → κ, (distinctCount w : ℝ) ∂Measure.pi (fun _ : ι ↦ uniformOn (Set.univ : Set κ)) =
        (Fintype.card κ : ℝ) * (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι) := by
    rw [← hpi]
    exact integral_distinctCount_uniformOn
  have htail := (hasBoundedDifferences_distinctCount (ι := ι)
    (κ := κ)).measureReal_abs_sub_integral_ge_le
    (fun _ : ι ↦ uniformOn (Set.univ : Set κ)) measurable_distinctCount_cast hε
  rw [hmean] at htail
  simpa only [← hpi, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using htail

private theorem one_sub_exp_neg_one_mul_le_one_sub_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - Real.exp (-1)) * x ≤ 1 - Real.exp (-x) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (sub_nonneg.mpr hx1) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_neg, mul_one, zero_add, Real.exp_zero] at hconv
  linarith

/-- Exponential occupancy moment bound via McDiarmid's MGF inequality: whenever `|ι| ≤ |κ|`,
`𝔼[2 ^ (-distinctCount)] ≤ 2 ^ (-|ι| / 2)` under `uniformOn Set.univ`. -/
theorem integral_two_pow_neg_distinctCount_uniformOn_le
    (hcard : Fintype.card ι ≤ Fintype.card κ) :
    ∫ w : ι → κ, (2 : ℝ) ^ (-(distinctCount w : ℝ))
        ∂(uniformOn (Set.univ : Set (ι → κ))) ≤
      (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) := by
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set κ)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  set m : ℕ := Fintype.card ι
  set n : ℕ := Fintype.card κ
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpi := uniformOn_univ_eq_pi (ι := ι) (κ := κ)
  set I : ℝ := (n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ m)
  have hI_eq :
      ∫ w : ι → κ, (distinctCount w : ℝ) ∂Measure.pi (fun _ : ι ↦ uniformOn (Set.univ : Set κ)) =
        I := by
    rw [← hpi]
    exact integral_distinctCount_uniformOn
  have hmgf := (hasBoundedDifferences_distinctCount (ι := ι)
    (κ := κ)).integral_exp_mul_sub_integral_le
    (fun _ : ι ↦ uniformOn (Set.univ : Set κ)) measurable_distinctCount_cast (-Real.log 2)
  rw [hI_eq, ← hpi] at hmgf
  have hsplit :
      (fun w : ι → κ ↦ Real.exp (-Real.log 2 * ((distinctCount w : ℝ) - I))) =
        fun w ↦ Real.exp (Real.log 2 * I) * (2 : ℝ) ^ (-(distinctCount w : ℝ)) := by
    ext w
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add]
    congr 1
    ring
  rw [hsplit, integral_const_mul] at hmgf
  have hscaled :
      ∫ w : ι → κ, (2 : ℝ) ^ (-(distinctCount w : ℝ)) ∂(uniformOn (Set.univ : Set (ι → κ))) ≤
        Real.exp (-Real.log 2 * I + (Real.log 2) ^ 2 / 8 * (m : ℝ)) := by
    have hmul :
        Real.exp (Real.log 2 * I) *
            ∫ w : ι → κ, (2 : ℝ) ^ (-(distinctCount w : ℝ))
              ∂(uniformOn (Set.univ : Set (ι → κ))) ≤
          Real.exp ((-Real.log 2) ^ 2 / 8 * (m : ℝ)) := by
      simpa only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using hmgf
    have hdiv := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (-Real.log 2 * I)).le
    have hleft :
        Real.exp (-Real.log 2 * I) *
            (Real.exp (Real.log 2 * I) *
              ∫ w : ι → κ, (2 : ℝ) ^ (-(distinctCount w : ℝ))
                ∂(uniformOn (Set.univ : Set (ι → κ)))) =
          ∫ w : ι → κ, (2 : ℝ) ^ (-(distinctCount w : ℝ))
            ∂(uniformOn (Set.univ : Set (ι → κ))) := by
      rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    have hright :
        Real.exp (-Real.log 2 * I) * Real.exp ((-Real.log 2) ^ 2 / 8 * (m : ℝ)) =
          Real.exp (-Real.log 2 * I + (Real.log 2) ^ 2 / 8 * (m : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rwa [hleft, hright] at hdiv
  have hpow_le : (1 - 1 / (n : ℝ)) ^ m ≤ Real.exp (-(m : ℝ) / (n : ℝ)) := by
    have hbase_nn : 0 ≤ 1 - 1 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hnR_pos]
      exact_mod_cast (Fintype.card_pos (α := κ))
    calc
      (1 - 1 / (n : ℝ)) ^ m ≤ (Real.exp (-(1 / (n : ℝ)))) ^ m :=
        pow_le_pow_left₀ hbase_nn (by linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]) m
      _ = Real.exp ((m : ℕ) * (-(1 / (n : ℝ)))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (-(m : ℝ) / (n : ℝ)) := by congr 1; ring
  have hI_lower : (1 - Real.exp (-1)) * (m : ℝ) ≤ I := by
    have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
    have hmn0 : 0 ≤ (m : ℝ) / (n : ℝ) := by positivity
    have hmn1 : (m : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnR_pos).mpr hm_le_n
    have hconv := one_sub_exp_neg_one_mul_le_one_sub_exp hmn0 hmn1
    have hmul := mul_le_mul_of_nonneg_left hconv hnR_pos.le
    have h1 : (n : ℝ) * ((1 - Real.exp (-1)) * ((m : ℝ) / (n : ℝ))) =
        (1 - Real.exp (-1)) * (m : ℝ) := by
      field_simp [hnR_pos.ne']
    have h2 : (n : ℝ) * (1 - Real.exp (-((m : ℝ) / (n : ℝ)))) ≤ I :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (by simpa [neg_div] using hpow_le) 1) hnR_pos.le
    linarith
  have hconst : Real.log 2 / 8 + 1 / 2 ≤ 1 - Real.exp (-1) := by
    linarith [Real.exp_neg_one_lt_d9, Real.log_two_lt_d9]
  have hexp_arg : -Real.log 2 * I + (Real.log 2) ^ 2 / 8 * (m : ℝ) ≤
      Real.log 2 * (-(m : ℝ) / 2) := by
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h1 : Real.log 2 * ((1 - Real.exp (-1)) * (m : ℝ)) ≤ Real.log 2 * I :=
      mul_le_mul_of_nonneg_left hI_lower hlog2_nn
    have h2 : Real.log 2 * (Real.log 2 / 8 + 1 / 2) * (m : ℝ) ≤
        Real.log 2 * (1 - Real.exp (-1)) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconst hlog2_nn) (Nat.cast_nonneg m)
    linarith
  calc
    ∫ w : ι → κ, (2 : ℝ) ^ (-(distinctCount w : ℝ)) ∂(uniformOn (Set.univ : Set (ι → κ)))
        ≤ Real.exp (-Real.log 2 * I + (Real.log 2) ^ 2 / 8 * (m : ℝ)) := hscaled
    _ ≤ Real.exp (Real.log 2 * (-(m : ℝ) / 2)) := Real.exp_le_exp.mpr hexp_arg
    _ = (2 : ℝ) ^ (-(m : ℝ) / 2) := (Real.rpow_def_of_pos two_pos _).symm

end McDiarmidOccupancy

/-! ### Pushforward and i.i.d. Uniform-Coordinate Transfer -/

section Pushforward

private theorem measureReal_preimage_eq_uniformOn {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    [Finite ι] [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {J : ι → Ω → κ}
    (hmeas : AEMeasurable (fun ω l ↦ J l ω) P)
    (hmap : P.map (fun ω l ↦ J l ω) = uniformOn (Set.univ : Set (ι → κ)))
    (S : Set (ι → κ)) :
    P.real {ω | (fun l ↦ J l ω) ∈ S} = (uniformOn (Set.univ : Set (ι → κ))).real S := by
  have hpre : {ω : Ω | (fun l ↦ J l ω) ∈ S} = (fun ω l ↦ J l ω) ⁻¹' S := rfl
  rw [hpre, Measure.real_def,
    ← Measure.map_apply_of_aemeasurable hmeas (Set.toFinite S).measurableSet, hmap,
    ← Measure.real_def]

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [Fintype ι] [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- Transfer of the small-support balls-into-bins tail `ℙ(distinctCount ≤ |ι| / 2) ≤ exp (-|ι| / 2)`
to any i.i.d. uniform coordinate family `J : ι → Ω → κ` when `|ι| ≤ (4 / 15) * |κ|`. -/
theorem distinctCount_le_half_le_exp_of_iIndepFun [DecidableEq κ] {J : ι → Ω → κ}
    (hcard : (Fintype.card ι : ℝ) ≤ (4 / 15 : ℝ) * (Fintype.card κ : ℝ))
    (hmeas : ∀ l : ι, AEMeasurable (J l) P) (hind : iIndepFun J P)
    (hlaw : ∀ l : ι, P.map (J l) = uniformOn (Set.univ : Set κ)) :
    P.real {ω | (distinctCount (fun l ↦ J l ω) : ℝ) ≤ (Fintype.card ι : ℝ) / 2} ≤
      Real.exp (-(Fintype.card ι : ℝ) / 2) := by
  change P.real {ω | (fun l ↦ J l ω) ∈
      {w : ι → κ | (distinctCount w : ℝ) ≤ (Fintype.card ι : ℝ) / 2}} ≤ _
  rw [measureReal_preimage_eq_uniformOn (AEMeasurable.of_eval hmeas)
    (map_eq_uniformOn_univ_of_iIndepFun hmeas hind hlaw)
    {w : ι → κ | (distinctCount w : ℝ) ≤ (Fintype.card ι : ℝ) / 2}]
  exact uniformOn_distinctCount_le_half_le_exp hcard

/-- Strict-threshold i.i.d. transfer of the small-support balls-into-bins tail: when
`|ι| ≤ (4 / 15) * |κ|`, `ℙ(distinctCount < |ι| / 2) ≤ exp (-|ι| / 2)`. -/
theorem distinctCount_lt_half_le_exp_of_iIndepFun [DecidableEq κ] {J : ι → Ω → κ}
    (hcard : (Fintype.card ι : ℝ) ≤ (4 / 15 : ℝ) * (Fintype.card κ : ℝ))
    (hmeas : ∀ l : ι, AEMeasurable (J l) P) (hind : iIndepFun J P)
    (hlaw : ∀ l : ι, P.map (J l) = uniformOn (Set.univ : Set κ)) :
    P.real {ω | (distinctCount (fun l ↦ J l ω) : ℝ) < (Fintype.card ι : ℝ) / 2} ≤
      Real.exp (-(Fintype.card ι : ℝ) / 2) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hsub : {ω | (distinctCount (fun l ↦ J l ω) : ℝ) < (Fintype.card ι : ℝ) / 2} ⊆
      {ω | (distinctCount (fun l ↦ J l ω) : ℝ) ≤ (Fintype.card ι : ℝ) / 2} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    exact hω.le
  exact (measureReal_mono hsub).trans
    (distinctCount_le_half_le_exp_of_iIndepFun hcard hmeas hind hlaw)

/-- Transfer of the `k / 3` exponential occupancy tail `ℙ(distinctCount ≤ k / 3) ≤ exp (-k / 3)`
to any i.i.d. uniform coordinate family `J : ι → Ω → κ` when `k ≤ |ι|` and `k ≤ |κ|`. -/
theorem distinctCount_le_third_le_exp_of_iIndepFun [DecidableEq κ] {J : ι → Ω → κ} {k : ℕ}
    (hkm : k ≤ Fintype.card ι) (hkn : k ≤ Fintype.card κ)
    (hmeas : ∀ l : ι, AEMeasurable (J l) P) (hind : iIndepFun J P)
    (hlaw : ∀ l : ι, P.map (J l) = uniformOn (Set.univ : Set κ)) :
    P.real {ω | (distinctCount (fun l ↦ J l ω) : ℝ) ≤ (k : ℝ) / 3} ≤
      Real.exp (-(k : ℝ) / 3) := by
  change P.real {ω | (fun l ↦ J l ω) ∈ {w : ι → κ | (distinctCount w : ℝ) ≤ (k : ℝ) / 3}} ≤ _
  rw [measureReal_preimage_eq_uniformOn (AEMeasurable.of_eval hmeas)
    (map_eq_uniformOn_univ_of_iIndepFun hmeas hind hlaw)
    {w : ι → κ | (distinctCount w : ℝ) ≤ (k : ℝ) / 3}]
  exact uniformOn_distinctCount_le_third_le_exp hkm hkn

/-- Strict-threshold i.i.d. transfer of the `k / 3` exponential occupancy tail: when
`k ≤ |ι|` and `k ≤ |κ|`, `ℙ(distinctCount < k / 3) ≤ exp (-k / 3)`. -/
theorem distinctCount_lt_third_le_exp_of_iIndepFun [DecidableEq κ] {J : ι → Ω → κ} {k : ℕ}
    (hkm : k ≤ Fintype.card ι) (hkn : k ≤ Fintype.card κ)
    (hmeas : ∀ l : ι, AEMeasurable (J l) P) (hind : iIndepFun J P)
    (hlaw : ∀ l : ι, P.map (J l) = uniformOn (Set.univ : Set κ)) :
    P.real {ω | (distinctCount (fun l ↦ J l ω) : ℝ) < (k : ℝ) / 3} ≤
      Real.exp (-(k : ℝ) / 3) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hsub : {ω | (distinctCount (fun l ↦ J l ω) : ℝ) < (k : ℝ) / 3} ⊆
      {ω | (distinctCount (fun l ↦ J l ω) : ℝ) ≤ (k : ℝ) / 3} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    exact hω.le
  exact (measureReal_mono hsub).trans
    (distinctCount_le_third_le_exp_of_iIndepFun hkm hkn hmeas hind hlaw)

/-- Transfer of the coupon-collector full-coverage bound to any i.i.d. uniform coordinate family
`J : ι → Ω → κ`: for `δ > 0`, if `|κ| * log (|κ| / δ) ≤ |ι|`, then
`ℙ(Function.Surjective (fun l ↦ J l ω)) ≥ 1 - δ`. -/
theorem one_sub_le_surjective_of_log_le_of_iIndepFun {J : ι → Ω → κ} {δ : ℝ} (hδ : 0 < δ)
    (hlog : (Fintype.card κ : ℝ) * Real.log ((Fintype.card κ : ℝ) / δ) ≤
      (Fintype.card ι : ℝ))
    (hmeas : ∀ l : ι, AEMeasurable (J l) P) (hind : iIndepFun J P)
    (hlaw : ∀ l : ι, P.map (J l) = uniformOn (Set.univ : Set κ)) :
    1 - δ ≤ P.real {ω | Function.Surjective (fun l ↦ J l ω)} := by
  classical
  change _ ≤ P.real {ω | (fun l ↦ J l ω) ∈ {w : ι → κ | Function.Surjective w}}
  rw [measureReal_preimage_eq_uniformOn (AEMeasurable.of_eval hmeas)
    (map_eq_uniformOn_univ_of_iIndepFun hmeas hind hlaw)
    {w : ι → κ | Function.Surjective w}]
  exact one_sub_le_uniformOn_surjective_of_log_le hδ hlog

/-- Transfer of the exponential occupancy moment bound `𝔼[2 ^ (-distinctCount)] ≤ 2 ^ (-|ι| / 2)`
to any i.i.d. uniform coordinate family `J : ι → Ω → κ` when `|ι| ≤ |κ|`. -/
theorem integral_two_pow_neg_distinctCount_of_iIndepFun_le [DecidableEq κ] {J : ι → Ω → κ}
    (hcard : Fintype.card ι ≤ Fintype.card κ)
    (hmeas : ∀ l : ι, AEMeasurable (J l) P) (hind : iIndepFun J P)
    (hlaw : ∀ l : ι, P.map (J l) = uniformOn (Set.univ : Set κ)) :
    ∫ ω, (2 : ℝ) ^ (-(distinctCount (fun l ↦ J l ω) : ℝ)) ∂P ≤
      (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) := by
  have hg : AEStronglyMeasurable (fun w : ι → κ ↦ (2 : ℝ) ^ (-(distinctCount w : ℝ)))
      (P.map (fun ω l ↦ J l ω)) :=
    (show Measurable (fun w : ι → κ ↦ (2 : ℝ) ^ (-(distinctCount w : ℝ))) from
      fun s _ ↦ (Set.toFinite _).measurableSet).aestronglyMeasurable
  rw [← integral_map (AEMeasurable.of_eval hmeas) hg,
    map_eq_uniformOn_univ_of_iIndepFun hmeas hind hlaw]
  exact integral_two_pow_neg_distinctCount_uniformOn_le hcard

end Pushforward

/-! ### Nontrivial Witnesses and Hypothesis-Sharpness Counterexamples -/

section Witnesses

/-- Concrete positive witness on the nontrivial product `Fin 8 → Fin 32` (`8 ≤ 4 / 15 * 32`):
the exponential lower tail `ℙ(distinctCount ≤ 4) ≤ exp (-4)` and exponential moment bound
`𝔼[2 ^ (-distinctCount)] ≤ 2 ^ (-4)` both hold simultaneously. -/
private theorem witness_ballsBins_fin8_fin32 :
    (uniformOn (Set.univ : Set (Fin 8 → Fin 32))).real
        {w | (distinctCount w : ℝ) ≤ (Fintype.card (Fin 8) : ℝ) / 2} ≤ Real.exp (-4) ∧
      ∫ w : Fin 8 → Fin 32, (2 : ℝ) ^ (-(distinctCount w : ℝ))
          ∂(uniformOn (Set.univ : Set (Fin 8 → Fin 32))) ≤
        (2 : ℝ) ^ (-(4 : ℝ)) := by
  have h1 := uniformOn_distinctCount_le_half_le_exp (ι := Fin 8) (κ := Fin 32) (by norm_num)
  have h2 := integral_two_pow_neg_distinctCount_uniformOn_le (ι := Fin 8) (κ := Fin 32)
    (by decide)
  rw [show (-(Fintype.card (Fin 8) : ℝ) / 2 : ℝ) = -4 by rw [Fintype.card_fin]; norm_num] at h1
  rw [show (-(Fintype.card (Fin 8) : ℝ) / 2 : ℝ) = -(4 : ℝ) by rw [Fintype.card_fin]; norm_num]
    at h2
  exact ⟨h1, h2⟩

/-- Hypothesis-sharpness counterexample for `uniformOn_distinctCount_le_half_le_exp` when
`|ι| ≤ (4 / 15) * |κ|` is omitted: on `Fin 3 → Fin 2`, `exp (-3 / 2) < 1 / 4` while
`1 / 4 ≤ ℙ(distinctCount ≤ 3 / 2)`. -/
private theorem witness_not_distinctCount_le_half_of_gt :
    Real.exp (-(Fintype.card (Fin 3) : ℝ) / 2) < (1 / 4 : ℝ) ∧
      (1 / 4 : ℝ) ≤ (uniformOn (Set.univ : Set (Fin 3 → Fin 2))).real
        {w | (distinctCount w : ℝ) ≤ (Fintype.card (Fin 3) : ℝ) / 2} := by
  set μ := uniformOn (Set.univ : Set (Fin 3 → Fin 2))
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hsub : {w : Fin 3 → Fin 2 | ∀ i : Fin 3, w i = 0} ∪
        {w : Fin 3 → Fin 2 | ∀ i : Fin 3, w i = 1} ⊆
      {w : Fin 3 → Fin 2 | (distinctCount w : ℝ) ≤ (Fintype.card (Fin 3) : ℝ) / 2} := by
    intro w hw
    rcases hw with hw0 | hw1
    · have hw_eq : w = fun _ ↦ (0 : Fin 2) := funext hw0
      rw [Set.mem_ofPred_eq, hw_eq, distinctCount_const, Fintype.card_fin]
      norm_num
    · have hw_eq : w = fun _ ↦ (1 : Fin 2) := funext hw1
      rw [Set.mem_ofPred_eq, hw_eq, distinctCount_const, Fintype.card_fin]
      norm_num
  have hdisj :
      Disjoint {w : Fin 3 → Fin 2 | ∀ i : Fin 3, w i = 0}
        {w : Fin 3 → Fin 2 | ∀ i : Fin 3, w i = 1} := by
    rw [Set.disjoint_left]
    intro w h0 h1
    have h01 : (0 : Fin 2) = 1 := (h0 0).symm.trans (h1 0)
    exact Fin.zero_ne_one h01
  have hp0 : μ.real {w : Fin 3 → Fin 2 | ∀ i : Fin 3, w i = 0} = 1 / 8 := by
    have hs : {w : Fin 3 → Fin 2 | ∀ i : Fin 3, w i = 0} =
        {(fun _ : Fin 3 ↦ (0 : Fin 2))} := by
      ext w
      simp [funext_iff]
    rw [hs, Measure.real_def, uniformOn_univ, Measure.count_singleton',
      one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fun,
      Fintype.card_fin]
    · norm_num
    · exact MeasurableSet.singleton _
  have hp1 : μ.real {w : Fin 3 → Fin 2 | ∀ i : Fin 3, w i = 1} = 1 / 8 := by
    have hs : {w : Fin 3 → Fin 2 | ∀ i : Fin 3, w i = 1} =
        {(fun _ : Fin 3 ↦ (1 : Fin 2))} := by
      ext w
      simp [funext_iff]
    rw [hs, Measure.real_def, uniformOn_univ, Measure.count_singleton',
      one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fun,
      Fintype.card_fin]
    · norm_num
    · exact MeasurableSet.singleton _
  have hprob : (1 / 4 : ℝ) ≤
      μ.real {w : Fin 3 → Fin 2 | (distinctCount w : ℝ) ≤ (Fintype.card (Fin 3) : ℝ) / 2} := by
    calc
      (1 / 4 : ℝ) = μ.real {w : Fin 3 → Fin 2 | ∀ i : Fin 3, w i = 0} +
          μ.real {w : Fin 3 → Fin 2 | ∀ i : Fin 3, w i = 1} := by linarith
      _ = μ.real ({w : Fin 3 → Fin 2 | ∀ i : Fin 3, w i = 0} ∪
            {w : Fin 3 → Fin 2 | ∀ i : Fin 3, w i = 1}) :=
          (measureReal_union hdisj (Set.toFinite _).measurableSet).symm
      _ ≤ μ.real {w : Fin 3 → Fin 2 | (distinctCount w : ℝ) ≤ (Fintype.card (Fin 3) : ℝ) / 2} :=
          measureReal_mono hsub
  have hexp : Real.exp (-(Fintype.card (Fin 3) : ℝ) / 2) < 1 / 4 := by
    have he1 : Real.exp (-1) < 0.368 := lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
    have he2 : Real.exp (-(3 : ℝ) / 2) = Real.exp (-1) * Real.exp (-(1 / 2 : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hehalf : Real.exp (-(1 / 2 : ℝ)) < 2 / 3 := by
      have hsq : Real.sqrt (Real.exp (-1)) < 2 / 3 := by
        rw [Real.sqrt_lt' (by norm_num)]
        linarith
      have hrew : Real.sqrt (Real.exp (-1)) = Real.exp (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
        congr 1
        ring
      rwa [hrew] at hsq
    have hmul : Real.exp (-1) * Real.exp (-(1 / 2 : ℝ)) < 0.368 * (2 / 3) :=
      mul_lt_mul he1 hehalf.le (Real.exp_pos _) (by norm_num)
    rw [Fintype.card_fin]
    have hnum : (0.368 : ℝ) * (2 / 3) < 1 / 4 := by norm_num
    linarith
  exact ⟨hexp, hprob⟩

end Witnesses

end PaperLib.ProbabilityTheory

end
