module

public import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import PaperLib.Probability.Moments.Central
public import PaperLib.Probability.Distributions.NoncentralLimit
public import PaperLib.Order.Partition.KernelPartition

import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Convolution Powers, Factorial Moments, and Shape Parameters of Negative Binomial Laws

This module develops the convolution-power characterization, exact falling-factorial moments,
Stirling and partition-lattice raw-moment formulas, low-order raw and central moments, skewness,
and kurtosis of the negative binomial distribution `TauCeti.Probability.negativeBinomialMeasure`
and its real-cast pushforward onto `ℝ`.

1. **Geometric convolution powers**: for integer shape `m : ℕ` and positive success probability
   `p : unitInterval`, `TauCeti.Probability.negativeBinomialMeasure (m : ℝ) (p : ℝ)` coincides
   with the `m`-fold additive convolution power `(geometricMeasure p).convolutionPower m`, both on
   `ℕ` (`ProbabilityTheory.negativeBinomialMeasure_natCast_eq_convolutionPower`) and after casting
   along `Nat.cast : ℕ → ℝ`
   (`ProbabilityTheory.negativeBinomialMeasure_map_cast_natCast_eq_convolutionPower`).
2. **Exact falling-factorial moments**: for arbitrary nonnegative real shape `r ≥ 0` and success
   probability `0 < p ≤ 1`, integrating the falling factorial `m.descFactorial k` against
   `negativeBinomialMeasure r p` yields `(ascPochhammer ℝ k).eval r * ((1 - p) / p) ^ k`
   (`ProbabilityTheory.integral_descFactorial_negativeBinomialMeasure`), transferring immediately
   to `ProbabilityTheory.factorialMoment` on the real-cast pushforward
   (`ProbabilityTheory.factorialMoment_id_map_cast_negativeBinomialMeasure`) and specializing at
   natural shape `r = m` to `(m.ascFactorial k : ℝ) * ((1 - p) / p) ^ k`
   (`ProbabilityTheory.factorialMoment_id_map_cast_negativeBinomialMeasure_natCast`).
3. **Stirling and set-partition raw-moment expansions**: combining the Stirling moment conversion
   with the fiberwise partition collapse yields the finite Stirling sum
   `ProbabilityTheory.moment_id_map_cast_negativeBinomialMeasure_eq_sum_stirlingSecond` and the
   partition-lattice sum
   `ProbabilityTheory.moment_id_map_cast_negativeBinomialMeasure_eq_sum_finpartition`.
4. **Low-order moments, skewness, and kurtosis**: closed forms for the raw moments of orders `1`
   through `4` (`ProbabilityTheory.moment_id_map_cast_negativeBinomialMeasure_one`,
   `ProbabilityTheory.moment_id_map_cast_negativeBinomialMeasure_two`,
   `ProbabilityTheory.moment_id_map_cast_negativeBinomialMeasure_three`,
   `ProbabilityTheory.moment_id_map_cast_negativeBinomialMeasure_four`), central moments of orders
   `2` through `4` (`ProbabilityTheory.centralMoment_id_map_cast_negativeBinomialMeasure_two`,
   `ProbabilityTheory.centralMoment_id_map_cast_negativeBinomialMeasure_three`,
   `ProbabilityTheory.centralMoment_id_map_cast_negativeBinomialMeasure_four`), standardized
   skewness `(2 - p) / Real.sqrt (r * (1 - p))`
   (`ProbabilityTheory.skewness_id_map_cast_negativeBinomialMeasure`), fourth standardized moment
   (Pearson kurtosis) `3 + 6 / r + p ^ 2 / (r * (1 - p))`
   (`ProbabilityTheory.centralMoment_four_div_variance_sq_negativeBinomialMeasure`), and a
   concrete non-vacuity witness at `r = 2`, `p = 1 / 2`
   (`ProbabilityTheory.exists_negativeBinomial_skewness_kurtosis_witness`).

## Main declarations

- `ProbabilityTheory.negativeBinomialMeasure_natCast_eq_convolutionPower`
- `ProbabilityTheory.negativeBinomialMeasure_map_cast_natCast_eq_convolutionPower`
- `ProbabilityTheory.integral_descFactorial_negativeBinomialMeasure`
- `ProbabilityTheory.factorialMoment_id_map_cast_negativeBinomialMeasure`
- `ProbabilityTheory.factorialMoment_id_map_cast_negativeBinomialMeasure_natCast`
- `ProbabilityTheory.moment_id_map_cast_negativeBinomialMeasure_eq_sum_stirlingSecond`
- `ProbabilityTheory.moment_id_map_cast_negativeBinomialMeasure_eq_sum_finpartition`
- `ProbabilityTheory.moment_id_map_cast_negativeBinomialMeasure_one`
- `ProbabilityTheory.moment_id_map_cast_negativeBinomialMeasure_two`
- `ProbabilityTheory.moment_id_map_cast_negativeBinomialMeasure_three`
- `ProbabilityTheory.moment_id_map_cast_negativeBinomialMeasure_four`
- `ProbabilityTheory.centralMoment_id_map_cast_negativeBinomialMeasure_two`
- `ProbabilityTheory.centralMoment_id_map_cast_negativeBinomialMeasure_three`
- `ProbabilityTheory.centralMoment_id_map_cast_negativeBinomialMeasure_four`
- `ProbabilityTheory.skewness_id_map_cast_negativeBinomialMeasure`
- `ProbabilityTheory.centralMoment_four_div_variance_sq_negativeBinomialMeasure`
- `ProbabilityTheory.exists_negativeBinomial_skewness_kurtosis_witness`
-/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### Geometric convolution powers -/

/-- For any natural shape parameter `m : ℕ` and positive success probability `p : unitInterval`,
the negative binomial measure `negativeBinomialMeasure (m : ℝ) (p : ℝ)` equals the `m`-fold
additive convolution power of `geometricMeasure p`. -/
theorem negativeBinomialMeasure_natCast_eq_convolutionPower
    (m : ℕ) (p : unitInterval) (hp : 0 < (p : ℝ)) :
    TauCeti.Probability.negativeBinomialMeasure (m : ℝ) (p : ℝ) =
      (geometricMeasure p).convolutionPower m := by
  have hp_ne : p ≠ 0 := fun h ↦ hp.ne' (congrArg Subtype.val h)
  induction m with
  | zero =>
    rw [Nat.cast_zero, TauCeti.Probability.negativeBinomialMeasure_zero hp p.2.2,
      Measure.convolutionPower_zero]
  | succ m ih =>
    rw [Measure.convolutionPower_succ, ← ih,
      TauCeti.Probability.geometricMeasure_eq_negativeBinomialMeasure_one p hp_ne,
      TauCeti.Probability.negativeBinomialMeasure_conv_negativeBinomialMeasure
        (Nat.cast_nonneg m) zero_le_one,
      Nat.cast_succ]

/-- Pushforward of `negativeBinomialMeasure (m : ℝ) (p : ℝ)` along `Nat.cast : ℕ → ℝ` equals
the `m`-fold additive convolution power of the real-cast geometric measure. -/
theorem negativeBinomialMeasure_map_cast_natCast_eq_convolutionPower
    (m : ℕ) (p : unitInterval) (hp : 0 < (p : ℝ)) :
    (TauCeti.Probability.negativeBinomialMeasure (m : ℝ) (p : ℝ)).map (Nat.cast : ℕ → ℝ) =
      ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)).convolutionPower m := by
  rw [negativeBinomialMeasure_natCast_eq_convolutionPower m p hp]
  exact Measure.map_convolutionPower (geometricMeasure p) (Nat.castAddMonoidHom ℝ)
    Measurable.of_discrete m

/-! ### Falling-factorial moments -/

/-- Algebraic shift identity relating falling factorials and multichoose coefficients:
`((j + k).descFactorial k : ℝ) * Ring.multichoose r (j + k) =
  (ascPochhammer ℝ k).eval r * Ring.multichoose (r + k) j`. -/
private lemma descFactorial_mul_multichoose_add (r : ℝ) (j k : ℕ) :
    (((j + k).descFactorial k : ℕ) : ℝ) * Ring.multichoose r (j + k) =
      (ascPochhammer ℝ k).eval r * Ring.multichoose (r + k) j := by
  have hnat : (j + k).descFactorial k * j.factorial = (j + k).factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm k.factorial]
    simpa only [Nat.add_sub_cancel] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k j)
  have hpoch_jk :
      (((j + k).factorial : ℕ) : ℝ) * Ring.multichoose r (j + k) =
        (ascPochhammer ℝ (j + k)).eval r := by
    simpa only [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] using
      Ring.factorial_nsmul_multichoose_eq_ascPochhammer r (j + k)
  have hpoch_j :
      ((j.factorial : ℕ) : ℝ) * Ring.multichoose (r + k) j =
        (ascPochhammer ℝ j).eval (r + k) := by
    simpa only [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] using
      Ring.factorial_nsmul_multichoose_eq_ascPochhammer (r + (k : ℝ)) j
  have hmul_eval :
      (ascPochhammer ℝ (j + k)).eval r =
        (ascPochhammer ℝ k).eval r * (ascPochhammer ℝ j).eval (r + k) := by
    rw [add_comm j k, ← ascPochhammer_mul ℝ k j, Polynomial.eval_mul, Polynomial.eval_comp]
    simp
  have hj_ne : ((j.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  apply mul_left_cancel₀ hj_ne
  calc
    ((j.factorial : ℕ) : ℝ) * ((((j + k).descFactorial k : ℕ) : ℝ) * Ring.multichoose r (j + k))
        = ((((j + k).descFactorial k * j.factorial : ℕ) : ℝ)) * Ring.multichoose r (j + k) := by
          push_cast; ring
    _ = (((j + k).factorial : ℕ) : ℝ) * Ring.multichoose r (j + k) := by rw [hnat]
    _ = (ascPochhammer ℝ (j + k)).eval r := hpoch_jk
    _ = (ascPochhammer ℝ k).eval r * (ascPochhammer ℝ j).eval (r + k) := hmul_eval
    _ = (ascPochhammer ℝ k).eval r * (((j.factorial : ℕ) : ℝ) * Ring.multichoose (r + k) j) := by
          rw [hpoch_j]
    _ = ((j.factorial : ℕ) : ℝ) * ((ascPochhammer ℝ k).eval r * Ring.multichoose (r + k) j) := by
          ring

private lemma hasSum_negativeBinomialWeightReal_prob {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p)
    (hp1 : p ≤ 1) :
    HasSum (fun j : ℕ ↦ TauCeti.Probability.negativeBinomialWeightReal r p j) 1 := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure r p) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr hp hp1
  have hw_ne_top : ∀ j : ℕ, TauCeti.Probability.negativeBinomialWeight r p j ≠ ⊤ := fun j ↦ by
    rw [← TauCeti.Probability.negativeBinomialMeasure_singleton hr hp hp1 j]
    exact measure_ne_top _ _
  have hint : Integrable (fun _ : ℕ ↦ (1 : ℝ))
      (TauCeti.Probability.negativeBinomialMeasure r p) := integrable_const (1 : ℝ)
  rw [TauCeti.Probability.negativeBinomialMeasure_eq_sum_dirac hr hp hp1,
    integrable_sum_dirac_iff hw_ne_top] at hint
  have hsum := MeasureTheory.hasSum_integral_sum_dirac
    (x := id) (f := fun _ : ℕ ↦ (1 : ℝ)) hw_ne_top hint
  simp only [id_eq] at hsum
  have hint_one :
      ∫ _ : ℕ, (1 : ℝ) ∂Measure.sum (fun j ↦
          TauCeti.Probability.negativeBinomialWeight r p j • Measure.dirac j) = 1 := by
    rw [← TauCeti.Probability.negativeBinomialMeasure_eq_sum_dirac hr hp hp1]
    simp
  rw [hint_one] at hsum
  refine hsum.congr_fun fun j ↦ ?_
  rw [smul_eq_mul, mul_one, TauCeti.Probability.negativeBinomialWeight_toReal hr hp.le hp1 j]

/-- Exact falling-factorial expectation of order `k` under `negativeBinomialMeasure r p` for
every nonnegative real shape `r ≥ 0` and valid success probability `0 < p ≤ 1`. -/
theorem integral_descFactorial_negativeBinomialMeasure
    {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) (k : ℕ) :
    ∫ m : ℕ, (m.descFactorial k : ℝ) ∂TauCeti.Probability.negativeBinomialMeasure r p =
      (ascPochhammer ℝ k).eval r * ((1 - p) / p) ^ k := by
  have hw_ne_top : ∀ m : ℕ, TauCeti.Probability.negativeBinomialWeight r p m ≠ ⊤ := fun m ↦ by
    let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr hp hp1
    rw [← TauCeti.Probability.negativeBinomialMeasure_singleton hr hp hp1 m]
    exact measure_ne_top _ _
  rw [TauCeti.Probability.negativeBinomialMeasure_eq_sum_dirac hr hp hp1,
    MeasureTheory.integral_sum_dirac hw_ne_top]
  simp_rw [smul_eq_mul, TauCeti.Probability.negativeBinomialWeight_toReal hr hp.le hp1]
  let f : ℕ → ℝ :=
    fun m ↦ TauCeti.Probability.negativeBinomialWeightReal r p m * (m.descFactorial k : ℝ)
  have hshift : ∀ j : ℕ,
      f (j + k) =
        ((ascPochhammer ℝ k).eval r * ((1 - p) / p) ^ k) *
          TauCeti.Probability.negativeBinomialWeightReal (r + k) p j := by
    intro j
    dsimp only [f]
    rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr (j + k),
      TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (by positivity : 0 ≤ r + (k : ℝ)) j]
    have hpow : Real.rpow p (r + (k : ℝ)) = Real.rpow p r * p ^ k := by
      change p ^ (r + (k : ℝ)) = p ^ r * p ^ k
      rw [Real.rpow_add hp, Real.rpow_natCast]
    have halg :
        Real.rpow p r * (1 - p) ^ (j + k) =
          ((1 - p) / p) ^ k * (Real.rpow p (r + (k : ℝ)) * (1 - p) ^ j) := by
      rw [hpow, div_pow, pow_add]
      have hp_ne : p ≠ 0 := hp.ne'
      field_simp [hp_ne]
    calc
      Ring.multichoose r (j + k) * Real.rpow p r * (1 - p) ^ (j + k) *
            (((j + k).descFactorial k : ℕ) : ℝ)
          = ((((j + k).descFactorial k : ℕ) : ℝ) * Ring.multichoose r (j + k)) *
              (Real.rpow p r * (1 - p) ^ (j + k)) := by ring
      _ = ((ascPochhammer ℝ k).eval r * Ring.multichoose (r + k) j) *
              (((1 - p) / p) ^ k * (Real.rpow p (r + (k : ℝ)) * (1 - p) ^ j)) := by
            rw [descFactorial_mul_multichoose_add, halg]
      _ = ((ascPochhammer ℝ k).eval r * ((1 - p) / p) ^ k) *
              (Ring.multichoose (r + (k : ℝ)) j * Real.rpow p (r + (k : ℝ)) * (1 - p) ^ j) := by
            ring
  have hsum_shift :
      HasSum (fun j : ℕ ↦ f (j + k)) ((ascPochhammer ℝ k).eval r * ((1 - p) / p) ^ k) := by
    have hbase :=
      (hasSum_negativeBinomialWeightReal_prob (by positivity : 0 ≤ r + (k : ℝ)) hp hp1).mul_left
        ((ascPochhammer ℝ k).eval r * ((1 - p) / p) ^ k)
    rw [mul_one] at hbase
    exact hbase.congr_fun hshift
  have hzero : ∑ i ∈ Finset.range k, f i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    simp [f, Nat.descFactorial_of_lt hik]
  have hsum : HasSum f ((ascPochhammer ℝ k).eval r * ((1 - p) / p) ^ k) := by
    rw [← hasSum_nat_add_iff' k, hzero, sub_zero]
    exact hsum_shift
  exact hsum.tsum_eq

/-- Exact `k`-th falling-factorial moment of the real cast of `negativeBinomialMeasure r p`:
`factorialMoment id k ((negativeBinomialMeasure r p).map Nat.cast) =
  (ascPochhammer ℝ k).eval r * ((1 - p) / p) ^ k`. -/
theorem factorialMoment_id_map_cast_negativeBinomialMeasure
    {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) (k : ℕ) :
    factorialMoment id k
        ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) =
      (ascPochhammer ℝ k).eval r * ((1 - p) / p) ^ k := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ (descPochhammer ℝ k).eval x)
      ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) :=
    (descPochhammer ℝ k).continuous.aestronglyMeasurable
  rw [factorialMoment_def]
  simp only [id_eq]
  rw [integral_map Measurable.of_discrete.aemeasurable hm]
  simp_rw [descPochhammer_eval_eq_descFactorial]
  exact integral_descFactorial_negativeBinomialMeasure hr hp hp1 k

/-- Specialization of `factorialMoment_id_map_cast_negativeBinomialMeasure` to a natural shape
parameter `m : ℕ`, giving `(m.ascFactorial k : ℝ) * ((1 - p) / p) ^ k`. -/
theorem factorialMoment_id_map_cast_negativeBinomialMeasure_natCast
    (m k : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    factorialMoment id k
        ((TauCeti.Probability.negativeBinomialMeasure (m : ℝ) p).map (Nat.cast : ℕ → ℝ)) =
      (m.ascFactorial k : ℝ) * ((1 - p) / p) ^ k := by
  rw [factorialMoment_id_map_cast_negativeBinomialMeasure (Nat.cast_nonneg m) hp hp1 k,
    ascPochhammer_nat_eq_natCast_ascFactorial]

/-! ### Stirling and partition-lattice raw-moment expansions -/

private lemma isProbabilityMeasure_map_cast_negativeBinomialMeasure
    {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure
      ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure r p) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr hp hp1
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- Stirling expansion of the `k`-th raw moment of the real cast of `negativeBinomialMeasure r p`:
`moment id k ((negativeBinomialMeasure r p).map Nat.cast) =
  ∑ j ∈ range (k + 1), S(k, j) * ((ascPochhammer ℝ j).eval r * ((1 - p) / p) ^ j)`. -/
theorem moment_id_map_cast_negativeBinomialMeasure_eq_sum_stirlingSecond
    {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) (k : ℕ) :
    moment id k
        ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.stirlingSecond k j : ℝ) * ((ascPochhammer ℝ j).eval r * ((1 - p) / p) ^ j) := by
  let _ := isProbabilityMeasure_map_cast_negativeBinomialMeasure hr hp hp1
  have hLp : MemLp (id : ℝ → ℝ) (max k 1 : ℕ)
      ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) := by
    simpa only [ENNReal.coe_natCast] using
      TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure (max k 1 : ℕ)
  rw [moment_eq_sum_stirlingSecond_factorialMoment (integrable_pow_of_memLp_max hLp).2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [factorialMoment_id_map_cast_negativeBinomialMeasure hr hp hp1 j]

/-- Set-partition lattice expansion of the `k`-th raw moment of the real cast of
`negativeBinomialMeasure r p`, summing over all partitions
`π : Finpartition (univ : Finset (Fin k))` indexed by their block count `#π.parts`. -/
theorem moment_id_map_cast_negativeBinomialMeasure_eq_sum_finpartition
    {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) (k : ℕ) :
    moment id k
        ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) =
      ∑ π : Finpartition (Finset.univ : Finset (Fin k)),
        (ascPochhammer ℝ #π.parts).eval r * ((1 - p) / p) ^ #π.parts := by
  rw [moment_id_map_cast_negativeBinomialMeasure_eq_sum_stirlingSecond hr hp hp1 k]
  symm
  simpa only [Fintype.card_fin] using
    Finpartition.sum_comp_card_parts_mul (ι := Fin k) (R := ℝ)
      fun j ↦ (ascPochhammer ℝ j).eval r * ((1 - p) / p) ^ j

/-! ### Low-order raw and central moments -/

private lemma ascPochhammer_eval_two (r : ℝ) :
    (ascPochhammer ℝ 2).eval r = r * (r + 1) := by
  rw [ascPochhammer_succ_eval, ascPochhammer_one]
  simp

private lemma ascPochhammer_eval_three (r : ℝ) :
    (ascPochhammer ℝ 3).eval r = r * (r + 1) * (r + 2) := by
  rw [ascPochhammer_succ_eval, ascPochhammer_eval_two]
  simp

private lemma ascPochhammer_eval_four (r : ℝ) :
    (ascPochhammer ℝ 4).eval r = r * (r + 1) * (r + 2) * (r + 3) := by
  rw [ascPochhammer_succ_eval, ascPochhammer_eval_three]
  simp

/-- First raw moment of the real cast of `negativeBinomialMeasure r p`: `r * (1 - p) / p`. -/
theorem moment_id_map_cast_negativeBinomialMeasure_one
    {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) :
    moment id 1
        ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) =
      r * (1 - p) / p := by
  simp only [moment_one, id_eq]
  exact TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure hr hp hp1

/-- Second raw moment of the real cast of `negativeBinomialMeasure r p` in falling-factorial
Stirling form `r * (r + 1) * ((1 - p) / p) ^ 2 + r * ((1 - p) / p)` (algebraically equivalent
to `TauCeti.Probability.integral_sq_map_cast_negativeBinomialMeasure`). -/
theorem moment_id_map_cast_negativeBinomialMeasure_two
    {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) :
    moment id 2
        ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) =
      r * (r + 1) * ((1 - p) / p) ^ 2 + r * ((1 - p) / p) := by
  rw [moment_id_map_cast_negativeBinomialMeasure_eq_sum_stirlingSecond hr hp hp1 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.stirlingSecond]
  simp only [ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one, Polynomial.eval_X,
    ascPochhammer_eval_two]
  norm_num
  ring

/-- Third raw moment of the real cast of `negativeBinomialMeasure r p`. -/
theorem moment_id_map_cast_negativeBinomialMeasure_three
    {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) :
    moment id 3
        ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) =
      r * (r + 1) * (r + 2) * ((1 - p) / p) ^ 3 +
        3 * r * (r + 1) * ((1 - p) / p) ^ 2 + r * ((1 - p) / p) := by
  rw [moment_id_map_cast_negativeBinomialMeasure_eq_sum_stirlingSecond hr hp hp1 3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.stirlingSecond]
  simp only [ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one, Polynomial.eval_X,
    ascPochhammer_eval_two, ascPochhammer_eval_three]
  norm_num
  ring

/-- Fourth raw moment of the real cast of `negativeBinomialMeasure r p`. -/
theorem moment_id_map_cast_negativeBinomialMeasure_four
    {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) :
    moment id 4
        ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) =
      r * (r + 1) * (r + 2) * (r + 3) * ((1 - p) / p) ^ 4 +
        6 * r * (r + 1) * (r + 2) * ((1 - p) / p) ^ 3 +
        7 * r * (r + 1) * ((1 - p) / p) ^ 2 + r * ((1 - p) / p) := by
  rw [moment_id_map_cast_negativeBinomialMeasure_eq_sum_stirlingSecond hr hp hp1 4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.stirlingSecond]
  simp only [ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one, Polynomial.eval_X,
    ascPochhammer_eval_two, ascPochhammer_eval_three, ascPochhammer_eval_four]
  norm_num
  ring

/-- Second central moment of the real cast of `negativeBinomialMeasure r p`:
`r * (1 - p) / p ^ 2`. -/
theorem centralMoment_id_map_cast_negativeBinomialMeasure_two
    {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) :
    centralMoment id 2
        ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) =
      r * (1 - p) / p ^ 2 := by
  let _ := isProbabilityMeasure_map_cast_negativeBinomialMeasure hr hp hp1
  have hLp : MemLp (id : ℝ → ℝ) 2
      ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) :=
    TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2
  rw [centralMoment_two_eq hLp,
    moment_id_map_cast_negativeBinomialMeasure_two hr hp hp1,
    moment_id_map_cast_negativeBinomialMeasure_one hr hp hp1]
  have hp_ne : p ≠ 0 := hp.ne'
  field_simp [hp_ne]
  ring

/-- Third central moment of the real cast of `negativeBinomialMeasure r p`:
`r * (1 - p) * (2 - p) / p ^ 3`. -/
theorem centralMoment_id_map_cast_negativeBinomialMeasure_three
    {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) :
    centralMoment id 3
        ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) =
      r * (1 - p) * (2 - p) / p ^ 3 := by
  let _ := isProbabilityMeasure_map_cast_negativeBinomialMeasure hr hp hp1
  have hLp : MemLp (id : ℝ → ℝ) 3
      ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) :=
    TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 3
  rw [centralMoment_three_eq hLp,
    moment_id_map_cast_negativeBinomialMeasure_three hr hp hp1,
    moment_id_map_cast_negativeBinomialMeasure_two hr hp hp1,
    moment_id_map_cast_negativeBinomialMeasure_one hr hp hp1]
  have hp_ne : p ≠ 0 := hp.ne'
  field_simp [hp_ne]
  ring

/-- Fourth central moment of the real cast of `negativeBinomialMeasure r p`:
`r * (1 - p) * ((3 * r + 6) * (1 - p) + p ^ 2) / p ^ 4`. -/
theorem centralMoment_id_map_cast_negativeBinomialMeasure_four
    {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) :
    centralMoment id 4
        ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) =
      r * (1 - p) * ((3 * r + 6) * (1 - p) + p ^ 2) / p ^ 4 := by
  let _ := isProbabilityMeasure_map_cast_negativeBinomialMeasure hr hp hp1
  have hLp : MemLp (id : ℝ → ℝ) 4
      ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) :=
    TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 4
  rw [centralMoment_four_eq hLp,
    moment_id_map_cast_negativeBinomialMeasure_four hr hp hp1,
    moment_id_map_cast_negativeBinomialMeasure_three hr hp hp1,
    moment_id_map_cast_negativeBinomialMeasure_two hr hp hp1,
    moment_id_map_cast_negativeBinomialMeasure_one hr hp hp1]
  have hp_ne : p ≠ 0 := hp.ne'
  field_simp [hp_ne]
  ring

/-! ### Standardized skewness, Pearson kurtosis, and non-vacuity witness -/

/-- Standardized skewness of the real cast of a nondegenerate negative binomial law (`0 < r`,
`0 < p < 1`): `skewness id ((negativeBinomialMeasure r p).map Nat.cast) =
  (2 - p) / Real.sqrt (r * (1 - p))`. -/
theorem skewness_id_map_cast_negativeBinomialMeasure
    {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    skewness id
        ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) =
      (2 - p) / Real.sqrt (r * (1 - p)) := by
  rw [skewness_def,
    centralMoment_id_map_cast_negativeBinomialMeasure_three hr.le hp0 hp1.le,
    TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure hr.le hp0 hp1.le]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hrp : 0 < r * (1 - p) := mul_pos hr h1p
  have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp0
  rw [Real.div_rpow hrp.le hp2.le]
  have hnum : (r * (1 - p)) ^ (3 / 2 : ℝ) = r * (1 - p) * Real.sqrt (r * (1 - p)) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hrp, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hden : (p ^ 2) ^ (3 / 2 : ℝ) = p ^ 3 := by
    rw [← Real.rpow_natCast p 2, ← Real.rpow_mul hp0.le]
    norm_num
  rw [hnum, hden]
  have hsqrt_ne : Real.sqrt (r * (1 - p)) ≠ 0 := (Real.sqrt_pos.mpr hrp).ne'
  have hrp_ne : r * (1 - p) ≠ 0 := hrp.ne'
  have hp_ne : p ≠ 0 := hp0.ne'
  field_simp [hsqrt_ne, hrp_ne, hp_ne]

/-- Fourth standardized central moment (Pearson kurtosis) of the real cast of a nondegenerate
negative binomial law (`0 < r`, `0 < p < 1`):
`centralMoment id 4 μ / variance id μ ^ 2 = 3 + 6 / r + p ^ 2 / (r * (1 - p))`. -/
theorem centralMoment_four_div_variance_sq_negativeBinomialMeasure
    {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    centralMoment id 4
          ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) /
        variance id
          ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) ^ 2 =
      3 + 6 / r + p ^ 2 / (r * (1 - p)) := by
  rw [centralMoment_id_map_cast_negativeBinomialMeasure_four hr.le hp0 hp1.le,
    TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure hr.le hp0 hp1.le]
  have hr_ne : r ≠ 0 := hr.ne'
  have hp_ne : p ≠ 0 := hp0.ne'
  have h1p_ne : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  field_simp [hr_ne, hp_ne, h1p_ne]

/-- Concrete non-vacuity witness on `ℝ` at `r = 2` and `p = 1 / 2`: the real cast of
`negativeBinomialMeasure 2 (1 / 2)` is a probability measure with mean `2`, variance `4`,
skewness `3 / 2`, and fourth standardized moment `25 / 4` (`= 3 + 6 / 2 + (1 / 2) ^ 2 / 1`). -/
theorem exists_negativeBinomial_skewness_kurtosis_witness :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      moment id 1 μ = 2 ∧
      variance id μ = 4 ∧
      skewness id μ = 3 / 2 ∧
      centralMoment id 4 μ / variance id μ ^ 2 = 25 / 4 := by
  let μ : Measure ℝ :=
    (TauCeti.Probability.negativeBinomialMeasure 2 (1 / 2)).map (Nat.cast : ℕ → ℝ)
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_map_cast_negativeBinomialMeasure (by norm_num) (by norm_num) (by norm_num)
  have hm1 : moment id 1 μ = 2 := by
    rw [moment_id_map_cast_negativeBinomialMeasure_one (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hvar : variance id μ = 4 := by
    rw [TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hskew : skewness id μ = 3 / 2 := by
    rw [skewness_id_map_cast_negativeBinomialMeasure (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hkurt : centralMoment id 4 μ / variance id μ ^ 2 = 25 / 4 := by
    rw [centralMoment_four_div_variance_sq_negativeBinomialMeasure
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  exact ⟨μ, hprob, hm1, hvar, hskew, hkurt⟩

end ProbabilityTheory
