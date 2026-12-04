module

public import TauCeti.Probability.Distributions.NegativeHypergeometric.Basic
public import PaperLib.Probability.Moments.Central
public import PaperLib.Order.Partition.KernelPartition

import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Factorial, Stirling, and Partition Moments of Negative Hypergeometric Laws

This module develops closed-form falling-factorial moments, Stirling-second-kind raw-moment
expansions, kernel-partition raw-moment decompositions, and explicit low-order moments for the
negative hypergeometric distribution `TauCeti.Probability.negativeHypergeometricMeasure N K r`
(`r ≤ K ≤ N`) and its real-cast pushforward onto `ℝ`:

1. **`L^q` integrability**: every coordinate power of the pushforward measure
   `(negativeHypergeometricMeasure N K r).map (Nat.cast : ℕ → ℝ)` lies in `L^q` for every
   `q : ℝ≥0` (`ProbabilityTheory.memLp_id_map_cast_negativeHypergeometricMeasure`).
2. **Closed-form falling-factorial moments**:
   `∫ k, (k.descFactorial b : ℝ) ∂negativeHypergeometricMeasure N K r =
     ((N - K).descFactorial b : ℝ) * (r.ascFactorial b : ℝ) / ((K + 1).ascFactorial b : ℝ)`
   (`ProbabilityTheory.integral_descFactorial_negativeHypergeometricMeasure`, together with
   `ProbabilityTheory.factorialMoment_id_map_cast_negativeHypergeometricMeasure`).
3. **Stirling and set-partition raw-moment formulas**:
   expansion of `moment id k` over `(negativeHypergeometricMeasure N K r).map Nat.cast` both as a
   Stirling sum
   (`ProbabilityTheory.moment_id_map_cast_negativeHypergeometricMeasure_eq_sum_stirlingSecond`)
   and as a sum over all `Finpartition (Finset.univ : Finset (Fin k))`
   (`ProbabilityTheory.moment_id_map_cast_negativeHypergeometricMeasure_eq_sum_finpartition`).
4. **Low-order explicit moments and non-vacuity witness**:
   explicit formulas for `M_1`, `M_{(2)}`, `M_2 - M_1`, and `M_2`, and a concrete numerical witness
   at `N = 5`, `K = 3`, `r = 2`
   (`ProbabilityTheory.exists_negativeHypergeometric_moments_witness`).

## Main declarations

- `ProbabilityTheory.memLp_id_map_cast_negativeHypergeometricMeasure`:
  `L^q` integrability of `id : ℝ → ℝ` under the real-cast negative hypergeometric law.
- `ProbabilityTheory.integral_descFactorial_negativeHypergeometricMeasure`,
  `ProbabilityTheory.factorialMoment_id_map_cast_negativeHypergeometricMeasure`:
  exact falling-factorial integral and `factorialMoment` formula on `negativeHypergeometricMeasure`.
- `ProbabilityTheory.moment_id_map_cast_negativeHypergeometricMeasure_eq_sum_stirlingSecond`,
  `ProbabilityTheory.moment_id_map_cast_negativeHypergeometricMeasure_eq_sum_finpartition`:
  Stirling-second-kind and set-partition expansions of the `k`-th raw moment.
- `ProbabilityTheory.moment_one_id_map_cast_negativeHypergeometricMeasure`,
  `ProbabilityTheory.factorialMoment_two_id_map_cast_negativeHypergeometricMeasure`,
  `ProbabilityTheory.moment_two_sub_moment_one_id_map_cast_negativeHypergeometricMeasure`,
  `ProbabilityTheory.moment_two_id_map_cast_negativeHypergeometricMeasure`:
  explicit first, second factorial, `M_2 - M_1`, and second raw moment identities.
- `ProbabilityTheory.exists_negativeHypergeometric_moments_witness`:
  concrete non-vacuity witness at `N = 5`, `K = 3`, `r = 2`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory

namespace ProbabilityTheory

open TauCeti.Probability

/-! ### Combinatorial identities for falling factorials and binomial absorption -/

private lemma nat_mul_choose_eq_choose_mul {j t : ℕ} (hj : 1 ≤ j) (ht : 1 ≤ t) :
    j * (j + t - 1).choose j = t * (j + t - 1).choose (j - 1) := by
  rcases j with _ | j'
  · omega
  rcases t with _ | t'
  · omega
  have h1 : j' + 1 + (t' + 1) - 1 = j' + t' + 1 := by omega
  have h2 : j' + t' + 1 - j' = t' + 1 := by omega
  rw [h1, Nat.add_one_sub_one, mul_comm (j' + 1), Nat.choose_succ_right_eq, h2, mul_comm]

private lemma descFactorial_mul_choose_eq_ascFactorial_mul_choose {r b k : ℕ}
    (hr : 1 ≤ r) (hb : b ≤ k) :
    k.descFactorial b * (k + r - 1).choose k =
      r.ascFactorial b * (k - b + (r + b) - 1).choose (k - b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hbk : b ≤ k := Nat.le_of_succ_le hb
    have hk1 : 1 ≤ k - b := by omega
    have hr1 : 1 ≤ r + b := by omega
    have hidx : k - (b + 1) + (r + (b + 1)) - 1 = (k - b) + (r + b) - 1 := by omega
    have hsub : k - (b + 1) = k - b - 1 := by omega
    calc
      k.descFactorial (b + 1) * (k + r - 1).choose k
        = (k - b) * (k.descFactorial b * (k + r - 1).choose k) := by
          rw [Nat.descFactorial_succ]; ring
      _ = (k - b) * (r.ascFactorial b * ((k - b) + (r + b) - 1).choose (k - b)) := by
          rw [ih hbk]
      _ = r.ascFactorial b * ((k - b) * ((k - b) + (r + b) - 1).choose (k - b)) := by ring
      _ = r.ascFactorial b * ((r + b) * ((k - b) + (r + b) - 1).choose (k - b - 1)) := by
          rw [nat_mul_choose_eq_choose_mul hk1 hr1]
      _ = r.ascFactorial (b + 1) * (k - (b + 1) + (r + (b + 1)) - 1).choose (k - (b + 1)) := by
          rw [Nat.ascFactorial_succ, hidx, hsub]
          ring

private lemma ascFactorial_mul_choose_eq_descFactorial_mul_choose {N K b : ℕ}
    (hK : K ≤ N) (hb : b ≤ N - K) :
    (K + 1).ascFactorial b * N.choose (K + b) = (N - K).descFactorial b * N.choose K := by
  have hKN : K + b ≤ N := by omega
  have hpos : 0 < K.factorial * (N - (K + b)).factorial :=
    Nat.mul_pos (Nat.factorial_pos K) (Nat.factorial_pos _)
  refine Nat.mul_right_cancel hpos ?_
  have hL :
      (K + 1).ascFactorial b * N.choose (K + b) * (K.factorial * (N - (K + b)).factorial) =
        N.factorial := by
    calc
      (K + 1).ascFactorial b * N.choose (K + b) * (K.factorial * (N - (K + b)).factorial)
        = N.choose (K + b) * (K.factorial * (K + 1).ascFactorial b) *
            (N - (K + b)).factorial := by ring
      _ = N.choose (K + b) * (K + b).factorial * (N - (K + b)).factorial := by
          rw [Nat.factorial_mul_ascFactorial]
      _ = N.factorial := Nat.choose_mul_factorial_mul_factorial hKN
  have hR :
      (N - K).descFactorial b * N.choose K * (K.factorial * (N - (K + b)).factorial) =
        N.factorial := by
    have hdesc :
        (N - K).descFactorial b * (N - (K + b)).factorial = (N - K).factorial := by
      rw [← Nat.sub_sub, Nat.descFactorial_eq_factorial_mul_choose, mul_comm b.factorial,
        Nat.choose_mul_factorial_mul_factorial hb]
    calc
      (N - K).descFactorial b * N.choose K * (K.factorial * (N - (K + b)).factorial)
        = N.choose K * K.factorial * ((N - K).descFactorial b * (N - (K + b)).factorial) := by
          ring
      _ = N.choose K * K.factorial * (N - K).factorial := by rw [hdesc]
      _ = N.factorial := Nat.choose_mul_factorial_mul_factorial hK
  exact hL.trans hR.symm

/-! ### `L^q` integrability and falling-factorial moments -/

/-- The identity map `id : ℝ → ℝ` belongs to `L^q` for every `q : ℝ≥0` under the real-cast
negative hypergeometric law `(negativeHypergeometricMeasure N K r).map (Nat.cast : ℕ → ℝ)`. -/
theorem memLp_id_map_cast_negativeHypergeometricMeasure (N K r : ℕ) (q : ℝ≥0) :
    MemLp (id : ℝ → ℝ) q
      ((negativeHypergeometricMeasure N K r).map (Nat.cast : ℕ → ℝ)) := by
  refine MemLp.of_bound measurable_id.aestronglyMeasurable (N : ℝ) ?_
  have hmeas : MeasurableSet {x : ℝ | ‖x‖ ≤ (N : ℝ)} :=
    measurableSet_le measurable_norm measurable_const
  simp only [id_eq]
  rw [ae_map_iff Measurable.of_discrete.aemeasurable hmeas]
  by_cases hvalid : r ≤ K ∧ K ≤ N
  · rw [ae_iff, negativeHypergeometricMeasure_eq_sum_dirac hvalid.1 hvalid.2]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkN : k ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.sub_le N K)
    have hnot : k ∉ {a : ℕ | ¬ ‖(a : ℝ)‖ ≤ (N : ℝ)} := by
      simp only [Set.mem_ofPred_eq, not_not, Real.norm_natCast]
      exact Nat.cast_le.mpr hkN
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hnot, mul_zero]
  · rw [negativeHypergeometricMeasure_eq_zero_of_invalid hvalid]
    simp

/-- Exact `b`-th falling-factorial integral under the negative hypergeometric law on `ℕ`:
`∫ k, (k.descFactorial b : ℝ) ∂negativeHypergeometricMeasure N K r =`
`((N - K).descFactorial b : ℝ) * (r.ascFactorial b : ℝ) / ((K + 1).ascFactorial b : ℝ)`. -/
theorem integral_descFactorial_negativeHypergeometricMeasure {N K r : ℕ}
    (hr : r ≤ K) (hK : K ≤ N) (b : ℕ) :
    ∫ k : ℕ, (k.descFactorial b : ℝ) ∂negativeHypergeometricMeasure N K r =
      ((N - K).descFactorial b : ℝ) * (r.ascFactorial b : ℝ) / ((K + 1).ascFactorial b : ℝ) := by
  rcases b with _ | b'
  · have : IsProbabilityMeasure (negativeHypergeometricMeasure N K r) :=
      isProbabilityMeasure_negativeHypergeometricMeasure hr hK
    simp
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [negativeHypergeometricMeasure_zero_successes hK, integral_dirac]
    simp [Nat.zero_ascFactorial]
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
  by_cases hbNK : b' + 1 ≤ N - K
  · have hr' : r + (b' + 1) ≤ K + (b' + 1) := by omega
    have hK' : K + (b' + 1) ≤ N := by omega
    have hsplit : N - K + 1 = (b' + 1) + (N - (K + (b' + 1)) + 1) := by omega
    rw [integral_negativeHypergeometricMeasure _ hr]
    simp_rw [smul_eq_mul]
    rw [hsplit, Finset.sum_range_add]
    have hhead :
        ∑ k ∈ Finset.range (b' + 1),
            (negativeHypergeometricWeight N K r k).toReal * (k.descFactorial (b' + 1) : ℝ) =
          0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hdesc : k.descFactorial (b' + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hk)
      rw [hdesc, Nat.cast_zero, mul_zero]
    rw [hhead, zero_add]
    have hterm :
        ∀ j ∈ Finset.range (N - (K + (b' + 1)) + 1),
          (negativeHypergeometricWeight N K r (b' + 1 + j)).toReal *
              ((b' + 1 + j).descFactorial (b' + 1) : ℝ) =
            ((r.ascFactorial (b' + 1) : ℝ) * (N.choose (K + (b' + 1)) : ℝ) /
              (N.choose K : ℝ)) *
              (negativeHypergeometricWeight N (K + (b' + 1)) (r + (b' + 1)) j).toReal := by
      intro j hj
      have hjle : j ≤ N - (K + (b' + 1)) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hk_le : b' + 1 + j ≤ N - K := by omega
      rw [negativeHypergeometricWeight_toReal, ite_eq_left_iff.mpr (fun h ↦ absurd hk_le h),
        negativeHypergeometricWeight_toReal, ite_eq_left_iff.mpr (fun h ↦ absurd hjle h)]
      have hcomb := descFactorial_mul_choose_eq_ascFactorial_mul_choose (k := b' + 1 + j)
        hr1 (Nat.le_add_right (b' + 1) j)
      have hsub1 : b' + 1 + j - (b' + 1) = j := by omega
      have hsub2 : N - r - (b' + 1 + j) = N - (r + (b' + 1)) - j := by omega
      have hsub3 : K - r = K + (b' + 1) - (r + (b' + 1)) := by omega
      rw [hsub1] at hcomb
      have hcombR :
          ((b' + 1 + j).descFactorial (b' + 1) : ℝ) *
              (((b' + 1 + j) + r - 1).choose (b' + 1 + j) : ℝ) =
            (r.ascFactorial (b' + 1) : ℝ) *
              ((j + (r + (b' + 1)) - 1).choose j : ℝ) := by
        exact_mod_cast hcomb
      have hch_pos : (N.choose (K + (b' + 1)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos hK'))
      rw [hsub2, hsub3]
      calc
        (((b' + 1 + j) + r - 1).choose (b' + 1 + j) : ℝ) *
              ((N - (r + (b' + 1)) - j).choose (K + (b' + 1) - (r + (b' + 1))) : ℝ) /
              (N.choose K : ℝ) * ((b' + 1 + j).descFactorial (b' + 1) : ℝ)
          = ((b' + 1 + j).descFactorial (b' + 1) : ℝ) *
              (((b' + 1 + j) + r - 1).choose (b' + 1 + j) : ℝ) *
              ((N - (r + (b' + 1)) - j).choose (K + (b' + 1) - (r + (b' + 1))) : ℝ) /
              (N.choose K : ℝ) := by ring
        _ = (r.ascFactorial (b' + 1) : ℝ) * ((j + (r + (b' + 1)) - 1).choose j : ℝ) *
              ((N - (r + (b' + 1)) - j).choose (K + (b' + 1) - (r + (b' + 1))) : ℝ) /
              (N.choose K : ℝ) := by rw [hcombR]
        _ = ((r.ascFactorial (b' + 1) : ℝ) * (N.choose (K + (b' + 1)) : ℝ) /
              (N.choose K : ℝ)) *
              (((j + (r + (b' + 1)) - 1).choose j : ℝ) *
                ((N - (r + (b' + 1)) - j).choose (K + (b' + 1) - (r + (b' + 1))) : ℝ) /
                (N.choose (K + (b' + 1)) : ℝ)) := by
            field_simp [hch_pos]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum1 :
        ∑ j ∈ Finset.range (N - (K + (b' + 1)) + 1),
            (negativeHypergeometricWeight N (K + (b' + 1)) (r + (b' + 1)) j).toReal = 1 := by
      have hs := congrArg ENNReal.toReal (sum_negativeHypergeometricWeight hr' hK')
      rw [ENNReal.toReal_sum (fun j _ ↦ negativeHypergeometricWeight_ne_top hK' _ _),
        ENNReal.toReal_one] at hs
      exact hs
    rw [hsum1, mul_one]
    have hid :
        ((K + 1).ascFactorial (b' + 1) : ℝ) * (N.choose (K + (b' + 1)) : ℝ) =
          ((N - K).descFactorial (b' + 1) : ℝ) * (N.choose K : ℝ) := by
      exact_mod_cast ascFactorial_mul_choose_eq_descFactorial_mul_choose hK hbNK
    have hasc_pos : ((K + 1).ascFactorial (b' + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ascFactorial_pos K (b' + 1)))
    have hchK_pos : (N.choose K : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos hK))
    field_simp [hasc_pos, hchK_pos]
    nlinarith [hid]
  · have hlt : N - K < b' + 1 := Nat.lt_of_not_ge hbNK
    rw [integral_negativeHypergeometricMeasure _ hr]
    simp_rw [smul_eq_mul]
    have hLHS :
        ∑ k ∈ Finset.range (N - K + 1),
            (negativeHypergeometricWeight N K r k).toReal * (k.descFactorial (b' + 1) : ℝ) =
          0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hklt : k < b' + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans_lt hlt
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hklt, Nat.cast_zero, mul_zero]
    have hRHS : (N - K).descFactorial (b' + 1) = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr hlt
    rw [hLHS, hRHS, Nat.cast_zero, zero_mul, zero_div]

/-- Closed-form `b`-th falling-factorial moment of the real-cast negative hypergeometric law
`(negativeHypergeometricMeasure N K r).map (Nat.cast : ℕ → ℝ)`. -/
theorem factorialMoment_id_map_cast_negativeHypergeometricMeasure {N K r : ℕ}
    (hr : r ≤ K) (hK : K ≤ N) (b : ℕ) :
    factorialMoment id b
        ((negativeHypergeometricMeasure N K r).map (Nat.cast : ℕ → ℝ)) =
      ((N - K).descFactorial b : ℝ) * (r.ascFactorial b : ℝ) / ((K + 1).ascFactorial b : ℝ) := by
  have hm :
      AEStronglyMeasurable (fun x : ℝ ↦ (descPochhammer ℝ b).eval x)
        ((negativeHypergeometricMeasure N K r).map (Nat.cast : ℕ → ℝ)) :=
    (descPochhammer ℝ b).continuous.aestronglyMeasurable
  rw [factorialMoment_def]
  simp only [id_eq]
  rw [integral_map Measurable.of_discrete.aemeasurable hm]
  simp_rw [descPochhammer_eval_eq_descFactorial]
  exact integral_descFactorial_negativeHypergeometricMeasure hr hK b

/-! ### Stirling and set-partition raw-moment expansions -/

/-- Expansion of the `k`-th raw moment of the real-cast negative hypergeometric law in terms of
Stirling numbers of the second kind and closed-form falling-factorial moments. -/
theorem moment_id_map_cast_negativeHypergeometricMeasure_eq_sum_stirlingSecond {N K r : ℕ}
    (hr : r ≤ K) (hK : K ≤ N) (k : ℕ) :
    moment id k ((negativeHypergeometricMeasure N K r).map (Nat.cast : ℕ → ℝ)) =
      ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j : ℝ) *
        (((N - K).descFactorial j : ℝ) * (r.ascFactorial j : ℝ) /
          ((K + 1).ascFactorial j : ℝ)) := by
  have hLp :
      MemLp (id : ℝ → ℝ) (max k 1 : ℕ)
        ((negativeHypergeometricMeasure N K r).map (Nat.cast : ℕ → ℝ)) := by
    simpa only [ENNReal.coe_natCast] using
      memLp_id_map_cast_negativeHypergeometricMeasure N K r (max k 1 : ℕ)
  rw [moment_eq_sum_stirlingSecond_factorialMoment (integrable_pow_of_memLp_max hLp).2]
  simp_rw [factorialMoment_id_map_cast_negativeHypergeometricMeasure hr hK]

/-- Set-partition expansion of the `k`-th raw moment of the real-cast negative hypergeometric law
as a sum over all `Finpartition (Finset.univ : Finset (Fin k))`. -/
theorem moment_id_map_cast_negativeHypergeometricMeasure_eq_sum_finpartition {N K r : ℕ}
    (hr : r ≤ K) (hK : K ≤ N) (k : ℕ) :
    moment id k ((negativeHypergeometricMeasure N K r).map (Nat.cast : ℕ → ℝ)) =
      ∑ π : Finpartition (Finset.univ : Finset (Fin k)),
        ((N - K).descFactorial #π.parts : ℝ) * (r.ascFactorial #π.parts : ℝ) /
          ((K + 1).ascFactorial #π.parts : ℝ) := by
  rw [moment_id_map_cast_negativeHypergeometricMeasure_eq_sum_stirlingSecond hr hK k]
  symm
  simpa only [nsmul_eq_mul] using Finpartition.sum_comp_card_parts_fin k fun j ↦
    ((N - K).descFactorial j : ℝ) * (r.ascFactorial j : ℝ) / ((K + 1).ascFactorial j : ℝ)

/-! ### Explicit low-order moments and non-vacuity witness -/

private lemma descFactorial_two_natCast (m : ℕ) :
    (m.descFactorial 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  rcases m with _ | m
  · simp
  · rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast
    ring

private lemma ascFactorial_two_natCast (m : ℕ) :
    (m.ascFactorial 2 : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
  rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, Nat.ascFactorial_succ, Nat.ascFactorial_succ,
    Nat.ascFactorial_zero]
  push_cast
  ring

/-- Explicit first raw moment of the real-cast negative hypergeometric law:
`moment id 1 ((negativeHypergeometricMeasure N K r).map Nat.cast) = r * (N - K) / (K + 1)`. -/
theorem moment_one_id_map_cast_negativeHypergeometricMeasure {N K r : ℕ}
    (hr : r ≤ K) (hK : K ≤ N) :
    moment id 1 ((negativeHypergeometricMeasure N K r).map (Nat.cast : ℕ → ℝ)) =
      (r : ℝ) * ((N : ℝ) - K) / ((K : ℝ) + 1) := by
  rw [moment_one]
  simp only [id_eq]
  exact integral_id_map_cast_negativeHypergeometricMeasure hr hK

/-- Explicit second falling-factorial moment of the real-cast negative hypergeometric law:
`factorialMoment id 2 ... = (N - K) * (N - K - 1) * r * (r + 1) / ((K + 1) * (K + 2))`. -/
theorem factorialMoment_two_id_map_cast_negativeHypergeometricMeasure {N K r : ℕ}
    (hr : r ≤ K) (hK : K ≤ N) :
    factorialMoment id 2 ((negativeHypergeometricMeasure N K r).map (Nat.cast : ℕ → ℝ)) =
      ((N : ℝ) - K) * (((N : ℝ) - K) - 1) * (r : ℝ) * ((r : ℝ) + 1) /
        (((K : ℝ) + 1) * ((K : ℝ) + 2)) := by
  rw [factorialMoment_id_map_cast_negativeHypergeometricMeasure hr hK 2,
    descFactorial_two_natCast, ascFactorial_two_natCast, ascFactorial_two_natCast,
    Nat.cast_sub hK]
  push_cast
  ring

/-- Explicit second-minus-first moment identity `M_2 - M_1 = M_{(2)}` for the real-cast negative
hypergeometric law. -/
theorem moment_two_sub_moment_one_id_map_cast_negativeHypergeometricMeasure {N K r : ℕ}
    (hr : r ≤ K) (hK : K ≤ N) :
    moment id 2 ((negativeHypergeometricMeasure N K r).map (Nat.cast : ℕ → ℝ)) -
        moment id 1 ((negativeHypergeometricMeasure N K r).map (Nat.cast : ℕ → ℝ)) =
      ((N : ℝ) - K) * (((N : ℝ) - K) - 1) * (r : ℝ) * ((r : ℝ) + 1) /
        (((K : ℝ) + 1) * ((K : ℝ) + 2)) := by
  have hLp :
      MemLp (id : ℝ → ℝ) 2 ((negativeHypergeometricMeasure N K r).map (Nat.cast : ℕ → ℝ)) := by
    simpa only [ENNReal.coe_ofNat] using
      memLp_id_map_cast_negativeHypergeometricMeasure N K r 2
  rw [← factorialMoment_two_of_memLp hLp,
    factorialMoment_two_id_map_cast_negativeHypergeometricMeasure hr hK]

/-- Explicit closed form for the second raw moment of the real-cast negative hypergeometric law:
`moment id 2 ... = r * (N - K) * ((r + 1) * (N - K - 1) + (K + 2)) / ((K + 1) * (K + 2))`. -/
theorem moment_two_id_map_cast_negativeHypergeometricMeasure {N K r : ℕ}
    (hr : r ≤ K) (hK : K ≤ N) :
    moment id 2 ((negativeHypergeometricMeasure N K r).map (Nat.cast : ℕ → ℝ)) =
      (r : ℝ) * ((N : ℝ) - K) *
        (((r : ℝ) + 1) * ((N : ℝ) - K - 1) + ((K : ℝ) + 2)) /
        (((K : ℝ) + 1) * ((K : ℝ) + 2)) := by
  have hsub := moment_two_sub_moment_one_id_map_cast_negativeHypergeometricMeasure hr hK
  have h1 := moment_one_id_map_cast_negativeHypergeometricMeasure hr hK
  have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
  have hK2 : (K : ℝ) + 2 ≠ 0 := by positivity
  have h2 :
      moment id 2 ((negativeHypergeometricMeasure N K r).map (Nat.cast : ℕ → ℝ)) =
        ((N : ℝ) - K) * (((N : ℝ) - K) - 1) * (r : ℝ) * ((r : ℝ) + 1) /
          (((K : ℝ) + 1) * ((K : ℝ) + 2)) +
          (r : ℝ) * ((N : ℝ) - K) / ((K : ℝ) + 1) := by
    linarith
  rw [h2]
  field_simp [hK1, hK2]

/-- Concrete non-vacuity witness at `N = 5`, `K = 3`, `r = 2` (`m = N - K = 2`): on the
real-cast negative hypergeometric probability measure `μ`, `M_1 = 1`, `M_{(2)} = 3 / 5`,
`M_2 = 8 / 5`, and `variance id μ = 3 / 5`. -/
theorem exists_negativeHypergeometric_moments_witness :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      moment id 1 μ = 1 ∧
      factorialMoment id 2 μ = 3 / 5 ∧
      moment id 2 μ = 8 / 5 ∧
      variance id μ = 3 / 5 := by
  let μ : Measure ℝ := (negativeHypergeometricMeasure 5 3 2).map (Nat.cast : ℕ → ℝ)
  have hr : (2 : ℕ) ≤ 3 := by decide
  have hK : (3 : ℕ) ≤ 5 := by decide
  have : IsProbabilityMeasure (negativeHypergeometricMeasure 5 3 2) :=
    isProbabilityMeasure_negativeHypergeometricMeasure hr hK
  have hprob : IsProbabilityMeasure μ := inferInstance
  refine ⟨μ, hprob, ?_, ?_, ?_, ?_⟩
  · rw [moment_one_id_map_cast_negativeHypergeometricMeasure hr hK]
    norm_num
  · rw [factorialMoment_two_id_map_cast_negativeHypergeometricMeasure hr hK]
    norm_num
  · rw [moment_two_id_map_cast_negativeHypergeometricMeasure hr hK]
    norm_num
  · rw [variance_id_map_cast_negativeHypergeometricMeasure hr hK]
    norm_num

end ProbabilityTheory
