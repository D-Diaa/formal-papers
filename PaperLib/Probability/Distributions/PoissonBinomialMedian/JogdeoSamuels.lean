module

public import PaperLib.Probability.Distributions.PoissonBinomialMedian.Subset
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

/-!
# Binomial Median, Jogdeo–Samuels Theorem 3.2, and Monotone Poissonisation

Building on `PaperLib.Probability.Distributions.PoissonBinomialMedian.Subset`, this module
establishes:

1. **Binomial median and Jogdeo–Samuels Theorem 3.2**: strict monotonicity `A_{n+1,k} < A_{n,k}`
   of the binomial upper tail at an integer mean `n * p = k` via derivative integration and
   log-concavity, the Poisson median bound `1 / 2 < (poissonMeasure k).real (Set.Ici k)`, the
   binomial median bounds `1 / 2 < (binomial n p).real (Set.Ici k)` and
   `1 / 2 < (binomial n p).real (Set.Iic k)` when `n * p = k`, and Hoeffding's extremal reduction on
   `[0, 1]^ι` proving `1 / 2 < (poissonBinomialMeasure p).real (Set.Ici S)` and
   `1 / 2 < (poissonBinomialMeasure p).real (Set.Iic S)` whenever `∑ i, (p i : ℝ) = S`.
2. **Monotone and antitone Poissonisation**: when `∑ i, (p i : ℝ) = S`,
   upper-set events, lower-set events, and nonnegative monotone/antitone observables satisfy
   `(rejectiveMeasure p S).real E ≤ 2 * (poissonSubsetMeasure p).real E` and
   `∫ s, f s ∂rejectiveMeasure p S ≤ 2 * ∫ s, f s ∂poissonSubsetMeasure p`.
3. **Non-vacuity and sharpness witnesses**: strict Harris–FKG correlation on `Finset (Fin 2)`,
   strict conditional monotonicity for `rejectiveMeasure` on `Fin 2`, heterogeneous
   Poisson–binomial median and Poissonisation witnesses on `Fin 2`, and a non-monotone
   counterexample on `Fin 4`.

## Main declarations

- `ProbabilityTheory.binomial_real_Ici_div_strictAnti`,
  `ProbabilityTheory.poissonMeasure_real_Ici_gt_half`,
  `ProbabilityTheory.binomial_real_Ici_gt_half_of_mul_eq`,
  `ProbabilityTheory.binomial_real_Iic_gt_half_of_mul_eq`,
  `ProbabilityTheory.poissonBinomialMeasure_real_Ici_gt_half_of_sum_eq`,
  `ProbabilityTheory.poissonBinomialMeasure_real_Iic_gt_half_of_sum_eq`,
  `ProbabilityTheory.poissonSubsetMeasure_real_card_ge_gt_half_of_sum_eq`,
  `ProbabilityTheory.poissonSubsetMeasure_real_card_le_gt_half_of_sum_eq`.
- `ProbabilityTheory.integral_rejectiveMeasure_le_two_mul_poissonSubsetMeasure_of_monotone`,
  `ProbabilityTheory.integral_rejectiveMeasure_le_two_mul_poissonSubsetMeasure_of_antitone`,
  `ProbabilityTheory.rejectiveMeasure_real_le_two_mul_poissonSubsetMeasure_of_isUpperSet`,
  `ProbabilityTheory.rejectiveMeasure_real_le_two_mul_poissonSubsetMeasure_of_isLowerSet`.
- `ProbabilityTheory.exists_nontrivial_poissonSubsetMeasure_strict_fkg_witness`,
  `ProbabilityTheory.exists_nontrivial_rejectiveMeasure_strict_mono_witness`,
  `ProbabilityTheory.exists_nontrivial_heterogeneous_poissonBinomial_median_witness`,
  `ProbabilityTheory.exists_nontrivial_poissonisation_upperSet_witness`,
  `ProbabilityTheory.exists_nontrivial_non_monotone_rejective_counterexample`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Binomial median and Jogdeo–Samuels Theorem 3.2 -/

section JogdeoSamuels

private noncomputable def binomTailPoly (n k : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc k n, (n.choose m : ℝ) * x ^ m * (1 - x) ^ (n - m)

private lemma measureReal_Ici_eq_Icc_of_Iic {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {N : ℕ} (hsupp : μ (Set.Iic N) = 1) (k : ℕ) :
    μ.real (Set.Ici k) = ∑ m ∈ Finset.Icc k N, μ.real {m} := by
  have hnull_c : μ (Set.Iic N)ᶜ = 0 := by
    have hpc := prob_compl_eq_one_sub (μ := μ) (measurableSet_Iic : MeasurableSet (Set.Iic N))
    rw [hsupp, tsub_self] at hpc; exact hpc
  have hnull : μ (Set.Ici k \ Set.Iic N) = 0 := measure_mono_null (fun m hm ↦ hm.2) hnull_c
  have hmeas : μ.real (Set.Ici k) = μ.real (Finset.Icc k N : Set ℕ) := by
    rw [measureReal_def, ← measure_eq_measure_of_null_sdiff Set.inter_subset_left
      (by simpa [Set.sdiff_inter_self_eq_sdiff] using hnull),
      show Set.Ici k ∩ Set.Iic N = (Finset.Icc k N : Set ℕ) by ext m; simp, ← measureReal_def]
  have hU : (Finset.Icc k N : Set ℕ) = ⋃ m ∈ Finset.Icc k N, ({m} : Set ℕ) := by ext m; simp
  rw [hmeas, hU, measureReal_biUnion_finset (s := Finset.Icc k N)
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun _ _ ↦ measurableSet_singleton _)
    (fun _ _ ↦ measure_ne_top _ _)]

private lemma measureReal_Ici_eq_one_sub_range {μ : Measure ℕ} [IsProbabilityMeasure μ] (k : ℕ) :
    μ.real (Set.Ici k) = 1 - ∑ m ∈ Finset.range k, μ.real {m} := by
  have hU : (Set.Iio k : Set ℕ) = ⋃ m ∈ Finset.range k, ({m} : Set ℕ) := by ext m; simp
  have hc : (Set.Ici k : Set ℕ)ᶜ = Set.Iio k := by ext m; simp
  rw [← measureReal_biUnion_finset (s := Finset.range k)
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun _ _ ↦ measurableSet_singleton _)
    (fun _ _ ↦ measure_ne_top _ _), ← hU, ← hc, probReal_compl_eq_one_sub measurableSet_Ici]
  ring

private lemma binomial_real_Ici_eq (n k : ℕ) (p : unitInterval) :
    (binomial n p).real (Set.Ici k) = binomTailPoly n k (p : ℝ) := by
  have hae : ∀ᵐ m ∂binomial n p, m ≤ n := ae_le_of_hasLaw_binomial (HasLaw.id)
  have hsupp : binomial n p (Set.Iic n) = 1 := by
    have h0 : binomial n p (Set.Iic n)ᶜ = 0 := ae_iff.mp hae
    have hpc := prob_compl_eq_one_sub (μ := binomial n p)
      (measurableSet_Iic : MeasurableSet (Set.Iic n))
    rw [h0] at hpc
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hpc.symm)
  rw [measureReal_Ici_eq_Icc_of_Iic hsupp k, binomTailPoly]
  exact Finset.sum_congr rfl fun m _ ↦ binomial_real_singleton n m p

private lemma hasDerivAt_binomTailPoly {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (x : ℝ) :
    HasDerivAt (binomTailPoly n k)
      ((k : ℝ) * (n.choose k : ℝ) * x ^ (k - 1) * (1 - x) ^ (n - k)) x := by
  let A : ℕ → ℝ := fun m ↦ (n.choose m : ℝ) * (m : ℝ) * x ^ (m - 1) * (1 - x) ^ (n - m)
  let B : ℕ → ℝ := fun m ↦
    (n.choose m : ℝ) * ((n - m : ℕ) : ℝ) * x ^ m * (1 - x) ^ (n - m - 1)
  have hterm : ∀ m ∈ Finset.Icc k n,
      HasDerivAt (fun t : ℝ ↦ (n.choose m : ℝ) * t ^ m * (1 - t) ^ (n - m)) (A m - B m) x := by
    intro m _
    have hx := (hasDerivAt_pow m x).const_mul (n.choose m : ℝ)
    have h1x : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (n - m))
        (((n - m : ℕ) : ℝ) * (1 - x) ^ (n - m - 1) * (-1)) x :=
      (hasDerivAt_pow (n - m) (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
    convert hx.fun_mul h1x using 1
    dsimp only [A, B]; ring
  have hfn : binomTailPoly n k =
      ∑ m ∈ Finset.Icc k n, fun t : ℝ ↦ (n.choose m : ℝ) * t ^ m * (1 - t) ^ (n - m) := by
    ext t; simp [binomTailPoly]
  rw [hfn]
  convert HasDerivAt.sum hterm using 1
  rw [Finset.sum_sub_distrib]
  have hsplitA : ∑ m ∈ Finset.Icc k n, A m = A k + ∑ m ∈ Finset.Icc (k + 1) n, A m := by
    rw [show Finset.Icc k n = insert k (Finset.Icc (k + 1) n) by
        ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega, Finset.sum_insert (by simp)]
  have hsplitB : ∑ m ∈ Finset.Icc k n, B m = ∑ m ∈ Finset.Icc k (n - 1), B m := by
    symm; refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le n 1))
      fun m hm hnot ↦ ?_
    rw [Finset.mem_Icc] at hm hnot
    have hmn : m = n := by omega
    subst hmn; simp [B]
  have hbij : ∑ m ∈ Finset.Icc (k + 1) n, A m = ∑ j ∈ Finset.Icc k (n - 1), B j := by
    refine Finset.sum_bij' (fun m _ ↦ m - 1) (fun j _ ↦ j + 1)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; omega) (fun j _ ↦ by omega) (fun m hm ↦ ?_)
    rw [Finset.mem_Icc] at hm
    have hnat := Nat.choose_succ_right_eq n (m - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hnat
    have hchoose : (n.choose m : ℝ) * (m : ℝ) =
        (n.choose (m - 1) : ℝ) * ((n - (m - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    dsimp only [A, B]; rw [hchoose, show n - m = n - (m - 1) - 1 by omega]
  rw [hsplitA, hsplitB, hbij, add_sub_cancel_right]; dsimp only [A]; ring

private lemma binomTailPoly_succ_sub {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (x : ℝ) :
    binomTailPoly (n + 1) k x - binomTailPoly n k x =
      (n.choose (k - 1) : ℝ) * x ^ k * (1 - x) ^ (n - k + 1) := by
  have hsplit : binomTailPoly (n + 1) k x =
      (∑ m ∈ Finset.Icc k (n + 1), (n.choose (m - 1) : ℝ) * x ^ m * (1 - x) ^ (n + 1 - m)) +
      (∑ m ∈ Finset.Icc k (n + 1), (n.choose m : ℝ) * x ^ m * (1 - x) ^ (n + 1 - m)) := by
    rw [binomTailPoly, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := hk1.trans (Finset.mem_Icc.mp hm).1
    have hc := Nat.choose_succ_succ n (m - 1)
    simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel hm1] at hc
    push_cast [hc]; ring
  have h1 :
      ∑ m ∈ Finset.Icc k (n + 1), (n.choose (m - 1) : ℝ) * x ^ m * (1 - x) ^ (n + 1 - m) =
        (n.choose (k - 1) : ℝ) * x ^ k * (1 - x) ^ (n - k + 1) + x * binomTailPoly n k x := by
    have hbij :
        ∑ m ∈ Finset.Icc k (n + 1), (n.choose (m - 1) : ℝ) * x ^ m * (1 - x) ^ (n + 1 - m) =
          ∑ j ∈ Finset.Icc (k - 1) n, (n.choose j : ℝ) * x ^ (j + 1) * (1 - x) ^ (n - j) := by
      refine Finset.sum_bij' (fun m _ ↦ m - 1) (fun j _ ↦ j + 1)
        (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
        (fun m hm ↦ by rw [Finset.mem_Icc] at hm; omega) (fun j _ ↦ by omega) (fun m hm ↦ ?_)
      rw [Finset.mem_Icc] at hm
      rw [Nat.sub_add_cancel (hk1.trans hm.1), show n + 1 - m = n - (m - 1) by omega]
    rw [hbij, show Finset.Icc (k - 1) n = insert (k - 1) (Finset.Icc k n) by
        ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      Nat.sub_add_cancel hk1, show n - (k - 1) = n - k + 1 by omega]
    congr 1; rw [binomTailPoly, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
  have h2 :
      ∑ m ∈ Finset.Icc k (n + 1), (n.choose m : ℝ) * x ^ m * (1 - x) ^ (n + 1 - m) =
        (1 - x) * binomTailPoly n k x := by
    rw [show Finset.Icc k (n + 1) = insert (n + 1) (Finset.Icc k n) by
        ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
      Nat.cast_zero, zero_mul, zero_mul, zero_add, binomTailPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [show n + 1 - m = (n - m) + 1 by have := (Finset.mem_Icc.mp hm).2; omega, pow_succ']
    ring
  rw [hsplit, h1, h2]; ring

private lemma one_add_inv_pow_strictMono :
    StrictMono (fun m : ℕ ↦ (1 + 1 / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  let a : ℝ := ((m + 1 : ℕ) : ℝ)
  have ha1 : 1 ≤ a := by simp only [a]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hpow_pos : 0 < (1 + 1 / a) ^ (m + 1) := pow_pos (by positivity) _
  have hbern : 1 - (m + 1 : ℝ) / (a + 1) ^ 2 ≤ (1 - 1 / (a + 1) ^ 2) ^ (m + 1) := by
    have hle : 1 / (a + 1) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [ha1]
    have hge : (-2 : ℝ) ≤ -(1 / (a + 1) ^ 2) := by linarith
    have hb := one_add_mul_le_pow hge (m + 1)
    rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, mul_one_div] at hb
    push_cast at hb; linarith
  have hratio : (1 + 1 / (a + 1)) / (1 + 1 / a) = 1 - 1 / (a + 1) ^ 2 := by field_simp; ring
  have hmul_gt : 1 < (1 + 1 / (a + 1)) * (1 - (m + 1 : ℝ) / (a + 1) ^ 2) := by
    have ha_eq : (m + 1 : ℝ) = a := by simp [a]
    rw [ha_eq]
    have hnum : (a + 2) * ((a + 1) ^ 2 - a) - (a + 1) ^ 3 = 1 := by ring
    have hpos_den : (0 : ℝ) < (a + 1) ^ 3 := by positivity
    rw [show (1 + 1 / (a + 1)) * (1 - a / (a + 1) ^ 2) =
      ((a + 2) * ((a + 1) ^ 2 - a)) / (a + 1) ^ 3 by field_simp; ring, one_lt_div hpos_den]
    linarith
  have hstep : 1 < (1 + 1 / (a + 1)) ^ (m + 2) / (1 + 1 / a) ^ (m + 1) := by
    have hpow_eq : (1 + 1 / (a + 1)) ^ (m + 2) / (1 + 1 / a) ^ (m + 1) =
        (1 + 1 / (a + 1)) * ((1 + 1 / (a + 1)) / (1 + 1 / a)) ^ (m + 1) := by
      rw [pow_succ', mul_div_assoc, div_pow]
    rw [hpow_eq, hratio]
    exact hmul_gt.trans_le (mul_le_mul_of_nonneg_left hbern (by positivity))
  have hcast : ((m + 1 + 1 : ℕ) : ℝ) = a + 1 := by simp only [a]; push_cast; ring
  simpa only [a, hcast] using (one_lt_div hpow_pos).mp hstep

private lemma pow_one_sub_pow_min_le (a b : ℕ) {u v : ℝ} (hu0 : 0 < u) (hv1 : v < 1)
    (huv : u < v) :
    ∀ x ∈ Set.Icc u v,
      min (u ^ a * (1 - u) ^ b) (v ^ a * (1 - v) ^ b) ≤ x ^ a * (1 - x) ^ b := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hux
  · exact min_le_left _ _
  rcases eq_or_lt_of_le hx.2 with rfl | hxv
  · exact min_le_right _ _
  have hu1 : u < 1 := huv.trans hv1
  have hv0 : 0 < v := hu0.trans huv
  have hx0 : 0 < x := hu0.trans hux
  have hx1 : x < 1 := hxv.trans hv1
  let t : ℝ := (x - u) / (v - u)
  have hvu : 0 < v - u := sub_pos.mpr huv
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hvu).mpr (by linarith [hx.2]))
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hvu.le
  have h1t_t : (1 - t) + t = 1 := by ring
  have hx_eq : (1 - t) * u + t * v = x := by dsimp only [t]; field_simp; ring
  have h1x_eq : (1 - t) * (1 - u) + t * (1 - v) = 1 - x := by linarith
  have hlog1 := strictConcaveOn_log_Ioi.concaveOn.2 hu0 hv0 h1t ht0 h1t_t
  have hlog2 := strictConcaveOn_log_Ioi.concaveOn.2 (sub_pos.mpr hu1) (sub_pos.mpr hv1)
    h1t ht0 h1t_t
  simp only [smul_eq_mul] at hlog1 hlog2
  rw [hx_eq] at hlog1; rw [h1x_eq] at hlog2
  let q : ℝ → ℝ := fun z ↦ z ^ a * (1 - z) ^ b
  have hq_pos (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : 0 < q z :=
    mul_pos (pow_pos hz0 _) (pow_pos (sub_pos.mpr hz1) _)
  have hlog_q (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
      Real.log (q z) = (a : ℝ) * Real.log z + (b : ℝ) * Real.log (1 - z) := by
    dsimp only [q]
    rw [Real.log_mul (pow_ne_zero _ hz0.ne') (pow_ne_zero _ (sub_pos.mpr hz1).ne'),
      Real.log_pow, Real.log_pow]
  have hcomb : (1 - t) * Real.log (q u) + t * Real.log (q v) ≤ Real.log (q x) := by
    rw [hlog_q u hu0 hu1, hlog_q v hv0 hv1, hlog_q x hx0 hx1]
    have hc1 := mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg a : (0 : ℝ) ≤ a)
    have hc2 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
    linarith
  rcases le_total (q u) (q v) with hquv | hqvu
  · rw [min_eq_left hquv]
    have h1 := Real.log_le_log (hq_pos u hu0 hu1) hquv
    have hle : Real.log (q u) ≤ (1 - t) * Real.log (q u) + t * Real.log (q v) := by
      have hmul := mul_le_mul_of_nonneg_left h1 ht0
      linarith
    exact (Real.log_le_log_iff (hq_pos u hu0 hu1) (hq_pos x hx0 hx1)).mp (hle.trans hcomb)
  · rw [min_eq_right hqvu]
    have h1 := Real.log_le_log (hq_pos v hv0 hv1) hqvu
    have hle : Real.log (q v) ≤ (1 - t) * Real.log (q u) + t * Real.log (q v) := by
      have hmul := mul_le_mul_of_nonneg_left h1 h1t
      linarith
    exact (Real.log_le_log_iff (hq_pos v hv0 hv1) (hq_pos x hx0 hx1)).mp (hle.trans hcomb)

/-- **Strict monotonicity of the binomial upper tail at an integer mean**: for `1 ≤ k ≤ n`,
`Bin(n + 1, k / (n + 1)).real (Set.Ici k) < Bin(n, k / n).real (Set.Ici k)`. -/
theorem binomial_real_Ici_div_strictAnti {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hp1 : (k : ℝ) / ((n + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (hp0 : (k : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    (binomial (n + 1) ⟨(k : ℝ) / ((n + 1 : ℕ) : ℝ), hp1⟩).real (Set.Ici k) <
      (binomial n ⟨(k : ℝ) / (n : ℝ), hp0⟩).real (Set.Ici k) := by
  rw [binomial_real_Ici_eq, binomial_real_Ici_eq]
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · have hkk : binomTailPoly k k ((k : ℝ) / (k : ℝ)) = 1 := by
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [binomTailPoly, div_self hk0]
    rw [hkk]
    let u : ℝ := (k : ℝ) / ((k + 1 : ℕ) : ℝ)
    have h1u : 1 - u = 1 / ((k + 1 : ℕ) : ℝ) := by
      have hpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [u]; push_cast; field_simp; ring
    have hsum1 : binomTailPoly (k + 1) 0 u = 1 := by
      rw [← binomial_real_Ici_eq (k + 1) 0 ⟨u, hp1⟩,
        show Set.Ici (0 : ℕ) = Set.univ by ext m; simp, probReal_univ]
    have hsplit0 : binomTailPoly (k + 1) 0 u =
        (1 - u) ^ (k + 1) +
        (∑ m ∈ Finset.Ioo 0 k, ((k + 1).choose m : ℝ) * u ^ m * (1 - u) ^ (k + 1 - m)) +
        binomTailPoly (k + 1) k u := by
      rw [binomTailPoly, binomTailPoly,
        show Finset.Icc 0 (k + 1) = Finset.Ico 0 k ∪ Finset.Icc k (k + 1) by
          ext m; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
          simp only [Finset.mem_Ico, Finset.mem_Icc] at hm1 hm2; omega),
        show Finset.Ico 0 k = insert 0 (Finset.Ioo 0 k) by
          ext m; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_Ioo]; omega,
        Finset.sum_insert (by simp)]
      simp
    have hmid_nonneg :
        0 ≤ ∑ m ∈ Finset.Ioo 0 k, ((k + 1).choose m : ℝ) * u ^ m * (1 - u) ^ (k + 1 - m) :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg hp1.1 _)) (pow_nonneg (sub_nonneg.mpr hp1.2) _)
    have h0_pos : 0 < (1 - u) ^ (k + 1) := by rw [h1u]; positivity
    linarith
  · let u : ℝ := (k : ℝ) / ((n + 1 : ℕ) : ℝ)
    let v : ℝ := (k : ℝ) / (n : ℝ)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hk1.trans hlt.le)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hu_pos : 0 < u := div_pos hk_pos hn1_pos
    have hv_lt1 : v < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hlt)
    have huv : u < v := by dsimp only [u, v]; gcongr; exact_mod_cast Nat.lt_succ_self n
    have hu_lt1 : u < 1 := huv.trans hv_lt1
    let C : ℝ := (k : ℝ) * (n.choose k : ℝ)
    have hC_pos : 0 < C := mul_pos hk_pos (Nat.cast_pos.mpr (Nat.choose_pos hlt.le))
    let g : ℝ → ℝ := fun x ↦ C * (x ^ (k - 1) * (1 - x) ^ (n - k))
    have hmin_le : ∀ x ∈ Set.Icc u v, min (g u) (g v) ≤ g x := fun x hx ↦ by
      simpa only [g, ← mul_min_of_nonneg _ _ hC_pos.le] using
        mul_le_mul_of_nonneg_left (pow_one_sub_pow_min_le (k - 1) (n - k) hu_pos hv_lt1 huv x hx)
          hC_pos.le
    have hint_ge : (v - u) * min (g u) (g v) ≤ binomTailPoly n k v - binomTailPoly n k u := by
      have hg_cont : Continuous g := by dsimp only [g]; fun_prop
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ by
          dsimp only [g, C]; rw [← mul_assoc]; exact hasDerivAt_binomTailPoly hk1 hlt.le x)
        (hg_cont.intervalIntegrable u v)
      have hmono := intervalIntegral.integral_mono_on (μ := volume) huv.le
        (continuous_const.intervalIntegrable u v) (hg_cont.intervalIntegrable u v) hmin_le
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    have hD_eq := binomTailPoly_succ_sub hk1 hlt.le u
    let D : ℝ := (n.choose (k - 1) : ℝ) * u ^ k * (1 - u) ^ (n - k + 1)
    have hchoose_eq : C = ((n - k + 1 : ℕ) : ℝ) * (n.choose (k - 1) : ℝ) := by
      have hnat := Nat.choose_succ_right_eq n (k - 1)
      rw [Nat.sub_add_cancel hk1, show n - (k - 1) = n - k + 1 by omega] at hnat
      dsimp only [C]; rw [mul_comm]; exact_mod_cast hnat.trans (mul_comm _ _)
    have hD_pos : 0 < D := mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      (pow_pos hu_pos _)) (pow_pos (sub_pos.mpr hu_lt1) _)
    have h1u_eq : 1 - u = ((n - k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      have hcast : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
        push_cast [Nat.cast_sub hlt.le]; ring
      dsimp only [u]; rw [hcast]; push_cast; field_simp; ring
    have h1v_eq : 1 - v = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
      dsimp only [v]; push_cast [Nat.cast_sub hlt.le]; field_simp
    have hrat1 : (v - u) * ((n - k + 1 : ℕ) : ℝ) =
        (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * (u * (1 - u)) := by
      dsimp only [u, v]; rw [h1u_eq]; push_cast [Nat.cast_sub hlt.le]; field_simp; ring
    have hu_pow : u ^ k = u * u ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk1]
    have h1u_pow : (1 - u) ^ (n - k + 1) = (1 - u) * (1 - u) ^ (n - k) := pow_succ' _ _
    have hgu_lt : D < (v - u) * g u := by
      have hratio : (v - u) * g u = (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * D := by
        dsimp only [D, g]; rw [hchoose_eq, hu_pow, h1u_pow]
        calc (v - u) * (((n - k + 1 : ℕ) : ℝ) * (n.choose (k - 1) : ℝ) *
              (u ^ (k - 1) * (1 - u) ^ (n - k)))
            = (n.choose (k - 1) : ℝ) * u ^ (k - 1) * (1 - u) ^ (n - k) *
                ((v - u) * ((n - k + 1 : ℕ) : ℝ)) := by ring
          _ = (n.choose (k - 1) : ℝ) * u ^ (k - 1) * (1 - u) ^ (n - k) *
                ((((n + 1 : ℕ) : ℝ) / (n : ℝ)) * (u * (1 - u))) := by rw [hrat1]
          _ = (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * ((n.choose (k - 1) : ℝ) * (u * u ^ (k - 1)) *
                ((1 - u) * (1 - u) ^ (n - k))) := by ring
      have hgt1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
        rw [one_lt_div hn_pos]; push_cast; linarith
      rw [hratio]; linarith [mul_lt_mul_of_pos_right hgt1 hD_pos]
    have hgv_lt : D < (v - u) * g v := by
      have hstrict := one_add_inv_pow_strictMono (show n - k - 1 < n - 1 by omega)
      dsimp only at hstrict
      rw [show n - k - 1 + 1 = n - k by omega, show n - 1 + 1 = n by omega] at hstrict
      have h0_nk : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hlt).ne'
      have hA : 1 + 1 / ((n - k : ℕ) : ℝ) = ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) := by
        push_cast; field_simp
      have hB : 1 + 1 / (n : ℝ) = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by push_cast; field_simp
      rw [hA, hB] at hstrict
      have hden_pos : 0 < (((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) ^ (n - k) := by
        have hpos_nk : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
        positivity
      have hgt1 : 1 < (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ n /
          (((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) ^ (n - k) :=
        (one_lt_div hden_pos).mpr hstrict
      have hv_eq : v = (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * u := by dsimp only [u, v]; field_simp
      have h1v_rel : 1 - v =
          ((((n + 1 : ℕ) : ℝ) / (n : ℝ)) / (((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ))) *
            (1 - u) := by
        rw [h1v_eq, h1u_eq]
        have hcast1 : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
          push_cast [Nat.cast_sub hlt.le]; ring
        have hcast2 : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hlt.le
        have h0_nk1 : (n : ℝ) - (k : ℝ) + 1 ≠ 0 := by rw [← hcast1]; positivity
        have h0_nk' : (n : ℝ) - (k : ℝ) ≠ 0 := by rw [← hcast2]; exact h0_nk
        rw [hcast1, hcast2]; push_cast; field_simp
      have hgv_eq : g v =
          ((((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - 1) /
            (((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) ^ (n - k)) *
            (((n - k + 1 : ℕ) : ℝ) * (n.choose (k - 1) : ℝ) * u ^ (k - 1) * (1 - u) ^ (n - k)) := by
        dsimp only [g]
        rw [hchoose_eq, h1v_rel, hv_eq, mul_pow, mul_pow, div_pow]
        have hpow_n1 : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (k - 1) *
            (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - k) =
            (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - 1) := by
          rw [← pow_add, show k - 1 + (n - k) = n - 1 by omega]
        rw [← hpow_n1]; ring
      have hratio : (v - u) * g v =
          ((((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ n /
            (((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) ^ (n - k)) * D := by
        rw [hgv_eq]
        have hpow_n : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - 1) * (((n + 1 : ℕ) : ℝ) / (n : ℝ)) =
            (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ n := by
          rw [← pow_succ, Nat.sub_add_cancel (hk1.trans hlt.le)]
        calc (v - u) * (((((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - 1) /
              (((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) ^ (n - k)) *
              (((n - k + 1 : ℕ) : ℝ) * (n.choose (k - 1) : ℝ) * u ^ (k - 1) * (1 - u) ^ (n - k)))
            = ((((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - 1) /
                (((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) ^ (n - k)) *
                ((n.choose (k - 1) : ℝ) * u ^ (k - 1) * (1 - u) ^ (n - k) *
                  ((((n + 1 : ℕ) : ℝ) / (n : ℝ)) * (u * (1 - u)))) := by
                rw [← hrat1]; ring
          _ = ((((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - 1) * (((n + 1 : ℕ) : ℝ) / (n : ℝ)) /
                (((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) ^ (n - k)) * D := by
                dsimp only [D]; rw [hu_pow, h1u_pow]; ring
          _ = _ := by rw [hpow_n]
      rw [hratio]; linarith [mul_lt_mul_of_pos_right hgt1 hD_pos]
    have hD_lt_min : D < (v - u) * min (g u) (g v) := by
      rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr huv.le)]; exact lt_min hgu_lt hgv_lt
    linarith

/-- **Poisson median inequality**: for every `k : ℕ`,
`(1 / 2 : ℝ) < (poissonMeasure k).real (Set.Ici k)`. -/
theorem poissonMeasure_real_Ici_gt_half (k : ℕ) :
    (1 / 2 : ℝ) < (poissonMeasure (k : ℝ≥0)).real (Set.Ici k) := by
  cases k with
  | zero =>
    rw [show Set.Ici (0 : ℕ) = Set.univ by ext m; simp, probReal_univ]; norm_num
  | succ k' =>
    let k := k' + 1
    have hfac : ∀ j, 1 ≤ j → j ≤ k →
        Nat.factorial (k + j - 1) ≤ k ^ (2 * j - 1) * Nat.factorial (k - j) := by
      intro j hj1 hjk
      induction j with
      | zero => omega
      | succ j ih =>
        cases j with
        | zero => simp [k, Nat.factorial_succ]
        | succ j' =>
          have ih' := ih (Nat.succ_pos j') (by omega)
          have hmul : (k + (j' + 1)) * (k - (j' + 1)) ≤ k ^ 2 := by
            zify [show j' + 1 ≤ k by omega]; nlinarith
          refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < k - (j' + 1))
          calc (k - (j' + 1)) * Nat.factorial (k + (j' + 1 + 1) - 1)
              = (k - (j' + 1)) * ((k + (j' + 1)) * Nat.factorial (k + (j' + 1) - 1)) := by
                rw [show k + (j' + 1 + 1) - 1 = (k + (j' + 1) - 1) + 1 by omega,
                  Nat.factorial_succ, show k + (j' + 1) - 1 + 1 = k + (j' + 1) by omega]
            _ = ((k + (j' + 1)) * (k - (j' + 1))) * Nat.factorial (k + (j' + 1) - 1) := by ring
            _ ≤ k ^ 2 * (k ^ (2 * (j' + 1) - 1) * Nat.factorial (k - (j' + 1))) :=
                Nat.mul_le_mul hmul ih'
            _ = (k ^ 2 * k ^ (2 * (j' + 1) - 1)) *
                  ((k - (j' + 1)) * Nat.factorial (k - (j' + 1 + 1))) := by
                rw [show k - (j' + 1) = (k - (j' + 1 + 1)) + 1 by omega, Nat.factorial_succ]; ring
            _ = (k - (j' + 1)) *
                  (k ^ (2 * (j' + 1 + 1) - 1) * Nat.factorial (k - (j' + 1 + 1))) := by
                rw [← pow_add, show 2 + (2 * (j' + 1) - 1) = 2 * (j' + 1 + 1) - 1 by omega]; ring
    have hterm : ∀ j ∈ Finset.Icc 1 k,
        (poissonMeasure (k : ℝ≥0)).real {k - j} ≤ (poissonMeasure (k : ℝ≥0)).real {k + j - 1} := by
      intro j hj; rw [Finset.mem_Icc] at hj
      rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton]
      simp only [NNReal.coe_natCast, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (Nat.cast_pos.mpr (Nat.factorial_pos _))]
      have hnat : k ^ (k - j) * Nat.factorial (k + j - 1) ≤
          k ^ (k + j - 1) * Nat.factorial (k - j) := by
        rw [show k ^ (k + j - 1) = k ^ (k - j) * k ^ (2 * j - 1) by
          rw [← pow_add]; congr 1; omega, mul_assoc]
        exact Nat.mul_le_mul_left _ (hfac j hj.1 hj.2)
      exact_mod_cast hnat
    have hIio : (poissonMeasure (k : ℝ≥0)).real (Set.Iio k) =
        ∑ j ∈ Finset.Icc 1 k, (poissonMeasure (k : ℝ≥0)).real {k - j} := by
      have hU : (Set.Iio k : Set ℕ) = ⋃ m ∈ Finset.range k, ({m} : Set ℕ) := by ext m; simp
      rw [hU, measureReal_biUnion_finset (s := Finset.range k)
        (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun _ _ ↦ measurableSet_singleton _)]
      refine Finset.sum_bij' (fun m _ ↦ k - m) (fun j _ ↦ k - j) ?_ ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro m hm; rw [Finset.mem_range] at hm; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; omega
      · intro m hm; rw [Finset.mem_range] at hm; simp [show k - (k - m) = m by omega]
    have hIci_ge : (∑ j ∈ Finset.Icc 1 k, (poissonMeasure (k : ℝ≥0)).real {k + j - 1}) +
        (poissonMeasure (k : ℝ≥0)).real {2 * k} ≤ (poissonMeasure (k : ℝ≥0)).real (Set.Ici k) := by
      have hsub : (Finset.Icc k (2 * k) : Set ℕ) ⊆ Set.Ici k := fun m hm ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_Ici] at hm ⊢; exact hm.1
      have hU_eq : (poissonMeasure (k : ℝ≥0)).real (Finset.Icc k (2 * k) : Set ℕ) =
          (∑ m ∈ Finset.Icc k (2 * k - 1), (poissonMeasure (k : ℝ≥0)).real {m}) +
            (poissonMeasure (k : ℝ≥0)).real {2 * k} := by
        have hIcc' : Finset.Icc k (2 * k) = insert (2 * k) (Finset.Icc k (2 * k - 1)) := by
          ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hU' : (Finset.Icc k (2 * k) : Set ℕ) = ⋃ m ∈ Finset.Icc k (2 * k), ({m} : Set ℕ) := by
          ext m; simp
        rw [hU', measureReal_biUnion_finset (s := Finset.Icc k (2 * k))
          (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun _ _ ↦ measurableSet_singleton _),
          hIcc', Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
      have hre : ∑ j ∈ Finset.Icc 1 k, (poissonMeasure (k : ℝ≥0)).real {k + j - 1} =
          ∑ m ∈ Finset.Icc k (2 * k - 1), (poissonMeasure (k : ℝ≥0)).real {m} := by
        refine Finset.sum_bij' (fun j _ ↦ k + j - 1) (fun m _ ↦ m + 1 - k) ?_ ?_ ?_ ?_
          (fun _ _ ↦ rfl)
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
        · intro j hj; rw [Finset.mem_Icc] at hj; omega
        · intro m hm; rw [Finset.mem_Icc] at hm; omega
      rw [hre, ← hU_eq]; exact measureReal_mono hsub
    have h2k_pos : 0 < (poissonMeasure (k : ℝ≥0)).real {2 * k} :=
      poissonMeasure_real_singleton_pos (2 * k) (by exact_mod_cast Nat.succ_pos k')
    have hlt : (poissonMeasure (k : ℝ≥0)).real (Set.Iio k) <
        (poissonMeasure (k : ℝ≥0)).real (Set.Ici k) := by
      rw [hIio]; exact lt_of_le_of_lt (Finset.sum_le_sum hterm) (by linarith)
    have hsum1 : (poissonMeasure (k : ℝ≥0)).real (Set.Iio k) +
        (poissonMeasure (k : ℝ≥0)).real (Set.Ici k) = 1 := by
      have hc : (Set.Ici k : Set ℕ)ᶜ = Set.Iio k := by ext m; simp
      rw [← hc, probReal_compl_eq_one_sub measurableSet_Ici]; ring
    linarith

/-- **Binomial median upper-tail inequality**: whenever `n * p = k` for `n, k : ℕ` and
`p : unitInterval`, `(1 / 2 : ℝ) < (binomial n p).real (Set.Ici k)`. -/
theorem binomial_real_Ici_gt_half_of_mul_eq {n k : ℕ} {p : unitInterval}
    (hmul : (n : ℝ) * (p : ℝ) = (k : ℝ)) :
    (1 / 2 : ℝ) < (binomial n p).real (Set.Ici k) := by
  cases k with
  | zero =>
    rw [show Set.Ici (0 : ℕ) = Set.univ by ext m; simp, probReal_univ]; norm_num
  | succ k' =>
    let k := k' + 1
    have hkn : k ≤ n := by
      have hp1 : (p : ℝ) ≤ 1 := p.2.2
      have hle : (k : ℝ) ≤ (n : ℝ) := by
        rw [← hmul]; exact mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) hp1
      exact_mod_cast hle
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k')
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos k') hkn)
    have hp_eq : p = Set.projIcc 0 1 zero_le_one ((k : ℝ) / (n : ℝ)) := by
      have hmem : (k : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hk_pos.le hn_pos.le, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hkn)⟩
      rw [Set.projIcc_of_mem zero_le_one hmem]
      exact Subtype.ext ((eq_div_iff hn_pos.ne').mpr (by rw [mul_comm]; exact hmul))
    let seq : ℕ → ℝ := fun m ↦
      (binomial (k + m) (Set.projIcc 0 1 zero_le_one ((k : ℝ) / ((k + m : ℕ) : ℝ)))).real
        (Set.Ici k)
    have hproj_eq (N : ℕ) (hN : k ≤ N) :
        (Set.projIcc 0 1 zero_le_one ((k : ℝ) / (N : ℝ)) : unitInterval) =
          ⟨(k : ℝ) / (N : ℝ), div_nonneg hk_pos.le (Nat.cast_nonneg N),
            (div_le_one (Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos k') hN))).mpr
              (Nat.cast_le.mpr hN)⟩ := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos k') hN)
      exact Set.projIcc_of_mem zero_le_one
        ⟨div_nonneg hk_pos.le hN_pos.le, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hN)⟩
    have hanti : StrictAnti seq := strictAnti_nat_of_succ_lt fun m ↦ by
      dsimp only [seq]
      rw [← add_assoc, hproj_eq (k + m + 1) (by omega), hproj_eq (k + m) (by omega)]
      exact binomial_real_Ici_div_strictAnti (Nat.succ_pos k') (Nat.le_add_right k m) _ _
    have htend :
        Filter.Tendsto seq Filter.atTop (nhds ((poissonMeasure (k : ℝ≥0)).real (Set.Ici k))) := by
      have hsum_tend : ∀ s : Finset ℕ, Filter.Tendsto (fun N : ℕ ↦
          ∑ m ∈ s, (N.choose m : ℝ) * ((k : ℝ) / N) ^ m * (1 - (k : ℝ) / N) ^ (N - m))
          Filter.atTop (nhds (∑ m ∈ s, (poissonMeasure (k : ℝ≥0)).real {m})) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          have hmul_tend : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * ((k : ℝ) / N)) Filter.atTop
              (nhds (k : ℝ)) :=
            tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ by
              have hN0 : (N : ℝ) ≠ 0 := by positivity
              field_simp [hN0]⟩)
          have ha_tend := tendsto_choose_mul_pow_of_tendsto_mul_atTop a hmul_tend
          rw [← NNReal.coe_natCast k, ← poissonMeasure_real_singleton (k : ℝ≥0) a] at ha_tend
          exact ha_tend.add ih
      have hIio_tend : Filter.Tendsto (fun N : ℕ ↦ 1 -
          ∑ m ∈ Finset.range k, (N.choose m : ℝ) * ((k : ℝ) / N) ^ m *
            (1 - (k : ℝ) / N) ^ (N - m)) Filter.atTop
          (nhds (1 - ∑ m ∈ Finset.range k, (poissonMeasure (k : ℝ≥0)).real {m})) :=
        tendsto_const_nhds.sub (hsum_tend (Finset.range k))
      rw [← measureReal_Ici_eq_one_sub_range k] at hIio_tend
      refine (hIio_tend.comp (Filter.tendsto_add_atTop_nat k)).congr'
        (Filter.Eventually.of_forall fun m ↦ ?_)
      dsimp only [Function.comp_def, seq]
      rw [show k + m = m + k from add_comm k m, measureReal_Ici_eq_one_sub_range k]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [binomial_real_singleton, hproj_eq (m + k) (Nat.le_add_left k m)]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkn
    have hle_lim : (poissonMeasure (k : ℝ≥0)).real (Set.Ici k) ≤ seq (d + 1) :=
      le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨d + 1, fun m hm ↦ hanti.antitone hm⟩)
    have hlt_seq : seq (d + 1) < seq d := hanti (Nat.lt_succ_self d)
    have hseq_d : seq d = (binomial n p).real (Set.Ici k) := by
      dsimp only [seq]; rw [← hd, hp_eq]
    linarith [poissonMeasure_real_Ici_gt_half k]

/-- **Binomial median lower-tail inequality**: whenever `n * p = k` for `n, k : ℕ` and
`p : unitInterval`, `(1 / 2 : ℝ) < (binomial n p).real (Set.Iic k)`. -/
theorem binomial_real_Iic_gt_half_of_mul_eq {n k : ℕ} {p : unitInterval}
    (hmul : (n : ℝ) * (p : ℝ) = (k : ℝ)) :
    (1 / 2 : ℝ) < (binomial n p).real (Set.Iic k) := by
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hkn : k ≤ n := by
    have hle : (k : ℝ) ≤ (n : ℝ) := by
      rw [← hmul]; exact mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) hp1
    exact_mod_cast hle
  have hbin (q : unitInterval) :
      binomial n q = (poissonSubsetMeasure (fun _ : Fin n ↦ q)).map Finset.card := by
    rw [poissonSubsetMeasure_const_binomial, Fintype.card_fin]
  have hcompl : (binomial n p).real (Set.Iic k) =
      (binomial n (unitInterval.symm p)).real (Set.Ici (n - k)) := by
    rw [hbin p, hbin (unitInterval.symm p),
      show (fun _ : Fin n ↦ unitInterval.symm p) =
        (fun i : Fin n ↦ unitInterval.symm ((fun _ : Fin n ↦ p) i)) from rfl,
      ← map_compl_poissonSubsetMeasure (fun _ : Fin n ↦ p),
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
      map_measureReal_apply (measurable_of_countable _) measurableSet_Iic,
      map_measureReal_apply (measurable_of_countable _) measurableSet_Ici]
    congr 1; ext s
    simp only [Set.mem_preimage, Function.comp_def, Set.mem_Iic, Set.mem_Ici, Finset.card_compl,
      Fintype.card_fin]
    have hle := s.card_le_univ; simp only [Fintype.card_fin] at hle; omega
  rw [hcompl]
  refine binomial_real_Ici_gt_half_of_mul_eq ?_
  rw [unitInterval.coe_symm_eq]; push_cast [Nat.cast_sub hkn]; linarith

private lemma card_le_of_sum_coe_eq {ι : Type*} [Fintype ι] {p : ι → unitInterval} {S : ℕ}
    (hsum : ∑ i, (p i : ℝ) = (S : ℝ)) : S ≤ Fintype.card ι := by
  have hle : (S : ℝ) ≤ (Fintype.card ι : ℝ) := by
    rw [← hsum]
    calc ∑ i : ι, (p i : ℝ) ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (p i).2.2
      _ = (Fintype.card ι : ℝ) := by simp
  exact_mod_cast hle

private lemma sum_coe_symm_eq {ι : Type*} [Fintype ι] {p : ι → unitInterval} {S : ℕ}
    (hsum : ∑ i, (p i : ℝ) = (S : ℝ)) :
    ∑ i, (unitInterval.symm (p i) : ℝ) = ((Fintype.card ι - S : ℕ) : ℝ) := by
  simp_rw [unitInterval.coe_symm_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, hsum]
  push_cast [Nat.cast_sub (card_le_of_sum_coe_eq hsum)]; rfl

private lemma elemPoly_tail_eq_sum_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ℕ) (r : ι → ℝ) :
    (∑ m ∈ Finset.Icc S (Fintype.card ι), poissonBinomialElemPoly m r) =
      ∑ A ∈ (Finset.univ : Finset (Finset ι)).filter (fun A ↦ S ≤ A.card),
        (∏ k ∈ A, r k) * ∏ k ∈ Aᶜ, (1 - r k) := by
  have hdef : ∀ m, poissonBinomialElemPoly m r =
      ∑ A ∈ (Finset.univ : Finset (Finset ι)).filter (fun A ↦ A.card = m),
        (∏ k ∈ A, r k) * ∏ k ∈ Aᶜ, (1 - r k) := fun m ↦ by
    rw [poissonBinomialElemPoly_def, Finset.powersetCard_eq_filter, Finset.powerset_univ]
  simp_rw [hdef]
  let F : Finset (Finset ι) := (Finset.univ : Finset (Finset ι)).filter (fun A ↦ S ≤ A.card)
  have hfib := (Finset.sum_fiberwise_of_maps_to (s := F) (t := Finset.Icc S (Fintype.card ι))
    (g := Finset.card) (f := fun A : Finset ι ↦ (∏ k ∈ A, r k) * ∏ k ∈ Aᶜ, (1 - r k))
    (fun A hA ↦ by
      rw [Finset.mem_filter] at hA; rw [Finset.mem_Icc]; exact ⟨hA.2, A.card_le_univ⟩)).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  · ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, F]
    exact Iff.intro (fun h ↦ And.intro (h ▸ (Finset.mem_Icc.mp hm).1) h) (fun h ↦ h.2)

private lemma elemPoly_tail_two_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ℕ) (r : ι → ℝ) {i j : ι} (hij : i ≠ j) (c : ℝ) :
    ∃ C₀ α : ℝ, ∀ t : ℝ,
      (∑ m ∈ Finset.Icc S (Fintype.card ι),
          poissonBinomialElemPoly m (Function.update (Function.update r j (c - t)) i t)) =
        C₀ + α * (t * (c - t)) := by
  let U : Finset ι := ({i, j} : Finset ι)ᶜ
  let wB : Finset ι → ℝ := fun B ↦ (∏ k ∈ B, r k) * ∏ k ∈ U \ B, (1 - r k)
  let a : Finset ι → ℝ := fun B ↦ if S ≤ B.card then 1 else 0
  let b : Finset ι → ℝ := fun B ↦ if S ≤ B.card + 1 then 1 else 0
  let d : Finset ι → ℝ := fun B ↦ if S ≤ B.card + 2 then 1 else 0
  refine ⟨∑ B ∈ U.powerset, wB B * (a B * (1 - c) + b B * c),
    ∑ B ∈ U.powerset, wB B * (a B - 2 * b B + d B), fun t ↦ ?_⟩
  let r' := Function.update (Function.update r j (c - t)) i t
  rw [elemPoly_tail_eq_sum_filter S r']
  let wA : Finset ι → ℝ := fun A ↦ (∏ k ∈ A, r' k) * ∏ k ∈ Aᶜ, (1 - r' k)
  have hU_mem : ∀ k, k ∈ U ↔ k ≠ i ∧ k ≠ j := fun k ↦ by simp [U]
  have hprod_s (s B : Finset ι) (hs : s ⊆ ({i, j} : Finset ι)) (hBU : B ⊆ U) :
      wA (s ∪ B) = wB B * ((∏ k ∈ s, r' k) * ∏ k ∈ ({i, j} : Finset ι) \ s, (1 - r' k)) := by
    have hr'_eq (k : ι) (hk : k ∈ U) : r' k = r k := by
      rw [hU_mem] at hk; simp [r', hk.1, hk.2]
    have hdisj1 : Disjoint s B := Finset.disjoint_left.mpr fun k hks hkB ↦ by
      have h1 := hU_mem k |>.mp (hBU hkB); have h2 := Finset.mem_insert.mp (hs hks)
      rcases h2 with rfl | h2' <;> simp_all
    have hsplitAc : (s ∪ B)ᶜ = (({i, j} : Finset ι) \ s) ∪ (U \ B) := by
      ext k; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, U]
      by_cases hks : k ∈ ({i, j} : Finset ι)
      · have hnotB : k ∉ B := fun hkB ↦ (Finset.mem_compl.mp (hBU hkB)) hks
        simp [hks, hnotB]
      · have hnot_s : k ∉ s := fun hk ↦ hks (hs hk)
        simp [hks, hnot_s]
    have hdisj2 : Disjoint (({i, j} : Finset ι) \ s) (U \ B) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦
        (Finset.mem_compl.mp (Finset.mem_sdiff.mp hk2).1) (Finset.mem_sdiff.mp hk1).1
    have hPB : ∏ k ∈ B, r' k = ∏ k ∈ B, r k :=
      Finset.prod_congr rfl fun k hk ↦ hr'_eq k (hBU hk)
    have hPUB : ∏ k ∈ U \ B, (1 - r' k) = ∏ k ∈ U \ B, (1 - r k) :=
      Finset.prod_congr rfl fun k hk ↦ by rw [hr'_eq k (Finset.mem_sdiff.mp hk).1]
    dsimp only [wA, wB]
    rw [Finset.prod_union hdisj1, hPB, hsplitAc, Finset.prod_union hdisj2, hPUB]; ring
  let F := (Finset.univ : Finset (Finset ι)).filter (fun A ↦ S ≤ A.card)
  have hsum_quarter (s : Finset ι) (hs : s ⊆ ({i, j} : Finset ι)) (P : Finset ι → Prop)
      [DecidablePred P] (hP : ∀ A, P A ↔ A ∩ {i, j} = s) :
      ∑ A ∈ F.filter P, wA A =
        ∑ B ∈ U.powerset, (if S ≤ B.card + s.card then 1 else 0) *
          (wB B * ((∏ k ∈ s, r' k) * ∏ k ∈ ({i, j} : Finset ι) \ s, (1 - r' k))) := by
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter (p := fun B : Finset ι ↦ S ≤ B.card + s.card)]
    refine Finset.sum_bij' (fun A _ ↦ A \ {i, j}) (fun B _ ↦ s ∪ B) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_filter] at hA
      have hPB := (hP A).mp hA.2
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun k hk ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hk).2, ?_⟩
      have hcard_eq : A.card = (A \ {i, j}).card + s.card := by
        rw [← hPB, add_comm, Finset.card_inter_add_card_sdiff]
      have hS := (Finset.mem_filter.mp hA.1).2
      omega
    · intro B hB
      rw [Finset.mem_filter, Finset.mem_powerset] at hB
      have hdisj : Disjoint s B := Finset.disjoint_left.mpr fun k hks hkB ↦
        (Finset.mem_compl.mp (hB.1 hkB)) (hs hks)
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _,
        by rw [Finset.card_union_of_disjoint hdisj, add_comm]; exact hB.2⟩, (hP (s ∪ B)).mpr ?_⟩
      ext k; simp only [Finset.mem_inter, Finset.mem_union]
      by_cases hks : k ∈ ({i, j} : Finset ι)
      · have hnotB : k ∉ B := fun hkB ↦ (Finset.mem_compl.mp (hB.1 hkB)) hks
        simp [hks, hnotB]
      · have hnots : k ∉ s := fun hk ↦ hks (hs hk)
        simp [hks, hnots]
    · intro A hA
      have hPB := (hP A).mp (Finset.mem_filter.mp hA).2
      rw [← hPB]; ext k; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    · intro B hB
      have hBU := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
      ext k; simp only [Finset.mem_sdiff, Finset.mem_union]
      by_cases hks : k ∈ ({i, j} : Finset ι)
      · have hnotB : k ∉ B := fun hkB ↦ (Finset.mem_compl.mp (hBU hkB)) hks
        simp [hks, hnotB]
      · have hnots : k ∉ s := fun hk ↦ hks (hs hk)
        simp [hks, hnots]
    · intro A hA
      have hBU : A \ {i, j} ⊆ U := fun k hk ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hk).2
      have hPB := (hP A).mp (Finset.mem_filter.mp hA).2
      have heq : s ∪ (A \ {i, j}) = A := by
        rw [← hPB]; ext k; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← heq, hprod_s s (A \ {i, j}) hs hBU, heq]
  have hsplitF : ∑ A ∈ F, wA A =
      ∑ A ∈ F.filter (fun A ↦ i ∉ A ∧ j ∉ A), wA A +
      ∑ A ∈ F.filter (fun A ↦ i ∈ A ∧ j ∉ A), wA A +
      ∑ A ∈ F.filter (fun A ↦ i ∉ A ∧ j ∈ A), wA A +
      ∑ A ∈ F.filter (fun A ↦ i ∈ A ∧ j ∈ A), wA A := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun A ↦ i ∈ A),
      ← Finset.sum_filter_add_sum_filter_not (F.filter (fun A ↦ i ∈ A)) (fun A ↦ j ∈ A),
      ← Finset.sum_filter_add_sum_filter_not (F.filter (fun A ↦ i ∉ A)) (fun A ↦ j ∈ A)]
    simp only [Finset.filter_filter]; ring
  have hP00 : ∀ A : Finset ι, (i ∉ A ∧ j ∉ A) ↔ A ∩ {i, j} = ∅ := fun A ↦ by
    rw [Finset.eq_empty_iff_forall_notMem]
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, not_and]
    exact ⟨fun ⟨hi, hj⟩ k hk ↦ by rintro (rfl | rfl); exacts [hi hk, hj hk],
      fun h ↦ ⟨fun hi ↦ h i hi (Or.inl rfl), fun hj ↦ h j hj (Or.inr rfl)⟩⟩
  have hP10 : ∀ A : Finset ι, (i ∈ A ∧ j ∉ A) ↔ A ∩ {i, j} = {i} := fun A ↦ by
    rw [Finset.ext_iff]; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hi, hj⟩ k ↦ ⟨fun ⟨hk, h⟩ ↦ h.resolve_right (fun hkj ↦ hj (hkj ▸ hk)),
        fun hk ↦ ⟨hk ▸ hi, Or.inl hk⟩⟩,
      fun h ↦ ⟨((h i).mpr rfl).1, fun hj ↦ hij.symm ((h j).mp ⟨hj, Or.inr rfl⟩)⟩⟩
  have hP01 : ∀ A : Finset ι, (i ∉ A ∧ j ∈ A) ↔ A ∩ {i, j} = {j} := fun A ↦ by
    rw [Finset.ext_iff]; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hi, hj⟩ k ↦ ⟨fun ⟨hk, h⟩ ↦ h.resolve_left (fun hki ↦ hi (hki ▸ hk)),
        fun hk ↦ ⟨hk ▸ hj, Or.inr hk⟩⟩,
      fun h ↦ ⟨fun hi ↦ hij ((h i).mp ⟨hi, Or.inl rfl⟩), ((h j).mpr rfl).1⟩⟩
  have hP11 : ∀ A : Finset ι, (i ∈ A ∧ j ∈ A) ↔ A ∩ {i, j} = {i, j} := fun A ↦ by
    rw [Finset.inter_eq_right, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  rw [hsplitF, hsum_quarter ∅ (Finset.empty_subset _) _ hP00, hsum_quarter {i} (by simp) _ hP10,
    hsum_quarter {j} (by simp) _ hP01, hsum_quarter {i, j} Subset.rfl _ hP11]
  have hdiff_i : ({i, j} : Finset ι) \ {i} = {j} := by
    ext k; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, h ▸ hij.symm⟩⟩
  have hdiff_j : ({i, j} : Finset ι) \ {j} = {i} := by
    ext k; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_right hne, fun h ↦ ⟨Or.inl h, h ▸ hij⟩⟩
  have hval0 : (∏ k ∈ (∅ : Finset ι), r' k) *
      ∏ k ∈ ({i, j} : Finset ι) \ ∅, (1 - r' k) = (1 - t) * (1 - (c - t)) := by
    rw [Finset.prod_empty, one_mul, Finset.sdiff_empty, Finset.prod_pair hij]; simp [r', hij.symm]
  have hvali : (∏ k ∈ ({i} : Finset ι), r' k) *
      ∏ k ∈ ({i, j} : Finset ι) \ {i}, (1 - r' k) = t * (1 - (c - t)) := by
    rw [Finset.prod_singleton, hdiff_i, Finset.prod_singleton]; simp [r', hij.symm]
  have hvalj : (∏ k ∈ ({j} : Finset ι), r' k) *
      ∏ k ∈ ({i, j} : Finset ι) \ {j}, (1 - r' k) = (1 - t) * (c - t) := by
    rw [Finset.prod_singleton, hdiff_j, Finset.prod_singleton]; simp [r', hij.symm, mul_comm]
  have hvalij : (∏ k ∈ ({i, j} : Finset ι), r' k) *
      ∏ k ∈ ({i, j} : Finset ι) \ {i, j}, (1 - r' k) = t * (c - t) := by
    rw [Finset.sdiff_self, Finset.prod_empty, mul_one, Finset.prod_pair hij]; simp [r', hij.symm]
  simp only [hval0, hvali, hvalj, hvalij, Finset.card_empty, Finset.card_singleton,
    Finset.card_pair hij, add_zero]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  dsimp only [a, b, d]
  by_cases hS0 : S ≤ B.card <;> by_cases hS1 : S ≤ B.card + 1 <;>
    by_cases hS2 : S ≤ B.card + 2 <;> simp [hS0, hS1, hS2] <;> ring

private lemma elemPoly_tail_two_coord_min_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ℕ) {r : ι → ℝ}
    (hrK : r ∈ (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1) ∩ {r : ι → ℝ | ∑ i, r i = (S : ℝ)})
    (hr_min : IsMinOn (fun x ↦ ∑ m ∈ Finset.Icc S (Fintype.card ι), poissonBinomialElemPoly m x)
      ((Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1) ∩ {r : ι → ℝ | ∑ i, r i = (S : ℝ)}) r)
    (hcnt_min : ∀ x ∈ (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1) ∩
        {r : ι → ℝ | ∑ i, r i = (S : ℝ)},
      (∑ m ∈ Finset.Icc S (Fintype.card ι), poissonBinomialElemPoly m x) =
        (∑ m ∈ Finset.Icc S (Fintype.card ι), poissonBinomialElemPoly m r) →
      (Finset.univ.filter fun k ↦ r k ∈ Set.Ioo (0 : ℝ) 1).card ≤
        (Finset.univ.filter fun k ↦ x k ∈ Set.Ioo (0 : ℝ) 1).card)
    {i j : ι} (hij : i ≠ j) (hi_open : r i ∈ Set.Ioo (0 : ℝ) 1)
    (hj_open : r j ∈ Set.Ioo (0 : ℝ) 1) : r i = r j := by
  by_contra hne
  let Φ : (ι → ℝ) → ℝ := fun x ↦ ∑ m ∈ Finset.Icc S (Fintype.card ι), poissonBinomialElemPoly m x
  let K : Set (ι → ℝ) :=
    (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1) ∩ {r : ι → ℝ | ∑ i, r i = (S : ℝ)}
  let c := r i + r j
  let rPath : ℝ → ι → ℝ := fun t ↦ Function.update (Function.update r j (c - t)) i t
  have hrPath_K : ∀ t ∈ Set.Icc (max 0 (c - 1)) (min 1 c), rPath t ∈ K := fun t ht ↦ by
    have ht0 : 0 ≤ t := (le_max_left 0 (c - 1)).trans ht.1
    have ht1 : t ≤ 1 := ht.2.trans (min_le_left 1 c)
    have hct0 : 0 ≤ c - t := sub_nonneg.mpr (ht.2.trans (min_le_right 1 c))
    have hct1 : c - t ≤ 1 := by have := (le_max_right 0 (c - 1)).trans ht.1; linarith
    refine ⟨fun k _ ↦ ?_, ?_⟩
    · by_cases hki : k = i
      · subst hki; simp [rPath, ht0, ht1]
      · by_cases hkj : k = j
        · subst hkj; simp [rPath, hki, hct0, hct1]
        · simp only [rPath, Function.update_of_ne hki, Function.update_of_ne hkj]
          exact hrK.1 k (Set.mem_univ k)
    · change ∑ k, rPath t k = (S : ℝ)
      have hsum_split : ∑ k, r k =
          r i + r j + ∑ k ∈ (Finset.univ.erase i).erase j, r k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        ring
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, rPath t k =
          ∑ k ∈ (Finset.univ.erase i).erase j, r k :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hk1 := Finset.mem_erase.mp hk; have hk2 := Finset.mem_erase.mp hk1.2
          simp [rPath, hk1.1, hk2.1]
      rw [show rPath t i = t by simp [rPath], show rPath t j = c - t by simp [rPath, hij.symm],
        hrest]
      have hsum_val : r i + r j + ∑ k ∈ (Finset.univ.erase i).erase j, r k = (S : ℝ) :=
        hsum_split.symm.trans hrK.2
      have hc : c = r i + r j := rfl
      linarith only [hsum_val, hc]
  obtain ⟨C₀, α, hquad⟩ := elemPoly_tail_two_coord S r hij c
  have hquad' (t : ℝ) : Φ (rPath t) = C₀ + α * (t * (c - t)) := hquad t
  let a := max (0 : ℝ) (c - 1); let b := min (1 : ℝ) c
  have ha_lt : a < r i := max_lt hi_open.1 (by linarith [hj_open.2])
  have hb_lt : r i < b := lt_min hi_open.2 (by linarith [hj_open.1])
  have hr_self : rPath (r i) = r := by
    ext k; by_cases hki : k = i
    · subst hki; simp [rPath]
    · by_cases hkj : k = j
      · subst hkj; simp [rPath, hki, c]
      · simp [rPath, hki, hkj]
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, ha_lt.le.trans hb_lt.le⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨ha_lt.le.trans hb_lt.le, le_rfl⟩
  have hmin_a : Φ r ≤ Φ (rPath a) := hr_min (hrPath_K a ha_mem)
  have hmin_b : Φ r ≤ Φ (rPath b) := hr_min (hrPath_K b hb_mem)
  rcases lt_trichotomy α 0 with hα | hα | hα
  · have hhalf_mem : c / 2 ∈ Set.Icc a b := ⟨max_le (by linarith [hi_open.1, hj_open.1])
      (by linarith [hi_open.2, hj_open.2]), le_min (by linarith [hi_open.2, hj_open.2])
      (by linarith [hi_open.1, hj_open.1])⟩
    have hmin_half : Φ r ≤ Φ (rPath (c / 2)) := hr_min (hrPath_K (c / 2) hhalf_mem)
    rw [← hr_self, hquad' (r i), hquad' (c / 2)] at hmin_half
    have hsq_pos : 0 < (r i - c / 2) ^ 2 :=
      sq_pos_of_ne_zero (fun h ↦ hne (by dsimp only [c] at h; linarith))
    have hneg : α * (r i - c / 2) ^ 2 < 0 := mul_neg_of_neg_of_pos hα hsq_pos
    have hdiff : α * (r i - c / 2) ^ 2 =
        (C₀ + α * (c / 2 * (c - c / 2))) - (C₀ + α * (r i * (c - r i))) := by ring
    linarith only [hmin_half, hneg, hdiff]
  · have hsub : (Finset.univ.filter fun k ↦ rPath a k ∈ Set.Ioo (0 : ℝ) 1) ⊂
        Finset.univ.filter fun k ↦ r k ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [Finset.ssubset_iff_of_subset]
      · have ha_not : rPath a i ∉ Set.Ioo (0 : ℝ) 1 ∨ rPath a j ∉ Set.Ioo (0 : ℝ) 1 := by
          rcases le_total 0 (c - 1) with hc1 | hc1
          · right; simp [rPath, hij.symm, a, max_eq_right hc1]
          · left; simp [rPath, a, max_eq_left hc1]
        rcases ha_not with hi_not | hj_not
        · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_open⟩,
            fun h ↦ hi_not (Finset.mem_filter.mp h).2⟩
        · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_open⟩,
            fun h ↦ hj_not (Finset.mem_filter.mp h).2⟩
      · intro k hk; rw [Finset.mem_filter] at hk ⊢; refine ⟨Finset.mem_univ k, ?_⟩
        by_cases hki : k = i
        · subst hki; exact hi_open
        · by_cases hkj : k = j
          · subst hkj; exact hj_open
          · simpa [rPath, hki, hkj] using hk.2
    have hΦ_a : Φ (rPath a) = Φ r := by
      calc Φ (rPath a) = C₀ + α * (a * (c - a)) := hquad' a
        _ = C₀ + α * (r i * (c - r i)) := by rw [hα, zero_mul, zero_mul]
        _ = Φ (rPath (r i)) := (hquad' (r i)).symm
        _ = Φ r := by rw [hr_self]
    exact absurd (Finset.card_lt_card hsub)
      (not_lt.mpr (hcnt_min (rPath a) (hrPath_K a ha_mem) hΦ_a))
  · have hba : 0 < b - a := sub_pos.mpr (ha_lt.trans hb_lt)
    have h1 : 0 < (b - a) * ((b - r i) * (r i - a)) :=
      mul_pos hba (mul_pos (sub_pos.mpr hb_lt) (sub_pos.mpr ha_lt))
    have hid : (b - a) * (r i * (c - r i)) - (b - r i) * (a * (c - a)) -
        (r i - a) * (b * (c - b)) = (b - a) * ((b - r i) * (r i - a)) := by ring
    rcases le_total (a * (c - a)) (b * (c - b)) with hle | hle
    · have hlt_a : a * (c - a) < r i * (c - r i) := by
        have hmul : (b - a) * (a * (c - a)) ≤ (b - r i) * (a * (c - a)) +
            (r i - a) * (b * (c - b)) := by
          have := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr ha_lt.le); linarith
        exact lt_of_mul_lt_mul_left (by linarith : (b - a) * (a * (c - a)) <
          (b - a) * (r i * (c - r i))) hba.le
      rw [← hr_self, hquad' (r i), hquad' a] at hmin_a
      have hpos_diff : 0 < α * (r i * (c - r i) - a * (c - a)) :=
        mul_pos hα (sub_pos.mpr hlt_a)
      linarith
    · have hlt_b : b * (c - b) < r i * (c - r i) := by
        have hmul : (b - a) * (b * (c - b)) ≤ (b - r i) * (a * (c - a)) +
            (r i - a) * (b * (c - b)) := by
          have := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hb_lt.le); linarith
        exact lt_of_mul_lt_mul_left (by linarith : (b - a) * (b * (c - b)) <
          (b - a) * (r i * (c - r i))) hba.le
      rw [← hr_self, hquad' (r i), hquad' b] at hmin_b
      have hpos_diff : 0 < α * (r i * (c - r i) - b * (c - b)) :=
        mul_pos hα (sub_pos.mpr hlt_b)
      linarith

/-- **Jogdeo–Samuels Theorem 3.2** (upper tail): for any finite index set `ι`, success
probabilities `p : ι → unitInterval`, and integer `S : ℕ` with `∑ i, (p i : ℝ) = S`,
`(1 / 2 : ℝ) < (TauCeti.Probability.poissonBinomialMeasure p).real (Set.Ici S)`. -/
theorem poissonBinomialMeasure_real_Ici_gt_half_of_sum_eq {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) {S : ℕ} (hsum : ∑ i, (p i : ℝ) = (S : ℝ)) :
    (1 / 2 : ℝ) < (TauCeti.Probability.poissonBinomialMeasure p).real (Set.Ici S) := by
  classical
  let Φ : (ι → ℝ) → ℝ := fun r ↦ ∑ m ∈ Finset.Icc S (Fintype.card ι), poissonBinomialElemPoly m r
  have hΦ_eq (q : ι → unitInterval) :
      (TauCeti.Probability.poissonBinomialMeasure q).real (Set.Ici S) = Φ (fun i ↦ (q i : ℝ)) := by
    rw [measureReal_Ici_eq_Icc_of_Iic (TauCeti.Probability.poissonBinomialMeasure_Iic_card q) S]
    exact Finset.sum_congr rfl fun m _ ↦ poissonBinomialMeasure_real_singleton_eq_elemPoly q m
  rw [hΦ_eq p]
  let K : Set (ι → ℝ) :=
    (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1) ∩ {r : ι → ℝ | ∑ i, r i = (S : ℝ)}
  have hK_compact : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  have hp_mem : (fun i ↦ (p i : ℝ)) ∈ K := ⟨fun i _ ↦ (p i).2, hsum⟩
  have hΦ_cont : Continuous Φ := by simp only [Φ, poissonBinomialElemPoly_def]; fun_prop
  obtain ⟨r₁, _, hr₁_min⟩ := hK_compact.exists_isMinOn ⟨_, hp_mem⟩ hΦ_cont.continuousOn
  let countOpen : (ι → ℝ) → ℕ := fun r ↦ (Finset.univ.filter fun i ↦ r i ∈ Set.Ioo (0 : ℝ) 1).card
  have hex_min : ∃ n : ℕ, ∃ r ∈ K, Φ r = Φ r₁ ∧ countOpen r = n :=
    ⟨countOpen r₁, r₁, ‹_›, rfl, rfl⟩
  obtain ⟨r, hrK, hr_eq, hr_cnt⟩ := Nat.find_spec hex_min
  have hr_min : IsMinOn Φ K r := fun s hs ↦ by rw [hr_eq]; exact hr₁_min hs
  have hcnt_min : ∀ x ∈ K, Φ x = Φ r → countOpen r ≤ countOpen x := fun x hx hΦx ↦
    hr_cnt ▸ Nat.find_min' hex_min ⟨x, hx, hΦx.trans hr_eq, rfl⟩
  have hall_eq : ∀ i j : ι, i ≠ j → r i ∈ Set.Ioo (0 : ℝ) 1 → r j ∈ Set.Ioo (0 : ℝ) 1 →
      r i = r j :=
    fun _ _ hij hi hj ↦ elemPoly_tail_two_coord_min_eq S hrK hr_min hcnt_min hij hi hj
  refine lt_of_lt_of_le ?_ (hr_min hp_mem)
  let I₁ : Finset ι := Finset.univ.filter fun i ↦ r i = 1
  let Im : Finset ι := Finset.univ.filter fun i ↦ r i ∈ Set.Ioo (0 : ℝ) 1
  have hpart : ∀ i, r i = 0 ∨ r i = 1 ∨ r i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
    have hi := hrK.1 i (Set.mem_univ i)
    rcases eq_or_lt_of_le hi.1 with h0 | h0
    · exact Or.inl h0.symm
    · rcases eq_or_lt_of_le hi.2 with h1 | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨h0, h1⟩)
  dsimp only [Φ]
  rw [elemPoly_tail_eq_sum_filter]
  have hterm_nonneg : ∀ A ∈ (Finset.univ : Finset (Finset ι)).filter (fun A ↦ S ≤ A.card),
      0 ≤ (∏ k ∈ A, r k) * ∏ k ∈ Aᶜ, (1 - r k) := fun A _ ↦
    mul_nonneg (Finset.prod_nonneg fun k _ ↦ (hrK.1 k (Set.mem_univ k)).1)
      (Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (hrK.1 k (Set.mem_univ k)).2)
  by_cases hIm : Im.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hIm
    let q := r i₀
    have hq_open : q ∈ Set.Ioo (0 : ℝ) 1 := (Finset.mem_filter.mp hi₀).2
    have hIm_eq : ∀ i ∈ Im, r i = q := fun i hi ↦ by
      by_cases hii₀ : i = i₀
      · subst hii₀; rfl
      · exact hall_eq i i₀ hii₀ (Finset.mem_filter.mp hi).2 hq_open
    have hdisj_I1_Im : Disjoint I₁ Im := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      linarith only [h1', h2'.1, h2'.2]
    have hsum_r : (I₁.card : ℝ) + (Im.card : ℝ) * q = (S : ℝ) := by
      have hsum_eq : ∑ i : ι, r i = ∑ i ∈ I₁ ∪ Im, r i := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hnot ↦ ?_
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hnot
        rcases hpart i with h0 | h1 | hopen
        · exact h0
        · exact absurd (Or.inl ⟨Finset.mem_univ i, h1⟩) hnot
        · exact absurd (Or.inr ⟨Finset.mem_univ i, hopen⟩) hnot
      have hI1_sum : ∑ i ∈ I₁, r i = (I₁.card : ℝ) := by
        have hcongr : ∑ i ∈ I₁, r i = ∑ _ ∈ I₁, (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hIm_sum : ∑ i ∈ Im, r i = (Im.card : ℝ) * q := by
        have hcongr : ∑ i ∈ Im, r i = ∑ _ ∈ Im, q := Finset.sum_congr rfl hIm_eq
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [← hrK.2, hsum_eq, Finset.sum_union hdisj_I1_Im, hI1_sum, hIm_sum]
    let k := S - I₁.card
    have hI₁_lt : I₁.card < S := by
      have hpos : 0 < (Im.card : ℝ) * q :=
        mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, hi₀⟩)) hq_open.1
      exact_mod_cast (by linarith : (I₁.card : ℝ) < (S : ℝ))
    have hmul_eq : (Im.card : ℝ) * q = (k : ℝ) := by
      dsimp only [k]; rw [Nat.cast_sub hI₁_lt.le]; linarith
    let mapB : Finset ι → Finset ι := fun B ↦ I₁ ∪ B
    have hsub_sum :
        ∑ B ∈ Im.powerset.filter (fun B ↦ k ≤ B.card), q ^ B.card * (1 - q) ^ (Im.card - B.card) ≤
          ∑ A ∈ (Finset.univ : Finset (Finset ι)).filter (fun A ↦ S ≤ A.card),
            (∏ m ∈ A, r m) * ∏ m ∈ Aᶜ, (1 - r m) := by
      have hsum_img :
          ∑ B ∈ Im.powerset.filter (fun B ↦ k ≤ B.card), q ^ B.card * (1 - q) ^ (Im.card - B.card) =
            ∑ A ∈ (Im.powerset.filter (fun B ↦ k ≤ B.card)).image mapB,
              (∏ m ∈ A, r m) * ∏ m ∈ Aᶜ, (1 - r m) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun B hB ↦ ?_
          rw [Finset.mem_filter, Finset.mem_powerset] at hB
          have hdisj : Disjoint I₁ B := hdisj_I1_Im.mono_right hB.1
          have hprod1 : ∏ m ∈ mapB B, r m = q ^ B.card := by
            dsimp only [mapB]; rw [Finset.prod_union hdisj,
              Finset.prod_congr rfl fun m hm ↦ (Finset.mem_filter.mp hm).2, Finset.prod_const_one,
              one_mul, Finset.prod_congr rfl fun m hm ↦ hIm_eq m (hB.1 hm), Finset.prod_const]
          have hprod2 : ∏ m ∈ (mapB B)ᶜ, (1 - r m) = (1 - q) ^ (Im.card - B.card) := by
            have hsub_c : Im \ B ⊆ (mapB B)ᶜ := fun m hm ↦ by
              rw [Finset.mem_compl]; rw [Finset.mem_sdiff] at hm
              simp only [mapB, Finset.mem_union, not_or]
              exact ⟨fun h1 ↦ Finset.disjoint_left.mp hdisj_I1_Im h1 hm.1, hm.2⟩
            rw [← Finset.prod_sdiff hsub_c]
            have hrest : ∏ m ∈ (mapB B)ᶜ \ (Im \ B), (1 - r m) = 1 :=
              Finset.prod_eq_one fun m hm ↦ by
                rw [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_sdiff] at hm
                rcases hpart m with h0 | h1 | hopen
                · simp [h0]
                · exact False.elim (hm.1 (Finset.mem_union_left B
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h1⟩)))
                · exact False.elim (hm.2 ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ m, hopen⟩,
                    fun hmB ↦ hm.1 (Finset.mem_union_right I₁ hmB)⟩)
            rw [hrest, one_mul, Finset.prod_congr rfl fun m hm ↦ by
              rw [hIm_eq m (Finset.mem_sdiff.mp hm).1], Finset.prod_const,
              Finset.card_sdiff_of_subset hB.1]
          rw [hprod1, hprod2]
        · intro B₁ hB₁ B₂ hB₂ heq
          have hd1 := hdisj_I1_Im.mono_right (Finset.mem_powerset.mp (Finset.mem_filter.mp hB₁).1)
          have hd2 := hdisj_I1_Im.mono_right (Finset.mem_powerset.mp (Finset.mem_filter.mp hB₂).1)
          have h1 : (I₁ ∪ B₁) \ I₁ = B₁ := Finset.union_sdiff_cancel_left hd1
          have h2 : (I₁ ∪ B₂) \ I₁ = B₂ := Finset.union_sdiff_cancel_left hd2
          simpa [mapB, h1, h2] using congrArg (· \ I₁) heq
      rw [hsum_img]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun A hA ↦ ?_) (fun A hA _ ↦ hterm_nonneg A hA)
      rw [Finset.mem_image] at hA; obtain ⟨B, hB, rfl⟩ := hA
      rw [Finset.mem_filter, Finset.mem_powerset] at hB
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [mapB]; rw [Finset.card_union_of_disjoint (hdisj_I1_Im.mono_right hB.1)]; omega
    have hbin_eq :
        ∑ B ∈ Im.powerset.filter (fun B ↦ k ≤ B.card), q ^ B.card * (1 - q) ^ (Im.card - B.card) =
          (binomial Im.card ⟨q, hq_open.1.le, hq_open.2.le⟩).real (Set.Ici k) := by
      rw [binomial_real_Ici_eq, binomTailPoly]
      have hfib := (Finset.sum_fiberwise_of_maps_to
        (s := Im.powerset.filter (fun B ↦ k ≤ B.card)) (t := Finset.Icc k Im.card)
        (g := Finset.card) (f := fun B : Finset ι ↦ q ^ B.card * (1 - q) ^ (Im.card - B.card))
        (fun B hB ↦ by
          rw [Finset.mem_filter, Finset.mem_powerset] at hB
          rw [Finset.mem_Icc]; exact ⟨hB.2, Finset.card_le_card hB.1⟩)).symm
      rw [hfib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hfilt : (Im.powerset.filter (fun B ↦ k ≤ B.card)).filter (fun B ↦ B.card = m) =
          Im.powersetCard m := by
        ext B
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        have hm' := Finset.mem_Icc.mp hm
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hm'.1⟩, h2⟩⟩
      rw [hfilt, Finset.sum_congr rfl fun B hB ↦ by rw [(Finset.mem_powersetCard.mp hB).2],
        Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      dsimp only [Subtype.coe_mk]; ring
    rw [hbin_eq] at hsub_sum
    exact (binomial_real_Ici_gt_half_of_mul_eq hmul_eq).trans_le hsub_sum
  · have hIm0 : ∀ i, r i = 0 ∨ r i = 1 := fun i ↦ by
      rcases hpart i with h0 | h1 | hopen
      · exact Or.inl h0
      · exact Or.inr h1
      · exact False.elim (hIm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hopen⟩⟩)
    have hI₁_card : I₁.card = S := by
      have hsum_eq : ∑ i : ι, r i = (I₁.card : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ r i = 1)]
        have hI1_def : Finset.univ.filter (fun i ↦ r i = 1) = I₁ := rfl
        have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ r i = 1), r i = (I₁.card : ℝ) := by
          rw [hI1_def, Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2,
            Finset.sum_const, nsmul_eq_mul, mul_one]
        have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ r i ≠ 1), r i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have := (Finset.mem_filter.mp hi).2
            rcases hIm0 i with h0 | h1'; exacts [h0, absurd h1' this]
        rw [h1, h2, add_zero]
      exact_mod_cast (hsum_eq.symm.trans hrK.2)
    have hmem : I₁ ∈ (Finset.univ : Finset (Finset ι)).filter (fun A ↦ S ≤ A.card) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ I₁, hI₁_card.ge⟩
    have hone : (∏ k ∈ I₁, r k) * ∏ k ∈ I₁ᶜ, (1 - r k) = 1 := by
      have h1 : ∏ k ∈ I₁, r k = 1 := Finset.prod_eq_one fun k hk ↦ (Finset.mem_filter.mp hk).2
      have h2 : ∏ k ∈ I₁ᶜ, (1 - r k) = 1 := Finset.prod_eq_one fun k hk ↦ by
        have hne : r k ≠ 1 := fun h ↦
          (Finset.mem_compl.mp hk) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
        rcases hIm0 k with h0 | h1'
        · simp [h0]
        · exact absurd h1' hne
      rw [h1, h2, one_mul]
    have hle1 : (1 : ℝ) ≤ ∑ A ∈ (Finset.univ : Finset (Finset ι)).filter (fun A ↦ S ≤ A.card),
        (∏ k ∈ A, r k) * ∏ k ∈ Aᶜ, (1 - r k) := by
      conv_lhs => rw [← hone]
      exact Finset.single_le_sum hterm_nonneg hmem
    linarith

/-- **Jogdeo–Samuels Theorem 3.2** (lower tail): for any finite index set `ι`, success
probabilities `p : ι → unitInterval`, and integer `S : ℕ` with `∑ i, (p i : ℝ) = S`,
`(1 / 2 : ℝ) < (TauCeti.Probability.poissonBinomialMeasure p).real (Set.Iic S)`. -/
theorem poissonBinomialMeasure_real_Iic_gt_half_of_sum_eq {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) {S : ℕ} (hsum : ∑ i, (p i : ℝ) = (S : ℝ)) :
    (1 / 2 : ℝ) < (TauCeti.Probability.poissonBinomialMeasure p).real (Set.Iic S) := by
  classical
  have hcompl : (TauCeti.Probability.poissonBinomialMeasure p).real (Set.Iic S) =
      (TauCeti.Probability.poissonBinomialMeasure (fun i ↦ unitInterval.symm (p i))).real
        (Set.Ici (Fintype.card ι - S)) := by
    rw [← map_card_poissonSubsetMeasure p, ← map_card_poissonSubsetMeasure _,
      ← map_compl_poissonSubsetMeasure p,
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
      map_measureReal_apply (measurable_of_countable _) measurableSet_Iic,
      map_measureReal_apply (measurable_of_countable _) measurableSet_Ici]
    congr 1; ext s
    simp only [Set.mem_preimage, Function.comp_def, Set.mem_Iic, Set.mem_Ici, Finset.card_compl]
    have hle := s.card_le_univ; omega
  rw [hcompl]
  exact poissonBinomialMeasure_real_Ici_gt_half_of_sum_eq _ (sum_coe_symm_eq hsum)

/-- Subset-model form of Jogdeo–Samuels' upper-tail median bound:
`(1 / 2 : ℝ) < (poissonSubsetMeasure p).real {s | S ≤ s.card}`. -/
theorem poissonSubsetMeasure_real_card_ge_gt_half_of_sum_eq {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) {S : ℕ} (hsum : ∑ i, (p i : ℝ) = (S : ℝ)) :
    (1 / 2 : ℝ) < (poissonSubsetMeasure p).real {s : Finset ι | S ≤ s.card} := by
  have h := poissonBinomialMeasure_real_Ici_gt_half_of_sum_eq p hsum
  rwa [← map_card_poissonSubsetMeasure p,
    map_measureReal_apply (measurable_of_countable _) measurableSet_Ici] at h

/-- Subset-model form of Jogdeo–Samuels' lower-tail median bound:
`(1 / 2 : ℝ) < (poissonSubsetMeasure p).real {s | s.card ≤ S}`. -/
theorem poissonSubsetMeasure_real_card_le_gt_half_of_sum_eq {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) {S : ℕ} (hsum : ∑ i, (p i : ℝ) = (S : ℝ)) :
    (1 / 2 : ℝ) < (poissonSubsetMeasure p).real {s : Finset ι | s.card ≤ S} := by
  classical
  have hcompl : (poissonSubsetMeasure p).real {s : Finset ι | s.card ≤ S} =
      (poissonSubsetMeasure (fun i ↦ unitInterval.symm (p i))).real
        {s : Finset ι | Fintype.card ι - S ≤ s.card} := by
    rw [← map_compl_poissonSubsetMeasure p,
      map_measureReal_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
    congr 1; ext s; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.card_compl]
    have hle := s.card_le_univ; omega
  rw [hcompl]
  exact poissonSubsetMeasure_real_card_ge_gt_half_of_sum_eq _ (sum_coe_symm_eq hsum)

end JogdeoSamuels

/-! ### Monotone and antitone Poissonisation -/

section Poissonisation

variable {ι : Type*} [Fintype ι]

/-- **Monotone Poissonisation inequality** for nonnegative monotone
observables: if `∑ i, (p i : ℝ) = S`, then
`∫ s, f s ∂rejectiveMeasure p S ≤ 2 * ∫ s, f s ∂poissonSubsetMeasure p`. -/
theorem integral_rejectiveMeasure_le_two_mul_poissonSubsetMeasure_of_monotone
    {p : ι → unitInterval} {S : ℕ} (hsum : ∑ i, (p i : ℝ) = (S : ℝ))
    {f : Finset ι → ℝ} (hf : Monotone f) (hf_nonneg : ∀ s, 0 ≤ f s) :
    ∫ s, f s ∂rejectiveMeasure p S ≤ 2 * ∫ s, f s ∂poissonSubsetMeasure p := by
  have hS_nz := poissonSubsetMeasure_card_ne_zero_of_sum_eq hsum
  have hpS := isProbabilityMeasure_rejectiveMeasure hS_nz
  have hES_nonneg : 0 ≤ ∫ s, f s ∂rejectiveMeasure p S := integral_nonneg fun s ↦ hf_nonneg s
  have htot := integral_poissonSubsetMeasure_eq_sum_rejectiveMeasure p f
  have hterm_nonneg : ∀ k ∈ Finset.range (Fintype.card ι + 1),
      0 ≤ (poissonSubsetMeasure p).real {s | s.card = k} * ∫ s, f s ∂rejectiveMeasure p k :=
    fun k _ ↦ mul_nonneg measureReal_nonneg (integral_nonneg fun s ↦ hf_nonneg s)
  have hsub : Finset.Icc S (Fintype.card ι) ⊆ Finset.range (Fintype.card ι + 1) := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
  have hge1 :
      ∑ k ∈ Finset.Icc S (Fintype.card ι),
          (poissonSubsetMeasure p).real {s | s.card = k} * ∫ s, f s ∂rejectiveMeasure p k ≤
        ∫ s, f s ∂poissonSubsetMeasure p := by
    rw [htot]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ hterm_nonneg k hk
  have hge2 :
      ∑ k ∈ Finset.Icc S (Fintype.card ι),
          (poissonSubsetMeasure p).real {s | s.card = k} * ∫ s, f s ∂rejectiveMeasure p S ≤
        ∑ k ∈ Finset.Icc S (Fintype.card ι),
          (poissonSubsetMeasure p).real {s | s.card = k} * ∫ s, f s ∂rejectiveMeasure p k := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    by_cases hk0 : poissonSubsetMeasure p {s : Finset ι | s.card = k} = 0
    · simp [measureReal_def, hk0]
    · exact mul_le_mul_of_nonneg_left
        (integral_rejectiveMeasure_le_of_le_of_monotone (Finset.mem_Icc.mp hk).1 hS_nz hk0 hf)
        measureReal_nonneg
  have hsum_card :
      ∑ k ∈ Finset.Icc S (Fintype.card ι), (poissonSubsetMeasure p).real {s | s.card = k} =
        (poissonSubsetMeasure p).real {s : Finset ι | S ≤ s.card} := by
    have hU : {s : Finset ι | S ≤ s.card} =
        ⋃ k ∈ Finset.Icc S (Fintype.card ι), {s : Finset ι | s.card = k} := by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
      exact ⟨fun hs ↦ ⟨s.card, ⟨hs, s.card_le_univ⟩, rfl⟩, fun ⟨k, hk, hsk⟩ ↦ hsk ▸ hk.1⟩
    rw [hU, measureReal_biUnion_finset (s := Finset.Icc S (Fintype.card ι))
      (fun a _ b _ hab ↦ Set.disjoint_left.mpr fun s hs1 hs2 ↦
        hab ((Set.mem_ofPred_eq.mp hs1).symm.trans (Set.mem_ofPred_eq.mp hs2)))
      (fun _ _ ↦ (Set.to_countable _).measurableSet) (fun _ _ ↦ measure_ne_top _ _)]
  rw [← Finset.sum_mul, hsum_card] at hge2
  have hhalf := (poissonSubsetMeasure_real_card_ge_gt_half_of_sum_eq p hsum).le
  have hle_half : (1 / 2 : ℝ) * ∫ s, f s ∂rejectiveMeasure p S ≤
      (poissonSubsetMeasure p).real {s : Finset ι | S ≤ s.card} *
        ∫ s, f s ∂rejectiveMeasure p S :=
    mul_le_mul_of_nonneg_right hhalf hES_nonneg
  linarith

/-- **Antitone Poissonisation inequality** for nonnegative antitone observables:
if `∑ i, (p i : ℝ) = S`, then
`∫ s, f s ∂rejectiveMeasure p S ≤ 2 * ∫ s, f s ∂poissonSubsetMeasure p`. -/
theorem integral_rejectiveMeasure_le_two_mul_poissonSubsetMeasure_of_antitone
    {p : ι → unitInterval} {S : ℕ} (hsum : ∑ i, (p i : ℝ) = (S : ℝ))
    {f : Finset ι → ℝ} (hf : Antitone f) (hf_nonneg : ∀ s, 0 ≤ f s) :
    ∫ s, f s ∂rejectiveMeasure p S ≤ 2 * ∫ s, f s ∂poissonSubsetMeasure p := by
  classical
  have hS_le : S ≤ Fintype.card ι := card_le_of_sum_coe_eq hsum
  have hf_comp : Monotone (fun s : Finset ι ↦ f sᶜ) := fun s t hst ↦ hf (compl_le_compl hst)
  have hmain := integral_rejectiveMeasure_le_two_mul_poissonSubsetMeasure_of_monotone
    (sum_coe_symm_eq hsum) hf_comp (fun s ↦ hf_nonneg sᶜ)
  have hL : ∫ s, f s ∂rejectiveMeasure p S =
      ∫ s, f sᶜ ∂rejectiveMeasure (fun i ↦ unitInterval.symm (p i)) (Fintype.card ι - S) := by
    rw [← map_compl_rejectiveMeasure p hS_le, integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by simp [compl_compl])
  have hR : ∫ s, f s ∂poissonSubsetMeasure p =
      ∫ s, f sᶜ ∂poissonSubsetMeasure (fun i ↦ unitInterval.symm (p i)) := by
    rw [← map_compl_poissonSubsetMeasure p, integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by simp [compl_compl])
  rw [hL, hR]; exact hmain

/-- **Monotone Poissonisation inequality for increasing events**:
if `∑ i, (p i : ℝ) = S` and `IsUpperSet E`, then
`(rejectiveMeasure p S).real E ≤ 2 * (poissonSubsetMeasure p).real E`. -/
theorem rejectiveMeasure_real_le_two_mul_poissonSubsetMeasure_of_isUpperSet
    {p : ι → unitInterval} {S : ℕ} (hsum : ∑ i, (p i : ℝ) = (S : ℝ))
    {E : Set (Finset ι)} (hE : IsUpperSet E) :
    (rejectiveMeasure p S).real E ≤ 2 * (poissonSubsetMeasure p).real E := by
  have hpS := isProbabilityMeasure_rejectiveMeasure_of_sum_eq hsum
  have hmono : Monotone (E.indicator (1 : Finset ι → ℝ)) := fun s t hst ↦ by
    by_cases hs : s ∈ E
    · simp [hs, hE hst hs]
    · by_cases ht : t ∈ E <;> simp [hs, ht]
  simpa only [integral_indicator_one (Set.to_countable E).measurableSet] using
    integral_rejectiveMeasure_le_two_mul_poissonSubsetMeasure_of_monotone hsum hmono
      (fun s ↦ by by_cases hs : s ∈ E <;> simp [hs])

/-- **Antitone Poissonisation inequality for decreasing events**: if `∑ i, (p i : ℝ) = S` and
`IsLowerSet E`, then `(rejectiveMeasure p S).real E ≤ 2 * (poissonSubsetMeasure p).real E`. -/
theorem rejectiveMeasure_real_le_two_mul_poissonSubsetMeasure_of_isLowerSet
    {p : ι → unitInterval} {S : ℕ} (hsum : ∑ i, (p i : ℝ) = (S : ℝ))
    {E : Set (Finset ι)} (hE : IsLowerSet E) :
    (rejectiveMeasure p S).real E ≤ 2 * (poissonSubsetMeasure p).real E := by
  have hpS := isProbabilityMeasure_rejectiveMeasure_of_sum_eq hsum
  have hanti : Antitone (E.indicator (1 : Finset ι → ℝ)) := fun s t hst ↦ by
    by_cases ht : t ∈ E
    · simp [ht, hE hst ht]
    · by_cases hs : s ∈ E <;> simp [hs, ht]
  simpa only [integral_indicator_one (Set.to_countable E).measurableSet] using
    integral_rejectiveMeasure_le_two_mul_poissonSubsetMeasure_of_antitone hsum hanti
      (fun s ↦ by by_cases hs : s ∈ E <;> simp [hs])

end Poissonisation

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete positive witness on `Fin 2` for strict Harris–FKG correlation on `Finset (Fin 2)`. -/
theorem exists_nontrivial_poissonSubsetMeasure_strict_fkg_witness :
    ∃ (p : Fin 2 → unitInterval) (E₁ E₂ : Set (Finset (Fin 2))),
      IsUpperSet E₁ ∧ IsUpperSet E₂ ∧
      (poissonSubsetMeasure p).real E₁ * (poissonSubsetMeasure p).real E₂ <
        (poissonSubsetMeasure p).real (E₁ ∩ E₂) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Fin 2 → unitInterval := fun _ ↦ half
  let E₁ : Set (Finset (Fin 2)) := {s | (0 : Fin 2) ∈ s}
  let E₂ : Set (Finset (Fin 2)) := {s | (0 : Fin 2) ∈ s ∧ (1 : Fin 2) ∈ s}
  refine ⟨p, E₁, E₂, fun _ _ hst hs ↦ hst hs, fun _ _ hst hs ↦ ⟨hst hs.1, hst hs.2⟩, ?_⟩
  have hE₂_sing : E₂ = {Finset.univ} := by
    ext s; simp only [E₂, Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.ext_iff,
      Fin.forall_fin_two]
    simp
  have hE₁₂ : E₁ ∩ E₂ = E₂ := Set.inter_eq_right.mpr fun _ h ↦ h.1
  have h1 : (poissonSubsetMeasure p).real E₁ = 1 / 2 := by
    have hc := hasLaw_indicator_poissonSubsetMeasure p (0 : Fin 2)
    have hpre : E₁ =
        (fun s : Finset (Fin 2) ↦ if (0 : Fin 2) ∈ s then (1 : ℕ) else 0) ⁻¹' {1} := by
      ext s; simp [E₁]
    rw [hpre, ← map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton (1 : ℕ)),
      hc.map_eq, bernoulliMeasure_real_apply_of_mem_of_notMem half (measurableSet_singleton 1) rfl
        (by simp)]
  have h2 : (poissonSubsetMeasure p).real E₂ = 1 / 4 := by
    rw [hE₂_sing, poissonSubsetMeasure_real_singleton,
      TauCeti.Probability.poissonBinomialWeight_def]
    simp [p, half]; norm_num
  rw [hE₁₂, h1, h2]; norm_num

/-- Concrete positive witness on `Fin 2` for strict conditional monotonicity of
`rejectiveMeasure p T` between `T = 0` and `T = 1`. -/
theorem exists_nontrivial_rejectiveMeasure_strict_mono_witness :
    ∃ (p : Fin 2 → unitInterval) (E : Set (Finset (Fin 2))),
      poissonSubsetMeasure p {s | s.card = 0} ≠ 0 ∧ poissonSubsetMeasure p {s | s.card = 1} ≠ 0 ∧
      IsUpperSet E ∧ (rejectiveMeasure p 0).real E < (rejectiveMeasure p 1).real E := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Fin 2 → unitInterval := fun _ ↦ half
  let E : Set (Finset (Fin 2)) := {s | (0 : Fin 2) ∈ s}
  have h0 : poissonSubsetMeasure p {s | s.card = 0} ≠ 0 := by
    rw [poissonSubsetMeasure_card_ne_zero_iff,
      Finset.filter_eq_empty_iff.mpr (fun i _ h ↦ by
        have := congrArg Subtype.val h; norm_num [p, half] at this),
      Finset.filter_true_of_mem (fun i _ h ↦ by
        have := congrArg Subtype.val h; norm_num [p, half] at this)]
    simp
  have h1 : poissonSubsetMeasure p {s | s.card = 1} ≠ 0 :=
    poissonSubsetMeasure_card_ne_zero_of_sum_eq (by simp [p, half])
  refine ⟨p, E, h0, h1, fun _ _ hst hs ↦ hst hs, ?_⟩
  have hE0 : (rejectiveMeasure p 0).real E = 0 := by
    rw [rejectiveMeasure_real_apply, show ({s : Finset (Fin 2) | s.card = 0} ∩ E) = ∅ by
      ext s; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and, Finset.card_eq_zero]; rintro rfl; simp [E]]
    simp
  have hE1 : 0 < (rejectiveMeasure p 1).real E := by
    have hsub : ({({(0 : Fin 2)})} : Set (Finset (Fin 2))) ⊆ E :=
      Set.singleton_subset_iff.mpr (by simp [E])
    refine lt_of_lt_of_le ?_ (measureReal_mono hsub)
    rw [rejectiveMeasure_real_singleton_of_card_eq p (by simp)]
    refine div_pos ?_ (ENNReal.toReal_pos h1 (measure_ne_top _ _))
    have hw : TauCeti.Probability.poissonBinomialWeight p {(0 : Fin 2)} ≠ 0 :=
      (TauCeti.Probability.poissonBinomialWeight_ne_zero_iff p _).mpr
        ⟨fun _ _ h ↦ by have := congrArg Subtype.val h; norm_num [p, half] at this,
         fun _ _ h ↦ by have := congrArg Subtype.val h; norm_num [p, half] at this⟩
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hw)
  linarith

/-- Concrete heterogeneous witness on `Fin 2` with `p 0 = 1 / 3`, `p 1 = 2 / 3`, and
`∑ i, (p i : ℝ) = 1`: both upper and lower tails at `1` equal `7 / 9 > 1 / 2`. -/
theorem exists_nontrivial_heterogeneous_poissonBinomial_median_witness :
    ∃ p : Fin 2 → unitInterval, p 0 ≠ p 1 ∧ ∑ i, (p i : ℝ) = (1 : ℕ) ∧
      (TauCeti.Probability.poissonBinomialMeasure p).real (Set.Ici 1) = 7 / 9 ∧
      (TauCeti.Probability.poissonBinomialMeasure p).real (Set.Iic 1) = 7 / 9 ∧
      (1 / 2 : ℝ) < (TauCeti.Probability.poissonBinomialMeasure p).real (Set.Ici 1) := by
  let p : Fin 2 → unitInterval :=
    fun i ↦ if i = 0 then ⟨1 / 3, by norm_num, by norm_num⟩ else ⟨2 / 3, by norm_num, by norm_num⟩
  have hsum : ∑ i, (p i : ℝ) = (1 : ℕ) := by simp [Fin.sum_univ_two, p]; norm_num
  have hne : p 0 ≠ p 1 := fun h ↦ by have := congrArg Subtype.val h; norm_num [p] at this
  have h0 : (TauCeti.Probability.poissonBinomialMeasure p).real {0} = 2 / 9 := by
    rw [TauCeti.Probability.poissonBinomialMeasure_real_singleton]
    simp [TauCeti.Probability.poissonBinomialWeight_def, Fin.prod_univ_two, p]; norm_num
  have h2 : (TauCeti.Probability.poissonBinomialMeasure p).real {2} = 2 / 9 := by
    rw [TauCeti.Probability.poissonBinomialMeasure_real_singleton]
    have hpow2 : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by
      ext s; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      exact ⟨Finset.eq_univ_of_card s, fun h ↦ by simp [h]⟩
    rw [hpow2, Finset.sum_singleton, TauCeti.Probability.poissonBinomialWeight_def]
    simp [Fin.prod_univ_two, p]; norm_num
  have hIci : (TauCeti.Probability.poissonBinomialMeasure p).real (Set.Ici 1) = 7 / 9 := by
    have hc : (Set.Ici (1 : ℕ) : Set ℕ)ᶜ = {0} := by ext m; simp
    rw [← compl_compl (Set.Ici 1), probReal_compl_eq_one_sub measurableSet_Ici.compl, hc, h0]
    norm_num
  have hIic : (TauCeti.Probability.poissonBinomialMeasure p).real (Set.Iic 1) = 7 / 9 := by
    have hIic_compl : (Set.Iic (1 : ℕ) : Set ℕ)ᶜ = Set.Ici 2 := by ext m; simp; omega
    have h2' : (TauCeti.Probability.poissonBinomialMeasure p).real (Set.Ici 2) = 2 / 9 := by
      rw [measureReal_Ici_eq_Icc_of_Iic (TauCeti.Probability.poissonBinomialMeasure_Iic_card p) 2,
        Fintype.card_fin, Finset.Icc_self, Finset.sum_singleton, h2]
    rw [← compl_compl (Set.Iic 1), probReal_compl_eq_one_sub measurableSet_Iic.compl,
      hIic_compl, h2']; norm_num
  exact ⟨p, hne, hsum, hIci, hIic, poissonBinomialMeasure_real_Ici_gt_half_of_sum_eq p hsum⟩

/-- Concrete nontrivial monotone Poissonisation witness on `Fin 2` with `p = (1/3, 2/3)`. -/
theorem exists_nontrivial_poissonisation_upperSet_witness :
    ∃ (p : Fin 2 → unitInterval) (E : Set (Finset (Fin 2))),
      p 0 ≠ p 1 ∧ ∑ i, (p i : ℝ) = (1 : ℕ) ∧ IsUpperSet E ∧
      (rejectiveMeasure p 1).real E = 1 / 5 ∧ (poissonSubsetMeasure p).real E = 1 / 3 ∧
      (rejectiveMeasure p 1).real E ≤ 2 * (poissonSubsetMeasure p).real E := by
  let p : Fin 2 → unitInterval :=
    fun i ↦ if i = 0 then ⟨1 / 3, by norm_num, by norm_num⟩ else ⟨2 / 3, by norm_num, by norm_num⟩
  let E : Set (Finset (Fin 2)) := {s | (0 : Fin 2) ∈ s}
  have hsum : ∑ i, (p i : ℝ) = (1 : ℕ) := by simp [Fin.sum_univ_two, p]; norm_num
  have hne : p 0 ≠ p 1 := fun h ↦ by have := congrArg Subtype.val h; norm_num [p] at this
  have hE_upper : IsUpperSet E := fun _ _ hst hs ↦ hst hs
  have hPE : (poissonSubsetMeasure p).real E = 1 / 3 := by
    have hc := hasLaw_indicator_poissonSubsetMeasure p (0 : Fin 2)
    have hpre : E =
        (fun s : Finset (Fin 2) ↦ if (0 : Fin 2) ∈ s then (1 : ℕ) else 0) ⁻¹' {1} := by
      ext s; simp [E]
    rw [hpre, ← map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton (1 : ℕ)),
      hc.map_eq, bernoulliMeasure_real_apply_of_mem_of_notMem (p 0) (measurableSet_singleton 1) rfl
        (by simp)]
    simp [p]
  have hP1 : (poissonSubsetMeasure p).real {s | s.card = 1} = 5 / 9 := by
    rw [measureReal_def, poissonSubsetMeasure_card_eq_poissonBinomialMeasure,
      ← measureReal_def, TauCeti.Probability.poissonBinomialMeasure_real_singleton]
    have hpow1 : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by
      ext s; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Finset.card_eq_one]
      constructor
      · rintro ⟨a, rfl⟩; fin_cases a <;> simp
      · rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
    rw [hpow1, Finset.sum_pair (by decide), TauCeti.Probability.poissonBinomialWeight_def,
      TauCeti.Probability.poissonBinomialWeight_def, show ({(0 : Fin 2)}ᶜ : Finset (Fin 2)) = {1} by
        decide, show ({(1 : Fin 2)}ᶜ : Finset (Fin 2)) = {0} by decide]
    simp [p]; norm_num
  have hP1E : (poissonSubsetMeasure p).real ({s | s.card = 1} ∩ E) = 1 / 9 := by
    have hinter : ({s : Finset (Fin 2) | s.card = 1} ∩ E) = {{(0 : Fin 2)}} := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, E,
        Finset.card_eq_one]
      constructor
      · rintro ⟨⟨a, rfl⟩, ha⟩; fin_cases a
        · rfl
        · exfalso; revert ha; decide
      · rintro rfl; exact ⟨⟨0, rfl⟩, Finset.mem_singleton_self _⟩
    rw [hinter, poissonSubsetMeasure_real_singleton, TauCeti.Probability.poissonBinomialWeight_def,
      show ({(0 : Fin 2)}ᶜ : Finset (Fin 2)) = {1} by decide]
    simp [p]; norm_num
  have hR : (rejectiveMeasure p 1).real E = 1 / 5 := by
    rw [rejectiveMeasure_real_apply, hP1E, hP1]; norm_num
  exact ⟨p, E, hne, hsum, hE_upper, hR, hPE,
    rejectiveMeasure_real_le_two_mul_poissonSubsetMeasure_of_isUpperSet hsum hE_upper⟩

/-- **Sharpness counterexample on `Fin 4`**: without monotonicity (`IsUpperSet` or `IsLowerSet`),
the Poissonisation factor `2` fails: for `p ≡ 1 / 2`, `S = 2`, and `E = {s | s.card = 2}`,
`(poissonSubsetMeasure p).real E = 3 / 8` and `(rejectiveMeasure p 2).real E = 1 > 3 / 4`. -/
theorem exists_nontrivial_non_monotone_rejective_counterexample :
    ∃ (p : Fin 4 → unitInterval) (E : Set (Finset (Fin 4))),
      ∑ i, (p i : ℝ) = (2 : ℕ) ∧ ¬ IsUpperSet E ∧ ¬ IsLowerSet E ∧
      (poissonSubsetMeasure p).real E = 3 / 8 ∧ (rejectiveMeasure p 2).real E = 1 ∧
      2 * (poissonSubsetMeasure p).real E < (rejectiveMeasure p 2).real E := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Fin 4 → unitInterval := fun _ ↦ half
  let E : Set (Finset (Fin 4)) := {s | s.card = 2}
  have hsum : ∑ i : Fin 4, (p i : ℝ) = (2 : ℕ) := by simp [p, half]; norm_num
  have hnot_up : ¬ IsUpperSet E := fun h ↦ absurd
    (h (show ({0, 1} : Finset (Fin 4)) ≤ {0, 1, 2} by decide)
      (by decide : ({0, 1} : Finset (Fin 4)) ∈ E)) (by decide)
  have hnot_lo : ¬ IsLowerSet E := fun h ↦ absurd
    (h (show (∅ : Finset (Fin 4)) ≤ {0, 1} by decide)
      (by decide : ({0, 1} : Finset (Fin 4)) ∈ E)) (by decide)
  have hPE : (poissonSubsetMeasure p).real E = 3 / 8 := by
    rw [measureReal_def, show E = {s : Finset (Fin 4) | s.card = 2} from rfl,
      poissonSubsetMeasure_card_eq_poissonBinomialMeasure,
      TauCeti.Probability.poissonBinomialMeasure_const, Fintype.card_fin, ← measureReal_def,
      binomial_real_singleton, show (4 : ℕ).choose 2 = 6 by decide]
    norm_num [half]
  have hRE : (rejectiveMeasure p 2).real E = 1 := by
    rw [rejectiveMeasure_real_apply, show ({s : Finset (Fin 4) | s.card = 2} ∩ E) = E from
      Set.inter_self E, hPE]
    norm_num
  exact ⟨p, E, hsum, hnot_up, hnot_lo, hPE, hRE, by linarith⟩

end Witnesses

end ProbabilityTheory
