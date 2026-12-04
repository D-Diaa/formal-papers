module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Probability.Copula.Measure
import PaperLib.Probability.EmpiricalProcess.Symmetrization
import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Dvoretzky–Kiefer–Wolfowitz Expectation and $O_P(n^{-1/2})$ Tightness Bounds

Distribution-free $O(n^{-1/2})$ upper bounds on the expected Kolmogorov–Smirnov distance
$\mathbb{E}[D_{\mathrm{KS}}(\hat{P}_X, Q)]$ and Markov $O_P(n^{-1/2})$ tightness for empirical
distribution functions of i.i.d. real samples under any Borel probability measure $Q$, proved under
standard Lean axioms via Gini–Vapnik–Chervonenkis Rademacher symmetrization, order-statistic
prefix reduction, and binary dyadic Rademacher chaining.

## Main declarations

- `ProbabilityTheory.integral_kolmogorovSmirnovDist_le`: distribution-free expectation bound
  $\mathbb{E}[D_{\mathrm{KS}}(\hat{P}_X, Q)] \le 48 / \sqrt{|\kappa|}$ for every nonempty finite
  sample index $\kappa$ and Borel probability measure $Q$ on $\mathbb{R}$.
- `ProbabilityTheory.integral_sqrt_card_mul_kolmogorovSmirnovDist_le`: rescaled bound
  $\mathbb{E}[\sqrt{|\kappa|} D_{\mathrm{KS}}(\hat{P}_X, Q)] \le 48$.
- `ProbabilityTheory.measureReal_sqrt_card_mul_kolmogorovSmirnovDist_ge_le`: uniform
  tightness bound
  $Q^{\otimes \kappa}(\sqrt{|\kappa|} D_{\mathrm{KS}}(\hat{P}_X, Q) \ge C) \le 48 / C$ for $C > 0$.
- `ProbabilityTheory.exists_kolmogorovSmirnovDist_expectation_pos`: non-vacuity witness showing
  $0 < \mathbb{E}[D_{\mathrm{KS}}(\hat{P}_X, \mathrm{Uniform}(0, 1))]$ at $n = 1$.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Rational Lower-Ray Reduction and Sorted-Prefix Rademacher Bound -/

private def ratRayClass : Set (ℝ → ℝ) :=
  Set.range fun q : ℚ ↦ (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ)

private lemma countable_ratRayClass : ratRayClass.Countable :=
  Set.countable_range _

private lemma measurable_ratRayClass : ∀ f ∈ ratRayClass, Measurable f := by
  rintro _ ⟨q, rfl⟩
  exact measurable_const.indicator measurableSet_Iic

private lemma abs_le_one_ratRayClass : ∀ f ∈ ratRayClass, ∀ a : ℝ, |f a| ≤ 1 := by
  rintro _ ⟨q, rfl⟩ a
  by_cases ha : a ≤ q <;> simp [ha]

private lemma empiricalSupDiscrepancy_ratRayClass_eq_ks {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (x : κ → ℝ) :
    empiricalSupDiscrepancy Q ratRayClass x =
      kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q := by
  rw [empiricalSupDiscrepancy_def, kolmogorovSmirnovDist_eq_sSup_rat]
  congr 1
  ext y
  simp only [ratRayClass, Set.mem_image, Set.mem_range, exists_exists_eq_and]
  refine exists_congr fun q ↦ ?_
  have h1 : empiricalExpectation x ((Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ)) =
      empiricalCdfOfFintype x (q : ℝ) := by
    rw [empiricalExpectation_def, empiricalCdfOfFintype_apply]
  have h2 : ∫ a : ℝ, (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ) a ∂Q = cdf Q (q : ℝ) := by
    rw [integral_indicator_one measurableSet_Iic, cdf_eq_real, Measure.real]
  rw [h1, h2, empiricalCdfOfFintype_def]

private def prefixVec (n k : ℕ) : Fin n → ℝ :=
  fun i ↦ if (i : ℕ) < k then 1 else 0

private lemma monotone_sorted_indicator_eq_prefix {n : ℕ} (y : Fin n → ℝ) (hy : Monotone y)
    (t : ℝ) :
    (fun i : Fin n ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (y i)) =
      prefixVec n (Finset.univ.filter fun i : Fin n ↦ y i ≤ t).card := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ y i ≤ t
  funext i
  by_cases hi : y i ≤ t
  · have hsub : Finset.Iic i ⊆ S := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hy (Finset.mem_Iic.mp hj)).trans hi⟩
    have hcard : (i : ℕ) + 1 ≤ S.card := by
      have hcard_iic : (Finset.Iic i).card = (i : ℕ) + 1 := by
        rw [Fin.card_Iic]
      rw [← hcard_iic]
      exact Finset.card_le_card hsub
    have hlt : (i : ℕ) < S.card := Nat.lt_of_succ_le hcard
    change (Set.Iic t).indicator (1 : ℝ → ℝ) (y i) = prefixVec n S.card i
    simp [prefixVec, Set.mem_Iic, hi, hlt]
  · have hsub : S ⊆ Finset.Iio i := fun j hj ↦ Finset.mem_Iio.mpr <| by
      by_contra! hij
      exact hi (le_trans (hy hij) (Finset.mem_filter.mp hj).2)
    have hcard : S.card ≤ (i : ℕ) := by
      have hcard_iio : (Finset.Iio i).card = (i : ℕ) := by
        rw [Fin.card_Iio]
      rw [← hcard_iio]
      exact Finset.card_le_card hsub
    change (Set.Iic t).indicator (1 : ℝ → ℝ) (y i) = prefixVec n S.card i
    simp [prefixVec, Set.mem_Iic, hi, Nat.not_lt.mpr hcard]

private lemma absEmpiricalRademacherComplexity_ratRayClass_le {n : ℕ}
    (x : Fin n → ℝ) :
    absEmpiricalRademacherComplexity ratRayClass x ≤
      (n : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ,
        (Finset.Icc 0 n).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩⟩
          fun k ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * prefixVec n k i| := by
  let σ := Tuple.sort x
  let y : Fin n → ℝ := x ∘ σ
  have hy : Monotone y := Tuple.monotone_sort x
  rw [← absEmpiricalRademacherComplexity_comp_equiv σ ratRayClass x,
    absEmpiricalRademacherComplexity_def]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hrhs : (n : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ,
      (Finset.Icc 0 n).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩⟩
        (fun k ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * prefixVec n k i|) =
      (@Finset.expect (Fin n → ℤˣ) ℝ _ _
        (@Finset.univ _ (@Pi.instFintype _ _ (Classical.decEq (Fin n)) _ _))
        fun ε ↦ (n : ℝ)⁻¹ * (Finset.Icc 0 n).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩⟩
          (fun k ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * prefixVec n k i|)) := by
    rw [Finset.mul_expect]
    exact @Fintype.expect_equiv (Fin n → ℤˣ) (Fin n → ℤˣ) ℝ
      (@Pi.instFintype _ _ (inferInstance : DecidableEq (Fin n)) _ _)
      (@Pi.instFintype _ _ (Classical.decEq (Fin n)) _ _)
      _ _ (Equiv.refl _) _ _ fun _ ↦ rfl
  rw [hrhs]
  refine Finset.expect_le_expect fun ε _ ↦ ?_
  have hS0 : 0 ∈ Finset.Icc 0 n := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩
  have h_sup : sSup ((fun f : ℝ → ℝ ↦
        |((Fintype.card (Fin n) : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (y i)|) ''
        ratRayClass) ≤
      (n : ℝ)⁻¹ * (Finset.Icc 0 n).sup' ⟨0, hS0⟩
        (fun k ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * prefixVec n k i|) := by
    refine Real.sSup_le ?_ (mul_nonneg hn_nn (le_trans (abs_nonneg _)
      (Finset.le_sup' (fun m ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * prefixVec n m i|) hS0)))
    rintro _ ⟨f, ⟨q, rfl⟩, rfl⟩
    dsimp only
    rw [Fintype.card_fin, abs_mul, abs_of_nonneg hn_nn]
    set k : ℕ := (Finset.univ.filter fun i : Fin n ↦ y i ≤ (q : ℝ)).card
    have hk_mem : k ∈ Finset.Icc 0 n :=
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)⟩
    have hsum_eq : ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ) (y i) =
        ∑ i : Fin n, ((ε i : ℤ) : ℝ) * prefixVec n k i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpt := congrFun (monotone_sorted_indicator_eq_prefix y hy (q : ℝ)) i
      rw [hpt]
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun m ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * prefixVec n m i|) hk_mem) hn_nn
  exact h_sup

/-! ### 2. Binary Dyadic Rademacher Prefix Chaining -/

private lemma expect_sup'_abs_prefix_le_dyadic {n : ℕ} (hn : 1 ≤ n) :
    𝔼 ε : Fin n → ℤˣ,
      (Finset.Icc 0 n).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩⟩
        (fun k ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * prefixVec n k i|) ≤
      24 * √(n : ℝ) := by
  let K : ℕ := Nat.clog 2 (n + 1)
  have hpow_gt : n < 2 ^ K := by
    have h : n + 1 ≤ 2 ^ K := Nat.le_pow_clog (by decide : 1 < 2) (n + 1)
    omega
  have hK_pos : 1 ≤ K := by
    by_contra! h0
    have hK0 : K = 0 := by omega
    rw [hK0, pow_zero] at hpow_gt
    omega
  have hpow_le : 2 ^ K ≤ 2 * n := by
    have hprev := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n + 1)
    change 2 ^ (K - 1) < n + 1 at hprev
    have hlt : 2 ^ (K - 1) ≤ n := Nat.lt_succ_iff.mp hprev
    have hk_eq : 2 ^ K = 2 * 2 ^ (K - 1) := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
    omega
  let trunc (m k : ℕ) : ℕ := (k / 2 ^ (K - m)) * 2 ^ (K - m)
  have htrunc_zero (k : ℕ) (hk : k ≤ n) : trunc 0 k = 0 := by
    simp only [trunc, Nat.sub_zero]
    rw [Nat.div_eq_of_lt (hk.trans_lt hpow_gt), zero_mul]
  have htrunc_K (k : ℕ) : trunc K k = k := by
    simp [trunc]
  have htrunc_step (m k : ℕ) (hm1 : 1 ≤ m) (hmK : m ≤ K) :
      trunc (m - 1) k ≤ trunc m k ∧ trunc m k - trunc (m - 1) k ≤ 2 ^ (K - m) := by
    let b : ℕ := 2 ^ (K - m)
    have hb_prev : 2 ^ (K - (m - 1)) = 2 * b := by
      rw [show K - (m - 1) = (K - m) + 1 by omega, pow_succ']
    have hdiv_eq : k / (2 * b) = (k / b) / 2 := by
      rw [mul_comm 2 b, Nat.div_div_eq_div_mul]
    have hmod_le : (k / b) % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
    have hsplit : (k / b) * b = ((k / b) / 2) * (2 * b) + ((k / b) % 2) * b := by
      have hdiv := Nat.div_add_mod (k / b) 2
      nlinarith
    have htrunc_m : trunc m k = (k / b) * b := rfl
    have htrunc_prev : trunc (m - 1) k = ((k / b) / 2) * (2 * b) := by
      simp only [trunc, hb_prev, hdiv_eq]
    change trunc (m - 1) k ≤ trunc m k ∧ trunc m k - trunc (m - 1) k ≤ b
    rw [htrunc_m, htrunc_prev]
    constructor
    · omega
    · rw [hsplit, Nat.add_sub_cancel_left]
      exact (Nat.mul_le_mul_right b hmod_le).trans_eq (one_mul b)
  let incVec (m k : ℕ) : Fin n → ℝ := prefixVec n (trunc m k) - prefixVec n (trunc (m - 1) k)
  let Am (m : ℕ) : Finset (Fin n → ℝ) := (Finset.Icc 0 n).image (incVec m)
  have hAm_ne (m : ℕ) : (Am m).Nonempty :=
    Finset.Nonempty.image ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩⟩ _
  have hS_ne : (Finset.Icc 0 n).Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩⟩
  have htele (ε : Fin n → ℤˣ) (k : ℕ) (hk : k ∈ Finset.Icc 0 n) :
      |∑ i : Fin n, ((ε i : ℤ) : ℝ) * prefixVec n k i| ≤
        ∑ m ∈ Finset.Icc 1 K,
          (Am m).sup' (hAm_ne m) (fun a : Fin n → ℝ ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i|) := by
    have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hprefix_tele : prefixVec n k = ∑ m ∈ Finset.Icc 1 K, incVec m k := by
      ext i
      rw [Finset.sum_apply]
      have hrange : (∑ m ∈ Finset.Icc 1 K, incVec m k i) =
          ∑ j ∈ Finset.range K, (prefixVec n (trunc (j + 1) k) i - prefixVec n (trunc j k) i) := by
        refine Finset.sum_bij (fun m _ ↦ m - 1)
          (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
          (fun m₁ hm₁ m₂ hm₂ h ↦ by
            have h1 := (Finset.mem_Icc.mp hm₁).1
            have h2 := (Finset.mem_Icc.mp hm₂).1
            omega)
          (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩, by omega⟩)
          (fun m hm ↦ by
            have h1 := (Finset.mem_Icc.mp hm).1
            simp only [incVec, Pi.sub_apply, Nat.sub_add_cancel h1])
      rw [hrange, Finset.sum_range_sub (fun m ↦ prefixVec n (trunc m k) i),
        htrunc_K, htrunc_zero k hk_le]
      simp [prefixVec]
    calc |∑ i : Fin n, ((ε i : ℤ) : ℝ) * prefixVec n k i|
        = |∑ m ∈ Finset.Icc 1 K, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * incVec m k i| := by
            congr 1
            have hsum_i (i : Fin n) : prefixVec n k i = ∑ m ∈ Finset.Icc 1 K, incVec m k i := by
              have hpt := congrFun hprefix_tele i
              simpa [Finset.sum_apply] using hpt
            simp_rw [hsum_i, Finset.mul_sum]
            exact Finset.sum_comm
      _ ≤ ∑ m ∈ Finset.Icc 1 K, |∑ i : Fin n, ((ε i : ℤ) : ℝ) * incVec m k i| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 K,
            (Am m).sup' (hAm_ne m) (fun a : Fin n → ℝ ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i|) :=
          Finset.sum_le_sum fun m _ ↦
            Finset.le_sup' (fun a : Fin n → ℝ ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i|)
              (Finset.mem_image_of_mem _ hk)
  have hpoint :
      𝔼 ε : Fin n → ℤˣ,
        (Finset.Icc 0 n).sup' hS_ne
          (fun k ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * prefixVec n k i|) ≤
      ∑ m ∈ Finset.Icc 1 K, 𝔼 ε : Fin n → ℤˣ,
        (Am m).sup' (hAm_ne m) (fun a ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i|) := by
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_le_expect fun ε _ ↦ Finset.sup'_le hS_ne _ (htele ε)
  have hm_bound : ∀ m ∈ Finset.Icc 1 K,
      𝔼 ε : Fin n → ℤˣ,
        (Am m).sup' (hAm_ne m) (fun a ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i|) ≤
      √(2 * (n : ℝ) / (2 ^ m : ℝ)) * √(2 * Real.log (2 * (2 ^ m : ℝ))) := by
    intro m hm
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hmK := (Finset.mem_Icc.mp hm).2
    have hAm_card : (Am m).card ≤ 2 ^ m := by
      let g : ℕ → Fin n → ℝ := fun q ↦ prefixVec n (q * 2 ^ (K - m)) -
        prefixVec n ((q / 2) * (2 * 2 ^ (K - m)))
      have hsub : Am m ⊆ (Finset.range (2 ^ m)).image g := by
        intro a ha
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
        have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
        have hk_lt : k < 2 ^ K := hk_le.trans_lt hpow_gt
        have hq_lt : k / 2 ^ (K - m) < 2 ^ m := by
          rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
          rwa [← pow_add, show m + (K - m) = K by omega]
        refine Finset.mem_image.mpr ⟨k / 2 ^ (K - m), Finset.mem_range.mpr hq_lt, ?_⟩
        dsimp only [g, incVec, trunc]
        have hprev_eq : 2 ^ (K - (m - 1)) = 2 * 2 ^ (K - m) := by
          rw [show K - (m - 1) = (K - m) + 1 by omega, pow_succ']
        have hdiv : k / (2 * 2 ^ (K - m)) = (k / 2 ^ (K - m)) / 2 := by
          rw [mul_comm 2 (2 ^ (K - m)), Nat.div_div_eq_div_mul]
        rw [hprev_eq, hdiv]
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
    have hAm_norm : ∀ a ∈ Am m, √(∑ i : Fin n, (a i) ^ 2) ≤ √(2 * (n : ℝ) / (2 ^ m : ℝ)) := by
      intro a ha
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hle, hdiff⟩ := htrunc_step m k hm1 hmK
      have hsq : ∑ i : Fin n, (incVec m k i) ^ 2 ≤ (2 ^ (K - m) : ℝ) := by
        let T : Finset (Fin n) := Finset.univ.filter
          fun i : Fin n ↦ trunc (m - 1) k ≤ (i : ℕ) ∧ (i : ℕ) < trunc m k
        have hsum_eq : ∑ i : Fin n, (incVec m k i) ^ 2 = (T.card : ℝ) := by
          have hterm : ∀ i : Fin n, (incVec m k i) ^ 2 = if i ∈ T then 1 else 0 := fun i ↦ by
            simp only [incVec, Pi.sub_apply, prefixVec, T, Finset.mem_filter, Finset.mem_univ,
              true_and]
            by_cases h1 : (i : ℕ) < trunc (m - 1) k
            · have h2 : (i : ℕ) < trunc m k := lt_of_lt_of_le h1 hle
              simp [h1, h2, not_le_of_gt h1]
            · have h1' : trunc (m - 1) k ≤ (i : ℕ) := Nat.not_lt.mp h1
              by_cases h2 : (i : ℕ) < trunc m k <;> simp [h1, h1', h2]
          simp_rw [hterm, Finset.sum_boole]
          have hc : (Finset.univ.filter fun i : Fin n ↦ i ∈ T) = T := by
            ext i; simp
          rw [hc]
        have hT_card : T.card ≤ trunc m k - trunc (m - 1) k := by
          set t₀ : ℕ := trunc (m - 1) k
          set t₁ : ℕ := trunc m k
          have hinj : Set.InjOn (fun i : Fin n ↦ (i : ℕ) - t₀) (T : Set (Fin n)) := by
            intro a ha b hb heq
            have ha' : t₀ ≤ (a : ℕ) := (Finset.mem_filter.mp ha).2.1
            have hb' : t₀ ≤ (b : ℕ) := (Finset.mem_filter.mp hb).2.1
            have heq' : (a : ℕ) - t₀ = (b : ℕ) - t₀ := heq
            exact Fin.ext (by omega)
          have hmap : T.image (fun i : Fin n ↦ (i : ℕ) - t₀) ⊆ Finset.range (t₁ - t₀) := by
            intro d hd
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
            have hi' : t₀ ≤ (i : ℕ) ∧ (i : ℕ) < t₁ := (Finset.mem_filter.mp hi).2
            exact Finset.mem_range.mpr (by omega)
          calc T.card = (T.image fun i : Fin n ↦ (i : ℕ) - t₀).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range (t₁ - t₀)).card := Finset.card_le_card hmap
            _ = t₁ - t₀ := Finset.card_range _
        rw [hsum_eq]
        exact (Nat.cast_le.mpr (hT_card.trans hdiff)).trans_eq (by push_cast; rfl)
      refine Real.sqrt_le_sqrt (hsq.trans ?_)
      have h2m_pos : (0 : ℝ) < 2 ^ m := by positivity
      rw [le_div_iff₀ h2m_pos]
      have hcast : (2 ^ (K - m) : ℝ) * (2 ^ m : ℝ) = (2 ^ K : ℝ) := by
        norm_cast
        rw [← pow_add, Nat.sub_add_cancel hmK]
      rw [hcast]
      exact_mod_cast hpow_le
    have hmassart := expect_sup'_abs_sum_rademacher_le (hAm_ne m)
      (R := √(2 * (n : ℝ) / (2 ^ m : ℝ))) (Real.sqrt_nonneg _) hAm_norm
    refine hmassart.trans ?_
    gcongr
    exact_mod_cast hAm_card
  have hlog_bound (m : ℕ) (hm1 : 1 ≤ m) :
      √(2 * (n : ℝ) / (2 ^ m : ℝ)) * √(2 * Real.log (2 * (2 ^ m : ℝ))) ≤
        √(n : ℝ) * (3 * (7 / 8 : ℝ) ^ m) := by
    have hm_pos : (0 : ℝ) < 2 ^ m := by positivity
    have hlog_le : Real.log (2 * (2 ^ m : ℝ)) ≤ (m + 1 : ℝ) := by
      have h2m : (2 : ℝ) * (2 ^ m : ℝ) = 2 ^ (m + 1) := by ring
      rw [h2m, Real.log_pow]
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos zero_lt_two]
      have hm1_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 := mul_le_mul_of_nonneg_left hlog2 hm1_nn
      simpa using h1
    have hprod_le : √(2 * (n : ℝ) / (2 ^ m : ℝ)) * √(2 * Real.log (2 * (2 ^ m : ℝ))) ≤
        √(n : ℝ) * (2 * √((m + 1 : ℝ) / (2 ^ m : ℝ))) := by
      rw [← Real.sqrt_mul (by positivity)]
      calc √((2 * (n : ℝ) / (2 ^ m : ℝ)) * (2 * Real.log (2 * (2 ^ m : ℝ))))
          ≤ √(4 * (n : ℝ) * ((m + 1 : ℝ) / (2 ^ m : ℝ))) := by
            refine Real.sqrt_le_sqrt ?_
            rw [show (2 * (n : ℝ) / (2 ^ m : ℝ)) * (2 * Real.log (2 * (2 ^ m : ℝ))) =
              4 * (n : ℝ) * (Real.log (2 * (2 ^ m : ℝ)) / (2 ^ m : ℝ)) by ring]
            gcongr
        _ = √((n : ℝ) * (2 * √((m + 1 : ℝ) / (2 ^ m : ℝ))) ^ 2) := by
            congr 1; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        _ = √(n : ℝ) * (2 * √((m + 1 : ℝ) / (2 ^ m : ℝ))) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by positivity)]
    have hm_ineq : (m + 1 : ℝ) ≤ (2 : ℝ) * (3 / 2 : ℝ) ^ m := by
      clear * - hm1
      induction m with
      | zero => simp at hm1
      | succ k ih =>
          rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
          · norm_num
          · have hk1 : 1 ≤ k := hk
            have ihk := ih hk1
            have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            have hstep : ((k + 1 : ℕ) : ℝ) + 1 ≤ ((k : ℝ) + 1) * (3 / 2 : ℝ) := by
              push_cast
              linarith
            calc ((k + 1 : ℕ) : ℝ) + 1 ≤ ((k : ℝ) + 1) * (3 / 2 : ℝ) := hstep
              _ ≤ (2 * (3 / 2 : ℝ) ^ k) * (3 / 2 : ℝ) :=
                  mul_le_mul_of_nonneg_right ihk (by norm_num)
              _ = 2 * (3 / 2 : ℝ) ^ (k + 1) := by ring
    have hsq_bound : 2 * √((m + 1 : ℝ) / (2 ^ m : ℝ)) ≤ 3 * (7 / 8 : ℝ) ^ m := by
      have hmain : 4 * (m + 1 : ℝ) ≤ 9 * ((49 / 32 : ℝ) ^ m) := by
        calc 4 * (m + 1 : ℝ) ≤ 4 * (2 * (3 / 2 : ℝ) ^ m) :=
                mul_le_mul_of_nonneg_left hm_ineq (by norm_num)
          _ = 8 * (3 / 2 : ℝ) ^ m := by ring
          _ ≤ 9 * (49 / 32 : ℝ) ^ m := by
                refine mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
                  (by positivity) (by norm_num)
      have hdiv_le : 4 * (m + 1 : ℝ) / (2 ^ m : ℝ) ≤ 9 * (49 / 64 : ℝ) ^ m := by
        have hstep := div_le_div_of_nonneg_right hmain hm_pos.le
        refine hstep.trans_eq ?_
        rw [mul_div_assoc, ← div_pow]
        norm_num
      have hsq : (2 * √((m + 1 : ℝ) / (2 ^ m : ℝ))) ^ 2 ≤ (3 * (7 / 8 : ℝ) ^ m) ^ 2 := by
        calc (2 * √((m + 1 : ℝ) / (2 ^ m : ℝ))) ^ 2
            = 4 * (m + 1 : ℝ) / (2 ^ m : ℝ) := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
          _ ≤ 9 * (49 / 64 : ℝ) ^ m := hdiv_le
          _ = (3 * (7 / 8 : ℝ) ^ m) ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    exact hprod_le.trans (mul_le_mul_of_nonneg_left hsq_bound (Real.sqrt_nonneg _))
  calc 𝔼 ε : Fin n → ℤˣ,
        (Finset.Icc 0 n).sup' hS_ne
          (fun k ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * prefixVec n k i|)
      ≤ ∑ m ∈ Finset.Icc 1 K, 𝔼 ε : Fin n → ℤˣ,
          (Am m).sup' (hAm_ne m) (fun a ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i|) := hpoint
    _ ≤ ∑ m ∈ Finset.Icc 1 K,
          √(2 * (n : ℝ) / (2 ^ m : ℝ)) * √(2 * Real.log (2 * (2 ^ m : ℝ))) :=
          Finset.sum_le_sum hm_bound
    _ ≤ ∑ m ∈ Finset.Icc 1 K, √(n : ℝ) * (3 * (7 / 8 : ℝ) ^ m) :=
          Finset.sum_le_sum fun m hm ↦ hlog_bound m (Finset.mem_Icc.mp hm).1
    _ = 3 * √(n : ℝ) * ∑ m ∈ Finset.Icc 1 K, (7 / 8 : ℝ) ^ m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
    _ ≤ 3 * √(n : ℝ) * 8 := by
          gcongr
          have hsub : Finset.Icc 1 K ⊆ Finset.range (K + 1) := by
            intro m hm
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)
          have hle1 : ∑ m ∈ Finset.Icc 1 K, (7 / 8 : ℝ) ^ m ≤
              ∑ m ∈ Finset.range (K + 1), (7 / 8 : ℝ) ^ m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
          have hgeom : ∑ m ∈ Finset.range (K + 1), (7 / 8 : ℝ) ^ m ≤ 8 := by
            rw [geom_sum_eq (by norm_num)]
            have hnn : (0 : ℝ) ≤ (7 / 8 : ℝ) ^ (K + 1) := by positivity
            rw [show (7 / 8 : ℝ) - 1 = -(1 / 8 : ℝ) by norm_num, div_neg,
              div_div_eq_mul_div, neg_le_iff_add_nonneg]
            linarith
          exact hle1.trans hgeom
    _ = 24 * √(n : ℝ) := by ring

/-! ### 3. Main DKW Expectation and Tightness Theorems -/

/-- Distribution-free $O(n^{-1/2})$ upper bound on the expected Kolmogorov–Smirnov distance
$\mathbb{E}_{Q^{\otimes \kappa}}[D_{\mathrm{KS}}(\hat{P}_X, Q)] \le 48 / \sqrt{|\kappa|}$
for every nonempty finite sample index type $\kappa$ and Borel probability measure $Q$ on
$\mathbb{R}$. -/
theorem integral_kolmogorovSmirnovDist_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    ∫ x : κ → ℝ,
      kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q
        ∂Measure.pi (fun _ : κ ↦ Q) ≤ 48 / √(Fintype.card κ : ℝ) := by
  let n : ℕ := Fintype.card κ
  have hn : 1 ≤ n := Fintype.card_pos
  let e : Fin n ≃ κ := (Fintype.equivFin κ).symm
  have hreidx_ks :
      ∫ x : κ → ℝ,
        kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q
          ∂Measure.pi (fun _ : κ ↦ Q) =
      ∫ x : Fin n → ℝ,
        kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q
          ∂Measure.pi (fun _ : Fin n ↦ Q) := by
    have hmp := measurePreserving_piCongrLeft (fun _ : κ ↦ Q) e
    have hcomp := hmp.integral_comp'
      (g := fun x : κ → ℝ ↦
        kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q)
    refine hcomp.symm.trans ?_
    congr 1; funext y
    have hcomp_eq : (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e) y = y ∘ e.symm := by
      ext i
      simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) e y (e.symm i)
    rw [hcomp_eq, TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv]
  rw [hreidx_ks]
  simp_rw [← empiricalSupDiscrepancy_ratRayClass_eq_ks Q]
  have hsym := integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin n) Q
    countable_ratRayClass measurable_ratRayClass zero_le_one abs_le_one_ratRayClass
  have hrad_le : absPopulationRademacherComplexity (Fin n) Q ratRayClass ≤
      24 / √(n : ℝ) := by
    rw [absPopulationRademacherComplexity_def]
    have hpt (x : Fin n → ℝ) :
        absEmpiricalRademacherComplexity ratRayClass x ≤ 24 / √(n : ℝ) := by
      have h1 := absEmpiricalRademacherComplexity_ratRayClass_le x
      have h2 := expect_sup'_abs_prefix_le_dyadic hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hn_pos.le)
      refine h1.trans (h3.trans_eq ?_)
      have hsq_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      calc ((n : ℝ)⁻¹) * (24 * √(n : ℝ))
          = ((√(n : ℝ) * √(n : ℝ))⁻¹) * (24 * √(n : ℝ)) := by rw [Real.mul_self_sqrt hn_pos.le]
        _ = 24 / √(n : ℝ) := by field_simp [hsq_pos.ne']
    calc ∫ x : Fin n → ℝ, absEmpiricalRademacherComplexity ratRayClass x
          ∂Measure.pi (fun _ : Fin n ↦ Q)
        ≤ ∫ _ : Fin n → ℝ, (24 / √(n : ℝ)) ∂Measure.pi (fun _ : Fin n ↦ Q) :=
            integral_mono (integrable_absEmpiricalRademacherComplexity_of_bdd Q
              countable_ratRayClass measurable_ratRayClass zero_le_one abs_le_one_ratRayClass)
              (integrable_const _) hpt
      _ = 24 / √(n : ℝ) := by rw [integral_const, probReal_univ, one_smul]
  calc ∫ x : Fin n → ℝ, empiricalSupDiscrepancy Q ratRayClass x
        ∂Measure.pi (fun _ : Fin n ↦ Q)
      ≤ 2 * absPopulationRademacherComplexity (Fin n) Q ratRayClass := hsym
    _ ≤ 2 * (24 / √(n : ℝ)) := by gcongr
    _ = 48 / √(Fintype.card κ : ℝ) := by simp only [n]; ring

/-- Distribution-free $O(1)$ expectation bound for the $\sqrt{|\kappa|}$-rescaled
Kolmogorov–Smirnov discrepancy:
$\mathbb{E}_{Q^{\otimes \kappa}}[\sqrt{|\kappa|} D_{\mathrm{KS}}(\hat{P}_X, Q)] \le 48$. -/
theorem integral_sqrt_card_mul_kolmogorovSmirnovDist_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    ∫ x : κ → ℝ,
      √(Fintype.card κ : ℝ) *
        kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q
          ∂Measure.pi (fun _ : κ ↦ Q) ≤ 48 := by
  have hpos : 0 < √(Fintype.card κ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [integral_const_mul]
  calc √(Fintype.card κ : ℝ) *
        ∫ x : κ → ℝ,
          kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q
            ∂Measure.pi (fun _ : κ ↦ Q)
      ≤ √(Fintype.card κ : ℝ) * (48 / √(Fintype.card κ : ℝ)) :=
          mul_le_mul_of_nonneg_left (integral_kolmogorovSmirnovDist_le Q) hpos.le
    _ = 48 := mul_div_cancel₀ 48 hpos.ne'

/-- Uniform Markov tightness bound for $\sqrt{|\kappa|} D_{\mathrm{KS}}(\hat{P}_X, Q)$: for every
nonempty finite index $\kappa$, Borel probability measure $Q$ on $\mathbb{R}$, and $C > 0$,
$Q^{\otimes \kappa}\{\sqrt{|\kappa|} D_{\mathrm{KS}}(\hat{P}_X, Q) \ge C\} \le 48 / C$. -/
theorem measureReal_sqrt_card_mul_kolmogorovSmirnovDist_ge_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {C : ℝ} (hC : 0 < C) :
    (Measure.pi fun _ : κ ↦ Q).real
      {x : κ → ℝ | C ≤ √(Fintype.card κ : ℝ) *
        kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q}
      ≤ 48 / C := by
  let P := Measure.pi (fun _ : κ ↦ Q)
  let Z : (κ → ℝ) → ℝ := fun x ↦ √(Fintype.card κ : ℝ) *
    kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q
  have hZ_int : Integrable Z P :=
    (integrable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q).const_mul _
  have hZ_nn : 0 ≤ᵐ[P] Z := ae_of_all P fun x ↦
    mul_nonneg (Real.sqrt_nonneg _) (kolmogorovSmirnovDist_nonneg _ _)
  have hmarkov : C * P.real {x | C ≤ Z x} ≤ ∫ x, Z x ∂P :=
    mul_meas_ge_le_integral_of_nonneg hZ_nn hZ_int C
  rw [le_div_iff₀' hC]
  exact hmarkov.trans (integral_sqrt_card_mul_kolmogorovSmirnovDist_le Q)

/-- Non-vacuity witness for `integral_kolmogorovSmirnovDist_le`: for $n = 1$ and
$Q = \mathrm{unitUniformMeasure}$, $D_{\mathrm{KS}}(\delta_{x_0}, Q) \ge 1 / 2$ for every
$x_0 \in \mathbb{R}$, so the expected Kolmogorov–Smirnov distance is strictly positive. -/
theorem exists_kolmogorovSmirnovDist_expectation_pos :
    ∃ (Q : Measure ℝ), IsProbabilityMeasure Q ∧
      0 < ∫ x : Fin 1 → ℝ,
        kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q
          ∂Measure.pi (fun _ : Fin 1 ↦ Q) := by
  refine ⟨unitUniformMeasure, inferInstance, ?_⟩
  have hpt : ∀ x : Fin 1 → ℝ,
      (1 / 2 : ℝ) ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) unitUniformMeasure := by
    intro x
    let a : ℝ := x 0
    have hcdf_emp_a :
        cdf (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) a = 1 := by
      change empiricalCdfOfFintype x a = 1
      rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
      simp [a]
    have hcdf_emp_lt (t : ℝ) (ht : t < a) :
        cdf (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) t = 0 := by
      change empiricalCdfOfFintype x t = 0
      rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
      simp [a, not_le.mpr ht]
    by_cases hhalf : cdf unitUniformMeasure a ≤ 1 / 2
    · have h1 := abs_cdf_sub_le_kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) unitUniformMeasure a
      rw [hcdf_emp_a] at h1
      exact (by linarith [le_abs_self (1 - cdf unitUniformMeasure a)] : (1 / 2 : ℝ) ≤ _).trans h1
    · push Not at hhalf
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
        ((Measure.continuous_cdf_of_noAtoms unitUniformMeasure).continuousAt (x := a))
        (cdf unitUniformMeasure a - 1 / 2) (by linarith)
      let t : ℝ := a - δ / 2
      have hdist : dist t a < δ := by
        rw [Real.dist_eq, show t - a = -(δ / 2) by simp [t], abs_neg,
          abs_of_pos (half_pos hδ_pos)]
        linarith
      have ht_ge : 1 / 2 ≤ cdf unitUniformMeasure t := by
        have hd := hδ hdist
        rw [Real.dist_eq] at hd
        linarith [(abs_lt.mp hd).1]
      have h1 := abs_cdf_sub_le_kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) unitUniformMeasure t
      rw [hcdf_emp_lt t (by simp [t]; linarith)] at h1
      exact (by linarith [neg_le_abs (0 - cdf unitUniformMeasure t)] : (1 / 2 : ℝ) ≤ _).trans h1
  calc (0 : ℝ) < 1 / 2 := by norm_num
    _ = ∫ _ : Fin 1 → ℝ, (1 / 2 : ℝ) ∂Measure.pi (fun _ : Fin 1 ↦ unitUniformMeasure) := by
        rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ x : Fin 1 → ℝ,
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) unitUniformMeasure
            ∂Measure.pi (fun _ : Fin 1 ↦ unitUniformMeasure) :=
        integral_mono (integrable_const _)
          (integrable_kolmogorovSmirnovDist_empiricalMeasureOfFintype unitUniformMeasure) hpt

end ProbabilityTheory
