module

public import PaperLib.NumberTheory.LSeries.ZetaShortInterval.AlignedEulerProduct
public import PaperLib.NumberTheory.LSeries.ZetaShortInterval.BohrOrthogonality
public import PaperLib.NumberTheory.LSeries.ZetaShortInterval.RoughEulerTail

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bohr Selection, Rough-Tail $L^2$ Limits, and Finite Euler Product Stability

This module provides the auxiliary analytic estimates feeding into the short-interval $L^1$ upper
bound (`PaperLib.NumberTheory.LSeries.ZetaShortInterval.UpperBound`):

1. **Weighted Markov / pigeonhole selection** (`RiemannZeta.exists_point_of_weighted_averages_le`):
   simultaneously bounding four nonnegative continuous observables on $[U, 2U]$ under a
   nonnegative weight with average $\ge 1/2$.
2. **Shifted $L^2([-a, a])$ Bohr limits**
   (`RiemannZeta.tendsto_avg_bohrWeight_mul_integral_roughPrefix_sq`,
   `RiemannZeta.tendsto_avg_bohrWeight_mul_integral_roughPrefixDeriv_sq`): Fubini plus dominated
   convergence applied to `RiemannZeta.tendsto_avg_bohrWeight_mul_rough_dirichlet_sq`.
3. **Finite Euler product phase-and-shift stability**
   (`RiemannZeta.abs_eulerProdFin_pow_sub_alignedEulerProd_le`): uniform comparison of
   $\|P_S(1 + \sigma + i(T_0 + u))\|^{\mp 1}$ against `RiemannZeta.alignedEulerProd`.
4. **Uniform $S$-rough tail bounds and logarithm growth**
   (`RiemannZeta.roughFinset_primesLE_sums_le`, `RiemannZeta.one_add_log_pow_six_le`).
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory
open scoped Interval Topology

namespace RiemannZeta

/-! ### 1. Weighted Markov / Pigeonhole Selection on $[U, 2U]$ -/

/-- Elementary weighted pigeonhole principle on $[U, 2U]$ for four nonnegative continuous
observables: if $W \ge 0$ has average $\ge 1/2$ and each $f_k \ge 0$ has $W$-weighted average
$\le \eta_k / 10$, then there exists $T_0 \in [U, 2U]$ with $f_k(T_0) \le \eta_k$ for
$k = 1, 2, 3, 4$. -/
lemma exists_point_of_weighted_averages_le {U : ℝ} (hU : 0 < U)
    {W f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Set.Icc U (2 * U)))
    (hf₁_cont : ContinuousOn f₁ (Set.Icc U (2 * U)))
    (hf₂_cont : ContinuousOn f₂ (Set.Icc U (2 * U)))
    (hf₃_cont : ContinuousOn f₃ (Set.Icc U (2 * U)))
    (hf₄_cont : ContinuousOn f₄ (Set.Icc U (2 * U)))
    (hW_nn : ∀ t ∈ Set.Icc U (2 * U), 0 ≤ W t)
    (hf₁_nn : ∀ t ∈ Set.Icc U (2 * U), 0 ≤ f₁ t)
    (hf₂_nn : ∀ t ∈ Set.Icc U (2 * U), 0 ≤ f₂ t)
    (hf₃_nn : ∀ t ∈ Set.Icc U (2 * U), 0 ≤ f₃ t)
    (hf₄_nn : ∀ t ∈ Set.Icc U (2 * U), 0 ≤ f₄ t)
    (hW_avg : 1 / 2 ≤ U⁻¹ * ∫ t in U..(2 * U), W t)
    {η₁ η₂ η₃ η₄ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃) (hη₄ : 0 < η₄)
    (h₁ : U⁻¹ * ∫ t in U..(2 * U), W t * f₁ t ≤ η₁ / 10)
    (h₂ : U⁻¹ * ∫ t in U..(2 * U), W t * f₂ t ≤ η₂ / 10)
    (h₃ : U⁻¹ * ∫ t in U..(2 * U), W t * f₃ t ≤ η₃ / 10)
    (h₄ : U⁻¹ * ∫ t in U..(2 * U), W t * f₄ t ≤ η₄ / 10) :
    ∃ T₀ ∈ Set.Icc U (2 * U),
      f₁ T₀ ≤ η₁ ∧ f₂ T₀ ≤ η₂ ∧ f₃ T₀ ≤ η₃ ∧ f₄ T₀ ≤ η₄ := by
  by_contra hall
  push Not at hall
  have hle : U ≤ 2 * U := by linarith
  have hpt : ∀ t ∈ Set.Icc U (2 * U),
      W t ≤ W t * f₁ t / η₁ + W t * f₂ t / η₂ + W t * f₃ t / η₃ + W t * f₄ t / η₄ := by
    intro t ht
    have hgt : 1 < f₁ t / η₁ + f₂ t / η₂ + f₃ t / η₃ + f₄ t / η₄ := by
      have h1_nn : 0 ≤ f₁ t / η₁ := div_nonneg (hf₁_nn t ht) hη₁.le
      have h2_nn : 0 ≤ f₂ t / η₂ := div_nonneg (hf₂_nn t ht) hη₂.le
      have h3_nn : 0 ≤ f₃ t / η₃ := div_nonneg (hf₃_nn t ht) hη₃.le
      have h4_nn : 0 ≤ f₄ t / η₄ := div_nonneg (hf₄_nn t ht) hη₄.le
      by_cases c1 : f₁ t ≤ η₁
      · by_cases c2 : f₂ t ≤ η₂
        · by_cases c3 : f₃ t ≤ η₃
          · have c4 : η₄ < f₄ t := hall t ht c1 c2 c3
            have : 1 < f₄ t / η₄ := (one_lt_div hη₄).mpr c4
            linarith
          · push Not at c3
            have : 1 < f₃ t / η₃ := (one_lt_div hη₃).mpr c3
            linarith
        · push Not at c2
          have : 1 < f₂ t / η₂ := (one_lt_div hη₂).mpr c2
          linarith
      · push Not at c1
        have : 1 < f₁ t / η₁ := (one_lt_div hη₁).mpr c1
        linarith
    have hmul := mul_le_mul_of_nonneg_left hgt.le (hW_nn t ht)
    have hrew : W t * (f₁ t / η₁ + f₂ t / η₂ + f₃ t / η₃ + f₄ t / η₄) =
        W t * f₁ t / η₁ + W t * f₂ t / η₂ + W t * f₃ t / η₃ + W t * f₄ t / η₄ := by ring
    linarith
  have hiW : IntervalIntegrable W volume U (2 * U) := hW_cont.intervalIntegrable_of_Icc hle
  have hi1 : IntervalIntegrable (fun t ↦ W t * f₁ t / η₁) volume U (2 * U) :=
    ((hW_cont.mul hf₁_cont).div_const η₁).intervalIntegrable_of_Icc hle
  have hi2 : IntervalIntegrable (fun t ↦ W t * f₂ t / η₂) volume U (2 * U) :=
    ((hW_cont.mul hf₂_cont).div_const η₂).intervalIntegrable_of_Icc hle
  have hi3 : IntervalIntegrable (fun t ↦ W t * f₃ t / η₃) volume U (2 * U) :=
    ((hW_cont.mul hf₃_cont).div_const η₃).intervalIntegrable_of_Icc hle
  have hi4 : IntervalIntegrable (fun t ↦ W t * f₄ t / η₄) volume U (2 * U) :=
    ((hW_cont.mul hf₄_cont).div_const η₄).intervalIntegrable_of_Icc hle
  have hm := intervalIntegral.integral_mono_on hle hiW (((hi1.add hi2).add hi3).add hi4) hpt
  rw [intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
    intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_div, intervalIntegral.integral_div] at hm
  have hmul := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hU.le)
  have hb1 : U⁻¹ * ((∫ t in U..(2 * U), W t * f₁ t) / η₁) ≤ 1 / 10 := by
    rw [← mul_div_assoc]; exact (div_le_iff₀ hη₁).mpr (by linarith)
  have hb2 : U⁻¹ * ((∫ t in U..(2 * U), W t * f₂ t) / η₂) ≤ 1 / 10 := by
    rw [← mul_div_assoc]; exact (div_le_iff₀ hη₂).mpr (by linarith)
  have hb3 : U⁻¹ * ((∫ t in U..(2 * U), W t * f₃ t) / η₃) ≤ 1 / 10 := by
    rw [← mul_div_assoc]; exact (div_le_iff₀ hη₃).mpr (by linarith)
  have hb4 : U⁻¹ * ((∫ t in U..(2 * U), W t * f₄ t) / η₄) ≤ 1 / 10 := by
    rw [← mul_div_assoc]; exact (div_le_iff₀ hη₄).mpr (by linarith)
  have hdist : U⁻¹ * ((∫ t in U..(2 * U), W t * f₁ t) / η₁ +
        (∫ t in U..(2 * U), W t * f₂ t) / η₂ +
        (∫ t in U..(2 * U), W t * f₃ t) / η₃ +
        (∫ t in U..(2 * U), W t * f₄ t) / η₄) =
      U⁻¹ * ((∫ t in U..(2 * U), W t * f₁ t) / η₁) +
      U⁻¹ * ((∫ t in U..(2 * U), W t * f₂ t) / η₂) +
      U⁻¹ * ((∫ t in U..(2 * U), W t * f₃ t) / η₃) +
      U⁻¹ * ((∫ t in U..(2 * U), W t * f₄ t) / η₄) := by ring
  linarith

/-! ### 2. $W_M$-Weighted $L^2([-a, a])$ Bohr Limit for $S$-Rough Dirichlet Polynomials -/

/-- General Bohr limit for the $L^2([-a, a])$ integral of a shifted $S$-rough Dirichlet polynomial:
for $a > 0$, a finite set $N$ of positive $S$-rough integers, and complex coefficients $c_n$,
$$U^{-1} \int_U^{2U} W_{S, M, \alpha}(T_0)
    \Bigl(\int_{-a}^a \Big\|\sum_{n \in N} c_n e^{-i (T_0 + u) \log n}\Big\|^2\,du\Bigr)\,dT_0
  \longrightarrow 2 a \sum_{n \in N} \|c_n\|^2.$$ -/
lemma tendsto_avg_bohrWeight_mul_integral_rough_sq {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (M : ℕ) (α : ℕ → ℝ) {a : ℝ} (ha : 0 < a)
    {N_set : Finset ℕ} (hN_pos : ∀ n ∈ N_set, 0 < n)
    (hN_rough : ∀ n ∈ N_set, ∀ p ∈ S, ¬ p ∣ n) (c : ℕ → ℂ) :
    Tendsto (fun U : ℝ ↦ U⁻¹ * ∫ T₀ in U..(2 * U), bohrWeight S M α T₀ *
        ∫ u in (-a)..a,
          ‖∑ n ∈ N_set, c n * Complex.exp (-(((T₀ + u) * Real.log n : ℝ) : ℂ) * I)‖ ^ 2)
      atTop (𝓝 ((2 * a) * ∑ n ∈ N_set, ‖c n‖ ^ 2)) := by
  let F : ℝ × ℝ → ℝ := fun p ↦
    bohrWeight S M α p.1 *
      ‖∑ n ∈ N_set, c n * Complex.exp (-(((p.1 + p.2) * Real.log n : ℝ) : ℂ) * I)‖ ^ 2
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ bohrWeight S M α p.1) :=
      (continuous_bohrWeight S M α).comp continuous_fst
    have h2 : Continuous (fun p : ℝ × ℝ ↦
        ∑ n ∈ N_set, c n * Complex.exp (-(((p.1 + p.2) * Real.log n : ℝ) : ℂ) * I)) := by
      fun_prop
    exact h1.mul (h2.norm.pow 2)
  have hswap : ∀ U : ℝ, 0 < U →
      U⁻¹ * ∫ T₀ in U..(2 * U), bohrWeight S M α T₀ *
          (∫ u in (-a)..a,
            ‖∑ n ∈ N_set, c n * Complex.exp (-(((T₀ + u) * Real.log n : ℝ) : ℂ) * I)‖ ^ 2) =
      ∫ u in (-a)..a, U⁻¹ * ∫ T₀ in U..(2 * U), F (T₀, u) := by
    intro U hU
    have hmul_in : (∫ T₀ in U..(2 * U), bohrWeight S M α T₀ *
          ∫ u in (-a)..a,
            ‖∑ n ∈ N_set, c n * Complex.exp (-(((T₀ + u) * Real.log n : ℝ) : ℂ) * I)‖ ^ 2) =
        ∫ T₀ in U..(2 * U), ∫ u in (-a)..a, F (T₀, u) := by
      refine intervalIntegral.integral_congr fun T₀ _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
    rw [hmul_in]
    have hF_int : IntegrableOn F (Set.uIoc U (2 * U) ×ˢ Set.uIoc (-a) a)
        (volume.prod volume) := by
      have hsub : Set.uIoc U (2 * U) ×ˢ Set.uIoc (-a) a ⊆
          Set.Icc U (2 * U) ×ˢ Set.Icc (-a) a :=
        Set.prod_mono
          (by rw [Set.uIoc_of_le (by linarith)]; exact Set.Ioc_subset_Icc_self)
          (by rw [Set.uIoc_of_le (by linarith)]; exact Set.Ioc_subset_Icc_self)
      exact (hF_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap (F := fun T₀ u ↦ F (T₀, u)) hF_int,
      ← intervalIntegral.integral_const_mul]
  have heq_ev : (fun U : ℝ ↦ U⁻¹ * ∫ T₀ in U..(2 * U), bohrWeight S M α T₀ *
        ∫ u in (-a)..a,
          ‖∑ n ∈ N_set, c n * Complex.exp (-(((T₀ + u) * Real.log n : ℝ) : ℂ) * I)‖ ^ 2)
      =ᶠ[atTop] fun U : ℝ ↦ ∫ u in (-a)..a, U⁻¹ * ∫ T₀ in U..(2 * U), F (T₀, u) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with U hU
    exact hswap U hU
  rw [tendsto_congr' heq_ev]
  have hconst_int : (2 * a) * ∑ n ∈ N_set, ‖c n‖ ^ 2 =
      ∫ _u in (-a)..a, ∑ n ∈ N_set, ‖c n‖ ^ 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hconst_int]
  set B_dom : ℝ := ((M : ℝ) + 1) ^ S.card * (∑ n ∈ N_set, ‖c n‖) ^ 2
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B_dom)
    ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun U ↦ ?_
    have hc : Continuous (fun u : ℝ ↦ U⁻¹ * ∫ T₀ in U..(2 * U), F (T₀, u)) := by
      refine continuous_const.mul ?_
      have hF_swap : Continuous (Function.uncurry fun u T₀ : ℝ ↦ F (T₀, u)) :=
        hF_cont.comp continuous_swap
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_swap _ _
    exact hc.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with U hU
    refine Eventually.of_forall fun u _ ↦ ?_
    have hpt_bd : ∀ T₀ : ℝ, 0 ≤ F (T₀, u) ∧ F (T₀, u) ≤ B_dom := by
      intro T₀
      have hW_nn := bohrWeight_nonneg S M α T₀
      have hW_le := bohrWeight_le S M α T₀
      have hsum_le : ‖∑ n ∈ N_set,
          c n * Complex.exp (-(((T₀ + u) * Real.log n : ℝ) : ℂ) * I)‖ ≤
          ∑ n ∈ N_set, ‖c n‖ := by
        calc ‖∑ n ∈ N_set, c n * Complex.exp (-(((T₀ + u) * Real.log n : ℝ) : ℂ) * I)‖
            ≤ ∑ n ∈ N_set, ‖c n * Complex.exp (-(((T₀ + u) * Real.log n : ℝ) : ℂ) * I)‖ :=
              norm_sum_le _ _
          _ = ∑ n ∈ N_set, ‖c n‖ := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [norm_mul,
                show -(((T₀ + u) * Real.log n : ℝ) : ℂ) * I =
                  (((-((T₀ + u) * Real.log n) : ℝ) : ℂ) * I) by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
      refine ⟨mul_nonneg hW_nn (sq_nonneg _), ?_⟩
      exact mul_le_mul hW_le (pow_le_pow_left₀ (norm_nonneg _) hsum_le 2)
        (sq_nonneg _) (by positivity)
    have hint_nn : 0 ≤ ∫ T₀ in U..(2 * U), F (T₀, u) :=
      intervalIntegral.integral_nonneg (by linarith) fun T₀ _ ↦ (hpt_bd T₀).1
    have hint_le : (∫ T₀ in U..(2 * U), F (T₀, u)) ≤ U * B_dom := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : U ≤ 2 * U)
        ((hF_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
        intervalIntegrable_const fun T₀ _ ↦ (hpt_bd T₀).2
      rw [intervalIntegral.integral_const, smul_eq_mul, show 2 * U - U = U by ring] at hm
      exact hm
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hU.le) hint_nn)]
    calc U⁻¹ * ∫ T₀ in U..(2 * U), F (T₀, u)
        ≤ U⁻¹ * (U * B_dom) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hU.le)
      _ = B_dom := by rw [← mul_assoc, inv_mul_cancel₀ hU.ne', one_mul]
  · refine Eventually.of_forall fun u _ ↦ ?_
    let c_u : ℕ → ℂ := fun n ↦ c n * Complex.exp (-(((u * Real.log n : ℝ) : ℂ) * I))
    have hlim := tendsto_avg_bohrWeight_mul_rough_dirichlet_sq hS M α hN_pos hN_rough c_u
    have hnorm_cu : (∑ n ∈ N_set, ‖c_u n‖ ^ 2) = ∑ n ∈ N_set, ‖c n‖ ^ 2 := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [c_u]
      rw [norm_mul,
        show -(((u * Real.log n : ℝ) : ℂ) * I) = (((-(u * Real.log n) : ℝ) : ℂ) * I) by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hnorm_cu] at hlim
    refine hlim.congr fun U ↦ ?_
    congr 1
    refine intervalIntegral.integral_congr fun T₀ _ ↦ ?_
    dsimp only [F, c_u]
    congr 3
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring

/-- Shifted $L^2([-a, a])$ Bohr limit for `RiemannZeta.roughPrefix`. -/
lemma tendsto_avg_bohrWeight_mul_integral_roughPrefix_sq {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (M : ℕ) (α : ℕ → ℝ) {a : ℝ} (ha : 0 < a) (Y : ℕ) :
    Tendsto (fun U : ℝ ↦ U⁻¹ * ∫ T₀ in U..(2 * U), bohrWeight S M α T₀ *
        ∫ u in (-a)..a, ‖roughPrefix S Y (T₀ + u)‖ ^ 2)
      atTop (𝓝 ((2 * a) * ∑ m ∈ roughFinset S Y, (1 / (m : ℝ)) ^ 2)) := by
  have hpos : ∀ m ∈ roughFinset S Y, 0 < m := fun m hm ↦ by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; omega
  have hrough : ∀ m ∈ roughFinset S Y, ∀ p ∈ S, ¬ p ∣ m := fun m hm ↦
    (Finset.mem_filter.mp hm).2
  have hlim := tendsto_avg_bohrWeight_mul_integral_rough_sq hS M α ha hpos hrough
    (fun m ↦ (((1 / (m : ℝ) : ℝ) : ℂ)))
  have hsum_eq : (∑ m ∈ roughFinset S Y, ‖(((1 / (m : ℝ) : ℝ) : ℂ))‖ ^ 2) =
      ∑ m ∈ roughFinset S Y, (1 / (m : ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hsum_eq] at hlim
  refine hlim.congr fun U ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun T₀ _ ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [roughPrefix_def]
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2; push_cast; ring

/-- Shifted $L^2([-a, a])$ Bohr limit for `RiemannZeta.roughPrefixDeriv`. -/
lemma tendsto_avg_bohrWeight_mul_integral_roughPrefixDeriv_sq {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (M : ℕ) (α : ℕ → ℝ) {a : ℝ} (ha : 0 < a) (Y : ℕ) :
    Tendsto (fun U : ℝ ↦ U⁻¹ * ∫ T₀ in U..(2 * U), bohrWeight S M α T₀ *
        ∫ u in (-a)..a, ‖roughPrefixDeriv S Y (T₀ + u)‖ ^ 2)
      atTop (𝓝 ((2 * a) * ∑ m ∈ roughFinset S Y, (Real.log m / (m : ℝ)) ^ 2)) := by
  have hpos : ∀ m ∈ roughFinset S Y, 0 < m := fun m hm ↦ by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; omega
  have hrough : ∀ m ∈ roughFinset S Y, ∀ p ∈ S, ¬ p ∣ m := fun m hm ↦
    (Finset.mem_filter.mp hm).2
  have hlim := tendsto_avg_bohrWeight_mul_integral_rough_sq hS M α ha hpos hrough
    (fun m ↦ -I * (((Real.log m / (m : ℝ) : ℝ) : ℂ)))
  have hsum_eq : (∑ m ∈ roughFinset S Y, ‖-I * (((Real.log m / (m : ℝ) : ℝ) : ℂ))‖ ^ 2) =
      ∑ m ∈ roughFinset S Y, (Real.log m / (m : ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hsum_eq] at hlim
  refine hlim.congr fun U ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun T₀ _ ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [roughPrefixDeriv_def]
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2; push_cast; ring

/-! ### 3. Finite Euler Product Phase-and-Shift Stability -/

/-- Telescoping bound on a product of real numbers bounded in $[0, B]$:
$$\Big|\prod_{p \in S} x_p - \prod_{p \in S} y_p\Big|
  \le B^{|S|} \sum_{p \in S} |x_p - y_p|$$
whenever $0 \le x_p, y_p \le B$ and $1 \le B$. -/
lemma abs_prod_sub_prod_le {S : Finset ℕ} {x y : ℕ → ℝ} {B : ℝ} (hB : 1 ≤ B)
    (hx : ∀ p ∈ S, 0 ≤ x p ∧ x p ≤ B) (hy : ∀ p ∈ S, 0 ≤ y p ∧ y p ≤ B) :
    |∏ p ∈ S, x p - ∏ p ∈ S, y p| ≤ B ^ S.card * ∑ p ∈ S, |x p - y p| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Finset.card_insert_of_notMem hp,
      Finset.sum_insert hp]
    have hxT : ∀ q ∈ T, 0 ≤ x q ∧ x q ≤ B := fun q hq ↦ hx q (Finset.mem_insert_of_mem hq)
    have hyT : ∀ q ∈ T, 0 ≤ y q ∧ y q ≤ B := fun q hq ↦ hy q (Finset.mem_insert_of_mem hq)
    have hxp := hx p (Finset.mem_insert_self p T)
    have hyp := hy p (Finset.mem_insert_self p T)
    have hprod_y_le : |∏ q ∈ T, y q| ≤ B ^ T.card := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun q hq ↦ (hyT q hq).1)]
      calc ∏ q ∈ T, y q ≤ ∏ _q ∈ T, B :=
            Finset.prod_le_prod₀ (fun q hq ↦ (hyT q hq).1) (fun q hq ↦ (hyT q hq).2)
        _ = B ^ T.card := Finset.prod_const B
    have hsplit : x p * ∏ q ∈ T, x q - y p * ∏ q ∈ T, y q =
        (x p - y p) * ∏ q ∈ T, y q + x p * (∏ q ∈ T, x q - ∏ q ∈ T, y q) := by ring
    rw [hsplit]
    calc |(x p - y p) * ∏ q ∈ T, y q + x p * (∏ q ∈ T, x q - ∏ q ∈ T, y q)|
        ≤ |(x p - y p) * ∏ q ∈ T, y q| + |x p * (∏ q ∈ T, x q - ∏ q ∈ T, y q)| := abs_add_le _ _
      _ = |x p - y p| * |∏ q ∈ T, y q| + |x p| * |∏ q ∈ T, x q - ∏ q ∈ T, y q| := by
          rw [abs_mul, abs_mul]
      _ ≤ |x p - y p| * B ^ T.card + B * (B ^ T.card * ∑ q ∈ T, |x q - y q|) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hprod_y_le (abs_nonneg _)
          · rw [abs_of_nonneg hxp.1]
            exact mul_le_mul hxp.2 (ih hxT hyT) (abs_nonneg _) (by linarith)
      _ ≤ |x p - y p| * B ^ (T.card + 1) + B ^ (T.card + 1) * ∑ q ∈ T, |x q - y q| := by
          have hpow : B ^ T.card ≤ B ^ (T.card + 1) := by
            rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hB
          have h1 : |x p - y p| * B ^ T.card ≤ |x p - y p| * B ^ (T.card + 1) :=
            mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
          have h2 : B * (B ^ T.card * ∑ q ∈ T, |x q - y q|) =
              B ^ (T.card + 1) * ∑ q ∈ T, |x q - y q| := by rw [pow_succ]; ring
          linarith
      _ = B ^ (T.card + 1) * (|x p - y p| + ∑ q ∈ T, |x q - y q|) := by ring

/-- Uniform stability comparing $\|P_S(1 + \sigma + i(T_0 + u))\|^{\mp 1}$ to
`RiemannZeta.alignedEulerProd isPlus a X (u / a)` for $S = \mathrm{primesLE}(\lfloor X \rfloor)$. -/
lemma abs_eulerProdFin_pow_sub_alignedEulerProd_le (isPlus : Bool) {a X σ T₀ u : ℝ}
    (ha : 0 < a) (hσ : 0 ≤ σ) :
    let S := Nat.primesLE ⌊X⌋₊
    let α := alignedPhase isPlus a
    let lhs := if isPlus then ‖eulerProdFin S (((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I)‖⁻¹
      else ‖eulerProdFin S (((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I)‖
    |lhs - alignedEulerProd isPlus a X (u / a)| ≤
      (2 : ℝ) ^ S.card *
        (4 * ∑ p ∈ S,
          (‖Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)‖ +
            σ * Real.log p)) := by
  intro S α lhs
  have hS : ∀ p ∈ S, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp hp).2
  have hlhs_prod : lhs = ∏ p ∈ S,
      (if isPlus then
        ‖(1 : ℂ) - (p : ℂ) ^ (-(((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I))‖⁻¹
      else ‖(1 : ℂ) - (p : ℂ) ^ (-(((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I))‖) := by
    dsimp only [lhs]
    cases isPlus
    · simp [eulerProdFin_def, norm_prod]
    · simp [eulerProdFin_def, norm_prod, Finset.prod_inv_distrib]
  have hrhs_prod : alignedEulerProd isPlus a X (u / a) = ∏ p ∈ S,
      (if isPlus then
        ‖(1 : ℂ) - (α p : ℂ) * ((p : ℝ)⁻¹ : ℂ) *
          Complex.exp (-(((u * Real.log p : ℝ) : ℂ) * I))‖⁻¹
      else
        ‖(1 : ℂ) - (α p : ℂ) * ((p : ℝ)⁻¹ : ℂ) *
          Complex.exp (-(((u * Real.log p : ℝ) : ℂ) * I))‖) := by
    rw [alignedEulerProd_def]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hua : u / a * a * Real.log p = u * Real.log p := by field_simp [ha.ne']
    cases isPlus <;> simp [α, hua]
  rw [hlhs_prod, hrhs_prod]
  let x : ℕ → ℝ := fun p ↦ if isPlus then
      ‖(1 : ℂ) - (p : ℂ) ^ (-(((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I))‖⁻¹
    else ‖(1 : ℂ) - (p : ℂ) ^ (-(((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I))‖
  let y : ℕ → ℝ := fun p ↦ if isPlus then
      ‖(1 : ℂ) - (α p : ℂ) * ((p : ℝ)⁻¹ : ℂ) *
        Complex.exp (-(((u * Real.log p : ℝ) : ℂ) * I))‖⁻¹
    else
      ‖(1 : ℂ) - (α p : ℂ) * ((p : ℝ)⁻¹ : ℂ) *
        Complex.exp (-(((u * Real.log p : ℝ) : ℂ) * I))‖
  have hxy_bd : ∀ p ∈ S,
      (0 ≤ x p ∧ x p ≤ 2) ∧ (0 ≤ y p ∧ y p ≤ 2) ∧
      |x p - y p| ≤ 4 * (‖Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)‖ +
        σ * Real.log p) := by
    intro p hp
    have hpr : p.Prime := hS p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hp_pos : (0 : ℝ) < p := by linarith
    have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    have hinv_le : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le zero_lt_two hp2
    set w₁ : ℂ := (p : ℂ) ^ (-(((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I))
    set w₂ : ℂ := (α p : ℂ) * ((p : ℝ)⁻¹ : ℂ) * Complex.exp (-(((u * Real.log p : ℝ) : ℂ) * I))
    have hw₁_eq : w₁ = ((((p : ℝ) ^ (-(1 + σ)) : ℝ) : ℂ)) *
        Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) *
        Complex.exp (-(((u * Real.log p : ℝ) : ℂ) * I)) := by
      dsimp only [w₁]
      rw [Complex.cpow_def_of_ne_zero hp_ne, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hp_pos.le, Real.rpow_def_of_pos hp_pos, Complex.ofReal_exp,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hnorm_w₁ : ‖w₁‖ ≤ 1 / 2 := by
      rw [hw₁_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hp_pos.le _),
        show -(((T₀ * Real.log p : ℝ) : ℂ) * I) = (((-(T₀ * Real.log p) : ℝ) : ℂ) * I) by
          push_cast; ring,
        show -(((u * Real.log p : ℝ) : ℂ) * I) = (((-(u * Real.log p) : ℝ) : ℂ) * I) by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
      calc (p : ℝ) ^ (-(1 + σ)) ≤ (p : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
        _ ≤ 1 / 2 := hinv_le
    have hnorm_w₂ : ‖w₂‖ ≤ 1 / 2 := by
      dsimp only [w₂]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_alignedPhase, one_mul,
        show ‖((p : ℝ)⁻¹ : ℂ)‖ = (p : ℝ)⁻¹ by
          rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_inv,
            abs_of_pos hp_pos],
        show -(((u * Real.log p : ℝ) : ℂ) * I) = (((-(u * Real.log p) : ℝ) : ℂ) * I) by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hinv_le
    have h1w₁_ge : 1 / 2 ≤ ‖(1 : ℂ) - w₁‖ := by
      have := norm_sub_norm_le (1 : ℂ) w₁; rw [norm_one] at this; linarith
    have h1w₁_le : ‖(1 : ℂ) - w₁‖ ≤ 2 := by
      have := norm_sub_le (1 : ℂ) w₁; rw [norm_one] at this; linarith
    have h1w₂_ge : 1 / 2 ≤ ‖(1 : ℂ) - w₂‖ := by
      have := norm_sub_norm_le (1 : ℂ) w₂; rw [norm_one] at this; linarith
    have h1w₂_le : ‖(1 : ℂ) - w₂‖ ≤ 2 := by
      have := norm_sub_le (1 : ℂ) w₂; rw [norm_one] at this; linarith
    have hdiff_w : ‖w₁ - w₂‖ ≤
        ‖Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)‖ + σ * Real.log p := by
      have hrew : w₁ - w₂ =
          ((((p : ℝ) ^ (-(1 + σ)) - (p : ℝ)⁻¹ : ℝ) : ℂ)) *
            Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) *
            Complex.exp (-(((u * Real.log p : ℝ) : ℂ) * I)) +
          (((p : ℝ)⁻¹ : ℂ)) *
            (Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)) *
            Complex.exp (-(((u * Real.log p : ℝ) : ℂ) * I)) := by
        rw [hw₁_eq]; dsimp only [w₂]; push_cast; ring
      rw [hrew]
      refine (norm_add_le _ _).trans ?_
      have ht1 : ‖((((p : ℝ) ^ (-(1 + σ)) - (p : ℝ)⁻¹ : ℝ) : ℂ)) *
          Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) *
          Complex.exp (-(((u * Real.log p : ℝ) : ℂ) * I))‖ ≤ σ * Real.log p := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show -(((T₀ * Real.log p : ℝ) : ℂ) * I) = (((-(T₀ * Real.log p) : ℝ) : ℂ) * I) by
            push_cast; ring,
          show -(((u * Real.log p : ℝ) : ℂ) * I) = (((-(u * Real.log p) : ℝ) : ℂ) * I) by
            push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
        have hle1 : (p : ℝ) ^ (-(1 + σ)) ≤ (p : ℝ)⁻¹ := by
          calc (p : ℝ) ^ (-(1 + σ)) ≤ (p : ℝ) ^ (-1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
        rw [abs_of_nonpos (by linarith), neg_sub]
        have hfac : (p : ℝ)⁻¹ - (p : ℝ) ^ (-(1 + σ)) = (p : ℝ)⁻¹ * (1 - (p : ℝ) ^ (-σ)) := by
          rw [show (-(1 + σ) : ℝ) = -1 + -σ by ring, Real.rpow_add hp_pos, Real.rpow_neg_one]
          ring
        rw [hfac]
        have h1sub : 1 - (p : ℝ) ^ (-σ) ≤ σ * Real.log p := by
          rw [Real.rpow_def_of_pos hp_pos]
          have := Real.add_one_le_exp (-(σ * Real.log p))
          rw [show Real.log p * -σ = -(σ * Real.log p) by ring]; linarith
        have hnn : 0 ≤ 1 - (p : ℝ) ^ (-σ) := by
          have : (p : ℝ) ^ (-σ) ≤ 1 := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ p)
              (by linarith : -σ ≤ 0)
          linarith
        calc (p : ℝ)⁻¹ * (1 - (p : ℝ) ^ (-σ))
            ≤ 1 * (σ * Real.log p) :=
              mul_le_mul (by linarith) h1sub hnn zero_le_one
          _ = σ * Real.log p := one_mul _
      have ht2 : ‖(((p : ℝ)⁻¹ : ℂ)) *
          (Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)) *
          Complex.exp (-(((u * Real.log p : ℝ) : ℂ) * I))‖ ≤
          ‖Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)‖ := by
        rw [norm_mul, norm_mul,
          show ‖((p : ℝ)⁻¹ : ℂ)‖ = (p : ℝ)⁻¹ by
            rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_inv,
              abs_of_pos hp_pos],
          show -(((u * Real.log p : ℝ) : ℂ) * I) = (((-(u * Real.log p) : ℝ) : ℂ) * I) by
            push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      linarith
    have hnorm_diff : |‖(1 : ℂ) - w₁‖ - ‖(1 : ℂ) - w₂‖| ≤ ‖w₁ - w₂‖ := by
      calc |‖(1 : ℂ) - w₁‖ - ‖(1 : ℂ) - w₂‖|
          ≤ ‖((1 : ℂ) - w₁) - ((1 : ℂ) - w₂)‖ := abs_norm_sub_norm_le _ _
        _ = ‖-(w₁ - w₂)‖ := by congr 1; ring
        _ = ‖w₁ - w₂‖ := norm_neg _
    dsimp only [x, y]
    cases isPlus
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨norm_nonneg _, h1w₁_le⟩, ⟨norm_nonneg _, h1w₂_le⟩, ?_⟩
      have hnn : 0 ≤ ‖Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)‖ +
          σ * Real.log p :=
        add_nonneg (norm_nonneg _) (mul_nonneg hσ (Real.log_nonneg (by linarith)))
      linarith [hnorm_diff.trans hdiff_w]
    · simp only [↓reduceIte]
      have hinv1_le : ‖(1 : ℂ) - w₁‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) zero_lt_two]; linarith
      have hinv2_le : ‖(1 : ℂ) - w₂‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) zero_lt_two]; linarith
      refine ⟨⟨inv_nonneg.mpr (norm_nonneg _), hinv1_le⟩,
        ⟨inv_nonneg.mpr (norm_nonneg _), hinv2_le⟩, ?_⟩
      have hinv_diff : |‖(1 : ℂ) - w₁‖⁻¹ - ‖(1 : ℂ) - w₂‖⁻¹| ≤
          4 * |‖(1 : ℂ) - w₁‖ - ‖(1 : ℂ) - w₂‖| := by
        have hpos1 : 0 < ‖(1 : ℂ) - w₁‖ := by linarith
        have hpos2 : 0 < ‖(1 : ℂ) - w₂‖ := by linarith
        have hprod_pos : 0 < ‖(1 : ℂ) - w₁‖ * ‖(1 : ℂ) - w₂‖ := mul_pos hpos1 hpos2
        rw [show ‖(1 : ℂ) - w₁‖⁻¹ - ‖(1 : ℂ) - w₂‖⁻¹ =
            -(‖(1 : ℂ) - w₁‖ - ‖(1 : ℂ) - w₂‖) / (‖(1 : ℂ) - w₁‖ * ‖(1 : ℂ) - w₂‖) by
              field_simp [hpos1.ne', hpos2.ne']; ring,
          abs_div, abs_neg, abs_of_pos hprod_pos, div_le_iff₀ hprod_pos]
        have hprod_ge : 1 / 4 ≤ ‖(1 : ℂ) - w₁‖ * ‖(1 : ℂ) - w₂‖ := by nlinarith
        nlinarith [abs_nonneg (‖(1 : ℂ) - w₁‖ - ‖(1 : ℂ) - w₂‖)]
      linarith [hinv_diff, hnorm_diff.trans hdiff_w]
  calc |∏ p ∈ S, x p - ∏ p ∈ S, y p|
      ≤ (2 : ℝ) ^ S.card * ∑ p ∈ S, |x p - y p| :=
        abs_prod_sub_prod_le one_le_two (fun p hp ↦ (hxy_bd p hp).1) (fun p hp ↦ (hxy_bd p hp).2.1)
    _ ≤ (2 : ℝ) ^ S.card * ∑ p ∈ S,
          4 * (‖Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)‖ +
            σ * Real.log p) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦ (hxy_bd p hp).2.2) (by positivity)
    _ = (2 : ℝ) ^ S.card * (4 * ∑ p ∈ S,
          (‖Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)‖ +
            σ * Real.log p)) := by rw [← Finset.mul_sum]

/-! ### 4. Auxiliary Tail and Elementary Growth Bounds -/

/-- Every integer in `roughFinset (Nat.primesLE ⌊X⌋₊) Y` satisfies $m > \lfloor X \rfloor$, hence
$m \ge \lfloor X \rfloor + 1$. -/
lemma roughFinset_primesLE_gt {X : ℝ} {Y m : ℕ}
    (hm : m ∈ roughFinset (Nat.primesLE ⌊X⌋₊) Y) :
    ⌊X⌋₊ < m := by
  have hm_ge2 : 2 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hm_rough : ∀ p ∈ Nat.primesLE ⌊X⌋₊, ¬ p ∣ m := (Finset.mem_filter.mp hm).2
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hp_le_m : p ≤ m := Nat.le_of_dvd (by omega) hp_dvd
  by_contra hle
  push Not at hle
  have hp_mem : p ∈ Nat.primesLE ⌊X⌋₊ := Nat.mem_primesLE.mpr ⟨hp_le_m.trans hle, hp_prime⟩
  exact hm_rough p hp_mem hp_dvd

/-- Uniform tail bound for `roughFinset (Nat.primesLE ⌊X⌋₊) Y` independent of $Y$:
$$\sum_{m \in \mathrm{roughFinset}(S, Y)} m^{-2} \le \frac{1}{\lfloor X \rfloor}$$
and
$$\sum_{m \in \mathrm{roughFinset}(S, Y)} \frac{(\log m)^2}{m^2}
  \le \frac{32}{\sqrt{\lfloor X \rfloor}}$$
whenever $X \ge 2$. -/
lemma roughFinset_primesLE_sums_le {X : ℝ} (hX : 2 ≤ X) (Y : ℕ) :
    (∑ m ∈ roughFinset (Nat.primesLE ⌊X⌋₊) Y, (1 / (m : ℝ)) ^ 2) ≤ 1 / (⌊X⌋₊ : ℝ) ∧
    (∑ m ∈ roughFinset (Nat.primesLE ⌊X⌋₊) Y, (Real.log m / (m : ℝ)) ^ 2) ≤
      32 / Real.sqrt (⌊X⌋₊ : ℝ) := by
  set K : ℕ := ⌊X⌋₊
  have hK2 : 2 ≤ K := Nat.le_floor hX
  have hK1 : 1 ≤ K := by omega
  have hsub : roughFinset (Nat.primesLE K) Y ⊆ Finset.Icc (K + 1) Y := fun m hm ↦
    Finset.mem_Icc.mpr ⟨roughFinset_primesLE_gt hm,
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2⟩
  constructor
  · calc (∑ m ∈ roughFinset (Nat.primesLE K) Y, (1 / (m : ℝ)) ^ 2)
        ≤ ∑ m ∈ Finset.Icc (K + 1) Y, (1 / (m : ℝ)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      _ = ∑ m ∈ Finset.Icc (K + 1) Y, 1 / (m : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 1 / (K : ℝ) := by
          -- Telescoping bound 1/m^2 ≤ 1/(m-1) - 1/m
          by_cases hY : Y < K + 1
          · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
          · push Not at hY
            have hstep : ∀ k : ℕ, K + 1 ≤ k →
                (∑ m ∈ Finset.Icc (K + 1) k, 1 / (m : ℝ) ^ 2) ≤ 1 / (K : ℝ) - 1 / (k : ℝ) := by
              intro k hk
              induction k with
              | zero => omega
              | succ j ih =>
                by_cases hj : j < K + 1
                · have heq : j + 1 = K + 1 := by omega
                  rw [heq, Finset.Icc_self, Finset.sum_singleton]
                  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
                  have hK1_pos : (0 : ℝ) < (K + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
                  have hdiff : 1 / (K : ℝ) - 1 / ((K + 1 : ℕ) : ℝ) =
                      1 / ((K : ℝ) * ((K + 1 : ℕ) : ℝ)) := by
                    push_cast; field_simp [hK_pos.ne', (by linarith : (K : ℝ) + 1 ≠ 0)]; ring
                  rw [hdiff]
                  exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
                · push Not at hj
                  rw [show Finset.Icc (K + 1) (j + 1) =
                      insert (j + 1) (Finset.Icc (K + 1) j) by
                        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                    Finset.sum_insert (by simp)]
                  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
                  have hterm : 1 / ((j + 1 : ℕ) : ℝ) ^ 2 ≤
                      1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
                    have hdiff : 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) =
                        1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
                      push_cast; field_simp [hj_pos.ne', (by linarith : (j : ℝ) + 1 ≠ 0)]; ring
                    rw [hdiff]
                    exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
                  linarith [ih hj]
            linarith [hstep Y hY, show (0 : ℝ) ≤ 1 / (Y : ℝ) by positivity]
  · calc (∑ m ∈ roughFinset (Nat.primesLE K) Y, (Real.log m / (m : ℝ)) ^ 2)
        ≤ ∑ m ∈ Finset.Icc (K + 1) Y, (Real.log m / (m : ℝ)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      _ ≤ ∑ m ∈ Finset.Icc (K + 1) Y, 16 * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
          have hlog_le : Real.log m ≤ 4 * (m : ℝ) ^ (1 / 4 : ℝ) := by
            have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hm_pos (1 / 4 : ℝ))
            rw [Real.log_rpow hm_pos] at h; linarith
          have hsq : (Real.log m) ^ 2 ≤ 16 * (m : ℝ) ^ (1 / 2 : ℝ) := by
            calc (Real.log m) ^ 2
                ≤ (4 * (m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
                  pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hm1)) hlog_le 2
              _ = 16 * ((m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) := by ring
              _ = 16 * (m : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
          rw [div_pow]
          calc (Real.log m) ^ 2 / (m : ℝ) ^ 2
              ≤ (16 * (m : ℝ) ^ (1 / 2 : ℝ)) / (m : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right hsq (sq_nonneg _)
            _ = 16 * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
                rw [mul_div_assoc, show (m : ℝ) ^ 2 = (m : ℝ) ^ (2 : ℝ) from
                  (Real.rpow_two _).symm, ← Real.rpow_sub hm_pos]; norm_num
      _ = 16 * ∑ m ∈ Finset.Icc (K + 1) Y, (m : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ 16 * (2 / Real.sqrt (K : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          by_cases hY : Y < K + 1
          · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
          · push Not at hY
            have hstep : ∀ k : ℕ, K + 1 ≤ k →
                (∑ m ∈ Finset.Icc (K + 1) k, (m : ℝ) ^ (-(3 / 2 : ℝ))) ≤
                  2 * (K : ℝ) ^ (-(1 / 2 : ℝ)) - 2 * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
              intro k hk
              induction k with
              | zero => omega
              | succ j ih =>
                have hj_int : ∀ r : ℕ, 1 ≤ r →
                    ((r + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
                      2 * (r : ℝ) ^ (-(1 / 2 : ℝ)) - 2 * ((r + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
                  intro r hr
                  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
                  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)))
                      (Set.Icc (r : ℝ) ((r : ℝ) + 1)) := fun t ht ↦
                    (Real.continuousAt_rpow_const t _
                      (Or.inl (by linarith [ht.1]))).continuousWithinAt
                  have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
                    intervalIntegrable_const (hcont.intervalIntegrable_of_Icc (by linarith))
                    fun t ht ↦ Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (by norm_num)
                  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
                    one_mul] at hm
                  have hint : (∫ t in (r : ℝ)..((r : ℝ) + 1), t ^ (-(3 / 2 : ℝ))) =
                      2 * (r : ℝ) ^ (-(1 / 2 : ℝ)) - 2 * ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
                    have hd : ∀ t ∈ Set.uIcc (r : ℝ) ((r : ℝ) + 1),
                        HasDerivAt (fun x : ℝ ↦ -2 * x ^ (-(1 / 2 : ℝ)))
                          (t ^ (-(3 / 2 : ℝ))) t := by
                      intro t ht
                      rw [Set.uIcc_of_le (by linarith)] at ht
                      refine ((Real.hasDerivAt_rpow_const
                        (Or.inl (by linarith [ht.1] : t ≠ 0))).const_mul (-2)).congr_deriv ?_
                      norm_num; ring
                    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
                      (hcont.intervalIntegrable_of_Icc (by linarith))]
                    ring
                  rw [Nat.cast_add, Nat.cast_one]
                  linarith
                by_cases hj : j < K + 1
                · have heq : j + 1 = K + 1 := by omega
                  rw [heq, Finset.Icc_self, Finset.sum_singleton]
                  exact hj_int K hK1
                · push Not at hj
                  rw [show Finset.Icc (K + 1) (j + 1) =
                      insert (j + 1) (Finset.Icc (K + 1) j) by
                        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                    Finset.sum_insert (by simp)]
                  linarith [ih hj, hj_int j (by omega)]
            have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
            have hrpow : (K : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (K : ℝ) := by
              rw [Real.rpow_neg hK_pos.le, ← Real.sqrt_eq_rpow, one_div]
            have h2 := hstep Y hY
            rw [hrpow, show 2 * (1 / Real.sqrt (K : ℝ)) = 2 / Real.sqrt (K : ℝ) by ring] at h2
            linarith [show (0 : ℝ) ≤ 2 * (Y : ℝ) ^ (-(1 / 2 : ℝ)) by positivity]
      _ = 32 / Real.sqrt (K : ℝ) := by ring

/-- Elementary logarithm growth bound: $(1 + \log x)^6 \le 10^8 x^{1/2}$ for $x \ge 1$. -/
lemma one_add_log_pow_six_le {x : ℝ} (hx : 1 ≤ x) :
    (1 + Real.log x) ^ 6 ≤ 10 ^ 8 * x ^ (1 / 2 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hlog : Real.log x ≤ 12 * x ^ (1 / 12 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 12 : ℝ))
    rw [Real.log_rpow hx_pos] at h; linarith
  have hx12 : 1 ≤ x ^ (1 / 12 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have h1log : 1 + Real.log x ≤ 13 * x ^ (1 / 12 : ℝ) := by linarith
  have hpow6 : (x ^ (1 / 12 : ℝ)) ^ 6 = x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
  calc (1 + Real.log x) ^ 6
      ≤ (13 * x ^ (1 / 12 : ℝ)) ^ 6 :=
        pow_le_pow_left₀ (by linarith [Real.log_nonneg hx]) h1log 6
    _ = 13 ^ 6 * (x ^ (1 / 12 : ℝ)) ^ 6 := by ring
    _ = 13 ^ 6 * x ^ (1 / 2 : ℝ) := by rw [hpow6]
    _ ≤ 10 ^ 8 * x ^ (1 / 2 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx_pos.le _)
        norm_num

/-! ### 5. Sliding-Window Continuity and Weighted-Average Bounds -/

/-- Continuity of the sliding $L^2$ window $T_0 \mapsto \int_{-a}^{a} \|F(T_0 + u)\|^2\,du$
on $[U, 2 U]$ for any $F$ continuous on $[U - 1, 2 U + 1]$ and $a \in (0, 1/2]$. -/
lemma continuousOn_sliding_sq_integral {U a : ℝ} (hU : 0 < U) (ha : 0 < a) (ha1 : a ≤ 1 / 2)
    {F : ℝ → ℂ} (hFc : ContinuousOn F (Set.Icc (U - 1) (2 * U + 1))) :
    ContinuousOn (fun T₀ : ℝ ↦ ∫ u in (-a)..a, ‖F (T₀ + u)‖ ^ 2) (Set.Icc U (2 * U)) := by
  have hF2 : ContinuousOn (fun t : ℝ ↦ ‖F t‖ ^ 2) (Set.Icc (U - 1) (2 * U + 1)) := hFc.norm.pow 2
  have hF_int : IntervalIntegrable (fun t : ℝ ↦ ‖F t‖ ^ 2) volume (U - 1) (2 * U + 1) :=
    hF2.intervalIntegrable_of_Icc (by linarith)
  have heq_f : ∀ T₀ ∈ Set.Icc U (2 * U),
      (∫ u in (-a)..a, ‖F (T₀ + u)‖ ^ 2) = ∫ t in (T₀ - a)..(T₀ + a), ‖F t‖ ^ 2 := fun T₀ _ ↦ by
    rw [intervalIntegral.integral_comp_add_left (fun t ↦ ‖F t‖ ^ 2) T₀ (a := -a) (b := a),
      ← sub_eq_add_neg]
  refine ContinuousOn.congr ?_ heq_f
  have hprim := intervalIntegral.continuousOn_primitive_interval' (a := U - 1) hF_int
    (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
  have h1 : ContinuousOn (fun T₀ : ℝ ↦ ∫ t in (U - 1)..(T₀ + a), ‖F t‖ ^ 2)
      (Set.Icc U (2 * U)) :=
    hprim.comp (continuousOn_id.add continuousOn_const) fun T₀ hT₀ ↦ by
      rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hT₀.1], by linarith [hT₀.2]⟩
  have h2 : ContinuousOn (fun T₀ : ℝ ↦ ∫ t in (U - 1)..(T₀ - a), ‖F t‖ ^ 2)
      (Set.Icc U (2 * U)) :=
    hprim.comp (continuousOn_id.sub continuousOn_const) fun T₀ hT₀ ↦ by
      rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hT₀.1], by linarith [hT₀.2]⟩
  refine (h1.sub h2).congr fun T₀ hT₀ ↦ ?_
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ ‖F t‖ ^ 2) volume (U - 1) (T₀ - a) :=
    hF_int.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
      (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hT₀.1], by linarith [hT₀.2]⟩))
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ ‖F t‖ ^ 2) volume (T₀ - a) (T₀ + a) :=
    hF_int.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hT₀.1], by linarith [hT₀.2]⟩)
      (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hT₀.1], by linarith [hT₀.2]⟩))
  dsimp only [Pi.sub_apply]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]; ring

/-- Sliding-window Bohr-weighted integral swap bound: for any nonnegative continuous $F$ on
$[U - 1, 2 U + 1]$ and $a \in (0, 1 / 2]$,
$$U^{-1} \int_U^{2 U} W_{S, M, \alpha}(T_0) \int_{-a}^{a} F(T_0 + u)\,du\,dT_0
  \le (M + 1)^{|S|} (2 a) \cdot U^{-1} \int_{U - 1}^{2 U + 1} F(t)\,dt.$$ -/
lemma sliding_window_bohr_avg_le (S : Finset ℕ) (M : ℕ) (α : ℕ → ℝ)
    {U a : ℝ} (hU : 0 < U) (ha : 0 < a) (ha1 : a ≤ 1 / 2)
    {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Set.Icc (U - 1) (2 * U + 1)))
    (hF_nn : ∀ t ∈ Set.Icc (U - 1) (2 * U + 1), 0 ≤ F t) :
    U⁻¹ * ∫ T₀ in U..(2 * U), bohrWeight S M α T₀ * (∫ u in (-a)..a, F (T₀ + u)) ≤
      ((M : ℝ) + 1) ^ S.card * (2 * a) * (U⁻¹ * ∫ t in (U - 1)..(2 * U + 1), F t) := by
  set W_max : ℝ := ((M : ℝ) + 1) ^ S.card
  have hWmax_pos : 0 < W_max := by positivity
  have hF_int : IntervalIntegrable F volume (U - 1) (2 * U + 1) :=
    hF_cont.intervalIntegrable_of_Icc (by linarith)
  have hcont_in : ContinuousOn (fun T₀ : ℝ ↦ ∫ u in (-a)..a, F (T₀ + u))
      (Set.Icc U (2 * U)) := by
    have heq_f : ∀ T₀ ∈ Set.Icc U (2 * U),
        (∫ u in (-a)..a, F (T₀ + u)) = ∫ t in (T₀ - a)..(T₀ + a), F t := fun T₀ _ ↦ by
      rw [intervalIntegral.integral_comp_add_left F T₀ (a := -a) (b := a), ← sub_eq_add_neg]
    refine ContinuousOn.congr ?_ heq_f
    have hprim := intervalIntegral.continuousOn_primitive_interval' (a := U - 1) hF_int
      (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
    have h1 : ContinuousOn (fun T₀ : ℝ ↦ ∫ t in (U - 1)..(T₀ + a), F t) (Set.Icc U (2 * U)) :=
      hprim.comp (continuousOn_id.add continuousOn_const) fun T₀ hT₀ ↦ by
        rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hT₀.1], by linarith [hT₀.2]⟩
    have h2 : ContinuousOn (fun T₀ : ℝ ↦ ∫ t in (U - 1)..(T₀ - a), F t) (Set.Icc U (2 * U)) :=
      hprim.comp (continuousOn_id.sub continuousOn_const) fun T₀ hT₀ ↦ by
        rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hT₀.1], by linarith [hT₀.2]⟩
    refine (h1.sub h2).congr fun T₀ hT₀ ↦ ?_
    have hi1 : IntervalIntegrable F volume (U - 1) (T₀ - a) :=
      hF_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hT₀.1], by linarith [hT₀.2]⟩))
    have hi2 : IntervalIntegrable F volume (T₀ - a) (T₀ + a) :=
      hF_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hT₀.1], by linarith [hT₀.2]⟩)
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hT₀.1], by linarith [hT₀.2]⟩))
    dsimp only [Pi.sub_apply]
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]; ring
  have hstep1 : (∫ T₀ in U..(2 * U), bohrWeight S M α T₀ * (∫ u in (-a)..a, F (T₀ + u))) ≤
      W_max * ∫ T₀ in U..(2 * U), ∫ u in (-a)..a, F (T₀ + u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith)
      (((continuous_bohrWeight S M α).continuousOn.mul hcont_in).intervalIntegrable_of_Icc
        (by linarith))
      ((continuousOn_const.mul hcont_in).intervalIntegrable_of_Icc (by linarith))
      fun T₀ hT₀ ↦ ?_
    have hnn_in : 0 ≤ ∫ u in (-a)..a, F (T₀ + u) :=
      intervalIntegral.integral_nonneg (by linarith) fun u hu ↦
        hF_nn (T₀ + u) ⟨by linarith [hT₀.1, hu.1], by linarith [hT₀.2, hu.2]⟩
    exact mul_le_mul_of_nonneg_right (bohrWeight_le S M α T₀) hnn_in
  have hstep2 : (∫ T₀ in U..(2 * U), ∫ u in (-a)..a, F (T₀ + u)) ≤
      (2 * a) * ∫ t in (U - 1)..(2 * U + 1), F t := by
    have h2cont : ContinuousOn (fun p : ℝ × ℝ ↦ F (p.1 + p.2))
        (Set.Icc U (2 * U) ×ˢ Set.Icc (-a) a) :=
      hF_cont.comp (continuous_fst.add continuous_snd).continuousOn fun p hp ↦
        ⟨by linarith [hp.1.1, hp.2.1], by linarith [hp.1.2, hp.2.2]⟩
    have h2int : IntegrableOn (fun p : ℝ × ℝ ↦ F (p.1 + p.2))
        (Set.uIoc U (2 * U) ×ˢ Set.uIoc (-a) a) (volume.prod volume) :=
      (h2cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono
          (by rw [Set.uIoc_of_le (by linarith)]; exact Set.Ioc_subset_Icc_self)
          (by rw [Set.uIoc_of_le (by linarith)]; exact Set.Ioc_subset_Icc_self))
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap (F := fun T₀ u ↦ F (T₀ + u)) h2int]
    have hsub_u : ∀ u ∈ Set.Icc (-a) a,
        (∫ T₀ in U..(2 * U), F (T₀ + u)) ≤ ∫ t in (U - 1)..(2 * U + 1), F t := by
      intro u hu
      rw [intervalIntegral.integral_comp_add_right F u]
      have hi1 : IntervalIntegrable F volume (U - 1) (U + u) :=
        hF_int.mono_set (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
          (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩))
      have hi2 : IntervalIntegrable F volume (U + u) (2 * U + u) :=
        hF_int.mono_set (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
          (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩))
      have hi3 : IntervalIntegrable F volume (2 * U + u) (2 * U + 1) :=
        hF_int.mono_set (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
          (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩))
      have hsplit : (∫ t in (U - 1)..(2 * U + 1), F t) =
          (∫ t in (U - 1)..(U + u), F t) + (∫ t in (U + u)..(2 * U + u), F t) +
          (∫ t in (2 * U + u)..(2 * U + 1), F t) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
          ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hnn1 : 0 ≤ ∫ t in (U - 1)..(U + u), F t :=
        intervalIntegral.integral_nonneg (by linarith [hu.1]) fun t ht ↦
          hF_nn t ⟨ht.1, by linarith [ht.2, hu.2]⟩
      have hnn3 : 0 ≤ ∫ t in (2 * U + u)..(2 * U + 1), F t :=
        intervalIntegral.integral_nonneg (by linarith [hu.2]) fun t ht ↦
          hF_nn t ⟨by linarith [ht.1, hu.1], ht.2⟩
      linarith
    have hcont_u : ContinuousOn (fun u : ℝ ↦ ∫ T₀ in U..(2 * U), F (T₀ + u))
        (Set.Icc (-a) a) := by
      have heq_u : ∀ u ∈ Set.Icc (-a) a,
          (∫ T₀ in U..(2 * U), F (T₀ + u)) = ∫ t in (U + u)..(2 * U + u), F t :=
        fun u _ ↦ intervalIntegral.integral_comp_add_right F u
      refine ContinuousOn.congr ?_ heq_u
      have hprim := intervalIntegral.continuousOn_primitive_interval' (a := U - 1) hF_int
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
      have h1 : ContinuousOn (fun u : ℝ ↦ ∫ t in (U - 1)..(2 * U + u), F t) (Set.Icc (-a) a) :=
        hprim.comp (continuousOn_const.add continuousOn_id) fun u hu ↦ by
          rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h2 : ContinuousOn (fun u : ℝ ↦ ∫ t in (U - 1)..(U + u), F t) (Set.Icc (-a) a) :=
        hprim.comp (continuousOn_const.add continuousOn_id) fun u hu ↦ by
          rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      refine (h1.sub h2).congr fun u hu ↦ ?_
      have hi1 : IntervalIntegrable F volume (U - 1) (U + u) :=
        hF_int.mono_set (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
          (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩))
      have hi2 : IntervalIntegrable F volume (U + u) (2 * U + u) :=
        hF_int.mono_set (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
          (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩))
      dsimp only [Pi.sub_apply]
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]; ring
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -a ≤ a)
      (hcont_u.intervalIntegrable_of_Icc (by linarith)) intervalIntegrable_const hsub_u
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add,
      show a + a = 2 * a by ring] at hm
    exact hm
  calc U⁻¹ * ∫ T₀ in U..(2 * U), bohrWeight S M α T₀ * (∫ u in (-a)..a, F (T₀ + u))
      ≤ U⁻¹ * (W_max * ((2 * a) * ∫ t in (U - 1)..(2 * U + 1), F t)) :=
        mul_le_mul_of_nonneg_left
          (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hWmax_pos.le))
          (inv_nonneg.mpr hU.le)
    _ = W_max * (2 * a) * (U⁻¹ * ∫ t in (U - 1)..(2 * U + 1), F t) := by ring

/-- Weighted sliding-$L^2$ triangle splitting: for continuous $F, G$ on $[U - 1, 2 U + 1]$,
$$U^{-1} \int_U^{2 U} W(T_0) \int_{-a}^{a} \|F(T_0 + u)\|^2\,du\,dT_0
  \le 2 U^{-1} \int_U^{2 U} W(T_0) \int_{-a}^{a} \|G(T_0 + u)\|^2\,du\,dT_0
    + 2 (M + 1)^{|S|} (2 a) U^{-1} \int_{U - 1}^{2 U + 1} \|F(t) - G(t)\|^2\,dt.$$ -/
lemma weighted_avg_sliding_sq_le_two_add (S : Finset ℕ) (M : ℕ) (α : ℕ → ℝ)
    {U a : ℝ} (hU : 0 < U) (ha : 0 < a) (ha1 : a ≤ 1 / 2)
    {F G : ℝ → ℂ} (hF : ContinuousOn F (Set.Icc (U - 1) (2 * U + 1)))
    (hG : ContinuousOn G (Set.Icc (U - 1) (2 * U + 1))) :
    U⁻¹ * ∫ T₀ in U..(2 * U), bohrWeight S M α T₀ * (∫ u in (-a)..a, ‖F (T₀ + u)‖ ^ 2) ≤
      2 * (U⁻¹ * ∫ T₀ in U..(2 * U), bohrWeight S M α T₀ *
        (∫ u in (-a)..a, ‖G (T₀ + u)‖ ^ 2)) +
      2 * (((M : ℝ) + 1) ^ S.card * (2 * a) *
        (U⁻¹ * ∫ t in (U - 1)..(2 * U + 1), ‖F t - G t‖ ^ 2)) := by
  have hpt : ∀ T₀ ∈ Set.Icc U (2 * U),
      bohrWeight S M α T₀ * (∫ u in (-a)..a, ‖F (T₀ + u)‖ ^ 2) ≤
        2 * (bohrWeight S M α T₀ * ∫ u in (-a)..a, ‖G (T₀ + u)‖ ^ 2) +
        2 * (bohrWeight S M α T₀ * ∫ u in (-a)..a, ‖F (T₀ + u) - G (T₀ + u)‖ ^ 2) := by
    intro T₀ hT₀
    have hW_nn := bohrWeight_nonneg S M α T₀
    have hmap : Set.MapsTo (fun u : ℝ ↦ T₀ + u) (Set.Icc (-a) a) (Set.Icc (U - 1) (2 * U + 1)) :=
      fun u hu ↦ ⟨by linarith [hT₀.1, hu.1], by linarith [hT₀.2, hu.2]⟩
    have h1 : IntervalIntegrable (fun u ↦ ‖F (T₀ + u)‖ ^ 2) volume (-a) a :=
      ((hF.comp (continuousOn_const.add continuousOn_id) hmap).norm.pow 2
        ).intervalIntegrable_of_Icc (by linarith)
    have h2 : IntervalIntegrable (fun u ↦ ‖G (T₀ + u)‖ ^ 2) volume (-a) a :=
      ((hG.comp (continuousOn_const.add continuousOn_id) hmap).norm.pow 2
        ).intervalIntegrable_of_Icc (by linarith)
    have h3 : IntervalIntegrable (fun u ↦ ‖F (T₀ + u) - G (T₀ + u)‖ ^ 2) volume (-a) a :=
      (((hF.sub hG).comp (continuousOn_const.add continuousOn_id) hmap).norm.pow 2
        ).intervalIntegrable_of_Icc (by linarith)
    have hm := intervalIntegral.integral_mono_on (by linarith : -a ≤ a) h1
      ((h2.const_mul 2).add (h3.const_mul 2)) fun u _ ↦ by
        have htri : ‖F (T₀ + u)‖ ≤ ‖G (T₀ + u)‖ + ‖F (T₀ + u) - G (T₀ + u)‖ := by
          calc ‖F (T₀ + u)‖ = ‖G (T₀ + u) + (F (T₀ + u) - G (T₀ + u))‖ := by congr 1; ring
            _ ≤ _ := norm_add_le _ _
        nlinarith [sq_nonneg (‖G (T₀ + u)‖ - ‖F (T₀ + u) - G (T₀ + u)‖), norm_nonneg (F (T₀ + u))]
    rw [intervalIntegral.integral_add (h2.const_mul 2) (h3.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
    nlinarith
  have hi_F : IntervalIntegrable
      (fun T₀ ↦ bohrWeight S M α T₀ * ∫ u in (-a)..a, ‖F (T₀ + u)‖ ^ 2) volume U (2 * U) :=
    ((continuous_bohrWeight S M α).continuousOn.mul
      (continuousOn_sliding_sq_integral hU ha ha1 hF)).intervalIntegrable_of_Icc (by linarith)
  have hi_G : IntervalIntegrable
      (fun T₀ ↦ bohrWeight S M α T₀ * ∫ u in (-a)..a, ‖G (T₀ + u)‖ ^ 2) volume U (2 * U) :=
    ((continuous_bohrWeight S M α).continuousOn.mul
      (continuousOn_sliding_sq_integral hU ha ha1 hG)).intervalIntegrable_of_Icc (by linarith)
  have hi_D : IntervalIntegrable
      (fun T₀ ↦ bohrWeight S M α T₀ * ∫ u in (-a)..a, ‖F (T₀ + u) - G (T₀ + u)‖ ^ 2)
      volume U (2 * U) :=
    ((continuous_bohrWeight S M α).continuousOn.mul
      (continuousOn_sliding_sq_integral hU ha ha1 (hF.sub hG))).intervalIntegrable_of_Icc
        (by linarith)
  have hm := intervalIntegral.integral_mono_on (by linarith) hi_F
    ((hi_G.const_mul 2).add (hi_D.const_mul 2)) hpt
  rw [intervalIntegral.integral_add (hi_G.const_mul 2) (hi_D.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
  have hmul := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hU.le)
  have hwin := sliding_window_bohr_avg_le S M α hU ha ha1
    (F := fun t ↦ ‖F t - G t‖ ^ 2) ((hF.sub hG).norm.pow 2) (fun _ _ ↦ sq_nonneg _)
  have hrew : U⁻¹ * ((2 * ∫ x in U..(2 * U), bohrWeight S M α x * ∫ u in (-a)..a, ‖G (x + u)‖ ^ 2) +
        2 * ∫ x in U..(2 * U), bohrWeight S M α x * ∫ u in (-a)..a, ‖F (x + u) - G (x + u)‖ ^ 2) =
      2 * (U⁻¹ * ∫ x in U..(2 * U), bohrWeight S M α x * ∫ u in (-a)..a, ‖G (x + u)‖ ^ 2) +
      2 * (U⁻¹ * ∫ x in U..(2 * U), bohrWeight S M α x *
        ∫ u in (-a)..a, ‖F (x + u) - G (x + u)‖ ^ 2) := by ring
  rw [hrew] at hmul
  linarith

/-- Continuity of the vertical shift difference $t \mapsto \zeta(1 + i t) - \zeta(1 + \sigma + i t)$
on $[U - 1, 2 U + 1]$ for $U \ge 5$. -/
lemma continuousOn_zeta_shift_diff_Icc {σ U : ℝ} (hU5 : 5 ≤ U) :
    ContinuousOn
      (fun t : ℝ ↦ riemannZeta (1 + (t : ℂ) * I) - riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I))
      (Set.Icc (U - 1) (2 * U + 1)) := by
  intro t ht
  have ht_pos : 0 < t := by linarith [ht.1]
  have h1 : (1 : ℂ) + (t : ℂ) * I ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hc1 : ContinuousAt (fun u : ℝ ↦ riemannZeta (1 + (u : ℂ) * I)) t :=
    ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ ↦ (1 : ℂ) + (u : ℂ) * I)
      (differentiableAt_riemannZeta h1).continuousAt
      (by fun_prop : Continuous fun u : ℝ ↦ (1 : ℂ) + (u : ℂ) * I).continuousAt
  have hc2 : ContinuousAt
      (fun u : ℝ ↦ riemannZeta (((1 + σ : ℝ) : ℂ) + (u : ℂ) * I)) t :=
    ContinuousAt.comp (g := riemannZeta)
      (f := fun u : ℝ ↦ ((1 + σ : ℝ) : ℂ) + (u : ℂ) * I)
      (differentiableAt_riemannZeta h2).continuousAt
      (by fun_prop : Continuous fun u : ℝ ↦ ((1 + σ : ℝ) : ℂ) + (u : ℂ) * I).continuousAt
  exact (hc1.sub hc2).continuousWithinAt

/-- Continuity of the derivative $t \mapsto i(\zeta' P_S + \zeta P_S')(1 + \sigma + i t)$
on $[U - 1, 2 U + 1]$ for $U \ge 5$. -/
lemma continuousOn_zeta_eulerProd_deriv_Icc {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {σ U : ℝ} (hU5 : 5 ≤ U) :
    ContinuousOn
      (fun t : ℝ ↦ I * (deriv riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) *
          eulerProdFin S (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) +
        riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) *
          deriv (eulerProdFin S) (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)))
      (Set.Icc (U - 1) (2 * U + 1)) := by
  intro t ht
  have ht_pos : 0 < t := by linarith [ht.1]
  have hs_ne : (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hz_open : {z : ℂ | z ≠ 1} ∈ 𝓝 (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) :=
    isClosed_singleton.isOpen_compl.mem_nhds hs_ne
  have hz_an : AnalyticAt ℂ riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (Filter.eventually_of_mem hz_open fun _ hz ↦ differentiableAt_riemannZeta hz)
  have hpath : Continuous fun u : ℝ ↦ ((1 + σ : ℝ) : ℂ) + (u : ℂ) * I := by fun_prop
  have hdz_cont : ContinuousAt
      (fun u : ℝ ↦ deriv riemannZeta (((1 + σ : ℝ) : ℂ) + (u : ℂ) * I)) t :=
    ContinuousAt.comp (g := deriv riemannZeta)
      (f := fun u : ℝ ↦ ((1 + σ : ℝ) : ℂ) + (u : ℂ) * I)
      hz_an.deriv.continuousAt hpath.continuousAt
  have hz_cont : ContinuousAt
      (fun u : ℝ ↦ riemannZeta (((1 + σ : ℝ) : ℂ) + (u : ℂ) * I)) t :=
    ContinuousAt.comp (g := riemannZeta)
      (f := fun u : ℝ ↦ ((1 + σ : ℝ) : ℂ) + (u : ℂ) * I)
      (differentiableAt_riemannZeta hs_ne).continuousAt hpath.continuousAt
  have hP_cont : Continuous (fun u : ℝ ↦ eulerProdFin S (((1 + σ : ℝ) : ℂ) + (u : ℂ) * I)) := by
    have hfun : (fun u : ℝ ↦ eulerProdFin S (((1 + σ : ℝ) : ℂ) + (u : ℂ) * I)) =
        fun u : ℝ ↦ ∑ A ∈ S.powerset, ((-1 : ℂ) ^ A.card) *
          Complex.exp (Complex.log ((∏ p ∈ A, p : ℕ) : ℂ) *
            -(((1 + σ : ℝ) : ℂ) + (u : ℂ) * I)) := by
      ext u; rw [eulerProdFin_eq_sum_powerset hS]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hd_ne : ((∏ p ∈ A, p : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast
          (Finset.prod_pos fun p hp ↦ (hS p (Finset.mem_powerset.mp hA hp)).pos).ne'
      rw [Complex.cpow_def_of_ne_zero hd_ne]
    rw [hfun]; exact continuous_finset_sum_c _ _ fun _ _ ↦ by fun_prop
  have hdP_cont : Continuous
      (fun u : ℝ ↦ deriv (eulerProdFin S) (((1 + σ : ℝ) : ℂ) + (u : ℂ) * I)) := by
    have hfun : (fun u : ℝ ↦ deriv (eulerProdFin S) (((1 + σ : ℝ) : ℂ) + (u : ℂ) * I)) =
        fun u : ℝ ↦ ∑ A ∈ S.powerset, ((-1 : ℂ) ^ A.card) *
          (-((Real.log (∏ p ∈ A, p : ℕ) : ℝ) : ℂ)) *
          Complex.exp (Complex.log ((∏ p ∈ A, p : ℕ) : ℂ) *
            -(((1 + σ : ℝ) : ℂ) + (u : ℂ) * I)) := by
      ext u; rw [(hasDerivAt_eulerProdFin hS _).deriv]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hd_ne : ((∏ p ∈ A, p : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast
          (Finset.prod_pos fun p hp ↦ (hS p (Finset.mem_powerset.mp hA hp)).pos).ne'
      rw [Complex.cpow_def_of_ne_zero hd_ne]
    rw [hfun]; exact continuous_finset_sum_c _ _ fun _ _ ↦ by fun_prop
  exact (continuousAt_const.mul
    ((hdz_cont.mul hP_cont.continuousAt).add
      (hz_cont.mul hdP_cont.continuousAt))).continuousWithinAt

end RiemannZeta
