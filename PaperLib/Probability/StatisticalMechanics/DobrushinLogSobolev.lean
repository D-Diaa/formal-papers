module

public import PaperLib.Probability.LogSobolev.Entropy
public import PaperLib.Probability.StatisticalMechanics.DobrushinComparison
public import PaperLib.Probability.StatisticalMechanics.IsingGlauber

import PaperLib.Probability.StatisticalMechanics.DobrushinTensorization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Discrete Logarithmic Sobolev Inequality for Dobrushin Ising Models

Discrete logarithmic Sobolev inequality for finite Ising Gibbs measures under Dobrushin's
uniqueness condition (`ProbabilityTheory.isingGibbsMeasure_discrete_logSobolev`; K. Marton,
*Ann. Probab.* **47** (2019), no. 5, Theorem 1; H. Sambale and A. Sinulis, *Bernoulli* **26**
(2020), no. 3, Theorem 2.1), with the zero-coupling product base case, `Fin 3` sharpness
counterexample, Herbst exponential MGF and Aida–Stroock moment bounds from an explicit LSI
constant, and sub-Gaussian tail and moment concentration corollaries.

## Main declarations

* `isingGibbsMeasure_integral_eq_sum`, `isingGibbsVec_flipSite_le`,
  `bernoulli_entropy_sq_le_diff_sq`, `isingGibbsMeasure_zero_discrete_logSobolev`,
  `not_uniform_discrete_logSobolev_without_dobrushin`, `ising_exp_mgf_le_of_lsi_const`,
  `ising_even_moment_le_of_lsi_const`.
* `isingGibbsMeasure_discrete_logSobolev`, `ising_exp_mgf_le_of_posDiff_sq_le`,
  `ising_upper_tail_of_posDiff_sq_le`, `ising_posPart_moment_le_of_posDiff_sq_le`,
  `ising_even_moment_le_of_discrete_logSobolev`.
-/

public section

open Finset MeasureTheory
open scoped BigOperators Matrix ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Finite-sum Ising integration, flip-site ratio, and Bernoulli entropy -/

/-- Finite-sum representation of expectation under the unit-temperature Ising Gibbs measure. -/
theorem isingGibbsMeasure_integral_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (h : V → ℝ) (f : (V → Bool) → ℝ) :
    ∫ σ, f σ ∂(isingGibbsMeasure 1 J h) = ∑ σ : V → Bool, isingGibbsVec 1 J h σ * f σ := by
  rw [integral_fintype Integrable.of_finite]
  exact sum_congr rfl fun σ _ ↦ by
    rw [smul_eq_mul, isingGibbsMeasure_real_singleton_eq_isingGibbsVec]

private lemma isingGibbsMeasure_entropy_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (h : V → ℝ) (f : (V → Bool) → ℝ) :
    (isingGibbsMeasure 1 J h).entropy f =
      (∑ σ : V → Bool, isingGibbsVec 1 J h σ * (f σ * Real.log (f σ))) -
        (∑ σ : V → Bool, isingGibbsVec 1 J h σ * f σ) *
          Real.log (∑ σ : V → Bool, isingGibbsVec 1 J h σ * f σ) := by
  rw [Measure.entropy_def, isingGibbsMeasure_integral_eq_sum, isingGibbsMeasure_integral_eq_sum]

/-- Single-site spin-flip Boltzmann ratio bound for a symmetric zero-diagonal Ising model with
row sums bounded by `α` and external field bounded by `M`. -/
theorem isingGibbsVec_flipSite_le {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} {h : V → ℝ} {α M : ℝ}
    (hJ_symm : J.IsSymm) (hJ_diag : ∀ i, J i i = 0)
    (hrow : ∀ i, ∑ j, |J i j| ≤ α) (hh : ∀ i, |h i| ≤ M) (σ : V → Bool) (i : V) :
    isingGibbsVec 1 J h (isingFlipSite σ i) ≤
      Real.exp (2 * (α + M)) * isingGibbsVec 1 J h σ := by
  set m := isingLocalField J h i σ; set μ := isingGibbsVec 1 J h; set Z := siteCondMass μ i σ
  have hZne : Z ≠ 0 := (siteCondMass_pos (isingGibbsVec_pos 1 J h) i σ).ne'
  have hT : μ (Function.update σ i true) = ((1 + Real.tanh m) / 2) * Z := by
    rw [← siteCondDist_isingGibbsVec_true hJ_symm (hJ_diag i) h σ, siteCondDist_def,
      div_mul_cancel₀ _ hZne]
  have hF : μ (Function.update σ i false) = ((1 - Real.tanh m) / 2) * Z := by
    rw [← siteCondDist_isingGibbsVec_false hJ_symm (hJ_diag i) h σ, siteCondDist_def,
      div_mul_cancel₀ _ hZne]
  have hrat : (1 + Real.tanh m) / 2 = Real.exp (2 * m) * ((1 - Real.tanh m) / 2) := by
    rw [Real.tanh_eq, show Real.exp (2 * m) = Real.exp m / Real.exp (-m) by
      rw [← Real.exp_sub]; congr 1; ring]
    field_simp [(add_pos (Real.exp_pos m) (Real.exp_pos (-m))).ne', (Real.exp_pos (-m)).ne']; ring
  have heq : μ (isingFlipSite σ i) = Real.exp (-2 * isingSpin (σ i) * m) * μ σ := by
    cases hσ : σ i
    · rw [show isingFlipSite σ i = Function.update σ i true by simp [isingFlipSite_def, hσ], hT,
        hrat, mul_assoc, ← hF,
        show Function.update σ i false = σ by rw [← hσ, Function.update_eq_self], isingSpin_false]
      ring_nf
    · rw [show isingFlipSite σ i = Function.update σ i false by simp [isingFlipSite_def, hσ], hF,
        show (1 - Real.tanh m) / 2 = Real.exp (-2 * m) * ((1 + Real.tanh m) / 2) by
          rw [hrat, ← mul_assoc, ← Real.exp_add]; simp, mul_assoc, ← hT,
        show Function.update σ i true = σ by rw [← hσ, Function.update_eq_self], isingSpin_true]
      ring_nf
  rw [heq]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (isingGibbsVec_nonneg 1 J h σ)
  have hm : |m| ≤ α + M :=
    ((abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (hh i))).trans
      (by simpa only [abs_mul, abs_isingSpin, mul_one] using add_le_add_left (hrow i) M)
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_isingSpin, mul_one]
  linarith

/-- Uniform one-site Bernoulli logarithmic Sobolev inequality: for every `p ∈ [0, 1]` and all
`a, b : ℝ`, the functional entropy of `(a^2, b^2)` under `Ber(p)` is bounded by `(a - b)^2`. -/
theorem bernoulli_entropy_sq_le_diff_sq {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (a b : ℝ) :
    let m := p * a ^ 2 + (1 - p) * b ^ 2
    p * (a ^ 2 * Real.log (a ^ 2)) + (1 - p) * (b ^ 2 * Real.log (b ^ 2)) - m * Real.log m ≤
      (a - b) ^ 2 := by
  intro m; have hp0 := hp.1; have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hm0 : 0 ≤ m := add_nonneg (mul_nonneg hp0 (sq_nonneg a)) (mul_nonneg hq0 (sq_nonneg b))
  rcases hm0.eq_or_lt with hm_eq | hm_pos
  · have hpa : p * a ^ 2 = 0 := by
      nlinarith [mul_nonneg hp0 (sq_nonneg a), mul_nonneg hq0 (sq_nonneg b)]
    simp only [← mul_assoc, hpa, show (1 - p) * b ^ 2 = 0 by linarith, ← hm_eq, zero_mul, add_zero,
      sub_zero, sq_nonneg]
  · have hlog (x : ℝ) (hx : 0 ≤ x) : x * Real.log x - x * Real.log m ≤ x * (x / m - 1) := by
      rcases hx.eq_or_lt with rfl | hx_pos
      · simp
      · rw [← mul_sub, ← Real.log_div hx_pos.ne' hm_pos.ne']
        exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx_pos hm_pos)) hx
    have hfrac : p * (1 - p) * (a + b) ^ 2 / m ≤ 1 := (div_le_one hm_pos).mpr <| by
      nlinarith [sq_nonneg (p * a - (1 - p) * b),
        show m - p * (1 - p) * (a + b) ^ 2 = (p * a - (1 - p) * b) ^ 2 by dsimp only [m]; ring]
    calc p * (a ^ 2 * Real.log (a ^ 2)) + (1 - p) * (b ^ 2 * Real.log (b ^ 2)) - m * Real.log m
        = p * (a ^ 2 * Real.log (a ^ 2) - a ^ 2 * Real.log m) +
            (1 - p) * (b ^ 2 * Real.log (b ^ 2) - b ^ 2 * Real.log m) := by dsimp only [m]; ring
      _ ≤ p * (a ^ 2 * (a ^ 2 / m - 1)) + (1 - p) * (b ^ 2 * (b ^ 2 / m - 1)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hlog _ (sq_nonneg a)) hp0)
            (mul_le_mul_of_nonneg_left (hlog _ (sq_nonneg b)) hq0)
      _ = p * (1 - p) * (a + b) ^ 2 / m * (a - b) ^ 2 := by field_simp [hm_pos.ne']; dsimp [m]; ring
      _ ≤ (a - b) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hfrac

private lemma sum_dirichlet_le_posDiff {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} {h : V → ℝ} {α M : ℝ}
    (hJ_symm : J.IsSymm) (hJ_diag : ∀ i, J i i = 0)
    (hrow : ∀ i, ∑ j, |J i j| ≤ α) (hh : ∀ i, |h i| ≤ M) (g : (V → Bool) → ℝ) :
    ∑ i : V, ∫ σ, (g σ - g (isingFlipSite σ i)) ^ 2 ∂(isingGibbsMeasure 1 J h) ≤
      (1 + Real.exp (2 * (α + M))) *
        ∑ σ : V → Bool, isingGibbsVec 1 J h σ *
          ∑ i : V, (max (g σ - g (isingFlipSite σ i)) 0) ^ 2 := by
  have hsq (x y : ℝ) : (x - y) ^ 2 = (max (x - y) 0) ^ 2 + (max (y - x) 0) ^ 2 := by
    rcases le_total y x with hxy | hxy <;>
      [rw [max_eq_left (sub_nonneg.mpr hxy), max_eq_right (sub_nonpos.mpr hxy)];
       rw [max_eq_right (sub_nonpos.mpr hxy), max_eq_left (sub_nonneg.mpr hxy)]] <;> ring
  simp_rw [isingGibbsMeasure_integral_eq_sum]
  refine (sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [← mul_sum, sum_comm]; exact congrArg _ (sum_congr rfl fun σ _ ↦ (mul_sum ..).symm))
  let e : (V → Bool) ≃ (V → Bool) := ⟨(isingFlipSite · i), (isingFlipSite · i),
    (isingFlipSite_isingFlipSite · i), (isingFlipSite_isingFlipSite · i)⟩
  rw [show ∑ σ : V → Bool, isingGibbsVec 1 J h σ * (g σ - g (isingFlipSite σ i)) ^ 2 =
      (∑ σ : V → Bool, isingGibbsVec 1 J h σ * (max (g σ - g (isingFlipSite σ i)) 0) ^ 2) +
        ∑ σ : V → Bool, isingGibbsVec 1 J h (isingFlipSite σ i) *
          (max (g σ - g (isingFlipSite σ i)) 0) ^ 2 by
      simp_rw [hsq, mul_add, sum_add_distrib]; congr 1
      rw [← Equiv.sum_comp e]; exact sum_congr rfl fun σ _ ↦ by simp [e], add_mul, one_mul]
  gcongr; rw [mul_sum]; exact sum_le_sum fun σ _ ↦ by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (isingGibbsVec_flipSite_le hJ_symm hJ_diag hrow hh σ i) (sq_nonneg _)

/-! ### 2. Unmarked zero-coupling base case and `Fin 3` sharpness counterexample -/

private lemma isingGibbsMeasure_zero_eq_bernoulliProdMeasure {V : Type*} [Fintype V] (h : V → ℝ) :
    ∃ p : V → unitInterval, isingGibbsMeasure 1 (0 : Matrix V V ℝ) h = bernoulliProdMeasure p := by
  classical
  let p : V → unitInterval := fun i ↦
    ⟨Real.exp (h i) / (Real.exp (h i) + Real.exp (-h i)),
      div_nonneg (Real.exp_pos _).le (add_pos (Real.exp_pos _) (Real.exp_pos _)).le,
      (div_le_one (add_pos (Real.exp_pos _) (Real.exp_pos _))).mpr
        (le_add_of_nonneg_right (Real.exp_pos _).le)⟩
  refine ⟨p, ?_⟩
  have hwt (σ : V → Bool) : isingBoltzmannWeight 1 (0 : Matrix V V ℝ) h σ =
      ∏ i : V, Real.exp (h i * isingSpin (σ i)) := by
    rw [isingBoltzmannWeight_def, isingHamiltonian_def, ← Real.exp_sum]; congr 1; simp
  have hZ : isingPartition 1 (0 : Matrix V V ℝ) h =
      ∏ i : V, (Real.exp (h i) + Real.exp (-h i)) := by
    rw [← sum_isingBoltzmannWeight_eq_isingPartition]; simp_rw [hwt]
    rw [← Fintype.prod_sum (fun i (b : Bool) ↦ Real.exp (h i * isingSpin b))]
    exact prod_congr rfl fun i _ ↦ by simp
  have hsing (σ : V → Bool) :
      isingGibbsMeasure 1 (0 : Matrix V V ℝ) h {σ} = bernoulliProdMeasure p {σ} := by
    have hreal : (isingGibbsMeasure 1 (0 : Matrix V V ℝ) h).real {σ} =
        (bernoulliProdMeasure p).real {σ} := by
      rw [isingGibbsMeasure_real_singleton, bernoulliProdMeasure_real_singleton, hwt, hZ,
        ← prod_div_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      cases σ i
      · simp only [isingSpin_false, mul_neg, mul_one, Bool.false_eq_true, ↓reduceIte, p]
        field_simp [(add_pos (Real.exp_pos (h i)) (Real.exp_pos (-h i))).ne']; ring
      · simp only [isingSpin_true, mul_one, ↓reduceIte, p]
    rw [measureReal_def, measureReal_def] at hreal
    rw [← ENNReal.ofReal_toReal (measure_ne_top (isingGibbsMeasure 1 0 h) {σ}),
      ← ENNReal.ofReal_toReal (measure_ne_top (bernoulliProdMeasure p) {σ}), hreal]
  ext s _
  have hs (μ : Measure (V → Bool)) : μ s = ∑ σ ∈ s.toFinset, μ {σ} := by
    nth_rw 1 [show s = ⋃ σ ∈ s.toFinset, ({σ} : Set (V → Bool)) by ext σ; simp]
    exact measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun σ _ ↦ measurableSet_singleton σ)
  rw [hs, hs]; exact sum_congr rfl fun σ _ ↦ hsing σ

/-- **Zero-coupling base case (standard Lean axioms)**: for every finite vertex set `V`,
arbitrary external field `h : V → ℝ`, and observable `g : (V → Bool) → ℝ`, the product Ising
measure `isingGibbsMeasure 1 0 h` satisfies the discrete logarithmic Sobolev inequality with
constant `1`. -/
theorem isingGibbsMeasure_zero_discrete_logSobolev {V : Type*} [Fintype V] [DecidableEq V]
    (h : V → ℝ) (g : (V → Bool) → ℝ) :
    (isingGibbsMeasure 1 (0 : Matrix V V ℝ) h).entropy (fun σ ↦ g σ ^ 2) ≤
      ∑ i : V, ∫ σ, (g σ - g (isingFlipSite σ i)) ^ 2
        ∂(isingGibbsMeasure 1 (0 : Matrix V V ℝ) h) := by
  obtain ⟨p, hmeas⟩ := isingGibbsMeasure_zero_eq_bernoulliProdMeasure h
  rw [hmeas, bernoulliProdMeasure_eq_pi]
  let ν : V → Measure Bool := fun i ↦ bernoulliMeasure true false (p i)
  refine (Measure.entropy_pi_le ν (fun _ ↦ sq_nonneg _) Integrable.of_finite
    Integrable.of_finite).trans (sum_le_sum fun i _ ↦
      integral_mono Integrable.of_finite Integrable.of_finite fun σ ↦ ?_)
  have hT : (ν i).real {true} = (p i : ℝ) := by rw [measureReal_def]; simp [ν]
  have hF : (ν i).real {false} = 1 - (p i : ℝ) := by rw [measureReal_def]; simp [ν]
  rw [Measure.entropy_def, integral_fintype Integrable.of_finite,
    integral_fintype Integrable.of_finite, Fintype.sum_bool, Fintype.sum_bool]
  simp only [smul_eq_mul, hT, hF]
  refine (bernoulli_entropy_sq_le_diff_sq (p i).2
    (g (Function.update σ i true)) (g (Function.update σ i false))).trans_eq ?_
  cases hσ : σ i
  · rw [show Function.update σ i false = σ by rw [← hσ, Function.update_eq_self],
      show Function.update σ i true = isingFlipSite σ i by simp [isingFlipSite_def, hσ]]; ring
  · rw [show Function.update σ i true = σ by rw [← hσ, Function.update_eq_self],
      show Function.update σ i false = isingFlipSite σ i by simp [isingFlipSite_def, hσ]]

private def fin3BoolEquiv : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) where
  toFun t i := match i with | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2
  invFun σ := (σ 0, σ 1, σ 2)
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv σ := by ext i; fin_cases i <;> rfl

private lemma sum_fin3_bool (F : (Fin 3 → Bool) → ℝ) :
    ∑ σ : Fin 3 → Bool, F σ =
      F (fin3BoolEquiv (true, true, true)) + F (fin3BoolEquiv (true, true, false)) +
      F (fin3BoolEquiv (true, false, true)) + F (fin3BoolEquiv (true, false, false)) +
      F (fin3BoolEquiv (false, true, true)) + F (fin3BoolEquiv (false, true, false)) +
      F (fin3BoolEquiv (false, false, true)) + F (fin3BoolEquiv (false, false, false)) := by
  rw [← Equiv.sum_comp fin3BoolEquiv]; simp only [Fintype.sum_prod_type, Fintype.sum_bool]; ring

/-- **Hypothesis-sharpness counterexample (standard Lean axioms)**: without Dobrushin's condition
`∑ j, |J i j| ≤ α < 1`, no finite constant `C : ℝ` can uniformly bound the discrete logarithmic
Sobolev inequality across symmetric zero-diagonal zero-field Ising models on `Fin 3`. -/
theorem not_uniform_discrete_logSobolev_without_dobrushin :
    ∀ C : ℝ, ∃ (J : Matrix (Fin 3) (Fin 3) ℝ) (g : (Fin 3 → Bool) → ℝ),
      J.IsSymm ∧ (∀ i, J i i = 0) ∧
      C * ∑ i : Fin 3, ∫ σ, (g σ - g (isingFlipSite σ i)) ^ 2 ∂(isingGibbsMeasure 1 J 0) <
        (isingGibbsMeasure 1 J 0).entropy (fun σ ↦ g σ ^ 2) := by
  intro C; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := max C 1; have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  set β : ℝ := Real.log (24 * K / Real.log 2) / 4
  let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 0 else β
  let g : (Fin 3 → Bool) → ℝ := fun σ ↦
    if (σ 0 && σ 1) || (σ 0 && σ 2) || (σ 1 && σ 2) then 1 else 0
  refine ⟨J, g, by ext i j; fin_cases i <;> fin_cases j <;> simp [J], fun i ↦ by simp [J], ?_⟩
  have hwt (a b c : Bool) : isingBoltzmannWeight 1 J 0 (fin3BoolEquiv (a, b, c)) =
      Real.exp (β * (isingSpin a * isingSpin b + isingSpin a * isingSpin c +
        isingSpin b * isingSpin c)) := by
    rw [isingBoltzmannWeight_def, neg_one_mul]; congr 1
    simp only [isingHamiltonian_def, Fin.sum_univ_three, Pi.zero_apply, zero_mul, sum_const_zero,
      sub_zero, J, Matrix.of_apply, fin3BoolEquiv, Equiv.coe_fn_mk]; norm_num; ring
  have hgv (a b c : Bool) : g (fin3BoolEquiv (a, b, c)) =
      if (a && b) || (a && c) || (b && c) then 1 else 0 := rfl
  have hZ : isingPartition 1 J 0 = 2 * Real.exp (3 * β) + 6 * Real.exp (-β) := by
    rw [← sum_isingBoltzmannWeight_eq_isingPartition, sum_fin3_bool]
    simp only [hwt, isingSpin_true, isingSpin_false]; ring_nf
  have hg_mean : ∑ σ : Fin 3 → Bool, isingGibbsVec 1 J 0 σ * g σ ^ 2 = 1 / 2 := by
    simp only [isingGibbsVec_def, div_mul_eq_mul_div, ← sum_div]
    rw [div_eq_iff (isingPartition_pos 1 J 0).ne', sum_fin3_bool]
    simp only [hwt, hgv, isingSpin_true, isingSpin_false, hZ, Bool.true_and, Bool.false_and,
      Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; ring_nf
  have hent : (isingGibbsMeasure 1 J 0).entropy (fun σ ↦ g σ ^ 2) = (1 / 2 : ℝ) * Real.log 2 := by
    rw [isingGibbsMeasure_entropy_eq_sum,
      sum_eq_zero (fun σ _ ↦ by dsimp only [g]; split_ifs <;> simp), hg_mean, one_div, Real.log_inv]
    ring
  have hdir_sum : ∑ i : Fin 3, ∫ σ, (g σ - g (isingFlipSite σ i)) ^ 2 ∂(isingGibbsMeasure 1 J 0) =
      12 * Real.exp (-β) / isingPartition 1 J 0 := by
    simp_rw [isingGibbsMeasure_integral_eq_sum, isingGibbsVec_def, div_mul_eq_mul_div, ← sum_div]
    congr 1; rw [Fin.sum_univ_three, sum_fin3_bool, sum_fin3_bool, sum_fin3_bool]
    have hfl0 (a b c : Bool) : isingFlipSite (fin3BoolEquiv (a, b, c)) 0 =
        fin3BoolEquiv (!a, b, c) := by ext i; fin_cases i <;> simp [fin3BoolEquiv]
    have hfl1 (a b c : Bool) : isingFlipSite (fin3BoolEquiv (a, b, c)) 1 =
        fin3BoolEquiv (a, !b, c) := by ext i; fin_cases i <;> simp [fin3BoolEquiv]
    have hfl2 (a b c : Bool) : isingFlipSite (fin3BoolEquiv (a, b, c)) 2 =
        fin3BoolEquiv (a, b, !c) := by ext i; fin_cases i <;> simp [fin3BoolEquiv]
    simp only [hfl0, hfl1, hfl2, Bool.not_true, Bool.not_false, hwt, hgv, isingSpin_true,
      isingSpin_false, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte]; ring_nf
  rw [hent, hdir_sum]
  calc C * (12 * Real.exp (-β) / isingPartition 1 J 0)
      ≤ K * (12 * Real.exp (-β) / (2 * Real.exp (3 * β))) :=
        (mul_le_mul_of_nonneg_right (le_max_left C 1) (div_nonneg (by positivity)
          (isingPartition_pos 1 J 0).le)).trans (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (by rw [hZ]; linarith [Real.exp_pos (-β)])) hK_pos.le)
    _ = K * (6 * Real.exp (-4 * β)) := by
        rw [show -4 * β = -β - 3 * β by ring, Real.exp_sub]
        field_simp [(Real.exp_pos (3 * β)).ne']; ring
    _ = (1 / 4 : ℝ) * Real.log 2 := by
        rw [show -4 * β = -Real.log (24 * K / Real.log 2) by dsimp only [β]; ring,
          Real.exp_neg, Real.exp_log (by positivity : 0 < 24 * K / Real.log 2), inv_div]
        field_simp [hK_pos.ne']; ring
    _ < (1 / 2 : ℝ) * Real.log 2 := by linarith

/-! ### 3. Unmarked Herbst MGF and Aida–Stroock moment bounds from an explicit LSI constant -/

/-- **Herbst exponential MGF bound (standard Lean axioms)**: if `isingGibbsMeasure 1 J h`
satisfies the discrete logarithmic Sobolev inequality with constant `K_lsi ≥ 0`, then every
observable `f` whose positive discrete gradient squared sums to at most `L ^ 2` satisfies the
sub-Gaussian exponential MGF bound for all `lam ≥ 0`. -/
theorem ising_exp_mgf_le_of_lsi_const {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} {h : V → ℝ} {α M K_lsi : ℝ}
    (hJ_symm : J.IsSymm) (hJ_diag : ∀ i, J i i = 0)
    (hrow : ∀ i, ∑ j, |J i j| ≤ α) (hh : ∀ i, |h i| ≤ M) (hK : 0 ≤ K_lsi)
    (hLSI : ∀ g : (V → Bool) → ℝ, (isingGibbsMeasure 1 J h).entropy (fun σ ↦ g σ ^ 2) ≤
      K_lsi * ∑ i : V, ∫ σ, (g σ - g (isingFlipSite σ i)) ^ 2 ∂(isingGibbsMeasure 1 J h))
    {f : (V → Bool) → ℝ} {L : ℝ}
    (hdiff : ∀ σ, ∑ i : V, (max (f σ - f (isingFlipSite σ i)) 0) ^ 2 ≤ L ^ 2)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑ σ : V → Bool, isingGibbsVec 1 J h σ *
        Real.exp (lam * (f σ - ∑ τ : V → Bool, isingGibbsVec 1 J h τ * f τ)) ≤
      Real.exp (K_lsi * (1 + Real.exp (2 * (α + M))) / 4 * L ^ 2 * lam ^ 2) := by
  set μ := isingGibbsVec 1 J h; have hμ1 : ∑ σ : V → Bool, μ σ = 1 := sum_isingGibbsVec_eq_one 1 J h
  let ft : (V → Bool) → ℝ := fun σ ↦ f σ - ∑ τ : V → Bool, μ τ * f τ
  set Keff : ℝ := K_lsi * (1 + Real.exp (2 * (α + M))) / 4
  have hft_mean : ∑ σ : V → Bool, μ σ * ft σ = 0 := by
    simp only [ft, mul_sub, sum_sub_distrib, ← sum_mul, hμ1, one_mul, sub_self]
  let Z : ℝ → ℝ := fun t ↦ ∑ σ : V → Bool, μ σ * Real.exp (t * ft σ)
  have hZ_pos (t : ℝ) : 0 < Z t :=
    sum_pos (fun σ _ ↦ mul_pos (isingGibbsVec_pos 1 J h σ) (Real.exp_pos _)) univ_nonempty
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp [hμ1]
  have hent_le (t : ℝ) (ht : 0 ≤ t) :
      (isingGibbsMeasure 1 J h).entropy (fun σ ↦ Real.exp (t * ft σ)) ≤
        Keff * L ^ 2 * t ^ 2 * Z t := by
    let g : (V → Bool) → ℝ := fun σ ↦ Real.exp (t * ft σ / 2)
    have hg_sq (σ : V → Bool) : g σ ^ 2 = Real.exp (t * ft σ) := by
      dsimp only [g]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hpt (σ : V → Bool) (i : V) : max (g σ - g (isingFlipSite σ i)) 0 ≤
        (t / 2) * g σ * max (f σ - f (isingFlipSite σ i)) 0 := by
      rcases le_total (f σ) (f (isingFlipSite σ i)) with hle | hle
      · rw [max_eq_right (sub_nonpos.mpr (Real.exp_le_exp.mpr (by dsimp only [ft]; nlinarith)))]
        exact mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) (le_max_right _ _)
      · set d := t * (f σ - f (isingFlipSite σ i)) / 2
        have hsub : g σ - g (isingFlipSite σ i) = g σ * (1 - Real.exp (-d)) := by
          rw [show g (isingFlipSite σ i) = g σ * Real.exp (-d) by
            dsimp only [g, ft, d]; rw [← Real.exp_add]; congr 1; ring]; ring
        rw [max_eq_left (hsub ▸ mul_nonneg (Real.exp_pos _).le
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by dsimp only [d]; nlinarith)))),
          max_eq_left (sub_nonneg.mpr hle), hsub]
        exact (mul_le_mul_of_nonneg_left (show 1 - Real.exp (-d) ≤ d by
          linarith [Real.add_one_le_exp (-d)]) (Real.exp_pos _).le).trans_eq (by dsimp [d]; ring)
    calc (isingGibbsMeasure 1 J h).entropy (fun σ ↦ Real.exp (t * ft σ))
        = (isingGibbsMeasure 1 J h).entropy (fun σ ↦ g σ ^ 2) := by simp_rw [hg_sq]
      _ ≤ K_lsi * ((1 + Real.exp (2 * (α + M))) *
            ∑ σ : V → Bool, μ σ * ((t ^ 2 / 4) * Real.exp (t * ft σ) * L ^ 2)) :=
          (hLSI g).trans <| mul_le_mul_of_nonneg_left
            ((sum_dirichlet_le_posDiff hJ_symm hJ_diag hrow hh g).trans <|
              mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left
                ((show ∑ i : V, (max (g σ - g (isingFlipSite σ i)) 0) ^ 2 ≤
                    (t ^ 2 / 4) * Real.exp (t * ft σ) *
                      ∑ i : V, (max (f σ - f (isingFlipSite σ i)) 0) ^ 2 by
                  rw [mul_sum]; exact sum_le_sum fun i _ ↦ (pow_le_pow_left₀ (le_max_right _ _)
                    (hpt σ i) 2).trans_eq (by rw [← hg_sq σ]; ring)).trans
                  (mul_le_mul_of_nonneg_left (hdiff σ) (by positivity)))
                (isingGibbsVec_nonneg 1 J h σ)) (by positivity)) hK
      _ = Keff * L ^ 2 * t ^ 2 * Z t := by
          dsimp only [Keff, Z]; rw [mul_sum, mul_sum, mul_sum]
          exact sum_congr rfl fun _ _ ↦ by ring
  let Φ : ℝ → ℝ := fun t ↦ Real.log (Z t); have hZ0 : Z 0 = 1 := by simp [Z, hμ1]
  have hΦ_deriv (t : ℝ) :
      HasDerivAt Φ ((∑ σ : V → Bool, μ σ * (ft σ * Real.exp (t * ft σ))) / Z t) t :=
    (HasDerivAt.fun_sum fun σ _ ↦
      ((((hasDerivAt_id t).mul_const (ft σ)).exp).const_mul (μ σ)).congr_deriv
        (by simp only [id_eq, one_mul]; ring)).log (hZ_pos t).ne'
  let ψ : ℝ → ℝ := fun t ↦ if t = 0 then 0 else Φ t / t
  have hψ_cont0 : ContinuousAt ψ 0 := by
    have h0 : HasDerivAt Φ 0 0 := by simpa [hZ0, hft_mean] using hΦ_deriv 0
    have htend : Filter.Tendsto ψ (𝓝[≠] 0) (𝓝 (ψ 0)) := by
      simp only [ψ, ↓reduceIte]
      refine (hasDerivAt_iff_tendsto_slope_zero.mp h0).congr'
        (eventually_nhdsWithin_of_forall fun t ht ↦ by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
          simp [Φ, hZ0, smul_eq_mul, div_eq_inv_mul, ht])
    rw [continuousAt_iff_continuous_left'_right']
    exact ⟨htend.mono_left (nhdsWithin_mono 0 fun _ ↦ ne_of_lt),
      htend.mono_left (nhdsWithin_mono 0 fun _ ↦ ne_of_gt)⟩
  have hψ_deriv (t : ℝ) (ht : 0 < t) :
      HasDerivAt ψ ((isingGibbsMeasure 1 J h).entropy (fun σ ↦ Real.exp (t * ft σ)) /
        (t ^ 2 * Z t)) t := by
    have heq : ψ =ᶠ[𝓝 t] fun s ↦ Φ s / s :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s (hs : 0 < s) ↦ by simp [ψ, hs.ne']
    refine (((hΦ_deriv t).div (hasDerivAt_id t) ht.ne').congr_of_eventuallyEq heq).congr_deriv ?_
    have hS : (∑ σ : V → Bool, μ σ * (Real.exp (t * ft σ) * (t * ft σ))) =
        t * ∑ σ : V → Bool, μ σ * (ft σ * Real.exp (t * ft σ)) := by
      rw [mul_sum]; exact sum_congr rfl fun σ _ ↦ by ring
    have hz : Z t ≠ 0 := (hZ_pos t).ne'
    rw [isingGibbsMeasure_entropy_eq_sum]; simp only [Real.log_exp, id_eq, Φ]
    dsimp only [Z] at hz ⊢; rw [hS]
    generalize ∑ σ : V → Bool, μ σ * Real.exp (t * ft σ) = z at hz ⊢
    generalize ∑ σ : V → Bool, μ σ * (ft σ * Real.exp (t * ft σ)) = s; field_simp [ht.ne', hz]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ
    (fun t ↦ (isingGibbsMeasure 1 J h).entropy (fun σ ↦ Real.exp (t * ft σ)) / (t ^ 2 * Z t))
    hlam_pos (fun t ht ↦ (eq_or_lt_of_le ht.1).elim (fun h0 ↦ h0 ▸ hψ_cont0.continuousWithinAt)
      fun hp ↦ (hψ_deriv t hp).continuousAt.continuousWithinAt) (fun t ht ↦ hψ_deriv t ht.1)
  have hdl : (isingGibbsMeasure 1 J h).entropy (fun σ ↦ Real.exp (c * ft σ)) / (c ^ 2 * Z c) ≤
      Keff * L ^ 2 :=
    (div_le_iff₀ (mul_pos (sq_pos_of_pos hc.1) (hZ_pos c))).mpr
      ((hent_le c hc.1.le).trans_eq (by ring))
  rw [eq_div_iff (sub_pos.mpr hlam_pos).ne'] at hslope
  have hψl : Φ lam / lam ≤ Keff * L ^ 2 * lam := by
    have : ψ 0 = 0 ∧ ψ lam = Φ lam / lam := by simp [ψ, hlam_pos.ne']
    nlinarith
  rw [div_le_iff₀ hlam_pos] at hψl
  simpa only [Φ, Real.exp_log (hZ_pos lam)] using
    Real.exp_le_exp.mpr (show Φ lam ≤ Keff * L ^ 2 * lam ^ 2 by nlinarith)

private lemma posPart_rpow_half_sub_sq_le {q : ℝ} (hq : 2 < q) (a b : ℝ) :
    (max (|a| ^ (q / 2) - |b| ^ (q / 2)) 0) ^ 2 ≤ (q ^ 2 / 4) * (a - b) ^ 2 * |a| ^ (q - 2) := by
  rcases le_or_gt |a| |b| with hab | hlt
  · rw [max_eq_right (sub_nonpos.mpr (Real.rpow_le_rpow (abs_nonneg a) hab (by linarith))),
      zero_pow two_ne_zero]; positivity
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (q / 2))
      (fun x ↦ (q / 2) * x ^ (q / 2 - 1)) hlt
      (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ q / 2)).continuousOn
      (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt (abs_nonneg b) hx.1).ne'))
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
    have hdiff_nn : 0 ≤ |a| ^ (q / 2) - |b| ^ (q / 2) :=
      sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg b) hlt.le (by linarith))
    have hdiff_le : |a| ^ (q / 2) - |b| ^ (q / 2) ≤ (q / 2) * |a| ^ (q / 2 - 1) * (|a| - |b|) :=
      hslope ▸ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ((abs_nonneg b).trans hc.1.le) hc.2.le (by linarith)) (by linarith))
        (sub_pos.mpr hlt).le
    have habs_sq : (|a| - |b|) ^ 2 ≤ (a - b) ^ 2 := by
      rw [← sq_abs (|a| - |b|), ← sq_abs (a - b)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub a b) 2
    rw [max_eq_left hdiff_nn]
    calc (|a| ^ (q / 2) - |b| ^ (q / 2)) ^ 2
        ≤ (q ^ 2 / 4) * (|a| - |b|) ^ 2 * (|a| ^ (q / 2 - 1)) ^ 2 :=
          (pow_le_pow_left₀ hdiff_nn hdiff_le 2).trans_eq (by ring)
      _ ≤ (q ^ 2 / 4) * (a - b) ^ 2 * (|a| ^ (q / 2 - 1)) ^ 2 := by gcongr
      _ = (q ^ 2 / 4) * (a - b) ^ 2 * |a| ^ (q - 2) := by
          congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg a)]; congr 1
          push_cast; ring

private lemma power_mean_mono {S : Type*} [Fintype S] {μ : S → ℝ} (hμ : IsProbDist μ)
    {x : S → ℝ} (hx : ∀ s, 0 ≤ x s) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (∑ s : S, μ s * x s ^ u) ^ (1 / u) ≤ (∑ s : S, μ s * x s ^ v) ^ (1 / v) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hconv := (convexOn_rpow ((one_le_div hu).mpr huv)).map_sum_le (t := Finset.univ) (w := μ)
    (p := fun s ↦ x s ^ u) (fun s _ ↦ hμ.nonneg s) hμ.sum_eq_one
    (fun s _ ↦ Real.rpow_nonneg (hx s) u)
  simp only [smul_eq_mul] at hconv
  rw [show ∑ s : S, μ s * (x s ^ u) ^ (v / u) = ∑ s : S, μ s * x s ^ v from
    sum_congr rfl fun s _ ↦ by rw [← Real.rpow_mul (hx s), mul_div_cancel₀ _ hu.ne']] at hconv
  have hnn : 0 ≤ ∑ s : S, μ s * x s ^ u :=
    sum_nonneg fun s _ ↦ mul_nonneg (hμ.nonneg s) (Real.rpow_nonneg (hx s) u)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hconv (div_nonneg zero_le_one hv.le)
  rwa [← Real.rpow_mul hnn, show v / u * (1 / v) = 1 / u by field_simp [hu.ne', hv.ne']] at hpow

private lemma ising_variance_le_dirichlet {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} {h : V → ℝ} {α : ℝ} (hα : α < 1)
    (hJ_symm : J.IsSymm) (hJ_diag : ∀ i, J i i = 0) (hrow : ∀ i, ∑ j, |J i j| ≤ α)
    {f : (V → Bool) → ℝ} (hf_mean : ∑ σ : V → Bool, isingGibbsVec 1 J h σ * f σ = 0) :
    ∑ σ : V → Bool, isingGibbsVec 1 J h σ * f σ ^ 2 ≤
      (1 - α)⁻¹ * ∑ σ : V → Bool, isingGibbsVec 1 J h σ *
        ∑ i : V, (f σ - f (isingFlipSite σ i)) ^ 2 := by
  set μ := isingGibbsVec 1 J h; have hμ1 : ∑ σ : V → Bool, μ σ = 1 := sum_isingGibbsVec_eq_one 1 J h
  by_cases hV : Nonempty V
  · have hμ_pos := isingGibbsVec_pos 1 J h
    have hperron : Matrix.perronRoot (dobrushinMatrix μ) ≤ α :=
      perronRoot_le_of_row_sum_le (dobrushinMatrix_nonneg μ) fun i ↦
        (sum_le_sum fun j _ ↦ dobrushinMatrix_isingGibbsVec_le hJ_symm (hJ_diag i) h j).trans
          (hrow i)
    have hpoinc := wu_dobrushin_poincare (isProbDist_isingGibbsVec 1 J h) hμ_pos f
    have hdir_le : ∑ i : V, l2Inner μ f (f - heatBathSite μ i *ᵥ f) ≤
        ∑ σ : V → Bool, μ σ * ∑ i : V, (f σ - f (isingFlipSite σ i)) ^ 2 := by
      rw [show ∑ i : V, l2Inner μ f (f - heatBathSite μ i *ᵥ f) =
          ∑ i : V, ∑ σ : V → Bool, μ σ * (f σ - (heatBathSite μ i *ᵥ f) σ) ^ 2 from
        sum_congr rfl fun i _ ↦ by
          rw [l2Inner_sub_heatBathSite_mulVec_eq_self]; simp only [l2Inner_def, Pi.sub_apply, sq]]
      refine (sum_le_sum fun i _ ↦ sum_le_sum fun σ _ ↦
        mul_le_mul_of_nonneg_left ?_ (hμ_pos σ).le).trans_eq
        (by rw [sum_comm]; exact sum_congr rfl fun σ _ ↦ (mul_sum ..).symm)
      have hsum_c : siteCondDist μ i σ true + siteCondDist μ i σ false = 1 := by
        simpa [Fintype.sum_bool] using sum_siteCondDist hμ_pos i σ
      have hdiff_eq : f σ - (heatBathSite μ i *ᵥ f) σ =
          siteCondDist μ i σ (!σ i) * (f σ - f (isingFlipSite σ i)) := by
        rw [heatBathSite_mulVec, Fintype.sum_bool]
        cases hσ : σ i <;> simp only [Bool.not_false, Bool.not_true, isingFlipSite_def, hσ] <;>
          [rw [show Function.update σ i false = σ by rw [← hσ, Function.update_eq_self]];
           rw [show Function.update σ i true = σ by rw [← hσ, Function.update_eq_self]]] <;>
          linear_combination -f σ * hsum_c
      have hc01 : 0 ≤ siteCondDist μ i σ (!σ i) ∧ siteCondDist μ i σ (!σ i) ≤ 1 := by
        have hT0 := siteCondDist_nonneg (fun w ↦ (hμ_pos w).le) i σ true
        have hF0 := siteCondDist_nonneg (fun w ↦ (hμ_pos w).le) i σ false
        cases σ i <;> simp <;> constructor <;> linarith
      rw [hdiff_eq, mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    rw [show l2Inner μ f (fun _ ↦ 1) = 0 by simpa [l2Inner_def] using hf_mean, zero_pow two_ne_zero,
      sub_zero, show l2Inner μ f f = ∑ σ : V → Bool, μ σ * f σ ^ 2 by simp only [l2Inner_def, sq]]
      at hpoinc
    rw [inv_mul_eq_div, le_div_iff₀' (sub_pos.mpr hα)]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hperron 1) (sum_nonneg fun σ _ ↦
      mul_nonneg (hμ_pos σ).le (sq_nonneg _))).trans (hpoinc.trans hdir_le)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have hconst (σ : V → Bool) : f σ = 0 := by
      simpa only [show ∀ τ : V → Bool, f τ = f σ from fun τ ↦ congrArg f (Subsingleton.elim τ σ),
        ← sum_mul, hμ1, one_mul] using hf_mean
    simp [hconst]

/-- **Aida–Stroock `2p`-th moment inequality (standard Lean axioms)**: if `isingGibbsMeasure 1 J h`
satisfies Dobrushin's condition `∑ j, |J i j| ≤ α < 1` and the discrete logarithmic Sobolev
inequality with constant `K_lsi ≥ 0`, then every centered observable `f` satisfies the `L^{2p}`
Efron–Stein moment bound for every integer `p ≥ 1`. -/
theorem ising_even_moment_le_of_lsi_const {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} {h : V → ℝ} {α M K_lsi : ℝ}
    (hα : α < 1) (hJ_symm : J.IsSymm) (hJ_diag : ∀ i, J i i = 0)
    (hrow : ∀ i, ∑ j, |J i j| ≤ α) (hh : ∀ i, |h i| ≤ M) (hK : 0 ≤ K_lsi)
    (hLSI : ∀ g : (V → Bool) → ℝ, (isingGibbsMeasure 1 J h).entropy (fun σ ↦ g σ ^ 2) ≤
      K_lsi * ∑ i : V, ∫ σ, (g σ - g (isingFlipSite σ i)) ^ 2 ∂(isingGibbsMeasure 1 J h))
    {f : (V → Bool) → ℝ} (hf_mean : ∑ σ : V → Bool, isingGibbsVec 1 J h σ * f σ = 0)
    {p : ℕ} (hp : 1 ≤ p) :
    (∑ σ : V → Bool, isingGibbsVec 1 J h σ * (f σ) ^ (2 * p)) ^ (1 / (p : ℝ)) ≤
      ((1 - α)⁻¹ + K_lsi * (1 + Real.exp (2 * (α + M)))) * (p : ℝ) *
        (∑ σ : V → Bool, isingGibbsVec 1 J h σ *
          (∑ i : V, (f σ - f (isingFlipSite σ i)) ^ 2) ^ p) ^ (1 / (p : ℝ)) := by
  set μ := isingGibbsVec 1 J h
  let W : (V → Bool) → ℝ := fun σ ↦ ∑ i : V, (f σ - f (isingFlipSite σ i)) ^ 2
  have hW_nn (σ : V → Bool) : 0 ≤ W σ := sum_nonneg fun i _ ↦ sq_nonneg _
  set Ep : ℝ := (∑ σ : V → Bool, μ σ * W σ ^ p) ^ (1 / (p : ℝ))
  have hEp_nn : 0 ≤ Ep := Real.rpow_nonneg
    (sum_nonneg fun σ _ ↦ mul_nonneg (isingGibbsVec_nonneg 1 J h σ) (pow_nonneg (hW_nn σ) p)) _
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hp)
  have hp_ge1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
  by_cases hf0 : ∀ σ : V → Bool, f σ = 0
  · rw [show (∑ σ : V → Bool, μ σ * (f σ) ^ (2 * p)) ^ (1 / (p : ℝ)) = 0 by
      simp [hf0, zero_pow (by omega : 2 * p ≠ 0), Real.zero_rpow (inv_ne_zero hp_pos.ne')]]
    positivity
  push Not at hf0; obtain ⟨σ₀, hσ₀⟩ := hf0
  have hEp_eq : ∑ σ : V → Bool, μ σ * W σ ≤ Ep := by
    simpa only [Real.rpow_natCast, Real.rpow_one, div_one] using
      power_mean_mono (isProbDist_isingGibbsVec 1 J h) hW_nn zero_lt_one hp_ge1
  have hvar : ∑ σ : V → Bool, μ σ * f σ ^ 2 ≤ (1 - α)⁻¹ * Ep :=
    (ising_variance_le_dirichlet hα hJ_symm hJ_diag hrow hf_mean).trans
      (mul_le_mul_of_nonneg_left hEp_eq (inv_nonneg.mpr (sub_pos.mpr hα).le))
  rcases eq_or_lt_of_le hp with rfl | hp_gt1
  · simp only [mul_one, Nat.cast_one, div_one, Real.rpow_one]
    nlinarith [show 0 ≤ K_lsi * (1 + Real.exp (2 * (α + M))) * Ep by positivity]
  have h2p_gt2 : (2 : ℝ) < 2 * (p : ℝ) := by
    have : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp_gt1; linarith
  set Keff : ℝ := K_lsi * (1 + Real.exp (2 * (α + M))) / 4
  let Mom : ℝ → ℝ := fun q ↦ ∑ σ : V → Bool, μ σ * |f σ| ^ q
  let F : ℝ → ℝ := fun q ↦ (Mom q) ^ (2 / q)
  have hMom_pos (q : ℝ) (hq : 0 < q) : 0 < Mom q := sum_pos'
    (fun σ _ ↦ mul_nonneg (isingGibbsVec_nonneg 1 J h σ) (Real.rpow_nonneg (abs_nonneg _) _))
    ⟨σ₀, mem_univ σ₀, mul_pos (isingGibbsVec_pos 1 J h σ₀)
      (Real.rpow_pos_of_pos (abs_pos.mpr hσ₀) q)⟩
  have hMom_deriv (q : ℝ) (hq : 0 < q) :
      HasDerivAt Mom (∑ σ : V → Bool, μ σ * (|f σ| ^ q * Real.log |f σ|)) q := by
    refine HasDerivAt.fun_sum fun σ _ ↦ HasDerivAt.const_mul (μ σ) ?_
    by_cases hfs : f σ = 0
    · simpa [hfs, Real.zero_rpow hq.ne'] using (hasDerivAt_const q (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hq) fun s (hs : 0 < s) ↦ by
          simp [Real.zero_rpow hs.ne'])
    · have hpos : 0 < |f σ| := abs_pos.mpr hfs
      change HasDerivAt (fun s : ℝ ↦ |f σ| ^ s) (|f σ| ^ q * Real.log |f σ|) q
      rw [show (fun s : ℝ ↦ |f σ| ^ s) = fun s ↦ Real.exp (Real.log |f σ| * s) from
        funext fun s ↦ Real.rpow_def_of_pos hpos s]
      exact (((hasDerivAt_id q).const_mul (Real.log |f σ|)).exp).congr_deriv
        (by rw [← Real.rpow_def_of_pos hpos]; simp)
  have hF_deriv (q : ℝ) (hq : 0 < q) :
      HasDerivAt F (F q * (2 / q ^ 2) *
        (isingGibbsMeasure 1 J h).entropy (fun σ ↦ |f σ| ^ q) / Mom q) q := by
    have hinv : HasDerivAt (fun s : ℝ ↦ 2 / s) (-2 / q ^ 2) q := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hq.ne').const_mul (2 : ℝ)
    have hexp := (hinv.mul ((hMom_deriv q hq).log (hMom_pos q hq).ne')).exp
    have heq : F =ᶠ[𝓝 q] fun s ↦ Real.exp ((2 / s) * Real.log (Mom s)) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hq) fun s (hs : 0 < s) ↦ by
        dsimp only [F]; rw [Real.rpow_def_of_pos (hMom_pos s hs), mul_comm]
    refine (hexp.congr_of_eventuallyEq heq).congr_deriv ?_
    have hqM : (∑ σ : V → Bool, μ σ * (|f σ| ^ q * Real.log (|f σ| ^ q))) =
        q * ∑ σ : V → Bool, μ σ * (|f σ| ^ q * Real.log |f σ|) := by
      rw [mul_sum]; refine sum_congr rfl fun σ _ ↦ ?_
      by_cases hfs : f σ = 0
      · simp [hfs, Real.zero_rpow hq.ne']
      · rw [Real.log_rpow (abs_pos.mpr hfs)]; ring
    have hMq_ne := (hMom_pos q hq).ne'
    simp only [Pi.mul_apply, isingGibbsMeasure_entropy_eq_sum]
    rw [show Real.exp (2 / q * Real.log (Mom q)) = F q by
      dsimp only [F]; rw [Real.rpow_def_of_pos (hMom_pos q hq), mul_comm], hqM]
    dsimp only [Mom] at hMq_ne ⊢
    generalize ∑ σ : V → Bool, μ σ * |f σ| ^ q = m at hMq_ne ⊢
    field_simp [hq.ne', hMq_ne]; ring
  have hF_deriv_le (q : ℝ) (hq2 : 2 < q) (hqp : q < 2 * (p : ℝ)) :
      F q * (2 / q ^ 2) * (isingGibbsMeasure 1 J h).entropy (fun σ ↦ |f σ| ^ q) / Mom q ≤
        2 * Keff * Ep := by
    have hq0 : 0 < q := by linarith
    let g : (V → Bool) → ℝ := fun σ ↦ |f σ| ^ (q / 2)
    have hg_sq (σ : V → Bool) : g σ ^ 2 = |f σ| ^ q := by
      dsimp only [g]; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; congr 1
      push_cast; ring
    have hent_q : (isingGibbsMeasure 1 J h).entropy (fun σ ↦ |f σ| ^ q) ≤
        Keff * q ^ 2 * ∑ σ : V → Bool, μ σ * W σ * |f σ| ^ (q - 2) := by
      calc (isingGibbsMeasure 1 J h).entropy (fun σ ↦ |f σ| ^ q)
          = (isingGibbsMeasure 1 J h).entropy (fun σ ↦ g σ ^ 2) := by simp_rw [hg_sq]
        _ ≤ K_lsi * ((1 + Real.exp (2 * (α + M))) * ∑ σ : V → Bool, μ σ *
              ∑ i : V, (q ^ 2 / 4) * (f σ - f (isingFlipSite σ i)) ^ 2 * |f σ| ^ (q - 2)) :=
            (hLSI g).trans <| mul_le_mul_of_nonneg_left
              ((sum_dirichlet_le_posDiff hJ_symm hJ_diag hrow hh g).trans <|
                mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left
                  (sum_le_sum fun i _ ↦ posPart_rpow_half_sub_sq_le hq2 (f σ)
                    (f (isingFlipSite σ i))) (isingGibbsVec_nonneg 1 J h σ)) (by positivity)) hK
        _ = Keff * q ^ 2 * ∑ σ : V → Bool, μ σ * W σ * |f σ| ^ (q - 2) := by
            rw [mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun σ _ ↦ ?_
            dsimp only [W, Keff]; simp_rw [mul_sum, sum_mul, mul_sum]
            exact sum_congr rfl fun _ _ ↦ by ring
    have hconj : Real.HolderConjugate (q / 2) (q / (q - 2)) := Real.holderConjugate_iff.mpr
      ⟨by linarith, by field_simp [hq0.ne', (sub_pos.mpr hq2).ne']; ring⟩
    have hmul_rpow (a b r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r) :
        |a ^ r⁻¹ * b| ^ r = a * b ^ r := by
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ha _) hb),
        Real.mul_rpow (Real.rpow_nonneg ha _) hb, ← Real.rpow_mul ha, inv_mul_cancel₀ hr.ne',
        Real.rpow_one]
    have hholder : ∑ σ : V → Bool, μ σ * W σ * |f σ| ^ (q - 2) ≤
        (∑ σ : V → Bool, μ σ * W σ ^ (q / 2)) ^ (2 / q) * (Mom q) ^ ((q - 2) / q) := by
      rw [show ∑ σ : V → Bool, μ σ * W σ * |f σ| ^ (q - 2) =
          ∑ σ : V → Bool, (μ σ ^ (q / 2)⁻¹ * W σ) * (μ σ ^ (q / (q - 2))⁻¹ * |f σ| ^ (q - 2)) from
        sum_congr rfl fun σ _ ↦ by
          have hμs : μ σ ^ (q / 2)⁻¹ * μ σ ^ (q / (q - 2))⁻¹ = μ σ := by
            rw [← Real.rpow_add (isingGibbsVec_pos 1 J h σ),
              show (q / 2)⁻¹ + (q / (q - 2))⁻¹ = 1 by
                field_simp [hq0.ne', (sub_pos.mpr hq2).ne']; ring, Real.rpow_one]
          linear_combination -W σ * |f σ| ^ (q - 2) * hμs]
      refine (Real.inner_le_Lp_mul_Lq univ _ _ hconj).trans_eq (congrArg₂ (· * ·) ?_ ?_)
      · rw [one_div_div]; exact congrArg (· ^ _) (sum_congr rfl fun σ _ ↦
          hmul_rpow _ _ _ (isingGibbsVec_nonneg 1 J h σ) (hW_nn σ) (by linarith))
      · rw [one_div_div]; exact congrArg (· ^ _) (sum_congr rfl fun σ _ ↦ by
          rw [hmul_rpow _ _ _ (isingGibbsVec_nonneg 1 J h σ) (Real.rpow_nonneg (abs_nonneg _) _)
            (div_pos hq0 (sub_pos.mpr hq2)), ← Real.rpow_mul (abs_nonneg _),
            show (q - 2) * (q / (q - 2)) = q by field_simp [(sub_pos.mpr hq2).ne']])
    have hW_le : (∑ σ : V → Bool, μ σ * W σ ^ (q / 2)) ^ (2 / q) ≤ Ep := by
      simpa only [one_div_div, Real.rpow_natCast] using power_mean_mono
        (isProbDist_isingGibbsVec 1 J h) hW_nn
        (by linarith : (0 : ℝ) < q / 2) (by linarith : q / 2 ≤ (p : ℝ))
    have hMom_cancel : F q * (Mom q) ^ ((q - 2) / q) / Mom q = 1 := by
      dsimp only [F]; rw [← Real.rpow_add (hMom_pos q hq0),
        show 2 / q + (q - 2) / q = 1 by field_simp [hq0.ne']; ring, Real.rpow_one,
        div_self (hMom_pos q hq0).ne']
    have hMq_nn : 0 ≤ Mom q := (hMom_pos q hq0).le
    have hFq_nn : 0 ≤ F q := Real.rpow_nonneg hMq_nn _
    calc F q * (2 / q ^ 2) * (isingGibbsMeasure 1 J h).entropy (fun σ ↦ |f σ| ^ q) / Mom q
        ≤ F q * (2 / q ^ 2) * (Keff * q ^ 2 * ((∑ σ : V → Bool, μ σ * W σ ^ (q / 2)) ^ (2 / q) *
            (Mom q) ^ ((q - 2) / q))) / Mom q := by
          gcongr; exact hent_q.trans (mul_le_mul_of_nonneg_left hholder (by positivity))
      _ = 2 * Keff * (∑ σ : V → Bool, μ σ * W σ ^ (q / 2)) ^ (2 / q) *
            (F q * (Mom q) ^ ((q - 2) / q) / Mom q) := by
          field_simp [hq0.ne', (hMom_pos q hq0).ne']
      _ ≤ 2 * Keff * Ep := by rw [hMom_cancel, mul_one]; gcongr
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F
    (fun q ↦ F q * (2 / q ^ 2) * (isingGibbsMeasure 1 J h).entropy (fun σ ↦ |f σ| ^ q) / Mom q)
    h2p_gt2 (fun q hq ↦ (hF_deriv q (by linarith [hq.1])).continuousAt.continuousWithinAt)
    (fun q hq ↦ hF_deriv q (by linarith [hq.1]))
  rw [eq_div_iff (sub_pos.mpr h2p_gt2).ne'] at hslope
  have hF_bound : F (2 * (p : ℝ)) - F 2 ≤ 2 * Keff * Ep * (2 * (p : ℝ) - 2) :=
    hslope ▸ mul_le_mul_of_nonneg_right (hF_deriv_le c hc.1 hc.2) (sub_pos.mpr h2p_gt2).le
  have hF2 : F 2 = ∑ σ : V → Bool, μ σ * f σ ^ 2 := by
    dsimp only [F, Mom]; rw [div_self two_ne_zero, Real.rpow_one]
    exact sum_congr rfl fun σ _ ↦ by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  have hF2p : F (2 * (p : ℝ)) = (∑ σ : V → Bool, μ σ * (f σ) ^ (2 * p)) ^ (1 / (p : ℝ)) := by
    dsimp only [F, Mom]; rw [show 2 / (2 * (p : ℝ)) = 1 / (p : ℝ) by field_simp [hp_pos.ne']]
    congr 1; exact sum_congr rfl fun σ _ ↦ by
      rw [show 2 * (p : ℝ) = ((2 * p : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        pow_mul, sq_abs, ← pow_mul]
  rw [← hF2p]
  have hinv_p : F 2 ≤ (1 - α)⁻¹ * (p : ℝ) * Ep := (hF2.symm ▸ hvar).trans
    (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (inv_nonneg.mpr (sub_pos.mpr hα).le) hp_ge1) hEp_nn)
  have hKeff_nn : 0 ≤ Keff * Ep := mul_nonneg (by positivity) hEp_nn
  calc F (2 * (p : ℝ)) ≤ (1 - α)⁻¹ * (p : ℝ) * Ep + 4 * Keff * (p : ℝ) * Ep := by nlinarith
    _ = ((1 - α)⁻¹ + K_lsi * (1 + Real.exp (2 * (α + M)))) * (p : ℝ) * Ep := by
        dsimp only [Keff]; ring

/-! ### 4. Dobrushin Ising discrete Log-Sobolev inequality and concentration corollaries -/

private lemma one_add_exp_two_add_le {α M : ℝ} (hM : 0 ≤ M) :
    1 + Real.exp (2 * (α + M)) ≤ (1 + Real.exp (2 * α)) * Real.exp (2 * M) := by
  rw [show 2 * (α + M) = 2 * α + 2 * M by ring, Real.exp_add]
  nlinarith [Real.exp_pos (2 * α), Real.one_le_exp (by linarith : 0 ≤ 2 * M)]

/-- **Discrete logarithmic Sobolev inequality for Dobrushin Ising models** (K. Marton,
*Ann. Probab.* **47** (2019), no. 5, Theorem 1; H. Sambale and A. Sinulis, *Bernoulli* **26**
(2020), no. 3, Theorem 2.1): for every `α ∈ [0, 1)`, there exist constants `c₀, C₀ > 0` depending
only on `α` such that every finite symmetric zero-diagonal Ising model with `∑ j, |J i j| ≤ α`
and `|h i| ≤ M` (`M ≥ 0`) satisfies the discrete LSI with constant `C₀ * Real.exp (c₀ * M)`. -/
theorem isingGibbsMeasure_discrete_logSobolev.{u} :
    ∀ {α : ℝ}, 0 ≤ α → α < 1 →
      ∃ c₀ > 0, ∃ C₀ > 0,
        ∀ {V : Type u} [Fintype V] [DecidableEq V] (J : Matrix V V ℝ) (h : V → ℝ) (M : ℝ),
          0 ≤ M → J.IsSymm → (∀ i, J i i = 0) → (∀ i, ∑ j, |J i j| ≤ α) → (∀ i, |h i| ≤ M) →
          ∀ (g : (V → Bool) → ℝ),
            (isingGibbsMeasure 1 J h).entropy (fun σ ↦ g σ ^ 2) ≤
              C₀ * Real.exp (c₀ * M) *
                ∑ i : V, ∫ σ, (g σ - g (isingFlipSite σ i)) ^ 2 ∂(isingGibbsMeasure 1 J h) := by
  intro α _ hα1
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  refine ⟨2, two_pos, (1 + Real.exp (2 * α)) / (1 - α) ^ 2, by positivity, ?_⟩
  intro V _ _ J h M hM hJ_symm hJ_diag hrow hh g
  let A : Matrix V V ℝ := Matrix.of fun i j ↦ |J i j|
  have hA_symm : A.IsSymm := Matrix.IsSymm.ext fun i j ↦ by simp [A, hJ_symm.apply i j]
  have hconst : (1 + Real.exp (2 * (α + M))) / (1 - α) ^ 2 ≤
      (1 + Real.exp (2 * α)) / (1 - α) ^ 2 * Real.exp (2 * M) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (one_add_exp_two_add_le hM) (sq_nonneg _)
  rw [isingGibbsMeasure_entropy_eq_sum]
  simp_rw [isingGibbsMeasure_integral_eq_sum]
  exact (dobrushin_entropy_sq_le_sum_flip_sq hα1 (isProbDist_isingGibbsVec 1 J h)
    (isingGibbsVec_pos 1 J h) hA_symm (fun i j ↦ abs_nonneg (J i j))
    (fun i j ↦ dobrushinMatrix_isingGibbsVec_le hJ_symm (hJ_diag i) h j) hrow
    (Real.exp_pos _).le (isingGibbsVec_flipSite_le hJ_symm hJ_diag hrow hh) g).trans
    (mul_le_mul_of_nonneg_right hconst (sum_nonneg fun i _ ↦ sum_nonneg fun σ _ ↦
      mul_nonneg (isingGibbsVec_nonneg 1 J h σ) (sq_nonneg _)))

/-- **Exponential MGF bound under positive discrete gradient control** for Dobrushin Ising models:
`∑ σ, μ σ * exp(lam * (f σ - E[f])) ≤ exp(C₀ * exp(c₀ * M) * L ^ 2 * lam ^ 2)` for `lam ≥ 0`. -/
theorem ising_exp_mgf_le_of_posDiff_sq_le.{u} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ c₀ > 0, ∃ C₀ > 0,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (J : Matrix V V ℝ) (h : V → ℝ) (M : ℝ),
        0 ≤ M → J.IsSymm → (∀ i, J i i = 0) → (∀ i, ∑ j, |J i j| ≤ α) → (∀ i, |h i| ≤ M) →
        ∀ (f : (V → Bool) → ℝ) (L : ℝ), 0 ≤ L →
          (∀ σ, ∑ i : V, (max (f σ - f (isingFlipSite σ i)) 0) ^ 2 ≤ L ^ 2) →
          ∀ lam : ℝ, 0 ≤ lam →
            ∑ σ : V → Bool, isingGibbsVec 1 J h σ *
                Real.exp (lam * (f σ - ∑ τ : V → Bool, isingGibbsVec 1 J h τ * f τ)) ≤
              Real.exp (C₀ * Real.exp (c₀ * M) * L ^ 2 * lam ^ 2) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, hLSI⟩ := isingGibbsMeasure_discrete_logSobolev.{u} hα0 hα1
  refine ⟨c₀ + 2, by linarith, C₀ * (1 + Real.exp (2 * α)) / 4, by positivity, ?_⟩
  intro V _ _ J h M hM hJ_symm hJ_diag hrow hh f L _ hdiff lam hlam
  refine (ising_exp_mgf_le_of_lsi_const hJ_symm hJ_diag hrow hh
    (by positivity : 0 ≤ C₀ * Real.exp (c₀ * M))
    (hLSI J h M hM hJ_symm hJ_diag hrow hh) hdiff hlam).trans (Real.exp_le_exp.mpr ?_)
  have hconst : C₀ * Real.exp (c₀ * M) * (1 + Real.exp (2 * (α + M))) / 4 ≤
      C₀ * (1 + Real.exp (2 * α)) / 4 * Real.exp ((c₀ + 2) * M) := by
    rw [show (c₀ + 2) * M = c₀ * M + 2 * M by ring, Real.exp_add]
    linarith [mul_le_mul_of_nonneg_left (one_add_exp_two_add_le (α := α) hM)
      (by positivity : 0 ≤ C₀ * Real.exp (c₀ * M))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (sq_nonneg L)) (sq_nonneg lam)

/-- **Sub-Gaussian upper-tail bound under positive discrete gradient control**: Chernoff
concentration corollary of `ising_exp_mgf_le_of_posDiff_sq_le` for all `L > 0` and `t ≥ 0`. -/
theorem ising_upper_tail_of_posDiff_sq_le.{u} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ c₀ > 0, ∃ C₀ > 0,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (J : Matrix V V ℝ) (h : V → ℝ) (M : ℝ),
        0 ≤ M → J.IsSymm → (∀ i, J i i = 0) → (∀ i, ∑ j, |J i j| ≤ α) → (∀ i, |h i| ≤ M) →
        ∀ (f : (V → Bool) → ℝ) (L : ℝ), 0 < L →
          (∀ σ, ∑ i : V, (max (f σ - f (isingFlipSite σ i)) 0) ^ 2 ≤ L ^ 2) →
          ∀ t : ℝ, 0 ≤ t →
            ∑ σ ∈ Finset.univ.filter
                (fun σ : V → Bool ↦ t ≤ f σ - ∑ τ : V → Bool, isingGibbsVec 1 J h τ * f τ),
                isingGibbsVec 1 J h σ ≤
              Real.exp (-t ^ 2 / (4 * C₀ * Real.exp (c₀ * M) * L ^ 2)) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, hmgf⟩ := ising_exp_mgf_le_of_posDiff_sq_le.{u} hα0 hα1
  refine ⟨c₀, hc₀, C₀, hC₀, fun {V} _ _ J h M hM hJ_symm hJ_diag hrow hh f L hL hdiff t ht ↦ ?_⟩
  set μ := isingGibbsVec 1 J h; set mf := ∑ τ : V → Bool, μ τ * f τ
  set A : ℝ := C₀ * Real.exp (c₀ * M) * L ^ 2; set lam : ℝ := t / (2 * A)
  have hlam : 0 ≤ lam := by positivity
  have hmarkov : Real.exp (lam * t) * ∑ σ ∈ univ.filter (fun σ : V → Bool ↦ t ≤ f σ - mf), μ σ ≤
      ∑ σ : V → Bool, μ σ * Real.exp (lam * (f σ - mf)) := by
    rw [mul_sum]
    exact (sum_le_sum fun σ hσ ↦ by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (mem_filter.mp hσ).2 hlam)) (isingGibbsVec_nonneg 1 J h σ)).trans
      (sum_le_univ_sum_of_nonneg fun σ ↦
        mul_nonneg (isingGibbsVec_nonneg 1 J h σ) (Real.exp_pos _).le)
  refine ((le_div_iff₀' (Real.exp_pos _)).mpr
    (hmarkov.trans (hmgf J h M hM hJ_symm hJ_diag hrow hh f L hL.le hdiff lam hlam))).trans_eq ?_
  rw [← Real.exp_sub]; congr 1; dsimp only [lam, A]
  field_simp [hC₀.ne', (Real.exp_pos (c₀ * M)).ne', hL.ne']; ring

/-- **Positive-part `2p`-th moment bound under positive discrete gradient control** for Dobrushin
Ising models: `(E[(f - E[f])_+ ^ (2p)]) ^ (1 / (2p)) ≤ C₁ * exp(c₁ * M) * sqrt p * L`. -/
theorem ising_posPart_moment_le_of_posDiff_sq_le.{u} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ c₁ > 0, ∃ C₁ > 0,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (J : Matrix V V ℝ) (h : V → ℝ) (M : ℝ),
        0 ≤ M → J.IsSymm → (∀ i, J i i = 0) → (∀ i, ∑ j, |J i j| ≤ α) → (∀ i, |h i| ≤ M) →
        ∀ (f : (V → Bool) → ℝ) (L : ℝ), 0 ≤ L →
          (∀ σ, ∑ i : V, (max (f σ - f (isingFlipSite σ i)) 0) ^ 2 ≤ L ^ 2) →
          ∀ p : ℕ, 1 ≤ p →
            (∑ σ : V → Bool, isingGibbsVec 1 J h σ *
                (max (f σ - ∑ τ : V → Bool, isingGibbsVec 1 J h τ * f τ) 0) ^ (2 * p)) ^
              (1 / (2 * p : ℝ)) ≤
              C₁ * Real.exp (c₁ * M) * Real.sqrt (p : ℝ) * L := by
  obtain ⟨c₀, hc₀, C₀, hC₀, hmgf⟩ := ising_exp_mgf_le_of_posDiff_sq_le.{u} hα0 hα1
  refine ⟨c₀ / 2, by linarith, 4 * Real.sqrt (Real.exp 1 * C₀), by positivity, ?_⟩
  intro V _ _ J h M hM hJ_symm hJ_diag hrow hh f L hL hdiff p hp
  set μ := isingGibbsVec 1 J h; set mf := ∑ τ : V → Bool, μ τ * f τ
  have hμ1 : ∑ σ : V → Bool, μ σ = 1 := sum_isingGibbsVec_eq_one 1 J h
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hp)
  rcases hL.eq_or_lt with rfl | hL_pos
  · have hmax0 (σ : V → Bool) : max (f σ - mf) 0 = 0 := max_eq_right <| by
      by_contra hlt; push Not at hlt; have hμp : 0 < μ σ := isingGibbsVec_pos 1 J h σ
      have h1 : μ σ * Real.exp ((μ σ)⁻¹ / (f σ - mf) * (f σ - mf)) ≤ 1 := by
        simpa only [zero_pow two_ne_zero, mul_zero, zero_mul, Real.exp_zero] using
          (single_le_sum (fun τ _ ↦ mul_nonneg (isingGibbsVec_nonneg 1 J h τ)
            (Real.exp_pos _).le) (mem_univ σ)).trans (hmgf J h M hM hJ_symm hJ_diag hrow hh f 0
              le_rfl hdiff ((μ σ)⁻¹ / (f σ - mf)) (by positivity))
      have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (μ σ)⁻¹) hμp.le
      rw [div_mul_cancel₀ _ hlt.ne'] at h1
      rw [mul_add, mul_inv_cancel₀ hμp.ne', mul_one] at h2; linarith
    simp only [hmax0, zero_pow (by omega : 2 * p ≠ 0), mul_zero, sum_const_zero,
      Real.zero_rpow (one_div_ne_zero (by positivity : (2 * (p : ℝ)) ≠ 0)), le_rfl]
  set K : ℝ := C₀ * Real.exp (c₀ * M); have hK_pos : 0 < K := by positivity
  set lam : ℝ := Real.sqrt ((p : ℝ) / (K * L ^ 2))
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hlam_sq : lam ^ 2 = (p : ℝ) / (K * L ^ 2) := Real.sq_sqrt (by positivity)
  let Z : (V → Bool) → ℝ := fun σ ↦ max (f σ - mf) 0
  have hexpZ : ∑ σ : V → Bool, μ σ * Real.exp (lam * Z σ) ≤ 2 * Real.exp (K * L ^ 2 * lam ^ 2) := by
    have hpt (σ : V → Bool) : Real.exp (lam * Z σ) ≤ 1 + Real.exp (lam * (f σ - mf)) := by
      rcases le_total (f σ - mf) 0 with hle | hle
      · rw [show Z σ = 0 from max_eq_right hle, mul_zero, Real.exp_zero]
        linarith [Real.exp_pos (lam * (f σ - mf))]
      · rw [show Z σ = f σ - mf from max_eq_left hle]; linarith
    have h1 : ∑ σ : V → Bool, μ σ * Real.exp (lam * Z σ) ≤
        1 + ∑ σ : V → Bool, μ σ * Real.exp (lam * (f σ - mf)) :=
      (sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hpt σ)
        (show 0 ≤ μ σ from isingGibbsVec_nonneg 1 J h σ)).trans_eq
        (by simp_rw [mul_add, mul_one, sum_add_distrib, hμ1])
    have h2 := hmgf J h M hM hJ_symm hJ_diag hrow hh f L hL_pos.le hdiff lam hlam_pos.le
    linarith [Real.one_le_exp (by positivity : 0 ≤ K * L ^ 2 * lam ^ 2)]
  set B : ℝ := 4 * Real.sqrt (Real.exp 1 * C₀) * Real.exp (c₀ / 2 * M) * Real.sqrt (p : ℝ) * L
  have hB_sq : B ^ 2 = 16 * Real.exp 1 * K * (p : ℝ) * L ^ 2 := by
    rw [show B ^ 2 = 16 * Real.sqrt (Real.exp 1 * C₀) ^ 2 * Real.exp (c₀ / 2 * M) ^ 2 *
        Real.sqrt (p : ℝ) ^ 2 * L ^ 2 by dsimp only [B]; ring, Real.sq_sqrt (by positivity),
      ← Real.exp_nat_mul, Real.sq_sqrt hp_pos.le,
      show (2 : ℕ) * (c₀ / 2 * M) = c₀ * M by push_cast; ring]; dsimp only [K]; ring
  have hmom_le : ∑ σ : V → Bool, μ σ * (Z σ) ^ (2 * p) ≤ B ^ (2 * p) := by
    have hterm (σ : V → Bool) :
        (Z σ) ^ (2 * p) ≤ ((2 * p).factorial : ℝ) / lam ^ (2 * p) * Real.exp (lam * Z σ) := by
      have h1 := Real.pow_div_factorial_le_exp (lam * Z σ)
        (mul_nonneg hlam_pos.le (le_max_right _ _)) (2 * p)
      rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (2 * p)))] at h1
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlam_pos (2 * p))]; linarith
    have hfact : ((2 * p).factorial : ℝ) ≤ (2 * (p : ℝ)) ^ (2 * p) := by
      exact_mod_cast Nat.factorial_le_pow (2 * p)
    have h2le : (2 : ℝ) ≤ 4 ^ p :=
      (by norm_num : (2 : ℝ) ≤ 4 ^ 1).trans (pow_le_pow_right₀ (by norm_num) hp)
    calc ∑ σ : V → Bool, μ σ * (Z σ) ^ (2 * p)
        ≤ ((2 * p).factorial : ℝ) / lam ^ (2 * p) * ∑ σ : V → Bool, μ σ * Real.exp (lam * Z σ) := by
          rw [mul_sum]; exact sum_le_sum fun σ _ ↦ (mul_le_mul_of_nonneg_left (hterm σ)
            (isingGibbsVec_nonneg 1 J h σ)).trans_eq (by ring)
      _ ≤ (2 * (p : ℝ)) ^ (2 * p) / ((p : ℝ) / (K * L ^ 2)) ^ p * (4 ^ p * Real.exp 1 ^ p) := by
          refine (mul_le_mul_of_nonneg_left hexpZ (by positivity)).trans ?_
          rw [show lam ^ (2 * p) = ((p : ℝ) / (K * L ^ 2)) ^ p by rw [pow_mul, hlam_sq],
            show Real.exp (K * L ^ 2 * lam ^ 2) = Real.exp 1 ^ p by
              rw [hlam_sq, show K * L ^ 2 * ((p : ℝ) / (K * L ^ 2)) = (p : ℝ) by
                field_simp [hK_pos.ne', hL_pos.ne'], ← Real.exp_nat_mul, mul_one]]
          gcongr
      _ = B ^ (2 * p) := by
          rw [pow_mul, ← div_pow, ← mul_pow, ← mul_pow, pow_mul, hB_sq]; congr 1
          field_simp [hp_pos.ne', hK_pos.ne', hL_pos.ne']; ring
  refine (Real.rpow_le_rpow (sum_nonneg fun σ _ ↦
    mul_nonneg (isingGibbsVec_nonneg 1 J h σ) (pow_nonneg (le_max_right _ _) _))
    hmom_le (by positivity : (0 : ℝ) ≤ 1 / (2 * (p : ℝ)))).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ B),
    show ((2 * p : ℕ) : ℝ) * (1 / (2 * (p : ℝ))) = 1 by push_cast; field_simp [hp_pos.ne'],
    Real.rpow_one]

/-- **Aida–Stroock `2p`-th moment Efron–Stein inequality for Dobrushin Ising models**: for every
centered observable `f` and integer `p ≥ 1`,
`(E[f^(2p)])^(1/p) ≤ C₀ * exp(c₀ * M) * p * (E[(∑ i, (f σ - f σ^i)^2)^p])^(1/p)`. -/
theorem ising_even_moment_le_of_discrete_logSobolev.{u} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ c₀ > 0, ∃ C₀ > 0,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (J : Matrix V V ℝ) (h : V → ℝ) (M : ℝ),
        0 ≤ M → J.IsSymm → (∀ i, J i i = 0) → (∀ i, ∑ j, |J i j| ≤ α) → (∀ i, |h i| ≤ M) →
        ∀ (f : (V → Bool) → ℝ), (∑ σ : V → Bool, isingGibbsVec 1 J h σ * f σ = 0) →
          ∀ p : ℕ, 1 ≤ p →
            (∑ σ : V → Bool, isingGibbsVec 1 J h σ * (f σ) ^ (2 * p)) ^ (1 / (p : ℝ)) ≤
              C₀ * Real.exp (c₀ * M) * (p : ℝ) *
                (∑ σ : V → Bool, isingGibbsVec 1 J h σ *
                  (∑ i : V, (f σ - f (isingFlipSite σ i)) ^ 2) ^ p) ^ (1 / (p : ℝ)) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, hLSI⟩ := isingGibbsMeasure_discrete_logSobolev.{u} hα0 hα1
  have h1m_pos : 0 < 1 - α := sub_pos.mpr hα1
  refine ⟨c₀ + 2, by linarith, (1 - α)⁻¹ + C₀ * (1 + Real.exp (2 * α)), by positivity, ?_⟩
  intro V _ _ J h M hM hJ_symm hJ_diag hrow hh f hf_mean p hp
  refine (ising_even_moment_le_of_lsi_const hα1 hJ_symm hJ_diag hrow hh
    (by positivity : 0 ≤ C₀ * Real.exp (c₀ * M))
    (hLSI J h M hM hJ_symm hJ_diag hrow hh) hf_mean hp).trans ?_
  have hconst : (1 - α)⁻¹ + C₀ * Real.exp (c₀ * M) * (1 + Real.exp (2 * (α + M))) ≤
      ((1 - α)⁻¹ + C₀ * (1 + Real.exp (2 * α))) * Real.exp ((c₀ + 2) * M) := by
    have ht1 := le_mul_of_one_le_right (inv_nonneg.mpr h1m_pos.le)
      (Real.one_le_exp (by nlinarith : 0 ≤ (c₀ + 2) * M))
    rw [show (c₀ + 2) * M = c₀ * M + 2 * M by ring, Real.exp_add] at ht1 ⊢
    linarith [mul_le_mul_of_nonneg_left (one_add_exp_two_add_le (α := α) hM)
      (by positivity : 0 ≤ C₀ * Real.exp (c₀ * M))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (Nat.cast_nonneg p))
    (Real.rpow_nonneg (sum_nonneg fun σ _ ↦ mul_nonneg (isingGibbsVec_nonneg 1 J h σ)
      (pow_nonneg (sum_nonneg fun i _ ↦ sq_nonneg _) p)) _)

end ProbabilityTheory
