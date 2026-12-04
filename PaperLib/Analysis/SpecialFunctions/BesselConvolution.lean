module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Probability.PointProcess.SimplexUniform
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.Arcsine.Basic

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Distributions.Beta.Symmetric

/-!
# Unilateral Bessel Convolutions, Simplex Integrals, and Symmetric Beta Characteristic Functions

This module develops reusable real- and complex-analytic infrastructure for unilateral positive-
halfline convolutions, iterated Bessel convolutions, simplex integrals of `J_0` products,
characteristic functions of symmetric Beta and Arcsine distributions, real-part regularized
hypergeometric series (`₁F̄₂` and `₂F̄₂`), and the complex `I_α`–`J_α` rotation identity:

1. **Unilateral positive-halfline convolution (`Real.posConv`, `Real.iteratedPosConv`)**:
   continuity, positive scaling, polynomial growth bounds, identification of the `(k + 1)`-fold
   iterated convolution with a `k`-simplex product integral
   (`Real.integral_closedSimplex_prod_eq_iteratedPosConv`), and the unilateral Laplace convolution
   theorem (`Real.integral_Ioi_exp_neg_mul_posConv`,
   `Real.integral_Ioi_exp_neg_mul_iteratedPosConv`).
2. **Laplace transform of `x^ν J_ν(x)` and exact `(k + 1)`-fold `J_0` convolution**:
   factorial-Gamma duplication (`Real.Gamma_nat_add_one_eq_two_pow_mul`), the Laplace transform
   `Real.integral_Ioi_exp_neg_mul_rpow_besselJ` and its `ν = 0` specialization
   `Real.integral_Ioi_exp_neg_mul_besselJ_zero`, the `(k + 1)`-fold convolution formula
   `Real.iteratedPosConv_besselJ_zero` (proved via Lerch's Laplace uniqueness theorem), its
   half-argument form `Real.iteratedPosConv_besselJ_zero_div_two`, the base case
   `Real.iteratedPosConv_besselJ_zero_two` (`J_0 * J_0 = sin`), and the unit-simplex Bessel product
   integral `Real.integral_closedSimplex_prod_besselJ_zero`.
3. **Characteristic functions of symmetric Beta and Arcsine laws**:
   `ProbabilityTheory.charFun_betaMeasure_self`,
   `ProbabilityTheory.charFun_betaMeasure_half_add_one`,
   `ProbabilityTheory.charFun_arcsineMeasure`, and
   `ProbabilityTheory.charFun_arcsineMeasure_map_mul`.
4. **Real regularized hypergeometric series (`₁F̄₂`, `₂F̄₂`) and complex `I_α`–`J_α` identity**:
   `Complex.regularizedHGFun_one_two_ofReal_im`,
   `Complex.hasSum_regularizedHGFun_one_two_ofReal_re`,
   `Complex.regularizedHGFun_two_two_ofReal_im`,
   `Complex.hasSum_regularizedHGFun_two_two_ofReal_re`,
   and `Complex.ofReal_besselI_eq_cpow_neg_mul_besselJ`.

## Main declarations

* `Real.posConv`, `Real.posConv_def`, `Real.posConv_apply`, `Real.posConv_zero`,
  `Real.continuous_posConv`, `Real.posConv_comp_mul`.
* `Real.iteratedPosConv`, `Real.iteratedPosConv_def`, `Real.iteratedPosConv_zero`,
  `Real.iteratedPosConv_one`, `Real.iteratedPosConv_succ`, `Real.continuous_iteratedPosConv`,
  `Real.iteratedPosConv_comp_mul`, `Real.abs_iteratedPosConv_le`.
* `Real.integral_closedSimplex_prod_eq_iteratedPosConv`.
* `Real.integral_Ioi_exp_neg_mul_posConv`, `Real.integral_Ioi_exp_neg_mul_iteratedPosConv`.
* `Real.Gamma_nat_add_one_eq_two_pow_mul`, `Real.integral_Ioi_exp_neg_mul_rpow_besselJ`,
  `Real.integral_Ioi_exp_neg_mul_besselJ_zero`, `Real.iteratedPosConv_besselJ_zero`,
  `Real.iteratedPosConv_besselJ_zero_div_two`, `Real.iteratedPosConv_besselJ_zero_two`,
  `Real.integral_closedSimplex_prod_besselJ_zero`.
* `ProbabilityTheory.charFun_betaMeasure_self`,
  `ProbabilityTheory.charFun_betaMeasure_half_add_one`,
  `ProbabilityTheory.charFun_arcsineMeasure`,
  `ProbabilityTheory.charFun_arcsineMeasure_map_mul`.
* `Complex.regularizedHGFun_one_two_ofReal_im`,
  `Complex.hasSum_regularizedHGFun_one_two_ofReal_re`,
  `Complex.regularizedHGFun_two_two_ofReal_im`,
  `Complex.hasSum_regularizedHGFun_two_two_ofReal_re`,
  `Complex.ofReal_besselI_eq_cpow_neg_mul_besselJ`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Nat Topology Real

/-! ### 1. Unilateral Positive-Halfline Convolution, Simplex Integrals, and Laplace Transform -/

namespace Real

/-- Unilateral positive-halfline convolution `(f *₊ g)(x) = ∫ u in 0..x, f u * g (x - u)`. -/
def posConv (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, f u * g (x - u)

/-- Function-level defining equation for `Real.posConv`. -/
theorem posConv_def (f g : ℝ → ℝ) :
    posConv f g = fun x ↦ ∫ u in (0 : ℝ)..x, f u * g (x - u) := by rfl

@[simp, grind =]
theorem posConv_apply (f g : ℝ → ℝ) (x : ℝ) :
    posConv f g x = ∫ u in (0 : ℝ)..x, f u * g (x - u) := by rfl

@[grind =]
theorem posConv_zero (f g : ℝ → ℝ) : posConv f g 0 = 0 := by simp [posConv_apply]

/-- Unilateral convolution of two continuous functions on `ℝ` is continuous. -/
theorem continuous_posConv {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (posConv f g) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set R : ℝ := |x₀| + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-R) R) hf.continuousOn
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-(2 * R)) (2 * R)) hg.continuousOn
  set Mf' : ℝ := max Mf 1
  set Mg' : ℝ := max Mg 1
  have hMf'_pos : 0 < Mf' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMg'_pos : 0 < Mg' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc (-(2 * R)) (2 * R)) hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc (ε / (2 * Mf' * R)) (by positivity)
  set δ : ℝ := min 1 (min δ₁ (ε / (2 * Mf' * Mg')))
  refine ⟨δ, lt_min zero_lt_one (lt_min hδ₁_pos (by positivity)), fun x hx ↦ ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have hx1 : |x - x₀| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have hxδ₁ : |x - x₀| < δ₁ := lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
  have hxδ₂ : |x - x₀| < ε / (2 * Mf' * Mg') :=
    lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _))
  have hx₀R : |x₀| ≤ R := by linarith [abs_nonneg x₀]
  have hxR : |x| ≤ R := by linarith [abs_sub_abs_le_abs_sub x x₀]
  have hmem_Icc : ∀ {a b u : ℝ}, |a| ≤ R → |b| ≤ R → u ∈ uIcc a b → u ∈ Icc (-R) R := by
    intro a b u ha hb hu
    exact ⟨(le_min (by linarith [neg_abs_le a]) (by linarith [neg_abs_le b])).trans hu.1,
      hu.2.trans (max_le ((le_abs_self a).trans ha) ((le_abs_self b).trans hb))⟩
  have hfg_cont (y : ℝ) : Continuous fun u ↦ f u * g (y - u) :=
    hf.mul (hg.comp (continuous_const.sub continuous_id))
  have hsplit : posConv f g x - posConv f g x₀ =
      (∫ u in (0 : ℝ)..x₀, f u * (g (x - u) - g (x₀ - u))) +
        ∫ u in x₀..x, f u * g (x - u) := by
    simp only [posConv_apply]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((hfg_cont x).intervalIntegrable (μ := volume) 0 x₀)
      ((hfg_cont x).intervalIntegrable (μ := volume) x₀ x)
    have h2 := intervalIntegral.integral_sub
      ((hfg_cont x).intervalIntegrable (μ := volume) 0 x₀)
      ((hfg_cont x₀).intervalIntegrable (μ := volume) 0 x₀)
    have hsub : (fun u ↦ f u * (g (x - u) - g (x₀ - u))) =
        fun u ↦ f u * g (x - u) - f u * g (x₀ - u) := by ext u; ring
    rw [← h1, hsub, h2]; ring
  rw [hsplit]
  have hterm1 : |∫ u in (0 : ℝ)..x₀, f u * (g (x - u) - g (x₀ - u))| ≤ ε / 2 := by
    have hbd : ∀ u ∈ uIoc (0 : ℝ) x₀,
        ‖f u * (g (x - u) - g (x₀ - u))‖ ≤ Mf' * (ε / (2 * Mf' * R)) := by
      intro u hu
      have huR := hmem_Icc (by simp [hR_pos.le]) hx₀R (uIoc_subset_uIcc hu)
      have hfu : |f u| ≤ Mf' := (Real.norm_eq_abs _ ▸ hMf u huR).trans (le_max_left _ _)
      have hdiff : |g (x - u) - g (x₀ - u)| ≤ ε / (2 * Mf' * R) := by
        have hlt := hδ₁ (x - u)
          ⟨by linarith [neg_abs_le x, huR.2], by linarith [le_abs_self x, huR.1]⟩
          (x₀ - u) ⟨by linarith [neg_abs_le x₀, huR.2], by linarith [le_abs_self x₀, huR.1]⟩
          (by rw [Real.dist_eq, show (x - u) - (x₀ - u) = x - x₀ by ring]; exact hxδ₁)
        exact (Real.dist_eq _ _ ▸ hlt).le
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hfu hdiff (abs_nonneg _) hMf'_pos.le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, sub_zero] at hle
    calc |∫ u in (0 : ℝ)..x₀, f u * (g (x - u) - g (x₀ - u))|
        ≤ Mf' * (ε / (2 * Mf' * R)) * |x₀| := hle
      _ ≤ Mf' * (ε / (2 * Mf' * R)) * R := by gcongr
      _ = ε / 2 := by field_simp [hMf'_pos.ne', hR_pos.ne']
  have hterm2 : |∫ u in x₀..x, f u * g (x - u)| < ε / 2 := by
    have hbd : ∀ u ∈ uIoc x₀ x, ‖f u * g (x - u)‖ ≤ Mf' * Mg' := by
      intro u hu
      have huR := hmem_Icc hx₀R hxR (uIoc_subset_uIcc hu)
      have hfu : |f u| ≤ Mf' := (Real.norm_eq_abs _ ▸ hMf u huR).trans (le_max_left _ _)
      have hgu : |g (x - u)| ≤ Mg' :=
        (Real.norm_eq_abs _ ▸ hMg (x - u)
          ⟨by linarith [neg_abs_le x, huR.2], by linarith [le_abs_self x, huR.1]⟩).trans
          (le_max_left _ _)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hfu hgu (abs_nonneg _) hMf'_pos.le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs] at hle
    calc |∫ u in x₀..x, f u * g (x - u)|
        ≤ Mf' * Mg' * |x - x₀| := hle
      _ < Mf' * Mg' * (ε / (2 * Mf' * Mg')) := by gcongr
      _ = ε / 2 := by field_simp [hMf'_pos.ne', hMg'_pos.ne']
  linarith [abs_add_le (∫ u in (0 : ℝ)..x₀, f u * (g (x - u) - g (x₀ - u)))
    (∫ u in x₀..x, f u * g (x - u))]

/-- `n`-fold unilateral positive-halfline convolution of `f`, with `iteratedPosConv f 0 = 0`,
`iteratedPosConv f 1 = f`, and `iteratedPosConv f (n + 2) = posConv (iteratedPosConv f (n + 1)) f`.
-/
def iteratedPosConv (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | 1 => f
  | n + 2 => posConv (iteratedPosConv f (n + 1)) f

/-- Defining recursion for `Real.iteratedPosConv`. -/
theorem iteratedPosConv_def (f : ℝ → ℝ) (n : ℕ) :
    iteratedPosConv f n =
      match n with
      | 0 => fun _ ↦ 0
      | 1 => f
      | k + 2 => posConv (iteratedPosConv f (k + 1)) f := by
  cases n with | zero => rfl | succ k => cases k <;> rfl

@[simp, grind =]
theorem iteratedPosConv_zero (f : ℝ → ℝ) : iteratedPosConv f 0 = fun _ ↦ 0 := by rfl

@[simp, grind =]
theorem iteratedPosConv_one (f : ℝ → ℝ) : iteratedPosConv f 1 = f := by rfl

@[simp, grind =]
theorem iteratedPosConv_succ (f : ℝ → ℝ) (n : ℕ) :
    iteratedPosConv f (n + 2) = posConv (iteratedPosConv f (n + 1)) f := by rfl

/-- Every iterated unilateral convolution of a continuous function is continuous. -/
theorem continuous_iteratedPosConv {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) :
    Continuous (iteratedPosConv f n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => cases n with | zero => exact hf | succ _ => exact continuous_posConv ih hf

/-- Positive scaling of unilateral convolution: for `c > 0`,
`(f(c ·) *₊ g(c ·))(x) = c⁻¹ (f *₊ g)(c x)`. -/
theorem posConv_comp_mul (f g : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    posConv (fun u ↦ f (c * u)) (fun u ↦ g (c * u)) x = c⁻¹ * posConv f g (c * x) := by
  simp only [posConv_apply]
  have h := intervalIntegral.integral_comp_mul_left (fun u ↦ f u * g (c * x - u)) (a := 0) (b := x)
    hc.ne'
  simp only [mul_zero, smul_eq_mul] at h
  rw [← h]
  exact intervalIntegral.integral_congr fun u _ ↦ by rw [mul_sub]

/-- Positive scaling of iterated unilateral convolution: for `k : ℕ` and `c > 0`,
`iteratedPosConv (fun u ↦ f (c * u)) (k + 1) x = (c ^ k)⁻¹ * iteratedPosConv f (k + 1) (c * x)`. -/
theorem iteratedPosConv_comp_mul (f : ℝ → ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    iteratedPosConv (fun u ↦ f (c * u)) (k + 1) x =
      (c ^ k)⁻¹ * iteratedPosConv f (k + 1) (c * x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedPosConv_succ, posConv_apply]
    have hfun : (fun u ↦ iteratedPosConv (fun v ↦ f (c * v)) (k + 1) u * f (c * (x - u))) =
        fun u ↦ (c ^ k)⁻¹ * (iteratedPosConv f (k + 1) (c * u) * f (c * (x - u))) := by
      ext u; rw [ih u]; ring
    rw [hfun, intervalIntegral.integral_const_mul]
    have hstep := posConv_comp_mul (iteratedPosConv f (k + 1)) f hc x
    rw [posConv_apply] at hstep
    rw [hstep, iteratedPosConv_succ, ← mul_assoc, ← mul_inv, pow_succ]

/-- Polynomial growth bound for iterated unilateral convolutions of a function bounded on `[0, ∞)`:
if `∀ x ≥ 0, |f x| ≤ M`, then `|iteratedPosConv f (k + 1) x| ≤ M^(k + 1) * x^k / k!` for all
`x ≥ 0`. -/
theorem abs_iteratedPosConv_le {f : ℝ → ℝ} {M : ℝ} (hf : Continuous f)
    (hM : ∀ x ≥ 0, |f x| ≤ M) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |iteratedPosConv f (k + 1) x| ≤ M ^ (k + 1) * x ^ k / (k.factorial : ℝ) := by
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0 le_rfl)
  induction k generalizing x with
  | zero => simpa using hM x hx
  | succ k ih =>
    rw [iteratedPosConv_succ, posConv_apply]
    have hint1 : IntervalIntegrable
        (fun u ↦ |iteratedPosConv f (k + 1) u * f (x - u)|) volume 0 x :=
      ((continuous_iteratedPosConv hf (k + 1)).mul
        (hf.comp (continuous_const.sub continuous_id))).abs.intervalIntegrable 0 x
    have hint2 : IntervalIntegrable
        (fun u ↦ M ^ (k + 1) * u ^ k / (k.factorial : ℝ) * M) volume 0 x :=
      (by fun_prop : Continuous fun u : ℝ ↦
        M ^ (k + 1) * u ^ k / (k.factorial : ℝ) * M).intervalIntegrable 0 x
    have hle : |∫ u in (0 : ℝ)..x, iteratedPosConv f (k + 1) u * f (x - u)| ≤
        ∫ u in (0 : ℝ)..x, M ^ (k + 1) * u ^ k / (k.factorial : ℝ) * M := by
      refine (intervalIntegral.abs_integral_le_integral_abs hx).trans
        (intervalIntegral.integral_mono_on hx hint1 hint2 fun u hu ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul (ih hu.1) (hM (x - u) (sub_nonneg.2 hu.2)) (abs_nonneg _)
        (div_nonneg (mul_nonneg (pow_nonneg hM0 _) (pow_nonneg hu.1 _)) (Nat.cast_nonneg _))
    refine hle.trans_eq ?_
    have hfac : (fun u : ℝ ↦ M ^ (k + 1) * u ^ k / (k.factorial : ℝ) * M) =
        fun u ↦ (M ^ (k + 2) / (k.factorial : ℝ)) * u ^ k := by
      ext u; rw [pow_succ]; ring
    rw [hfac, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
      sub_zero, Nat.factorial_succ]
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hkf, hk1]

/-- **Simplex product integral equals iterated unilateral convolution**: for continuous `f : ℝ → ℝ`,
`k : ℕ`, and `t ≥ 0`,
`∫ x in closedSimplex k t, (∏ i : Fin k, f (x i)) * f (t - ∑ i, x i) = iteratedPosConv f (k + 1) t`.
-/
theorem integral_closedSimplex_prod_eq_iteratedPosConv {f : ℝ → ℝ} (hf : Continuous f) (k : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in ProbabilityTheory.closedSimplex k t,
        (∏ i : Fin k, f (x i)) * f (t - ∑ i, x i) =
      iteratedPosConv f (k + 1) t := by
  induction k generalizing t with
  | zero =>
    rw [ProbabilityTheory.closedSimplex_zero_of_nonneg ht, iteratedPosConv_one]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, one_mul, sub_zero]
    rw [setIntegral_univ, integral_const]
    have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
      rw [measureReal_def]
      change ((Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ).toReal = 1
      simp
    rw [hvol, one_smul]
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
    let G : (Fin (k + 1) → ℝ) → ℝ := fun x ↦ (∏ i : Fin (k + 1), f (x i)) * f (t - ∑ i, x i)
    have hG_cont : Continuous G := by fun_prop
    have hS_meas := ProbabilityTheory.measurableSet_closedSimplex (k + 1) t
    have hG_int : IntegrableOn G (ProbabilityTheory.closedSimplex (k + 1) t) volume :=
      hG_cont.continuousOn.integrableOn_compact
        (ProbabilityTheory.isCompact_closedSimplex (k + 1) t)
    have hcomp_int : Integrable
        (fun p : ℝ × (Fin k → ℝ) ↦
          ((ProbabilityTheory.closedSimplex (k + 1) t).indicator G) (e.symm p))
        (volume.prod volume) :=
      hmp.integrable_comp_of_integrable ((integrable_indicator_iff hS_meas).2 hG_int)
    have h_eq1 : ∫ x in ProbabilityTheory.closedSimplex (k + 1) t, G x =
        ∫ p : ℝ × (Fin k → ℝ),
          ((ProbabilityTheory.closedSimplex (k + 1) t).indicator G) (e.symm p)
          ∂(volume.prod volume) := by
      rw [← integral_indicator hS_meas,
        ← hmp.integral_comp' (g := (ProbabilityTheory.closedSimplex (k + 1) t).indicator G)]
    rw [h_eq1, integral_prod _ hcomp_int]
    have hfiber (u : ℝ) :
        ∫ y : Fin k → ℝ,
          ((ProbabilityTheory.closedSimplex (k + 1) t).indicator G) (e.symm (u, y)) =
        (Icc (0 : ℝ) t).indicator (fun u ↦ f u * iteratedPosConv f (k + 1) (t - u)) u := by
      have hsec (y : Fin k → ℝ) :
          e.symm (u, y) ∈ ProbabilityTheory.closedSimplex (k + 1) t ↔
            0 ≤ u ∧ y ∈ ProbabilityTheory.closedSimplex k (t - u) := by
        simp only [ProbabilityTheory.mem_closedSimplex_iff, e,
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Fin.insertNth_zero, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
          Fin.sum_univ_succ, cast_eq]
        exact ⟨fun ⟨⟨hu, hy⟩, hsum⟩ ↦ ⟨hu, hy, by linarith⟩,
          fun ⟨hu, hy, hsum⟩ ↦ ⟨⟨hu, hy⟩, by linarith⟩⟩
      have hG_eval (y : Fin k → ℝ) :
          G (e.symm (u, y)) = f u * ((∏ i : Fin k, f (y i)) * f ((t - u) - ∑ i, y i)) := by
        simp only [G, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Fin.insertNth_zero, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          cast_eq]
        rw [show t - (u + ∑ i : Fin k, y i) = (t - u) - ∑ i : Fin k, y i by ring, mul_assoc]
      by_cases hu : u ∈ Icc (0 : ℝ) t
      · rw [indicator_of_mem hu]
        have hfun : (fun y : Fin k → ℝ ↦
            ((ProbabilityTheory.closedSimplex (k + 1) t).indicator G) (e.symm (u, y))) =
            (ProbabilityTheory.closedSimplex k (t - u)).indicator
              (fun y ↦ f u * ((∏ i : Fin k, f (y i)) * f ((t - u) - ∑ i, y i))) := by
          ext y
          by_cases hy : y ∈ ProbabilityTheory.closedSimplex k (t - u)
          · rw [indicator_of_mem ((hsec y).2 ⟨hu.1, hy⟩), indicator_of_mem hy, hG_eval]
          · rw [indicator_of_notMem (fun h ↦ hy ((hsec y).1 h).2), indicator_of_notMem hy]
        rw [hfun, integral_indicator (ProbabilityTheory.measurableSet_closedSimplex k (t - u)),
          integral_const_mul, ih (sub_nonneg.2 hu.2)]
      · rw [indicator_of_notMem hu]
        have hzero (y : Fin k → ℝ) :
            ((ProbabilityTheory.closedSimplex (k + 1) t).indicator G) (e.symm (u, y)) = 0 := by
          refine indicator_of_notMem (fun h ↦ hu ?_) _
          have ⟨hu0, hy⟩ := (hsec y).1 h
          rw [ProbabilityTheory.mem_closedSimplex_iff] at hy
          exact ⟨hu0, by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hy.1 i, hy.2]⟩
        simp [hzero]
    simp_rw [hfiber]
    rw [integral_indicator measurableSet_Icc, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le ht, iteratedPosConv_succ, posConv_apply]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun u ↦ iteratedPosConv f (k + 1) u * f (t - u)) (a := 0) (b := t) t
    simp only [sub_self, sub_zero, sub_sub_cancel] at hsub
    rw [← hsub]
    exact intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _

private lemma integrableOn_exp_neg_mul_of_exp_bound {f : ℝ → ℝ} {C a s : ℝ} (hf : Continuous f)
    (hf_bd : ∀ x > 0, |f x| ≤ C * exp (a * x)) (hs : a < s) :
    IntegrableOn (fun u : ℝ ↦ exp (-(s * u)) * f u) (Ioi 0) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ exp ((a - s) * x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  refine (hdom.const_mul C).mono'
    ((by fun_prop : Continuous fun u : ℝ ↦ exp (-(s * u)) * f u).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  calc exp (-(s * u)) * |f u|
      ≤ exp (-(s * u)) * (C * exp (a * u)) := by gcongr; exact hf_bd u hu
    _ = C * (exp (-(s * u)) * exp (a * u)) := by ring
    _ = C * exp ((a - s) * u) := by rw [← exp_add]; congr 2; ring

/-- **Laplace transform of unilateral convolution**: if `f, g` are continuous with exponential
growth bounds `|f x| ≤ C₁ * exp (a * x)` and `|g x| ≤ C₂ * exp (a * x)` on `Ioi 0`, then for
every `s > a`, `∫ x in Ioi 0, exp (-(s * x)) * posConv f g x` equals
`(∫ u in Ioi 0, exp (-(s * u)) * f u) * (∫ v in Ioi 0, exp (-(s * v)) * g v)`. -/
theorem integral_Ioi_exp_neg_mul_posConv {f g : ℝ → ℝ} {C₁ C₂ a s : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf_bd : ∀ x > 0, |f x| ≤ C₁ * exp (a * x))
    (hg_bd : ∀ x > 0, |g x| ≤ C₂ * exp (a * x)) (hs : a < s) :
    ∫ x in Ioi (0 : ℝ), exp (-(s * x)) * posConv f g x =
      (∫ u in Ioi (0 : ℝ), exp (-(s * u)) * f u) *
        (∫ v in Ioi (0 : ℝ), exp (-(s * v)) * g v) := by
  have hf_int := integrableOn_exp_neg_mul_of_exp_bound hf hf_bd hs
  have hg_int := integrableOn_exp_neg_mul_of_exp_bound hg hg_bd hs
  have hprod_int : Integrable
      (fun p : ℝ × ℝ ↦ (Ioi (0 : ℝ)).indicator (fun u ↦ exp (-(s * u)) * f u) p.1 *
        (Ioi (0 : ℝ)).indicator (fun v ↦ exp (-(s * v)) * g v) p.2)
      (volume.prod volume) :=
    ((integrable_indicator_iff measurableSet_Ioi).2 hf_int).mul_prod
      ((integrable_indicator_iff measurableSet_Ioi).2 hg_int)
  let H : ℝ × ℝ → ℝ := fun p ↦
    (Ioi (0 : ℝ)).indicator (fun u ↦ exp (-(s * u)) * f u) p.1 *
      (Ioi (0 : ℝ)).indicator (fun v ↦ exp (-(s * v)) * g v) (p.2 - p.1)
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := MeasurableEquiv.shearAddRight ℝ
  have hmp : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
    measurePreserving_prod_add (volume : Measure ℝ) (volume : Measure ℝ)
  have hH_comp : (fun p : ℝ × ℝ ↦ H (e p)) =
      fun p : ℝ × ℝ ↦ (Ioi (0 : ℝ)).indicator (fun u ↦ exp (-(s * u)) * f u) p.1 *
        (Ioi (0 : ℝ)).indicator (fun v ↦ exp (-(s * v)) * g v) p.2 := by
    ext ⟨u, v⟩; simp [H, e, MeasurableEquiv.shearAddRight]
  have hH_int : Integrable H (volume.prod volume) := by
    have hmp_symm : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, p.2 - p.1))
        (volume.prod volume) (volume.prod volume) := by
      simpa [sub_eq_add_neg, add_comm] using
        measurePreserving_prod_neg_add (volume : Measure ℝ) (volume : Measure ℝ)
    exact hmp_symm.integrable_comp_of_integrable hprod_int
  have h_fubini : ∫ p : ℝ × ℝ, H p ∂(volume.prod volume) =
      (∫ u in Ioi (0 : ℝ), exp (-(s * u)) * f u) *
        (∫ v in Ioi (0 : ℝ), exp (-(s * v)) * g v) := by
    rw [← hmp.integral_comp' (g := H), hH_comp, integral_prod_mul,
      integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi]
  rw [← h_fubini, integral_prod_symm _ hH_int]
  have hinner (x : ℝ) : ∫ u : ℝ, H (u, x) =
      (Ioi (0 : ℝ)).indicator (fun x ↦ exp (-(s * x)) * posConv f g x) x := by
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hx, posConv_apply, intervalIntegral.integral_of_le (mem_Ioi.1 hx).le,
        ← integral_const_mul, integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1; ext u
      by_cases hu : u ∈ Ioo (0 : ℝ) x
      · rw [indicator_of_mem hu]
        dsimp [H]
        rw [indicator_of_mem (hu.1 : u ∈ Ioi (0 : ℝ)),
          indicator_of_mem (sub_pos.2 hu.2 : x - u ∈ Ioi (0 : ℝ))]
        have hexp : exp (-(s * u)) * exp (-(s * (x - u))) = exp (-(s * x)) := by
          rw [← exp_add]; congr 1; ring
        calc exp (-(s * u)) * f u * (exp (-(s * (x - u))) * g (x - u))
            = (exp (-(s * u)) * exp (-(s * (x - u)))) * (f u * g (x - u)) := by ring
          _ = exp (-(s * x)) * (f u * g (x - u)) := by rw [hexp]
      · rw [indicator_of_notMem hu]
        dsimp [H]
        by_cases hu0 : u ∈ Ioi (0 : ℝ)
        · have hxu : x - u ∉ Ioi (0 : ℝ) := fun h ↦ hu ⟨hu0, by linarith [mem_Ioi.1 h]⟩
          rw [indicator_of_notMem hxu, mul_zero]
        · rw [indicator_of_notMem hu0, zero_mul]
    · rw [indicator_of_notMem hx]
      have hzero (u : ℝ) : H (u, x) = 0 := by
        dsimp [H]
        by_cases hu0 : u ∈ Ioi (0 : ℝ)
        · have hxu : x - u ∉ Ioi (0 : ℝ) := fun h ↦
            hx (show (0 : ℝ) < x by linarith [mem_Ioi.1 hu0, mem_Ioi.1 h])
          rw [indicator_of_notMem hxu, mul_zero]
        · rw [indicator_of_notMem hu0, zero_mul]
      simp [hzero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioi]

/-- **Laplace transform of iterated unilateral convolution**: if `f` is continuous and bounded on
`[0, ∞)` by `M`, then for every `k : ℕ` and `s > 0`,
`∫ x in Ioi 0, exp (-(s * x)) * iteratedPosConv f (k + 1) x` equals
`(∫ u in Ioi 0, exp (-(s * u)) * f u) ^ (k + 1)`. -/
theorem integral_Ioi_exp_neg_mul_iteratedPosConv {f : ℝ → ℝ} {M s : ℝ} (hf : Continuous f)
    (hM : ∀ x ≥ 0, |f x| ≤ M) (k : ℕ) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), exp (-(s * x)) * iteratedPosConv f (k + 1) x =
      (∫ u in Ioi (0 : ℝ), exp (-(s * u)) * f u) ^ (k + 1) := by
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0 le_rfl)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedPosConv_succ, pow_succ, ← ih]
    set a : ℝ := s / 2
    have ha_pos : 0 < a := half_pos hs
    refine integral_Ioi_exp_neg_mul_posConv (continuous_iteratedPosConv hf (k + 1)) hf
      (C₁ := M ^ (k + 1) / a ^ k) (C₂ := M) (a := a) ?_ ?_ (half_lt_self hs)
    · intro x hx
      have h1 := abs_iteratedPosConv_le hf hM k hx.le
      have h2 := Real.pow_div_factorial_le_exp (a * x) (mul_nonneg ha_pos.le hx.le) k
      have ha_ne : a ^ k ≠ 0 := pow_ne_zero k ha_pos.ne'
      calc |iteratedPosConv f (k + 1) x|
          ≤ M ^ (k + 1) * x ^ k / (k.factorial : ℝ) := h1
        _ = M ^ (k + 1) / a ^ k * ((a * x) ^ k / (k.factorial : ℝ)) := by
            rw [mul_pow]; field_simp [ha_ne]
        _ ≤ M ^ (k + 1) / a ^ k * exp (a * x) := by gcongr
    · intro x hx
      calc |f x| ≤ M := hM x hx.le
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * exp (a * x) := by gcongr; exact Real.one_le_exp (mul_nonneg ha_pos.le hx.le)

/-! ### 2. Laplace Transform of `x^ν J_ν(x)` and Exact `(k + 1)`-Fold `J_0` Convolution -/

/-- Legendre duplication identity in factorial form: for every `k : ℕ`,
`k! = 2^k / √π * Γ((k + 1) / 2) * Γ(k / 2 + 1)`. -/
theorem Gamma_nat_add_one_eq_two_pow_mul (k : ℕ) :
    (k.factorial : ℝ) =
      (2 : ℝ) ^ k / sqrt π * Gamma ((k + 1 : ℝ) / 2) * Gamma ((k : ℝ) / 2 + 1) := by
  have hdup := Gamma_two_mul_eq ((k + 1 : ℝ) / 2)
  have h2s : 2 * ((k + 1 : ℝ) / 2) = (k : ℝ) + 1 := by ring
  have hs12 : (k + 1 : ℝ) / 2 + 1 / 2 = (k : ℝ) / 2 + 1 := by ring
  rw [h2s, add_sub_cancel_right, hs12, Gamma_nat_eq_factorial, rpow_natCast,
    Gamma_one_half_eq] at hdup
  rw [hdup]; ring

private lemma integral_Ioi_exp_neg_mul_rpow {s α : ℝ} (hs : 0 < s) (hα : -1 < α) :
    ∫ x in Ioi (0 : ℝ), exp (-(s * x)) * x ^ α = Gamma (α + 1) / s ^ (α + 1) := by
  have hpos : 0 < α + 1 := by linarith
  have hsub := integral_comp_mul_left_Ioi (fun y : ℝ ↦ exp (-y) * y ^ α) (0 : ℝ) hs
  simp only [mul_zero, smul_eq_mul] at hsub
  rw [show ∫ y in Ioi (0 : ℝ), exp (-y) * y ^ α = Gamma (α + 1) by
    simpa [add_sub_cancel_right] using (Gamma_eq_integral hpos).symm] at hsub
  have heq : ∫ x in Ioi (0 : ℝ), exp (-(s * x)) * (s * x) ^ α =
      s ^ α * ∫ x in Ioi (0 : ℝ), exp (-(s * x)) * x ^ α := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [mul_rpow hs.le hx.le]; ring
  rw [heq] at hsub
  have hsα : s ^ α ≠ 0 := (rpow_pos_of_pos hs α).ne'
  have h2 : ∫ x in Ioi (0 : ℝ), exp (-(s * x)) * x ^ α = s⁻¹ * Gamma (α + 1) / s ^ α :=
    eq_div_of_mul_eq hsα (by linarith [hsub])
  rw [rpow_add_one hs.ne', h2]
  field_simp [hs.ne', hsα]

private lemma integrableOn_exp_neg_mul_rpow {s α : ℝ} (hs : 0 < s) (hα : -1 < α) :
    IntegrableOn (fun x : ℝ ↦ exp (-(s * x)) * x ^ α) (Ioi 0) := by
  have hgam : Integrable ((Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ exp (-y) * y ^ α)) volume := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    simpa [add_sub_cancel_right] using GammaIntegral_convergent (s := α + 1) (by linarith)
  have hind : IntegrableOn (fun x : ℝ ↦ exp (-(s * x)) * (s * x) ^ α) (Ioi 0) := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine (hgam.comp_mul_left' hs.ne').congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : 0 < x
    · rw [indicator_of_mem (mul_pos hs hx : s * x ∈ Ioi (0 : ℝ)),
        indicator_of_mem (hx : x ∈ Ioi (0 : ℝ))]
    · rw [indicator_of_notMem (fun h ↦ hx (pos_of_mul_pos_right h hs.le) : s * x ∉ Ioi (0 : ℝ)),
        indicator_of_notMem (hx : x ∉ Ioi (0 : ℝ))]
  refine (hind.const_mul (s ^ (-α))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hcancel : s ^ (-α) * s ^ α = 1 := by rw [← rpow_add hs, neg_add_cancel, rpow_zero]
  calc s ^ (-α) * (exp (-(s * x)) * (s * x) ^ α)
      = exp (-(s * x)) * ((s ^ (-α) * s ^ α) * x ^ α) := by
        rw [mul_rpow hs.le (mem_Ioi.1 hx).le]; ring
    _ = exp (-(s * x)) * x ^ α := by rw [hcancel, one_mul]

private lemma besselI_le_rpow_mul_exp {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    besselI ν x ≤ (x / 2) ^ ν / Gamma (ν + 1) * exp x := by
  have hGpos : 0 < Gamma (ν + 1) := Gamma_pos_of_pos (by linarith)
  have hsum_exp : HasSum
      (fun j : ℕ ↦ ((x / 2) ^ ν / Gamma (ν + 1)) * (x ^ (2 * j) / (2 * j).factorial))
      (((x / 2) ^ ν / Gamma (ν + 1)) * ∑' j : ℕ, x ^ (2 * j) / (2 * j).factorial) :=
    ((summable_pow_div_factorial x).comp_injective
      (mul_right_injective₀ two_ne_zero)).hasSum.mul_left _
  have h_even_le : ∑' j : ℕ, x ^ (2 * j) / (2 * j).factorial ≤ exp x := by
    have hsum_all : HasSum (fun n : ℕ ↦ x ^ n / n.factorial) (exp x) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
    simpa [Function.comp_def, hsum_all.tsum_eq] using tsum_comp_le_tsum_of_inj hsum_all.summable
      (fun n ↦ div_nonneg (pow_nonneg hx.le n) (Nat.cast_nonneg _))
      (mul_right_injective₀ two_ne_zero)
  have hfac_4 (m : ℕ) : (2 * m).factorial ≤ 4 ^ m * m.factorial * m.factorial := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
        pow_succ, Nat.factorial_succ]
      calc (2 * m + 1 + 1) * ((2 * m + 1) * (2 * m).factorial)
          = ((2 * m + 2) * (2 * m + 1)) * (2 * m).factorial := by ring
        _ ≤ (4 * (m + 1) * (m + 1)) * (4 ^ m * m.factorial * m.factorial) :=
            Nat.mul_le_mul (by nlinarith) ih
        _ = 4 ^ m * 4 * ((m + 1) * m.factorial) * ((m + 1) * m.factorial) := by ring
  have hfac_le_poch (m : ℕ) : (m.factorial : ℝ) ≤ ∏ i ∈ Finset.range m, (ν + 1 + (i : ℝ)) := by
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Nat.factorial_succ, Finset.prod_range_succ, Nat.cast_mul, mul_comm]
      exact mul_le_mul ihm (by push_cast; linarith) (by positivity)
        (Finset.prod_nonneg fun i _ ↦ by positivity)
  have hterm_le (j : ℕ) :
      (x / 2) ^ (2 * (j : ℝ) + ν) / (j.factorial * Gamma (j + ν + 1)) ≤
        ((x / 2) ^ ν / Gamma (ν + 1)) * (x ^ (2 * j) / (2 * j).factorial) := by
    have hGj_pos : 0 < Gamma ((j : ℝ) + ν + 1) := Gamma_pos_of_pos (by positivity)
    have hpow : (x / 2) ^ (2 * (j : ℝ) + ν) = (x / 2) ^ ν * (x ^ (2 * j) / (4 : ℝ) ^ j) := by
      rw [show 2 * (j : ℝ) + ν = ν + ((2 * j : ℕ) : ℝ) by push_cast; ring,
        rpow_add (half_pos hx), rpow_natCast, div_pow, pow_mul 2, show (2 : ℝ) ^ 2 = 4 by norm_num]
    have hfac_le : ((2 * j).factorial : ℝ) * Gamma (ν + 1) ≤
        (4 : ℝ) ^ j * (j.factorial : ℝ) * Gamma ((j : ℝ) + ν + 1) := by
      have h2 : (j.factorial : ℝ) * Gamma (ν + 1) ≤ Gamma ((j : ℝ) + ν + 1) := by
        have hpoch := Real.prod_range_add_mul_Gamma (s := ν + 1) (by linarith) j
        rw [show ν + 1 + (j : ℝ) = (j : ℝ) + ν + 1 by ring] at hpoch
        rw [← hpoch]
        exact mul_le_mul_of_nonneg_right (hfac_le_poch j) hGpos.le
      have h1' : ((2 * j).factorial : ℝ) ≤ (4 : ℝ) ^ j * (j.factorial : ℝ) * (j.factorial : ℝ) := by
        exact_mod_cast hfac_4 j
      calc ((2 * j).factorial : ℝ) * Gamma (ν + 1)
          ≤ ((4 : ℝ) ^ j * (j.factorial : ℝ) * (j.factorial : ℝ)) * Gamma (ν + 1) := by gcongr
        _ = (4 : ℝ) ^ j * (j.factorial : ℝ) * ((j.factorial : ℝ) * Gamma (ν + 1)) := by ring
        _ ≤ (4 : ℝ) ^ j * (j.factorial : ℝ) * Gamma ((j : ℝ) + ν + 1) := by gcongr
    rw [hpow]
    have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
    have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
    have h2jf : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
    have hnum_nn : 0 ≤ (x / 2) ^ ν * x ^ (2 * j) := by positivity
    calc (x / 2) ^ ν * (x ^ (2 * j) / (4 : ℝ) ^ j) / ((j.factorial : ℝ) * Gamma ((j : ℝ) + ν + 1))
        = ((x / 2) ^ ν * x ^ (2 * j)) /
            ((4 : ℝ) ^ j * (j.factorial : ℝ) * Gamma ((j : ℝ) + ν + 1)) := by
          field_simp [h4, hjf, hGj_pos.ne']
      _ ≤ ((x / 2) ^ ν * x ^ (2 * j)) / (((2 * j).factorial : ℝ) * Gamma (ν + 1)) := by gcongr
      _ = (x / 2) ^ ν / Gamma (ν + 1) * (x ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
          field_simp [h2jf, hGpos.ne']
  calc besselI ν x
      ≤ ((x / 2) ^ ν / Gamma (ν + 1)) * ∑' j : ℕ, x ^ (2 * j) / (2 * j).factorial :=
        hasSum_le hterm_le (hasSum_besselI ν x) hsum_exp
    _ ≤ ((x / 2) ^ ν / Gamma (ν + 1)) * exp x := by gcongr

/-- **Laplace transform of `x^ν J_ν(x)`**: for `ν ≥ 0` and `s > 1`,
`∫ x in Ioi 0, exp (-(s * x)) * (x ^ ν * besselJ ν x)` equals
`2^ν * Γ(ν + 1/2) / √π * (s^2 + 1)^(-(ν + 1/2))`. -/
theorem integral_Ioi_exp_neg_mul_rpow_besselJ {ν s : ℝ} (hν : 0 ≤ ν) (hs : 1 < s) :
    ∫ x in Ioi (0 : ℝ), exp (-(s * x)) * (x ^ ν * besselJ ν x) =
      (2 : ℝ) ^ ν * Gamma (ν + 1 / 2) / sqrt π * (s ^ 2 + 1) ^ (-(ν + 1 / 2)) := by
  have hs_pos : 0 < s := zero_lt_one.trans hs
  let F : ℕ → ℝ → ℝ := fun j x ↦
    exp (-(s * x)) * (((-1 : ℝ) ^ j / (2 ^ (2 * (j : ℝ) + ν) * j.factorial * Gamma (j + ν + 1))) *
      x ^ (2 * (j : ℝ) + 2 * ν))
  let bound : ℕ → ℝ → ℝ := fun j x ↦
    exp (-(s * x)) * ((1 / (2 ^ (2 * (j : ℝ) + ν) * j.factorial * Gamma (j + ν + 1))) *
      x ^ (2 * (j : ℝ) + 2 * ν))
  have hF_meas (j : ℕ) : AEStronglyMeasurable (F j) (volume.restrict (Ioi 0)) :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (continuousOn_const.mul
        (continuousOn_id.rpow_const fun x hx ↦ Or.inl (mem_Ioi.1 hx).ne'))).aestronglyMeasurable
      measurableSet_Ioi
  have hF_le (j : ℕ) : ∀ᵐ x ∂volume.restrict (Ioi 0), ‖F j x‖ ≤ bound j x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hGpos : 0 < Gamma ((j : ℝ) + ν + 1) := Gamma_pos_of_pos (by positivity)
    have hpow_pos : 0 < (2 : ℝ) ^ (2 * (j : ℝ) + ν) := rpow_pos_of_pos two_pos _
    have hxpow_pos : 0 ≤ x ^ (2 * (j : ℝ) + 2 * ν) := rpow_nonneg (mem_Ioi.1 hx).le _
    simp only [F, bound, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (exp_pos _), abs_of_pos hpow_pos, Nat.abs_cast, abs_of_pos hGpos,
      abs_of_nonneg hxpow_pos, le_refl]
  have hbound_hasSum (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      HasSum (fun j : ℕ ↦ bound j x) (exp (-(s * x)) * (x ^ ν * besselI ν x)) := by
    rw [← mul_assoc]
    refine ((hasSum_besselI ν x).mul_left (exp (-(s * x)) * x ^ ν)).congr_fun fun j ↦ ?_
    have hdiv : (x / 2) ^ (2 * (j : ℝ) + ν) = x ^ (2 * (j : ℝ) + ν) / 2 ^ (2 * (j : ℝ) + ν) :=
      div_rpow (mem_Ioi.1 hx).le zero_le_two _
    have hxadd : x ^ ν * x ^ (2 * (j : ℝ) + ν) = x ^ (2 * (j : ℝ) + 2 * ν) := by
      rw [← rpow_add (mem_Ioi.1 hx)]; congr 1; ring
    dsimp [bound]
    rw [hdiv, ← hxadd]; ring
  have hbound_int : Integrable (fun x ↦ ∑' j : ℕ, bound j x) (volume.restrict (Ioi 0)) := by
    have hdom_rpow := integrableOn_exp_neg_mul_rpow (s := s - 1) (α := 2 * ν)
      (by linarith) (by linarith)
    set C : ℝ := 1 / ((2 : ℝ) ^ ν * Gamma (ν + 1))
    have hmeas_sum : AEStronglyMeasurable (fun x ↦ ∑' j : ℕ, bound j x)
        (volume.restrict (Ioi 0)) := by
      have hae : (fun x ↦ ∑' j : ℕ, bound j x) =ᵐ[volume.restrict (Ioi 0)]
          fun x ↦ exp (-(s * x)) * (x ^ ν * besselI ν x) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact (hbound_hasSum x hx).tsum_eq
      refine AEStronglyMeasurable.congr ?_ hae.symm
      have hcont : ContinuousOn (fun x : ℝ ↦ exp (-(s * x)) * (x ^ ν * besselI ν x)) (Ioi 0) :=
        (Continuous.continuousOn (by fun_prop)).mul
          ((continuousOn_id.rpow_const fun x hx ↦ Or.inl (mem_Ioi.1 hx).ne').mul fun x hx ↦
            ((continuousAt_besselI (Or.inl (mem_Ioi.1 hx).ne')).comp
              (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt)
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    refine (hdom_rpow.const_mul C).mono' hmeas_sum ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := mem_Ioi.1 hx
    rw [(hbound_hasSum x hx).tsum_eq, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (exp_pos _), abs_of_pos (rpow_pos_of_pos hx_pos ν),
      abs_of_pos (besselI_pos (by linarith) hx_pos)]
    have hI := besselI_le_rpow_mul_exp hν hx_pos
    have hdiv : (x / 2) ^ ν = x ^ ν / (2 : ℝ) ^ ν := div_rpow hx_pos.le zero_le_two ν
    have hxsq : x ^ ν * x ^ ν = x ^ (2 * ν) := by rw [← rpow_add hx_pos]; congr 1; ring
    have hexp : exp (-(s * x)) * exp x = exp (-((s - 1) * x)) := by
      rw [← exp_add]; congr 1; ring
    have hxν_nn : 0 ≤ x ^ ν := rpow_nonneg hx_pos.le ν
    calc exp (-(s * x)) * (x ^ ν * besselI ν x)
        ≤ exp (-(s * x)) * (x ^ ν * ((x / 2) ^ ν / Gamma (ν + 1) * exp x)) := by gcongr
      _ = C * ((exp (-(s * x)) * exp x) * (x ^ ν * x ^ ν)) := by rw [hdiv]; dsimp [C]; ring
      _ = C * (exp (-((s - 1) * x)) * x ^ (2 * ν)) := by rw [hexp, hxsq]
  have hlim : ∀ᵐ x ∂volume.restrict (Ioi 0),
      HasSum (fun j : ℕ ↦ F j x) (exp (-(s * x)) * (x ^ ν * besselJ ν x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := mem_Ioi.1 hx
    rw [← mul_assoc]
    refine ((hasSum_besselJ ν x).mul_left (exp (-(s * x)) * x ^ ν)).congr_fun fun j ↦ ?_
    have hdiv : (x / 2) ^ (2 * (j : ℝ) + ν) = x ^ (2 * (j : ℝ) + ν) / 2 ^ (2 * (j : ℝ) + ν) :=
      div_rpow hx_pos.le zero_le_two _
    have hxadd : x ^ ν * x ^ (2 * (j : ℝ) + ν) = x ^ (2 * (j : ℝ) + 2 * ν) := by
      rw [← rpow_add hx_pos]; congr 1; ring
    dsimp [F]
    rw [hdiv, ← hxadd]; ring
  have hdom := hasSum_integral_of_dominated_convergence bound hF_meas hF_le
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact (hbound_hasSum x hx).summable) hbound_int hlim
  have hq : |-(s ^ 2)⁻¹| < 1 := by
    rw [abs_neg, abs_of_pos (inv_pos.2 (sq_pos_of_pos hs_pos)), inv_lt_one_iff₀]
    right; nlinarith
  have hbinom := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one
    (r := ν + 1 / 2) hq).mul_left
    ((2 : ℝ) ^ ν * Gamma (ν + 1 / 2) / sqrt π * s ^ (-(2 * ν + 1)))
  have hrhs_eq : (2 : ℝ) ^ ν * Gamma (ν + 1 / 2) / sqrt π * s ^ (-(2 * ν + 1)) *
      (1 / (1 - -(s ^ 2)⁻¹) ^ (ν + 1 / 2)) =
      (2 : ℝ) ^ ν * Gamma (ν + 1 / 2) / sqrt π * (s ^ 2 + 1) ^ (-(ν + 1 / 2)) := by
    have h1 : 1 - -(s ^ 2)⁻¹ = (s ^ 2 + 1) / s ^ 2 := by
      rw [sub_neg_eq_add]; field_simp [hs_pos.ne']
    rw [h1, div_rpow (by positivity) (by positivity), one_div_div,
      show (s ^ 2) ^ (ν + 1 / 2) = s ^ (2 * ν + 1) by
        rw [← rpow_two, ← rpow_mul hs_pos.le]; congr 1; ring,
      rpow_neg (by positivity : 0 ≤ s ^ 2 + 1)]
    have hs_pow : s ^ (-(2 * ν + 1)) * s ^ (2 * ν + 1) = 1 := by
      rw [← rpow_add hs_pos, neg_add_cancel, rpow_zero]
    rw [mul_assoc, ← mul_div_assoc, hs_pow, one_div]
    rw [one_div]
  rw [hrhs_eq] at hbinom
  refine hdom.unique (hbinom.congr_fun fun j ↦ ?_)
  have hint_j : ∫ x in Ioi (0 : ℝ), F j x =
      ((-1 : ℝ) ^ j / (2 ^ (2 * (j : ℝ) + ν) * j.factorial * Gamma (j + ν + 1))) *
        (Gamma (2 * (j : ℝ) + 2 * ν + 1) / s ^ (2 * (j : ℝ) + 2 * ν + 1)) := by
    have hpull : ∫ x in Ioi (0 : ℝ), F j x =
        ((-1 : ℝ) ^ j / (2 ^ (2 * (j : ℝ) + ν) * j.factorial * Gamma (j + ν + 1))) *
          ∫ x in Ioi (0 : ℝ), exp (-(s * x)) * x ^ (2 * (j : ℝ) + 2 * ν) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by dsimp [F]; ring
    rw [hpull, integral_Ioi_exp_neg_mul_rpow hs_pos (by linarith [j.cast_nonneg (α := ℝ)])]
  rw [hint_j]
  have hdup := Gamma_two_mul_eq ((j : ℝ) + ν + 1 / 2)
  rw [show 2 * ((j : ℝ) + ν + 1 / 2) = 2 * (j : ℝ) + 2 * ν + 1 by ring, add_sub_cancel_right,
    show (j : ℝ) + ν + 1 / 2 + 1 / 2 = (j : ℝ) + ν + 1 by ring, Gamma_one_half_eq] at hdup
  have hmc : Ring.multichoose (ν + 1 / 2) j =
      Gamma ((j : ℝ) + ν + 1 / 2) / ((j.factorial : ℝ) * Gamma (ν + 1 / 2)) := by
    have hpoch := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (ν + 1 / 2) j
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hpoch
    have hgam := Real.Gamma_add_nat_div_Gamma_eq (n := j) (ν + 1 / 2)
      (fun k hk ↦ by linarith [k.cast_nonneg (α := ℝ)])
    rw [show ν + 1 / 2 + (j : ℝ) = (j : ℝ) + ν + 1 / 2 by ring] at hgam
    rw [← hgam] at hpoch
    have h1 : Ring.multichoose (ν + 1 / 2) j =
        (Gamma ((j : ℝ) + ν + 1 / 2) / Gamma (ν + 1 / 2)) / (j.factorial : ℝ) :=
      eq_div_of_mul_eq (by positivity : (j.factorial : ℝ) ≠ 0) (by linarith [hpoch])
    rw [h1, div_div, mul_comm]
  have hpows : s ^ (-(2 * ν + 1)) * (-(s ^ 2)⁻¹) ^ j =
      (-1 : ℝ) ^ j / s ^ (2 * (j : ℝ) + 2 * ν + 1) := by
    rw [show -(s ^ 2)⁻¹ = (-1 : ℝ) * (s ^ 2)⁻¹ by ring, mul_pow, inv_pow, ← pow_mul,
      ← rpow_natCast s (2 * j), div_eq_mul_inv, ← rpow_neg hs_pos.le (2 * (j : ℝ) + 2 * ν + 1),
      ← rpow_neg hs_pos.le ((2 * j : ℕ) : ℝ), mul_left_comm, ← rpow_add hs_pos]
    congr 2; push_cast; ring
  have hGν : Gamma (ν + 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hGj : Gamma ((j : ℝ) + ν + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
  have h2pow_ne : (2 : ℝ) ^ (2 * (j : ℝ) + ν) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  have hspow_ne : s ^ (2 * (j : ℝ) + 2 * ν + 1) ≠ 0 := (rpow_pos_of_pos hs_pos _).ne'
  have h2mul : (2 : ℝ) ^ (2 * (j : ℝ) + 2 * ν) = (2 : ℝ) ^ ν * (2 : ℝ) ^ (2 * (j : ℝ) + ν) := by
    rw [← rpow_add two_pos]; congr 1; ring
  rw [hdup, hmc, h2mul]
  symm
  calc (2 : ℝ) ^ ν * Gamma (ν + 1 / 2) / sqrt π * s ^ (-(2 * ν + 1)) *
        (Gamma ((j : ℝ) + ν + 1 / 2) / ((j.factorial : ℝ) * Gamma (ν + 1 / 2)) *
          (-(s ^ 2)⁻¹) ^ j)
      = (2 : ℝ) ^ ν * Gamma ((j : ℝ) + ν + 1 / 2) / (sqrt π * (j.factorial : ℝ)) *
        (s ^ (-(2 * ν + 1)) * (-(s ^ 2)⁻¹) ^ j) := by field_simp [hGν, hpi, hjf]
    _ = (2 : ℝ) ^ ν * Gamma ((j : ℝ) + ν + 1 / 2) / (sqrt π * (j.factorial : ℝ)) *
        ((-1 : ℝ) ^ j / s ^ (2 * (j : ℝ) + 2 * ν + 1)) := by rw [hpows]
    _ = (-1 : ℝ) ^ j / ((2 : ℝ) ^ (2 * (j : ℝ) + ν) * (j.factorial : ℝ) *
          Gamma ((j : ℝ) + ν + 1)) *
        ((2 : ℝ) ^ ν * (2 : ℝ) ^ (2 * (j : ℝ) + ν) *
          (Gamma ((j : ℝ) + ν + 1 / 2) * Gamma ((j : ℝ) + ν + 1) / sqrt π) /
          s ^ (2 * (j : ℝ) + 2 * ν + 1)) := by
        field_simp [hGj, hpi, hjf, h2pow_ne, hspow_ne]

/-- **Laplace transform of `J_0(x)`**: for `s > 1`,
`∫ x in Ioi 0, exp (-(s * x)) * besselJ 0 x = (s ^ 2 + 1) ^ (-(1 / 2 : ℝ))`. -/
theorem integral_Ioi_exp_neg_mul_besselJ_zero {s : ℝ} (hs : 1 < s) :
    ∫ x in Ioi (0 : ℝ), exp (-(s * x)) * besselJ 0 x = (s ^ 2 + 1) ^ (-(1 / 2 : ℝ)) := by
  have h := integral_Ioi_exp_neg_mul_rpow_besselJ (ν := 0) le_rfl hs
  simp only [rpow_zero, one_mul, zero_add, Gamma_one_half_eq] at h
  rwa [div_self (sqrt_pos.mpr pi_pos).ne', one_mul] at h

/-- **Main `(k + 1)`-fold Bessel convolution identity**: for every `k : ℕ` and `0 ≤ x`,
`iteratedPosConv (besselJ 0) (k + 1) x = √π / (2^(k/2) * Γ((k + 1)/2)) * x^(k/2) * J_{k/2}(x)`. -/
theorem iteratedPosConv_besselJ_zero (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    iteratedPosConv (besselJ 0) (k + 1) x =
      sqrt π / ((2 : ℝ) ^ ((k : ℝ) / 2) * Gamma ((k + 1 : ℝ) / 2)) *
        x ^ ((k : ℝ) / 2) * besselJ ((k : ℝ) / 2) x := by
  set ν : ℝ := (k : ℝ) / 2
  set c : ℝ := sqrt π / ((2 : ℝ) ^ ν * Gamma ((k + 1 : ℝ) / 2))
  have hν_nn : 0 ≤ ν := by positivity
  have hJ0_cont : Continuous (besselJ 0) := by simpa using continuous_besselJ_int 0
  have hJ0_bd : ∀ y ≥ 0, |besselJ 0 y| ≤ 1 := fun y _ ↦ by
    simpa using abs_besselJ_int_le_one 0 y
  let lhs : ℝ → ℝ := iteratedPosConv (besselJ 0) (k + 1)
  let rhs : ℝ → ℝ := fun y ↦ c * (y ^ ν * besselJ ν y)
  have hlhs_cont : ContinuousOn lhs (Ioi 0) :=
    (continuous_iteratedPosConv hJ0_cont (k + 1)).continuousOn
  have hrhs_cont : ContinuousOn rhs (Ioi 0) := by
    refine continuousOn_const.mul
      ((continuousOn_id.rpow_const fun y hy ↦ Or.inl (mem_Ioi.1 hy).ne').mul fun y hy ↦ ?_)
    have heq : besselJ ν = fun z ↦
        (z / 2) ^ ν * (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (-((z / 2) ^ 2) : ℝ)).re :=
      funext (besselJ_eq_rpow_mul ν)
    rw [heq]
    exact (((continuous_id.div_const 2).continuousAt.rpow continuousAt_const
      (Or.inl (half_pos (mem_Ioi.1 hy)).ne')).mul
      (Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
        (f := fun z : ℝ ↦ (ν + 1, -((z / 2) ^ 2))) (by fun_prop)).continuousAt).continuousWithinAt
  have hlhs_int : IntegrableOn (fun t ↦ exp (-(2 * t)) * lhs t) (Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ exp (-t) * t ^ k) (Ioi 0) := by
      simpa [one_mul, rpow_natCast] using integrableOn_exp_neg_mul_rpow (s := 1) (α := (k : ℝ))
        one_pos (by linarith [k.cast_nonneg (α := ℝ)])
    refine (hdom.const_mul (1 / (k.factorial : ℝ))).mono'
      ((by fun_prop : Continuous fun t : ℝ ↦ exp (-(2 * t))).mul
        (continuous_iteratedPosConv hJ0_cont (k + 1))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have hle := abs_iteratedPosConv_le hJ0_cont hJ0_bd k (mem_Ioi.1 ht).le
    rw [one_pow, one_mul] at hle
    have hexp : exp (-(2 * t)) ≤ exp (-t) := exp_le_exp.2 (by linarith [mem_Ioi.1 ht])
    calc exp (-(2 * t)) * |lhs t|
        ≤ exp (-t) * (t ^ k / (k.factorial : ℝ)) := by gcongr
      _ = 1 / (k.factorial : ℝ) * (exp (-t) * t ^ k) := by ring
  have hrhs_int : IntegrableOn (fun t ↦ exp (-(2 * t)) * rhs t) (Ioi 0) := by
    have hdom := integrableOn_exp_neg_mul_rpow (s := 2) (α := 2 * ν) two_pos (by linarith)
    set M : ℝ := |c| / ((2 : ℝ) ^ ν * Gamma (ν + 1))
    refine (hdom.const_mul M).mono'
      (((Continuous.continuousOn (by fun_prop)).mul hrhs_cont).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := mem_Ioi.1 ht
    have hJbd := abs_besselJ_le_div_Gamma (ν := ν) (by linarith) ht_pos
    have hdiv : (t / 2) ^ ν = t ^ ν / (2 : ℝ) ^ ν := div_rpow ht_pos.le zero_le_two ν
    have ht2 : t ^ ν * t ^ ν = t ^ (2 * ν) := by rw [← rpow_add ht_pos]; congr 1; ring
    have htν_nn : 0 ≤ t ^ ν := rpow_nonneg ht_pos.le ν
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    dsimp [rhs]
    rw [abs_mul, abs_mul, abs_of_pos (rpow_pos_of_pos ht_pos ν)]
    calc exp (-(2 * t)) * (|c| * (t ^ ν * |besselJ ν t|))
        ≤ exp (-(2 * t)) * (|c| * (t ^ ν * ((t / 2) ^ ν / Gamma (ν + 1)))) := by gcongr
      _ = M * (exp (-(2 * t)) * (t ^ ν * t ^ ν)) := by rw [hdiv]; dsimp [M]; ring
      _ = M * (exp (-(2 * t)) * t ^ (2 * ν)) := by rw [ht2]
  have hlap : ∀ s ≥ (2 : ℝ),
      ∫ t in Ioi (0 : ℝ), exp (-(s * t)) * lhs t =
        ∫ t in Ioi (0 : ℝ), exp (-(s * t)) * rhs t := by
    intro s hs
    have hs1 : 1 < s := by linarith
    have hL : ∫ t in Ioi (0 : ℝ), exp (-(s * t)) * lhs t =
        (s ^ 2 + 1) ^ (-((k + 1 : ℝ) / 2)) := by
      rw [integral_Ioi_exp_neg_mul_iteratedPosConv hJ0_cont hJ0_bd k (by linarith),
        integral_Ioi_exp_neg_mul_besselJ_zero hs1,
        ← rpow_natCast ((s ^ 2 + 1) ^ (-(1 / 2 : ℝ))) (k + 1),
        ← rpow_mul (by positivity : 0 ≤ s ^ 2 + 1)]
      congr 1; push_cast; ring
    have hR : ∫ t in Ioi (0 : ℝ), exp (-(s * t)) * rhs t =
        (s ^ 2 + 1) ^ (-((k + 1 : ℝ) / 2)) := by
      have hpull : ∫ t in Ioi (0 : ℝ), exp (-(s * t)) * rhs t =
          c * ∫ t in Ioi (0 : ℝ), exp (-(s * t)) * (t ^ ν * besselJ ν t) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [rhs]; ring
      rw [hpull, integral_Ioi_exp_neg_mul_rpow_besselJ hν_nn hs1,
        show ν + 1 / 2 = (k + 1 : ℝ) / 2 by dsimp [ν]; ring]
      have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
      have h2ν : (2 : ℝ) ^ ν ≠ 0 := (rpow_pos_of_pos two_pos ν).ne'
      have hG : Gamma ((k + 1 : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
      dsimp [c]; field_simp [hpi, h2ν, hG]
    rw [hL, hR]
  have heqOn := eq_of_laplace_eq_of_continuousOn hlhs_cont hrhs_cont hlhs_int hrhs_int hlap
  rcases hx.eq_or_lt with rfl | hx_pos
  · cases k with
    | zero =>
      dsimp only [c, ν]
      rw [Nat.cast_zero, zero_div, rpow_zero, rpow_zero, one_mul, mul_one,
        iteratedPosConv_one, besselJ_zero_zero, mul_one, zero_add, Gamma_one_half_eq,
        div_self (sqrt_pos.mpr pi_pos).ne']
    | succ m =>
      have hm_pos : 0 < ((m + 1 : ℕ) : ℝ) / 2 := by positivity
      rw [iteratedPosConv_succ, posConv_zero, zero_rpow hm_pos.ne', mul_zero, zero_mul]
  · simpa [lhs, rhs, c, ν, mul_assoc] using heqOn hx_pos

/-- Half-argument form of the `(k + 1)`-fold `J_0` convolution: for `k : ℕ` and `0 ≤ ω`,
`iteratedPosConv (besselJ 0) (k + 1) (ω / 2)` equals
`√π * ω^(k/2) / (2^k * Γ((k + 1)/2)) * J_{k/2}(ω / 2)`. -/
theorem iteratedPosConv_besselJ_zero_div_two (k : ℕ) {ω : ℝ} (hω : 0 ≤ ω) :
    iteratedPosConv (besselJ 0) (k + 1) (ω / 2) =
      sqrt π * ω ^ ((k : ℝ) / 2) / ((2 : ℝ) ^ k * Gamma ((k + 1 : ℝ) / 2)) *
        besselJ ((k : ℝ) / 2) (ω / 2) := by
  rw [iteratedPosConv_besselJ_zero k (by linarith : 0 ≤ ω / 2), div_rpow hω zero_le_two]
  have h2pow : (2 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) / 2) = (2 : ℝ) ^ k := by
    rw [← rpow_add two_pos, add_halves, rpow_natCast]
  have h2_ne : (2 : ℝ) ^ ((k : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  have hG_ne : Gamma ((k + 1 : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  rw [← h2pow]; field_simp [h2_ne, hG_ne]

/-- Concrete base case of the Bessel convolution identity: `(J_0 *₊ J_0)(x) = sin x` for `0 ≤ x`. -/
theorem iteratedPosConv_besselJ_zero_two {x : ℝ} (hx : 0 ≤ x) :
    iteratedPosConv (besselJ 0) 2 x = sin x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [iteratedPosConv_succ]
  have h := iteratedPosConv_besselJ_zero 1 hx_pos.le
  simp only [Nat.cast_one, show (1 + 1 : ℝ) / 2 = 1 by norm_num, Gamma_one, mul_one] at h
  rw [h, besselJ_one_half hx_pos, ← sqrt_eq_rpow, ← sqrt_eq_rpow]
  have hsq : sqrt π / sqrt 2 * sqrt x * sqrt (2 / (π * x)) = 1 := by
    rw [← sqrt_div pi_pos.le, ← sqrt_mul (by positivity), ← sqrt_mul (by positivity),
      show π / 2 * x * (2 / (π * x)) = 1 by field_simp [pi_pos.ne', hx_pos.ne'], sqrt_one]
  calc sqrt π / sqrt 2 * sqrt x * (sqrt (2 / (π * x)) * sin x)
      = (sqrt π / sqrt 2 * sqrt x * sqrt (2 / (π * x))) * sin x := by ring
    _ = sin x := by rw [hsq, one_mul]

/-- **Unit-simplex Bessel product integral**: for `k : ℕ` and `0 < ω`,
`∫ x in closedSimplex k 1, (∏ i : Fin k, J_0(ω x_i / 2)) * J_0(ω (1 - ∑ i, x_i) / 2)` equals
`√π / (Γ((k + 1)/2) * ω^(k/2)) * J_{k/2}(ω / 2)`. -/
theorem integral_closedSimplex_prod_besselJ_zero (k : ℕ) {ω : ℝ} (hω : 0 < ω) :
    ∫ x in ProbabilityTheory.closedSimplex k 1,
        (∏ i : Fin k, besselJ 0 (ω * x i / 2)) * besselJ 0 (ω * (1 - ∑ i, x i) / 2) =
      sqrt π / (Gamma ((k + 1 : ℝ) / 2) * ω ^ ((k : ℝ) / 2)) *
        besselJ ((k : ℝ) / 2) (ω / 2) := by
  have hf_cont : Continuous fun u : ℝ ↦ besselJ 0 (ω / 2 * u) :=
    (by simpa using continuous_besselJ_int 0 : Continuous (besselJ 0)).comp
      (continuous_const.mul continuous_id)
  have harg : (fun x : Fin k → ℝ ↦
      (∏ i : Fin k, besselJ 0 (ω * x i / 2)) * besselJ 0 (ω * (1 - ∑ i, x i) / 2)) =
      fun x ↦ (∏ i : Fin k, besselJ 0 (ω / 2 * x i)) * besselJ 0 (ω / 2 * (1 - ∑ i, x i)) := by
    ext x; congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ by ring_nf
    · ring_nf
  rw [harg, integral_closedSimplex_prod_eq_iteratedPosConv hf_cont k zero_le_one,
    iteratedPosConv_comp_mul (besselJ 0) k (half_pos hω) 1, mul_one,
    iteratedPosConv_besselJ_zero_div_two k hω.le]
  have hω_pow : ω ^ ((k : ℝ) / 2) * ω ^ ((k : ℝ) / 2) = ω ^ k := by
    rw [← rpow_add hω, add_halves, rpow_natCast]
  have hωk_ne : ω ^ ((k : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos hω _).ne'
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hG_ne : Gamma ((k + 1 : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  rw [div_pow, inv_div, ← hω_pow]; field_simp [hωk_ne, h2k_ne, hG_ne]

end Real

/-! ### 3. Characteristic Functions of Symmetric Beta and Arcsine Distributions -/

namespace ProbabilityTheory

section BetaArcsineCharFun

open TauCeti.Probability

/-- **Characteristic function of the symmetric Beta law `Beta(α, α)`**: for `0 < α` and `0 < ω`,
`charFun (betaMeasure α α) ω` equals
`exp (I * ω / 2) * (Γ(α + 1/2) * (ω / 4)^(1/2 - α) * J_{α - 1/2}(ω / 2))`. -/
theorem charFun_betaMeasure_self {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω) :
    MeasureTheory.charFun (betaMeasure α α) ω =
      Complex.exp (Complex.I * (ω : ℂ) / 2) *
        ((Real.Gamma (α + 1 / 2) * (ω / 4) ^ (1 / 2 - α) *
          Real.besselJ (α - 1 / 2) (ω / 2) : ℝ) : ℂ) := by
  have hcf_center : MeasureTheory.charFun (betaMeasure α α) ω =
      Complex.exp (Complex.I * (ω : ℂ) / 2) *
        ∫ z : ℝ, Complex.exp (Complex.I * ((ω / 2 * z : ℝ) : ℂ))
          ∂((betaMeasure α α).map (fun x ↦ -1 + 2 * x)) := by
    rw [MeasureTheory.charFun_apply_real,
      integral_map (by fun_prop : Measurable fun x : ℝ ↦ -1 + 2 * x).aemeasurable
        (by fun_prop : Continuous fun z : ℝ ↦
          Complex.exp (Complex.I * ((ω / 2 * z : ℝ) : ℂ))).aestronglyMeasurable,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hcf_center, betaMeasure_map_centered_eq_withDensity α]
  congr 1
  have hBpos : 0 < ProbabilityTheory.beta (1 / 2) α :=
    ProbabilityTheory.beta_pos (by norm_num) hα
  have hdens_meas : Measurable ((Ioo (-1 : ℝ) 1).indicator fun z : ℝ ↦
      ENNReal.ofReal ((1 - z ^ 2) ^ (α - 1) / ProbabilityTheory.beta (1 / 2) α)) :=
    Measurable.indicator
      ((((continuous_const.sub (continuous_id.pow 2)).measurable.pow_const (α - 1)).div_const
        _).ennreal_ofReal) measurableSet_Ioo
  have hdens_lt_top : ∀ᵐ z ∂volume,
      (Ioo (-1 : ℝ) 1).indicator
        (fun z : ℝ ↦ ENNReal.ofReal ((1 - z ^ 2) ^ (α - 1) /
          ProbabilityTheory.beta (1 / 2) α)) z < ⊤ :=
    Eventually.of_forall fun z ↦ by
      by_cases hz : z ∈ Ioo (-1 : ℝ) 1
      · rw [indicator_of_mem hz]; exact ENNReal.ofReal_lt_top
      · rw [indicator_of_notMem hz]; exact ENNReal.zero_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt_top]
  have hre_int : ∫ z : ℝ, ((Ioo (-1 : ℝ) 1).indicator
        (fun z : ℝ ↦ ENNReal.ofReal ((1 - z ^ 2) ^ (α - 1) /
          ProbabilityTheory.beta (1 / 2) α)) z).toReal •
          Complex.exp (Complex.I * ((ω / 2 * z : ℝ) : ℂ)) =
      ∫ z in Ioo (-1 : ℝ) 1,
        (((1 - z ^ 2) ^ (α - 1) / ProbabilityTheory.beta (1 / 2) α : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ω / 2 * z : ℝ) : ℂ)) := by
    rw [← integral_indicator measurableSet_Ioo]
    congr 1; ext z
    by_cases hz : z ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem hz, indicator_of_mem hz,
        ENNReal.toReal_ofReal
          (div_nonneg (Real.rpow_nonneg (by nlinarith [hz.1, hz.2]) _) hBpos.le),
        Complex.real_smul]
    · simp [indicator_of_notMem hz]
  rw [hre_int, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hwi : IntervalIntegrable (fun z : ℝ ↦ (1 - z ^ 2) ^ (α - 1)) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
      (TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := α) hα)
  have hcos_int : IntervalIntegrable
      (fun z : ℝ ↦ (1 - z ^ 2) ^ (α - 1) / ProbabilityTheory.beta (1 / 2) α *
        Real.cos (ω / 2 * z)) volume (-1) 1 := by
    rw [show (fun z : ℝ ↦ (1 - z ^ 2) ^ (α - 1) / ProbabilityTheory.beta (1 / 2) α *
        Real.cos (ω / 2 * z)) = fun z ↦ (ProbabilityTheory.beta (1 / 2) α)⁻¹ *
        ((1 - z ^ 2) ^ (α - 1) * Real.cos (ω / 2 * z)) by ext z; ring]
    exact (hwi.mul_continuousOn (by fun_prop)).const_mul _
  have hsin_int : IntervalIntegrable
      (fun z : ℝ ↦ (1 - z ^ 2) ^ (α - 1) / ProbabilityTheory.beta (1 / 2) α *
        Real.sin (ω / 2 * z)) volume (-1) 1 := by
    rw [show (fun z : ℝ ↦ (1 - z ^ 2) ^ (α - 1) / ProbabilityTheory.beta (1 / 2) α *
        Real.sin (ω / 2 * z)) = fun z ↦ (ProbabilityTheory.beta (1 / 2) α)⁻¹ *
        ((1 - z ^ 2) ^ (α - 1) * Real.sin (ω / 2 * z)) by ext z; ring]
    exact (hwi.mul_continuousOn (by fun_prop)).const_mul _
  have hsplit : (fun z : ℝ ↦
      (((1 - z ^ 2) ^ (α - 1) / ProbabilityTheory.beta (1 / 2) α : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((ω / 2 * z : ℝ) : ℂ))) =
      fun z ↦ (((1 - z ^ 2) ^ (α - 1) / ProbabilityTheory.beta (1 / 2) α *
          Real.cos (ω / 2 * z) : ℝ) : ℂ) +
        Complex.I * (((1 - z ^ 2) ^ (α - 1) / ProbabilityTheory.beta (1 / 2) α *
          Real.sin (ω / 2 * z) : ℝ) : ℂ) := by
    ext z
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hcos_intC : IntervalIntegrable
      (fun z : ℝ ↦ (((1 - z ^ 2) ^ (α - 1) / ProbabilityTheory.beta (1 / 2) α *
        Real.cos (ω / 2 * z) : ℝ) : ℂ)) volume (-1) 1 :=
    ⟨Complex.ofRealCLM.integrable_comp hcos_int.1, Complex.ofRealCLM.integrable_comp hcos_int.2⟩
  have hsin_intC : IntervalIntegrable
      (fun z : ℝ ↦ (((1 - z ^ 2) ^ (α - 1) / ProbabilityTheory.beta (1 / 2) α *
        Real.sin (ω / 2 * z) : ℝ) : ℂ)) volume (-1) 1 :=
    ⟨Complex.ofRealCLM.integrable_comp hsin_int.1, Complex.ofRealCLM.integrable_comp hsin_int.2⟩
  rw [hsplit, intervalIntegral.integral_add hcos_intC (hsin_intC.const_mul Complex.I),
    intervalIntegral.integral_const_mul]
  have hsin_odd : Function.Odd fun z : ℝ ↦
      (1 - z ^ 2) ^ (α - 1) / ProbabilityTheory.beta (1 / 2) α * Real.sin (ω / 2 * z) := fun z ↦ by
    simp [mul_neg, Real.sin_neg]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_eq_zero_of_odd hsin_odd 1, Complex.ofReal_zero, mul_zero, add_zero]
  congr 1
  have hpois := Real.besselJ_eq_poisson_integral (ν := α - 1 / 2) (by linarith) (half_pos hω)
  rw [show α - 1 / 2 + 1 / 2 = α by ring, show α - 1 / 2 - 1 / 2 = α - 1 by ring,
    show ω / 2 / 2 = ω / 4 by ring] at hpois
  have hdiv_pull : ∫ z in (-1 : ℝ)..1,
      (1 - z ^ 2) ^ (α - 1) / ProbabilityTheory.beta (1 / 2) α * Real.cos (ω / 2 * z) =
      (ProbabilityTheory.beta (1 / 2) α)⁻¹ *
        ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ (α - 1) * Real.cos (ω / 2 * z) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun z _ ↦ by ring
  rw [hdiv_pull, ProbabilityTheory.beta, Real.Gamma_one_half_eq]
  have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpow_ne : (ω / 4) ^ (α - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hint_eq : ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ (α - 1) * Real.cos (ω / 2 * z) =
      Real.sqrt Real.pi * Real.Gamma α / (ω / 4) ^ (α - 1 / 2) *
        Real.besselJ (α - 1 / 2) (ω / 2) := by
    rw [hpois]; field_simp [hpi, hGα, hpow_ne]
    exact intervalIntegral.integral_congr fun z _ ↦ by congr 2; ring
  rw [hint_eq, show (ω / 4) ^ (1 / 2 - α) = ((ω / 4) ^ (α - 1 / 2))⁻¹ by
      rw [show 1 / 2 - α = -(α - 1 / 2) by ring, Real.rpow_neg (by positivity)],
    show (1 / 2 : ℝ) + α = α + 1 / 2 by ring]
  field_simp [hpi, hGα, hpow_ne]

/-- **Characteristic function of `Beta((k + 1)/2, (k + 1)/2)`**: for `k : ℕ` and `0 < ω`,
`charFun (betaMeasure ((k + 1)/2) ((k + 1)/2)) ω` equals
`exp (I * ω / 2) * (k! * √π / (Γ((k + 1)/2) * ω^(k/2)) * J_{k/2}(ω / 2))`. -/
theorem charFun_betaMeasure_half_add_one (k : ℕ) {ω : ℝ} (hω : 0 < ω) :
    MeasureTheory.charFun (betaMeasure ((k + 1 : ℝ) / 2) ((k + 1 : ℝ) / 2)) ω =
      Complex.exp (Complex.I * (ω : ℂ) / 2) *
        (((k.factorial : ℝ) * Real.sqrt Real.pi /
            (Real.Gamma ((k + 1 : ℝ) / 2) * ω ^ ((k : ℝ) / 2)) *
          Real.besselJ ((k : ℝ) / 2) (ω / 2) : ℝ) : ℂ) := by
  rw [charFun_betaMeasure_self (α := (k + 1 : ℝ) / 2) (by positivity) hω]
  congr 2
  rw [show (k + 1 : ℝ) / 2 + 1 / 2 = (k : ℝ) / 2 + 1 by ring,
    show (1 / 2 : ℝ) - (k + 1 : ℝ) / 2 = -((k : ℝ) / 2) by ring,
    show (k + 1 : ℝ) / 2 - 1 / 2 = (k : ℝ) / 2 by ring,
    Real.rpow_neg (by positivity), Real.div_rpow hω.le (by norm_num), inv_div,
    show (4 : ℝ) ^ ((k : ℝ) / 2) = (2 : ℝ) ^ k by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
        show 2 * ((k : ℝ) / 2) = (k : ℝ) by ring, Real.rpow_natCast],
    Real.Gamma_nat_add_one_eq_two_pow_mul k]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG : Real.Gamma ((k + 1 : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hωp : ω ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hω _).ne'
  field_simp [hpi, hG, hωp]

/-- **Characteristic function of the Arcsine distribution** for every real frequency `ω : ℝ`:
`charFun arcsineMeasure ω = exp (I * ω / 2) * J_0(ω / 2)`. -/
theorem charFun_arcsineMeasure (ω : ℝ) :
    MeasureTheory.charFun arcsineMeasure ω =
      Complex.exp (Complex.I * (ω : ℂ) / 2) * ((Real.besselJ 0 (ω / 2) : ℝ) : ℂ) := by
  rcases lt_trichotomy ω 0 with hω_neg | rfl | hω_pos
  · have h := charFun_betaMeasure_self (α := 1 / 2) (by norm_num) (neg_pos.2 hω_neg)
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one,
      show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num, Real.rpow_zero, one_mul, one_mul] at h
    have hneg : MeasureTheory.charFun arcsineMeasure ω =
        (starRingEnd ℂ) (MeasureTheory.charFun arcsineMeasure (-ω)) := by simp
    rw [hneg, arcsineMeasure_eq_betaMeasure, h, map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
    have hconj : (starRingEnd ℂ) (Complex.I * ((-ω : ℝ) : ℂ) / 2) =
        Complex.I * ((ω : ℝ) : ℂ) / 2 := by
      rw [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      push_cast; ring
    have heven : Real.besselJ 0 (-ω / 2) = Real.besselJ 0 (ω / 2) := by
      rw [neg_div]; simpa using Real.besselJ_int_neg 0 (ω / 2)
    rw [hconj, heven]
  · simp
  · rw [arcsineMeasure_eq_betaMeasure, charFun_betaMeasure_self (by norm_num) hω_pos]
    norm_num

/-- **Characteristic function of the scaled Arcsine distribution** `arcsineMeasure.map (a * ·)`:
`charFun (arcsineMeasure.map (a * ·)) ω = exp (I * (a * ω) / 2) * J_0(a * ω / 2)`. -/
theorem charFun_arcsineMeasure_map_mul (a ω : ℝ) :
    MeasureTheory.charFun (arcsineMeasure.map (a * ·)) ω =
      Complex.exp (Complex.I * ((a * ω : ℝ) : ℂ) / 2) *
        ((Real.besselJ 0 (a * ω / 2) : ℝ) : ℂ) := by
  rw [MeasureTheory.charFun_map_mul, charFun_arcsineMeasure]

end BetaArcsineCharFun

end ProbabilityTheory

/-! ### 4. Real Regularized Hypergeometric Series (`₁F̄₂`, `₂F̄₂`) and Complex `I_α`–`J_α` Identity
-/

namespace Complex

private lemma regularizedHGFunCoeff_one_two (b₁ b₂ : ℂ) (n : ℕ) :
    regularizedHGFunCoeff {1} {b₁, b₂} n = (Gamma (b₁ + n) * Gamma (b₂ + n))⁻¹ := by
  have h1 : (({1} : Multiset ℂ).map (ascPochhammer ℂ n).eval).prod = (n.factorial : ℂ) := by simp
  have h2 : (({b₁, b₂} : Multiset ℂ).map (Gamma <| · + n)).prod =
      Gamma (b₁ + n) * Gamma (b₂ + n) := by simp
  unfold regularizedHGFunCoeff
  rw [h1, h2, div_eq_mul_inv, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), one_mul]

private lemma regularizedHGFunCoeff_two_two {a : ℂ} (ha : ∀ k : ℕ, a ≠ -k) (b₁ b₂ : ℂ) (n : ℕ) :
    regularizedHGFunCoeff {1, a} {b₁, b₂} n =
      Gamma (a + n) / (Gamma a * Gamma (b₁ + n) * Gamma (b₂ + n)) := by
  have h1 : (({1, a} : Multiset ℂ).map (ascPochhammer ℂ n).eval).prod =
      (n.factorial : ℂ) * (Gamma (a + n) / Gamma a) := by
    simp [Gamma_add_nat_div_Gamma_eq a ha]
  have h2 : (({b₁, b₂} : Multiset ℂ).map (Gamma <| · + n)).prod =
      Gamma (b₁ + n) * Gamma (b₂ + n) := by simp
  unfold regularizedHGFunCoeff
  rw [h1, h2]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  calc (n.factorial : ℂ) * (Gamma (a + n) / Gamma a) /
        ((n.factorial : ℂ) * (Gamma (b₁ + n) * Gamma (b₂ + n)))
      = ((n.factorial : ℂ) * (n.factorial : ℂ)⁻¹) *
        (Gamma (a + n) / (Gamma a * Gamma (b₁ + n) * Gamma (b₂ + n))) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ = Gamma (a + n) / (Gamma a * Gamma (b₁ + n) * Gamma (b₂ + n)) := by
        rw [mul_inv_cancel₀ hn, one_mul]

private lemma hasSum_ofReal_regularizedHGFun_one_two (b₁ b₂ z : ℝ) :
    HasSum (fun n : ℕ ↦ ((z ^ n / (Real.Gamma (b₁ + n) * Real.Gamma (b₂ + n)) : ℝ) : ℂ))
      (regularizedHGFun {1} {(b₁ : ℂ), (b₂ : ℂ)} z) := by
  refine (hasSum_regularizedHGFun (a := {1}) (b := {(b₁ : ℂ), (b₂ : ℂ)}) (by simp)
    (z : ℂ)).congr_fun fun n ↦ ?_
  rw [regularizedHGFunCoeff_one_two]
  push_cast [← Gamma_ofReal]
  rw [div_eq_mul_inv, mul_comm]

/-- At real parameters and real argument, `₁F̄₂(1; b₁, b₂; z)` has vanishing imaginary part. -/
theorem regularizedHGFun_one_two_ofReal_im (b₁ b₂ z : ℝ) :
    (regularizedHGFun {1} {(b₁ : ℂ), (b₂ : ℂ)} z).im = 0 := by
  refine (hasSum_im (hasSum_ofReal_regularizedHGFun_one_two b₁ b₂ z)).unique ?_
  simpa only [ofReal_im] using hasSum_zero

/-- Real power-series expansion of `₁F̄₂(1; b₁, b₂; z)`:
`∑_{n=0}^∞ z^n / (Γ(b₁ + n) Γ(b₂ + n)) = Re ₁F̄₂(1; b₁, b₂; z)`. -/
theorem hasSum_regularizedHGFun_one_two_ofReal_re (b₁ b₂ z : ℝ) :
    HasSum (fun n : ℕ ↦ z ^ n / (Real.Gamma (b₁ + n) * Real.Gamma (b₂ + n)))
      (regularizedHGFun {1} {(b₁ : ℂ), (b₂ : ℂ)} z).re := by
  simpa only [ofReal_re] using hasSum_re (hasSum_ofReal_regularizedHGFun_one_two b₁ b₂ z)

private lemma hasSum_ofReal_regularizedHGFun_two_two {a : ℝ} (ha : 0 < a) (b₁ b₂ z : ℝ) :
    HasSum (fun n : ℕ ↦
        ((Real.Gamma (a + n) / (Real.Gamma a * Real.Gamma (b₁ + n) * Real.Gamma (b₂ + n)) *
          z ^ n : ℝ) : ℂ))
      (regularizedHGFun {1, (a : ℂ)} {(b₁ : ℂ), (b₂ : ℂ)} z) := by
  have ha_ne : ∀ k : ℕ, (a : ℂ) ≠ -k := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [ofReal_re, neg_re, natCast_re] at hre
    linarith [k.cast_nonneg (α := ℝ)]
  refine (hasSum_regularizedHGFun (a := {1, (a : ℂ)}) (b := {(b₁ : ℂ), (b₂ : ℂ)}) (by simp)
    (z : ℂ)).congr_fun fun n ↦ ?_
  rw [regularizedHGFunCoeff_two_two ha_ne]
  push_cast [← Gamma_ofReal]; rfl

/-- At positive real `a` and real `b₁, b₂, z`, `₂F̄₂(1, a; b₁, b₂; z)` has vanishing imaginary part.
-/
theorem regularizedHGFun_two_two_ofReal_im {a : ℝ} (ha : 0 < a) (b₁ b₂ z : ℝ) :
    (regularizedHGFun {1, (a : ℂ)} {(b₁ : ℂ), (b₂ : ℂ)} z).im = 0 := by
  refine (hasSum_im (hasSum_ofReal_regularizedHGFun_two_two ha b₁ b₂ z)).unique ?_
  simpa only [ofReal_im] using hasSum_zero

/-- Real power-series expansion of `Γ(a) ₂F̄₂(1, a; b₁, b₂; z)` for `0 < a`:
`∑_{n=0}^∞ (Γ(a + n) / (Γ(b₁ + n) Γ(b₂ + n))) z^n = Γ(a) * Re ₂F̄₂(1, a; b₁, b₂; z)`. -/
theorem hasSum_regularizedHGFun_two_two_ofReal_re {a : ℝ} (ha : 0 < a) (b₁ b₂ z : ℝ) :
    HasSum (fun n : ℕ ↦ Real.Gamma (a + n) / (Real.Gamma (b₁ + n) * Real.Gamma (b₂ + n)) * z ^ n)
      (Real.Gamma a * (regularizedHGFun {1, (a : ℂ)} {(b₁ : ℂ), (b₂ : ℂ)} z).re) := by
  have hre : HasSum (fun n : ℕ ↦
      Real.Gamma (a + n) / (Real.Gamma a * Real.Gamma (b₁ + n) * Real.Gamma (b₂ + n)) * z ^ n)
      (regularizedHGFun {1, (a : ℂ)} {(b₁ : ℂ), (b₂ : ℂ)} z).re := by
    simpa only [ofReal_re] using hasSum_re (hasSum_ofReal_regularizedHGFun_two_two ha b₁ b₂ z)
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  refine (hre.mul_left (Real.Gamma a)).congr_fun fun n ↦ ?_
  symm
  calc Real.Gamma a *
        (Real.Gamma (a + n) / (Real.Gamma a * Real.Gamma (b₁ + n) * Real.Gamma (b₂ + n)) * z ^ n)
      = (Real.Gamma a * (Real.Gamma a)⁻¹) *
        (Real.Gamma (a + n) / (Real.Gamma (b₁ + n) * Real.Gamma (b₂ + n)) * z ^ n) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ = Real.Gamma (a + n) / (Real.Gamma (b₁ + n) * Real.Gamma (b₂ + n)) * z ^ n := by
        rw [mul_inv_cancel₀ hGa, one_mul]

/-- **Complex `I_α`–`J_α` rotation identity**: for every `α : ℝ` and `0 < x`,
`(Real.besselI α x : ℂ) = I^(-α) * Complex.besselJ α (I * x)`. -/
theorem ofReal_besselI_eq_cpow_neg_mul_besselJ {α x : ℝ} (hx : 0 < x) :
    (Real.besselI α x : ℂ) = I ^ (-(α : ℂ)) * besselJ (α : ℂ) (I * x) := by
  have hx2 : 0 < x / 2 := half_pos hx
  have hF_im := regularizedHGFun_zero_singleton_ofReal_im (α + 1) ((x / 2) ^ 2)
  have harg : -((I * (x : ℂ)) / 2) ^ 2 = (((x / 2) ^ 2 : ℝ) : ℂ) := by
    rw [div_pow, mul_pow, I_sq]; push_cast; ring
  have hcpow : ((I * (x : ℂ)) / 2) ^ (α : ℂ) = I ^ (α : ℂ) * (((x / 2) ^ α : ℝ) : ℂ) := by
    rw [show (I * (x : ℂ)) / 2 = (((x / 2 : ℝ) : ℂ) * I) by push_cast; ring,
      TauCeti.ofReal_mul_cpow hx2.le, ofReal_cpow hx2.le, mul_comm]
  have hI_cancel : I ^ (-(α : ℂ)) * I ^ (α : ℂ) = 1 := by
    rw [← cpow_add _ _ I_ne_zero, neg_add_cancel, cpow_zero]
  rw [besselJ_def]; dsimp only
  rw [harg, hcpow, ← mul_assoc, ← mul_assoc, hI_cancel, one_mul,
    Real.besselI_eq_rpow_mul, ofReal_mul]
  push_cast at hF_im ⊢
  congr 1; exact Complex.ext rfl hF_im.symm

end Complex

end
