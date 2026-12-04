module

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import PaperLib.Optimization.ChanceConstrained.Basic
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Piecewise
import TauCeti.Probability.Moments.Basic

/-!
# Nemirovski–Shapiro Generating-Function Safe Convex Approximations for Ambiguous Chance Constraints

Theory of generating-function-based safe convex approximations of
individual and ambiguous chance constraints (Nemirovski–Shapiro 2007):

1. **Step indicator and Nemirovski–Shapiro generating functions**: `ChanceConstrained.posStep`,
   `ChanceConstrained.IsGeneratingFunction` (with `_def`, `_iff`, projections), basic calculus of
   generating functions (nonnegativity, monotonicity, convexity, `1 ≤ γ 0`, `atBot` limit `0`),
   linear lower-bound extraction `exists_pos_linear_lower_bound` on `[0, ∞)`, and convexity of the
   real perspective `TauCeti.realPerspective γ` on `ℝ × (0, ∞)`.
2. **Concrete generating functions**: piecewise linear hinge `ChanceConstrained.pwlGenFun`,
   exponential `Real.exp`, and higher-order piecewise power `ChanceConstrained.piecewisePowGenFun`
   (`n ≥ 1`, specializing to piecewise quadratic for `n = 2`), all verified to satisfy
   `IsGeneratingFunction` (via `TauCeti.convexOn_univ_of_convexOn_Iic_Ici`).
3. **Measure-theoretic and distributionally robust safe approximations**: pointwise domination
   `posStep ≤ γ`, scaled expectation bound `α > 0`, unscaled and scaled infimum safe
   approximation theorems (`measureReal_pos_le_of_integral_gen_le`,
   `measureReal_pos_le_of_sInf_scaled_le`, and DRJCC versions on `ChanceConstrained.IsDRJCCFeasible`
   with `m = 1`).
4. **Moment-based upper-envelope inequalities**: first-moment linear envelope on
   `m_j^L ≤ E[ζ_j] ≤ m_j^U` (`integral_sub_weighted_le`, `integral_sub_weighted_le_of_nonneg`),
   piecewise-linear integral safe bound (`measureReal_pos_le_of_integral_pwl_le`), true MGF and
   log-MGF Bernstein/Chernoff bounds using `ProbabilityTheory.mgf` and `iIndepFun`
   (`measureReal_pos_le_of_mgf_bound`, `measureReal_pos_le_of_log_mgf_bound`), and second-moment
   mean-variance bounds via `TauCeti.Probability.variance_weighted_coordinate_sum`
   (`integral_sq_sub_weighted_eq`, `integral_sq_weighted_sub_le`,
   `measureReal_pos_le_of_mean_variance_bounds`).
5. **Nontrivial positive and negative witnesses**: verification on nondegenerate binary and
   independent coordinate laws, plus scaled-infimum separation witnesses.

## Main declarations

- `ChanceConstrained.posStep`, `ChanceConstrained.IsGeneratingFunction`,
  `ChanceConstrained.IsGeneratingFunction.posStep_le`,
  `ChanceConstrained.IsGeneratingFunction.posStep_le_inv_mul`,
  `ChanceConstrained.IsGeneratingFunction.continuous`,
  `ChanceConstrained.IsGeneratingFunction.exists_pos_linear_lower_bound`,
  `ChanceConstrained.IsGeneratingFunction.convexOn_realPerspective`.
- `ChanceConstrained.pwlGenFun`, `ChanceConstrained.isGeneratingFunction_pwlGenFun`,
  `ChanceConstrained.isGeneratingFunction_exp`, `ChanceConstrained.piecewisePowGenFun`,
  `ChanceConstrained.isGeneratingFunction_piecewisePowGenFun`.
- `ChanceConstrained.integral_posStep_eq_measureReal`,
  `ChanceConstrained.measureReal_pos_le_of_integral_gen_le`,
  `ChanceConstrained.measureReal_pos_le_of_scaled_integral_le`,
  `ChanceConstrained.measureReal_pos_le_of_sInf_scaled_le`,
  `ChanceConstrained.isDRJCCFeasible_of_forall_measureReal_pos_le`,
  `ChanceConstrained.isDRJCCFeasible_of_forall_integral_gen_le`,
  `ChanceConstrained.isDRJCCFeasible_of_forall_sInf_scaled_le`,
  `ChanceConstrained.convex_generatingApproxSet`.
- `ChanceConstrained.integral_sub_weighted_le`,
  `ChanceConstrained.integral_sub_weighted_le_of_nonneg`,
  `ChanceConstrained.measureReal_pos_le_of_integral_pwl_le`,
  `ChanceConstrained.measureReal_pos_le_of_mgf_bound`,
  `ChanceConstrained.measureReal_pos_le_of_log_mgf_bound`,
  `ChanceConstrained.integral_sq_sub_weighted_eq`,
  `ChanceConstrained.integral_sq_weighted_sub_le`,
  `ChanceConstrained.measureReal_pos_le_of_mean_variance_bounds`.
- `ChanceConstrained.exists_isGeneratingFunction_witnesses`,
  `ChanceConstrained.exists_sInf_scaled_separation_witness`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators ENNReal

namespace ChanceConstrained

/-! ### 1. Positive-step indicator and Nemirovski–Shapiro generating functions -/

section GeneratingDefs

/-- Characteristic positive-step indicator $\chi(t) = \mathbf{1}_{(0, \infty)}(t)$:
`1` for `0 < t` and `0` for `t ≤ 0`. -/
noncomputable def posStep (t : ℝ) : ℝ := if 0 < t then 1 else 0

/-- Definitional unfolding of `ChanceConstrained.posStep`. -/
theorem posStep_def (t : ℝ) : posStep t = if 0 < t then 1 else 0 := rfl

@[simp, grind =]
theorem posStep_of_pos {t : ℝ} (ht : 0 < t) : posStep t = 1 := ite_eq_left ht

@[simp, grind =]
theorem posStep_of_nonpos {t : ℝ} (ht : t ≤ 0) : posStep t = 0 := ite_eq_right (not_lt.mpr ht)

@[grind =]
theorem posStep_zero : posStep 0 = 0 := posStep_of_nonpos le_rfl

/-- `posStep` is invariant under positive rescaling `α > 0`. -/
theorem posStep_inv_smul {α t : ℝ} (hα : 0 < α) : posStep (α⁻¹ * t) = posStep t := by
  by_cases ht : 0 < t
  · simp [posStep_of_pos ht, posStep_of_pos (mul_pos (inv_pos.mpr hα) ht)]
  · push Not at ht
    simp [posStep_of_nonpos ht,
      posStep_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hα).le ht)]

/-- `posStep` matches the set indicator of `Set.Ioi 0`. -/
theorem posStep_eq_indicator (t : ℝ) : posStep t = (Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) t := by
  by_cases ht : 0 < t <;> simp [posStep_def, ht]

/-- `posStep` is measurable on `ℝ`. -/
theorem measurable_posStep : Measurable posStep := by
  have : posStep = (Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) := funext posStep_eq_indicator
  rw [this]
  exact measurable_const.indicator measurableSet_Ioi

/-- `posStep` is everywhere nonnegative. -/
theorem posStep_nonneg (t : ℝ) : 0 ≤ posStep t := by
  by_cases ht : 0 < t
  · simp [ht]
  · simp [not_lt.mp ht]

/-- `posStep` is bounded above by `1`. -/
theorem posStep_le_one (t : ℝ) : posStep t ≤ 1 := by
  by_cases ht : 0 < t
  · simp [ht]
  · simp [not_lt.mp ht]

/-- A real function `γ : ℝ → ℝ` is a *Nemirovski–Shapiro generating function* if it is
everywhere nonnegative, nondecreasing, convex on `ℝ`, satisfies `1 ≤ γ 0`, and tends to `0`
as `t → -∞`. -/
structure IsGeneratingFunction (γ : ℝ → ℝ) : Prop where
  /-- Generating functions are everywhere nonnegative. -/
  nonneg : ∀ t, 0 ≤ γ t
  /-- Generating functions are nondecreasing. -/
  mono : Monotone γ
  /-- Generating functions are convex on `ℝ`. -/
  convex : ConvexOn ℝ Set.univ γ
  /-- Generating functions satisfy `1 ≤ γ 0`. -/
  one_le_zero : 1 ≤ γ 0
  /-- Generating functions tend to `0` as `t → -∞`. -/
  tendsto_atBot : Tendsto γ atBot (𝓝 0)

/-- Definitional unfolding of `ChanceConstrained.IsGeneratingFunction`. -/
theorem isGeneratingFunction_def (γ : ℝ → ℝ) :
    IsGeneratingFunction γ ↔
      (∀ t, 0 ≤ γ t) ∧ Monotone γ ∧ ConvexOn ℝ Set.univ γ ∧
        1 ≤ γ 0 ∧ Tendsto γ atBot (𝓝 0) :=
  ⟨fun h ↦ ⟨h.nonneg, h.mono, h.convex, h.one_le_zero, h.tendsto_atBot⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

@[simp, grind =]
theorem isGeneratingFunction_iff {γ : ℝ → ℝ} :
    IsGeneratingFunction γ ↔
      (∀ t, 0 ≤ γ t) ∧ Monotone γ ∧ ConvexOn ℝ Set.univ γ ∧
        1 ≤ γ 0 ∧ Tendsto γ atBot (𝓝 0) :=
  isGeneratingFunction_def γ

namespace IsGeneratingFunction

variable {γ : ℝ → ℝ}

/-- Every generating function dominates `posStep` pointwise on `ℝ`. -/
theorem posStep_le (hγ : IsGeneratingFunction γ) (t : ℝ) : posStep t ≤ γ t := by
  by_cases ht : 0 < t
  · rw [posStep_of_pos ht]
    exact hγ.one_le_zero.trans (hγ.mono ht.le)
  · push Not at ht
    rw [posStep_of_nonpos ht]
    exact hγ.nonneg t

/-- Positive rescaling preserves pointwise domination: `posStep t ≤ γ (α⁻¹ * t)` for `α > 0`. -/
theorem posStep_le_inv_mul (hγ : IsGeneratingFunction γ) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    posStep t ≤ γ (α⁻¹ * t) := by
  rw [← posStep_inv_smul hα]
  exact hγ.posStep_le (α⁻¹ * t)

/-- Every convex generating function `γ` is continuous on `ℝ`. -/
theorem continuous (hγ : IsGeneratingFunction γ) : Continuous γ :=
  continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hγ.convex)

/-- A generating function has a positive linear lower bound on `[0, ∞)`:
there exists `c > 0` such that `1 + c * s ≤ γ s` for all `0 ≤ s`. -/
theorem exists_pos_linear_lower_bound (hγ : IsGeneratingFunction γ) :
    ∃ c > 0, ∀ s : ℝ, 0 ≤ s → 1 + c * s ≤ γ s := by
  have hev := (tendsto_order.mp hγ.tendsto_atBot).2 (1 / 2) (by norm_num)
  rw [Filter.eventually_atBot] at hev
  obtain ⟨N, hN⟩ := hev
  let t₀ : ℝ := min (-1) (N - 1)
  have ht₀_neg : t₀ < 0 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht₀_lt_half : γ t₀ < 1 / 2 := hN t₀ (le_trans (min_le_right _ _) (by linarith))
  let c : ℝ := (γ 0 - γ t₀) / (0 - t₀)
  have hc_pos : 0 < c := div_pos (by linarith [hγ.one_le_zero, ht₀_lt_half]) (sub_pos.mpr ht₀_neg)
  refine ⟨c, hc_pos, fun s hs ↦ ?_⟩
  rcases hs.eq_or_lt with rfl | hs_pos
  · simpa using hγ.one_le_zero
  · have hslope := hγ.convex.slope_mono_adjacent (Set.mem_univ t₀) (Set.mem_univ s) ht₀_neg hs_pos
    have hmul : c * s ≤ γ s - γ 0 := by
      have hs0 : 0 < s - 0 := by linarith
      simpa [c] using (le_div_iff₀ hs0).mp hslope
    linarith [hγ.one_le_zero]

/-- Perspective of a generating function `(z, α) ↦ α * γ (α⁻¹ * z)` is convex on the open
upper half-space `ℝ × (0, ∞)`. -/
theorem convexOn_realPerspective (hγ : IsGeneratingFunction γ) :
    ConvexOn ℝ {p : ℝ × ℝ | 0 < p.2} (TauCeti.realPerspective γ) := by
  simpa using TauCeti.convexOn_realPerspective hγ.convex

end IsGeneratingFunction

end GeneratingDefs

/-! ### 2. Concrete families of generating functions -/

section ConcreteGenerating

/-- Piecewise-linear (Markov) generating function `γ(t) = max 0 (1 + t)`. -/
def pwlGenFun (t : ℝ) : ℝ := max 0 (1 + t)

/-- Definitional unfolding of `ChanceConstrained.pwlGenFun`. -/
theorem pwlGenFun_def (t : ℝ) : pwlGenFun t = max 0 (1 + t) := rfl

@[simp, grind =]
theorem pwlGenFun_of_le {t : ℝ} (ht : t ≤ -1) : pwlGenFun t = 0 :=
  max_eq_left (by linarith)

@[simp, grind =]
theorem pwlGenFun_of_ge {t : ℝ} (ht : -1 ≤ t) : pwlGenFun t = 1 + t :=
  max_eq_right (by linarith)

/-- `ChanceConstrained.pwlGenFun` is measurable on `ℝ`. -/
theorem measurable_pwlGenFun : Measurable pwlGenFun :=
  (continuous_const.max (continuous_const.add continuous_id)).measurable

/-- `pwlGenFun` is a Nemirovski–Shapiro generating function. -/
theorem isGeneratingFunction_pwlGenFun : IsGeneratingFunction pwlGenFun := by
  refine ⟨fun t ↦ le_max_left _ _, fun a b hab ↦ max_le_max le_rfl (by linarith), ?_,
    by simp [pwlGenFun], ?_⟩
  · have h0 : ConvexOn ℝ Set.univ (fun _ : ℝ ↦ (0 : ℝ)) := convexOn_const 0 convex_univ
    have h1 : ConvexOn ℝ Set.univ (fun t : ℝ ↦ 1 + t) :=
      (convexOn_const 1 convex_univ).add (convexOn_id convex_univ)
    exact (h0.sup h1).congr fun t _ ↦ rfl
  · refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with t ht
    exact (pwlGenFun_of_le ht).symm

/-- Exponential function `Real.exp` is a Nemirovski–Shapiro generating function. -/
theorem isGeneratingFunction_exp : IsGeneratingFunction Real.exp := by
  refine ⟨fun t ↦ (Real.exp_pos t).le, fun _ _ hab ↦ Real.exp_le_exp.mpr hab, convexOn_exp,
    by simp, Real.tendsto_exp_atBot⟩

/-- Degree-`n` piecewise-power generating function `γ_n(t) = if t ≤ -1 then 0 else (1 + t)^n`. -/
noncomputable def piecewisePowGenFun (n : ℕ) (t : ℝ) : ℝ := if t ≤ -1 then 0 else (1 + t) ^ n

/-- Definitional unfolding of `ChanceConstrained.piecewisePowGenFun`. -/
theorem piecewisePowGenFun_def (n : ℕ) (t : ℝ) :
    piecewisePowGenFun n t = if t ≤ -1 then 0 else (1 + t) ^ n := rfl

@[simp, grind =]
theorem piecewisePowGenFun_of_le (n : ℕ) {t : ℝ} (ht : t ≤ -1) : piecewisePowGenFun n t = 0 :=
  ite_eq_left ht

@[simp, grind =]
theorem piecewisePowGenFun_of_gt (n : ℕ) {t : ℝ} (ht : -1 < t) :
    piecewisePowGenFun n t = (1 + t) ^ n :=
  ite_eq_right (not_le.mpr ht)

/-- For `1 ≤ n` and `-1 ≤ t`, `piecewisePowGenFun n t = (1 + t) ^ n`. -/
theorem piecewisePowGenFun_of_ge {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : -1 ≤ t) :
    piecewisePowGenFun n t = (1 + t) ^ n := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
    simp [hn0]
  · exact piecewisePowGenFun_of_gt n hlt

/-- For `1 ≤ n`, `piecewisePowGenFun n t = (pwlGenFun t) ^ n`. -/
theorem piecewisePowGenFun_eq_pow_pwl {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    piecewisePowGenFun n t = (pwlGenFun t) ^ n := by
  rcases le_or_gt t (-1) with ht | ht
  · have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
    simp [ht, hn0]
  · simp [ht.le, ht]

/-- `piecewisePowGenFun 1` coincides with `pwlGenFun`. -/
theorem piecewisePowGenFun_one (t : ℝ) : piecewisePowGenFun 1 t = pwlGenFun t := by
  simpa using piecewisePowGenFun_eq_pow_pwl le_rfl t

/-- Factored representation `piecewisePowGenFun 2 t = (1 + t) * pwlGenFun t`. -/
theorem piecewisePowGenFun_two_eq_mul_pwl (t : ℝ) :
    piecewisePowGenFun 2 t = (1 + t) * pwlGenFun t := by
  rw [piecewisePowGenFun_eq_pow_pwl (by norm_num)]
  rcases le_or_gt t (-1) with ht | ht
  · simp [ht]
  · simp [ht.le]; ring

/-- On `[−1, ∞)` (resp. `(−∞, −1]`), `piecewisePowGenFun n t ≤ (1 + t) ^ n` (resp. vanishes). -/
theorem piecewisePowGenFun_le_pow_add {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    piecewisePowGenFun n t ≤ (1 + t) ^ n ∨ piecewisePowGenFun n t = 0 := by
  rcases le_or_gt t (-1) with ht | ht
  · exact Or.inr (piecewisePowGenFun_of_le n ht)
  · have := hn
    exact Or.inl (piecewisePowGenFun_of_gt n ht).le

/-- `ChanceConstrained.piecewisePowGenFun n` is measurable on `ℝ`. -/
theorem measurable_piecewisePowGenFun (n : ℕ) : Measurable (piecewisePowGenFun n) :=
  Measurable.ite measurableSet_Iic measurable_const
    ((measurable_const.add measurable_id).pow_const n)

/-- For every `n ≥ 1`, `piecewisePowGenFun n` is a Nemirovski–Shapiro generating function. -/
theorem isGeneratingFunction_piecewisePowGenFun {n : ℕ} (hn : 1 ≤ n) :
    IsGeneratingFunction (piecewisePowGenFun n) := by
  have hnonneg : ∀ t, 0 ≤ piecewisePowGenFun n t := fun t ↦ by
    rw [piecewisePowGenFun_eq_pow_pwl hn]
    exact pow_nonneg (le_max_left _ _) n
  have hmono : Monotone (piecewisePowGenFun n) := fun a b hab ↦ by
    rw [piecewisePowGenFun_eq_pow_pwl hn, piecewisePowGenFun_eq_pow_pwl hn]
    exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by linarith)) n
  have hconv_left : ConvexOn ℝ (Set.Iic (-1 : ℝ)) (piecewisePowGenFun n) :=
    (convexOn_const (0 : ℝ) (convex_Iic (-1 : ℝ))).congr fun t ht ↦
      (piecewisePowGenFun_of_le n ht).symm
  have hconv_right : ConvexOn ℝ (Set.Ici (-1 : ℝ)) (piecewisePowGenFun n) := by
    have hpow : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ n) := convexOn_pow n
    refine ⟨convex_Ici (-1 : ℝ), fun x hx y hy a b ha hb hab ↦ ?_⟩
    rw [piecewisePowGenFun_of_ge hn hx, piecewisePowGenFun_of_ge hn hy,
      piecewisePowGenFun_of_ge hn (convex_Ici (-1 : ℝ) hx hy ha hb hab)]
    have h1x : 0 ≤ 1 + x := by linarith [Set.mem_Ici.mp hx]
    have h1y : 0 ≤ 1 + y := by linarith [Set.mem_Ici.mp hy]
    have hcomb := hpow.2 h1x h1y ha hb hab
    simp only [smul_eq_mul] at hcomb ⊢
    have harg : 1 + (a * x + b * y) = a * (1 + x) + b * (1 + y) := by
      linear_combination -hab
    rwa [harg]
  have hleft_deriv : HasDerivWithinAt (piecewisePowGenFun n) 0 (Set.Iic (-1 : ℝ)) (-1 : ℝ) := by
    refine (hasDerivWithinAt_const (-1 : ℝ) (Set.Iic (-1 : ℝ)) (0 : ℝ)).congr
      (fun t ht ↦ piecewisePowGenFun_of_le n ht) (piecewisePowGenFun_of_le n le_rfl)
  have hright_deriv : HasDerivWithinAt (piecewisePowGenFun n)
      (if n = 1 then 1 else 0) (Set.Ici (-1 : ℝ)) (-1 : ℝ) := by
    have hpoly : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ n)
        ((n : ℝ) * (1 + (-1 : ℝ)) ^ (n - 1) * 1) (-1 : ℝ) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 (-1 : ℝ) := by
        simpa using (hasDerivAt_id (-1 : ℝ)).const_add 1
      exact h1.pow n
    have heq_val : (n : ℝ) * (1 + (-1 : ℝ)) ^ (n - 1) * 1 = if n = 1 then 1 else 0 := by
      rcases eq_or_lt_of_le hn with rfl | hn1
      · simp
      · have hn1_ne : n - 1 ≠ 0 := by omega
        simp [hn1.ne', zero_pow hn1_ne]
    rw [heq_val] at hpoly
    exact hpoly.hasDerivWithinAt.congr (fun t ht ↦ piecewisePowGenFun_of_ge hn ht)
      (piecewisePowGenFun_of_ge hn le_rfl)
  have hm_le : (0 : ℝ) ≤ if n = 1 then 1 else 0 := by split_ifs <;> norm_num
  have hconv : ConvexOn ℝ Set.univ (piecewisePowGenFun n) :=
    TauCeti.convexOn_univ_of_convexOn_Iic_Ici hconv_left hconv_right hleft_deriv hright_deriv hm_le
  have hzero : 1 ≤ piecewisePowGenFun n 0 := by
    rw [piecewisePowGenFun_of_gt n (by norm_num)]
    norm_num
  have htend : Tendsto (piecewisePowGenFun n) atBot (𝓝 0) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with t ht
    exact (piecewisePowGenFun_of_le n ht).symm
  exact ⟨hnonneg, hmono, hconv, hzero, htend⟩

end ConcreteGenerating

/-! ### 3. Measure-theoretic and distributionally robust safe approximations -/

section SafeApproximations

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_posStep_comp {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Ω → ℝ} (hZm : AEMeasurable Z P) :
    Integrable (fun ω ↦ posStep (Z ω)) P := by
  refine Integrable.of_mem_Icc 0 1 (measurable_posStep.comp_aemeasurable hZm) ?_
  exact ae_of_all P fun ω ↦ ⟨posStep_nonneg (Z ω), posStep_le_one (Z ω)⟩

private lemma integral_posStep_comp_eq_measureReal {P : Measure Ω}
    {Z : Ω → ℝ} (hZm : AEMeasurable Z P) :
    ∫ ω, posStep (Z ω) ∂P = P.real {ω | 0 < Z ω} := by
  let Z' : Ω → ℝ := hZm.mk Z
  have hZZ' : Z =ᵐ[P] Z' := hZm.ae_eq_mk
  have hZ'm : Measurable Z' := hZm.measurable_mk
  have hmeas' : MeasurableSet {ω | 0 < Z' ω} := measurableSet_lt measurable_const hZ'm
  have hae_set : {ω | 0 < Z ω} =ᵐ[P] {ω | 0 < Z' ω} := by
    filter_upwards [hZZ'] with ω hω
    simp only [hω]
  have hae_fun : (fun ω ↦ posStep (Z ω)) =ᵐ[P] ({ω | 0 < Z' ω}.indicator (1 : Ω → ℝ)) := by
    filter_upwards [hZZ'] with ω hω
    rw [hω, posStep_eq_indicator]
    by_cases h : 0 < Z' ω <;> simp [h]
  calc
    ∫ ω, posStep (Z ω) ∂P = ∫ ω, ({ω | 0 < Z' ω}.indicator (1 : Ω → ℝ)) ω ∂P :=
      integral_congr_ae hae_fun
    _ = P.real {ω | 0 < Z' ω} := integral_indicator_one hmeas'
    _ = P.real {ω | 0 < Z ω} := by
      simp only [measureReal_def]
      rw [measure_congr hae_set]

/-- Expectation of `posStep (Z ω)` equals `P.real {ω | 0 < Z ω}` when `Z` is `AEMeasurable`. -/
theorem integral_posStep_eq_measureReal {P : Measure Ω}
    {Z : Ω → ℝ} (hZm : AEMeasurable Z P) :
    ∫ ω, posStep (Z ω) ∂P = P.real {ω | 0 < Z ω} :=
  integral_posStep_comp_eq_measureReal hZm

/-- Unscaled safe approximation: if `γ` is a generating function, `P` is a finite measure,
`Z` is `AEMeasurable`, `γ ∘ Z` is integrable, and `∫ γ (Z ω) ∂P ≤ ε`, then
`P.real {ω | 0 < Z ω} ≤ ε`. -/
theorem measureReal_pos_le_of_integral_gen_le {γ : ℝ → ℝ} (hγ : IsGeneratingFunction γ)
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → ℝ} (hZm : AEMeasurable Z P)
    (hZint : Integrable (fun ω ↦ γ (Z ω)) P) {ε : ℝ}
    (hle : ∫ ω, γ (Z ω) ∂P ≤ ε) :
    P.real {ω | 0 < Z ω} ≤ ε := by
  calc
    P.real {ω | 0 < Z ω} = ∫ ω, posStep (Z ω) ∂P :=
      (integral_posStep_comp_eq_measureReal hZm).symm
    _ ≤ ∫ ω, γ (Z ω) ∂P :=
      integral_mono (integrable_posStep_comp hZm) hZint (fun ω ↦ hγ.posStep_le (Z ω))
    _ ≤ ε := hle

/-- Single-scale safe approximation: for any `α > 0`, if `α * ∫ γ (α⁻¹ * Z ω) ∂P - α * ε ≤ 0`
(equivalently `∫ γ (α⁻¹ * Z ω) ∂P ≤ ε`), then `P.real {ω | 0 < Z ω} ≤ ε`. -/
theorem measureReal_pos_le_of_scaled_integral_le {γ : ℝ → ℝ} (hγ : IsGeneratingFunction γ)
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → ℝ} (hZm : AEMeasurable Z P)
    {α ε : ℝ} (hα : 0 < α) (hZint : Integrable (fun ω ↦ γ (α⁻¹ * Z ω)) P)
    (hle : α * ∫ ω, γ (α⁻¹ * Z ω) ∂P - α * ε ≤ 0) :
    P.real {ω | 0 < Z ω} ≤ ε := by
  have h1 : α * ∫ ω, γ (α⁻¹ * Z ω) ∂P ≤ α * ε := sub_nonpos.mp hle
  have h2 : ∫ ω, γ (α⁻¹ * Z ω) ∂P ≤ ε := le_of_mul_le_mul_left h1 hα
  have hle' : P.real {ω | 0 < α⁻¹ * Z ω} ≤ ε :=
    measureReal_pos_le_of_integral_gen_le hγ (hZm.const_mul α⁻¹) hZint h2
  have heq : {ω | 0 < α⁻¹ * Z ω} = {ω | 0 < Z ω} := by
    ext ω
    simp [mul_pos_iff_of_pos_left (inv_pos.mpr hα)]
  rwa [heq] at hle'

/-- Scaled infimum safe approximation (Nemirovski–Shapiro eq. (10)):
if `γ` is a generating function, `P` is a finite measure, `Z` is `AEMeasurable`, `γ(α⁻¹ * Z)` is
integrable for all `α > 0`, `0 ≤ ε`, and `ψPlus α ≥ ∫ ω, γ (α⁻¹ * Z ω) ∂P` for all `α > 0`, then
`sInf {r | ∃ α > 0, r = α * ψPlus α - α * ε} ≤ 0` implies `P.real {ω | 0 < Z ω} ≤ ε`.

Proof by contrapositive using `IsGeneratingFunction.exists_pos_linear_lower_bound`: if
`ε < P.real {ω | 0 < Z ω}`, then `1 + c * s ≤ γ s` on `[0, ∞)` produces a uniform positive
lower bound `c * δ ≤ α * ψPlus α - α * ε` across all `α > 0`, where
`δ = ∫ ω, min (max (Z ω) 0) 1 ∂P > 0`, yielding a strictly positive `sInf` (`≥ c * δ > 0`) and
automatically guaranteeing `BddBelow`. -/
theorem measureReal_pos_le_of_sInf_scaled_le {γ : ℝ → ℝ} (hγ : IsGeneratingFunction γ)
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → ℝ} (hZm : AEMeasurable Z P)
    (hZint : ∀ α > 0, Integrable (fun ω ↦ γ (α⁻¹ * Z ω)) P)
    {ψPlus : ℝ → ℝ} (hψ : ∀ α > 0, ∫ ω, γ (α⁻¹ * Z ω) ∂P ≤ ψPlus α)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hinf : sInf {r : ℝ | ∃ α > 0, r = α * ψPlus α - α * ε} ≤ 0) :
    P.real {ω | 0 < Z ω} ≤ ε := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc_pos, hc_bound⟩ := hγ.exists_pos_linear_lower_bound
  let W : Ω → ℝ := fun ω ↦ min (max (Z ω) 0) 1
  have hWm : AEStronglyMeasurable W P :=
    ((hZm.max aemeasurable_const).min aemeasurable_const).aestronglyMeasurable
  have hW_int : Integrable W P := by
    refine Integrable.of_mem_Icc 0 1 hWm.aemeasurable ?_
    exact ae_of_all P fun ω ↦ ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hW_nonneg : ∀ ω, 0 ≤ W ω := fun ω ↦ le_min (le_max_right _ _) zero_le_one
  have hW_pos : 0 < ∫ ω, W ω ∂P := by
    rw [integral_pos_iff_support_of_nonneg hW_nonneg hW_int]
    have hsub : {ω | 0 < Z ω} ⊆ Function.support W := fun ω hω ↦ by
      simp only [Function.mem_support, W, ne_eq]
      exact (lt_min (lt_max_of_lt_left hω) zero_lt_one).ne'
    have hP_pos : 0 < P {ω | 0 < Z ω} := by
      have h0 : P.real {ω | 0 < Z ω} ≠ 0 := (hε.trans_lt hlt).ne'
      exact pos_iff_ne_zero.mpr fun hnull ↦ h0 (by simp [measureReal_def, hnull])
    exact hP_pos.trans_le (measure_mono hsub)
  let δ : ℝ := c * ∫ ω, W ω ∂P
  have hδ_pos : 0 < δ := mul_pos hc_pos hW_pos
  have h_lb : ∀ α > 0, δ ≤ α * ψPlus α - α * ε := fun α hα ↦ by
    have hpt : ∀ ω, posStep (Z ω) + c * α⁻¹ * W ω ≤ γ (α⁻¹ * Z ω) := fun ω ↦ by
      by_cases hZ : 0 < Z ω
      · have hpos_arg : 0 ≤ α⁻¹ * W ω := mul_nonneg (inv_pos.mpr hα).le (hW_nonneg ω)
        have hW_le_Z : W ω ≤ Z ω := (min_le_left _ _).trans (max_le le_rfl hZ.le)
        have hmono : α⁻¹ * W ω ≤ α⁻¹ * Z ω := mul_le_mul_of_nonneg_left hW_le_Z (inv_pos.mpr hα).le
        have h1 : 1 + c * (α⁻¹ * W ω) ≤ γ (α⁻¹ * W ω) := hc_bound (α⁻¹ * W ω) hpos_arg
        rw [posStep_of_pos hZ]
        calc
          1 + c * α⁻¹ * W ω = 1 + c * (α⁻¹ * W ω) := by ring
          _ ≤ γ (α⁻¹ * W ω) := h1
          _ ≤ γ (α⁻¹ * Z ω) := hγ.mono hmono
      · push Not at hZ
        have hW0 : W ω = 0 := by simp [W, hZ]
        rw [posStep_of_nonpos hZ, hW0, mul_zero, add_zero]
        exact hγ.nonneg (α⁻¹ * Z ω)
    have hint_lhs : Integrable (fun ω ↦ posStep (Z ω) + c * α⁻¹ * W ω) P :=
      (integrable_posStep_comp hZm).add (hW_int.const_mul _)
    have hint_eq : ∫ ω, (posStep (Z ω) + c * α⁻¹ * W ω) ∂P =
        P.real {ω | 0 < Z ω} + c * α⁻¹ * ∫ ω, W ω ∂P := by
      rw [integral_add (integrable_posStep_comp hZm) (hW_int.const_mul _),
        integral_posStep_comp_eq_measureReal hZm, integral_const_mul]
    have h_int_mono : P.real {ω | 0 < Z ω} + c * α⁻¹ * ∫ ω, W ω ∂P ≤ ψPlus α :=
      hint_eq ▸ (integral_mono hint_lhs (hZint α hα) hpt).trans (hψ α hα)
    have hmul := mul_le_mul_of_nonneg_left h_int_mono hα.le
    have hc_mul : α * (c * α⁻¹ * ∫ ω, W ω ∂P) = δ := by
      dsimp only [δ]
      field_simp [hα.ne']
    have hpos_gap : 0 ≤ α * (P.real {ω | 0 < Z ω} - ε) :=
      mul_nonneg hα.le (sub_nonneg.mpr hlt.le)
    linarith
  have hS_ne : {r : ℝ | ∃ α > 0, r = α * ψPlus α - α * ε}.Nonempty :=
    ⟨1 * ψPlus 1 - 1 * ε, 1, zero_lt_one, rfl⟩
  have hS_ge : δ ≤ sInf {r : ℝ | ∃ α > 0, r = α * ψPlus α - α * ε} := by
    refine le_csInf hS_ne ?_
    rintro r ⟨α, hα, rfl⟩
    exact h_lb α hα
  linarith

/-- Bridge from probability-of-strict-violation `P.real {ζ | Z ζ > 0} ≤ 1 - β` to single-constraint
(`m = 1`) `ChanceConstrained.IsDRJCCFeasible Pset (fun _ x ζ ↦ Z x ζ) (1 - β) x` under probability
measures. -/
theorem isDRJCCFeasible_of_forall_measureReal_pos_le {X Ξ : Type*} [MeasurableSpace Ξ]
    {Pset : Set (Measure Ξ)} (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    {g : X → Ξ → ℝ} (hm : ∀ P ∈ Pset, ∀ x, NullMeasurableSet {ζ | g x ζ ≤ 0} P)
    {β : ℝ} {x : X}
    (hviol : ∀ P ∈ Pset, P.real {ζ | 0 < g x ζ} ≤ 1 - β) :
    IsDRJCCFeasible Pset (fun (_ : Fin 1) x ζ ↦ g x ζ) (1 - β) x := by
  intro P hP
  have := hprob P hP
  have hev : jointSatisfiedEvent (fun (_ : Fin 1) x ζ ↦ g x ζ) x = {ζ | g x ζ ≤ 0} := by
    ext ζ
    simp
  have hcompl : ({ζ | g x ζ ≤ 0})ᶜ = {ζ | 0 < g x ζ} := by
    ext ζ
    simp [not_le]
  rw [isMeasureJCCFeasible_iff, hev]
  have h1 : P.real {ζ | g x ζ ≤ 0} = 1 - P.real {ζ | 0 < g x ζ} := by
    have hc := measureReal_compl₀ (μ := P) (hm P hP x)
    rw [hcompl, probReal_univ] at hc
    linarith
  have h2 := hviol P hP
  linarith

/-- Distributionally robust safe approximation (unscaled) yielding
`ChanceConstrained.IsDRJCCFeasible`. -/
theorem isDRJCCFeasible_of_forall_integral_gen_le {X Ξ : Type*} [MeasurableSpace Ξ]
    {γ : ℝ → ℝ} (hγ : IsGeneratingFunction γ) {Pset : Set (Measure Ξ)}
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    {g : X → Ξ → ℝ} (hgm : ∀ P ∈ Pset, ∀ x, AEMeasurable (fun ζ ↦ g x ζ) P)
    {x : X} (hgint : ∀ P ∈ Pset, Integrable (fun ζ ↦ γ (g x ζ)) P) {β : ℝ}
    (hle : ∀ P ∈ Pset, ∫ ζ, γ (g x ζ) ∂P ≤ 1 - β) :
    IsDRJCCFeasible Pset (fun (_ : Fin 1) x ζ ↦ g x ζ) (1 - β) x := by
  refine isDRJCCFeasible_of_forall_measureReal_pos_le hprob (fun P hP y ↦ ?_) fun P hP ↦ ?_
  · have := hprob P hP
    exact nullMeasurableSet_le (hgm P hP y) aemeasurable_const
  · have := hprob P hP
    exact measureReal_pos_le_of_integral_gen_le hγ (hgm P hP x) (hgint P hP) (hle P hP)

/-- Distributionally robust scaled-infimum safe approximation yielding
`ChanceConstrained.IsDRJCCFeasible`. -/
theorem isDRJCCFeasible_of_forall_sInf_scaled_le {X Ξ : Type*} [MeasurableSpace Ξ]
    {γ : ℝ → ℝ} (hγ : IsGeneratingFunction γ) {Pset : Set (Measure Ξ)}
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    {g : X → Ξ → ℝ} (hgm : ∀ P ∈ Pset, ∀ x, AEMeasurable (fun ζ ↦ g x ζ) P)
    {x : X} (hgint : ∀ P ∈ Pset, ∀ α > 0, Integrable (fun ζ ↦ γ (α⁻¹ * g x ζ)) P)
    {ψPlus : Measure Ξ → ℝ → ℝ}
    (hψ : ∀ P ∈ Pset, ∀ α > 0, ∫ ζ, γ (α⁻¹ * g x ζ) ∂P ≤ ψPlus P α)
    {β : ℝ} (hβ : β ≤ 1)
    (hinf : ∀ P ∈ Pset, sInf {r : ℝ | ∃ α > 0, r = α * ψPlus P α - α * (1 - β)} ≤ 0) :
    IsDRJCCFeasible Pset (fun (_ : Fin 1) x ζ ↦ g x ζ) (1 - β) x := by
  refine isDRJCCFeasible_of_forall_measureReal_pos_le hprob (fun P hP y ↦ ?_) fun P hP ↦ ?_
  · have := hprob P hP
    exact nullMeasurableSet_le (hgm P hP y) aemeasurable_const
  · have := hprob P hP
    exact measureReal_pos_le_of_sInf_scaled_le hγ (hgm P hP x) (hgint P hP) (hψ P hP)
      (sub_nonneg.mpr hβ) (hinf P hP)

/-- Convexity of the generating-function feasible set `{x ∈ Xset | ∀ P ∈ Pset, ∫ γ (g x ζ) ∂P ≤ ε}`
when `Xset` is convex and `x ↦ g x ζ` is convex (or affine) on `Xset`. -/
theorem convex_generatingApproxSet {X Ξ : Type*} [AddCommMonoid X] [Module ℝ X] [MeasurableSpace Ξ]
    {γ : ℝ → ℝ} (hγ : IsGeneratingFunction γ) {Xset : Set X} (hX : Convex ℝ Xset)
    {Pset : Set (Measure Ξ)} (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    {g : X → Ξ → ℝ} (hg : ∀ ζ, ConvexOn ℝ Xset (fun x ↦ g x ζ))
    (hgint : ∀ P ∈ Pset, ∀ x ∈ Xset, Integrable (fun ζ ↦ γ (g x ζ)) P) (ε : ℝ) :
    Convex ℝ {x ∈ Xset | ∀ P ∈ Pset, ∫ ζ, γ (g x ζ) ∂P ≤ ε} := by
  rintro x₁ ⟨hx₁, hP₁⟩ x₂ ⟨hx₂, hP₂⟩ a b ha hb hab
  refine ⟨hX hx₁ hx₂ ha hb hab, fun P hP ↦ ?_⟩
  have := hprob P hP
  have hpt : ∀ ζ, γ (g (a • x₁ + b • x₂) ζ) ≤ a * γ (g x₁ ζ) + b * γ (g x₂ ζ) := fun ζ ↦ by
    have hg_le : g (a • x₁ + b • x₂) ζ ≤ a * g x₁ ζ + b * g x₂ ζ :=
      (hg ζ).2 hx₁ hx₂ ha hb hab
    have hconv : γ (a * g x₁ ζ + b * g x₂ ζ) ≤ a * γ (g x₁ ζ) + b * γ (g x₂ ζ) := by
      simpa [smul_eq_mul] using hγ.convex.2 (Set.mem_univ (g x₁ ζ)) (Set.mem_univ (g x₂ ζ))
        ha hb hab
    exact (hγ.mono hg_le).trans hconv
  have hint_rhs : Integrable (fun ζ ↦ a * γ (g x₁ ζ) + b * γ (g x₂ ζ)) P :=
    ((hgint P hP x₁ hx₁).const_mul a).add ((hgint P hP x₂ hx₂).const_mul b)
  calc
    ∫ ζ, γ (g (a • x₁ + b • x₂) ζ) ∂P
        ≤ ∫ ζ, (a * γ (g x₁ ζ) + b * γ (g x₂ ζ)) ∂P :=
          integral_mono (hgint P hP _ (hX hx₁ hx₂ ha hb hab)) hint_rhs hpt
    _ = a * ∫ ζ, γ (g x₁ ζ) ∂P + b * ∫ ζ, γ (g x₂ ζ) ∂P := by
          rw [integral_add ((hgint P hP x₁ hx₁).const_mul a) ((hgint P hP x₂ hx₂).const_mul b),
            integral_const_mul, integral_const_mul]
    _ ≤ a * ε + b * ε :=
          add_le_add (mul_le_mul_of_nonneg_left (hP₁ P hP) ha)
            (mul_le_mul_of_nonneg_left (hP₂ P hP) hb)
    _ = ε := by rw [← add_mul, hab, one_mul]

end SafeApproximations

/-! ### 4. Moment-based upper envelopes (mean bounds, MGF/Bernstein, mean-variance) -/

section MomentBounds

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- First-moment upper bound for a weighted coordinate sum under mean interval bounds
`mL j ≤ ∫ ζ j ∂P ≤ mU j`, giving an exact sign-aware bound via `min`. -/
theorem integral_sub_weighted_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ι → Ω → ℝ} (hζ : ∀ j, Integrable (ζ j) P)
    {mL mU : ι → ℝ} (hm : ∀ j, mL j ≤ ∫ ω, ζ j ω ∂P ∧ ∫ ω, ζ j ω ∂P ≤ mU j)
    (a : ℝ) (c : ι → ℝ) :
    ∫ ω, (a - ∑ j : ι, c j * ζ j ω) ∂P ≤ a - ∑ j : ι, min (c j * mL j) (c j * mU j) := by
  have hint_sum : Integrable (fun ω ↦ ∑ j : ι, c j * ζ j ω) P :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hζ j).const_mul (c j)
  rw [integral_sub (integrable_const a) hint_sum, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun j _ ↦ (hζ j).const_mul (c j)]
  have hsum : ∑ j : ι, min (c j * mL j) (c j * mU j) ≤ ∑ j : ι, ∫ ω, c j * ζ j ω ∂P := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [integral_const_mul]
    rcases le_or_gt 0 (c j) with hc | hc
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hm j).1 hc)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (hm j).2 hc.le)
  linarith

/-- Specialization of `integral_sub_weighted_le` when `0 ≤ c j` for all `j`. -/
theorem integral_sub_weighted_le_of_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ι → Ω → ℝ} (hζ : ∀ j, Integrable (ζ j) P)
    {mL mU : ι → ℝ} (hm : ∀ j, mL j ≤ ∫ ω, ζ j ω ∂P ∧ ∫ ω, ζ j ω ∂P ≤ mU j)
    (a : ℝ) {c : ι → ℝ} (hc : ∀ j, 0 ≤ c j) :
    ∫ ω, (a - ∑ j : ι, c j * ζ j ω) ∂P ≤ a - ∑ j : ι, c j * mL j := by
  refine (integral_sub_weighted_le hζ hm a c).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ min_eq_left ?_
  exact mul_le_mul_of_nonneg_left ((hm j).1.trans (hm j).2) (hc j)

/-- Safe chance-constraint criterion using the piecewise-linear generator `pwlGenFun` whenever the
integrand `max 0 (1 + a - ∑ c_j ζ_j)` is integrable. -/
theorem measureReal_pos_le_of_integral_pwl_le {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZm : AEMeasurable Z P) (hZint : Integrable (fun ω ↦ pwlGenFun (Z ω)) P)
    {ε : ℝ} (hle : ∫ ω, pwlGenFun (Z ω) ∂P ≤ ε) :
    P.real {ω | 0 < Z ω} ≤ ε :=
  measureReal_pos_le_of_integral_gen_le isGeneratingFunction_pwlGenFun hZm hZint hle

/-- True Chernoff/Bernstein exponential safe approximation for independent perturbations
`ζ : ι → Ω → ℝ`: under `[IsProbabilityMeasure P]` and `iIndepFun ζ P`, if each MGF is integrable
at `-c j`, then `exp a * ∏ j, mgf (ζ j) P (-c j) ≤ ε` implies
`P.real {ω | 0 < a - ∑ j, c j * ζ j ω} ≤ ε`. -/
theorem measureReal_pos_le_of_mgf_bound {P : Measure Ω}
    {ζ : ι → Ω → ℝ} (hindep : iIndepFun ζ P) (hζm : ∀ j, AEMeasurable (ζ j) P)
    (a : ℝ) (c : ι → ℝ)
    (hζexp : ∀ j, Integrable (fun ω ↦ Real.exp ((-c j) * ζ j ω)) P)
    {ε : ℝ} (hbound : Real.exp a * ∏ j : ι, mgf (ζ j) P (-c j) ≤ ε) :
    P.real {ω | 0 < a - ∑ j : ι, c j * ζ j ω} ≤ ε := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Y : ι → Ω → ℝ := fun j ω ↦ (-c j) * ζ j ω
  have hYm : ∀ j, AEMeasurable (Y j) P := fun j ↦ (hζm j).const_mul (-c j)
  have hYind : iIndepFun Y P :=
    hindep.comp (fun j u ↦ (-c j) * u) fun j ↦ measurable_const_mul (-c j)
  have hYexp : ∀ j ∈ Finset.univ, Integrable (fun ω ↦ Real.exp ((1 : ℝ) * Y j ω)) P :=
    fun j _ ↦ by simpa [Y] using hζexp j
  have hint_sum : Integrable (fun ω ↦ Real.exp ((1 : ℝ) * ∑ j : ι, Y j ω)) P :=
    hYind.integrable_exp_mul_sum_of_aemeasurable (fun j _ ↦ hYm j) hYexp
  have hint_shift : Integrable (fun ω ↦ Real.exp (a - ∑ j : ι, c j * ζ j ω)) P := by
    have heq : (fun ω ↦ Real.exp (a - ∑ j : ι, c j * ζ j ω)) =
        fun ω ↦ Real.exp a * Real.exp ((1 : ℝ) * ∑ j : ι, Y j ω) := by
      ext ω
      rw [← Real.exp_add]
      congr 1
      simp only [Y, one_mul, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    rw [heq]
    exact hint_sum.const_mul _
  have hZ_meas : AEMeasurable (fun ω ↦ a - ∑ j : ι, c j * ζ j ω) P :=
    aemeasurable_const.sub
      (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ (hζm j).const_mul (c j))
  refine measureReal_pos_le_of_integral_gen_le isGeneratingFunction_exp hZ_meas hint_shift ?_
  have hmgf_sum : mgf (fun ω ↦ ∑ j : ι, Y j ω) P 1 = ∏ j : ι, mgf (ζ j) P (-c j) := by
    rw [hYind.mgf_sum_of_aemeasurable fun j _ ↦ hYm j]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [mgf, Y]
  have hint_eq : ∫ ω, Real.exp (a - ∑ j : ι, c j * ζ j ω) ∂P =
      Real.exp a * ∏ j : ι, mgf (ζ j) P (-c j) := by
    have heq : (fun ω ↦ Real.exp (a - ∑ j : ι, c j * ζ j ω)) =
        fun ω ↦ Real.exp a * Real.exp ((1 : ℝ) * ∑ j : ι, Y j ω) := by
      ext ω
      rw [← Real.exp_add]
      congr 1
      simp only [Y, one_mul, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    rw [heq, integral_const_mul, ← mgf, hmgf_sum]
  exact hint_eq.trans_le hbound

/-- Log-MGF (cumulant generating function) form of the Bernstein safe approximation for `0 < ε`:
if `a + ∑ j, Real.log (mgf (ζ j) P (-c j)) ≤ Real.log ε` (with each `ζ_j` having integrable
exponential at `-c_j` and independent coordinates), then
`P.real {ω | 0 < a - ∑ j, c j * ζ j ω} ≤ ε`. -/
theorem measureReal_pos_le_of_log_mgf_bound {P : Measure Ω}
    {ζ : ι → Ω → ℝ} (hindep : iIndepFun ζ P) (hζm : ∀ j, AEMeasurable (ζ j) P)
    (a : ℝ) (c : ι → ℝ)
    (hζexp : ∀ j, Integrable (fun ω ↦ Real.exp ((-c j) * ζ j ω)) P)
    {ε : ℝ} (hε : 0 < ε)
    (hlog : a + ∑ j : ι, Real.log (mgf (ζ j) P (-c j)) ≤ Real.log ε) :
    P.real {ω | 0 < a - ∑ j : ι, c j * ζ j ω} ≤ ε := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hmgf_pos : ∀ j, 0 < mgf (ζ j) P (-c j) := fun j ↦ mgf_pos (hζexp j)
  have hexp_le := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hε, Real.exp_add, Real.exp_sum] at hexp_le
  have hprod : ∏ j : ι, Real.exp (Real.log (mgf (ζ j) P (-c j))) =
      ∏ j : ι, mgf (ζ j) P (-c j) :=
    Finset.prod_congr rfl fun j _ ↦ Real.exp_log (hmgf_pos j)
  rw [hprod] at hexp_le
  exact measureReal_pos_le_of_mgf_bound hindep hζm a c hζexp hexp_le

/-- Exact expectation and second-moment decomposition for `Y = ∑ j, c j * ζ j` under independent
(or pairwise independent) square-integrable perturbations:
`∫ ω, (a - ∑ j, c j * ζ j ω) ^ 2 ∂P = ∑ j, c j ^ 2 * Var[ζ j; P] + (a - ∑ j, c j * E[ζ j]) ^ 2`. -/
theorem integral_sq_sub_weighted_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ι → Ω → ℝ} (hζ : ∀ j, MemLp (ζ j) 2 P)
    (hindep : Pairwise fun i j ↦ IndepFun (ζ i) (ζ j) P) (a : ℝ) (c : ι → ℝ) :
    ∫ ω, (a - ∑ j : ι, c j * ζ j ω) ^ 2 ∂P =
      ∑ j : ι, c j ^ 2 * Var[ζ j; P] + (a - ∑ j : ι, c j * ∫ ω, ζ j ω ∂P) ^ 2 := by
  let Y : Ω → ℝ := fun ω ↦ ∑ j : ι, c j * ζ j ω
  have hY_mem : MemLp Y 2 P := by
    have h := memLp_finsetSum' (Finset.univ : Finset ι) fun j _ ↦ (hζ j).const_mul (c j)
    convert h using 1
    ext ω
    simp [Y]
  have hZ_mem : MemLp (fun ω ↦ a - Y ω) 2 P := (memLp_const a).sub hY_mem
  have hY_int : Integrable Y P := hY_mem.integrable one_le_two
  have hvar_Z : Var[fun ω ↦ a - Y ω; P] = Var[Y; P] := by
    have hneg : (fun ω ↦ a - Y ω) = fun ω ↦ (-Y) ω + a := by
      ext ω
      simp [sub_eq_add_neg, add_comm]
    rw [hneg, variance_add_const hY_mem.aestronglyMeasurable.neg a, variance_neg]
  have hvar_eq := ProbabilityTheory.variance_eq_sub hZ_mem
  have hEY : ∫ ω, Y ω ∂P = ∑ j : ι, c j * ∫ ω, ζ j ω ∂P := by
    rw [integral_finsetSum _ fun j _ ↦ ((hζ j).integrable one_le_two).const_mul (c j)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hEZ : ∫ ω, (a - Y ω) ∂P = a - ∑ j : ι, c j * ∫ ω, ζ j ω ∂P := by
    rw [integral_sub (integrable_const a) hY_int, integral_const, probReal_univ, one_smul, hEY]
  have hvar_sum : Var[Y; P] = ∑ j : ι, c j ^ 2 * Var[ζ j; P] :=
    TauCeti.Probability.variance_weighted_coordinate_sum c hζ hindep
  have hsq : Var[fun ω ↦ a - Y ω; P] =
      (∫ ω, (a - Y ω) ^ 2 ∂P) - (∫ ω, (a - Y ω) ∂P) ^ 2 := by
    simpa [Pi.pow_apply] using hvar_eq
  calc
    ∫ ω, (a - ∑ j : ι, c j * ζ j ω) ^ 2 ∂P
        = ∫ ω, (a - Y ω) ^ 2 ∂P := rfl
    _ = Var[fun ω ↦ a - Y ω; P] + (∫ ω, (a - Y ω) ∂P) ^ 2 := by linarith [hsq]
    _ = ∑ j : ι, c j ^ 2 * Var[ζ j; P] + (a - ∑ j : ι, c j * ∫ ω, ζ j ω ∂P) ^ 2 := by
      rw [hvar_Z, hvar_sum, hEZ]

/-- Unconditional quadratic moment bound for `∫ ω, (a - ∑ j, c j * ζ j ω) ^ 2 ∂P` under box
mean bounds `mL j ≤ ∫ ζ j ∂P ≤ mU j` and variance bounds `Var[ζ j; P] ≤ s j ^ 2` (without sign
restrictions on `a`, `c j`, or `mL`/`mU`): since `t ↦ (a - t) ^ 2` is convex on `[L, U]`, its
maximum on `[L, U]` is `max ((a - L)^2) ((a - U)^2)`. -/
theorem integral_sq_weighted_sub_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ι → Ω → ℝ} (hζ : ∀ j, MemLp (ζ j) 2 P)
    (hindep : Pairwise fun i j ↦ IndepFun (ζ i) (ζ j) P)
    {mL mU s : ι → ℝ} (hm : ∀ j, mL j ≤ ∫ ω, ζ j ω ∂P ∧ ∫ ω, ζ j ω ∂P ≤ mU j)
    (hs : ∀ j, Var[ζ j; P] ≤ s j ^ 2) (a : ℝ) (c : ι → ℝ) :
    ∫ ω, (a - ∑ j : ι, c j * ζ j ω) ^ 2 ∂P ≤
      max ((a - ∑ j : ι, min (c j * mL j) (c j * mU j)) ^ 2)
          ((a - ∑ j : ι, max (c j * mL j) (c j * mU j)) ^ 2) +
        ∑ j : ι, c j ^ 2 * s j ^ 2 := by
  rw [integral_sq_sub_weighted_eq hζ hindep a c]
  let L : ℝ := ∑ j : ι, min (c j * mL j) (c j * mU j)
  let U : ℝ := ∑ j : ι, max (c j * mL j) (c j * mU j)
  let μY : ℝ := ∑ j : ι, c j * ∫ ω, ζ j ω ∂P
  have hL : L ≤ μY := Finset.sum_le_sum fun j _ ↦ by
    rcases le_or_gt 0 (c j) with hc | hc
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hm j).1 hc)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (hm j).2 hc.le)
  have hU : μY ≤ U := Finset.sum_le_sum fun j _ ↦ by
    rcases le_or_gt 0 (c j) with hc | hc
    · exact (mul_le_mul_of_nonneg_left (hm j).2 hc).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left (hm j).1 hc.le).trans (le_max_left _ _)
  have hsq_le : (a - μY) ^ 2 ≤ max ((a - L) ^ 2) ((a - U) ^ 2) := by
    rcases le_total a μY with ha | ha
    · have : |a - μY| ≤ |a - U| := by
        rw [abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonpos (sub_nonpos.mpr (ha.trans hU))]
        linarith
      exact (sq_le_sq.mpr this).trans (le_max_right _ _)
    · have : |a - μY| ≤ |a - L| := by
        rw [abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonneg (sub_nonneg.mpr (hL.trans ha))]
        linarith
      exact (sq_le_sq.mpr this).trans (le_max_left _ _)
  have hvar_le : ∑ j : ι, c j ^ 2 * Var[ζ j; P] ≤ ∑ j : ι, c j ^ 2 * s j ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hs j) (sq_nonneg _)
  linarith

/-- Unconditional safe approximation via the piecewise-quadratic generating function
`piecewisePowGenFun 2`:
`P.real {ω | 0 < b - ∑ j, c j * ζ j ω} ≤ max ((1 + b - L)^2) ((1 + b - U)^2) + ∑ c_j^2 s_j^2`. -/
theorem measureReal_pos_le_of_mean_variance_bounds {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ι → Ω → ℝ} (hζ : ∀ j, MemLp (ζ j) 2 P)
    (hindep : Pairwise fun i j ↦ IndepFun (ζ i) (ζ j) P)
    {mL mU s : ι → ℝ} (hm : ∀ j, mL j ≤ ∫ ω, ζ j ω ∂P ∧ ∫ ω, ζ j ω ∂P ≤ mU j)
    (hs : ∀ j, Var[ζ j; P] ≤ s j ^ 2) (b : ℝ) (c : ι → ℝ) {ε : ℝ}
    (hle : max ((1 + b - ∑ j : ι, min (c j * mL j) (c j * mU j)) ^ 2)
               ((1 + b - ∑ j : ι, max (c j * mL j) (c j * mU j)) ^ 2) +
           ∑ j : ι, c j ^ 2 * s j ^ 2 ≤ ε) :
    P.real {ω | 0 < b - ∑ j : ι, c j * ζ j ω} ≤ ε := by
  let Z : Ω → ℝ := fun ω ↦ b - ∑ j : ι, c j * ζ j ω
  have hZm : AEMeasurable Z P := aemeasurable_const.sub
    (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
      (hζ j).aestronglyMeasurable.aemeasurable.const_mul (c j))
  have hY_mem : MemLp (fun ω ↦ ∑ j : ι, c j * ζ j ω) 2 P := by
    have h := memLp_finsetSum' (Finset.univ : Finset ι) fun j _ ↦ (hζ j).const_mul (c j)
    convert h using 1
    ext ω
    simp
  have h1Z_mem : MemLp (fun ω ↦ 1 + Z ω) 2 P := by
    have heq : (fun ω ↦ 1 + Z ω) = fun ω ↦ (1 + b) - ∑ j : ι, c j * ζ j ω := by
      ext ω; simp only [Z]; ring
    rw [heq]
    exact (memLp_const _).sub hY_mem
  have hsq_int : Integrable (fun ω ↦ (1 + Z ω) ^ 2) P := h1Z_mem.integrable_sq
  have hp2_int : Integrable (fun ω ↦ piecewisePowGenFun 2 (Z ω)) P := by
    have hm2 : AEStronglyMeasurable (fun ω ↦ piecewisePowGenFun 2 (Z ω)) P :=
      ((measurable_piecewisePowGenFun 2).comp_aemeasurable hZm).aestronglyMeasurable
    refine hsq_int.mono hm2 (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg ((isGeneratingFunction_piecewisePowGenFun (by norm_num)).nonneg _),
      Real.norm_of_nonneg (sq_nonneg _)]
    rcases piecewisePowGenFun_le_pow_add (by norm_num : 1 ≤ 2) (Z ω) with h | h
    · exact h
    · rw [h]; exact sq_nonneg _
  have hp2_gen : IsGeneratingFunction (piecewisePowGenFun 2) :=
    isGeneratingFunction_piecewisePowGenFun (n := 2) (by norm_num)
  refine measureReal_pos_le_of_integral_gen_le hp2_gen hZm hp2_int ?_
  have hint_le : ∫ ω, piecewisePowGenFun 2 (Z ω) ∂P ≤ ∫ ω, (1 + Z ω) ^ 2 ∂P := by
    refine integral_mono hp2_int hsq_int fun ω ↦ ?_
    rcases piecewisePowGenFun_le_pow_add (by norm_num : 1 ≤ 2) (Z ω) with h | h
    · exact h
    · rw [h]; exact sq_nonneg _
  have heq1Z : (fun ω ↦ (1 + Z ω) ^ 2) = fun ω ↦ ((1 + b) - ∑ j : ι, c j * ζ j ω) ^ 2 := by
    ext ω; simp only [Z]; ring
  rw [heq1Z] at hint_le
  exact hint_le.trans ((integral_sq_weighted_sub_le hζ hindep hm hs (1 + b) c).trans hle)

end MomentBounds

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive and negative witnesses for `IsGeneratingFunction`:
`piecewisePowGenFun 2` satisfies `IsGeneratingFunction` (and strictly separates from `Real.exp` at
negative infinity / value at `0`), whereas `fun t ↦ t` fails nonnegativity, `1`, and `atBot`. -/
theorem exists_isGeneratingFunction_witnesses :
    IsGeneratingFunction pwlGenFun ∧
    IsGeneratingFunction Real.exp ∧
    IsGeneratingFunction (piecewisePowGenFun 2) ∧
    ¬ IsGeneratingFunction (fun t : ℝ ↦ t) := by
  refine ⟨isGeneratingFunction_pwlGenFun, isGeneratingFunction_exp,
    isGeneratingFunction_piecewisePowGenFun (by norm_num), fun h ↦ ?_⟩
  have h0 := h.nonneg (-1)
  norm_num at h0

/-- Scaled-infimum separation witness on a `Fin 2` uniform law (`Z = ![1, -3]`, `ε = 3 / 4`):
`P.real {ω | 0 < Z ω} = 1 / 2`, the unscaled expectation `∫ pwlGenFun (Z ω) ∂P = 1` violates
`≤ 3 / 4`, yet scaling at `α = 2` yields `∫ pwlGenFun (2⁻¹ * Z ω) ∂P = 3 / 4`, so the scaled
infimum is `≤ 0` (indeed `BddBelow` and nonpositive). -/
theorem exists_sInf_scaled_separation_witness :
    ∃ (P : Measure (Fin 2)) (Z : Fin 2 → ℝ),
      IsProbabilityMeasure P ∧
      P.real {ω | 0 < Z ω} = 1 / 2 ∧
      (3 / 4 < ∫ ω, pwlGenFun (Z ω) ∂P) ∧
      sInf {r : ℝ | ∃ α > 0, r = α * (∫ ω, pwlGenFun (α⁻¹ * Z ω) ∂P) - α * (3 / 4)} ≤ 0 := by
  let P : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hP : IsProbabilityMeasure P := by
    constructor
    simp [P, add_apply, smul_apply, smul_eq_mul, ENNReal.inv_two_add_inv_two]
  let Z : Fin 2 → ℝ := ![1, -3]
  have hprob_val : P.real {ω | 0 < Z ω} = 1 / 2 := by
    have hs : {ω : Fin 2 | 0 < Z ω} = {0} := by
      ext i
      fin_cases i <;> simp [Z]
    rw [hs, measureReal_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton 0),
      Measure.dirac_apply' _ (measurableSet_singleton 0)]
    simp
  have hfin0 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 2)) :=
    ⟨by simp [smul_apply]⟩
  have hfin1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : Fin 2)) :=
    ⟨by simp [smul_apply]⟩
  have hint_fn : ∀ f : Fin 2 → ℝ, ∫ ω, f ω ∂P = (f 0 + f 1) / 2 := fun f ↦ by
    simp only [P]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp; ring
  have hunscaled : 3 / 4 < ∫ ω, pwlGenFun (Z ω) ∂P := by
    rw [hint_fn]
    simp [Z]
    norm_num
  have hscaled2 : (2 : ℝ) * (∫ ω, pwlGenFun ((2 : ℝ)⁻¹ * Z ω) ∂P) - (2 : ℝ) * (3 / 4) ≤ 0 := by
    rw [hint_fn]
    simp [Z, pwlGenFun_def]
    norm_num
  let S : Set ℝ := {r : ℝ | ∃ α > 0, r = α * (∫ ω, pwlGenFun (α⁻¹ * Z ω) ∂P) - α * (3 / 4)}
  have hbdd : BddBelow S := by
    refine ⟨-(1 / 2 : ℝ), ?_⟩
    rintro r ⟨α, hα, rfl⟩
    rw [hint_fn]
    simp only [Z, Matrix.cons_val_zero, Matrix.cons_val_one, pwlGenFun_def]
    have h1 : 1 + α⁻¹ * (1 : ℝ) ≤ max 0 (1 + α⁻¹ * (1 : ℝ)) := le_max_right _ _
    have h2_0 : 0 ≤ max 0 (1 + α⁻¹ * (-3 : ℝ)) := le_max_left _ _
    have h2_1 : 1 + α⁻¹ * (-3 : ℝ) ≤ max 0 (1 + α⁻¹ * (-3 : ℝ)) := le_max_right _ _
    have hm1 : α * (1 + α⁻¹ * (1 : ℝ)) = α + 1 := by field_simp [hα.ne']
    have hm2 : α * (1 + α⁻¹ * (-3 : ℝ)) = α - 3 := by field_simp [hα.ne']; ring
    have hprod1 : α + 1 ≤ α * max 0 (1 + α⁻¹ * (1 : ℝ)) := by
      rw [← hm1]
      exact mul_le_mul_of_nonneg_left h1 hα.le
    have hprod2_nn : 0 ≤ α * max 0 (1 + α⁻¹ * (-3 : ℝ)) := mul_nonneg hα.le h2_0
    have hprod2_lin : α - 3 ≤ α * max 0 (1 + α⁻¹ * (-3 : ℝ)) := by
      rw [← hm2]
      exact mul_le_mul_of_nonneg_left h2_1 hα.le
    rcases le_or_gt α 4 with hα4 | hα4
    · linarith
    · linarith
  refine ⟨P, Z, hP, hprob_val, hunscaled, (csInf_le hbdd ⟨2, by norm_num, rfl⟩).trans hscaled2⟩

end Witnesses

end ChanceConstrained
