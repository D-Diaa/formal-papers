module

public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Shifted Negative Moments of the Riemann Zeta Function and Gonek's Conjecture

This module formalizes Gonek's conjecture (S. M. Gonek, *Mathematika* **36** (1989), 71–88) on the
uniform order of magnitude of shifted negative moments of the Riemann zeta function near the
critical line:

1. **Small-shift scaling factor and extended-real shifted negative moment**:
   `RiemannZeta.gonekSmallShiftScale` encoding the three transition regimes ($0 < k < 1/2$,
   $k = 1/2$, $k > 1/2$) for $0 < \delta \le 1$, and `RiemannZeta.gonekShiftedNegMoment` defined
   via the extended-nonnegative-real Lebesgue integral over $[1, T]$ so that poles of
   $\lvert \zeta(s) \rvert^{-2k}$ evaluate faithfully without division-by-zero truncation.
2. **Canonical open-conjecture predicates**: `RiemannZeta.GonekNegativeMomentUpperAt`,
   `RiemannZeta.GonekNegativeMomentLowerAt`, `RiemannZeta.GonekNegativeMomentConjectureAt`, and
   `RiemannZeta.GonekNegativeMomentConjecture`.
3. **Conditional Riemann-hypothesis reduction to Bochner integrals**: under an explicit
   `(hRH : RiemannHypothesis)` binder (under standard Lean axioms), $\zeta(1/2 + \delta / \log T
   + it)$ is continuous and nonvanishing on $[1, T]$ for all $T > 1$ and $\delta > 0$, so
   `gonekShiftedNegMoment` is finite and agrees with the real interval integral
   $T^{-1} \int_1^T \lVert \zeta(1/2 + \delta / \log T + it) \rVert^{-2k}\,dt$.
4. **Unconditional two-sided bounds in the Euler-product half-plane ($\sigma = 2$)**: under
   standard Lean axioms, $\frac{1}{3} \le \lVert \zeta(2 + it) \rVert \le 2$ for all $t \in
   \mathbb{R}$, yielding explicit positive constant upper and lower bounds for the negative moment
   along $\sigma = 2$.

## Main declarations

- `RiemannZeta.gonekSmallShiftScale`, `RiemannZeta.gonekSmallShiftScale_def`,
  `RiemannZeta.gonekSmallShiftScale_of_lt_half`, `RiemannZeta.gonekSmallShiftScale_of_eq_half`,
  `RiemannZeta.gonekSmallShiftScale_of_half_lt`, `RiemannZeta.gonekSmallShiftScale_pos`.
- `RiemannZeta.gonekShiftedNegMoment`, `RiemannZeta.gonekShiftedNegMoment_def`,
  `RiemannZeta.GonekNegativeMomentUpperAt`, `RiemannZeta.gonekNegativeMomentUpperAt_def`,
  `RiemannZeta.gonekNegativeMomentUpperAt_iff`, `RiemannZeta.GonekNegativeMomentLowerAt`,
  `RiemannZeta.gonekNegativeMomentLowerAt_def`, `RiemannZeta.gonekNegativeMomentLowerAt_iff`,
  `RiemannZeta.GonekNegativeMomentConjectureAt`, `RiemannZeta.gonekNegativeMomentConjectureAt_def`,
  `RiemannZeta.gonekNegativeMomentConjectureAt_iff`, `RiemannZeta.GonekNegativeMomentConjecture`,
  `RiemannZeta.gonekNegativeMomentConjecture_def`, `RiemannZeta.gonekNegativeMomentConjecture_iff`.
- `RiemannZeta.riemannZeta_shifted_ne_zero_of_rh`,
  `RiemannZeta.gonekShiftedNegMoment_eq_ofReal_integral_of_rh`,
  `RiemannZeta.gonekShiftedNegMoment_lt_top_of_rh`.
- `RiemannZeta.one_third_le_norm_riemannZeta_two_add_mul_I`,
  `RiemannZeta.norm_riemannZeta_two_add_mul_I_le_two`,
  `RiemannZeta.intervalIntegral_norm_riemannZeta_two_rpow_neg_bounds`.
-/

public section

open Complex Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace RiemannZeta

/-! ### 1. Small-Shift Scaling Factor and Extended-Real Shifted Negative Moment -/

/-- Small-shift scaling factor ($0 < \delta \le 1$) in Gonek's negative-moment conjecture:
$(\log T)^{k^2}$ for $k < 1/2$, $\log(e / \delta) (\log T)^{k^2}$ for $k = 1/2$, and
$\delta^{1 - 2k} (\log T)^{k^2}$ for $k > 1/2$. -/
noncomputable def gonekSmallShiftScale (k T δ : ℝ) : ℝ :=
  if k < 1 / 2 then (Real.log T) ^ (k ^ 2)
  else if k = 1 / 2 then Real.log (Real.exp 1 / δ) * (Real.log T) ^ (k ^ 2)
  else δ ^ (1 - 2 * k) * (Real.log T) ^ (k ^ 2)

/-- Definitional unfolding of `gonekSmallShiftScale`. -/
lemma gonekSmallShiftScale_def (k T δ : ℝ) :
    gonekSmallShiftScale k T δ =
      if k < 1 / 2 then (Real.log T) ^ (k ^ 2)
      else if k = 1 / 2 then Real.log (Real.exp 1 / δ) * (Real.log T) ^ (k ^ 2)
      else δ ^ (1 - 2 * k) * (Real.log T) ^ (k ^ 2) := by
  rfl

/-- Evaluation of `gonekSmallShiftScale` in the subcritical-exponent regime $k < 1/2$. -/
theorem gonekSmallShiftScale_of_lt_half {k : ℝ} (hk : k < 1 / 2) (T δ : ℝ) :
    gonekSmallShiftScale k T δ = (Real.log T) ^ (k ^ 2) := by
  rw [gonekSmallShiftScale_def]
  split_ifs
  rfl

/-- Evaluation of `gonekSmallShiftScale` at the transition exponent $k = 1/2$. -/
@[simp] theorem gonekSmallShiftScale_of_eq_half (T δ : ℝ) :
    gonekSmallShiftScale 2⁻¹ T δ =
      Real.log (Real.exp 1 / δ) * (Real.log T) ^ ((2⁻¹ : ℝ) ^ 2) := by
  simp [gonekSmallShiftScale_def]

/-- Evaluation of `gonekSmallShiftScale` in the supercritical-exponent regime $k > 1/2$. -/
theorem gonekSmallShiftScale_of_half_lt {k : ℝ} (hk : 1 / 2 < k) (T δ : ℝ) :
    gonekSmallShiftScale k T δ = δ ^ (1 - 2 * k) * (Real.log T) ^ (k ^ 2) := by
  rw [gonekSmallShiftScale_def]
  split_ifs with h1 h2
  · linarith
  · linarith
  · rfl

/-- Strict positivity of `gonekSmallShiftScale k T δ` for $T > 1$ and $0 < \delta \le 1$. -/
theorem gonekSmallShiftScale_pos (k : ℝ) {T δ : ℝ} (hT : 1 < T) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < gonekSmallShiftScale k T δ := by
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hpow : 0 < (Real.log T) ^ (k ^ 2) := Real.rpow_pos_of_pos hlogT _
  rw [gonekSmallShiftScale_def]
  split_ifs with hlt heq
  · exact hpow
  · have he_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hdiv_gt1 : 1 < Real.exp 1 / δ := by
      rw [one_lt_div hδ0]
      exact hδ1.trans_lt he_gt1
    exact mul_pos (Real.log_pos hdiv_gt1) hpow
  · exact mul_pos (Real.rpow_pos_of_pos hδ0 _) hpow

/-- Extended-nonnegative-real normalized shifted negative moment
$T^{-1} \int_1^T \lVert \zeta(1/2 + \delta / \log T + it) \rVert^{-2k}\,dt \in [0, \infty]$.
Using `(ENNReal.ofReal ‖ζ(...)‖)⁻¹ ^ (2 * k)` ensures that any zero of $\zeta$ contributes
`⊤` (for $k > 0$) rather than a totalized `0`. -/
noncomputable def gonekShiftedNegMoment (k T δ : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal T)⁻¹ *
    ∫⁻ t in Set.Icc (1 : ℝ) T,
      (ENNReal.ofReal
        ‖riemannZeta (((1 / 2 + δ / Real.log T : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)⁻¹ ^ (2 * k)

/-- Definitional unfolding of `gonekShiftedNegMoment`. -/
lemma gonekShiftedNegMoment_def (k T δ : ℝ) :
    gonekShiftedNegMoment k T δ =
      (ENNReal.ofReal T)⁻¹ *
        ∫⁻ t in Set.Icc (1 : ℝ) T,
          (ENNReal.ofReal
            ‖riemannZeta (((1 / 2 + δ / Real.log T : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)⁻¹ ^
            (2 * k) := by
  rfl

/-! ### 2. Canonical Open Conjecture Predicates -/

/-- Uniform upper-bound half of Gonek's shifted negative-moment conjecture at exponent `k` across
both $1 \le \delta \le \log T$ and $0 < \delta \le 1$. -/
def GonekNegativeMomentUpperAt (k : ℝ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, Real.exp 1 ≤ T₀ ∧
    ∀ T : ℝ, T₀ ≤ T → ∀ δ ∈ Set.Icc (1 : ℝ) (Real.log T),
      gonekShiftedNegMoment k T δ ≤ ENNReal.ofReal (C * (Real.log T / δ) ^ (k ^ 2))) ∧
  (∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, Real.exp 1 ≤ T₀ ∧
    ∀ T : ℝ, T₀ ≤ T → ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      gonekShiftedNegMoment k T δ ≤ ENNReal.ofReal (C * gonekSmallShiftScale k T δ))

/-- Definitional unfolding of `GonekNegativeMomentUpperAt`. -/
lemma gonekNegativeMomentUpperAt_def (k : ℝ) :
    GonekNegativeMomentUpperAt k =
      ((∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, Real.exp 1 ≤ T₀ ∧
        ∀ T : ℝ, T₀ ≤ T → ∀ δ ∈ Set.Icc (1 : ℝ) (Real.log T),
          gonekShiftedNegMoment k T δ ≤ ENNReal.ofReal (C * (Real.log T / δ) ^ (k ^ 2))) ∧
      (∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, Real.exp 1 ≤ T₀ ∧
        ∀ T : ℝ, T₀ ≤ T → ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
          gonekShiftedNegMoment k T δ ≤ ENNReal.ofReal (C * gonekSmallShiftScale k T δ))) := by
  rfl

/-- Logical equivalence expanding `GonekNegativeMomentUpperAt`. -/
@[simp] theorem gonekNegativeMomentUpperAt_iff (k : ℝ) :
    GonekNegativeMomentUpperAt k ↔
      (∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, Real.exp 1 ≤ T₀ ∧
        ∀ T : ℝ, T₀ ≤ T → ∀ δ ∈ Set.Icc (1 : ℝ) (Real.log T),
          gonekShiftedNegMoment k T δ ≤ ENNReal.ofReal (C * (Real.log T / δ) ^ (k ^ 2))) ∧
      (∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, Real.exp 1 ≤ T₀ ∧
        ∀ T : ℝ, T₀ ≤ T → ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
          gonekShiftedNegMoment k T δ ≤ ENNReal.ofReal (C * gonekSmallShiftScale k T δ)) := by
  rfl

/-- Uniform lower-bound half of Gonek's shifted negative-moment conjecture at exponent `k` across
both $1 \le \delta \le \log T$ and $0 < \delta \le 1$. -/
def GonekNegativeMomentLowerAt (k : ℝ) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, Real.exp 1 ≤ T₀ ∧
    ∀ T : ℝ, T₀ ≤ T → ∀ δ ∈ Set.Icc (1 : ℝ) (Real.log T),
      ENNReal.ofReal (c * (Real.log T / δ) ^ (k ^ 2)) ≤ gonekShiftedNegMoment k T δ) ∧
  (∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, Real.exp 1 ≤ T₀ ∧
    ∀ T : ℝ, T₀ ≤ T → ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal (c * gonekSmallShiftScale k T δ) ≤ gonekShiftedNegMoment k T δ)

/-- Definitional unfolding of `GonekNegativeMomentLowerAt`. -/
lemma gonekNegativeMomentLowerAt_def (k : ℝ) :
    GonekNegativeMomentLowerAt k =
      ((∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, Real.exp 1 ≤ T₀ ∧
        ∀ T : ℝ, T₀ ≤ T → ∀ δ ∈ Set.Icc (1 : ℝ) (Real.log T),
          ENNReal.ofReal (c * (Real.log T / δ) ^ (k ^ 2)) ≤ gonekShiftedNegMoment k T δ) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, Real.exp 1 ≤ T₀ ∧
        ∀ T : ℝ, T₀ ≤ T → ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (c * gonekSmallShiftScale k T δ) ≤ gonekShiftedNegMoment k T δ)) := by
  rfl

/-- Logical equivalence expanding `GonekNegativeMomentLowerAt`. -/
@[simp] theorem gonekNegativeMomentLowerAt_iff (k : ℝ) :
    GonekNegativeMomentLowerAt k ↔
      (∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, Real.exp 1 ≤ T₀ ∧
        ∀ T : ℝ, T₀ ≤ T → ∀ δ ∈ Set.Icc (1 : ℝ) (Real.log T),
          ENNReal.ofReal (c * (Real.log T / δ) ^ (k ^ 2)) ≤ gonekShiftedNegMoment k T δ) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, Real.exp 1 ≤ T₀ ∧
        ∀ T : ℝ, T₀ ≤ T → ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (c * gonekSmallShiftScale k T δ) ≤ gonekShiftedNegMoment k T δ) := by
  rfl

/-- Two-sided Gonek shifted negative-moment conjecture at fixed exponent `k`. -/
def GonekNegativeMomentConjectureAt (k : ℝ) : Prop :=
  GonekNegativeMomentUpperAt k ∧ GonekNegativeMomentLowerAt k

/-- Definitional unfolding of `GonekNegativeMomentConjectureAt`. -/
lemma gonekNegativeMomentConjectureAt_def (k : ℝ) :
    GonekNegativeMomentConjectureAt k =
      (GonekNegativeMomentUpperAt k ∧ GonekNegativeMomentLowerAt k) := by
  rfl

/-- Logical equivalence expanding `GonekNegativeMomentConjectureAt`. -/
@[simp] theorem gonekNegativeMomentConjectureAt_iff (k : ℝ) :
    GonekNegativeMomentConjectureAt k ↔
      GonekNegativeMomentUpperAt k ∧ GonekNegativeMomentLowerAt k := by
  rfl

/-- **Gonek's negative-moment conjecture** (S. M. Gonek, *Mathematika* **36** (1989), 71–88):
for every fixed $k > 0$, `gonekShiftedNegMoment k T δ` has uniform order of magnitude
$(\log T / \delta)^{k^2}$ on $1 \le \delta \le \log T$ and `gonekSmallShiftScale k T δ` on
$0 < \delta \le 1$. -/
def GonekNegativeMomentConjecture : Prop :=
  ∀ k : ℝ, 0 < k → GonekNegativeMomentConjectureAt k

/-- Definitional unfolding of `GonekNegativeMomentConjecture`. -/
lemma gonekNegativeMomentConjecture_def :
    GonekNegativeMomentConjecture = ∀ k : ℝ, 0 < k → GonekNegativeMomentConjectureAt k := by
  rfl

/-- Logical equivalence expanding `GonekNegativeMomentConjecture`. -/
@[simp] theorem gonekNegativeMomentConjecture_iff :
    GonekNegativeMomentConjecture ↔ ∀ k : ℝ, 0 < k → GonekNegativeMomentConjectureAt k := by
  rfl

/-! ### 3. Conditional Riemann-Hypothesis Reduction to Real Interval Integrals -/

/-- Under `RiemannHypothesis`, $\zeta(1/2 + \delta / \log T + it) \ne 0$ for all $T > 1$,
$\delta > 0$, and $t \ne 0$. -/
theorem riemannZeta_shifted_ne_zero_of_rh (hRH : _root_.RiemannHypothesis) {T δ t : ℝ}
    (hT : 1 < T) (hδ : 0 < δ) (ht : t ≠ 0) :
    riemannZeta (((1 / 2 + δ / Real.log T : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hre : 1 / 2 < (((1 / 2 + δ / Real.log T : ℝ) : ℂ) + (t : ℂ) * Complex.I).re := by
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]
    linarith [div_pos hδ hlogT]
  have hne1 : (((1 / 2 + δ / Real.log T : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := fun h1 ↦ by
    have him := congrArg Complex.im h1
    simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, add_zero,
      zero_add, one_im] at him
    exact ht him
  exact riemannZeta_ne_zero_of_half_lt_re hRH hre hne1

private lemma continuousOn_shifted_rpow_of_rh (hRH : _root_.RiemannHypothesis) (k : ℝ) {T δ : ℝ}
    (hT : 1 < T) (hδ : 0 < δ) :
    ContinuousOn
      (fun t : ℝ ↦
        ‖riemannZeta (((1 / 2 + δ / Real.log T : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 * k))
      (Set.Icc (1 : ℝ) T) := by
  have hcont_zeta : ContinuousOn
      (fun t : ℝ ↦ riemannZeta (((1 / 2 + δ / Real.log T : ℝ) : ℂ) + (t : ℂ) * Complex.I))
      (Set.Icc (1 : ℝ) T) := by
    intro t ht
    have hne1 : (((1 / 2 + δ / Real.log T : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := fun h1 ↦ by
      have him := congrArg Complex.im h1
      simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, add_zero,
        zero_add, one_im] at him
      linarith [ht.1]
    exact ((differentiableAt_riemannZeta hne1).continuousAt.comp
      (f := fun u : ℝ ↦ (((1 / 2 + δ / Real.log T : ℝ) : ℂ) + (u : ℂ) * Complex.I))
      (by fun_prop)).continuousWithinAt
  exact (continuous_norm.comp_continuousOn hcont_zeta).rpow_const fun t ht ↦
    Or.inl (norm_ne_zero_iff.mpr
      (riemannZeta_shifted_ne_zero_of_rh hRH hT hδ (by linarith [ht.1])))

/-- Under `RiemannHypothesis`, for all $k \in \mathbb{R}$, $T > 1$, and $\delta > 0$,
`gonekShiftedNegMoment k T δ` agrees with the real Bochner interval integral
`ENNReal.ofReal (T⁻¹ * ∫ t in 1..T, ‖ζ(1/2 + δ / log T + it)‖ ^ (-2 * k))`. -/
theorem gonekShiftedNegMoment_eq_ofReal_integral_of_rh (hRH : _root_.RiemannHypothesis) (k : ℝ)
    {T δ : ℝ} (hT : 1 < T) (hδ : 0 < δ) :
    gonekShiftedNegMoment k T δ =
      ENNReal.ofReal
        (T⁻¹ *
          ∫ t in (1 : ℝ)..T,
            ‖riemannZeta (((1 / 2 + δ / Real.log T : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^
              (-2 * k)) := by
  have hT0 : 0 < T := zero_lt_one.trans hT
  have hcont := continuousOn_shifted_rpow_of_rh hRH k hT hδ
  have hint_on : IntegrableOn
      (fun t : ℝ ↦
        ‖riemannZeta (((1 / 2 + δ / Real.log T : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 * k))
      (Set.Ioc (1 : ℝ) T) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hpoint : ∀ t ∈ Set.Icc (1 : ℝ) T,
      (ENNReal.ofReal
          ‖riemannZeta (((1 / 2 + δ / Real.log T : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)⁻¹ ^
            (2 * k) =
        ENNReal.ofReal
          (‖riemannZeta (((1 / 2 + δ / Real.log T : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^
            (-2 * k)) := by
    intro t ht
    set x : ℝ := ‖riemannZeta (((1 / 2 + δ / Real.log T : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
    have hx_pos : 0 < x := norm_pos_iff.mpr
      (riemannZeta_shifted_ne_zero_of_rh hRH hT hδ (by linarith [ht.1]))
    rw [← ENNReal.ofReal_inv_of_pos hx_pos, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hx_pos),
      Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le, neg_mul]
  have hlint : ∫⁻ t in Set.Icc (1 : ℝ) T,
      (ENNReal.ofReal
          ‖riemannZeta (((1 / 2 + δ / Real.log T : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)⁻¹ ^
            (2 * k) =
      ENNReal.ofReal
        (∫ t in (1 : ℝ)..T,
          ‖riemannZeta (((1 / 2 + δ / Real.log T : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^
            (-2 * k)) := by
    rw [setLIntegral_congr_fun measurableSet_Icc (fun t ht ↦ hpoint t ht),
      ← MeasureTheory.restrict_Ioc_eq_restrict_Icc,
      ← ofReal_integral_eq_lintegral_ofReal hint_on
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      intervalIntegral.integral_of_le hT.le]
  rw [gonekShiftedNegMoment_def, hlint, ENNReal.ofReal_mul (inv_nonneg.mpr hT0.le),
    ENNReal.ofReal_inv_of_pos hT0]

/-- Under `RiemannHypothesis`, `gonekShiftedNegMoment k T δ < ⊤` for all $T > 1$ and
$\delta > 0$. -/
theorem gonekShiftedNegMoment_lt_top_of_rh (hRH : _root_.RiemannHypothesis) (k : ℝ)
    {T δ : ℝ} (hT : 1 < T) (hδ : 0 < δ) :
    gonekShiftedNegMoment k T δ < ⊤ := by
  rw [gonekShiftedNegMoment_eq_ofReal_integral_of_rh hRH k hT hδ]
  exact ENNReal.ofReal_lt_top

/-! ### 4. Unconditional Two-Sided Bounds at Abscissa $\sigma = 2$ -/

private lemma hasSum_zeta_two_real :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-2 : ℝ)) (Real.pi ^ 2 / 6) := by
  have h0 : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    refine (hasSum_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).mpr ?_
    simpa [Finset.sum_range_one] using hasSum_zeta_two
  refine h0.congr_fun fun n ↦ ?_
  rw [one_div, Nat.cast_add, Nat.cast_one, ← Real.rpow_natCast ((n : ℝ) + 1) 2,
    ← Real.rpow_neg (by positivity)]
  push_cast; rfl

/-- Unconditional upper bound $\lVert \zeta(2 + it) \rVert \le 2$ for all $t \in \mathbb{R}$. -/
theorem norm_riemannZeta_two_add_mul_I_le_two (t : ℝ) :
    ‖riemannZeta (2 + (t : ℂ) * Complex.I)‖ ≤ 2 := by
  let s : ℂ := 2 + (t : ℂ) * Complex.I
  have hsre : 1 < s.re := by simp [s]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hsre]
  have hterm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ ≤ ((n : ℝ) + 1) ^ (-2 : ℝ) := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [one_div, norm_inv, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, show s.re = (2 : ℝ) by simp [s],
      ← Real.rpow_neg hn_pos.le]
  have hsumm : Summable fun n : ℕ ↦ ‖1 / ((n : ℂ) + 1) ^ s‖ :=
    hasSum_zeta_two_real.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have hpi : Real.pi ^ 2 / 6 ≤ 2 := by
    have hp : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  exact ((norm_tsum_le_tsum_norm hsumm).trans
    (hsumm.tsum_le_tsum hterm hasSum_zeta_two_real.summable)).trans
    (hasSum_zeta_two_real.tsum_eq.le.trans hpi)

/-- Unconditional lower bound $\frac{1}{3} \le \lVert \zeta(2 + it) \rVert$ for all
$t \in \mathbb{R}$. -/
theorem one_third_le_norm_riemannZeta_two_add_mul_I (t : ℝ) :
    (1 / 3 : ℝ) ≤ ‖riemannZeta (2 + (t : ℂ) * Complex.I)‖ := by
  let s : ℂ := 2 + (t : ℂ) * Complex.I
  have hsre : 1 < s.re := by simp [s]
  change (1 / 3 : ℝ) ≤ ‖riemannZeta s‖
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hsre]
  let f : ℕ → ℂ := fun n ↦ 1 / ((n : ℂ) + 1) ^ s
  have hterm : ∀ n : ℕ, ‖f n‖ ≤ ((n : ℝ) + 1) ^ (-2 : ℝ) := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp only [f]
    rw [one_div, norm_inv, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, show s.re = (2 : ℝ) by simp [s],
      ← Real.rpow_neg hn_pos.le]
  have hsumm_norm : Summable fun n : ℕ ↦ ‖f n‖ :=
    hasSum_zeta_two_real.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have hsumm : Summable f := Summable.of_norm hsumm_norm
  have hf0 : f 0 = 1 := by simp [f]
  have htail_real : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) + 1 : ℝ) ^ (-2 : ℝ))
      (Real.pi ^ 2 / 6 - 1) := by
    refine (hasSum_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-2 : ℝ)) 1).mpr ?_
    have hsum1 : (Real.pi ^ 2 / 6 - 1) + ∑ i ∈ Finset.range 1, ((i : ℝ) + 1) ^ (-2 : ℝ) =
        Real.pi ^ 2 / 6 := by
      rw [Finset.sum_range_one]; norm_num
    rw [hsum1]
    exact hasSum_zeta_two_real
  have htail_norm : ‖∑' n : ℕ, f (n + 1)‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    have hs1 : Summable fun n : ℕ ↦ ‖f (n + 1)‖ := (summable_nat_add_iff 1).mpr hsumm_norm
    exact ((norm_tsum_le_tsum_norm hs1).trans
      (hs1.tsum_le_tsum (fun n ↦ by simpa using hterm (n + 1)) htail_real.summable)).trans_eq
      htail_real.tsum_eq
  have hsplit : ∑' n : ℕ, f n = 1 + ∑' n : ℕ, f (n + 1) := by
    rw [hsumm.tsum_eq_zero_add, hf0]
  have hrev : 1 - ‖∑' n : ℕ, f (n + 1)‖ ≤ ‖(1 : ℂ) + ∑' n : ℕ, f (n + 1)‖ := by
    simpa [sub_neg_eq_add] using norm_sub_norm_le (1 : ℂ) (-∑' n : ℕ, f (n + 1))
  have hpi : Real.pi ^ 2 / 6 ≤ 5 / 3 := by
    have hp : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  change (1 / 3 : ℝ) ≤ ‖∑' n : ℕ, f n‖
  rw [hsplit]
  linarith

/-- Unconditional two-sided bounds on the negative moment along $\sigma = 2$: for all $k > 0$ and
$T \ge 1$,
$(T - 1) 2^{-2k} \le \int_1^T \lVert \zeta(2 + it) \rVert^{-2k}\,dt \le (T - 1) 3^{2k}$. -/
theorem intervalIntegral_norm_riemannZeta_two_rpow_neg_bounds {k T : ℝ} (hk : 0 < k)
    (hT : 1 ≤ T) :
    (T - 1) * (2 : ℝ) ^ (-2 * k) ≤
        ∫ t in (1 : ℝ)..T, ‖riemannZeta (2 + (t : ℂ) * Complex.I)‖ ^ (-2 * k) ∧
      ∫ t in (1 : ℝ)..T, ‖riemannZeta (2 + (t : ℂ) * Complex.I)‖ ^ (-2 * k) ≤
        (T - 1) * (3 : ℝ) ^ (2 * k) := by
  let g : ℝ → ℝ := fun t ↦ ‖riemannZeta (2 + (t : ℂ) * Complex.I)‖ ^ (-2 * k)
  have hcont : Continuous g := by
    have hcont_z : Continuous fun t : ℝ ↦ riemannZeta (2 + (t : ℂ) * Complex.I) := by
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      have hne1 : (2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h1 ↦ by
        have hre := congrArg Complex.re h1; norm_num at hre
      exact (differentiableAt_riemannZeta hne1).continuousAt.comp
        (f := fun u : ℝ ↦ (2 : ℂ) + (u : ℂ) * Complex.I) (by fun_prop)
    refine (continuous_norm.comp hcont_z).rpow_const fun t ↦ Or.inl fun h0 ↦ ?_
    simp only [Function.comp_apply] at h0
    linarith [one_third_le_norm_riemannZeta_two_add_mul_I t]
  have hlo : ∀ t ∈ Set.Icc (1 : ℝ) T, (2 : ℝ) ^ (-2 * k) ≤ g t := fun t _ ↦ by
    dsimp only [g]
    have h1 := one_third_le_norm_riemannZeta_two_add_mul_I t
    have h2 := norm_riemannZeta_two_add_mul_I_le_two t
    exact Real.rpow_le_rpow_of_nonpos (by linarith) h2 (by linarith)
  have hhi : ∀ t ∈ Set.Icc (1 : ℝ) T, g t ≤ (3 : ℝ) ^ (2 * k) := fun t _ ↦ by
    dsimp only [g]
    have h1 := one_third_le_norm_riemannZeta_two_add_mul_I t
    calc ‖riemannZeta (2 + (t : ℂ) * Complex.I)‖ ^ (-2 * k)
        ≤ (1 / 3 : ℝ) ^ (-2 * k) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) h1 (by linarith)
      _ = (3 : ℝ) ^ (2 * k) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
          congr 1; ring
  refine ⟨?_, ?_⟩
  · calc (T - 1) * (2 : ℝ) ^ (-2 * k)
        = ∫ _ in (1 : ℝ)..T, (2 : ℝ) ^ (-2 * k) := by simp
      _ ≤ ∫ t in (1 : ℝ)..T, g t :=
          intervalIntegral.integral_mono_on hT intervalIntegrable_const
            (hcont.intervalIntegrable 1 T) hlo
  · calc ∫ t in (1 : ℝ)..T, g t
        ≤ ∫ _ in (1 : ℝ)..T, (3 : ℝ) ^ (2 * k) :=
          intervalIntegral.integral_mono_on hT (hcont.intervalIntegrable 1 T)
            intervalIntegrable_const hhi
      _ = (T - 1) * (3 : ℝ) ^ (2 * k) := by simp

end RiemannZeta

end
