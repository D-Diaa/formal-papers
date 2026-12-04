/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quartic Dissipative Scalar ODE: Polynomial Root Structure and Partial Fractions

Reusable real-analytic root theory for the normalized quartic polynomial
$$P(T) = T^4 + \frac{K_1}{K_4} T - \frac{K_0}{K_4}$$
and the corresponding scalar dissipative vector field $-K_4 T^4 - K_1 T + K_0 = -K_4 P(T)$
for $K_4 > 0$, $K_0 > 0$, and $K_1 \in \mathbb{R}$, proved under standard Lean axioms:

1. **Polynomial and vector field**: `ODE.quarticDissipativePoly`, `ODE.quarticDissipativeRHS`,
   explicit evaluation and derivative formulas, and the identity `-K₄ * P.eval T = RHS`.
2. **Strict convexity and root existence**: `ODE.strictConvexOn_eval_quarticDissipativePoly`,
   unique positive root `s₁ > 0` (`ODE.quarticDissipativePosRoot`), unique negative root
   `-s₂ < 0` (`ODE.quarticDissipativeNegRoot`), and its positive magnitude
   `s₂ = ODE.quarticDissipativeNegRootMag > 0`.
3. **Sign profile and parameter thresholds**: strict negativity of `P` on `(-s₂, s₁)`, strict
   positivity outside `[-s₂, s₁]`, iff characterizations of `P.eval T = 0`, `< 0`, `> 0`,
   equivalences `s₁ ≤ Tmax ↔ K₀ ≤ K₄ * Tmax^4 + K₁ * Tmax`, `s₁ < Tmax ↔ ...`,
   `-s₂ < T ↔ 0 < T ∨ K₄ * T^4 + K₁ * T < K₀`, and vector-field sign bounds on `(-s₂, s₁)`
   and `(s₁, ∞)`.
4. **Algebraic factorization and partial fractions**: coefficient identities
   `K₁ = K₄ (s₂ - s₁) (s₁^2 + s₂^2)` and `K₀ = K₄ (s₁^2 - s₁ s₂ + s₂^2) s₁ s₂`, positivity of
   the quadratic factor `T^2 - p T + q` and discriminants `g₁, g₂, g₃ > 0`, polynomial
   factorization `P(T) = (T - s₁)(T + s₂)(T^2 - p T + q)`, and explicit partial fractions
   for `1 / P(T)`.

## Main declarations

* `ODE.quarticDissipativePoly`, `ODE.quarticDissipativeRHS`,
  `ODE.neg_mul_eval_quarticDissipativePoly`
* `ODE.strictConvexOn_eval_quarticDissipativePoly`,
  `ODE.existsUnique_posRoot_quarticDissipativePoly`,
  `ODE.existsUnique_negRoot_quarticDissipativePoly`
* `ODE.quarticDissipativePosRoot`, `ODE.quarticDissipativeNegRoot`,
  `ODE.quarticDissipativeNegRootMag`
* `ODE.eval_quarticDissipativePoly_eq_zero_iff`, `ODE.eval_quarticDissipativePoly_neg_iff`,
  `ODE.eval_quarticDissipativePoly_pos_iff`, `ODE.quarticDissipativePosRoot_le_iff`,
  `ODE.quarticDissipativePosRoot_lt_iff`, `ODE.quarticDissipativeNegRoot_lt_iff`,
  `ODE.quarticDissipativeRHS_pos_of_lt_posRoot`,
  `ODE.quarticDissipativeRHS_neg_of_posRoot_lt`
* `ODE.quarticDissipative_coeff_identities_of_roots`,
  `ODE.quarticDissipative_root_coeff_identities`, `ODE.quarticDissipative_quad_pos_identities`,
  `ODE.quarticDissipativePoly_eq_factor`, `ODE.eval_quarticDissipativePoly_eq_factor`,
  `ODE.quarticDissipative_partial_fraction_of_roots`, `ODE.quarticDissipative_partial_fraction`

## Formalization notes

None.
-/

public section

noncomputable section

open Polynomial Set

namespace ODE

section PolynomialAndRoots

/-- Normalized quartic polynomial `P(T) = T^4 + (K₁ / K₄) T - K₀ / K₄`. -/
def quarticDissipativePoly (K₄ K₁ K₀ : ℝ) : Polynomial ℝ :=
  X ^ 4 + C (K₁ / K₄) * X - C (K₀ / K₄)

/-- Definitional unfolding of `ODE.quarticDissipativePoly`. -/
theorem quarticDissipativePoly_def (K₄ K₁ K₀ : ℝ) :
    quarticDissipativePoly K₄ K₁ K₀ = X ^ 4 + C (K₁ / K₄) * X - C (K₀ / K₄) := by rfl

/-- Evaluation of `ODE.quarticDissipativePoly` at `T : ℝ`. -/
@[simp, grind =]
theorem eval_quarticDissipativePoly (K₄ K₁ K₀ T : ℝ) :
    (quarticDissipativePoly K₄ K₁ K₀).eval T = T ^ 4 + (K₁ / K₄) * T - K₀ / K₄ := by
  rw [quarticDissipativePoly_def]
  simp only [eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C]

/-- Derivative of `ODE.quarticDissipativePoly` evaluated at `T : ℝ`. -/
@[simp, grind =]
theorem eval_derivative_quarticDissipativePoly (K₄ K₁ K₀ T : ℝ) :
    (quarticDissipativePoly K₄ K₁ K₀).derivative.eval T = 4 * T ^ 3 + K₁ / K₄ := by
  rw [quarticDissipativePoly_def]
  simp only [derivative_sub, derivative_add, derivative_X_pow, derivative_mul, derivative_C,
    zero_mul, zero_add, derivative_X, mul_one, sub_zero, eval_add, eval_mul, eval_pow,
    eval_X, eval_C]
  ring

/-- Right-hand side `-K₄ T^4 - K₁ T + K₀` of the quartic dissipative ODE. -/
def quarticDissipativeRHS (K₄ K₁ K₀ T : ℝ) : ℝ :=
  -K₄ * T ^ 4 - K₁ * T + K₀

/-- Definitional unfolding of `ODE.quarticDissipativeRHS`. -/
theorem quarticDissipativeRHS_def (K₄ K₁ K₀ T : ℝ) :
    quarticDissipativeRHS K₄ K₁ K₀ T = -K₄ * T ^ 4 - K₁ * T + K₀ := by rfl

/-- Relating the ODE vector field to `-K₄ * P(T)` when `K₄ ≠ 0`. -/
theorem neg_mul_eval_quarticDissipativePoly {K₄ : ℝ} (hK₄ : K₄ ≠ 0) (K₁ K₀ T : ℝ) :
    -K₄ * (quarticDissipativePoly K₄ K₁ K₀).eval T = quarticDissipativeRHS K₄ K₁ K₀ T := by
  rw [eval_quarticDissipativePoly, quarticDissipativeRHS_def]
  field_simp
  ring

private lemma hasStrictDerivAt_eval_quarticDissipativePoly (K₄ K₁ K₀ T : ℝ) :
    HasStrictDerivAt (fun x : ℝ ↦ (quarticDissipativePoly K₄ K₁ K₀).eval x)
      (4 * T ^ 3 + K₁ / K₄) T := by
  simpa only [eval_derivative_quarticDissipativePoly] using
    (quarticDissipativePoly K₄ K₁ K₀).hasStrictDerivAt T

private lemma continuous_eval_quarticDissipativePoly (K₄ K₁ K₀ : ℝ) :
    Continuous (fun x : ℝ ↦ (quarticDissipativePoly K₄ K₁ K₀).eval x) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (hasStrictDerivAt_eval_quarticDissipativePoly K₄ K₁ K₀ x).hasDerivAt.continuousAt

/-- Strict convexity of `T ↦ (quarticDissipativePoly K₄ K₁ K₀).eval T` on `ℝ`. -/
theorem strictConvexOn_eval_quarticDissipativePoly (K₄ K₁ K₀ : ℝ) :
    StrictConvexOn ℝ univ (fun x : ℝ ↦ (quarticDissipativePoly K₄ K₁ K₀).eval x) := by
  have hderiv : deriv (fun x : ℝ ↦ (quarticDissipativePoly K₄ K₁ K₀).eval x) =
      fun x : ℝ ↦ 4 * x ^ 3 + K₁ / K₄ := by
    ext x
    exact (hasStrictDerivAt_eval_quarticDissipativePoly K₄ K₁ K₀ x).hasDerivAt.deriv
  have hmono : StrictMono (deriv (fun x : ℝ ↦ (quarticDissipativePoly K₄ K₁ K₀).eval x)) := by
    rw [hderiv]
    exact ((Odd.strictMono_pow (by decide)).const_mul (by norm_num)).add_const (K₁ / K₄)
  exact StrictMonoOn.strictConvexOn_of_deriv convex_univ
    (continuous_eval_quarticDissipativePoly K₄ K₁ K₀).continuousOn
    (by rw [interior_univ]; exact hmono.strictMonoOn _)

private lemma secant_lt_secant_eval {K₄ K₁ K₀ a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ((quarticDissipativePoly K₄ K₁ K₀).eval b - (quarticDissipativePoly K₄ K₁ K₀).eval a) /
        (b - a) <
      ((quarticDissipativePoly K₄ K₁ K₀).eval c - (quarticDissipativePoly K₄ K₁ K₀).eval b) /
        (c - b) := by
  let f : ℝ → ℝ := fun x ↦ (quarticDissipativePoly K₄ K₁ K₀).eval x
  have hc := continuous_eval_quarticDissipativePoly K₄ K₁ K₀
  have hd : ∀ x : ℝ, HasDerivAt f (4 * x ^ 3 + K₁ / K₄) x :=
    fun x ↦ (hasStrictDerivAt_eval_quarticDissipativePoly K₄ K₁ K₀ x).hasDerivAt
  obtain ⟨ξ₁, hξ₁, hs₁⟩ := exists_hasDerivAt_eq_slope f _ hab hc.continuousOn fun x _ ↦ hd x
  obtain ⟨ξ₂, hξ₂, hs₂⟩ := exists_hasDerivAt_eq_slope f _ hbc hc.continuousOn fun x _ ↦ hd x
  rw [← hs₁, ← hs₂]
  linarith [Odd.strictMono_pow (by decide : Odd 3) (hξ₁.2.trans hξ₂.1)]

private lemma eval_zero_neg {K₄ K₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ) :
    (quarticDissipativePoly K₄ K₁ K₀).eval 0 < 0 := by
  rw [eval_quarticDissipativePoly]
  linarith [div_pos hK₀ hK₄]

private lemma eval_large_pos {K₄ K₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ) :
    let M : ℝ := 1 + |K₁| / K₄ + K₀ / K₄
    1 ≤ M ∧ 0 < (quarticDissipativePoly K₄ K₁ K₀).eval M ∧
      0 < (quarticDissipativePoly K₄ K₁ K₀).eval (-M) := by
  intro M
  have hM1 : 1 ≤ M := by
    have : 0 ≤ |K₁| / K₄ + K₀ / K₄ := by positivity
    dsimp [M]
    linarith
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  have hMsq1 : 1 ≤ M ^ 2 := by nlinarith
  have hMsq : M ^ 2 ≤ M ^ 4 := by nlinarith [sq_nonneg M]
  have hbound : (|K₁| / K₄) * M + K₀ / K₄ ≤ (M - 1) * M := by
    have h1 : |K₁| / K₄ + K₀ / K₄ = M - 1 := by dsimp [M]; ring
    have h2 : K₀ / K₄ ≤ (K₀ / K₄) * M :=
      le_mul_of_one_le_right (div_nonneg hK₀.le hK₄.le) hM1
    nlinarith
  have hkey : (|K₁| / K₄) * M + K₀ / K₄ < M ^ 4 := by nlinarith
  have habs : |K₁ / K₄ * M| = (|K₁| / K₄) * M := by
    rw [abs_mul, abs_div, abs_of_pos hK₄, abs_of_pos hMpos]
  rw [eval_quarticDissipativePoly, eval_quarticDissipativePoly]
  have h1 : -(K₁ / K₄ * M) ≤ |K₁ / K₄ * M| := neg_le_abs _
  have h2 : K₁ / K₄ * M ≤ |K₁ / K₄ * M| := le_abs_self _
  have h3 : (-M) ^ 4 = M ^ 4 := by ring
  exact ⟨hM1, by linarith, by linarith⟩

/-- Existence and uniqueness of a strictly positive root `r > 0` of
`quarticDissipativePoly K₄ K₁ K₀` when `K₄ > 0, K₀ > 0`. -/
theorem existsUnique_posRoot_quarticDissipativePoly {K₄ K₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) :
    ∃! r : ℝ, 0 < r ∧ (quarticDissipativePoly K₄ K₁ K₀).eval r = 0 := by
  obtain ⟨hM1, hM, _⟩ := eval_large_pos hK₄ hK₀ K₁
  have h0 := eval_zero_neg hK₄ hK₀ K₁
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc (zero_le_one.trans hM1)
    (continuous_eval_quarticDissipativePoly K₄ K₁ K₀).continuousOn ⟨h0.le, hM.le⟩
  dsimp only at hr_eq
  have hr_pos : 0 < r := lt_of_le_of_ne hr_mem.1 fun h ↦ by subst h; linarith
  refine ⟨r, ⟨hr_pos, hr_eq⟩, fun r' ⟨hr'_pos, hr'_eq⟩ ↦ by_contra fun hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs := secant_lt_secant_eval (K₄ := K₄) (K₁ := K₁) (K₀ := K₀) hr'_pos hlt
    simp only [hr'_eq, hr_eq, sub_self, zero_div, zero_sub, sub_zero] at hs
    linarith [div_pos (neg_pos.mpr h0) hr'_pos]
  · have hs := secant_lt_secant_eval (K₄ := K₄) (K₁ := K₁) (K₀ := K₀) hr_pos hgt
    simp only [hr_eq, hr'_eq, sub_self, zero_div, zero_sub, sub_zero] at hs
    linarith [div_pos (neg_pos.mpr h0) hr_pos]

/-- Existence and uniqueness of a strictly negative root `r < 0` of
`quarticDissipativePoly K₄ K₁ K₀` when `K₄ > 0, K₀ > 0`. -/
theorem existsUnique_negRoot_quarticDissipativePoly {K₄ K₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) :
    ∃! r : ℝ, r < 0 ∧ (quarticDissipativePoly K₄ K₁ K₀).eval r = 0 := by
  obtain ⟨hM1, _, hnegM⟩ := eval_large_pos hK₄ hK₀ K₁
  have h0 := eval_zero_neg hK₄ hK₀ K₁
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' (neg_nonpos.mpr (zero_le_one.trans hM1))
    (continuous_eval_quarticDissipativePoly K₄ K₁ K₀).continuousOn ⟨h0.le, hnegM.le⟩
  dsimp only at hr_eq
  have hr_neg : r < 0 := lt_of_le_of_ne hr_mem.2 fun h ↦ by subst h; linarith
  refine ⟨r, ⟨hr_neg, hr_eq⟩, fun r' ⟨hr'_neg, hr'_eq⟩ ↦ by_contra fun hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs := secant_lt_secant_eval (K₄ := K₄) (K₁ := K₁) (K₀ := K₀) hlt hr_neg
    simp only [hr'_eq, hr_eq, sub_self, zero_div, sub_zero, zero_sub] at hs
    linarith [div_neg_of_neg_of_pos h0 (neg_pos.mpr hr_neg)]
  · have hs := secant_lt_secant_eval (K₄ := K₄) (K₁ := K₁) (K₀ := K₀) hgt hr'_neg
    simp only [hr_eq, hr'_eq, sub_self, zero_div, sub_zero, zero_sub] at hs
    linarith [div_neg_of_neg_of_pos h0 (neg_pos.mpr hr'_neg)]

/-- Unique strictly positive root `s₁ > 0` of `quarticDissipativePoly K₄ K₁ K₀`. -/
def quarticDissipativePosRoot (K₄ K₁ K₀ : ℝ) : ℝ :=
  @dite ℝ (0 < K₄ ∧ 0 < K₀) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_posRoot_quarticDissipativePoly h.1 h.2 K₁).choose)
    (fun _ ↦ 0)

/-- Definitional unfolding of `ODE.quarticDissipativePosRoot`. -/
theorem quarticDissipativePosRoot_def (K₄ K₁ K₀ : ℝ) :
    quarticDissipativePosRoot K₄ K₁ K₀ =
      @dite ℝ (0 < K₄ ∧ 0 < K₀) (Classical.propDecidable _)
        (fun h ↦ (existsUnique_posRoot_quarticDissipativePoly h.1 h.2 K₁).choose)
        (fun _ ↦ 0) := by rfl

/-- Unique strictly negative root `-s₂ < 0` of `quarticDissipativePoly K₄ K₁ K₀`. -/
def quarticDissipativeNegRoot (K₄ K₁ K₀ : ℝ) : ℝ :=
  @dite ℝ (0 < K₄ ∧ 0 < K₀) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_negRoot_quarticDissipativePoly h.1 h.2 K₁).choose)
    (fun _ ↦ 0)

/-- Definitional unfolding of `ODE.quarticDissipativeNegRoot`. -/
theorem quarticDissipativeNegRoot_def (K₄ K₁ K₀ : ℝ) :
    quarticDissipativeNegRoot K₄ K₁ K₀ =
      @dite ℝ (0 < K₄ ∧ 0 < K₀) (Classical.propDecidable _)
        (fun h ↦ (existsUnique_negRoot_quarticDissipativePoly h.1 h.2 K₁).choose)
        (fun _ ↦ 0) := by rfl

/-- Positive magnitude `s₂ = -quarticDissipativeNegRoot K₄ K₁ K₀ > 0` of the negative root. -/
def quarticDissipativeNegRootMag (K₄ K₁ K₀ : ℝ) : ℝ :=
  -quarticDissipativeNegRoot K₄ K₁ K₀

/-- Definitional unfolding of `ODE.quarticDissipativeNegRootMag`. -/
theorem quarticDissipativeNegRootMag_def (K₄ K₁ K₀ : ℝ) :
    quarticDissipativeNegRootMag K₄ K₁ K₀ = -quarticDissipativeNegRoot K₄ K₁ K₀ := by rfl

/-- Strict positivity of `ODE.quarticDissipativePosRoot`. -/
theorem quarticDissipativePosRoot_pos {K₄ K₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ) :
    0 < quarticDissipativePosRoot K₄ K₁ K₀ := by
  dsimp only [quarticDissipativePosRoot]
  split_ifs with h
  · exact (existsUnique_posRoot_quarticDissipativePoly h.1 h.2 K₁).choose_spec.1.1
  · exact False.elim (h ⟨hK₄, hK₀⟩)

/-- `quarticDissipativePoly` vanishes at `ODE.quarticDissipativePosRoot`. -/
theorem eval_quarticDissipativePosRoot {K₄ K₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ) :
    (quarticDissipativePoly K₄ K₁ K₀).eval (quarticDissipativePosRoot K₄ K₁ K₀) = 0 := by
  dsimp only [quarticDissipativePosRoot]
  split_ifs with h
  · exact (existsUnique_posRoot_quarticDissipativePoly h.1 h.2 K₁).choose_spec.1.2
  · exact False.elim (h ⟨hK₄, hK₀⟩)

/-- Characterization of `ODE.quarticDissipativePosRoot` as the unique positive root. -/
theorem quarticDissipativePosRoot_eq_iff {K₄ K₀ r : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (hr : 0 < r) (K₁ : ℝ) :
    (quarticDissipativePoly K₄ K₁ K₀).eval r = 0 ↔
      r = quarticDissipativePosRoot K₄ K₁ K₀ := by
  refine ⟨fun hev ↦ ?_, fun h ↦ h ▸ eval_quarticDissipativePosRoot hK₄ hK₀ K₁⟩
  dsimp only [quarticDissipativePosRoot]
  split_ifs with h
  · exact (existsUnique_posRoot_quarticDissipativePoly h.1 h.2 K₁).choose_spec.2 r ⟨hr, hev⟩
  · exact False.elim (h ⟨hK₄, hK₀⟩)

/-- Steady-state identity `K₄ s₁^4 + K₁ s₁ = K₀` for `s₁ = quarticDissipativePosRoot`. -/
theorem quarticDissipative_posRoot_eq {K₄ K₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ) :
    K₄ * quarticDissipativePosRoot K₄ K₁ K₀ ^ 4 +
        K₁ * quarticDissipativePosRoot K₄ K₁ K₀ = K₀ := by
  have hev := eval_quarticDissipativePosRoot hK₄ hK₀ K₁
  rw [eval_quarticDissipativePoly] at hev
  have hne : K₄ ≠ 0 := hK₄.ne'
  have hid : K₄ * (quarticDissipativePosRoot K₄ K₁ K₀ ^ 4 +
      K₁ / K₄ * quarticDissipativePosRoot K₄ K₁ K₀ - K₀ / K₄) =
      K₄ * quarticDissipativePosRoot K₄ K₁ K₀ ^ 4 +
        K₁ * quarticDissipativePosRoot K₄ K₁ K₀ - K₀ := by
    field_simp
  rw [hev, mul_zero] at hid
  linarith

/-- Strict negativity of `ODE.quarticDissipativeNegRoot`. -/
theorem quarticDissipativeNegRoot_neg {K₄ K₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ) :
    quarticDissipativeNegRoot K₄ K₁ K₀ < 0 := by
  dsimp only [quarticDissipativeNegRoot]
  split_ifs with h
  · exact (existsUnique_negRoot_quarticDissipativePoly h.1 h.2 K₁).choose_spec.1.1
  · exact False.elim (h ⟨hK₄, hK₀⟩)

/-- `quarticDissipativePoly` vanishes at `ODE.quarticDissipativeNegRoot`. -/
theorem eval_quarticDissipativeNegRoot {K₄ K₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ) :
    (quarticDissipativePoly K₄ K₁ K₀).eval (quarticDissipativeNegRoot K₄ K₁ K₀) = 0 := by
  dsimp only [quarticDissipativeNegRoot]
  split_ifs with h
  · exact (existsUnique_negRoot_quarticDissipativePoly h.1 h.2 K₁).choose_spec.1.2
  · exact False.elim (h ⟨hK₄, hK₀⟩)

/-- Characterization of `ODE.quarticDissipativeNegRoot` as the unique negative root. -/
theorem quarticDissipativeNegRoot_eq_iff {K₄ K₀ r : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (hr : r < 0) (K₁ : ℝ) :
    (quarticDissipativePoly K₄ K₁ K₀).eval r = 0 ↔
      r = quarticDissipativeNegRoot K₄ K₁ K₀ := by
  refine ⟨fun hev ↦ ?_, fun h ↦ h ▸ eval_quarticDissipativeNegRoot hK₄ hK₀ K₁⟩
  dsimp only [quarticDissipativeNegRoot]
  split_ifs with h
  · exact (existsUnique_negRoot_quarticDissipativePoly h.1 h.2 K₁).choose_spec.2 r ⟨hr, hev⟩
  · exact False.elim (h ⟨hK₄, hK₀⟩)

/-- Strict positivity of `ODE.quarticDissipativeNegRootMag` (`s₂ > 0`). -/
theorem quarticDissipativeNegRootMag_pos {K₄ K₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ) :
    0 < quarticDissipativeNegRootMag K₄ K₁ K₀ :=
  neg_pos.mpr (quarticDissipativeNegRoot_neg hK₄ hK₀ K₁)

/-- Polynomial equation `K₄ s₂^4 - K₁ s₂ = K₀` for `s₂ = quarticDissipativeNegRootMag`. -/
theorem quarticDissipative_negRootMag_eq {K₄ K₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ) :
    K₄ * quarticDissipativeNegRootMag K₄ K₁ K₀ ^ 4 -
        K₁ * quarticDissipativeNegRootMag K₄ K₁ K₀ = K₀ := by
  have hev := eval_quarticDissipativeNegRoot hK₄ hK₀ K₁
  have hneg : quarticDissipativeNegRoot K₄ K₁ K₀ = -quarticDissipativeNegRootMag K₄ K₁ K₀ := by
    rw [quarticDissipativeNegRootMag_def, neg_neg]
  rw [eval_quarticDissipativePoly, hneg] at hev
  have hne : K₄ ≠ 0 := hK₄.ne'
  have hid : K₄ * ((-quarticDissipativeNegRootMag K₄ K₁ K₀) ^ 4 +
      K₁ / K₄ * (-quarticDissipativeNegRootMag K₄ K₁ K₀) - K₀ / K₄) =
      K₄ * quarticDissipativeNegRootMag K₄ K₁ K₀ ^ 4 -
        K₁ * quarticDissipativeNegRootMag K₄ K₁ K₀ - K₀ := by
    field_simp
    ring
  rw [hev, mul_zero] at hid
  linarith

/-- Every `T ≥ 0` satisfies `T > -s₂`. -/
theorem quarticDissipativeNegRoot_lt_of_nonneg {K₄ K₀ T : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (hT : 0 ≤ T) (K₁ : ℝ) :
    quarticDissipativeNegRoot K₄ K₁ K₀ < T :=
  (quarticDissipativeNegRoot_neg hK₄ hK₀ K₁).trans_le hT

/-- On `(-s₂, s₁)`, `(quarticDissipativePoly K₄ K₁ K₀).eval T < 0`. -/
theorem eval_quarticDissipativePoly_neg_of_Ioo {K₄ K₀ T : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hlo : quarticDissipativeNegRoot K₄ K₁ K₀ < T)
    (hhi : T < quarticDissipativePosRoot K₄ K₁ K₀) :
    (quarticDissipativePoly K₄ K₁ K₀).eval T < 0 := by
  let s₁ := quarticDissipativePosRoot K₄ K₁ K₀
  let r₂ := quarticDissipativeNegRoot K₄ K₁ K₀
  have hne : s₁ - r₂ ≠ 0 := sub_ne_zero.mpr (hlo.trans hhi).ne'
  have ht : ((s₁ - T) / (s₁ - r₂)) • r₂ + ((T - r₂) / (s₁ - r₂)) • s₁ = T := by
    simp only [smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]
    ring
  have hsum : (s₁ - T) / (s₁ - r₂) + (T - r₂) / (s₁ - r₂) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self hne]
  have hconv := (strictConvexOn_eval_quarticDissipativePoly K₄ K₁ K₀).2 (mem_univ r₂)
    (mem_univ s₁) (hlo.trans hhi).ne (div_pos (sub_pos.mpr hhi) (sub_pos.mpr (hlo.trans hhi)))
    (div_pos (sub_pos.mpr hlo) (sub_pos.mpr (hlo.trans hhi))) hsum
  rw [ht] at hconv
  have h0r₂ : (quarticDissipativePoly K₄ K₁ K₀).eval r₂ = 0 :=
    eval_quarticDissipativeNegRoot hK₄ hK₀ K₁
  have h0s₁ : (quarticDissipativePoly K₄ K₁ K₀).eval s₁ = 0 :=
    eval_quarticDissipativePosRoot hK₄ hK₀ K₁
  simpa only [smul_eq_mul, h0r₂, h0s₁, mul_zero, add_zero] using hconv

/-- For `T < -s₂`, `(quarticDissipativePoly K₄ K₁ K₀).eval T > 0`. -/
theorem eval_quarticDissipativePoly_pos_of_lt_negRoot {K₄ K₀ T : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hT : T < quarticDissipativeNegRoot K₄ K₁ K₀) :
    0 < (quarticDissipativePoly K₄ K₁ K₀).eval T := by
  have hr₂_neg := quarticDissipativeNegRoot_neg hK₄ hK₀ K₁
  have hsec := secant_lt_secant_eval (K₄ := K₄) (K₁ := K₁) (K₀ := K₀) hT hr₂_neg
  rw [eval_quarticDissipativeNegRoot hK₄ hK₀ K₁, zero_sub, sub_zero] at hsec
  have hrhs : (quarticDissipativePoly K₄ K₁ K₀).eval 0 /
      (0 - quarticDissipativeNegRoot K₄ K₁ K₀) < 0 :=
    div_neg_of_neg_of_pos (eval_zero_neg hK₄ hK₀ K₁) (by linarith)
  by_contra hle
  push Not at hle
  linarith [div_nonneg (neg_nonneg.mpr hle) (sub_pos.mpr hT).le, hsec.trans hrhs]

/-- For `T > s₁`, `(quarticDissipativePoly K₄ K₁ K₀).eval T > 0`. -/
theorem eval_quarticDissipativePoly_pos_of_posRoot_lt {K₄ K₀ T : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hT : quarticDissipativePosRoot K₄ K₁ K₀ < T) :
    0 < (quarticDissipativePoly K₄ K₁ K₀).eval T := by
  have hs₁_pos := quarticDissipativePosRoot_pos hK₄ hK₀ K₁
  have hsec := secant_lt_secant_eval (K₄ := K₄) (K₁ := K₁) (K₀ := K₀) hs₁_pos hT
  simp only [eval_quarticDissipativePosRoot hK₄ hK₀ K₁, sub_zero, zero_sub] at hsec
  have hlhs : 0 < -((quarticDissipativePoly K₄ K₁ K₀).eval 0) /
      quarticDissipativePosRoot K₄ K₁ K₀ :=
    div_pos (neg_pos.mpr (eval_zero_neg hK₄ hK₀ K₁)) hs₁_pos
  by_contra hle
  push Not at hle
  linarith [div_nonpos_of_nonpos_of_nonneg hle (sub_pos.mpr hT).le, hlhs.trans hsec]

/-- Real roots of `quarticDissipativePoly K₄ K₁ K₀` are precisely `-s₂` and `s₁`. -/
theorem eval_quarticDissipativePoly_eq_zero_iff {K₄ K₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ T : ℝ) :
    (quarticDissipativePoly K₄ K₁ K₀).eval T = 0 ↔
      T = quarticDissipativeNegRoot K₄ K₁ K₀ ∨ T = quarticDissipativePosRoot K₄ K₁ K₀ := by
  refine ⟨fun hev ↦ ?_, ?_⟩
  · rcases lt_trichotomy T (quarticDissipativeNegRoot K₄ K₁ K₀) with hlt | rfl | hgt
    · linarith [eval_quarticDissipativePoly_pos_of_lt_negRoot hK₄ hK₀ K₁ hlt]
    · exact Or.inl rfl
    · rcases lt_trichotomy T (quarticDissipativePosRoot K₄ K₁ K₀) with hlt' | rfl | hgt'
      · linarith [eval_quarticDissipativePoly_neg_of_Ioo hK₄ hK₀ K₁ hgt hlt']
      · exact Or.inr rfl
      · linarith [eval_quarticDissipativePoly_pos_of_posRoot_lt hK₄ hK₀ K₁ hgt']
  · rintro (rfl | rfl)
    · exact eval_quarticDissipativeNegRoot hK₄ hK₀ K₁
    · exact eval_quarticDissipativePosRoot hK₄ hK₀ K₁

/-- Negativity characterization: `P.eval T < 0 ↔ -s₂ < T ∧ T < s₁`. -/
theorem eval_quarticDissipativePoly_neg_iff {K₄ K₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ T : ℝ) :
    (quarticDissipativePoly K₄ K₁ K₀).eval T < 0 ↔
      quarticDissipativeNegRoot K₄ K₁ K₀ < T ∧ T < quarticDissipativePosRoot K₄ K₁ K₀ := by
  refine ⟨fun hneg ↦ ?_,
    fun ⟨hlo, hhi⟩ ↦ eval_quarticDissipativePoly_neg_of_Ioo hK₄ hK₀ K₁ hlo hhi⟩
  rcases lt_trichotomy T (quarticDissipativeNegRoot K₄ K₁ K₀) with hlt | rfl | hgt
  · linarith [eval_quarticDissipativePoly_pos_of_lt_negRoot hK₄ hK₀ K₁ hlt]
  · linarith [eval_quarticDissipativeNegRoot hK₄ hK₀ K₁]
  · rcases lt_trichotomy T (quarticDissipativePosRoot K₄ K₁ K₀) with hlt' | rfl | hgt'
    · exact ⟨hgt, hlt'⟩
    · linarith [eval_quarticDissipativePosRoot hK₄ hK₀ K₁]
    · linarith [eval_quarticDissipativePoly_pos_of_posRoot_lt hK₄ hK₀ K₁ hgt']

/-- Positivity characterization: `0 < P.eval T ↔ T < -s₂ ∨ s₁ < T`. -/
theorem eval_quarticDissipativePoly_pos_iff {K₄ K₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ T : ℝ) :
    0 < (quarticDissipativePoly K₄ K₁ K₀).eval T ↔
      T < quarticDissipativeNegRoot K₄ K₁ K₀ ∨ quarticDissipativePosRoot K₄ K₁ K₀ < T := by
  refine ⟨fun hpos ↦ ?_, ?_⟩
  · rcases lt_trichotomy T (quarticDissipativeNegRoot K₄ K₁ K₀) with hlt | rfl | hgt
    · exact Or.inl hlt
    · linarith [eval_quarticDissipativeNegRoot hK₄ hK₀ K₁]
    · rcases lt_trichotomy T (quarticDissipativePosRoot K₄ K₁ K₀) with hlt' | rfl | hgt'
      · linarith [eval_quarticDissipativePoly_neg_of_Ioo hK₄ hK₀ K₁ hgt hlt']
      · linarith [eval_quarticDissipativePosRoot hK₄ hK₀ K₁]
      · exact Or.inr hgt'
  · rintro (hlt | hgt)
    · exact eval_quarticDissipativePoly_pos_of_lt_negRoot hK₄ hK₀ K₁ hlt
    · exact eval_quarticDissipativePoly_pos_of_posRoot_lt hK₄ hK₀ K₁ hgt

/-- Equivalence `s₁ ≤ Tmax ↔ K₀ ≤ K₄ * Tmax^4 + K₁ * Tmax` for `Tmax ≥ 0`. -/
theorem quarticDissipativePosRoot_le_iff {K₄ K₀ Tmax : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (hTmax : 0 ≤ Tmax) (K₁ : ℝ) :
    quarticDissipativePosRoot K₄ K₁ K₀ ≤ Tmax ↔ K₀ ≤ K₄ * Tmax ^ 4 + K₁ * Tmax := by
  have hr₂ := quarticDissipativeNegRoot_lt_of_nonneg hK₄ hK₀ hTmax K₁
  have hiff : quarticDissipativePosRoot K₄ K₁ K₀ ≤ Tmax ↔
      0 ≤ (quarticDissipativePoly K₄ K₁ K₀).eval Tmax := by
    refine ⟨fun hle ↦ ?_, fun hge ↦ by_contra fun hlt ↦ by
      linarith [eval_quarticDissipativePoly_neg_of_Ioo hK₄ hK₀ K₁ hr₂ (not_le.mp hlt)]⟩
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [← hEq, eval_quarticDissipativePosRoot hK₄ hK₀ K₁]
    · exact (eval_quarticDissipativePoly_pos_of_posRoot_lt hK₄ hK₀ K₁ hlt).le
  rw [hiff, eval_quarticDissipativePoly]
  have hne : K₄ ≠ 0 := hK₄.ne'
  have hid : K₄ * (Tmax ^ 4 + K₁ / K₄ * Tmax - K₀ / K₄) =
      K₄ * Tmax ^ 4 + K₁ * Tmax - K₀ := by
    field_simp
  exact ⟨fun h ↦ by linarith [mul_nonneg hK₄.le h], fun h ↦
    nonneg_of_mul_nonneg_right (by linarith) hK₄⟩

/-- Strict equivalence `s₁ < Tmax ↔ K₀ < K₄ * Tmax^4 + K₁ * Tmax` for `Tmax ≥ 0`. -/
theorem quarticDissipativePosRoot_lt_iff {K₄ K₀ Tmax : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (hTmax : 0 ≤ Tmax) (K₁ : ℝ) :
    quarticDissipativePosRoot K₄ K₁ K₀ < Tmax ↔ K₀ < K₄ * Tmax ^ 4 + K₁ * Tmax := by
  have hr₂ := quarticDissipativeNegRoot_lt_of_nonneg hK₄ hK₀ hTmax K₁
  have hiff : quarticDissipativePosRoot K₄ K₁ K₀ < Tmax ↔
      0 < (quarticDissipativePoly K₄ K₁ K₀).eval Tmax := by
    rw [eval_quarticDissipativePoly_pos_iff hK₄ hK₀]
    exact ⟨Or.inr, fun h ↦ h.resolve_left (not_lt.mpr hr₂.le)⟩
  rw [hiff, eval_quarticDissipativePoly]
  have hne : K₄ ≠ 0 := hK₄.ne'
  have hid : K₄ * (Tmax ^ 4 + K₁ / K₄ * Tmax - K₀ / K₄) =
      K₄ * Tmax ^ 4 + K₁ * Tmax - K₀ := by
    field_simp
  exact ⟨fun h ↦ by linarith [mul_pos hK₄ h], fun h ↦ pos_of_mul_pos_right (by linarith) hK₄.le⟩

/-- Open lower-threshold equivalence `-s₂ < T ↔ 0 < T ∨ K₄ * T^4 + K₁ * T < K₀`. -/
theorem quarticDissipativeNegRoot_lt_iff {K₄ K₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ T : ℝ) :
    quarticDissipativeNegRoot K₄ K₁ K₀ < T ↔ 0 < T ∨ K₄ * T ^ 4 + K₁ * T < K₀ := by
  have hne : K₄ ≠ 0 := hK₄.ne'
  have hid : K₄ * (quarticDissipativePoly K₄ K₁ K₀).eval T =
      K₄ * T ^ 4 + K₁ * T - K₀ := by
    rw [eval_quarticDissipativePoly]
    field_simp
  constructor
  · intro hlo
    rcases lt_or_ge 0 T with hpos | hnonpos
    · exact Or.inl hpos
    · right
      have hhi : T < quarticDissipativePosRoot K₄ K₁ K₀ :=
        hnonpos.trans_lt (quarticDissipativePosRoot_pos hK₄ hK₀ K₁)
      have hneg : (quarticDissipativePoly K₄ K₁ K₀).eval T < 0 :=
        eval_quarticDissipativePoly_neg_of_Ioo hK₄ hK₀ K₁ hlo hhi
      linarith [mul_neg_of_pos_of_neg hK₄ hneg]
  · rintro (hpos | hlt)
    · exact quarticDissipativeNegRoot_lt_of_nonneg hK₄ hK₀ hpos.le K₁
    · have hneg : (quarticDissipativePoly K₄ K₁ K₀).eval T < 0 :=
        neg_of_mul_neg_right (by linarith) hK₄.le
      exact ((eval_quarticDissipativePoly_neg_iff hK₄ hK₀ K₁ T).mp hneg).1

/-- On `(-s₂, s₁)`, the quartic dissipative vector field is strictly positive. -/
theorem quarticDissipativeRHS_pos_of_lt_posRoot {K₄ K₀ T : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hlo : quarticDissipativeNegRoot K₄ K₁ K₀ < T)
    (hhi : T < quarticDissipativePosRoot K₄ K₁ K₀) :
    0 < quarticDissipativeRHS K₄ K₁ K₀ T := by
  rw [← neg_mul_eval_quarticDissipativePoly hK₄.ne']
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos hK₄)
    (eval_quarticDissipativePoly_neg_of_Ioo hK₄ hK₀ K₁ hlo hhi)

/-- Above `s₁`, the quartic dissipative vector field is strictly negative. -/
theorem quarticDissipativeRHS_neg_of_posRoot_lt {K₄ K₀ T : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hhi : quarticDissipativePosRoot K₄ K₁ K₀ < T) :
    quarticDissipativeRHS K₄ K₁ K₀ T < 0 := by
  rw [← neg_mul_eval_quarticDissipativePoly hK₄.ne']
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hK₄)
    (eval_quarticDissipativePoly_pos_of_posRoot_lt hK₄ hK₀ K₁ hhi)

/-- Coefficient identities `K₁ = K₄ (s₂ - s₁) (s₁^2 + s₂^2)` and
`K₀ = K₄ (s₁^2 - s₁ s₂ + s₂^2) s₁ s₂` for positive roots `(s₁, s₂)`. -/
theorem quarticDissipative_coeff_identities_of_roots {K₄ K₁ K₀ s₁ s₂ : ℝ} (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂) (h1 : K₄ * s₁ ^ 4 + K₁ * s₁ = K₀) (h2 : K₄ * s₂ ^ 4 - K₁ * s₂ = K₀) :
    K₁ = K₄ * (s₂ - s₁) * (s₁ ^ 2 + s₂ ^ 2) ∧
      K₀ = K₄ * (s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2) * s₁ * s₂ := by
  have hK₁ : K₁ = K₄ * (s₂ - s₁) * (s₁ ^ 2 + s₂ ^ 2) :=
    mul_right_cancel₀ (add_pos hs₁ hs₂).ne'
      (by
        have : K₁ * (s₁ + s₂) = K₄ * (s₂ ^ 4 - s₁ ^ 4) := by linarith
        rw [this]
        ring)
  exact ⟨hK₁, by rw [← h1, hK₁]; ring⟩

/-- Coefficient identities specialized to `quarticDissipativePosRoot` and
`quarticDissipativeNegRootMag`. -/
theorem quarticDissipative_root_coeff_identities {K₄ K₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) :
    let s₁ := quarticDissipativePosRoot K₄ K₁ K₀
    let s₂ := quarticDissipativeNegRootMag K₄ K₁ K₀
    K₁ = K₄ * (s₂ - s₁) * (s₁ ^ 2 + s₂ ^ 2) ∧
      K₀ = K₄ * (s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2) * s₁ * s₂ :=
  quarticDissipative_coeff_identities_of_roots (quarticDissipativePosRoot_pos hK₄ hK₀ K₁)
    (quarticDissipativeNegRootMag_pos hK₄ hK₀ K₁) (quarticDissipative_posRoot_eq hK₄ hK₀ K₁)
    (quarticDissipative_negRootMag_eq hK₄ hK₀ K₁)

/-- Strict positivity of `q`, `g₁`, `g₂`, `g₃ = 4 q - p^2`, and `T^2 - p T + q` for
`s₁, s₂ > 0`. -/
theorem quarticDissipative_quad_pos_identities {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    let p := s₂ - s₁
    let q := s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2
    let g₁ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2
    let g₂ := s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
    let g₃ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
    0 < q ∧ 0 < g₁ ∧ 0 < g₂ ∧ 0 < g₃ ∧ g₃ = 4 * q - p ^ 2 ∧
      (∀ T : ℝ, T ^ 2 - p * T + q = (T - p / 2) ^ 2 + g₃ / 4) ∧
      (∀ T : ℝ, 0 < T ^ 2 - p * T + q) := by
  intro p q g₁ g₂ g₃
  have hq : 0 < q := by
    have : q = (s₁ - s₂ / 2) ^ 2 + 3 / 4 * s₂ ^ 2 := by dsimp [q]; ring
    rw [this]
    positivity
  have hg₁ : 0 < g₁ := by
    have : g₁ = 2 * s₁ ^ 2 + (s₁ - s₂) ^ 2 := by dsimp [g₁]; ring
    rw [this]
    positivity
  have hg₂ : 0 < g₂ := by
    have : g₂ = 2 * s₂ ^ 2 + (s₁ - s₂) ^ 2 := by dsimp [g₂]; ring
    rw [this]
    positivity
  have hg₃ : 0 < g₃ := by
    have : g₃ = 2 * s₁ ^ 2 + 2 * s₂ ^ 2 + (s₁ - s₂) ^ 2 := by dsimp [g₃]; ring
    rw [this]
    positivity
  have hg₃_eq : g₃ = 4 * q - p ^ 2 := by dsimp [p, q, g₃]; ring
  have hsq : ∀ T : ℝ, T ^ 2 - p * T + q = (T - p / 2) ^ 2 + g₃ / 4 :=
    fun T ↦ by rw [hg₃_eq]; ring
  exact ⟨hq, hg₁, hg₂, hg₃, hg₃_eq, hsq, fun T ↦ by rw [hsq T]; positivity⟩

/-- Polynomial factorization `P(T) = (T - s₁)(T + s₂)(T^2 - p T + q)` in `Polynomial ℝ`. -/
theorem quarticDissipativePoly_eq_factor {K₄ K₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ) :
    let s₁ := quarticDissipativePosRoot K₄ K₁ K₀
    let s₂ := quarticDissipativeNegRootMag K₄ K₁ K₀
    let p := s₂ - s₁
    let q := s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2
    quarticDissipativePoly K₄ K₁ K₀ =
      (X - C s₁) * (X + C s₂) * (X ^ 2 - C p * X + C q) := by
  intro s₁ s₂ p q
  obtain ⟨hK₁, hK₀'⟩ := quarticDissipative_root_coeff_identities hK₄ hK₀ K₁
  change K₁ = K₄ * (s₂ - s₁) * (s₁ ^ 2 + s₂ ^ 2) at hK₁
  change K₀ = K₄ * (s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2) * s₁ * s₂ at hK₀'
  have hne : K₄ ≠ 0 := hK₄.ne'
  have ha : K₁ / K₄ = (s₂ - s₁) * (s₁ ^ 2 + s₂ ^ 2) := by
    rw [hK₁]
    field_simp
  have hb : K₀ / K₄ = (s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2) * s₁ * s₂ := by
    rw [hK₀']
    field_simp
  rw [quarticDissipativePoly_def, ha, hb]
  dsimp only [p, q]
  simp only [C_mul, C_add, C_sub, C_pow]
  ring

/-- Pointwise factorization of `(quarticDissipativePoly K₄ K₁ K₀).eval T`. -/
theorem eval_quarticDissipativePoly_eq_factor {K₄ K₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ T : ℝ) :
    let s₁ := quarticDissipativePosRoot K₄ K₁ K₀
    let s₂ := quarticDissipativeNegRootMag K₄ K₁ K₀
    let p := s₂ - s₁
    let q := s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2
    (quarticDissipativePoly K₄ K₁ K₀).eval T = (T - s₁) * (T + s₂) * (T ^ 2 - p * T + q) := by
  dsimp only
  rw [quarticDissipativePoly_eq_factor hK₄ hK₀ K₁]
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C]

/-- Explicit partial fraction identity for `1 / ((T - s₁)(T + s₂)(T^2 - p T + q))`. -/
theorem quarticDissipative_partial_fraction_of_roots {s₁ s₂ T : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hTs₁ : T ≠ s₁) (hTs₂ : T ≠ -s₂) :
    let p := s₂ - s₁
    let q := s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2
    let g₁ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2
    let g₂ := s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
    1 / ((T - s₁) * (T + s₂) * (T ^ 2 - p * T + q)) =
      1 / ((s₁ + s₂) * g₁ * (T - s₁)) -
      1 / ((s₁ + s₂) * g₂ * (T + s₂)) -
      (p * (2 * T - p) + 2 * s₁ * s₂) / (g₁ * g₂ * (T ^ 2 - p * T + q)) := by
  intro p q g₁ g₂
  obtain ⟨-, hg₁pos, hg₂pos, -, -, -, hquad⟩ := quarticDissipative_quad_pos_identities hs₁ hs₂
  have h1 : T - s₁ ≠ 0 := sub_ne_zero.mpr hTs₁
  have h2 : T + s₂ ≠ 0 := fun h ↦ hTs₂ (by linarith)
  have hsum : s₁ + s₂ ≠ 0 := (add_pos hs₁ hs₂).ne'
  have hg₁ : g₁ ≠ 0 := hg₁pos.ne'
  have hg₂ : g₂ ≠ 0 := hg₂pos.ne'
  have hq : T ^ 2 - p * T + q ≠ 0 := (hquad T).ne'
  have hD0 : (T - s₁) * (T + s₂) * (T ^ 2 - p * T + q) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1 h2) hq
  have hD1 : (s₁ + s₂) * g₁ * (T - s₁) ≠ 0 := mul_ne_zero (mul_ne_zero hsum hg₁) h1
  have hD2 : (s₁ + s₂) * g₂ * (T + s₂) ≠ 0 := mul_ne_zero (mul_ne_zero hsum hg₂) h2
  have hD3 : g₁ * g₂ * (T ^ 2 - p * T + q) ≠ 0 := mul_ne_zero (mul_ne_zero hg₁ hg₂) hq
  rw [div_sub_div _ _ hD1 hD2, div_sub_div _ _ (mul_ne_zero hD1 hD2) hD3,
    div_eq_div_iff hD0 (mul_ne_zero (mul_ne_zero hD1 hD2) hD3)]
  dsimp only [p, q, g₁, g₂]
  ring

/-- Explicit partial fraction identity for `1 / (quarticDissipativePoly K₄ K₁ K₀).eval T`. -/
theorem quarticDissipative_partial_fraction {K₄ K₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ T : ℝ)
    (hTs₁ : T ≠ quarticDissipativePosRoot K₄ K₁ K₀)
    (hTs₂ : T ≠ quarticDissipativeNegRoot K₄ K₁ K₀) :
    let s₁ := quarticDissipativePosRoot K₄ K₁ K₀
    let s₂ := quarticDissipativeNegRootMag K₄ K₁ K₀
    let p := s₂ - s₁
    let q := s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2
    let g₁ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2
    let g₂ := s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
    1 / (quarticDissipativePoly K₄ K₁ K₀).eval T =
      1 / ((s₁ + s₂) * g₁ * (T - s₁)) -
      1 / ((s₁ + s₂) * g₂ * (T + s₂)) -
      (p * (2 * T - p) + 2 * s₁ * s₂) / (g₁ * g₂ * (T ^ 2 - p * T + q)) := by
  dsimp only
  rw [eval_quarticDissipativePoly_eq_factor hK₄ hK₀ K₁ T]
  exact quarticDissipative_partial_fraction_of_roots
    (quarticDissipativePosRoot_pos hK₄ hK₀ K₁)
    (quarticDissipativeNegRootMag_pos hK₄ hK₀ K₁) hTs₁
    (by rwa [quarticDissipativeNegRootMag_def, neg_neg])

end PolynomialAndRoots

end ODE
