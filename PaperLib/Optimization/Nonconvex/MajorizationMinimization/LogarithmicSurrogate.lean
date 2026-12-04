module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Logarithmic Concavity Surrogates and Alternating Minorization–Maximization

Foundational theory of first-order Taylor minorants for difference-of-concave (DC) logarithmic
ratio objectives and convergence of two-block alternating minorization–maximization (MM / AO)
algorithms.

## Main definitions

- `PaperLib.Optimization.logRatioObj`: logarithmic ratio objective
  `log_b (A x) - log_b (B x) - log_b (C x) + log_b (D x)`.
- `PaperLib.Optimization.logRatioSurrogate`: first-order Taylor minorant obtained by majorizing the
  subtracted concave terms `log_b (B x)` and `log_b (C x)` at an expansion point `xBar`.

## Main results

- **First-order concavity upper bounds for logarithms**:
  `PaperLib.Optimization.log_le_add_sub_div`, `PaperLib.Optimization.log_lt_add_sub_div`,
  `PaperLib.Optimization.log_eq_add_sub_div_iff`,
  `PaperLib.Optimization.logb_le_add_sub_div_mul_log`,
  `PaperLib.Optimization.logb_lt_add_sub_div_mul_log`, and
  `PaperLib.Optimization.logb_eq_add_sub_div_mul_log_iff`.
- **Log-ratio minorization and surrogate ascent**:
  `PaperLib.Optimization.logRatioObj_def`, `PaperLib.Optimization.logRatioSurrogate_def`,
  `PaperLib.Optimization.logRatioSurrogate_self`, `PaperLib.Optimization.logRatioSurrogate_le`,
  `PaperLib.Optimization.logRatioSurrogate_lt`, `PaperLib.Optimization.logRatioSurrogate_eq_iff`,
  `PaperLib.Optimization.logRatio_ascent_of_surrogate_le`,
  `PaperLib.Optimization.logRatio_strict_ascent_of_surrogate_lt`, and finite-sum extensions
  `PaperLib.Optimization.sum_logRatioSurrogate_self`,
  `PaperLib.Optimization.sum_logRatioSurrogate_le`, and
  `PaperLib.Optimization.sum_logRatio_ascent_of_surrogate_le`.
- **Two-block alternating minorization–maximization**:
  `PaperLib.Optimization.alternatingMM_feasible`, `PaperLib.Optimization.alternatingMM_step_le`,
  `PaperLib.Optimization.alternatingMM_monotone`,
  `PaperLib.Optimization.alternatingMM_tendsto_of_bddAbove_range`, and
  `PaperLib.Optimization.alternatingMM_tendsto`.

## References

- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`.
- Y. Nesterov, *Introductory Lectures on Convex Optimization*, Springer, 2004,
  `doi:10.1007/978-1-4419-8853-9`.
- D. R. Hunter and K. Lange, *A Tutorial on MM Algorithms*, The American Statistician 58(1), 2004,
  `doi:10.1198/0003130042836`.
- M. F. Hanif, Z. Ding, T. Ratnarajah, and G. K. Karagiannidis, *A Minorization-Maximization Method
  for Optimizing Sum Rate in the Downlink of Non-Orthogonal Multiple Access Systems*, IEEE Trans.
  Signal Process. 64(1), 2015, `doi:10.1109/tsp.2015.2480042`.
- K. Shen, W. Yu, L. Zhao, and D. P. Palomar, *Optimization of MIMO Device-to-Device Networks via
  Matrix Fractional Programming: A Minorization-Maximization Approach*, IEEE/ACM Trans. Netw.
  27(5), 2019, `doi:10.1109/tnet.2019.2943561`.
-/

public section

open Filter
open scoped Topology

namespace PaperLib.Optimization

/-! ### 1. First-order concavity upper bounds for logarithms -/

section LogarithmicBounds

/-- First-order concavity upper bound for the natural logarithm: for all `x > 0` and `x₀ > 0`,
`Real.log x ≤ Real.log x₀ + (x - x₀) / x₀`. -/
theorem log_le_add_sub_div {x x₀ : ℝ} (hx : 0 < x) (hx₀ : 0 < x₀) :
    Real.log x ≤ Real.log x₀ + (x - x₀) / x₀ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hx₀)
  rw [Real.log_div hx.ne' hx₀.ne'] at h
  have hdiv : x / x₀ - 1 = (x - x₀) / x₀ := by field_simp
  linarith

/-- Strict first-order concavity upper bound for the natural logarithm: for `x > 0`, `x₀ > 0`,
and `x ≠ x₀`, `Real.log x < Real.log x₀ + (x - x₀) / x₀`. -/
theorem log_lt_add_sub_div {x x₀ : ℝ} (hx : 0 < x) (hx₀ : 0 < x₀) (hne : x ≠ x₀) :
    Real.log x < Real.log x₀ + (x - x₀) / x₀ := by
  have hdiv_ne : x / x₀ ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hx₀.ne').mp h1)
  have h := Real.log_lt_sub_one_of_pos (div_pos hx hx₀) hdiv_ne
  rw [Real.log_div hx.ne' hx₀.ne'] at h
  have hdiv : x / x₀ - 1 = (x - x₀) / x₀ := by field_simp
  linarith

/-- Equality in the first-order natural-logarithm tangent bound holds if and only if
`x = x₀`. -/
theorem log_eq_add_sub_div_iff {x x₀ : ℝ} (hx : 0 < x) (hx₀ : 0 < x₀) :
    Real.log x = Real.log x₀ + (x - x₀) / x₀ ↔ x = x₀ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hne
    exact (log_lt_add_sub_div hx hx₀ hne).ne h
  · rintro rfl
    simp

/-- First-order concavity upper bound for the base-`b` logarithm (`1 < b`): for all `x > 0` and
`x₀ > 0`, `Real.logb b x ≤ Real.logb b x₀ + (x - x₀) / (x₀ * Real.log b)`. -/
theorem logb_le_add_sub_div_mul_log {b x x₀ : ℝ} (hb : 1 < b) (hx : 0 < x) (hx₀ : 0 < x₀) :
    Real.logb b x ≤ Real.logb b x₀ + (x - x₀) / (x₀ * Real.log b) := by
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb
  have h := div_le_div_of_nonneg_right (log_le_add_sub_div hx hx₀) hlogb_pos.le
  rw [add_div, div_div] at h
  exact h

/-- Strict first-order concavity upper bound for the base-`b` logarithm (`1 < b`): for `x > 0`,
`x₀ > 0`, and `x ≠ x₀`, `Real.logb b x < Real.logb b x₀ + (x - x₀) / (x₀ * Real.log b)`. -/
theorem logb_lt_add_sub_div_mul_log {b x x₀ : ℝ} (hb : 1 < b) (hx : 0 < x) (hx₀ : 0 < x₀)
    (hne : x ≠ x₀) :
    Real.logb b x < Real.logb b x₀ + (x - x₀) / (x₀ * Real.log b) := by
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb
  have h := div_lt_div_of_pos_right (log_lt_add_sub_div hx hx₀ hne) hlogb_pos
  rw [add_div, div_div] at h
  exact h

/-- Equality in the first-order base-`b` logarithm tangent bound holds if and only if
`x = x₀`. -/
theorem logb_eq_add_sub_div_mul_log_iff {b x x₀ : ℝ} (hb : 1 < b) (hx : 0 < x) (hx₀ : 0 < x₀) :
    Real.logb b x = Real.logb b x₀ + (x - x₀) / (x₀ * Real.log b) ↔ x = x₀ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hne
    exact (logb_lt_add_sub_div_mul_log hb hx hx₀ hne).ne h
  · rintro rfl
    simp

end LogarithmicBounds

/-! ### 2. Log-ratio objective and first-order Taylor minorant -/

section LogRatioSurrogate

/-- Logarithmic ratio objective
`Real.logb b (A x) - Real.logb b (B x) - Real.logb b (C x) + Real.logb b (D x)`. -/
noncomputable def logRatioObj {X : Type*} (b : ℝ) (A B C D : X → ℝ) (x : X) : ℝ :=
  Real.logb b (A x) - Real.logb b (B x) - Real.logb b (C x) + Real.logb b (D x)

/-- Definitional unfolding of `PaperLib.Optimization.logRatioObj`. -/
theorem logRatioObj_def {X : Type*} (b : ℝ) (A B C D : X → ℝ) (x : X) :
    logRatioObj b A B C D x =
      Real.logb b (A x) - Real.logb b (B x) - Real.logb b (C x) + Real.logb b (D x) := by
  rfl

/-- First-order Taylor minorant of `logRatioObj b A B C D` expanded at `xBar`, obtained by
majorizing the subtracted concave terms `Real.logb b (B x)` and `Real.logb b (C x)` with their
first-order tangents at `xBar`. -/
noncomputable def logRatioSurrogate {X : Type*} (b : ℝ) (A B C D : X → ℝ) (x xBar : X) : ℝ :=
  Real.logb b (A x) -
    (Real.logb b (B xBar) + (B x - B xBar) / (B xBar * Real.log b)) -
    (Real.logb b (C xBar) + (C x - C xBar) / (C xBar * Real.log b)) +
    Real.logb b (D x)

/-- Definitional unfolding of `PaperLib.Optimization.logRatioSurrogate`. -/
theorem logRatioSurrogate_def {X : Type*} (b : ℝ) (A B C D : X → ℝ) (x xBar : X) :
    logRatioSurrogate b A B C D x xBar =
      Real.logb b (A x) -
        (Real.logb b (B xBar) + (B x - B xBar) / (B xBar * Real.log b)) -
        (Real.logb b (C xBar) + (C x - C xBar) / (C xBar * Real.log b)) +
        Real.logb b (D x) := by
  rfl

/-- Self-evaluation (tangency) of `logRatioSurrogate` at its expansion point `xBar`. -/
@[simp, grind =]
theorem logRatioSurrogate_self {X : Type*} (b : ℝ) (A B C D : X → ℝ) (xBar : X) :
    logRatioSurrogate b A B C D xBar xBar = logRatioObj b A B C D xBar := by
  simp [logRatioSurrogate, logRatioObj]

/-- Global minorization: for `1 < b` and strictly positive denominators `B` and `C` at `x` and
`xBar`, `logRatioSurrogate b A B C D x xBar ≤ logRatioObj b A B C D x`. -/
theorem logRatioSurrogate_le {X : Type*} {b : ℝ} {A B C D : X → ℝ} {x xBar : X}
    (hb : 1 < b) (hBx : 0 < B x) (hBxBar : 0 < B xBar)
    (hCx : 0 < C x) (hCxBar : 0 < C xBar) :
    logRatioSurrogate b A B C D x xBar ≤ logRatioObj b A B C D x := by
  have hB := logb_le_add_sub_div_mul_log hb hBx hBxBar
  have hC := logb_le_add_sub_div_mul_log hb hCx hCxBar
  rw [logRatioSurrogate_def, logRatioObj_def]
  linarith

/-- Strict minorization whenever at least one of `B` or `C` changes value between `x` and
`xBar`. -/
theorem logRatioSurrogate_lt {X : Type*} {b : ℝ} {A B C D : X → ℝ} {x xBar : X}
    (hb : 1 < b) (hBx : 0 < B x) (hBxBar : 0 < B xBar)
    (hCx : 0 < C x) (hCxBar : 0 < C xBar)
    (hne : B x ≠ B xBar ∨ C x ≠ C xBar) :
    logRatioSurrogate b A B C D x xBar < logRatioObj b A B C D x := by
  rw [logRatioSurrogate_def, logRatioObj_def]
  rcases hne with hBne | hCne
  · have hB := logb_lt_add_sub_div_mul_log hb hBx hBxBar hBne
    have hC := logb_le_add_sub_div_mul_log hb hCx hCxBar
    linarith
  · have hB := logb_le_add_sub_div_mul_log hb hBx hBxBar
    have hC := logb_lt_add_sub_div_mul_log hb hCx hCxBar hCne
    linarith

/-- Exact equality between `logRatioSurrogate` and `logRatioObj` holds if and only if
`B x = B xBar` and `C x = C xBar`. -/
theorem logRatioSurrogate_eq_iff {X : Type*} {b : ℝ} {A B C D : X → ℝ} {x xBar : X}
    (hb : 1 < b) (hBx : 0 < B x) (hBxBar : 0 < B xBar)
    (hCx : 0 < C x) (hCxBar : 0 < C xBar) :
    logRatioSurrogate b A B C D x xBar = logRatioObj b A B C D x ↔
      B x = B xBar ∧ C x = C xBar := by
  refine ⟨fun h ↦ ?_, fun ⟨hB, hC⟩ ↦ ?_⟩
  · by_contra hne
    rw [not_and_or] at hne
    exact (logRatioSurrogate_lt hb hBx hBxBar hCx hCxBar hne).ne h
  · rw [logRatioSurrogate_def, logRatioObj_def, hB, hC]
    simp

/-- Objective ascent from surrogate improvement: if `x` does not decrease the surrogate
expanded at `xBar`, then `logRatioObj b A B C D xBar ≤ logRatioObj b A B C D x`. -/
theorem logRatio_ascent_of_surrogate_le {X : Type*} {b : ℝ} {A B C D : X → ℝ} {x xBar : X}
    (hb : 1 < b) (hBx : 0 < B x) (hBxBar : 0 < B xBar)
    (hCx : 0 < C x) (hCxBar : 0 < C xBar)
    (hsurr : logRatioSurrogate b A B C D xBar xBar ≤ logRatioSurrogate b A B C D x xBar) :
    logRatioObj b A B C D xBar ≤ logRatioObj b A B C D x :=
  calc
    logRatioObj b A B C D xBar
        = logRatioSurrogate b A B C D xBar xBar := (logRatioSurrogate_self b A B C D xBar).symm
    _ ≤ logRatioSurrogate b A B C D x xBar := hsurr
    _ ≤ logRatioObj b A B C D x := logRatioSurrogate_le hb hBx hBxBar hCx hCxBar

/-- Strict objective ascent from strict surrogate improvement. -/
theorem logRatio_strict_ascent_of_surrogate_lt {X : Type*} {b : ℝ} {A B C D : X → ℝ} {x xBar : X}
    (hb : 1 < b) (hBx : 0 < B x) (hBxBar : 0 < B xBar)
    (hCx : 0 < C x) (hCxBar : 0 < C xBar)
    (hsurr : logRatioSurrogate b A B C D xBar xBar < logRatioSurrogate b A B C D x xBar) :
    logRatioObj b A B C D xBar < logRatioObj b A B C D x :=
  calc
    logRatioObj b A B C D xBar
        = logRatioSurrogate b A B C D xBar xBar := (logRatioSurrogate_self b A B C D xBar).symm
    _ < logRatioSurrogate b A B C D x xBar := hsurr
    _ ≤ logRatioObj b A B C D x := logRatioSurrogate_le hb hBx hBxBar hCx hCxBar

/-- Finite-sum tangency of `logRatioSurrogate` at the expansion point `xBar`. -/
theorem sum_logRatioSurrogate_self {ι X : Type*} (s : Finset ι) (b : ℝ)
    (A B C D : ι → X → ℝ) (xBar : X) :
    (∑ i ∈ s, logRatioSurrogate b (A i) (B i) (C i) (D i) xBar xBar) =
      ∑ i ∈ s, logRatioObj b (A i) (B i) (C i) (D i) xBar :=
  Finset.sum_congr rfl fun i _ ↦ logRatioSurrogate_self b (A i) (B i) (C i) (D i) xBar

/-- Finite-sum global minorization for indexed families of log-ratio objectives over `s`. -/
theorem sum_logRatioSurrogate_le {ι X : Type*} {s : Finset ι} {b : ℝ}
    {A B C D : ι → X → ℝ} {x xBar : X}
    (hb : 1 < b)
    (hBx : ∀ i ∈ s, 0 < B i x) (hBxBar : ∀ i ∈ s, 0 < B i xBar)
    (hCx : ∀ i ∈ s, 0 < C i x) (hCxBar : ∀ i ∈ s, 0 < C i xBar) :
    (∑ i ∈ s, logRatioSurrogate b (A i) (B i) (C i) (D i) x xBar) ≤
      ∑ i ∈ s, logRatioObj b (A i) (B i) (C i) (D i) x :=
  Finset.sum_le_sum fun i hi ↦
    logRatioSurrogate_le hb (hBx i hi) (hBxBar i hi) (hCx i hi) (hCxBar i hi)

/-- Finite-sum objective ascent from finite-sum surrogate improvement. -/
theorem sum_logRatio_ascent_of_surrogate_le {ι X : Type*} {s : Finset ι} {b : ℝ}
    {A B C D : ι → X → ℝ} {x xBar : X}
    (hb : 1 < b)
    (hBx : ∀ i ∈ s, 0 < B i x) (hBxBar : ∀ i ∈ s, 0 < B i xBar)
    (hCx : ∀ i ∈ s, 0 < C i x) (hCxBar : ∀ i ∈ s, 0 < C i xBar)
    (hsurr : (∑ i ∈ s, logRatioSurrogate b (A i) (B i) (C i) (D i) xBar xBar) ≤
      ∑ i ∈ s, logRatioSurrogate b (A i) (B i) (C i) (D i) x xBar) :
    (∑ i ∈ s, logRatioObj b (A i) (B i) (C i) (D i) xBar) ≤
      ∑ i ∈ s, logRatioObj b (A i) (B i) (C i) (D i) x :=
  calc
    (∑ i ∈ s, logRatioObj b (A i) (B i) (C i) (D i) xBar)
        = ∑ i ∈ s, logRatioSurrogate b (A i) (B i) (C i) (D i) xBar xBar :=
          (sum_logRatioSurrogate_self s b A B C D xBar).symm
    _ ≤ ∑ i ∈ s, logRatioSurrogate b (A i) (B i) (C i) (D i) x xBar := hsurr
    _ ≤ ∑ i ∈ s, logRatioObj b (A i) (B i) (C i) (D i) x :=
          sum_logRatioSurrogate_le hb hBx hBxBar hCx hCxBar

end LogRatioSurrogate

/-! ### 3. Two-block alternating minorization–maximization (MM / AO) -/

section AlternatingMM

/-- Feasibility invariance along a two-block alternating update sequence `(x t, y t)` starting
from a feasible pair `(x 0, y 0)`. -/
theorem alternatingMM_feasible {X Y : Type*} {P : X → Y → Prop}
    {x : ℕ → X} {y : ℕ → Y}
    (h0 : P (x 0) (y 0))
    (hP1 : ∀ t, P (x t) (y t) → P (x (t + 1)) (y t))
    (hP2 : ∀ t, P (x (t + 1)) (y t) → P (x (t + 1)) (y (t + 1))) :
    ∀ t, P (x t) (y t) := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih => exact hP2 t (hP1 t ih)

/-- Single-step objective non-decrease across one full cycle `(x t, y t) ↦ (x (t + 1), y (t + 1))`
of two-block alternating minorization–maximization. -/
theorem alternatingMM_step_le {X Y : Type*} {J : X → Y → ℝ} {P : X → Y → Prop}
    {x : ℕ → X} {y : ℕ → Y}
    (M1 : X → Y → X → ℝ) (M2 : X → Y → Y → ℝ)
    {t : ℕ} (ht : P (x t) (y t))
    (hP1 : P (x t) (y t) → P (x (t + 1)) (y t))
    (hP2 : P (x (t + 1)) (y t) → P (x (t + 1)) (y (t + 1)))
    (hM1_self : M1 (x t) (y t) (x t) = J (x t) (y t))
    (hM1_le : ∀ u, P u (y t) → M1 u (y t) (x t) ≤ J u (y t))
    (hM1_step : M1 (x t) (y t) (x t) ≤ M1 (x (t + 1)) (y t) (x t))
    (hM2_self : M2 (x (t + 1)) (y t) (y t) = J (x (t + 1)) (y t))
    (hM2_le : ∀ v, P (x (t + 1)) v → M2 (x (t + 1)) v (y t) ≤ J (x (t + 1)) v)
    (hM2_step : M2 (x (t + 1)) (y t) (y t) ≤ M2 (x (t + 1)) (y (t + 1)) (y t)) :
    J (x t) (y t) ≤ J (x (t + 1)) (y (t + 1)) := by
  have ht1 : P (x (t + 1)) (y t) := hP1 ht
  have ht2 : P (x (t + 1)) (y (t + 1)) := hP2 ht1
  calc
    J (x t) (y t)
        = M1 (x t) (y t) (x t) := hM1_self.symm
    _ ≤ M1 (x (t + 1)) (y t) (x t) := hM1_step
    _ ≤ J (x (t + 1)) (y t) := hM1_le (x (t + 1)) ht1
    _ = M2 (x (t + 1)) (y t) (y t) := hM2_self.symm
    _ ≤ M2 (x (t + 1)) (y (t + 1)) (y t) := hM2_step
    _ ≤ J (x (t + 1)) (y (t + 1)) := hM2_le (y (t + 1)) ht2

/-- Monotonicity of the objective trajectory `t ↦ J (x t) (y t)` under two-block alternating
minorization–maximization updates admitting tight feasible minorants `M1` and `M2`. -/
theorem alternatingMM_monotone {X Y : Type*} {J : X → Y → ℝ} {P : X → Y → Prop}
    {x : ℕ → X} {y : ℕ → Y}
    (M1 : X → Y → X → ℝ) (M2 : X → Y → Y → ℝ)
    (h0 : P (x 0) (y 0))
    (hP1 : ∀ t, P (x t) (y t) → P (x (t + 1)) (y t))
    (hP2 : ∀ t, P (x (t + 1)) (y t) → P (x (t + 1)) (y (t + 1)))
    (hM1_self : ∀ t, P (x t) (y t) → M1 (x t) (y t) (x t) = J (x t) (y t))
    (hM1_le : ∀ t, P (x t) (y t) → ∀ u, P u (y t) → M1 u (y t) (x t) ≤ J u (y t))
    (hM1_step : ∀ t, P (x t) (y t) → M1 (x t) (y t) (x t) ≤ M1 (x (t + 1)) (y t) (x t))
    (hM2_self : ∀ t, P (x (t + 1)) (y t) → M2 (x (t + 1)) (y t) (y t) = J (x (t + 1)) (y t))
    (hM2_le : ∀ t, P (x (t + 1)) (y t) →
      ∀ v, P (x (t + 1)) v → M2 (x (t + 1)) v (y t) ≤ J (x (t + 1)) v)
    (hM2_step : ∀ t, P (x (t + 1)) (y t) →
      M2 (x (t + 1)) (y t) (y t) ≤ M2 (x (t + 1)) (y (t + 1)) (y t)) :
    Monotone fun t ↦ J (x t) (y t) := by
  have hfeas := alternatingMM_feasible h0 hP1 hP2
  refine monotone_nat_of_le_succ fun t ↦ ?_
  have ht := hfeas t
  have ht1 := hP1 t ht
  exact alternatingMM_step_le M1 M2 ht (hP1 t) (hP2 t)
    (hM1_self t ht) (hM1_le t ht) (hM1_step t ht)
    (hM2_self t ht1) (hM2_le t ht1) (hM2_step t ht1)

/-- Convergence of the two-block alternating MM objective sequence to its supremum whenever the
trajectory range is bounded above. -/
theorem alternatingMM_tendsto_of_bddAbove_range {X Y : Type*} {J : X → Y → ℝ} {P : X → Y → Prop}
    {x : ℕ → X} {y : ℕ → Y}
    (M1 : X → Y → X → ℝ) (M2 : X → Y → Y → ℝ)
    (h0 : P (x 0) (y 0))
    (hP1 : ∀ t, P (x t) (y t) → P (x (t + 1)) (y t))
    (hP2 : ∀ t, P (x (t + 1)) (y t) → P (x (t + 1)) (y (t + 1)))
    (hM1_self : ∀ t, P (x t) (y t) → M1 (x t) (y t) (x t) = J (x t) (y t))
    (hM1_le : ∀ t, P (x t) (y t) → ∀ u, P u (y t) → M1 u (y t) (x t) ≤ J u (y t))
    (hM1_step : ∀ t, P (x t) (y t) → M1 (x t) (y t) (x t) ≤ M1 (x (t + 1)) (y t) (x t))
    (hM2_self : ∀ t, P (x (t + 1)) (y t) → M2 (x (t + 1)) (y t) (y t) = J (x (t + 1)) (y t))
    (hM2_le : ∀ t, P (x (t + 1)) (y t) →
      ∀ v, P (x (t + 1)) v → M2 (x (t + 1)) v (y t) ≤ J (x (t + 1)) v)
    (hM2_step : ∀ t, P (x (t + 1)) (y t) →
      M2 (x (t + 1)) (y t) (y t) ≤ M2 (x (t + 1)) (y (t + 1)) (y t))
    (hbdd : BddAbove (Set.range fun t ↦ J (x t) (y t))) :
    Tendsto (fun t ↦ J (x t) (y t)) atTop (𝓝 (⨆ t, J (x t) (y t))) :=
  tendsto_atTop_ciSup
    (alternatingMM_monotone M1 M2 h0 hP1 hP2 hM1_self hM1_le hM1_step hM2_self hM2_le hM2_step)
    hbdd

/-- Convergence of the two-block alternating MM objective sequence to its supremum whenever `J`
is bounded above on feasible pairs `{ p : X × Y | P p.1 p.2 }`. -/
theorem alternatingMM_tendsto {X Y : Type*} {J : X → Y → ℝ} {P : X → Y → Prop}
    {x : ℕ → X} {y : ℕ → Y}
    (M1 : X → Y → X → ℝ) (M2 : X → Y → Y → ℝ)
    (h0 : P (x 0) (y 0))
    (hP1 : ∀ t, P (x t) (y t) → P (x (t + 1)) (y t))
    (hP2 : ∀ t, P (x (t + 1)) (y t) → P (x (t + 1)) (y (t + 1)))
    (hM1_self : ∀ t, P (x t) (y t) → M1 (x t) (y t) (x t) = J (x t) (y t))
    (hM1_le : ∀ t, P (x t) (y t) → ∀ u, P u (y t) → M1 u (y t) (x t) ≤ J u (y t))
    (hM1_step : ∀ t, P (x t) (y t) → M1 (x t) (y t) (x t) ≤ M1 (x (t + 1)) (y t) (x t))
    (hM2_self : ∀ t, P (x (t + 1)) (y t) → M2 (x (t + 1)) (y t) (y t) = J (x (t + 1)) (y t))
    (hM2_le : ∀ t, P (x (t + 1)) (y t) →
      ∀ v, P (x (t + 1)) v → M2 (x (t + 1)) v (y t) ≤ J (x (t + 1)) v)
    (hM2_step : ∀ t, P (x (t + 1)) (y t) →
      M2 (x (t + 1)) (y t) (y t) ≤ M2 (x (t + 1)) (y (t + 1)) (y t))
    (hbdd : BddAbove ((fun p : X × Y ↦ J p.1 p.2) '' { p : X × Y | P p.1 p.2 })) :
    Tendsto (fun t ↦ J (x t) (y t)) atTop (𝓝 (⨆ t, J (x t) (y t))) := by
  have hfeas := alternatingMM_feasible h0 hP1 hP2
  obtain ⟨C, hC⟩ := hbdd
  refine alternatingMM_tendsto_of_bddAbove_range M1 M2 h0 hP1 hP2
    hM1_self hM1_le hM1_step hM2_self hM2_le hM2_step ⟨C, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hC ⟨(x t, y t), hfeas t, rfl⟩

end AlternatingMM

/-! ### 4. Concrete witnesses and sharpness -/

section Witnesses

/-- Strict tangent gap witness for `Real.logb`: at `b = 2`, `x = 2`, `x₀ = 1`, the first-order
upper bound is strictly greater than `Real.logb 2 2`. -/
private theorem exists_logb_tangent_strict_gap_witness :
    ∃ b x x₀ : ℝ, 1 < b ∧ 0 < x ∧ 0 < x₀ ∧ x ≠ x₀ ∧
      Real.logb b x < Real.logb b x₀ + (x - x₀) / (x₀ * Real.log b) :=
  ⟨2, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    logb_lt_add_sub_div_mul_log (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Base-condition sharpness witness: when `0 < b < 1` (specifically `b = 1 / 2`), `logb b` is
strictly convex rather than concave on `(0, ∞)`, so the first-order upper bound reverses
strictly at `x = 2`, `x₀ = 1`. -/
private theorem exists_not_logb_le_of_base_lt_one :
    ∃ b x x₀ : ℝ, 0 < b ∧ b < 1 ∧ 0 < x ∧ 0 < x₀ ∧
      Real.logb b x₀ + (x - x₀) / (x₀ * Real.log b) < Real.logb b x := by
  refine ⟨1 / 2, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_one : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num)]
  have hinv : 1 < 1 / Real.log 2 := (one_lt_div hlog2_pos).mpr hlog2_lt_one
  have hbase : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [Real.logb_one, zero_add, Real.logb, hbase]
  have hdiv : (2 : ℝ) - 1 = 1 := by norm_num
  rw [hdiv, one_mul, div_neg, div_neg, div_self hlog2_pos.ne']
  linarith

/-- Non-degenerate `[Nontrivial]` positive and strict-gap witness for `logRatioObj` and
`logRatioSurrogate`: on `X = ℝ` with `b = 2`, `A z = 2 ^ (4 * z ^ 2)`, `B z = C z = z ^ 2 + 1`,
and `D z = 1`, moving from `xBar = 0` to `x = 1` gives strict surrogate ascent, a strict
minorization gap at `x`, and strict objective ascent. -/
private theorem exists_logRatio_ascent_witness :
    ∃ (X : Type) (_ : Nontrivial X) (b : ℝ) (A B C D : X → ℝ) (x xBar : X),
      x ≠ xBar ∧ 1 < b ∧
      (∀ z, 0 < A z ∧ 0 < B z ∧ 0 < C z ∧ 0 < D z) ∧
      logRatioSurrogate b A B C D xBar xBar < logRatioSurrogate b A B C D x xBar ∧
      logRatioSurrogate b A B C D x xBar < logRatioObj b A B C D x ∧
      logRatioObj b A B C D xBar < logRatioObj b A B C D x := by
  let A : ℝ → ℝ := fun z ↦ (2 : ℝ) ^ (4 * z ^ 2)
  let B : ℝ → ℝ := fun z ↦ z ^ 2 + 1
  let C : ℝ → ℝ := fun z ↦ z ^ 2 + 1
  let D : ℝ → ℝ := fun _ ↦ 1
  have hA1_eq : A 1 = (2 : ℝ) ^ (4 : ℝ) := by
    dsimp [A]
    norm_num
  have hA1 : Real.logb 2 (A 1) = 4 := by
    rw [hA1_eq, Real.logb_rpow zero_lt_two (by norm_num)]
  refine ⟨ℝ, inferInstance, 2, A, B, C, D, 1, 0, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro z
    refine ⟨Real.rpow_pos_of_pos zero_lt_two _, by positivity, by positivity, by norm_num⟩
  · have hlog2_lb : (2 : ℝ) / 3 < Real.log 2 := by
      have h := Real.lt_log_one_add_of_pos zero_lt_one
      norm_num at h
      exact h
    have hlog2_pos : 0 < Real.log 2 := by linarith
    have hdiv_lt : 2 / Real.log 2 < 3 := by
      rw [div_lt_iff₀ hlog2_pos]
      linarith
    have hsurr0 : logRatioSurrogate 2 A B C D 0 0 = 0 := by
      simp [logRatioSurrogate, A, B, C, D]
    have hsurr1 : logRatioSurrogate 2 A B C D 1 0 = 4 - 2 / Real.log 2 := by
      rw [logRatioSurrogate_def, hA1]
      have hB1 : B 1 = 2 := by norm_num [B]
      have hB0 : B 0 = 1 := by norm_num [B]
      have hC1 : C 1 = 2 := by norm_num [C]
      have hC0 : C 0 = 1 := by norm_num [C]
      have hD1 : D 1 = 1 := rfl
      rw [hB1, hB0, hC1, hC0, hD1, Real.logb_one]
      ring
    linarith
  · exact logRatioSurrogate_lt (by norm_num) (by norm_num [B]) (by norm_num [B])
      (by norm_num [C]) (by norm_num [C]) (Or.inl (by norm_num [B]))
  · have hobj0 : logRatioObj 2 A B C D 0 = 0 := by
      simp [logRatioObj, A, B, C, D]
    have hobj1 : logRatioObj 2 A B C D 1 = 2 := by
      rw [logRatioObj_def, hA1]
      have hB1 : B 1 = 2 := by norm_num [B]
      have hC1 : C 1 = 2 := by norm_num [C]
      have hD1 : D 1 = 1 := rfl
      rw [hB1, hC1, hD1, Real.logb_self_eq_one (by norm_num), Real.logb_one]
      ring
    linarith

/-- Non-degenerate infinite-trajectory witness for two-block alternating MM ascent and
convergence: on `X = Y = ℝ` with feasible quadrant `P u v := 0 ≤ u ∧ 0 ≤ v` and objective
`J u v := -(u - 1) ^ 2 - (v - 1) ^ 2`, proximal block updates `x t = 1 - (1 / 2) ^ t` and
`y t = 1 - (1 / 2) ^ t` remain feasible, produce strict objective ascent at every step, and
converge to `⨆ t, J (x t) (y t)`. -/
private theorem exists_alternatingMM_witness :
    ∃ (X Y : Type) (_ : Nontrivial X) (_ : Nontrivial Y)
      (J : X → Y → ℝ) (P : X → Y → Prop) (x : ℕ → X) (y : ℕ → Y),
      (∀ t, P (x t) (y t)) ∧
      (∀ t, J (x t) (y t) < J (x (t + 1)) (y (t + 1))) ∧
      Monotone (fun t ↦ J (x t) (y t)) ∧
      Tendsto (fun t ↦ J (x t) (y t)) atTop (𝓝 (⨆ t, J (x t) (y t))) := by
  let J : ℝ → ℝ → ℝ := fun u v ↦ -(u - 1) ^ 2 - (v - 1) ^ 2
  let P : ℝ → ℝ → Prop := fun u v ↦ 0 ≤ u ∧ 0 ≤ v
  let M1 : ℝ → ℝ → ℝ → ℝ := fun u v xBar ↦ J u v - (u - xBar) ^ 2
  let M2 : ℝ → ℝ → ℝ → ℝ := fun u v yBar ↦ J u v - (v - yBar) ^ 2
  let x : ℕ → ℝ := fun t ↦ 1 - (1 / 2 : ℝ) ^ t
  let y : ℕ → ℝ := fun t ↦ 1 - (1 / 2 : ℝ) ^ t
  have hx_step : ∀ t, x (t + 1) = (x t + 1) / 2 := fun t ↦ by
    dsimp [x]
    rw [pow_succ]
    ring
  have hy_step : ∀ t, y (t + 1) = (y t + 1) / 2 := fun t ↦ by
    dsimp [y]
    rw [pow_succ]
    ring
  have h0 : P (x 0) (y 0) := by
    simp [P, x, y]
  have hP1 : ∀ t, P (x t) (y t) → P (x (t + 1)) (y t) := fun t ⟨hxt, hyt⟩ ↦ by
    rw [hx_step t]
    exact ⟨by linarith, hyt⟩
  have hP2 : ∀ t, P (x (t + 1)) (y t) → P (x (t + 1)) (y (t + 1)) := fun t ⟨hxt1, hyt⟩ ↦ by
    rw [hy_step t]
    exact ⟨hxt1, by linarith⟩
  have hM1_self : ∀ t, P (x t) (y t) → M1 (x t) (y t) (x t) = J (x t) (y t) := fun t _ ↦ by
    simp [M1]
  have hM1_le : ∀ t, P (x t) (y t) → ∀ u, P u (y t) → M1 u (y t) (x t) ≤ J u (y t) :=
    fun t _ u _ ↦ by
      dsimp [M1]
      linarith [sq_nonneg (u - x t)]
  have hM1_step : ∀ t, P (x t) (y t) → M1 (x t) (y t) (x t) ≤ M1 (x (t + 1)) (y t) (x t) :=
    fun t _ ↦ by
      dsimp [M1, J]
      rw [hx_step t]
      have hdiff :
          (-((x t + 1) / 2 - 1) ^ 2 - (y t - 1) ^ 2 - ((x t + 1) / 2 - x t) ^ 2) -
            (-(x t - 1) ^ 2 - (y t - 1) ^ 2 - (x t - x t) ^ 2) =
            (x t - 1) ^ 2 / 2 := by ring
      linarith [hdiff, sq_nonneg (x t - 1)]
  have hM2_self : ∀ t, P (x (t + 1)) (y t) → M2 (x (t + 1)) (y t) (y t) = J (x (t + 1)) (y t) :=
    fun t _ ↦ by simp [M2]
  have hM2_le : ∀ t, P (x (t + 1)) (y t) →
      ∀ v, P (x (t + 1)) v → M2 (x (t + 1)) v (y t) ≤ J (x (t + 1)) v :=
    fun t _ v _ ↦ by
      dsimp [M2]
      linarith [sq_nonneg (v - y t)]
  have hM2_step : ∀ t, P (x (t + 1)) (y t) →
      M2 (x (t + 1)) (y t) (y t) ≤ M2 (x (t + 1)) (y (t + 1)) (y t) :=
    fun t _ ↦ by
      dsimp [M2, J]
      rw [hy_step t]
      have hdiff :
          (-(x (t + 1) - 1) ^ 2 - ((y t + 1) / 2 - 1) ^ 2 - ((y t + 1) / 2 - y t) ^ 2) -
            (-(x (t + 1) - 1) ^ 2 - (y t - 1) ^ 2 - (y t - y t) ^ 2) =
            (y t - 1) ^ 2 / 2 := by ring
      linarith [hdiff, sq_nonneg (y t - 1)]
  have hbdd : BddAbove ((fun p : ℝ × ℝ ↦ J p.1 p.2) '' { p : ℝ × ℝ | P p.1 p.2 }) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨u, v⟩, _, rfl⟩
    dsimp [J]
    linarith [sq_nonneg (u - 1), sq_nonneg (v - 1)]
  refine ⟨ℝ, ℝ, inferInstance, inferInstance, J, P, x, y,
    alternatingMM_feasible h0 hP1 hP2, fun t ↦ ?_,
    alternatingMM_monotone M1 M2 h0 hP1 hP2 hM1_self hM1_le hM1_step hM2_self hM2_le hM2_step,
    alternatingMM_tendsto M1 M2 h0 hP1 hP2 hM1_self hM1_le hM1_step hM2_self hM2_le hM2_step hbdd⟩
  have hx_lt : x t < x (t + 1) := by
    dsimp [x]
    rw [pow_succ]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) t]
  have hx_lt_one : x (t + 1) < 1 := by
    dsimp [x]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (t + 1)]
  dsimp [J]
  have hx_sq : (x (t + 1) - 1) ^ 2 < (x t - 1) ^ 2 := by
    nlinarith [hx_lt, hx_lt_one]
  change -(x t - 1) ^ 2 - (x t - 1) ^ 2 < -(x (t + 1) - 1) ^ 2 - (x (t + 1) - 1) ^ 2
  linarith [hx_sq]

end Witnesses

end PaperLib.Optimization
