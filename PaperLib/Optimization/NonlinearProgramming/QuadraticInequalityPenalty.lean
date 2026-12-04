/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Smooth Quadratic Inequality Penalty and Adjacent-Difference Monotonicity Penalty

This module develops the smooth quadratic exterior penalty for finite systems of scalar inequality
constraints $c_i(x) \ge 0$ and its specialization to the adjacent-difference monotonicity penalty
on finite-dimensional coordinate and Euclidean spaces, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Squared negative part (`PaperLib.Optimization.negPartSq`)**: the scalar penalty kernel
   $\psi(t) = (\min(t, 0))^2$, its zero/positivity/antitonicity characterizations, global convexity,
   global $C^{1, 1}$ smoothness with exact derivative $\psi'(t) = 2 \min(t, 0)$ (including at the
   kink $t = 0$) and Lipschitz constant $2$, and the $C^1 \setminus C^2$ sharpness theorem proving
   non-differentiability of $\psi'$ at $0$.
2. **Finite-sum quadratic inequality penalty (`PaperLib.Optimization.quadIneqPenalty`)**:
   $P(x) = \sum_i \psi(c_i(x))$ for $c : \iota \to X \to \mathbb{R}$, exact feasibility
   characterization $P(x) = 0 \iff \forall i,\, c_i(x) \ge 0$, continuity, convexity under concave
   (and in particular linear) constraint maps, exact Fréchet derivative on normed spaces, exact
   Riesz gradient of $\frac{\gamma}{2} P$ on Hilbert spaces, and $C^1$ regularity.
3. **Adjacent-difference monotonicity penalty (`PaperLib.Optimization.monotonePenalty`)**:
   $M(v) = \sum_{j=0}^{m-2} \psi(v_{j+1} - v_j)$ on $\mathrm{Fin}\, m \to \mathbb{R}$, exact
   characterization $M(v) = 0 \iff \mathrm{Monotone}\, v$, continuity and global convexity, explicit
   coordinatewise Riesz gradient `PaperLib.Optimization.monotonePenaltyGrad` of $\frac{\gamma}{2} M$
   on `EuclideanSpace ℝ (Fin m)`, stationarity characterization
   $\nabla (\frac{\gamma}{2} M)(b) = 0 \iff \mathrm{Monotone}\, b$ for $\gamma \ne 0$, and concrete
   ordered and disordered `Fin 3` benchmark witnesses.

## Main declarations

- **Squared negative part**: `PaperLib.Optimization.negPartSq`,
  `PaperLib.Optimization.negPartSq_def`, `PaperLib.Optimization.negPartSq_zero`,
  `PaperLib.Optimization.negPartSq_of_nonneg`, `PaperLib.Optimization.negPartSq_of_nonpos`,
  `PaperLib.Optimization.negPartSq_nonneg`, `PaperLib.Optimization.negPartSq_eq_zero_iff`,
  `PaperLib.Optimization.negPartSq_pos_iff`, `PaperLib.Optimization.negPartSq_le_sq`,
  `PaperLib.Optimization.min_zero_mul_self`, `PaperLib.Optimization.antitone_negPartSq`,
  `PaperLib.Optimization.convexOn_univ_negPartSq`, `PaperLib.Optimization.continuous_negPartSq`,
  `PaperLib.Optimization.hasDerivAt_negPartSq`, `PaperLib.Optimization.differentiable_negPartSq`,
  `PaperLib.Optimization.deriv_negPartSq`, `PaperLib.Optimization.lipschitzWith_deriv_negPartSq`,
  `PaperLib.Optimization.lipschitzWith_deriv_negPartSq_fn`,
  `PaperLib.Optimization.contDiff_one_negPartSq`,
  `PaperLib.Optimization.not_differentiableAt_deriv_negPartSq_zero`,
  `PaperLib.Optimization.not_contDiff_two_negPartSq`.
- **Finite-sum quadratic inequality penalty**: `PaperLib.Optimization.quadIneqPenalty`,
  `PaperLib.Optimization.quadIneqPenalty_def`, `PaperLib.Optimization.quadIneqPenalty_apply`,
  `PaperLib.Optimization.quadIneqPenalty_nonneg`,
  `PaperLib.Optimization.quadIneqPenalty_eq_zero_iff`,
  `PaperLib.Optimization.quadIneqPenalty_pos_iff`,
  `PaperLib.Optimization.continuous_quadIneqPenalty`,
  `PaperLib.Optimization.continuousOn_quadIneqPenalty`,
  `PaperLib.Optimization.convexOn_quadIneqPenalty_of_concaveOn`,
  `PaperLib.Optimization.convexOn_univ_quadIneqPenalty_of_linear`,
  `PaperLib.Optimization.hasFDerivAt_quadIneqPenalty`,
  `PaperLib.Optimization.hasFDerivAt_half_mul_quadIneqPenalty`,
  `PaperLib.Optimization.hasGradientAt_quadIneqPenalty`,
  `PaperLib.Optimization.hasGradientAt_half_mul_quadIneqPenalty`,
  `PaperLib.Optimization.contDiff_one_quadIneqPenalty`.
- **Adjacent-difference monotonicity penalty**: `PaperLib.Optimization.monotonePenalty`,
  `PaperLib.Optimization.monotonePenalty_def`,
  `PaperLib.Optimization.monotonePenalty_eq_quadIneqPenalty`,
  `PaperLib.Optimization.monotonePenalty_zero`, `PaperLib.Optimization.monotonePenalty_one`,
  `PaperLib.Optimization.monotonePenalty_nonneg`,
  `PaperLib.Optimization.monotonePenalty_eq_zero_iff`,
  `PaperLib.Optimization.monotonePenalty_pos_iff`,
  `PaperLib.Optimization.continuous_monotonePenalty`,
  `PaperLib.Optimization.convexOn_univ_monotonePenalty`,
  `PaperLib.Optimization.monotonePenaltyGrad`, `PaperLib.Optimization.monotonePenaltyGrad_def`,
  `PaperLib.Optimization.monotonePenaltyGrad_apply`,
  `PaperLib.Optimization.hasGradientAt_half_mul_monotonePenalty`,
  `PaperLib.Optimization.hasFDerivAt_half_mul_monotonePenalty`,
  `PaperLib.Optimization.gradient_half_mul_monotonePenalty`,
  `PaperLib.Optimization.contDiff_one_monotonePenalty_euclid`,
  `PaperLib.Optimization.inner_monotonePenaltyGrad_self`,
  `PaperLib.Optimization.monotonePenaltyGrad_eq_zero_iff`,
  `PaperLib.Optimization.monotone_orderedFin3`,
  `PaperLib.Optimization.monotonePenalty_orderedFin3`,
  `PaperLib.Optimization.monotonePenaltyGrad_orderedFin3`,
  `PaperLib.Optimization.not_monotone_disorderedFin3`,
  `PaperLib.Optimization.monotonePenalty_disorderedFin3`,
  `PaperLib.Optimization.monotonePenalty_disorderedFin3_pos`,
  `PaperLib.Optimization.monotonePenaltyGrad_disorderedFin3`,
  `PaperLib.Optimization.monotonePenaltyGrad_disorderedFin3_ne_zero`.

## References

* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  `doi:10.1007/978-0-387-40065-5`.
* D. G. Luenberger and Y. Ye, *Linear and Nonlinear Programming*, 3rd ed., Springer, 2008,
  `doi:10.1007/978-0-387-74503-9`.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`.
-/

public section

noncomputable section

namespace PaperLib.Optimization

open Filter Set
open scoped ContDiff Gradient InnerProductSpace Topology

/-! ### 1. Squared Negative Part `negPartSq` -/

section NegPartSq

/-- Squared negative-part scalar penalty kernel `t ↦ (min t 0) ^ 2`, vanishing on `[0, ∞)` and
equal to `t ^ 2` on `(-∞, 0]`. -/
@[expose] def negPartSq (t : ℝ) : ℝ :=
  (min t 0) ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.negPartSq`. -/
lemma negPartSq_def (t : ℝ) : negPartSq t = (min t 0) ^ 2 :=
  rfl

/-- Evaluation of `negPartSq` at `0`. -/
@[simp, grind =]
lemma negPartSq_zero : negPartSq 0 = 0 := by
  simp [negPartSq]

/-- `negPartSq` vanishes on nonnegative arguments. -/
lemma negPartSq_of_nonneg {t : ℝ} (ht : 0 ≤ t) : negPartSq t = 0 := by
  rw [negPartSq_def, min_eq_right ht, zero_pow two_ne_zero]

/-- On nonpositive arguments, `negPartSq t` reduces to `t ^ 2`. -/
lemma negPartSq_of_nonpos {t : ℝ} (ht : t ≤ 0) : negPartSq t = t ^ 2 := by
  rw [negPartSq_def, min_eq_left ht]

/-- `negPartSq t` is nonnegative for every `t : ℝ`. -/
lemma negPartSq_nonneg (t : ℝ) : 0 ≤ negPartSq t :=
  sq_nonneg (min t 0)

/-- `negPartSq t = 0` if and only if `0 ≤ t`. -/
@[simp, grind =]
lemma negPartSq_eq_zero_iff {t : ℝ} : negPartSq t = 0 ↔ 0 ≤ t := by
  rw [negPartSq_def, sq_eq_zero_iff]
  exact ⟨fun h ↦ h ▸ min_le_left t 0, min_eq_right⟩

/-- `negPartSq t` is strictly positive if and only if `t < 0`. -/
lemma negPartSq_pos_iff {t : ℝ} : 0 < negPartSq t ↔ t < 0 := by
  rw [(negPartSq_nonneg t).lt_iff_ne', Ne, negPartSq_eq_zero_iff, not_le]

/-- `negPartSq t` is bounded above by `t ^ 2` for every `t : ℝ`. -/
lemma negPartSq_le_sq (t : ℝ) : negPartSq t ≤ t ^ 2 := by
  rcases le_total 0 t with ht | ht
  · rw [negPartSq_of_nonneg ht]; exact sq_nonneg t
  · rw [negPartSq_of_nonpos ht]

/-- Euler homogeneity identity `min t 0 * t = negPartSq t` for every `t : ℝ`. -/
lemma min_zero_mul_self (t : ℝ) : min t 0 * t = negPartSq t := by
  rcases le_total 0 t with ht | ht
  · rw [min_eq_right ht, zero_mul, negPartSq_of_nonneg ht]
  · rw [min_eq_left ht, negPartSq_of_nonpos ht, sq]

/-- `negPartSq` is nonincreasing (`Antitone`) on `ℝ`. -/
theorem antitone_negPartSq : Antitone negPartSq := by
  intro a b hab
  rw [negPartSq_def, negPartSq_def]
  have h1 : min a 0 ≤ min b 0 := min_le_min_right 0 hab
  have h2 : min b 0 ≤ 0 := min_le_right b 0
  nlinarith

/-- `negPartSq` is globally convex on `ℝ`. -/
theorem convexOn_univ_negPartSq : ConvexOn ℝ Set.univ negPartSq := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [negPartSq_def, smul_eq_mul]
  have hmin_le : a * min x 0 + b * min y 0 ≤ min (a * x + b * y) 0 := by
    refine le_min ?_ ?_
    · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left x 0) ha)
        (mul_le_mul_of_nonneg_left (min_le_left y 0) hb)
    · nlinarith [min_le_right x 0, min_le_right y 0]
  have hmin_nonpos : min (a * x + b * y) 0 ≤ 0 := min_le_right _ 0
  have hsq₁ : (min (a * x + b * y) 0) ^ 2 ≤ (a * min x 0 + b * min y 0) ^ 2 := by
    nlinarith
  have hsq₂ : (a * min x 0 + b * min y 0) ^ 2 ≤ a * (min x 0) ^ 2 + b * (min y 0) ^ 2 := by
    have hdiff : a * (min x 0) ^ 2 + b * (min y 0) ^ 2 - (a * min x 0 + b * min y 0) ^ 2 =
        a * b * (min x 0 - min y 0) ^ 2 := by
      calc a * (min x 0) ^ 2 + b * (min y 0) ^ 2 - (a * min x 0 + b * min y 0) ^ 2
          = a * (a + b) * (min x 0) ^ 2 + b * (a + b) * (min y 0) ^ 2 -
              (a * min x 0 + b * min y 0) ^ 2 := by rw [hab]; ring
        _ = a * b * (min x 0 - min y 0) ^ 2 := by ring
    nlinarith [sq_nonneg (min x 0 - min y 0), mul_nonneg ha hb]
  exact hsq₁.trans hsq₂

/-- `negPartSq` is continuous on `ℝ`. -/
theorem continuous_negPartSq : Continuous negPartSq :=
  (continuous_id.min continuous_const).pow 2

/-- At every `t : ℝ` (including `t = 0`), `negPartSq` has derivative `2 * min t 0`. -/
theorem hasDerivAt_negPartSq (t : ℝ) : HasDerivAt negPartSq (2 * min t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h_ev : negPartSq =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact negPartSq_of_nonpos hs.le
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * min t 0) t := by
      simpa [min_eq_left ht.le] using hasDerivAt_pow 2 t
    exact hd.congr_of_eventuallyEq h_ev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto]
    refine squeeze_zero_norm' (.of_forall fun s ↦ ?_) tendsto_norm_zero
    simp only [sub_zero, smul_zero, negPartSq_zero]
    rw [norm_mul, norm_inv, norm_norm, norm_norm, Real.norm_of_nonneg (negPartSq_nonneg s)]
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · calc ‖s‖⁻¹ * negPartSq s ≤ ‖s‖⁻¹ * s ^ 2 := by
            gcongr; exact negPartSq_le_sq s
        _ = ‖s‖ := by
            rw [Real.norm_eq_abs, ← sq_abs]
            field_simp [abs_ne_zero.mpr hs]
  · have h_ev : negPartSq =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact negPartSq_of_nonneg hs.le
    have hd : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (2 * min t 0) t := by
      simpa [min_eq_right ht.le] using hasDerivAt_const t (0 : ℝ)
    exact hd.congr_of_eventuallyEq h_ev

/-- `negPartSq` is differentiable everywhere on `ℝ`. -/
theorem differentiable_negPartSq : Differentiable ℝ negPartSq :=
  fun t ↦ (hasDerivAt_negPartSq t).differentiableAt

/-- Derivative formula `deriv negPartSq t = 2 * min t 0`. -/
@[simp]
lemma deriv_negPartSq (t : ℝ) : deriv negPartSq t = 2 * min t 0 :=
  (hasDerivAt_negPartSq t).deriv

/-- The derivative map `t ↦ 2 * min t 0` of `negPartSq` is globally `2`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_deriv_negPartSq : LipschitzWith 2 (fun t : ℝ ↦ 2 * min t 0) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_ofNat, Real.dist_eq]
  have hmin : |min x 0 - min y 0| ≤ |x - y| := by
    rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
    · simp [min_eq_left hx, min_eq_left hy]
    · rw [min_eq_left hx, min_eq_right hy, sub_zero, abs_of_nonpos hx,
        abs_of_nonpos (by linarith : x - y ≤ 0)]
      linarith
    · rw [min_eq_right hx, min_eq_left hy, zero_sub, abs_neg, abs_of_nonpos hy,
        abs_of_nonneg (by linarith : 0 ≤ x - y)]
      linarith
    · simp [min_eq_right hx, min_eq_right hy]
  calc |2 * min x 0 - 2 * min y 0| = 2 * |min x 0 - min y 0| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    _ ≤ 2 * |x - y| := by gcongr

/-- `deriv negPartSq` is globally `2`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_deriv_negPartSq_fn : LipschitzWith 2 (deriv negPartSq) := by
  simpa only [funext deriv_negPartSq] using lipschitzWith_deriv_negPartSq

/-- `negPartSq` is continuously differentiable (`C¹`) on `ℝ`. -/
theorem contDiff_one_negPartSq : ContDiff ℝ 1 negPartSq := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_negPartSq, ?_⟩
  rw [funext deriv_negPartSq]
  exact lipschitzWith_deriv_negPartSq.continuous

/-- $C^1 \setminus C^2$ sharpness: `deriv negPartSq` is not differentiable at `0` because its
right-hand slope is `0` while its left-hand slope is `2`. -/
theorem not_differentiableAt_deriv_negPartSq_zero :
    ¬ DifferentiableAt ℝ (deriv negPartSq) 0 := by
  intro h
  have hd : HasDerivAt (deriv negPartSq) (deriv (deriv negPartSq) 0) 0 := h.hasDerivAt
  have h_right : HasDerivWithinAt (deriv negPartSq) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : ℝ)).congr
      (fun t ht ↦ by rw [deriv_negPartSq, min_eq_right ht, mul_zero])
      (by simp)
  have h_left : HasDerivWithinAt (deriv negPartSq) 2 (Iic 0) 0 := by
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ 2 * t) 2 (Iic 0) 0 := by
      simpa using ((hasDerivWithinAt_id (0 : ℝ) (Iic 0)).const_mul 2)
    exact hlin.congr
      (fun t ht ↦ by rw [deriv_negPartSq, min_eq_left ht])
      (by simp)
  have eq0 : deriv (deriv negPartSq) 0 = 0 := by
    have h1 := (hd.hasDerivWithinAt (s := Ici 0)).derivWithin (uniqueDiffWithinAt_Ici 0)
    have h2 := h_right.derivWithin (uniqueDiffWithinAt_Ici 0)
    linarith
  have eq2 : deriv (deriv negPartSq) 0 = 2 := by
    have h1 := (hd.hasDerivWithinAt (s := Iic 0)).derivWithin (uniqueDiffWithinAt_Iic 0)
    have h2 := h_left.derivWithin (uniqueDiffWithinAt_Iic 0)
    linarith
  linarith

/-- Consequently, `negPartSq` is not `C²` on `ℝ`. -/
theorem not_contDiff_two_negPartSq : ¬ ContDiff ℝ 2 negPartSq :=
  fun h ↦ not_differentiableAt_deriv_negPartSq_zero (h.differentiable_deriv_two 0)

end NegPartSq

/-! ### 2. Finite-Sum Quadratic Inequality Penalty `quadIneqPenalty` -/

section QuadIneqPenalty

/-- Finite-sum quadratic inequality penalty `x ↦ ∑ i, negPartSq (c i x)` penalizing violations of
the inequality system `∀ i, 0 ≤ c i x`. -/
@[expose] def quadIneqPenalty {ι X : Type*} [Fintype ι] (c : ι → X → ℝ) (x : X) : ℝ :=
  ∑ i, negPartSq (c i x)

/-- Definitional unfolding of `PaperLib.Optimization.quadIneqPenalty`. -/
lemma quadIneqPenalty_def {ι X : Type*} [Fintype ι] (c : ι → X → ℝ) :
    quadIneqPenalty c = fun x ↦ ∑ i, negPartSq (c i x) :=
  rfl

/-- Pointwise evaluation of `PaperLib.Optimization.quadIneqPenalty`. -/
@[grind =]
lemma quadIneqPenalty_apply {ι X : Type*} [Fintype ι] (c : ι → X → ℝ) (x : X) :
    quadIneqPenalty c x = ∑ i, negPartSq (c i x) :=
  rfl

/-- `quadIneqPenalty c x` is nonnegative at every point `x`. -/
lemma quadIneqPenalty_nonneg {ι X : Type*} [Fintype ι] (c : ι → X → ℝ) (x : X) :
    0 ≤ quadIneqPenalty c x :=
  Finset.sum_nonneg fun i _ ↦ negPartSq_nonneg (c i x)

/-- `quadIneqPenalty c x = 0` if and only if all inequality constraints `0 ≤ c i x` hold. -/
@[grind =]
lemma quadIneqPenalty_eq_zero_iff {ι X : Type*} [Fintype ι] {c : ι → X → ℝ} {x : X} :
    quadIneqPenalty c x = 0 ↔ ∀ i, 0 ≤ c i x := by
  rw [quadIneqPenalty_apply,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ negPartSq_nonneg (c i x)]
  simp

/-- `quadIneqPenalty c x` is strictly positive if and only if at least one constraint `c i x ≥ 0`
is violated. -/
lemma quadIneqPenalty_pos_iff {ι X : Type*} [Fintype ι] {c : ι → X → ℝ} {x : X} :
    0 < quadIneqPenalty c x ↔ ∃ i, c i x < 0 := by
  rw [(quadIneqPenalty_nonneg c x).lt_iff_ne', Ne, quadIneqPenalty_eq_zero_iff]
  push Not
  rfl

/-- `quadIneqPenalty c` is continuous whenever every constraint `c i` is continuous. -/
theorem continuous_quadIneqPenalty {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    {c : ι → X → ℝ} (hc : ∀ i, Continuous (c i)) :
    Continuous (quadIneqPenalty c) :=
  continuous_finsetSum _ fun i _ ↦ continuous_negPartSq.comp (hc i)

/-- `quadIneqPenalty c` is continuous on `s` whenever every constraint `c i` is continuous on
`s`. -/
theorem continuousOn_quadIneqPenalty {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    {c : ι → X → ℝ} {s : Set X} (hc : ∀ i, ContinuousOn (c i) s) :
    ContinuousOn (quadIneqPenalty c) s :=
  continuousOn_finsetSum _ fun i _ ↦ continuous_negPartSq.comp_continuousOn (hc i)

/-- If `s` is convex and every constraint `c i` is concave on `s`, then `quadIneqPenalty c` is
convex on `s`. -/
theorem convexOn_quadIneqPenalty_of_concaveOn {ι E : Type*} [Fintype ι]
    [AddCommMonoid E] [Module ℝ E] {s : Set E} (hs : Convex ℝ s) {c : ι → E → ℝ}
    (hc : ∀ i, ConcaveOn ℝ s (c i)) :
    ConvexOn ℝ s (quadIneqPenalty c) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [quadIneqPenalty_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hconc : a • c i x + b • c i y ≤ c i (a • x + b • y) :=
    (hc i).2 hx hy ha hb hab
  calc negPartSq (c i (a • x + b • y))
      ≤ negPartSq (a • c i x + b • c i y) := antitone_negPartSq hconc
    _ ≤ a * negPartSq (c i x) + b * negPartSq (c i y) :=
        convexOn_univ_negPartSq.2 trivial trivial ha hb hab

/-- Specialization of `convexOn_quadIneqPenalty_of_concaveOn`: for linear constraint functionals
`c i : E →ₗ[ℝ] ℝ`, `quadIneqPenalty (fun i x ↦ c i x)` is globally convex on `E`. -/
theorem convexOn_univ_quadIneqPenalty_of_linear {ι E : Type*} [Fintype ι]
    [AddCommMonoid E] [Module ℝ E] (c : ι → E →ₗ[ℝ] ℝ) :
    ConvexOn ℝ Set.univ (quadIneqPenalty fun i x ↦ c i x) :=
  convexOn_quadIneqPenalty_of_concaveOn convex_univ fun i ↦ (c i).concaveOn convex_univ

/-- Exact Fréchet derivative of `quadIneqPenalty c` at `x` when each constraint `c i` has Fréchet
derivative `c' i` at `x`. -/
theorem hasFDerivAt_quadIneqPenalty {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ι → E → ℝ} {c' : ι → E →L[ℝ] ℝ} {x : E}
    (hc : ∀ i, HasFDerivAt (c i) (c' i) x) :
    HasFDerivAt (quadIneqPenalty c) (∑ i, (2 * min (c i x) 0) • c' i) x := by
  rw [quadIneqPenalty_def]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  refine ((hasDerivAt_negPartSq (c i x)).comp_hasFDerivAt x (hc i)).congr_fderiv ?_
  ext v
  simp [mul_comm]

/-- Exact Fréchet derivative of the scaled quadratic penalty `y ↦ (γ / 2) * quadIneqPenalty c y`
at `x`. -/
theorem hasFDerivAt_half_mul_quadIneqPenalty {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (γ : ℝ) {c : ι → E → ℝ} {c' : ι → E →L[ℝ] ℝ}
    {x : E} (hc : ∀ i, HasFDerivAt (c i) (c' i) x) :
    HasFDerivAt (fun y ↦ (γ / 2) * quadIneqPenalty c y)
      (∑ i, (γ * min (c i x) 0) • c' i) x := by
  refine ((hasFDerivAt_quadIneqPenalty hc).const_mul (γ / 2)).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact Riesz gradient of `quadIneqPenalty c` at `x` on a real Hilbert space `E`. -/
theorem hasGradientAt_quadIneqPenalty {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {c : ι → E → ℝ} {g : ι → E} {x : E} (hg : ∀ i, HasGradientAt (c i) (g i) x) :
    HasGradientAt (quadIneqPenalty c) (∑ i, (2 * min (c i x) 0) • g i) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  simp_rw [map_smul]
  exact hasFDerivAt_quadIneqPenalty fun i ↦ (hg i).hasFDerivAt

/-- Exact Riesz gradient of the scaled quadratic penalty `y ↦ (γ / 2) * quadIneqPenalty c y`
at `x` on a real Hilbert space `E`. -/
theorem hasGradientAt_half_mul_quadIneqPenalty {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (γ : ℝ) {c : ι → E → ℝ} {g : ι → E} {x : E} (hg : ∀ i, HasGradientAt (c i) (g i) x) :
    HasGradientAt (fun y ↦ (γ / 2) * quadIneqPenalty c y)
      (∑ i, (γ * min (c i x) 0) • g i) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  simp_rw [map_smul]
  exact hasFDerivAt_half_mul_quadIneqPenalty γ fun i ↦ (hg i).hasFDerivAt

/-- `quadIneqPenalty c` is `C¹` whenever every constraint `c i` is `C¹`. -/
theorem contDiff_one_quadIneqPenalty {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ι → E → ℝ}
    (hc : ∀ i, ContDiff ℝ 1 (c i)) :
    ContDiff ℝ 1 (quadIneqPenalty c) :=
  ContDiff.sum fun i _ ↦ contDiff_one_negPartSq.comp (hc i)

end QuadIneqPenalty

/-! ### 3. Adjacent-Difference Monotonicity Penalty on Coordinate & Euclidean Spaces -/

section MonotonePenalty

/-- Adjacent-difference quadratic monotonicity penalty
`v ↦ ∑ j : Fin (m - 1), negPartSq (v (j + 1) - v j)` on `Fin m → ℝ`. -/
@[expose] def monotonePenalty {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ j : Fin (m - 1), negPartSq (v ⟨j.val + 1, by omega⟩ - v ⟨j.val, by omega⟩)

/-- Definitional unfolding of `PaperLib.Optimization.monotonePenalty`. -/
lemma monotonePenalty_def {m : ℕ} (v : Fin m → ℝ) :
    monotonePenalty v =
      ∑ j : Fin (m - 1), negPartSq (v ⟨j.val + 1, by omega⟩ - v ⟨j.val, by omega⟩) :=
  rfl

/-- `monotonePenalty` is the specialization of `quadIneqPenalty` to the `m - 1` adjacent-difference
functionals `v ↦ v (j + 1) - v j`. -/
lemma monotonePenalty_eq_quadIneqPenalty {m : ℕ} (v : Fin m → ℝ) :
    monotonePenalty v =
      quadIneqPenalty
        (fun (j : Fin (m - 1)) (w : Fin m → ℝ) ↦ w ⟨j.val + 1, by omega⟩ - w ⟨j.val, by omega⟩)
        v :=
  rfl

/-- Evaluation of `monotonePenalty` on empty coordinate vectors `Fin 0 → ℝ`. -/
@[simp, grind =]
lemma monotonePenalty_zero (v : Fin 0 → ℝ) : monotonePenalty v = 0 := by
  simp [monotonePenalty]

/-- Evaluation of `monotonePenalty` on one-dimensional vectors `Fin 1 → ℝ`. -/
@[simp, grind =]
lemma monotonePenalty_one (v : Fin 1 → ℝ) : monotonePenalty v = 0 := by
  simp [monotonePenalty]

/-- `monotonePenalty v` is nonnegative for every `v : Fin m → ℝ`. -/
lemma monotonePenalty_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ monotonePenalty v := by
  rw [monotonePenalty_eq_quadIneqPenalty]
  exact quadIneqPenalty_nonneg _ v

/-- `monotonePenalty v` vanishes if and only if `v : Fin m → ℝ` is monotone nondecreasing. -/
@[simp, grind =]
theorem monotonePenalty_eq_zero_iff {m : ℕ} {v : Fin m → ℝ} :
    monotonePenalty v = 0 ↔ Monotone v := by
  rcases m with _ | n
  · simp [Subsingleton.monotone]
  · rw [monotonePenalty_eq_quadIneqPenalty, quadIneqPenalty_eq_zero_iff, Fin.monotone_iff_le_succ]
    refine forall_congr' fun j ↦ ?_
    have hj1 : (⟨j.val + 1, by omega⟩ : Fin (n + 1)) = j.succ := rfl
    have hj0 : (⟨j.val, by omega⟩ : Fin (n + 1)) = j.castSucc := rfl
    rw [hj1, hj0, sub_nonneg]

/-- `monotonePenalty v` is strictly positive if and only if `v` is not monotone. -/
lemma monotonePenalty_pos_iff {m : ℕ} {v : Fin m → ℝ} :
    0 < monotonePenalty v ↔ ¬ Monotone v := by
  rw [(monotonePenalty_nonneg v).lt_iff_ne', Ne, monotonePenalty_eq_zero_iff]

/-- `monotonePenalty` is continuous on `Fin m → ℝ`. -/
theorem continuous_monotonePenalty {m : ℕ} : Continuous (monotonePenalty (m := m)) :=
  continuous_quadIneqPenalty fun j ↦
    (continuous_apply (⟨j.val + 1, by omega⟩ : Fin m)).sub
      (continuous_apply (⟨j.val, by omega⟩ : Fin m))

/-- `monotonePenalty` is globally convex on `Fin m → ℝ`. -/
theorem convexOn_univ_monotonePenalty {m : ℕ} :
    ConvexOn ℝ Set.univ (monotonePenalty (m := m)) :=
  convexOn_univ_quadIneqPenalty_of_linear fun j : Fin (m - 1) ↦
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) ⟨j.val + 1, by omega⟩ -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) ⟨j.val, by omega⟩

/-- Explicit coordinatewise Riesz gradient of `x ↦ (γ / 2) * monotonePenalty x.ofLp` at
`b : EuclideanSpace ℝ (Fin m)`. -/
@[expose] def monotonePenaltyGrad {m : ℕ} (γ : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun k : Fin m ↦
    γ * ((if hk : 0 < k.val then min (b k - b ⟨k.val - 1, by omega⟩) 0 else 0) -
      (if hk' : k.val + 1 < m then min (b ⟨k.val + 1, hk'⟩ - b k) 0 else 0))

/-- Definitional unfolding of `PaperLib.Optimization.monotonePenaltyGrad`. -/
lemma monotonePenaltyGrad_def {m : ℕ} (γ : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    monotonePenaltyGrad γ b =
      WithLp.toLp 2 fun k : Fin m ↦
        γ * ((if hk : 0 < k.val then min (b k - b ⟨k.val - 1, by omega⟩) 0 else 0) -
          (if hk' : k.val + 1 < m then min (b ⟨k.val + 1, hk'⟩ - b k) 0 else 0)) :=
  rfl

/-- Coordinate evaluation of `PaperLib.Optimization.monotonePenaltyGrad`. -/
@[grind =]
lemma monotonePenaltyGrad_apply {m : ℕ} (γ : ℝ) (b : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    monotonePenaltyGrad γ b k =
      γ * ((if hk : 0 < k.val then min (b k - b ⟨k.val - 1, by omega⟩) 0 else 0) -
        (if hk' : k.val + 1 < m then min (b ⟨k.val + 1, hk'⟩ - b k) 0 else 0)) :=
  rfl

private lemma euclid_coord_eq_innerSL {m : ℕ} (i : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    x i = innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) x := by
  rw [innerSL_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul]

private lemma hasGradientAt_euclid_adjDiff {m : ℕ} (j : Fin (m - 1))
    (b : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt
      (fun x : EuclideanSpace ℝ (Fin m) ↦ x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩)
      (EuclideanSpace.single ⟨j.val + 1, by omega⟩ (1 : ℝ) -
        EuclideanSpace.single ⟨j.val, by omega⟩ (1 : ℝ))
      b := by
  let g : EuclideanSpace ℝ (Fin m) :=
    EuclideanSpace.single ⟨j.val + 1, by omega⟩ (1 : ℝ) -
      EuclideanSpace.single ⟨j.val, by omega⟩ (1 : ℝ)
  have hfn : (fun x : EuclideanSpace ℝ (Fin m) ↦ x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩) =
      ⇑(innerSL ℝ g) := by
    ext x
    simp [g, ← euclid_coord_eq_innerSL]
  rw [hasGradientAt_iff_hasFDerivAt, hfn]
  exact (innerSL ℝ g).hasFDerivAt

private lemma monotonePenaltyGrad_eq_sum {m : ℕ} (γ : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    monotonePenaltyGrad γ b =
      ∑ j : Fin (m - 1),
        (γ * min (b ⟨j.val + 1, by omega⟩ - b ⟨j.val, by omega⟩) 0) •
          (EuclideanSpace.single ⟨j.val + 1, by omega⟩ (1 : ℝ) -
            EuclideanSpace.single ⟨j.val, by omega⟩ (1 : ℝ)) := by
  ext k
  change monotonePenaltyGrad γ b k =
    EuclideanSpace.proj (𝕜 := ℝ) k
      (∑ j : Fin (m - 1),
        (γ * min (b ⟨j.val + 1, by omega⟩ - b ⟨j.val, by omega⟩) 0) •
          (EuclideanSpace.single ⟨j.val + 1, by omega⟩ (1 : ℝ) -
            EuclideanSpace.single ⟨j.val, by omega⟩ (1 : ℝ)))
  rw [monotonePenaltyGrad_apply, map_sum]
  simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply,
    smul_eq_mul]
  have hsplit :
      (∑ j : Fin (m - 1),
        γ * min (b ⟨j.val + 1, by omega⟩ - b ⟨j.val, by omega⟩) 0 *
          ((if k = ⟨j.val + 1, by omega⟩ then (1 : ℝ) else 0) -
            (if k = ⟨j.val, by omega⟩ then (1 : ℝ) else 0))) =
      γ * ((∑ j : Fin (m - 1),
              if k = ⟨j.val + 1, by omega⟩
              then min (b ⟨j.val + 1, by omega⟩ - b ⟨j.val, by omega⟩) 0 else 0) -
            (∑ j : Fin (m - 1),
              if k = ⟨j.val, by omega⟩
              then min (b ⟨j.val + 1, by omega⟩ - b ⟨j.val, by omega⟩) 0 else 0)) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit]
  congr 1
  congr 1
  · split_ifs with hk
    · let j₀ : Fin (m - 1) := ⟨k.val - 1, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · have hj1 : (⟨j₀.val + 1, by omega⟩ : Fin m) = k := by ext; dsimp [j₀]; omega
        have hj0 : (⟨j₀.val, by omega⟩ : Fin m) = ⟨k.val - 1, by omega⟩ := rfl
        simp [hj1, hj0]
      · intro j _ hjne
        have hk_ne : k ≠ ⟨j.val + 1, by omega⟩ := by
          intro h
          apply hjne
          ext
          have := congr_arg Fin.val h
          dsimp [j₀] at this ⊢
          omega
        simp [hk_ne]
      · intro hmem; exact (hmem (Finset.mem_univ j₀)).elim
    · refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
      have hk_ne : k ≠ ⟨j.val + 1, by omega⟩ := by
        intro h
        have := congr_arg Fin.val h
        dsimp at this
        omega
      simp [hk_ne]
  · split_ifs with hk'
    · let j₁ : Fin (m - 1) := ⟨k.val, by omega⟩
      rw [Finset.sum_eq_single j₁]
      · have hj1 : (⟨j₁.val + 1, by omega⟩ : Fin m) = ⟨k.val + 1, hk'⟩ := rfl
        have hj0 : (⟨j₁.val, by omega⟩ : Fin m) = k := by ext; rfl
        simp [hj1, hj0]
      · intro j _ hjne
        have hk_ne : k ≠ ⟨j.val, by omega⟩ := by
          intro h
          apply hjne
          ext
          exact (congr_arg Fin.val h).symm
        simp [hk_ne]
      · intro hmem; exact (hmem (Finset.mem_univ j₁)).elim
    · refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
      have hk_ne : k ≠ ⟨j.val, by omega⟩ := by
        intro h
        have := congr_arg Fin.val h
        dsimp at this
        omega
      simp [hk_ne]

/-- Exact Riesz gradient of `x ↦ (γ / 2) * monotonePenalty x.ofLp` at `b` on
`EuclideanSpace ℝ (Fin m)`. -/
theorem hasGradientAt_half_mul_monotonePenalty {m : ℕ} (γ : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt
      (fun x : EuclideanSpace ℝ (Fin m) ↦ (γ / 2) * monotonePenalty x.ofLp)
      (monotonePenaltyGrad γ b) b := by
  rw [monotonePenaltyGrad_eq_sum]
  exact hasGradientAt_half_mul_quadIneqPenalty γ
    (c := fun (j : Fin (m - 1)) (x : EuclideanSpace ℝ (Fin m)) ↦
      x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩)
    (fun j ↦ hasGradientAt_euclid_adjDiff j b)

/-- Exact Fréchet derivative of `x ↦ (γ / 2) * monotonePenalty x.ofLp` at `b` on
`EuclideanSpace ℝ (Fin m)`. -/
theorem hasFDerivAt_half_mul_monotonePenalty {m : ℕ} (γ : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin m) ↦ (γ / 2) * monotonePenalty x.ofLp)
      (innerSL ℝ (monotonePenaltyGrad γ b)) b :=
  (hasGradientAt_half_mul_monotonePenalty γ b).hasFDerivAt

/-- Gradient formula for `x ↦ (γ / 2) * monotonePenalty x.ofLp` on `EuclideanSpace ℝ (Fin m)`. -/
@[simp]
theorem gradient_half_mul_monotonePenalty {m : ℕ} (γ : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    ∇ (fun x : EuclideanSpace ℝ (Fin m) ↦ (γ / 2) * monotonePenalty x.ofLp) b =
      monotonePenaltyGrad γ b :=
  (hasGradientAt_half_mul_monotonePenalty γ b).gradient

/-- `x ↦ monotonePenalty x.ofLp` is `C¹` on `EuclideanSpace ℝ (Fin m)`. -/
theorem contDiff_one_monotonePenalty_euclid {m : ℕ} :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin m) ↦ monotonePenalty x.ofLp) := by
  refine contDiff_one_quadIneqPenalty
    (c := fun (j : Fin (m - 1)) (x : EuclideanSpace ℝ (Fin m)) ↦
      x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩) fun j ↦ ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨j.val + 1, by omega⟩ : Fin m)).contDiff.sub
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨j.val, by omega⟩ : Fin m)).contDiff

/-- Euler homogeneity identity for the adjacent-difference monotonicity penalty:
`⟪monotonePenaltyGrad γ b, b⟫ = γ * monotonePenalty b.ofLp`. -/
theorem inner_monotonePenaltyGrad_self {m : ℕ} (γ : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    ⟪monotonePenaltyGrad γ b, b⟫_ℝ = γ * monotonePenalty b.ofLp := by
  rw [monotonePenaltyGrad_eq_sum, sum_inner, monotonePenalty_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, inner_sub_left, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left, map_one, one_mul, one_mul, mul_assoc, min_zero_mul_self]

/-- For any nonzero penalty weight `γ ≠ 0`, `monotonePenaltyGrad γ b = 0` if and only if `b.ofLp`
is monotone (every stationary point of the quadratic monotonicity penalty is feasible). -/
theorem monotonePenaltyGrad_eq_zero_iff {m : ℕ} {γ : ℝ} (hγ : γ ≠ 0)
    {b : EuclideanSpace ℝ (Fin m)} :
    monotonePenaltyGrad γ b = 0 ↔ Monotone b.ofLp := by
  refine ⟨fun h ↦ ?_, fun hb ↦ ?_⟩
  · have hinner := inner_monotonePenaltyGrad_self γ b
    rw [h, inner_zero_left, eq_comm, mul_eq_zero] at hinner
    exact monotonePenalty_eq_zero_iff.mp (hinner.resolve_left hγ)
  · rw [monotonePenaltyGrad_eq_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hle : b ⟨j.val, by omega⟩ ≤ b ⟨j.val + 1, by omega⟩ :=
      hb (Fin.mk_le_mk.mpr (Nat.le_succ j.val))
    rw [min_eq_right (sub_nonneg.mpr hle), mul_zero, zero_smul]

/-! ### Concrete `Fin 3` Benchmark Witnesses -/

/-- The ordered vector `![-1, 0, 2]` in `Fin 3 → ℝ` is monotone nondecreasing. -/
theorem monotone_orderedFin3 : Monotone ![(-1 : ℝ), 0, 2] := by
  rw [Fin.monotone_iff_le_succ]
  intro i
  fin_cases i <;> norm_num

/-- On the ordered vector `![-1, 0, 2]`, `monotonePenalty` vanishes. -/
theorem monotonePenalty_orderedFin3 : monotonePenalty ![(-1 : ℝ), 0, 2] = 0 :=
  monotonePenalty_eq_zero_iff.mpr monotone_orderedFin3

/-- On the ordered vector `![-1, 0, 2]`, `monotonePenaltyGrad γ` vanishes for every `γ : ℝ`. -/
theorem monotonePenaltyGrad_orderedFin3 (γ : ℝ) :
    monotonePenaltyGrad γ (WithLp.toLp 2 ![(-1 : ℝ), 0, 2]) = 0 := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · ext k; simp [monotonePenaltyGrad_apply]
  · exact (monotonePenaltyGrad_eq_zero_iff hγ).mpr monotone_orderedFin3

/-- The disordered vector `![2, 0, -1]` in `Fin 3 → ℝ` is not monotone. -/
theorem not_monotone_disorderedFin3 : ¬ Monotone ![(2 : ℝ), 0, -1] := by
  intro h
  have h01 : (![(2 : ℝ), 0, -1] : Fin 3 → ℝ) 0 ≤ ![(2 : ℝ), 0, -1] 1 :=
    h (by decide : (0 : Fin 3) ≤ 1)
  norm_num at h01

/-- On the disordered vector `![2, 0, -1]`, `monotonePenalty` equals `5`. -/
theorem monotonePenalty_disorderedFin3 : monotonePenalty ![(2 : ℝ), 0, -1] = 5 := by
  rw [monotonePenalty_def, Fin.sum_univ_two]
  norm_num [negPartSq]

/-- On the disordered vector `![2, 0, -1]`, `monotonePenalty` is strictly positive. -/
theorem monotonePenalty_disorderedFin3_pos : 0 < monotonePenalty ![(2 : ℝ), 0, -1] := by
  rw [monotonePenalty_disorderedFin3]
  norm_num

/-- Explicit coordinatewise Riesz gradient `[2γ, -γ, -γ]` of `(γ / 2) * monotonePenalty` at the
disordered vector `![2, 0, -1]`. -/
theorem monotonePenaltyGrad_disorderedFin3 (γ : ℝ) :
    monotonePenaltyGrad γ (WithLp.toLp 2 ![(2 : ℝ), 0, -1]) =
      WithLp.toLp 2 ![2 * γ, -γ, -γ] := by
  ext k
  fin_cases k
  · rw [monotonePenaltyGrad_apply]; norm_num; ring
  · rw [monotonePenaltyGrad_apply]; norm_num
  · rw [monotonePenaltyGrad_apply]; norm_num

/-- For `γ > 0`, the Riesz gradient `monotonePenaltyGrad γ` at the disordered vector
`![2, 0, -1]` is nonzero. -/
theorem monotonePenaltyGrad_disorderedFin3_ne_zero {γ : ℝ} (hγ : 0 < γ) :
    monotonePenaltyGrad γ (WithLp.toLp 2 ![(2 : ℝ), 0, -1]) ≠ 0 :=
  fun h ↦ not_monotone_disorderedFin3 ((monotonePenaltyGrad_eq_zero_iff hγ.ne').mp h)

end MonotonePenalty

end PaperLib.Optimization
