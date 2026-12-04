/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Three-Point Projection Lemma, Contractive Recurrence Sums, and Noisy Ascent

This module develops coordinate-free first-order optimization inequalities on arbitrary real inner
product spaces together with a finite-horizon summation bound for contractive linear recurrences:

1. **Euclidean three-point projection lemma** (Chen–Lan–Ouyang): for a nonempty complete convex
   subset `C` of a real inner product space `E` and two metric projections
   `p = Π_C(r - u)` and `q = Π_C(r - v)`, any reference point `z ∈ C` satisfies
   `⟪v, p - z⟫_ℝ ≤ (1 / 2) * ‖r - z‖ ^ 2 - (1 / 2) * ‖q - z‖ ^ 2 - (1 / 2) * ‖r - p‖ ^ 2`
   `+ (1 / 2) * ‖u - v‖ ^ 2`, together with its quadratic-error and factor-of-two specializations.
2. **Contractive linear recurrence summation**: for `1 ≤ γ` and a real sequence satisfying
   `a (t + 1) ≤ (1 - 1 / γ) * a t + b (t + 1)` with nonnegative terminal value `a t₂`, the
   interval sum satisfies
   `∑ i ∈ Finset.Icc t₁ t₂, a i ≤ γ * a t₁ + γ * ∑ i ∈ Finset.Ioc t₁ t₂, b i`,
   with a `0`-indexed `Finset.range (T + 1)` corollary and an exact equality characterization.
3. **Strongly-concave smooth co-coercivity and noisy ascent**: the concave counterpart of
   Nesterov's interpolation inequality, the simplified argmax bound
   `⟪g y, y - yStar⟫_ℝ ≤ -(1 / (2 * L)) * ‖g y‖ ^ 2 - (μ / 2) * ‖y - yStar‖ ^ 2`, and the
   one-step squared-distance contraction inequality for noisy gradient ascent
   `y' = y + η • gHat` with `0 ≤ η ≤ 1 / (2 * L)`.
4. **First-order characterizations of strong convexity and strong concavity**: equivalence on
   `Set.univ` between `StrongConvexOn` (respectively `StrongConcaveOn`) and the global tangent
   paraboloid lower (respectively upper) bound for every `μ : ℝ`.
5. **Non-vacuity and sharpness witnesses**: exact equality witnesses for the three-point
   projection lemma (both globally on `Set.univ` and concretely on `Set.Icc (0 : ℝ) 1`), for the
   contractive recurrence sum, and for the noisy ascent inequality on `f(y) = -(1 / 2) * y ^ 2`.

All results are proved under standard Lean axioms.

## Main declarations

- `Optimization.threePoint_projection_le`,
  `Optimization.threePoint_projection_le_of_sq_le`,
  `Optimization.two_mul_threePoint_projection_le`: Euclidean three-point projection inequalities.
- `Optimization.sum_Icc_le_of_contraction_recurrence`,
  `Optimization.sum_range_le_of_contraction_recurrence`,
  `Optimization.sum_range_eq_of_contraction_recurrence`: contractive recurrence summation bounds
  and equality identity.
- `Optimization.nesterov_coercivity_of_strongConcaveOn_of_hasLipschitzGrad`,
  `Optimization.inner_grad_sub_argmax_le_of_strongConcaveOn`,
  `Optimization.norm_noisyAscentStep_sub_argmax_sq_le`: strongly-concave co-coercivity and noisy
  gradient ascent contraction.
- `Optimization.strongConvexOn_univ_iff_firstOrder`,
  `Optimization.strongConcaveOn_univ_iff_firstOrder`: first-order paraboloid characterizations of
  global strong convexity and strong concavity.
- `Optimization.threePoint_projection_eq_univ`,
  `Optimization.threePoint_projection_eq_Icc_witness`,
  `Optimization.sum_range_eq_of_contraction_recurrence_witness`,
  `Optimization.norm_noisyAscentStep_eq_neg_half_sq_witness`: non-vacuity and tightness witnesses.
-/

public section

open Set
open scoped InnerProductSpace BigOperators

namespace Optimization

/-! ### Euclidean three-point projection lemma -/

section ThreePointProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Three-point squared-norm identity in a real inner product space:
`⟪a - b, b - c⟫_ℝ = (1 / 2) * ‖a - c‖ ^ 2 - (1 / 2) * ‖a - b‖ ^ 2 - (1 / 2) * ‖b - c‖ ^ 2`. -/
private lemma inner_sub_sub_eq_half_norm_sq (a b c : E) :
    ⟪a - b, b - c⟫_ℝ =
      (1 / 2) * ‖a - c‖ ^ 2 - (1 / 2) * ‖a - b‖ ^ 2 - (1 / 2) * ‖b - c‖ ^ 2 := by
  have h : ‖a - c‖ ^ 2 = ‖a - b‖ ^ 2 + 2 * ⟪a - b, b - c⟫_ℝ + ‖b - c‖ ^ 2 := by
    simpa only [sub_add_sub_cancel] using norm_add_sq_real (a - b) (b - c)
  linarith

/-- Young's inner-product inequality `⟪x, y⟫_ℝ ≤ (1 / 2) * ‖x‖ ^ 2 + (1 / 2) * ‖y‖ ^ 2`. -/
private lemma inner_le_half_norm_sq_add (x y : E) :
    ⟪x, y⟫_ℝ ≤ (1 / 2) * ‖x‖ ^ 2 + (1 / 2) * ‖y‖ ^ 2 := by
  have h : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at h
  linarith

/-- **Euclidean three-point projection lemma** (Chen–Lan–Ouyang): for a nonempty complete convex
subset `C` of a real inner product space `E`, projections `p = Π_C(r - u)` and `q = Π_C(r - v)`,
and any `z ∈ C`,
`⟪v, p - z⟫_ℝ ≤ (1 / 2) * ‖r - z‖ ^ 2 - (1 / 2) * ‖q - z‖ ^ 2 - (1 / 2) * ‖r - p‖ ^ 2`
`+ (1 / 2) * ‖u - v‖ ^ 2`. -/
theorem threePoint_projection_le {C : Set E} (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) {r u v p q z : E}
    (hp : p = GameTheory.hilbertProjection C hne hcomp hconv (r - u))
    (hq : q = GameTheory.hilbertProjection C hne hcomp hconv (r - v))
    (hz : z ∈ C) :
    ⟪v, p - z⟫_ℝ ≤
      (1 / 2) * ‖r - z‖ ^ 2 - (1 / 2) * ‖q - z‖ ^ 2 - (1 / 2) * ‖r - p‖ ^ 2 +
        (1 / 2) * ‖u - v‖ ^ 2 := by
  subst hp hq
  have hq_mem : GameTheory.hilbertProjection C hne hcomp hconv (r - v) ∈ C :=
    GameTheory.hilbertProjection_mem C hne hcomp hconv (r - v)
  set p := GameTheory.hilbertProjection C hne hcomp hconv (r - u)
  set q := GameTheory.hilbertProjection C hne hcomp hconv (r - v)
  have hopt_p : ⟪(r - u) - p, q - p⟫_ℝ ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (r - u) hq_mem
  have hopt_q : ⟪(r - v) - q, z - q⟫_ℝ ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (r - v) hz
  have h1 : ⟪u, p - q⟫_ℝ ≤ ⟪r - p, p - q⟫_ℝ := by
    have hrewrite : (r - u) - p = (r - p) - u := by abel
    have hneg : q - p = -(p - q) := by abel
    rw [hrewrite, hneg, inner_neg_right, inner_sub_left] at hopt_p
    linarith
  have h2 : ⟪v, q - z⟫_ℝ ≤ ⟪r - q, q - z⟫_ℝ := by
    have hrewrite : (r - v) - q = (r - q) - v := by abel
    have hneg : z - q = -(q - z) := by abel
    rw [hrewrite, hneg, inner_neg_right, inner_sub_left] at hopt_q
    linarith
  have hsplit : ⟪v, p - z⟫_ℝ = ⟪v - u, p - q⟫_ℝ + ⟪u, p - q⟫_ℝ + ⟪v, q - z⟫_ℝ := by
    have h1' : p - z = (p - q) + (q - z) := by abel
    rw [h1', inner_add_right, inner_sub_left]
    ring
  have hid1 := inner_sub_sub_eq_half_norm_sq r p q
  have hid2 := inner_sub_sub_eq_half_norm_sq r q z
  have hyoung : ⟪v - u, p - q⟫_ℝ ≤ (1 / 2) * ‖u - v‖ ^ 2 + (1 / 2) * ‖p - q‖ ^ 2 := by
    simpa only [norm_sub_rev v u] using inner_le_half_norm_sq_add (v - u) (p - q)
  linarith

/-- Quadratic-error specialization of `Optimization.threePoint_projection_le`: when
`‖u - v‖ ^ 2 ≤ C₁ ^ 2 * ‖p - r‖ ^ 2 + C₂ ^ 2`, the perturbation term combines with
`-(1 / 2) * ‖r - p‖ ^ 2`. -/
theorem threePoint_projection_le_of_sq_le {C : Set E} (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) {r u v p q z : E} {C₁ C₂ : ℝ}
    (hp : p = GameTheory.hilbertProjection C hne hcomp hconv (r - u))
    (hq : q = GameTheory.hilbertProjection C hne hcomp hconv (r - v))
    (hz : z ∈ C) (huv : ‖u - v‖ ^ 2 ≤ C₁ ^ 2 * ‖p - r‖ ^ 2 + C₂ ^ 2) :
    ⟪v, p - z⟫_ℝ ≤
      (1 / 2) * ‖r - z‖ ^ 2 - (1 / 2) * ‖q - z‖ ^ 2 - ((1 - C₁ ^ 2) / 2) * ‖r - p‖ ^ 2 +
        C₂ ^ 2 / 2 := by
  have hbase := threePoint_projection_le hne hcomp hconv hp hq hz
  rw [norm_sub_rev p r] at huv
  linarith

/-- Factor-of-two form of `Optimization.threePoint_projection_le_of_sq_le`, clearing the `1 / 2`
denominators. -/
theorem two_mul_threePoint_projection_le {C : Set E} (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) {r u v p q z : E} {C₁ C₂ : ℝ}
    (hp : p = GameTheory.hilbertProjection C hne hcomp hconv (r - u))
    (hq : q = GameTheory.hilbertProjection C hne hcomp hconv (r - v))
    (hz : z ∈ C) (huv : ‖u - v‖ ^ 2 ≤ C₁ ^ 2 * ‖p - r‖ ^ 2 + C₂ ^ 2) :
    2 * ⟪v, p - z⟫_ℝ ≤
      ‖r - z‖ ^ 2 - ‖q - z‖ ^ 2 - (1 - C₁ ^ 2) * ‖r - p‖ ^ 2 + C₂ ^ 2 := by
  have h := threePoint_projection_le_of_sq_le hne hcomp hconv hp hq hz huv
  linarith

end ThreePointProjection

/-! ### Contractive linear recurrence summation -/

section ContractionRecurrence

/-- Telescoping sum over `Finset.Ico t₁ t₂` of consecutive differences `a t - a (t + 1)`. -/
private lemma sum_Ico_sub_succ (a : ℕ → ℝ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    ∑ t ∈ Finset.Ico t₁ t₂, (a t - a (t + 1)) = a t₁ - a t₂ := by
  induction t₂, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    ring

/-- Index shift relating `∑ t ∈ Finset.Ico t₁ t₂, b (t + 1)` to `∑ i ∈ Finset.Ioc t₁ t₂, b i`. -/
private lemma sum_Ico_succ_eq_sum_Ioc (b : ℕ → ℝ) (t₁ t₂ : ℕ) :
    ∑ t ∈ Finset.Ico t₁ t₂, b (t + 1) = ∑ i ∈ Finset.Ioc t₁ t₂, b i := by
  refine Finset.sum_bij (fun t _ ↦ t + 1) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_Ico] at ht
    simp only [Finset.mem_Ioc]
    omega
  · intro t₁' _ t₂' _ h
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    refine ⟨i - 1, ?_, by omega⟩
    simp only [Finset.mem_Ico]
    omega
  · intro t _
    rfl

/-- **Interval summation bound for a contractive linear recurrence:** if `1 ≤ γ`, `t₁ ≤ t₂`,
`0 ≤ a t₂`, and `a (t + 1) ≤ (1 - 1 / γ) * a t + b (t + 1)` for all `t ∈ [t₁, t₂)`, then
`∑ i ∈ Finset.Icc t₁ t₂, a i ≤ γ * a t₁ + γ * ∑ i ∈ Finset.Ioc t₁ t₂, b i`. -/
theorem sum_Icc_le_of_contraction_recurrence {a b : ℕ → ℝ} {γ : ℝ} {t₁ t₂ : ℕ}
    (hγ : 1 ≤ γ) (ht : t₁ ≤ t₂) (ha : 0 ≤ a t₂)
    (hrec : ∀ t, t₁ ≤ t → t < t₂ → a (t + 1) ≤ (1 - 1 / γ) * a t + b (t + 1)) :
    ∑ i ∈ Finset.Icc t₁ t₂, a i ≤ γ * a t₁ + γ * ∑ i ∈ Finset.Ioc t₁ t₂, b i := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  have hstep : ∀ t ∈ Finset.Ico t₁ t₂,
      (1 / γ) * a t ≤ (a t - a (t + 1)) + b (t + 1) := by
    intro t ht'
    simp only [Finset.mem_Ico] at ht'
    have hr := hrec t ht'.1 ht'.2
    linarith
  have hsum :
      ∑ t ∈ Finset.Ico t₁ t₂, (1 / γ) * a t ≤
        ∑ t ∈ Finset.Ico t₁ t₂, ((a t - a (t + 1)) + b (t + 1)) :=
    Finset.sum_le_sum hstep
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_Ico_sub_succ a ht,
    sum_Ico_succ_eq_sum_Ioc b t₁ t₂] at hsum
  have hIcc : ∑ i ∈ Finset.Icc t₁ t₂, a i = (∑ t ∈ Finset.Ico t₁ t₂, a t) + a t₂ := by
    rw [← Finset.sum_Ico_add_eq_sum_Icc ht]
  have hcoeff : 0 ≤ (1 - 1 / γ) * a t₂ := by
    have h1 : 1 / γ ≤ 1 := (div_le_one hγ_pos).2 hγ
    exact mul_nonneg (sub_nonneg.2 h1) ha
  have hscaled : (1 / γ) * ∑ i ∈ Finset.Icc t₁ t₂, a i ≤
      a t₁ + ∑ i ∈ Finset.Ioc t₁ t₂, b i := by
    rw [hIcc]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hscaled hγ_pos.le
  rw [← mul_assoc, mul_one_div_cancel hγ_pos.ne', one_mul, mul_add] at hmul
  exact hmul

/-- Zero-indexed `Finset.range (T + 1)` variant of
`Optimization.sum_Icc_le_of_contraction_recurrence`. -/
theorem sum_range_le_of_contraction_recurrence {a b : ℕ → ℝ} {γ : ℝ} {T : ℕ}
    (hγ : 1 ≤ γ) (ha : 0 ≤ a T)
    (hrec : ∀ t < T, a (t + 1) ≤ (1 - 1 / γ) * a t + b (t + 1)) :
    ∑ t ∈ Finset.range (T + 1), a t ≤ γ * a 0 + γ * ∑ t ∈ Finset.range T, b (t + 1) := by
  have hIcc := sum_Icc_le_of_contraction_recurrence (a := a) (b := b) (t₁ := 0) (t₂ := T)
    hγ (Nat.zero_le T) ha (fun t _ ht ↦ hrec t ht)
  have hlhs : Finset.Icc 0 T = Finset.range (T + 1) := by
    ext n
    simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_range, Nat.lt_succ_iff]
  have hrhs : ∑ i ∈ Finset.Ioc 0 T, b i = ∑ t ∈ Finset.range T, b (t + 1) := by
    rw [← sum_Ico_succ_eq_sum_Ioc b 0 T]
    congr 1
    ext n
    simp only [Finset.mem_Ico, zero_le, true_and, Finset.mem_range]
  rwa [hlhs, hrhs] at hIcc

/-- Exact equality identity for a contractive linear recurrence: when
`a (t + 1) = (1 - 1 / γ) * a t + b (t + 1)` for all `t < T` and `γ ≠ 0`,
`∑ t ∈ Finset.range (T + 1), a t + (γ - 1) * a T = γ * a 0 + γ * ∑ t ∈ Finset.range T, b (t + 1)`.
In particular, equality holds in `Optimization.sum_range_le_of_contraction_recurrence` whenever
`a T = 0` or `γ = 1`. -/
theorem sum_range_eq_of_contraction_recurrence {a b : ℕ → ℝ} {γ : ℝ} {T : ℕ}
    (hγ : γ ≠ 0)
    (hrec : ∀ t < T, a (t + 1) = (1 - 1 / γ) * a t + b (t + 1)) :
    (∑ t ∈ Finset.range (T + 1), a t) + (γ - 1) * a T =
      γ * a 0 + γ * ∑ t ∈ Finset.range T, b (t + 1) := by
  induction T with
  | zero =>
    simp
    ring
  | succ k ih =>
    have ih' := ih (fun t ht ↦ hrec t (Nat.lt_succ_of_lt ht))
    have hk := hrec k (Nat.lt_succ_self k)
    rw [Finset.sum_range_succ a (k + 1), Finset.sum_range_succ (fun t ↦ b (t + 1)) k]
    have hmul : γ * a (k + 1) = (γ - 1) * a k + γ * b (k + 1) := by
      have h1 : γ * (1 - 1 / γ) = γ - 1 := by
        field_simp
      calc γ * a (k + 1)
          = γ * ((1 - 1 / γ) * a k + b (k + 1)) := by rw [hk]
        _ = (γ * (1 - 1 / γ)) * a k + γ * b (k + 1) := by ring
        _ = (γ - 1) * a k + γ * b (k + 1) := by rw [h1]
    linarith

end ContractionRecurrence

/-! ### Strongly-concave smooth co-coercivity and noisy ascent -/

section StronglyConcaveNoisyAscent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Nesterov's interpolation inequality for strongly concave smooth functions:** if `0 < μ`,
`0 < L`, `f : E → ℝ` is `μ`-strongly concave on `Set.univ`, and `f` has `L`-Lipschitz gradient `g`,
then `⟪g y₁ - g y₂, y₁ - y₂⟫_ℝ ≤ -(μ * L / (μ + L)) * ‖y₁ - y₂‖ ^ 2`
`- (1 / (μ + L)) * ‖g y₁ - g y₂‖ ^ 2`. -/
theorem nesterov_coercivity_of_strongConcaveOn_of_hasLipschitzGrad {μ L : ℝ} {f : E → ℝ}
    {g : E → E} (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConcaveOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (y₁ y₂ : E) :
    ⟪g y₁ - g y₂, y₁ - y₂⟫_ℝ ≤
      -(μ * L / (μ + L)) * ‖y₁ - y₂‖ ^ 2 - (1 / (μ + L)) * ‖g y₁ - g y₂‖ ^ 2 := by
  have hconv : StrongConvexOn univ μ (-f) := hf.neg
  have hneg : TauCeti.HasLipschitzGrad L (-f) (-g) := hsmooth.neg
  have hnest := TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad
    hμ hL hconv hneg y₁ y₂
  have hsub : (-g) y₁ - (-g) y₂ = -(g y₁ - g y₂) := by
    simp only [Pi.neg_apply]
    abel
  rw [hsub, norm_neg, inner_neg_left] at hnest
  linarith

/-- Simplified co-coercivity bound at a stationary point `g yStar = 0` of a `μ`-strongly concave
function with `L`-Lipschitz gradient (`0 < μ ≤ L`):
`⟪g y, y - yStar⟫_ℝ ≤ -(1 / (2 * L)) * ‖g y‖ ^ 2 - (μ / 2) * ‖y - yStar‖ ^ 2`. -/
theorem inner_grad_sub_argmax_le_of_strongConcaveOn {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hf : StrongConcaveOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {yStar : E} (hopt : g yStar = 0) (y : E) :
    ⟪g y, y - yStar⟫_ℝ ≤
      -(1 / (2 * L)) * ‖g y‖ ^ 2 - (μ / 2) * ‖y - yStar‖ ^ 2 := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hsum_pos : 0 < μ + L := add_pos hμ hL
  have hnest := nesterov_coercivity_of_strongConcaveOn_of_hasLipschitzGrad
    hμ hL hf hsmooth y yStar
  rw [hopt, sub_zero] at hnest
  have h1 : 1 / (2 * L) ≤ 1 / (μ + L) :=
    one_div_le_one_div_of_le hsum_pos (by linarith)
  have h2 : μ / 2 ≤ μ * L / (μ + L) := by
    rw [div_le_div_iff₀ (by positivity) hsum_pos]
    nlinarith
  have hterm1 : (1 / (2 * L)) * ‖g y‖ ^ 2 ≤ (1 / (μ + L)) * ‖g y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hterm2 : (μ / 2) * ‖y - yStar‖ ^ 2 ≤ (μ * L / (μ + L)) * ‖y - yStar‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  linarith

/-- **One-step squared-distance contraction for noisy gradient ascent:** for a `μ`-strongly concave
function `f` with `L`-Lipschitz gradient `g` (`0 < μ ≤ L`), stationary point `g yStar = 0`, step
size `0 ≤ η ≤ 1 / (2 * L)`, and any noisy gradient estimate `gHat : E`, letting `y' = y + η • gHat`
and `δ = gHat - g y`,
`‖y' - yStar‖ ^ 2 ≤ (1 - η * μ) * ‖y - yStar‖ ^ 2 + 2 * η ^ 2 * ‖δ‖ ^ 2 + 2 * η * ⟪δ, y - yStar⟫_ℝ`.
-/
theorem norm_noisyAscentStep_sub_argmax_sq_le {μ L η : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη0 : 0 ≤ η) (hη : η ≤ 1 / (2 * L))
    (hf : StrongConcaveOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {yStar : E} (hopt : g yStar = 0) (y gHat : E) :
    ‖(y + η • gHat) - yStar‖ ^ 2 ≤
      (1 - η * μ) * ‖y - yStar‖ ^ 2 + 2 * η ^ 2 * ‖gHat - g y‖ ^ 2 +
        2 * η * ⟪gHat - g y, y - yStar⟫_ℝ := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hcoco := inner_grad_sub_argmax_le_of_strongConcaveOn hμ hμL hf hsmooth hopt y
  have hexpand : ‖(y + η • gHat) - yStar‖ ^ 2 =
      ‖y - yStar‖ ^ 2 + 2 * η * ⟪gHat, y - yStar⟫_ℝ + η ^ 2 * ‖gHat‖ ^ 2 := by
    have hrearr : (y + η • gHat) - yStar = (y - yStar) + η • gHat := by abel
    rw [hrearr, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hη0, mul_pow,
      real_inner_smul_right, real_inner_comm]
    ring
  have hinner_split : ⟪gHat, y - yStar⟫_ℝ = ⟪g y, y - yStar⟫_ℝ + ⟪gHat - g y, y - yStar⟫_ℝ := by
    rw [← inner_add_left, add_sub_cancel]
  have hnorm_sq_le : ‖gHat‖ ^ 2 ≤ 2 * ‖g y‖ ^ 2 + 2 * ‖gHat - g y‖ ^ 2 := by
    have hsum : gHat = g y + (gHat - g y) := by abel
    have h0 : 0 ≤ ‖g y - (gHat - g y)‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at h0
    have h1 : ‖gHat‖ ^ 2 = ‖g y‖ ^ 2 + 2 * ⟪g y, gHat - g y⟫_ℝ + ‖gHat - g y‖ ^ 2 := by
      conv_lhs => rw [hsum]
      exact norm_add_sq_real (g y) (gHat - g y)
    linarith
  have hstep_neg : η * (2 * η - 1 / L) * ‖g y‖ ^ 2 ≤ 0 := by
    have h2η : 2 * η ≤ 1 / L := by
      have hmul := mul_le_mul_of_nonneg_left hη (by norm_num : (0 : ℝ) ≤ 2)
      have hdiv : 2 * (1 / (2 * L)) = 1 / L := by
        field_simp
      linarith
    have hprod : η * (2 * η - 1 / L) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη0 (sub_nonpos.2 h2η)
    exact mul_nonpos_of_nonpos_of_nonneg hprod (sq_nonneg _)
  have hcoco_scaled : 2 * η * ⟪g y, y - yStar⟫_ℝ ≤
      -(η / L) * ‖g y‖ ^ 2 - η * μ * ‖y - yStar‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcoco (by linarith : 0 ≤ 2 * η)
    have h1 : 2 * η * (-(1 / (2 * L)) * ‖g y‖ ^ 2 - (μ / 2) * ‖y - yStar‖ ^ 2) =
        -(η / L) * ‖g y‖ ^ 2 - η * μ * ‖y - yStar‖ ^ 2 := by
      field_simp
    linarith
  have hnorm_scaled : η ^ 2 * ‖gHat‖ ^ 2 ≤
      2 * η ^ 2 * ‖g y‖ ^ 2 + 2 * η ^ 2 * ‖gHat - g y‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hnorm_sq_le (sq_nonneg η)
    linarith
  have hcoeff_id : -(η / L) * ‖g y‖ ^ 2 + 2 * η ^ 2 * ‖g y‖ ^ 2 =
      η * (2 * η - 1 / L) * ‖g y‖ ^ 2 := by
    ring
  rw [hinner_split, mul_add] at hexpand
  linarith

end StronglyConcaveNoisyAscent

/-! ### First-order characterizations of strong convexity and strong concavity -/

section FirstOrderStrongConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **First-order characterization of global strong convexity:** a Fréchet differentiable function
`f : E → ℝ` with gradient `g : E → E` is `μ`-strongly convex on `Set.univ` if and only if
`f x + ⟪g x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y` for all `x, y : E`. -/
theorem strongConvexOn_univ_iff_firstOrder {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    StrongConvexOn univ μ f ↔
      ∀ x y : E, f x + ⟪g x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y := by
  refine ⟨fun hf x y ↦ hf.add_inner_add_half_le_of_hasFDerivAt (hd x) y, fun h ↦ ?_⟩
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : E := a • x + b • y
  have hzx := h z x
  have hzy := h z y
  have hxz : x - z = b • (x - y) := by
    dsimp only [z]
    have h1 : (1 : ℝ) • x = (a + b) • x := by rw [hab]
    rw [one_smul] at h1
    rw [smul_sub]
    calc x - (a • x + b • y)
        = (a + b) • x - (a • x + b • y) := by rw [← h1]
      _ = (a • x + b • x) - (a • x + b • y) := by rw [add_smul]
      _ = b • x - b • y := by abel
  have hyz : y - z = -(a • (x - y)) := by
    dsimp only [z]
    have h1 : (1 : ℝ) • y = (a + b) • y := by rw [hab]
    rw [one_smul] at h1
    rw [smul_sub]
    calc y - (a • x + b • y)
        = (a + b) • y - (a • x + b • y) := by rw [← h1]
      _ = (a • y + b • y) - (a • x + b • y) := by rw [add_smul]
      _ = -(a • x - a • y) := by abel
  have hnx : ‖x - z‖ ^ 2 = b ^ 2 * ‖x - y‖ ^ 2 := by
    rw [hxz, norm_smul, Real.norm_of_nonneg hb, mul_pow]
  have hny : ‖y - z‖ ^ 2 = a ^ 2 * ‖x - y‖ ^ 2 := by
    rw [hyz, norm_neg, norm_smul, Real.norm_of_nonneg ha, mul_pow]
  have hin : a * ⟪g z, x - z⟫_ℝ + b * ⟪g z, y - z⟫_ℝ = 0 := by
    rw [hxz, hyz, real_inner_smul_right, inner_neg_right, real_inner_smul_right]
    ring
  have hmulx := mul_le_mul_of_nonneg_left hzx ha
  have hmuly := mul_le_mul_of_nonneg_left hzy hb
  rw [hnx] at hmulx
  rw [hny] at hmuly
  have hquad : a * ((μ / 2) * (b ^ 2 * ‖x - y‖ ^ 2)) + b * ((μ / 2) * (a ^ 2 * ‖x - y‖ ^ 2)) =
      (μ / 2) * a * b * ‖x - y‖ ^ 2 := by
    calc a * ((μ / 2) * (b ^ 2 * ‖x - y‖ ^ 2)) + b * ((μ / 2) * (a ^ 2 * ‖x - y‖ ^ 2))
        = (μ / 2) * a * b * (a + b) * ‖x - y‖ ^ 2 := by ring
      _ = (μ / 2) * a * b * ‖x - y‖ ^ 2 := by rw [hab, mul_one]
  simp only [smul_eq_mul]
  have hfsum : a * f z + b * f z = f z := by
    calc a * f z + b * f z = (a + b) * f z := by ring
      _ = f z := by rw [hab, one_mul]
  linarith

/-- **First-order characterization of global strong concavity:** a Fréchet differentiable function
`f : E → ℝ` with gradient `g : E → E` is `μ`-strongly concave on `Set.univ` if and only if
`f y ≤ f x + ⟪g x, y - x⟫_ℝ - (μ / 2) * ‖y - x‖ ^ 2` for all `x, y : E`. -/
theorem strongConcaveOn_univ_iff_firstOrder {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    StrongConcaveOn univ μ f ↔
      ∀ x y : E, f y ≤ f x + ⟪g x, y - x⟫_ℝ - (μ / 2) * ‖y - x‖ ^ 2 := by
  have hd_neg : ∀ x : E, HasFDerivAt (-f) (innerSL ℝ ((-g) x)) x := by
    intro x
    refine (hd x).neg.congr_fderiv ?_
    ext v
    simp only [neg_apply, innerSL_apply_apply, Pi.neg_apply, inner_neg_left]
  have hiff : StrongConcaveOn univ μ f ↔ StrongConvexOn univ μ (-f) :=
    ⟨fun h ↦ h.neg, fun h ↦ by
      have h' : StrongConcaveOn univ μ (- -f) := h.neg
      rwa [neg_neg] at h'⟩
  rw [hiff, strongConvexOn_univ_iff_firstOrder hd_neg]
  constructor <;> intro h x y
  · have hxy := h x y
    simp only [Pi.neg_apply, inner_neg_left] at hxy
    linarith
  · have hxy := h x y
    simp only [Pi.neg_apply, inner_neg_left]
    linarith

end FirstOrderStrongConvexity

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Global tightness of `Optimization.threePoint_projection_le` on `C = Set.univ`: in any real
inner product space, the projection inequality holds with exact equality for all `r, u, v, z`. -/
theorem threePoint_projection_eq_univ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hne : (Set.univ : Set E).Nonempty) (hcomp : IsComplete (Set.univ : Set E))
    (hconv : Convex ℝ (Set.univ : Set E)) (r u v z : E) :
    let p := GameTheory.hilbertProjection Set.univ hne hcomp hconv (r - u)
    let q := GameTheory.hilbertProjection Set.univ hne hcomp hconv (r - v)
    ⟪v, p - z⟫_ℝ =
      (1 / 2) * ‖r - z‖ ^ 2 - (1 / 2) * ‖q - z‖ ^ 2 - (1 / 2) * ‖r - p‖ ^ 2 +
        (1 / 2) * ‖u - v‖ ^ 2 := by
  intro p q
  have hp : p = r - u := GameTheory.hilbertProjection_eq_self hne hcomp hconv (mem_univ _)
  have hq : q = r - v := GameTheory.hilbertProjection_eq_self hne hcomp hconv (mem_univ _)
  rw [hp, hq]
  have h1 : ‖(r - v) - z‖ ^ 2 = ‖r - z‖ ^ 2 - 2 * ⟪r - z, v⟫_ℝ + ‖v‖ ^ 2 := by
    have hrearr : (r - v) - z = (r - z) - v := by abel
    rw [hrearr, norm_sub_sq_real]
  have h2 : ‖r - (r - u)‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [sub_sub_cancel]
  have h3 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real u v
  have h4 : ⟪v, (r - u) - z⟫_ℝ = ⟪r - z, v⟫_ℝ - ⟪u, v⟫_ℝ := by
    have hrearr : (r - u) - z = (r - z) - u := by abel
    rw [hrearr, inner_sub_right, real_inner_comm v (r - z), real_inner_comm v u]
  rw [h1, h2, h3, h4]
  ring

/-- Concrete constrained tightness witness for `Optimization.threePoint_projection_le` on
`C = Set.Icc (0 : ℝ) 1` with distinct interior projections `p = 1 / 4 ≠ 3 / 4 = q`,
`u = 1 / 4 ≠ -(1 / 4) = v`, and boundary reference point `z = 0 ∈ C`. -/
theorem threePoint_projection_eq_Icc_witness :
    let C : Set ℝ := Set.Icc 0 1
    ∃ (hne : C.Nonempty) (hcomp : IsComplete C) (hconv : Convex ℝ C),
      let r : ℝ := 1 / 2
      let u : ℝ := 1 / 4
      let v : ℝ := -(1 / 4)
      let z : ℝ := 0
      let p := GameTheory.hilbertProjection C hne hcomp hconv (r - u)
      let q := GameTheory.hilbertProjection C hne hcomp hconv (r - v)
      z ∈ C ∧ p ≠ q ∧ u ≠ v ∧
        ⟪v, p - z⟫_ℝ =
          (1 / 2) * ‖r - z‖ ^ 2 - (1 / 2) * ‖q - z‖ ^ 2 - (1 / 2) * ‖r - p‖ ^ 2 +
            (1 / 2) * ‖u - v‖ ^ 2 := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hcomp : IsComplete (Set.Icc (0 : ℝ) 1) := isClosed_Icc.isComplete
  have hconv : Convex ℝ (Set.Icc (0 : ℝ) 1) := convex_Icc 0 1
  refine ⟨hne, hcomp, hconv, ?_⟩
  have hp : GameTheory.hilbertProjection (Set.Icc (0 : ℝ) 1) hne hcomp hconv
      ((1 / 2 : ℝ) - 1 / 4) = 1 / 4 := by
    have hmem : (1 / 2 : ℝ) - 1 / 4 ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> norm_num
    rw [GameTheory.hilbertProjection_eq_self hne hcomp hconv hmem]
    norm_num
  have hq : GameTheory.hilbertProjection (Set.Icc (0 : ℝ) 1) hne hcomp hconv
      ((1 / 2 : ℝ) - -(1 / 4)) = 3 / 4 := by
    have hmem : (1 / 2 : ℝ) - -(1 / 4) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> norm_num
    rw [GameTheory.hilbertProjection_eq_self hne hcomp hconv hmem]
    norm_num
  refine ⟨by norm_num, ?_, by norm_num, ?_⟩
  · rw [hp, hq]
    norm_num
  · rw [hp, hq]
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
    norm_num

/-- Concrete tightness witness for `Optimization.sum_range_le_of_contraction_recurrence` with
contraction factor `γ = 2 > 1` and horizon `T = 2`, attaining exact equality `6 = 6`. -/
theorem sum_range_eq_of_contraction_recurrence_witness :
    let a : ℕ → ℝ := fun n ↦ if n = 0 then 4 else if n = 1 then 2 else 0
    let b : ℕ → ℝ := fun n ↦ if n = 2 then -1 else 0
    (1 : ℝ) < 2 ∧ 0 ≤ a 2 ∧
      (∀ t < 2, a (t + 1) ≤ (1 - 1 / 2) * a t + b (t + 1)) ∧
      ∑ t ∈ Finset.range 3, a t = 2 * a 0 + 2 * ∑ t ∈ Finset.range 2, b (t + 1) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro t ht
    interval_cases t <;> norm_num
  · simp [Finset.sum_range_succ]
    norm_num

/-- Concrete non-vacuity and exact tightness witness for
`Optimization.norm_noisyAscentStep_sub_argmax_sq_le` on the `1`-strongly concave, `1`-smooth
quadratic `f y = -(1 / 2) * y ^ 2` with gradient `g y = -y`, unique argmax `yStar = 0`,
boundary step size `η = 1 / 2`, nonzero iterate `y = 1`, and nonzero noise `δ = -1`. -/
theorem norm_noisyAscentStep_eq_neg_half_sq_witness :
    let f : ℝ → ℝ := fun y ↦ -(1 / 2) * y ^ 2
    let g : ℝ → ℝ := fun y ↦ -y
    StrongConcaveOn univ 1 f ∧
      TauCeti.HasLipschitzGrad 1 f g ∧
      g 0 = 0 ∧
      ‖((1 : ℝ) + (1 / 2 : ℝ) • (-2 : ℝ)) - 0‖ ^ 2 =
        (1 - (1 / 2 : ℝ) * 1) * ‖(1 : ℝ) - 0‖ ^ 2 +
          2 * (1 / 2 : ℝ) ^ 2 * ‖(-2 : ℝ) - g 1‖ ^ 2 +
          2 * (1 / 2 : ℝ) * ⟪(-2 : ℝ) - g 1, (1 : ℝ) - 0⟫_ℝ := by
  have hderiv : ∀ x : ℝ, HasFDerivAt (fun y : ℝ ↦ -(1 / 2) * y ^ 2) (innerSL ℝ (-x)) x := by
    intro x
    have h1 : HasFDerivAt (fun y : ℝ ↦ ‖y‖ ^ 2 / 2) (innerSL ℝ x) x :=
      TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x
    have hfun : (fun y : ℝ ↦ -(1 / 2) * y ^ 2) = fun y : ℝ ↦ -(‖y‖ ^ 2 / 2) := by
      ext y
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    rw [hfun]
    refine h1.neg.congr_fderiv ?_
    ext
    simp only [neg_apply, innerSL_apply_apply, inner_neg_left]
  have hsc : StrongConcaveOn univ (1 : ℝ) (fun y : ℝ ↦ -(1 / 2) * y ^ 2) := by
    rw [strongConcaveOn_univ_iff_firstOrder hderiv]
    intro x y
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hsmooth : TauCeti.HasLipschitzGrad 1 (fun y : ℝ ↦ -(1 / 2) * y ^ 2) (fun y : ℝ ↦ -y) := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num, hderiv, fun x y ↦ ?_⟩
    simp only [one_mul, neg_sub_neg, norm_sub_rev]
    exact le_rfl
  refine ⟨hsc, hsmooth, by norm_num, ?_⟩
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
  norm_num

end Witnesses

end Optimization
