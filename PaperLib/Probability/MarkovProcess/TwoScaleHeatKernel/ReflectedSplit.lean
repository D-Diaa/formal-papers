/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.MarkovProcess.TwoScaleHeatKernel.Euclidean

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Neumann-Split Brownian Motion and Lower-HKE Sharpness Counterexample

Unconditional construction (under standard Lean axioms) of Neumann-split reflected Brownian motion
on $(-\infty, 0) \sqcup [0, \infty)$:

* `ProbabilityTheory.splitHeatKernel`: transition density
  $p_t^{\mathrm{split}}(x, y) = K_{t/2}(x - y) + K_{t/2}(x + y)$ when $x, y$ lie in the same
  component $[0, \infty)$ or $(-\infty, 0)$, and $0$ across $0$.
* `ProbabilityTheory.splitHeatSemigroup`: strongly continuous symmetric contraction semigroup
  on $L^2(\mathbb{R}, \mathrm{volume})$ built via half-line projections and even reflections.
* `ProbabilityTheory.isSymmetricHeatKernel_splitHeatKernel`: proof that
  `(splitHeatSemigroup, splitHeatKernel)` satisfies `IsSymmetricHeatKernel`.
* `ProbabilityTheory.splitHeatKernel_le_two_mul_euclidean`: pointwise upper bound
  $p_t^{\mathrm{split}}(x, y) \le 2\,p_t^{\mathbb{R}}(x, y)$, yielding the two-scale Gaussian
  upper HKE bound `splitHeatKernel_upper_hke`.
* `ProbabilityTheory.not_satisfiesWeakBE_splitHeatKernel`: proof that
  `SatisfiesWeakBE volume splitHeatKernel 2 2 κ₁ κ₂` fails for every $\kappa_1, \kappa_2 \in
  \mathbb{R}$, showing that volume regularity, symmetry, conservativity, and the Gaussian upper
  HKE bound alone do not imply $\mathrm{wBE}(\kappa_1, \kappa_2)$ without the lower HKE bound.

## Main declarations

* `ProbabilityTheory.splitHeatKernel`, `ProbabilityTheory.splitHeatSemigroup`
* `ProbabilityTheory.isSymmetricHeatKernel_splitHeatKernel`
* `ProbabilityTheory.splitHeatKernel_le_two_mul_euclidean`,
  `ProbabilityTheory.splitHeatKernel_upper_hke`
* `ProbabilityTheory.not_satisfiesWeakBE_splitHeatKernel`
-/

public section

open Filter MeasureTheory Set Topology
open scoped Pointwise
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Split Kernel Definition, Symmetry, Conservativity, and Chapman–Kolmogorov -/

section SplitKernel

/-- Neumann-split reflected Brownian heat kernel on $(-\infty, 0) \sqcup [0, \infty)$:
$p_t^{\mathrm{split}}(x, y) = K_{t/2}(x - y) + K_{t/2}(x + y)$ when $x, y$ lie on the same side
of $0$, and $0$ when $x$ and $y$ lie on opposite sides of $0$ ($t > 0$). -/
@[expose]
noncomputable def splitHeatKernel (t x y : ℝ) : ℝ :=
  if 0 < t then
    if (0 ≤ x ∧ 0 ≤ y) ∨ (x < 0 ∧ y < 0) then
      TauCeti.heatKernel (t / 2) (x - y) + TauCeti.heatKernel (t / 2) (x + y)
    else 0
  else 0

/-- Definitional unfolding of `ProbabilityTheory.splitHeatKernel`. -/
lemma splitHeatKernel_def (t x y : ℝ) :
    splitHeatKernel t x y =
      if 0 < t then
        if (0 ≤ x ∧ 0 ≤ y) ∨ (x < 0 ∧ y < 0) then
          TauCeti.heatKernel (t / 2) (x - y) + TauCeti.heatKernel (t / 2) (x + y)
        else 0
      else 0 := rfl

/-- Vanishing of `splitHeatKernel` at $t \le 0$. -/
@[simp, grind =]
lemma splitHeatKernel_of_nonpos {t : ℝ} (ht : t ≤ 0) (x y : ℝ) :
    splitHeatKernel t x y = 0 := by
  simp [splitHeatKernel_def, not_lt.mpr ht]

/-- Vanishing of `splitHeatKernel` at $t = 0$. -/
lemma splitHeatKernel_zero (x y : ℝ) : splitHeatKernel 0 x y = 0 :=
  splitHeatKernel_of_nonpos le_rfl x y

/-- Evaluation of `splitHeatKernel` when $t > 0$ and $x, y \ge 0$. -/
@[simp, grind =]
lemma splitHeatKernel_of_nonneg_nonneg {t : ℝ} (ht : 0 < t) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    splitHeatKernel t x y =
      TauCeti.heatKernel (t / 2) (x - y) + TauCeti.heatKernel (t / 2) (x + y) := by
  simp [splitHeatKernel_def, ht, hx, hy]

/-- Evaluation of `splitHeatKernel` when $t > 0$ and $x, y < 0$. -/
@[simp, grind =]
lemma splitHeatKernel_of_neg_neg {t : ℝ} (ht : 0 < t) {x y : ℝ}
    (hx : x < 0) (hy : y < 0) :
    splitHeatKernel t x y =
      TauCeti.heatKernel (t / 2) (x - y) + TauCeti.heatKernel (t / 2) (x + y) := by
  simp [splitHeatKernel_def, ht, hx, hy]

/-- Vanishing of `splitHeatKernel` across the split at $0$. -/
lemma splitHeatKernel_of_opp_sign {t x y : ℝ} (h : ¬ ((0 ≤ x ∧ 0 ≤ y) ∨ (x < 0 ∧ y < 0))) :
    splitHeatKernel t x y = 0 := by
  by_cases ht : 0 < t
  · simp [splitHeatKernel_def, ht, h]
  · simp [not_lt.mp ht]

/-- Spatial symmetry of `splitHeatKernel`. -/
lemma splitHeatKernel_symm (t x y : ℝ) : splitHeatKernel t x y = splitHeatKernel t y x := by
  by_cases ht : 0 < t
  · by_cases h : (0 ≤ x ∧ 0 ≤ y) ∨ (x < 0 ∧ y < 0)
    · have h' : (0 ≤ y ∧ 0 ≤ x) ∨ (y < 0 ∧ x < 0) := by tauto
      simp only [splitHeatKernel_def, ht, h, h', ↓reduceIte]
      rw [← TauCeti.heatKernel_neg (x := x - y), neg_sub, add_comm x y]
    · have h' : ¬ ((0 ≤ y ∧ 0 ≤ x) ∨ (y < 0 ∧ x < 0)) := by tauto
      rw [splitHeatKernel_of_opp_sign h, splitHeatKernel_of_opp_sign h']
  · simp [not_lt.mp ht]

/-- Nonnegativity of `splitHeatKernel`. -/
lemma splitHeatKernel_nonneg (t x y : ℝ) : 0 ≤ splitHeatKernel t x y := by
  by_cases ht : 0 < t
  · by_cases h : (0 ≤ x ∧ 0 ≤ y) ∨ (x < 0 ∧ y < 0)
    · simp only [splitHeatKernel_def, ht, h, ↓reduceIte]
      exact add_nonneg (TauCeti.heatKernel_pos (half_pos ht) _).le
        (TauCeti.heatKernel_pos (half_pos ht) _).le
    · rw [splitHeatKernel_of_opp_sign h]
  · simp [not_lt.mp ht]

private lemma integrable_heatKernel_sub {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Integrable (fun y : ℝ ↦ TauCeti.heatKernel (s / 2) (x - y)) volume := by
  have hfn : (fun y : ℝ ↦ TauCeti.heatKernel (s / 2) (x - y)) =
      fun y : ℝ ↦ TauCeti.heatKernel (s / 2) (y - x) := by
    ext y; rw [← TauCeti.heatKernel_neg, neg_sub]
  rw [hfn]
  exact (TauCeti.integrable_heatKernel (E := ℝ) (half_pos hs)).comp_sub_right x

private lemma integrable_heatKernel_add {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Integrable (fun y : ℝ ↦ TauCeti.heatKernel (s / 2) (x + y)) volume := by
  have hfn : (fun y : ℝ ↦ TauCeti.heatKernel (s / 2) (x + y)) =
      fun y : ℝ ↦ TauCeti.heatKernel (s / 2) (-x - y) := by
    ext y
    rw [← TauCeti.heatKernel_neg (x := x + y)]
    congr 1; ring
  rw [hfn]
  exact integrable_heatKernel_sub hs (-x)

private lemma integrable_splitHeatKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y ↦ splitHeatKernel t x y) volume := by
  have hint1 := integrable_heatKernel_sub ht x
  have hint2 := integrable_heatKernel_add ht x
  refine (hint1.add hint2).mono' ?_ (ae_of_all _ fun y ↦ ?_)
  · by_cases hx : 0 ≤ x
    · have hfn : (fun y ↦ splitHeatKernel t x y) =
          (Set.Ici 0).indicator
            (fun y ↦ TauCeti.heatKernel (t / 2) (x - y) + TauCeti.heatKernel (t / 2) (x + y)) := by
        ext y
        by_cases hy : 0 ≤ y
        · simp [ht, hx, hy]
        · push Not at hy
          simp [splitHeatKernel_def, ht, hx, hy, hy.not_ge, hx.not_gt]
      rw [hfn]
      exact (hint1.add hint2).aestronglyMeasurable.indicator measurableSet_Ici
    · push Not at hx
      have hfn : (fun y ↦ splitHeatKernel t x y) =
          (Set.Iio 0).indicator
            (fun y ↦ TauCeti.heatKernel (t / 2) (x - y) + TauCeti.heatKernel (t / 2) (x + y)) := by
        ext y
        by_cases hy : y < 0
        · simp [ht, hx, hy]
        · push Not at hy
          simp [splitHeatKernel_def, ht, hx, hy, hx.not_ge, hy.not_gt]
      rw [hfn]
      exact (hint1.add hint2).aestronglyMeasurable.indicator measurableSet_Iio
  · rw [Real.norm_of_nonneg (splitHeatKernel_nonneg t x y)]
    by_cases h : (0 ≤ x ∧ 0 ≤ y) ∨ (x < 0 ∧ y < 0)
    · simp [splitHeatKernel_def, ht, h]
    · rw [splitHeatKernel_of_opp_sign h]
      exact add_nonneg (TauCeti.heatKernel_pos (half_pos ht) _).le
        (TauCeti.heatKernel_pos (half_pos ht) _).le

private lemma integral_splitHeatKernel_eq_one {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∫ y : ℝ, splitHeatKernel t x y = 1 := by
  have hint_pos := integrable_heatKernel_sub ht x
  have hint_add := integrable_heatKernel_add ht x
  have h_refl : ∀ s : Set ℝ,
      (fun y : ℝ ↦ s.indicator (fun z ↦ TauCeti.heatKernel (t / 2) (x + z)) y) =
      fun y ↦ (-s).indicator (fun z ↦ TauCeti.heatKernel (t / 2) (x - z)) (-y) := by
    intro s; ext y
    by_cases hy : y ∈ s
    · have hny : -y ∈ -s := Set.mem_neg.mpr (by simpa using hy)
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hny, sub_neg_eq_add]
    · have hny : -y ∉ -s := fun h ↦ hy (by simpa using h)
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hny]
  have hint_sub_whole : ∫ y : ℝ, TauCeti.heatKernel (t / 2) (x - y) = 1 := by
    have h1 : (fun y : ℝ ↦ TauCeti.heatKernel (t / 2) (x - y)) =
        fun y ↦ TauCeti.heatKernel (t / 2) (y - x) := by
      ext y; rw [← TauCeti.heatKernel_neg, neg_sub]
    rw [h1, integral_sub_right_eq_self (TauCeti.heatKernel (t / 2)) x,
      TauCeti.integral_heatKernel (half_pos ht)]
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ici 0) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1 h2
  by_cases hx : 0 ≤ x
  · have hfn : (fun y ↦ splitHeatKernel t x y) =
        fun y ↦ (Set.Ici 0).indicator (fun z ↦ TauCeti.heatKernel (t / 2) (x - z)) y +
          (Set.Ici 0).indicator (fun z ↦ TauCeti.heatKernel (t / 2) (x + z)) y := by
      ext y
      by_cases hy : 0 ≤ y
      · simp [ht, hx, hy]
      · push Not at hy
        simp [splitHeatKernel_def, ht, hx, hy, hy.not_ge, hx.not_gt]
    rw [hfn, integral_add (hint_pos.indicator measurableSet_Ici)
      (hint_add.indicator measurableSet_Ici), h_refl (Set.Ici 0), integral_neg_eq_self]
    have h_iic : -(Set.Ici (0 : ℝ)) = Set.Iic 0 := by ext y; simp
    rw [h_iic, integral_indicator measurableSet_Ici, integral_indicator measurableSet_Iic,
      ← setIntegral_congr_set Iio_ae_eq_Iic, add_comm,
      ← setIntegral_union hdisj measurableSet_Ici
        hint_pos.integrableOn hint_pos.integrableOn,
      Set.Iio_union_Ici, setIntegral_univ, hint_sub_whole]
  · push Not at hx
    have hfn : (fun y ↦ splitHeatKernel t x y) =
        fun y ↦ (Set.Iio 0).indicator (fun z ↦ TauCeti.heatKernel (t / 2) (x - z)) y +
          (Set.Iio 0).indicator (fun z ↦ TauCeti.heatKernel (t / 2) (x + z)) y := by
      ext y
      by_cases hy : y < 0
      · simp [ht, hx, hy]
      · push Not at hy
        simp [splitHeatKernel_def, ht, hx, hy, hx.not_ge, hy.not_gt]
    rw [hfn, integral_add (hint_pos.indicator measurableSet_Iio)
      (hint_add.indicator measurableSet_Iio), h_refl (Set.Iio 0), integral_neg_eq_self]
    have h_ioi : -(Set.Iio (0 : ℝ)) = Set.Ioi 0 := by ext y; simp
    rw [h_ioi, integral_indicator measurableSet_Iio, integral_indicator measurableSet_Ioi,
      setIntegral_congr_set Ioi_ae_eq_Ici,
      ← setIntegral_union hdisj measurableSet_Ici
        hint_pos.integrableOn hint_pos.integrableOn,
      Set.Iio_union_Ici, setIntegral_univ, hint_sub_whole]

private lemma chapmanKolmogorov_splitHeatKernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    splitHeatKernel (s + t) x y = ∫ z : ℝ, splitHeatKernel s x z * splitHeatKernel t z y := by
  have hck := (isSymmetricHeatKernel_euclideanHeatKernel ℝ).chapmanKolmogorov hs ht
  have hint_prod : ∀ a b : ℝ,
      Integrable (fun z : ℝ ↦
        TauCeti.heatKernel (s / 2) (a - z) * TauCeti.heatKernel (t / 2) (z - b)) := by
    intro a b
    simpa only [euclideanHeatKernel_of_pos ℝ hs, euclideanHeatKernel_of_pos ℝ ht] using
      (isSymmetricHeatKernel_euclideanHeatKernel ℝ).integrable_mul hs ht a b
  have hck_std : ∀ a b : ℝ,
      TauCeti.heatKernel ((s + t) / 2) (a - b) =
        ∫ z : ℝ, TauCeti.heatKernel (s / 2) (a - z) * TauCeti.heatKernel (t / 2) (z - b) := by
    intro a b
    simpa only [euclideanHeatKernel_of_pos ℝ (add_pos hs ht), euclideanHeatKernel_of_pos ℝ hs,
      euclideanHeatKernel_of_pos ℝ ht] using hck a b
  let g : ℝ → ℝ := fun z ↦
    (TauCeti.heatKernel (s / 2) (x - z) + TauCeti.heatKernel (s / 2) (x + z)) *
      (TauCeti.heatKernel (t / 2) (z - y) + TauCeti.heatKernel (t / 2) (z + y))
  have hg_even : ∀ z : ℝ, g (-z) = g z := by
    intro z
    dsimp only [g]
    have h1 : TauCeti.heatKernel (t / 2) (-z - y) = TauCeti.heatKernel (t / 2) (z + y) := by
      rw [← TauCeti.heatKernel_neg, neg_sub, sub_neg_eq_add, add_comm]
    have h2 : TauCeti.heatKernel (t / 2) (-z + y) = TauCeti.heatKernel (t / 2) (z - y) := by
      rw [← TauCeti.heatKernel_neg]; congr 1; ring
    rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm (TauCeti.heatKernel (s / 2) (x + z)), h1, h2,
      add_comm (TauCeti.heatKernel (t / 2) (z + y))]
  have h1 : Integrable (fun z : ℝ ↦
      TauCeti.heatKernel (s / 2) (x - z) * TauCeti.heatKernel (t / 2) (z - y)) := hint_prod x y
  have h2 : Integrable (fun z : ℝ ↦
      TauCeti.heatKernel (s / 2) (x - z) * TauCeti.heatKernel (t / 2) (z + y)) := by
    simpa only [sub_neg_eq_add] using hint_prod x (-y)
  have h3 : Integrable (fun z : ℝ ↦
      TauCeti.heatKernel (s / 2) (x + z) * TauCeti.heatKernel (t / 2) (z - y)) := by
    have hfn : (fun z : ℝ ↦
          TauCeti.heatKernel (s / 2) (x + z) * TauCeti.heatKernel (t / 2) (z - y)) =
        fun z : ℝ ↦ TauCeti.heatKernel (s / 2) (x - (-z)) *
          TauCeti.heatKernel (t / 2) ((-z) - (-y)) := by
      ext z
      rw [sub_neg_eq_add, show (-z) - (-y) = -(z - y) by ring, TauCeti.heatKernel_neg]
    rw [hfn]
    exact (hint_prod x (-y)).comp_neg
  have h4 : Integrable (fun z : ℝ ↦
      TauCeti.heatKernel (s / 2) (x + z) * TauCeti.heatKernel (t / 2) (z + y)) := by
    have hfn : (fun z : ℝ ↦
          TauCeti.heatKernel (s / 2) (x + z) * TauCeti.heatKernel (t / 2) (z + y)) =
        fun z : ℝ ↦ TauCeti.heatKernel (s / 2) (x - (-z)) *
          TauCeti.heatKernel (t / 2) ((-z) - y) := by
      ext z
      rw [sub_neg_eq_add, show (-z) - y = -(z + y) by ring, TauCeti.heatKernel_neg]
    rw [hfn]
    exact (hint_prod x y).comp_neg
  have hexp : g = fun z ↦
      ((TauCeti.heatKernel (s / 2) (x - z) * TauCeti.heatKernel (t / 2) (z - y) +
        TauCeti.heatKernel (s / 2) (x - z) * TauCeti.heatKernel (t / 2) (z + y)) +
        TauCeti.heatKernel (s / 2) (x + z) * TauCeti.heatKernel (t / 2) (z - y)) +
        TauCeti.heatKernel (s / 2) (x + z) * TauCeti.heatKernel (t / 2) (z + y) := by
    ext z; dsimp only [g]; ring
  have hg_int : Integrable g volume := by
    rw [hexp]
    exact ((h1.add h2).add h3).add h4
  have hg_whole : ∫ z : ℝ, g z =
      2 * (TauCeti.heatKernel ((s + t) / 2) (x - y) +
        TauCeti.heatKernel ((s + t) / 2) (x + y)) := by
    have h12 : Integrable (fun z : ℝ ↦
        TauCeti.heatKernel (s / 2) (x - z) * TauCeti.heatKernel (t / 2) (z - y) +
        TauCeti.heatKernel (s / 2) (x - z) * TauCeti.heatKernel (t / 2) (z + y)) volume :=
      h1.add h2
    have h123 : Integrable (fun z : ℝ ↦
        (TauCeti.heatKernel (s / 2) (x - z) * TauCeti.heatKernel (t / 2) (z - y) +
          TauCeti.heatKernel (s / 2) (x - z) * TauCeti.heatKernel (t / 2) (z + y)) +
          TauCeti.heatKernel (s / 2) (x + z) * TauCeti.heatKernel (t / 2) (z - y)) volume :=
      h12.add h3
    rw [hexp, integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]
    have i1 : (∫ z : ℝ, TauCeti.heatKernel (s / 2) (x - z) * TauCeti.heatKernel (t / 2) (z - y)) =
        TauCeti.heatKernel ((s + t) / 2) (x - y) := (hck_std x y).symm
    have i2 : (∫ z : ℝ, TauCeti.heatKernel (s / 2) (x - z) * TauCeti.heatKernel (t / 2) (z + y)) =
        TauCeti.heatKernel ((s + t) / 2) (x + y) := by
      simpa only [sub_neg_eq_add] using (hck_std x (-y)).symm
    have i3 : (∫ z : ℝ, TauCeti.heatKernel (s / 2) (x + z) * TauCeti.heatKernel (t / 2) (z - y)) =
        TauCeti.heatKernel ((s + t) / 2) (x + y) := by
      have hfn : (fun z : ℝ ↦
            TauCeti.heatKernel (s / 2) (x + z) * TauCeti.heatKernel (t / 2) (z - y)) =
          fun z : ℝ ↦ TauCeti.heatKernel (s / 2) (x - (-z)) *
            TauCeti.heatKernel (t / 2) ((-z) - (-y)) := by
        ext z
        rw [sub_neg_eq_add, show (-z) - (-y) = -(z - y) by ring, TauCeti.heatKernel_neg]
      rw [hfn, integral_neg_eq_self (fun w ↦
        TauCeti.heatKernel (s / 2) (x - w) * TauCeti.heatKernel (t / 2) (w - -y)) volume,
        ← hck_std x (-y), sub_neg_eq_add]
    have i4 : (∫ z : ℝ, TauCeti.heatKernel (s / 2) (x + z) * TauCeti.heatKernel (t / 2) (z + y)) =
        TauCeti.heatKernel ((s + t) / 2) (x - y) := by
      have hfn : (fun z : ℝ ↦
            TauCeti.heatKernel (s / 2) (x + z) * TauCeti.heatKernel (t / 2) (z + y)) =
          fun z : ℝ ↦ TauCeti.heatKernel (s / 2) (x - (-z)) *
            TauCeti.heatKernel (t / 2) ((-z) - y) := by
        ext z
        rw [sub_neg_eq_add, show (-z) - y = -(z + y) by ring, TauCeti.heatKernel_neg]
      rw [hfn, integral_neg_eq_self (fun w ↦
        TauCeti.heatKernel (s / 2) (x - w) * TauCeti.heatKernel (t / 2) (w - y)) volume,
        ← hck_std x y]
    rw [i1, i2, i3, i4]
    ring
  have hg_iic_eq_ici : ∫ z in Set.Iic 0, g z = ∫ z in Set.Ici 0, g z := by
    have hneg := integral_neg_eq_self (fun z ↦ (Set.Ici 0).indicator g z) volume
    have hind : (fun z : ℝ ↦ (Set.Ici 0).indicator g (-z)) = (Set.Iic 0).indicator g := by
      ext z
      by_cases hz : z ≤ 0
      · simp [hz, hg_even]
      · push Not at hz; simp [hz.not_ge]
    rw [← integral_indicator measurableSet_Ici, ← hneg, hind,
      integral_indicator measurableSet_Iic]
  have hg_half : ∫ z in Set.Ici 0, g z =
      TauCeti.heatKernel ((s + t) / 2) (x - y) + TauCeti.heatKernel ((s + t) / 2) (x + y) := by
    have h_ioi : ∫ z in Set.Ioi 0, g z = ∫ z in Set.Ici 0, g z :=
      setIntegral_congr_set Ioi_ae_eq_Ici
    have h_sum : (∫ z in Set.Iic 0, g z) + (∫ z in Set.Ioi 0, g z) = ∫ z : ℝ, g z := by
      have hadd := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hg_int
      rwa [compl_Iic] at hadd
    linarith
  have hg_half_neg : ∫ z in Set.Iio 0, g z =
      TauCeti.heatKernel ((s + t) / 2) (x - y) + TauCeti.heatKernel ((s + t) / 2) (x + y) := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic, hg_iic_eq_ici, hg_half]
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [splitHeatKernel_of_nonneg_nonneg (add_pos hs ht) hx hy, ← hg_half,
      ← integral_indicator measurableSet_Ici]
    congr 1; ext z
    by_cases hz : 0 ≤ z
    · simp [hs, ht, hx, hy, hz, g]
    · push Not at hz
      rw [Set.indicator_of_notMem (show z ∉ Set.Ici (0 : ℝ) from hz.not_ge),
        splitHeatKernel_of_opp_sign (t := s) (x := x) (y := z)
          (by intro c; rcases c with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith), zero_mul]
  · push Not at hy
    rw [splitHeatKernel_of_opp_sign (by intro h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith)]
    symm
    refine integral_eq_zero_of_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [Pi.zero_apply]
    by_cases hz : 0 ≤ z
    · rw [splitHeatKernel_of_opp_sign (t := t) (x := z) (y := y)
        (by intro h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith), mul_zero]
    · push Not at hz
      rw [splitHeatKernel_of_opp_sign (t := s) (x := x) (y := z)
        (by intro h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith), zero_mul]
  · push Not at hx
    rw [splitHeatKernel_of_opp_sign (by intro h; rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith)]
    symm
    refine integral_eq_zero_of_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [Pi.zero_apply]
    by_cases hz : 0 ≤ z
    · rw [splitHeatKernel_of_opp_sign (t := s) (x := x) (y := z)
        (by intro h; rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith), zero_mul]
    · push Not at hz
      rw [splitHeatKernel_of_opp_sign (t := t) (x := z) (y := y)
        (by intro h; rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith), mul_zero]
  · push Not at hx hy
    rw [splitHeatKernel_of_neg_neg (add_pos hs ht) hx hy, ← hg_half_neg,
      ← integral_indicator measurableSet_Iio]
    congr 1; ext z
    by_cases hz : z < 0
    · simp [hs, ht, hx, hy, hz, g]
    · push Not at hz
      rw [Set.indicator_of_notMem (show z ∉ Set.Iio (0 : ℝ) from hz.not_gt),
        splitHeatKernel_of_opp_sign (t := s) (x := x) (y := z)
          (by intro c; rcases c with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith), zero_mul]

end SplitKernel

/-! ### 2. `splitHeatSemigroup` and `IsSymmetricHeatKernel` -/

section SplitSemigroup

private noncomputable def halfLineProj (s : Set ℝ) (hs : MeasurableSet s) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator (f : ℝ → ℝ))
      map_add' := fun f g ↦ by
        apply Lp.ext
        have h1 := ((Lp.memLp (f + g)).indicator hs.nullMeasurableSet).coeFn_toLp
        have h2 := ((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp
        have h3 := ((Lp.memLp g).indicator hs.nullMeasurableSet).coeFn_toLp
        filter_upwards [h1, h2, h3, Lp.coeFn_add
          (((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator (f : ℝ → ℝ)))
          (((Lp.memLp g).indicator hs.nullMeasurableSet).toLp (s.indicator (g : ℝ → ℝ))),
          Lp.coeFn_add f g] with x hx1 hx2 hx3 hadd hfg
        rw [hx1, hadd, Pi.add_apply, hx2, hx3]
        by_cases hx : x ∈ s
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, hfg,
            Pi.add_apply]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx,
            add_zero]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        have h1 := ((Lp.memLp (c • f)).indicator hs.nullMeasurableSet).coeFn_toLp
        have h2 := ((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp
        filter_upwards [h1, h2, Lp.coeFn_smul c
          (((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator (f : ℝ → ℝ))),
          Lp.coeFn_smul c f] with x hx1 hx2 hsm hcf
        simp only [RingHom.id_apply]
        rw [hx1, hsm, Pi.smul_apply, hx2]
        by_cases hx : x ∈ s
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hcf, Pi.smul_apply]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero] }
    1 (fun f ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp f).ne ?_
      refine (eLpNorm_congr_ae
        (((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp)).trans_le ?_
      refine eLpNorm_mono_eNorm ((Lp.aestronglyMeasurable f).indicator hs) fun x ↦ ?_
      by_cases hx : x ∈ s <;> simp [hx])

private lemma halfLineProj_coeFn {s : Set ℝ} (hs : MeasurableSet s)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (halfLineProj s hs f : ℝ → ℝ) =ᵐ[volume] s.indicator (f : ℝ → ℝ) :=
  ((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp

private lemma halfLineProj_symm {s : Set ℝ} (hs : MeasurableSet s)
    (u v : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪halfLineProj s hs u, v⟫ = ⟪u, halfLineProj s hs v⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [halfLineProj_coeFn hs u, halfLineProj_coeFn hs v] with x hu hv
  rw [hu, hv]
  by_cases hx : x ∈ s <;> simp [hx]

private lemma halfLineProj_idemp {s : Set ℝ} (hs : MeasurableSet s)
    (u : Lp ℝ 2 (volume : Measure ℝ)) :
    halfLineProj s hs (halfLineProj s hs u) = halfLineProj s hs u := by
  apply Lp.ext
  filter_upwards [halfLineProj_coeFn hs (halfLineProj s hs u), halfLineProj_coeFn hs u]
    with x h1 h2
  rw [h1]
  by_cases hx : x ∈ s <;> simp [hx, h2]

private lemma halfLineProj_disjoint {s₁ s₂ : Set ℝ} (hs₁ : MeasurableSet s₁)
    (hs₂ : MeasurableSet s₂) (hdisj : Disjoint s₁ s₂) (u : Lp ℝ 2 (volume : Measure ℝ)) :
    halfLineProj s₁ hs₁ (halfLineProj s₂ hs₂ u) = 0 := by
  apply Lp.ext
  filter_upwards [halfLineProj_coeFn hs₁ (halfLineProj s₂ hs₂ u), halfLineProj_coeFn hs₂ u,
    Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x h1 h2 h0
  rw [h1, h0, Pi.zero_apply]
  by_cases hx : x ∈ s₁
  · have hx2 : x ∉ s₂ := Set.disjoint_left.mp hdisj hx
    simp [hx, hx2, h2]
  · simp [hx]

private lemma halfLineProj_Ici_add_Iio (u : Lp ℝ 2 (volume : Measure ℝ)) :
    halfLineProj (Set.Ici 0) measurableSet_Ici u +
      halfLineProj (Set.Iio 0) measurableSet_Iio u = u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (halfLineProj (Set.Ici 0) measurableSet_Ici u)
      (halfLineProj (Set.Iio 0) measurableSet_Iio u),
    halfLineProj_coeFn measurableSet_Ici u, halfLineProj_coeFn measurableSet_Iio u] with x ha h1 h2
  rw [ha, Pi.add_apply, h1, h2]
  by_cases hx : 0 ≤ x <;> simp [hx]

private noncomputable def negLpCLM :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := Lp.compMeasurePreserving (fun x : ℝ ↦ -x) (Measure.measurePreserving_neg volume)
      map_add' := fun f g ↦ map_add _ f g
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards
          [Lp.coeFn_compMeasurePreserving (c • f) (Measure.measurePreserving_neg volume),
          (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (Lp.coeFn_smul c f),
          Lp.coeFn_smul c (Lp.compMeasurePreserving (fun x : ℝ ↦ -x)
            (Measure.measurePreserving_neg volume) f),
          Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)]
          with x h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, Function.comp_apply, h2, Pi.smul_apply, h3, Pi.smul_apply, h4,
          Function.comp_apply] }
    1 (fun f ↦ by
      rw [one_mul]
      exact (Lp.norm_compMeasurePreserving f (Measure.measurePreserving_neg volume)).le)

private lemma negLpCLM_coeFn (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (negLpCLM f : ℝ → ℝ) =ᵐ[volume] fun x ↦ (f : ℝ → ℝ) (-x) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

private lemma negLpCLM_invol (f : Lp ℝ 2 (volume : Measure ℝ)) :
    negLpCLM (negLpCLM f) = f := by
  apply Lp.ext
  have hmap := negLpCLM_coeFn (negLpCLM f)
  have hmap2 : ∀ᵐ x : ℝ ∂volume, (negLpCLM f : ℝ → ℝ) (-x) = (f : ℝ → ℝ) (-(-x)) :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (negLpCLM_coeFn f)
  filter_upwards [hmap, hmap2] with x h1 h2
  rw [h1, h2, neg_neg]

private lemma negLpCLM_symm (u v : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪negLpCLM u, v⟫ = ⟪u, negLpCLM v⟫ := by
  rw [L2.inner_def, L2.inner_def, ← integral_neg_eq_self _ volume]
  refine integral_congr_ae ?_
  have h1 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (negLpCLM_coeFn u)
  filter_upwards [h1, negLpCLM_coeFn v] with x hu hv
  rw [hu, neg_neg, hv, real_inner_comm]

private lemma negLpCLM_comm_heat (t : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (euclideanHeatSemigroup ℝ).op t (negLpCLM f) =
      negLpCLM ((euclideanHeatSemigroup ℝ).op t f) := by
  by_cases ht : 0 < t
  · apply Lp.ext
    have hker := isSymmetricHeatKernel_euclideanHeatKernel ℝ
    have hL := hker.op_ae_eq ht (negLpCLM f)
    have hR1 := negLpCLM_coeFn ((euclideanHeatSemigroup ℝ).op t f)
    have hR2 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
      (hker.op_ae_eq ht f)
    filter_upwards [hL, hR1, hR2] with x hxL hxR1 hxR2
    rw [hxL, hxR1, hxR2, heatKernelOp_apply, heatKernelOp_apply, ← integral_neg_eq_self _ volume]
    refine integral_congr_ae ?_
    filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
      (negLpCLM_coeFn f)] with y hy
    rw [hy, neg_neg, euclideanHeatKernel_of_pos ℝ ht, euclideanHeatKernel_of_pos ℝ ht,
      ← TauCeti.heatKernel_neg (x := -x - y)]
    congr 2; ring
  · have hnn : Real.toNNReal (t / 2) = 0 :=
      Real.toNNReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (not_lt.mp ht) zero_le_two)
    simp [euclideanHeatSemigroup_op_apply, hnn, TauCeti.heatSemigroup_zero]

private lemma halfLineProj_Ici_negLp (u : Lp ℝ 2 (volume : Measure ℝ)) :
    halfLineProj (Set.Ici 0) measurableSet_Ici
      (negLpCLM (halfLineProj (Set.Ici 0) measurableSet_Ici u)) = 0 := by
  apply Lp.ext
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff, show {x : ℝ | ¬ x ≠ 0} = ({0} : Set ℝ) by ext x; simp]; simp
  filter_upwards [halfLineProj_coeFn measurableSet_Ici _,
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
      (halfLineProj_coeFn measurableSet_Ici u),
    negLpCLM_coeFn (halfLineProj (Set.Ici 0) measurableSet_Ici u),
    Lp.coeFn_zero ℝ 2 (volume : Measure ℝ), hne] with x h1 h2 h3 h0 hx
  rw [h1, h0, Pi.zero_apply]
  by_cases hx0 : 0 ≤ x
  · have hpos : 0 < x := lt_of_le_of_ne hx0 hx.symm
    have hnx : ¬ 0 ≤ -x := by linarith
    rw [Set.indicator_of_mem hx0, h3, h2,
      Set.indicator_of_notMem (show -x ∉ Set.Ici (0 : ℝ) from hnx)]
  · simp [hx0]

private lemma halfLineProj_Iio_negLp (u : Lp ℝ 2 (volume : Measure ℝ)) :
    halfLineProj (Set.Iio 0) measurableSet_Iio
      (negLpCLM (halfLineProj (Set.Iio 0) measurableSet_Iio u)) = 0 := by
  apply Lp.ext
  filter_upwards [halfLineProj_coeFn measurableSet_Iio _,
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
      (halfLineProj_coeFn measurableSet_Iio u),
    negLpCLM_coeFn (halfLineProj (Set.Iio 0) measurableSet_Iio u),
    Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x h1 h2 h3 h0
  rw [h1, h0, Pi.zero_apply]
  by_cases hx0 : x < 0
  · have hnx : ¬ -x < 0 := by linarith
    rw [Set.indicator_of_mem hx0, h3, h2,
      Set.indicator_of_notMem (show -x ∉ Set.Iio (0 : ℝ) from hnx)]
  · simp [hx0]

private lemma halfLineProj_Ici_even_decomp {w : Lp ℝ 2 (volume : Measure ℝ)}
    (hw : negLpCLM w = w) :
    halfLineProj (Set.Ici 0) measurableSet_Ici w +
      negLpCLM (halfLineProj (Set.Ici 0) measurableSet_Ici w) = w := by
  apply Lp.ext
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff, show {x : ℝ | ¬ x ≠ 0} = ({0} : Set ℝ) by ext x; simp]; simp
  have hw_ae : (fun x ↦ (w : ℝ → ℝ) (-x)) =ᵐ[volume] (w : ℝ → ℝ) :=
    (negLpCLM_coeFn w).symm.trans (by rw [hw])
  filter_upwards [Lp.coeFn_add (halfLineProj (Set.Ici 0) measurableSet_Ici w)
      (negLpCLM (halfLineProj (Set.Ici 0) measurableSet_Ici w)),
    halfLineProj_coeFn measurableSet_Ici w,
    negLpCLM_coeFn (halfLineProj (Set.Ici 0) measurableSet_Ici w),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
      (halfLineProj_coeFn measurableSet_Ici w), hw_ae, hne] with x ha h1 h2 h3 hwe hx
  rw [ha, Pi.add_apply, h1, h2, h3]
  by_cases hx0 : 0 ≤ x
  · have hpos : 0 < x := lt_of_le_of_ne hx0 hx.symm
    have hnx : ¬ 0 ≤ -x := by linarith
    simp [hx0, hnx]
  · have hnx : 0 ≤ -x := by linarith
    simp [hx0, hnx, hwe]

private lemma halfLineProj_Iio_even_decomp {w : Lp ℝ 2 (volume : Measure ℝ)}
    (hw : negLpCLM w = w) :
    halfLineProj (Set.Iio 0) measurableSet_Iio w +
      negLpCLM (halfLineProj (Set.Iio 0) measurableSet_Iio w) = w := by
  apply Lp.ext
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff, show {x : ℝ | ¬ x ≠ 0} = ({0} : Set ℝ) by ext x; simp]; simp
  have hw_ae : (fun x ↦ (w : ℝ → ℝ) (-x)) =ᵐ[volume] (w : ℝ → ℝ) :=
    (negLpCLM_coeFn w).symm.trans (by rw [hw])
  filter_upwards [Lp.coeFn_add (halfLineProj (Set.Iio 0) measurableSet_Iio w)
      (negLpCLM (halfLineProj (Set.Iio 0) measurableSet_Iio w)),
    halfLineProj_coeFn measurableSet_Iio w,
    negLpCLM_coeFn (halfLineProj (Set.Iio 0) measurableSet_Iio w),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
      (halfLineProj_coeFn measurableSet_Iio w), hw_ae, hne] with x ha h1 h2 h3 hwe hx
  rw [ha, Pi.add_apply, h1, h2, h3]
  by_cases hx0 : x < 0
  · have hnx : ¬ -x < 0 := by linarith
    simp [hx0, hnx]
  · have hpos : 0 < x := lt_of_le_of_ne (not_lt.mp hx0) hx.symm
    have hnx : -x < 0 := by linarith
    simp [hx0, hnx, hwe]

private lemma split_norm_sq_half {Q : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)}
    (hQ_symm : ∀ u v, ⟪Q u, v⟫ = ⟪u, Q v⟫)
    (hQ_QJ : ∀ u, Q (negLpCLM (Q u)) = 0)
    (hQ_even_decomp : ∀ w, negLpCLM w = w → Q w + negLpCLM (Q w) = w)
    {t : ℝ} (ht : 0 ≤ t) (u : Lp ℝ 2 (volume : Measure ℝ)) :
    let E_u := Q u + negLpCLM (Q u)
    let w := (euclideanHeatSemigroup ℝ).op t E_u
    ‖Q w‖ ^ 2 ≤ ‖Q u‖ ^ 2 := by
  intro E_u w
  have hw_even : negLpCLM w = w := by
    dsimp only [w]
    rw [← negLpCLM_comm_heat t E_u]
    congr 1
    dsimp only [E_u]
    rw [map_add, negLpCLM_invol, add_comm]
  have hw_decomp := hQ_even_decomp w hw_even
  have hw_orth : ⟪Q w, negLpCLM (Q w)⟫ = 0 := by
    rw [hQ_symm w (negLpCLM (Q w)), hQ_QJ w, inner_zero_right]
  have hE_orth : ⟪Q u, negLpCLM (Q u)⟫ = 0 := by
    rw [hQ_symm u (negLpCLM (Q u)), hQ_QJ u, inner_zero_right]
  have h_norm_neg : ∀ z, ‖negLpCLM z‖ = ‖z‖ := fun z ↦ by
    dsimp only [negLpCLM]; exact Lp.norm_compMeasurePreserving z _
  have hw_sq : ‖w‖ ^ 2 = 2 * ‖Q w‖ ^ 2 := by
    calc ‖w‖ ^ 2 = ‖Q w + negLpCLM (Q w)‖ ^ 2 := by rw [hw_decomp]
      _ = ‖Q w‖ ^ 2 + 2 * ⟪Q w, negLpCLM (Q w)⟫ + ‖negLpCLM (Q w)‖ ^ 2 :=
          norm_add_sq_real _ _
      _ = 2 * ‖Q w‖ ^ 2 := by rw [hw_orth, h_norm_neg]; ring
  have hE_sq : ‖E_u‖ ^ 2 = 2 * ‖Q u‖ ^ 2 := by
    calc ‖E_u‖ ^ 2 = ‖Q u + negLpCLM (Q u)‖ ^ 2 := rfl
      _ = ‖Q u‖ ^ 2 + 2 * ⟪Q u, negLpCLM (Q u)⟫ + ‖negLpCLM (Q u)‖ ^ 2 :=
          norm_add_sq_real _ _
      _ = 2 * ‖Q u‖ ^ 2 := by rw [hE_orth, h_norm_neg]; ring
  have h_contr : ‖w‖ ≤ ‖E_u‖ := (euclideanHeatSemigroup ℝ).norm_op_le ht E_u
  have h_contr_sq : ‖w‖ ^ 2 ≤ ‖E_u‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg w, norm_nonneg E_u]) h_contr
  linarith

private lemma splitHalf_symm {Q : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)}
    (hQ_symm : ∀ u v, ⟪Q u, v⟫ = ⟪u, Q v⟫)
    {t : ℝ} (ht : 0 ≤ t) (u v : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪Q ((euclideanHeatSemigroup ℝ).op t (Q u + negLpCLM (Q u))), v⟫ =
      ⟪u, Q ((euclideanHeatSemigroup ℝ).op t (Q v + negLpCLM (Q v)))⟫ := by
  calc ⟪Q ((euclideanHeatSemigroup ℝ).op t (Q u + negLpCLM (Q u))), v⟫
      = ⟪(euclideanHeatSemigroup ℝ).op t (Q u + negLpCLM (Q u)), Q v⟫ := hQ_symm _ _
    _ = ⟪Q u + negLpCLM (Q u), (euclideanHeatSemigroup ℝ).op t (Q v)⟫ :=
        (euclideanHeatSemigroup ℝ).symm ht _ _
    _ = ⟪Q u, (euclideanHeatSemigroup ℝ).op t (Q v)⟫ +
        ⟪Q u, negLpCLM ((euclideanHeatSemigroup ℝ).op t (Q v))⟫ := by
        rw [inner_add_left, negLpCLM_symm]
    _ = ⟪Q u, (euclideanHeatSemigroup ℝ).op t (Q v + negLpCLM (Q v))⟫ := by
        rw [← inner_add_right, map_add, negLpCLM_comm_heat]
    _ = ⟪u, Q ((euclideanHeatSemigroup ℝ).op t (Q v + negLpCLM (Q v)))⟫ := hQ_symm _ _

/-- Strongly continuous symmetric contraction semigroup associated with `splitHeatKernel` on
$L^2(\mathbb{R}, \mathrm{volume})$. -/
noncomputable def splitHeatSemigroup :
    SymmetricContractionSemigroup (Lp ℝ 2 (volume : Measure ℝ)) where
  op t :=
    let Qp := halfLineProj (Set.Ici 0) measurableSet_Ici
    let Qm := halfLineProj (Set.Iio 0) measurableSet_Iio
    let E := ContinuousLinearMap.id ℝ _ + negLpCLM
    (Qp.comp ((euclideanHeatSemigroup ℝ).op t)).comp (E.comp Qp) +
      (Qm.comp ((euclideanHeatSemigroup ℝ).op t)).comp (E.comp Qm)
  op_zero := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, SymmetricContractionSemigroup.op_zero]
    rw [map_add, halfLineProj_idemp, halfLineProj_Ici_negLp, add_zero,
      map_add, halfLineProj_idemp, halfLineProj_Iio_negLp, add_zero,
      halfLineProj_Ici_add_Iio]
  op_add {s t} hs ht := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
    have hwp : negLpCLM ((euclideanHeatSemigroup ℝ).op t
        (halfLineProj (Set.Ici 0) measurableSet_Ici u +
          negLpCLM (halfLineProj (Set.Ici 0) measurableSet_Ici u))) =
        (euclideanHeatSemigroup ℝ).op t
          (halfLineProj (Set.Ici 0) measurableSet_Ici u +
            negLpCLM (halfLineProj (Set.Ici 0) measurableSet_Ici u)) := by
      rw [← negLpCLM_comm_heat, map_add, negLpCLM_invol, add_comm]
    have hwm : negLpCLM ((euclideanHeatSemigroup ℝ).op t
        (halfLineProj (Set.Iio 0) measurableSet_Iio u +
          negLpCLM (halfLineProj (Set.Iio 0) measurableSet_Iio u))) =
        (euclideanHeatSemigroup ℝ).op t
          (halfLineProj (Set.Iio 0) measurableSet_Iio u +
            negLpCLM (halfLineProj (Set.Iio 0) measurableSet_Iio u)) := by
      rw [← negLpCLM_comm_heat, map_add, negLpCLM_invol, add_comm]
    have hdisj1 : Disjoint (Set.Ici (0 : ℝ)) (Set.Iio 0) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1 h2
    have hdisj2 : Disjoint (Set.Iio (0 : ℝ)) (Set.Ici 0) := hdisj1.symm
    have hQp_w : halfLineProj (Set.Ici 0) measurableSet_Ici
        (halfLineProj (Set.Ici 0) measurableSet_Ici ((euclideanHeatSemigroup ℝ).op t
          (halfLineProj (Set.Ici 0) measurableSet_Ici u +
            negLpCLM (halfLineProj (Set.Ici 0) measurableSet_Ici u))) +
        halfLineProj (Set.Iio 0) measurableSet_Iio ((euclideanHeatSemigroup ℝ).op t
          (halfLineProj (Set.Iio 0) measurableSet_Iio u +
            negLpCLM (halfLineProj (Set.Iio 0) measurableSet_Iio u)))) =
        halfLineProj (Set.Ici 0) measurableSet_Ici ((euclideanHeatSemigroup ℝ).op t
          (halfLineProj (Set.Ici 0) measurableSet_Ici u +
            negLpCLM (halfLineProj (Set.Ici 0) measurableSet_Ici u))) := by
      rw [map_add, halfLineProj_idemp,
        halfLineProj_disjoint measurableSet_Ici measurableSet_Iio hdisj1, add_zero]
    have hQm_w : halfLineProj (Set.Iio 0) measurableSet_Iio
        (halfLineProj (Set.Ici 0) measurableSet_Ici ((euclideanHeatSemigroup ℝ).op t
          (halfLineProj (Set.Ici 0) measurableSet_Ici u +
            negLpCLM (halfLineProj (Set.Ici 0) measurableSet_Ici u))) +
        halfLineProj (Set.Iio 0) measurableSet_Iio ((euclideanHeatSemigroup ℝ).op t
          (halfLineProj (Set.Iio 0) measurableSet_Iio u +
            negLpCLM (halfLineProj (Set.Iio 0) measurableSet_Iio u)))) =
        halfLineProj (Set.Iio 0) measurableSet_Iio ((euclideanHeatSemigroup ℝ).op t
          (halfLineProj (Set.Iio 0) measurableSet_Iio u +
            negLpCLM (halfLineProj (Set.Iio 0) measurableSet_Iio u))) := by
      rw [map_add, halfLineProj_disjoint measurableSet_Iio measurableSet_Ici hdisj2,
        halfLineProj_idemp, zero_add]
    rw [hQp_w, hQm_w, halfLineProj_Ici_even_decomp hwp, halfLineProj_Iio_even_decomp hwm,
      ← (euclideanHeatSemigroup ℝ).op_add_apply hs ht,
      ← (euclideanHeatSemigroup ℝ).op_add_apply hs ht]
  opNorm_le_one {t} ht := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    rw [one_mul]
    have hdisj1 : Disjoint (Set.Ici (0 : ℝ)) (Set.Iio 0) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1 h2
    have hp_sq := split_norm_sq_half (fun a b ↦ halfLineProj_symm measurableSet_Ici a b)
      halfLineProj_Ici_negLp (fun _ h ↦ halfLineProj_Ici_even_decomp h) ht u
    have hm_sq := split_norm_sq_half (fun a b ↦ halfLineProj_symm measurableSet_Iio a b)
      halfLineProj_Iio_negLp (fun _ h ↦ halfLineProj_Iio_even_decomp h) ht u
    have h_orth_out : ⟪halfLineProj (Set.Ici 0) measurableSet_Ici ((euclideanHeatSemigroup ℝ).op t
          (halfLineProj (Set.Ici 0) measurableSet_Ici u +
            negLpCLM (halfLineProj (Set.Ici 0) measurableSet_Ici u))),
        halfLineProj (Set.Iio 0) measurableSet_Iio ((euclideanHeatSemigroup ℝ).op t
          (halfLineProj (Set.Iio 0) measurableSet_Iio u +
            negLpCLM (halfLineProj (Set.Iio 0) measurableSet_Iio u)))⟫ = 0 := by
      rw [halfLineProj_symm measurableSet_Ici,
        halfLineProj_disjoint measurableSet_Ici measurableSet_Iio hdisj1,
        inner_zero_right]
    have h_orth_u : ⟪halfLineProj (Set.Ici 0) measurableSet_Ici u,
        halfLineProj (Set.Iio 0) measurableSet_Iio u⟫ = 0 := by
      rw [halfLineProj_symm measurableSet_Ici,
        halfLineProj_disjoint measurableSet_Ici measurableSet_Iio hdisj1,
        inner_zero_right]
    dsimp only
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    refine le_of_sq_le_sq ?_ (norm_nonneg u)
    calc ‖halfLineProj (Set.Ici 0) measurableSet_Ici ((euclideanHeatSemigroup ℝ).op t
          (halfLineProj (Set.Ici 0) measurableSet_Ici u +
            negLpCLM (halfLineProj (Set.Ici 0) measurableSet_Ici u))) +
          halfLineProj (Set.Iio 0) measurableSet_Iio ((euclideanHeatSemigroup ℝ).op t
          (halfLineProj (Set.Iio 0) measurableSet_Iio u +
            negLpCLM (halfLineProj (Set.Iio 0) measurableSet_Iio u)))‖ ^ 2
        = ‖halfLineProj (Set.Ici 0) measurableSet_Ici ((euclideanHeatSemigroup ℝ).op t
            (halfLineProj (Set.Ici 0) measurableSet_Ici u +
              negLpCLM (halfLineProj (Set.Ici 0) measurableSet_Ici u)))‖ ^ 2 +
            2 * ⟪halfLineProj (Set.Ici 0) measurableSet_Ici ((euclideanHeatSemigroup ℝ).op t
              (halfLineProj (Set.Ici 0) measurableSet_Ici u +
                negLpCLM (halfLineProj (Set.Ici 0) measurableSet_Ici u))),
              halfLineProj (Set.Iio 0) measurableSet_Iio ((euclideanHeatSemigroup ℝ).op t
              (halfLineProj (Set.Iio 0) measurableSet_Iio u +
                negLpCLM (halfLineProj (Set.Iio 0) measurableSet_Iio u)))⟫ +
            ‖halfLineProj (Set.Iio 0) measurableSet_Iio ((euclideanHeatSemigroup ℝ).op t
              (halfLineProj (Set.Iio 0) measurableSet_Iio u +
                negLpCLM (halfLineProj (Set.Iio 0) measurableSet_Iio u)))‖ ^ 2 :=
          norm_add_sq_real _ _
      _ ≤ ‖halfLineProj (Set.Ici 0) measurableSet_Ici u‖ ^ 2 +
            ‖halfLineProj (Set.Iio 0) measurableSet_Iio u‖ ^ 2 := by
          rw [h_orth_out]; linarith [hp_sq, hm_sq]
      _ = ‖halfLineProj (Set.Ici 0) measurableSet_Ici u +
            halfLineProj (Set.Iio 0) measurableSet_Iio u‖ ^ 2 := by
          rw [norm_add_sq_real, h_orth_u]; ring
      _ = ‖u‖ ^ 2 := by rw [halfLineProj_Ici_add_Iio]
  symm {t} ht u v := by
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, inner_add_left, inner_add_right]
    rw [splitHalf_symm (fun a b ↦ halfLineProj_symm measurableSet_Ici a b) ht u v,
      splitHalf_symm (fun a b ↦ halfLineProj_symm measurableSet_Iio a b) ht u v]
  tendsto_zero u := by
    let E_p := halfLineProj (Set.Ici 0) measurableSet_Ici u +
      negLpCLM (halfLineProj (Set.Ici 0) measurableSet_Ici u)
    let E_m := halfLineProj (Set.Iio 0) measurableSet_Iio u +
      negLpCLM (halfLineProj (Set.Iio 0) measurableSet_Iio u)
    have h1 := ((halfLineProj (Set.Ici 0) measurableSet_Ici).continuous.tendsto _).comp
      ((euclideanHeatSemigroup ℝ).tendsto_zero E_p)
    have h2 := ((halfLineProj (Set.Iio 0) measurableSet_Iio).continuous.tendsto _).comp
      ((euclideanHeatSemigroup ℝ).tendsto_zero E_m)
    have h_sum := h1.add h2
    have h_id : halfLineProj (Set.Ici 0) measurableSet_Ici E_p +
        halfLineProj (Set.Iio 0) measurableSet_Iio E_m = u := by
      dsimp only [E_p, E_m]
      rw [map_add, halfLineProj_idemp, halfLineProj_Ici_negLp, add_zero,
        map_add, halfLineProj_idemp, halfLineProj_Iio_negLp, add_zero,
        halfLineProj_Ici_add_Iio]
    rw [h_id] at h_sum
    exact h_sum

private lemma splitHeatSemigroup_op_apply (t : ℝ) (u : Lp ℝ 2 (volume : Measure ℝ)) :
    splitHeatSemigroup.op t u =
      halfLineProj (Set.Ici 0) measurableSet_Ici ((euclideanHeatSemigroup ℝ).op t
        (halfLineProj (Set.Ici 0) measurableSet_Ici u +
          negLpCLM (halfLineProj (Set.Ici 0) measurableSet_Ici u))) +
      halfLineProj (Set.Iio 0) measurableSet_Iio ((euclideanHeatSemigroup ℝ).op t
        (halfLineProj (Set.Iio 0) measurableSet_Iio u +
          negLpCLM (halfLineProj (Set.Iio 0) measurableSet_Iio u))) := rfl

/-- `splitHeatKernel` paired with `splitHeatSemigroup` is a symmetric conservative heat kernel on
$(\mathbb{R}, \mathrm{volume})$. -/
theorem isSymmetricHeatKernel_splitHeatKernel :
    IsSymmetricHeatKernel (volume : Measure ℝ) splitHeatSemigroup splitHeatKernel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Measurable.ite (measurableSet_Ioi.preimage measurable_fst) ?_ measurable_const
    let cond : ℝ × ℝ × ℝ → Prop := fun q ↦ (0 ≤ q.2.1 ∧ 0 ≤ q.2.2) ∨ (q.2.1 < 0 ∧ q.2.2 < 0)
    have hcond : MeasurableSet {q : ℝ × ℝ × ℝ | cond q} := by
      have h1 : MeasurableSet {q : ℝ × ℝ × ℝ | 0 ≤ q.2.1 ∧ 0 ≤ q.2.2} :=
        (measurableSet_Ici.preimage measurable_snd.fst).inter
          (measurableSet_Ici.preimage measurable_snd.snd)
      have h2 : MeasurableSet {q : ℝ × ℝ × ℝ | q.2.1 < 0 ∧ q.2.2 < 0} :=
        (measurableSet_Iio.preimage measurable_snd.fst).inter
          (measurableSet_Iio.preimage measurable_snd.snd)
      exact h1.union h2
    refine Measurable.ite hcond ?_ measurable_const
    simp_rw [TauCeti.heatKernel_apply]
    fun_prop
  · intro t _ x y; exact splitHeatKernel_nonneg t x y
  · intro t _ x y; exact splitHeatKernel_symm t x y
  · intro t ht x; exact ⟨integrable_splitHeatKernel ht x, integral_splitHeatKernel_eq_one ht x⟩
  · intro s t hs ht x y
    have hck := chapmanKolmogorov_splitHeatKernel hs ht x y
    by_cases h : (0 ≤ x ∧ 0 ≤ y) ∨ (x < 0 ∧ y < 0)
    · have hpos : 0 < splitHeatKernel (s + t) x y := by
        rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [splitHeatKernel_of_nonneg_nonneg (add_pos hs ht) hx hy]
          exact add_pos (TauCeti.heatKernel_pos (half_pos (add_pos hs ht)) _)
            (TauCeti.heatKernel_pos (half_pos (add_pos hs ht)) _)
        · rw [splitHeatKernel_of_neg_neg (add_pos hs ht) hx hy]
          exact add_pos (TauCeti.heatKernel_pos (half_pos (add_pos hs ht)) _)
            (TauCeti.heatKernel_pos (half_pos (add_pos hs ht)) _)
      exact ⟨Integrable.of_integral_ne_zero (by rw [← hck]; exact hpos.ne'), hck⟩
    · have hzero : (fun z : ℝ ↦ splitHeatKernel s x z * splitHeatKernel t z y) = fun _ ↦ 0 := by
        ext z
        by_cases hz : 0 ≤ z
        · rcases not_or.mp h with ⟨h1, _⟩
          by_cases hx : 0 ≤ x
          · have hy : ¬ 0 ≤ y := fun hy ↦ h1 ⟨hx, hy⟩
            rw [splitHeatKernel_of_opp_sign (t := t) (x := z) (y := y)
              (by intro c; rcases c with ⟨_, hcy⟩ | ⟨hcz, _⟩ <;> linarith), mul_zero]
          · rw [splitHeatKernel_of_opp_sign (t := s) (x := x) (y := z)
              (by intro c; rcases c with ⟨hcx, _⟩ | ⟨_, hcz⟩ <;> linarith), zero_mul]
        · push Not at hz
          rcases not_or.mp h with ⟨_, h2⟩
          by_cases hx : x < 0
          · have hy : ¬ y < 0 := fun hy ↦ h2 ⟨hx, hy⟩
            rw [splitHeatKernel_of_opp_sign (t := t) (x := z) (y := y)
              (by intro c; rcases c with ⟨hcz, _⟩ | ⟨_, hcy⟩ <;> linarith), mul_zero]
          · rw [splitHeatKernel_of_opp_sign (t := s) (x := x) (y := z)
              (by intro c; rcases c with ⟨_, hcz⟩ | ⟨hcx, _⟩ <;> linarith), zero_mul]
      rw [hzero] at hck ⊢
      exact ⟨integrable_zero _ _ _, hck⟩
  · intro t ht f
    have hker := isSymmetricHeatKernel_euclideanHeatKernel ℝ
    let Qp := halfLineProj (Set.Ici 0) measurableSet_Ici
    let Qm := halfLineProj (Set.Iio 0) measurableSet_Iio
    let E_p := Qp f + negLpCLM (Qp f)
    let E_m := Qm f + negLpCLM (Qm f)
    have hL : (splitHeatSemigroup.op t f : ℝ → ℝ) =ᵐ[volume]
        fun x ↦ (Qp ((euclideanHeatSemigroup ℝ).op t E_p) : ℝ → ℝ) x +
          (Qm ((euclideanHeatSemigroup ℝ).op t E_m) : ℝ → ℝ) x := by
      rw [splitHeatSemigroup_op_apply]
      exact Lp.coeFn_add (Qp ((euclideanHeatSemigroup ℝ).op t E_p))
        (Qm ((euclideanHeatSemigroup ℝ).op t E_m))
    have hTp := hker.op_ae_eq ht E_p
    have hTm := hker.op_ae_eq ht E_m
    have hQp_out := halfLineProj_coeFn (s := Set.Ici (0 : ℝ)) measurableSet_Ici
      ((euclideanHeatSemigroup ℝ).op t E_p)
    have hQm_out := halfLineProj_coeFn (s := Set.Iio (0 : ℝ)) measurableSet_Iio
      ((euclideanHeatSemigroup ℝ).op t E_m)
    have hEp_ae : (E_p : ℝ → ℝ) =ᵐ[volume]
        fun y ↦ (Set.Ici 0).indicator (f : ℝ → ℝ) y + (Set.Ici 0).indicator (f : ℝ → ℝ) (-y) := by
      filter_upwards [Lp.coeFn_add (Qp f) (negLpCLM (Qp f)), halfLineProj_coeFn measurableSet_Ici f,
        negLpCLM_coeFn (Qp f),
        (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
          (halfLineProj_coeFn measurableSet_Ici f)] with y ha h1 h2 h3
      rw [ha, Pi.add_apply, h1, h2, h3]
    have hEm_ae : (E_m : ℝ → ℝ) =ᵐ[volume]
        fun y ↦ (Set.Iio 0).indicator (f : ℝ → ℝ) y + (Set.Iio 0).indicator (f : ℝ → ℝ) (-y) := by
      filter_upwards [Lp.coeFn_add (Qm f) (negLpCLM (Qm f)), halfLineProj_coeFn measurableSet_Iio f,
        negLpCLM_coeFn (Qm f),
        (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
          (halfLineProj_coeFn measurableSet_Iio f)] with y ha h1 h2 h3
      rw [ha, Pi.add_apply, h1, h2, h3]
    have h_op_side : ∀ (s : Set ℝ) (hs : MeasurableSet s) (x : ℝ)
        (E_s : Lp ℝ 2 (volume : Measure ℝ))
        (hEs_ae : (E_s : ℝ → ℝ) =ᵐ[volume]
          fun y ↦ s.indicator (f : ℝ → ℝ) y + s.indicator (f : ℝ → ℝ) (-y)),
        heatKernelOp (euclideanHeatKernel ℝ) volume t (E_s : ℝ → ℝ) x =
          ∫ y : ℝ, (TauCeti.heatKernel (t / 2) (x - y) + TauCeti.heatKernel (t / 2) (x + y)) *
            s.indicator (f : ℝ → ℝ) y := by
      intro s hs x E_s hEs_ae
      have h_mem_ind : MemLp (s.indicator (f : ℝ → ℝ)) 2 volume :=
        (Lp.memLp f).indicator hs.nullMeasurableSet
      have hint_a : Integrable (fun y : ℝ ↦
          euclideanHeatKernel ℝ t x y * s.indicator (f : ℝ → ℝ) y) volume :=
        hker.integrable_mul_of_memLp_two ht x h_mem_ind
      have hint_b : Integrable (fun y : ℝ ↦
          euclideanHeatKernel ℝ t x y * s.indicator (f : ℝ → ℝ) (-y)) volume := by
        have h_neg_mem : MemLp (fun y ↦ s.indicator (f : ℝ → ℝ) (-y)) 2 volume :=
          h_mem_ind.comp_measurePreserving (Measure.measurePreserving_neg volume)
        exact hker.integrable_mul_of_memLp_two ht x h_neg_mem
      have h_congr : heatKernelOp (euclideanHeatKernel ℝ) volume t (E_s : ℝ → ℝ) x =
          ∫ y : ℝ, euclideanHeatKernel ℝ t x y *
            (s.indicator (f : ℝ → ℝ) y + s.indicator (f : ℝ → ℝ) (-y)) := by
        rw [heatKernelOp_apply]
        refine integral_congr_ae ?_
        filter_upwards [hEs_ae] with y hy
        rw [hy]
      rw [h_congr]
      have h_split_fn : (fun y : ℝ ↦ euclideanHeatKernel ℝ t x y *
            (s.indicator (f : ℝ → ℝ) y + s.indicator (f : ℝ → ℝ) (-y))) =
          fun y : ℝ ↦ euclideanHeatKernel ℝ t x y * s.indicator (f : ℝ → ℝ) y +
            euclideanHeatKernel ℝ t x y * s.indicator (f : ℝ → ℝ) (-y) := by
        ext y; ring
      rw [h_split_fn, integral_add hint_a hint_b]
      have h_refl : (∫ y : ℝ, euclideanHeatKernel ℝ t x y * s.indicator (f : ℝ → ℝ) (-y)) =
          ∫ y : ℝ, TauCeti.heatKernel (t / 2) (x + y) * s.indicator (f : ℝ → ℝ) y := by
        rw [← integral_neg_eq_self _ volume]
        congr 1; ext y
        rw [euclideanHeatKernel_of_pos ℝ ht, neg_neg, sub_neg_eq_add]
      have hint_a' : Integrable (fun y : ℝ ↦
          TauCeti.heatKernel (t / 2) (x - y) * s.indicator (f : ℝ → ℝ) y) volume := by
        simpa only [euclideanHeatKernel_of_pos ℝ ht] using hint_a
      have hint_b' : Integrable (fun y : ℝ ↦
          TauCeti.heatKernel (t / 2) (x + y) * s.indicator (f : ℝ → ℝ) y) volume := by
        have hfn : (fun y : ℝ ↦ TauCeti.heatKernel (t / 2) (x + y) * s.indicator (f : ℝ → ℝ) y) =
            fun y ↦ euclideanHeatKernel ℝ t (-x) y * s.indicator (f : ℝ → ℝ) y := by
          ext y
          rw [euclideanHeatKernel_of_pos ℝ ht, ← TauCeti.heatKernel_neg (x := -x - y)]
          congr 2; ring
        rw [hfn]
        exact hker.integrable_mul_of_memLp_two ht (-x) h_mem_ind
      rw [h_refl]
      simp_rw [euclideanHeatKernel_of_pos ℝ ht]
      rw [← integral_add hint_a' hint_b']
      congr 1; ext y; ring
    filter_upwards [hL, hQp_out, hQm_out, hTp, hTm] with x hxL hxQp hxQm hxTp hxTm
    rw [hxL, hxQp, hxQm, heatKernelOp_apply]
    by_cases hx : 0 ≤ x
    · have h_iio_zero : (Set.Iio (0 : ℝ)).indicator
          (fun x ↦ ((euclideanHeatSemigroup ℝ).op t E_m : ℝ → ℝ) x) x = 0 :=
        Set.indicator_of_notMem (show x ∉ Set.Iio (0 : ℝ) from not_lt.mpr hx) _
      rw [Set.indicator_of_mem hx, h_iio_zero, add_zero, hxTp,
        h_op_side (Set.Ici 0) measurableSet_Ici x E_p hEp_ae]
      congr 1; ext y
      by_cases hy : 0 ≤ y
      · simp [ht, hx, hy]
      · push Not at hy
        simp [Set.indicator_of_notMem (show y ∉ Set.Ici (0 : ℝ) from hy.not_ge),
          splitHeatKernel_of_opp_sign (t := t) (x := x) (y := y)
            (by intro c; rcases c with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith)]
    · push Not at hx
      have h_ici_zero : (Set.Ici (0 : ℝ)).indicator
          (fun x ↦ ((euclideanHeatSemigroup ℝ).op t E_p : ℝ → ℝ) x) x = 0 :=
        Set.indicator_of_notMem (show x ∉ Set.Ici (0 : ℝ) from hx.not_ge) _
      rw [h_ici_zero, Set.indicator_of_mem hx, zero_add, hxTm,
        h_op_side (Set.Iio 0) measurableSet_Iio x E_m hEm_ae]
      congr 1; ext y
      by_cases hy : y < 0
      · simp [ht, hx, hy]
      · push Not at hy
        simp [Set.indicator_of_notMem (show y ∉ Set.Iio (0 : ℝ) from hy.not_gt),
          splitHeatKernel_of_opp_sign (t := t) (x := x) (y := y)
            (by intro c; rcases c with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith)]

end SplitSemigroup

/-! ### 3. Gaussian Upper HKE Bound and Lower-HKE Sharpness Counterexample -/

section SplitUpperHKEAndCounterexample

/-- Pointwise domination $p_t^{\mathrm{split}}(x, y) \le 2\,p_t^{\mathbb{R}}(x, y)$ for all
$t, x, y \in \mathbb{R}$. -/
theorem splitHeatKernel_le_two_mul_euclidean (t x y : ℝ) :
    splitHeatKernel t x y ≤ 2 * euclideanHeatKernel ℝ t x y := by
  by_cases ht : 0 < t
  · by_cases h : (0 ≤ x ∧ 0 ≤ y) ∨ (x < 0 ∧ y < 0)
    · have hxy : 0 ≤ x * y := by
        rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact mul_nonneg hx hy
        · exact mul_nonneg_of_nonpos_of_nonpos hx.le hy.le
      have h_le : TauCeti.heatKernel (t / 2) (x + y) ≤ TauCeti.heatKernel (t / 2) (x - y) := by
        simp only [TauCeti.heatKernel_apply, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          (Real.rpow_nonneg (by positivity) _)
        refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
        nlinarith [sq_abs (x - y), sq_abs (x + y)]
      simp only [splitHeatKernel_def, ht, h, ↓reduceIte, euclideanHeatKernel_of_pos ℝ ht]
      linarith
    · rw [splitHeatKernel_of_opp_sign h]
      exact mul_nonneg zero_le_two (euclideanHeatKernel_nonneg ℝ t x y)
  · simp [not_lt.mp ht]

/-- `splitHeatKernel` satisfies the exact two-scale sub-Gaussian upper HKE bound with
$\alpha_i = 1$, $\beta_i = 2$, $C_1 = 2(2\pi)^{-1/2}$, and $C_2 = 1/2$. -/
theorem splitHeatKernel_upper_hke :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {t : ℝ}, 0 < t → ∀ x y : ℝ,
        splitHeatKernel t x y ≤
          C₁ * (twoScaleProfile ((1 : ℝ) / 2) ((1 : ℝ) / 2) t)⁻¹ *
            Real.exp (-C₂ * t *
              twoScaleProfile ((2 : ℝ) / (2 - 1)) ((2 : ℝ) / (2 - 1)) (dist x y / t)) := by
  have hhke := hasTwoScaleSubGaussianHKE_euclideanHeatKernel ℝ
  rw [hasTwoScaleSubGaussianHKE_iff] at hhke
  obtain ⟨_, _, _, _, _, _, _, _, C₁, C₂, _, _, hC₁, hC₂, hbd⟩ := hhke
  refine ⟨2 * C₁, C₂, mul_pos two_pos hC₁, hC₂, fun {t} ht x y ↦ ?_⟩
  have hdim : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  have hu := (hbd ht x y).2
  rw [hdim] at hu
  calc splitHeatKernel t x y ≤ 2 * euclideanHeatKernel ℝ t x y :=
        splitHeatKernel_le_two_mul_euclidean t x y
    _ ≤ 2 * (C₁ * (twoScaleProfile ((1 : ℝ) / 2) ((1 : ℝ) / 2) t)⁻¹ *
          Real.exp (-C₂ * t *
            twoScaleProfile ((2 : ℝ) / (2 - 1)) ((2 : ℝ) / (2 - 1)) (dist x y / t))) :=
        mul_le_mul_of_nonneg_left hu zero_le_two
    _ = (2 * C₁) * (twoScaleProfile ((1 : ℝ) / 2) ((1 : ℝ) / 2) t)⁻¹ *
          Real.exp (-C₂ * t *
            twoScaleProfile ((2 : ℝ) / (2 - 1)) ((2 : ℝ) / (2 - 1)) (dist x y / t)) := by
        ring

/-- Sharpness of the lower HKE bound in Gao–Yang: `splitHeatKernel` satisfies
`HasTwoScaleVolumeRegularity volume 1 1`, `IsSymmetricHeatKernel volume splitHeatSemigroup
splitHeatKernel`, and the sub-Gaussian upper HKE bound, yet fails `SatisfiesWeakBE volume
splitHeatKernel 2 2 κ₁ κ₂` for every $\kappa_1, \kappa_2 \in \mathbb{R}$. -/
theorem not_satisfiesWeakBE_splitHeatKernel (κ₁ κ₂ : ℝ) :
    ¬ SatisfiesWeakBE (volume : Measure ℝ) splitHeatKernel 2 2 κ₁ κ₂ := by
  intro hwbe
  have hκ₁ : 0 < κ₁ := hwbe.kappa_one_pos
  obtain ⟨C, hC, hbd⟩ := hwbe.exists_const
  let f : ℝ → ℝ := (Set.Ici (0 : ℝ)).indicator (fun _ ↦ 1)
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_Ici
  have hf_bd : ∀ᵐ z ∂(volume : Measure ℝ), |f z| ≤ 1 :=
    ae_of_all _ fun z ↦ by
      dsimp only [f]
      by_cases hz : 0 ≤ z <;> simp [hz]
  have h_pos_side : heatKernelOp splitHeatKernel volume 1 f 0 = 1 := by
    rw [heatKernelOp_apply]
    have hfn : (fun z : ℝ ↦ splitHeatKernel 1 0 z * f z) = fun z ↦ splitHeatKernel 1 0 z := by
      ext z
      by_cases hz : 0 ≤ z
      · simp [f, hz]
      · push Not at hz
        rw [splitHeatKernel_of_opp_sign (t := 1) (x := 0) (y := z)
          (by intro c; rcases c with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith), zero_mul]
    rw [hfn, integral_splitHeatKernel_eq_one one_pos 0]
  let r : ℝ := min (1 / 2 : ℝ) ((1 / (2 * C)) ^ (1 / κ₁))
  have hr_pos : 0 < r := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hr_le_one : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have h_neg_side : heatKernelOp splitHeatKernel volume 1 f (-r) = 0 := by
    rw [heatKernelOp_apply]
    have hfn : (fun z : ℝ ↦ splitHeatKernel 1 (-r) z * f z) = fun _ ↦ 0 := by
      ext z
      by_cases hz : 0 ≤ z
      · rw [splitHeatKernel_of_opp_sign (t := 1) (x := -r) (y := z)
          (by intro c; rcases c with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith), zero_mul]
      · push Not at hz
        simp [f, hz.not_ge]
    rw [hfn, integral_zero]
  have hw := hbd f hf_meas 1 zero_le_one hf_bd one_pos 0 (-r)
  have hdist : dist (0 : ℝ) (-r) = r := by
    rw [Real.dist_eq, zero_sub, neg_neg, abs_of_pos hr_pos]
  rw [h_pos_side, h_neg_side, sub_zero, abs_one, hdist,
    twoScaleProfile_of_mem_Ioc _ _ ⟨hr_pos, hr_le_one⟩,
    twoScaleProfile_one, div_one, mul_one] at hw
  have hr_pow : r ^ κ₁ ≤ 1 / (2 * C) := by
    have hr_min := min_le_right (1 / 2 : ℝ) ((1 / (2 * C)) ^ (1 / κ₁))
    have h_rpow := Real.rpow_le_rpow hr_pos.le hr_min hκ₁.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hκ₁.ne', Real.rpow_one] at h_rpow
    exact h_rpow
  have hC_lt : C * r ^ κ₁ ≤ 1 / 2 := by
    calc C * r ^ κ₁ ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left hr_pow hC.le
      _ = 1 / 2 := by field_simp [hC.ne']
  linarith

end SplitUpperHKEAndCounterexample

end ProbabilityTheory
