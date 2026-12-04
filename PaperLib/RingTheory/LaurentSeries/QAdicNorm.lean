/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.RingTheory.HahnSeries.Multiplication

/-!
# $q$-Adic Norm on Formal Laurent Series and Finite-Rank Free Modules

This module develops the non-Archimedean $q$-adic norm (normalized by $\|q\|_q = 2^{-1}$ for
$q = \mathrm{single}\;1\;1$) on `LaurentSeries R` over an arbitrary semiring or ring `R`, the
supremum norm on finite-rank free modules `ι → LaurentSeries R`, $q$-adic convergence and Cauchy
sequences, basis-independent operator bounds for linear and bilinear maps, and concrete examples
over `LaurentSeries ℤ`, all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `LaurentSeries.adicNNNorm`, `LaurentSeries.adicNorm`: `NNReal`- and `ℝ`-valued $q$-adic norms
  on `LaurentSeries R`, sending `0` to `0` and order `n` to `2 ^ (-n)`.
* `LaurentSeries.supNNNorm`, `LaurentSeries.supNorm`: `NNReal`- and `ℝ`-valued coordinatewise
  supremum norms on `ι → LaurentSeries R` for finite `ι`.
* `LaurentSeries.AdicTendsto`, `LaurentSeries.AdicCauchy`: $q$-adic convergence and Cauchy
  predicates on `ι → LaurentSeries R`.
* `LaurentSeries.linearMapBound`, `LaurentSeries.bilinearMulBound`: basis-entry supremum operator
  bounds for `LaurentSeries R`-linear and bilinear maps between finite-rank free modules.

## Main results

* `LaurentSeries.adicNorm_le_iff_orderTop`, `LaurentSeries.adicNorm_lt_iff_orderTop`,
  `LaurentSeries.adicNorm_le_zpow_iff`, `LaurentSeries.adicNorm_lt_zpow_iff`,
  `LaurentSeries.adicNorm_le_zpow_iff_coeff_eq_zero`: order-top and coefficient-vanishing
  characterizations of `adicNorm`.
* `LaurentSeries.adicNNNorm_add_le`, `LaurentSeries.adicNorm_add_le`,
  `LaurentSeries.adicNorm_add_eq_of_lt`, `LaurentSeries.adicNNNorm_sum_le`,
  `LaurentSeries.adicNNNorm_mul_le`, `LaurentSeries.adicNNNorm_mul`,
  `LaurentSeries.adicNorm_pow_le`, `LaurentSeries.adicNorm_pow`: ultrametric inequalities,
  isosceles principle, and submultiplicativity / multiplicativity.
* `LaurentSeries.tendsto_adicNorm_zpow_atTop`, `LaurentSeries.tendsto_adicNorm_pow_of_lt_one`:
  $q$-adic power contraction.
* `LaurentSeries.adicTendsto_iff_forall`, `LaurentSeries.adicCauchy_iff_forall`,
  `LaurentSeries.adicTendsto_unique`, `LaurentSeries.AdicTendsto.adicCauchy`,
  `LaurentSeries.AdicCauchy.bounded`: coordinatewise characterizations, uniqueness of limits,
  algebraic closure, and boundedness of Cauchy sequences.
* `LaurentSeries.supNorm_linearMap_le`, `LaurentSeries.linearEquiv_supNorm_equiv`,
  `LaurentSeries.adicTendsto_linearEquiv_iff`, `LaurentSeries.supNorm_mul_le_of_bilinear`,
  `LaurentSeries.supNorm_bilinear_sub_le`, `LaurentSeries.AdicTendsto.bilinear`,
  `LaurentSeries.AdicCauchy.bilinear`: operator bounds, basis-change invariance, and preservation
  of $q$-adic convergence and Cauchy sequences under linear and bilinear maps.
* `LaurentSeries.adicNorm_q_int`, `LaurentSeries.adicNorm_q_add_qInv_int`: concrete evaluations
  over `LaurentSeries ℤ`.

## Implementation notes

No global `Norm`, `NormedAddCommGroup`, or `MetricSpace` instances are registered on
`LaurentSeries R` or `ι → LaurentSeries R`.

## References

* J. W. S. Cassels, *Local Fields*, London Mathematical Society Student Texts **3**, Cambridge
  University Press, 1986, `doi:10.1017/cbo9781139171885`.
* N. Bourbaki, *Commutative Algebra: Chapters 1–7*, Elements of Mathematics, Springer-Verlag,
  Berlin, 1989, `ISBN 3-540-19371-5`.
* A. Aparicio Monforte and M. Kauers, *Formal Laurent series in several variables*, Expo. Math.
  **31** (2013), no. 4, 350–367, `doi:10.1016/j.exmath.2013.01.004`.

## Tags

Laurent series, non-Archimedean norm, ultrametric, q-adic convergence, Cauchy sequence, operator
bound
-/

public section

noncomputable section

open Filter HahnSeries
open scoped Topology

namespace LaurentSeries

/-! ### 1. Scalar $q$-Adic Norm on `LaurentSeries R` -/

section ScalarNorm

/-- The `NNReal`-valued $q$-adic norm on `LaurentSeries R`: `0` maps to `0` and order `n` maps to
`2 ^ (-n)`. -/
@[expose] def adicNNNorm {R : Type*} [Semiring R] (f : LaurentSeries R) : NNReal :=
  WithTop.recTopCoe (0 : NNReal) (fun n : ℤ ↦ (2 : NNReal) ^ (-n)) f.orderTop

/-- Definitional formula for `LaurentSeries.adicNNNorm`. -/
theorem adicNNNorm_def {R : Type*} [Semiring R] (f : LaurentSeries R) :
    adicNNNorm f = WithTop.recTopCoe (0 : NNReal) (fun n : ℤ ↦ (2 : NNReal) ^ (-n))
      f.orderTop := by rfl

/-- The `ℝ`-valued $q$-adic norm on `LaurentSeries R`, coerced from `adicNNNorm`. -/
@[expose] def adicNorm {R : Type*} [Semiring R] (f : LaurentSeries R) : ℝ := adicNNNorm f

/-- Definitional formula for `LaurentSeries.adicNorm`. -/
theorem adicNorm_def {R : Type*} [Semiring R] (f : LaurentSeries R) :
    adicNorm f = (adicNNNorm f : ℝ) := by rfl

private theorem adicNNNorm_of_orderTop_coe {R : Type*} [Semiring R] {f : LaurentSeries R}
    {n : ℤ} (hn : f.orderTop = (n : WithTop ℤ)) : adicNNNorm f = (2 : NNReal) ^ (-n) := by
  rw [adicNNNorm_def, hn]; rfl

private theorem adicNorm_of_orderTop_coe {R : Type*} [Semiring R] {f : LaurentSeries R}
    {n : ℤ} (hn : f.orderTop = (n : WithTop ℤ)) : adicNorm f = (2 : ℝ) ^ (-n) := by
  rw [adicNorm_def, adicNNNorm_of_orderTop_coe hn]; simp

private theorem exists_orderTop_eq_coe {R : Type*} [Semiring R] {f : LaurentSeries R}
    (hf : f ≠ 0) : ∃ n : ℤ, f.orderTop = (n : WithTop ℤ) :=
  let ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hf)
  ⟨n, hn.symm⟩

/-- The `NNReal`-valued $q$-adic norm of `0` is `0`. -/
@[simp, grind =] theorem adicNNNorm_zero {R : Type*} [Semiring R] :
    adicNNNorm (0 : LaurentSeries R) = 0 := by rw [adicNNNorm_def, HahnSeries.orderTop_zero]; rfl

/-- The `NNReal`-valued $q$-adic norm vanishes iff the Laurent series is `0`. -/
@[simp, grind =] theorem adicNNNorm_eq_zero_iff {R : Type*} [Semiring R] {f : LaurentSeries R} :
    adicNNNorm f = 0 ↔ f = 0 := by
  refine ⟨fun hf ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ adicNNNorm_zero⟩
  obtain ⟨n, hn⟩ := exists_orderTop_eq_coe hne
  rw [adicNNNorm_of_orderTop_coe hn] at hf
  exact (zpow_pos (by norm_num : (0 : NNReal) < 2) (-n)).ne' hf

/-- The `NNReal`-valued $q$-adic norm is positive iff the series is nonzero. -/
theorem adicNNNorm_pos_iff {R : Type*} [Semiring R] {f : LaurentSeries R} :
    0 < adicNNNorm f ↔ f ≠ 0 := by rw [pos_iff_ne_zero, ne_eq, adicNNNorm_eq_zero_iff]

/-- Negating a Laurent series preserves `adicNNNorm`. -/
@[simp, grind =] theorem adicNNNorm_neg {R : Type*} [Ring R] (f : LaurentSeries R) :
    adicNNNorm (-f) = adicNNNorm f := by
  rw [adicNNNorm_def, adicNNNorm_def, HahnSeries.orderTop_neg]

/-- The $q$-adic norm of `0` is `0`. -/
@[simp, grind =] theorem adicNorm_zero {R : Type*} [Semiring R] :
    adicNorm (0 : LaurentSeries R) = 0 := by rw [adicNorm_def, adicNNNorm_zero, NNReal.coe_zero]

/-- The $q$-adic norm is everywhere nonnegative. -/
theorem adicNorm_nonneg {R : Type*} [Semiring R] (f : LaurentSeries R) : 0 ≤ adicNorm f :=
  NNReal.coe_nonneg _

/-- The $q$-adic norm vanishes iff the Laurent series is `0`. -/
@[simp, grind =] theorem adicNorm_eq_zero_iff {R : Type*} [Semiring R] {f : LaurentSeries R} :
    adicNorm f = 0 ↔ f = 0 := by rw [adicNorm_def, NNReal.coe_eq_zero, adicNNNorm_eq_zero_iff]

/-- The $q$-adic norm is strictly positive iff the series is nonzero. -/
theorem adicNorm_pos_iff {R : Type*} [Semiring R] {f : LaurentSeries R} :
    0 < adicNorm f ↔ f ≠ 0 := by rw [adicNorm_def, NNReal.coe_pos, adicNNNorm_pos_iff]

/-- Negating a Laurent series preserves `adicNorm`. -/
@[simp, grind =] theorem adicNorm_neg {R : Type*} [Ring R] (f : LaurentSeries R) :
    adicNorm (-f) = adicNorm f := by rw [adicNorm_def, adicNorm_def, adicNNNorm_neg]

/-- Explicit exponent formula for `adicNNNorm f` when `f ≠ 0`. -/
theorem adicNNNorm_eq_zpow_untop {R : Type*} [Semiring R] {f : LaurentSeries R} (hf : f ≠ 0) :
    adicNNNorm f = (2 : NNReal) ^ (-(f.orderTop.untop (HahnSeries.orderTop_ne_top.mpr hf))) :=
  adicNNNorm_of_orderTop_coe (WithTop.coe_untop f.orderTop (HahnSeries.orderTop_ne_top.mpr hf)).symm

/-- Explicit exponent formula for `adicNorm f` when `f ≠ 0`, via `orderTop.untop`. -/
theorem adicNorm_eq_zpow_untop {R : Type*} [Semiring R] {f : LaurentSeries R} (hf : f ≠ 0) :
    adicNorm f = (2 : ℝ) ^ (-(f.orderTop.untop (HahnSeries.orderTop_ne_top.mpr hf))) :=
  adicNorm_of_orderTop_coe (WithTop.coe_untop f.orderTop (HahnSeries.orderTop_ne_top.mpr hf)).symm

/-- Explicit exponent formula for `adicNorm f` when `f ≠ 0`, via `HahnSeries.order`. -/
theorem adicNorm_eq_zpow_order {R : Type*} [Semiring R] {f : LaurentSeries R} (hf : f ≠ 0) :
    adicNorm f = (2 : ℝ) ^ (-f.order) :=
  adicNorm_of_orderTop_coe (HahnSeries.order_eq_orderTop_of_ne_zero hf).symm

/-- Order-reversing correspondence between `adicNorm` and `orderTop`. -/
theorem adicNorm_le_iff_orderTop {R : Type*} [Semiring R] (f g : LaurentSeries R) :
    adicNorm f ≤ adicNorm g ↔ g.orderTop ≤ f.orderTop := by
  by_cases hf : f = 0 <;> by_cases hg : g = 0
  · subst hf hg; simp
  · subst hf; simp [adicNorm_nonneg g, HahnSeries.orderTop_zero]
  · subst hg
    have hfpos : 0 < adicNorm f := adicNorm_pos_iff.mpr hf
    have hft : f.orderTop < ⊤ := HahnSeries.orderTop_lt_top.mpr hf
    simp [hfpos.not_ge, HahnSeries.orderTop_zero, hft.not_ge]
  · obtain ⟨m, hm⟩ := exists_orderTop_eq_coe hf
    obtain ⟨n, hn⟩ := exists_orderTop_eq_coe hg
    rw [adicNorm_of_orderTop_coe hm, adicNorm_of_orderTop_coe hn, hm, hn, WithTop.coe_le_coe,
      zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2), neg_le_neg_iff]

/-- Strict order-reversing correspondence between `adicNorm` and `orderTop`. -/
theorem adicNorm_lt_iff_orderTop {R : Type*} [Semiring R] (f g : LaurentSeries R) :
    adicNorm f < adicNorm g ↔ g.orderTop < f.orderTop := by
  rw [← not_le, ← not_le, adicNorm_le_iff_orderTop]

/-- Characterization of `adicNorm f ≤ 2 ^ (-k)` as `k ≤ f.orderTop`. -/
theorem adicNorm_le_zpow_iff {R : Type*} [Semiring R] (f : LaurentSeries R) (k : ℤ) :
    adicNorm f ≤ (2 : ℝ) ^ (-k) ↔ (k : WithTop ℤ) ≤ f.orderTop := by
  by_cases hf : f = 0
  · subst hf; simp only [adicNorm_zero, HahnSeries.orderTop_zero, le_top, iff_true]
    exact zpow_nonneg (by norm_num) _
  · obtain ⟨m, hm⟩ := exists_orderTop_eq_coe hf
    rw [adicNorm_of_orderTop_coe hm, hm, WithTop.coe_le_coe,
      zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2), neg_le_neg_iff]

/-- Characterization of `adicNorm f < 2 ^ (-k)` as `k < f.orderTop`. -/
theorem adicNorm_lt_zpow_iff {R : Type*} [Semiring R] (f : LaurentSeries R) (k : ℤ) :
    adicNorm f < (2 : ℝ) ^ (-k) ↔ (k : WithTop ℤ) < f.orderTop := by
  by_cases hf : f = 0
  · subst hf; simp only [adicNorm_zero, HahnSeries.orderTop_zero, WithTop.coe_lt_top, iff_true]
    exact zpow_pos (by norm_num) _
  · obtain ⟨m, hm⟩ := exists_orderTop_eq_coe hf
    rw [adicNorm_of_orderTop_coe hm, hm, WithTop.coe_lt_coe,
      zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2), neg_lt_neg_iff]

/-- Characterization of `adicNorm f ≤ 2 ^ (-k)` via vanishing of all coefficients below `k`. -/
theorem adicNorm_le_zpow_iff_coeff_eq_zero {R : Type*} [Semiring R] (f : LaurentSeries R)
    (k : ℤ) : adicNorm f ≤ (2 : ℝ) ^ (-k) ↔ ∀ j : ℤ, j < k → f.coeff j = 0 := by
  rw [adicNorm_le_zpow_iff, HahnSeries.le_orderTop_iff_forall]; simp

/-- Ultrametric inequality for `adicNNNorm`. -/
theorem adicNNNorm_add_le {R : Type*} [Semiring R] (f g : LaurentSeries R) :
    adicNNNorm (f + g) ≤ max (adicNNNorm f) (adicNNNorm g) := by
  rw [← NNReal.coe_le_coe, NNReal.coe_max]
  change adicNorm (f + g) ≤ max (adicNorm f) (adicNorm g)
  have hmin := HahnSeries.min_orderTop_le_orderTop_add (x := f) (y := g)
  rcases le_total f.orderTop g.orderTop with hfg | hgf
  · rw [min_eq_left hfg] at hmin
    exact ((adicNorm_le_iff_orderTop (f + g) f).mpr hmin).trans (le_max_left _ _)
  · rw [min_eq_right hgf] at hmin
    exact ((adicNorm_le_iff_orderTop (f + g) g).mpr hmin).trans (le_max_right _ _)

/-- Ultrametric inequality for `adicNorm`. -/
theorem adicNorm_add_le {R : Type*} [Semiring R] (f g : LaurentSeries R) :
    adicNorm (f + g) ≤ max (adicNorm f) (adicNorm g) := by
  simpa only [adicNorm_def, ← NNReal.coe_max] using NNReal.coe_le_coe.mpr (adicNNNorm_add_le f g)

/-- Ultrametric inequality for subtraction under `adicNorm`. -/
theorem adicNorm_sub_le {R : Type*} [Ring R] (f g : LaurentSeries R) :
    adicNorm (f - g) ≤ max (adicNorm f) (adicNorm g) := by
  rw [sub_eq_add_neg]; simpa [adicNorm_neg] using adicNorm_add_le f (-g)

/-- Isosceles principle: when `adicNorm f < adicNorm g`, `adicNorm (f + g) = adicNorm g`. -/
theorem adicNorm_add_eq_of_lt {R : Type*} [Semiring R] {f g : LaurentSeries R}
    (h : adicNorm f < adicNorm g) : adicNorm (f + g) = adicNorm g := by
  have hg : g ≠ 0 := adicNorm_pos_iff.mp ((adicNorm_nonneg f).trans_lt h)
  obtain ⟨n, hn⟩ := exists_orderTop_eq_coe hg
  have hfg : (f + g).orderTop = (n : WithTop ℤ) :=
    (HahnSeries.orderTop_add_eq_right ((adicNorm_lt_iff_orderTop f g).mp h)).trans hn
  rw [adicNorm_of_orderTop_coe hfg, adicNorm_of_orderTop_coe hn]

/-- Ultrametric inequality for finite sums under `adicNNNorm`. -/
theorem adicNNNorm_sum_le {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → LaurentSeries R) :
    adicNNNorm (∑ i ∈ s, f i) ≤ s.sup (fun i ↦ adicNNNorm (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (adicNNNorm_add_le _ _).trans (max_le_max le_rfl ih)

/-- Ultrametric inequality for finite sums under `adicNorm`. -/
theorem adicNorm_sum_le {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → LaurentSeries R) :
    adicNorm (∑ i ∈ s, f i) ≤ s.sup (fun i ↦ adicNNNorm (f i)) := by
  rw [adicNorm_def]; exact NNReal.coe_le_coe.mpr (adicNNNorm_sum_le s f)

/-- Bound on `adicNorm` of a finite sum from a uniform nonnegative coordinate bound. -/
theorem adicNorm_sum_le_of_le {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → LaurentSeries R) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i ∈ s, adicNorm (f i) ≤ c) :
    adicNorm (∑ i ∈ s, f i) ≤ c :=
  (adicNorm_sum_le s f).trans (NNReal.coe_le_coe.mpr
    (Finset.sup_le fun i hi ↦ NNReal.coe_le_coe.mp (h i hi) :
      s.sup (fun i ↦ adicNNNorm (f i)) ≤ (⟨c, hc⟩ : NNReal)))

/-- Submultiplicativity of `adicNNNorm` over an arbitrary semiring `R`. -/
theorem adicNNNorm_mul_le {R : Type*} [Semiring R] (f g : LaurentSeries R) :
    adicNNNorm (f * g) ≤ adicNNNorm f * adicNNNorm g := by
  rw [← NNReal.coe_le_coe, NNReal.coe_mul]
  change adicNorm (f * g) ≤ adicNorm f * adicNorm g
  by_cases hf : f = 0
  · subst hf; simp
  · by_cases hg : g = 0
    · subst hg; simp
    · obtain ⟨m, hm⟩ := exists_orderTop_eq_coe hf
      obtain ⟨n, hn⟩ := exists_orderTop_eq_coe hg
      have hord : ((m + n : ℤ) : WithTop ℤ) ≤ (f * g).orderTop := by
        calc ((m + n : ℤ) : WithTop ℤ) = (m : WithTop ℤ) + (n : WithTop ℤ) := rfl
          _ = f.orderTop + g.orderTop := by rw [← hm, ← hn]
          _ ≤ (f * g).orderTop := HahnSeries.orderTop_add_le_mul
      rw [adicNorm_of_orderTop_coe hm, adicNorm_of_orderTop_coe hn]
      simpa [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm] using
        (adicNorm_le_zpow_iff (f * g) (m + n)).mpr hord

/-- Submultiplicativity of `adicNorm` over an arbitrary semiring `R`. -/
theorem adicNorm_mul_le {R : Type*} [Semiring R] (f g : LaurentSeries R) :
    adicNorm (f * g) ≤ adicNorm f * adicNorm g := by
  simpa only [adicNorm_def, NNReal.coe_mul] using NNReal.coe_le_coe.mpr (adicNNNorm_mul_le f g)

/-- Multiplicativity of `adicNNNorm` when `R` has no zero divisors. -/
theorem adicNNNorm_mul {R : Type*} [Semiring R] [NoZeroDivisors R] (f g : LaurentSeries R) :
    adicNNNorm (f * g) = adicNNNorm f * adicNNNorm g := by
  by_cases hf : f = 0
  · subst hf; simp
  · by_cases hg : g = 0
    · subst hg; simp
    · obtain ⟨m, hm⟩ := exists_orderTop_eq_coe hf
      obtain ⟨n, hn⟩ := exists_orderTop_eq_coe hg
      have hord : (f * g).orderTop = ((m + n : ℤ) : WithTop ℤ) := by
        rw [HahnSeries.orderTop_mul, hm, hn]; rfl
      rw [adicNNNorm_of_orderTop_coe hord, adicNNNorm_of_orderTop_coe hm,
        adicNNNorm_of_orderTop_coe hn, neg_add, zpow_add₀ (by norm_num : (2 : NNReal) ≠ 0)]

/-- Multiplicativity of `adicNorm` when `R` has no zero divisors. -/
theorem adicNorm_mul {R : Type*} [Semiring R] [NoZeroDivisors R] (f g : LaurentSeries R) :
    adicNorm (f * g) = adicNorm f * adicNorm g := by
  rw [adicNorm_def, adicNorm_def, adicNorm_def, adicNNNorm_mul, NNReal.coe_mul]

/-- Submultiplicativity of `adicNorm` on natural-number powers over any semiring `R`. -/
theorem adicNorm_pow_le {R : Type*} [Semiring R] (f : LaurentSeries R) (m : ℕ) :
    adicNorm (f ^ m) ≤ adicNorm f ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    by_cases h1 : (1 : LaurentSeries R) = 0
    · rw [h1, adicNorm_zero]; norm_num
    · have : NeZero (1 : R) := ⟨fun h ↦ h1 (by ext k; simp [HahnSeries.coeff_one, h])⟩
      rw [adicNorm_of_orderTop_coe (HahnSeries.orderTop_one (Γ := ℤ) (R := R)),
        neg_zero, zpow_zero]
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (adicNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (adicNorm_nonneg f))

/-- Exact multiplicativity of `adicNorm` on positive powers when `R` has no zero divisors. -/
theorem adicNorm_pow_pos {R : Type*} [Semiring R] [NoZeroDivisors R] (f : LaurentSeries R)
    {m : ℕ} (hm : 0 < m) : adicNorm (f ^ m) = adicNorm f ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  induction k with
  | zero => simp
  | succ k ih =>
    change adicNorm (f ^ (k + 1) * f) = adicNorm f ^ (k + 1) * adicNorm f
    rw [adicNorm_mul, ih (Nat.succ_pos k)]

/-- The `NNReal`-valued $q$-adic norm of `1` over a nontrivial semiring is `1`. -/
@[simp, grind =] theorem adicNNNorm_one {R : Type*} [Semiring R] [Nontrivial R] :
    adicNNNorm (1 : LaurentSeries R) = 1 := by
  rw [adicNNNorm_of_orderTop_coe (HahnSeries.orderTop_one (Γ := ℤ) (R := R)), neg_zero,
    zpow_zero]

/-- The $q$-adic norm of `1` over a nontrivial semiring is `1`. -/
@[simp, grind =] theorem adicNorm_one {R : Type*} [Semiring R] [Nontrivial R] :
    adicNorm (1 : LaurentSeries R) = 1 := by rw [adicNorm_def, adicNNNorm_one, NNReal.coe_one]

/-- The $q$-adic norm of `1` is at most `1` over any semiring (including the zero ring). -/
theorem adicNorm_one_le {R : Type*} [Semiring R] : adicNorm (1 : LaurentSeries R) ≤ 1 := by
  simpa using adicNorm_pow_le (1 : LaurentSeries R) 0

/-- Multiplicativity of `adicNorm` on all powers when `R` is nontrivial without zero divisors. -/
theorem adicNorm_pow {R : Type*} [Semiring R] [NoZeroDivisors R] [Nontrivial R]
    (f : LaurentSeries R) (m : ℕ) : adicNorm (f ^ m) = adicNorm f ^ m := by
  cases m with | zero => simp | succ m => exact adicNorm_pow_pos f (Nat.succ_pos m)

/-- The $q$-adic norm of a nonzero monomial `HahnSeries.single n r` is `2 ^ (-n)`. -/
theorem adicNorm_single {R : Type*} [Semiring R] (n : ℤ) {r : R} (hr : r ≠ 0) :
    adicNorm (HahnSeries.single n r : LaurentSeries R) = (2 : ℝ) ^ (-n) :=
  adicNorm_of_orderTop_coe (HahnSeries.orderTop_single hr)

/-- Upper bound `adicNorm (HahnSeries.single n r) ≤ 2 ^ (-n)` for any coefficient `r : R`. -/
theorem adicNorm_single_le {R : Type*} [Semiring R] (n : ℤ) (r : R) :
    adicNorm (HahnSeries.single n r : LaurentSeries R) ≤ (2 : ℝ) ^ (-n) :=
  (adicNorm_le_zpow_iff _ n).mpr HahnSeries.orderTop_single_le

/-- The $q$-adic norm of `X^n = HahnSeries.single n 1` over a nontrivial semiring is `2 ^ (-n)`. -/
theorem adicNorm_X_zpow {R : Type*} [Semiring R] [Nontrivial R] (n : ℤ) :
    adicNorm (HahnSeries.single n (1 : R) : LaurentSeries R) = (2 : ℝ) ^ (-n) :=
  adicNorm_single n one_ne_zero

/-- The $q$-adic norm of `(HahnSeries.single 1 1) ^ m` over a nontrivial semiring. -/
theorem adicNorm_X_pow {R : Type*} [Semiring R] [Nontrivial R] (m : ℕ) :
    adicNorm ((HahnSeries.single (1 : ℤ) (1 : R) : LaurentSeries R) ^ m) =
      (2 : ℝ) ^ (-(m : ℤ)) := by
  rw [HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]; exact adicNorm_X_zpow (m : ℤ)

/-- The `NNReal`-valued $q$-adic norm of `HahnSeries.single 1 1` is `2⁻¹`. -/
@[simp, grind =] theorem adicNNNorm_X {R : Type*} [Semiring R] [Nontrivial R] :
    adicNNNorm (HahnSeries.single (1 : ℤ) (1 : R) : LaurentSeries R) = (2 : NNReal)⁻¹ := by
  rw [adicNNNorm_of_orderTop_coe (HahnSeries.orderTop_single (one_ne_zero (α := R))), zpow_neg_one]

/-- The $q$-adic norm of `HahnSeries.single 1 1` is `2⁻¹`. -/
@[simp, grind =] theorem adicNorm_X {R : Type*} [Semiring R] [Nontrivial R] :
    adicNorm (HahnSeries.single (1 : ℤ) (1 : R) : LaurentSeries R) = (2 : ℝ)⁻¹ := by
  rw [adicNorm_def, adicNNNorm_X, NNReal.coe_inv, NNReal.coe_ofNat]

/-- The $q$-adic norm of `((PowerSeries.X : PowerSeries R) : LaurentSeries R)` is `2⁻¹`. -/
theorem adicNorm_powerSeries_X {R : Type*} [Semiring R] [Nontrivial R] :
    adicNorm ((PowerSeries.X : PowerSeries R) : LaurentSeries R) = (2 : ℝ)⁻¹ := by
  rw [PowerSeries.coe_X, adicNorm_X]

/-- Every constant Laurent series `HahnSeries.C r` has $q$-adic norm at most `1`. -/
theorem adicNorm_C_le {R : Type*} [Semiring R] (r : R) :
    adicNorm (HahnSeries.C r : LaurentSeries R) ≤ 1 := by
  simpa using adicNorm_single_le (0 : ℤ) r

/-- Every nonzero constant Laurent series `HahnSeries.C r` has $q$-adic norm equal to `1`. -/
theorem adicNorm_C {R : Type*} [Semiring R] {r : R} (hr : r ≠ 0) :
    adicNorm (HahnSeries.C r : LaurentSeries R) = 1 := by
  simpa using adicNorm_single (0 : ℤ) hr

/-- Scalar multiplication by `r : R` does not increase `adicNorm`. -/
theorem adicNorm_smul_le {R : Type*} [Semiring R] (r : R) (f : LaurentSeries R) :
    adicNorm (r • f) ≤ adicNorm f :=
  (adicNorm_le_iff_orderTop (r • f) f).mpr (HahnSeries.orderTop_le_orderTop_smul r f)

/-- Scalar multiplication by nonzero `r : R` preserves `adicNorm` when `R` has no zero divisors. -/
theorem adicNorm_smul {R : Type*} [Semiring R] [NoZeroDivisors R] {r : R} (hr : r ≠ 0)
    (f : LaurentSeries R) : adicNorm (r • f) = adicNorm f := by
  rw [← HahnSeries.C_mul_eq_smul, adicNorm_mul, adicNorm_C hr, one_mul]

/-- The powers `(HahnSeries.single 1 1) ^ m` converge $q$-adically to `0` as `m → ∞`. -/
theorem tendsto_adicNorm_zpow_atTop {R : Type*} [Semiring R] [Nontrivial R] :
    Filter.Tendsto
      (fun m : ℕ ↦ adicNorm ((HahnSeries.single (1 : ℤ) (1 : R) : LaurentSeries R) ^ m))
      Filter.atTop (nhds 0) := by
  have hpow : (fun m : ℕ ↦ adicNorm ((HahnSeries.single (1 : ℤ) (1 : R) : LaurentSeries R) ^ m))
      = fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ m := by
    ext m; rw [adicNorm_X_pow, zpow_neg, zpow_natCast, inv_pow]
  rw [hpow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Any series with `adicNorm f < 1` satisfies `adicNorm (f ^ m) → 0` as `m → ∞`. -/
theorem tendsto_adicNorm_pow_of_lt_one {R : Type*} [Semiring R] {f : LaurentSeries R}
    (hf : adicNorm f < 1) :
    Filter.Tendsto (fun m : ℕ ↦ adicNorm (f ^ m)) Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (adicNorm_nonneg f) hf)
    (fun _ ↦ adicNorm_nonneg _) (adicNorm_pow_le f)

end ScalarNorm

/-! ### 2. Supremum Norm on Finite-Rank Free Modules (`ι → LaurentSeries R`) -/

section SupNorm

/-- The `NNReal`-valued supremum $q$-adic norm on `ι → LaurentSeries R` for finite `ι`. -/
@[expose] def supNNNorm {ι R : Type*} [Fintype ι] [Semiring R] (v : ι → LaurentSeries R) : NNReal :=
  Finset.univ.sup (fun i ↦ adicNNNorm (v i))

/-- Definitional formula for `LaurentSeries.supNNNorm`. -/
theorem supNNNorm_def {ι R : Type*} [Fintype ι] [Semiring R] (v : ι → LaurentSeries R) :
    supNNNorm v = Finset.univ.sup (fun i ↦ adicNNNorm (v i)) := by rfl

/-- The `ℝ`-valued supremum $q$-adic norm on `ι → LaurentSeries R` for finite `ι`. -/
@[expose] def supNorm {ι R : Type*} [Fintype ι] [Semiring R] (v : ι → LaurentSeries R) : ℝ :=
  supNNNorm v

/-- Definitional formula for `LaurentSeries.supNorm`. -/
theorem supNorm_def {ι R : Type*} [Fintype ι] [Semiring R] (v : ι → LaurentSeries R) :
    supNorm v = (supNNNorm v : ℝ) := by rfl

/-- The `NNReal`-valued supremum norm of `0` is `0`. -/
@[simp, grind =] theorem supNNNorm_zero {ι R : Type*} [Fintype ι] [Semiring R] :
    supNNNorm (0 : ι → LaurentSeries R) = 0 := by simp [supNNNorm_def]

/-- The `NNReal`-valued supremum norm vanishes iff every coordinate vanishes. -/
@[simp, grind =] theorem supNNNorm_eq_zero_iff {ι R : Type*} [Fintype ι] [Semiring R]
    {v : ι → LaurentSeries R} : supNNNorm v = 0 ↔ v = 0 := by
  rw [supNNNorm_def, ← bot_eq_zero, Finset.sup_eq_bot_iff]; simp [funext_iff]

/-- Negating a vector preserves `supNNNorm`. -/
@[simp, grind =] theorem supNNNorm_neg {ι R : Type*} [Fintype ι] [Ring R]
    (v : ι → LaurentSeries R) : supNNNorm (-v) = supNNNorm v := by simp [supNNNorm_def]

/-- The `NNReal`-valued supremum norm of `Pi.single i f` is `adicNNNorm f`. -/
@[simp, grind =] theorem supNNNorm_single {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (i : ι) (f : LaurentSeries R) : supNNNorm (Pi.single i f) = adicNNNorm f := by
  apply le_antisymm
  · rw [supNNNorm_def]
    refine Finset.sup_le fun j _ ↦ ?_
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij]
  · rw [supNNNorm_def]
    simpa using Finset.le_sup
      (f := fun j : ι ↦ adicNNNorm ((Pi.single i f : ι → LaurentSeries R) j)) (Finset.mem_univ i)

/-- The supremum norm of `0` is `0`. -/
@[simp, grind =] theorem supNorm_zero {ι R : Type*} [Fintype ι] [Semiring R] :
    supNorm (0 : ι → LaurentSeries R) = 0 := by rw [supNorm_def, supNNNorm_zero, NNReal.coe_zero]

/-- The supremum norm is everywhere nonnegative. -/
theorem supNorm_nonneg {ι R : Type*} [Fintype ι] [Semiring R] (v : ι → LaurentSeries R) :
    0 ≤ supNorm v := NNReal.coe_nonneg _

/-- The supremum norm vanishes iff the vector is `0`. -/
@[simp, grind =] theorem supNorm_eq_zero_iff {ι R : Type*} [Fintype ι] [Semiring R]
    {v : ι → LaurentSeries R} : supNorm v = 0 ↔ v = 0 := by
  rw [supNorm_def, NNReal.coe_eq_zero, supNNNorm_eq_zero_iff]

/-- Negating a vector preserves `supNorm`. -/
@[simp, grind =] theorem supNorm_neg {ι R : Type*} [Fintype ι] [Ring R]
    (v : ι → LaurentSeries R) : supNorm (-v) = supNorm v := by
  rw [supNorm_def, supNorm_def, supNNNorm_neg]

/-- Each coordinate's $q$-adic norm is bounded by `supNorm`. -/
theorem adicNorm_apply_le_supNorm {ι R : Type*} [Fintype ι] [Semiring R]
    (v : ι → LaurentSeries R) (i : ι) : adicNorm (v i) ≤ supNorm v := by
  rw [adicNorm_def, supNorm_def, supNNNorm_def]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ adicNNNorm (v j)) (Finset.mem_univ i))

/-- Characterization of `supNorm v ≤ c` for `0 ≤ c` via coordinatewise bounds. -/
theorem supNorm_le_iff {ι R : Type*} [Fintype ι] [Semiring R] (v : ι → LaurentSeries R)
    {c : ℝ} (hc : 0 ≤ c) : supNorm v ≤ c ↔ ∀ i, adicNorm (v i) ≤ c := by
  let c' : NNReal := ⟨c, hc⟩
  change (supNNNorm v : ℝ) ≤ (c' : ℝ) ↔ ∀ i, (adicNNNorm (v i) : ℝ) ≤ (c' : ℝ)
  simp only [NNReal.coe_le_coe, supNNNorm_def, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]

/-- Ultrametric inequality for `supNorm`. -/
theorem supNorm_add_le {ι R : Type*} [Fintype ι] [Semiring R] (v w : ι → LaurentSeries R) :
    supNorm (v + w) ≤ max (supNorm v) (supNorm w) :=
  (supNorm_le_iff _ (le_max_of_le_left (supNorm_nonneg v))).mpr fun i ↦ (adicNorm_add_le _ _).trans
    (max_le_max (adicNorm_apply_le_supNorm v i) (adicNorm_apply_le_supNorm w i))

/-- Ultrametric inequality for subtraction under `supNorm`. -/
theorem supNorm_sub_le {ι R : Type*} [Fintype ι] [Ring R] (v w : ι → LaurentSeries R) :
    supNorm (v - w) ≤ max (supNorm v) (supNorm w) := by
  rw [sub_eq_add_neg]; simpa [supNorm_neg] using supNorm_add_le v (-w)

/-- Ultrametric inequality for finite vector sums under `supNorm`. -/
theorem supNorm_sum_le {ι κ R : Type*} [Fintype ι] [Semiring R] (s : Finset κ)
    (f : κ → ι → LaurentSeries R) : supNorm (∑ k ∈ s, f k) ≤ s.sup (fun k ↦ supNNNorm (f k)) := by
  refine (supNorm_le_iff _ (NNReal.coe_nonneg _)).mpr fun i ↦ ?_
  rw [Finset.sum_apply]
  exact (adicNorm_sum_le s (fun k ↦ f k i)).trans (NNReal.coe_le_coe.mpr (Finset.sup_le fun k hk ↦
    le_trans (NNReal.coe_le_coe.mp (adicNorm_apply_le_supNorm (f k) i))
      (Finset.le_sup (f := fun j ↦ supNNNorm (f j)) hk)))

/-- Bound on `supNorm` of a finite vector sum from a uniform nonnegative bound. -/
theorem supNorm_sum_le_of_le {ι κ R : Type*} [Fintype ι] [Semiring R] (s : Finset κ)
    (f : κ → ι → LaurentSeries R) {c : ℝ} (hc : 0 ≤ c) (h : ∀ k ∈ s, supNorm (f k) ≤ c) :
    supNorm (∑ k ∈ s, f k) ≤ c :=
  (supNorm_sum_le s f).trans (NNReal.coe_le_coe.mpr
    (Finset.sup_le fun k hk ↦ NNReal.coe_le_coe.mp (h k hk) :
      s.sup (fun k ↦ supNNNorm (f k)) ≤ (⟨c, hc⟩ : NNReal)))

/-- Submultiplicativity of `supNorm` under scalar multiplication by `LaurentSeries R`. -/
theorem supNorm_smul_le {ι R : Type*} [Fintype ι] [Semiring R] (c : LaurentSeries R)
    (v : ι → LaurentSeries R) : supNorm (c • v) ≤ adicNorm c * supNorm v :=
  (supNorm_le_iff _ (mul_nonneg (adicNorm_nonneg c) (supNorm_nonneg v))).mpr fun i ↦
    (adicNorm_mul_le c (v i)).trans
      (mul_le_mul_of_nonneg_left (adicNorm_apply_le_supNorm v i) (adicNorm_nonneg c))

/-- Homogeneity of `supNorm` under scalar multiplication when `R` has no zero divisors. -/
theorem supNorm_smul {ι R : Type*} [Fintype ι] [Semiring R] [NoZeroDivisors R]
    (c : LaurentSeries R) (v : ι → LaurentSeries R) : supNorm (c • v) = adicNorm c * supNorm v := by
  apply le_antisymm (supNorm_smul_le c v)
  by_cases hc : c = 0
  · subst hc; simp
  · have hcpos : 0 < adicNorm c := adicNorm_pos_iff.mpr hc
    rw [← le_div_iff₀' hcpos]
    refine (supNorm_le_iff v (div_nonneg (supNorm_nonneg _) hcpos.le)).mpr fun i ↦ ?_
    rw [le_div_iff₀' hcpos, ← adicNorm_mul]
    exact adicNorm_apply_le_supNorm (c • v) i

/-- The supremum norm of `Pi.single i f` equals `adicNorm f`. -/
@[simp, grind =] theorem supNorm_single {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (i : ι) (f : LaurentSeries R) : supNorm (Pi.single i f) = adicNorm f := by
  rw [supNorm_def, supNNNorm_single, adicNorm_def]

end SupNorm

/-! ### 3. $q$-Adic Convergence, Cauchy Sequences & Basis-Independent Linear Bounds -/

section ConvergenceAndLinearBounds

/-- $q$-adic convergence of a sequence `u : ℕ → ι → LaurentSeries R` to `l` in `supNorm`. -/
@[expose] def AdicTendsto {ι R : Type*} [Fintype ι] [Ring R]
    (u : ℕ → ι → LaurentSeries R) (l : ι → LaurentSeries R) : Prop :=
  Filter.Tendsto (fun m ↦ supNorm (u m - l)) Filter.atTop (nhds 0)

/-- Definitional formula for `LaurentSeries.AdicTendsto`. -/
theorem adicTendsto_def {ι R : Type*} [Fintype ι] [Ring R]
    (u : ℕ → ι → LaurentSeries R) (l : ι → LaurentSeries R) :
    AdicTendsto u l ↔ Filter.Tendsto (fun m ↦ supNorm (u m - l)) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- $q$-adic convergence holds iff each coordinate converges $q$-adically. -/
@[simp] theorem adicTendsto_iff_forall {ι R : Type*} [Fintype ι] [Ring R]
    (u : ℕ → ι → LaurentSeries R) (l : ι → LaurentSeries R) :
    AdicTendsto u l ↔
      ∀ i, Filter.Tendsto (fun m ↦ adicNorm (u m i - l i)) Filter.atTop (nhds 0) := by
  constructor
  · intro hu i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ ↦ adicNorm_nonneg _) (fun m ↦ adicNorm_apply_le_supNorm (u m - l) i)
  · intro hcoord
    rw [adicTendsto_def, Metric.tendsto_atTop]
    intro ε hε
    have hε' : ∀ i, ∀ᶠ m in Filter.atTop, adicNorm (u m i - l i) < ε / 2 := fun i ↦ by
      obtain ⟨Ni, hNi⟩ := Metric.tendsto_atTop.mp (hcoord i) (ε / 2) (half_pos hε)
      exact Filter.eventually_atTop.mpr ⟨Ni, fun m hm ↦ by
        simpa [Real.dist_eq, abs_of_nonneg (adicNorm_nonneg _)] using hNi m hm⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr hε')
    refine ⟨N, fun m hm ↦ ?_⟩
    have hle : supNorm (u m - l) ≤ ε / 2 :=
      (supNorm_le_iff _ (half_pos hε).le).mpr fun i ↦ (hN m hm i).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (supNorm_nonneg _)]
    exact hle.trans_lt (half_lt_self hε)

/-- A constant sequence converges $q$-adically to itself. -/
theorem adicTendsto_const {ι R : Type*} [Fintype ι] [Ring R] (l : ι → LaurentSeries R) :
    AdicTendsto (fun _ ↦ l) l := by simp

/-- Limits under `AdicTendsto` are unique. -/
theorem adicTendsto_unique {ι R : Type*} [Fintype ι] [Ring R]
    {u : ℕ → ι → LaurentSeries R} {l₁ l₂ : ι → LaurentSeries R}
    (h₁ : AdicTendsto u l₁) (h₂ : AdicTendsto u l₂) : l₁ = l₂ := by
  have hle : ∀ m : ℕ, supNorm (l₁ - l₂) ≤ max (supNorm (u m - l₁)) (supNorm (u m - l₂)) :=
    fun m ↦ by
      rw [show l₁ - l₂ = -(u m - l₁) + (u m - l₂) by abel]
      have h := supNorm_add_le (-(u m - l₁)) (u m - l₂); rwa [supNorm_neg] at h
  have hconst : Filter.Tendsto (fun _ : ℕ ↦ supNorm (l₁ - l₂)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using Filter.Tendsto.max h₁ h₂) (fun _ ↦ supNorm_nonneg _) hle
  exact sub_eq_zero.mp (supNorm_eq_zero_iff.mp (tendsto_const_nhds_iff.mp hconst))

/-- `AdicTendsto` is closed under pointwise addition. -/
theorem adicTendsto_add {ι R : Type*} [Fintype ι] [Ring R]
    {u₁ u₂ : ℕ → ι → LaurentSeries R} {l₁ l₂ : ι → LaurentSeries R}
    (h₁ : AdicTendsto u₁ l₁) (h₂ : AdicTendsto u₂ l₂) :
    AdicTendsto (fun m ↦ u₁ m + u₂ m) (l₁ + l₂) := by
  rw [adicTendsto_def] at h₁ h₂ ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using Filter.Tendsto.max h₁ h₂) (fun _ ↦ supNorm_nonneg _) fun m ↦ ?_
  rw [show (u₁ m + u₂ m) - (l₁ + l₂) = (u₁ m - l₁) + (u₂ m - l₂) by abel]
  exact supNorm_add_le _ _

/-- `AdicTendsto` is closed under negation. -/
theorem adicTendsto_neg {ι R : Type*} [Fintype ι] [Ring R]
    {u : ℕ → ι → LaurentSeries R} {l : ι → LaurentSeries R} (h : AdicTendsto u l) :
    AdicTendsto (fun m ↦ -u m) (-l) := by
  rw [adicTendsto_def] at h ⊢
  exact Filter.Tendsto.congr (fun m ↦ by rw [show -u m - -l = -(u m - l) by abel, supNorm_neg]) h

/-- `AdicTendsto` is closed under pointwise subtraction. -/
theorem adicTendsto_sub {ι R : Type*} [Fintype ι] [Ring R]
    {u₁ u₂ : ℕ → ι → LaurentSeries R} {l₁ l₂ : ι → LaurentSeries R}
    (h₁ : AdicTendsto u₁ l₁) (h₂ : AdicTendsto u₂ l₂) :
    AdicTendsto (fun m ↦ u₁ m - u₂ m) (l₁ - l₂) := by
  simpa only [sub_eq_add_neg] using adicTendsto_add h₁ (adicTendsto_neg h₂)

/-- `AdicTendsto` is closed under scalar multiplication by `c : LaurentSeries R`. -/
theorem adicTendsto_smul {ι R : Type*} [Fintype ι] [Ring R]
    (c : LaurentSeries R) {u : ℕ → ι → LaurentSeries R} {l : ι → LaurentSeries R}
    (h : AdicTendsto u l) : AdicTendsto (fun m ↦ c • u m) (c • l) := by
  rw [adicTendsto_def] at h ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h.const_mul (adicNorm c)) (fun _ ↦ supNorm_nonneg _) fun m ↦ ?_
  rw [← smul_sub]; exact supNorm_smul_le c (u m - l)

/-- A sequence with `supNorm (u m - l) ≤ C * r ^ m` (`0 ≤ r < 1`) converges $q$-adically to `l`. -/
theorem adicTendsto_of_geom_bound {ι R : Type*} [Fintype ι] [Ring R]
    {u : ℕ → ι → LaurentSeries R} {l : ι → LaurentSeries R} {C r : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (h : ∀ m : ℕ, supNorm (u m - l) ≤ C * r ^ m) :
    AdicTendsto u l :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).const_mul C)
    (fun _ ↦ supNorm_nonneg _) h

/-- $q$-adic Cauchy predicate for sequences in `ι → LaurentSeries R`. -/
@[expose] def AdicCauchy {ι R : Type*} [Fintype ι] [Ring R] (u : ℕ → ι → LaurentSeries R) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → supNorm (u m - u n) < ε

/-- Definitional formula for `LaurentSeries.AdicCauchy`. -/
theorem adicCauchy_def {ι R : Type*} [Fintype ι] [Ring R] (u : ℕ → ι → LaurentSeries R) :
    AdicCauchy u ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → supNorm (u m - u n) < ε :=
  Iff.rfl

/-- A sequence is `AdicCauchy` iff each coordinate is $q$-adically Cauchy. -/
@[simp] theorem adicCauchy_iff_forall {ι R : Type*} [Fintype ι] [Ring R]
    (u : ℕ → ι → LaurentSeries R) :
    AdicCauchy u ↔ ∀ i : ι, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      adicNorm (u m i - u n i) < ε := by
  refine ⟨fun hu i ε hε ↦ let ⟨N, hN⟩ := hu ε hε
    ⟨N, fun m n hm hn ↦ (adicNorm_apply_le_supNorm _ i).trans_lt (hN m n hm hn)⟩, fun hc ε hε ↦ ?_⟩
  choose N hN using fun i ↦ hc i (ε / 2) (half_pos hε)
  refine ⟨Finset.univ.sup N, fun m n hm hn ↦ ?_⟩
  exact ((supNorm_le_iff _ (half_pos hε).le).mpr fun i ↦ (hN i m n
    ((Finset.le_sup (Finset.mem_univ i)).trans hm)
    ((Finset.le_sup (Finset.mem_univ i)).trans hn)).le).trans_lt (half_lt_self hε)

/-- Constant sequences are `AdicCauchy`. -/
theorem adicCauchy_const {ι R : Type*} [Fintype ι] [Ring R] (l : ι → LaurentSeries R) :
    AdicCauchy (fun _ ↦ l) := fun _ hε ↦ ⟨0, fun _ _ _ _ ↦ by simpa using hε⟩

/-- Every $q$-adically convergent sequence is `AdicCauchy`. -/
theorem AdicTendsto.adicCauchy {ι R : Type*} [Fintype ι] [Ring R]
    {u : ℕ → ι → LaurentSeries R} {l : ι → LaurentSeries R} (hu : AdicTendsto u l) :
    AdicCauchy u := fun ε hε ↦ by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu ε hε
  refine ⟨N, fun m n hm hn ↦ ?_⟩
  have hm' : supNorm (u m - l) < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (supNorm_nonneg _)] using hN m hm
  have hn' : supNorm (u n - l) < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (supNorm_nonneg _)] using hN n hn
  rw [show u m - u n = (u m - l) + (-(u n - l)) by abel]
  refine (supNorm_add_le _ _).trans_lt ?_
  rw [supNorm_neg]; exact max_lt hm' hn'

/-- Every `AdicCauchy` sequence is uniformly bounded in `supNorm`. -/
theorem AdicCauchy.bounded {ι R : Type*} [Fintype ι] [Ring R]
    {u : ℕ → ι → LaurentSeries R} (hu : AdicCauchy u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, supNorm (u m) ≤ M := by
  obtain ⟨N, hN⟩ := hu 1 one_pos
  let B₀ : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun k ↦ supNorm (u k)
  refine ⟨max 1 B₀ + supNorm (u N),
    add_nonneg (le_max_of_le_left zero_le_one) (supNorm_nonneg _), fun m ↦ ?_⟩
  rcases le_or_gt N m with hm | hm
  · rw [show u m = (u m - u N) + u N by abel]
    exact (supNorm_add_le _ _).trans (max_le (((hN m N hm le_rfl).le.trans (le_max_left 1 B₀)).trans
      (le_add_of_nonneg_right (supNorm_nonneg _))) (le_add_of_nonneg_left (le_max_of_le_left
      zero_le_one)))
  · exact ((Finset.le_sup' (fun k ↦ supNorm (u k)) (Finset.mem_range.mpr
      (Nat.lt_succ_of_lt hm))).trans (le_max_right 1 B₀)).trans
      (le_add_of_nonneg_right (supNorm_nonneg _))

/-- Operator-norm bound for a `LaurentSeries R`-linear map between finite-rank free modules. -/
@[expose] def linearMapBound {ι κ R : Type*} [Fintype ι] [Fintype κ] [Semiring R]
    (T : (ι → LaurentSeries R) →ₗ[LaurentSeries R] (κ → LaurentSeries R)) : ℝ := by
  classical
  exact ((Finset.univ.sup (fun p : ι × κ ↦ adicNNNorm (T (Pi.single p.1 1) p.2)) : NNReal) : ℝ)

/-- Definitional formula for `LaurentSeries.linearMapBound`. -/
theorem linearMapBound_def {ι κ R : Type*} [Fintype ι] [Fintype κ] [Semiring R]
    [DecidableEq ι] (T : (ι → LaurentSeries R) →ₗ[LaurentSeries R] (κ → LaurentSeries R)) :
    linearMapBound T =
      (Finset.univ.sup (fun p : ι × κ ↦ adicNNNorm (T (Pi.single p.1 1) p.2)) : NNReal) := by
  classical
  dsimp only [linearMapBound]; congr!

/-- `linearMapBound T` is always nonnegative. -/
theorem linearMapBound_nonneg {ι κ R : Type*} [Fintype ι] [Fintype κ] [Semiring R]
    (T : (ι → LaurentSeries R) →ₗ[LaurentSeries R] (κ → LaurentSeries R)) :
    0 ≤ linearMapBound T := by
  classical
  dsimp only [linearMapBound]; exact NNReal.coe_nonneg _

/-- The `linearMapBound` of the zero linear map is `0`. -/
@[simp, grind =] theorem linearMapBound_zero {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [Semiring R] :
    linearMapBound (0 : (ι → LaurentSeries R) →ₗ[LaurentSeries R] (κ → LaurentSeries R)) = 0 := by
  classical
  rw [linearMapBound_def]; simp

private theorem vec_eq_sum_single {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (v : ι → LaurentSeries R) : v = ∑ i : ι, v i • Pi.single i (1 : LaurentSeries R) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

/-- Every `LaurentSeries R`-linear map between finite-rank free modules is Lipschitz with constant
`linearMapBound T`. -/
theorem supNorm_linearMap_le {ι κ R : Type*} [Fintype ι] [Fintype κ] [Semiring R]
    (T : (ι → LaurentSeries R) →ₗ[LaurentSeries R] (κ → LaurentSeries R))
    (v : ι → LaurentSeries R) : supNorm (T v) ≤ linearMapBound T * supNorm v := by
  classical
  refine (supNorm_le_iff _ (mul_nonneg (linearMapBound_nonneg T) (supNorm_nonneg v))).mpr
    fun j ↦ ?_
  -- Step 1: Expand `T v` in the standard basis `Pi.single i 1`.
  have hv : T v = ∑ i : ι, v i • T (Pi.single i 1) := by
    conv_lhs => rw [vec_eq_sum_single v]
    simp [map_sum, map_smul]
  rw [hv, Finset.sum_apply]
  -- Step 2: Bound each coordinate summand by `linearMapBound T * supNorm v`.
  refine adicNorm_sum_le_of_le Finset.univ _
    (mul_nonneg (linearMapBound_nonneg T) (supNorm_nonneg v)) fun i _ ↦ ?_
  have hle_entry : adicNorm (T (Pi.single i 1) j) ≤ linearMapBound T := by
    rw [adicNorm_def, linearMapBound_def]
    exact NNReal.coe_le_coe.mpr (Finset.le_sup
      (f := fun p : ι × κ ↦ adicNNNorm (T (Pi.single p.1 1) p.2)) (Finset.mem_univ (i, j)))
  change adicNorm (v i * T (Pi.single i 1) j) ≤ linearMapBound T * supNorm v
  calc adicNorm (v i * T (Pi.single i 1) j)
      ≤ adicNorm (v i) * adicNorm (T (Pi.single i 1) j) := adicNorm_mul_le _ _
    _ ≤ supNorm v * linearMapBound T :=
      mul_le_mul (adicNorm_apply_le_supNorm v i) hle_entry (adicNorm_nonneg _) (supNorm_nonneg v)
    _ = linearMapBound T * supNorm v := mul_comm _ _

/-- Any `LaurentSeries R`-linear map preserves `AdicTendsto`. -/
theorem AdicTendsto.map_linearMap {ι κ R : Type*} [Fintype ι] [Fintype κ] [Ring R]
    {u : ℕ → ι → LaurentSeries R} {l : ι → LaurentSeries R} (hu : AdicTendsto u l)
    (T : (ι → LaurentSeries R) →ₗ[LaurentSeries R] (κ → LaurentSeries R)) :
    AdicTendsto (fun m ↦ T (u m)) (T l) := by
  rw [adicTendsto_def] at hu ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hu.const_mul (linearMapBound T)) (fun _ ↦ supNorm_nonneg _) fun m ↦ ?_
  rw [← T.map_sub]; exact supNorm_linearMap_le T (u m - l)

/-- Any `LaurentSeries R`-linear map preserves `AdicCauchy`. -/
theorem AdicCauchy.map_linearMap {ι κ R : Type*} [Fintype ι] [Fintype κ] [Ring R]
    {u : ℕ → ι → LaurentSeries R} (hu : AdicCauchy u)
    (T : (ι → LaurentSeries R) →ₗ[LaurentSeries R] (κ → LaurentSeries R)) :
    AdicCauchy (fun m ↦ T (u m)) := by
  intro ε hε
  let C := max (linearMapBound T) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨N, hN⟩ := hu (ε / C) (div_pos hε hC)
  refine ⟨N, fun m n hm hn ↦ ?_⟩
  rw [← T.map_sub]
  calc supNorm (T (u m - u n))
      ≤ linearMapBound T * supNorm (u m - u n) := supNorm_linearMap_le T _
    _ ≤ C * supNorm (u m - u n) := mul_le_mul_of_nonneg_right (le_max_left _ _) (supNorm_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN m n hm hn) hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Equivalence of supremum norms under any finite-rank `LaurentSeries R`-linear equivalence. -/
theorem linearEquiv_supNorm_equiv {ι κ R : Type*} [Fintype ι] [Fintype κ] [Semiring R]
    (e : (ι → LaurentSeries R) ≃ₗ[LaurentSeries R] (κ → LaurentSeries R)) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ v : ι → LaurentSeries R,
      supNorm (e v) ≤ C₁ * supNorm v ∧ supNorm v ≤ C₂ * supNorm (e v) :=
  ⟨linearMapBound e.toLinearMap, linearMapBound e.symm.toLinearMap,
    linearMapBound_nonneg _, linearMapBound_nonneg _, fun v ↦
      ⟨supNorm_linearMap_le e.toLinearMap v,
        by simpa using supNorm_linearMap_le e.symm.toLinearMap (e v)⟩⟩

/-- `AdicTendsto` is invariant under change of finite basis (`LinearEquiv`). -/
theorem adicTendsto_linearEquiv_iff {ι κ R : Type*} [Fintype ι] [Fintype κ] [Ring R]
    (e : (ι → LaurentSeries R) ≃ₗ[LaurentSeries R] (κ → LaurentSeries R))
    (u : ℕ → ι → LaurentSeries R) (l : ι → LaurentSeries R) :
    AdicTendsto (fun m ↦ e (u m)) (e l) ↔ AdicTendsto u l := by
  refine ⟨fun he ↦ ?_, fun hu ↦ hu.map_linearMap e.toLinearMap⟩
  simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using
    he.map_linearMap e.symm.toLinearMap

/-- Explicit bound for a `LaurentSeries R`-bilinear map between finite-rank free modules. -/
@[expose]
def bilinearMulBound {ι κ μ R : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [CommSemiring R]
    (B : (ι → LaurentSeries R) →ₗ[LaurentSeries R]
      (κ → LaurentSeries R) →ₗ[LaurentSeries R] (μ → LaurentSeries R)) : ℝ := by
  classical
  exact ((Finset.univ.sup (fun p : (ι × κ) × μ ↦
    adicNNNorm (B (Pi.single p.1.1 1) (Pi.single p.1.2 1) p.2)) : NNReal) : ℝ)

/-- Definitional formula for `LaurentSeries.bilinearMulBound`. -/
theorem bilinearMulBound_def {ι κ μ R : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [CommSemiring R] [DecidableEq ι] [DecidableEq κ]
    (B : (ι → LaurentSeries R) →ₗ[LaurentSeries R]
      (κ → LaurentSeries R) →ₗ[LaurentSeries R] (μ → LaurentSeries R)) :
    bilinearMulBound B =
      (Finset.univ.sup (fun p : (ι × κ) × μ ↦
        adicNNNorm (B (Pi.single p.1.1 1) (Pi.single p.1.2 1) p.2)) : NNReal) := by
  classical
  dsimp only [bilinearMulBound]; congr!

/-- `bilinearMulBound B` is always nonnegative. -/
theorem bilinearMulBound_nonneg {ι κ μ R : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [CommSemiring R] (B : (ι → LaurentSeries R) →ₗ[LaurentSeries R]
      (κ → LaurentSeries R) →ₗ[LaurentSeries R] (μ → LaurentSeries R)) :
    0 ≤ bilinearMulBound B := by
  classical
  dsimp only [bilinearMulBound]; exact NNReal.coe_nonneg _

/-- The `bilinearMulBound` of the zero bilinear map is `0`. -/
@[simp, grind =] theorem bilinearMulBound_zero {ι κ μ R : Type*} [Fintype ι] [Fintype κ]
    [Fintype μ] [CommSemiring R] :
    bilinearMulBound (0 : (ι → LaurentSeries R) →ₗ[LaurentSeries R]
      (κ → LaurentSeries R) →ₗ[LaurentSeries R] (μ → LaurentSeries R)) = 0 := by
  classical
  rw [bilinearMulBound_def]; simp

/-- Submultiplicative norm bound for any `LaurentSeries R`-bilinear map between finite-rank free
modules. -/
theorem supNorm_mul_le_of_bilinear {ι κ μ R : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [CommSemiring R] (B : (ι → LaurentSeries R) →ₗ[LaurentSeries R]
      (κ → LaurentSeries R) →ₗ[LaurentSeries R] (μ → LaurentSeries R))
    (v : ι → LaurentSeries R) (w : κ → LaurentSeries R) :
    supNorm (B v w) ≤ bilinearMulBound B * supNorm v * supNorm w := by
  classical
  have hnonneg : 0 ≤ bilinearMulBound B * supNorm v * supNorm w :=
    mul_nonneg (mul_nonneg (bilinearMulBound_nonneg B) (supNorm_nonneg v)) (supNorm_nonneg w)
  refine (supNorm_le_iff _ hnonneg).mpr fun k ↦ ?_
  -- Step 1: Expand `B v w` in the product standard basis over `ι × κ`.
  have hvw : B v w =
      ∑ p : ι × κ, (v p.1 * w p.2) • B (Pi.single p.1 1) (Pi.single p.2 1) := by
    conv_lhs => rw [vec_eq_sum_single v, vec_eq_sum_single w]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
  rw [hvw, Finset.sum_apply]
  -- Step 2: Bound each coordinate summand by `bilinearMulBound B * supNorm v * supNorm w`.
  refine adicNorm_sum_le_of_le Finset.univ _ hnonneg fun p _ ↦ ?_
  have hle_entry : adicNorm (B (Pi.single p.1 1) (Pi.single p.2 1) k) ≤ bilinearMulBound B := by
    rw [adicNorm_def, bilinearMulBound_def]
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun q : (ι × κ) × μ ↦
      adicNNNorm (B (Pi.single q.1.1 1) (Pi.single q.1.2 1) q.2)) (Finset.mem_univ (p, k)))
  change adicNorm ((v p.1 * w p.2) * B (Pi.single p.1 1) (Pi.single p.2 1) k) ≤
    bilinearMulBound B * supNorm v * supNorm w
  calc adicNorm ((v p.1 * w p.2) * B (Pi.single p.1 1) (Pi.single p.2 1) k)
      ≤ adicNorm (v p.1 * w p.2) * adicNorm (B (Pi.single p.1 1) (Pi.single p.2 1) k) :=
        adicNorm_mul_le _ _
    _ ≤ (adicNorm (v p.1) * adicNorm (w p.2)) * bilinearMulBound B :=
        mul_le_mul (adicNorm_mul_le _ _) hle_entry (adicNorm_nonneg _)
          (mul_nonneg (adicNorm_nonneg _) (adicNorm_nonneg _))
    _ ≤ (supNorm v * supNorm w) * bilinearMulBound B :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (adicNorm_apply_le_supNorm v p.1) (adicNorm_apply_le_supNorm w p.2)
            (adicNorm_nonneg _) (supNorm_nonneg v)) (bilinearMulBound_nonneg B)
    _ = bilinearMulBound B * supNorm v * supNorm w := by ring

/-- Local Lipschitz bound for differences of a `LaurentSeries R`-bilinear map. -/
theorem supNorm_bilinear_sub_le {ι κ μ R : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [CommRing R] (B : (ι → LaurentSeries R) →ₗ[LaurentSeries R]
      (κ → LaurentSeries R) →ₗ[LaurentSeries R] (μ → LaurentSeries R))
    (v₁ v₂ : ι → LaurentSeries R) (w₁ w₂ : κ → LaurentSeries R) :
    supNorm (B v₁ w₁ - B v₂ w₂) ≤
      bilinearMulBound B * max (supNorm v₁ * supNorm (w₁ - w₂))
        (supNorm (v₁ - v₂) * supNorm w₂) := by
  have hsplit : B v₁ w₁ - B v₂ w₂ = B v₁ (w₁ - w₂) + B (v₁ - v₂) w₂ := by
    simp only [map_sub, LinearMap.sub_apply]; abel
  rw [hsplit]
  refine (supNorm_add_le _ _).trans ?_
  rw [mul_max_of_nonneg _ _ (bilinearMulBound_nonneg B)]
  exact max_le_max ((supNorm_mul_le_of_bilinear B v₁ (w₁ - w₂)).trans_eq (mul_assoc _ _ _))
    ((supNorm_mul_le_of_bilinear B (v₁ - v₂) w₂).trans_eq (mul_assoc _ _ _))

/-- Any `LaurentSeries R`-bilinear map between finite-rank free modules preserves `AdicTendsto`. -/
theorem AdicTendsto.bilinear {ι κ μ R : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [CommRing R]
    (B : (ι → LaurentSeries R) →ₗ[LaurentSeries R]
      (κ → LaurentSeries R) →ₗ[LaurentSeries R] (μ → LaurentSeries R))
    {u : ℕ → ι → LaurentSeries R} {l : ι → LaurentSeries R}
    {v : ℕ → κ → LaurentSeries R} {m : κ → LaurentSeries R}
    (hu : AdicTendsto u l) (hv : AdicTendsto v m) :
    AdicTendsto (fun n ↦ B (u n) (v n)) (B l m) := by
  rw [adicTendsto_def] at hu hv ⊢
  -- Step 1: Construct a dominating sequence `g n → 0`.
  let g : ℕ → ℝ := fun n ↦ bilinearMulBound B *
    max (max (supNorm (u n - l) * supNorm (v n - m)) (supNorm (u n - l) * supNorm m))
      (supNorm l * supNorm (v n - m))
  have hg : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n ↦ supNorm (u n - l) * supNorm (v n - m))
        Filter.atTop (nhds 0) := by simpa using hu.mul hv
    have h2 : Filter.Tendsto (fun n ↦ supNorm (u n - l) * supNorm m)
        Filter.atTop (nhds 0) := by simpa using hu.mul_const (supNorm m)
    have h3 : Filter.Tendsto (fun n ↦ supNorm l * supNorm (v n - m))
        Filter.atTop (nhds 0) := by simpa using hv.const_mul (supNorm l)
    simpa [g] using ((h1.max h2).max h3).const_mul (bilinearMulBound B)
  -- Step 2: Squeeze `supNorm (B (u n) (v n) - B l m)` below `g n`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
    (fun _ ↦ supNorm_nonneg _) fun n ↦ ?_
  have hsplit : B (u n) (v n) - B l m =
      (B (u n - l) (v n - m) + B (u n - l) m) + B l (v n - m) := by
    simp only [map_sub, LinearMap.sub_apply]; abel
  rw [hsplit]
  refine (supNorm_add_le _ _).trans (le_trans (max_le_max (supNorm_add_le _ _) le_rfl) ?_)
  dsimp only [g]
  rw [mul_max_of_nonneg _ _ (bilinearMulBound_nonneg B),
    mul_max_of_nonneg _ _ (bilinearMulBound_nonneg B)]
  exact max_le_max (max_le_max
    ((supNorm_mul_le_of_bilinear B (u n - l) (v n - m)).trans_eq (mul_assoc _ _ _))
    ((supNorm_mul_le_of_bilinear B (u n - l) m).trans_eq (mul_assoc _ _ _)))
    ((supNorm_mul_le_of_bilinear B l (v n - m)).trans_eq (mul_assoc _ _ _))

/-- Any `LaurentSeries R`-bilinear map between finite-rank free modules preserves `AdicCauchy`. -/
theorem AdicCauchy.bilinear {ι κ μ R : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [CommRing R]
    (B : (ι → LaurentSeries R) →ₗ[LaurentSeries R]
      (κ → LaurentSeries R) →ₗ[LaurentSeries R] (μ → LaurentSeries R))
    {u : ℕ → ι → LaurentSeries R} {v : ℕ → κ → LaurentSeries R}
    (hu : AdicCauchy u) (hv : AdicCauchy v) : AdicCauchy (fun n ↦ B (u n) (v n)) := by
  -- Step 1: Obtain uniform bounds `M₁, M₂` on the Cauchy sequences `u, v`.
  obtain ⟨M₁, _, hbu⟩ := hu.bounded
  obtain ⟨M₂, _, hbv⟩ := hv.bounded
  let M : ℝ := max (max M₁ M₂) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C : ℝ := max (bilinearMulBound B * M) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hu (ε / C) (div_pos hε hC)
  obtain ⟨N₂, hN₂⟩ := hv (ε / C) (div_pos hε hC)
  -- Step 2: Apply the local Lipschitz bound for `B` beyond `max N₁ N₂`.
  refine ⟨max N₁ N₂, fun m n hm hn ↦ ?_⟩
  refine (supNorm_bilinear_sub_le B (u m) (u n) (v m) (v n)).trans_lt ?_
  have h1 : supNorm (u m) * supNorm (v m - v n) < M * (ε / C) :=
    (mul_le_mul_of_nonneg_right ((hbu m).trans ((le_max_left _ _).trans (le_max_left _ _)))
      (supNorm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left
        (hN₂ m n ((le_max_right _ _).trans hm) ((le_max_right _ _).trans hn)) hM)
  have h2 : supNorm (u m - u n) * supNorm (v n) < M * (ε / C) :=
    ((mul_le_mul_of_nonneg_left ((hbv n).trans ((le_max_right _ _).trans (le_max_left _ _)))
      (supNorm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right
        (hN₁ m n ((le_max_left _ _).trans hm) ((le_max_left _ _).trans hn)) hM)).trans_eq
      (mul_comm _ _)
  rcases eq_or_lt_of_le (bilinearMulBound_nonneg B) with hB0 | hBpos
  · rw [← hB0, zero_mul]; exact hε
  · calc bilinearMulBound B *
          max (supNorm (u m) * supNorm (v m - v n)) (supNorm (u m - u n) * supNorm (v n))
        < bilinearMulBound B * (M * (ε / C)) := mul_lt_mul_of_pos_left (max_lt h1 h2) hBpos
      _ = (bilinearMulBound B * M) * (ε / C) := (mul_assoc _ _ _).symm
      _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_right (le_max_left _ _) (div_pos hε hC).le
      _ = ε := mul_div_cancel₀ ε hC.ne'

end ConvergenceAndLinearBounds

/-! ### 4. Concrete Examples over `LaurentSeries ℤ` -/

section Examples

/-- Concrete evaluation over `LaurentSeries ℤ`: `q = single 1 1` has `adicNorm q = 2⁻¹`. -/
theorem adicNorm_q_int :
    adicNorm (HahnSeries.single (1 : ℤ) (1 : ℤ) : LaurentSeries ℤ) = (2 : ℝ)⁻¹ := adicNorm_X

/-- Concrete evaluation over `LaurentSeries ℤ`: `q + q⁻¹` has order `-1` and `adicNorm = 2`. -/
theorem adicNorm_q_add_qInv_int :
    adicNorm (HahnSeries.single (1 : ℤ) (1 : ℤ) +
      HahnSeries.single (-1 : ℤ) (1 : ℤ) : LaurentSeries ℤ) = 2 := by
  have h1 : adicNorm (HahnSeries.single (1 : ℤ) (1 : ℤ) : LaurentSeries ℤ) = (2 : ℝ)⁻¹ :=
    adicNorm_q_int
  have h2 : adicNorm (HahnSeries.single (-1 : ℤ) (1 : ℤ) : LaurentSeries ℤ) = 2 := by
    simpa using adicNorm_X_zpow (R := ℤ) (-1)
  rw [adicNorm_add_eq_of_lt (by rw [h1, h2]; norm_num), h2]

end Examples

end LaurentSeries
