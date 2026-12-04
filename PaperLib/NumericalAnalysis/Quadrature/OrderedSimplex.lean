/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Quadrature.SimplexPrism
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Ordered Unit Simplex, Recursive Duffy Pullback, and Stroud–Duffy Cubature

Develops the `d`-dimensional ordered unit simplex
`T_d = {x : Fin d → ℝ | 0 ≤ x_{d-1} ≤ ... ≤ x_0 ≤ 1}`, the recursive Duffy coordinate map
`duffyStep ξ η = Fin.cons ξ (fun i ↦ ξ * η i)`, the exact recursive integral pullback
identity over `T_{d+1}`, the unit-interval Gauss–Jacobi quadrature rule for the left-endpoint
weight `ξ ^ d`, multivariate polynomial pullback degree bounds, and the recursive Duffy–Jacobi
cubature rule `duffyStdSimplexNode` / `duffyStdSimplexWeight` on `T_d`.

All results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `Quadrature.orderedUnitSimplex`, `Quadrature.orderedUnitSimplexInterior`: the closed
  `d`-dimensional ordered unit simplex `T_d` and its open interior `T_d°`.
* `Quadrature.duffyStep`: recursive Duffy coordinate map `(ξ, η) ↦ Fin.cons ξ (fun i ↦ ξ * η i)`
  from `[0, 1] × T_d` to `T_{d+1}`.
* `Quadrature.leftJacobiNode`, `Quadrature.leftJacobiWeight`: reflected `m`-point Gauss–Jacobi
  nodes and weights on `[0, 1]` for the left-endpoint weight `ξ ^ d`.
* `Quadrature.duffyLeftPoly`, `Quadrature.duffyRightPoly`: univariate and `(d)`-variate
  polynomial pullbacks along `duffyStep`.
* `Quadrature.duffyStdSimplexNode`, `Quadrature.duffyStdSimplexWeight`: recursive `m ^ d`-point
  Duffy–Jacobi cubature nodes and weights on `T_d`.

## Main results

* Geometry & measure of `T_d`: `Quadrature.mem_orderedUnitSimplex_iff`,
  `Quadrature.mem_orderedUnitSimplexInterior_iff`, `Quadrature.orderedUnitSimplexInterior_subset`,
  `Quadrature.orderedUnitSimplexInterior_nonempty`, `Quadrature.orderedUnitSimplex_nonempty`,
  `Quadrature.isClosed_orderedUnitSimplex`, `Quadrature.isCompact_orderedUnitSimplex`,
  `Quadrature.isOpen_orderedUnitSimplexInterior`, `Quadrature.convex_orderedUnitSimplex`,
  `Quadrature.measurableSet_orderedUnitSimplex`,
  `Quadrature.measurableSet_orderedUnitSimplexInterior`.
* Recursive Duffy pullback & volume: `Quadrature.continuous_duffyStep`,
  `Quadrature.duffyStep_mem_orderedUnitSimplex`,
  `Quadrature.duffyStep_mem_orderedUnitSimplexInterior`,
  `Quadrature.integral_orderedUnitSimplex_zero`,
  `Quadrature.integral_orderedUnitSimplex_succ`,
  `Quadrature.integral_orderedUnitSimplex_succ_of_continuousOn`,
  `Quadrature.volume_real_orderedUnitSimplex`, `Quadrature.volume_orderedUnitSimplex`.
* Left-weighted `[0, 1]` Gauss–Jacobi quadrature: `Quadrature.leftJacobiNode_mem_Ioo`,
  `Quadrature.leftJacobiWeight_pos`, `Quadrature.strictAnti_leftJacobiNode`,
  `Quadrature.injective_leftJacobiNode`, `Quadrature.sum_leftJacobiWeight`,
  `Quadrature.leftJacobiNode_one`, `Quadrature.leftJacobiWeight_one`,
  `Quadrature.integral_pow_mul_eq_sum_leftJacobi`.
* Polynomial pullback & Duffy–Jacobi cubature exactness: `Quadrature.duffyLeftPoly_eval`,
  `Quadrature.natDegree_duffyLeftPoly_le`, `Quadrature.duffyRightPoly_eval`,
  `Quadrature.totalDegree_duffyRightPoly_le`, `Quadrature.duffyRightPoly_mem_restrictTotalDegree`,
  `Quadrature.duffySimplex_exact`, `Quadrature.duffySimplex_closed_exact`,
  `Quadrature.duffySimplex_interior_exact`, `Quadrature.duffyStdSimplexNode_mem_interior`,
  `Quadrature.duffyStdSimplexNode_mem`, `Quadrature.duffyStdSimplexWeight_pos`,
  `Quadrature.duffyStdSimplexNode_injective`, `Quadrature.card_image_duffyStdSimplexNode`,
  `Quadrature.sum_duffyStdSimplexWeight`, `Quadrature.duffyStdSimplex_exact`.
* Low-dimensional calculations & sharpness witnesses on `T₁, T₂, T₃, T₄`:
  `Quadrature.integral_orderedUnitSimplex_one_linear`,
  `Quadrature.integral_orderedUnitSimplex_two_mul`,
  `Quadrature.integral_orderedUnitSimplex_three_mul`,
  `Quadrature.volume_real_orderedUnitSimplex_four`,
  `Quadrature.duffyStdSimplex_two_mul_witness`, `Quadrature.duffyStdSimplexNode_two_one`,
  `Quadrature.duffyStdSimplexNode_four_one`, `Quadrature.duffyStdSimplex_one_sharp_one`,
  `Quadrature.duffyStdSimplex_three_mul_witness`, `Quadrature.duffyStdSimplex_two_sharp_one`.

## Implementation notes

* `orderedUnitSimplex d` uses 0-based `Fin d` indexing with nonincreasing coordinates
  `0 ≤ x (d - 1) ≤ ... ≤ x 0 ≤ 1`.
* `leftJacobiNode d m i` and `leftJacobiWeight d m i` reflect `unitJacobiNode d m i` and
  `unitJacobiWeight d m i` for `(1 - s) ^ d` onto `[0, 1]` with weight `ξ ^ d` via `ξ = 1 - s`.

## References

* M. G. Duffy, *Quadrature Over a Pyramid or Cube of Integrands with a Singularity at a Vertex*,
  SIAM Journal on Numerical Analysis **19** (1982), no. 6, 1260–1262,
  `doi:10.1137/0719090`.
* P. C. Hammer and A. H. Stroud, *Numerical integration over simplexes*,
  Mathematics of Computation **10** (1956), no. 55, 137–139,
  `doi:10.1090/s0025-5718-1956-0086390-2`.
* R. Cools, *Constructing cubature formulae: the science behind the art*,
  Acta Numerica **6** (1997), 1–54, `doi:10.1017/s0962492900002701`.
* P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*,
  Academic Press, 1984, `doi:10.1016/c2013-0-10566-1`, `ISBN 978-0-12-206360-2`.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  Springer New York, 2008, `doi:10.1007/978-0-387-75934-0`, `ISBN 978-0-387-75933-3`.

## Tags

ordered simplex, Duffy transformation, Gauss-Jacobi quadrature, Stroud cubature,
multivariate polynomial
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped Pointwise Polynomial

namespace Quadrature

/-! ### Ordered Unit Simplex `T_d` -/

/-- The `d`-dimensional ordered unit simplex
`T_d = {x : Fin d → ℝ | 0 ≤ x (d - 1) ≤ ... ≤ x 0 ≤ 1}` (in 0-based `Fin d` indexing). -/
@[expose]
def orderedUnitSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ i j : Fin d, i ≤ j → x j ≤ x i}

/-- Definitional unfolding of `orderedUnitSimplex`. -/
theorem orderedUnitSimplex_def (d : ℕ) :
    orderedUnitSimplex d =
      {x : Fin d → ℝ | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ i j : Fin d, i ≤ j → x j ≤ x i} := rfl

/-- The open interior of the `d`-dimensional ordered unit simplex:
`0 < x (d - 1) < ... < x 0 < 1`. -/
@[expose]
def orderedUnitSimplexInterior (d : ℕ) : Set (Fin d → ℝ) :=
  {x | (∀ i, 0 < x i ∧ x i < 1) ∧ ∀ i j : Fin d, i < j → x j < x i}

/-- Definitional unfolding of `orderedUnitSimplexInterior`. -/
theorem orderedUnitSimplexInterior_def (d : ℕ) :
    orderedUnitSimplexInterior d =
      {x : Fin d → ℝ | (∀ i, 0 < x i ∧ x i < 1) ∧ ∀ i j : Fin d, i < j → x j < x i} := rfl

/-- Membership characterization for `orderedUnitSimplex d`. -/
@[simp, grind =]
theorem mem_orderedUnitSimplex_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ orderedUnitSimplex d ↔
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ i j : Fin d, i ≤ j → x j ≤ x i := Iff.rfl

/-- Membership characterization for `orderedUnitSimplexInterior d`. -/
@[simp, grind =]
theorem mem_orderedUnitSimplexInterior_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ orderedUnitSimplexInterior d ↔
      (∀ i, 0 < x i ∧ x i < 1) ∧ ∀ i j : Fin d, i < j → x j < x i := Iff.rfl

/-- In dimension `0`, `orderedUnitSimplex 0` is all of `Fin 0 → ℝ`. -/
@[simp]
theorem orderedUnitSimplex_zero : orderedUnitSimplex 0 = Set.univ := by ext x; simp

/-- In dimension `0`, `orderedUnitSimplexInterior 0` is all of `Fin 0 → ℝ`. -/
@[simp]
theorem orderedUnitSimplexInterior_zero : orderedUnitSimplexInterior 0 = Set.univ := by ext x; simp

/-- The open interior of `orderedUnitSimplex d` is contained in `orderedUnitSimplex d`. -/
theorem orderedUnitSimplexInterior_subset (d : ℕ) :
    orderedUnitSimplexInterior d ⊆ orderedUnitSimplex d := fun _ hx ↦
  ⟨fun i ↦ ⟨(hx.1 i).1.le, (hx.1 i).2.le⟩,
    fun i j hij ↦ (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hx.2 i j h).le)⟩

/-- `orderedUnitSimplexInterior d` is nonempty for every dimension `d`. -/
theorem orderedUnitSimplexInterior_nonempty (d : ℕ) : (orderedUnitSimplexInterior d).Nonempty := by
  refine ⟨fun i : Fin d ↦ ((d : ℝ) - (i : ℝ)) / ((d : ℝ) + 1), ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · have hi_lt : (i : ℝ) < (d : ℝ) := Nat.cast_lt.mpr i.isLt
    have hden : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    exact ⟨div_pos (sub_pos.mpr hi_lt) hden, (div_lt_one hden).mpr (by linarith)⟩
  · have hij_c : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- `orderedUnitSimplex d` is nonempty for every dimension `d`. -/
theorem orderedUnitSimplex_nonempty (d : ℕ) : (orderedUnitSimplex d).Nonempty :=
  (orderedUnitSimplexInterior_nonempty d).mono (orderedUnitSimplexInterior_subset d)

/-- `orderedUnitSimplex d` is closed in `Fin d → ℝ`. -/
theorem isClosed_orderedUnitSimplex (d : ℕ) : IsClosed (orderedUnitSimplex d) := by
  have heq : orderedUnitSimplex d =
      (⋂ i : Fin d, {x : Fin d → ℝ | 0 ≤ x i} ∩ {x : Fin d → ℝ | x i ≤ 1}) ∩
        (⋂ p : {p : Fin d × Fin d // p.1 ≤ p.2}, {x : Fin d → ℝ | x p.1.2 ≤ x p.1.1}) := by
    ext x; simp only [mem_orderedUnitSimplex_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Subtype.forall, Prod.forall]
  rw [heq]
  exact IsClosed.inter (isClosed_iInter fun i ↦ IsClosed.inter
    (isClosed_le continuous_const (continuous_apply i))
    (isClosed_le (continuous_apply i) continuous_const))
    (isClosed_iInter fun p ↦ isClosed_le (continuous_apply p.1.2) (continuous_apply p.1.1))

/-- `orderedUnitSimplex d` is compact in `Fin d → ℝ`. -/
theorem isCompact_orderedUnitSimplex (d : ℕ) : IsCompact (orderedUnitSimplex d) :=
  (isCompact_univ_pi fun _ : Fin d ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_orderedUnitSimplex d) (fun _ hx i _ ↦ hx.1 i)

/-- `orderedUnitSimplexInterior d` is open in `Fin d → ℝ`. -/
theorem isOpen_orderedUnitSimplexInterior (d : ℕ) : IsOpen (orderedUnitSimplexInterior d) := by
  have heq : orderedUnitSimplexInterior d =
      (⋂ i : Fin d, {x : Fin d → ℝ | 0 < x i} ∩ {x : Fin d → ℝ | x i < 1}) ∩
        (⋂ p : {p : Fin d × Fin d // p.1 < p.2}, {x : Fin d → ℝ | x p.1.2 < x p.1.1}) := by
    ext x; simp only [mem_orderedUnitSimplexInterior_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Subtype.forall, Prod.forall]
  rw [heq]
  exact IsOpen.inter (isOpen_iInter_of_finite fun i ↦ IsOpen.inter
    (isOpen_lt continuous_const (continuous_apply i))
    (isOpen_lt (continuous_apply i) continuous_const))
    (isOpen_iInter_of_finite fun p ↦ isOpen_lt (continuous_apply p.1.2) (continuous_apply p.1.1))

/-- `orderedUnitSimplex d` is convex in `Fin d → ℝ`. -/
theorem convex_orderedUnitSimplex (d : ℕ) : Convex ℝ (orderedUnitSimplex d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ⟨add_nonneg (mul_nonneg ha (hx.1 i).1) (mul_nonneg hb (hy.1 i).1), ?_⟩,
    fun i j hij ↦ add_le_add (mul_le_mul_of_nonneg_left (hx.2 i j hij) ha)
      (mul_le_mul_of_nonneg_left (hy.2 i j hij) hb)⟩
  calc a * x i + b * y i ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.1 i).2 ha)
          (mul_le_mul_of_nonneg_left (hy.1 i).2 hb)
    _ = 1 := by linarith

/-- `orderedUnitSimplex d` is Borel measurable. -/
theorem measurableSet_orderedUnitSimplex (d : ℕ) : MeasurableSet (orderedUnitSimplex d) :=
  (isClosed_orderedUnitSimplex d).measurableSet

/-- `orderedUnitSimplexInterior d` is Borel measurable. -/
theorem measurableSet_orderedUnitSimplexInterior (d : ℕ) :
    MeasurableSet (orderedUnitSimplexInterior d) :=
  (isOpen_orderedUnitSimplexInterior d).measurableSet

/-! ### Recursive Duffy Map and Exact Integral Pullback -/

/-- Recursive Duffy coordinate map `(ξ, η) ↦ (ξ, ξ * η₀, ..., ξ * η_{d-1})` mapping
`[0, 1] × T_d` onto `T_{d+1}`. -/
@[expose]
def duffyStep {d : ℕ} (ξ : ℝ) (η : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons ξ (fun i ↦ ξ * η i)

/-- Definitional unfolding of `duffyStep`. -/
theorem duffyStep_def {d : ℕ} (ξ : ℝ) (η : Fin d → ℝ) :
    duffyStep ξ η = Fin.cons ξ (fun i ↦ ξ * η i) := rfl

/-- The `0`-th coordinate of `duffyStep ξ η` is `ξ`. -/
@[simp, grind =]
theorem duffyStep_zero {d : ℕ} (ξ : ℝ) (η : Fin d → ℝ) : duffyStep ξ η 0 = ξ := rfl

/-- The `(i + 1)`-st coordinate of `duffyStep ξ η` is `ξ * η i`. -/
@[simp, grind =]
theorem duffyStep_succ {d : ℕ} (ξ : ℝ) (η : Fin d → ℝ) (i : Fin d) :
    duffyStep ξ η i.succ = ξ * η i := rfl

private lemma duffyStep_one {d : ℕ} (ξ : ℝ) (η : Fin (d + 1) → ℝ) :
    duffyStep ξ η 1 = ξ * η 0 := rfl

private lemma duffyStep_two {d : ℕ} (ξ : ℝ) (η : Fin (d + 2) → ℝ) :
    duffyStep ξ η 2 = ξ * η 1 := rfl

/-- Joint continuity of `duffyStep` on `ℝ × (Fin d → ℝ)`. -/
theorem continuous_duffyStep (d : ℕ) :
    Continuous (fun p : ℝ × (Fin d → ℝ) ↦ duffyStep p.1 p.2) := by
  refine continuous_pi (Fin.cases ?_ fun j ↦ ?_)
  · simpa only [duffyStep_zero] using (continuous_fst : Continuous fun p : ℝ × (Fin d → ℝ) ↦ p.1)
  · exact continuous_fst.mul ((continuous_apply j).comp
      (continuous_snd : Continuous fun p : ℝ × (Fin d → ℝ) ↦ p.2))

/-- `duffyStep` maps `[0, 1] × orderedUnitSimplex d` into `orderedUnitSimplex (d + 1)`. -/
theorem duffyStep_mem_orderedUnitSimplex {d : ℕ} {ξ : ℝ} {η : Fin d → ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ orderedUnitSimplex d) :
    duffyStep ξ η ∈ orderedUnitSimplex (d + 1) := by
  refine ⟨Fin.cases hξ fun k ↦ ⟨mul_nonneg hξ.1 (hη.1 k).1,
    (mul_le_mul hξ.2 (hη.1 k).2 (hη.1 k).1 zero_le_one).trans_eq (one_mul 1)⟩,
    fun i j hij ↦ ?_⟩
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact le_rfl
    | succ k => simpa only [duffyStep_zero, duffyStep_succ] using
        mul_le_of_le_one_right hξ.1 (hη.1 k).2
  | succ k =>
    induction j using Fin.cases with
    | zero => exact False.elim (Nat.not_succ_le_zero k hij)
    | succ l =>
      simpa only [duffyStep_succ] using
        mul_le_mul_of_nonneg_left (hη.2 k l (Fin.succ_le_succ_iff.mp hij)) hξ.1

/-- `duffyStep` maps `(0, 1) × orderedUnitSimplexInterior d` into
`orderedUnitSimplexInterior (d + 1)`. -/
theorem duffyStep_mem_orderedUnitSimplexInterior {d : ℕ} {ξ : ℝ} {η : Fin d → ℝ}
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ orderedUnitSimplexInterior d) :
    duffyStep ξ η ∈ orderedUnitSimplexInterior (d + 1) := by
  refine ⟨Fin.cases hξ fun k ↦ ⟨mul_pos hξ.1 (hη.1 k).1,
    (mul_lt_of_lt_one_right hξ.1 (hη.1 k).2).trans hξ.2⟩, fun i j hij ↦ ?_⟩
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact False.elim (lt_irrefl _ hij)
    | succ k => simpa only [duffyStep_zero, duffyStep_succ] using
        mul_lt_of_lt_one_right hξ.1 (hη.1 k).2
  | succ k =>
    induction j using Fin.cases with
    | zero => exact False.elim (Nat.not_succ_le_zero k hij.le)
    | succ l =>
      simpa only [duffyStep_succ] using
        mul_lt_mul_of_pos_left (hη.2 k l (Fin.succ_lt_succ_iff.mp hij)) hξ.1

private lemma mem_orderedUnitSimplex_finCons_iff {d : ℕ} {ξ : ℝ} (hξ : ξ ∈ Set.Ioc (0 : ℝ) 1)
    {y : Fin d → ℝ} :
    Fin.cons ξ y ∈ orderedUnitSimplex (d + 1) ↔ y ∈ ξ • orderedUnitSimplex d := by
  constructor
  · intro h
    refine ⟨ξ⁻¹ • y, ⟨fun i ↦ ⟨mul_nonneg (inv_nonneg.mpr hξ.1.le) (h.1 i.succ).1, ?_⟩,
      fun i j hij ↦ mul_le_mul_of_nonneg_left
        (by simpa using h.2 i.succ j.succ (Fin.succ_le_succ_iff.mpr hij))
        (inv_nonneg.mpr hξ.1.le)⟩, ?_⟩
    · have hle : y i ≤ ξ := by simpa using h.2 0 i.succ (Fin.zero_le _)
      exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hξ.1.le)).trans_eq
        (inv_mul_cancel₀ hξ.1.ne')
    · ext i; simp [smul_eq_mul, mul_inv_cancel_left₀ hξ.1.ne']
  · rintro ⟨η, hη, rfl⟩
    exact duffyStep_mem_orderedUnitSimplex ⟨hξ.1.le, hξ.2⟩ hη

/-- Base-dimension (`d = 0`) integral over `orderedUnitSimplex 0`. -/
theorem integral_orderedUnitSimplex_zero (φ : (Fin 0 → ℝ) → ℝ) :
    ∫ η in orderedUnitSimplex 0, φ η = φ Fin.elim0 := by
  rw [orderedUnitSimplex_zero, Measure.restrict_univ]
  have hsub : φ = fun _ ↦ φ Fin.elim0 := by ext η; congr 1; exact Subsingleton.elim _ _
  rw [hsub, integral_const, measureReal_def, MeasureTheory.volume_pi, Measure.pi_empty_univ]
  simp

/-- **Exact recursive Duffy integral identity**: for every `IntegrableOn` function `φ` on
`orderedUnitSimplex (d + 1)`,
`∫ x in orderedUnitSimplex (d + 1), φ x =`
`∫ ξ in (0 : ℝ)..1, ξ ^ d * ∫ η in orderedUnitSimplex d, φ (duffyStep ξ η)`. -/
theorem integral_orderedUnitSimplex_succ {d : ℕ} {φ : (Fin (d + 1) → ℝ) → ℝ}
    (hφ : IntegrableOn φ (orderedUnitSimplex (d + 1))) :
    ∫ x in orderedUnitSimplex (d + 1), φ x =
      ∫ ξ in (0 : ℝ)..1, ξ ^ d * ∫ η in orderedUnitSimplex d, φ (duffyStep ξ η) := by
  -- Step 1: Split `Fin (d + 1) → ℝ` as `ℝ × (Fin d → ℝ)` via `piFinSuccAbove` and apply Fubini.
  let e : ℝ × (Fin d → ℝ) ≃ᵐ (Fin (d + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm
  have he_apply : ∀ ξ : ℝ, ∀ y : Fin d → ℝ, e (ξ, y) = Fin.cons ξ y := fun ξ y ↦ by
    ext i; induction i using Fin.cases <;> simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm
  let S : Set (ℝ × (Fin d → ℝ)) := e ⁻¹' orderedUnitSimplex (d + 1)
  have hS_meas : MeasurableSet S :=
    (measurableSet_orderedUnitSimplex (d + 1)).preimage e.measurable
  have hφS : IntegrableOn (fun p ↦ φ (e p)) S (volume.prod volume) :=
    (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hφ
  have h_pull : ∫ x in orderedUnitSimplex (d + 1), φ x =
      ∫ p in S, φ (e p) ∂(volume.prod volume) :=
    (hmp.setIntegral_preimage_emb e.measurableEmbedding φ (orderedUnitSimplex (d + 1))).symm
  have hint : Integrable (S.indicator (fun p ↦ φ (e p))) (volume.prod volume) :=
    hφS.integrable_indicator hS_meas
  rw [h_pull, ← integral_indicator hS_meas, integral_prod _ hint]
  -- Step 2: Evaluate each a.e. `ξ`-fiber on `ξ ∈ (0, 1]` by scaling `ξ • T_d`.
  have hslice_ae : ∀ᵐ ξ ∂(volume : Measure ℝ),
      (∫ y, S.indicator (fun p ↦ φ (e p)) (ξ, y)) =
        (Set.Ioc (0 : ℝ) 1).indicator
          (fun ξ ↦ ξ ^ d * ∫ η in orderedUnitSimplex d, φ (duffyStep ξ η)) ξ := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with ξ hξ0
    by_cases hξ : ξ ∈ Set.Ioc (0 : ℝ) 1
    · have hset : (fun y ↦ S.indicator (fun p ↦ φ (e p)) (ξ, y)) =
          (ξ • orderedUnitSimplex d).indicator (fun y ↦ φ (Fin.cons ξ y)) := by
        ext y
        have hmem : (ξ, y) ∈ S ↔ y ∈ ξ • orderedUnitSimplex d := by
          change e (ξ, y) ∈ orderedUnitSimplex (d + 1) ↔ _
          rw [he_apply ξ y, mem_orderedUnitSimplex_finCons_iff hξ]
        by_cases hy : y ∈ ξ • orderedUnitSimplex d
        · simp [hy, hmem.mpr hy, he_apply]
        · simp [hy, mt hmem.mp hy]
      have hm_smul : MeasurableSet (ξ • orderedUnitSimplex d) := by
        have hpre : (fun y : Fin d → ℝ ↦ ξ⁻¹ • y) ⁻¹' orderedUnitSimplex d =
            ξ • orderedUnitSimplex d := by
          ext y; simp [Set.mem_smul_set_iff_inv_smul_mem₀ hξ0]
        rw [← hpre]; exact (measurableSet_orderedUnitSimplex d).preimage (measurable_const_smul ξ⁻¹)
      have hscale := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Fin d → ℝ))
        (fun y ↦ φ (Fin.cons ξ y)) (orderedUnitSimplex d) hξ.1
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul] at hscale
      have hscale' : ∫ y in ξ • orderedUnitSimplex d, φ (Fin.cons ξ y) =
          ξ ^ d * ∫ η in orderedUnitSimplex d, φ (duffyStep ξ η) := by
        calc ∫ y in ξ • orderedUnitSimplex d, φ (Fin.cons ξ y)
            = ξ ^ d * ((ξ ^ d)⁻¹ * ∫ y in ξ • orderedUnitSimplex d, φ (Fin.cons ξ y)) := by
              rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hξ0), one_mul]
          _ = ξ ^ d * ∫ η in orderedUnitSimplex d, φ (duffyStep ξ η) := by rw [← hscale]; rfl
      rw [hset, integral_indicator hm_smul, Set.indicator_of_mem hξ, hscale']
    · have hξ_not_Icc : ¬(0 ≤ ξ ∧ ξ ≤ 1) := fun ⟨h0, h1⟩ ↦
        hξ ⟨lt_of_le_of_ne h0 (Ne.symm hξ0), h1⟩
      have hzero : ∀ y : Fin d → ℝ, S.indicator (fun p ↦ φ (e p)) (ξ, y) = 0 := fun y ↦ by
        have hnotS : (ξ, y) ∉ S := fun hm ↦ by
          change e (ξ, y) ∈ orderedUnitSimplex (d + 1) at hm
          rw [he_apply ξ y] at hm
          exact hξ_not_Icc (by simpa using hm.1 0)
        simp [hnotS]
      simp_rw [hzero]; rw [integral_zero, Set.indicator_of_notMem hξ]
  -- Step 3: Rewrite the `(0, 1]` indicator integral as an interval integral on `[0, 1]`.
  rw [integral_congr_ae hslice_ae, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

/-- Continuity version of `integral_orderedUnitSimplex_succ`: holds for any `φ` that is
`ContinuousOn` on `orderedUnitSimplex (d + 1)`. -/
theorem integral_orderedUnitSimplex_succ_of_continuousOn {d : ℕ} {φ : (Fin (d + 1) → ℝ) → ℝ}
    (hφ : ContinuousOn φ (orderedUnitSimplex (d + 1))) :
    ∫ x in orderedUnitSimplex (d + 1), φ x =
      ∫ ξ in (0 : ℝ)..1, ξ ^ d * ∫ η in orderedUnitSimplex d, φ (duffyStep ξ η) :=
  integral_orderedUnitSimplex_succ (hφ.integrableOn_compact (isCompact_orderedUnitSimplex (d + 1)))

/-- Exact Lebesgue real volume of `orderedUnitSimplex d`:
`volume.real (orderedUnitSimplex d) = 1 / d!`. -/
theorem volume_real_orderedUnitSimplex (d : ℕ) :
    volume.real (orderedUnitSimplex d) = 1 / (d.factorial : ℝ) := by
  induction d with
  | zero =>
    rw [orderedUnitSimplex_zero, measureReal_def, MeasureTheory.volume_pi, Measure.pi_empty_univ]
    simp
  | succ d hd =>
    have hconst : ∫ _ in orderedUnitSimplex (d + 1), (1 : ℝ) =
        volume.real (orderedUnitSimplex (d + 1)) := by simp
    have hint : IntegrableOn (fun _ : Fin (d + 1) → ℝ ↦ (1 : ℝ)) (orderedUnitSimplex (d + 1)) :=
      (continuousOn_const : ContinuousOn _ (orderedUnitSimplex (d + 1))).integrableOn_compact
        (isCompact_orderedUnitSimplex (d + 1))
    have hrec := integral_orderedUnitSimplex_succ hint
    have hinner : ∫ _ in orderedUnitSimplex d, (1 : ℝ) = volume.real (orderedUnitSimplex d) := by
      simp
    rw [hconst, hinner, hd] at hrec
    rw [hrec, intervalIntegral.integral_mul_const, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero d), sub_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp

/-- Exact Lebesgue volume of `orderedUnitSimplex d`:
`volume (orderedUnitSimplex d) = ENNReal.ofReal (1 / d!)`. -/
theorem volume_orderedUnitSimplex (d : ℕ) :
    volume (orderedUnitSimplex d) = ENNReal.ofReal (1 / (d.factorial : ℝ)) := by
  have hfin : volume (orderedUnitSimplex d) ≠ ⊤ :=
    (isCompact_orderedUnitSimplex d).measure_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def, volume_real_orderedUnitSimplex]

/-! ### Left-Weighted `[0, 1]` Gauss–Jacobi Quadrature for `ξ ^ d` -/

/-- The `i`-th node of the `m`-point Gauss–Jacobi quadrature on `[0, 1]` with weight `ξ ^ d`,
reflected from `unitJacobiNode d m i` by `ξ = 1 - s`. -/
@[expose]
noncomputable def leftJacobiNode (d m : ℕ) (i : Fin m) : ℝ :=
  1 - unitJacobiNode d m i

/-- Definitional unfolding of `leftJacobiNode`. -/
theorem leftJacobiNode_def (d m : ℕ) (i : Fin m) :
    leftJacobiNode d m i = 1 - unitJacobiNode d m i := rfl

/-- The `i`-th weight of the `m`-point Gauss–Jacobi quadrature on `[0, 1]` with weight `ξ ^ d`. -/
@[expose]
noncomputable def leftJacobiWeight (d m : ℕ) (i : Fin m) : ℝ :=
  unitJacobiWeight d m i

/-- Definitional unfolding of `leftJacobiWeight`. -/
theorem leftJacobiWeight_def (d m : ℕ) (i : Fin m) :
    leftJacobiWeight d m i = unitJacobiWeight d m i := rfl

/-- Every left-weighted Jacobi node lies in the open unit interval `(0, 1)`. -/
theorem leftJacobiNode_mem_Ioo (d m : ℕ) (i : Fin m) :
    leftJacobiNode d m i ∈ Set.Ioo (0 : ℝ) 1 := by
  have h := unitJacobiNode_mem_Ioo d m i
  rw [leftJacobiNode_def]
  exact ⟨sub_pos.mpr h.2, by linarith [h.1]⟩

/-- Strict positivity of every left-weighted Jacobi quadrature weight. -/
theorem leftJacobiWeight_pos (d m : ℕ) (i : Fin m) : 0 < leftJacobiWeight d m i := by
  rw [leftJacobiWeight_def]; exact unitJacobiWeight_pos d m i

/-- The left-weighted Jacobi nodes `leftJacobiNode d m` are strictly decreasing. -/
theorem strictAnti_leftJacobiNode (d m : ℕ) : StrictAnti (leftJacobiNode d m) := fun _ _ hij ↦ by
  rw [leftJacobiNode_def, leftJacobiNode_def]
  exact sub_lt_sub_left (strictMono_unitJacobiNode d m hij) 1

/-- The left-weighted Jacobi nodes `leftJacobiNode d m` are pairwise distinct. -/
theorem injective_leftJacobiNode (d m : ℕ) : Function.Injective (leftJacobiNode d m) :=
  (strictAnti_leftJacobiNode d m).injective

/-- The `m` left-weighted Jacobi weights for `ξ ^ d` sum to `1 / (d + 1)` whenever `0 < m`. -/
theorem sum_leftJacobiWeight (d : ℕ) {m : ℕ} (hm : 0 < m) :
    ∑ i : Fin m, leftJacobiWeight d m i = 1 / ((d : ℝ) + 1) := by
  simp only [leftJacobiWeight_def]; exact sum_unitJacobiWeight d hm

/-- The unique `1`-point left-weighted Jacobi node for `ξ ^ d` is `(d + 1) / (d + 2)`. -/
theorem leftJacobiNode_one (d : ℕ) :
    leftJacobiNode d 1 0 = ((d : ℝ) + 1) / ((d : ℝ) + 2) := by
  rw [leftJacobiNode_def, unitJacobiNode_one]
  field_simp [(by positivity : (d : ℝ) + 2 ≠ 0)]; ring

/-- The unique `1`-point left-weighted Jacobi weight for `ξ ^ d` is `1 / (d + 1)`. -/
theorem leftJacobiWeight_one (d : ℕ) :
    leftJacobiWeight d 1 0 = 1 / ((d : ℝ) + 1) := by
  rw [leftJacobiWeight_def, unitJacobiWeight_one]

/-- **Left-weighted unit-interval Gauss–Jacobi exactness**: for every `d m : ℕ` and every
polynomial `p : ℝ[X]` with `p.natDegree < 2 * m`, the `ξ ^ d`-weighted integral of `p` on
`[0, 1]` equals the `m`-point `leftJacobiNode` / `leftJacobiWeight` quadrature sum. -/
theorem integral_pow_mul_eq_sum_leftJacobi {d m : ℕ} {p : ℝ[X]} (hp : p.natDegree < 2 * m) :
    ∫ ξ in (0 : ℝ)..1, ξ ^ d * p.eval ξ =
      ∑ i : Fin m, leftJacobiWeight d m i * p.eval (leftJacobiNode d m i) := by
  let q : ℝ[X] := p.comp (1 - Polynomial.X)
  have hq_eval : ∀ s : ℝ, q.eval s = p.eval (1 - s) := fun s ↦ by simp [q]
  have h1X_deg : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hq_deg : q.natDegree < 2 * m :=
    (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left p.natDegree h1X_deg)).trans_lt
      (by simpa using hp)
  have hunit := integral_one_sub_pow_mul_eq_sum_unitJacobi (k := d) (m := m) (p := q) hq_deg
  have hcomp := intervalIntegral.integral_comp_sub_left (fun ξ : ℝ ↦ ξ ^ d * p.eval ξ) (1 : ℝ)
    (a := (0 : ℝ)) (b := 1)
  norm_num at hcomp
  have href : ∫ s in (0 : ℝ)..1, (1 - s) ^ d * q.eval s =
      ∫ ξ in (0 : ℝ)..1, ξ ^ d * p.eval ξ := by
    simp_rw [hq_eval]; exact hcomp
  rw [← href, hunit]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hq_eval, ← leftJacobiNode_def, ← leftJacobiWeight_def]

/-! ### Multivariate Polynomial Pullback and Recursive Duffy–Jacobi Cubature -/

/-- For fixed `η : Fin d → ℝ`, the univariate polynomial in `ξ` obtained by pulling back
`P : MvPolynomial (Fin (d + 1)) ℝ` along `ξ ↦ duffyStep ξ η`. -/
@[expose]
def duffyLeftPoly {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℝ) (η : Fin d → ℝ) : ℝ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C
    (Fin.cons Polynomial.X (fun i ↦ Polynomial.C (η i) * Polynomial.X)) P

/-- Evaluation of `duffyLeftPoly P η` at `ξ` recovers `MvPolynomial.eval (duffyStep ξ η) P`. -/
@[simp]
theorem duffyLeftPoly_eval {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℝ) (η : Fin d → ℝ) (ξ : ℝ) :
    (duffyLeftPoly P η).eval ξ = MvPolynomial.eval (duffyStep ξ η) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [duffyLeftPoly]
  | add p q hp hq =>
    rw [duffyLeftPoly] at hp hq ⊢; rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p j hp =>
    rw [duffyLeftPoly, map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, map_mul,
      MvPolynomial.eval_X, ← duffyLeftPoly, hp]
    induction j using Fin.cases with
    | zero => simp
    | succ i =>
      simp only [Fin.cons_succ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        duffyStep_succ]
      ring

/-- Degree bound for the univariate Duffy pullback:
`(duffyLeftPoly P η).natDegree ≤ P.totalDegree`. -/
theorem natDegree_duffyLeftPoly_le {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℝ) (η : Fin d → ℝ) :
    (duffyLeftPoly P η).natDegree ≤ P.totalDegree := by
  let f : Fin (d + 1) → ℝ[X] := Fin.cons Polynomial.X (fun i ↦ Polynomial.C (η i) * Polynomial.X)
  have hf_deg : ∀ j : Fin (d + 1), (f j).natDegree ≤ 1 := fun j ↦ by
    induction j using Fin.cases with
    | zero => simp [f]
    | succ i =>
      simpa [f] using (Polynomial.natDegree_C_mul_le (η i) Polynomial.X).trans (by simp)
  have hsum : duffyLeftPoly P η = ∑ s ∈ P.support,
      Polynomial.C (P.coeff s) * ∏ j : Fin (d + 1), f j ^ s j := by
    conv_lhs => rw [P.as_sum, duffyLeftPoly, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C,
      Finsupp.prod_fintype _ _ (fun _ ↦ by simp), map_prod]
    simp_rw [map_pow, MvPolynomial.eval₂Hom_X']; rfl
  rw [hsum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
  refine (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
    (by rw [Polynomial.natDegree_C]) (Polynomial.natDegree_prod_le _ _))).trans ?_
  rw [zero_add]
  refine (Finset.sum_le_sum fun j _ ↦ Polynomial.natDegree_pow_le.trans
    (by simpa using Nat.mul_le_mul_left (s j) (hf_deg j))).trans ?_
  have hle := MvPolynomial.le_totalDegree hs
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle

/-- For fixed `ξ : ℝ`, the `d`-variate polynomial in `η` obtained by pulling back
`P : MvPolynomial (Fin (d + 1)) ℝ` along `η ↦ duffyStep ξ η`. -/
@[expose]
def duffyRightPoly {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℝ) (ξ : ℝ) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Fin.cons (MvPolynomial.C ξ) (fun i ↦ MvPolynomial.C ξ * MvPolynomial.X i)) P

/-- Evaluation of `duffyRightPoly P ξ` at `η` recovers `MvPolynomial.eval (duffyStep ξ η) P`. -/
@[simp]
theorem duffyRightPoly_eval {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℝ) (ξ : ℝ) (η : Fin d → ℝ) :
    MvPolynomial.eval η (duffyRightPoly P ξ) = MvPolynomial.eval (duffyStep ξ η) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [duffyRightPoly]
  | add p q hp hq =>
    rw [duffyRightPoly] at hp hq ⊢; rw [map_add, MvPolynomial.eval_add, hp, hq, map_add]
  | mul_X p j hp =>
    rw [duffyRightPoly, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_mul, map_mul,
      MvPolynomial.eval_X, ← duffyRightPoly, hp]
    induction j using Fin.cases <;> simp

/-- Total-degree bound for the `d`-variate Duffy pullback:
`(duffyRightPoly P ξ).totalDegree ≤ P.totalDegree`. -/
theorem totalDegree_duffyRightPoly_le {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℝ) (ξ : ℝ) :
    (duffyRightPoly P ξ).totalDegree ≤ P.totalDegree := by
  let g : Fin (d + 1) → MvPolynomial (Fin d) ℝ :=
    Fin.cons (MvPolynomial.C ξ) (fun i ↦ MvPolynomial.C ξ * MvPolynomial.X i)
  have hg_deg : ∀ j : Fin (d + 1), (g j).totalDegree ≤ 1 := fun j ↦ by
    induction j using Fin.cases with
    | zero => simp [g]
    | succ i =>
      simpa [g] using (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hsum : duffyRightPoly P ξ = ∑ s ∈ P.support,
      MvPolynomial.C (P.coeff s) * ∏ j : Fin (d + 1), g j ^ s j := by
    conv_lhs => rw [P.as_sum, duffyRightPoly, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C,
      Finsupp.prod_fintype _ _ (fun _ ↦ by simp), map_prod]
    simp_rw [map_pow, MvPolynomial.eval₂Hom_X']; rfl
  rw [hsum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
  refine ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
    (by rw [MvPolynomial.totalDegree_C]) (MvPolynomial.totalDegree_finsetProd _ _))).trans ?_
  rw [zero_add]
  refine (Finset.sum_le_sum fun j _ ↦ (MvPolynomial.totalDegree_pow _ _).trans
    (by simpa using Nat.mul_le_mul_left (s j) (hg_deg j))).trans ?_
  have hle := MvPolynomial.le_totalDegree hs
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle

/-- `duffyRightPoly P ξ` lies in `MvPolynomial.restrictTotalDegree (Fin d) ℝ p` whenever
`P ∈ MvPolynomial.restrictTotalDegree (Fin (d + 1)) ℝ p`. -/
theorem duffyRightPoly_mem_restrictTotalDegree {d p : ℕ} {P : MvPolynomial (Fin (d + 1)) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin (d + 1)) ℝ p) (ξ : ℝ) :
    duffyRightPoly P ξ ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p := by
  rw [MvPolynomial.mem_restrictTotalDegree] at hP ⊢
  exact (totalDegree_duffyRightPoly_le P ξ).trans hP

/-- **Recursive Duffy–Jacobi simplex cubature exactness**: combining a 1D quadrature rule `(x, w)`
exact for univariate polynomials of degree `≤ p` with respect to `ξ ^ d` on `[0, 1]` and a
`d`-dimensional cubature rule `(y, v)` exact on `restrictTotalDegree (Fin d) ℝ p` over
`orderedUnitSimplex d` yields a `(d + 1)`-dimensional product rule
`(duffyStep (x k) (y l), w k * v l)` exact on `restrictTotalDegree (Fin (d + 1)) ℝ p` over
`orderedUnitSimplex (d + 1)`. -/
theorem duffySimplex_exact {d p : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : ι → ℝ} {w : ι → ℝ} {y : κ → Fin d → ℝ} {v : κ → ℝ}
    (hx_exact : ∀ q : ℝ[X], q.natDegree ≤ p →
      ∫ ξ in (0 : ℝ)..1, ξ ^ d * q.eval ξ = ∑ k : ι, w k * q.eval (x k))
    (hy_exact : ∀ Q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p,
      ∫ η in orderedUnitSimplex d, MvPolynomial.eval η Q =
        ∑ l : κ, v l * MvPolynomial.eval (y l) Q)
    {P : MvPolynomial (Fin (d + 1)) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin (d + 1)) ℝ p) :
    ∫ z in orderedUnitSimplex (d + 1), MvPolynomial.eval z P =
      ∑ kl : ι × κ,
        (w kl.1 * v kl.2) * MvPolynomial.eval (duffyStep (x kl.1) (y kl.2)) P := by
  -- Step 1: Apply the recursive Duffy integral pullback and the inner `d`-dimensional rule.
  have hP_deg : P.totalDegree ≤ p := (MvPolynomial.mem_restrictTotalDegree (Fin (d + 1)) p P).mp hP
  have hcont : Continuous fun z : Fin (d + 1) → ℝ ↦ MvPolynomial.eval z P :=
    MvPolynomial.continuous_eval P
  have hrec := integral_orderedUnitSimplex_succ_of_continuousOn hcont.continuousOn
  have hinner : ∀ ξ : ℝ, ∫ η in orderedUnitSimplex d, MvPolynomial.eval (duffyStep ξ η) P =
      ∑ l : κ, v l * MvPolynomial.eval (duffyStep ξ (y l)) P := fun ξ ↦ by
    have hQ := hy_exact (duffyRightPoly P ξ) (duffyRightPoly_mem_restrictTotalDegree hP ξ)
    simpa only [duffyRightPoly_eval] using hQ
  simp_rw [hinner, Finset.mul_sum] at hrec
  -- Step 2: Commute the outer `[0, 1]` integral past the finite sum over `κ` and apply `hx_exact`.
  have hcont_term : ∀ l ∈ (Finset.univ : Finset κ),
      IntervalIntegrable
        (fun ξ ↦ ξ ^ d * (v l * MvPolynomial.eval (duffyStep ξ (y l)) P)) volume 0 1 :=
    fun l _ ↦ ((continuous_pow d).mul (continuous_const.mul
      (hcont.comp ((continuous_duffyStep d).comp
        (continuous_id.prodMk continuous_const))))).intervalIntegrable 0 1
  rw [hrec, intervalIntegral.integral_finsetSum hcont_term]
  have hterm_eq : ∀ l : κ,
      (∫ ξ in (0 : ℝ)..1, ξ ^ d * (v l * MvPolynomial.eval (duffyStep ξ (y l)) P)) =
        v l * ∑ k : ι, w k * MvPolynomial.eval (duffyStep (x k) (y l)) P := fun l ↦ by
    have hcomm : (fun ξ : ℝ ↦ ξ ^ d * (v l * MvPolynomial.eval (duffyStep ξ (y l)) P)) =
        fun ξ ↦ v l * (ξ ^ d * (duffyLeftPoly P (y l)).eval ξ) := by
      ext ξ; simp [duffyLeftPoly_eval]; ring
    rw [hcomm, intervalIntegral.integral_const_mul,
      hx_exact (duffyLeftPoly P (y l)) ((natDegree_duffyLeftPoly_le P (y l)).trans hP_deg)]
    refine congrArg (v l * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [duffyLeftPoly_eval]
  -- Step 3: Reassemble the double sum into the product sum over `ι × κ`.
  simp_rw [hterm_eq, Finset.mul_sum, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Closed-simplex/nonnegative-weight preservation for `duffySimplex_exact`. -/
theorem duffySimplex_closed_exact {d p : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : ι → ℝ} {w : ι → ℝ} {y : κ → Fin d → ℝ} {v : κ → ℝ}
    (hx_mem : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) (hw_nonneg : ∀ k, 0 ≤ w k)
    (hy_mem : ∀ l, y l ∈ orderedUnitSimplex d) (hv_nonneg : ∀ l, 0 ≤ v l)
    (hx_exact : ∀ q : ℝ[X], q.natDegree ≤ p →
      ∫ ξ in (0 : ℝ)..1, ξ ^ d * q.eval ξ = ∑ k : ι, w k * q.eval (x k))
    (hy_exact : ∀ Q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p,
      ∫ η in orderedUnitSimplex d, MvPolynomial.eval η Q =
        ∑ l : κ, v l * MvPolynomial.eval (y l) Q) :
    (∀ kl : ι × κ, duffyStep (x kl.1) (y kl.2) ∈ orderedUnitSimplex (d + 1)) ∧
      (∀ kl : ι × κ, 0 ≤ w kl.1 * v kl.2) ∧
      ∀ P ∈ MvPolynomial.restrictTotalDegree (Fin (d + 1)) ℝ p,
        ∫ z in orderedUnitSimplex (d + 1), MvPolynomial.eval z P =
          ∑ kl : ι × κ,
            (w kl.1 * v kl.2) * MvPolynomial.eval (duffyStep (x kl.1) (y kl.2)) P :=
  ⟨fun kl ↦ duffyStep_mem_orderedUnitSimplex (hx_mem kl.1) (hy_mem kl.2),
    fun kl ↦ mul_nonneg (hw_nonneg kl.1) (hv_nonneg kl.2),
    fun _ hP ↦ duffySimplex_exact hx_exact hy_exact hP⟩

/-- Strict-interior/positive-weight preservation for `duffySimplex_exact`. -/
theorem duffySimplex_interior_exact {d p : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : ι → ℝ} {w : ι → ℝ} {y : κ → Fin d → ℝ} {v : κ → ℝ}
    (hx_mem : ∀ k, x k ∈ Set.Ioo (0 : ℝ) 1) (hw_pos : ∀ k, 0 < w k)
    (hy_mem : ∀ l, y l ∈ orderedUnitSimplexInterior d) (hv_pos : ∀ l, 0 < v l)
    (hx_exact : ∀ q : ℝ[X], q.natDegree ≤ p →
      ∫ ξ in (0 : ℝ)..1, ξ ^ d * q.eval ξ = ∑ k : ι, w k * q.eval (x k))
    (hy_exact : ∀ Q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p,
      ∫ η in orderedUnitSimplex d, MvPolynomial.eval η Q =
        ∑ l : κ, v l * MvPolynomial.eval (y l) Q) :
    (∀ kl : ι × κ, duffyStep (x kl.1) (y kl.2) ∈ orderedUnitSimplexInterior (d + 1)) ∧
      (∀ kl : ι × κ, 0 < w kl.1 * v kl.2) ∧
      ∀ P ∈ MvPolynomial.restrictTotalDegree (Fin (d + 1)) ℝ p,
        ∫ z in orderedUnitSimplex (d + 1), MvPolynomial.eval z P =
          ∑ kl : ι × κ,
            (w kl.1 * v kl.2) * MvPolynomial.eval (duffyStep (x kl.1) (y kl.2)) P :=
  ⟨fun kl ↦ duffyStep_mem_orderedUnitSimplexInterior (hx_mem kl.1) (hy_mem kl.2),
    fun kl ↦ mul_pos (hw_pos kl.1) (hv_pos kl.2),
    fun _ hP ↦ duffySimplex_exact hx_exact hy_exact hP⟩

/-- Concrete recursive `m ^ d`-point Duffy–Jacobi cubature node on `orderedUnitSimplex d`. -/
@[expose]
noncomputable def duffyStdSimplexNode : (d m : ℕ) → (Fin d → Fin m) → Fin d → ℝ
  | 0, _, _ => fun i ↦ Fin.elim0 i
  | d + 1, m, idx =>
      duffyStep (leftJacobiNode d m (idx 0)) (duffyStdSimplexNode d m (Fin.tail idx))

/-- Concrete recursive `m ^ d`-point Duffy–Jacobi cubature weight on `orderedUnitSimplex d`. -/
@[expose]
noncomputable def duffyStdSimplexWeight : (d m : ℕ) → (Fin d → Fin m) → ℝ
  | 0, _, _ => 1
  | d + 1, m, idx =>
      leftJacobiWeight d m (idx 0) * duffyStdSimplexWeight d m (Fin.tail idx)

/-- Recursive evaluation equation for `duffyStdSimplexNode` on `Fin.cons k idx`. -/
@[simp]
theorem duffyStdSimplexNode_succ_cons (d m : ℕ) (k : Fin m) (idx : Fin d → Fin m) :
    duffyStdSimplexNode (d + 1) m (Fin.cons k idx) =
      duffyStep (leftJacobiNode d m k) (duffyStdSimplexNode d m idx) := by
  simp [duffyStdSimplexNode]

/-- Recursive evaluation equation for `duffyStdSimplexWeight` on `Fin.cons k idx`. -/
@[simp]
theorem duffyStdSimplexWeight_succ_cons (d m : ℕ) (k : Fin m) (idx : Fin d → Fin m) :
    duffyStdSimplexWeight (d + 1) m (Fin.cons k idx) =
      leftJacobiWeight d m k * duffyStdSimplexWeight d m idx := by
  simp [duffyStdSimplexWeight]

/-- Every node `duffyStdSimplexNode d m idx` lies in `orderedUnitSimplexInterior d`. -/
theorem duffyStdSimplexNode_mem_interior (d m : ℕ) (idx : Fin d → Fin m) :
    duffyStdSimplexNode d m idx ∈ orderedUnitSimplexInterior d := by
  induction d with
  | zero => simp [duffyStdSimplexNode]
  | succ d hd =>
    exact duffyStep_mem_orderedUnitSimplexInterior (leftJacobiNode_mem_Ioo d m (idx 0))
      (hd (Fin.tail idx))

/-- Every node `duffyStdSimplexNode d m idx` lies in `orderedUnitSimplex d`. -/
theorem duffyStdSimplexNode_mem (d m : ℕ) (idx : Fin d → Fin m) :
    duffyStdSimplexNode d m idx ∈ orderedUnitSimplex d :=
  orderedUnitSimplexInterior_subset d (duffyStdSimplexNode_mem_interior d m idx)

/-- Strict positivity of every recursive Duffy–Jacobi simplex cubature weight. -/
theorem duffyStdSimplexWeight_pos (d m : ℕ) (idx : Fin d → Fin m) :
    0 < duffyStdSimplexWeight d m idx := by
  induction d with
  | zero => simp [duffyStdSimplexWeight]
  | succ d hd => exact mul_pos (leftJacobiWeight_pos d m (idx 0)) (hd (Fin.tail idx))

/-- Pairwise distinctness of the `m ^ d` recursive Duffy–Jacobi cubature nodes. -/
theorem duffyStdSimplexNode_injective (d m : ℕ) :
    Function.Injective (duffyStdSimplexNode d m) := by
  induction d with
  | zero => intro idx₁ idx₂ _; exact Subsingleton.elim idx₁ idx₂
  | succ d hd =>
    intro idx₁ idx₂ h
    have hk : idx₁ 0 = idx₂ 0 := injective_leftJacobiNode d m
      (by simpa only [duffyStdSimplexNode, duffyStep_zero] using congrFun h 0)
    have hne : leftJacobiNode d m (idx₁ 0) ≠ 0 := (leftJacobiNode_mem_Ioo d m (idx₁ 0)).1.ne'
    have htail : Fin.tail idx₁ = Fin.tail idx₂ := hd (by
      ext i
      have hi := congrFun h i.succ
      simp only [duffyStdSimplexNode, duffyStep_succ] at hi
      rw [← hk] at hi
      exact mul_left_cancel₀ hne hi)
    rw [← Fin.cons_self_tail idx₁, ← Fin.cons_self_tail idx₂, hk, htail]

/-- The `m`-point-per-axis recursive Duffy–Jacobi rule on `orderedUnitSimplex d` has `m ^ d`
distinct interior nodes. -/
theorem card_image_duffyStdSimplexNode (d m : ℕ) :
    (Finset.univ.image (duffyStdSimplexNode d m)).card = m ^ d := by
  rw [Finset.card_image_of_injective _ (duffyStdSimplexNode_injective d m), Finset.card_univ]
  simp

/-- **Exactness of the recursive `m ^ d`-point Duffy–Jacobi cubature rule on `T_d`**:
for every `d m : ℕ` and every multivariate polynomial `P : MvPolynomial (Fin d) ℝ` with
`P.totalDegree < 2 * m`, `duffyStdSimplexNode d m` and `duffyStdSimplexWeight d m` integrate `P`
exactly over `orderedUnitSimplex d`. -/
theorem duffyStdSimplex_exact {d m : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P.totalDegree < 2 * m) :
    ∫ x in orderedUnitSimplex d, MvPolynomial.eval x P =
      ∑ idx : Fin d → Fin m,
        duffyStdSimplexWeight d m idx * MvPolynomial.eval (duffyStdSimplexNode d m idx) P := by
  induction d with
  | zero =>
    rw [integral_orderedUnitSimplex_zero, Fintype.sum_unique]
    have hnode : duffyStdSimplexNode 0 m default = Fin.elim0 := Subsingleton.elim _ _
    simp [duffyStdSimplexWeight, hnode]
  | succ d hd =>
    let p : ℕ := P.totalDegree
    have hP_mem : P ∈ MvPolynomial.restrictTotalDegree (Fin (d + 1)) ℝ p :=
      (MvPolynomial.mem_restrictTotalDegree (Fin (d + 1)) p P).mpr le_rfl
    have hx_exact : ∀ q : ℝ[X], q.natDegree ≤ p →
        ∫ ξ in (0 : ℝ)..1, ξ ^ d * q.eval ξ =
          ∑ k : Fin m, leftJacobiWeight d m k * q.eval (leftJacobiNode d m k) :=
      fun q hq ↦ integral_pow_mul_eq_sum_leftJacobi (hq.trans_lt hP)
    have hy_exact : ∀ Q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p,
        ∫ η in orderedUnitSimplex d, MvPolynomial.eval η Q =
          ∑ l : Fin d → Fin m,
            duffyStdSimplexWeight d m l * MvPolynomial.eval (duffyStdSimplexNode d m l) Q :=
      fun Q hQ ↦ hd (((MvPolynomial.mem_restrictTotalDegree (Fin d) p Q).mp hQ).trans_lt hP)
    rw [duffySimplex_exact hx_exact hy_exact hP_mem]
    symm
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d + 1) ↦ Fin m)).symm _ _ fun idx ↦ ?_
    rfl

/-- The `m ^ d` weights of `duffyStdSimplexWeight d m` sum to the exact volume `1 / d!` whenever
`0 < m`. -/
theorem sum_duffyStdSimplexWeight (d : ℕ) {m : ℕ} (hm : 0 < m) :
    ∑ idx : Fin d → Fin m, duffyStdSimplexWeight d m idx = 1 / (d.factorial : ℝ) := by
  have h1 := duffyStdSimplex_exact (d := d) (m := m) (P := (1 : MvPolynomial (Fin d) ℝ))
    (by simp; omega)
  have hint : ∫ x in orderedUnitSimplex d, MvPolynomial.eval x (1 : MvPolynomial (Fin d) ℝ) =
      volume.real (orderedUnitSimplex d) := by simp
  rw [hint, volume_real_orderedUnitSimplex] at h1
  simpa using h1.symm

/-! ### Non-Vacuity and Degree-Sharpness Witnesses on `T₁, T₂, T₃, T₄` -/

/-- Exact linear integral `∫_{T_1} x₀ = 1 / 2`. -/
theorem integral_orderedUnitSimplex_one_linear :
    ∫ x in orderedUnitSimplex 1, x 0 = 1 / 2 := by
  rw [integral_orderedUnitSimplex_succ_of_continuousOn
    ((continuous_apply 0).continuousOn : ContinuousOn (fun x : Fin 1 → ℝ ↦ x 0) _)]
  simp only [duffyStep_zero, integral_orderedUnitSimplex_zero, pow_zero, one_mul, integral_id]
  norm_num

/-- Exact quadratic integral `∫_{T_2} x₀ * x₁ = 1 / 8`. -/
theorem integral_orderedUnitSimplex_two_mul :
    ∫ x in orderedUnitSimplex 2, x 0 * x 1 = 1 / 8 := by
  have hcont : ContinuousOn (fun x : Fin 2 → ℝ ↦ x 0 * x 1) (orderedUnitSimplex 2) :=
    ((continuous_apply 0).mul (continuous_apply 1)).continuousOn
  rw [integral_orderedUnitSimplex_succ_of_continuousOn hcont]
  have hinner : ∀ ξ : ℝ,
      ∫ η in orderedUnitSimplex 1, duffyStep ξ η 0 * duffyStep ξ η 1 = ξ ^ 2 * (1 / 2) :=
    fun ξ ↦ by
      have hfun : (fun η : Fin 1 → ℝ ↦ duffyStep ξ η 0 * duffyStep ξ η 1) =
          fun η ↦ ξ ^ 2 * η 0 := by
        ext η; rw [duffyStep_zero, duffyStep_one]; ring
      rw [hfun, integral_const_mul, integral_orderedUnitSimplex_one_linear]
  simp_rw [hinner]
  have hpow : (fun ξ : ℝ ↦ ξ ^ 1 * (ξ ^ 2 * (1 / 2))) = fun ξ ↦ (1 / 2 : ℝ) * ξ ^ 3 := by
    ext ξ; ring
  rw [hpow, intervalIntegral.integral_const_mul, integral_pow]; norm_num

/-- Exact cubic integral `∫_{T_3} x₀ * x₁ * x₂ = 1 / 48`. -/
theorem integral_orderedUnitSimplex_three_mul :
    ∫ x in orderedUnitSimplex 3, x 0 * x 1 * x 2 = 1 / 48 := by
  have hcont : ContinuousOn (fun x : Fin 3 → ℝ ↦ x 0 * x 1 * x 2) (orderedUnitSimplex 3) :=
    (((continuous_apply 0).mul (continuous_apply 1)).mul (continuous_apply 2)).continuousOn
  rw [integral_orderedUnitSimplex_succ_of_continuousOn hcont]
  have hinner : ∀ ξ : ℝ,
      ∫ η in orderedUnitSimplex 2, duffyStep ξ η 0 * duffyStep ξ η 1 * duffyStep ξ η 2 =
        ξ ^ 3 * (1 / 8) := fun ξ ↦ by
    have hfun : (fun η : Fin 2 → ℝ ↦ duffyStep ξ η 0 * duffyStep ξ η 1 * duffyStep ξ η 2) =
        fun η ↦ ξ ^ 3 * (η 0 * η 1) := by
      ext η; rw [duffyStep_zero, duffyStep_one, duffyStep_two]; ring
    rw [hfun, integral_const_mul, integral_orderedUnitSimplex_two_mul]
  simp_rw [hinner]
  have hpow : (fun ξ : ℝ ↦ ξ ^ 2 * (ξ ^ 3 * (1 / 8))) = fun ξ ↦ (1 / 8 : ℝ) * ξ ^ 5 := by
    ext ξ; ring
  rw [hpow, intervalIntegral.integral_const_mul, integral_pow]; norm_num

/-- Exact volume witness on `T_4`: `volume.real (orderedUnitSimplex 4) = 1 / 24`. -/
theorem volume_real_orderedUnitSimplex_four :
    volume.real (orderedUnitSimplex 4) = 1 / 24 := by
  rw [volume_real_orderedUnitSimplex 4]; norm_num

/-- Non-vacuity witness on `T_2` (`m = 2`, degree `2 < 4`): the 4-point Duffy–Jacobi rule
recovers `∫_{T_2} x₀ * x₁ = 1 / 8`. -/
theorem duffyStdSimplex_two_mul_witness :
    ∑ idx : Fin 2 → Fin 2,
      duffyStdSimplexWeight 2 2 idx *
        (duffyStdSimplexNode 2 2 idx 0 * duffyStdSimplexNode 2 2 idx 1) = 1 / 8 := by
  let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 * MvPolynomial.X 1
  have hdeg : P.totalDegree < 2 * 2 := by
    have hle : P.totalDegree ≤ 2 := (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    omega
  have heval : ∀ x : Fin 2 → ℝ, MvPolynomial.eval x P = x 0 * x 1 := fun x ↦ by simp [P]
  have hquad := duffyStdSimplex_exact (d := 2) (m := 2) hdeg
  simp_rw [heval] at hquad
  rw [← hquad, integral_orderedUnitSimplex_two_mul]

/-- Closed-form `m = 1` node on `T_2`: `(2 / 3, 1 / 3)`. -/
theorem duffyStdSimplexNode_two_one :
    duffyStdSimplexNode 2 1 (fun _ ↦ 0) = ![(2 / 3 : ℝ), 1 / 3] := by
  ext i; fin_cases i
  · change leftJacobiNode 1 1 0 = 2 / 3; rw [leftJacobiNode_one]; norm_num
  · change leftJacobiNode 1 1 0 * leftJacobiNode 0 1 0 = 1 / 3
    rw [leftJacobiNode_one, leftJacobiNode_one]; norm_num

/-- Closed-form `m = 1` node on `T_4`: `(4 / 5, 3 / 5, 2 / 5, 1 / 5)`. -/
theorem duffyStdSimplexNode_four_one :
    duffyStdSimplexNode 4 1 (fun _ ↦ 0) = ![(4 / 5 : ℝ), 3 / 5, 2 / 5, 1 / 5] := by
  ext i; fin_cases i
  · change leftJacobiNode 3 1 0 = 4 / 5; rw [leftJacobiNode_one]; norm_num
  · change leftJacobiNode 3 1 0 * leftJacobiNode 2 1 0 = 3 / 5
    rw [leftJacobiNode_one, leftJacobiNode_one]; norm_num
  · change leftJacobiNode 3 1 0 * (leftJacobiNode 2 1 0 * leftJacobiNode 1 1 0) = 2 / 5
    rw [leftJacobiNode_one, leftJacobiNode_one, leftJacobiNode_one]; norm_num
  · change leftJacobiNode 3 1 0 *
        (leftJacobiNode 2 1 0 * (leftJacobiNode 1 1 0 * leftJacobiNode 0 1 0)) = 1 / 5
    rw [leftJacobiNode_one, leftJacobiNode_one, leftJacobiNode_one, leftJacobiNode_one]; norm_num

/-- Sharpness witness for `m = 1, p = 2` on `T_1`: `x₀ ^ 2` integrates to `1 / 3`, whereas the
1-point Duffy–Jacobi rule evaluates to `1 / 4 ≠ 1 / 3`. -/
theorem duffyStdSimplex_one_sharp_one :
    ∫ x in orderedUnitSimplex 1,
        MvPolynomial.eval x (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℝ) ≠
      ∑ idx : Fin 1 → Fin 1,
        duffyStdSimplexWeight 1 1 idx *
          MvPolynomial.eval (duffyStdSimplexNode 1 1 idx)
            (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℝ) := by
  have hLHS : ∫ x in orderedUnitSimplex 1,
      MvPolynomial.eval x (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℝ) = 1 / 3 := by
    have hcont : ContinuousOn (fun x : Fin 1 → ℝ ↦ x 0 ^ 2) (orderedUnitSimplex 1) :=
      ((continuous_apply 0).pow 2).continuousOn
    have hev : (fun x : Fin 1 → ℝ ↦
        MvPolynomial.eval x (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℝ)) =
        fun x ↦ x 0 ^ 2 := by ext x; simp
    rw [hev, integral_orderedUnitSimplex_succ_of_continuousOn hcont]
    simp only [duffyStep_zero, integral_orderedUnitSimplex_zero, pow_zero, one_mul, integral_pow]
    norm_num
  have hRHS : ∑ idx : Fin 1 → Fin 1,
      duffyStdSimplexWeight 1 1 idx *
        MvPolynomial.eval (duffyStdSimplexNode 1 1 idx)
          (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℝ) = 1 / 4 := by
    rw [Fintype.sum_unique]
    have hdef : (default : Fin 1 → Fin 1) = fun _ ↦ 0 := Subsingleton.elim _ _
    have hnode : duffyStdSimplexNode 1 1 (fun _ ↦ 0) 0 = 1 / 2 := by
      change leftJacobiNode 0 1 0 = 1 / 2; rw [leftJacobiNode_one]; norm_num
    have hw : duffyStdSimplexWeight 1 1 (fun _ ↦ 0) = 1 := by
      change leftJacobiWeight 0 1 0 * 1 = 1; rw [leftJacobiWeight_one]; norm_num
    simp only [hdef, MvPolynomial.eval_pow, MvPolynomial.eval_X, hw, hnode]; norm_num
  rw [hLHS, hRHS]; norm_num

/-- Non-vacuity witness on `T_3` (`m = 2`, degree `3 < 4`): the 8-point Duffy–Jacobi rule
recovers `∫_{T_3} x₀ * x₁ * x₂ = 1 / 48`. -/
theorem duffyStdSimplex_three_mul_witness :
    ∑ idx : Fin 3 → Fin 2,
      duffyStdSimplexWeight 3 2 idx *
        (duffyStdSimplexNode 3 2 idx 0 * duffyStdSimplexNode 3 2 idx 1 *
          duffyStdSimplexNode 3 2 idx 2) = 1 / 48 := by
  let P : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
  have hdeg : P.totalDegree < 2 * 2 := by
    have h1 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    have hle : P.totalDegree ≤ 3 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by simp; omega)
    omega
  have heval : ∀ x : Fin 3 → ℝ, MvPolynomial.eval x P = x 0 * x 1 * x 2 := fun x ↦ by simp [P]
  have hquad := duffyStdSimplex_exact (d := 3) (m := 2) hdeg
  simp_rw [heval] at hquad
  rw [← hquad, integral_orderedUnitSimplex_three_mul]

/-- Sharpness witness for `m = 1, p = 2` on `T_2`: `x₀ * x₁` has exact integral `1 / 8`, whereas
the 1-point Duffy–Jacobi rule evaluates to `1 / 9 ≠ 1 / 8`. -/
theorem duffyStdSimplex_two_sharp_one :
    ∫ x in orderedUnitSimplex 2,
        MvPolynomial.eval x (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ≠
      ∑ idx : Fin 2 → Fin 1,
        duffyStdSimplexWeight 2 1 idx *
          MvPolynomial.eval (duffyStdSimplexNode 2 1 idx)
            (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) := by
  have hLHS : ∫ x in orderedUnitSimplex 2,
      MvPolynomial.eval x (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
      1 / 8 := by
    simpa using integral_orderedUnitSimplex_two_mul
  have hRHS : ∑ idx : Fin 2 → Fin 1,
      duffyStdSimplexWeight 2 1 idx *
        MvPolynomial.eval (duffyStdSimplexNode 2 1 idx)
          (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) = 1 / 9 := by
    rw [Fintype.sum_unique]
    have hdef : (default : Fin 2 → Fin 1) = fun _ ↦ 0 := Subsingleton.elim _ _
    have hw : duffyStdSimplexWeight 2 1 (fun _ ↦ 0) = 1 / 2 := by
      change leftJacobiWeight 1 1 0 * (leftJacobiWeight 0 1 0 * 1) = 1 / 2
      rw [leftJacobiWeight_one, leftJacobiWeight_one]; norm_num
    simp only [hdef, MvPolynomial.eval_mul, MvPolynomial.eval_X, hw, duffyStdSimplexNode_two_one]
    norm_num
  rw [hLHS, hRHS]; norm_num

end Quadrature
