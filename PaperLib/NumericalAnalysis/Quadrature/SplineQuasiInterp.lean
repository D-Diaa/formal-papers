module

public import PaperLib.NumericalAnalysis.Approximation.BSplineRiesz.Marsden
public import PaperLib.NumericalAnalysis.Approximation.SplineProduct.Closure
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Symmetrized Banded Spline Quasi-Interpolation and Superconvergent Quadrature

Develops uniform open B-spline knot grids (`Quadrature.uniformOpenKnotVector`,
`Quadrature.uniformBreakpoint`), the domain-independent symmetrized banded nodal-to-B-spline
quasi-interpolation matrix (`Quadrature.splineQuasiInterpMatrix`) built from mirrored local
Lagrange windows and de Boor–Fix dual functionals, the nodal spline quasi-interpolant
(`Quadrature.nodalSplineQuasiInterp`) with exact degree-`p` polynomial reproduction and uniform
$C^{p+1}$ error bounds under standard Lean axioms, and the induced spline quasi-interpolation
quadrature rule (`Quadrature.splineQuasiInterpWeights`, `Quadrature.splineQuasiInterpQuad`,
`Quadrature.splineQuasiInterpUnitRule`) with reflection-symmetric weights, even-degree `p + 1`
polynomial superconvergence, $O(((b - a) / n)^{p + 2})$ error bounds, and sharp witnesses.

## Main declarations

* `Quadrature.uniformBreakpoint`, `Quadrature.uniformOpenKnotVector`,
  `Quadrature.isClampedGrid_uniformOpenKnotVector`, `Quadrature.isOpen_uniformOpenKnotVector`,
  `Quadrature.firstKnot_uniformOpenKnotVector`, `Quadrature.lastKnot_uniformOpenKnotVector`,
  `Quadrature.numBasis_uniformOpenKnotVector`, `Quadrature.expandedKnot_uniformOpenKnotVector`.
* `Quadrature.splineQuasiInterpMatrix`, `Quadrature.splineQuasiInterpMatrix_symm`,
  `Quadrature.splineQuasiInterpMatrix_eq_zero_of_bandwidth`.
* `Quadrature.nodalSplineQuasiInterpCoeff`, `Quadrature.nodalSplineQuasiInterp`,
  `Quadrature.nodalSplineQuasiInterp_mem_splineSpace`,
  `Quadrature.nodalSplineQuasiInterp_eval_poly`, `Quadrature.splineQuasiInterpErrorConst`,
  `Quadrature.abs_sub_nodalSplineQuasiInterp_le_of_contDiffOn`,
  `Quadrature.abs_sub_nodalSplineQuasiInterp_le`,
  `Quadrature.exists_abs_sub_nodalSplineQuasiInterp_le`.
* `Quadrature.splineQuasiInterpWeights`, `Quadrature.splineQuasiInterpQuad`,
  `Quadrature.splineQuasiInterpUnitRule`, `Quadrature.splineQuasiInterpQuad_eq_integral`,
  `Quadrature.splineQuasiInterpWeights_symm`,
  `Quadrature.abs_integral_sub_splineQuasiInterpQuad_le_of_contDiffOn`,
  `Quadrature.abs_integral_sub_splineQuasiInterpQuad_le`,
  `Quadrature.splineQuasiInterpQuad_eval_poly_of_even`,
  `Quadrature.abs_integral_sub_splineQuasiInterpQuad_le_of_even_of_contDiffOn`,
  `Quadrature.abs_integral_sub_splineQuasiInterpQuad_le_of_even`,
  `Quadrature.splineQuasiInterpQuad_two_two_cube`,
  `Quadrature.splineQuasiInterpQuad_two_two_fourth_pow_ne`.
-/

public section

open Finset Matrix MeasureTheory Polynomial
open scoped BigOperators Matrix Polynomial

namespace Quadrature

/-! ### 1. Uniform Breakpoints and Uniform Open Knot Vector -/

/-- Uniform breakpoint coordinate `a + (r / n) * (b - a)` on `[a, b]` (taking `a` if `n = 0`). -/
noncomputable def uniformBreakpoint (n : ℕ) (a b : ℝ) (r : Fin (n + 1)) : ℝ :=
  if n = 0 then a else a + (r.val : ℝ) / (n : ℝ) * (b - a)

theorem uniformBreakpoint_def (n : ℕ) (a b : ℝ) :
    uniformBreakpoint n a b =
      fun r ↦ if n = 0 then a else a + (r.val : ℝ) / (n : ℝ) * (b - a) := by rfl

@[simp, grind =]
theorem uniformBreakpoint_apply (n : ℕ) (a b : ℝ) (r : Fin (n + 1)) :
    uniformBreakpoint n a b r =
      if n = 0 then a else a + (r.val : ℝ) / (n : ℝ) * (b - a) := by rfl

/-- Left endpoint identity for `Quadrature.uniformBreakpoint`. -/
theorem uniformBreakpoint_zero (n : ℕ) (a b : ℝ) : uniformBreakpoint n a b 0 = a := by
  simp [uniformBreakpoint_apply]

/-- Right endpoint identity for `Quadrature.uniformBreakpoint` when `1 ≤ n`. -/
theorem uniformBreakpoint_last {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    uniformBreakpoint n a b (Fin.last n) = b := by
  have hne : n ≠ 0 := by omega
  simp only [uniformBreakpoint_apply, hne, ↓reduceIte, Fin.val_last,
    div_self (Nat.cast_ne_zero.mpr hne : (n : ℝ) ≠ 0), one_mul]; ring

/-- Uniform spacing `(b - a) / n` between consecutive breakpoints when `1 ≤ n`. -/
theorem uniformBreakpoint_sub_castSucc {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) (e : Fin n) :
    uniformBreakpoint n a b e.succ - uniformBreakpoint n a b e.castSucc = (b - a) / (n : ℝ) := by
  have hne : n ≠ 0 := by omega
  simp only [uniformBreakpoint_apply, hne, ↓reduceIte, Fin.val_succ, Fin.val_castSucc,
    Nat.cast_add, Nat.cast_one]
  field_simp [Nat.cast_ne_zero.mpr hne]; ring

/-- Every uniform breakpoint lies in `Set.Icc a b` when `a ≤ b`. -/
theorem uniformBreakpoint_mem_Icc (n : ℕ) {a b : ℝ} (hab : a ≤ b) (r : Fin (n + 1)) :
    uniformBreakpoint n a b r ∈ Set.Icc a b := by
  rw [uniformBreakpoint_apply]; split_ifs with hn
  · exact ⟨le_rfl, hab⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h0 : 0 ≤ (r.val : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) hn_pos.le
    have h1 : (r.val : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (by exact_mod_cast Nat.lt_succ_iff.mp r.isLt)
    exact ⟨by nlinarith, by nlinarith⟩

/-- Reflection identity for `Quadrature.uniformBreakpoint` under `Fin.rev` when `1 ≤ n`. -/
theorem uniformBreakpoint_rev {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) (r : Fin (n + 1)) :
    uniformBreakpoint n a b (Fin.rev r) = a + b - uniformBreakpoint n a b r := by
  have hne : n ≠ 0 := by omega
  have hrev : (Fin.rev r).val = n - r.val := by rw [Fin.val_rev]; omega
  simp only [uniformBreakpoint_apply, hne, ↓reduceIte, hrev,
    Nat.cast_sub (Nat.lt_succ_iff.mp r.isLt)]
  field_simp [Nat.cast_ne_zero.mpr hne]; ring

private lemma uniformBreakpoint_eq_affine (n : ℕ) (a b : ℝ) (r : Fin (n + 1)) :
    uniformBreakpoint n a b r = a + equidistantUnitNodes n r * (b - a) := by
  simp only [uniformBreakpoint_apply, equidistantUnitNodes_apply]; split_ifs <;> ring

/-- Uniform open (clamped) knot vector of degree `p` on `[a, b]` with `max n 1` uniform spans,
boundary knot multiplicities `p + 1`, and interior knot multiplicities `1`. -/
noncomputable def uniformOpenKnotVector (n p : ℕ) (a b : ℝ) : BSpline.KnotVector where
  numIntervals := max n 1
  knot i := a + (i.val : ℝ) / (max n 1 : ℝ) * (b - a)
  mult i := if i.val = 0 ∨ i.val = max n 1 then p + 1 else 1
  degree := p

theorem uniformOpenKnotVector_def (n p : ℕ) (a b : ℝ) :
    uniformOpenKnotVector n p a b = ⟨max n 1, fun i ↦ a + (i.val : ℝ) / (max n 1 : ℝ) * (b - a),
      fun i ↦ if i.val = 0 ∨ i.val = max n 1 then p + 1 else 1, p⟩ := by rfl

@[simp, grind =]
theorem uniformOpenKnotVector_numIntervals (n p : ℕ) (a b : ℝ) :
    (uniformOpenKnotVector n p a b).numIntervals = max n 1 := by rfl

@[simp, grind =]
theorem uniformOpenKnotVector_degree (n p : ℕ) (a b : ℝ) :
    (uniformOpenKnotVector n p a b).degree = p := by rfl

@[simp, grind =]
theorem uniformOpenKnotVector_knot (n p : ℕ) (a b : ℝ)
    (i : Fin ((uniformOpenKnotVector n p a b).numIntervals + 1)) :
    (uniformOpenKnotVector n p a b).knot i = a + (i.val : ℝ) / (max n 1 : ℝ) * (b - a) := by rfl

@[simp, grind =]
theorem uniformOpenKnotVector_mult (n p : ℕ) (a b : ℝ)
    (i : Fin ((uniformOpenKnotVector n p a b).numIntervals + 1)) :
    (uniformOpenKnotVector n p a b).mult i =
      if i.val = 0 ∨ i.val = max n 1 then p + 1 else 1 := by rfl

/-- Left parameter endpoint of `Quadrature.uniformOpenKnotVector`. -/
theorem firstKnot_uniformOpenKnotVector (n p : ℕ) (a b : ℝ) :
    (uniformOpenKnotVector n p a b).firstKnot = a := by
  rw [BSpline.KnotVector.firstKnot_def]; simp

/-- Right parameter endpoint of `Quadrature.uniformOpenKnotVector`. -/
theorem lastKnot_uniformOpenKnotVector (n p : ℕ) (a b : ℝ) :
    (uniformOpenKnotVector n p a b).lastKnot = b := by
  rw [BSpline.KnotVector.lastKnot_def]
  have hpos : (0 : ℝ) < max (n : ℝ) 1 := lt_max_of_lt_right zero_lt_one
  simp only [uniformOpenKnotVector_knot, Fin.val_last, uniformOpenKnotVector_numIntervals,
    Nat.cast_max, Nat.cast_one, div_self hpos.ne', one_mul]
  ring

private lemma cumMult_uniformOpenKnotVector_general (n p : ℕ) (a b : ℝ)
    (i : Fin ((uniformOpenKnotVector n p a b).numIntervals + 1)) :
    (uniformOpenKnotVector n p a b).cumMult i =
      if i.val = 0 then p + 1
      else if i.val = max n 1 then max n 1 + 2 * p + 1 else p + i.val + 1 := by
  let Ξ := uniformOpenKnotVector n p a b
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => change Ξ.cumMult 0 = _; rw [Ξ.cumMult_zero]; simp [Ξ]
  | succ k ih =>
    have hk_lt : k + 1 < max n 1 + 1 := hk
    let e : Fin Ξ.numIntervals := ⟨k, by rw [uniformOpenKnotVector_numIntervals]; omega⟩
    have he_succ : e.succ = ⟨k + 1, hk⟩ := by ext; rfl
    have he_cast : e.castSucc = ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ := by ext; rfl
    change Ξ.cumMult ⟨k + 1, hk⟩ = _
    rw [← he_succ, Ξ.cumMult_succ, he_cast, ih (Nat.lt_trans (Nat.lt_succ_self k) hk)]
    have hm : Ξ.mult e.succ = if k + 1 = max n 1 then p + 1 else 1 := by
      simp only [Ξ, uniformOpenKnotVector_mult, Fin.val_succ, e, Nat.succ_ne_zero, false_or]
    rw [hm]; simp [e]; split_ifs <;> omega

private lemma prevCumMult_uniformOpenKnotVector_general (n p : ℕ) (a b : ℝ)
    (i : Fin ((uniformOpenKnotVector n p a b).numIntervals + 1)) :
    (uniformOpenKnotVector n p a b).prevCumMult i = if i.val = 0 then 0 else p + i.val := by
  rw [BSpline.KnotVector.prevCumMult_def, cumMult_uniformOpenKnotVector_general]
  simp only [uniformOpenKnotVector_mult]
  have := Nat.lt_succ_iff.mp i.isLt; split_ifs <;> omega

private lemma totalKnots_uniformOpenKnotVector_general (n p : ℕ) (a b : ℝ) :
    (uniformOpenKnotVector n p a b).totalKnots = max n 1 + 2 * p + 1 := by
  rw [← BSpline.KnotVector.cumMult_last, cumMult_uniformOpenKnotVector_general]
  have := le_max_right n 1; simp only [Fin.val_last, uniformOpenKnotVector_numIntervals]
  split_ifs <;> omega

private lemma numBasis_uniformOpenKnotVector_general (n p : ℕ) (a b : ℝ) :
    (uniformOpenKnotVector n p a b).numBasis = max n 1 + p := by
  rw [BSpline.KnotVector.numBasis_def, totalKnots_uniformOpenKnotVector_general,
    uniformOpenKnotVector_degree]; omega

/-- Total knot count `n + 2 * p + 1` of `Quadrature.uniformOpenKnotVector` when `1 ≤ n`. -/
theorem totalKnots_uniformOpenKnotVector {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (a b : ℝ) :
    (uniformOpenKnotVector n p a b).totalKnots = n + 2 * p + 1 := by
  rw [totalKnots_uniformOpenKnotVector_general, Nat.max_eq_left hn]

/-- Basis dimension `(uniformOpenKnotVector n p a b).numBasis = n + p` when `1 ≤ n`. -/
theorem numBasis_uniformOpenKnotVector {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (a b : ℝ) :
    (uniformOpenKnotVector n p a b).numBasis = n + p := by
  rw [numBasis_uniformOpenKnotVector_general, Nat.max_eq_left hn]

/-- For `a < b`, `Quadrature.uniformOpenKnotVector n p a b` is admissible. -/
theorem isAdmissible_uniformOpenKnotVector {n p : ℕ} {a b : ℝ} (hab : a < b) :
    (uniformOpenKnotVector n p a b).IsAdmissible := by
  rw [BSpline.KnotVector.isAdmissible_iff]
  have hM_pos : 0 < max n 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1)
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨hM_pos, fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [uniformOpenKnotVector_knot]
    have hM_posR : (0 : ℝ) < max (n : ℝ) 1 := lt_max_of_lt_right zero_lt_one
    have hdiv : (i.val : ℝ) / max (n : ℝ) 1 < (j.val : ℝ) / max (n : ℝ) 1 :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hM_posR
    nlinarith
  · simp only [uniformOpenKnotVector_mult]; split_ifs <;> omega
  · simp only [uniformOpenKnotVector_mult, uniformOpenKnotVector_degree]; split_ifs <;> omega

/-- For `a < b`, `Quadrature.uniformOpenKnotVector n p a b` is a clamped knot grid. -/
theorem isClampedGrid_uniformOpenKnotVector {n p : ℕ} {a b : ℝ} (hab : a < b) :
    (uniformOpenKnotVector n p a b).IsClampedGrid := by
  rw [BSpline.KnotVector.isClampedGrid_iff]
  refine ⟨isAdmissible_uniformOpenKnotVector hab, ?_, ?_⟩ <;> simp

/-- For `1 ≤ p` and `a < b`, `Quadrature.uniformOpenKnotVector n p a b` is an open knot vector. -/
theorem isOpen_uniformOpenKnotVector {n p : ℕ} (hp : 1 ≤ p) {a b : ℝ} (hab : a < b) :
    (uniformOpenKnotVector n p a b).IsOpen := by
  rw [BSpline.KnotVector.isOpen_iff]
  refine ⟨isAdmissible_uniformOpenKnotVector hab, by simp, by simp, fun i hi0 hiM ↦ ?_⟩
  simp only [uniformOpenKnotVector_numIntervals] at hiM
  simp only [uniformOpenKnotVector_mult, uniformOpenKnotVector_degree]; split_ifs <;> omega

private lemma expandedKnot_uniformOpenKnotVector_general (n p : ℕ) (a b : ℝ) (idx : ℕ) :
    (uniformOpenKnotVector n p a b).expandedKnot idx =
      a + ((min (max n 1) (idx - p) : ℕ) : ℝ) / (max n 1 : ℝ) * (b - a) := by
  let Ξ := uniformOpenKnotVector n p a b
  rcases le_or_gt idx p with hle | hgt
  · rw [Ξ.expandedKnot_eq_of_mem_block (i := 0) (by simp [Ξ]) (by simp [Ξ]; omega),
      show idx - p = 0 by omega]
    simp [Ξ]
  · rcases lt_or_ge idx (max n 1 + p) with hlt | hge
    · let i : Fin (Ξ.numIntervals + 1) :=
        ⟨idx - p, by rw [uniformOpenKnotVector_numIntervals]; omega⟩
      have hi : i.val = idx - p := rfl
      rw [Ξ.expandedKnot_eq_of_mem_block (i := i)
        (by simp only [Ξ, prevCumMult_uniformOpenKnotVector_general, hi]; split_ifs <;> omega)
        (by simp only [Ξ, cumMult_uniformOpenKnotVector_general, hi]; split_ifs <;> omega),
        show min (max n 1) (idx - p) = idx - p by omega]
      simp [Ξ, hi]
    · have hlast : Ξ.expandedKnot idx = Ξ.knot (Fin.last Ξ.numIntervals) := by
        rcases lt_or_ge idx Ξ.totalKnots with htot | htot
        · exact Ξ.expandedKnot_eq_of_mem_block (i := Fin.last Ξ.numIntervals) (by
            simp only [Ξ, prevCumMult_uniformOpenKnotVector_general, Fin.val_last,
              uniformOpenKnotVector_numIntervals]; split_ifs <;> omega) (by rwa [Ξ.cumMult_last])
        · exact Ξ.expandedKnot_eq_last_of_ge htot
      rw [hlast, show min (max n 1) (idx - p) = max n 1 by omega]
      simp only [Ξ, uniformOpenKnotVector_knot, Fin.val_last, uniformOpenKnotVector_numIntervals]

/-- Closed-form expanded knot formula for `Quadrature.uniformOpenKnotVector` when `1 ≤ n`. -/
theorem expandedKnot_uniformOpenKnotVector {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (a b : ℝ) (idx : ℕ) :
    (uniformOpenKnotVector n p a b).expandedKnot idx =
      a + ((min n (idx - p) : ℕ) : ℝ) / (n : ℝ) * (b - a) := by
  rw [expandedKnot_uniformOpenKnotVector_general, Nat.max_eq_left hn,
    max_eq_left (by exact_mod_cast hn)]

private lemma expandedKnot_uniformOpenKnotVector_rev {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (a b : ℝ)
    {idx : ℕ} :
    (uniformOpenKnotVector n p a b).expandedKnot (n + 2 * p - idx) =
      a + b - (uniformOpenKnotVector n p a b).expandedKnot idx := by
  have hneR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [expandedKnot_uniformOpenKnotVector hn, expandedKnot_uniformOpenKnotVector hn,
    show min n ((n + 2 * p - idx) - p) = n - min n (idx - p) by omega,
    Nat.cast_sub (Nat.min_le_left _ _)]
  field_simp [hneR]; ring

/-! ### 2. Symmetrized Banded Nodal-to-B-Spline Coefficient Matrix -/

/-- Domain-independent `(n + 1) × (n + p)` nodal-to-B-spline quasi-interpolation matrix built on
`[0, 1]` from mirrored `(p + 1)`-node local Lagrange windows and de Boor–Fix dual functionals. -/
noncomputable def splineQuasiInterpMatrix (n p : ℕ) : Matrix (Fin (n + 1)) (Fin (n + p)) ℝ :=
  if 1 ≤ n ∧ p ≤ n then
    let Ξ₀ := uniformOpenKnotVector n p 0 1
    let winPoly (s : ℕ) (r : Fin (n + 1)) : ℝ[X] :=
      if hsr : s ≤ r.val ∧ r.val ≤ s + p then
        Lagrange.basis Finset.univ (fun j : Fin (p + 1) ↦ ((s + j.val : ℕ) : ℝ) / (n : ℝ))
          ⟨r.val - s, by omega⟩
      else 0
    Matrix.of fun r m ↦
      let s₁ := min (n - p) (m.val - p / 2)
      let s₂ := (n - p) - min (n - p) ((Fin.rev m).val - p / 2)
      BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val
        ((Ξ₀.expandedKnot m.val + Ξ₀.expandedKnot (m.val + p + 1)) / 2)
        ((1 / 2 : ℝ) • (winPoly s₁ r + winPoly s₂ r))
  else 0

theorem splineQuasiInterpMatrix_def (n p : ℕ) :
    splineQuasiInterpMatrix n p =
      if 1 ≤ n ∧ p ≤ n then
        let Ξ₀ := uniformOpenKnotVector n p 0 1
        let winPoly (s : ℕ) (r : Fin (n + 1)) : ℝ[X] :=
          if hsr : s ≤ r.val ∧ r.val ≤ s + p then
            Lagrange.basis Finset.univ (fun j : Fin (p + 1) ↦ ((s + j.val : ℕ) : ℝ) / (n : ℝ))
              ⟨r.val - s, by omega⟩
          else 0
        Matrix.of fun r m ↦
          let s₁ := min (n - p) (m.val - p / 2)
          let s₂ := (n - p) - min (n - p) ((Fin.rev m).val - p / 2)
          BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val
            ((Ξ₀.expandedKnot m.val + Ξ₀.expandedKnot (m.val + p + 1)) / 2)
            ((1 / 2 : ℝ) • (winPoly s₁ r + winPoly s₂ r))
      else 0 := by rfl

private noncomputable def localWinNodes (n s p : ℕ) : Fin (p + 1) → ℝ :=
  fun j ↦ ((s + j.val : ℕ) : ℝ) / (n : ℝ)

private lemma injective_localWinNodes {n : ℕ} (hn : 1 ≤ n) (s p : ℕ) :
    Function.Injective (localWinNodes n s p) := fun j₁ j₂ h ↦ by
  have heq := (div_left_inj₀ (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)).mp h
  have hnat : s + j₁.val = s + j₂.val := Nat.cast_injective heq
  exact Fin.ext (by omega)

private noncomputable def localWinPoly (n p s : ℕ) (r : Fin (n + 1)) : ℝ[X] :=
  if hsr : s ≤ r.val ∧ r.val ≤ s + p then
    Lagrange.basis Finset.univ (localWinNodes n s p) ⟨r.val - s, by omega⟩
  else 0

private lemma splineQuasiInterpMatrix_apply_of_le {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n)
    (r : Fin (n + 1)) (m : Fin (n + p)) :
    splineQuasiInterpMatrix n p r m =
      let Ξ₀ := uniformOpenKnotVector n p 0 1
      let s₁ := min (n - p) (m.val - p / 2)
      let s₂ := (n - p) - min (n - p) ((Fin.rev m).val - p / 2)
      BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val
        ((Ξ₀.expandedKnot m.val + Ξ₀.expandedKnot (m.val + p + 1)) / 2)
        ((1 / 2 : ℝ) • (localWinPoly n p s₁ r + localWinPoly n p s₂ r)) := by
  rw [splineQuasiInterpMatrix_def]; simp only [hn, hpn, and_self, ↓reduceIte, Matrix.of_apply]; rfl

private lemma iterate_derivative_smul_real (m : ℕ) (c : ℝ) (Q : ℝ[X]) :
    derivative^[m] (c • Q) = c • derivative^[m] Q := by
  induction m with | zero => rfl | succ m ih => simp [Function.iterate_succ_apply', ih]

private lemma iterate_derivative_comp_one_sub_X (j : ℕ) (P : ℝ[X]) :
    derivative^[j] (P.comp (1 - X)) = (-1 : ℝ) ^ j • (derivative^[j] P).comp (1 - X) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, derivative_smul, derivative_comp,
      show derivative (1 - X : ℝ[X]) = -1 by simp, neg_one_mul, smul_neg,
      Function.iterate_succ_apply', pow_succ, mul_neg_one, neg_smul]

private lemma marsdenPoly_unit_rev {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (m : Fin (n + p)) :
    BSpline.marsdenPoly (uniformOpenKnotVector n p 0 1).expandedKnot p (Fin.rev m).val =
      (-1 : ℝ) ^ p • (BSpline.marsdenPoly
        (uniformOpenKnotVector n p 0 1).expandedKnot p m.val).comp (1 - X) := by
  let k := (uniformOpenKnotVector n p 0 1).expandedKnot
  refine Polynomial.funext fun y ↦ ?_
  rw [eval_smul, eval_comp, eval_sub, eval_one, eval_X, smul_eq_mul, BSpline.marsdenPoly_eval,
    BSpline.marsdenPoly_eval]
  have hprod : ∏ r ∈ Finset.Icc 1 p, (k ((Fin.rev m).val + r) - y) =
      ∏ r ∈ Finset.Icc 1 p, (-(k (m.val + r) - (1 - y))) :=
    Finset.prod_bij (fun r _ ↦ p + 1 - r) (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega)
      (fun _ hr₁ _ hr₂ _ ↦ by rw [Finset.mem_Icc] at hr₁ hr₂; omega)
      (fun r hr ↦ ⟨p + 1 - r, by rw [Finset.mem_Icc] at hr ⊢; omega,
        by rw [Finset.mem_Icc] at hr; omega⟩) fun r hr ↦ by
        rw [Finset.mem_Icc] at hr
        have hidx : (Fin.rev m).val + r = n + 2 * p - (m.val + (p + 1 - r)) := by
          rw [Fin.val_rev]; omega
        have hk : k ((Fin.rev m).val + r) = 1 - k (m.val + (p + 1 - r)) := by
          dsimp only [k]; rw [hidx, expandedKnot_uniformOpenKnotVector_rev hn p 0 1]; ring
        rw [hk]; ring
  rw [hprod, Finset.prod_neg, Nat.card_Icc, show p + 1 - 1 = p by omega]

private lemma deBoorFixDual_unit_rev {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (m : Fin (n + p))
    (τ : ℝ) (f : ℝ[X]) :
    BSpline.deBoorFixDual (uniformOpenKnotVector n p 0 1).expandedKnot p (Fin.rev m).val (1 - τ)
        (f.comp (1 - X)) =
      BSpline.deBoorFixDual (uniformOpenKnotVector n p 0 1).expandedKnot p m.val τ f := by
  let k := (uniformOpenKnotVector n p 0 1).expandedKnot
  rw [BSpline.deBoorFixDual_def, BSpline.deBoorFixDual_def, marsdenPoly_unit_rev hn p m]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hν_le : ν ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
  rw [iterate_derivative_smul_real, iterate_derivative_comp_one_sub_X (p - ν),
    iterate_derivative_comp_one_sub_X ν]
  simp only [eval_smul, eval_comp, eval_sub, eval_one, eval_X, sub_sub_cancel, smul_eq_mul]
  have hsign : (-1 : ℝ) ^ p * (-1 : ℝ) ^ (p - ν) * (-1 : ℝ) ^ ν = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hν_le, ← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ)) *
    ((derivative^[p - ν] (BSpline.marsdenPoly k p m.val)).eval τ) *
    ((derivative^[ν] f).eval τ) * hsign

private lemma localWinPoly_rev_comp {n p s : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n) (hs : s ≤ n - p)
    (r : Fin (n + 1)) :
    (localWinPoly n p ((n - p) - s) (Fin.rev r)).comp (1 - X) = localWinPoly n p s r := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_le : r.val ≤ n := Nat.lt_succ_iff.mp r.isLt
  unfold localWinPoly
  by_cases hsr : s ≤ r.val ∧ r.val ≤ s + p
  · have hsr' : (n - p) - s ≤ (Fin.rev r).val ∧ (Fin.rev r).val ≤ (n - p) - s + p := by
      rw [Fin.val_rev]; omega
    simp only [hsr, hsr', and_self, ↓reduceDIte]
    let j₀ : Fin (p + 1) := ⟨r.val - s, by omega⟩
    let j₁ : Fin (p + 1) := ⟨(Fin.rev r).val - ((n - p) - s), by omega⟩
    have hj : j₁ = Fin.rev j₀ := by ext; simp [j₀, j₁, Fin.val_rev]; omega
    change (Lagrange.basis Finset.univ (localWinNodes n ((n - p) - s) p) j₁).comp (1 - X) =
      Lagrange.basis Finset.univ (localWinNodes n s p) j₀
    let Q := (Lagrange.basis Finset.univ (localWinNodes n ((n - p) - s) p) j₁).comp (1 - X)
    have hQ_deg : Q.natDegree ≤ p := by
      have hb_deg :
          (Lagrange.basis Finset.univ (localWinNodes n ((n - p) - s) p) j₁).natDegree ≤ p := by
        rw [Polynomial.natDegree_le_iff_degree_le,
          Lagrange.degree_basis (injective_localWinNodes hn ((n - p) - s) p).injOn
            (Finset.mem_univ j₁)]
        simp
      have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
      exact natDegree_comp_le.trans ((Nat.mul_le_mul hb_deg h1X).trans (by omega))
    refine Polynomial.funext fun t ↦ ?_
    change Q.eval t = _
    rw [← Lagrange.nodalReconstruct_eval_poly (injective_localWinNodes hn s p) hQ_deg t,
      Lagrange.nodalReconstruct_apply]
    have heval : ∀ k : Fin (p + 1), Q.eval (localWinNodes n s p k) = if k = j₀ then 1 else 0 := by
      intro k
      have hk_le : k.val ≤ p := Nat.lt_succ_iff.mp k.isLt
      have hnode : 1 - localWinNodes n s p k = localWinNodes n ((n - p) - s) p (Fin.rev k) := by
        have hrev : (Fin.rev k).val = p - k.val := by rw [Fin.val_rev]; omega
        dsimp only [localWinNodes]
        rw [hrev, show n - p - s + (p - k.val) = n - (s + k.val) by omega,
          Nat.cast_sub (show s + k.val ≤ n by omega)]
        field_simp [hne]
      simp only [Q, eval_comp, eval_sub, eval_one, eval_X, hnode, hj]
      split_ifs with hkj
      · subst hkj
        exact Lagrange.eval_basis_self (injective_localWinNodes hn ((n - p) - s) p).injOn
          (Finset.mem_univ _)
      · exact Lagrange.eval_basis_of_ne (Fin.rev_injective.ne (Ne.symm hkj)) (Finset.mem_univ _)
    simp [heval]
  · have hsr' : ¬ ((n - p) - s ≤ (Fin.rev r).val ∧ (Fin.rev r).val ≤ (n - p) - s + p) := by
      rw [Fin.val_rev]; omega
    rw [dite_eq_right_of_eq_false (eq_false hsr'), dite_eq_right_of_eq_false (eq_false hsr),
      zero_comp]

/-- **Reflection symmetry** of `Quadrature.splineQuasiInterpMatrix` under simultaneous reversal of
node and basis indices when `1 ≤ n` and `p ≤ n`. -/
theorem splineQuasiInterpMatrix_symm {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n)
    (r : Fin (n + 1)) (m : Fin (n + p)) :
    splineQuasiInterpMatrix n p (Fin.rev r) (Fin.rev m) = splineQuasiInterpMatrix n p r m := by
  rw [splineQuasiInterpMatrix_apply_of_le hn hpn, splineQuasiInterpMatrix_apply_of_le hn hpn]
  let Ξ₀ := uniformOpenKnotVector n p 0 1
  let s₁ := min (n - p) (m.val - p / 2)
  let s₂ := (n - p) - min (n - p) ((Fin.rev m).val - p / 2)
  change BSpline.deBoorFixDual Ξ₀.expandedKnot p (Fin.rev m).val
      ((Ξ₀.expandedKnot (Fin.rev m).val + Ξ₀.expandedKnot ((Fin.rev m).val + p + 1)) / 2)
      ((1 / 2 : ℝ) • (localWinPoly n p (min (n - p) ((Fin.rev m).val - p / 2)) (Fin.rev r) +
        localWinPoly n p ((n - p) - min (n - p) ((Fin.rev (Fin.rev m)).val - p / 2)) (Fin.rev r))) =
    BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val
      ((Ξ₀.expandedKnot m.val + Ξ₀.expandedKnot (m.val + p + 1)) / 2)
      ((1 / 2 : ℝ) • (localWinPoly n p s₁ r + localWinPoly n p s₂ r))
  have hs₁_rev : min (n - p) ((Fin.rev m).val - p / 2) = (n - p) - s₂ := by
    dsimp [s₂]; have := Nat.min_le_left (n - p) ((Fin.rev m).val - p / 2); omega
  have hs₂_rev : (n - p) - min (n - p) ((Fin.rev (Fin.rev m)).val - p / 2) = (n - p) - s₁ := by
    rw [Fin.rev_rev]
  have hτ : (Ξ₀.expandedKnot (Fin.rev m).val + Ξ₀.expandedKnot ((Fin.rev m).val + p + 1)) / 2 =
      1 - (Ξ₀.expandedKnot m.val + Ξ₀.expandedKnot (m.val + p + 1)) / 2 := by
    have h2 : (Fin.rev m).val + p + 1 = n + 2 * p - m.val := by rw [Fin.val_rev]; omega
    have h1 : (Fin.rev m).val = n + 2 * p - (m.val + p + 1) := by rw [Fin.val_rev]; omega
    rw [h2, h1, expandedKnot_uniformOpenKnotVector_rev hn p 0 1,
      expandedKnot_uniformOpenKnotVector_rev hn p 0 1]; ring
  have hpoly : ((1 / 2 : ℝ) • (localWinPoly n p ((n - p) - s₂) (Fin.rev r) +
        localWinPoly n p ((n - p) - s₁) (Fin.rev r))).comp (1 - X) =
      (1 / 2 : ℝ) • (localWinPoly n p s₁ r + localWinPoly n p s₂ r) := by
    rw [smul_comp, add_comp, localWinPoly_rev_comp hn hpn (Nat.sub_le _ _),
      localWinPoly_rev_comp hn hpn (Nat.min_le_left _ _), add_comm]
  rw [hs₁_rev, hs₂_rev, hτ, ← hpoly]
  simpa only [Fin.rev_rev, sub_sub_cancel] using
    (deBoorFixDual_unit_rev hn p (Fin.rev m)
      (1 - (Ξ₀.expandedKnot m.val + Ξ₀.expandedKnot (m.val + p + 1)) / 2) _).symm

/-- **Uniform `O(p)` bandwidth bound** for `Quadrature.splineQuasiInterpMatrix`: every entry outside
the band `|(r : ℤ) - (m : ℤ)| ≤ 2 * p + 2` vanishes identically, independently of `n`. -/
theorem splineQuasiInterpMatrix_eq_zero_of_bandwidth {n p : ℕ} {r : Fin (n + 1)}
    {m : Fin (n + p)} (hband : 2 * (p : ℤ) + 2 < |(r.val : ℤ) - (m.val : ℤ)|) :
    splineQuasiInterpMatrix n p r m = 0 := by
  by_cases hnp : 1 ≤ n ∧ p ≤ n
  · rw [splineQuasiInterpMatrix_apply_of_le hnp.1 hnp.2]; dsimp only
    have hr_lt := r.isLt; have hm_lt := m.isLt; have hrev := Fin.val_rev m
    have h₁ : ¬ (min (n - p) (m.val - p / 2) ≤ r.val ∧
        r.val ≤ min (n - p) (m.val - p / 2) + p) := fun h ↦ by rw [lt_abs] at hband; omega
    have h₂ : ¬ ((n - p) - min (n - p) ((Fin.rev m).val - p / 2) ≤ r.val ∧
        r.val ≤ (n - p) - min (n - p) ((Fin.rev m).val - p / 2) + p) :=
      fun h ↦ by rw [lt_abs] at hband; omega
    unfold localWinPoly
    rw [dite_eq_right_of_eq_false (eq_false h₁), dite_eq_right_of_eq_false (eq_false h₂),
      add_zero, smul_zero]
    simp [BSpline.deBoorFixDual_def]
  · rw [splineQuasiInterpMatrix_def]; split_ifs; rfl

/-! ### 3. Nodal Spline Quasi-Interpolant, Polynomial Reproduction, and $C^{p+1}$ Error Bound -/

/-- B-spline control-point vector `(g(t_r))_r ᵥ* splineQuasiInterpMatrix n p` on `[a, b]`. -/
noncomputable def nodalSplineQuasiInterpCoeff (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) :
    Fin (n + p) → ℝ :=
  Matrix.vecMul (fun r : Fin (n + 1) ↦ g (uniformBreakpoint n a b r)) (splineQuasiInterpMatrix n p)

theorem nodalSplineQuasiInterpCoeff_def (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) :
    nodalSplineQuasiInterpCoeff n p a b g = Matrix.vecMul
      (fun r : Fin (n + 1) ↦ g (uniformBreakpoint n a b r)) (splineQuasiInterpMatrix n p) := by rfl

@[simp, grind =]
theorem nodalSplineQuasiInterpCoeff_apply (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) (m : Fin (n + p)) :
    nodalSplineQuasiInterpCoeff n p a b g m =
      ∑ r : Fin (n + 1), g (uniformBreakpoint n a b r) * splineQuasiInterpMatrix n p r m := by rfl

/-- Nodal B-spline quasi-interpolant `S_{n, p}^{[a, b]} g` on `[a, b]`. -/
noncomputable def nodalSplineQuasiInterp (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ m : Fin (n + p), nodalSplineQuasiInterpCoeff n p a b g m *
    BSpline.clampedBasisFun (uniformOpenKnotVector n p a b) m.val x

theorem nodalSplineQuasiInterp_def (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) :
    nodalSplineQuasiInterp n p a b g = fun x ↦ ∑ m : Fin (n + p),
      nodalSplineQuasiInterpCoeff n p a b g m *
        BSpline.clampedBasisFun (uniformOpenKnotVector n p a b) m.val x := by rfl

@[simp, grind =]
theorem nodalSplineQuasiInterp_apply (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    nodalSplineQuasiInterp n p a b g x = ∑ m : Fin (n + p),
      nodalSplineQuasiInterpCoeff n p a b g m *
        BSpline.clampedBasisFun (uniformOpenKnotVector n p a b) m.val x := by rfl

/-- `Quadrature.nodalSplineQuasiInterp` depends on `g` only through its breakpoint values. -/
theorem nodalSplineQuasiInterp_congr (n p : ℕ) (a b : ℝ) {g₁ g₂ : ℝ → ℝ}
    (h : ∀ r : Fin (n + 1), g₁ (uniformBreakpoint n a b r) = g₂ (uniformBreakpoint n a b r))
    (x : ℝ) :
    nodalSplineQuasiInterp n p a b g₁ x = nodalSplineQuasiInterp n p a b g₂ x := by
  simp only [nodalSplineQuasiInterp_apply, nodalSplineQuasiInterpCoeff_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Finset.sum_congr rfl fun r _ ↦ by rw [h r]]

private lemma nodalSplineQuasiInterp_sub (n p : ℕ) (a b : ℝ) (g₁ g₂ : ℝ → ℝ) (x : ℝ) :
    nodalSplineQuasiInterp n p a b (fun t ↦ g₁ t - g₂ t) x =
      nodalSplineQuasiInterp n p a b g₁ x - nodalSplineQuasiInterp n p a b g₂ x := by
  simp only [nodalSplineQuasiInterp_apply, nodalSplineQuasiInterpCoeff_apply, sub_mul,
    Finset.sum_sub_distrib]

/-- The nodal spline quasi-interpolant belongs to `BSpline.splineSpace` for all parameters. -/
theorem nodalSplineQuasiInterp_mem_splineSpace (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) :
    nodalSplineQuasiInterp n p a b g ∈ BSpline.splineSpace (uniformOpenKnotVector n p a b) := by
  let Ξ := uniformOpenKnotVector n p a b
  have hdim : n + p ≤ Ξ.numBasis := by
    rw [numBasis_uniformOpenKnotVector_general]; have := le_max_left n 1; omega
  have hfn : nodalSplineQuasiInterp n p a b g =
      ∑ m : Fin (n + p), nodalSplineQuasiInterpCoeff n p a b g m •
        BSpline.clampedBasisFun Ξ m.val := by
    ext x; simp [nodalSplineQuasiInterp_apply, Ξ]
  rw [hfn]
  exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _
    (BSpline.clampedBasisFun_mem_splineSpace Ξ ⟨m.val, lt_of_lt_of_le m.isLt hdim⟩)

private lemma bspline_basis_affine {k : ℕ → ℝ} {a h : ℝ} (hh : 0 < h) (p i : ℕ) (u : ℝ) :
    BSpline.basis (fun j ↦ a + k j * h) p i (a + u * h) = BSpline.basis k p i u := by
  have hne : h ≠ 0 := hh.ne'
  induction p generalizing i with
  | zero =>
    rw [BSpline.basis_zero_apply, BSpline.basis_zero_apply]
    have h1 : a + k i * h ≤ a + u * h ↔ k i ≤ u := ⟨fun hle ↦ by nlinarith, fun hle ↦ by nlinarith⟩
    have h2 : a + u * h < a + k (i + 1) * h ↔ u < k (i + 1) :=
      ⟨fun hlt ↦ by nlinarith, fun hlt ↦ by nlinarith⟩
    simp [h1, h2]
  | succ p ih =>
    rw [BSpline.basis_succ_apply, BSpline.basis_succ_apply, ih i, ih (i + 1)]
    congr 1
    · by_cases hc : k (i + p + 1) = k i
      · simp [hc]
      · have hc' : a + k (i + p + 1) * h ≠ a + k i * h := fun heq ↦ hc (by nlinarith)
        simp only [hc, hc', ↓reduceIte]
        rw [show a + u * h - (a + k i * h) = (u - k i) * h by ring,
          show a + k (i + p + 1) * h - (a + k i * h) = (k (i + p + 1) - k i) * h by ring,
          mul_div_mul_right _ _ hne]
    · by_cases hc : k (i + p + 2) = k (i + 1)
      · simp [hc]
      · have hc' : a + k (i + p + 2) * h ≠ a + k (i + 1) * h := fun heq ↦ hc (by nlinarith)
        simp only [hc, hc', ↓reduceIte]
        rw [show a + k (i + p + 2) * h - (a + u * h) = (k (i + p + 2) - u) * h by ring,
          show a + k (i + p + 2) * h - (a + k (i + 1) * h) = (k (i + p + 2) - k (i + 1)) * h by
            ring,
          mul_div_mul_right _ _ hne]

private lemma clampedBasisFun_uniformOpenKnotVector_affine {n : ℕ} (hn : 1 ≤ n) (p : ℕ)
    {a b : ℝ} (hab : a < b) (i : ℕ) (u : ℝ) :
    BSpline.clampedBasisFun (uniformOpenKnotVector n p a b) i (a + u * (b - a)) =
      BSpline.clampedBasisFun (uniformOpenKnotVector n p 0 1) i u := by
  have hh : 0 < b - a := sub_pos.mpr hab
  let Ξ := uniformOpenKnotVector n p a b
  let Ξ₀ := uniformOpenKnotVector n p 0 1
  have hk : Ξ.expandedKnot = fun j ↦ a + Ξ₀.expandedKnot j * (b - a) := by
    ext j; rw [expandedKnot_uniformOpenKnotVector hn, expandedKnot_uniformOpenKnotVector hn]; ring
  rw [BSpline.clampedBasisFun_apply, BSpline.clampedBasisFun_apply,
    numBasis_uniformOpenKnotVector hn p a b, numBasis_uniformOpenKnotVector hn p 0 1,
    uniformOpenKnotVector_degree, uniformOpenKnotVector_degree, hk,
    BSpline.clampedBasis_def, BSpline.clampedBasis_def, bspline_basis_affine hh]
  have heq : a + u * (b - a) = a + Ξ₀.expandedKnot (n + p - 1 + 1) * (b - a) ↔
      u = Ξ₀.expandedKnot (n + p - 1 + 1) := ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hlt : a + Ξ₀.expandedKnot p * (b - a) < a + Ξ₀.expandedKnot (n + p - 1 + 1) * (b - a) ↔
      Ξ₀.expandedKnot p < Ξ₀.expandedKnot (n + p - 1 + 1) :=
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  simp [Ξ₀, heq, hlt]

/-- Affine pullback identity reducing `Quadrature.nodalSplineQuasiInterp` on `[a, b]` to
`[0, 1]`. -/
theorem nodalSplineQuasiInterp_affine {n : ℕ} (hn : 1 ≤ n) (p : ℕ) {a b : ℝ} (hab : a < b)
    (g : ℝ → ℝ) (u : ℝ) :
    nodalSplineQuasiInterp n p a b g (a + u * (b - a)) =
      nodalSplineQuasiInterp n p 0 1 (fun t ↦ g (a + t * (b - a))) u := by
  simp only [nodalSplineQuasiInterp_apply, nodalSplineQuasiInterpCoeff_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [clampedBasisFun_uniformOpenKnotVector_affine hn p hab]; congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hne : n ≠ 0 := by omega
  simp [uniformBreakpoint_apply, hne]

private lemma deBoorFixDual_eq_of_natDegree_le (k : ℕ → ℝ) (p i : ℕ) (τ₁ τ₂ : ℝ) {P : ℝ[X]}
    (hP : P.natDegree ≤ p) :
    BSpline.deBoorFixDual k p i τ₁ P = BSpline.deBoorFixDual k p i τ₂ P := by
  let Ψ := BSpline.marsdenPoly k p i
  have hΨ : Ψ.natDegree ≤ p := by
    dsimp only [Ψ]; rw [BSpline.marsdenPoly_def]
    exact (Polynomial.natDegree_prod_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ 1) fun r _ ↦
        (Polynomial.natDegree_sub_le _ _).trans (by simp)).trans_eq (by simp))
  let c (ν : ℕ) : ℝ := (-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ)
  let Φ : ℝ[X] := ∑ ν ∈ Finset.range (p + 1),
    c ν • (derivative^[p - ν] Ψ * derivative^[ν] P)
  have heval : ∀ τ : ℝ, BSpline.deBoorFixDual k p i τ P = Φ.eval τ := fun τ ↦ by
    simp only [BSpline.deBoorFixDual_def, Φ, c, Ψ, eval_finsetSum, eval_smul, eval_mul,
      smul_eq_mul, mul_assoc]
  rw [heval τ₁, heval τ₂]
  have hd : derivative Φ = 0 := by
    simp only [Φ, derivative_sum, derivative_smul, derivative_mul]
    simp_rw [smul_add, Finset.sum_add_distrib]
    have hleft0 : derivative (derivative^[p - 0] Ψ) = 0 := by
      simpa [Function.iterate_succ_apply'] using
        Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hΨ)
    have hright0 : derivative (derivative^[p] P) = 0 := by
      simpa [Function.iterate_succ_apply'] using
        Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hP)
    have hA : (∑ ν ∈ Finset.range (p + 1),
          c ν • (derivative (derivative^[p - ν] Ψ) * derivative^[ν] P)) =
        ∑ ν ∈ Finset.range p, c (ν + 1) • (derivative^[p - ν] Ψ * derivative^[ν + 1] P) := by
      rw [Finset.sum_range_succ', hleft0, zero_mul, smul_zero, add_zero]
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      have := Finset.mem_range.mp hν
      rw [← Function.iterate_succ_apply' derivative (p - (ν + 1)) Ψ,
        show (p - (ν + 1)).succ = p - ν by omega]
    have hB : (∑ ν ∈ Finset.range (p + 1),
          c ν • (derivative^[p - ν] Ψ * derivative (derivative^[ν] P))) =
        ∑ ν ∈ Finset.range p, c ν • (derivative^[p - ν] Ψ * derivative^[ν + 1] P) := by
      rw [Finset.sum_range_succ, hright0, mul_zero, smul_zero, add_zero]
      exact Finset.sum_congr rfl fun ν _ ↦ by rw [← Function.iterate_succ_apply' derivative ν P]
    rw [hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    have := Finset.mem_range.mp hν
    have hc : c (ν + 1) + c ν = 0 := by
      dsimp [c]; rw [show p - ν = (p - (ν + 1)) + 1 by omega, pow_succ]; ring
    rw [← add_smul, hc, zero_smul]
  rw [Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hd)]; simp

private lemma sum_localWinPoly_smul_eq_poly {n p s : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n)
    (hs : s ≤ n - p) {P : ℝ[X]} (hP : P.natDegree ≤ p) :
    ∑ r : Fin (n + 1), P.eval (uniformBreakpoint n 0 1 r) • localWinPoly n p s r = P := by
  have hne : n ≠ 0 := by omega
  let emb : Fin (p + 1) ↪ Fin (n + 1) :=
    ⟨fun j ↦ ⟨s + j.val, by omega⟩, fun j₁ j₂ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  refine Polynomial.funext fun t ↦ ?_
  rw [eval_finsetSum, ← Lagrange.nodalReconstruct_eval_poly (injective_localWinNodes hn s p) hP t,
    Lagrange.nodalReconstruct_apply]
  simp_rw [eval_smul, smul_eq_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_lt := j.isLt
    have hval : (emb j).val = s + j.val := rfl
    have hbp : uniformBreakpoint n 0 1 (emb j) = localWinNodes n s p j := by
      simp [uniformBreakpoint_apply, hne, hval, localWinNodes]
    have hsr : s ≤ (emb j).val ∧ (emb j).val ≤ s + p := by rw [hval]; omega
    have hpoly : localWinPoly n p s (emb j) =
        Lagrange.basis Finset.univ (localWinNodes n s p) j := by
      simp only [localWinPoly, hsr, and_self, ↓reduceDIte]
      congr 1; ext; dsimp; rw [hval]; omega
    rw [hbp, hpoly, mul_comm]
  · intro r _ hr
    have hnot : ¬ (s ≤ r.val ∧ r.val ≤ s + p) := fun hsr ↦
      hr (Finset.mem_map.mpr ⟨⟨r.val - s, by omega⟩, Finset.mem_univ _,
        Fin.ext (by change s + (r.val - s) = r.val; omega)⟩)
    simp [localWinPoly, hnot]

private lemma iterate_derivative_X_pow_eval_zero (r ν : ℕ) :
    (derivative^[ν] (X ^ r : ℝ[X])).eval 0 = if ν = r then (r.factorial : ℝ) else 0 := by
  have hpol : derivative^[ν] (X ^ r : ℝ[X]) = C (r.descFactorial ν : ℝ) * X ^ (r - ν) := by
    induction ν with
    | zero => simp
    | succ ν ih =>
      rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_X_pow]
      rcases le_or_gt r ν with hle | hgt
      · simp [Nat.sub_eq_zero_of_le hle]
      · rw [Nat.descFactorial_succ, show r - ν - 1 = r - (ν + 1) by omega]
        push_cast; simp only [C_mul]; ring
  rw [hpol, eval_mul, eval_C, eval_pow, eval_X]
  rcases lt_trichotomy ν r with hlt | rfl | hgt
  · simp [show r - ν ≠ 0 by omega, show ν ≠ r by omega]
  · simp [Nat.descFactorial_self]
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, show ν ≠ r by omega]

private lemma iterate_derivative_C_sub_X_pow_eval_zero (x : ℝ) (m p : ℕ) :
    (derivative^[m] ((C x - X) ^ p)).eval 0 =
      (-1 : ℝ) ^ m * (p.descFactorial m : ℝ) * x ^ (p - m) := by
  have hpol : derivative^[m] ((C x - X) ^ p) =
      C ((-1 : ℝ) ^ m * (p.descFactorial m : ℝ)) * (C x - X) ^ (p - m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_pow]
      simp only [derivative_sub, derivative_C, derivative_X, zero_sub]
      rcases le_or_gt p m with hle | hgt
      · simp [Nat.sub_eq_zero_of_le hle]
      · rw [Nat.descFactorial_succ, show p - m - 1 = p - (m + 1) by omega, pow_succ]
        push_cast; simp only [C_mul, C_neg, C_1]; ring
  rw [hpol, eval_mul, eval_C, eval_pow, eval_sub, eval_C, eval_X, sub_zero]

private lemma sum_deBoorFixDual_zero_mul_clampedBasis {k : ℕ → ℝ} (hk : Monotone k) {p N : ℕ}
    (hpn : p ≤ N) (hk_lt : k p < k (N + 1)) (hclamp : ∀ r ∈ Finset.Icc 1 p, k (N + r) = k (N + 1))
    {x : ℝ} (hx : x ∈ Set.Icc (k p) (k (N + 1))) {P : ℝ[X]} (hP : P.natDegree ≤ p) :
    ∑ i ∈ Finset.range (N + 1),
      BSpline.deBoorFixDual k p i 0 P * BSpline.clampedBasis k p N i x = P.eval x := by
  have hmars : ∑ i ∈ Finset.range (N + 1),
      BSpline.clampedBasis k p N i x • BSpline.marsdenPoly k p i = (C x - X) ^ p := by
    refine Polynomial.funext fun y ↦ ?_
    simp only [eval_finsetSum, eval_smul, smul_eq_mul, eval_pow, eval_sub, eval_C, eval_X]
    simpa [mul_comm] using BSpline.sum_marsdenPoly_mul_clampedBasis hk hpn hk_lt hclamp hx y
  have hmonom : ∀ r ≤ p, ∑ i ∈ Finset.range (N + 1),
      BSpline.deBoorFixDual k p i 0 (X ^ r) * BSpline.clampedBasis k p N i x = x ^ r := by
    intro r hr
    have hdual : ∀ i, BSpline.deBoorFixDual k p i 0 (X ^ r) =
        ((-1 : ℝ) ^ (p - r) * (r.factorial : ℝ) / (p.factorial : ℝ)) *
          (derivative^[p - r] (BSpline.marsdenPoly k p i)).eval 0 := fun i ↦ by
      rw [BSpline.deBoorFixDual_def, Finset.sum_eq_single r
        (fun ν _ hν ↦ by simp [iterate_derivative_X_pow_eval_zero, hν])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) hnot)]
      simp only [iterate_derivative_X_pow_eval_zero, ↓reduceIte]; ring
    have hder_sum : ∀ (m : ℕ) (S : Finset ℕ) (f : ℕ → ℝ[X]),
        derivative^[m] (∑ i ∈ S, f i) = ∑ i ∈ S, derivative^[m] (f i) := fun m S f ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        have hadd : ∀ (q : ℕ) (A B : ℝ[X]),
            derivative^[q] (A + B) = derivative^[q] A + derivative^[q] B := fun q A B ↦ by
          induction q with | zero => rfl | succ q ihq => simp [Function.iterate_succ_apply', ihq]
        rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
    have hd := congrArg (fun Q : ℝ[X] ↦ (derivative^[p - r] Q).eval 0) hmars
    rw [hder_sum, iterate_derivative_C_sub_X_pow_eval_zero, Nat.sub_sub_self hr,
      eval_finsetSum] at hd
    simp only [iterate_derivative_smul_real, eval_smul, smul_eq_mul] at hd
    simp_rw [hdual]
    rw [show ∑ i ∈ Finset.range (N + 1),
          ((-1 : ℝ) ^ (p - r) * (r.factorial : ℝ) / (p.factorial : ℝ)) *
            (derivative^[p - r] (BSpline.marsdenPoly k p i)).eval 0 *
            BSpline.clampedBasis k p N i x =
        ((-1 : ℝ) ^ (p - r) * (r.factorial : ℝ) / (p.factorial : ℝ)) *
          ∑ i ∈ Finset.range (N + 1), BSpline.clampedBasis k p N i x *
            (derivative^[p - r] (BSpline.marsdenPoly k p i)).eval 0 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hd]
    have hfac : (r.factorial : ℝ) * (p.descFactorial (p - r) : ℝ) = (p.factorial : ℝ) := by
      have h := Nat.factorial_mul_descFactorial (show p - r ≤ p by omega)
      rw [Nat.sub_sub_self hr] at h; exact_mod_cast h
    have hsign : (-1 : ℝ) ^ (p - r) * (-1 : ℝ) ^ (p - r) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hp_ne : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    calc ((-1 : ℝ) ^ (p - r) * (r.factorial : ℝ) / (p.factorial : ℝ)) *
          ((-1 : ℝ) ^ (p - r) * (p.descFactorial (p - r) : ℝ) * x ^ r)
        = ((-1 : ℝ) ^ (p - r) * (-1 : ℝ) ^ (p - r)) *
            ((r.factorial : ℝ) * (p.descFactorial (p - r) : ℝ)) / (p.factorial : ℝ) * x ^ r := by
              ring
      _ = x ^ r := by rw [hsign, one_mul, hfac, div_self hp_ne, one_mul]
  have hdecomp : P = ∑ r ∈ Finset.range (p + 1), P.coeff r • X ^ r := by
    conv_lhs => rw [Polynomial.as_sum_range' P (p + 1) (Nat.lt_succ_of_le hP)]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← Polynomial.C_mul_X_pow_eq_monomial, smul_eq_C_mul]
  conv_lhs => arg 2; ext i; rw [hdecomp, BSpline.deBoorFixDual_sum]
  simp_rw [BSpline.deBoorFixDual_smul, Finset.sum_mul]; rw [Finset.sum_comm]
  conv_rhs => rw [hdecomp, eval_finsetSum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  simp only [eval_smul, eval_pow, eval_X, smul_eq_mul]
  rw [← hmonom r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Degree-`p` polynomial reproduction** of `Quadrature.nodalSplineQuasiInterp` on `Set.Icc a b`
when `1 ≤ n`, `p ≤ n`, and `a < b`. -/
theorem nodalSplineQuasiInterp_eval_poly {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n) {a b : ℝ}
    (hab : a < b) {P : ℝ[X]} (hP : P.natDegree ≤ p) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    nodalSplineQuasiInterp n p a b (fun t ↦ P.eval t) x = P.eval x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let u : ℝ := (x - a) / (b - a)
  have hu_eq : a + u * (b - a) = x := by dsimp [u]; field_simp [hba.ne']; ring
  have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le, (div_le_one hba).mpr (sub_le_sub_right hx.2 a)⟩
  let Q : ℝ[X] := P.comp (C a + X * C (b - a))
  have hQ_deg : Q.natDegree ≤ p := by
    have hlin : (C a + X * C (b - a)).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    exact natDegree_comp_le.trans (by nlinarith)
  have hQ_eval : ∀ t : ℝ, Q.eval t = P.eval (a + t * (b - a)) := fun t ↦ by simp [Q]
  rw [← hu_eq, nodalSplineQuasiInterp_affine hn p hab, ← hQ_eval u]
  simp_rw [← hQ_eval]
  let Ξ₀ := uniformOpenKnotVector n p 0 1
  have hΞ₀ : Ξ₀.IsClampedGrid := isClampedGrid_uniformOpenKnotVector zero_lt_one
  have hcoeff : ∀ m : Fin (n + p),
      nodalSplineQuasiInterpCoeff n p 0 1 (fun t ↦ Q.eval t) m =
        BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val 0 Q := fun m ↦ by
    rw [nodalSplineQuasiInterpCoeff_apply]
    simp_rw [splineQuasiInterpMatrix_apply_of_le hn hpn _ m]
    let s₁ := min (n - p) (m.val - p / 2)
    let s₂ := (n - p) - min (n - p) ((Fin.rev m).val - p / 2)
    let τ := (Ξ₀.expandedKnot m.val + Ξ₀.expandedKnot (m.val + p + 1)) / 2
    have hsum : ∑ r : Fin (n + 1), Q.eval (uniformBreakpoint n 0 1 r) *
          BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val τ
            ((1 / 2 : ℝ) • (localWinPoly n p s₁ r + localWinPoly n p s₂ r)) =
        BSpline.deBoorFixDual Ξ₀.expandedKnot p m.val τ
          (∑ r : Fin (n + 1), Q.eval (uniformBreakpoint n 0 1 r) •
            ((1 / 2 : ℝ) • (localWinPoly n p s₁ r + localWinPoly n p s₂ r))) := by
      rw [BSpline.deBoorFixDual_sum]
      exact Finset.sum_congr rfl fun r _ ↦ (BSpline.deBoorFixDual_smul _ _ _ _ _ _).symm
    have hwin : ∑ r : Fin (n + 1), Q.eval (uniformBreakpoint n 0 1 r) •
          ((1 / 2 : ℝ) • (localWinPoly n p s₁ r + localWinPoly n p s₂ r)) = Q := by
      simp_rw [smul_comm _ (1 / 2 : ℝ), smul_add]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
        sum_localWinPoly_smul_eq_poly hn hpn (Nat.min_le_left _ _) hQ_deg,
        sum_localWinPoly_smul_eq_poly hn hpn (Nat.sub_le _ _) hQ_deg]
      module
    rw [hsum, hwin]
    exact deBoorFixDual_eq_of_natDegree_le _ _ _ _ 0 hQ_deg
  rw [nodalSplineQuasiInterp_apply]
  simp_rw [hcoeff, BSpline.clampedBasisFun_apply, numBasis_uniformOpenKnotVector hn p 0 1,
    uniformOpenKnotVector_degree]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ BSpline.deBoorFixDual Ξ₀.expandedKnot p i 0 Q *
    BSpline.clampedBasis Ξ₀.expandedKnot p (n + p - 1) i u) (n + p),
    show n + p = (n + p - 1) + 1 by omega]
  have hk0 : Ξ₀.expandedKnot p = 0 := by
    rw [hΞ₀.expandedKnot_eq_firstKnot_of_le (by simp [Ξ₀])]
    exact firstKnot_uniformOpenKnotVector n p 0 1
  have hk1 : Ξ₀.expandedKnot ((n + p - 1) + 1) = 1 := by
    rw [hΞ₀.expandedKnot_eq_lastKnot_of_ge (by rw [numBasis_uniformOpenKnotVector hn p 0 1]; omega)]
    exact lastKnot_uniformOpenKnotVector n p 0 1
  have hclamp : ∀ r ∈ Finset.Icc 1 p,
      Ξ₀.expandedKnot ((n + p - 1) + r) = Ξ₀.expandedKnot ((n + p - 1) + 1) := fun r hr ↦ by
    rw [Finset.mem_Icc] at hr; rw [hk1, hΞ₀.expandedKnot_eq_lastKnot_of_ge
      (by rw [numBasis_uniformOpenKnotVector hn p 0 1]; omega)]
    exact lastKnot_uniformOpenKnotVector n p 0 1
  exact sum_deBoorFixDual_zero_mul_clampedBasis (Ξ₀.expandedKnot_monotone hΞ₀.isAdmissible)
    (by omega) (by rw [hk0, hk1]; exact zero_lt_one) hclamp (by rwa [hk0, hk1]) hQ_deg

/-- Explicit positive error constant depending solely on `(n, p)` (independent of `a, b, g, B`)
for the nodal spline quasi-interpolant $C^{p+1}$ error bound. -/
noncomputable def splineQuasiInterpErrorConst (n p : ℕ) : ℝ :=
  (1 + ∑ m : Fin (n + p), ∑ r : Fin (n + 1), |splineQuasiInterpMatrix n p r m|) *
    (n : ℝ) ^ (p + 1) / (p.factorial : ℝ)

theorem splineQuasiInterpErrorConst_def (n p : ℕ) :
    splineQuasiInterpErrorConst n p =
      (1 + ∑ m : Fin (n + p), ∑ r : Fin (n + 1), |splineQuasiInterpMatrix n p r m|) *
        (n : ℝ) ^ (p + 1) / (p.factorial : ℝ) := by rfl

@[simp, grind =]
theorem splineQuasiInterpErrorConst_apply (n p : ℕ) :
    splineQuasiInterpErrorConst n p =
      (1 + ∑ m : Fin (n + p), ∑ r : Fin (n + 1), |splineQuasiInterpMatrix n p r m|) *
        (n : ℝ) ^ (p + 1) / (p.factorial : ℝ) := by rfl

/-- `Quadrature.splineQuasiInterpErrorConst n p` is strictly positive whenever `1 ≤ n`. -/
theorem splineQuasiInterpErrorConst_pos {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    0 < splineQuasiInterpErrorConst n p := by
  rw [splineQuasiInterpErrorConst_apply]
  have hsum : 0 ≤ ∑ m : Fin (n + p), ∑ r : Fin (n + 1), |splineQuasiInterpMatrix n p r m| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact div_pos (mul_pos (by linarith) (pow_pos (Nat.cast_pos.mpr (by omega)) _))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- **Uniform $C^{p+1}$ error bound** (`ContDiffOn` form) for `Quadrature.nodalSplineQuasiInterp`
with constant `splineQuasiInterpErrorConst n p` completely independent of `a, b, g, B`. -/
theorem abs_sub_nodalSplineQuasiInterp_le_of_contDiffOn {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n)
    {a b B : ℝ} (hab : a < b) {g : ℝ → ℝ} (hg : ContDiffOn ℝ (p + 1) g (Set.Icc a b))
    (hB : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin (p + 1) g (Set.Icc a b) t‖ ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |g x - nodalSplineQuasiInterp n p a b g x| ≤
      splineQuasiInterpErrorConst n p * ((b - a) / (n : ℝ)) ^ (p + 1) * B := by
  have hneR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let T : ℝ[X] := ∑ k ∈ Finset.range (p + 1),
    C ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k g (Set.Icc a b) a) * (X - C a) ^ k
  have hT_deg : T.natDegree ≤ p := (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le
    fun k hk ↦ (Polynomial.natDegree_C_mul_le _ _).trans (by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hT_eval : ∀ s : ℝ, T.eval s = taylorWithinEval g p (Set.Icc a b) a s := fun s ↦ by
    rw [taylor_within_apply, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, smul_eq_mul]; ring
  set M : ℝ := B * (b - a) ^ (p + 1) / (p.factorial : ℝ)
  have hrem : ∀ s ∈ Set.Icc a b, |g s - T.eval s| ≤ M := fun s hs ↦ by
    rw [hT_eval, ← Real.norm_eq_abs]
    refine (taylor_mean_remainder_bound hg hs hB).trans ?_
    have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB a (Set.left_mem_Icc.mpr hab.le))
    dsimp [M]; gcongr
    · exact sub_nonneg.mpr hs.1
    · linarith [hs.2]
  have hsplit : g x - nodalSplineQuasiInterp n p a b g x =
      (g x - T.eval x) - nodalSplineQuasiInterp n p a b (fun s ↦ g s - T.eval s) x := by
    rw [nodalSplineQuasiInterp_sub, nodalSplineQuasiInterp_eval_poly hn hpn hab hT_deg hx]; ring
  let Ξ := uniformOpenKnotVector n p a b
  have hk_mono : Monotone Ξ.expandedKnot :=
    Ξ.expandedKnot_monotone (isClampedGrid_uniformOpenKnotVector hab).isAdmissible
  have hqi_bound : |nodalSplineQuasiInterp n p a b (fun s ↦ g s - T.eval s) x| ≤
      (∑ m : Fin (n + p), ∑ r : Fin (n + 1), |splineQuasiInterpMatrix n p r m|) * M := by
    rw [nodalSplineQuasiInterp_apply, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    have hb_nonneg : 0 ≤ BSpline.clampedBasisFun Ξ m.val x :=
      BSpline.clampedBasis_nonneg hk_mono _ _ _ _
    have hb_le : BSpline.clampedBasisFun Ξ m.val x ≤ 1 :=
      BSpline.clampedBasis_le_one hk_mono _ _ _ _
    rw [abs_mul, abs_of_nonneg hb_nonneg]
    have hcoeff_le : |nodalSplineQuasiInterpCoeff n p a b (fun s ↦ g s - T.eval s) m| ≤
        (∑ r : Fin (n + 1), |splineQuasiInterpMatrix n p r m|) * M := by
      rw [nodalSplineQuasiInterpCoeff_apply, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hrem _ (uniformBreakpoint_mem_Icc n hab.le r)) (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left hb_le (abs_nonneg _)).trans (by simpa using hcoeff_le)
  calc |g x - nodalSplineQuasiInterp n p a b g x|
      ≤ |g x - T.eval x| + |nodalSplineQuasiInterp n p a b (fun s ↦ g s - T.eval s) x| := by
          rw [hsplit]; exact abs_sub _ _
    _ ≤ M + (∑ m : Fin (n + p), ∑ r : Fin (n + 1), |splineQuasiInterpMatrix n p r m|) * M :=
          add_le_add (hrem x hx) hqi_bound
    _ = splineQuasiInterpErrorConst n p * ((b - a) / (n : ℝ)) ^ (p + 1) * B := by
          rw [splineQuasiInterpErrorConst_apply, div_pow]; dsimp [M]
          field_simp [hneR, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)]

/-- **Uniform $C^{p+1}$ error bound** (global `ContDiff` form) for
`Quadrature.nodalSplineQuasiInterp`. -/
theorem abs_sub_nodalSplineQuasiInterp_le {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n)
    {a b B : ℝ} (hab : a < b) {g : ℝ → ℝ} (hg : ContDiff ℝ (p + 1) g)
    (hB : ∀ t ∈ Set.Icc a b, |iteratedDeriv (p + 1) g t| ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |g x - nodalSplineQuasiInterp n p a b g x| ≤
      splineQuasiInterpErrorConst n p * ((b - a) / (n : ℝ)) ^ (p + 1) * B :=
  abs_sub_nodalSplineQuasiInterp_le_of_contDiffOn hn hpn hab hg.contDiffOn (fun t ht ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hg.contDiffAt ht,
      Real.norm_eq_abs]
    exact hB t ht) hx

/-- Existential form of the domain-independent $C^{p+1}$ error bound for
`Quadrature.nodalSplineQuasiInterp`. -/
theorem exists_abs_sub_nodalSplineQuasiInterp_le {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ {a b B : ℝ}, a < b → ∀ (g : ℝ → ℝ),
      ContDiffOn ℝ (p + 1) g (Set.Icc a b) →
      (∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin (p + 1) g (Set.Icc a b) t‖ ≤ B) →
      ∀ x ∈ Set.Icc a b,
        |g x - nodalSplineQuasiInterp n p a b g x| ≤
          L₀ * ((b - a) / (n : ℝ)) ^ (p + 1) * B :=
  ⟨splineQuasiInterpErrorConst n p, splineQuasiInterpErrorConst_pos hn p,
    fun hab _ hg hB _ hx ↦ abs_sub_nodalSplineQuasiInterp_le_of_contDiffOn hn hpn hab hg hB hx⟩

/-! ### 4. Spline Quasi-Interpolation Quadrature, Even-Degree Superconvergence, and Witnesses -/

/-- Quadrature weight vector `(splineQuasiInterpMatrix n p).mulVec K` on `[a, b]`. -/
noncomputable def splineQuasiInterpWeights (n p : ℕ) (a b : ℝ) : Fin (n + 1) → ℝ :=
  Matrix.mulVec (splineQuasiInterpMatrix n p)
    (fun m : Fin (n + p) ↦ BSpline.bsplineIntegralVector (uniformOpenKnotVector n p a b) m.val)

theorem splineQuasiInterpWeights_def (n p : ℕ) (a b : ℝ) :
    splineQuasiInterpWeights n p a b = Matrix.mulVec (splineQuasiInterpMatrix n p)
      (fun m : Fin (n + p) ↦
        BSpline.bsplineIntegralVector (uniformOpenKnotVector n p a b) m.val) := by rfl

@[simp, grind =]
theorem splineQuasiInterpWeights_apply (n p : ℕ) (a b : ℝ) (r : Fin (n + 1)) :
    splineQuasiInterpWeights n p a b r = ∑ m : Fin (n + p),
      splineQuasiInterpMatrix n p r m *
        BSpline.bsplineIntegralVector (uniformOpenKnotVector n p a b) m.val := by rfl

/-- Spline quasi-interpolation quadrature rule `w ⬝ᵥ (g(t_r))_r` on `[a, b]`. -/
noncomputable def splineQuasiInterpQuad (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) : ℝ :=
  dotProduct (splineQuasiInterpWeights n p a b)
    (fun r : Fin (n + 1) ↦ g (uniformBreakpoint n a b r))

theorem splineQuasiInterpQuad_def (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) :
    splineQuasiInterpQuad n p a b g = dotProduct (splineQuasiInterpWeights n p a b)
      (fun r : Fin (n + 1) ↦ g (uniformBreakpoint n a b r)) := by rfl

@[simp, grind =]
theorem splineQuasiInterpQuad_apply (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) :
    splineQuasiInterpQuad n p a b g = dotProduct (splineQuasiInterpWeights n p a b)
      (fun r : Fin (n + 1) ↦ g (uniformBreakpoint n a b r)) := by rfl

/-- `Quadrature.splineQuasiInterpQuad` depends on `g` only through its breakpoint values. -/
theorem splineQuasiInterpQuad_congr (n p : ℕ) (a b : ℝ) {g₁ g₂ : ℝ → ℝ}
    (h : ∀ r : Fin (n + 1), g₁ (uniformBreakpoint n a b r) = g₂ (uniformBreakpoint n a b r)) :
    splineQuasiInterpQuad n p a b g₁ = splineQuasiInterpQuad n p a b g₂ := by
  rw [splineQuasiInterpQuad_apply, splineQuasiInterpQuad_apply, funext h]

/-- **Exact integral representation**: for `1 ≤ n` and `a < b`, `splineQuasiInterpQuad` equals the
definite integral of `nodalSplineQuasiInterp` over `a..b`. -/
theorem splineQuasiInterpQuad_eq_integral {n p : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b)
    (g : ℝ → ℝ) :
    splineQuasiInterpQuad n p a b g = ∫ x in a..b, nodalSplineQuasiInterp n p a b g x := by
  let Ξ := uniformOpenKnotVector n p a b
  have hΞ : Ξ.IsClampedGrid := isClampedGrid_uniformOpenKnotVector hab
  have hnum : Ξ.numBasis = n + p := numBasis_uniformOpenKnotVector hn p a b
  have hf := firstKnot_uniformOpenKnotVector n p a b
  have hl := lastKnot_uniformOpenKnotVector n p a b
  have hint_basis : ∀ m : Fin (n + p),
      IntervalIntegrable (BSpline.clampedBasisFun Ξ m.val) volume a b := fun m ↦ by
    simpa only [Ξ, hf, hl, Fin.val_cast] using
      BSpline.intervalIntegrable_clampedBasisFun hΞ (m.cast hnum.symm)
  have heval_basis : ∀ m : Fin (n + p),
      (∫ x in a..b, BSpline.clampedBasisFun Ξ m.val x) =
        BSpline.bsplineIntegralVector Ξ m.val := fun m ↦ by
    simpa only [Ξ, hf, hl, Fin.val_cast] using
      BSpline.integral_clampedBasisFun_eq_bsplineIntegralVector hΞ (m.cast hnum.symm)
  simp only [nodalSplineQuasiInterp_apply]
  rw [intervalIntegral.integral_finsetSum fun m _ ↦ (hint_basis m).const_mul _]
  simp_rw [intervalIntegral.integral_const_mul, heval_basis]
  rw [splineQuasiInterpQuad_apply, splineQuasiInterpWeights_def, dotProduct_comm,
    Matrix.dotProduct_mulVec]; rfl

/-- **Weight reflection symmetry**: `splineQuasiInterpWeights n p a b (Fin.rev r) =
splineQuasiInterpWeights n p a b r` whenever `1 ≤ n` and `p ≤ n`. -/
theorem splineQuasiInterpWeights_symm {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n) (a b : ℝ)
    (r : Fin (n + 1)) :
    splineQuasiInterpWeights n p a b (Fin.rev r) = splineQuasiInterpWeights n p a b r := by
  let Ξ := uniformOpenKnotVector n p a b
  have hK_symm : ∀ m : Fin (n + p),
      BSpline.bsplineIntegralVector Ξ (Fin.rev m).val =
        BSpline.bsplineIntegralVector Ξ m.val := fun m ↦ by
    have h2 : (Fin.rev m).val + p + 1 = n + 2 * p - m.val := by rw [Fin.val_rev]; omega
    have h1 : (Fin.rev m).val = n + 2 * p - (m.val + p + 1) := by rw [Fin.val_rev]; omega
    rw [BSpline.bsplineIntegralVector_apply, BSpline.bsplineIntegralVector_apply]
    simp only [Ξ, uniformOpenKnotVector_degree]
    rw [h2, h1, expandedKnot_uniformOpenKnotVector_rev hn p a b,
      expandedKnot_uniformOpenKnotVector_rev hn p a b]; ring
  rw [splineQuasiInterpWeights_apply, splineQuasiInterpWeights_apply,
    ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  change splineQuasiInterpMatrix n p (Fin.rev r) (Fin.rev m) *
      BSpline.bsplineIntegralVector Ξ (Fin.rev m).val = _
  rw [splineQuasiInterpMatrix_symm hn hpn r m, hK_symm m]

/-- Linear scaling of `Quadrature.splineQuasiInterpWeights` with interval length `b - a`. -/
theorem splineQuasiInterpWeights_eq_mul_unit {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (a b : ℝ)
    (r : Fin (n + 1)) :
    splineQuasiInterpWeights n p a b r = (b - a) * splineQuasiInterpWeights n p 0 1 r := by
  rw [splineQuasiInterpWeights_apply, splineQuasiInterpWeights_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [BSpline.bsplineIntegralVector_apply, BSpline.bsplineIntegralVector_apply]
  simp only [uniformOpenKnotVector_degree, expandedKnot_uniformOpenKnotVector hn]; ring

/-- Canonical `Quadrature.UnitRule (n + 1)` on `[0, 1]` attached to spline quasi-interpolation. -/
noncomputable def splineQuasiInterpUnitRule (n p : ℕ) : UnitRule (n + 1) where
  nodes := equidistantUnitNodes n
  weights := splineQuasiInterpWeights n p 0 1

theorem splineQuasiInterpUnitRule_def (n p : ℕ) :
    splineQuasiInterpUnitRule n p =
      ⟨equidistantUnitNodes n, splineQuasiInterpWeights n p 0 1⟩ := by rfl

@[simp, grind =]
theorem splineQuasiInterpUnitRule_nodes (n p : ℕ) :
    (splineQuasiInterpUnitRule n p).nodes = equidistantUnitNodes n := by rfl

@[simp, grind =]
theorem splineQuasiInterpUnitRule_weights (n p : ℕ) :
    (splineQuasiInterpUnitRule n p).weights = splineQuasiInterpWeights n p 0 1 := by rfl

/-- All nodes of `Quadrature.splineQuasiInterpUnitRule` lie in `[0, 1]`. -/
theorem isInUnitInterval_splineQuasiInterpUnitRule (n p : ℕ) :
    (splineQuasiInterpUnitRule n p).IsInUnitInterval := equidistantUnitNodes_mem_Icc n

/-- For `1 ≤ n`, `Quadrature.splineQuasiInterpUnitRule` includes both endpoints `0` and `1`. -/
theorem isLobatto_splineQuasiInterpUnitRule {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    (splineQuasiInterpUnitRule n p).IsLobatto :=
  ⟨equidistantUnitNodes_zero n, equidistantUnitNodes_last hn⟩

/-- Bridge identifying `Quadrature.splineQuasiInterpQuad` with `UnitRule.evalInterval`. -/
theorem splineQuasiInterpQuad_eq_evalInterval {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (a b : ℝ)
    (g : ℝ → ℝ) :
    splineQuasiInterpQuad n p a b g =
      (splineQuasiInterpUnitRule n p).evalInterval a (b - a) g := by
  rw [splineQuasiInterpQuad_apply, UnitRule.evalInterval_apply]
  simp only [dotProduct, splineQuasiInterpUnitRule_weights, splineQuasiInterpUnitRule_nodes,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [splineQuasiInterpWeights_eq_mul_unit hn p a b r, uniformBreakpoint_eq_affine,
    mul_comm (b - a) (equidistantUnitNodes n r), mul_assoc]

/-- **Quadrature error bound** (`ContDiffOn` form) of order `O((b - a) * ((b - a) / n) ^ (p + 1))`
for $C^{p+1}$ integrands. -/
theorem abs_integral_sub_splineQuasiInterpQuad_le_of_contDiffOn {n p : ℕ} (hn : 1 ≤ n)
    (hpn : p ≤ n) {a b B : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (p + 1) g (Set.Icc a b))
    (hB : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin (p + 1) g (Set.Icc a b) t‖ ≤ B) :
    |(∫ x in a..b, g x) - splineQuasiInterpQuad n p a b g| ≤
      splineQuasiInterpErrorConst n p * (b - a) * ((b - a) / (n : ℝ)) ^ (p + 1) * B := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hint_g : IntervalIntegrable g volume a b :=
    hg.continuousOn.intervalIntegrable_of_Icc hab.le
  have hint_qi : IntervalIntegrable (nodalSplineQuasiInterp n p a b g) volume a b := by
    have hfn : nodalSplineQuasiInterp n p a b g =
        ∑ m : Fin (n + p), fun x ↦ nodalSplineQuasiInterpCoeff n p a b g m *
          BSpline.clampedBasisFun (uniformOpenKnotVector n p a b) m.val x := by
      ext x; simp [nodalSplineQuasiInterp_apply]
    rw [hfn]
    refine IntervalIntegrable.sum Finset.univ fun m _ ↦ ?_
    have hΞ := isClampedGrid_uniformOpenKnotVector (n := n) (p := p) hab
    have hnum := numBasis_uniformOpenKnotVector hn p a b
    have hf := firstKnot_uniformOpenKnotVector n p a b
    have hl := lastKnot_uniformOpenKnotVector n p a b
    have hb : IntervalIntegrable (BSpline.clampedBasisFun (uniformOpenKnotVector n p a b) m.val)
        volume a b := by
      simpa only [hf, hl, Fin.val_cast] using
        BSpline.intervalIntegrable_clampedBasisFun hΞ (m.cast hnum.symm)
    exact hb.const_mul _
  rw [splineQuasiInterpQuad_eq_integral hn hab, ← intervalIntegral.integral_sub hint_g hint_qi,
    ← Real.norm_eq_abs]
  set C := splineQuasiInterpErrorConst n p * ((b - a) / (n : ℝ)) ^ (p + 1) * B
  have hpt : ∀ x ∈ Set.uIoc a b, ‖g x - nodalSplineQuasiInterp n p a b g x‖ ≤ C := fun x hx ↦ by
    rw [Set.uIoc_of_le hab.le] at hx; rw [Real.norm_eq_abs]
    exact abs_sub_nodalSplineQuasiInterp_le_of_contDiffOn hn hpn hab hg hB
      (Set.Ioc_subset_Icc_self hx)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq ?_
  rw [abs_of_pos hba]; dsimp [C]; ring

/-- **Quadrature error bound** (global `ContDiff` form) of order
`O((b - a) * ((b - a) / n) ^ (p + 1))` for $C^{p+1}$ integrands. -/
theorem abs_integral_sub_splineQuasiInterpQuad_le {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n)
    {a b B : ℝ} (hab : a < b) {g : ℝ → ℝ} (hg : ContDiff ℝ (p + 1) g)
    (hB : ∀ t ∈ Set.Icc a b, |iteratedDeriv (p + 1) g t| ≤ B) :
    |(∫ x in a..b, g x) - splineQuasiInterpQuad n p a b g| ≤
      splineQuasiInterpErrorConst n p * (b - a) * ((b - a) / (n : ℝ)) ^ (p + 1) * B :=
  abs_integral_sub_splineQuasiInterpQuad_le_of_contDiffOn hn hpn hab hg.contDiffOn fun t ht ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hg.contDiffAt ht,
      Real.norm_eq_abs]
    exact hB t ht

/-- `Quadrature.splineQuasiInterpUnitRule n p` is exact of degree `p` when `1 ≤ n` and `p ≤ n`. -/
theorem isExactOfDegree_splineQuasiInterpUnitRule {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n) :
    (splineQuasiInterpUnitRule n p).IsExactOfDegree p := by
  rw [UnitRule.isExactOfDegree_iff]; intro P hP
  have heval : (splineQuasiInterpUnitRule n p).eval (fun t ↦ P.eval t) =
      splineQuasiInterpQuad n p 0 1 (fun t ↦ P.eval t) := by
    have h := splineQuasiInterpQuad_eq_evalInterval hn p 0 1 (fun t ↦ P.eval t)
    rw [sub_zero, UnitRule.evalInterval_eq_smul_eval, one_smul] at h; simpa using h.symm
  rw [heval, splineQuasiInterpQuad_eq_integral hn zero_lt_one]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hx
  exact nodalSplineQuasiInterp_eval_poly hn hpn zero_lt_one hP hx

/-- **Even-degree superconvergence** on `[0, 1]`: when `Even p`, `1 ≤ n`, and `p ≤ n`,
`Quadrature.splineQuasiInterpUnitRule n p` is exact of degree `p + 1`. -/
theorem isExactOfDegree_succ_splineQuasiInterpUnitRule_of_even {n p : ℕ} (hp : Even p)
    (hn : 1 ≤ n) (hpn : p ≤ n) :
    (splineQuasiInterpUnitRule n p).IsExactOfDegree (p + 1) := by
  have hdeg_p := isExactOfDegree_splineQuasiInterpUnitRule hn hpn
  rw [UnitRule.isExactOfDegree_iff]; intro P hP
  let Q₀ : ℝ[X] := (X - C (1 / 2 : ℝ)) ^ (p + 1)
  have hQ₀_monic : Q₀.Monic := (Polynomial.monic_X_sub_C (1 / 2 : ℝ)).pow (p + 1)
  have hQ₀_deg : Q₀.natDegree = p + 1 := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  let c : ℝ := P.coeff (p + 1)
  let R : ℝ[X] := P - C c * Q₀
  have hR_deg : R.natDegree ≤ p := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
    simp only [R, coeff_sub, coeff_C_mul]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | hgt
    · have hlead : Q₀.coeff (p + 1) = 1 := by rw [← hQ₀_deg]; exact hQ₀_monic.leadingCoeff
      rw [hlead, mul_one]; exact sub_self c
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hQ₀_deg ▸ hgt), mul_zero, sub_zero]
  have hodd : Odd (p + 1) := hp.add_one
  let q : ℝ → ℝ := fun t ↦ (t - 1 / 2) ^ (p + 1)
  have hq_odd : ∀ t : ℝ, q (1 - t) = - q t := fun t ↦ by
    dsimp [q]; rw [show (1 - t - 1 / 2 : ℝ) = -(t - 1 / 2) by ring, hodd.neg_pow]
  have hquad_q : (splineQuasiInterpUnitRule n p).eval q = 0 := by
    rw [UnitRule.eval_apply]
    simp only [splineQuasiInterpUnitRule_weights, splineQuasiInterpUnitRule_nodes, smul_eq_mul]
    set S := ∑ j : Fin (n + 1), splineQuasiInterpWeights n p 0 1 j * q (equidistantUnitNodes n j)
    have hrev : S = -S := by
      calc S = ∑ j : Fin (n + 1), splineQuasiInterpWeights n p 0 1 (Fin.rev j) *
            q (equidistantUnitNodes n (Fin.rev j)) := (Equiv.sum_comp Fin.revPerm _).symm
        _ = ∑ j : Fin (n + 1), splineQuasiInterpWeights n p 0 1 j *
              (- q (equidistantUnitNodes n j)) := Finset.sum_congr rfl fun j _ ↦ by
            have hnode : equidistantUnitNodes n (Fin.rev j) = 1 - equidistantUnitNodes n j := by
              simpa [uniformBreakpoint_eq_affine] using uniformBreakpoint_rev hn 0 1 j
            rw [splineQuasiInterpWeights_symm hn hpn 0 1 j, hnode, hq_odd]
        _ = -S := by simp [S, mul_neg, Finset.sum_neg_distrib]
    linarith
  have hint_q : (∫ t in (0 : ℝ)..1, q t) = 0 := by
    set I := ∫ t in (0 : ℝ)..1, q t
    have hcomp := intervalIntegral.integral_comp_sub_left q (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_self, sub_zero] at hcomp
    have hrev : I = -I := by
      calc I = ∫ t in (0 : ℝ)..1, q (1 - t) := hcomp.symm
        _ = ∫ t in (0 : ℝ)..1, -q t := by simp_rw [hq_odd]
        _ = -I := intervalIntegral.integral_neg
    linarith
  have hP_decomp : ∀ t : ℝ, P.eval t = R.eval t + c * q t := fun t ↦ by
    have : P = R + C c * Q₀ := by simp [R]
    conv_lhs => rw [this]
    simp [Q₀, q]
  have hcont_q : Continuous q := by dsimp [q]; fun_prop
  have hcont_R : Continuous fun t ↦ R.eval t :=
    Polynomial.induction_on' R (fun p₁ p₂ hp₁ hp₂ ↦ by simp only [eval_add]; fun_prop)
      fun k a ↦ by simp only [eval_monomial]; fun_prop
  simp_rw [hP_decomp]
  have hsmul : (fun t : ℝ ↦ c * q t) = fun t ↦ c • q t := rfl
  rw [UnitRule.eval_add, hsmul, UnitRule.eval_smul, hquad_q, smul_zero, add_zero,
    intervalIntegral.integral_add (hcont_R.intervalIntegrable _ _)
      ((hcont_q.const_mul c).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hint_q, mul_zero, add_zero]
  exact (UnitRule.isExactOfDegree_iff _ p).mp hdeg_p R hR_deg

/-- **Even-degree polynomial exactness** of `Quadrature.splineQuasiInterpQuad`: when `Even p`,
`1 ≤ n`, and `p ≤ n`, every polynomial of degree `≤ p + 1` is integrated exactly over `a..b`. -/
theorem splineQuasiInterpQuad_eval_poly_of_even {n p : ℕ} (hp : Even p) (hn : 1 ≤ n)
    (hpn : p ≤ n) (a b : ℝ) {P : ℝ[X]} (hP : P.natDegree ≤ p + 1) :
    splineQuasiInterpQuad n p a b (fun t ↦ P.eval t) = ∫ x in a..b, P.eval x := by
  rw [splineQuasiInterpQuad_eq_evalInterval hn,
    (isExactOfDegree_succ_splineQuasiInterpUnitRule_of_even hp hn hpn).evalInterval_poly
      a (b - a) hP, add_sub_cancel]

/-- **Even-degree superconvergent quadrature error bound** (`ContDiffOn` form) of order
`O((b - a) * ((b - a) / n) ^ (p + 2))` for $C^{p+2}$ integrands when `Even p`. -/
theorem abs_integral_sub_splineQuasiInterpQuad_le_of_even_of_contDiffOn {n p : ℕ} (hp : Even p)
    (hn : 1 ≤ n) (hpn : p ≤ n) {a b B : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (p + 2) g (Set.Icc a b))
    (hB : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin (p + 2) g (Set.Icc a b) t‖ ≤ B) :
    |(∫ x in a..b, g x) - splineQuasiInterpQuad n p a b g| ≤
      ((1 + (splineQuasiInterpUnitRule n p).weightNorm) * (n : ℝ) ^ (p + 2) /
        ((p + 2).factorial : ℝ)) * (b - a) * ((b - a) / (n : ℝ)) ^ (p + 2) * B := by
  have hdt : 0 < b - a := sub_pos.mpr hab
  have hneR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hab_eq : a + (b - a) = b := add_sub_cancel a b
  have hbound := UnitRule.norm_integral_sub_evalInterval_le_of_contDiff
    (isInUnitInterval_splineQuasiInterpUnitRule n p)
    (isExactOfDegree_succ_splineQuasiInterpUnitRule_of_even hp hn hpn)
    hdt (by rwa [hab_eq] : ContDiffOn ℝ ((p + 1) + 1) g (Set.Icc a (a + (b - a))))
    (by rwa [hab_eq])
  rw [hab_eq, ← splineQuasiInterpQuad_eq_evalInterval hn, Real.norm_eq_abs] at hbound
  refine hbound.trans_eq ?_
  rw [div_pow]; field_simp [hneR, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p + 2))]
  rw [show p + 1 + 2 = (p + 2) + 1 by omega, pow_succ]; ring

/-- **Even-degree superconvergent quadrature error bound** (global `ContDiff` form) of order
`O((b - a) * ((b - a) / n) ^ (p + 2))` for $C^{p+2}$ integrands when `Even p`. -/
theorem abs_integral_sub_splineQuasiInterpQuad_le_of_even {n p : ℕ} (hp : Even p)
    (hn : 1 ≤ n) (hpn : p ≤ n) {a b B : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (p + 2) g)
    (hB : ∀ t ∈ Set.Icc a b, |iteratedDeriv (p + 2) g t| ≤ B) :
    |(∫ x in a..b, g x) - splineQuasiInterpQuad n p a b g| ≤
      ((1 + (splineQuasiInterpUnitRule n p).weightNorm) * (n : ℝ) ^ (p + 2) /
        ((p + 2).factorial : ℝ)) * (b - a) * ((b - a) / (n : ℝ)) ^ (p + 2) * B :=
  abs_integral_sub_splineQuasiInterpQuad_le_of_even_of_contDiffOn hp hn hpn hab hg.contDiffOn
    fun t ht ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hg.contDiffAt ht,
        Real.norm_eq_abs]
      exact hB t ht

/-! ### 5. Concrete Superconvergence and Sharpness Witnesses (`p = 2, n = 2`) -/

/-- **Positive superconvergence witness** (`p = 2, n = 2`): the quadratic spline quasi-interpolation
quadrature rule on `[0, 1]` integrates `t ↦ t ^ 3` (`deg = 3 = p + 1`) exactly to `1 / 4`. -/
theorem splineQuasiInterpQuad_two_two_cube :
    splineQuasiInterpQuad 2 2 0 1 (fun t ↦ t ^ 3) = ∫ x in (0 : ℝ)..1, x ^ 3 ∧
      splineQuasiInterpQuad 2 2 0 1 (fun t ↦ t ^ 3) = 1 / 4 := by
  have hexact : splineQuasiInterpQuad 2 2 0 1 (fun t ↦ ((X ^ 3 : ℝ[X]).eval t)) =
      ∫ x in (0 : ℝ)..1, (X ^ 3 : ℝ[X]).eval x :=
    splineQuasiInterpQuad_eval_poly_of_even ⟨1, rfl⟩ (by decide) le_rfl 0 1 (by simp)
  simp only [eval_pow, eval_X] at hexact
  have hint : (∫ x in (0 : ℝ)..1, x ^ 3) = 1 / 4 := by rw [integral_pow]; norm_num
  exact ⟨hexact, hexact.trans hint⟩

/-- **Sharpness witness** (`p = 2, n = 2`): the quadratic spline quasi-interpolation quadrature rule
on `[0, 1]` evaluates `t ↦ t ^ 4` to `5 / 24 ≠ 1 / 5 = ∫ x in 0..1, x ^ 4`, proving that even-degree
`p + 1` exactness does not extend to degree `p + 2 = 4`. -/
theorem splineQuasiInterpQuad_two_two_fourth_pow_ne :
    splineQuasiInterpQuad 2 2 0 1 (fun t ↦ t ^ 4) = 5 / 24 ∧
      splineQuasiInterpQuad 2 2 0 1 (fun t ↦ t ^ 4) ≠ ∫ x in (0 : ℝ)..1, x ^ 4 ∧
      ¬ (splineQuasiInterpUnitRule 2 2).IsExactOfDegree 4 := by
  let P : ℝ[X] := C (7 / 4 : ℝ) * X ^ 2 - C (3 / 4 : ℝ) * X
  have hP_deg : P.natDegree ≤ 3 := (Polynomial.natDegree_sub_le _ _).trans (max_le
    ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
    ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hnodes : ∀ r : Fin 3,
      (uniformBreakpoint 2 0 1 r) ^ 4 = P.eval (uniformBreakpoint 2 0 1 r) := fun r ↦ by
    fin_cases r <;> simp [P, uniformBreakpoint_apply] <;> norm_num
  have hquad_eq : splineQuasiInterpQuad 2 2 0 1 (fun t ↦ t ^ 4) =
      splineQuasiInterpQuad 2 2 0 1 (fun t ↦ P.eval t) :=
    splineQuasiInterpQuad_congr 2 2 0 1 hnodes
  have hexactP : splineQuasiInterpQuad 2 2 0 1 (fun t ↦ P.eval t) = ∫ x in (0 : ℝ)..1, P.eval x :=
    splineQuasiInterpQuad_eval_poly_of_even ⟨1, rfl⟩ (by decide) le_rfl 0 1 hP_deg
  have hintP : (∫ x in (0 : ℝ)..1, P.eval x) = 5 / 24 := by
    simp only [P, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x : ℝ ↦ 7 / 4 * x ^ 2).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x : ℝ ↦ 3 / 4 * x).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_id]
    norm_num
  have hval : splineQuasiInterpQuad 2 2 0 1 (fun t ↦ t ^ 4) = 5 / 24 :=
    hquad_eq.trans (hexactP.trans hintP)
  have hint4 : (∫ x in (0 : ℝ)..1, x ^ 4) = 1 / 5 := by rw [integral_pow]; norm_num
  refine ⟨hval, by rw [hval, hint4]; norm_num, fun hdeg4 ↦ ?_⟩
  have hpow := hdeg4.eval_pow (k := 4) le_rfl
  have h := splineQuasiInterpQuad_eq_evalInterval (by decide : 1 ≤ 2) 2 0 1 (fun t ↦ t ^ 4)
  rw [sub_zero, UnitRule.evalInterval_eq_smul_eval, one_smul] at h
  simp only [zero_add, one_mul] at h
  rw [← h, hval] at hpow; norm_num at hpow

end Quadrature
