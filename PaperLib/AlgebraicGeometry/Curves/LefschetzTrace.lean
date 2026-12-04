/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.ModEq

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lefschetz Curve Action Traces and Degree-$\le 2$ Character Parity

This module formalizes the Lefschetz trace identity for a group action on the canonical
representation of an algebraic curve together with the dimension-parity identity for decompositions
into constituents of degree at most $2$. All results are proved under standard Lean axioms.

## Main definitions

All public declarations live in `PaperLib.AlgebraicGeometry.Curves.LefschetzTrace`:

* `IsLefschetzCurveAction`: predicate stating that `χ : G → ℂ` satisfies `χ 1 = (g : ℂ)` and
  `χ x + star (χ x) = 2 - (fixCount x : ℂ)` for all `x ≠ 1`.

## Main results

* `isLefschetzCurveAction_def`, `isLefschetzCurveAction_iff`: definitional characterizations of
  `IsLefschetzCurveAction`.
* `IsLefschetzCurveAction.apply_one`: value at the identity `χ 1 = (g : ℂ)`.
* `IsLefschetzCurveAction.re_apply`: real-part Lefschetz trace formula
  `(χ x).re = 1 - (fixCount x : ℝ) / 2` for `x ≠ 1`.
* `IsLefschetzCurveAction.apply_of_star_eq`: exact trace formula
  `χ x = 1 - (fixCount x : ℂ) / 2` for real-valued characters (`x ≠ 1`).
* `IsLefschetzCurveAction.even_fixCount_of_int_valued`: evenness of `fixCount x` and
  `2 * v = 2 - (fixCount x : ℤ)` when `χ x = (v : ℂ)` at `x ≠ 1`.
* `sum_mul_deg_eq_linear_add_two_mul_quad`, `sum_mul_deg_modEq_two_linear`: decomposition and
  modulo-$2$ parity of $\sum_i m_i d_i$ when $d_i \in \{1, 2\}$.

## References

* S. A. Broughton, *Classifying finite group actions on surfaces of low genus*,
  J. Pure Appl. Algebra **69** (1991), 233–270, doi:10.1016/0022-4049(91)90021-s.
* E. Arbarello, M. Cornalba, P. A. Griffiths, and J. Harris, *Geometry of Algebraic Curves:
  Volume I*, Grundlehren der mathematischen Wissenschaften **267**, Springer-Verlag, 1985,
  doi:10.1007/978-1-4757-5323-3.

## Tags

Lefschetz trace formula, algebraic curve, group action, canonical character, dimension parity
-/

namespace PaperLib.AlgebraicGeometry.Curves.LefschetzTrace

section LefschetzTraceIdentity

variable {G : Type*} [Group G]

/-- A function `χ : G → ℂ` satisfies the **Lefschetz curve action trace identity** for genus `g`
and fixed-point count `fixCount : G → ℕ` if `χ 1 = (g : ℂ)` and
`χ x + star (χ x) = 2 - (fixCount x : ℂ)` for all `x ≠ 1`. -/
public def IsLefschetzCurveAction (g : ℕ) (fixCount : G → ℕ) (χ : G → ℂ) : Prop :=
  χ 1 = (g : ℂ) ∧ ∀ x : G, x ≠ 1 → χ x + star (χ x) = 2 - (fixCount x : ℂ)

/-- Definitional equation for `IsLefschetzCurveAction`. -/
public theorem isLefschetzCurveAction_def (g : ℕ) (fixCount : G → ℕ) (χ : G → ℂ) :
    IsLefschetzCurveAction g fixCount χ =
      (χ 1 = (g : ℂ) ∧ ∀ x : G, x ≠ 1 → χ x + star (χ x) = 2 - (fixCount x : ℂ)) := by
  rfl

/-- Characterization of `IsLefschetzCurveAction g fixCount χ` in terms of `χ 1` and the
trace identity at non-identity elements. -/
@[grind =]
public theorem isLefschetzCurveAction_iff (g : ℕ) (fixCount : G → ℕ) (χ : G → ℂ) :
    IsLefschetzCurveAction g fixCount χ ↔
      χ 1 = (g : ℂ) ∧ ∀ x : G, x ≠ 1 → χ x + star (χ x) = 2 - (fixCount x : ℂ) := by
  exact Iff.rfl

/-- At the identity element, a Lefschetz canonical character evaluates to `g`. -/
public theorem IsLefschetzCurveAction.apply_one {g : ℕ} {fixCount : G → ℕ} {χ : G → ℂ}
    (h : IsLefschetzCurveAction g fixCount χ) : χ 1 = (g : ℂ) :=
  h.left

/-- Real-part Lefschetz trace formula: for `x ≠ 1`,
`(χ x).re = 1 - (fixCount x : ℝ) / 2`. -/
public theorem IsLefschetzCurveAction.re_apply {g : ℕ} {fixCount : G → ℕ} {χ : G → ℂ}
    (h : IsLefschetzCurveAction g fixCount χ) {x : G} (hx : x ≠ 1) :
    (χ x).re = 1 - (fixCount x : ℝ) / 2 := by
  have htr := congrArg Complex.re (h.right x hx)
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.sub_re,
    Complex.natCast_re, Complex.re_ofNat] at htr
  linarith

/-- For a real-valued canonical character, `χ x = 1 - (fixCount x : ℂ) / 2` for `x ≠ 1`. -/
public theorem IsLefschetzCurveAction.apply_of_star_eq {g : ℕ} {fixCount : G → ℕ} {χ : G → ℂ}
    (h : IsLefschetzCurveAction g fixCount χ) (hreal : ∀ x : G, star (χ x) = χ x)
    {x : G} (hx : x ≠ 1) : χ x = 1 - (fixCount x : ℂ) / 2 := by
  have htr := h.right x hx
  rw [hreal x] at htr
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  linear_combination htr

/-- If a Lefschetz canonical character takes integer value `v` at `x ≠ 1`, then `fixCount x` is
even and `2 * v = 2 - (fixCount x : ℤ)`. -/
public theorem IsLefschetzCurveAction.even_fixCount_of_int_valued {g : ℕ} {fixCount : G → ℕ}
    {χ : G → ℂ} (h : IsLefschetzCurveAction g fixCount χ) {x : G} (hx : x ≠ 1) {v : ℤ}
    (hv : χ x = (v : ℂ)) : Even (fixCount x) ∧ 2 * v = 2 - (fixCount x : ℤ) := by
  have htr := h.right x hx
  rw [hv, Complex.star_def, map_intCast] at htr
  have hint : (2 * v : ℤ) = 2 - (fixCount x : ℤ) := by
    have hq : ((2 * v : ℤ) : ℂ) = ((2 - (fixCount x : ℤ) : ℤ) : ℂ) := by
      push_cast
      linear_combination htr
    exact_mod_cast hq
  exact ⟨⟨(1 - v).toNat, by omega⟩, hint⟩

end LefschetzTraceIdentity

section DegreeParity

/-- When every constituent has degree `1` or `2`, the total dimension decomposes as
`m₁ + 2 * m₂`. -/
public theorem sum_mul_deg_eq_linear_add_two_mul_quad {ι : Type*} [Fintype ι] (deg mult : ι → ℕ)
    (hdeg : ∀ i, deg i = 1 ∨ deg i = 2) :
    ∑ i : ι, mult i * deg i =
      (∑ i ∈ Finset.univ.filter (fun i ↦ deg i = 1), mult i) +
        2 * (∑ i ∈ Finset.univ.filter (fun i ↦ deg i = 2), mult i) := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ deg i = 1)
    (fun i ↦ mult i * deg i)).symm
  have hfilt : Finset.univ.filter (fun i ↦ ¬ deg i = 1) =
      Finset.univ.filter (fun i ↦ deg i = 2) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hdeg i with h1 | h2 <;> omega
  rw [hsplit, hfilt, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).right, mul_one]
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).right, mul_comm]

/-- **Dimension parity modulo `2`**: if every constituent has degree `1` or `2`, total dimension
is congruent modulo `2` to the total multiplicity of $1$-dimensional constituents. -/
public theorem sum_mul_deg_modEq_two_linear {ι : Type*} [Fintype ι] (deg mult : ι → ℕ)
    (hdeg : ∀ i, deg i = 1 ∨ deg i = 2) :
    (∑ i : ι, mult i * deg i) ≡
      (∑ i ∈ Finset.univ.filter (fun i ↦ deg i = 1), mult i) [MOD 2] := by
  rw [sum_mul_deg_eq_linear_add_two_mul_quad deg mult hdeg]
  exact Nat.modEq_iff_dvd.mpr
    ⟨-(∑ i ∈ Finset.univ.filter (fun i ↦ deg i = 2), mult i : ℤ), by push_cast; ring⟩

end DegreeParity

section NonVacuity

private example :
    IsLefschetzCurveAction 1
      (fun x : Multiplicative (ZMod 2 × ZMod 2) ↦
        if Multiplicative.toAdd x = (1, 0) ∨ Multiplicative.toAdd x = (0, 1) then 4 else 0)
      (fun x : Multiplicative (ZMod 2 × ZMod 2) ↦
        if (Multiplicative.toAdd x).fst + (Multiplicative.toAdd x).snd = 0 then (1 : ℂ)
        else -1) := by
  refine ⟨by norm_num, fun x hx ↦ ?_⟩
  obtain ⟨⟨a, b⟩, rfl⟩ : ∃ p : ZMod 2 × ZMod 2, Multiplicative.ofAdd p = x :=
    ⟨Multiplicative.toAdd x, rfl⟩
  fin_cases a <;> fin_cases b
  · exact absurd rfl hx
  · have h1 : (0 : ZMod 2) + 1 ≠ 0 := by decide
    change (if (0 : ZMod 2) + 1 = 0 then (1 : ℂ) else -1) +
        star (if (0 : ZMod 2) + 1 = 0 then (1 : ℂ) else -1) =
        2 - (if ((0 : ZMod 2), (1 : ZMod 2)) = (1, 0) ∨
          ((0 : ZMod 2), (1 : ZMod 2)) = (0, 1) then (4 : ℕ) else 0 : ℕ)
    simp only [h1, ↓reduceIte]
    norm_num
  · have h1 : (1 : ZMod 2) + 0 ≠ 0 := by decide
    change (if (1 : ZMod 2) + 0 = 0 then (1 : ℂ) else -1) +
        star (if (1 : ZMod 2) + 0 = 0 then (1 : ℂ) else -1) =
        2 - (if ((1 : ZMod 2), (0 : ZMod 2)) = (1, 0) ∨
          ((1 : ZMod 2), (0 : ZMod 2)) = (0, 1) then (4 : ℕ) else 0 : ℕ)
    simp only [h1, ↓reduceIte]
    norm_num
  · have h1 : (1 : ZMod 2) + 1 = 0 := by decide
    have h2 : ¬ (((1 : ZMod 2), (1 : ZMod 2)) = (1, 0) ∨
        ((1 : ZMod 2), (1 : ZMod 2)) = (0, 1)) := by decide
    change (if (1 : ZMod 2) + 1 = 0 then (1 : ℂ) else -1) +
        star (if (1 : ZMod 2) + 1 = 0 then (1 : ℂ) else -1) =
        2 - (if ((1 : ZMod 2), (1 : ZMod 2)) = (1, 0) ∨
          ((1 : ZMod 2), (1 : ZMod 2)) = (0, 1) then (4 : ℕ) else 0 : ℕ)
    simp only [h1, ↓reduceIte, h2]
    norm_num

private example :
    ¬ IsLefschetzCurveAction 1
      (fun _ : Multiplicative (ZMod 2 × ZMod 2) ↦ 0)
      (fun _ : Multiplicative (ZMod 2 × ZMod 2) ↦ (0 : ℂ)) := by
  intro h
  have h1 := h.apply_one
  norm_num at h1

private example :
    let deg : Fin 2 → ℕ := ![1, 2]
    let mult : Fin 2 → ℕ := ![3, 2]
    (∑ i : Fin 2, mult i * deg i) = 7 ∧
      (∑ i : Fin 2, mult i * deg i) ≡
        (∑ i ∈ Finset.univ.filter (fun i ↦ deg i = 1), mult i) [MOD 2] := by
  intro deg mult
  have hdeg : ∀ i : Fin 2, deg i = 1 ∨ deg i = 2 := by
    intro i
    fin_cases i <;> simp [deg]
  have hsum := sum_mul_deg_eq_linear_add_two_mul_quad deg mult hdeg
  have hmod := sum_mul_deg_modEq_two_linear deg mult hdeg
  refine ⟨?_, hmod⟩
  rw [hsum]
  decide

end NonVacuity

end PaperLib.AlgebraicGeometry.Curves.LefschetzTrace
