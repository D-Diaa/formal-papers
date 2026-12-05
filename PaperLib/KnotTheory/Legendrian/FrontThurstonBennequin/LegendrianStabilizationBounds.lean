/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Legendrian.FrontThurstonBennequin.NormalRulingBennequin
public import PaperLib.KnotTheory.Legendrian.FrontThurstonBennequin.NormalRulingInvariance

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Range
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Iterated Stabilizations, Kauffman Front Bounds, and Concrete Legendrian Classification

This module builds on `NormalRulingBennequin` and `NormalRulingInvariance` under standard Lean
axioms to establish iterated stabilization theory, front-resolution Kauffman upper bounds, and
concrete Legendrian knot classification witnesses:

* Iterated positive and negative cusp stabilizations (`iterPosStabilize`, `iterNegStabilize`,
  `iterStabilize`), exact `(tb, rot)` formulas, odd-parity invariance under stabilization, total
  ruling annihilation (`normalRulingCount_iterStabilize_eq_zero`), the Chekanov–Pushkar
  destabilization obstruction, and the infinite pairwise non-isotopic family of stabilized
  Legendrian unknots (`stabilizedUnknotFront`).
* Front-resolution Kauffman upper bound `kauffmanFrontUpperBound`, positive front diagrams
  (`IsPositiveFrontDiagram`), universal ruling Euler-difference upper bounds, ruling-polynomial
  vanishing above the Kauffman bound, and a unified Maslov-graded normal-ruling Bennequin
  corollary (`maslovGradedNormalRuling_implies_bennequin`).
* A concrete maximal-`tb` Legendrian figure-eight knot front witness (`maxTbFigureEightFront`) with
  `tb = -3`, `rot = 0`, `seifertFrontGenus = 1`, and explicit pairwise non-isotopy theorems across
  five canonical Legendrian knot front representatives.
-/

public section

namespace KnotTheory.LegendrianHyperbolicRandom

/-! ### Section 1: Iterated Stabilizations, Ruling Annihilation, and Unknot Classification -/

private theorem sliceAt_stabilize_aux (isPos : Bool) (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) :
    (D.events.take k ++ stabilizeZigZag isPos i ((D.sliceAt k)[i]'hi) ++
      D.events.drop k).take k = D.events.take k := by
  have hk : k ≤ D.events.length := by
    by_contra hlt
    have hempty : D.sliceAt k = [] := by
      simp [LegendrianFrontDiagram.sliceAt_def,
        List.take_of_length_le (by omega : D.events.length ≤ k), D.valid]
    rw [hempty, List.length_nil] at hi; exact Nat.not_lt_zero i hi
  have hlen : (D.events.take k).length = k := List.length_take_of_le hk
  rw [List.append_assoc, List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega)]

/-- Positive stabilization at slice `k` preserves the vertical strand slice `D.sliceAt k`. -/
@[simp] theorem sliceAt_posStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) : (posStabilize D k i hi).sliceAt k = D.sliceAt k := by
  nth_rw 1 [LegendrianFrontDiagram.sliceAt_def]
  rw [posStabilize_events, sliceAt_stabilize_aux true D k i hi,
    ← LegendrianFrontDiagram.sliceAt_def]

/-- Negative stabilization at slice `k` preserves the vertical strand slice `D.sliceAt k`. -/
@[simp] theorem sliceAt_negStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) : (negStabilize D k i hi).sliceAt k = D.sliceAt k := by
  nth_rw 1 [LegendrianFrontDiagram.sliceAt_def]
  rw [negStabilize_events, sliceAt_stabilize_aux false D k i hi,
    ← LegendrianFrontDiagram.sliceAt_def]

private def iterStabAux (isPos : Bool) (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) :
    ℕ → { D' : LegendrianFrontDiagram // D'.sliceAt k = D.sliceAt k }
  | 0 => ⟨D, rfl⟩
  | n + 1 =>
      let prev := iterStabAux isPos D k i hi n
      if h : isPos then
        ⟨posStabilize prev.1 k i (by rw [prev.2]; exact hi),
         (sliceAt_posStabilize prev.1 k i (by rw [prev.2]; exact hi)).trans prev.2⟩
      else
        ⟨negStabilize prev.1 k i (by rw [prev.2]; exact hi),
         (sliceAt_negStabilize prev.1 k i (by rw [prev.2]; exact hi)).trans prev.2⟩

/-- Apply `p` positive stabilizations `S_+^p` on strand `i` at interior slice `k`. -/
def iterPosStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) (p : ℕ) : LegendrianFrontDiagram :=
  (iterStabAux true D k i hi p).1

/-- Apply `q` negative stabilizations `S_-^q` on strand `i` at interior slice `k`. -/
def iterNegStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) (q : ℕ) : LegendrianFrontDiagram :=
  (iterStabAux false D k i hi q).1

/-- Iterated positive stabilization preserves the vertical strand slice `D.sliceAt k`. -/
@[simp] theorem sliceAt_iterPosStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) (p : ℕ) :
    (iterPosStabilize D k i hi p).sliceAt k = D.sliceAt k := (iterStabAux true D k i hi p).2

/-- Iterated negative stabilization preserves the vertical strand slice `D.sliceAt k`. -/
@[simp] theorem sliceAt_iterNegStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) (q : ℕ) :
    (iterNegStabilize D k i hi q).sliceAt k = D.sliceAt k := (iterStabAux false D k i hi q).2

@[simp] theorem iterPosStabilize_zero (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) :
    iterPosStabilize D k i hi 0 = D := by simp only [iterPosStabilize, iterStabAux]

theorem iterPosStabilize_succ (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) (p : ℕ) :
    iterPosStabilize D k i hi (p + 1) = posStabilize (iterPosStabilize D k i hi p) k i
      (by rw [sliceAt_iterPosStabilize]; exact hi) := by
  simp only [iterPosStabilize, iterStabAux, ↓reduceDIte]

@[simp] theorem iterNegStabilize_zero (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) :
    iterNegStabilize D k i hi 0 = D := by simp only [iterNegStabilize, iterStabAux]

theorem iterNegStabilize_succ (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) (q : ℕ) :
    iterNegStabilize D k i hi (q + 1) = negStabilize (iterNegStabilize D k i hi q) k i
      (by rw [sliceAt_iterNegStabilize]; exact hi) := by
  simp only [iterNegStabilize, iterStabAux, Bool.false_eq_true, ↓reduceDIte]

/-- Apply `p` positive and `q` negative stabilizations `S_-^q S_+^p` at interior slice `(k, i)`. -/
def iterStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) (p q : ℕ) : LegendrianFrontDiagram :=
  iterNegStabilize (iterPosStabilize D k i hi p) k i
    (by rw [sliceAt_iterPosStabilize]; exact hi) q

theorem iterStabilize_def (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) (p q : ℕ) :
    iterStabilize D k i hi p q = iterNegStabilize (iterPosStabilize D k i hi p) k i
      (by rw [sliceAt_iterPosStabilize]; exact hi) q := by simp only [iterStabilize]

/-- Mixed iterated stabilization preserves the vertical strand slice `D.sliceAt k`. -/
@[simp] theorem sliceAt_iterStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) (p q : ℕ) :
    (iterStabilize D k i hi p q).sliceAt k = D.sliceAt k := by
  simp only [iterStabilize, sliceAt_iterNegStabilize, sliceAt_iterPosStabilize]

@[simp] theorem iterStabilize_zero_right (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) (p : ℕ) :
    iterStabilize D k i hi p 0 = iterPosStabilize D k i hi p := by
  simp only [iterStabilize, iterNegStabilize_zero]

@[simp] theorem iterStabilize_zero_left (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) (q : ℕ) :
    iterStabilize D k i hi 0 q = iterNegStabilize D k i hi q := by
  simp only [iterStabilize, iterPosStabilize_zero]

/-- `p`-fold positive stabilization shifts `(tb, rot) ↦ (tb - p, rot + p)`. -/
theorem tb_rot_iterPosStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) (p : ℕ) :
    thurstonBennequinNumber (iterPosStabilize D k i hi p) = thurstonBennequinNumber D - p ∧
      rotationNumber (iterPosStabilize D k i hi p) = rotationNumber D + p := by
  induction p with
  | zero => simp
  | succ p ih =>
      rw [iterPosStabilize_succ]
      have := tb_rot_posStabilize (iterPosStabilize D k i hi p) k i
        (by rw [sliceAt_iterPosStabilize]; exact hi); omega

/-- `q`-fold negative stabilization shifts `(tb, rot) ↦ (tb - q, rot - q)`. -/
theorem tb_rot_iterNegStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) (q : ℕ) :
    thurstonBennequinNumber (iterNegStabilize D k i hi q) = thurstonBennequinNumber D - q ∧
      rotationNumber (iterNegStabilize D k i hi q) = rotationNumber D - q := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [iterNegStabilize_succ]
      have := tb_rot_negStabilize (iterNegStabilize D k i hi q) k i
        (by rw [sliceAt_iterNegStabilize]; exact hi); omega

/-- Iterated stabilization shifts `(tb, rot) ↦ (tb - (p + q), rot + p - q)`. -/
theorem tb_rot_iterStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) (p q : ℕ) :
    thurstonBennequinNumber (iterStabilize D k i hi p q) =
        thurstonBennequinNumber D - ((p : ℤ) + q) ∧
      rotationNumber (iterStabilize D k i hi p q) = rotationNumber D + p - q := by
  have hp := tb_rot_iterPosStabilize D k i hi p
  have hn := tb_rot_iterNegStabilize (iterPosStabilize D k i hi p) k i
    (by rw [sliceAt_iterPosStabilize]; exact hi) q
  rw [iterStabilize_def]; omega

private theorem odd_sub_two_mul {a b : ℤ} : Odd (a - 2 * b) ↔ Odd a :=
  ⟨fun ⟨m, hm⟩ => ⟨m + b, by omega⟩, fun ⟨m, hm⟩ => ⟨m - b, by omega⟩⟩

/-- Positive stabilization preserves the parity of `tb + rot`. -/
theorem odd_tb_add_rot_posStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) :
    Odd (thurstonBennequinNumber (posStabilize D k i hi) +
        rotationNumber (posStabilize D k i hi)) ↔
      Odd (thurstonBennequinNumber D + rotationNumber D) := by
  have h := tb_rot_posStabilize D k i hi
  rw [show thurstonBennequinNumber (posStabilize D k i hi) +
    rotationNumber (posStabilize D k i hi) = thurstonBennequinNumber D + rotationNumber D by omega]

/-- Negative stabilization preserves the parity of `tb + rot`. -/
theorem odd_tb_add_rot_negStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) :
    Odd (thurstonBennequinNumber (negStabilize D k i hi) +
        rotationNumber (negStabilize D k i hi)) ↔
      Odd (thurstonBennequinNumber D + rotationNumber D) := by
  have h := tb_rot_negStabilize D k i hi
  rw [show thurstonBennequinNumber (negStabilize D k i hi) +
    rotationNumber (negStabilize D k i hi) =
    thurstonBennequinNumber D + rotationNumber D - 2 * 1 by omega]
  exact odd_sub_two_mul

/-- Arbitrary iterated stabilization preserves the parity of `tb + rot`. -/
theorem odd_tb_add_rot_iterStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) (p q : ℕ) :
    Odd (thurstonBennequinNumber (iterStabilize D k i hi p q) +
        rotationNumber (iterStabilize D k i hi p q)) ↔
      Odd (thurstonBennequinNumber D + rotationNumber D) := by
  have h := tb_rot_iterStabilize D k i hi p q
  rw [show thurstonBennequinNumber (iterStabilize D k i hi p q) +
    rotationNumber (iterStabilize D k i hi p q) =
    thurstonBennequinNumber D + rotationNumber D - 2 * (q : ℤ) by omega]
  exact odd_sub_two_mul

/-- Any positively or negatively stabilized Legendrian front diagram admits no normal ruling. -/
theorem not_isNormalRuling_iterStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) {p q : ℕ} (hpq : 0 < p + q) (switches : List Bool) :
    ¬ IsNormalRuling (iterStabilize D k i hi p q) switches := by
  cases q with
  | zero =>
      obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hpq.ne')
      rw [iterStabilize_zero_right, iterPosStabilize_succ]
      exact not_isNormalRuling_posStabilize _ k i _ switches
  | succ q' =>
      rw [iterStabilize_def, iterNegStabilize_succ]
      exact not_isNormalRuling_negStabilize _ k i _ switches

/-- Total ungraded normal ruling count vanishes after any nontrivial stabilization. -/
theorem normalRulingCount_iterStabilize_eq_zero (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) {p q : ℕ} (hpq : 0 < p + q) :
    normalRulingCount (iterStabilize D k i hi p q) = 0 := by
  by_contra hne
  rcases (normalRulingCount_pos_iff_exists _).mp (Nat.pos_of_ne_zero hne) with ⟨sw, hsw⟩
  exact not_isNormalRuling_iterStabilize D k i hi hpq sw hsw

/-- Total oriented normal ruling count vanishes after any nontrivial stabilization. -/
theorem orientedNormalRulingCount_iterStabilize_eq_zero (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) {p q : ℕ} (hpq : 0 < p + q) :
    orientedNormalRulingCount (iterStabilize D k i hi p q) = 0 := by
  by_contra hne
  rcases (orientedNormalRulingCount_pos_iff_exists _).mp (Nat.pos_of_ne_zero hne) with ⟨sw, hsw⟩
  exact not_isNormalRuling_iterStabilize D k i hi hpq sw hsw.isNormalRuling

/-- Every ungraded ruling polynomial coefficient vanishes after any nontrivial stabilization. -/
theorem ungradedRulingPolyCoeff_iterStabilize_eq_zero (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) {p q : ℕ} (hpq : 0 < p + q) (j : ℤ) :
    ungradedRulingPolyCoeff (iterStabilize D k i hi p q) j = 0 := by
  have hc := normalRulingCount_iterStabilize_eq_zero D k i hi hpq
  rw [normalRulingCount_def, List.length_eq_zero_iff] at hc; simp [ungradedRulingPolyCoeff_def, hc]

/-- Every oriented ruling polynomial coefficient vanishes after any nontrivial stabilization. -/
theorem orientedRulingPolyCoeff_iterStabilize_eq_zero (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) {p q : ℕ} (hpq : 0 < p + q) (j : ℤ) :
    orientedRulingPolyCoeff (iterStabilize D k i hi p q) j = 0 := by
  have hc := orientedNormalRulingCount_iterStabilize_eq_zero D k i hi hpq
  rw [orientedNormalRulingCount_def, List.length_eq_zero_iff] at hc
  simp [orientedRulingPolyCoeff_def, hc]

/-- Chekanov–Pushkar destabilization obstruction for positive stabilization. -/
theorem not_legendrianFrontIsotopic_posStabilize_of_normalRulingCount_pos
    {D₁ D₂ : LegendrianFrontDiagram} {k i : ℕ} {hi : i < (D₂.sliceAt k).length}
    (hcnt : 0 < normalRulingCount D₁) :
    ¬ LegendrianFrontIsotopic D₁ (posStabilize D₂ k i hi) := fun hiso => by
  have heq := normalRulingCount_legendrianFrontIsotopic_inv hiso
  rw [normalRulingCount_posStabilize D₂ k i hi] at heq; omega

/-- Chekanov–Pushkar destabilization obstruction for negative stabilization. -/
theorem not_legendrianFrontIsotopic_negStabilize_of_normalRulingCount_pos
    {D₁ D₂ : LegendrianFrontDiagram} {k i : ℕ} {hi : i < (D₂.sliceAt k).length}
    (hcnt : 0 < normalRulingCount D₁) :
    ¬ LegendrianFrontIsotopic D₁ (negStabilize D₂ k i hi) := fun hiso => by
  have heq := normalRulingCount_legendrianFrontIsotopic_inv hiso
  rw [normalRulingCount_negStabilize D₂ k i hi] at heq; omega

/-- Chekanov–Pushkar destabilization obstruction for nontrivial iterated stabilization. -/
theorem not_legendrianFrontIsotopic_iterStabilize_of_normalRulingCount_pos
    {D₁ D₂ : LegendrianFrontDiagram} {k i : ℕ} {hi : i < (D₂.sliceAt k).length}
    {p q : ℕ} (hpq : 0 < p + q) (hcnt : 0 < normalRulingCount D₁) :
    ¬ LegendrianFrontIsotopic D₁ (iterStabilize D₂ k i hi p q) := fun hiso => by
  have heq := normalRulingCount_legendrianFrontIsotopic_inv hiso
  rw [normalRulingCount_iterStabilize_eq_zero D₂ k i hi hpq] at heq; omega

/-- Destabilization obstruction from an explicit normal ruling of `D₁` (positive stabilization). -/
theorem not_legendrianFrontIsotopic_posStabilize_of_isNormalRuling
    {D₁ D₂ : LegendrianFrontDiagram} {sw : List Bool} {k i : ℕ} {hi : i < (D₂.sliceAt k).length}
    (hrul : IsNormalRuling D₁ sw) : ¬ LegendrianFrontIsotopic D₁ (posStabilize D₂ k i hi) :=
  not_legendrianFrontIsotopic_posStabilize_of_normalRulingCount_pos
    ((normalRulingCount_pos_iff_exists D₁).mpr ⟨sw, hrul⟩)

/-- Destabilization obstruction from an explicit normal ruling of `D₁` (negative stabilization). -/
theorem not_legendrianFrontIsotopic_negStabilize_of_isNormalRuling
    {D₁ D₂ : LegendrianFrontDiagram} {sw : List Bool} {k i : ℕ} {hi : i < (D₂.sliceAt k).length}
    (hrul : IsNormalRuling D₁ sw) : ¬ LegendrianFrontIsotopic D₁ (negStabilize D₂ k i hi) :=
  not_legendrianFrontIsotopic_negStabilize_of_normalRulingCount_pos
    ((normalRulingCount_pos_iff_exists D₁).mpr ⟨sw, hrul⟩)

/-- Destabilization obstruction from an explicit normal ruling of `D₁` (iterated stabilization). -/
theorem not_legendrianFrontIsotopic_iterStabilize_of_isNormalRuling
    {D₁ D₂ : LegendrianFrontDiagram} {sw : List Bool} {k i : ℕ} {hi : i < (D₂.sliceAt k).length}
    {p q : ℕ} (hpq : 0 < p + q) (hrul : IsNormalRuling D₁ sw) :
    ¬ LegendrianFrontIsotopic D₁ (iterStabilize D₂ k i hi p q) :=
  not_legendrianFrontIsotopic_iterStabilize_of_normalRulingCount_pos hpq
    ((normalRulingCount_pos_iff_exists D₁).mpr ⟨sw, hrul⟩)

private theorem standardUnknotFront_sliceAt_one_pos :
    0 < (standardUnknotFront.sliceAt 1).length := by
  have h : standardUnknotFront.sliceAt 1 = [.left, .right] :=
    Option.some.inj ((standardUnknotFront.runFrontEvents_take 1).symm.trans rfl)
  rw [h]; decide

/-- Infinite two-parameter family of `(p, q)`-stabilized Legendrian unknot front diagrams. -/
def stabilizedUnknotFront (p q : ℕ) : LegendrianFrontDiagram :=
  iterStabilize standardUnknotFront 1 0 standardUnknotFront_sliceAt_one_pos p q

theorem stabilizedUnknotFront_def (p q : ℕ) (h : 0 < (standardUnknotFront.sliceAt 1).length) :
    stabilizedUnknotFront p q = iterStabilize standardUnknotFront 1 0 h p q := by
  simp only [stabilizedUnknotFront]

/-- Exact `(tb, rot)` invariants of `stabilizedUnknotFront p q`. -/
theorem tb_rot_stabilizedUnknotFront (p q : ℕ) :
    thurstonBennequinNumber (stabilizedUnknotFront p q) = -1 - ((p : ℤ) + q) ∧
      rotationNumber (stabilizedUnknotFront p q) = (p : ℤ) - q := by
  have h := tb_rot_iterStabilize standardUnknotFront 1 0 standardUnknotFront_sliceAt_one_pos p q
  have hu := standardUnknotFront_invariants
  rw [stabilizedUnknotFront_def p q standardUnknotFront_sliceAt_one_pos, h.1, h.2, hu.1, hu.2.1]
  omega

/-- Every nontrivially stabilized unknot `stabilizedUnknotFront p q` has zero normal rulings. -/
theorem normalRulingCount_stabilizedUnknotFront_eq_zero {p q : ℕ} (hpq : 0 < p + q) :
    normalRulingCount (stabilizedUnknotFront p q) = 0 :=
  normalRulingCount_iterStabilize_eq_zero standardUnknotFront 1 0
    standardUnknotFront_sliceAt_one_pos hpq

/-- Pairwise Legendrian non-isotopy of `stabilizedUnknotFront p q`. -/
theorem eq_of_legendrianFrontIsotopic_stabilizedUnknotFront {p₁ q₁ p₂ q₂ : ℕ}
    (h : LegendrianFrontIsotopic (stabilizedUnknotFront p₁ q₁) (stabilizedUnknotFront p₂ q₂)) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hinv := tb_rot_legendrianFrontIsotopic_inv h
  have h1 := tb_rot_stabilizedUnknotFront p₁ q₁; have h2 := tb_rot_stabilizedUnknotFront p₂ q₂
  omega

/-! ### Section 2: Front-Resolution Kauffman / Ruling-Polynomial Upper Bounds -/

/-- Front-resolution Kauffman upper bound `c(D) - r(D)` on `tb(D)` and ruling Euler differences. -/
@[expose] def kauffmanFrontUpperBound (D : LegendrianFrontDiagram) : ℤ :=
  (frontCrossingCount D : ℤ) - (frontRightCuspCount D : ℤ)

theorem kauffmanFrontUpperBound_def (D : LegendrianFrontDiagram) :
    kauffmanFrontUpperBound D = (frontCrossingCount D : ℤ) - (frontRightCuspCount D : ℤ) := rfl

/-- A Legendrian front diagram is positive if its writhe equals its crossing count. -/
@[expose] def IsPositiveFrontDiagram (D : LegendrianFrontDiagram) : Prop :=
  frontWrithe D = (frontCrossingCount D : ℤ)

theorem isPositiveFrontDiagram_def (D : LegendrianFrontDiagram) :
    IsPositiveFrontDiagram D ↔ frontWrithe D = (frontCrossingCount D : ℤ) := Iff.rfl

private theorem frontWritheAux_le_crossingCount_aux (s : List FrontStrandDir)
    (es : List FrontEvent) : frontWritheAux s es ≤ (frontCrossingCountList es : ℤ) := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
      cases e with
      | leftCusp pos u | rightCusp pos u =>
          simp only [frontWritheAux_cons_leftCusp, frontWritheAux_cons_rightCusp,
            frontCrossingCountList_cons_leftCusp, frontCrossingCountList_cons_rightCusp]
          cases stepFrontSlice s _ <;> [simp; exact ih _]
      | crossing pos =>
          simp only [frontWritheAux_cons_crossing, frontCrossingCountList_cons_crossing]
          cases hs : stepFrontSlice s (.crossing pos) with
          | none => simp; omega
          | some s' =>
              have htail := ih s'
              cases h1 : s[pos]? <;> cases h2 : s[pos + 1]? <;>
                simp [stepFrontSlice_crossing, h1, h2] at hs
              rename_i a b
              have hcs : frontCrossingSign a b ≤ 1 := by cases a <;> cases b <;> decide
              push_cast; linarith

private theorem frontWritheAux_eq_crossingCount_iff {s s' : List FrontStrandDir}
    {es : List FrontEvent} (h : runFrontEvents s es = some s') :
    frontWritheAux s es = (frontCrossingCountList es : ℤ) ↔
      ∀ k pos, es[k]? = some (.crossing pos) →
        ∃ d, ((runFrontEvents s (es.take k)).getD [])[pos]? = some d ∧
          ((runFrontEvents s (es.take k)).getD [])[pos + 1]? = some d := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
      rcases run_split_one_step h with ⟨s₁, hstep, htail⟩
      have hiff := ih htail; have htail_le := frontWritheAux_le_crossingCount_aux s₁ es
      have hshift : (∀ k pos, (e :: es)[k]? = some (.crossing pos) →
            ∃ d, ((runFrontEvents s ((e :: es).take k)).getD [])[pos]? = some d ∧
              ((runFrontEvents s ((e :: es).take k)).getD [])[pos + 1]? = some d) ↔
          ((∀ pos, e = .crossing pos → ∃ d, s[pos]? = some d ∧ s[pos + 1]? = some d) ∧
            ∀ k pos, es[k]? = some (.crossing pos) →
              ∃ d, ((runFrontEvents s₁ (es.take k)).getD [])[pos]? = some d ∧
                ((runFrontEvents s₁ (es.take k)).getD [])[pos + 1]? = some d) :=
        ⟨fun hall => ⟨fun pos he => by simpa using hall 0 pos (by simp [he]),
            fun k pos hk => by simpa [runFrontEvents_cons, hstep] using hall (k + 1) pos hk⟩,
         fun ⟨h0, hrest⟩ k pos hk => match k with
           | 0 => by simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
                     simpa using h0 pos hk
           | k' + 1 => by simp only [List.getElem?_cons_succ] at hk
                          simpa [runFrontEvents_cons, hstep] using hrest k' pos hk⟩
      rw [hshift]
      cases e with
      | leftCusp pos u | rightCusp pos u =>
          simp only [frontWritheAux_cons_leftCusp, frontWritheAux_cons_rightCusp,
            frontCrossingCountList_cons_leftCusp, frontCrossingCountList_cons_rightCusp, hstep]
          rw [hiff]; exact ⟨fun hall => ⟨(fun _ he => by cases he), hall⟩, fun ⟨_, hall⟩ => hall⟩
      | crossing pos =>
          have hstep' := hstep; rw [stepFrontSlice_crossing] at hstep'
          cases ha : s[pos]? <;> cases hb : s[pos + 1]? <;> simp [ha, hb] at hstep'
          rename_i a b
          simp only [frontWritheAux_cons_crossing, frontCrossingCountList_cons_crossing,
            hstep, ha, hb, Nat.cast_add, Nat.cast_one]; rw [← hiff]
          by_cases hab : a = b
          · subst hab; simp only [frontCrossingSign_self]
            exact ⟨fun _ => ⟨fun _ hp => by cases hp; exact ⟨a, ha, hb⟩, by linarith⟩,
              fun ⟨_, _⟩ => by linarith⟩
          · have hneg : frontCrossingSign a b = -1 := by
              cases a <;> cases b <;> simp_all [frontCrossingSign_def]
            rw [hneg]; refine ⟨fun _ => by linarith, fun ⟨h0, _⟩ => ?_⟩
            rcases h0 pos rfl with ⟨d, hd1, hd2⟩
            rw [ha, Option.some.injEq] at hd1; rw [hb, Option.some.injEq] at hd2
            exact absurd (hd1.trans hd2.symm) hab

/-- Equivalence between `IsPositiveFrontDiagram D` and every crossing slice having equal strand
orientations. -/
theorem isPositiveFrontDiagram_iff_forall_crossing_positive (D : LegendrianFrontDiagram) :
    IsPositiveFrontDiagram D ↔
      ∀ k pos, D.events[k]? = some (.crossing pos) →
        ∃ d, (D.sliceAt k)[pos]? = some d ∧ (D.sliceAt k)[pos + 1]? = some d := by
  simpa only [IsPositiveFrontDiagram, frontWrithe_def, frontCrossingCount_def,
    LegendrianFrontDiagram.sliceAt_def] using frontWritheAux_eq_crossingCount_iff D.valid

/-- Front Kauffman upper bound: `tb(D) ≤ kauffmanFrontUpperBound D`. -/
theorem thurstonBennequinNumber_le_kauffmanFrontUpperBound (D : LegendrianFrontDiagram) :
    thurstonBennequinNumber D ≤ kauffmanFrontUpperBound D :=
  thurstonBennequinNumber_le_crossing_sub_rightCusp D

private theorem runNormalRuling_switches_length {oriented : Bool} {s : List FrontStrandDir}
    {p p' : List ℕ} {es : List FrontEvent} {sws : List Bool}
    (h : runNormalRuling oriented s p es sws = some p') :
    sws.length = frontCrossingCountList es := by
  induction es generalizing s p sws with
  | nil => cases sws with | nil => simp | cons _ _ => simp at h
  | cons e es ih =>
      cases e with
      | leftCusp pos u =>
          simp only [runNormalRuling_leftCusp] at h
          cases hs : stepFrontSlice s (.leftCusp pos u) <;> simp only [hs] at h <;>
            [cases h; simpa using ih h]
      | rightCusp pos u =>
          simp only [runNormalRuling_rightCusp] at h
          cases hs : stepFrontSlice s (.rightCusp pos u) <;> cases hp : pairingRightCusp pos p <;>
            simp only [hs, hp] at h <;> try cases h
          simpa using ih h
      | crossing pos =>
          cases sws with
          | nil => simp at h
          | cons sw rest =>
              simp only [runNormalRuling_crossing_cons] at h
              cases hs : stepFrontSlice s (.crossing pos) <;>
                cases hp : stepCrossingPairing oriented s p pos sw <;>
                simp only [hs, hp] at h <;> try cases h
              simp [ih h]

/-- In any normal ruling, the switch count is at most the total crossing count of `D`. -/
theorem IsNormalRuling.rulingSwitchCount_le_crossingCount {D : LegendrianFrontDiagram}
    {switches : List Bool} (h : IsNormalRuling D switches) :
    rulingSwitchCount switches ≤ frontCrossingCount D := by
  rw [isNormalRuling_def] at h
  have := runNormalRuling_switches_length h; have := List.count_le_length (l := switches) (a :=
    true)
  rw [rulingSwitchCount_def, frontCrossingCount_def]; omega

/-- Every normal ruling (graded or ungraded) satisfies `rulingEulerDiff D sw ≤ c(D) - r(D)`. -/
theorem rulingEulerDiff_le_kauffmanFrontUpperBound {D : LegendrianFrontDiagram}
    {switches : List Bool} (h : IsNormalRuling D switches) :
    rulingEulerDiff D switches ≤ kauffmanFrontUpperBound D := by
  have := h.rulingSwitchCount_le_crossingCount
  rw [rulingEulerDiff_def, kauffmanFrontUpperBound_def]; omega

/-- Every ungraded ruling polynomial coefficient above `kauffmanFrontUpperBound D` vanishes. -/
theorem ungradedRulingPolyCoeff_eq_zero_of_gt_kauffmanFrontUpperBound
    {D : LegendrianFrontDiagram} {j : ℤ} (hj : kauffmanFrontUpperBound D < j) :
    ungradedRulingPolyCoeff D j = 0 := by
  rw [ungradedRulingPolyCoeff_def, List.countP_eq_zero]; intro sw hsw
  have := rulingEulerDiff_le_kauffmanFrontUpperBound ((mem_normalRulings_iff D sw).mp hsw)
  simp only [decide_eq_true_eq]; omega

/-- Every oriented ruling polynomial coefficient above `kauffmanFrontUpperBound D` vanishes. -/
theorem orientedRulingPolyCoeff_eq_zero_of_gt_kauffmanFrontUpperBound
    {D : LegendrianFrontDiagram} {j : ℤ} (hj : kauffmanFrontUpperBound D < j) :
    orientedRulingPolyCoeff D j = 0 := by
  rw [orientedRulingPolyCoeff_def, List.countP_eq_zero]; intro sw hsw
  have := rulingEulerDiff_le_kauffmanFrontUpperBound
    ((mem_orientedNormalRulings_iff D sw).mp hsw).isNormalRuling
  simp only [decide_eq_true_eq]; omega

/-- Positive front diagrams attain `tb(D) = kauffmanFrontUpperBound D`. -/
theorem thurstonBennequinNumber_eq_kauffmanFrontUpperBound {D : LegendrianFrontDiagram}
    (h : IsPositiveFrontDiagram D) : thurstonBennequinNumber D = kauffmanFrontUpperBound D := by
  rw [thurstonBennequinNumber_def, h, kauffmanFrontUpperBound_def]

/-- For a positive front diagram, every normal ruling has `rulingEulerDiff D sw ≤ tb(D)`. -/
theorem rulingEulerDiff_le_tb_of_positiveFront {D : LegendrianFrontDiagram}
    {switches : List Bool} (hpos : IsPositiveFrontDiagram D) (hrul : IsNormalRuling D switches) :
    rulingEulerDiff D switches ≤ thurstonBennequinNumber D := by
  rw [thurstonBennequinNumber_eq_kauffmanFrontUpperBound hpos]
  exact rulingEulerDiff_le_kauffmanFrontUpperBound hrul

private theorem length_eq_sum_countP_euler (D : LegendrianFrontDiagram) (L : List (List Bool))
    (hL : ∀ sw ∈ L, rulingSwitchCount sw ≤ frontCrossingCount D) :
    L.length = ∑ k ∈ Finset.range (frontCrossingCount D + 1),
      L.countP fun sw => decide (rulingEulerDiff D sw = (k : ℤ) - (frontRightCuspCount D : ℤ)) := by
  induction L with
  | nil => simp
  | cons sw rest ih =>
      have hlt : rulingSwitchCount sw < frontCrossingCount D + 1 :=
        Nat.lt_succ_of_le (hL sw (.head _))
      rw [List.length_cons, ih fun x hx => hL x (.tail _ hx)]
      have hcons : ∀ k ∈ Finset.range (frontCrossingCount D + 1),
          (sw :: rest).countP (fun x =>
            decide (rulingEulerDiff D x = (k : ℤ) - (frontRightCuspCount D : ℤ))) =
            rest.countP (fun x =>
              decide (rulingEulerDiff D x = (k : ℤ) - (frontRightCuspCount D : ℤ))) +
              if rulingSwitchCount sw = k then 1 else 0 := fun k _ => by
        simp only [List.countP_cons, decide_eq_true_eq,
          show rulingEulerDiff D sw = (k : ℤ) - (frontRightCuspCount D : ℤ) ↔
            rulingSwitchCount sw = k by rw [rulingEulerDiff_def]; omega]
      rw [Finset.sum_congr rfl hcons, Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp [Finset.mem_range.mpr hlt]

/-- A front diagram has zero oriented normal ruling count iff every oriented ruling polynomial
coefficient in `[-r(D), c(D) - r(D)]` vanishes. -/
theorem orientedNormalRulingCount_eq_zero_iff_forall_le (D : LegendrianFrontDiagram) :
    orientedNormalRulingCount D = 0 ↔
      ∀ k : ℕ, k ≤ frontCrossingCount D →
        orientedRulingPolyCoeff D ((k : ℤ) - (frontRightCuspCount D : ℤ)) = 0 := by
  have hsum := length_eq_sum_countP_euler D (orientedNormalRulings D) fun sw hsw =>
    ((mem_orientedNormalRulings_iff D sw).mp hsw).isNormalRuling.rulingSwitchCount_le_crossingCount
  simp only [orientedNormalRulingCount_def, orientedRulingPolyCoeff_def, hsum,
    Finset.sum_eq_zero_iff, Finset.mem_range, Nat.lt_succ_iff]

/-- Unified Bennequin, Seifert, and Maslov-graded normal ruling theorem for Legendrian knots. -/
theorem maslovGradedNormalRuling_implies_bennequin {D : LegendrianFrontDiagram}
    {μ : FrontMaslovPotential D} {switches : List Bool}
    (h : IsMaslovGradedNormalRuling D μ switches) (hknot : frontComponentCount D = 1) :
    rotationNumber D = 0 ∧
      thurstonBennequinNumber D + |rotationNumber D| ≤ 2 * seifertFrontGenus D - 1 ∧
      rulingEulerDiff D switches = 2 * rulingGenus D switches - 1 ∧
      rulingGenus D switches ≤ seifertFrontGenus D ∧ 0 < orientedNormalRulingCount D := by
  have hori := h.isOrientedNormalRuling
  have hben := chekanovNormalRuling_implies_bennequin hori hknot
  exact ⟨hben.1, hben.2.1, hben.2.2.1, hben.2.2.2,
    (orientedNormalRulingCount_pos_iff_exists D).mpr ⟨switches, hori⟩⟩

/-! ### Section 3: Concrete Legendrian Figure-Eight Witness and Pairwise Non-Isotopy -/

/-- Maximal-`tb` Legendrian figure-eight knot (`4_1`) front diagram (`tb = -3`, `rot = 0`,
`comp = 1`, `g_S = 1`, unique oriented normal ruling `[false, true, false, true]` of degree `-1`,
and two ungraded normal rulings realizing degrees `-1` and `+1`). -/
@[expose] def maxTbFigureEightFront : LegendrianFrontDiagram where
  events :=
    [.leftCusp 0 false, .leftCusp 0 false, .crossing 1, .leftCusp 0 true, .crossing 1,
     .crossing 3, .rightCusp 2 true, .crossing 1, .rightCusp 0 false, .rightCusp 0 true]
  valid := rfl

/-- Exact invariants of `maxTbFigureEightFront` including Seifert genus, Kauffman sharpness, and
Maslov-graded normal ruling witness. -/
theorem maxTbFigureEightFront_invariants :
    thurstonBennequinNumber maxTbFigureEightFront = -3 ∧
      rotationNumber maxTbFigureEightFront = 0 ∧
      frontComponentCount maxTbFigureEightFront = 1 ∧
      seifertCircleCount maxTbFigureEightFront = 3 ∧
      seifertFrontGenus maxTbFigureEightFront = 1 ∧
      kauffmanFrontUpperBound maxTbFigureEightFront = 1 ∧
      ¬ IsPositiveFrontDiagram maxTbFigureEightFront ∧
      orientedNormalRulingCount maxTbFigureEightFront = 1 ∧
      orientedRulingPolyCoeff maxTbFigureEightFront (-1) = 1 ∧
      normalRulingCount maxTbFigureEightFront = 2 ∧
      ungradedRulingPolyCoeff maxTbFigureEightFront 1 = 1 ∧
      rulingEulerDiff maxTbFigureEightFront [true, true, true, true] =
        kauffmanFrontUpperBound maxTbFigureEightFront ∧
      IsMaslovGradedNormalRuling maxTbFigureEightFront ⟨[0, 0, -1], by decide⟩
        [false, true, false, true] := by
  have hcomp : frontComponentCount maxTbFigureEightFront = 1 := by
    simp [frontComponentCount_def, maxTbFigureEightFront, runArcs_cons, stepArcs_leftCusp,
      stepArcs_rightCusp, stepArcs_crossing, unshift2_def, swapAdj_def]
  have hseif : seifertCircleCount maxTbFigureEightFront = 3 := by
    simp [seifertCircleCount_def, frontComponentCount_def, orientedResolution_events,
      maxTbFigureEightFront, stepFrontSlice_leftCusp, stepFrontSlice_rightCusp,
      stepFrontSlice_crossing, runArcs_cons, stepArcs_leftCusp, stepArcs_rightCusp,
      shiftUp2_def, unshift2_def]
  have hori : orientedNormalRulings maxTbFigureEightFront = [[false, true, false, true]] := by
    simp [orientedNormalRulings_def, maxTbFigureEightFront, normalRulingsAux_nil,
      normalRulingsAux_leftCusp, normalRulingsAux_rightCusp, normalRulingsAux_crossing,
      stepFrontSlice_leftCusp, stepFrontSlice_rightCusp, stepFrontSlice_crossing,
      pairingLeftCusp_def, pairingRightCusp_def, stepCrossingPairing_def, pairingPass_def,
      isNormalSwitch_def, swapAdj_def]
  have hung : normalRulings maxTbFigureEightFront =
      [[false, true, false, true], [true, true, true, true]] := by
    simp [normalRulings_def, maxTbFigureEightFront, normalRulingsAux_nil,
      normalRulingsAux_leftCusp, normalRulingsAux_rightCusp, normalRulingsAux_crossing,
      stepFrontSlice_leftCusp, stepFrontSlice_rightCusp, stepFrontSlice_crossing,
      pairingLeftCusp_def, pairingRightCusp_def, stepCrossingPairing_def, pairingPass_def,
      isNormalSwitch_def, swapAdj_def]
  have hmas : IsMaslovGradedNormalRuling maxTbFigureEightFront ⟨[0, 0, -1], by decide⟩
      [false, true, false, true] := by
    have hlc : ∀ s μ p pos u es m ms sws,
        runMaslovNormalRuling s μ p (.leftCusp pos u :: es) (m :: ms) sws =
          if m % 2 = (if u then 1 else 0) then
            match stepFrontSlice s (.leftCusp pos u) with
            | some s' => runMaslovNormalRuling s' (μ.take pos ++ [m, m + 1] ++ μ.drop pos)
                (pairingLeftCusp pos p) es ms sws
            | none => none
          else none := fun _ _ _ _ _ _ _ _ _ => rfl
    have hrc : ∀ s μ p pos u es ms sws,
        runMaslovNormalRuling s μ p (.rightCusp pos u :: es) ms sws =
          match stepFrontSlice s (.rightCusp pos u), μ[pos]?, μ[pos + 1]?,
              pairingRightCusp pos p with
          | some s', some a, some b, some p' =>
              if b = a + 1 then
                runMaslovNormalRuling s' (μ.take pos ++ μ.drop (pos + 2)) p' es ms sws
              else none
          | _, _, _, _ => none := fun _ _ _ _ _ _ _ _ => rfl
    have hcr : ∀ s μ p pos es ms sw sws,
        runMaslovNormalRuling s μ p (.crossing pos :: es) ms (sw :: sws) =
          match stepFrontSlice s (.crossing pos), μ[pos]?, μ[pos + 1]? with
          | some s', some a, some b =>
              if sw && !(a == b) then none
              else
                match stepCrossingPairing false s p pos sw with
                | some p' =>
                    runMaslovNormalRuling s' (μ.take pos ++ [b, a] ++ μ.drop (pos + 2)) p' es ms sws
                | none => none
          | _, _, _ => none := fun _ _ _ _ _ _ _ _ => rfl
    have hnil : ∀ s μ p, runMaslovNormalRuling s μ p [] [] [] = some p := fun _ _ _ => rfl
    simp [isMaslovGradedNormalRuling_def, maxTbFigureEightFront, hlc, hrc, hcr, hnil,
      stepFrontSlice_leftCusp, stepFrontSlice_rightCusp, stepFrontSlice_crossing,
      pairingLeftCusp_def, pairingRightCusp_def, stepCrossingPairing_def, pairingPass_def,
      isNormalSwitch_def, swapAdj_def]
  refine ⟨rfl, rfl, hcomp, hseif, by rw [seifertFrontGenus_def, hcomp, hseif]; rfl, rfl,
    by rw [isPositiveFrontDiagram_def]; decide, ?_, ?_, ?_, ?_, rfl, hmas⟩
  · simp [orientedNormalRulingCount_def, hori]
  · rw [orientedRulingPolyCoeff_def, hori]
    simp [rulingEulerDiff_def, frontRightCuspCount_def, frontRightCuspCountList_def,
      maxTbFigureEightFront]
  · simp [normalRulingCount_def, hung]
  · rw [ungradedRulingPolyCoeff_def, hung]
    simp [rulingEulerDiff_def, frontRightCuspCount_def, frontRightCuspCountList_def,
      maxTbFigureEightFront]

private theorem not_iso_tb {D₁ D₂ : LegendrianFrontDiagram}
    (h : thurstonBennequinNumber D₁ ≠ thurstonBennequinNumber D₂) :
    ¬ LegendrianFrontIsotopic D₁ D₂ := fun hiso => h (tb_rot_legendrianFrontIsotopic_inv hiso).1

private theorem not_iso_rot {D₁ D₂ : LegendrianFrontDiagram}
    (h : rotationNumber D₁ ≠ rotationNumber D₂) : ¬ LegendrianFrontIsotopic D₁ D₂ :=
  fun hiso => h (tb_rot_legendrianFrontIsotopic_inv hiso).2

private theorem tb_u : thurstonBennequinNumber standardUnknotFront = -1 := rfl

private theorem tb_p : thurstonBennequinNumber posStabilizedUnknotFront = -2 :=
  stabilizedUnknotFront_invariants.1

private theorem tb_n : thurstonBennequinNumber negStabilizedUnknotFront = -2 :=
  stabilizedUnknotFront_invariants.2.2.2.1

private theorem tb_t : thurstonBennequinNumber maxTbRightTrefoilFront = 1 := rfl

private theorem tb_f : thurstonBennequinNumber maxTbFigureEightFront = -3 := rfl

private theorem rot_p : rotationNumber posStabilizedUnknotFront = 1 :=
  stabilizedUnknotFront_invariants.2.1

private theorem rot_n : rotationNumber negStabilizedUnknotFront = -1 :=
  stabilizedUnknotFront_invariants.2.2.2.2.1

theorem standardUnknotFront_not_isotopic_posStabilizedUnknotFront :
    ¬ LegendrianFrontIsotopic standardUnknotFront posStabilizedUnknotFront :=
  not_iso_tb (by rw [tb_u, tb_p]; norm_num)

theorem standardUnknotFront_not_isotopic_negStabilizedUnknotFront :
    ¬ LegendrianFrontIsotopic standardUnknotFront negStabilizedUnknotFront :=
  not_iso_tb (by rw [tb_u, tb_n]; norm_num)

theorem standardUnknotFront_not_isotopic_maxTbRightTrefoilFront :
    ¬ LegendrianFrontIsotopic standardUnknotFront maxTbRightTrefoilFront :=
  not_iso_tb (by rw [tb_u, tb_t]; norm_num)

theorem standardUnknotFront_not_isotopic_maxTbFigureEightFront :
    ¬ LegendrianFrontIsotopic standardUnknotFront maxTbFigureEightFront :=
  not_iso_tb (by rw [tb_u, tb_f]; norm_num)

theorem posStabilizedUnknotFront_not_isotopic_negStabilizedUnknotFront :
    ¬ LegendrianFrontIsotopic posStabilizedUnknotFront negStabilizedUnknotFront :=
  not_iso_rot (by rw [rot_p, rot_n]; norm_num)

theorem posStabilizedUnknotFront_not_isotopic_maxTbRightTrefoilFront :
    ¬ LegendrianFrontIsotopic posStabilizedUnknotFront maxTbRightTrefoilFront :=
  not_iso_tb (by rw [tb_p, tb_t]; norm_num)

theorem posStabilizedUnknotFront_not_isotopic_maxTbFigureEightFront :
    ¬ LegendrianFrontIsotopic posStabilizedUnknotFront maxTbFigureEightFront :=
  not_iso_tb (by rw [tb_p, tb_f]; norm_num)

theorem negStabilizedUnknotFront_not_isotopic_maxTbRightTrefoilFront :
    ¬ LegendrianFrontIsotopic negStabilizedUnknotFront maxTbRightTrefoilFront :=
  not_iso_tb (by rw [tb_n, tb_t]; norm_num)

theorem negStabilizedUnknotFront_not_isotopic_maxTbFigureEightFront :
    ¬ LegendrianFrontIsotopic negStabilizedUnknotFront maxTbFigureEightFront :=
  not_iso_tb (by rw [tb_n, tb_f]; norm_num)

theorem maxTbRightTrefoilFront_not_isotopic_maxTbFigureEightFront :
    ¬ LegendrianFrontIsotopic maxTbRightTrefoilFront maxTbFigureEightFront :=
  not_iso_tb (by rw [tb_t, tb_f]; norm_num)

end KnotTheory.LegendrianHyperbolicRandom
