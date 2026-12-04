/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Alternating.KauffmanMurasugiThistleth.PlanarCheckerboard
public import PaperLib.KnotTheory.PDCode.Alternating
public import TauCeti.KnotTheory.PDCode.Basic

import PaperLib.KnotTheory.PDCode.Adequate
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.Perm.SwapFactors
import TauCeti.KnotTheory.PDCode.Components
import TauCeti.KnotTheory.PDCode.Kauffman
import TauCeti.KnotTheory.PDCode.Planar
import TauCeti.KnotTheory.PDCode.ResolvedCircle.Adjacent
import TauCeti.KnotTheory.PDCode.ResolvedCircle.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases

/-!
# Checkerboard State Graph and Spanning-Tree Orbit Decomposition

This module formalizes Kauffman's checkerboard state-graph decomposition on planar link diagrams
(`TauCeti.PDCode`), following Lickorish (*An Introduction to Knot Theory*, Ch. 5), using standard
Lean axioms:

1. **Alternating-color half-edge restriction (`HalfPlus`, `restrictHalfPlus`)**: whenever a Boolean
   half-edge coloring `P : Fin (4 * n) → Bool` flips across both `D.edgePair` and
   `D.crossingRotation`, `D.statePerm s` preserves `P` and `D.stateLoopCount s` equals the orbit
   count of `restrictHalfPlus (D.statePerm s)` on `HalfPlus P`.
2. **State-transition factorization (`checkerboardFaceStep`, `checkerboardCrossingSwap`,
   `checkerboardMultiSwap`)**: for any planar checkerboard coloring `col`, the all-`A` and all-`B`
   state permutations on `HalfPlus (fun h ↦ col (D.face h))` factor as
   `τ_{E₁} * f₊` and `τ_{E₂} * f₊`, where `E₁ = aTypeCrossings D col` and
   `E₂ = bTypeCrossings D col` partition `Fin n`.
3. **Spanning-graph orbit inequalities**:
   `orbitCount (checkerboardMultiSwap D hcol U * checkerboardFaceStep D hcol) + orbitCount f₊ ≤`
   `#U + 2 * cc(U)`, with strict component drop `cc(U) < orbitCount f₊` for reduced diagrams and
   nonempty `U`, and nonemptiness of both `E₁` and `E₂` for non-alternating diagrams.

## Main declarations

* `KnotTheory.ZeckendorfTaitFox.HalfPlus`, `KnotTheory.ZeckendorfTaitFox.restrictHalfPlus`,
  `KnotTheory.ZeckendorfTaitFox.toHalfPlus`,
  `KnotTheory.ZeckendorfTaitFox.stateLoopCount_eq_orbitCount_restrict`.
* `KnotTheory.ZeckendorfTaitFox.checkerboardFaceStep`,
  `KnotTheory.ZeckendorfTaitFox.checkerboardCrossingSwap`,
  `KnotTheory.ZeckendorfTaitFox.checkerboardMultiSwap`,
  `KnotTheory.ZeckendorfTaitFox.aTypeCrossings`, `KnotTheory.ZeckendorfTaitFox.bTypeCrossings`,
  `KnotTheory.ZeckendorfTaitFox.statePerm_restrict_const_eq`.
* `KnotTheory.ZeckendorfTaitFox.checkerboardSpanSubgroup`,
  `KnotTheory.ZeckendorfTaitFox.checkerboardSpanComponentCount`,
  `KnotTheory.ZeckendorfTaitFox.orbitCount_checkerboardMultiSwap_mul_le`,
  `KnotTheory.ZeckendorfTaitFox.checkerboardSpanComponentCount_lt_of_isReduced`,
  `KnotTheory.ZeckendorfTaitFox.aType_bType_nonempty_of_not_isAlternating`.
* `KnotTheory.ZeckendorfTaitFox.bipartiteSpanAdj`,
  `KnotTheory.ZeckendorfTaitFox.exists_cutEdge_bipartiteSpanAdj`,
  `KnotTheory.ZeckendorfTaitFox.sameCycle_twoInvariantSwap`.
-/

public section

namespace KnotTheory.ZeckendorfTaitFox

open TauCeti TauCeti.PDCode Equiv Equiv.Perm Finset

/-! ## Section 1: Alternating-Color Half-Edge Restriction -/

/-- Half-edges on which a `2`-coloring `P : Fin (4 * n) → Bool` takes value `true`. -/
abbrev HalfPlus {n : ℕ} (P : Fin (4 * n) → Bool) : Type :=
  { h : Fin (4 * n) // P h = true }

/-- Restriction of a `P`-invariant permutation of `Fin (4 * n)` to `HalfPlus P`. -/
def restrictHalfPlus {n : ℕ} {P : Fin (4 * n) → Bool}
    (σ : Perm (Fin (4 * n))) (hσ : ∀ x, P (σ x) = P x) : Perm (HalfPlus P) where
  toFun x := ⟨σ x.1, by rw [hσ, x.2]⟩
  invFun x := ⟨σ⁻¹ x.1, by
    have happ : σ (σ⁻¹ x.1) = x.1 := by simp
    have h := hσ (σ⁻¹ x.1); rw [happ, x.2] at h; exact h.symm⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)

/-- Definitional equation for `restrictHalfPlus`. -/
theorem restrictHalfPlus_def {n : ℕ} {P : Fin (4 * n) → Bool}
    (σ : Perm (Fin (4 * n))) (hσ : ∀ x, P (σ x) = P x) :
    restrictHalfPlus σ hσ =
      { toFun := fun x ↦ ⟨σ x.1, (hσ x.1).trans x.2⟩
        invFun := fun x ↦ ⟨σ⁻¹ x.1, (hσ (σ⁻¹ x.1)).symm.trans (by simp [x.2])⟩
        left_inv := fun _ ↦ Subtype.ext (by simp)
        right_inv := fun _ ↦ Subtype.ext (by simp) } := (rfl)

/-- Underlying half-edge action of `restrictHalfPlus`. -/
@[simp]
theorem restrictHalfPlus_apply {n : ℕ} {P : Fin (4 * n) → Bool}
    (σ : Perm (Fin (4 * n))) (hσ : ∀ x, P (σ x) = P x) (x : HalfPlus P) :
    (restrictHalfPlus σ hσ x).1 = σ x.1 := (rfl)

/-- Integer powers of `restrictHalfPlus` act as integer powers of `σ`. -/
theorem restrictHalfPlus_zpow {n : ℕ} {P : Fin (4 * n) → Bool}
    (σ : Perm (Fin (4 * n))) (hσ : ∀ x, P (σ x) = P x)
    (k : ℤ) (x : HalfPlus P) : ((restrictHalfPlus σ hσ ^ k) x).1 = (σ ^ k) x.1 := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, zpow_add, zpow_one, Perm.mul_apply, ih]
    rfl
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_add, zpow_neg_one,
      Perm.mul_apply, ih]
    rfl

/-- Cycle equivalence under `restrictHalfPlus` agrees with cycle equivalence under `σ`. -/
theorem sameCycle_restrictHalfPlus_iff {n : ℕ} {P : Fin (4 * n) → Bool}
    (σ : Perm (Fin (4 * n))) (hσ : ∀ x, P (σ x) = P x)
    {x y : HalfPlus P} : (restrictHalfPlus σ hσ).SameCycle x y ↔ σ.SameCycle x.1 y.1 := by
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, (restrictHalfPlus_zpow σ hσ k x).symm⟩
  · rintro ⟨k, hk⟩; exact ⟨k, Subtype.ext ((restrictHalfPlus_zpow σ hσ k x).trans hk)⟩

/-- Canonical projection of any half-edge into `HalfPlus P` by crossing `D.edgePair`
when `P h = false`. -/
def toHalfPlus {n : ℕ} (D : PDCode n) {P : Fin (4 * n) → Bool}
    (hP : ∀ h, P (D.edgePair.val h) = !P h) (h : Fin (4 * n)) : HalfPlus P :=
  if hh : P h = true then ⟨h, hh⟩ else ⟨D.edgePair.val h, by simp [hP, hh]⟩

/-- Definitional equation for `toHalfPlus`. -/
theorem toHalfPlus_def {n : ℕ} (D : PDCode n) {P : Fin (4 * n) → Bool}
    (hP : ∀ h, P (D.edgePair.val h) = !P h) (h : Fin (4 * n)) :
    toHalfPlus D hP h =
      if hh : P h = true then ⟨h, hh⟩ else ⟨D.edgePair.val h, by simp [hP, hh]⟩ := (rfl)

/-- On half-edges with `P h = true`, `toHalfPlus` is the subtype inclusion. -/
theorem toHalfPlus_of_true {n : ℕ} (D : PDCode n) {P : Fin (4 * n) → Bool}
    (hP : ∀ h, P (D.edgePair.val h) = !P h) {h : Fin (4 * n)} (hh : P h = true) :
    toHalfPlus D hP h = ⟨h, hh⟩ := by
  simp only [toHalfPlus, hh, ↓reduceDIte]

/-- On half-edges with `P h ≠ true`, `toHalfPlus` steps across `D.edgePair`. -/
theorem toHalfPlus_of_false {n : ℕ} (D : PDCode n) {P : Fin (4 * n) → Bool}
    (hP : ∀ h, P (D.edgePair.val h) = !P h) {h : Fin (4 * n)} (hh : P h ≠ true) :
    toHalfPlus D hP h = ⟨D.edgePair.val h, by simp [hP, hh]⟩ := by
  simp only [toHalfPlus, eq_false hh, ↓reduceDIte]

/-- Pairing across `D.edgePair` is invariant under `toHalfPlus`. -/
theorem toHalfPlus_edgePair {n : ℕ} (D : PDCode n) {P : Fin (4 * n) → Bool}
    (hP : ∀ h, P (D.edgePair.val h) = !P h) (h : Fin (4 * n)) :
    toHalfPlus D hP (D.edgePair.val h) = toHalfPlus D hP h := by
  by_cases hh : P h = true
  · have hf : P (D.edgePair.val h) ≠ true := by simp [hP, hh]
    simp only [toHalfPlus, hh, eq_false hf, ↓reduceDIte]
    exact Subtype.ext (D.edgePair.prop.apply_apply h)
  · have ht : P (D.edgePair.val h) = true := by simp [hP, hh]
    simp only [toHalfPlus, eq_false hh, ht, ↓reduceDIte]

/-- Every state permutation preserves colorings flipped by `edgePair` and `crossingRotation`. -/
theorem statePerm_invariant_of_altColor {n : ℕ} (D : PDCode n) {P : Fin (4 * n) → Bool}
    (hPep : ∀ h, P (D.edgePair.val h) = !P h)
    (hPcr : ∀ h, P (D.crossingRotation h) = !P h) (s : Fin n → Bool) (h : Fin (4 * n)) :
    P (D.statePerm s h) = P h := by
  have hcr2 (x : Fin (4 * n)) : P (D.crossingRotation (D.crossingRotation x)) = P x := by
    rw [hPcr, hPcr, Bool.not_not]
  have hturn (b : Fin n → Bool) (x : Fin (4 * n)) : P (D.smoothingTurn b x) = !P x := by
    obtain ⟨y, rfl⟩ := D.halfEdge.surjective x
    obtain ⟨⟨i, r⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
    rw [D.smoothingTurn_crossing, ← D.crossing_apply]
    have hcases : slotSmoothing (b i) r = r + 1 ∨ slotSmoothing (b i) r = r + 3 := by
      cases b i <;> fin_cases r <;> simp only [slotSmoothing_true, slotSmoothing_false] <;> decide
    rcases hcases with h1 | h3
    · rw [h1, ← D.crossingRotation_crossing i r, ← D.crossing_apply, hPcr]
    · have h3eq : r + 3 = ((r + 1) + 1) + 1 := by fin_cases r <;> decide
      rw [h3, h3eq, ← D.crossingRotation_crossing i _, ← D.crossing_apply,
        ← D.crossingRotation_crossing i _, ← D.crossing_apply, hcr2,
        ← D.crossingRotation_crossing i r, ← D.crossing_apply, hPcr]
  rw [D.statePerm_apply, hturn, hPep, Bool.not_not]

private theorem edgePair_statePerm_eq {n : ℕ} (D : PDCode n) (s : Fin n → Bool)
    (h : Fin (4 * n)) :
    D.edgePair.val (D.statePerm s h) = (D.statePerm s)⁻¹ (D.edgePair.val h) := by
  have hep : D.edgePair.val⁻¹ = D.edgePair.val :=
    Perm.ext fun z ↦ Perm.inv_eq_iff_eq.mpr (D.edgePair.prop.apply_apply z).symm
  have hturn : (D.smoothingTurn (D.smoothingChoice s))⁻¹ =
      D.smoothingTurn (D.smoothingChoice s) :=
    Perm.ext fun z ↦
      Perm.inv_eq_iff_eq.mpr (D.smoothingTurn_apply_apply (D.smoothingChoice s) z).symm
  rw [D.statePerm_def, mul_inv_rev, hep, hturn]; rfl

/-- For any alternating `2`-coloring `P` of half-edges and diagram with
`crossinglessComponentCount = 0`, `D.stateLoopCount s` equals the orbit count of
`restrictHalfPlus (D.statePerm s)` on `HalfPlus P`. -/
theorem stateLoopCount_eq_orbitCount_restrict {n : ℕ} (D : PDCode n)
    {P : Fin (4 * n) → Bool} (hPep : ∀ h, P (D.edgePair.val h) = !P h)
    (hPcr : ∀ h, P (D.crossingRotation h) = !P h) (hc0 : D.crossinglessComponentCount = 0)
    (s : Fin n → Bool) :
    D.stateLoopCount s = orbitCount
      (restrictHalfPlus (D.statePerm s) (statePerm_invariant_of_altColor D hPep hPcr s)) := by
  classical
  rw [← D.card_resolvedCircle s, Fintype.card_sum, Fintype.card_fin, hc0, add_zero]
  let σ := restrictHalfPlus (D.statePerm s) (statePerm_invariant_of_altColor D hPep hPcr s)
  have hstep_to (h : Fin (4 * n)) :
      σ.SameCycle (toHalfPlus D hPep h) (toHalfPlus D hPep (D.statePerm s h)) := by
    by_cases hh : P h = true
    · have hs' : P (D.statePerm s h) = true := by
        rw [statePerm_invariant_of_altColor D hPep hPcr, hh]
      rw [toHalfPlus_of_true D hPep hh, toHalfPlus_of_true D hPep hs']
      exact ⟨1, rfl⟩
    · have hs' : P (D.statePerm s h) ≠ true := by
        rw [statePerm_invariant_of_altColor D hPep hPcr]; exact hh
      have heq : σ (toHalfPlus D hPep (D.statePerm s h)) = toHalfPlus D hPep h := by
        apply Subtype.ext
        simp only [toHalfPlus, eq_false hh, eq_false hs', ↓reduceDIte, σ, restrictHalfPlus_apply]
        rw [edgePair_statePerm_eq]; simp
      exact ⟨-1, by rw [zpow_neg_one]; exact σ.symm_apply_eq.mpr heq.symm⟩
  let f : HalfPlus P → D.CrossingCircle s := fun x ↦ ⟦x.1⟧
  have hf : ∀ x y, σ.SameCycle x y → f x = f y := fun x y hxy ↦
    Quotient.sound
      ((D.eqvGen_circleStep_iff s).mpr (.inl ((sameCycle_restrictHalfPlus_iff _ _).mp hxy)))
  let g : Fin (4 * n) → Quotient (Equiv.Perm.SameCycle.setoid σ) :=
    fun h ↦ Quotient.mk _ (toHalfPlus D hPep h)
  have hg : ∀ a b, Relation.EqvGen (D.CircleStep s) a b → g a = g b := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      rcases (D.circleStep_iff s).mp hxy with rfl | rfl
      · simp [g, toHalfPlus_edgePair]
      · have hturn : D.smoothingTurn (D.smoothingChoice s) x =
            D.statePerm s (D.edgePair.val x) := by
          rw [D.statePerm_apply, D.edgePair.prop.apply_apply]
        have hq : g x = g (D.edgePair.val x) := by simp [g, toHalfPlus_edgePair]
        have hq2 : g (D.edgePair.val x) = g (D.statePerm s (D.edgePair.val x)) :=
          Quotient.sound (hstep_to (D.edgePair.val x))
        rw [hturn]; exact hq.trans hq2
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  let e : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃ D.CrossingCircle s :=
    { toFun := Quotient.lift f hf
      invFun := Quotient.lift g hg
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by
        simp [f, g, toHalfPlus_of_true D hPep x.2]
      right_inv := fun c ↦ Quotient.inductionOn c fun h ↦ by
        by_cases hh : P h = true
        · simp [f, g, toHalfPlus_of_true D hPep hh]
        · simp only [Quotient.lift_mk, f, g, toHalfPlus, eq_false hh, ↓reduceDIte]
          exact CrossingCircle.mk_edgePair h }
  rw [orbitCount_def, ← Nat.card_eq_fintype_card]; exact (Nat.card_congr e).symm

/-! ## Section 2: Face-Step Permutation, Crossing Swaps, and Spanning-Tree Inequalities -/

/-- The face-step permutation `f₊ = D.crossingRotation * D.edgePair.val` restricted to the
`col = true` half-edges. Its orbits correspond to the `col = false` checkerboard faces. -/
def checkerboardFaceStep {n : ℕ} (D : PDCode n) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h)) :
    Perm (HalfPlus (fun h ↦ col (D.face h))) :=
  restrictHalfPlus (D.crossingRotation * D.edgePair.val) fun h ↦ by
    rw [Perm.mul_apply, checkerboard_crossingRotation hcol, hcol, Bool.not_not]

/-- Underlying half-edge action of `checkerboardFaceStep`. -/
@[simp]
theorem checkerboardFaceStep_apply {n : ℕ} (D : PDCode n) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    (x : HalfPlus (fun h ↦ col (D.face h))) :
    (checkerboardFaceStep D hcol x).1 = D.crossingRotation (D.edgePair.val x.1) := (rfl)

/-- Cycle equivalence under `checkerboardFaceStep` agrees with `crossingRotation * edgePair`. -/
theorem sameCycle_checkerboardFaceStep_iff {n : ℕ} (D : PDCode n) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    {x y : HalfPlus (fun h ↦ col (D.face h))} :
    (checkerboardFaceStep D hcol).SameCycle x y ↔
      (D.crossingRotation * D.edgePair.val).SameCycle x.1 y.1 :=
  sameCycle_restrictHalfPlus_iff _ _

private def plusSlot0 {n : ℕ} (D : PDCode n) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    (j : Fin n) : HalfPlus (fun h ↦ col (D.face h)) :=
  if h0 : col (D.face (D.crossing j 0)) = true then ⟨D.crossing j 0, h0⟩
  else ⟨D.crossing j 1, by
    have h1 := checkerboard_crossing_add_one hcol j 0
    change col (D.face (D.crossing j 1)) = !col (D.face (D.crossing j 0)) at h1
    cases hc : col (D.face (D.crossing j 0)) <;> simp_all⟩

private def plusSlot2 {n : ℕ} (D : PDCode n) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    (j : Fin n) : HalfPlus (fun h ↦ col (D.face h)) :=
  ⟨D.crossingRotation (D.crossingRotation (plusSlot0 D hcol j).1), by
    dsimp only; rw [checkerboard_crossingRotation hcol, checkerboard_crossingRotation hcol,
      Bool.not_not]; exact (plusSlot0 D hcol j).2⟩

private theorem plusSlot0_val_of_true {n : ℕ} {D : PDCode n} {col : D.Face → Bool}
    {hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h)} {j : Fin n}
    (h0 : col (D.face (D.crossing j 0)) = true) :
    (plusSlot0 D hcol j).1 = D.crossing j 0 := by
  simp only [plusSlot0, h0, ↓reduceDIte]

private theorem plusSlot0_val_of_false {n : ℕ} {D : PDCode n} {col : D.Face → Bool}
    {hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h)} {j : Fin n}
    (h0 : col (D.face (D.crossing j 0)) ≠ true) :
    (plusSlot0 D hcol j).1 = D.crossing j 1 := by
  simp only [plusSlot0, eq_false h0, ↓reduceDIte]

private theorem plusSlot2_val_eq {n : ℕ} (D : PDCode n) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h)) (j : Fin n) :
    (plusSlot2 D hcol j).1 = D.crossingRotation (D.crossingRotation (plusSlot0 D hcol j).1) := rfl

private theorem plusSlot2_val_of_true {n : ℕ} {D : PDCode n} {col : D.Face → Bool}
    {hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h)} {j : Fin n}
    (h0 : col (D.face (D.crossing j 0)) = true) :
    (plusSlot2 D hcol j).1 = D.crossing j 2 := by
  simp only [plusSlot2_val_eq, plusSlot0_val_of_true h0, D.crossing_apply,
    D.crossingRotation_crossing]; rfl

private theorem plusSlot2_val_of_false {n : ℕ} {D : PDCode n} {col : D.Face → Bool}
    {hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h)} {j : Fin n}
    (h0 : col (D.face (D.crossing j 0)) ≠ true) :
    (plusSlot2 D hcol j).1 = D.crossing j 3 := by
  simp only [plusSlot2_val_eq, plusSlot0_val_of_false h0, D.crossing_apply,
    D.crossingRotation_crossing]; rfl

private theorem plusSlot0_ne_plusSlot2 {n : ℕ} (D : PDCode n) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h)) (j : Fin n) :
    plusSlot0 D hcol j ≠ plusSlot2 D hcol j := by
  intro heq; have hval := congrArg Subtype.val heq
  by_cases h0 : col (D.face (D.crossing j 0)) = true
  · rw [plusSlot0_val_of_true h0, plusSlot2_val_of_true h0, D.crossing_eq_crossing_iff] at hval
    exact absurd hval.2 (by decide)
  · rw [plusSlot0_val_of_false h0, plusSlot2_val_of_false h0, D.crossing_eq_crossing_iff] at hval
    exact absurd hval.2 (by decide)

/-- The transposition exchanging the two `col = true` half-edges opposite across crossing `j`. -/
def checkerboardCrossingSwap {n : ℕ} (D : PDCode n) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    (j : Fin n) : Perm (HalfPlus (fun h ↦ col (D.face h))) :=
  Equiv.swap (plusSlot0 D hcol j) (plusSlot2 D hcol j)

private theorem crossing_col_slots_iff {n : ℕ} {D : PDCode n} {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h)) (i : Fin n) (s : Fin 4)
    (hc : col (D.face (D.crossing i s)) = true) :
    (col (D.face (D.crossing i 0)) = true ∧ (s = 0 ∨ s = 2)) ∨
      (col (D.face (D.crossing i 0)) = false ∧ (s = 1 ∨ s = 3)) := by
  have h1 := checkerboard_crossing_add_one hcol i 0
  have h2 := checkerboard_crossing_add_two hcol i 0
  have h3 := checkerboard_crossing_add_one hcol i 2
  rw [show (0 + 1 : Fin 4) = 1 by decide] at h1
  rw [show (0 + 2 : Fin 4) = 2 by decide] at h2
  rw [show (2 + 1 : Fin 4) = 3 by decide, h2] at h3
  cases h0 : col (D.face (D.crossing i 0)) <;> fin_cases s <;> simp_all

private theorem plusSlot_eq_of_mem {n : ℕ} {D : PDCode n} {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    (x : HalfPlus (fun h ↦ col (D.face h))) :
    x = plusSlot0 D hcol (crossingOfHalfEdge D x.1) ∨
      x = plusSlot2 D hcol (crossingOfHalfEdge D x.1) := by
  obtain ⟨y, hy⟩ := D.halfEdge.surjective x.1
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
  have hx : x.1 = D.crossing i s := by rw [D.crossing_apply, hy]
  have hcross : crossingOfHalfEdge D x.1 = i := by rw [hx, crossingOfHalfEdge_crossing]
  rw [hcross]
  have hx2 := x.2; rw [hx] at hx2
  rcases crossing_col_slots_iff hcol i s hx2 with ⟨h0, rfl | rfl⟩ | ⟨h0, rfl | rfl⟩
  · left; exact Subtype.ext (hx.trans (plusSlot0_val_of_true h0).symm)
  · right; exact Subtype.ext (hx.trans (plusSlot2_val_of_true h0).symm)
  · left; exact Subtype.ext (hx.trans (plusSlot0_val_of_false (by rw [h0]; decide)).symm)
  · right; exact Subtype.ext (hx.trans (plusSlot2_val_of_false (by rw [h0]; decide)).symm)

/-- Explicit piecewise formula for `checkerboardCrossingSwap`. -/
theorem checkerboardCrossingSwap_apply {n : ℕ} (D : PDCode n) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    (j : Fin n) (x : HalfPlus (fun h ↦ col (D.face h))) :
    checkerboardCrossingSwap D hcol j x =
      if crossingOfHalfEdge D x.1 = j then
        ⟨D.crossingRotation (D.crossingRotation x.1), by
          dsimp only; rw [checkerboard_crossingRotation hcol, checkerboard_crossingRotation hcol,
            Bool.not_not]; exact x.2⟩
      else x := by
  by_cases hij : crossingOfHalfEdge D x.1 = j
  · subst hij
    simp only [↓reduceIte]
    apply Subtype.ext
    rcases plusSlot_eq_of_mem hcol x with h | h
    · have h1 : checkerboardCrossingSwap D hcol (crossingOfHalfEdge D x.1) x =
          plusSlot2 D hcol (crossingOfHalfEdge D x.1) := by
        nth_rw 2 [h]; exact Equiv.swap_apply_left _ _
      rw [h1, plusSlot2_val_eq, ← h]
    · have h1 : checkerboardCrossingSwap D hcol (crossingOfHalfEdge D x.1) x =
          plusSlot0 D hcol (crossingOfHalfEdge D x.1) := by
        nth_rw 2 [h]; exact Equiv.swap_apply_right _ _
      have hcr : x.1 =
          D.crossingRotation (D.crossingRotation
            (plusSlot0 D hcol (crossingOfHalfEdge D x.1)).1) := by
        nth_rw 1 [h]; exact plusSlot2_val_eq D hcol _
      rw [h1]; dsimp only; conv_rhs => rw [hcr]
      exact (crossingRotation_pow_four D _).symm
  · simp only [eq_false hij, ↓reduceIte, checkerboardCrossingSwap]
    have hcr0 : crossingOfHalfEdge D (plusSlot0 D hcol j).1 = j := by
      by_cases h0 : col (D.face (D.crossing j 0)) = true
      · rw [plusSlot0_val_of_true h0, crossingOfHalfEdge_crossing]
      · rw [plusSlot0_val_of_false h0, crossingOfHalfEdge_crossing]
    have hcr2 : crossingOfHalfEdge D (plusSlot2 D hcol j).1 = j := by
      rw [plusSlot2_val_eq, crossingOfHalfEdge_crossingRotation,
        crossingOfHalfEdge_crossingRotation, hcr0]
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hij (h ▸ hcr0)) (fun h ↦ hij (h ▸ hcr2))

/-- Applying `checkerboardCrossingSwap` preserves the incident crossing index. -/
theorem crossingOfHalfEdge_checkerboardCrossingSwap {n : ℕ} (D : PDCode n) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    (j : Fin n) (x : HalfPlus (fun h ↦ col (D.face h))) :
    crossingOfHalfEdge D (checkerboardCrossingSwap D hcol j x).1 = crossingOfHalfEdge D x.1 := by
  rw [checkerboardCrossingSwap_apply]; split_ifs <;> simp [crossingOfHalfEdge_crossingRotation]

/-- Product of crossing swaps over a crossing subset `U : Finset (Fin n)`. -/
def checkerboardMultiSwap {n : ℕ} (D : PDCode n) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    (U : Finset (Fin n)) : Perm (HalfPlus (fun h ↦ col (D.face h))) where
  toFun x := if crossingOfHalfEdge D x.1 ∈ U then
    ⟨D.crossingRotation (D.crossingRotation x.1), by
      dsimp only; rw [checkerboard_crossingRotation hcol, checkerboard_crossingRotation hcol,
        Bool.not_not]; exact x.2⟩
    else x
  invFun x := if crossingOfHalfEdge D x.1 ∈ U then
    ⟨D.crossingRotation (D.crossingRotation x.1), by
      dsimp only; rw [checkerboard_crossingRotation hcol, checkerboard_crossingRotation hcol,
        Bool.not_not]; exact x.2⟩
    else x
  left_inv x := by
    by_cases hx : crossingOfHalfEdge D x.1 ∈ U
    · simp only [hx, ↓reduceIte, crossingOfHalfEdge_crossingRotation]
      exact Subtype.ext (crossingRotation_pow_four D x.1)
    · simp [hx]
  right_inv x := by
    by_cases hx : crossingOfHalfEdge D x.1 ∈ U
    · simp only [hx, ↓reduceIte, crossingOfHalfEdge_crossingRotation]
      exact Subtype.ext (crossingRotation_pow_four D x.1)
    · simp [hx]

/-- The empty crossing-swap product is the identity permutation. -/
@[simp]
theorem checkerboardMultiSwap_empty {n : ℕ} (D : PDCode n) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h)) :
    checkerboardMultiSwap D hcol ∅ = 1 := by
  refine Perm.ext fun x ↦ Subtype.ext ?_; simp [checkerboardMultiSwap]

/-- Underlying half-edge action of `checkerboardMultiSwap`. -/
@[simp]
theorem checkerboardMultiSwap_apply {n : ℕ} (D : PDCode n) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    (U : Finset (Fin n)) (x : HalfPlus (fun h ↦ col (D.face h))) :
    (checkerboardMultiSwap D hcol U x).1 =
      if crossingOfHalfEdge D x.1 ∈ U then D.crossingRotation (D.crossingRotation x.1)
      else x.1 := by
  dsimp only [checkerboardMultiSwap, Equiv.coe_fn_mk]; split_ifs <;> rfl

private theorem checkerboardCrossingSwap_val {n : ℕ} (D : PDCode n) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    (j : Fin n) (x : HalfPlus (fun h ↦ col (D.face h))) :
    (checkerboardCrossingSwap D hcol j x).1 =
      if crossingOfHalfEdge D x.1 = j then D.crossingRotation (D.crossingRotation x.1)
      else x.1 := by
  rw [checkerboardCrossingSwap_apply]; split_ifs <;> rfl

/-- Inserting a crossing multiplies `checkerboardMultiSwap` by `checkerboardCrossingSwap`. -/
theorem checkerboardMultiSwap_insert {n : ℕ} (D : PDCode n) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    {j : Fin n} {U : Finset (Fin n)} (hj : j ∉ U) :
    checkerboardMultiSwap D hcol (insert j U) =
      checkerboardCrossingSwap D hcol j * checkerboardMultiSwap D hcol U := by
  refine Perm.ext fun x ↦ Subtype.ext ?_
  rw [Perm.mul_apply, checkerboardMultiSwap_apply, checkerboardCrossingSwap_val,
    checkerboardMultiSwap_apply]
  by_cases hxj : crossingOfHalfEdge D x.1 = j
  · simp only [Finset.mem_insert, hxj, true_or, ↓reduceIte, eq_false hj]
  · by_cases hxU : crossingOfHalfEdge D x.1 ∈ U
    · have hc2 : crossingOfHalfEdge D (D.crossingRotation (D.crossingRotation x.1)) ≠ j := by
        simpa [crossingOfHalfEdge_crossingRotation] using hxj
      simp [hxj, hxU, hc2]
    · simp [hxj, hxU]

/-- Crossings where the `col = true` faces lie in the `A`-smoothing corners (`E₁`). -/
def aTypeCrossings {n : ℕ} (D : PDCode n) (col : D.Face → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ col (D.face (D.crossing j 0)) = D.overPair j

/-- Crossings where the `col = true` faces lie in the `B`-smoothing corners (`E₂`). -/
def bTypeCrossings {n : ℕ} (D : PDCode n) (col : D.Face → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ col (D.face (D.crossing j 0)) ≠ D.overPair j

/-- Definitional equation for `aTypeCrossings`. -/
theorem aTypeCrossings_def {n : ℕ} (D : PDCode n) (col : D.Face → Bool) :
    aTypeCrossings D col =
      Finset.univ.filter fun j : Fin n ↦ col (D.face (D.crossing j 0)) = D.overPair j := (rfl)

/-- Definitional equation for `bTypeCrossings`. -/
theorem bTypeCrossings_def {n : ℕ} (D : PDCode n) (col : D.Face → Bool) :
    bTypeCrossings D col =
      Finset.univ.filter fun j : Fin n ↦ col (D.face (D.crossing j 0)) ≠ D.overPair j := (rfl)

/-- `aTypeCrossings` and `bTypeCrossings` partition `Fin n`. -/
theorem card_aTypeCrossings_add_bTypeCrossings {n : ℕ} (D : PDCode n) (col : D.Face → Bool) :
    #(aTypeCrossings D col) + #(bTypeCrossings D col) = n := by
  rw [aTypeCrossings_def, bTypeCrossings_def, Finset.card_filter_add_card_filter_not,
    Finset.card_fin]

/-- **State-Transition Factorization**: on `HalfPlus`, the all-`A` (`b = true`) and all-`B`
(`b = false`) state permutations factor as
`checkerboardMultiSwap D hcol E * checkerboardFaceStep D hcol`. -/
theorem statePerm_restrict_const_eq {n : ℕ} (D : PDCode n) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h)) (b : Bool) :
    restrictHalfPlus (D.statePerm (fun _ ↦ b))
        (statePerm_invariant_of_altColor D hcol (checkerboard_crossingRotation hcol) _) =
      checkerboardMultiSwap D hcol (if b then aTypeCrossings D col else bTypeCrossings D col) *
        checkerboardFaceStep D hcol := by
  refine Perm.ext fun x ↦ Subtype.ext ?_
  rw [Perm.mul_apply]
  obtain ⟨y, hy⟩ := D.halfEdge.surjective (D.edgePair.val x.1)
  obtain ⟨⟨j, r⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
  have hepx : D.edgePair.val x.1 = D.crossing j r := by rw [D.crossing_apply, hy]
  have hcolr : col (D.face (D.crossing j r)) = false := by
    have hx2 := hcol x.1; have hx' : col (D.face x.1) = true := x.2
    rw [hx', hepx] at hx2; exact hx2
  have hf_val : D.crossingRotation (D.edgePair.val x.1) = D.crossing j (r + 1) := by
    rw [hepx, D.crossing_apply, D.crossingRotation_crossing]
  have hf_cross : crossingOfHalfEdge D (D.crossingRotation (D.edgePair.val x.1)) = j := by
    rw [hf_val, crossingOfHalfEdge_crossing]
  have hcr2 : D.crossingRotation (D.crossingRotation (D.crossingRotation (D.edgePair.val x.1))) =
      D.crossing j (r + 3) := by
    rw [hf_val, D.crossing_apply, D.crossingRotation_crossing, D.crossing_apply,
      D.crossingRotation_crossing, show (r + 1) + 1 + 1 = r + 3 by fin_cases r <;> decide]
  rw [restrictHalfPlus_apply, checkerboardMultiSwap_apply, checkerboardFaceStep_apply,
    hf_cross, hcr2, hf_val, D.statePerm_apply, hepx, D.crossing_apply, D.smoothingTurn_crossing]
  have h1 := checkerboard_crossing_add_one hcol j 0
  have h2 := checkerboard_crossing_add_two hcol j 0
  have h3 := checkerboard_crossing_add_one hcol j 2
  rw [show (0 + 1 : Fin 4) = 1 by decide] at h1
  rw [show (0 + 2 : Fin 4) = 2 by decide] at h2
  rw [show (2 + 1 : Fin 4) = 3 by decide, h2] at h3
  have h0_eq : (col (D.face (D.crossing j 0)) = true ∧ (r = 1 ∨ r = 3)) ∨
      (col (D.face (D.crossing j 0)) = false ∧ (r = 0 ∨ r = 2)) := by
    cases h0 : col (D.face (D.crossing j 0)) <;> fin_cases r <;> simp_all
  rw [← apply_ite (D.crossing j)]
  refine congrArg (D.crossing j) ?_
  have hc_true : ∀ (b : Bool),
      (if b then aTypeCrossings D col else bTypeCrossings D col) =
        Finset.univ.filter fun k : Fin n ↦
          if b then col (D.face (D.crossing k 0)) = D.overPair k
          else col (D.face (D.crossing k 0)) ≠ D.overPair k := by
    intro b; cases b <;> rfl
  rw [hc_true]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hb : D.smoothingChoice (fun _ ↦ b) j = if b then D.overPair j else !D.overPair j := by
    cases b
    · exact D.smoothingChoice_of_false rfl
    · exact D.smoothingChoice_of_true rfl
  rw [hb]
  have hfin (c₀ o b : Bool) (r : Fin 4)
      (hr : (c₀ = true ∧ (r = 1 ∨ r = 3)) ∨ (c₀ = false ∧ (r = 0 ∨ r = 2))) :
      slotSmoothing (if b then o else !o) r =
        if (if b then c₀ = o else c₀ ≠ o) then r + 3 else r + 1 := by
    revert hr
    have hsm : ∀ (x : Bool) (k : Fin 4),
        slotSmoothing x k = if x then (if k = 0 ∨ k = 2 then k + 1 else k + 3)
          else (if k = 0 ∨ k = 2 then k + 3 else k + 1) := by
      intro x k; cases x
      · fin_cases k <;> simp only [slotSmoothing_false] <;> decide
      · fin_cases k <;> simp only [slotSmoothing_true] <;> decide
    rw [hsm]; cases b <;> cases o <;> cases c₀ <;> fin_cases r <;> decide
  exact hfin _ _ _ _ h0_eq

/-- Subgroup of `Perm (HalfPlus ...)` generated by `checkerboardFaceStep` and the crossing swaps
in `U : Finset (Fin n)`. -/
def checkerboardSpanSubgroup {n : ℕ} (D : PDCode n) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    (U : Finset (Fin n)) : Subgroup (Perm (HalfPlus (fun h ↦ col (D.face h)))) :=
  Subgroup.closure
    (insert (checkerboardFaceStep D hcol) {g | ∃ j ∈ U, g = checkerboardCrossingSwap D hcol j})

/-- Definitional equation for `checkerboardSpanSubgroup`. -/
theorem checkerboardSpanSubgroup_def {n : ℕ} (D : PDCode n) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    (U : Finset (Fin n)) :
    checkerboardSpanSubgroup D hcol U =
      Subgroup.closure
        (insert (checkerboardFaceStep D hcol)
          {g | ∃ j ∈ U, g = checkerboardCrossingSwap D hcol j}) := (rfl)

/-- `checkerboardFaceStep` belongs to every `checkerboardSpanSubgroup`. -/
theorem checkerboardFaceStep_mem_checkerboardSpanSubgroup {n : ℕ} (D : PDCode n)
    {col : D.Face → Bool} (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    (U : Finset (Fin n)) :
    checkerboardFaceStep D hcol ∈ checkerboardSpanSubgroup D hcol U :=
  Subgroup.subset_closure (Set.mem_insert _ _)

/-- Each crossing swap for `j ∈ U` belongs to `checkerboardSpanSubgroup D hcol U`. -/
theorem checkerboardCrossingSwap_mem_checkerboardSpanSubgroup {n : ℕ} (D : PDCode n)
    {col : D.Face → Bool} (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    {j : Fin n} {U : Finset (Fin n)} (hj : j ∈ U) :
    checkerboardCrossingSwap D hcol j ∈ checkerboardSpanSubgroup D hcol U :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩)

/-- Number of connected components (`MulAction.orbitRel.Quotient`) of the spanning graph for `U`. -/
noncomputable def checkerboardSpanComponentCount {n : ℕ} (D : PDCode n) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    (U : Finset (Fin n)) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient
    (checkerboardSpanSubgroup D hcol U) (HalfPlus (fun h ↦ col (D.face h))))

/-- Definitional equation for `checkerboardSpanComponentCount`. -/
theorem checkerboardSpanComponentCount_def {n : ℕ} (D : PDCode n) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    (U : Finset (Fin n)) :
    checkerboardSpanComponentCount D hcol U =
      Nat.card (MulAction.orbitRel.Quotient
        (checkerboardSpanSubgroup D hcol U) (HalfPlus (fun h ↦ col (D.face h)))) := (rfl)

/-- **Spanning-Tree Orbit Inequality**:
`orbitCount (τ_U f₊) + orbitCount f₊ ≤ #U + 2 * cc(U)`. -/
theorem orbitCount_checkerboardMultiSwap_mul_le {n : ℕ} (D : PDCode n) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h)) (U : Finset (Fin n)) :
    orbitCount (checkerboardMultiSwap D hcol U * checkerboardFaceStep D hcol) +
        orbitCount (checkerboardFaceStep D hcol) ≤
      #U + 2 * checkerboardSpanComponentCount D hcol U := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    rw [checkerboardMultiSwap_empty, one_mul, Finset.card_empty, zero_add]
    have hgrp : checkerboardSpanSubgroup D hcol ∅ =
        Subgroup.closure {checkerboardFaceStep D hcol} := by
      simp [checkerboardSpanSubgroup]
    have hcard : checkerboardSpanComponentCount D hcol ∅ =
        orbitCount (checkerboardFaceStep D hcol) := by
      rw [checkerboardSpanComponentCount, hgrp, orbitCount_def]
      refine Nat.card_congr
        { toFun := Quotient.lift (fun x ↦ Quotient.mk _ x) fun a b ⟨⟨g, hg⟩, hab⟩ ↦ ?_
          invFun := Quotient.lift (fun x ↦ Quotient.mk _ x) fun a b ⟨k, hab⟩ ↦ ?_
          left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
          right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
      · obtain ⟨k, rfl⟩ := Subgroup.mem_closure_singleton.mp hg
        change (checkerboardFaceStep D hcol ^ k) b = a at hab
        symm; exact Quotient.sound ⟨k, hab⟩
      · symm; exact Quotient.sound
          ⟨⟨checkerboardFaceStep D hcol ^ k, zpow_mem (Subgroup.subset_closure rfl) k⟩, hab⟩
    omega
  | @insert j U hj ih =>
    rw [Finset.card_insert_of_notMem hj, checkerboardMultiSwap_insert D hcol hj, mul_assoc]
    let σ := checkerboardMultiSwap D hcol U * checkerboardFaceStep D hcol
    let u := plusSlot0 D hcol j
    let v := plusSlot2 D hcol j
    have hne : u ≠ v := plusSlot0_ne_plusSlot2 D hcol j
    have hτuv : checkerboardCrossingSwap D hcol j = Equiv.swap u v := rfl
    have hgrp_eq : checkerboardSpanSubgroup D hcol (insert j U) =
        Subgroup.closure (insert (Equiv.swap u v)
          (checkerboardSpanSubgroup D hcol U :
            Set (Perm (HalfPlus (fun h ↦ col (D.face h)))))) := by
      apply le_antisymm
      · refine (Subgroup.closure_le _).mpr ?_
        rintro g (rfl | ⟨k, hk, rfl⟩)
        · exact Subgroup.subset_closure (Set.mem_insert_of_mem _
            (Subgroup.subset_closure (Set.mem_insert _ _)))
        · rcases Finset.mem_insert.mp hk with rfl | hkU
          · exact Subgroup.subset_closure (Set.mem_insert _ _)
          · exact Subgroup.subset_closure (Set.mem_insert_of_mem _
              (Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨k, hkU, rfl⟩)))
      · refine (Subgroup.closure_le _).mpr ?_
        rintro g (rfl | hg)
        · exact Subgroup.subset_closure
            (Set.mem_insert_of_mem _ ⟨j, Finset.mem_insert_self j U, rfl⟩)
        · exact ((Subgroup.closure_le (checkerboardSpanSubgroup D hcol (insert j U))).mpr (by
            rintro g' (rfl | ⟨k, hkU, rfl⟩)
            · exact Subgroup.subset_closure (Set.mem_insert _ _)
            · exact Subgroup.subset_closure (Set.mem_insert_of_mem _
                ⟨k, Finset.mem_insert_of_mem hkU, rfl⟩))) hg
    have hσ_mem : σ ∈ checkerboardSpanSubgroup D hcol U := by
      have hτmem : checkerboardMultiSwap D hcol U ∈ checkerboardSpanSubgroup D hcol U := by
        clear ih σ hgrp_eq hj
        induction U using Finset.induction_on with
        | empty => rw [checkerboardMultiSwap_empty]; exact one_mem _
        | @insert a S ha ihS =>
          rw [checkerboardMultiSwap_insert D hcol ha]
          refine mul_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _
            ⟨a, Finset.mem_insert_self a S, rfl⟩)) ?_
          have hle :
              checkerboardSpanSubgroup D hcol S ≤ checkerboardSpanSubgroup D hcol (insert a S) :=
            (Subgroup.closure_le _).mpr fun g hg ↦ by
              rcases hg with rfl | ⟨k, hk, rfl⟩
              · exact Subgroup.subset_closure (Set.mem_insert _ _)
              · exact Subgroup.subset_closure (Set.mem_insert_of_mem _
                  ⟨k, Finset.mem_insert_of_mem hk, rfl⟩)
          exact hle ihS
      exact mul_mem hτmem (Subgroup.subset_closure (Set.mem_insert _ _))
    rw [hτuv]
    by_cases hsc : σ.SameCycle u v
    · have horb : orbitCount (Equiv.swap u v * σ) = orbitCount σ + 1 :=
        TauCeti.orbitCount_swap_mul_of_sameCycle hne hsc
      have hmem_orb : v ∈ MulAction.orbit (checkerboardSpanSubgroup D hcol U) u := by
        obtain ⟨k, hk⟩ := hsc; exact ⟨⟨σ ^ k, zpow_mem hσ_mem k⟩, hk⟩
      have hcc : checkerboardSpanComponentCount D hcol (insert j U) =
          checkerboardSpanComponentCount D hcol U := by
        rw [checkerboardSpanComponentCount, hgrp_eq,
          TauCeti.card_orbitRelQuotient_closure_insert_swap_of_mem_orbit hmem_orb]; rfl
      dsimp only [σ] at horb ih ⊢
      rw [horb, hcc]; omega
    · have horb : orbitCount (Equiv.swap u v * σ) + 1 = orbitCount σ :=
        TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hsc
      have hcc : checkerboardSpanComponentCount D hcol U ≤
          checkerboardSpanComponentCount D hcol (insert j U) + 1 := by
        rw [checkerboardSpanComponentCount, checkerboardSpanComponentCount, hgrp_eq]
        exact Subgroup.card_orbitRelQuotient_le_card_orbitRelQuotient_closure_insert_swap_add_one
          (checkerboardSpanSubgroup D hcol U) u v
      dsimp only [σ] at horb ih ⊢
      omega

/-- In a reduced diagram, `checkerboardCrossingSwap` moves a point out of its `f₊`-cycle. -/
theorem checkerboardCrossingSwap_not_sameCycle_checkerboardFaceStep {n : ℕ} {D : PDCode n}
    (hRed : D.IsReduced) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    (x : HalfPlus (fun h ↦ col (D.face h))) :
    ¬ (checkerboardFaceStep D hcol).SameCycle
        (checkerboardCrossingSwap D hcol (crossingOfHalfEdge D x.1) x) x := by
  intro hsc
  have hsc' : (D.crossingRotation * D.edgePair.val).SameCycle
      (plusSlot0 D hcol (crossingOfHalfEdge D x.1)).1
      (plusSlot2 D hcol (crossingOfHalfEdge D x.1)).1 := by
    have hbase := (sameCycle_restrictHalfPlus_iff _ _).mp hsc
    rcases plusSlot_eq_of_mem hcol x with hx | hx
    · have hleft : checkerboardCrossingSwap D hcol (crossingOfHalfEdge D x.1) x =
          plusSlot2 D hcol (crossingOfHalfEdge D x.1) := by
        nth_rw 2 [hx]; exact Equiv.swap_apply_left _ _
      rw [hleft] at hbase; nth_rw 2 [hx] at hbase; exact hbase.symm
    · have hright : checkerboardCrossingSwap D hcol (crossingOfHalfEdge D x.1) x =
          plusSlot0 D hcol (crossingOfHalfEdge D x.1) := by
        nth_rw 2 [hx]; exact Equiv.swap_apply_right _ _
      rw [hright] at hbase; nth_rw 2 [hx] at hbase; exact hbase
  rw [D.sameCycle_crossingRotation_mul_edgePair_iff] at hsc'
  have hnj := D.isReduced_iff.mp hRed (crossingOfHalfEdge D x.1)
  rw [D.isNugatoryCrossing_iff] at hnj
  by_cases h0 : col (D.face (D.crossing (crossingOfHalfEdge D x.1) 0)) = true
  · rw [plusSlot0_val_of_true h0, plusSlot2_val_of_true h0,
      show (0 : Fin 4) = 3 + 1 by decide, face_edgePair_crossing_add_one,
      show (2 : Fin 4) = 1 + 1 by decide, face_edgePair_crossing_add_one] at hsc'
    exact hnj (.inr hsc'.symm)
  · rw [plusSlot0_val_of_false h0, plusSlot2_val_of_false h0,
      show (1 : Fin 4) = 0 + 1 by decide, face_edgePair_crossing_add_one,
      show (3 : Fin 4) = 2 + 1 by decide, face_edgePair_crossing_add_one] at hsc'
    exact hnj (.inl hsc')

/-- In a reduced diagram, any nonempty crossing set `U` strictly decreases the number of
face-step components (`checkerboardSpanComponentCount D hcol U < orbitCount f₊`). -/
theorem checkerboardSpanComponentCount_lt_of_isReduced {n : ℕ} {D : PDCode n} (hRed : D.IsReduced)
    {col : D.Face → Bool} (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    {U : Finset (Fin n)} (hU : U.Nonempty) :
    checkerboardSpanComponentCount D hcol U < orbitCount (checkerboardFaceStep D hcol) := by
  classical
  obtain ⟨j, hj⟩ := hU
  let FW := Quotient (Equiv.Perm.SameCycle.setoid (checkerboardFaceStep D hcol))
  let qmap : FW → MulAction.orbitRel.Quotient
      (checkerboardSpanSubgroup D hcol U) (HalfPlus (fun h ↦ col (D.face h))) :=
    Quotient.lift (fun x ↦ Quotient.mk _ x) fun a b ⟨k, hk⟩ ↦ by
      symm; exact Quotient.sound
        ⟨⟨checkerboardFaceStep D hcol ^ k,
          zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) k⟩, hk⟩
  have hsurj : Function.Surjective qmap :=
    fun q ↦ Quotient.inductionOn q fun x ↦ ⟨Quotient.mk _ x, rfl⟩
  let u := plusSlot0 D hcol j
  let v := plusSlot2 D hcol j
  let qu : FW := Quotient.mk _ u
  let qv : FW := Quotient.mk _ v
  have hsame_grp : qmap qu = qmap qv := by
    symm; exact Quotient.sound ⟨⟨checkerboardCrossingSwap D hcol j,
      Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩)⟩,
      Equiv.swap_apply_left _ _⟩
  have hne_mk : qu ≠ qv := by
    intro heq
    have hsc := Quotient.exact heq
    have hcr : crossingOfHalfEdge D u.1 = j := by
      dsimp only [u]
      by_cases h0 : col (D.face (D.crossing j 0)) = true
      · rw [plusSlot0_val_of_true h0, crossingOfHalfEdge_crossing]
      · rw [plusSlot0_val_of_false h0, crossingOfHalfEdge_crossing]
    have hnot := checkerboardCrossingSwap_not_sameCycle_checkerboardFaceStep hRed hcol u
    rw [hcr] at hnot
    have huv : checkerboardCrossingSwap D hcol j u = v := Equiv.swap_apply_left _ _
    rw [huv] at hnot; exact hnot hsc.symm
  let g := Function.surjInv hsurj
  let x₀ : FW := if g (qmap qu) = qu then qv else qu
  have hx0 : x₀ ∉ Set.range g := by
    rintro ⟨c, hc⟩
    have hqc : qmap x₀ = c := by rw [← hc]; exact Function.surjInv_eq hsurj c
    have hq0 : qmap x₀ = qmap qu := by
      dsimp only [x₀]; split_ifs with h
      · exact hsame_grp.symm
      · rfl
    rw [← hqc, hq0] at hc
    dsimp only [x₀] at hc
    split_ifs at hc with h
    · exact hne_mk (hc.symm.trans h).symm
    · exact h hc
  rw [checkerboardSpanComponentCount, orbitCount_def, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem g (Function.injective_surjInv hsurj) hx0

/-- For any non-alternating diagram `D`, both crossing sets `aTypeCrossings D col` and
`bTypeCrossings D col` are nonempty. -/
theorem aType_bType_nonempty_of_not_isAlternating {n : ℕ} {D : PDCode n}
    (hNotAlt : ¬ D.IsAlternating) {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h)) :
    (aTypeCrossings D col).Nonempty ∧ (bTypeCrossings D col).Nonempty := by
  have haux (target : Bool) : (Finset.univ.filter fun j : Fin n ↦
      (if target then col (D.face (D.crossing j 0)) == D.overPair j
       else col (D.face (D.crossing j 0)) != D.overPair j)).Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have hcol_over : ∀ h : Fin (4 * n),
        D.halfEdgeIsOver h = if target then col (D.face h) else !col (D.face h) := by
      intro h
      obtain ⟨x, rfl⟩ := D.halfEdge.surjective h
      obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
      rw [← D.crossing_apply, D.halfEdgeIsOver_crossing]
      have hnot : i ∉ Finset.univ.filter (fun j : Fin n ↦
          (if target then col (D.face (D.crossing j 0)) == D.overPair j
           else col (D.face (D.crossing j 0)) != D.overPair j)) := hEmp ▸ Finset.notMem_empty i
      clear hEmp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have h1 := checkerboard_crossing_add_one hcol i 0
      have h2 := checkerboard_crossing_add_two hcol i 0
      have h3 := checkerboard_crossing_add_one hcol i 2
      rw [show (0 + 1 : Fin 4) = 1 by decide] at h1
      rw [show (0 + 2 : Fin 4) = 2 by decide] at h2
      rw [show (2 + 1 : Fin 4) = 3 by decide, h2] at h3
      have hs_case : ∀ k : Fin 4, D.isOver i k =
          if target then col (D.face (D.crossing i k)) else !col (D.face (D.crossing i k)) := by
        have hcol_0123 :
            col (D.face (D.crossing i 0)) =
              if target then !D.overPair i else D.overPair i := by
          cases target
          · simpa only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq, not_not] using hnot
          · have hn : col (D.face (D.crossing i 0)) ≠ D.overPair i := by
              simpa only [↓reduceIte, beq_iff_eq] using hnot
            cases hc : col (D.face (D.crossing i 0)) <;> cases ho : D.overPair i <;> simp_all
        intro k
        have hval : ∀ c : Fin 4, D.isOver i c = (D.overPair i == decide (c = 1 ∨ c = 3)) :=
          fun c ↦ D.isOver_def i c
        rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
        · rw [hval, hcol_0123]; cases target <;> cases D.overPair i <;> decide
        · rw [hval, h1, hcol_0123]; cases target <;> cases D.overPair i <;> decide
        · rw [hval, h2, hcol_0123]; cases target <;> cases D.overPair i <;> decide
        · rw [hval, h3, hcol_0123]; cases target <;> cases D.overPair i <;> decide
      exact hs_case s
    apply hNotAlt; rw [D.isAlternating_iff]; intro h
    cases target <;> simp [hcol_over, hcol]
  refine ⟨?_, ?_⟩
  · convert haux true using 2; ext j; simp [aTypeCrossings]
  · convert haux false using 2; ext j; simp [bTypeCrossings]

/-! ## Section 4: Bipartite Spanning-Graph Cut-Edge Theory -/

/-- Bipartite incidence graph on `V₁ ⊕ V₂` with edges indexed by `S : Finset W` via maps
`q₁ : W → V₁` and `q₂ : W → V₂`. -/
def bipartiteSpanAdj {V₁ V₂ W : Type*} (q₁ : W → V₁) (q₂ : W → V₂) (S : Finset W)
    (x y : V₁ ⊕ V₂) : Prop :=
  ∃ w ∈ S, (x = .inl (q₁ w) ∧ y = .inr (q₂ w)) ∨ (y = .inl (q₁ w) ∧ x = .inr (q₂ w))

/-- Definitional equation for `bipartiteSpanAdj`. -/
theorem bipartiteSpanAdj_def {V₁ V₂ W : Type*} (q₁ : W → V₁) (q₂ : W → V₂) (S : Finset W)
    (x y : V₁ ⊕ V₂) :
    bipartiteSpanAdj q₁ q₂ S x y =
      (∃ w ∈ S, (x = .inl (q₁ w) ∧ y = .inr (q₂ w)) ∨ (y = .inl (q₁ w) ∧ x = .inr (q₂ w))) := (rfl)

/-- Reachability decomposition upon inserting one edge `w` into `bipartiteSpanAdj`. -/
theorem eqvGen_bipartiteSpanAdj_insert {V₁ V₂ W : Type*} [DecidableEq W]
    {q₁ : W → V₁} {q₂ : W → V₂} {S : Finset W} {w : W} {x y : V₁ ⊕ V₂}
    (h : Relation.EqvGen (bipartiteSpanAdj q₁ q₂ (insert w S)) x y) :
    Relation.EqvGen (bipartiteSpanAdj q₁ q₂ S) x y ∨
      ((Relation.EqvGen (bipartiteSpanAdj q₁ q₂ S) x (.inl (q₁ w)) ∧
          Relation.EqvGen (bipartiteSpanAdj q₁ q₂ S) y (.inr (q₂ w))) ∨
        (Relation.EqvGen (bipartiteSpanAdj q₁ q₂ S) x (.inr (q₂ w)) ∧
          Relation.EqvGen (bipartiteSpanAdj q₁ q₂ S) y (.inl (q₁ w)))) := by
  induction h with
  | rel _ _ hab =>
    rcases hab with ⟨w', hw', hpair⟩
    rcases Finset.mem_insert.mp hw' with rfl | hwS
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr (.inl ⟨Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩)
      · exact .inr (.inr ⟨Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩)
    · exact .inl (Relation.EqvGen.rel _ _ ⟨w', hwS, hpair⟩)
  | refl _ => exact .inl (Relation.EqvGen.refl _)
  | symm _ _ _ ih =>
    rcases ih with ih | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact .inl (Relation.EqvGen.symm _ _ ih)
    · exact .inr (.inr ⟨h2, h1⟩)
    · exact .inr (.inl ⟨h2, h1⟩)
  | trans _ _ _ _ _ ih1 ih2 =>
    rcases ih1 with h1 | (⟨h1a, h1b⟩ | ⟨h1a, h1b⟩) <;>
      rcases ih2 with h2 | (⟨h2a, h2b⟩ | ⟨h2a, h2b⟩)
    · exact .inl (Relation.EqvGen.trans _ _ _ h1 h2)
    · exact .inr (.inl ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
    · exact .inr (.inr ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
    · exact .inr (.inl ⟨h1a, Relation.EqvGen.trans _ _ _ h2.symm h1b⟩)
    · exact .inr (.inl ⟨h1a, h2b⟩)
    · exact .inl (Relation.EqvGen.trans _ _ _ h1a h2b.symm)
    · exact .inr (.inr ⟨h1a, Relation.EqvGen.trans _ _ _ h2.symm h1b⟩)
    · exact .inl (Relation.EqvGen.trans _ _ _ h1a h2b.symm)
    · exact .inr (.inr ⟨h1a, h2b⟩)

/-- Vertex count is bounded by component count plus edge count in `bipartiteSpanAdj`. -/
theorem card_quot_bipartiteSpanAdj_le {V₁ V₂ W : Type*} [Fintype V₁] [Fintype V₂]
    (q₁ : W → V₁) (q₂ : W → V₂) (S : Finset W) :
    Fintype.card V₁ + Fintype.card V₂ ≤
      Nat.card (Quotient (Relation.EqvGen.setoid (bipartiteSpanAdj q₁ q₂ S))) + #S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, add_zero]
    let e : V₁ ⊕ V₂ ≃ Quotient (Relation.EqvGen.setoid (bipartiteSpanAdj q₁ q₂ ∅)) :=
      { toFun := fun x ↦ Quotient.mk _ x
        invFun := Quotient.lift id fun a b hab ↦ by
          induction hab with
          | rel _ _ h => simp [bipartiteSpanAdj_def] at h
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        left_inv := fun _ ↦ rfl
        right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum]
  | @insert w S hw ih =>
    rw [Finset.card_insert_of_notMem hw]
    let u₀ : Quotient (Relation.EqvGen.setoid (bipartiteSpanAdj q₁ q₂ S)) :=
      Quotient.mk _ (.inl (q₁ w))
    let φ : {z : Quotient (Relation.EqvGen.setoid (bipartiteSpanAdj q₁ q₂ S)) // z ≠ u₀} →
        Quotient (Relation.EqvGen.setoid (bipartiteSpanAdj q₁ q₂ (insert w S))) :=
      fun z ↦ Quotient.lift (fun x ↦ Quotient.mk _ x) (fun _ _ hab ↦ Quotient.sound
        (Relation.EqvGen.mono
          (fun _ _ ⟨w', hw', hp⟩ ↦ ⟨w', Finset.mem_insert_of_mem hw', hp⟩) _ _ hab)) z.1
    have hinj : Function.Injective φ := by
      rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
      induction z₁ using Quotient.ind with | _ x₁
      induction z₂ using Quotient.ind with | _ x₂
      rcases eqvGen_bipartiteSpanAdj_insert (Quotient.exact heq) with h | (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact Subtype.ext (Quotient.sound h)
      · exact absurd (Quotient.sound h1) hz₁
      · exact absurd (Quotient.sound h2) hz₂
    have hle := Fintype.card_le_of_injective φ hinj
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hle
    rw [Nat.card_eq_fintype_card] at ih ⊢
    omega

/-- Every edge of a connected bipartite graph with `|V₁| + |V₂| = |W| + 1` is a bridge. -/
theorem bipartiteSpanAdj_erase_bridge {V₁ V₂ W : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq W] [Fintype W] (q₁ : W → V₁) (q₂ : W → V₂)
    (hconn : ∀ x y : V₁ ⊕ V₂, Relation.EqvGen (bipartiteSpanAdj q₁ q₂ Finset.univ) x y)
    (heq : Fintype.card V₁ + Fintype.card V₂ = Fintype.card W + 1) (w₁ : W) :
    ¬ Relation.EqvGen (bipartiteSpanAdj q₁ q₂ (Finset.univ.erase w₁))
        (.inl (q₁ w₁)) (.inr (q₂ w₁)) := by
  classical
  intro hrel
  have hsub : ∀ x y, Relation.EqvGen (bipartiteSpanAdj q₁ q₂ Finset.univ) x y ↔
      Relation.EqvGen (bipartiteSpanAdj q₁ q₂ (Finset.univ.erase w₁)) x y := by
    intro x y; constructor
    · intro h
      have h' : Relation.EqvGen
          (bipartiteSpanAdj q₁ q₂ (insert w₁ (Finset.univ.erase w₁))) x y := by
        simpa [Finset.insert_erase (Finset.mem_univ w₁)] using h
      rcases eqvGen_bipartiteSpanAdj_insert h' with h0 | (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h0
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 hrel) h2.symm
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 hrel.symm) h2.symm
    · exact Relation.EqvGen.mono
        (fun _ _ ⟨w', _, hp⟩ ↦ ⟨w', Finset.mem_univ w', hp⟩) x y
  have hone : Nat.card (Quotient
      (Relation.EqvGen.setoid (bipartiteSpanAdj q₁ q₂ (Finset.univ.erase w₁)))) = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨Quotient.mk _ (.inl (q₁ w₁)), fun q ↦ Quotient.inductionOn q fun x ↦ ?_⟩
    exact Quotient.sound ((hsub x (.inl (q₁ w₁))).mp (hconn x (.inl (q₁ w₁))))
  have hle := card_quot_bipartiteSpanAdj_le q₁ q₂ (Finset.univ.erase w₁)
  rw [hone, Finset.card_erase_of_mem (Finset.mem_univ w₁), Finset.card_univ] at hle
  have hwpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨w₁⟩
  omega

private theorem hdeg_bipartite {W T : Type*} [Fintype W] [Fintype T] [DecidableEq T]
    (q : W → T) (hT : Fintype.card T < Fintype.card W) :
    ∃ c₀ : T, 2 ≤ #{w : W | q w = c₀} := by
  classical
  by_contra hcon; push Not at hcon
  have hsum : ∑ c : T, #{w : W | q w = c} = Fintype.card W := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise fun w _ ↦ Finset.mem_univ (q w)).symm
  have hle : ∑ c : T, #{w : W | q w = c} ≤ Fintype.card T :=
    (Finset.sum_le_sum fun c _ ↦ Nat.lt_succ_iff.mp (hcon c)).trans (by simp)
  omega

/-- Every connected bipartite tree (`#V₁ + #V₂ = #W + 1`) with `#V₁, #V₂ ≥ 2` admits an edge
`w₁` sharing its `V₁`-endpoint and its `V₂`-endpoint with two other edges `wv, wu ≠ w₁`. -/
theorem exists_cutEdge_bipartiteSpanAdj {V₁ V₂ W : Type*} [Fintype V₁] [Fintype V₂] [Fintype W]
    (q₁ : W → V₁) (q₂ : W → V₂)
    (hconn : ∀ x y : V₁ ⊕ V₂, Relation.EqvGen (bipartiteSpanAdj q₁ q₂ Finset.univ) x y)
    (heq : Fintype.card V₁ + Fintype.card V₂ = Fintype.card W + 1)
    (hc₁ : 2 ≤ Fintype.card V₁) (hc₂ : 2 ≤ Fintype.card V₂) :
    ∃ w₁ : W, (∃ wv ≠ w₁, q₁ wv = q₁ w₁) ∧ (∃ wu ≠ w₁, q₂ wu = q₂ w₁) := by
  classical
  obtain ⟨c₀, hc₀⟩ := hdeg_bipartite q₁ (by omega)
  obtain ⟨d₀, hd₀⟩ := hdeg_bipartite q₂ (by omega)
  let adj := bipartiteSpanAdj q₁ q₂ Finset.univ
  have hsymm : ∀ a b, adj a b → adj b a := by
    rintro _ _ ⟨w, hw, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact ⟨w, hw, .inr ⟨rfl, rfl⟩⟩
    · exact ⟨w, hw, .inl ⟨rfl, rfl⟩⟩
  have hrev : ∀ x y, Relation.ReflTransGen adj x y → Relation.ReflTransGen adj y x := by
    intro x y hxy; induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (hsymm _ _ hbc)).trans ih
  have h_eqv_to_rt : ∀ x y, Relation.EqvGen adj x y → Relation.ReflTransGen adj x y := by
    intro x y hrec; induction hrec with
    | rel _ _ h => exact Relation.ReflTransGen.single h
    | refl _ => exact Relation.ReflTransGen.refl
    | symm _ _ _ ih => exact hrev _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have h_rt_to_chain : ∀ x y, Relation.ReflTransGen adj x y →
      ∃ l : List (V₁ ⊕ V₂), l.IsChain adj ∧ l.head? = some x ∧ l.getLast? = some y := by
    intro x y hrt
    induction hrt using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[y], List.isChain_singleton y, rfl, rfl⟩
    | @head a b hab _ ih =>
      obtain ⟨l, hl, hhead, hlast⟩ := ih
      cases l with
      | nil => simp at hhead
      | cons x' xs =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead; exact ⟨a :: x' :: xs, List.isChain_cons_cons.mpr ⟨hab, hl⟩, rfl, hlast⟩
  have hex_chain := h_rt_to_chain (.inl c₀) (.inr d₀) (h_eqv_to_rt _ _ (hconn _ _))
  have hmin_spec : ∃ m : ℕ, ∃ l : List (V₁ ⊕ V₂), l.length = m ∧ l.IsChain adj ∧
      l.head? = some (.inl c₀) ∧ l.getLast? = some (.inr d₀) :=
    let ⟨l, hl⟩ := hex_chain; ⟨l.length, l, rfl, hl⟩
  let m := Nat.find hmin_spec
  obtain ⟨l, hl_len, hl_chain, hl_head, hl_last⟩ := Nat.find_spec hmin_spec
  cases l with
  | nil => simp at hl_head
  | cons x₀ xs =>
    simp only [List.head?_cons, Option.some.injEq] at hl_head; subst hl_head
    cases xs with
    | nil => simp at hl_last
    | cons x₁ xs' =>
      obtain ⟨hx₀₁, hchain1⟩ := List.isChain_cons_cons.mp hl_chain
      obtain ⟨w₁, _, (⟨hcw₁, hx₁⟩ | ⟨_, hbad⟩)⟩ := hx₀₁
      · have hq₁ : q₁ w₁ = c₀ := Sum.inl.inj hcw₁.symm; subst hx₁
        refine ⟨w₁, ?_, ?_⟩
        · have hcard : 1 < #{w : W | q₁ w = q₁ w₁} := by rw [hq₁]; exact hc₀
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
          by_cases haw : a = w₁
          · exact ⟨b, by rintro rfl; exact hab haw, (Finset.mem_filter.mp hb).2⟩
          · exact ⟨a, haw, (Finset.mem_filter.mp ha).2⟩
        · cases xs' with
          | nil =>
            simp only [List.getLast?_cons_cons, List.getLast?_singleton,
              Option.some.injEq] at hl_last
            have hdq₂ : q₂ w₁ = d₀ := Sum.inr.inj hl_last
            have hcard : 1 < #{w : W | q₂ w = q₂ w₁} := by rw [hdq₂]; exact hd₀
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
            by_cases haw : a = w₁
            · exact ⟨b, by rintro rfl; exact hab haw, (Finset.mem_filter.mp hb).2⟩
            · exact ⟨a, haw, (Finset.mem_filter.mp ha).2⟩
          | cons x₂ xs'' =>
            obtain ⟨hx₁₂, hchain2⟩ := List.isChain_cons_cons.mp hchain1
            have hx₂_ne : x₂ ≠ .inl c₀ := by
              intro hx₂eq
              have hlast2 : (x₂ :: xs'').getLast? = some (.inr d₀) := by
                rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at hl_last; exact hl_last
              have hle : m ≤ (x₂ :: xs'').length := Nat.find_min' hmin_spec
                ⟨x₂ :: xs'', rfl, hchain2, by simp [hx₂eq], hlast2⟩
              dsimp only [m] at hle; rw [← hl_len] at hle; simp at hle
            obtain ⟨w₂, _, (⟨hbad2, _⟩ | ⟨hx₂, hdw₂⟩)⟩ := hx₁₂
            · cases hbad2
            · have hq₂ : q₂ w₂ = q₂ w₁ := (Sum.inr.inj hdw₂).symm
              exact ⟨w₂, fun h ↦ hx₂_ne (by rw [hx₂, h, hq₁]), hq₂⟩
      · cases hbad

/-! ## Section 5: Permutation Cycle Invariance Under Alternating-Color Swaps -/

/-- On a finite type, cycle equivalence is realized by a natural power. -/
theorem sameCycle_exists_nat_pow {α : Type*} [Finite α] (σ : Perm α) {x y : α}
    (h : σ.SameCycle x y) : ∃ m : ℕ, (σ ^ m) x = y := by
  classical
  obtain ⟨k, rfl⟩ := h
  let p := orderOf σ
  have hp : 0 < p := orderOf_pos σ
  have hp1 : σ ^ p = 1 := pow_orderOf_eq_one σ
  have hge : 0 ≤ ((k.natAbs * p : ℕ) : ℤ) + k := by
    have hk : k.natAbs ≤ k.natAbs * p := Nat.le_mul_of_pos_right _ hp
    rcases Int.natAbs_eq k with hpos | hneg <;> omega
  refine ⟨(((k.natAbs * p : ℕ) : ℤ) + k).toNat, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg hge, zpow_add, Perm.mul_apply, zpow_natCast, pow_mul',
    hp1, one_pow, Perm.one_apply]

/-- Multiplying a `B`-invariant permutation by a `B`-crossing swap preserves same-`B` cycles. -/
theorem sameCycle_mul_swap_of_invariant {α : Type*} [Finite α] [DecidableEq α]
    {σ : Perm α} {B : α → Bool} (hB : ∀ z, B (σ z) = B z) {a b x y : α}
    (hab : B a ≠ B b) (hxy : B x = B y) :
    (σ * Equiv.swap a b).SameCycle x y ↔ σ.SameCycle x y := by
  have hBin (z : α) : B (σ⁻¹ z) = B z := by
    have happ : σ (σ⁻¹ z) = z := by simp
    conv_rhs => rw [← happ, hB]
  have hnot_ab : ¬ σ.SameCycle a b := by
    rintro ⟨k, rfl⟩
    have hpow : ∀ m : ℤ, B ((σ ^ m) a) = B a := by
      intro m; induction m using Int.induction_on with
      | zero => simp
      | succ _ ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hB, ih]
      | pred _ ih => rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply, hBin, ih]
    exact hab (hpow k).symm
  constructor
  · intro h
    have h1 : (Equiv.swap a b * σ⁻¹).SameCycle x y := by
      rw [← Equiv.swap_inv a b, ← mul_inv_rev]; exact Equiv.Perm.SameCycle.inv h
    rcases Equiv.Perm.SameCycle.sameCycle_or_of_swap_mul h1 with hσ | ⟨hx, hy⟩
    · exact Equiv.Perm.SameCycle.inv hσ
    · have hsame_of_B {u v : α} (hBu : B u = B v)
          (hu : σ⁻¹.SameCycle u a ∨ σ⁻¹.SameCycle u b)
          (hv : σ⁻¹.SameCycle v a ∨ σ⁻¹.SameCycle v b) : σ.SameCycle u v := by
        have hBsc : ∀ {z w : α}, σ⁻¹.SameCycle z w → B z = B w := by
          rintro z w ⟨k, rfl⟩; induction k using Int.induction_on with
          | zero => simp
          | succ _ ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hBin, ih]
          | pred _ ih =>
            rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply,
              inv_inv, hB, ih]
        rcases hu with hua | hub <;> rcases hv with hva | hvb
        · exact Equiv.Perm.SameCycle.inv (hua.trans hva.symm)
        · exact absurd ((hBsc hua).symm.trans (hBu.trans (hBsc hvb))) hab
        · exact absurd ((hBsc hva).symm.trans (hBu.symm.trans (hBsc hub))) hab
        · exact Equiv.Perm.SameCycle.inv (hub.trans hvb.symm)
      exact hsame_of_B hxy hx hy
  · intro h
    have hb_per : b ∈ Function.periodicPts ⇑(σ⁻¹) := by
      classical
      exact Function.mem_periodicPts.mpr ⟨orderOf σ⁻¹, orderOf_pos σ⁻¹, by
        change (σ⁻¹ ^ orderOf σ⁻¹) b = b
        rw [pow_orderOf_eq_one, Perm.one_apply]⟩
    have hab' : (Equiv.swap a b * σ⁻¹).SameCycle a b :=
      TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle hb_per
        (fun h1 ↦ hnot_ab (Equiv.Perm.SameCycle.inv h1))
    have h1 := Equiv.Perm.SameCycle.swap_mul_of_sameCycle hab' (Equiv.Perm.SameCycle.inv h)
    rw [← Equiv.swap_inv a b, ← mul_inv_rev] at h1
    exact Equiv.Perm.SameCycle.inv h1

/-- Orbit drop and cycle preservation under two disjoint `P`-separated, `B`-crossing swaps. -/
theorem sameCycle_twoInvariantSwap {α : Type*} [Finite α] [DecidableEq α]
    {σ : Perm α} {P B : α → Bool}
    (hP : ∀ x, P (σ x) = P x) (hB : ∀ x, B (σ x) = B x)
    {a₁ b₁ a₂ b₂ : α}
    (hPa1 : P a₁ = true) (hPb1 : P b₁ = true) (hPa2 : P a₂ = false) (hPb2 : P b₂ = false)
    (hBa1 : B a₁ = true) (hBb1 : B b₁ = false) (hBa2 : B a₂ = true) (hBb2 : B b₂ = false) :
    let σ' := σ * Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂
    orbitCount σ' + 2 = orbitCount σ ∧
      σ'.SameCycle a₁ b₁ ∧ σ'.SameCycle a₂ b₂ ∧
      ∀ x y, B x = B y → P x = P y → (σ'.SameCycle x y ↔ σ.SameCycle x y) := by
  classical
  let σ₁ := σ * Equiv.swap a₁ b₁
  let σ₂ := σ * Equiv.swap a₂ b₂
  let σ' := σ₁ * Equiv.swap a₂ b₂
  have hsc1 : ∀ x y, B x = B y → (σ₁.SameCycle x y ↔ σ.SameCycle x y) :=
    fun x y hxy ↦ sameCycle_mul_swap_of_invariant hB (by rw [hBa1, hBb1]; decide) hxy
  have hsc2_inv : ∀ x y, B x = B y → (σ₂.SameCycle x y ↔ σ.SameCycle x y) :=
    fun x y hxy ↦ sameCycle_mul_swap_of_invariant hB (by rw [hBa2, hBb2]; decide) hxy
  have hP1 (z : α) : P (σ₁ z) = P z := by
    rw [Perm.mul_apply, hP]; by_cases hz1 : z = a₁
    · subst hz1; simp [hPa1, hPb1]
    · by_cases hz2 : z = b₁
      · subst hz2; simp [hPa1, hPb1]
      · simp [Equiv.swap_apply_of_ne_of_ne hz1 hz2]
  have hP2 (z : α) : P (σ₂ z) = P z := by
    rw [Perm.mul_apply, hP]; by_cases hz1 : z = a₂
    · subst hz1; simp [hPa2, hPb2]
    · by_cases hz2 : z = b₂
      · subst hz2; simp [hPa2, hPb2]
      · simp [Equiv.swap_apply_of_ne_of_ne hz1 hz2]
  let B' : α → Bool := fun z ↦ if P z then true else B z
  have hB' (z : α) : B' (σ₁ z) = B' z := by
    dsimp only [B']
    have hzP := hP1 z
    by_cases hp : P z = true
    · simp [hp, hzP]
    · have hp' : P (σ₁ z) ≠ true := fun h ↦ hp (hzP ▸ h)
      have ha1 : z ≠ a₁ := fun h ↦ hp (h ▸ hPa1)
      have hb1 : z ≠ b₁ := fun h ↦ hp (h ▸ hPb1)
      simp only [hp, hp']
      change B (σ (Equiv.swap a₁ b₁ z)) = B z
      rw [Equiv.swap_apply_of_ne_of_ne ha1 hb1, hB]
  let B'' : α → Bool := fun z ↦ if P z then B z else true
  have hB'' (z : α) : B'' (σ₂ z) = B'' z := by
    dsimp only [B'']
    have hzP := hP2 z
    by_cases hp : P z = true
    · have ha2 : z ≠ a₂ := fun h ↦ by rw [h, hPa2] at hp; cases hp
      have hb2 : z ≠ b₂ := fun h ↦ by rw [h, hPb2] at hp; cases hp
      simp only [hp, hzP, ↓reduceIte]
      change B (σ (Equiv.swap a₂ b₂ z)) = B z
      rw [Equiv.swap_apply_of_ne_of_ne ha2 hb2, hB]
    · simp [hp, hzP]
  have hBa1'' : B'' a₁ = true := by simp [B'', hPa1, hBa1]
  have hBb1'' : B'' b₁ = false := by simp [B'', hPb1, hBb1]
  have hBa2' : B' a₂ = true := by simp [B', hPa2, hBa2]
  have hBb2' : B' b₂ = false := by simp [B', hPb2, hBb2]
  have hdisj_sw : Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂ = Equiv.swap a₂ b₂ * Equiv.swap a₁ b₁ := by
    have ha12 : a₁ ≠ a₂ := fun h ↦ by rw [h, hPa2] at hPa1; cases hPa1
    have ha1b2 : a₁ ≠ b₂ := fun h ↦ by rw [h, hPb2] at hPa1; cases hPa1
    have hb1a2 : b₁ ≠ a₂ := fun h ↦ by rw [h, hPa2] at hPb1; cases hPb1
    have hb12 : b₁ ≠ b₂ := fun h ↦ by rw [h, hPb2] at hPb1; cases hPb1
    ext z; rw [Perm.mul_apply, Perm.mul_apply]
    by_cases h1 : z = a₁
    · subst h1
      rw [Equiv.swap_apply_of_ne_of_ne ha12 ha1b2, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hb1a2 hb12]
    · by_cases h2 : z = b₁
      · subst h2
        rw [Equiv.swap_apply_of_ne_of_ne hb1a2 hb12, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne ha12 ha1b2]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        by_cases h3 : z = a₂
        · subst h3; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha1b2.symm hb12.symm]
        · by_cases h4 : z = b₂
          · subst h4
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha12.symm hb1a2.symm]
          · rw [Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hcomm : σ' = σ₂ * Equiv.swap a₁ b₁ := by
    dsimp only [σ', σ₁, σ₂]; rw [mul_assoc, hdisj_sw, ← mul_assoc]
  have hnot_12 {τ : Perm α} {Bτ : α → Bool} (hBτ : ∀ z, Bτ (τ z) = Bτ z) {u v : α}
      (huv : Bτ u ≠ Bτ v) : (τ * Equiv.swap u v).SameCycle u v ∧
        orbitCount (τ * Equiv.swap u v) + 1 = orbitCount τ := by
    have hBin (z : α) : Bτ (τ⁻¹ z) = Bτ z := by
      have happ : τ (τ⁻¹ z) = z := by simp
      conv_rhs => rw [← happ, hBτ]
    have hnot : ¬ τ.SameCycle u v := by
      rintro ⟨k, hk⟩
      have hpow : ∀ m : ℤ, Bτ ((τ ^ m) u) = Bτ u := by
        intro m; induction m using Int.induction_on with
        | zero => simp
        | succ _ ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hBτ, ih]
        | pred _ ih =>
          rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply, hBin, ih]
      have hc := hpow k; rw [hk] at hc; exact huv hc.symm
    refine ⟨?_, TauCeti.orbitCount_mul_swap_add_one_of_not_sameCycle hnot⟩
    have hv_per : v ∈ Function.periodicPts ⇑(τ⁻¹) :=
      Function.mem_periodicPts.mpr ⟨orderOf τ⁻¹, orderOf_pos τ⁻¹, by
        change (τ⁻¹ ^ orderOf τ⁻¹) v = v
        rw [pow_orderOf_eq_one, Perm.one_apply]⟩
    have hsc_inv : (Equiv.swap u v * τ⁻¹).SameCycle u v :=
      TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle (σ := τ⁻¹) hv_per
        (fun h1 ↦ hnot (Equiv.Perm.SameCycle.inv h1))
    have hinv := Equiv.Perm.SameCycle.inv hsc_inv
    rwa [mul_inv_rev, Equiv.swap_inv, inv_inv] at hinv
  have horb1 : orbitCount σ₁ + 1 = orbitCount σ :=
    (hnot_12 hB (u := a₁) (v := b₁) (by rw [hBa1, hBb1]; decide)).2
  have h2_sc := hnot_12 hB' (u := a₂) (v := b₂) (by rw [hBa2', hBb2']; decide)
  have h1_sc := hnot_12 hB'' (u := a₁) (v := b₁) (by rw [hBa1'', hBb1'']; decide)
  have hsc_B' : ∀ x y, B' x = B' y → (σ'.SameCycle x y ↔ σ₁.SameCycle x y) :=
    fun x y hxy ↦ sameCycle_mul_swap_of_invariant hB' (by rw [hBa2', hBb2']; decide) hxy
  have hsc_B'' : ∀ x y, B'' x = B'' y →
      ((σ₂ * Equiv.swap a₁ b₁).SameCycle x y ↔ σ₂.SameCycle x y) :=
    fun x y hxy ↦ sameCycle_mul_swap_of_invariant hB'' (by rw [hBa1'', hBb1'']; decide) hxy
  refine ⟨?_, ?_, h2_sc.1, fun x y hBxy hPxy ↦ ?_⟩
  · have horb2 : orbitCount σ' + 1 = orbitCount σ₁ := h2_sc.2
    change orbitCount σ' + 2 = orbitCount σ; omega
  · change σ'.SameCycle a₁ b₁; rw [hcomm]; exact h1_sc.1
  · cases hPx : P x
    · have hPy : P y = false := hPxy.symm.trans hPx
      have hB'xy : B' x = B' y := by simp [B', hPx, hPy, hBxy]
      exact (hsc_B' x y hB'xy).trans (hsc1 x y hBxy)
    · have hPy : P y = true := hPxy.symm.trans hPx
      have hB''xy : B'' x = B'' y := by simp [B'', hPx, hPy, hBxy]
      change σ'.SameCycle x y ↔ σ.SameCycle x y
      rw [hcomm]; exact (hsc_B'' x y hB''xy).trans (hsc2_inv x y hBxy)

/-- Splicing an involution `ep0` by two `σ'`-same-cycle swaps keeps `ep` and `ep0`
cycle-equivalent. -/
theorem sameCycle_edgePair_of_twoInvariantSwap {α : Type*} [DecidableEq α]
    {σ' ep ep0 : Perm α} {a₁ b₁ a₂ b₂ : α}
    (ha1 : σ'.SameCycle a₁ b₁) (ha2 : σ'.SameCycle a₂ b₂)
    (hep_eq : ep = ep0 * Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂)
    (he0a1 : ep0 a₁ = a₂) (he0b1 : ep0 b₁ = b₂)
    (he0a2 : ep0 a₂ = a₁) (he0b2 : ep0 b₂ = b₁)
    (ha1b1 : a₁ ≠ b₁) (ha1a2 : a₁ ≠ a₂) (ha1b2 : a₁ ≠ b₂)
    (hb1a2 : b₁ ≠ a₂) (hb1b2 : b₁ ≠ b₂) (ha2b2 : a₂ ≠ b₂) (z : α) :
    σ'.SameCycle (ep z) (ep0 z) := by
  rw [hep_eq, Perm.mul_apply, Perm.mul_apply]
  by_cases h1 : z = a₁
  · subst h1
    rw [Equiv.swap_apply_of_ne_of_ne ha1a2 ha1b2, Equiv.swap_apply_left, he0b1, he0a1]
    exact ha2.symm
  · by_cases h2 : z = b₁
    · subst h2
      rw [Equiv.swap_apply_of_ne_of_ne hb1a2 hb1b2, Equiv.swap_apply_right, he0a1, he0b1]
      exact ha2
    · by_cases h3 : z = a₂
      · subst h3
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha1b2.symm hb1b2.symm, he0b2,
          he0a2]
        exact ha1.symm
      · by_cases h4 : z = b₂
        · subst h4
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha1a2.symm hb1a2.symm, he0a2,
            he0b2]
          exact ha1
        · rw [Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Cycle equivalence under a conjugated sum permutation restricts to the left summand. -/
theorem sameCycle_permCongr_sumCongr_inl {α β γ : Type*} (e : α ⊕ β ≃ γ)
    (σ₁ : Perm α) (σ₂ : Perm β) {x y : α}
    (h : (e.permCongr (Perm.sumCongr σ₁ σ₂)).SameCycle (e (.inl x)) (e (.inl y))) :
    σ₁.SameCycle x y := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have hpow (m : ℤ) : ((e.permCongr (Perm.sumCongr σ₁ σ₂)) ^ m) (e (.inl x)) =
      e (.inl ((σ₁ ^ m) x)) := by
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [show (i : ℤ) + 1 = 1 + (i : ℤ) from add_comm _ _, zpow_add, zpow_one, Perm.mul_apply,
        ih, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inl,
        zpow_add, zpow_one, Perm.mul_apply]
    | pred m ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply, ih]
      have hinv : (e.permCongr (Perm.sumCongr σ₁ σ₂))⁻¹ (e (.inl ((σ₁ ^ (-(m : ℤ))) x))) =
          e (.inl (σ₁⁻¹ ((σ₁ ^ (-(m : ℤ))) x))) := by
        rw [Perm.inv_eq_iff_eq, Equiv.permCongr_apply]; simp
      rw [hinv, zpow_add σ₁ (-1) (-(m : ℤ)), zpow_neg_one, Perm.mul_apply]
  rw [hpow k] at hk; exact Sum.inl.inj (e.injective hk)

/-- Cycle equivalence under a conjugated sum permutation restricts to the right summand. -/
theorem sameCycle_permCongr_sumCongr_inr {α β γ : Type*} (e : α ⊕ β ≃ γ)
    (σ₁ : Perm α) (σ₂ : Perm β) {x y : β}
    (h : (e.permCongr (Perm.sumCongr σ₁ σ₂)).SameCycle (e (.inr x)) (e (.inr y))) :
    σ₂.SameCycle x y := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have hpow (m : ℤ) : ((e.permCongr (Perm.sumCongr σ₁ σ₂)) ^ m) (e (.inr x)) =
      e (.inr ((σ₂ ^ m) x)) := by
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [show (i : ℤ) + 1 = 1 + (i : ℤ) from add_comm _ _, zpow_add, zpow_one, Perm.mul_apply,
        ih, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inr,
        zpow_add, zpow_one, Perm.mul_apply]
    | pred m ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply, ih]
      have hinv : (e.permCongr (Perm.sumCongr σ₁ σ₂))⁻¹ (e (.inr ((σ₂ ^ (-(m : ℤ))) x))) =
          e (.inr (σ₂⁻¹ ((σ₂ ^ (-(m : ℤ))) x))) := by
        rw [Perm.inv_eq_iff_eq, Equiv.permCongr_apply]; simp
      rw [hinv, zpow_add σ₂ (-1) (-(m : ℤ)), zpow_neg_one, Perm.mul_apply]
  rw [hpow k] at hk; exact Sum.inr.inj (e.injective hk)

end KnotTheory.ZeckendorfTaitFox

end
