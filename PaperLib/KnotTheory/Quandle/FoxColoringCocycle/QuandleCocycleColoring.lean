module

public import PaperLib.KnotTheory.Quandle.FoxColoringCocycle.QuandleColoringMoves
public import TauCeti.KnotTheory.BraidWord.PDCode
public import TauCeti.KnotTheory.PDCode.Trefoil

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Circle.Basic
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Three.Basic

/-!
# Reidemeister III Quandle Coloring Invariance, Knot Separation, and CJKLS Cocycle Invariants

Reidemeister III coloring equivalence, full Reidemeister I--III invariance of quandle coloring
counts (`quandleColoringCount_reidemeisterInv`), Fox/dihedral separation of the trefoil and
figure-eight knots, Reidemeister III Boltzmann weight invariance, the full CJKLS 2-cocycle
partition-function invariance theorem (`quandleTwoCocycle_boltzmannInv`), and Solomon link
separation via `Quandle.dihedralFourCocycle`.
-/

public section

open scoped Quandles
open LaurentPolynomial TauCeti TauCeti.OrientedPDCode TauCeti.PDCode

namespace KnotTheory.QuandleKauffmanSurface

private lemma underIncomingSlot_cases {n : ℕ} (D : OrientedPDCode n) (i : Fin n) :
    (D.overPair i = false ∧ underIncomingSlot D i = 3) ∨
    (D.overPair i = false ∧ underIncomingSlot D i = 1) ∨
    (D.overPair i = true ∧ underIncomingSlot D i = 2) ∨
    (D.overPair i = true ∧ underIncomingSlot D i = 0) := by
  have h02 := D.orientation_crossing_of_add_two_eq i (s := 0) (t := 2) rfl
  have h13 := D.orientation_crossing_of_add_two_eq i (s := 1) (t := 3) rfl
  have mk (s : Fin 4) (h : D.isOver i s = false) (ho : D.orientation (D.crossing i s) = false) :=
    (underIncomingSlot_eq_iff D i s).mpr ⟨h, ho⟩
  cases hb : D.overPair i <;>
    [cases ho : D.orientation (D.crossing i 1); cases ho : D.orientation (D.crossing i 0)]
  · exact .inr (.inl ⟨rfl, mk 1 (by simp [isOver_def, hb]) ho⟩)
  · exact .inl ⟨rfl, mk 3 (by simp [isOver_def, hb]) (by rw [h13, ho]; rfl)⟩
  · exact .inr (.inr (.inr ⟨rfl, mk 0 (by simp [isOver_def, hb]) ho⟩))
  · exact .inr (.inr (.inl ⟨rfl, mk 2 (by simp [isOver_def, hb]) (by rw [h02, ho]; rfl)⟩))

private lemma slot_act_eq {n m : ℕ} {D₁ : OrientedPDCode n} {D₂ : OrientedPDCode m}
    {Q : Type*} [RackStruct Q] (c : QuandleColoring D₁ Q) (i₁ : Fin n) {i₂ : Fin m} {s : Fin 4}
    (d : Fin 4) {a₀ a₁ a₂ : Q} (hov : D₂.isOver i₂ s = D₁.isOver i₁ (s + d))
    (hsign : D₂.crossingSign i₂ = D₁.crossingSign i₁)
    (hor : D₂.orientation (D₂.crossing i₂ s) = D₁.orientation (D₁.crossing i₁ (s + d)))
    (ha2 : a₂ = c.halfEdgeColor (D₁.crossing i₁ (s + 2 + d)))
    (ha1 : a₁ = c.halfEdgeColor (D₁.crossing i₁ (s + 1 + d)))
    (ha0 : a₀ = c.halfEdgeColor (D₁.crossing i₁ (s + d))) :
    a₂ = crossingSlotAct D₂ Q i₂ s a₁ a₀ := by
  rw [crossingSlotAct_def, hov, hsign, hor, ← crossingSlotAct_def, ha2, ha1, ha0,
    show s + 2 + d = s + d + 2 by abel, show s + 1 + d = s + d + 1 by abel]
  exact c.slot_eq i₁ (s + d)

private lemma slot_act_eq₀ {n m : ℕ} {D₁ : OrientedPDCode n} {D₂ : OrientedPDCode m}
    {Q : Type*} [RackStruct Q] (c : QuandleColoring D₁ Q) (i₁ : Fin n) {i₂ : Fin m} {s : Fin 4}
    {a₀ a₁ a₂ : Q} (hov : D₂.isOver i₂ s = D₁.isOver i₁ s)
    (hsign : D₂.crossingSign i₂ = D₁.crossingSign i₁)
    (hor : D₂.orientation (D₂.crossing i₂ s) = D₁.orientation (D₁.crossing i₁ s))
    (ha2 : a₂ = c.halfEdgeColor (D₁.crossing i₁ (s + 2)))
    (ha1 : a₁ = c.halfEdgeColor (D₁.crossing i₁ (s + 1)))
    (ha0 : a₀ = c.halfEdgeColor (D₁.crossing i₁ s)) : a₂ = crossingSlotAct D₂ Q i₂ s a₁ a₀ :=
  slot_act_eq c i₁ 0 (by simpa using hov) hsign (by simpa using hor)
    (by simpa using ha2) (by simpa using ha1) (by simpa using ha0)

private lemma crossingTerm_congr {n m : ℕ} {D₁ : OrientedPDCode n} {D₂ : OrientedPDCode m}
    {Q A : Type*} [RackStruct Q] [AddCommGroup A] (φ : Q × Q → A) (c₁ : QuandleColoring D₁ Q)
    (c₂ : QuandleColoring D₂ Q) (i₁ : Fin n) (i₂ : Fin m) (d : Fin 4)
    (hsign : D₁.crossingSign i₁ = D₂.crossingSign i₂)
    (hov : ∀ s, D₁.isOver i₁ s = D₂.isOver i₂ (s + d))
    (hor : ∀ s, D₁.orientation (D₁.crossing i₁ s) = D₂.orientation (D₂.crossing i₂ (s + d)))
    (hcol : ∀ s, c₁.halfEdgeColor (D₁.crossing i₁ s) = c₂.halfEdgeColor (D₂.crossing i₂ (s + d))) :
    D₁.crossingSign i₁ • φ (c₁.overColor i₁, c₁.canonicalUnderColor i₁) =
      D₂.crossingSign i₂ • φ (c₂.overColor i₂, c₂.canonicalUnderColor i₂) := by
  have hu : underIncomingSlot D₁ i₁ + d = underIncomingSlot D₂ i₂ :=
    ((underIncomingSlot_eq_iff D₂ i₂ _).mpr ⟨by rw [← hov, isOver_underIncomingSlot],
      by rw [← hor, orientation_underIncomingSlot]⟩).symm
  have hovC : c₁.overColor i₁ = c₂.overColor i₂ := by
    simp only [QuandleColoring.overColor_def, hcol, ← hu]; congr 2; abel
  have hinC : c₁.underInColor i₁ = c₂.underInColor i₂ := by
    simp only [QuandleColoring.underInColor_def, hcol, ← hu]
  have houtC : c₁.underOutColor i₁ = c₂.underOutColor i₂ := by
    simp only [QuandleColoring.underOutColor_def, hcol, ← hu]; congr 2; abel
  simp only [QuandleColoring.canonicalUnderColor_def, hsign, hovC, hinC, houtC]

section ReidemeisterThreeAndCounts
/-! #### Reidemeister III move and coloring count invariance -/
private def r3Out2 {Q : Type*} [RackStruct Q] (b o3 : Bool) (a0 a3 : Q) : Q :=
  if !b then a0 else if !o3 then a3 ◃ a0 else a3 ◃⁻¹ a0

private def r3Out1 {Q : Type*} [RackStruct Q] (b o0 : Bool) (a0 a3 : Q) : Q :=
  if b then a3 else if o0 then a0 ◃ a3 else a0 ◃⁻¹ a3

private abbrev r3Mat : Fin 3 → Fin 4 → Fin 3 × Fin 4 :=
  ![![(1, 0), (0, 2), (1, 2), (0, 0)], ![(2, 0), (0, 1), (2, 2), (0, 3)],
    ![(2, 3), (1, 1), (2, 1), (1, 3)]]

private lemma r3_cross_recover {m : ℕ} (D : OrientedPDCode m) (i : Fin m) {Q : Type*}
    [RackStruct Q] (col : QuandleColoring D Q) :
    col.halfEdgeColor (D.crossing i 2) = r3Out2 (D.overPair i) (D.orientation (D.crossing i 3))
      (col.halfEdgeColor (D.crossing i 0)) (col.halfEdgeColor (D.crossing i 3)) ∧
    col.halfEdgeColor (D.crossing i 1) = r3Out1 (D.overPair i) (D.orientation (D.crossing i 0))
      (col.halfEdgeColor (D.crossing i 0)) (col.halfEdgeColor (D.crossing i 3)) := by
  have h13 : D.orientation (D.crossing i 1) = !D.orientation (D.crossing i 3) := by
    have h := D.orientation_crossing_of_add_two_eq i (s := 1) (t := 3) rfl; rw [h, Bool.not_not]
  have hs := D.crossingSign_def i; have r0 := col.slot_eq i 0; have r3 := col.slot_eq i 3
  rw [crossingSlotAct_def] at r0 r3
  simp only [isOver_zero, isOver_three, zero_add, show (3 + 2 : Fin 4) = 1 from rfl,
    show (3 + 1 : Fin 4) = 0 from rfl, PDCode.crossing_apply] at h13 hs r0 r3 ⊢
  cases hb : D.overPair i <;> cases ho0 : D.orientation (D.halfEdge (crossingSlotEquiv m (i,
    0))) <;>
    cases ho3 : D.orientation (D.halfEdge (crossingSlotEquiv m (i, 3))) <;>
    simp only [hb, ho0, ho3, hs, h13, r3Out2, r3Out1, Bool.false_eq_true, Bool.true_eq_false,
      Bool.not_false, Bool.not_true, bne_self_eq_false, Bool.bne_false, Bool.bne_true,
      Int.reduceNeg, Int.reduceEq, ite_true, ite_false] at r0 r3 ⊢ <;>
    first | exact ⟨r0, r3⟩ | (rw [r3] at r0; exact ⟨r0, r3⟩)

private lemma r3_cross_solve {m : ℕ} (D : OrientedPDCode m) (i : Fin m) {Q : Type*}
    [RackStruct Q] (v : Fin (4 * m) → Q) (b o0 o3 : Bool) (hb : D.overPair i = b)
    (ho0 : D.orientation (D.crossing i 0) = o0) (ho3 : D.orientation (D.crossing i 3) = o3)
    (h2 : v (D.crossing i 2) = r3Out2 b o3 (v (D.crossing i 0)) (v (D.crossing i 3)))
    (h1 : v (D.crossing i 1) = r3Out1 b o0 (v (D.crossing i 0)) (v (D.crossing i 3))) (s : Fin 4) :
    v (D.crossing i (s + 2)) =
      crossingSlotAct D Q i s (v (D.crossing i (s + 1))) (v (D.crossing i s)) := by
  have h13 : D.orientation (D.crossing i 1) = !D.orientation (D.crossing i 3) := by
    have h := D.orientation_crossing_of_add_two_eq i (s := 1) (t := 3) rfl; rw [h, Bool.not_not]
  have h02 := D.orientation_crossing_of_add_two_eq i (s := 0) (t := 2) rfl
  have hs := D.crossingSign_def i; rw [crossingSlotAct_def]; simp only [PDCode.crossing_apply] at *
  cases b <;> cases o0 <;> cases o3 <;> fin_cases s <;>
    simp [isOver_def, hb, hs, h13, h02, ho0, ho3, h1, h2, r3Out2, r3Out1]

private lemma r3_fwd_algebra {Q : Type*} [RackStruct Q] (b0 b1 b2 o0 o1 o2 : Bool)
    (hacyc : b0 = b2 → b1 = b0) (a00 a03 a13 : Q) :
    let n02 := r3Out2 b2 o2 a03 a13; let n01 := r3Out1 b2 o1 a03 a13
    let n12 := r3Out2 b1 o2 a00 n01; let n11 := r3Out1 b1 o0 a00 n01
    let n22 := r3Out2 b0 o1 n12 n02; let n21 := r3Out1 b0 o0 n12 n02
    let k02 := r3Out2 b0 o1 a00 a03; let k01 := r3Out1 b0 o0 a00 a03
    let k12 := r3Out2 b1 o2 k02 a13; let k11 := r3Out1 b1 o0 k02 a13
    let k22 := r3Out2 b2 o2 k01 k11; let k21 := r3Out1 b2 o1 k01 k11
    n22 = k12 ∧ n21 = k22 ∧ n11 = k21 := by
  have dai (x y z : Q) : x ◃ (y ◃⁻¹ z) = (x ◃ y) ◃⁻¹ (x ◃ z) := (Rack.left_cancel (x ◃ y)).mp
    (by rw [Rack.act_invAct_eq, ← Shelf.self_distrib, Rack.act_invAct_eq])
  have dia (x y z : Q) : x ◃⁻¹ (y ◃ z) = (x ◃⁻¹ y) ◃ (x ◃⁻¹ z) :=
    (Rack.left_cancel_inv (x ◃⁻¹ y)).mp
      (by rw [Rack.invAct_act_eq, ← Rack.self_distrib_inv, Rack.invAct_act_eq])
  have yaa (x u z : Q) : u ◃ (x ◃ z) = x ◃ ((x ◃⁻¹ u) ◃ z) := by
    rw [Shelf.self_distrib (x := x), Rack.act_invAct_eq]
  have yii (x u z : Q) : u ◃⁻¹ (x ◃⁻¹ z) = x ◃⁻¹ ((x ◃ u) ◃⁻¹ z) := by
    rw [Rack.self_distrib_inv (x := x), Rack.invAct_act_eq]
  have yia (x u z : Q) : u ◃⁻¹ (x ◃ z) = x ◃ ((x ◃⁻¹ u) ◃⁻¹ z) := by rw [dai, Rack.act_invAct_eq]
  have yai (x u z : Q) : u ◃ (x ◃⁻¹ z) = x ◃⁻¹ ((x ◃ u) ◃ z) := by rw [dia, Rack.invAct_act_eq]
  cases b0 <;> cases b1 <;> cases b2 <;> try exact absurd (hacyc rfl) (by decide)
  all_goals cases o0 <;> cases o1 <;> cases o2 <;>
    simp only [r3Out2, r3Out1, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  all_goals refine ⟨?_, ?_, ?_⟩ <;> (
    first | trivial | exact Shelf.self_distrib | exact Rack.self_distrib_inv | exact dai _ _ _ |
      exact dia _ _ _ | exact yaa _ _ _ | exact yii _ _ _ | exact yia _ _ _ | exact yai _ _ _ |
      exact Shelf.self_distrib.symm | exact Rack.self_distrib_inv.symm | exact (dai _ _ _).symm |
      exact (dia _ _ _).symm | exact (yaa _ _ _).symm | exact (yii _ _ _).symm |
      exact (yia _ _ _).symm | exact (yai _ _ _).symm)

private def r3OldTable {Q : Type*} [RackStruct Q] (b0 b1 b2 o0 o1 o2 : Bool) (a00 a03 a13 : Q) :
    Fin 3 → Fin 4 → Q :=
  let k02 := r3Out2 b0 o1 a00 a03; let k01 := r3Out1 b0 o0 a00 a03
  let k12 := r3Out2 b1 o2 k02 a13; let k11 := r3Out1 b1 o0 k02 a13
  let k22 := r3Out2 b2 o2 k01 k11; let k21 := r3Out1 b2 o1 k01 k11
  ![![a00, k01, k02, a03], ![k02, k11, k12, a13], ![k01, k21, k22, k11]]

private def r3NewTable {Q : Type*} [RackStruct Q] (b0 b1 b2 o0 o1 o2 : Bool) (a00 a03 a13 : Q) :
    Fin 3 → Fin 4 → Q :=
  let n02 := r3Out2 b2 o2 a03 a13; let n01 := r3Out1 b2 o1 a03 a13
  let n12 := r3Out2 b1 o2 a00 n01; let n11 := r3Out1 b1 o0 a00 n01
  let n22 := r3Out2 b0 o1 n12 n02; let n21 := r3Out1 b0 o0 n12 n02
  ![![a03, n01, n02, a13], ![a00, n11, n12, n01], ![n12, n21, n22, n02]]

private lemma r3_crossing {n : ℕ} (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n) (i : Fin n)
    (s : Fin 4) : (D.reidemeisterThree c).crossing i s = D.crossing i s := by
  rw [PDCode.crossing_apply, toPDCode_reidemeisterThree, reidemeisterThree_halfEdge,
    ← PDCode.crossing_apply]

private lemma r3_triangle_orientations {n : ℕ} (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangleArcs c) :
    D.orientation (D.crossing (c 1) 0) = D.orientation (D.crossing (c 0) 0) ∧
    D.orientation (D.crossing (c 2) 0) = D.orientation (D.crossing (c 0) 3) ∧
    D.orientation (D.crossing (c 2) 3) = D.orientation (D.crossing (c 1) 3) := by
  obtain ⟨h01, h12, h02⟩ := (hasReidemeisterThreeTriangleArcs_iff D.toPDCode c).mp h
  refine ⟨?_, ?_, ?_⟩
  · have he := D.orientation_edgePair (D.crossing (c 0) 2); rw [h01] at he
    rw [he, D.orientation_crossing_of_add_two_eq (c 0) (s := 0) (t := 2) rfl, Bool.not_not]
  · have he := D.orientation_edgePair (D.crossing (c 0) 1); rw [h02] at he
    rw [he, ← Bool.not_inj_iff, ← D.orientation_crossing_of_add_two_eq (c 0) (s := 1) (t := 3) rfl]
  · have he := D.orientation_edgePair (D.crossing (c 1) 1); rw [h12] at he
    rw [he, ← Bool.not_inj_iff, ← D.orientation_crossing_of_add_two_eq (c 1) (s := 1) (t := 3) rfl]

private lemma r3_orientation_new {n : ℕ} (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n) {j l : Fin 3}
    {s t : Fin 4} (hst : r3Mat j s = (l, t)) :
    (D.reidemeisterThree c).orientation (D.crossing (c l) t) =
      D.orientation (D.crossing (c j) s) := by
  dsimp [r3Mat] at hst
  rw [orientation_reidemeisterThree_crossing,
    (Equiv.symm_apply_eq _).mpr (by rw [reidemeisterThreeSlots_apply, hst])]

private lemma r3_col_table {n : ℕ} (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangleArcs c) {Q : Type*} [RackStruct Q]
    (col : QuandleColoring D Q) (j : Fin 3) (s : Fin 4) :
    col.halfEdgeColor (D.crossing (c j) s) = r3OldTable (D.overPair (c 0)) (D.overPair (c 1))
      (D.overPair (c 2)) (D.orientation (D.crossing (c 0) 0)) (D.orientation (D.crossing (c 0) 3))
      (D.orientation (D.crossing (c 1) 3)) (col.halfEdgeColor (D.crossing (c 0) 0))
      (col.halfEdgeColor (D.crossing (c 0) 3)) (col.halfEdgeColor (D.crossing (c 1) 3)) j s := by
  obtain ⟨ha01, ha12, ha02⟩ := (hasReidemeisterThreeTriangleArcs_iff D.toPDCode c).mp h
  obtain ⟨ho10, ho20, ho23⟩ := r3_triangle_orientations D c h
  have hr0 := r3_cross_recover D (c 0) col; have hr1 := r3_cross_recover D (c 1) col
  have hr2 := r3_cross_recover D (c 2) col
  have he01 := (col.edgePair_eq (D.crossing (c 0) 2)).symm.trans (congrArg _ ha01)
  have he12 := (col.edgePair_eq (D.crossing (c 1) 1)).symm.trans (congrArg _ ha12)
  have he02 := (col.edgePair_eq (D.crossing (c 0) 1)).symm.trans (congrArg _ ha02)
  rw [ho10, ← he01] at hr1; rw [ho20, ho23, ← he02, ← he12] at hr2
  have hc02 := hr0.1; have hc01 := hr0.2; have hc10 := he01.symm.trans hc02
  have hc12 := hr1.1.trans (by rw [hc02]); have hc11 := hr1.2.trans (by rw [hc02])
  have hc20 := he02.symm.trans hc01; have hc23 := he12.symm.trans hc11
  have hc22 := hr2.1.trans (by rw [hc01, hc11]); have hc21 := hr2.2.trans (by rw [hc01, hc11])
  fin_cases j <;> fin_cases s <;> dsimp [r3OldTable] <;> (
    first | exact hc01 | exact hc02 | exact hc10 | exact hc11 | exact hc12 |
      exact hc20 | exact hc21 | exact hc22 | exact hc23)

private lemma r3_col'_table {n : ℕ} (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangleArcs c) {Q : Type*} [RackStruct Q]
    (col' : QuandleColoring (D.reidemeisterThree c) Q) (j : Fin 3) (s : Fin 4) :
    col'.halfEdgeColor (D.crossing (c j) s) = r3NewTable (D.overPair (c 0)) (D.overPair (c 1))
      (D.overPair (c 2)) (D.orientation (D.crossing (c 0) 0)) (D.orientation (D.crossing (c 0) 3))
      (D.orientation (D.crossing (c 1) 3)) (col'.halfEdgeColor (D.crossing (c 1) 0))
      (col'.halfEdgeColor (D.crossing (c 0) 0)) (col'.halfEdgeColor (D.crossing (c 0) 3)) j s := by
  obtain ⟨hb01, hb12, hb02⟩ := D.toPDCode.reidemeisterThree_triangleArcs c h
  simp only [← toPDCode_reidemeisterThree] at hb01 hb12 hb02
  obtain ⟨ho10, ho20, ho23⟩ := r3_triangle_orientations D c h
  have hr0 := r3_cross_recover (D.reidemeisterThree c) (c 0) col'
  have hr1 := r3_cross_recover (D.reidemeisterThree c) (c 1) col'
  have hr2 := r3_cross_recover (D.reidemeisterThree c) (c 2) col'
  have he01 := (col'.edgePair_eq (D.crossing (c 0) 1)).symm.trans (congrArg _ hb01)
  have he12 := (col'.edgePair_eq (D.crossing (c 1) 2)).symm.trans (congrArg _ hb12)
  have he02 := (col'.edgePair_eq (D.crossing (c 0) 2)).symm.trans (congrArg _ hb02)
  have h10 := c.injective.ne (by decide : (1 : Fin 3) ≠ 0)
  have h12 := c.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  rw [r3_crossing, r3_crossing, r3_crossing, r3_crossing] at hr0 hr1 hr2
  simp only [toPDCode_reidemeisterThree, reidemeisterThree_overPair, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h10 h12] at hr0 hr1 hr2
  rw [r3_orientation_new D c (j := 0) (s := 3) rfl,
    r3_orientation_new D c (j := 1) (s := 3) rfl] at hr0
  rw [r3_orientation_new D c (j := 0) (s := 0) rfl, r3_orientation_new D c (j := 2) (s := 3) rfl,
    ho23, ← he01] at hr1
  rw [r3_orientation_new D c (j := 1) (s := 0) rfl, r3_orientation_new D c (j := 2) (s := 0) rfl,
    ho10, ho20, ← he12, ← he02] at hr2
  have hc02 := hr0.1; have hc01 := hr0.2; have hc13 := he01.symm.trans hc01
  have hc12 := hr1.1.trans (by rw [hc01]); have hc11 := hr1.2.trans (by rw [hc01])
  have hc20 := he12.symm.trans hc12; have hc23 := he02.symm.trans hc02
  have hc22 := hr2.1.trans (by rw [hc12, hc02]); have hc21 := hr2.2.trans (by rw [hc12, hc02])
  fin_cases j <;> fin_cases s <;> dsimp [r3NewTable] <;> (
    first | exact hc01 | exact hc02 | exact hc11 | exact hc12 | exact hc13 |
      exact hc20 | exact hc21 | exact hc22 | exact hc23)

private def r3Map {n : ℕ} (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n) {Q : Type*}
    (tbl : Bool → Bool → Bool → Bool → Bool → Bool → Q → Q → Q → Fin 3 → Fin 4 → Q)
    (a b d : Q) (v : Fin (4 * n) → Q) (x : Fin (4 * n)) : Q :=
  let p := (crossingSlotEquiv n).symm (D.halfEdge.symm x)
  let t := tbl (D.overPair (c 0)) (D.overPair (c 1)) (D.overPair (c 2))
    (D.orientation (D.crossing (c 0) 0)) (D.orientation (D.crossing (c 0) 3))
    (D.orientation (D.crossing (c 1) 3)) a b d
  if p.1 = c 0 then t 0 p.2 else if p.1 = c 1 then t 1 p.2 else if p.1 = c 2 then t 2 p.2 else v x

private lemma r3Map_tri {n : ℕ} (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n) {Q : Type*}
    (tbl : Bool → Bool → Bool → Bool → Bool → Bool → Q → Q → Q → Fin 3 → Fin 4 → Q)
    (a b d : Q) (v : Fin (4 * n) → Q) (j : Fin 3) (s : Fin 4) :
    r3Map D c tbl a b d v (D.crossing (c j) s) = tbl (D.overPair (c 0)) (D.overPair (c 1))
      (D.overPair (c 2)) (D.orientation (D.crossing (c 0) 0)) (D.orientation (D.crossing (c 0) 3))
      (D.orientation (D.crossing (c 1) 3)) a b d j s := by
  dsimp [r3Map]; rw [PDCode.crossing_apply, D.halfEdge.symm_apply_apply, Equiv.symm_apply_apply]
  fin_cases j <;> simp [c.injective.ne (by decide : (1 : Fin 3) ≠ 0),
    c.injective.ne (by decide : (2 : Fin 3) ≠ 0), c.injective.ne (by decide : (2 : Fin 3) ≠ 1)]

private lemma r3Map_out {n : ℕ} (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n) {Q : Type*}
    (tbl : Bool → Bool → Bool → Bool → Bool → Bool → Q → Q → Q → Fin 3 → Fin 4 → Q)
    (a b d : Q) (v : Fin (4 * n) → Q) {i : Fin n} (hi : i ∉ Set.range c) (s : Fin 4) :
    r3Map D c tbl a b d v (D.crossing i s) = v (D.crossing i s) := by
  dsimp [r3Map]; rw [PDCode.crossing_apply, D.halfEdge.symm_apply_apply, Equiv.symm_apply_apply]
  simp [show ∀ j, i ≠ c j from fun j h ↦ hi ⟨j, h.symm⟩]

private abbrev r3OldMap {n : ℕ} (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n) {Q : Type*}
    [RackStruct Q] (v' : Fin (4 * n) → Q) : Fin (4 * n) → Q :=
  r3Map D c r3OldTable (v' (D.crossing (c 1) 0)) (v' (D.crossing (c 0) 0))
    (v' (D.crossing (c 0) 3)) v'

private abbrev r3NewMap {n : ℕ} (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n) {Q : Type*}
    [RackStruct Q] (v : Fin (4 * n) → Q) : Fin (4 * n) → Q :=
  r3Map D c r3NewTable (v (D.crossing (c 0) 0)) (v (D.crossing (c 0) 3)) (v (D.crossing (c 1) 3)) v

private lemma r3_edgePair_inv {n : ℕ} (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)
    (ep : PerfectMatching (Fin (4 * n))) {Q : Type*} (f g : Fin (4 * n) → Q)
    (p1 q1 p2 q2 p3 q3 : Fin (4 * n)) (h1 : ep.val p1 = q1) (h2 : ep.val p2 = q2)
    (h3 : ep.val p3 = q3) (f1 : f p1 = f q1) (f2 : f p2 = f q2) (f3 : f p3 = f q3)
    (htri : ∀ j s, let z := D.crossing (c j) s
      z ≠ p1 ∧ z ≠ q1 ∧ z ≠ p2 ∧ z ≠ q2 ∧ z ≠ p3 ∧ z ≠ q3 → f z = g z)
    (hout : ∀ i ∉ Set.range c, ∀ s, f (D.crossing i s) = g (D.crossing i s))
    (hg : ∀ z, g (ep.val z) = g z) (x : Fin (4 * n)) : f (ep.val x) = f x := by
  have q1p := h1 ▸ ep.apply_apply p1; have q2p := h2 ▸ ep.apply_apply p2
  have q3p := h3 ▸ ep.apply_apply p3
  by_cases c1 : x = p1; · subst c1; rw [h1, f1]
  by_cases d1 : x = q1; · subst d1; rw [q1p, f1]
  by_cases c2 : x = p2; · subst c2; rw [h2, f2]
  by_cases d2 : x = q2; · subst d2; rw [q2p, f2]
  by_cases c3 : x = p3; · subst c3; rw [h3, f3]
  by_cases d3 : x = q3; · subst d3; rw [q3p, f3]
  have hfg (z : Fin (4 * n)) (hz : z ≠ p1 ∧ z ≠ q1 ∧ z ≠ p2 ∧ z ≠ q2 ∧ z ≠ p3 ∧ z ≠ q3) :
      f z = g z := by
    obtain ⟨w, rfl⟩ := D.halfEdge.surjective z; obtain ⟨⟨i, s⟩, rfl⟩ :=
      (crossingSlotEquiv n).surjective w
    rw [← PDCode.crossing_apply]; by_cases hi : i ∈ Set.range c
    · obtain ⟨j, rfl⟩ := hi; exact htri j s (by simpa [PDCode.crossing_apply] using hz)
    · exact hout i hi s
  have hx (z) (hz : ep.val x = z) (hne : x ≠ ep.val z) : False := hne (hz ▸ (ep.apply_apply x).symm)
  rw [hfg _ ⟨fun e ↦ hx _ e (h1 ▸ d1), fun e ↦ hx _ e (q1p ▸ c1), fun e ↦ hx _ e (h2 ▸ d2),
    fun e ↦ hx _ e (q2p ▸ c2), fun e ↦ hx _ e (h3 ▸ d3), fun e ↦ hx _ e (q3p ▸ c3)⟩,
    hfg _ ⟨c1, d1, c2, d2, c3, d3⟩, hg x]

private lemma r3OldMap_edgePair {n : ℕ} (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangle c) {Q : Type*} [RackStruct Q]
    (col' : QuandleColoring (D.reidemeisterThree c) Q) (x : Fin (4 * n)) :
    r3OldMap D c col'.halfEdgeColor (D.edgePair.val x) = r3OldMap D c col'.halfEdgeColor x := by
  have hacyc := ((hasReidemeisterThreeTriangle_iff D.toPDCode c).mp h).2.2.2
  obtain ⟨h22, h21, h11⟩ := r3_fwd_algebra (D.overPair (c 0)) (D.overPair (c 1)) (D.overPair (c 2))
    (D.orientation (D.crossing (c 0) 0)) (D.orientation (D.crossing (c 0) 3))
    (D.orientation (D.crossing (c 1) 3)) hacyc (col'.halfEdgeColor (D.crossing (c 1) 0))
    (col'.halfEdgeColor (D.crossing (c 0) 0)) (col'.halfEdgeColor (D.crossing (c 0) 3))
  have ht := r3_col'_table D c h.arcs col'
  obtain ⟨h01, h12, h02, _⟩ := (hasReidemeisterThreeTriangle_iff D.toPDCode c).mp h
  refine r3_edgePair_inv D c D.edgePair _ (fun z ↦ col'.halfEdgeColor (D.reidemeisterThreePerm c z))
    (D.crossing (c 0) 1) (D.crossing (c 2) 0) (D.crossing (c 0) 2) (D.crossing (c 1) 0)
    (D.crossing (c 1) 1) (D.crossing (c 2) 3) h02 h01 h12
    (by rw [r3OldMap, r3Map_tri, r3Map_tri]; rfl) (by rw [r3OldMap, r3Map_tri, r3Map_tri]; rfl)
    (by rw [r3OldMap, r3Map_tri, r3Map_tri]; rfl) (fun j s hz ↦ ?_)
    (fun i hi s ↦ by rw [r3OldMap, r3Map_out D c _ _ _ _ _ hi,
      reidemeisterThreePerm_crossing_of_notMem D.toPDCode c hi]) (fun z ↦ by
      have htr := reidemeisterThree_edgePair_transport D.toPDCode c z
      rw [← toPDCode_reidemeisterThree] at htr; rw [← htr]
      exact col'.edgePair_eq (D.reidemeisterThreePerm c z)) x
  rw [r3OldMap, r3Map_tri]
  have hp (l k : Fin 3) (u t : Fin 4) (hu : r3Mat l u = (k, t)) :
      D.reidemeisterThreePerm c (D.crossing (c l) u) = D.crossing (c k) t := by
    dsimp [r3Mat] at hu; rw [reidemeisterThreePerm_apply_crossing, reidemeisterThreeSlots_apply, hu]
  simp only [PDCode.crossing_apply] at hz
  fin_cases j <;> fin_cases s <;> dsimp [r3OldTable] at hz ⊢ <;> (
    first | (exfalso; tauto) | rw [hp 0 1 0 0 rfl] | rw [hp 0 0 3 0 rfl] |
      (rw [hp 1 2 2 2 rfl, ht 2 2]; exact h22.symm) | rw [hp 1 0 3 3 rfl] |
      (rw [hp 2 1 1 1 rfl, ht 1 1]; exact h11.symm) | (rw [hp 2 2 2 1 rfl, ht 2 1]; exact h21.symm))

private lemma r3NewMap_edgePair {n : ℕ} (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangle c) {Q : Type*} [RackStruct Q]
    (col : QuandleColoring D Q) (y : Fin (4 * n)) :
    r3NewMap D c col.halfEdgeColor ((D.reidemeisterThree c).edgePair.val y) =
      r3NewMap D c col.halfEdgeColor y := by
  have hacyc := ((hasReidemeisterThreeTriangle_iff D.toPDCode c).mp h).2.2.2
  obtain ⟨h22, h21, h11⟩ := r3_fwd_algebra (D.overPair (c 0)) (D.overPair (c 1)) (D.overPair (c 2))
    (D.orientation (D.crossing (c 0) 0)) (D.orientation (D.crossing (c 0) 3))
    (D.orientation (D.crossing (c 1) 3)) hacyc (col.halfEdgeColor (D.crossing (c 0) 0))
    (col.halfEdgeColor (D.crossing (c 0) 3)) (col.halfEdgeColor (D.crossing (c 1) 3))
  have ht := r3_col_table D c h.arcs col
  obtain ⟨h01, h12, h02⟩ := D.toPDCode.reidemeisterThree_triangleArcs c h.arcs
  simp only [← toPDCode_reidemeisterThree] at h01 h12 h02
  refine r3_edgePair_inv D c (D.reidemeisterThree c).edgePair _
    (fun z ↦ col.halfEdgeColor ((D.reidemeisterThreePerm c).symm z))
    (D.crossing (c 0) 1) (D.crossing (c 1) 3) (D.crossing (c 0) 2) (D.crossing (c 2) 3)
    (D.crossing (c 1) 2) (D.crossing (c 2) 0) h01 h02 h12
    (by rw [r3NewMap, r3Map_tri, r3Map_tri]; rfl) (by rw [r3NewMap, r3Map_tri, r3Map_tri]; rfl)
    (by rw [r3NewMap, r3Map_tri, r3Map_tri]; rfl) (fun j s hz ↦ ?_)
    (fun i hi s ↦ by rw [r3NewMap, r3Map_out D c _ _ _ _ _ hi,
      (Equiv.symm_apply_eq _).mpr
        (reidemeisterThreePerm_crossing_of_notMem D.toPDCode c hi s).symm])
    (fun z ↦ by
      have htr := reidemeisterThree_edgePair_transport D.toPDCode c
        ((D.reidemeisterThreePerm c).symm z)
      simp only [← toPDCode_reidemeisterThree, Equiv.apply_symm_apply] at htr
      rw [htr, Equiv.symm_apply_apply]
      exact col.edgePair_eq ((D.reidemeisterThreePerm c).symm z)) y
  rw [r3NewMap, r3Map_tri]
  have hrs (l k : Fin 3) (u t : Fin 4) (hu : r3Mat l u = (k, t)) :
      (D.reidemeisterThreePerm c).symm (D.crossing (c k) t) = D.crossing (c l) u :=
    (Equiv.symm_apply_eq _).mpr (by dsimp [r3Mat] at hu; rw [reidemeisterThreePerm_apply_crossing,
      reidemeisterThreeSlots_apply, hu])
  simp only [PDCode.crossing_apply] at hz
  fin_cases j <;> fin_cases s <;> dsimp [r3NewTable] at hz ⊢ <;> (
    first | (exfalso; tauto) | rw [hrs 0 0 3 0 rfl] | rw [hrs 1 0 3 3 rfl] |
      rw [hrs 0 1 0 0 rfl] | (rw [hrs 2 1 1 1 rfl, ht 2 1]; exact h11) |
      (rw [hrs 2 2 2 1 rfl, ht 2 2]; exact h21) | (rw [hrs 1 2 2 2 rfl, ht 1 2]; exact h22))

private lemma r3_out_slots {n : ℕ} {D₁ D₂ : OrientedPDCode n} {Q : Type*}
    [RackStruct Q] (col : QuandleColoring D₁ Q) (f : Fin (4 * n) → Q) {i : Fin n}
    (hov : D₂.overPair i = D₁.overPair i)
    (hsign : D₂.crossingSign i = D₁.crossingSign i)
    (hor : ∀ t, D₂.orientation (D₂.crossing i t) = D₁.orientation (D₁.crossing i t))
    (hf : ∀ t, f (D₂.crossing i t) = col.halfEdgeColor (D₁.crossing i t)) (s : Fin 4) :
    f (D₂.crossing i (s + 2)) =
      crossingSlotAct D₂ Q i s (f (D₂.crossing i (s + 1))) (f (D₂.crossing i s)) :=
  slot_act_eq₀ col i (by simp [isOver_def, hov]) hsign (hor s) (hf _) (hf _) (hf _)

private lemma r3_halfEdge_ext {n : ℕ} (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n) {Q : Type*}
    (f g : Fin (4 * n) → Q) (htri : ∀ j s, f (D.crossing (c j) s) = g (D.crossing (c j) s))
    (hout : ∀ i ∉ Set.range c, ∀ s, f (D.crossing i s) = g (D.crossing i s)) : f = g := by
  ext x; obtain ⟨z, rfl⟩ := D.halfEdge.surjective x
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective z; rw [← PDCode.crossing_apply]
  by_cases hi : i ∈ Set.range c
  · obtain ⟨j, rfl⟩ := hi; exact htri j s
  · exact hout i hi s

/-- Reidemeister III move on a valid triangle induces an equivalence of quandle colorings. -/
def quandleColoringReidemeisterThreeEquiv {n : ℕ} (D : OrientedPDCode n)
    (c : Fin 3 ↪ Fin n) (h : D.HasReidemeisterThreeTriangle c) (Q : Type*) [RackStruct Q] :
    QuandleColoring (D.reidemeisterThree c) Q ≃ QuandleColoring D Q where
  toFun col' := QuandleColoring.mkOfZeroOne (r3OldMap D c col'.halfEdgeColor)
    (fun j ↦ col'.circleColor (Fin.cast (by simp) j)) (r3OldMap_edgePair D c h col') fun i s ↦ by
      obtain ⟨ho10, ho20, ho23⟩ := r3_triangle_orientations D c h.arcs
      by_cases hi : i ∈ Set.range c
      · obtain ⟨j, rfl⟩ := hi; fin_cases j
        · refine r3_cross_solve D (c 0) _ _ _ _ rfl rfl rfl ?_ ?_ s <;>
            rw [r3OldMap, r3Map_tri, r3Map_tri, r3Map_tri] <;> rfl
        · refine r3_cross_solve D (c 1) _ _ _ _ rfl ho10 rfl ?_ ?_ s <;>
            rw [r3OldMap, r3Map_tri, r3Map_tri, r3Map_tri] <;> rfl
        · refine r3_cross_solve D (c 2) _ _ _ _ rfl ho20 ho23 ?_ ?_ s <;>
            rw [r3OldMap, r3Map_tri, r3Map_tri, r3Map_tri] <;> rfl
      have h0 : i ≠ c 0 := fun e ↦ hi ⟨0, e.symm⟩; have h2 : i ≠ c 2 := fun e ↦ hi ⟨2, e.symm⟩
      exact r3_out_slots col' _ (by simp [Equiv.swap_apply_of_ne_of_ne h0 h2])
        (by rw [crossingSign_reidemeisterThree D c h.arcs, Equiv.swap_apply_of_ne_of_ne h0 h2])
        (fun t ↦ by rw [r3_crossing, orientation_reidemeisterThree_crossing_of_notMem D c hi t])
        (fun t ↦ by rw [r3OldMap, r3Map_out D c _ _ _ _ _ hi, r3_crossing]) s
  invFun col := QuandleColoring.mkOfZeroOne (r3NewMap D c col.halfEdgeColor)
    (fun j ↦ col.circleColor (Fin.cast (by simp) j)) (r3NewMap_edgePair D c h col) fun i s ↦ by
      obtain ⟨ho10, ho20, ho23⟩ := r3_triangle_orientations D c h.arcs
      by_cases hi : i ∈ Set.range c
      · obtain ⟨j, rfl⟩ := hi; fin_cases j
        · refine r3_cross_solve (D.reidemeisterThree c) (c 0) _ (D.overPair (c 2)) _ _ (by simp)
            ((r3_crossing D c (c 0) 0).symm ▸ r3_orientation_new D c (j := 0) (s := 3) rfl)
            ((r3_crossing D c (c 0) 3).symm ▸ r3_orientation_new D c (j := 1) (s := 3) rfl)
            ?_ ?_ s <;> rw [r3_crossing, r3_crossing, r3_crossing, r3NewMap, r3Map_tri, r3Map_tri,
              r3Map_tri] <;> rfl
        · have h10 := c.injective.ne (by decide : (1 : Fin 3) ≠ 0)
          have h12 := c.injective.ne (by decide : (1 : Fin 3) ≠ 2)
          refine r3_cross_solve (D.reidemeisterThree c) (c 1) _ (D.overPair (c 1)) _ _
            (by simp [Equiv.swap_apply_of_ne_of_ne h10 h12])
            ((r3_crossing D c (c 1) 0).symm ▸ r3_orientation_new D c (j := 0) (s := 0) rfl)
            ((r3_crossing D c (c 1) 3).symm ▸
              (r3_orientation_new D c (j := 2) (s := 3) rfl).trans ho23) ?_ ?_ s <;>
            rw [r3_crossing, r3_crossing, r3_crossing, r3NewMap, r3Map_tri, r3Map_tri,
              r3Map_tri] <;>
            rfl
        · refine r3_cross_solve (D.reidemeisterThree c) (c 2) _ (D.overPair (c 0)) _ _ (by simp)
            ((r3_crossing D c (c 2) 0).symm ▸
              (r3_orientation_new D c (j := 1) (s := 0) rfl).trans ho10)
            ((r3_crossing D c (c 2) 3).symm ▸
              (r3_orientation_new D c (j := 2) (s := 0) rfl).trans ho20) ?_ ?_ s <;>
            rw [r3_crossing, r3_crossing, r3_crossing, r3NewMap, r3Map_tri, r3Map_tri,
              r3Map_tri] <;>
            rfl
      have h0 : i ≠ c 0 := fun e ↦ hi ⟨0, e.symm⟩; have h2 : i ≠ c 2 := fun e ↦ hi ⟨2, e.symm⟩
      exact r3_out_slots col _ (by simp [Equiv.swap_apply_of_ne_of_ne h0 h2])
        (by rw [crossingSign_reidemeisterThree D c h.arcs, Equiv.swap_apply_of_ne_of_ne h0 h2])
        (fun t ↦ by rw [r3_crossing, orientation_reidemeisterThree_crossing_of_notMem D c hi])
        (fun t ↦ by rw [r3_crossing, r3NewMap, r3Map_out D c _ _ _ _ _ hi]) s
  left_inv col' := by
    ext : 1
    · refine r3_halfEdge_ext D c _ _ (fun j s ↦ ?_) (fun i hi s ↦ ?_)
      · simp only [QuandleColoring.mkOfZeroOne_halfEdgeColor]
        rw [r3NewMap, r3Map_tri]
        simp only [QuandleColoring.mkOfZeroOne_halfEdgeColor]
        rw [r3OldMap, r3Map_tri, r3Map_tri, r3Map_tri]
        exact (r3_col'_table D c h.arcs col' j s).symm
      · simp only [QuandleColoring.mkOfZeroOne_halfEdgeColor]
        rw [r3NewMap, r3Map_out D c _ _ _ _ _ hi]
        simp only [QuandleColoring.mkOfZeroOne_halfEdgeColor]
        rw [r3OldMap, r3Map_out D c _ _ _ _ _ hi]
    · rfl
  right_inv col := by
    ext : 1
    · refine r3_halfEdge_ext D c _ _ (fun j s ↦ ?_) (fun i hi s ↦ ?_)
      · simp only [QuandleColoring.mkOfZeroOne_halfEdgeColor]
        rw [r3OldMap, r3Map_tri]
        simp only [QuandleColoring.mkOfZeroOne_halfEdgeColor]
        rw [r3NewMap, r3Map_tri, r3Map_tri, r3Map_tri]
        exact (r3_col_table D c h.arcs col j s).symm
      · simp only [QuandleColoring.mkOfZeroOne_halfEdgeColor]
        rw [r3OldMap, r3Map_out D c _ _ _ _ _ hi]
        simp only [QuandleColoring.mkOfZeroOne_halfEdgeColor]
        rw [r3NewMap, r3Map_out D c _ _ _ _ _ hi]
    · rfl

/-- Evaluation of `quandleColoringReidemeisterThreeEquiv` on half-edges outside the triangle. -/
theorem quandleColoringReidemeisterThreeEquiv_halfEdge_of_notMem {n : ℕ}
    (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n) (h : D.HasReidemeisterThreeTriangle c)
    (Q : Type*) [RackStruct Q] (col' : QuandleColoring (D.reidemeisterThree c) Q)
    {i : Fin n} (hi : i ∉ Set.range c) (s : Fin 4) :
    (quandleColoringReidemeisterThreeEquiv D c h Q col').halfEdgeColor (D.crossing i s) =
      col'.halfEdgeColor (D.crossing i s) := by
  change r3OldMap D c col'.halfEdgeColor (D.crossing i s) = col'.halfEdgeColor (D.crossing i s)
  exact r3Map_out D c _ _ _ _ _ hi s

/-- Reidemeister invariance of finite quandle coloring counts (`|Col(D, Q)|`). -/
theorem quandleColoringCount_reidemeisterInv {n m : ℕ} {D : OrientedPDCode n}
    {D' : OrientedPDCode m} (Q : Type*) [QuandleStruct Q] [Fintype Q] [DecidableEq Q]
    (hEq : OrientedPDCode.ReidemeisterEquiv D D') :
    Fintype.card (QuandleColoring D Q) = Fintype.card (QuandleColoring D' Q) := by
  refine hEq.eq_of_isReidemeisterMove (fun P ↦ Fintype.card (QuandleColoring P.2 Q)) fun x y h ↦ ?_
  cases h with
  | relabel D half cross =>
    exact (Fintype.card_congr (quandleColoringRelabelEquiv D half cross Q)).symm
  | rotateCrossing D i =>
    exact (Fintype.card_congr (quandleColoringRotateCrossingEquiv D i Q)).symm
  | reidemeisterOne D h b =>
    exact (Fintype.card_congr (quandleColoringReidemeisterOneEquiv D h b Q)).symm
  | adjoinKink D o b => exact (Fintype.card_congr (quandleColoringAdjoinKinkEquiv D o b Q)).symm
  | insertClasp D p q b hqp hqe _ =>
    exact (Fintype.card_congr (quandleColoringInsertClaspEquiv D p q b hqp hqe Q)).symm
  | insertCircleClasp D p o b =>
    exact (Fintype.card_congr (quandleColoringInsertCircleClaspEquiv D p o b Q)).symm
  | adjoinTwoCircleClasp D o₁ o₂ b =>
    exact (Fintype.card_congr (quandleColoringAdjoinTwoCircleClaspEquiv D o₁ o₂ b Q)).symm
  | reidemeisterThree D c h =>
    exact (Fintype.card_congr (quandleColoringReidemeisterThreeEquiv D c h Q)).symm
end ReidemeisterThreeAndCounts

/-! ### Coloring Counts and Knot Separation -/
section KnotSeparation
/-- Colorings of `OrientedPDCode.unlink ms` correspond to circle color assignments. -/
def quandleColoringUnlinkEquiv (ms : Multiset Bool) (Q : Type*) [RackStruct Q] :
    QuandleColoring (OrientedPDCode.unlink ms) Q ≃ (Fin ms.card → Q) where
  toFun c j := c.circleColor (Fin.cast ((congrArg Multiset.card
    (crossinglessComponents_unlink ms)).symm.trans (unlink ms).card_crossinglessComponents) j)
  invFun f := ⟨Fin.elim0, fun j ↦ f (Fin.cast ((unlink ms).card_crossinglessComponents.symm.trans
      (congrArg Multiset.card (crossinglessComponents_unlink ms))) j),
    fun h ↦ h.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  left_inv c := by ext x <;> [exact x.elim0; rfl]
  right_inv _ := rfl

/-- The `ms.card`-component unlink has `|Q| ^ ms.card` quandle colorings. -/
@[simp] theorem card_quandleColoring_unlink (ms : Multiset Bool) (Q : Type*) [RackStruct Q]
    [Fintype Q] [DecidableEq Q] :
    Fintype.card (QuandleColoring (OrientedPDCode.unlink ms) Q) = (Fintype.card Q) ^ ms.card :=
  (Fintype.card_congr (quandleColoringUnlinkEquiv ms Q)).trans (by simp)

/-- Every unknot diagram `OrientedPDCode.unknot o` has `|Q|` quandle colorings. -/
@[simp] theorem card_quandleColoring_unknot (o : Bool) (Q : Type*) [RackStruct Q] [Fintype Q]
    [DecidableEq Q] : Fintype.card (QuandleColoring (OrientedPDCode.unknot o) Q) =
      Fintype.card Q := by
  rw [(unknot o).eq_unlink, crossinglessComponents_unknot, card_quandleColoring_unlink,
    Multiset.card_singleton, pow_one]

private lemma braidClosure_edgePair_of_tbl {n : ℕ} (w : BraidWord n)
    (tbl : Fin w.length → Fin 4 → Fin w.length × Fin 4)
    (hinv : ∀ p : Fin w.length × Fin 4, tbl (tbl p.1 p.2).1 (tbl p.1 p.2).2 = p)
    (hne : ∀ p : Fin w.length × Fin 4, tbl p.1 p.2 ≠ p)
    (h1 : ∀ j : Fin w.length, (w.nextCrossing (BraidGroup.strandSucc w[j.1].1) j,
      w.incomingSlot (w.nextCrossing (BraidGroup.strandSucc w[j.1].1) j)
        (BraidGroup.strandSucc w[j.1].1)) = tbl j 1)
    (h2 : ∀ j : Fin w.length, (w.nextCrossing (BraidGroup.strand w[j.1].1) j,
      w.incomingSlot (w.nextCrossing (BraidGroup.strand w[j.1].1) j)
        (BraidGroup.strand w[j.1].1)) = tbl j 2)
    (j : Fin w.length) (s : Fin 4) :
    w.closure.edgePair.val (crossingSlotEquiv w.length (j, s)) =
      crossingSlotEquiv w.length (tbl j s) := by
  let M := PerfectMatching.congr (crossingSlotEquiv w.length)
    (PerfectMatching.mk ⟨fun p ↦ tbl p.1 p.2, fun p ↦ tbl p.1 p.2, hinv, hinv⟩ hinv hne)
  have hm : w.closure.edgePair = M := w.edgePair_closure_eq_of_outgoingSlot fun j p hj ↦ by
    rcases w.mem_crossingsAt.mp hj with rfl | rfl
    · simp [M, h2 j, w.edgePair_closure_crossingSlotEquiv_two j]
    · simp [M, h1 j, w.edgePair_closure_crossingSlotEquiv_one j]
  rw [hm]; simp [M]

private def mkTwoGenFoxEquiv {n m : ℕ} (D : OrientedPDCode n) (k : ZMod m)
    (hcc : D.crossinglessComponentCount = 0) (hhe : D.halfEdge = 1) (g0 g1 : Fin n × Fin 4)
    (pairTbl : Fin n → Fin 4 → Fin n × Fin 4)
    (heq : ∀ j s, D.edgePair.val (crossingSlotEquiv n (j, s)) = crossingSlotEquiv n (pairTbl j s))
    (tbl : ZMod m → ZMod m → Fin n → Fin 4 → ZMod m)
    (hvals : ∀ f : FoxColoring D.toPDCode m,
      let v j s := f.halfEdgeColor (crossingSlotEquiv n (j, s))
      k * v g0.1 g0.2 = k * v g1.1 g1.2 ∧ ∀ j s, v j s = tbl (v g0.1 g0.2) (v g1.1 g1.2) j s)
    (hep : ∀ (p : { p : ZMod m × ZMod m // k * p.1 = k * p.2 }) j s,
      tbl p.1.1 p.1.2 (pairTbl j s).1 (pairTbl j s).2 = tbl p.1.1 p.1.2 j s)
    (hov : ∀ (p : { p : ZMod m × ZMod m // k * p.1 = k * p.2 }) (i : Fin n),
      if D.overPair i then tbl p.1.1 p.1.2 i 3 = tbl p.1.1 p.1.2 i 1
      else tbl p.1.1 p.1.2 i 2 = tbl p.1.1 p.1.2 i 0)
    (hfx : ∀ (p : { p : ZMod m × ZMod m // k * p.1 = k * p.2 }) (i : Fin n),
      if D.overPair i then 2 * tbl p.1.1 p.1.2 i 1 = tbl p.1.1 p.1.2 i 0 + tbl p.1.1 p.1.2 i 2
      else 2 * tbl p.1.1 p.1.2 i 0 = tbl p.1.1 p.1.2 i 1 + tbl p.1.1 p.1.2 i 3)
    (hg0 : ∀ a b : ZMod m, tbl a b g0.1 g0.2 = a)
    (hg1 : ∀ a b : ZMod m, tbl a b g1.1 g1.2 = b) :
    FoxColoring D.toPDCode m ≃ { p : ZMod m × ZMod m // k * p.1 = k * p.2 } where
  toFun f := ⟨(f.halfEdgeColor (crossingSlotEquiv n g0), f.halfEdgeColor (crossingSlotEquiv n g1)),
    (hvals f).1⟩
  invFun p :=
    { halfEdgeColor := fun h ↦ let q := (crossingSlotEquiv n).symm h; tbl p.1.1 p.1.2 q.1 q.2
      circleColor := fun j ↦ (Fin.cast hcc j).elim0
      edgePair_eq := fun h ↦ by
        obtain ⟨⟨j, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective h
        change tbl _ _ _ _ = tbl _ _ _ _
        rw [show D.toPDCode.edgePair = D.edgePair from rfl, heq, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply]
        exact hep p j s
      over_eq := fun i ↦ by simpa [PDCode.crossing_apply, hhe] using hov p i
      fox_eq := fun i ↦ by simpa [PDCode.crossing_apply, hhe] using hfx p i }
  left_inv f := by
    ext h
    · obtain ⟨⟨j, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective h
      dsimp only; rw [Equiv.symm_apply_apply]; exact ((hvals f).2 j s).symm
    · exact (Fin.cast hcc h).elim0
  right_inv p := by
    ext <;> dsimp only <;> rw [Equiv.symm_apply_apply] <;> [exact hg0 _ _; exact hg1 _ _]

private lemma card_twoGen_zero {n : ℕ} {D : OrientedPDCode n} {m : ℕ} [NeZero m] (k : ZMod m)
    (hk : k = 0) (e : FoxColoring D.toPDCode m ≃ { p : ZMod m × ZMod m // k * p.1 = k * p.2 }) :
    Fintype.card (QuandleColoring D (Quandle.Dihedral m)) = m * m := by
  have s : { p : ZMod m × ZMod m // k * p.1 = k * p.2 } ≃ ZMod m × ZMod m :=
    Equiv.subtypeUnivEquiv fun p ↦ show k * p.1 = k * p.2 by rw [hk, zero_mul, zero_mul]
  rw [Fintype.card_congr ((foxColoringEquivDihedral D m).symm.trans (e.trans s)), Fintype.card_prod,
    ZMod.card]

private lemma card_twoGen_inv {n : ℕ} {D : OrientedPDCode n} {m : ℕ} [NeZero m] (k u : ZMod m)
    (hu : u * k = 1)
    (e : FoxColoring D.toPDCode m ≃ { p : ZMod m × ZMod m // k * p.1 = k * p.2 }) :
    Fintype.card (QuandleColoring D (Quandle.Dihedral m)) = m := by
  have s : { p : ZMod m × ZMod m // k * p.1 = k * p.2 } ≃ ZMod m :=
    ⟨fun p ↦ p.1.1, fun x ↦ ⟨(x, x), rfl⟩, fun p ↦ Subtype.ext (Prod.ext rfl (by
      have h := congrArg (u * ·) p.2; simpa [← mul_assoc, hu] using h)), fun _ ↦ rfl⟩
  rw [Fintype.card_congr ((foxColoringEquivDihedral D m).symm.trans (e.trans s)), ZMod.card]

private def trefoilTbl {m : ℕ} (a b : ZMod m) : Fin 3 → Fin 4 → ZMod m :=
  ![![a, 2 * a - b, a, b], ![b, a, b, 2 * a - b], ![2 * a - b, b, 2 * a - b, a]]

private lemma trefoil_fox_vals {m : ℕ} (f : FoxColoring rightHandedTrefoilPDCode.toPDCode m) :
    let v (i : Fin 3) (s : Fin 4) := f.halfEdgeColor (crossingSlotEquiv 3 (i, s))
    3 * v 0 0 = 3 * v 1 0 ∧ ∀ i s, v i s = trefoilTbl (v 0 0) (v 1 0) i s := by
  intro v
  have ep (i : Fin 3) (s : Fin 4) (i' : Fin 3) (s' : Fin 4)
      (hp : rightHandedTrefoilArcPair.val (i, s) = (i', s')) : v i' s' = v i s := by
    have he := f.edgePair_eq (crossingSlotEquiv 3 (i, s))
    rwa [show rightHandedTrefoilPDCode.toPDCode.edgePair = rightHandedTrefoilPDCode.edgePair
      from rfl, rightHandedTrefoilPDCode_edgePair_apply, hp] at he
  have ov (i : Fin 3) : v i 2 = v i 0 := by
    simpa [v, PDCode.crossing_apply, rightHandedTrefoilPDCode_halfEdge,
      rightHandedTrefoilPDCode_overPair] using f.over_eq i
  have fx (i : Fin 3) : 2 * v i 0 = v i 1 + v i 3 := by
    simpa [v, PDCode.crossing_apply, rightHandedTrefoilPDCode_halfEdge,
      rightHandedTrefoilPDCode_overPair] using f.fox_eq i
  have e02 := ep 0 2 1 1 (by simp); have e03 := ep 0 3 1 0 (by simp)
  have e12 := ep 1 2 2 1 (by simp); have e13 := ep 1 3 2 0 (by simp)
  have e22 := ep 2 2 0 1 (by simp); have e23 := ep 2 3 0 0 (by simp)
  have h01 : v 0 1 = 2 * v 0 0 - v 1 0 := eq_sub_iff_add_eq.mpr (by rw [e03, ← fx 0])
  have h13 : v 1 3 = 2 * v 0 0 - v 1 0 := by rw [← e13, ← ov 2, ← e22, h01]
  refine ⟨by have h := fx 1; rw [e02, ov 0, h13] at h; linear_combination -h, fun i s ↦ ?_⟩
  fin_cases i <;> fin_cases s <;>
    simp [trefoilTbl, ov 0, ov 1, ov 2, e02, e03, e12, e13, e22, e23, h13]

/-- Fox `m`-colorings of `rightHandedTrefoilPDCode` reduce to pairs `(a, b)` with `3a = 3b`. -/
def trefoilFoxEquiv (m : ℕ) :
    FoxColoring rightHandedTrefoilPDCode.toPDCode m ≃ { p : ZMod m × ZMod m // 3 * p.1 =
      3 * p.2 } :=
  mkTwoGenFoxEquiv rightHandedTrefoilPDCode 3 rightHandedTrefoilPDCode_crossinglessComponentCount
    rightHandedTrefoilPDCode_halfEdge (0, 0) (1, 0) (fun j s ↦ rightHandedTrefoilArcPair.val (j, s))
    rightHandedTrefoilPDCode_edgePair_apply trefoilTbl trefoil_fox_vals
    (fun _ i s ↦ by fin_cases i <;> fin_cases s <;> simp [trefoilTbl])
    (fun _ i ↦ by rw [rightHandedTrefoilPDCode_overPair]; fin_cases i <;> simp [trefoilTbl])
    (fun p i ↦ by
      have h3 : 3 * p.1.1 = 3 * p.1.2 := p.2
      rw [rightHandedTrefoilPDCode_overPair]
      fin_cases i <;> simp [trefoilTbl]
      · linear_combination -h3
      · linear_combination h3) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `rightHandedTrefoilPDCode` has `9` colorings by `Quandle.Dihedral 3`. -/
theorem card_quandleColoring_trefoil_dihedral_three :
    Fintype.card (QuandleColoring rightHandedTrefoilPDCode (Quandle.Dihedral 3)) = 9 :=
  card_twoGen_zero 3 rfl (trefoilFoxEquiv 3)

/-- `rightHandedTrefoilPDCode` has `5` colorings by `Quandle.Dihedral 5`. -/
theorem card_quandleColoring_trefoil_dihedral_five :
    Fintype.card (QuandleColoring rightHandedTrefoilPDCode (Quandle.Dihedral 5)) = 5 :=
  card_twoGen_inv 3 2 rfl (trefoilFoxEquiv 5)

private abbrev figureEightWord : BraidWord 3 := [(0, 1), (1, -1), (0, 1), (1, -1)]

/-- Oriented PD-code of the 4-crossing figure-eight knot `4₁` as the closure of
`σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`. -/
def figureEightPDCode : OrientedPDCode 4 :=
  BraidWord.closure (n := 3) [(0, 1), (1, -1), (0, 1), (1, -1)]

private lemma figureEightPDCode_def :
    figureEightPDCode = BraidWord.closure (n := 3) [(0, 1), (1, -1), (0, 1), (1, -1)] := rfl

private lemma figureEight_crossingsAt (p : Fin 3) :
    figureEightWord.crossingsAt p = ![([0, 2] : List (Fin 4)), [0, 1, 2, 3], [1, 3]] p := by
  fin_cases p <;> simp only [BraidWord.crossingsAt_cons, BraidWord.crossingsAt_nil] <;>
    simp [Fin.ext_iff]

private lemma figureEight_crossingless : figureEightPDCode.crossinglessComponentCount = 0 := by
  change figureEightWord.closure.crossinglessComponentCount = 0
  rw [BraidWord.crossinglessComponentCount_closure, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro p _; rw [figureEight_crossingsAt p]; fin_cases p <;> simp

private lemma figureEight_overPair (j : Fin 4) :
    figureEightPDCode.overPair j = ![true, false, true, false] j := by
  rw [figureEightPDCode_def, BraidWord.overPair_closure]; fin_cases j <;> decide

private def figureEightPairTbl : Fin 4 → Fin 4 → Fin 4 × Fin 4 :=
  ![![(3, 2), (1, 3), (2, 3), (2, 2)], ![(3, 1), (3, 0), (2, 0), (0, 1)],
    ![(1, 2), (3, 3), (0, 3), (0, 2)], ![(1, 1), (1, 0), (0, 0), (2, 1)]]

private lemma figureEight_edgePair (j s : Fin 4) :
    figureEightPDCode.edgePair.val (crossingSlotEquiv 4 (j, s)) =
      crossingSlotEquiv 4 (figureEightPairTbl j s) := by
  have hc0 : figureEightWord.crossingsAt 0 = [0, 2] := by
    simp only [BraidWord.crossingsAt_cons, BraidWord.crossingsAt_nil]; simp [Fin.ext_iff]
  have hc1 : figureEightWord.crossingsAt 1 = [0, 1, 2, 3] := by
    simp only [BraidWord.crossingsAt_cons, BraidWord.crossingsAt_nil]; simp [Fin.ext_iff]
  have hc2 : figureEightWord.crossingsAt 2 = [1, 3] := by
    simp only [BraidWord.crossingsAt_cons, BraidWord.crossingsAt_nil]; simp [Fin.ext_iff]
  have hs (k : Fin 4) : BraidGroup.strand (n := 3) figureEightWord[k.1].1 = ![0, 1, 0, 1] k := by
    fin_cases k <;> exact Fin.ext (by simp)
  have hss (k : Fin 4) :
      BraidGroup.strandSucc (n := 3) figureEightWord[k.1].1 = ![1, 2, 1, 2] k := by
    fin_cases k <;> exact Fin.ext (by simp)
  have io (k : Fin 4) : figureEightWord.incomingSlot k (![0, 1, 0, 1] k) = 3 :=
    hs k ▸ figureEightWord.incomingSlot_strand k
  have is (k : Fin 4) : figureEightWord.incomingSlot k (![1, 2, 1, 2] k) = 0 :=
    hss k ▸ figureEightWord.incomingSlot_strandSucc k
  rw [figureEightPDCode_def]
  have n0 (k : Fin 4) : figureEightWord.nextCrossing 0 k = ![2, 1, 0, 3] k := by
    rw [BraidWord.nextCrossing_def, hc0]; fin_cases k <;> decide
  have n1 (k : Fin 4) : figureEightWord.nextCrossing 1 k = ![1, 2, 3, 0] k := by
    rw [BraidWord.nextCrossing_def, hc1]; fin_cases k <;> decide
  have n2 (k : Fin 4) : figureEightWord.nextCrossing 2 k = ![0, 3, 2, 1] k := by
    rw [BraidWord.nextCrossing_def, hc2]; fin_cases k <;> decide
  have r1 (k : Fin 4) : figureEightWord.incomingSlot k 1 = ![0, 3, 0, 3] k := by
    fin_cases k <;> [exact is 0; exact io 1; exact is 2; exact io 3]
  have r00 := io 0; have r02 := io 2; have r21 := is 1; have r23 := is 3
  dsimp at r00 r02 r21 r23
  refine braidClosure_edgePair_of_tbl figureEightWord figureEightPairTbl (by decide)
    (by decide) ?_ ?_ j s
  · intro k; rw [hss k]; fin_cases k <;> dsimp
    · rw [n1 0]; dsimp; rw [r1 1]; rfl
    · rw [n2 1]; dsimp; rw [r23]; rfl
    · rw [n1 2]; dsimp; rw [r1 3]; rfl
    · rw [n2 3]; dsimp; rw [r21]; rfl
  · intro k; rw [hs k]; fin_cases k <;> dsimp
    · rw [n0 0]; dsimp; rw [r02]; rfl
    · rw [n1 1]; dsimp; rw [r1 2]; rfl
    · rw [n0 2]; dsimp; rw [r00]; rfl
    · rw [n1 3]; dsimp; rw [r1 0]; rfl

private lemma figureEight_halfEdge : figureEightPDCode.halfEdge = 1 :=
  figureEightPDCode_def ▸ figureEightWord.halfEdge_closure

private def figureEightTbl {m : ℕ} (a b : ZMod m) : Fin 4 → Fin 4 → ZMod m :=
  ![![a, b, 2 * b - a, b], ![3 * a - 2 * b, a, 3 * a - 2 * b, b],
    ![3 * a - 2 * b, 2 * b - a, b, 2 * b - a], ![a, 3 * a - 2 * b, a, 2 * b - a]]

private lemma figureEight_fox_vals {m : ℕ} (f : FoxColoring figureEightPDCode.toPDCode m) :
    let v (j s : Fin 4) := f.halfEdgeColor (crossingSlotEquiv 4 (j, s))
    5 * v 0 0 = 5 * v 0 1 ∧ ∀ j s, v j s = figureEightTbl (v 0 0) (v 0 1) j s := by
  intro v
  have ep (j s j' s' : Fin 4) (hp : figureEightPairTbl j s = (j', s')) : v j' s' = v j s := by
    have he := f.edgePair_eq (crossingSlotEquiv 4 (j, s))
    rwa [show figureEightPDCode.toPDCode.edgePair = figureEightPDCode.edgePair from rfl,
      figureEight_edgePair, hp] at he
  have ov (j : Fin 4) : if ![true, false, true, false] j then v j 3 = v j 1 else v j 2 = v j 0 := by
    simpa [v, PDCode.crossing_apply, figureEight_halfEdge, figureEight_overPair] using f.over_eq j
  have fx (j : Fin 4) : if ![true, false, true, false] j then 2 * v j 1 = v j 0 + v j 2
      else 2 * v j 0 = v j 1 + v j 3 := by
    simpa [v, PDCode.crossing_apply, figureEight_halfEdge, figureEight_overPair] using f.fox_eq j
  have o0 := ov 0; have o1 := ov 1; have o2 := ov 2; have o3 := ov 3
  have x0 := fx 0; have x1 := fx 1; have x3 := fx 3
  dsimp at o0 o1 o2 o3 x0 x1 x3
  have h02 : v 0 2 = 2 * v 0 1 - v 0 0 := by linear_combination -x0
  have h30 : v 3 0 = v 0 0 := o3.symm.trans (ep 0 0 3 2 rfl)
  have h33 : v 3 3 = 2 * v 0 1 - v 0 0 :=
    (ep 2 1 3 3 rfl).trans (o2.symm.trans ((ep 0 2 2 3 rfl).trans h02))
  have h31 : v 3 1 = 3 * v 0 0 - 2 * v 0 1 := by rw [h30, h33] at x3; linear_combination -x3
  have h10 : v 1 0 = 3 * v 0 0 - 2 * v 0 1 := (ep 3 1 1 0 rfl).trans h31
  have h11 : v 1 1 = v 0 0 := (ep 1 1 3 0 rfl).symm.trans h30
  have h13 : v 1 3 = v 0 1 := ep 0 1 1 3 rfl
  have h21 : v 2 1 = 2 * v 0 1 - v 0 0 := o2.symm.trans ((ep 0 2 2 3 rfl).trans h02)
  refine ⟨by rw [h10, h11, h13] at x1; linear_combination x1, fun j s ↦ ?_⟩
  fin_cases j <;> fin_cases s <;> simp [figureEightTbl, o0, o1, o2, o3, h02, h30, h33, h31, h10,
    h11, h13, h21, ep 0 3 2 2 rfl, ep 1 2 2 0 rfl]

/-- Fox `m`-colorings of `figureEightPDCode` reduce to pairs `(a, b)` with `5a = 5b`. -/
def figureEightFoxEquiv (m : ℕ) :
    FoxColoring figureEightPDCode.toPDCode m ≃ { p : ZMod m × ZMod m // 5 * p.1 = 5 * p.2 } :=
  mkTwoGenFoxEquiv figureEightPDCode 5 figureEight_crossingless
    figureEight_halfEdge
    (0, 0) (0, 1) figureEightPairTbl figureEight_edgePair figureEightTbl figureEight_fox_vals
    (fun _ j s ↦ by fin_cases j <;> fin_cases s <;> rfl)
    (fun _ j ↦ by rw [figureEight_overPair]; fin_cases j <;> simp [figureEightTbl])
    (fun p j ↦ by
      have h5 : 5 * p.1.1 = 5 * p.1.2 := p.2
      rw [figureEight_overPair]; fin_cases j <;> simp [figureEightTbl]
      · linear_combination h5
      · linear_combination -h5
      · ring) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `figureEightPDCode` has `25` colorings by `Quandle.Dihedral 5`. -/
theorem card_quandleColoring_figureEight_dihedral_five :
    Fintype.card (QuandleColoring figureEightPDCode (Quandle.Dihedral 5)) = 25 :=
  card_twoGen_zero 5 rfl (figureEightFoxEquiv 5)

/-- `figureEightPDCode` has `3` colorings by `Quandle.Dihedral 3`. -/
theorem card_quandleColoring_figureEight_dihedral_three :
    Fintype.card (QuandleColoring figureEightPDCode (Quandle.Dihedral 3)) = 3 :=
  card_twoGen_inv 5 2 rfl (figureEightFoxEquiv 3)

/-- The right-handed trefoil is not Reidemeister-equivalent to any oriented unknot. -/
theorem not_reidemeisterEquiv_trefoil_unknot (o : Bool) :
    ¬ OrientedPDCode.ReidemeisterEquiv rightHandedTrefoilPDCode (OrientedPDCode.unknot o) := by
  intro h; have hc := quandleColoringCount_reidemeisterInv (Quandle.Dihedral 3) h
  rw [card_quandleColoring_trefoil_dihedral_three, card_quandleColoring_unknot,
    (Fintype.card_congr (Quandle.Dihedral.equivZMod 3)).trans (ZMod.card 3)] at hc; omega

/-- The figure-eight knot is not Reidemeister-equivalent to any oriented unknot. -/
theorem not_reidemeisterEquiv_figureEight_unknot (o : Bool) :
    ¬ OrientedPDCode.ReidemeisterEquiv figureEightPDCode (OrientedPDCode.unknot o) := by
  intro h; have hc := quandleColoringCount_reidemeisterInv (Quandle.Dihedral 5) h
  rw [card_quandleColoring_figureEight_dihedral_five, card_quandleColoring_unknot,
    (Fintype.card_congr (Quandle.Dihedral.equivZMod 5)).trans (ZMod.card 5)] at hc; omega

/-- The right-handed trefoil and figure-eight knot are not Reidemeister-equivalent. -/
theorem not_reidemeisterEquiv_trefoil_figureEight :
    ¬ OrientedPDCode.ReidemeisterEquiv rightHandedTrefoilPDCode figureEightPDCode := by
  intro h; have hc := quandleColoringCount_reidemeisterInv (Quandle.Dihedral 3) h
  rw [card_quandleColoring_trefoil_dihedral_three, card_quandleColoring_figureEight_dihedral_three]
    at hc; omega

end KnotSeparation

section BoltzmannR3AndInv
private def r3WeightTerm {Q A : Type*} [RackStruct Q] [AddCommGroup A] (φ : Q × Q → A)
    (b o0 o3 : Bool) (a0 a3 : Q) : A :=
  if !b then if o0 then (if o3 then (-1 : ℤ) else 1) • φ (a0, a3)
    else (if o3 then (1 : ℤ) else -1) • φ (a0, a0 ◃⁻¹ a3)
  else if o3 then (if o0 then (1 : ℤ) else -1) • φ (a3, a3 ◃⁻¹ a0)
    else (if o0 then (-1 : ℤ) else 1) • φ (a3, a0)

private lemma r3WeightTerm_eq {m : ℕ} (D : OrientedPDCode m) (i : Fin m) {Q A : Type*}
    [RackStruct Q] [AddCommGroup A] (φ : Q × Q → A) (col : QuandleColoring D Q) :
    D.crossingSign i • φ (col.overColor i, col.canonicalUnderColor i) =
      r3WeightTerm φ (D.overPair i) (D.orientation (D.crossing i 0))
        (D.orientation (D.crossing i 3)) (col.halfEdgeColor (D.crossing i 0))
        (col.halfEdgeColor (D.crossing i 3)) := by
  obtain ⟨hr2, hr1⟩ := r3_cross_recover D i col
  have h13 : D.orientation (D.crossing i 1) = !D.orientation (D.crossing i 3) := by
    have h := D.orientation_crossing_of_add_two_eq i (s := 1) (t := 3) rfl; rw [h, Bool.not_not]
  have h02 := D.orientation_crossing_of_add_two_eq i (s := 0) (t := 2) rfl
  have hov := col.over_eq i; have hs := D.crossingSign_def i
  have hui := orientation_underIncomingSlot D i
  simp only [QuandleColoring.overColor_def, QuandleColoring.canonicalUnderColor_def,
    QuandleColoring.underInColor_def, QuandleColoring.underOutColor_def]
  rcases underIncomingSlot_cases D i with ⟨hb, hq⟩ | ⟨hb, hq⟩ | ⟨hb, hq⟩ | ⟨hb, hq⟩ <;>
    cases ho0 : D.orientation (D.crossing i 0) <;> cases ho3 : D.orientation (D.crossing i 3) <;>
    simp_all [r3WeightTerm, r3Out1, r3Out2, show (3 + 1 : Fin 4) = 0 from rfl,
      show (3 + 2 : Fin 4) = 1 from rfl, show (1 + 1 : Fin 4) = 2 from rfl,
      show (1 + 2 : Fin 4) = 3 from rfl, show (1 + 3 : Fin 4) = 0 from rfl,
      show (2 + 1 : Fin 4) = 3 from rfl, show (2 + 2 : Fin 4) = 0 from rfl]

private lemma r3WeightTerm_cocycleExt {Q A : Type*} [RackStruct Q] [AddCommGroup A]
    (φ : Q × Q → A) [Shelf.RackTwoCocycle φ] (b o0 o3 : Bool) (x₀ x₁ : Shelf.CocycleExt φ) :
    let sg (o : Bool) (a : A) : A := if o then -a else a
    r3WeightTerm φ b o0 o3 x₀.base x₁.base =
      sg o0 ((r3Out2 b o3 x₀ x₁).fiber - x₀.fiber) +
        sg o3 ((r3Out1 b o0 x₀ x₁).fiber - x₁.fiber) := by
  cases b <;> cases o0 <;> cases o3 <;> simp [r3WeightTerm, r3Out2, r3Out1]

private lemma r3_cocycle_sum {Q A : Type*} [RackStruct Q] [AddCommGroup A] (φ : Q × Q → A)
    (hφ : Shelf.IsRackTwoCocycle φ) (b0 b1 b2 o0 o3 o13 : Bool) (hacyc : b0 = b2 → b1 = b0)
    (a b c : Q) :
    let k02 := r3Out2 b0 o3 a b; let k01 := r3Out1 b0 o0 a b; let k11 := r3Out1 b1 o0 k02 c
    let n02 := r3Out2 b2 o13 b c; let n01 := r3Out1 b2 o3 b c; let n12 := r3Out2 b1 o13 a n01
    r3WeightTerm φ b0 o0 o3 a b + r3WeightTerm φ b1 o0 o13 k02 c +
      r3WeightTerm φ b2 o3 o13 k01 k11 =
      r3WeightTerm φ b2 o3 o13 b c + r3WeightTerm φ b1 o0 o13 a n01 +
        r3WeightTerm φ b0 o0 o3 n12 n02 := by
  let _ : Shelf.RackTwoCocycle φ := ⟨hφ⟩
  let xa : Shelf.CocycleExt φ := ⟨a, 0⟩; let xb : Shelf.CocycleExt φ := ⟨b, 0⟩
  let xc : Shelf.CocycleExt φ := ⟨c, 0⟩
  have r2b (bo oo : Bool) (u v : Shelf.CocycleExt φ) :
      (r3Out2 bo oo u v).base = r3Out2 bo oo u.base v.base := by
        cases bo <;> cases oo <;> simp [r3Out2]
  have r1b (bo oo : Bool) (u v : Shelf.CocycleExt φ) :
      (r3Out1 bo oo u v).base = r3Out1 bo oo u.base v.base := by
        cases bo <;> cases oo <;> simp [r3Out1]
  obtain ⟨hn22, hn21, hn11⟩ := r3_fwd_algebra b0 b1 b2 o0 o3 o13 hacyc xa xb xc
  have hL0 := r3WeightTerm_cocycleExt φ b0 o0 o3 xa xb
  have hL1 := r3WeightTerm_cocycleExt φ b1 o0 o13 (r3Out2 b0 o3 xa xb) xc
  have hL2 := r3WeightTerm_cocycleExt φ b2 o3 o13 (r3Out1 b0 o0 xa xb)
    (r3Out1 b1 o0 (r3Out2 b0 o3 xa xb) xc)
  have hR0 := r3WeightTerm_cocycleExt φ b2 o3 o13 xb xc
  have hR1 := r3WeightTerm_cocycleExt φ b1 o0 o13 xa (r3Out1 b2 o3 xb xc)
  have hR2 := r3WeightTerm_cocycleExt φ b0 o0 o3 (r3Out2 b1 o13 xa (r3Out1 b2 o3 xb xc))
    (r3Out2 b2 o13 xb xc)
  simp only [r2b, r1b] at hL0 hL1 hL2 hR0 hR1 hR2
  change r3WeightTerm φ b0 o0 o3 xa.base xb.base +
      r3WeightTerm φ b1 o0 o13 (r3Out2 b0 o3 xa.base xb.base) xc.base +
      r3WeightTerm φ b2 o3 o13 (r3Out1 b0 o0 xa.base xb.base)
        (r3Out1 b1 o0 (r3Out2 b0 o3 xa.base xb.base) xc.base) =
    r3WeightTerm φ b2 o3 o13 xb.base xc.base +
      r3WeightTerm φ b1 o0 o13 xa.base (r3Out1 b2 o3 xb.base xc.base) +
      r3WeightTerm φ b0 o0 o3 (r3Out2 b1 o13 xa.base (r3Out1 b2 o3 xb.base xc.base))
        (r3Out2 b2 o13 xb.base xc.base)
  rw [hL0, hL1, hL2, hR0, hR1, hR2, congrArg Shelf.CocycleExt.fiber hn22,
    congrArg Shelf.CocycleExt.fiber hn21, congrArg Shelf.CocycleExt.fiber hn11]
  simp only [xa, xb, xc]; cases o0 <;> cases o3 <;> cases o13 <;> dsimp <;> abel

/-- Reidemeister III triangle move preserves `boltzmannWeight` for any rack 2-cocycle. -/
theorem boltzmannWeight_reidemeisterThree {n : ℕ} (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangle c) (Q : Type*) [RackStruct Q] (A : Type*) [AddCommGroup A]
    (φ : Q × Q → A) (hφ : Shelf.IsRackTwoCocycle φ)
    (col' : QuandleColoring (D.reidemeisterThree c) Q) :
    boltzmannWeight D Q A φ (quandleColoringReidemeisterThreeEquiv D c h Q col') =
      boltzmannWeight (D.reidemeisterThree c) Q A φ col' := by
  let col := quandleColoringReidemeisterThreeEquiv D c h Q col'
  have hout {i : Fin n} (hi : i ∉ Set.range c) :
      D.crossingSign i • φ (col.overColor i, col.canonicalUnderColor i) =
        (D.reidemeisterThree c).crossingSign i • φ (col'.overColor i,
          col'.canonicalUnderColor i) := by
    have h0 : i ≠ c 0 := fun he ↦ hi ⟨0, he.symm⟩; have h2 : i ≠ c 2 := fun he ↦ hi ⟨2, he.symm⟩
    refine crossingTerm_congr φ col col' i i 0
      (by rw [crossingSign_reidemeisterThree D c h.arcs, Equiv.swap_apply_of_ne_of_ne h0 h2])
      (fun _ ↦ by simp [isOver_def, Equiv.swap_apply_of_ne_of_ne h0 h2])
      (fun s ↦ by rw [add_zero, r3_crossing,
        orientation_reidemeisterThree_crossing_of_notMem D c hi])
      (fun s ↦ by simpa [r3_crossing] using
        quandleColoringReidemeisterThreeEquiv_halfEdge_of_notMem D c h Q col' hi s)
  rw [boltzmannWeight_def, boltzmannWeight_def, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hsub : ∑ i : Fin n, (D.crossingSign i • φ (col.overColor i, col.canonicalUnderColor i) -
      (D.reidemeisterThree c).crossingSign i • φ (col'.overColor i, col'.canonicalUnderColor i)) =
      ∑ i ∈ (Finset.univ : Finset (Fin 3)).image c,
        (D.crossingSign i • φ (col.overColor i, col.canonicalUnderColor i) -
        (D.reidemeisterThree c).crossingSign i • φ (col'.overColor i,
          col'.canonicalUnderColor i)) :=
    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [hout fun ⟨j, hj⟩ ↦ hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩), sub_self]).symm
  rw [hsub, Finset.sum_image (fun x _ y _ hxy ↦ c.injective hxy), Finset.sum_sub_distrib,
    sub_eq_zero, Fin.sum_univ_three, Fin.sum_univ_three]
  have ht := r3_col_table D c h.arcs col; have ht' := r3_col'_table D c h.arcs col'
  have hcol0 : col.halfEdgeColor (D.crossing (c 0) 0) =
    col'.halfEdgeColor (D.crossing (c 1) 0) := by
    change (r3OldMap D c col'.halfEdgeColor) (D.crossing (c 0) 0) = _; rw [r3OldMap, r3Map_tri]; rfl
  have hcol1 : col.halfEdgeColor (D.crossing (c 0) 3) =
    col'.halfEdgeColor (D.crossing (c 0) 0) := by
    change (r3OldMap D c col'.halfEdgeColor) (D.crossing (c 0) 3) = _; rw [r3OldMap, r3Map_tri]; rfl
  have hcol2 : col.halfEdgeColor (D.crossing (c 1) 3) =
    col'.halfEdgeColor (D.crossing (c 0) 3) := by
    change (r3OldMap D c col'.halfEdgeColor) (D.crossing (c 1) 3) = _; rw [r3OldMap, r3Map_tri]; rfl
  obtain ⟨ho10, ho20, ho23⟩ := r3_triangle_orientations D c h.arcs
  have h10 := c.injective.ne (by decide : (1 : Fin 3) ≠ 0)
  have h12 := c.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  rw [r3WeightTerm_eq D (c 0) φ col, r3WeightTerm_eq D (c 1) φ col, r3WeightTerm_eq D (c 2) φ col,
    r3WeightTerm_eq (D.reidemeisterThree c) (c 0) φ col',
    r3WeightTerm_eq (D.reidemeisterThree c) (c 1) φ col',
    r3WeightTerm_eq (D.reidemeisterThree c) (c 2) φ col']
  repeat rw [r3_crossing]
  simp only [toPDCode_reidemeisterThree, reidemeisterThree_overPair, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h10 h12]
  rw [ht 0 0, ht 0 3, ht 1 0, ht 1 3, ht 2 0, ht 2 3, ht' 0 0, ht' 0 3, ht' 1 0, ht' 1 3,
    ht' 2 0, ht' 2 3]
  dsimp only [r3OldTable, r3NewTable]
  rw [hcol0, hcol1, hcol2, ho10, ho20, ho23, r3_orientation_new D c (j := 0) (s := 3) rfl,
    r3_orientation_new D c (j := 1) (s := 3) rfl, r3_orientation_new D c (j := 0) (s := 0) rfl,
    r3_orientation_new D c (j := 2) (s := 3) rfl, r3_orientation_new D c (j := 1) (s := 0) rfl,
    r3_orientation_new D c (j := 2) (s := 0) rfl, ho23, ho10, ho20]
  exact r3_cocycle_sum φ hφ _ _ _ _ _ _
    ((hasReidemeisterThreeTriangle_iff D.toPDCode c).mp h).2.2.2 _ _ _

/-- **Carter--Jelsovsky--Kamada--Langford--Saito (CJKLS) theorem**: for a finite quandle `Q`,
an abelian group `A`, and any quandle 2-cocycle `φ`, the Boltzmann state-sum partition function
`quandleCocyclePartition D Q A φ` is invariant under oriented Reidemeister I–III moves. -/
theorem quandleTwoCocycle_boltzmannInv {n m : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (Q : Type*) [QuandleStruct Q] [Fintype Q] [DecidableEq Q] (A : Type*) [AddCommGroup A]
    (φ : Q × Q → A) (hφ : Shelf.IsQuandleTwoCocycle φ) (hEq : OrientedPDCode.ReidemeisterEquiv D D')
      :
    quandleCocyclePartition D Q A φ = quandleCocyclePartition D' Q A φ := by
  refine hEq.eq_of_isReidemeisterMove (fun P ↦ quandleCocyclePartition P.2 Q A φ) fun x y h ↦ ?_
  have tr {n₁ n₂ : ℕ} {D₁ : OrientedPDCode n₁} {D₂ : OrientedPDCode n₂}
      (e : QuandleColoring D₂ Q ≃ QuandleColoring D₁ Q)
      (hw : ∀ c, boltzmannWeight D₁ Q A φ (e c) = boltzmannWeight D₂ Q A φ c) :
      quandleCocyclePartition D₁ Q A φ = quandleCocyclePartition D₂ Q A φ := by
    rw [quandleCocyclePartition_def, quandleCocyclePartition_def]
    exact (Fintype.sum_equiv e _ _ fun c ↦ by rw [hw c]).symm
  cases h with
  | relabel D half cross =>
    exact tr (quandleColoringRelabelEquiv D half cross Q)
      (boltzmannWeight_relabel D half cross Q A φ)
  | rotateCrossing D i =>
    exact tr (quandleColoringRotateCrossingEquiv D i Q) (boltzmannWeight_rotateCrossing D i Q A φ)
  | reidemeisterOne D h b =>
    exact tr (quandleColoringReidemeisterOneEquiv D h b Q)
      (boltzmannWeight_reidemeisterOne D h b Q A φ hφ)
  | adjoinKink D o b =>
    exact tr (quandleColoringAdjoinKinkEquiv D o b Q) (boltzmannWeight_adjoinKink D o b Q A φ hφ)
  | insertClasp D p q b hqp hqe _ =>
    exact tr (quandleColoringInsertClaspEquiv D p q b hqp hqe Q)
      (boltzmannWeight_insertClasp D p q b hqp hqe Q A φ)
  | insertCircleClasp D p o b =>
    exact tr (quandleColoringInsertCircleClaspEquiv D p o b Q)
      (boltzmannWeight_insertCircleClasp D p o b Q A φ)
  | adjoinTwoCircleClasp D o₁ o₂ b =>
    exact tr (quandleColoringAdjoinTwoCircleClaspEquiv D o₁ o₂ b Q)
      (boltzmannWeight_adjoinTwoCircleClasp D o₁ o₂ b Q A φ)
  | reidemeisterThree D c h =>
    exact tr (quandleColoringReidemeisterThreeEquiv D c h Q)
      (boltzmannWeight_reidemeisterThree D c h Q A φ hφ.1)
end BoltzmannR3AndInv

/-! ### Solomon Link Separation Witness via `Quandle.dihedralFourCocycle` -/
section SolomonWitness
private abbrev solomonWord : BraidWord 2 := [(0, 1), (0, 1), (0, 1), (0, 1)]

/-- Oriented PD-code of the 4-crossing `(2, 4)`-torus link (Solomon's link). -/
@[expose] def solomonLinkPDCode : OrientedPDCode 4 :=
  BraidWord.closure (n := 2) [(0, 1), (0, 1), (0, 1), (0, 1)]

/-- Definitional unfolding of `solomonLinkPDCode`. -/
theorem solomonLinkPDCode_def :
    solomonLinkPDCode = BraidWord.closure (n := 2) [(0, 1), (0, 1), (0, 1), (0, 1)] := rfl

private def solomonPairTbl : Fin 4 → Fin 4 → Fin 4 × Fin 4 :=
  ![![(3, 1), (1, 0), (1, 3), (3, 2)], ![(0, 1), (2, 0), (2, 3), (0, 2)],
    ![(1, 1), (3, 0), (3, 3), (1, 2)], ![(2, 1), (0, 0), (0, 3), (2, 2)]]

private lemma solomon_crossingsAt (p : Fin 2) : solomonWord.crossingsAt p = [0, 1, 2, 3] := by
  simp only [BraidWord.crossingsAt_cons,
    BraidWord.crossingsAt_nil]; fin_cases p <;> simp [Fin.ext_iff]

private lemma solomon_edgePair (j s : Fin 4) :
    solomonLinkPDCode.edgePair.val (crossingSlotEquiv 4 (j, s)) =
      crossingSlotEquiv 4 (solomonPairTbl j s) := by
  have hs (k : Fin 4) : BraidGroup.strand (n := 2) solomonWord[k.1].1 = 0 := by
    fin_cases k <;> exact Fin.ext (by simp)
  have hss (k : Fin 4) : BraidGroup.strandSucc (n := 2) solomonWord[k.1].1 = 1 := by
    fin_cases k <;> exact Fin.ext (by simp)
  have io (k : Fin 4) : solomonWord.incomingSlot k 0 = 3 := hs k ▸ solomonWord.incomingSlot_strand k
  have is (k : Fin 4) : solomonWord.incomingSlot k 1 = 0 :=
    hss k ▸ solomonWord.incomingSlot_strandSucc k
  rw [solomonLinkPDCode_def]
  have hn (p : Fin 2) (k : Fin 4) : solomonWord.nextCrossing p k = k + 1 := by
    rw [BraidWord.nextCrossing_def, solomon_crossingsAt]; fin_cases k <;> decide
  refine braidClosure_edgePair_of_tbl solomonWord solomonPairTbl (by decide) (by decide) ?_ ?_ j s
  · intro k; rw [hss k, hn 1 k, is (k + 1)]; fin_cases k <;> rfl
  · intro k; rw [hs k, hn 0 k, io (k + 1)]; fin_cases k <;> rfl

private lemma solomon_halfEdge : solomonLinkPDCode.halfEdge = 1 :=
  solomonLinkPDCode_def ▸ solomonWord.halfEdge_closure

private lemma solomon_crossing (j s : Fin 4) : solomonLinkPDCode.crossing j s =
    crossingSlotEquiv 4 (j, s) :=
  solomonLinkPDCode_def ▸ solomonWord.crossing_closure j s

private lemma solomon_overPair (j : Fin 4) : solomonLinkPDCode.overPair j = true := by
  rw [solomonLinkPDCode_def, BraidWord.overPair_closure]; fin_cases j <;> rfl

private lemma solomon_crossingless : solomonLinkPDCode.crossinglessComponentCount = 0 := by
  rw [solomonLinkPDCode_def, BraidWord.crossinglessComponentCount_closure, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]; intro p _; simp [solomon_crossingsAt p]

private def solomonTbl {m : ℕ} (a b : ZMod m) : Fin 4 → Fin 4 → ZMod m :=
  ![![a, b, 2 * b - a, b], ![b, 2 * b - a, 3 * b - 2 * a, 2 * b - a],
    ![2 * b - a, 3 * b - 2 * a, 4 * b - 3 * a, 3 * b - 2 * a],
    ![3 * b - 2 * a, 4 * b - 3 * a, 5 * b - 4 * a, 4 * b - 3 * a]]

private lemma solomon_fox_vals {m : ℕ} (f : FoxColoring solomonLinkPDCode.toPDCode m) :
    let v (j s : Fin 4) := f.halfEdgeColor (crossingSlotEquiv 4 (j, s))
    4 * v 0 0 = 4 * v 0 1 ∧ ∀ j s, v j s = solomonTbl (v 0 0) (v 0 1) j s := by
  intro v
  have ep (j s j' s' : Fin 4) (hp : solomonPairTbl j s = (j', s')) : v j' s' = v j s := by
    have he := f.edgePair_eq (crossingSlotEquiv 4 (j, s))
    rwa [show solomonLinkPDCode.toPDCode.edgePair = solomonLinkPDCode.edgePair from rfl,
      solomon_edgePair, hp] at he
  have ov (j : Fin 4) : v j 3 = v j 1 := by
    simpa [v, PDCode.crossing_apply, solomon_overPair, solomon_halfEdge] using f.over_eq j
  have fx (j : Fin 4) : 2 * v j 1 = v j 0 + v j 2 := by
    simpa [v, PDCode.crossing_apply, solomon_overPair, solomon_halfEdge] using f.fox_eq j
  have h02 : v 0 2 = 2 * v 0 1 - v 0 0 := by linear_combination -fx 0
  have h10 : v 1 0 = v 0 1 := ep 0 1 1 0 rfl
  have h11 : v 1 1 = 2 * v 0 1 - v 0 0 := (ov 1).symm.trans ((ep 0 2 1 3 rfl).trans h02)
  have h12 : v 1 2 = 3 * v 0 1 - 2 * v 0 0 := by
    have h := fx 1; rw [h10, h11] at h; linear_combination -h
  have h20 : v 2 0 = 2 * v 0 1 - v 0 0 := (ep 1 1 2 0 rfl).trans h11
  have h21 : v 2 1 = 3 * v 0 1 - 2 * v 0 0 := (ov 2).symm.trans ((ep 1 2 2 3 rfl).trans h12)
  have h22 : v 2 2 = 4 * v 0 1 - 3 * v 0 0 := by
    have h := fx 2; rw [h20, h21] at h; linear_combination -h
  have h30 : v 3 0 = 3 * v 0 1 - 2 * v 0 0 := (ep 2 1 3 0 rfl).trans h21
  have h31 : v 3 1 = 4 * v 0 1 - 3 * v 0 0 := (ov 3).symm.trans ((ep 2 2 3 3 rfl).trans h22)
  have h32 : v 3 2 = 5 * v 0 1 - 4 * v 0 0 := by
    have h := fx 3; rw [h30, h31] at h; linear_combination -h
  have h31' : v 3 1 = v 0 0 := (ep 3 1 0 0 rfl).symm
  refine ⟨by linear_combination -h31' + h31, fun j s ↦ ?_⟩
  fin_cases j <;> fin_cases s <;>
    simp [solomonTbl, ov, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32]

/-- Fox `m`-colorings of `solomonLinkPDCode` reduce to pairs `(a, b)` with `4a = 4b`. -/
def solomonFoxEquiv (m : ℕ) :
    FoxColoring solomonLinkPDCode.toPDCode m ≃ { p : ZMod m × ZMod m // 4 * p.1 = 4 * p.2 } :=
  mkTwoGenFoxEquiv solomonLinkPDCode 4 solomon_crossingless solomon_halfEdge (0, 0) (0, 1)
    solomonPairTbl solomon_edgePair solomonTbl solomon_fox_vals (fun p j s ↦ by
      fin_cases j <;> fin_cases s <;> (
        first | rfl | (dsimp [solomonTbl, solomonPairTbl]; simp only [Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; first | linear_combination p.2 |
          linear_combination -p.2)))
    (fun _ j ↦ by simp only [solomon_overPair, ↓reduceIte]; fin_cases j <;> simp [solomonTbl])
    (fun _ j ↦ by simp only [solomon_overPair,
      ↓reduceIte]; fin_cases j <;> simp [solomonTbl] <;> ring)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `solomonLinkPDCode` has `16` colorings by `Quandle.Dihedral 4`. -/
theorem card_quandleColoring_solomon_dihedralFour :
    Fintype.card (QuandleColoring solomonLinkPDCode (Quandle.Dihedral 4)) = 16 :=
  card_twoGen_zero 4 rfl (solomonFoxEquiv 4)

/-- Any 2-component unlink `OrientedPDCode.unlink {o₁, o₂}` also has `16` `Dihedral 4` colorings. -/
theorem card_quandleColoring_twoUnlink_dihedralFour (o₁ o₂ : Bool) :
    Fintype.card (QuandleColoring (OrientedPDCode.unlink {o₁, o₂}) (Quandle.Dihedral 4)) = 16 := by
  rw [card_quandleColoring_unlink,
    (Fintype.card_congr (Quandle.Dihedral.equivZMod 4)).trans (ZMod.card 4),
    Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton]; norm_num

/-- Explicit `Quandle.Dihedral 4`-coloring of `solomonLinkPDCode` generated by `(0, 1)`. -/
def solomonWitnessColoring : QuandleColoring solomonLinkPDCode (Quandle.Dihedral 4) :=
  foxColoringEquivDihedral solomonLinkPDCode 4 ((solomonFoxEquiv 4).symm ⟨(0, 1), rfl⟩)

/-- `solomonWitnessColoring` has nonzero Boltzmann weight `1 : ZMod 2` for `dihedralFourCocycle`. -/
theorem boltzmannWeight_solomonWitnessColoring :
    boltzmannWeight solomonLinkPDCode (Quandle.Dihedral 4) (ZMod 2)
      Quandle.dihedralFourCocycle solomonWitnessColoring = 1 := by
  have hsign (j : Fin 4) : solomonLinkPDCode.crossingSign j = 1 := by
    rw [solomonLinkPDCode_def, BraidWord.crossingSign_closure]; fin_cases j <;> rfl
  have hui (j : Fin 4) : underIncomingSlot solomonLinkPDCode j = 0 := by
    refine (underIncomingSlot_eq_iff solomonLinkPDCode j 0).mpr
      ⟨by simp [isOver_def, solomon_overPair], ?_⟩
    rw [solomonLinkPDCode_def, BraidWord.crossing_closure, BraidWord.orientation_closure]; decide
  have heval (j s : Fin 4) : solomonWitnessColoring.halfEdgeColor (solomonLinkPDCode.crossing j s) =
      Quandle.Dihedral.ofZMod (solomonTbl 0 1 j s) := by
    rw [solomonWitnessColoring, foxColoringEquivDihedral_halfEdge]
    dsimp [solomonFoxEquiv, mkTwoGenFoxEquiv]
    rw [solomon_crossing, Equiv.symm_apply_apply]
  rw [boltzmannWeight_def, Fin.sum_univ_four]
  simp only [QuandleColoring.overColor_def, QuandleColoring.canonicalUnderColor_def,
    QuandleColoring.underInColor_def, hsign, ↓reduceIte, hui, one_smul, heval,
    Quandle.dihedralFourCocycle_ofZMod]
  decide

/-- The `1`-coefficient of the `Dihedral 4` cocycle state sum of `solomonLinkPDCode` is nonzero. -/
theorem coeff_quandleCocyclePartition_solomon_one_ne_zero :
    (quandleCocyclePartition solomonLinkPDCode (Quandle.Dihedral 4) (ZMod 2)
      Quandle.dihedralFourCocycle).coeff 1 ≠ 0 := by
  classical
  rw [quandleCocyclePartition_def, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  have hle : (1 : ℤ) ≤ ∑ c : QuandleColoring solomonLinkPDCode (Quandle.Dihedral 4),
      (AddMonoidAlgebra.single (boltzmannWeight solomonLinkPDCode (Quandle.Dihedral 4) (ZMod 2)
        Quandle.dihedralFourCocycle c) (1 : ℤ)).coeff 1 := by
    refine le_trans (by simp [boltzmannWeight_solomonWitnessColoring])
      (Finset.single_le_sum (fun c _ ↦ ?_) (Finset.mem_univ solomonWitnessColoring))
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]; split_ifs <;> omega
  omega

/-- The `1`-coefficient of the `Dihedral 4` cocycle state sum of any 2-unlink vanishes. -/
theorem coeff_quandleCocyclePartition_unlink_one_eq_zero (o₁ o₂ : Bool) :
    (quandleCocyclePartition (OrientedPDCode.unlink {o₁, o₂}) (Quandle.Dihedral 4) (ZMod 2)
      Quandle.dihedralFourCocycle).coeff 1 = 0 := by
  classical
  rw [quandleCocyclePartition_def, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hw : boltzmannWeight (OrientedPDCode.unlink {o₁, o₂}) (Quandle.Dihedral 4) (ZMod 2)
      Quandle.dihedralFourCocycle c = 0 := by simp [boltzmannWeight_def]
  simp only [hw, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]; decide

/-- Although `solomonLinkPDCode` and `OrientedPDCode.unlink {o₁, o₂}` both have `16`
`Quandle.Dihedral 4`-colorings, the CJKLS 2-cocycle partition function separates them. -/
theorem not_reidemeisterEquiv_solomon_unlink (o₁ o₂ : Bool) :
    ¬ OrientedPDCode.ReidemeisterEquiv solomonLinkPDCode (OrientedPDCode.unlink {o₁, o₂}) := by
  intro hEq; have hp := quandleTwoCocycle_boltzmannInv (Quandle.Dihedral 4) (ZMod 2)
    Quandle.dihedralFourCocycle Quandle.isQuandleTwoCocycle_dihedralFourCocycle hEq
  have hc := congrArg (fun x ↦ x.coeff (1 : ZMod 2)) hp
  rw [coeff_quandleCocyclePartition_unlink_one_eq_zero] at hc
  exact coeff_quandleCocyclePartition_solomon_one_ne_zero hc
end SolomonWitness
end KnotTheory.QuandleKauffmanSurface

