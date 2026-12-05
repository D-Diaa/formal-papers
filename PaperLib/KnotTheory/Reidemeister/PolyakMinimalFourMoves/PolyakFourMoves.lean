/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Braid.BirmanKoLeeDualGarside.DualBraidGarside
public import PaperLib.KnotTheory.Diagram.DowkerThistlethwaiteSign.DowkerThistlethwaiteCodes
public import PaperLib.KnotTheory.Reidemeister.PolyakMinimalFourMoves.ArnoldStandardCurves
public import PaperLib.KnotTheory.Reidemeister.PolyakMinimalFourMoves.ArnoldTripleJumps
public import PaperLib.KnotTheory.Reidemeister.PolyakMinimalFourMoves.OrientedTangleCalculus

import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Defs
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Relation
import Mathlib.Tactic.Cases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Tauto

/-!
# Polyak's Minimal Four-Generator Oriented Reidemeister Theorem and Arnold Invariants

Proves Polyak's minimal four-generator theorem (`{Ω1a, Ω1b, Ω2a, Ω3a}` generate all 16 oriented
Reidemeister moves), writhe/rotation invariance and sharpness obstructions, Arnold's `(J⁺, J⁻, St)`
jump identities, and cross-module trefoil and figure-eight invariants under standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.BKLDowkerPolyak.{trefoilDiagram, figureEightDiagram}`

## Main results

* `PaperLib.KnotTheory.BKLDowkerPolyak.polyakFourMoves_generateAllSixteenOrientedR`
* `PaperLib.KnotTheory.BKLDowkerPolyak.polyakMoves_preserve_writheModR1_rotationNum`
* `PaperLib.KnotTheory.BKLDowkerPolyak.arnoldJPlusJMinusSt_planeCurveJump_identities`
* `PaperLib.KnotTheory.BKLDowkerPolyak.trefoilFigureEight_dowkerBKL_invariants`

## References

* M. Polyak, *Minimal generating sets of Reidemeister moves*, Quantum Topology 1 (2010), 399–411.
* V. I. Arnold, *Topological Invariants of Plane Curves and Caustics*, AMS (1994); O. Viro,
  *Amer. Math. Soc. Transl. Ser. 2*, 173 (1996), 231–252; A. Shumakovich (1995).
-/

namespace PaperLib.KnotTheory.BKLDowkerPolyak

public section

local infixr:65 " ∘ₜ " => OrientedTangle.comp
local infixl:70 " ⊗ₜ " => OrientedTangle.tensor

/-! ### 1. Quotient Monoidal Algebra and Polyak's Four-Generator Completeness Proof -/

private def cupPair : (b : Bool) → OrientedTangle [] [b, !b]
  | true => .cupR | false => .cupL

private def capPairInv : (b : Bool) → OrientedTangle [!b, b] []
  | true => .capR | false => .capL

private def tangleSetoid
    (M : ∀ {a b : List Bool}, OrientedTangle a b → OrientedTangle a b → Prop)
    (a b : List Bool) : Setoid (OrientedTangle a b) where
  r := TangleCongr M
  iseqv := TangleCongr.is_equivalence M a b

private abbrev TQ (M : ∀ {a b : List Bool}, OrientedTangle a b → OrientedTangle a b → Prop)
    (a b : List Bool) : Type := Quotient (tangleSetoid M a b)

private def qmk {M : ∀ {a b : List Bool}, OrientedTangle a b → OrientedTangle a b → Prop}
    {a b : List Bool} (f : OrientedTangle a b) : TQ M a b :=
  Quotient.mk (tangleSetoid M a b) f

private theorem qmk_exact
    {M : ∀ {a b : List Bool}, OrientedTangle a b → OrientedTangle a b → Prop}
    {a b : List Bool} {f g : OrientedTangle a b} (h : qmk (M := M) f = qmk g) :
    TangleCongr M f g := Quotient.exact h

private theorem qmk_sound
    {M : ∀ {a b : List Bool}, OrientedTangle a b → OrientedTangle a b → Prop}
    {a b : List Bool} {f g : OrientedTangle a b} (h : TangleCongr M f g) :
    qmk (M := M) f = qmk g := Quotient.sound h

private def qcomp {M : ∀ {a b : List Bool}, OrientedTangle a b → OrientedTangle a b → Prop}
    {a b c : List Bool} : TQ M a b → TQ M b c → TQ M a c :=
  Quotient.lift₂ (fun f g => qmk (f ∘ₜ g))
    (fun _ _ _ _ hf hg => qmk_sound (TangleCongr.comp_congr hf hg))

private def qtensor {M : ∀ {a b : List Bool}, OrientedTangle a b → OrientedTangle a b → Prop}
    {a b c d : List Bool} : TQ M a b → TQ M c d → TQ M (a ++ c) (b ++ d) :=
  Quotient.lift₂ (fun f g => qmk (f ⊗ₜ g))
    (fun _ _ _ _ hf hg => qmk_sound (TangleCongr.tensor_congr hf hg))

private def qseq {M : ∀ {a b : List Bool}, OrientedTangle a b → OrientedTangle a b → Prop}
    {a b b' c : List Bool} (f : TQ M a b) (g : TQ M b' c) (hb : b = b' := by rfl) : TQ M a c :=
  qcomp f (hb ▸ g)

local notation:65 f:66 " ∘q " g:65 => qseq f g
local infixl:70 " ⊗q " => qtensor

private def qcast {M : ∀ {a b : List Bool}, OrientedTangle a b → OrientedTangle a b → Prop}
    {a a' b b' : List Bool} (ha : a = a') (hb : b = b') (x : TQ M a b) : TQ M a' b' :=
  ha ▸ hb ▸ x

private theorem qcast_eq_self
    {M : ∀ {a b : List Bool}, OrientedTangle a b → OrientedTangle a b → Prop}
    {a b : List Bool} (ha : a = a) (hb : b = b) (x : TQ M a b) : qcast ha hb x = x := by
  rw [Subsingleton.elim ha rfl, Subsingleton.elim hb rfl]; rfl

section QuotientAlgebra
variable {M : ∀ {a b : List Bool}, OrientedTangle a b → OrientedTangle a b → Prop}

private theorem qmk_comp {a b c : List Bool} (f : OrientedTangle a b) (g : OrientedTangle b c) :
    qmk (M := M) (f ∘ₜ g) = qmk f ∘q qmk g := rfl

private theorem qmk_tensor {a b c d : List Bool} (f : OrientedTangle a b)
    (g : OrientedTangle c d) : qmk (M := M) (f ⊗ₜ g) = qmk f ⊗q qmk g := rfl

private theorem qcomp_assoc {a b b' c c' d : List Bool}
    (f : TQ M a b) (g : TQ M b' c) (h : TQ M c' d) {hb : b = b'} {hc : c = c'} :
    qseq (qseq f g hb) h hc = qseq f (qseq g h hc) hb := by
  subst hb; subst hc
  induction f using Quotient.ind; induction g using Quotient.ind; induction h using Quotient.ind
  exact qmk_sound (.iso (.comp_assoc _ _ _))

private theorem qid_comp {a b : List Bool} (f : TQ M a b) : qmk (M := M) (.id a) ∘q f = f := by
  induction f using Quotient.ind; exact qmk_sound (.iso (.id_comp _))

private theorem qcomp_id {a b : List Bool} (f : TQ M a b) : f ∘q qmk (M := M) (.id b) = f := by
  induction f using Quotient.ind; exact qmk_sound (.iso (.comp_id _))

private theorem qtensor_id (a b : List Bool) :
    qmk (M := M) (.id a) ⊗q qmk (.id b) = qmk (.id (a ++ b)) :=
  qmk_sound (.iso (.tensor_id a b))

private theorem qinterchange {a₁ a₂ a₃ c₁ c₂ c₃ : List Bool}
    (f₁ : TQ M a₁ a₂) (f₂ : TQ M a₂ a₃) (g₁ : TQ M c₁ c₂) (g₂ : TQ M c₂ c₃) :
    (f₁ ⊗q g₁) ∘q (f₂ ⊗q g₂) = (f₁ ∘q f₂) ⊗q (g₁ ∘q g₂) := by
  induction f₁ using Quotient.ind; induction f₂ using Quotient.ind
  induction g₁ using Quotient.ind; induction g₂ using Quotient.ind
  exact qmk_sound (.iso (.interchange _ _ _ _))

private theorem qslide {a b c d : List Bool} (f : TQ M a b) (g : TQ M c d) :
    (f ⊗q qmk (.id c)) ∘q (qmk (.id b) ⊗q g) = (qmk (.id a) ⊗q g) ∘q (f ⊗q qmk (.id d)) := by
  induction f using Quotient.ind; induction g using Quotient.ind
  exact qmk_sound (.slide_left_right _ _)

private theorem qmk_tangleCast {a a' b b' : List Bool} (ha : a = a') (hb : b = b')
    (f : OrientedTangle a b) : qmk (M := M) (tangleCast ha hb f) = qcast ha hb (qmk f) := by
  subst ha; subst hb; rw [tangleCast_rfl]; rfl

private theorem qtensor_assoc {a b c d e k : List Bool}
    (f : TQ M a b) (g : TQ M c d) (h : TQ M e k) :
    (f ⊗q g) ⊗q h =
      qcast (List.append_assoc a c e).symm (List.append_assoc b d k).symm (f ⊗q (g ⊗q h)) := by
  induction f using Quotient.ind; induction g using Quotient.ind; induction h using Quotient.ind
  rename_i f g h
  have h0 := qmk_sound (TangleCongr.iso (M := M) (.tensor_assoc f g h))
  rwa [qmk_tangleCast] at h0

private theorem qta1 {x y : Bool} {c d e k : List Bool}
    (f : TQ M [x] [y]) (g : TQ M c d) (h : TQ M e k) : (f ⊗q g) ⊗q h = f ⊗q (g ⊗q h) := by
  simpa [qcast_eq_self] using qtensor_assoc f g h

private theorem qta2 {x₁ x₂ y₁ y₂ : Bool} {c d e k : List Bool}
    (f : TQ M [x₁, x₂] [y₁, y₂]) (g : TQ M c d) (h : TQ M e k) :
    (f ⊗q g) ⊗q h = f ⊗q (g ⊗q h) := by simpa [qcast_eq_self] using qtensor_assoc f g h

private theorem qta3 {x₁ x₂ x₃ y₁ y₂ y₃ : Bool} {c d e k : List Bool}
    (f : TQ M [x₁, x₂, x₃] [y₁, y₂, y₃]) (g : TQ M c d) (h : TQ M e k) :
    (f ⊗q g) ⊗q h = f ⊗q (g ⊗q h) := by simpa [qcast_eq_self] using qtensor_assoc f g h

private theorem qta02 {y₁ y₂ : Bool} {c d e k : List Bool}
    (f : TQ M [] [y₁, y₂]) (g : TQ M c d) (h : TQ M e k) : (f ⊗q g) ⊗q h = f ⊗q (g ⊗q h) := by
  simpa [qcast_eq_self] using qtensor_assoc f g h

private theorem qta20 {x₁ x₂ : Bool} {c d e k : List Bool}
    (f : TQ M [x₁, x₂] []) (g : TQ M c d) (h : TQ M e k) : (f ⊗q g) ⊗q h = f ⊗q (g ⊗q h) := by
  simpa [qcast_eq_self] using qtensor_assoc f g h

private theorem qtensor_nil_left {a b : List Bool} (f : TQ M a b) :
    qmk (M := M) (.id []) ⊗q f = f := by
  induction f using Quotient.ind; exact qmk_sound (.iso (.tensor_nil_left _))

private theorem qtensor_nil_right {a b : List Bool} (f : TQ M a b) :
    f ⊗q qmk (M := M) (.id []) =
      qcast (List.append_nil a).symm (List.append_nil b).symm f := by
  induction f using Quotient.ind; rename_i f
  have h0 := qmk_sound (TangleCongr.iso (M := M) (.tensor_nil_right f))
  rwa [qmk_tangleCast] at h0

private theorem qsnakeL_inv (b : Bool) :
    qmk (M := M) (.id [!b] ⊗ₜ cupPair b) ∘q qmk (capPairInv b ⊗ₜ .id [!b]) = qmk (.id [!b]) := by
  cases b
  · exact qmk_sound (.iso .snakeUpL)
  · exact qmk_sound (.iso .snakeDnR)

private theorem qsnakeR_inv (b : Bool) :
    qmk (M := M) (cupPair b ⊗ₜ .id [b]) ∘q qmk (.id [b] ⊗ₜ capPairInv b) = qmk (.id [b]) := by
  cases b
  · exact qmk_sound (.iso .snakeDnL)
  · exact qmk_sound (.iso .snakeUpR)

private theorem qtensor_qcomp_id_right {a b c : List Bool}
    (f : TQ M a b) (g : TQ M b c) (d : List Bool) :
    (f ∘q g) ⊗q qmk (.id d) = (f ⊗q qmk (.id d)) ∘q (g ⊗q qmk (.id d)) := by
  have hi := qinterchange f g (qmk (M := M) (.id d)) (qmk (.id d))
  rw [qid_comp] at hi; exact hi.symm

private theorem qtensor_qcomp_id_left (a : List Bool) {b c d : List Bool}
    (f : TQ M b c) (g : TQ M c d) :
    qmk (.id a) ⊗q (f ∘q g) = (qmk (.id a) ⊗q f) ∘q (qmk (.id a) ⊗q g) := by
  have hi := qinterchange (qmk (M := M) (.id a)) (qmk (.id a)) f g
  rw [qid_comp] at hi; exact hi.symm

private theorem qtensor_comp_id_right {a b c : List Bool}
    (f : OrientedTangle a b) (g : OrientedTangle b c) (d : List Bool) :
    qmk (M := M) ((f ∘ₜ g) ⊗ₜ .id d) = qmk (f ⊗ₜ .id d) ∘q qmk (g ⊗ₜ .id d) := by
  rw [qmk_tensor, qmk_comp, qtensor_qcomp_id_right]; rfl

private theorem qtensor_comp_id_left (a : List Bool) {b c d : List Bool}
    (f : OrientedTangle b c) (g : OrientedTangle c d) :
    qmk (M := M) (.id a ⊗ₜ (f ∘ₜ g)) = qmk (.id a ⊗ₜ f) ∘q qmk (.id a ⊗ₜ g) := by
  rw [qmk_tensor, qmk_comp, qtensor_qcomp_id_left]; rfl

private theorem qrotCrossRight (b s₁ lo : Bool) :
    qmk (M := M) (.cross s₁ b lo) =
      qmk (cupPair b ⊗ₜ .id [s₁, b]) ∘q
        qmk (.id [b] ⊗ₜ (.cross (!b) s₁ (!lo) ⊗ₜ .id [b])) ∘q
        qmk (.id [b, s₁] ⊗ₜ capPairInv b) := by
  cases b
  · exact qmk_sound (.iso (.rotCrossRightFalse s₁ lo))
  · exact qmk_sound (.iso (.rotCrossRightTrue s₁ lo))

private theorem qcupPair_cross_right (b s₁ lo : Bool) :
    qmk (M := M) (.id [s₁] ⊗ₜ cupPair b) ∘q qmk (.cross s₁ b lo ⊗ₜ .id [!b]) =
      qmk (M := M) (cupPair b ⊗ₜ .id [s₁]) ∘q qmk (.id [b] ⊗ₜ .cross (!b) s₁ (!lo)) := by
  have hrhs : qmk (M := M) (.cross s₁ b lo ⊗ₜ .id [!b]) =
      qmk (cupPair b ⊗ₜ .id [s₁, b, !b]) ∘q
      qmk ((.id [b] ⊗ₜ .cross (!b) s₁ (!lo)) ⊗ₜ .id [b, !b]) ∘q
      qmk (.id [b, s₁] ⊗ₜ (capPairInv b ⊗ₜ .id [!b])) := by
    rw [qmk_tensor, qrotCrossRight b s₁ lo, qtensor_qcomp_id_right, qtensor_qcomp_id_right]
    simp only [qmk_tensor]
    rw [qta02, qtensor_id, qta1, qta2, qtensor_id,
      ← qta1 (qmk (.id [b])) (qmk (.cross (!b) s₁ (!lo))), qta2]; rfl
  have hsl1 : qmk (M := M) (.id [s₁] ⊗ₜ cupPair b) ∘q qmk (cupPair b ⊗ₜ .id [s₁, b, !b]) =
      qmk (cupPair b ⊗ₜ .id [s₁]) ∘q qmk (.id [b, !b, s₁] ⊗ₜ cupPair b) := by
    have h0 := qslide (qmk (cupPair b)) (qmk (.id [s₁] ⊗ₜ cupPair b)) (M := M)
    rw [qtensor_nil_left] at h0
    simpa [qmk_tensor, qtensor_id, ← qta2] using h0.symm
  have hsl2 : qmk (M := M) (.id [b, !b, s₁] ⊗ₜ cupPair b) ∘q
      qmk ((.id [b] ⊗ₜ .cross (!b) s₁ (!lo)) ⊗ₜ .id [b, !b]) =
      qmk (.id [b] ⊗ₜ .cross (!b) s₁ (!lo)) ∘q qmk (.id [b, s₁, !b] ⊗ₜ cupPair b) := by
    have h0 := qslide (qmk (.id [b] ⊗ₜ .cross (!b) s₁ (!lo))) (qmk (cupPair b)) (M := M)
    rw [qtensor_nil_right, qcast_eq_self] at h0; exact h0.symm
  have hsn : qmk (M := M) (.id [b, s₁, !b] ⊗ₜ cupPair b) ∘q
      qmk (.id [b, s₁] ⊗ₜ (capPairInv b ⊗ₜ .id [!b])) = qmk (.id [b, s₁, !b]) := by
    have hs := qsnakeL_inv (M := M) b; rw [qmk_tensor, qmk_tensor] at hs
    rw [qmk_tensor, show qmk (M := M) (.id [b, s₁, !b]) =
        qmk (.id [b, s₁]) ⊗q qmk (.id [!b]) from (qtensor_id [b, s₁] [!b]).symm,
      qta2, qmk_tensor, qmk_tensor, qinterchange, qid_comp, hs]
  rw [hrhs, ← qcomp_assoc, hsl1, qcomp_assoc (qmk (cupPair b ⊗ₜ .id [s₁])),
    ← qcomp_assoc (qmk (.id [b, !b, s₁] ⊗ₜ cupPair b)), hsl2, qcomp_assoc, hsn]
  congr 1; exact qcomp_id _

private theorem qcapPairInv_cross_right (b s₁ lo : Bool) :
    qmk (M := M) (.id [!b] ⊗ₜ .cross s₁ b lo) ∘q qmk (capPairInv b ⊗ₜ .id [s₁]) =
      qmk (M := M) (.cross (!b) s₁ (!lo) ⊗ₜ .id [b]) ∘q qmk (.id [s₁] ⊗ₜ capPairInv b) := by
  have hlhs : qmk (M := M) (.id [!b] ⊗ₜ .cross s₁ b lo) =
      qmk ((.id [!b] ⊗ₜ cupPair b) ⊗ₜ .id [s₁, b]) ∘q
      qmk (.id [!b, b] ⊗ₜ (.cross (!b) s₁ (!lo) ⊗ₜ .id [b])) ∘q
      qmk (.id [!b, b, s₁] ⊗ₜ capPairInv b) := by
    rw [qmk_tensor, qrotCrossRight b s₁ lo, qtensor_qcomp_id_left, qtensor_qcomp_id_left]
    simp only [qmk_tensor]; rw [← qta1, ← qta1, qtensor_id, ← qta1, qtensor_id]; rfl
  have hsl1 : qmk (M := M) (.id [!b, b, s₁] ⊗ₜ capPairInv b) ∘q qmk (capPairInv b ⊗ₜ .id [s₁]) =
      qmk (capPairInv b ⊗ₜ .id [s₁, !b, b]) ∘q qmk (.id [s₁] ⊗ₜ capPairInv b) := by
    have h0 := qslide (qmk (capPairInv b ⊗ₜ .id [s₁])) (qmk (capPairInv b)) (M := M)
    simpa [qmk_tensor, qtensor_nil_right, qcast_eq_self, qtensor_id, qta20] using h0.symm
  have hsl2 : qmk (M := M) (.id [!b, b] ⊗ₜ (.cross (!b) s₁ (!lo) ⊗ₜ .id [b])) ∘q
      qmk (capPairInv b ⊗ₜ .id [s₁, !b, b]) =
      qmk (capPairInv b ⊗ₜ .id [!b, s₁, b]) ∘q qmk (.cross (!b) s₁ (!lo) ⊗ₜ .id [b]) := by
    have h0 := qslide (qmk (capPairInv b)) (qmk (.cross (!b) s₁ (!lo) ⊗ₜ .id [b])) (M := M)
    rw [qtensor_nil_left] at h0; exact h0.symm
  have hsn : qmk (M := M) ((.id [!b] ⊗ₜ cupPair b) ⊗ₜ .id [s₁, b]) ∘q
      qmk (capPairInv b ⊗ₜ .id [!b, s₁, b]) = qmk (.id [!b, s₁, b]) := by
    have hs := qsnakeL_inv (M := M) b; rw [qmk_tensor, qmk_tensor] at hs
    rw [qmk_tensor, qmk_tensor, qmk_tensor,
      show qmk (M := M) (.id [!b, s₁, b]) = qmk (.id [!b]) ⊗q qmk (.id [s₁, b]) from
        (qtensor_id [!b] [s₁, b]).symm, ← qta20, qinterchange, qid_comp, hs]
  rw [hlhs, qcomp_assoc, qcomp_assoc, hsl1,
    ← qcomp_assoc (qmk (.id [!b, b] ⊗ₜ (.cross (!b) s₁ (!lo) ⊗ₜ .id [b]))),
    hsl2, ← qcomp_assoc, ← qcomp_assoc, hsn]
  congr 1; exact qid_comp _

private theorem qcupPair_cross_left (b s₂ lo : Bool) :
    qmk (M := M) (cupPair b ⊗ₜ .id [s₂]) ∘q qmk (.id [b] ⊗ₜ .cross (!b) s₂ lo) =
      qmk (M := M) (.id [s₂] ⊗ₜ cupPair b) ∘q qmk (.cross s₂ b (!lo) ⊗ₜ .id [!b]) := by
  simpa using (qcupPair_cross_right (M := M) b s₂ (!lo)).symm

private theorem qcapPairInv_cross_left (b s₂ lo : Bool) :
    qmk (M := M) (.cross (!b) s₂ lo ⊗ₜ .id [b]) ∘q qmk (.id [s₂] ⊗ₜ capPairInv b) =
      qmk (M := M) (.id [!b] ⊗ₜ .cross s₂ b (!lo)) ∘q qmk (capPairInv b ⊗ₜ .id [s₂]) := by
  simpa using (qcapPairInv_cross_right (M := M) b s₂ (!lo)).symm

/-- Twisted cap identity: `cross true false lo ∘ capR = (curlCCW lo ⊗ id[↓]) ∘ capL`. -/
private theorem qcross_tf_capR (lo : Bool) :
    qmk (M := M) (.cross true false lo) ∘q qmk .capR =
      qmk (curlCCW lo ⊗ₜ .id [false]) ∘q qmk .capL := by
  rw [curlCCW_def, qtensor_comp_id_right, qtensor_comp_id_right, qcomp_assoc, qcomp_assoc]
  have hsl : qmk (M := M) ((.capR ⊗ₜ .id [true]) ⊗ₜ .id [false]) ∘q qmk .capL =
      qmk (.capR ⊗ₜ .capL) := by
    rw [qmk_tensor, qmk_tensor, qta20, qtensor_id]
    have h0 := qinterchange (qmk .capR) (qmk (.id [])) (qmk (.id [true, false])) (qmk .capL)
      (M := M)
    rw [qtensor_nil_left, qcomp_id, qid_comp] at h0; exact h0.trans (qmk_tensor _ _).symm
  have h1 : qmk (M := M) ((.cross true false lo ⊗ₜ .id [true]) ⊗ₜ .id [false]) ∘q
      qmk (.capR ⊗ₜ .capL) =
      qmk (.id [true, false] ⊗ₜ .capL) ∘q (qmk (.cross true false lo) ∘q qmk .capR) := by
    rw [qmk_tensor, qmk_tensor, qta2, qtensor_id, qmk_tensor, qinterchange, qid_comp]
    have h0 := qinterchange (qmk (.id [true, false])) (qmk (.cross true false lo ∘ₜ .capR))
      (qmk .capL) (qmk (.id [])) (M := M)
    rw [qtensor_nil_right, qcast_eq_self, qid_comp, qcomp_id] at h0
    simpa [qmk_comp, qmk_tensor] using h0.symm
  have hsn : qmk (M := M) ((.id [true] ⊗ₜ .cupL) ⊗ₜ .id [false]) ∘q
      qmk (.id [true, false] ⊗ₜ .capL) = qmk (.id [true, false]) := by
    have hs := qsnakeR_inv (M := M) false; simp only [cupPair, capPairInv] at hs
    rw [qmk_tensor, qmk_tensor] at hs
    rw [qmk_tensor, qmk_tensor, qta1, qmk_tensor,
      show qmk (M := M) (.id [true, false]) = qmk (.id [true]) ⊗q qmk (.id [false]) from
        (qtensor_id [true] [false]).symm, qta1, qinterchange, qid_comp, hs]
  rw [hsl, h1, ← qcomp_assoc, hsn]; exact (qid_comp _).symm

/-- Twisted `cupR` identity: `cupR ∘ cross true false lo = cupL ∘ (id[↓] ⊗ curlCW lo)`. -/
private theorem qcupR_cross_tf (lo : Bool) :
    qmk (M := M) .cupR ∘q qmk (.cross true false lo) =
      qmk .cupL ∘q qmk (.id [false] ⊗ₜ curlCW lo) := by
  have hrot := qmk_sound (M := M) (.iso (.rotCrossRightFalse true lo))
  have hcw : qmk (M := M) (curlCW lo) =
      qmk (.id [true] ⊗ₜ .cupR) ∘q qmk (.cross true true (!lo) ⊗ₜ .id [false]) ∘q
        qmk (.id [true] ⊗ₜ .capL) := by
    have hcl : qmk (M := M) (.cupR ⊗ₜ .id [true]) ∘q qmk (.id [true] ⊗ₜ .cross false true lo) =
        qmk (.id [true] ⊗ₜ .cupR) ∘q qmk (.cross true true (!lo) ⊗ₜ .id [false]) :=
      qcupPair_cross_left true true lo
    rw [curlCW_def, qmk_comp, qmk_comp, ← qcomp_assoc, hcl, qcomp_assoc]
  rw [hrot, qmk_comp, qmk_comp]
  conv_rhs => rw [qmk_tensor, hcw, qtensor_qcomp_id_left, qtensor_qcomp_id_left]
  have hsl1 : qmk (M := M) .cupR ∘q qmk (.cupL ⊗ₜ .id [true, false]) =
      qmk .cupL ∘q (qmk (.id [false]) ⊗q qmk (.id [true] ⊗ₜ .cupR)) := by
    have h0 := qinterchange (qmk (.id [])) (qmk .cupL) (qmk .cupR) (qmk (.id [true, false]))
      (M := M)
    rw [qtensor_nil_left, qid_comp, qcomp_id] at h0
    have h1 := qinterchange (qmk .cupL) (qmk (.id [false, true])) (qmk (.id [])) (qmk .cupR)
      (M := M)
    rw [qtensor_nil_right, qcast_eq_self, qcomp_id, qid_comp] at h1
    rw [qmk_tensor, h0, ← h1, qmk_tensor, ← qta1, qtensor_id]; rfl
  rw [← qcomp_assoc, hsl1, qcomp_assoc (qmk .cupL)]
  congr 1; congr 1; simp only [qmk_tensor, ← qta1, qtensor_id]; rfl

/-- Twisted `cupL` identity: `cupL ∘ cross false true lo = cupR ∘ (curlCCW lo ⊗ id[↓])`. -/
private theorem qcupL_cross_ft (lo : Bool) :
    qmk (M := M) .cupL ∘q qmk (.cross false true lo) =
      qmk .cupR ∘q qmk (curlCCW lo ⊗ₜ .id [false]) := by
  have hrot := qmk_sound (M := M) (.iso (.rotCrossLeftFalse true lo))
  have hccw : qmk (M := M) (curlCCW lo) =
      qmk (.cupL ⊗ₜ .id [true]) ∘q qmk (.id [false] ⊗ₜ .cross true true (!lo)) ∘q
        qmk (.capR ⊗ₜ .id [true]) := by
    have hcr : qmk (M := M) (.id [true] ⊗ₜ .cupL) ∘q qmk (.cross true false lo ⊗ₜ .id [true]) =
        qmk (.cupL ⊗ₜ .id [true]) ∘q qmk (.id [false] ⊗ₜ .cross true true (!lo)) :=
      qcupPair_cross_right false true lo
    rw [curlCCW_def, qmk_comp, qmk_comp, ← qcomp_assoc, hcr, qcomp_assoc]
  rw [hrot, qmk_comp, qmk_comp]
  conv_rhs => rw [qmk_tensor, hccw, qtensor_qcomp_id_right, qtensor_qcomp_id_right]
  have hsl1 : qmk (M := M) .cupL ∘q qmk (.id [false, true] ⊗ₜ .cupR) =
      qmk .cupR ∘q (qmk (.cupL ⊗ₜ .id [true]) ⊗q qmk (.id [false])) := by
    have h0 := qinterchange (qmk .cupL) (qmk (.id [false, true])) (qmk (.id [])) (qmk .cupR)
      (M := M)
    rw [qtensor_nil_right, qcast_eq_self, qcomp_id, qid_comp] at h0
    have h1 := qinterchange (qmk (.id [])) (qmk .cupL) (qmk .cupR) (qmk (.id [true, false]))
      (M := M)
    rw [qtensor_nil_left, qid_comp, qcomp_id] at h1
    rw [qmk_tensor, h0, ← h1, qmk_tensor, qta02, qtensor_id]; rfl
  rw [← qcomp_assoc, hsl1, qcomp_assoc (qmk .cupR)]
  congr 1; congr 1; simp only [qmk_tensor, qta1, qta20, qtensor_id]; rfl

private theorem qstrip_cap_left {b c : Bool} (f : TQ M [b, c] [b, c])
    (h : (qmk (.id [!b]) ⊗q f) ∘q qmk (capPairInv b ⊗ₜ .id [c]) =
      qmk (capPairInv b ⊗ₜ .id [c])) : f = qmk (.id [b, c]) := by
  have h1 : qmk (M := M) (cupPair b ⊗ₜ .id [b, c]) ∘q
      (qmk (.id [b]) ⊗q ((qmk (.id [!b]) ⊗q f) ∘q qmk (capPairInv b ⊗ₜ .id [c]))) =
      qmk (cupPair b ⊗ₜ .id [b, c]) ∘q
      (qmk (.id [b]) ⊗q qmk (capPairInv b ⊗ₜ .id [c])) := by rw [h]
  have hsn : qmk (M := M) (cupPair b ⊗ₜ .id [b, c]) ∘q
      (qmk (.id [b]) ⊗q qmk (capPairInv b ⊗ₜ .id [c])) = qmk (.id [b, c]) := by
    have hs := qsnakeR_inv (M := M) b; rw [qmk_tensor, qmk_tensor] at hs
    rw [qmk_tensor, qmk_tensor, show qmk (M := M) (.id [b, c]) =
        qmk (.id [b]) ⊗q qmk (.id [c]) from (qtensor_id [b] [c]).symm,
      ← qta02, ← qta1, qinterchange, qid_comp, hs]
  have hlhs : qmk (M := M) (cupPair b ⊗ₜ .id [b, c]) ∘q
      (qmk (.id [b]) ⊗q ((qmk (.id [!b]) ⊗q f) ∘q qmk (capPairInv b ⊗ₜ .id [c]))) = f := by
    rw [qtensor_qcomp_id_left, ← qcomp_assoc, ← qta1, qtensor_id]
    have hsl := qslide (qmk (cupPair b)) f (M := M); rw [qtensor_nil_left] at hsl
    have hstep : qmk (M := M) (cupPair b ⊗ₜ .id [b, c]) ∘q (qmk (.id ([b] ++ [!b])) ⊗q f) =
        f ∘q qmk (cupPair b ⊗ₜ .id [b, c]) := hsl
    rw [hstep, qcomp_assoc, hsn]; exact qcomp_id f
  rw [hlhs, hsn] at h1; exact h1

private theorem qstrip_cap_right2 {a₁ a₂ y b : Bool} {f g : TQ M [a₁, a₂] [y, !b]}
    (h : (f ⊗q qmk (.id [b])) ∘q (qmk (.id [y]) ⊗q qmk (capPairInv b)) =
      (g ⊗q qmk (.id [b])) ∘q (qmk (.id [y]) ⊗q qmk (capPairInv b))) : f = g := by
  have hred : ∀ (u : TQ M [a₁, a₂] [y, !b]),
      qmk (M := M) (.id [a₁, a₂] ⊗ₜ cupPair b) ∘q
        (((u ⊗q qmk (.id [b])) ∘q (qmk (.id [y]) ⊗q qmk (capPairInv b))) ⊗q qmk (.id [!b])) =
      u := by
    intro u
    have hsn : qmk (M := M) (.id [y, !b] ⊗ₜ cupPair b) ∘q
        ((qmk (.id [y]) ⊗q qmk (capPairInv b)) ⊗q qmk (.id [!b])) = qmk (.id [y, !b]) := by
      have hs := qsnakeL_inv (M := M) b; rw [qmk_tensor, qmk_tensor] at hs
      rw [qmk_tensor, show qmk (M := M) (.id [y, !b]) = qmk (.id [y]) ⊗q qmk (.id [!b]) from
        (qtensor_id [y] [!b]).symm, qta1, qta1, qinterchange, qid_comp, hs]
    rw [qtensor_qcomp_id_right, ← qcomp_assoc, qta2, qtensor_id]
    have hsl := qslide u (qmk (cupPair b)) (M := M); rw [qtensor_nil_right, qcast_eq_self] at hsl
    have hstep : qmk (M := M) (.id [a₁, a₂] ⊗ₜ cupPair b) ∘q (u ⊗q qmk (.id ([b] ++ [!b]))) =
        u ∘q qmk (.id [y, !b] ⊗ₜ cupPair b) := hsl.symm
    rw [hstep, qcomp_assoc, hsn]; exact qcomp_id u
  have h1 := congrArg (fun x =>
    qmk (M := M) (.id [a₁, a₂] ⊗ₜ cupPair b) ∘q (x ⊗q qmk (.id [!b]))) h
  rwa [hred f, hred g] at h1

private theorem qstrip_cap_right3 {a₁ a₂ a₃ y₁ y₂ b : Bool} {f g : TQ M [a₁, a₂, a₃] [y₁, y₂, !b]}
    (h : (f ⊗q qmk (.id [b])) ∘q (qmk (.id [y₁, y₂]) ⊗q qmk (capPairInv b)) =
      (g ⊗q qmk (.id [b])) ∘q (qmk (.id [y₁, y₂]) ⊗q qmk (capPairInv b))) : f = g := by
  have hred : ∀ (u : TQ M [a₁, a₂, a₃] [y₁, y₂, !b]),
      qmk (M := M) (.id [a₁, a₂, a₃] ⊗ₜ cupPair b) ∘q
        (((u ⊗q qmk (.id [b])) ∘q (qmk (.id [y₁, y₂]) ⊗q qmk (capPairInv b))) ⊗q qmk (.id [!b])) =
      u := by
    intro u
    have hsn : qmk (M := M) (.id [y₁, y₂, !b] ⊗ₜ cupPair b) ∘q
        ((qmk (.id [y₁, y₂]) ⊗q qmk (capPairInv b)) ⊗q qmk (.id [!b])) =
        qmk (.id [y₁, y₂, !b]) := by
      have hs := qsnakeL_inv (M := M) b; rw [qmk_tensor, qmk_tensor] at hs
      rw [qmk_tensor, show qmk (M := M) (.id [y₁, y₂, !b]) = qmk (.id [y₁, y₂]) ⊗q qmk (.id [!b])
        from (qtensor_id [y₁, y₂] [!b]).symm, qta2, qta2, qinterchange, qid_comp, hs]
    rw [qtensor_qcomp_id_right, ← qcomp_assoc, qta3, qtensor_id]
    have hsl := qslide u (qmk (cupPair b)) (M := M); rw [qtensor_nil_right, qcast_eq_self] at hsl
    have hstep : qmk (M := M) (.id [a₁, a₂, a₃] ⊗ₜ cupPair b) ∘q (u ⊗q qmk (.id ([b] ++ [!b]))) =
        u ∘q qmk (.id [y₁, y₂, !b] ⊗ₜ cupPair b) := hsl.symm
    rw [hstep, qcomp_assoc, hsn]; exact qcomp_id u
  have h1 := congrArg (fun x => qmk (M := M) (.id [a₁, a₂, a₃] ⊗ₜ cupPair b) ∘q
    (x ⊗q qmk (.id [!b]))) h
  rwa [hred f, hred g] at h1

private theorem qstrip_cup {b : Bool} {l r : List Bool} {f g : TQ M ((!b) :: l) r}
    (h : (qmk (M := M) (cupPair b) ⊗q qmk (.id l)) ∘q (qmk (.id [b]) ⊗q f) =
      (qmk (cupPair b) ⊗q qmk (.id l)) ∘q (qmk (.id [b]) ⊗q g)) : f = g := by
  have hred : ∀ (u : TQ M ((!b) :: l) r),
      (qmk (M := M) (.id [!b]) ⊗q ((qmk (cupPair b) ⊗q qmk (.id l)) ∘q (qmk (.id [b]) ⊗q u))) ∘q
        (qmk (capPairInv b) ⊗q qmk (.id r)) = u := by
    intro u
    rw [qtensor_qcomp_id_left, qcomp_assoc, ← qta1 (qmk (.id [!b])) (qmk (.id [b])) u, qtensor_id]
    have hsl := qslide (qmk (capPairInv b)) u (M := M); rw [qtensor_nil_left] at hsl
    have hstep : (qmk (M := M) (.id ([!b] ++ [b])) ⊗q u) ∘q (qmk (capPairInv b) ⊗q qmk (.id r)) =
        (qmk (capPairInv b) ⊗q qmk (.id ((!b) :: l))) ∘q u := hsl.symm
    have hsn : (qmk (M := M) (.id [!b]) ⊗q (qmk (cupPair b) ⊗q qmk (.id l))) ∘q
        (qmk (capPairInv b) ⊗q qmk (.id ((!b) :: l))) = qmk (.id ((!b) :: l)) := by
      have hs := qsnakeL_inv (M := M) b; rw [qmk_tensor, qmk_tensor] at hs
      have hid : qmk (M := M) (.id ((!b) :: l)) = qmk (.id [!b]) ⊗q qmk (.id l) :=
        (qtensor_id [!b] l).symm
      rw [hid, ← qta1, ← qta20, qinterchange, qid_comp, hs]
    rw [hstep, ← qcomp_assoc, hsn]; exact qid_comp u
  have h1 := congrArg (fun x => (qmk (M := M) (.id [!b]) ⊗q x) ∘q
    (qmk (capPairInv b) ⊗q qmk (.id r))) h
  rwa [hred f, hred g] at h1

private def qcup2 (a b : Bool) : TQ M [] [a, b, !b, !a] :=
  qmk (cupPair a) ∘q (qmk (.id [a]) ⊗q (qmk (cupPair b) ⊗q qmk (.id [!a])))

private theorem qcup2_cross (a b c : Bool) :
    qcup2 (M := M) a b ∘q (qmk (.cross a b c) ⊗q qmk (.id [!b, !a])) =
      qcup2 b a ∘q (qmk (.id [b, a]) ⊗q qmk (.cross (!a) (!b) c)) := by
  dsimp only [qcup2]
  have h1 : (qmk (M := M) (.id [a]) ⊗q (qmk (cupPair b) ⊗q qmk (.id [!a]))) ∘q
      (qmk (.cross a b c) ⊗q qmk (.id [!b, !a])) =
      (qmk (cupPair b) ⊗q qmk (.id [a, !a])) ∘q
      (qmk (.id [b]) ⊗q (qmk (.cross (!b) a (!c)) ⊗q qmk (.id [!a]))) := by
    have hcr := qcupPair_cross_right (M := M) b a c
    have hid1 : qmk (M := M) (.id [!b, !a]) = qmk (.id [!b]) ⊗q qmk (.id [!a]) :=
      (qtensor_id [!b] [!a]).symm
    have hid2 : qmk (M := M) (.id [a, !a]) = qmk (.id [a]) ⊗q qmk (.id [!a]) :=
      (qtensor_id [a] [!a]).symm
    rw [← qta1, hid1, ← qta2, qinterchange, qid_comp, ← qmk_tensor, ← qmk_tensor, hcr,
      qmk_tensor, qmk_tensor, qtensor_qcomp_id_right, qta02, ← hid2, qta1]
  have h2 : qmk (M := M) (cupPair a) ∘q (qmk (cupPair b) ⊗q qmk (.id [a, !a])) =
      qmk (cupPair b) ∘q (qmk (.id [b, !b]) ⊗q qmk (cupPair a)) := by
    have hl := qinterchange (qmk (.id [])) (qmk (cupPair b)) (qmk (cupPair a))
      (qmk (.id [a, !a])) (M := M)
    rw [qtensor_nil_left, qid_comp, qcomp_id] at hl
    have hr := qinterchange (qmk (cupPair b)) (qmk (.id [b, !b])) (qmk (.id []))
      (qmk (cupPair a)) (M := M)
    rw [qtensor_nil_right, qcast_eq_self, qcomp_id, qid_comp] at hr
    exact hl.trans hr.symm
  have h3 : (qmk (M := M) (.id [b, !b]) ⊗q qmk (cupPair a)) ∘q
      (qmk (.id [b]) ⊗q (qmk (.cross (!b) a (!c)) ⊗q qmk (.id [!a]))) =
      (qmk (.id [b]) ⊗q (qmk (cupPair a) ⊗q qmk (.id [!b]))) ∘q
      (qmk (.id [b, a]) ⊗q qmk (.cross (!a) (!b) c)) := by
    have hcr := qcupPair_cross_right (M := M) a (!b) (!c)
    simp only [Bool.not_not] at hcr
    have hid1 : qmk (M := M) (.id [b, !b]) = qmk (.id [b]) ⊗q qmk (.id [!b]) :=
      (qtensor_id [b] [!b]).symm
    have hid2 : qmk (M := M) (.id [b, a]) = qmk (.id [b]) ⊗q qmk (.id [a]) :=
      (qtensor_id [b] [a]).symm
    rw [hid1, qta1, qinterchange, qid_comp, ← qmk_tensor, ← qmk_tensor, hcr,
      qmk_tensor, qmk_tensor, qtensor_qcomp_id_left, ← qta1 (qmk (.id [b])) (qmk (.id [a])),
      ← hid2]
  rw [qcomp_assoc, h1, ← qcomp_assoc, h2, qcomp_assoc, h3, ← qcomp_assoc]

private theorem qstrip_cup2 {a b : Bool} {r : List Bool} {f g : TQ M [!b, !a] r}
    (h : qcup2 (M := M) a b ∘q (qmk (.id [a, b]) ⊗q f) =
      qcup2 a b ∘q (qmk (.id [a, b]) ⊗q g)) : f = g := by
  have hrew : ∀ (u : TQ M [!b, !a] r),
      (qmk (M := M) (cupPair a) ⊗q qmk (.id [])) ∘q
        (qmk (.id [a]) ⊗q ((qmk (cupPair b) ⊗q qmk (.id [!a])) ∘q (qmk (.id [b]) ⊗q u))) =
      qcup2 a b ∘q (qmk (.id [a, b]) ⊗q u) := by
    intro u
    rw [qtensor_nil_right, qcast_eq_self, qtensor_qcomp_id_left, ← qcomp_assoc]
    have hid : qmk (M := M) (.id [a, b]) = qmk (.id [a]) ⊗q qmk (.id [b]) :=
      (qtensor_id [a] [b]).symm
    rw [hid, qta1]; rfl
  have h1 : (qmk (M := M) (cupPair a) ⊗q qmk (.id [])) ∘q
      (qmk (.id [a]) ⊗q ((qmk (cupPair b) ⊗q qmk (.id [!a])) ∘q (qmk (.id [b]) ⊗q f))) =
      (qmk (cupPair a) ⊗q qmk (.id [])) ∘q
      (qmk (.id [a]) ⊗q ((qmk (cupPair b) ⊗q qmk (.id [!a])) ∘q (qmk (.id [b]) ⊗q g))) := by
    rw [hrew f, hrew g, h]
  exact qstrip_cup (qstrip_cup h1)

private theorem qomega2_rot180 {s₁ s₂ lo : Bool}
    (h : qmk (M := M) (omega2Bigon s₁ s₂ lo) = qmk (.id [s₁, s₂])) :
    qmk (M := M) (omega2Bigon (!s₂) (!s₁) (!lo)) = qmk (.id [!s₂, !s₁]) := by
  apply qstrip_cup2 (a := s₁) (b := s₂)
  calc
    qcup2 s₁ s₂ ∘q (qmk (.id [s₁, s₂]) ⊗q qmk (omega2Bigon (!s₂) (!s₁) (!lo)))
      = (qcup2 s₁ s₂ ∘q (qmk (.id [s₁, s₂]) ⊗q qmk (.cross (!s₂) (!s₁) (!lo)))) ∘q
          (qmk (.id [s₁, s₂]) ⊗q qmk (.cross (!s₁) (!s₂) (!!lo))) := by
        rw [omega2Bigon_def, qmk_comp, qtensor_qcomp_id_left, ← qcomp_assoc]
    _ = (qcup2 s₂ s₁ ∘q (qmk (.cross s₂ s₁ (!lo)) ⊗q qmk (.id [!s₁, !s₂]))) ∘q
          (qmk (.id [s₁, s₂]) ⊗q qmk (.cross (!s₁) (!s₂) lo)) := by
        rw [Bool.not_not, ← qcup2_cross s₂ s₁ (!lo)]
    _ = (qcup2 s₂ s₁ ∘q (qmk (.id [s₂, s₁]) ⊗q qmk (.cross (!s₁) (!s₂) lo))) ∘q
          (qmk (.cross s₂ s₁ (!lo)) ⊗q qmk (.id [!s₂, !s₁])) := by
        rw [qcomp_assoc, qslide, ← qcomp_assoc]
    _ = (qcup2 s₁ s₂ ∘q (qmk (.cross s₁ s₂ lo) ⊗q qmk (.id [!s₂, !s₁]))) ∘q
          (qmk (.cross s₂ s₁ (!lo)) ⊗q qmk (.id [!s₂, !s₁])) := by
        rw [← qcup2_cross s₁ s₂ lo]
    _ = qcup2 s₁ s₂ ∘q (qmk (omega2Bigon s₁ s₂ lo) ⊗q qmk (.id [!s₂, !s₁])) := by
        rw [qcomp_assoc, ← qtensor_qcomp_id_right, ← qmk_comp, ← omega2Bigon_def]
    _ = qcup2 s₁ s₂ ∘q (qmk (.id [s₁, s₂]) ⊗q qmk (.id [!s₂, !s₁])) := by rw [h]

private def qcup3 (a b c : Bool) : TQ M [] [a, b, c, !c, !b, !a] :=
  qmk (cupPair a) ∘q (qmk (.id [a]) ⊗q (qcup2 b c ⊗q qmk (.id [!a])))

private theorem qcup3_eq_cup2 (a b c : Bool) :
    qcup3 (M := M) a b c =
      qcup2 a b ∘q (qmk (.id [a, b]) ⊗q (qmk (cupPair c) ⊗q qmk (.id [!b, !a]))) := by
  dsimp only [qcup3, qcup2]
  have hid0 : qmk (M := M) (.id [a, b]) = qmk (.id [a]) ⊗q qmk (.id [b]) :=
    (qtensor_id [a] [b]).symm
  have hid1 : qmk (M := M) (.id [!b, !a]) = qmk (.id [!b]) ⊗q qmk (.id [!a]) :=
    (qtensor_id [!b] [!a]).symm
  rw [qcomp_assoc, hid0, qta1, qtensor_qcomp_id_right, qtensor_qcomp_id_left]
  congr 1; rw [qinterchange, qid_comp, hid1, ← qta02, qinterchange, qid_comp]
  rw [qtensor_qcomp_id_right, qta1, qtensor_qcomp_id_left]

private theorem qcup3_cross_right (a b c lo : Bool) :
    qcup3 (M := M) a b c ∘q (qmk (.id [a] ⊗ₜ .cross b c lo) ⊗q qmk (.id [!c, !b, !a])) =
      qcup3 a c b ∘q (qmk (.id [a, c, b]) ⊗q qmk (.cross (!b) (!c) lo ⊗ₜ .id [!a])) := by
  dsimp only [qcup3]
  rw [qcomp_assoc, qcomp_assoc]; congr 1
  have h1 : qmk (M := M) (.id [!c, !b, !a]) = qmk (.id [!c, !b]) ⊗q qmk (.id [!a]) :=
    (qtensor_id [!c, !b] [!a]).symm
  have h2 : qmk (M := M) (.id [a, c, b]) = qmk (.id [a]) ⊗q qmk (.id [c, b]) :=
    (qtensor_id [a] [c, b]).symm
  rw [qmk_tensor, h1, qta1, ← qta2 (qmk (.cross b c lo)), qinterchange, qid_comp, qinterchange,
    qid_comp, qcup2_cross b c lo, qtensor_qcomp_id_right, qtensor_qcomp_id_left]
  congr 1; rw [qmk_tensor, h2, qta1, qta2]

private theorem qcup3_cross_left (a b c lo : Bool) :
    qcup3 (M := M) a b c ∘q (qmk (.cross a b lo ⊗ₜ .id [c]) ⊗q qmk (.id [!c, !b, !a])) =
      qcup3 b a c ∘q (qmk (.id [b, a, c]) ⊗q qmk (.id [!c] ⊗ₜ .cross (!a) (!b) lo)) := by
  rw [qcup3_eq_cup2 a b c, qcup3_eq_cup2 b a c, qcomp_assoc, qcomp_assoc]
  have h1 : qmk (M := M) (.id [!c, !b, !a]) = qmk (.id [!c]) ⊗q qmk (.id [!b, !a]) :=
    (qtensor_id [!c] [!b, !a]).symm
  have h2 : qmk (M := M) (.id [b, a, c]) = qmk (.id [b, a]) ⊗q qmk (.id [c]) :=
    (qtensor_id [b, a] [c]).symm
  have h3 : qmk (M := M) (.id [c, !c]) = qmk (.id [c]) ⊗q qmk (.id [!c]) :=
    (qtensor_id [c] [!c]).symm
  have hs1 : (qmk (M := M) (.id [a, b]) ⊗q (qmk (cupPair c) ⊗q qmk (.id [!b, !a]))) ∘q
      (qmk (.cross a b lo ⊗ₜ .id [c]) ⊗q qmk (.id [!c, !b, !a])) =
      (qmk (.cross a b lo) ⊗q qmk (.id [!b, !a])) ∘q
      (qmk (.id [b, a]) ⊗q (qmk (cupPair c) ⊗q qmk (.id [!b, !a]))) := by
    rw [qmk_tensor, h1, qta2, ← qta1 (qmk (.id [c])), ← h3, qinterchange, qid_comp]
    have hid4 : qmk (M := M) (.id ([c, !c] ++ [!b, !a])) =
        qmk (.id [c, !c]) ⊗q qmk (.id [!b, !a]) := (qtensor_id [c, !c] [!b, !a]).symm
    have h5 : (qmk (M := M) (cupPair c) ⊗q qmk (.id [!b, !a])) ∘q
        (qmk (.id [c, !c]) ⊗q qmk (.id [!b, !a])) = qmk (cupPair c) ⊗q qmk (.id [!b, !a]) := by
      rw [← hid4]; exact qcomp_id _
    have h6 : (qmk (M := M) (.cross a b lo) ⊗q qmk (.id [!b, !a])) ∘q
        (qmk (.id [b, a]) ⊗q (qmk (cupPair c) ⊗q qmk (.id [!b, !a]))) =
        qmk (.cross a b lo) ⊗q (qmk (cupPair c) ⊗q qmk (.id [!b, !a])) := by
      rw [qinterchange, qcomp_id, qid_comp]
    rw [h5, h6]
  have hs2 : (qmk (M := M) (.id [b, a]) ⊗q (qmk (cupPair c) ⊗q qmk (.id [!a, !b]))) ∘q
      (qmk (.id [b, a, c]) ⊗q qmk (.id [!c] ⊗ₜ .cross (!a) (!b) lo)) =
      (qmk (.id [b, a]) ⊗q qmk (.cross (!a) (!b) lo)) ∘q
      (qmk (.id [b, a]) ⊗q (qmk (cupPair c) ⊗q qmk (.id [!b, !a]))) := by
    rw [h2, qmk_tensor, qta2, ← qta1 (qmk (.id [c])), ← h3, ← qtensor_qcomp_id_left,
      ← qtensor_qcomp_id_left]
    have h4 : (qmk (M := M) (cupPair c) ⊗q qmk (.id [!a, !b])) ∘q
        (qmk (.id [c, !c]) ⊗q qmk (.cross (!a) (!b) lo)) =
        (qmk (.id []) ⊗q qmk (.cross (!a) (!b) lo)) ∘q
          (qmk (cupPair c) ⊗q qmk (.id [!b, !a])) := qslide _ _
    rw [qtensor_nil_left] at h4; exact congrArg (qmk (.id [b, a]) ⊗q ·) h4
  rw [hs1, ← qcomp_assoc, qcup2_cross a b lo, qcomp_assoc, ← hs2]

private theorem qstrip_cup3 {a b c : Bool} {r : List Bool} {f g : TQ M [!c, !b, !a] r}
    (h : qcup3 (M := M) a b c ∘q (qmk (.id [a, b, c]) ⊗q f) =
      qcup3 a b c ∘q (qmk (.id [a, b, c]) ⊗q g)) : f = g := by
  have hrew : ∀ (u : TQ M [!c, !b, !a] r),
      qcup2 (M := M) a b ∘q (qmk (.id [a, b]) ⊗q
        ((qmk (cupPair c) ⊗q qmk (.id [!b, !a])) ∘q (qmk (.id [c]) ⊗q u))) =
      qcup3 a b c ∘q (qmk (.id [a, b, c]) ⊗q u) := by
    intro u
    rw [qcup3_eq_cup2, qcomp_assoc, qtensor_qcomp_id_left]
    have hid : qmk (M := M) (.id [a, b, c]) = qmk (.id [a, b]) ⊗q qmk (.id [c]) :=
      (qtensor_id [a, b] [c]).symm
    rw [hid, qta2]
  have h1 : qcup2 (M := M) a b ∘q (qmk (.id [a, b]) ⊗q
      ((qmk (cupPair c) ⊗q qmk (.id [!b, !a])) ∘q (qmk (.id [c]) ⊗q f))) =
      qcup2 a b ∘q (qmk (.id [a, b]) ⊗q
      ((qmk (cupPair c) ⊗q qmk (.id [!b, !a])) ∘q (qmk (.id [c]) ⊗q g))) := by
    rw [hrew f, hrew g, h]
  exact qstrip_cup (qstrip_cup2 h1)

end QuotientAlgebra

section PolyakDerivations

private theorem qcurlCCW_cancel (lo : Bool) :
    qmk (M := PolyakGeneratorStep) (curlCCW lo) = qmk (.id [true]) := by
  cases lo
  · exact qmk_sound (.gen .omega1a)
  · exact qmk_sound (.gen .omega1b)

private theorem qcross_tf_capR_cancel (lo : Bool) :
    qmk (M := PolyakGeneratorStep) (.cross true false lo) ∘q qmk .capR = qmk .capL := by
  rw [qcross_tf_capR, qmk_tensor, qcurlCCW_cancel lo, qtensor_id]; exact qid_comp _

private theorem qcupL_cross_ft_cancel (lo : Bool) :
    qmk (M := PolyakGeneratorStep) .cupL ∘q qmk (.cross false true lo) = qmk .cupR := by
  rw [qcupL_cross_ft, qmk_tensor, qcurlCCW_cancel lo, qtensor_id]; exact qcomp_id _

private theorem qomega2_tt_true :
    qmk (M := PolyakGeneratorStep) (omega2Bigon true true true) = qmk (.id [true, true]) :=
  qmk_sound (.gen .omega2a)

private theorem qomega3_tft_true :
    qmk (M := PolyakGeneratorStep) (omega3LHS true false true true) =
      qmk (omega3RHS true false true true) :=
  qmk_sound (.gen .omega3a)

private theorem omega2_tf (s₁ s₂ : Bool) :
    .cross s₁ s₂ true ∘ₜ .cross s₂ s₁ false = omega2Bigon s₁ s₂ true :=
  (omega2Bigon_def s₁ s₂ true).symm

private theorem omega2_ft (s₁ s₂ : Bool) :
    .cross s₁ s₂ false ∘ₜ .cross s₂ s₁ true = omega2Bigon s₁ s₂ false :=
  (omega2Bigon_def s₁ s₂ false).symm

private theorem qomega2_ft_true :
    qmk (M := PolyakGeneratorStep) (omega2Bigon false true true) = qmk (.id [false, true]) := by
  have h3 : qmk (M := PolyakGeneratorStep) (omega3LHS true false true true) ∘q
      qmk (.id [true] ⊗ₜ .capR) =
      qmk (omega3RHS true false true true) ∘q qmk (.id [true] ⊗ₜ .capR) := by
    rw [qomega3_tft_true]
  have hcapR : qmk (M := PolyakGeneratorStep) (.cross false true true ⊗ₜ .id [true]) ∘q
      qmk (.id [true] ⊗ₜ .capR) =
      qmk (.id [false] ⊗ₜ .cross true true false) ∘q qmk (.capR ⊗ₜ .id [true]) :=
    qcapPairInv_cross_left true true true
  have hcapL : qmk (M := PolyakGeneratorStep) (.cross true true true ⊗ₜ .id [false]) ∘q
      qmk (.id [true] ⊗ₜ .capL) =
      qmk (.id [true] ⊗ₜ .cross true false false) ∘q qmk (.capL ⊗ₜ .id [true]) :=
    qcapPairInv_cross_left false true true
  have hbig : qmk (M := PolyakGeneratorStep) (.id [false] ⊗ₜ .cross true true true) ∘q
      qmk (.id [false] ⊗ₜ .cross true true false) = qmk (.id [false, true, true]) := by
    rw [← qtensor_comp_id_left, omega2_tf, qmk_tensor, qomega2_tt_true, qtensor_id]; rfl
  have hlhs : qmk (M := PolyakGeneratorStep) (omega3LHS true false true true) ∘q
      qmk (.id [true] ⊗ₜ .capR) = qmk (.capL ⊗ₜ .id [true]) := by
    rw [omega3LHS_def, qmk_comp, qmk_comp, qcomp_assoc, qcomp_assoc, hcapR,
      ← qcomp_assoc (qmk (.id [false] ⊗ₜ .cross true true true)), hbig]
    have hid : qmk (M := PolyakGeneratorStep) (.id [false, true, true]) ∘q
        qmk (.capR ⊗ₜ .id [true]) = qmk (.capR ⊗ₜ .id [true]) := qid_comp _
    rw [hid, qmk_tensor, qmk_tensor, ← qtensor_qcomp_id_right, qcross_tf_capR_cancel true]; rfl
  have hrhs : qmk (M := PolyakGeneratorStep) (omega3RHS true false true true) ∘q
      qmk (.id [true] ⊗ₜ .capR) =
      (qmk (.id [true]) ⊗q qmk (omega2Bigon false true true)) ∘q qmk (.capL ⊗ₜ .id [true]) := by
    have hc : qmk (M := PolyakGeneratorStep) (.id [true] ⊗ₜ .cross true false true) ∘q
        qmk (.id [true] ⊗ₜ .capR) = qmk (.id [true] ⊗ₜ .capL) := by
      rw [qmk_tensor, qmk_tensor, ← qtensor_qcomp_id_left, qcross_tf_capR_cancel true]; rfl
    rw [omega3RHS_def, qmk_comp, qmk_comp, qcomp_assoc, qcomp_assoc, hc, hcapL,
      ← qcomp_assoc, ← qtensor_comp_id_left, omega2_tf]; rfl
  rw [hlhs, hrhs] at h3
  exact qstrip_cap_left (b := false) (c := true) (qmk (omega2Bigon false true true)) h3.symm

private theorem qomega2_ft_false :
    qmk (M := PolyakGeneratorStep) (omega2Bigon false true false) = qmk (.id [false, true]) :=
  qomega2_rot180 qomega2_ft_true

private theorem qcurlCW_cancel_true :
    qmk (M := PolyakGeneratorStep) (curlCW true) = qmk (.id [true]) := by
  have hbig : qmk (M := PolyakGeneratorStep) (.id [true] ⊗ₜ .cross false true true) ∘q
      qmk (.id [true] ⊗ₜ .cross true false false) = qmk (.id [true, false, true]) := by
    rw [← qtensor_comp_id_left, omega2_tf, qmk_tensor, qomega2_ft_true, qtensor_id]; rfl
  have hcap : qmk (M := PolyakGeneratorStep) (.id [true] ⊗ₜ .capL) =
      qmk (.id [true] ⊗ₜ .cross true false false) ∘q qmk (.id [true] ⊗ₜ .capR) := by
    rw [qmk_tensor, ← qcross_tf_capR_cancel false, qtensor_qcomp_id_left]; rfl
  rw [curlCW_def, qmk_comp, qmk_comp, hcap,
    ← qcomp_assoc (qmk (.id [true] ⊗ₜ .cross false true true)), hbig]
  have hid : qmk (M := PolyakGeneratorStep) (.id [true, false, true]) ∘q
      qmk (.id [true] ⊗ₜ .capR) = qmk (.id [true] ⊗ₜ .capR) := qid_comp _
  rw [hid]; exact qsnakeR_inv true

private theorem qcurlCW_cancel_false :
    qmk (M := PolyakGeneratorStep) (curlCW false) = qmk (.id [true]) := by
  apply qstrip_cup (b := false) (l := [])
  rw [qtensor_nil_right, qcast_eq_self]
  have h := (qcupR_cross_tf (M := PolyakGeneratorStep) false).symm
  rw [qmk_tensor] at h; dsimp only [cupPair]
  have hid2 : qmk (M := PolyakGeneratorStep) (.id [false]) ⊗q qmk (.id [true]) =
      qmk (.id [false, true]) := qtensor_id [false] [true]
  rw [h, ← qcupL_cross_ft_cancel true, qcomp_assoc, ← qmk_comp,
    omega2_tf, qomega2_ft_true, hid2]

private theorem qcurlCW_cancel (lo : Bool) :
    qmk (M := PolyakGeneratorStep) (curlCW lo) = qmk (.id [true]) := by
  cases lo
  · exact qcurlCW_cancel_false
  · exact qcurlCW_cancel_true

private theorem qcupR_cross_tf_cancel (lo : Bool) :
    qmk (M := PolyakGeneratorStep) .cupR ∘q qmk (.cross true false lo) = qmk .cupL := by
  rw [qcupR_cross_tf, qmk_tensor, qcurlCW_cancel lo, qtensor_id]; exact qcomp_id _

private theorem qomega2_tt_false :
    qmk (M := PolyakGeneratorStep) (omega2Bigon true true false) = qmk (.id [true, true]) := by
  have h3 : qmk (M := PolyakGeneratorStep) (.id [true] ⊗ₜ .cupL) ∘q
      qmk (omega3LHS true false true true) =
      qmk (.id [true] ⊗ₜ .cupL) ∘q qmk (omega3RHS true false true true) := by
    rw [qomega3_tft_true]
  have hcupL : qmk (M := PolyakGeneratorStep) (.id [true] ⊗ₜ .cupL) ∘q
      qmk (.cross true false true ⊗ₜ .id [true]) =
      qmk (.cupL ⊗ₜ .id [true]) ∘q qmk (.id [false] ⊗ₜ .cross true true false) :=
    qcupPair_cross_right false true true
  have hcupR : qmk (M := PolyakGeneratorStep) (.id [true] ⊗ₜ .cupR) ∘q
      qmk (.cross true true true ⊗ₜ .id [false]) =
      qmk (.cupR ⊗ₜ .id [true]) ∘q qmk (.id [true] ⊗ₜ .cross false true false) :=
    qcupPair_cross_right true true true
  have hlhs : qmk (M := PolyakGeneratorStep) (.id [true] ⊗ₜ .cupL) ∘q
      qmk (omega3LHS true false true true) =
      qmk (.cupL ⊗ₜ .id [true]) ∘q (qmk (.id [false]) ⊗q qmk (omega2Bigon true true false)) ∘q
        qmk (.cross false true true ⊗ₜ .id [true]) := by
    rw [omega3LHS_def, qmk_comp, qmk_comp, ← qcomp_assoc, hcupL, qcomp_assoc,
      ← qcomp_assoc (qmk (.id [false] ⊗ₜ .cross true true false)), ← qtensor_comp_id_left,
      omega2_ft]; rfl
  have hrhs : qmk (M := PolyakGeneratorStep) (.id [true] ⊗ₜ .cupL) ∘q
      qmk (omega3RHS true false true true) = qmk (.cupR ⊗ₜ .id [true]) := by
    have hc : qmk (M := PolyakGeneratorStep) (.id [true] ⊗ₜ .cupL) ∘q
        qmk (.id [true] ⊗ₜ .cross false true true) = qmk (.id [true] ⊗ₜ .cupR) := by
      rw [qmk_tensor, qmk_tensor, ← qtensor_qcomp_id_left, qcupL_cross_ft_cancel true]; rfl
    have hbig : qmk (M := PolyakGeneratorStep) (.id [true] ⊗ₜ .cross false true false) ∘q
        qmk (.id [true] ⊗ₜ .cross true false true) = qmk (.id [true, false, true]) := by
      rw [← qtensor_comp_id_left, omega2_ft, qmk_tensor, qomega2_ft_false, qtensor_id]; rfl
    rw [omega3RHS_def, qmk_comp, qmk_comp, ← qcomp_assoc, hc, ← qcomp_assoc, hcupR, qcomp_assoc,
      hbig]; exact qcomp_id _
  rw [hlhs, hrhs] at h3
  have h4 : (qmk (M := PolyakGeneratorStep) (.cupL ⊗ₜ .id [true]) ∘q
      (qmk (.id [false]) ⊗q qmk (omega2Bigon true true false)) ∘q
      qmk (.cross false true true ⊗ₜ .id [true])) ∘q
      qmk (.cross true false false ⊗ₜ .id [true]) =
      qmk (.cupR ⊗ₜ .id [true]) ∘q qmk (.cross true false false ⊗ₜ .id [true]) := by rw [h3]
  have hbig2 : qmk (M := PolyakGeneratorStep) (.cross false true true ⊗ₜ .id [true]) ∘q
      qmk (.cross true false false ⊗ₜ .id [true]) = qmk (.id [false, true, true]) := by
    rw [← qtensor_comp_id_right, omega2_tf, qmk_tensor, qomega2_ft_true, qtensor_id]; rfl
  rw [qcomp_assoc, qcomp_assoc, hbig2] at h4
  have hid : (qmk (M := PolyakGeneratorStep) (.id [false]) ⊗q qmk (omega2Bigon true true false)) ∘q
      qmk (.id [false, true, true]) =
      qmk (.id [false]) ⊗q qmk (omega2Bigon true true false) := qcomp_id _
  have hcr : qmk (M := PolyakGeneratorStep) (.cupR ⊗ₜ .id [true]) ∘q
      qmk (.cross true false false ⊗ₜ .id [true]) = qmk (.cupL ⊗ₜ .id [true]) := by
    rw [qmk_tensor, qmk_tensor, ← qtensor_qcomp_id_right, qcupR_cross_tf_cancel false]; rfl
  rw [hid, hcr] at h4
  apply qstrip_cup (b := false) (l := [true]); dsimp only [cupPair]
  have hid2 : qmk (M := PolyakGeneratorStep) (.id [false]) ⊗q qmk (.id [true, true]) =
      qmk (.id [false, true, true]) := qtensor_id [false] [true, true]
  rw [← qmk_tensor, h4, hid2]; exact (qcomp_id _).symm

private theorem qomega2_tf_true :
    qmk (M := PolyakGeneratorStep) (omega2Bigon true false true) = qmk (.id [true, false]) := by
  have hcap : qmk (M := PolyakGeneratorStep) (.cross false true true) ∘q qmk .capL = qmk .capR := by
    rw [← qcross_tf_capR_cancel false, ← qcomp_assoc, ← qmk_comp,
      omega2_tf, qomega2_ft_true]; exact qid_comp _
  have h3 : qmk (M := PolyakGeneratorStep) (omega3LHS true false true true) ∘q
      qmk (.capL ⊗ₜ .id [true]) =
      qmk (omega3RHS true false true true) ∘q qmk (.capL ⊗ₜ .id [true]) := by
    rw [qomega3_tft_true]
  have hcapL : qmk (M := PolyakGeneratorStep) (.id [true] ⊗ₜ .cross true false true) ∘q
      qmk (.capL ⊗ₜ .id [true]) =
      qmk (.cross true true false ⊗ₜ .id [false]) ∘q qmk (.id [true] ⊗ₜ .capL) :=
    qcapPairInv_cross_right false true true
  have hcapR : qmk (M := PolyakGeneratorStep) (.id [false] ⊗ₜ .cross true true true) ∘q
      qmk (.capR ⊗ₜ .id [true]) =
      qmk (.cross false true false ⊗ₜ .id [true]) ∘q qmk (.id [true] ⊗ₜ .capR) :=
    qcapPairInv_cross_right true true true
  have hlhs : qmk (M := PolyakGeneratorStep) (omega3LHS true false true true) ∘q
      qmk (.capL ⊗ₜ .id [true]) =
      (qmk (omega2Bigon true false true) ⊗q qmk (.id [true])) ∘q
        (qmk (.id [true]) ⊗q qmk .capR) := by
    have hc : qmk (M := PolyakGeneratorStep) (.cross false true true ⊗ₜ .id [true]) ∘q
        qmk (.capL ⊗ₜ .id [true]) = qmk (.capR ⊗ₜ .id [true]) := by
      rw [qmk_tensor, qmk_tensor, ← qtensor_qcomp_id_right, hcap]; rfl
    rw [omega3LHS_def, qmk_comp, qmk_comp, qcomp_assoc, qcomp_assoc, hc, hcapR, ← qcomp_assoc,
      ← qtensor_comp_id_right, omega2_tf]; rfl
  have hrhs : qmk (M := PolyakGeneratorStep) (omega3RHS true false true true) ∘q
      qmk (.capL ⊗ₜ .id [true]) =
      (qmk (.id [true, false]) ⊗q qmk (.id [true])) ∘q (qmk (.id [true]) ⊗q qmk .capR) := by
    have hbig : qmk (M := PolyakGeneratorStep) (.cross true true true ⊗ₜ .id [false]) ∘q
        qmk (.cross true true false ⊗ₜ .id [false]) = qmk (.id [true, true, false]) := by
      rw [← qtensor_comp_id_right, omega2_tf, qmk_tensor, qomega2_tt_true, qtensor_id]; rfl
    rw [omega3RHS_def, qmk_comp, qmk_comp, qcomp_assoc, qcomp_assoc, hcapL,
      ← qcomp_assoc (qmk (.cross true true true ⊗ₜ .id [false])), hbig]
    have hid : qmk (M := PolyakGeneratorStep) (.id [true, true, false]) ∘q
        qmk (.id [true] ⊗ₜ .capL) = qmk (.id [true] ⊗ₜ .capL) := qid_comp _
    rw [hid, qmk_tensor, qmk_tensor, ← qtensor_qcomp_id_left, hcap, qtensor_id]
    exact (qid_comp _).symm
  rw [hlhs, hrhs] at h3
  exact qstrip_cap_right2 (a₁ := true) (a₂ := false) (y := true) (b := true) h3

private theorem qomega2_all (s₁ s₂ lo : Bool) :
    qmk (M := PolyakGeneratorStep) (omega2Bigon s₁ s₂ lo) = qmk (.id [s₁, s₂]) := by
  cases s₁ <;> cases s₂ <;> cases lo
  · exact qomega2_rot180 qomega2_tt_true
  · exact qomega2_rot180 qomega2_tt_false
  · exact qomega2_ft_false
  · exact qomega2_ft_true
  · exact qomega2_rot180 qomega2_tf_true
  · exact qomega2_tf_true
  · exact qomega2_tt_false
  · exact qomega2_tt_true

private theorem qomega3_inv {s₁ s₂ s₃ lo : Bool}
    (h : qmk (M := PolyakGeneratorStep) (omega3LHS s₁ s₂ s₃ lo) =
      qmk (omega3RHS s₁ s₂ s₃ lo)) :
    qmk (M := PolyakGeneratorStep) (omega3LHS s₃ s₂ s₁ (!lo)) =
      qmk (omega3RHS s₃ s₂ s₁ (!lo)) := by
  have hbigL (a b c d : Bool) :
      qmk (M := PolyakGeneratorStep) (.cross a b d ⊗ₜ .id [c]) ∘q
        qmk (.cross b a (!d) ⊗ₜ .id [c]) = qmk (.id [a, b, c]) := by
    rw [← qtensor_comp_id_right, ← omega2Bigon_def, qmk_tensor, qomega2_all, qtensor_id]; rfl
  have hbigR (a b c d : Bool) :
      qmk (M := PolyakGeneratorStep) (.id [a] ⊗ₜ .cross b c d) ∘q
        qmk (.id [a] ⊗ₜ .cross c b (!d)) = qmk (.id [a, b, c]) := by
    rw [← qtensor_comp_id_left, ← omega2Bigon_def, qmk_tensor, qomega2_all, qtensor_id]; rfl
  have hid3 {x y z : Bool} {r : List Bool} (f : TQ PolyakGeneratorStep [x, y, z] r) :
      qmk (M := PolyakGeneratorStep) (.id [x, y, z]) ∘q f = f := qid_comp f
  have hinvL : qmk (M := PolyakGeneratorStep) (omega3LHS s₁ s₂ s₃ lo) ∘q
      qmk (omega3LHS s₃ s₂ s₁ (!lo)) = qmk (.id [s₁, s₂, s₃]) := by
    rw [omega3LHS_def, omega3LHS_def, qmk_comp, qmk_comp, qmk_comp, qmk_comp, qcomp_assoc,
      qcomp_assoc, ← qcomp_assoc (qmk (.cross s₂ s₃ lo ⊗ₜ .id [s₁])), hbigL, hid3,
      ← qcomp_assoc (qmk (.id [s₂] ⊗ₜ .cross s₁ s₃ lo)), hbigR, hid3, hbigL]
  have hinvR : qmk (M := PolyakGeneratorStep) (omega3RHS s₃ s₂ s₁ (!lo)) ∘q
      qmk (omega3RHS s₁ s₂ s₃ lo) = qmk (.id [s₃, s₂, s₁]) := by
    have h1 := hbigR s₁ s₃ s₂ (!lo); rw [Bool.not_not] at h1
    have h2 := hbigL s₃ s₁ s₂ (!lo); rw [Bool.not_not] at h2
    have h3 := hbigR s₃ s₂ s₁ (!lo); rw [Bool.not_not] at h3
    rw [omega3RHS_def, omega3RHS_def, qmk_comp, qmk_comp, qmk_comp, qmk_comp, qcomp_assoc,
      qcomp_assoc, ← qcomp_assoc (qmk (.id [s₁] ⊗ₜ .cross s₃ s₂ (!lo))), h1, hid3,
      ← qcomp_assoc (qmk (.cross s₃ s₁ (!lo) ⊗ₜ .id [s₂])), h2, hid3, h3]
  calc
    qmk (M := PolyakGeneratorStep) (omega3LHS s₃ s₂ s₁ (!lo))
      = qmk (.id [s₃, s₂, s₁]) ∘q qmk (omega3LHS s₃ s₂ s₁ (!lo)) := (qid_comp _).symm
    _ = qmk (omega3RHS s₃ s₂ s₁ (!lo)) ∘q
          (qmk (omega3RHS s₁ s₂ s₃ lo) ∘q qmk (omega3LHS s₃ s₂ s₁ (!lo))) := by
        rw [← hinvR, qcomp_assoc]
    _ = qmk (omega3RHS s₃ s₂ s₁ (!lo)) ∘q qmk (.id [s₁, s₂, s₃]) := by rw [← h, hinvL]
    _ = qmk (omega3RHS s₃ s₂ s₁ (!lo)) := qcomp_id _

private theorem qomega3_bend_right {a b c lo : Bool}
    (h : qmk (M := PolyakGeneratorStep) (omega3LHS a b c lo) = qmk (omega3RHS a b c lo)) :
    qmk (M := PolyakGeneratorStep) (omega3LHS (!c) b a (!lo)) =
      qmk (omega3RHS (!c) b a (!lo)) := by
  have h1 : qmk (M := PolyakGeneratorStep) (.id [b] ⊗ₜ .cross a c lo) ∘q
      qmk (.cross b c lo ⊗ₜ .id [a]) ∘q qmk (.id [c] ⊗ₜ .cross b a (!lo)) =
      qmk (.cross b a (!lo) ⊗ₜ .id [c]) ∘q qmk (.id [a] ⊗ₜ .cross b c lo) ∘q
      qmk (.cross a c lo ⊗ₜ .id [b]) := by
    have hmul : qmk (M := PolyakGeneratorStep) (.cross b a (!lo) ⊗ₜ .id [c]) ∘q
        (qmk (omega3LHS a b c lo) ∘q qmk (.id [c] ⊗ₜ .cross b a (!lo))) =
        qmk (.cross b a (!lo) ⊗ₜ .id [c]) ∘q
        (qmk (omega3RHS a b c lo) ∘q qmk (.id [c] ⊗ₜ .cross b a (!lo))) := by rw [h]
    have hL : qmk (M := PolyakGeneratorStep) (.cross b a (!lo) ⊗ₜ .id [c]) ∘q
        qmk (.cross a b lo ⊗ₜ .id [c]) = qmk (.id [b, a, c]) := by
      rw [← qtensor_comp_id_right, show .cross b a (!lo) ∘ₜ .cross a b lo =
        omega2Bigon b a (!lo) by rw [omega2Bigon_def, Bool.not_not], qmk_tensor, qomega2_all,
        qtensor_id]; rfl
    have hR : qmk (M := PolyakGeneratorStep) (.id [c] ⊗ₜ .cross a b lo) ∘q
        qmk (.id [c] ⊗ₜ .cross b a (!lo)) = qmk (.id [c, a, b]) := by
      rw [← qtensor_comp_id_left, ← omega2Bigon_def, qmk_tensor, qomega2_all, qtensor_id]; rfl
    have hLHS : qmk (M := PolyakGeneratorStep) (.cross b a (!lo) ⊗ₜ .id [c]) ∘q
        (qmk (omega3LHS a b c lo) ∘q qmk (.id [c] ⊗ₜ .cross b a (!lo))) =
        qmk (.id [b] ⊗ₜ .cross a c lo) ∘q qmk (.cross b c lo ⊗ₜ .id [a]) ∘q
          qmk (.id [c] ⊗ₜ .cross b a (!lo)) := by
      rw [omega3LHS_def, qmk_comp, qmk_comp, qcomp_assoc, qcomp_assoc, ← qcomp_assoc, hL]
      exact qid_comp _
    have hRHS : qmk (M := PolyakGeneratorStep) (.cross b a (!lo) ⊗ₜ .id [c]) ∘q
        (qmk (omega3RHS a b c lo) ∘q qmk (.id [c] ⊗ₜ .cross b a (!lo))) =
        qmk (.cross b a (!lo) ⊗ₜ .id [c]) ∘q qmk (.id [a] ⊗ₜ .cross b c lo) ∘q
          qmk (.cross a c lo ⊗ₜ .id [b]) := by
      rw [omega3RHS_def, qmk_comp, qmk_comp, qcomp_assoc, qcomp_assoc, hR]
      have hidR : qmk (M := PolyakGeneratorStep) (.cross a c lo ⊗ₜ .id [b]) ∘q
          qmk (.id [c, a, b]) = qmk (.cross a c lo ⊗ₜ .id [b]) := qcomp_id _
      rw [hidR]
    rwa [hLHS, hRHS] at hmul
  have h2 : (qmk (M := PolyakGeneratorStep) (.id [!c]) ⊗q
        (qmk (.id [b] ⊗ₜ .cross a c lo) ∘q qmk (.cross b c lo ⊗ₜ .id [a]) ∘q
          qmk (.id [c] ⊗ₜ .cross b a (!lo)))) ∘q qmk (capPairInv c ⊗ₜ .id [a, b]) =
      (qmk (.id [!c]) ⊗q
        (qmk (.cross b a (!lo) ⊗ₜ .id [c]) ∘q qmk (.id [a] ⊗ₜ .cross b c lo) ∘q
          qmk (.cross a c lo ⊗ₜ .id [b]))) ∘q qmk (capPairInv c ⊗ₜ .id [a, b]) := by rw [h1]
  have hpush (s t : Bool) :
      (qmk (M := PolyakGeneratorStep) (.id [!c]) ⊗q qmk (.cross s c lo ⊗ₜ .id [t])) ∘q
      qmk (capPairInv c ⊗ₜ .id [s, t]) =
      qmk ((.cross (!c) s (!lo) ⊗ₜ .id [c]) ⊗ₜ .id [t]) ∘q
        qmk ((.id [s] ⊗ₜ capPairInv c) ⊗ₜ .id [t]) := by
    have hp := qcapPairInv_cross_right (M := PolyakGeneratorStep) c s lo
    have hid : qmk (M := PolyakGeneratorStep) (.id [s, t]) = qmk (.id [s]) ⊗q qmk (.id [t]) :=
      (qtensor_id [s] [t]).symm
    rw [qmk_tensor, ← qta1, qmk_tensor, hid, ← qta20, qinterchange, qid_comp, ← qmk_tensor,
      ← qmk_tensor, hp, qtensor_qcomp_id_right]; rfl
  have hpush2 (s t : Bool) :
      (qmk (M := PolyakGeneratorStep) (.id [s, !c]) ⊗q qmk (.cross t c lo)) ∘q
      (qmk (.id [s]) ⊗q qmk (capPairInv c ⊗ₜ .id [t])) =
      qmk (.id [s] ⊗ₜ (.cross (!c) t (!lo) ⊗ₜ .id [c])) ∘q
        (qmk (.id [s, t]) ⊗q qmk (capPairInv c)) := by
    have hp := qcapPairInv_cross_right (M := PolyakGeneratorStep) c t lo
    have hid1 : qmk (M := PolyakGeneratorStep) (.id [s, !c]) = qmk (.id [s]) ⊗q qmk (.id [!c]) :=
      (qtensor_id [s] [!c]).symm
    have hid2 : qmk (M := PolyakGeneratorStep) (.id [s, t]) = qmk (.id [s]) ⊗q qmk (.id [t]) :=
      (qtensor_id [s] [t]).symm
    rw [hid1, qta1, qinterchange, qid_comp, ← qmk_tensor, hp, qtensor_qcomp_id_left, hid2, qta1]
    rfl
  have hlhs : (qmk (M := PolyakGeneratorStep) (.id [!c]) ⊗q
        (qmk (.id [b] ⊗ₜ .cross a c lo) ∘q qmk (.cross b c lo ⊗ₜ .id [a]) ∘q
          qmk (.id [c] ⊗ₜ .cross b a (!lo)))) ∘q qmk (capPairInv c ⊗ₜ .id [a, b]) =
      (qmk (omega3LHS (!c) b a (!lo)) ⊗q qmk (.id [c])) ∘q
        (qmk (.id [a, b]) ⊗q qmk (capPairInv c)) := by
    rw [qtensor_qcomp_id_left, qtensor_qcomp_id_left, qcomp_assoc, qcomp_assoc]
    have hs1 : (qmk (M := PolyakGeneratorStep) (.id [!c]) ⊗q qmk (.id [c] ⊗ₜ .cross b a (!lo))) ∘q
        qmk (capPairInv c ⊗ₜ .id [a, b]) =
        qmk (capPairInv c ⊗ₜ .id [b, a]) ∘q qmk (.cross b a (!lo)) := by
      have hid : qmk (M := PolyakGeneratorStep) (.id [!c, c]) = qmk (.id [!c]) ⊗q qmk (.id [c]) :=
        (qtensor_id [!c] [c]).symm
      rw [qmk_tensor, ← qta1, ← hid]
      have h0 := qslide (qmk (capPairInv c)) (qmk (.cross b a (!lo))) (M := PolyakGeneratorStep)
      rw [qtensor_nil_left] at h0; exact h0.symm
    rw [hs1, ← qcomp_assoc (qmk (.id [!c]) ⊗q qmk (.cross b c lo ⊗ₜ .id [a])), hpush b a]
    have hsw : (qmk (M := PolyakGeneratorStep) (.id [!c]) ⊗q qmk (.id [b] ⊗ₜ .cross a c lo)) ∘q
        qmk ((.cross (!c) b (!lo) ⊗ₜ .id [c]) ⊗ₜ .id [a]) =
        qmk ((.cross (!c) b (!lo) ⊗ₜ .id [a]) ⊗ₜ .id [c]) ∘q
          (qmk (.id [b, !c]) ⊗q qmk (.cross a c lo)) := by
      have hid1 : qmk (M := PolyakGeneratorStep) (.id [!c, b]) = qmk (.id [!c]) ⊗q qmk (.id [b]) :=
        (qtensor_id [!c] [b]).symm
      have hid2 : qmk (M := PolyakGeneratorStep) (.id [a, c]) = qmk (.id [a]) ⊗q qmk (.id [c]) :=
        (qtensor_id [a] [c]).symm
      have hid3 : qmk (M := PolyakGeneratorStep) (.id [c, a]) = qmk (.id [c]) ⊗q qmk (.id [a]) :=
        (qtensor_id [c] [a]).symm
      rw [qmk_tensor, ← qta1, ← hid1, qmk_tensor, qmk_tensor, qta2, ← hid3]
      have h0 := qslide (qmk (.cross (!c) b (!lo))) (qmk (.cross a c lo)) (M := PolyakGeneratorStep)
      rw [← h0, qmk_tensor, qmk_tensor, qta2, hid2]
    rw [← qcomp_assoc (qmk (.id [!c]) ⊗q qmk (.id [b] ⊗ₜ .cross a c lo)),
      ← qcomp_assoc (qmk (.id [!c]) ⊗q qmk (.id [b] ⊗ₜ .cross a c lo)), hsw,
      qcomp_assoc (qmk ((.cross (!c) b (!lo) ⊗ₜ .id [a]) ⊗ₜ .id [c]))]
    have hcap1 : qmk (M := PolyakGeneratorStep) ((.id [b] ⊗ₜ capPairInv c) ⊗ₜ .id [a]) =
        qmk (.id [b]) ⊗q qmk (capPairInv c ⊗ₜ .id [a]) := by
      rw [qmk_tensor, qmk_tensor, qta1]; rfl
    rw [hcap1, hpush2 b a, qcomp_assoc, qcomp_assoc]
    have hs2 : (qmk (M := PolyakGeneratorStep) (.id [b, a]) ⊗q qmk (capPairInv c)) ∘q
        qmk (.cross b a (!lo)) =
        qmk ((.cross b a (!lo) ⊗ₜ .id [!c]) ⊗ₜ .id [c]) ∘q
          (qmk (.id [a, b]) ⊗q qmk (capPairInv c)) := by
      have hid : qmk (M := PolyakGeneratorStep) (.id [!c, c]) = qmk (.id [!c]) ⊗q qmk (.id [c]) :=
        (qtensor_id [!c] [c]).symm
      have h0 := qslide (qmk (.cross b a (!lo))) (qmk (capPairInv c)) (M := PolyakGeneratorStep)
      rw [qtensor_nil_right, qcast_eq_self] at h0
      rw [← h0, qmk_tensor, qmk_tensor, qta2, hid]
    rw [hs2, ← qcomp_assoc, ← qcomp_assoc, omega3LHS_def, qmk_comp, qmk_comp,
      qtensor_qcomp_id_right, qtensor_qcomp_id_right, ← qcomp_assoc]
    congr 1; congr 1; congr 1; rw [qmk_tensor, qmk_tensor, qmk_tensor, qta1]
  have hrhs : (qmk (M := PolyakGeneratorStep) (.id [!c]) ⊗q
        (qmk (.cross b a (!lo) ⊗ₜ .id [c]) ∘q qmk (.id [a] ⊗ₜ .cross b c lo) ∘q
          qmk (.cross a c lo ⊗ₜ .id [b]))) ∘q qmk (capPairInv c ⊗ₜ .id [a, b]) =
      (qmk (omega3RHS (!c) b a (!lo)) ⊗q qmk (.id [c])) ∘q
        (qmk (.id [a, b]) ⊗q qmk (capPairInv c)) := by
    rw [qtensor_qcomp_id_left, qtensor_qcomp_id_left, qcomp_assoc, qcomp_assoc, hpush a b]
    have hsw : (qmk (M := PolyakGeneratorStep) (.id [!c]) ⊗q qmk (.id [a] ⊗ₜ .cross b c lo)) ∘q
        qmk ((.cross (!c) a (!lo) ⊗ₜ .id [c]) ⊗ₜ .id [b]) =
        qmk ((.cross (!c) a (!lo) ⊗ₜ .id [b]) ⊗ₜ .id [c]) ∘q
          (qmk (.id [a, !c]) ⊗q qmk (.cross b c lo)) := by
      have hid1 : qmk (M := PolyakGeneratorStep) (.id [!c, a]) = qmk (.id [!c]) ⊗q qmk (.id [a]) :=
        (qtensor_id [!c] [a]).symm
      have hid2 : qmk (M := PolyakGeneratorStep) (.id [b, c]) = qmk (.id [b]) ⊗q qmk (.id [c]) :=
        (qtensor_id [b] [c]).symm
      have hid3 : qmk (M := PolyakGeneratorStep) (.id [c, b]) = qmk (.id [c]) ⊗q qmk (.id [b]) :=
        (qtensor_id [c] [b]).symm
      rw [qmk_tensor, ← qta1, ← hid1, qmk_tensor, qmk_tensor, qta2, ← hid3]
      have h0 := qslide (qmk (.cross (!c) a (!lo))) (qmk (.cross b c lo)) (M := PolyakGeneratorStep)
      rw [← h0, qmk_tensor, qmk_tensor, qta2, hid2]
    rw [← qcomp_assoc (qmk (.id [!c]) ⊗q qmk (.id [a] ⊗ₜ .cross b c lo)), hsw, qcomp_assoc]
    have hcap1 : qmk (M := PolyakGeneratorStep) ((.id [a] ⊗ₜ capPairInv c) ⊗ₜ .id [b]) =
        qmk (.id [a]) ⊗q qmk (capPairInv c ⊗ₜ .id [b]) := by
      rw [qmk_tensor, qmk_tensor, qta1]; rfl
    rw [hcap1, hpush2 a b, ← qcomp_assoc, ← qcomp_assoc, omega3RHS_def, qmk_comp, qmk_comp,
      qtensor_qcomp_id_right, qtensor_qcomp_id_right, ← qcomp_assoc]
    congr 1; congr 1
    · congr 1; rw [qmk_tensor, qmk_tensor, qta1]
    · rw [qmk_tensor, qmk_tensor, qmk_tensor, qta1]
  rw [hlhs, hrhs] at h2
  exact qstrip_cap_right3 h2

private theorem qomega3_rot180 {a b c lo : Bool}
    (h : qmk (M := PolyakGeneratorStep) (omega3LHS a b c lo) = qmk (omega3RHS a b c lo)) :
    qmk (M := PolyakGeneratorStep) (omega3LHS (!a) (!b) (!c) lo) =
      qmk (omega3RHS (!a) (!b) (!c) lo) := by
  apply qstrip_cup3 (a := c) (b := b) (c := a)
  have hslide3 {x₁ x₂ x₃ y₁ y₂ y₃ u₁ u₂ u₃ v₁ v₂ v₃ : Bool}
      (f : TQ PolyakGeneratorStep [x₁, x₂, x₃] [y₁, y₂, y₃])
      (g : TQ PolyakGeneratorStep [u₁, u₂, u₃] [v₁, v₂, v₃]) :
      (qmk (.id [x₁, x₂, x₃]) ⊗q g) ∘q (f ⊗q qmk (.id [v₁, v₂, v₃])) =
      (f ⊗q qmk (.id [u₁, u₂, u₃])) ∘q (qmk (.id [y₁, y₂, y₃]) ⊗q g) :=
    (qslide f g).symm
  have hL : qcup3 (M := PolyakGeneratorStep) a b c ∘q
      (qmk (omega3LHS a b c lo) ⊗q qmk (.id [!c, !b, !a])) =
      qcup3 c b a ∘q (qmk (.id [c, b, a]) ⊗q qmk (omega3RHS (!a) (!b) (!c) lo)) := by
    rw [omega3LHS_def, omega3RHS_def, qmk_comp, qmk_comp, qmk_comp, qmk_comp,
      qtensor_qcomp_id_right, qtensor_qcomp_id_right, qtensor_qcomp_id_left, qtensor_qcomp_id_left,
      ← qcomp_assoc, ← qcomp_assoc, qcup3_cross_left a b c lo, qcomp_assoc (qcup3 b a c),
      hslide3 (qmk (.id [b] ⊗ₜ .cross a c lo)) (qmk (.id [!c] ⊗ₜ .cross (!a) (!b) lo)),
      ← qcomp_assoc, qcup3_cross_right b a c lo, qcomp_assoc (qcup3 b c a),
      qcomp_assoc (qcup3 b c a),
      qcomp_assoc (qmk (.id [b, c, a]) ⊗q qmk (.cross (!a) (!c) lo ⊗ₜ .id [!b])),
      hslide3 (qmk (.cross b c lo ⊗ₜ .id [a])) (qmk (.id [!c] ⊗ₜ .cross (!a) (!b) lo)),
      ← qcomp_assoc (qmk (.id [b, c, a]) ⊗q qmk (.cross (!a) (!c) lo ⊗ₜ .id [!b])),
      hslide3 (qmk (.cross b c lo ⊗ₜ .id [a])) (qmk (.cross (!a) (!c) lo ⊗ₜ .id [!b])),
      ← qcomp_assoc (qcup3 b c a), ← qcomp_assoc (qcup3 b c a), qcup3_cross_left b c a lo,
      qcomp_assoc, qcomp_assoc]
  have hR : qcup3 (M := PolyakGeneratorStep) a b c ∘q
      (qmk (omega3RHS a b c lo) ⊗q qmk (.id [!c, !b, !a])) =
      qcup3 c b a ∘q (qmk (.id [c, b, a]) ⊗q qmk (omega3LHS (!a) (!b) (!c) lo)) := by
    rw [omega3LHS_def, omega3RHS_def, qmk_comp, qmk_comp, qmk_comp, qmk_comp,
      qtensor_qcomp_id_right, qtensor_qcomp_id_right, qtensor_qcomp_id_left, qtensor_qcomp_id_left,
      ← qcomp_assoc, ← qcomp_assoc, qcup3_cross_right a b c lo, qcomp_assoc (qcup3 a c b),
      hslide3 (qmk (.cross a c lo ⊗ₜ .id [b])) (qmk (.cross (!b) (!c) lo ⊗ₜ .id [!a])),
      ← qcomp_assoc, qcup3_cross_left a c b lo, qcomp_assoc (qcup3 c a b),
      qcomp_assoc (qcup3 c a b),
      qcomp_assoc (qmk (.id [c, a, b]) ⊗q qmk (.id [!b] ⊗ₜ .cross (!a) (!c) lo)),
      hslide3 (qmk (.id [c] ⊗ₜ .cross a b lo)) (qmk (.cross (!b) (!c) lo ⊗ₜ .id [!a])),
      ← qcomp_assoc (qmk (.id [c, a, b]) ⊗q qmk (.id [!b] ⊗ₜ .cross (!a) (!c) lo)),
      hslide3 (qmk (.id [c] ⊗ₜ .cross a b lo)) (qmk (.id [!b] ⊗ₜ .cross (!a) (!c) lo)),
      ← qcomp_assoc (qcup3 c a b), ← qcomp_assoc (qcup3 c a b), qcup3_cross_right c a b lo,
      qcomp_assoc, qcomp_assoc]
  rw [← hR, ← hL, h]

private theorem qomega3_all (s₁ s₂ s₃ lo : Bool) :
    qmk (M := PolyakGeneratorStep) (omega3LHS s₁ s₂ s₃ lo) =
      qmk (omega3RHS s₁ s₂ s₃ lo) := by
  have hflipR : ∀ {a b c d : Bool},
      qmk (M := PolyakGeneratorStep) (omega3LHS a b c d) = qmk (omega3RHS a b c d) →
      qmk (M := PolyakGeneratorStep) (omega3LHS a b (!c) d) = qmk (omega3RHS a b (!c) d) :=
    fun h => by simpa using qomega3_inv (qomega3_bend_right h)
  have hflipL : ∀ {a b c d : Bool},
      qmk (M := PolyakGeneratorStep) (omega3LHS a b c d) = qmk (omega3RHS a b c d) →
      qmk (M := PolyakGeneratorStep) (omega3LHS (!a) b c d) = qmk (omega3RHS (!a) b c d) :=
    fun h => by simpa using qomega3_bend_right (qomega3_inv h)
  have hbase : ∀ (b : Bool),
      qmk (M := PolyakGeneratorStep) (omega3LHS true b true true) =
        qmk (omega3RHS true b true true) := by
    intro b; cases b
    · exact qomega3_tft_true
    · exact hflipL (hflipR (qomega3_rot180 qomega3_tft_true))
  have hlo : ∀ (b d : Bool),
      qmk (M := PolyakGeneratorStep) (omega3LHS true b true d) =
        qmk (omega3RHS true b true d) := by
    intro b d; cases d
    · exact qomega3_inv (hbase b)
    · exact hbase b
  have hs1 : ∀ (a b d : Bool),
      qmk (M := PolyakGeneratorStep) (omega3LHS a b true d) =
        qmk (omega3RHS a b true d) := by
    intro a b d; cases a
    · exact hflipL (hlo b d)
    · exact hlo b d
  cases s₃
  · exact hflipR (hs1 s₁ s₂ lo)
  · exact hs1 s₁ s₂ lo

end PolyakDerivations

/-- **Polyak's minimal four-generator theorem**: the four oriented Reidemeister generators
`{Ω1a, Ω1b, Ω2a, Ω3a}` together with planar isotopy generate all 16 oriented Reidemeister moves
(all 4 `Ω1` curls, all 8 `Ω2` bigons, and all 16 `Ω3` triangle moves), so `PolyakEquiv` coincides
with `FullOrientedReidemeisterEquiv` on all oriented planar tangles. -/
theorem polyakFourMoves_generateAllSixteenOrientedR {a b : List Bool}
    (T₁ T₂ : OrientedTangle a b) :
    PolyakEquiv T₁ T₂ ↔ FullOrientedReidemeisterEquiv T₁ T₂ := by
  rw [PolyakEquiv_def, FullOrientedReidemeisterEquiv_def]
  constructor
  · intro h
    refine TangleCongr.mono (fun hs => ?_) h
    cases hs with
    | omega1a => exact .gen (.omega1_ccw false)
    | omega1b => exact .gen (.omega1_ccw true)
    | omega2a => exact .gen (.omega2 true true true)
    | omega3a => exact .gen (.omega3 true false true true)
  · intro h
    refine TangleCongr.mono (fun hs => ?_) h
    cases hs with
    | omega1_ccw lo => exact qmk_exact (qcurlCCW_cancel lo)
    | omega1_cw lo => exact qmk_exact (qcurlCW_cancel lo)
    | omega2 s₁ s₂ lo => exact qmk_exact (qomega2_all s₁ s₂ lo)
    | omega3 s₁ s₂ s₃ lo => exact qmk_exact (qomega3_all s₁ s₂ s₃ lo)

/-! ### 2. Writhe, Rotation Number Invariance, and Sharpness Obstructions -/

/-- **Writhe, Whitney rotation number, and sharpness theorem**:
1. Regular isotopy (`RegularIsotopyEquiv`, all `Ω2` and `Ω3` moves) preserves `writhe`,
   `twiceRotNum`, and `rotationNum` identically;
2. Full oriented Reidemeister / Polyak equivalence preserves `twiceRotNum - 2 * writhe` modulo `4`
   and `twiceRotNum` modulo `2`;
3. Sharpness obstructions: regular isotopy does not cancel either `Ω1a` or `Ω1b`; omitting `Ω1b`
   preserves `twiceRotNum - 2 * writhe` identically and cannot cancel `Ω1b`; omitting `Ω1a`
   preserves `twiceRotNum + 2 * writhe` identically and cannot cancel `Ω1a`. -/
theorem polyakMoves_preserve_writheModR1_rotationNum {a b : List Bool}
    (T₁ T₂ : OrientedTangle a b) :
    (RegularIsotopyEquiv T₁ T₂ →
      writhe T₁ = writhe T₂ ∧ twiceRotNum T₁ = twiceRotNum T₂ ∧
        rotationNum T₁ = rotationNum T₂) ∧
    (PolyakEquiv T₁ T₂ →
      (twiceRotNum T₁ - 2 * writhe T₁) ≡ (twiceRotNum T₂ - 2 * writhe T₂) [ZMOD 4] ∧
        twiceRotNum T₁ ≡ twiceRotNum T₂ [ZMOD 2]) ∧
    (¬ RegularIsotopyEquiv (curlCCW false) (.id [true]) ∧
      ¬ RegularIsotopyEquiv (curlCCW true) (.id [true]) ∧
      ¬ TangleCongr PolyakWithoutOmega1bStep (curlCCW true) (.id [true]) ∧
      ¬ TangleCongr PolyakWithoutOmega1aStep (curlCCW false) (.id [true])) := by
  have hreg_w : ∀ {x y : List Bool} {f g : OrientedTangle x y},
      RegularIsotopyEquiv f g → writhe f = writhe g := fun h => by
    rw [RegularIsotopyEquiv_def] at h
    exact TangleCongr.writhe_eq (fun hs => by cases hs <;> simp) h
  have hreg_r : ∀ {x y : List Bool} {f g : OrientedTangle x y},
      RegularIsotopyEquiv f g → twiceRotNum f = twiceRotNum g := fun h => by
    rw [RegularIsotopyEquiv_def] at h
    exact TangleCongr.twiceRotNum_eq (fun hs => by cases hs <;> simp) h
  have hmod4 : PolyakEquiv T₁ T₂ →
      (twiceRotNum T₁ - 2 * writhe T₁) ≡ (twiceRotNum T₂ - 2 * writhe T₂) [ZMOD 4] := by
    intro h; rw [PolyakEquiv_def] at h
    refine tangleCongr_rel_preserve (fun x y : ℤ => x ≡ y [ZMOD 4])
      ⟨fun _ => Int.ModEq.refl _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      (fun f => twiceRotNum f - 2 * writhe f)
      (fun hf hg => by
        simp only [twiceRotNum_comp, writhe_comp]
        have := hf.add hg
        convert this using 1 <;> ring)
      (fun hf hg => by
        simp only [twiceRotNum_tensor, writhe_tensor]
        have := hf.add hg
        convert this using 1 <;> ring)
      (fun hi => by rw [planarIsotopyStep_twiceRotNum hi, planarIsotopyStep_writhe hi])
      (fun hm => by
        cases hm with
        | omega1a => simp [Int.ModEq]
        | omega1b => simp [Int.ModEq]
        | omega2a => simp [Int.ModEq.refl]
        | omega3a => simp [Int.ModEq.refl]) h
  have hmod2 : PolyakEquiv T₁ T₂ → twiceRotNum T₁ ≡ twiceRotNum T₂ [ZMOD 2] := by
    intro h; rw [PolyakEquiv_def] at h
    refine tangleCongr_rel_preserve (fun x y : ℤ => x ≡ y [ZMOD 2])
      ⟨fun _ => Int.ModEq.refl _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      twiceRotNum
      (fun hf hg => by simpa [twiceRotNum_comp] using hf.add hg)
      (fun hf hg => by simpa [twiceRotNum_tensor] using hf.add hg)
      (fun hi => by rw [planarIsotopyStep_twiceRotNum hi])
      (fun hm => by
        cases hm with
        | omega1a => simp [Int.ModEq]
        | omega1b => simp [Int.ModEq]
        | omega2a => simp [Int.ModEq.refl]
        | omega3a => simp [Int.ModEq.refl]) h
  have hno1b : ¬ TangleCongr PolyakWithoutOmega1bStep (curlCCW true) (.id [true]) := by
    intro h
    have heq := tangleCongr_rel_preserve Eq eq_equivalence
      (fun f => twiceRotNum f - 2 * writhe f)
      (fun hf hg => by simp only [twiceRotNum_comp, writhe_comp]; linarith)
      (fun hf hg => by simp only [twiceRotNum_tensor, writhe_tensor]; linarith)
      (fun hi => by rw [planarIsotopyStep_twiceRotNum hi, planarIsotopyStep_writhe hi])
      (fun hm => by cases hm <;> simp) h
    simp at heq
  have hno1a : ¬ TangleCongr PolyakWithoutOmega1aStep (curlCCW false) (.id [true]) := by
    intro h
    have heq := tangleCongr_rel_preserve Eq eq_equivalence
      (fun f => twiceRotNum f + 2 * writhe f)
      (fun hf hg => by simp only [twiceRotNum_comp, writhe_comp]; linarith)
      (fun hf hg => by simp only [twiceRotNum_tensor, writhe_tensor]; linarith)
      (fun hi => by rw [planarIsotopyStep_twiceRotNum hi, planarIsotopyStep_writhe hi])
      (fun hm => by cases hm <;> simp) h
    simp at heq
  refine ⟨fun h => ⟨hreg_w h, hreg_r h, by rw [rotationNum_def, rotationNum_def, hreg_r h]⟩,
    fun h => ⟨hmod4 h, hmod2 h⟩, ?_, ?_, hno1b, hno1a⟩
  · intro h; have hw := hreg_w h; simp at hw
  · intro h; have hw := hreg_w h; simp at hw

/-! ### 3. Arnold's `J⁺`, `J⁻`, `St` Plane-Curve Jump and Universal Identities -/

/-- **Arnold's `J⁺`, `J⁻`, `St` plane-curve jump and universal identities** on genuine oriented
planar diagram codes (`TauCeti.OrientedPDCode`):
1. Universal Viro difference identity `J⁺(D, λ) - J⁻(D, λ) = n`, evenness `2 ∣ J⁺(D, λ)` for
   single-component oriented diagrams, and full basepoint independence of Shumakovich's `St`;
2. Direct and inverse self-tangency birth jump laws under `D.insertClasp` (`ΔJ⁺ = +2, ΔJ⁻ = 0`
   direct; `ΔJ⁺ = 0, ΔJ⁻ = -2` inverse; `ΔSt = 0` in both cases);
3. Triple-point perestroika jump laws under `D.reidemeisterThree c` (`ΔJ⁺ = 0, ΔJ⁻ = 0`,
   `ΔSt = triplePointSign D c e ∈ {+1, -1}`);
4. Concrete non-vacuity witnesses realizing Arnold's standard curves `K₀` (`(0, -1, 0)`),
   `K_{±2}` (`(-2, -3, 1)`), and `rightHandedTrefoilPDCode` (`(0, -3, 1)` with direct and inverse
   clasp births). -/
theorem arnoldJPlusJMinusSt_planeCurveJump_identities {n : ℕ} (D : TauCeti.OrientedPDCode n)
    (lam : D.toPDCode.Face → ℤ) (hlam : D.IsAlexanderNumbering lam) :
    (arnoldJPlus D lam - arnoldJMinus D lam = (n : ℤ) ∧
      (D.toPDCode.crossingComponentCount = 1 → 2 ∣ arnoldJPlus D lam) ∧
      (∀ (hn : 0 < n)
        (e₁ e₂ : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}),
        IsGaussTraversal D e₁ → IsGaussTraversal D e₂ →
        arnoldSt D lam e₁ hn = arnoldSt D lam e₂ hn)) ∧
    (∀ (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p)
      (hface : D.toPDCode.face (D.edgePair.val p) = D.toPDCode.face q),
      (D.insertClasp p q b hqp hqe).IsAlexanderNumbering
        (insertClaspWindingNum D lam p q b hqp hqe hface) ∧
      (D.orientation p = D.orientation q →
        arnoldJPlus (D.insertClasp p q b hqp hqe)
            (insertClaspWindingNum D lam p q b hqp hqe hface) - arnoldJPlus D lam = 2 ∧
        arnoldJMinus (D.insertClasp p q b hqp hqe)
            (insertClaspWindingNum D lam p q b hqp hqe hface) - arnoldJMinus D lam = 0) ∧
      (D.orientation p ≠ D.orientation q →
        arnoldJPlus (D.insertClasp p q b hqp hqe)
            (insertClaspWindingNum D lam p q b hqp hqe hface) - arnoldJPlus D lam = 0 ∧
        arnoldJMinus (D.insertClasp p q b hqp hqe)
            (insertClaspWindingNum D lam p q b hqp hqe hface) - arnoldJMinus D lam = -2) ∧
      (∀ (hn : 0 < n)
        (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true})
        (e' : Fin (2 * (n + 2)) ≃
          {h : Fin (4 * (n + 2)) // (D.insertClasp p q b hqp hqe).orientation h = true}),
        IsGaussTraversal D e → IsGaussTraversal (D.insertClasp p q b hqp hqe) e' →
        arnoldSt (D.insertClasp p q b hqp hqe)
            (insertClaspWindingNum D lam p q b hqp hqe hface) e' (by omega) -
          arnoldSt D lam e hn = 0)) ∧
    (∀ (c : Fin 3 ↪ Fin n) (h : D.toPDCode.HasReidemeisterThreeTriangleArcs c),
      (D.reidemeisterThree c).IsAlexanderNumbering (reidemeisterThreeWindingNum D lam c h) ∧
      arnoldJPlus (D.reidemeisterThree c) (reidemeisterThreeWindingNum D lam c h) -
        arnoldJPlus D lam = 0 ∧
      arnoldJMinus (D.reidemeisterThree c) (reidemeisterThreeWindingNum D lam c h) -
        arnoldJMinus D lam = 0 ∧
      (∀ (hn : 0 < n)
        (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}),
        IsGaussTraversal D e →
        (∀ (j : Fin 3) (s : Fin 4), (e ⟨0, by omega⟩).1 ≠ D.crossing (c j) s) →
        IsGaussTraversal (D.reidemeisterThree c)
          (e.trans (D.reidemeisterThreeOutgoingEquiv c)) ∧
        (triplePointSign D c e = 1 ∨ triplePointSign D c e = -1) ∧
        arnoldSt (D.reidemeisterThree c) (reidemeisterThreeWindingNum D lam c h)
            (e.trans (D.reidemeisterThreeOutgoingEquiv c)) hn -
          arnoldSt D lam e hn = triplePointSign D c e)) ∧
    ((∀ c : ℤ,
        arnoldJMinus TauCeti.OrientedPDCode.positiveKink (positiveKinkWindingNum c) =
          -1 - 2 * c ^ 2 ∧
        arnoldJPlus TauCeti.OrientedPDCode.positiveKink (positiveKinkWindingNum c) =
          -(2 * c ^ 2) ∧
        arnoldSt TauCeti.OrientedPDCode.positiveKink (positiveKinkWindingNum c)
          positiveKinkTraversal (by omega) = c ^ 2) ∧
      arnoldJMinus TauCeti.rightHandedTrefoilPDCode trefoilWindingNum = -3 ∧
      arnoldJPlus TauCeti.rightHandedTrefoilPDCode trefoilWindingNum = 0 ∧
      arnoldSt TauCeti.rightHandedTrefoilPDCode trefoilWindingNum
        trefoilTraversal (by omega) = 1) := by
  refine ⟨⟨arnoldJPlus_sub_arnoldJMinus D lam,
      fun hcomp => even_arnoldJPlus_of_crossingComponentCount_eq_one D lam hlam hcomp,
      fun hn _ _ he₁ he₂ => arnoldSt_eq_of_isGaussTraversal D lam hlam he₁ he₂ hn⟩,
    fun p q b hqp hqe hface =>
      ⟨isAlexanderNumbering_insertClaspWindingNum D lam p q b hqp hqe hface hlam,
        fun hdir => ⟨arnoldJPlus_insertClasp_direct D lam p q b hqp hqe hface hlam hdir,
          arnoldJMinus_insertClasp_direct D lam p q b hqp hqe hface hlam hdir⟩,
        fun hinv => ⟨arnoldJPlus_insertClasp_inverse D lam p q b hqp hqe hface hlam hinv,
          arnoldJMinus_insertClasp_inverse D lam p q b hqp hqe hface hlam hinv⟩,
        fun hn e e' he he' =>
          arnoldSt_insertClasp D lam p q b hqp hqe hface hlam hn e he e' he'⟩,
    fun c h =>
      ⟨isAlexanderNumbering_reidemeisterThreeWindingNum D lam c h hlam,
        arnoldJPlus_reidemeisterThree D lam c h hlam,
        arnoldJMinus_reidemeisterThree D lam c h hlam,
        fun hn e he hbase =>
          ⟨isGaussTraversal_reidemeisterThree D c e he,
            triplePointSign_eq_one_or_neg_one D c h e he hn hbase,
            arnoldSt_reidemeisterThree D lam c h hlam e he hn hbase⟩⟩,
    ⟨fun c => ⟨(positiveKink_arnold_invariants c).2.2.1,
        (positiveKink_arnold_invariants c).2.2.2.1,
        (positiveKink_arnold_invariants c).2.2.2.2⟩,
      trefoil_arnold_invariants.2.2.1,
      trefoil_arnold_invariants.2.2.2.1,
      trefoil_arnold_invariants.2.2.2.2.1⟩⟩

/-! ### 4. Cross-Module Trefoil and Figure-Eight Invariants -/

/-- Closed oriented tangle diagram of the right-handed trefoil knot `3_1` as the 2-strand braid
closure of `σ₁³` (`3` positive crossings, writhe `+3`, rotation number `+2`). -/
def trefoilDiagram : OrientedTangle [] [] :=
  @OrientedTangle.comp [] [false, false, true, true] []
    (@OrientedTangle.comp [] [false, true] [false, false, true, true] .cupL
      ((.id [false] ⊗ₜ .cupL) ⊗ₜ .id [true]))
    (@OrientedTangle.comp [false, false, true, true] [false, false, true, true] []
      (.id [false, false] ⊗ₜ
        (.cross true true true ∘ₜ (.cross true true true ∘ₜ .cross true true true)))
      (@OrientedTangle.comp [false, false, true, true] [false, true] []
        ((.id [false] ⊗ₜ .capR) ⊗ₜ .id [true]) .capR))

/-- Closed oriented tangle diagram of the figure-eight knot `4_1` as the 3-strand braid closure
of `σ₁ σ₂⁻¹ σ₁ σ₂⁻¹` (`4` alternating crossings, writhe `0`, rotation number `+3`). -/
def figureEightDiagram : OrientedTangle [] [] :=
  @OrientedTangle.comp [] [false, false, false, true, true, true] []
    (@OrientedTangle.comp [] [false, false, true, true] [false, false, false, true, true, true]
      (@OrientedTangle.comp [] [false, true] [false, false, true, true] .cupL
        ((.id [false] ⊗ₜ .cupL) ⊗ₜ .id [true]))
      ((.id [false, false] ⊗ₜ .cupL) ⊗ₜ .id [true, true]))
    (@OrientedTangle.comp [false, false, false, true, true, true]
        [false, false, false, true, true, true] []
      (.id [false, false, false] ⊗ₜ
        @OrientedTangle.comp [true, true, true] [true, true, true] [true, true, true]
          (.cross true true true ⊗ₜ .id [true])
          (@OrientedTangle.comp [true, true, true] [true, true, true] [true, true, true]
            (.id [true] ⊗ₜ .cross true true false)
            (@OrientedTangle.comp [true, true, true] [true, true, true] [true, true, true]
              (.cross true true true ⊗ₜ .id [true])
              (.id [true] ⊗ₜ .cross true true false))))
      (@OrientedTangle.comp [false, false, false, true, true, true] [false, false, true, true] []
        ((.id [false, false] ⊗ₜ .capR) ⊗ₜ .id [true, true])
        (@OrientedTangle.comp [false, false, true, true] [false, true] []
          ((.id [false] ⊗ₜ .capR) ⊗ₜ .id [true]) .capR)))

/-- **Cross-module trefoil (`3_1`) and figure-eight (`4_1`) invariants**: unites
1. Birman–Ko–Lee dual Garside braid words and Artin exponent sums (`bklDelta 3`,
   `bklEquivArtin 3`, `TauCeti.ArtinGroup.exponentSum`);
2. Dowker–Thistlethwaite signed codes and Read–Rosenstiehl realizability (`trefoilDowkerCode`,
   `figureEightDowkerCode`, and the non-realizable 5-crossing obstruction
   `nonPlanarFiveDowkerCode`);
3. Closed oriented tangle diagrams `trefoilDiagram` (`3` crossings, writhe `+3`, rotation `+2`)
   and `figureEightDiagram` (`4` crossings, writhe `0`, rotation `+3`) together with Polyak
   completeness (`PolyakEquiv (curlCW true) (.id [true])`) and regular-isotopy separation
   (`¬ RegularIsotopyEquiv (curlCW true) (.id [true])`). -/
theorem trefoilFigureEight_dowkerBKL_invariants :
    let σ₁ : BKLBraidGroup 3 := bklGen (bklBand (1 : Fin 3) 0 (by decide))
    let σ₂ : BKLBraidGroup 3 := bklGen (bklBand (2 : Fin 3) 1 (by decide))
    (crossingCount trefoilDiagram = 3 ∧ writhe trefoilDiagram = 3 ∧
      rotationNum trefoilDiagram = 2 ∧
      RosenstiehlCriterion trefoilDowkerCode.interlaceGraph ∧
      bklDelta 3 ^ 3 ∈ Subgroup.center (TauCeti.BraidGroup 3) ∧
      TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 2)
        (bklEquivArtin 3 (σ₁ ^ 3)) =
        Multiplicative.ofAdd (writhe trefoilDiagram)) ∧
    (crossingCount figureEightDiagram = 4 ∧ writhe figureEightDiagram = 0 ∧
      rotationNum figureEightDiagram = 3 ∧
      RosenstiehlCriterion figureEightDowkerCode.interlaceGraph ∧
      ¬ RosenstiehlCriterion nonPlanarFiveDowkerCode.interlaceGraph ∧
      TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 2)
        (bklEquivArtin 3 (σ₁ * σ₂⁻¹ * σ₁ * σ₂⁻¹)) =
        Multiplicative.ofAdd (writhe figureEightDiagram)) ∧
    (PolyakEquiv (curlCW true) (.id [true]) ∧
      ¬ RegularIsotopyEquiv (curlCW true) (.id [true])) := by
  dsimp only
  have h3c : crossingCount trefoilDiagram = 3 := by simp [trefoilDiagram]
  have h3w : writhe trefoilDiagram = 3 := by simp [trefoilDiagram, crossSign_def]
  have h3r : rotationNum trefoilDiagram = 2 := by simp [rotationNum_def, trefoilDiagram]
  have h4c : crossingCount figureEightDiagram = 4 := by simp [figureEightDiagram]
  have h4w : writhe figureEightDiagram = 0 := by simp [figureEightDiagram, crossSign_def]
  have h4r : rotationNum figureEightDiagram = 3 := by simp [rotationNum_def, figureEightDiagram]
  have he₁ : TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 2)
      (bklBandInArtin (bklBand (1 : Fin 3) 0 (by decide))) = Multiplicative.ofAdd 1 :=
    exponentSum_bklBandInArtin (n := 3) _
  have he₂ : TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 2)
      (bklBandInArtin (bklBand (2 : Fin 3) 1 (by decide))) = Multiplicative.ofAdd 1 :=
    exponentSum_bklBandInArtin (n := 3) _
  refine ⟨⟨h3c, h3w, h3r, rosenstiehlCriterion_trefoilDowkerCode,
    bklDelta_pow_mem_center 3, ?_⟩,
    ⟨h4c, h4w, h4r, rosenstiehlCriterion_figureEightDowkerCode,
      not_rosenstiehlCriterion_nonPlanarFiveDowkerCode, ?_⟩, ?_, ?_⟩
  · rw [map_pow, bklEquiv_apply_bklGen, map_pow, he₁, h3w]; decide
  · simp only [map_mul, map_inv, bklEquiv_apply_bklGen, he₁, he₂, h4w]; decide
  · rw [polyakFourMoves_generateAllSixteenOrientedR, FullOrientedReidemeisterEquiv_def]
    exact .gen (.omega1_cw true)
  · intro h; rw [RegularIsotopyEquiv_def] at h
    have hw := TangleCongr.writhe_eq (fun hs => by cases hs <;> simp) h
    simp at hw

end
end PaperLib.KnotTheory.BKLDowkerPolyak
