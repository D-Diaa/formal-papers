/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Diagram.GridTransposeGaussPDInterop.GridDiagramTransposePDGaussTraversalBridge
public import PaperLib.KnotTheory.GaussCode.FreeKnot.Equivalence

import PaperLib.KnotTheory.GaussCode.FreeKnot.Basic
import PaperLib.KnotTheory.GaussCode.FreeKnot.Reidemeister
import PaperLib.KnotTheory.GaussCode.Grid
import PaperLib.KnotTheory.GaussCode.Interlace
import PaperLib.KnotTheory.GaussCode.LinearOrbit
import Mathlib.Data.Fin.Rev
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.Enumerative.PerfectMatching
import TauCeti.KnotTheory.GaussCode.Basic
import TauCeti.KnotTheory.GaussCode.PDCode.Basic
import TauCeti.KnotTheory.GaussCode.PDCode.Components
import TauCeti.KnotTheory.GaussCode.PDCode.Traversal
import TauCeti.KnotTheory.GaussCode.Unbased
import TauCeti.KnotTheory.Grid.Diagram.Components
import TauCeti.KnotTheory.Grid.TorusLink.Basic
import TauCeti.KnotTheory.Grid.TorusLink.Crossings
import TauCeti.KnotTheory.Grid.Unknot.Basic
import TauCeti.KnotTheory.Grid.Unknot.Crossings
import TauCeti.KnotTheory.PDCode.Components

/-!
# Oriented PD-to-Gauss Shadow Projection and Long Free-Knot Reidemeister Bridge

This module bridges based and unbased oriented Gauss codes, oriented PD-code traversals
(`TauCeti.OrientedPDCode.gaussCodeOfEquiv`), knot grid diagrams and their diagonal reflections
(`GridDiagramTransposePDGaussTraversalBridge`), and combinatorial free-knot Reidemeister theory
(`PaperLib.KnotTheory.LongFreeKnotStep`, `PaperLib.KnotTheory.R1Step.append_left`,
`PaperLib.KnotTheory.R2Step.append_left`, `PaperLib.KnotTheory.R3Step.append_left`,
`PaperLib.KnotTheory.LongFreeKnot`, `PaperLib.KnotTheory.OrientedFreeKnot`,
`PaperLib.KnotTheory.FreeKnot`), proved completely under standard Lean axioms:

1. **Over/under-forgetting chord-diagram projection (`gaussShadow`, `orientedPDGaussShadow`)**:
   forgets over/under markings, crossing signs, and crossing labels from a
   `TauCeti.BasedOrientedGaussCode` or `TauCeti.OrientedPDCode.gaussCodeOfEquiv` to produce a
   `PaperLib.KnotTheory.LongFreeKnotDiagram` and its quotients in `LongFreeKnot`,
   `OrientedFreeKnot`, and `FreeKnot`, preserving interlace graphs, commuting with `mirror`,
   `relabel`, `reverse`, and `rotateBasepoint`, recovering exact sections on `toOrientedPDCode`,
   and proving cyclic-traversal independence in `OrientedFreeKnot` and `FreeKnot`.
2. **Reversal symmetry, involutivity, and grid-transpose compatibility**:
   establishes `longFreeKnotStep_reverse_involutive_simp`, bidirectional reversal equivalences for
   `R1Step`, `R2Step`, `R3Step`, `LongFreeKnotStep`, and free-knot equivalence relations, and
   proves that diagonal reflection `G.transpose` of a knot grid diagram reverses its long/oriented
   free-knot shadow and leaves its compact unoriented `FreeKnot` class invariant independently of
   base column.
3. **R1/R2/R3 append congruence on Gauss shadows**:
   connects `gaussShadow` and `orientedPDGaussShadow` with `R1Step.append_left`,
   `R2Step.append_left`, `R3Step.append_left`, `LongFreeKnotStep.append_left`, and
   `LongFreeKnotStep.append_right`, proving `gaussShadow_r1r2r3_append_congruence` and monoid
   congruence in `LongFreeKnot`.
4. **Concrete unknot, positive-kink, and `5 × 5` trefoil-grid free-knot witnesses**:
   explicitly identifies the Gauss shadow of `GridDiagram.torusLink 1 2` (and its diagonal
   reflection) from every base column with `⟨3, PaperLib.KnotTheory.trefoilMatching⟩`, proving
   `trefoilGaussGrid_freeKnot_witness`, R1 unknotting of `positiveKink`, unknot-grid triviality,
   and diagram-level non-degeneracy separation.

## References

* V. O. Manturov, *Free knots and parity*, in *Introductory Lectures on Knot Theory*, Series on
  Knots and Everything 46, World Scientific (2012), 321–345.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics 175,
  Springer (1997), Chapter 1.
* P. Ozsváth, A. Stipsicz, and Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical
  Surveys and Monographs 208 (2015), Chapter 3.
-/

public noncomputable section

namespace KnotTheory.GridGaussFreeReidInterop

open Set Function TauCeti KnotTheory PaperLib.KnotTheory PaperLib.KnotTheory.FreeKnotMatching

/-! ### 1. Over/Under-Forgetting Projection from Oriented Gauss Codes and PD-Codes -/

section GaussShadowProjection

variable {n m : ℕ}

/-- Over/under- and sign-forgetting projection sending a based oriented Gauss code `G` to its
underlying long free-knot chord diagram `⟨n, G.partner⟩`. -/
@[expose]
def gaussShadow (G : BasedOrientedGaussCode n) : LongFreeKnotDiagram :=
  ⟨n, G.partner⟩

/-- Definitional characterization of `gaussShadow`. -/
theorem gaussShadow_def (G : BasedOrientedGaussCode n) :
    gaussShadow G = ⟨n, G.partner⟩ := (rfl)

@[simp]
theorem gaussShadow_fst (G : BasedOrientedGaussCode n) :
    (gaussShadow G).1 = n := (rfl)

@[simp]
theorem gaussShadow_snd (G : BasedOrientedGaussCode n) :
    (gaussShadow G).2 = G.partner := (rfl)

/-- The Gauss shadow of the empty Gauss code is the empty long free-knot chord diagram. -/
@[simp]
theorem gaussShadow_empty :
    gaussShadow BasedOrientedGaussCode.empty = LongFreeKnotDiagram.empty := by
  rw [gaussShadow_def, LongFreeKnotDiagram.empty_eq]
  congr 1
  exact FreeKnotMatching.eq_empty_fin_zero _

/-- Mirroring crossing signs does not change the underlying free-knot chord diagram. -/
@[simp]
theorem gaussShadow_mirror (G : BasedOrientedGaussCode n) :
    gaussShadow G.mirror = gaussShadow G := by
  simp only [gaussShadow_def, BasedOrientedGaussCode.partner_mirror]

/-- Relabeling crossings does not change the underlying free-knot chord diagram. -/
@[simp]
theorem gaussShadow_relabel (G : BasedOrientedGaussCode n) (e : Fin n ≃ Fin n) :
    gaussShadow (G.relabel e) = gaussShadow G := by
  simp only [gaussShadow_def, BasedOrientedGaussCode.partner_relabel]

/-- Orientation reversal on based oriented Gauss codes commutes with `gaussShadow`. -/
@[simp]
theorem gaussShadow_reverse (G : BasedOrientedGaussCode n) :
    gaussShadow G.reverse = (gaussShadow G).reverse := by
  rw [gaussShadow_def, gaussShadow_def, LongFreeKnotDiagram.reverse_mk]
  congr 1
  refine Subtype.ext (Equiv.ext fun i ↦ ?_)
  rw [BasedOrientedGaussCode.partner_reverse, FreeKnotMatching.reverse_val_apply]

/-- Rotating the basepoint of a based oriented Gauss code shifts its chord diagram cyclically. -/
@[simp]
theorem gaussShadow_rotateBasepoint (G : BasedOrientedGaussCode n) :
    gaussShadow (BasedOrientedGaussCode.rotateBasepoint n G) = (gaussShadow G).cyclicShift := by
  rw [gaussShadow_def, gaussShadow_def, LongFreeKnotDiagram.cyclicShift_mk,
    BasedOrientedGaussCode.partner_rotateBasepoint_eq_cyclicShift]

/-- Iterated basepoint rotation iterates `LongFreeKnotDiagram.cyclicShift` on `gaussShadow`. -/
theorem gaussShadow_rotateBasepoint_pow (k : ℕ) (G : BasedOrientedGaussCode n) :
    gaussShadow ((BasedOrientedGaussCode.rotateBasepoint n ^ k) G) =
      (LongFreeKnotDiagram.cyclicShift^[k]) (gaussShadow G) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, gaussShadow_rotateBasepoint, ih,
      Function.iterate_succ_apply']

/-- The interlace graph of a based oriented Gauss code is canonically isomorphic to the interlace
graph of its free-knot shadow matching. -/
def gaussShadowInterlaceGraphIso (G : BasedOrientedGaussCode n) :
    G.interlaceGraph ≃g FreeKnotMatching.interlaceGraph (gaussShadow G).2 :=
  FreeKnotMatching.interlaceGraphIso G

/-- Over/under-forgetting chord-diagram projection directly from an oriented PD-code `D` along an
outgoing half-edge numbering `e`. -/
def orientedPDGaussShadow (D : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) :
    LongFreeKnotDiagram :=
  gaussShadow (D.gaussCodeOfEquiv e)

/-- Definitional characterization of `orientedPDGaussShadow`. -/
theorem orientedPDGaussShadow_def (D : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) :
    orientedPDGaussShadow D e = gaussShadow (D.gaussCodeOfEquiv e) := (rfl)

@[simp]
theorem orientedPDGaussShadow_fst (D : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) :
    (orientedPDGaussShadow D e).1 = n := (rfl)

/-- Reading the PD-code of a based oriented Gauss code along its canonical outgoing equivalence
recovers its free-knot shadow identically. -/
@[simp]
theorem orientedPDGaussShadow_toOrientedPDCode (G : BasedOrientedGaussCode n) :
    orientedPDGaussShadow G.toOrientedPDCode G.outgoingHalfEdgeEquiv = gaussShadow G := by
  rw [orientedPDGaussShadow_def, BasedOrientedGaussCode.gaussCodeOfEquiv_toOrientedPDCode]

private theorem gaussCodeOfEquiv_partner_val_eq (D : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) (i j : Fin (2 * n)) :
    (D.gaussCodeOfEquiv e).partner.val i = j ↔
      (D.outgoingHalfEdgeDataEquiv (e j)).1 = (D.outgoingHalfEdgeDataEquiv (e i)).1 ∧
        (D.outgoingHalfEdgeDataEquiv (e j)).2 = !(D.outgoingHalfEdgeDataEquiv (e i)).2 := by
  constructor
  · rintro rfl
    refine ⟨?_, ?_⟩
    · simpa only [OrientedPDCode.gaussCodeOfEquiv_visit] using
        (D.gaussCodeOfEquiv e).visit_partner i
    · simpa only [OrientedPDCode.gaussCodeOfEquiv_over] using
        (D.gaussCodeOfEquiv e).over_partner i
  · rintro ⟨hv, ho⟩
    have hv' : (D.gaussCodeOfEquiv e).visit i = (D.gaussCodeOfEquiv e).visit j := by
      rw [OrientedPDCode.gaussCodeOfEquiv_visit, OrientedPDCode.gaussCodeOfEquiv_visit]
      exact hv.symm
    rcases (D.gaussCodeOfEquiv e).visit_eq_iff i j |>.mp hv' with rfl | rfl
    · exfalso
      exact Bool.not_ne_self _ ho.symm
    · rfl

private theorem gaussCodeOfEquiv_partner_trans (D : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true})
    (σ : Equiv.Perm (Fin (2 * n))) :
    (D.gaussCodeOfEquiv (σ.trans e)).partner =
      PerfectMatching.congr σ.symm (D.gaussCodeOfEquiv e).partner := by
  refine Subtype.ext (Equiv.ext fun i ↦ ?_)
  rw [PerfectMatching.congr_val_apply, Equiv.symm_symm]
  rw [gaussCodeOfEquiv_partner_val_eq]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  exact (gaussCodeOfEquiv_partner_val_eq D e (σ i) ((D.gaussCodeOfEquiv e).partner.val (σ i))).mp
    rfl

/-- Precomposing an outgoing half-edge numbering with `finRotate (2 * n)` applies `cyclicShift` to
`orientedPDGaussShadow`. -/
@[simp]
theorem orientedPDGaussShadow_finRotate (D : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) :
    orientedPDGaussShadow D ((finRotate (2 * n)).trans e) =
      (orientedPDGaussShadow D e).cyclicShift := by
  rw [orientedPDGaussShadow_def, orientedPDGaussShadow_def, gaussShadow_def, gaussShadow_def,
    LongFreeKnotDiagram.cyclicShift_mk, gaussCodeOfEquiv_partner_trans,
    PerfectMatching.cyclicShift_def]

/-- Precomposing an outgoing half-edge numbering with `Fin.revPerm` reverses
`orientedPDGaussShadow`. -/
@[simp]
theorem orientedPDGaussShadow_rev (D : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) :
    orientedPDGaussShadow D (Fin.revPerm.trans e) = (orientedPDGaussShadow D e).reverse := by
  rw [orientedPDGaussShadow_def, orientedPDGaussShadow_def, gaussShadow_def, gaussShadow_def,
    LongFreeKnotDiagram.reverse_mk, gaussCodeOfEquiv_partner_trans, FreeKnotMatching.reverse_def,
    Fin.revPerm_symm]

/-- Mirroring an oriented PD-code leaves its free-knot shadow invariant along
`D.mirrorOutgoingEquiv`. -/
@[simp]
theorem orientedPDGaussShadow_mirror (D : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) :
    orientedPDGaussShadow D.mirror (e.trans D.mirrorOutgoingEquiv) =
      orientedPDGaussShadow D e := by
  rw [orientedPDGaussShadow_def, orientedPDGaussShadow_def, gaussShadow_def, gaussShadow_def]
  congr 1
  refine Subtype.ext (Equiv.ext fun i ↦ ?_)
  rw [gaussCodeOfEquiv_partner_val_eq]
  have hdata (k : Fin (2 * n)) :
      D.mirror.outgoingHalfEdgeDataEquiv (D.mirrorOutgoingEquiv (e k)) =
        ((D.outgoingHalfEdgeDataEquiv (e k)).1, !(D.outgoingHalfEdgeDataEquiv (e k)).2) := by
    obtain ⟨⟨c, s⟩, hs⟩ := ((PDCode.crossingSlotEquiv n).trans D.halfEdge).surjective (e k).1
    have hval : (D.mirrorOutgoingEquiv (e k)).1 = (e k).1 := D.mirrorOutgoingEquiv_apply (e k)
    have hmk : D.mirror.halfEdge = D.halfEdge := by
      rw [OrientedPDCode.mirror_toPDCode, PDCode.mirror_halfEdge]
    have h1 : D.halfEdgeDataEquiv (e k).1 = (c, D.isOver c s, D.orientation (e k).1) := by
      rw [← hs]; exact D.halfEdgeDataEquiv_crossing c s
    have h2 : D.mirror.halfEdgeDataEquiv (e k).1 =
        (c, D.mirror.isOver c s, D.mirror.orientation (e k).1) := by
      rw [← hs, ← hmk]; exact D.mirror.halfEdgeDataEquiv_crossing c s
    simp only [OrientedPDCode.outgoingHalfEdgeDataEquiv_apply, hval, h1, h2,
      OrientedPDCode.mirror_toPDCode, PDCode.isOver_mirror]
  simp only [Equiv.trans_apply, hdata]
  have hp := (gaussCodeOfEquiv_partner_val_eq D e i ((D.gaussCodeOfEquiv e).partner.val i)).mp rfl
  exact ⟨hp.1, congrArg Bool.not hp.2⟩

/-- Relabeling half-edges and crossings of an oriented PD-code leaves its free-knot shadow
invariant along `D.relabelOutgoingEquiv`. -/
@[simp]
theorem orientedPDGaussShadow_relabel (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true})
    (hnm : n = m) :
    orientedPDGaussShadow (D.relabel half cross)
        (((finCongr (congrArg (2 * ·) hnm.symm)).trans e).trans
          (D.relabelOutgoingEquiv half cross)) =
      orientedPDGaussShadow D e := by
  subst hnm
  rw [orientedPDGaussShadow_def, orientedPDGaussShadow_def, gaussShadow_def, gaussShadow_def]
  congr 1
  refine Subtype.ext (Equiv.ext fun i ↦ ?_)
  rw [gaussCodeOfEquiv_partner_val_eq]
  have hdata (k : Fin (2 * n)) :
      (D.relabel half cross).outgoingHalfEdgeDataEquiv
          (D.relabelOutgoingEquiv half cross (e k)) =
        (cross (D.outgoingHalfEdgeDataEquiv (e k)).1, (D.outgoingHalfEdgeDataEquiv (e k)).2) := by
    obtain ⟨⟨c, s⟩, hs⟩ := ((PDCode.crossingSlotEquiv n).trans D.halfEdge).surjective (e k).1
    have hval : (D.relabelOutgoingEquiv half cross (e k)).1 = half (e k).1 :=
      D.relabelOutgoingEquiv_apply half cross (e k)
    have h1 : D.halfEdgeDataEquiv (e k).1 = (c, D.isOver c s, D.orientation (e k).1) := by
      rw [← hs]; exact D.halfEdgeDataEquiv_crossing c s
    have hrel_he : (D.relabel half cross).halfEdge (PDCode.crossingSlotEquiv n (cross c, s)) =
        half (e k).1 := by
      rw [OrientedPDCode.relabel_toPDCode, PDCode.relabel_halfEdge]
      simp only [Equiv.equivCongr_apply_apply, PDCode.crossingBlockEquiv_symm,
        PDCode.crossingBlockEquiv_apply_crossingSlotEquiv, Equiv.symm_apply_apply,
        Equiv.trans_apply] at hs ⊢
      rw [← hs]
    have h2 : (D.relabel half cross).halfEdgeDataEquiv (half (e k).1) =
        (cross c, (D.relabel half cross).isOver (cross c) s,
          (D.relabel half cross).orientation (half (e k).1)) := by
      rw [← hrel_he]
      exact (D.relabel half cross).halfEdgeDataEquiv_crossing (cross c) s
    have hov : (D.relabel half cross).isOver (cross c) s = D.isOver c s := by
      simp [PDCode.isOver_def, OrientedPDCode.relabel_toPDCode, PDCode.relabel_overPair]
    simp only [OrientedPDCode.outgoingHalfEdgeDataEquiv_apply, hval, h1, h2, hov]
  simp only [Equiv.trans_apply, finCongr_refl, Equiv.refl_apply, hdata]
  have hp := (gaussCodeOfEquiv_partner_val_eq D e i ((D.gaussCodeOfEquiv e).partner.val i)).mp rfl
  exact ⟨congrArg cross hp.1, hp.2⟩

/-- Long free-knot class of a based oriented Gauss code. -/
def gaussShadowLongFreeKnot (G : BasedOrientedGaussCode n) : LongFreeKnot :=
  LongFreeKnot.mk (gaussShadow G)

/-- Compact oriented free-knot class of a based oriented Gauss code. -/
def gaussShadowOrientedFreeKnot (G : BasedOrientedGaussCode n) : OrientedFreeKnot :=
  OrientedFreeKnot.mk (gaussShadow G)

/-- Compact unoriented free-knot class of a based oriented Gauss code. -/
def gaussShadowFreeKnot (G : BasedOrientedGaussCode n) : FreeKnot :=
  FreeKnot.mk (gaussShadow G)

/-- Definitional characterization of `gaussShadowLongFreeKnot`. -/
theorem gaussShadowLongFreeKnot_def (G : BasedOrientedGaussCode n) :
    gaussShadowLongFreeKnot G = LongFreeKnot.mk (gaussShadow G) := (rfl)

/-- Definitional characterization of `gaussShadowOrientedFreeKnot`. -/
theorem gaussShadowOrientedFreeKnot_def (G : BasedOrientedGaussCode n) :
    gaussShadowOrientedFreeKnot G = OrientedFreeKnot.mk (gaussShadow G) := (rfl)

/-- Definitional characterization of `gaussShadowFreeKnot`. -/
theorem gaussShadowFreeKnot_def (G : BasedOrientedGaussCode n) :
    gaussShadowFreeKnot G = FreeKnot.mk (gaussShadow G) := (rfl)

private theorem longFreeKnot_mk_empty :
    LongFreeKnot.mk LongFreeKnotDiagram.empty = LongFreeKnot.unknot := by
  have hmul : ∀ K : LongFreeKnot, LongFreeKnot.mk LongFreeKnotDiagram.empty * K = K :=
    fun K ↦ K.inductionOn fun d ↦ by
      rw [← LongFreeKnot.mk_append, LongFreeKnotDiagram.empty_append]
  rw [← mul_one (LongFreeKnot.mk LongFreeKnotDiagram.empty), hmul 1, LongFreeKnot.one_eq_unknot]

private theorem freeKnot_mk_empty :
    FreeKnot.mk LongFreeKnotDiagram.empty = FreeKnot.unknot := by
  rw [← LongFreeKnot.toFreeKnot_mk, longFreeKnot_mk_empty, LongFreeKnot.toFreeKnot_unknot]

@[simp]
theorem gaussShadowLongFreeKnot_empty :
    gaussShadowLongFreeKnot BasedOrientedGaussCode.empty = LongFreeKnot.unknot := by
  rw [gaussShadowLongFreeKnot_def, gaussShadow_empty, longFreeKnot_mk_empty]

@[simp]
theorem gaussShadowLongFreeKnot_mirror (G : BasedOrientedGaussCode n) :
    gaussShadowLongFreeKnot G.mirror = gaussShadowLongFreeKnot G := by
  rw [gaussShadowLongFreeKnot_def, gaussShadowLongFreeKnot_def, gaussShadow_mirror]

@[simp]
theorem gaussShadowLongFreeKnot_relabel (G : BasedOrientedGaussCode n) (e : Fin n ≃ Fin n) :
    gaussShadowLongFreeKnot (G.relabel e) = gaussShadowLongFreeKnot G := by
  rw [gaussShadowLongFreeKnot_def, gaussShadowLongFreeKnot_def, gaussShadow_relabel]

@[simp]
theorem gaussShadowLongFreeKnot_reverse (G : BasedOrientedGaussCode n) :
    gaussShadowLongFreeKnot G.reverse = (gaussShadowLongFreeKnot G).reverse := by
  rw [gaussShadowLongFreeKnot_def, gaussShadowLongFreeKnot_def, gaussShadow_reverse,
    LongFreeKnot.reverse_mk]

@[simp]
theorem gaussShadowOrientedFreeKnot_rotateBasepoint (G : BasedOrientedGaussCode n) :
    gaussShadowOrientedFreeKnot (BasedOrientedGaussCode.rotateBasepoint n G) =
      gaussShadowOrientedFreeKnot G := by
  rw [gaussShadowOrientedFreeKnot_def, gaussShadowOrientedFreeKnot_def,
    gaussShadow_rotateBasepoint, OrientedFreeKnot.mk_cyclicShift]

@[simp]
theorem gaussShadowOrientedFreeKnot_reverse (G : BasedOrientedGaussCode n) :
    gaussShadowOrientedFreeKnot G.reverse = (gaussShadowOrientedFreeKnot G).reverse := by
  rw [gaussShadowOrientedFreeKnot_def, gaussShadowOrientedFreeKnot_def, gaussShadow_reverse,
    OrientedFreeKnot.reverse_mk]

@[simp]
theorem gaussShadowFreeKnot_rotateBasepoint (G : BasedOrientedGaussCode n) :
    gaussShadowFreeKnot (BasedOrientedGaussCode.rotateBasepoint n G) = gaussShadowFreeKnot G := by
  rw [gaussShadowFreeKnot_def, gaussShadowFreeKnot_def, gaussShadow_rotateBasepoint,
    FreeKnot.mk_cyclicShift]

@[simp]
theorem gaussShadowFreeKnot_reverse (G : BasedOrientedGaussCode n) :
    gaussShadowFreeKnot G.reverse = gaussShadowFreeKnot G := by
  rw [gaussShadowFreeKnot_def, gaussShadowFreeKnot_def, gaussShadow_reverse, FreeKnot.mk_reverse]

/-- Descent of `gaussShadowOrientedFreeKnot` to unbased oriented Gauss codes. -/
def orientedGaussCodeToOrientedFreeKnot (G : OrientedGaussCode n) : OrientedFreeKnot :=
  OrientedGaussCode.lift gaussShadowOrientedFreeKnot
    (fun D ↦ gaussShadowOrientedFreeKnot_rotateBasepoint D) G

/-- Descent of `gaussShadowFreeKnot` to unbased oriented Gauss codes. -/
def orientedGaussCodeToFreeKnot (G : OrientedGaussCode n) : FreeKnot :=
  OrientedGaussCode.lift gaussShadowFreeKnot
    (fun D ↦ gaussShadowFreeKnot_rotateBasepoint D) G

@[simp]
theorem orientedGaussCodeToOrientedFreeKnot_forgetBasepoint (G : BasedOrientedGaussCode n) :
    orientedGaussCodeToOrientedFreeKnot G.forgetBasepoint = gaussShadowOrientedFreeKnot G :=
  OrientedGaussCode.lift_forgetBasepoint _ _ G

@[simp]
theorem orientedGaussCodeToFreeKnot_forgetBasepoint (G : BasedOrientedGaussCode n) :
    orientedGaussCodeToFreeKnot G.forgetBasepoint = gaussShadowFreeKnot G :=
  OrientedGaussCode.lift_forgetBasepoint _ _ G

@[simp]
theorem orientedGaussCodeToFreeKnot_mirror (G : OrientedGaussCode n) :
    orientedGaussCodeToFreeKnot G.mirror = orientedGaussCodeToFreeKnot G :=
  G.inductionOn fun D ↦ by
    rw [OrientedGaussCode.mirror_forgetBasepoint, orientedGaussCodeToFreeKnot_forgetBasepoint,
      orientedGaussCodeToFreeKnot_forgetBasepoint, gaussShadowFreeKnot_def,
      gaussShadowFreeKnot_def, gaussShadow_mirror]

@[simp]
theorem orientedGaussCodeToFreeKnot_reverse (G : OrientedGaussCode n) :
    orientedGaussCodeToFreeKnot G.reverse = orientedGaussCodeToFreeKnot G :=
  G.inductionOn fun D ↦ by
    rw [OrientedGaussCode.reverse_forgetBasepoint, orientedGaussCodeToFreeKnot_forgetBasepoint,
      orientedGaussCodeToFreeKnot_forgetBasepoint, gaussShadowFreeKnot_reverse]

/-- Compact oriented free-knot class of an oriented PD-code along an outgoing numbering `e`. -/
def orientedPDGaussOrientedFreeKnot (D : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) : OrientedFreeKnot :=
  OrientedFreeKnot.mk (orientedPDGaussShadow D e)

/-- Compact unoriented free-knot class of an oriented PD-code along an outgoing numbering `e`. -/
def orientedPDGaussFreeKnot (D : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) : FreeKnot :=
  FreeKnot.mk (orientedPDGaussShadow D e)

/-- Definitional characterization of `orientedPDGaussOrientedFreeKnot`. -/
theorem orientedPDGaussOrientedFreeKnot_def (D : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) :
    orientedPDGaussOrientedFreeKnot D e = OrientedFreeKnot.mk (orientedPDGaussShadow D e) := (rfl)

/-- Definitional characterization of `orientedPDGaussFreeKnot`. -/
theorem orientedPDGaussFreeKnot_def (D : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) :
    orientedPDGaussFreeKnot D e = FreeKnot.mk (orientedPDGaussShadow D e) := (rfl)

private lemma cyclic_traversal_eq_finRotate_pow {D : OrientedPDCode n}
    {e₁ e₂ : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}}
    (he₁ : ∀ i, e₁ (finRotate _ i) = D.componentPermOutgoing (e₁ i))
    (he₂ : ∀ i, e₂ (finRotate _ i) = D.componentPermOutgoing (e₂ i)) :
    ∃ k : ℕ, e₂ = (finRotate (2 * n) ^ k).trans e₁ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, Equiv.ext fun i ↦ Fin.elim0 i⟩
  · have hpos : 0 < 2 * n := by omega
    let z : Fin (2 * n) := ⟨0, hpos⟩
    let k : Fin (2 * n) := e₁.symm (e₂ z)
    have hpow₁ (t : ℕ) (x : Fin (2 * n)) :
        e₁ ((finRotate (2 * n) ^ t) x) = (D.componentPermOutgoing ^ t) (e₁ x) := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, he₁, ih, pow_succ', Equiv.Perm.mul_apply]
    have hpow₂ (t : ℕ) (x : Fin (2 * n)) :
        e₂ ((finRotate (2 * n) ^ t) x) = (D.componentPermOutgoing ^ t) (e₂ x) := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, he₂, ih, pow_succ', Equiv.Perm.mul_apply]
    have hfin_pow (t : ℕ) (x : Fin (2 * n)) :
        ((finRotate (2 * n) ^ t) x : ℕ) = (x.val + t) % (2 * n) := by
      induction t with
      | zero => simp [Nat.mod_eq_of_lt x.isLt]
      | succ t ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        have hrot : ∀ y : Fin (2 * n), (finRotate (2 * n) y : ℕ) = (y.val + 1) % (2 * n) := by
          intro y
          have : NeZero (2 * n) := ⟨by omega⟩
          rw [finRotate_apply]
          simp [Fin.val_add]
        rw [hrot, ih, Nat.mod_add_mod, Nat.add_assoc]
    refine ⟨k.val, Equiv.ext fun i ↦ ?_⟩
    have hi : i = (finRotate (2 * n) ^ i.val) z := by
      apply Fin.ext
      rw [hfin_pow]
      simp [z, Nat.mod_eq_of_lt i.isLt]
    have hik : (finRotate (2 * n) ^ k.val) i = (finRotate (2 * n) ^ i.val) k := by
      apply Fin.ext
      rw [hfin_pow, hfin_pow, Nat.add_comm]
    rw [Equiv.trans_apply, hik, hpow₁, Equiv.apply_symm_apply, ← hpow₂, ← hi]

/-- **Cyclic-traversal independence in `OrientedFreeKnot` and `FreeKnot`**: any two cyclic
traversals `e₁, e₂` of an oriented PD-code `D` differ by a power of `finRotate (2 * n)` and
therefore induce the exact same compact oriented and compact unoriented free knots. -/
theorem orientedPDGaussFreeKnot_eq_of_cyclic (D : OrientedPDCode n)
    {e₁ e₂ : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}}
    (he₁ : ∀ i, e₁ (finRotate _ i) = D.componentPermOutgoing (e₁ i))
    (he₂ : ∀ i, e₂ (finRotate _ i) = D.componentPermOutgoing (e₂ i)) :
    orientedPDGaussOrientedFreeKnot D e₁ = orientedPDGaussOrientedFreeKnot D e₂ ∧
      orientedPDGaussFreeKnot D e₁ = orientedPDGaussFreeKnot D e₂ := by
  obtain ⟨k, rfl⟩ := cyclic_traversal_eq_finRotate_pow he₁ he₂
  have hshift : ∀ t : ℕ,
      orientedPDGaussOrientedFreeKnot D ((finRotate (2 * n) ^ t).trans e₁) =
        orientedPDGaussOrientedFreeKnot D e₁ := by
    intro t
    induction t with
    | zero =>
      simp only [pow_zero]
      congr 1
    | succ t ih =>
      have htrans : (finRotate (2 * n) ^ (t + 1)).trans e₁ =
          (finRotate (2 * n)).trans ((finRotate (2 * n) ^ t).trans e₁) := by
        ext x
        simp [pow_succ, Equiv.Perm.mul_apply]
      rw [htrans, orientedPDGaussOrientedFreeKnot_def, orientedPDGaussShadow_finRotate,
        OrientedFreeKnot.mk_cyclicShift, ← orientedPDGaussOrientedFreeKnot_def, ih]
  have hor := (hshift k).symm
  refine ⟨hor, ?_⟩
  simpa only [orientedPDGaussFreeKnot_def, orientedPDGaussOrientedFreeKnot_def,
    OrientedFreeKnot.toFreeKnot_mk] using congrArg OrientedFreeKnot.toFreeKnot hor

end GaussShadowProjection

/-! ### 2. Reversal Symmetry, Involutivity, and Grid-Transpose Free-Knot Bridge -/

section ReversalAndGridTranspose

/-- Bidirectional reversal symmetry for elementary first Reidemeister steps. -/
theorem r1Step_reverse_iff {n : ℕ} {p : PerfectMatching (Fin (2 * n))}
    {q : PerfectMatching (Fin (2 * (n + 1)))} :
    R1Step (FreeKnotMatching.reverse p) (FreeKnotMatching.reverse q) ↔ R1Step p q :=
  ⟨fun h ↦ by simpa only [FreeKnotMatching.reverse_reverse] using h.reverse, R1Step.reverse⟩

/-- Bidirectional reversal symmetry for elementary second Reidemeister steps. -/
theorem r2Step_reverse_iff {n : ℕ} {p : PerfectMatching (Fin (2 * n))}
    {q : PerfectMatching (Fin (2 * (n + 2)))} :
    R2Step (FreeKnotMatching.reverse p) (FreeKnotMatching.reverse q) ↔ R2Step p q :=
  ⟨fun h ↦ by simpa only [FreeKnotMatching.reverse_reverse] using h.reverse, R2Step.reverse⟩

/-- Bidirectional reversal symmetry for elementary third Reidemeister steps. -/
theorem r3Step_reverse_iff {n : ℕ} {p q : PerfectMatching (Fin (2 * n))} :
    R3Step (FreeKnotMatching.reverse p) (FreeKnotMatching.reverse q) ↔ R3Step p q :=
  ⟨fun h ↦ by simpa only [FreeKnotMatching.reverse_reverse] using h.reverse, R3Step.reverse⟩

/-- Bidirectional reversal symmetry for elementary long free-knot Reidemeister steps. -/
theorem longFreeKnotStep_reverse_iff {d₁ d₂ : LongFreeKnotDiagram} :
    LongFreeKnotStep d₁.reverse d₂.reverse ↔ LongFreeKnotStep d₁ d₂ :=
  ⟨fun h ↦ by simpa only [LongFreeKnotDiagram.reverse_reverse] using h.reverse,
    LongFreeKnotStep.reverse⟩

/-- Reversal symmetry and involutivity of elementary long free-knot Reidemeister steps on
`LongFreeKnotDiagram`. -/
theorem longFreeKnotStep_reverse_involutive_simp (d₁ d₂ : LongFreeKnotDiagram) :
    (LongFreeKnotStep d₁.reverse d₂.reverse ↔ LongFreeKnotStep d₁ d₂) ∧
      d₁.reverse.reverse = d₁ :=
  ⟨longFreeKnotStep_reverse_iff, d₁.reverse_reverse⟩

/-- Bidirectional reversal symmetry for long free-knot Reidemeister equivalence. -/
theorem longFreeKnotEquiv_reverse_iff {d₁ d₂ : LongFreeKnotDiagram} :
    LongFreeKnotEquiv d₁.reverse d₂.reverse ↔ LongFreeKnotEquiv d₁ d₂ :=
  ⟨fun h ↦ by simpa only [LongFreeKnotDiagram.reverse_reverse] using h.reverse,
    LongFreeKnotEquiv.reverse⟩

private lemma sigma_matching_eq {m k : ℕ} (h : m = k) {p : PerfectMatching (Fin (2 * m))}
    {q : PerfectMatching (Fin (2 * k))}
    (hpq : ∀ i : Fin (2 * m),
      Fin.cast (congrArg (2 * ·) h) (p.val i) = q.val (Fin.cast (congrArg (2 * ·) h) i)) :
    (⟨m, p⟩ : LongFreeKnotDiagram) = ⟨k, q⟩ := by
  subst h
  congr 1
  exact Subtype.ext (Equiv.ext hpq)

/-- **Grid-transpose to free-knot reversal bridge**: the free-knot chord diagram of the diagonal
reflection `G.transpose` started at column `G.X c₀` is the exact orientation reversal of the
free-knot chord diagram of `G` started at `c₀`. -/
theorem gridDiagram_transpose_gaussShadow_eq_reverse {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (c₀ : Fin n) :
    gaussShadow ((G.isKnot_transpose.mpr hG).gaussCode (G.X c₀)) =
      (gaussShadow (hG.gaussCode c₀)).reverse := by
  rw [gaussShadow_def, gaussShadow_def, LongFreeKnotDiagram.reverse_mk]
  refine sigma_matching_eq (gridDiagram_card_crossings_transpose G) fun i ↦ ?_
  rw [gridDiagram_gaussCode_transpose_partner hG c₀ i, FreeKnotMatching.reverse_val_apply]

/-- The compact oriented and compact unoriented free-knot classes of a knot grid diagram `G` do not
depend on the base column `c₀`. -/
theorem gridDiagram_baseColumn_indep_freeKnot {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (c₀ c₁ : Fin n) :
    gaussShadowOrientedFreeKnot (hG.gaussCode c₁) =
        gaussShadowOrientedFreeKnot (hG.gaussCode c₀) ∧
      gaussShadowFreeKnot (hG.gaussCode c₁) = gaussShadowFreeKnot (hG.gaussCode c₀) := by
  obtain ⟨k, e, hcode⟩ := hG.exists_gaussCode_eq_relabel_rotateBasepoint_pow c₀ c₁
  have hsh : gaussShadow (hG.gaussCode c₁) =
      (LongFreeKnotDiagram.cyclicShift^[k]) (gaussShadow (hG.gaussCode c₀)) := by
    rw [hcode, gaussShadow_relabel, gaussShadow_rotateBasepoint_pow]
  have hor : gaussShadowOrientedFreeKnot (hG.gaussCode c₁) =
      gaussShadowOrientedFreeKnot (hG.gaussCode c₀) := by
    rw [gaussShadowOrientedFreeKnot_def, gaussShadowOrientedFreeKnot_def, hsh]
    generalize gaussShadow (hG.gaussCode c₀) = d
    clear hcode hsh e
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', OrientedFreeKnot.mk_cyclicShift, ih]
  refine ⟨hor, ?_⟩
  simpa only [gaussShadowFreeKnot_def, gaussShadowOrientedFreeKnot_def,
    OrientedFreeKnot.toFreeKnot_mk] using congrArg OrientedFreeKnot.toFreeKnot hor

/-- **Grid-transpose free-knot theorem**: for every knot grid diagram `G` and any base columns
`c₀, c₁`, diagonal reflection `G.transpose` reverses the compact oriented free knot and preserves
the compact unoriented free knot. -/
theorem gridDiagram_transpose_freeKnot_compat {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (c₀ c₁ : Fin n) :
    gaussShadowOrientedFreeKnot ((G.isKnot_transpose.mpr hG).gaussCode c₁) =
        (gaussShadowOrientedFreeKnot (hG.gaussCode c₀)).reverse ∧
      gaussShadowFreeKnot ((G.isKnot_transpose.mpr hG).gaussCode c₁) =
        gaussShadowFreeKnot (hG.gaussCode c₀) := by
  have hbase := gridDiagram_baseColumn_indep_freeKnot (G.isKnot_transpose.mpr hG) (G.X c₀) c₁
  have hor : gaussShadowOrientedFreeKnot ((G.isKnot_transpose.mpr hG).gaussCode c₁) =
      (gaussShadowOrientedFreeKnot (hG.gaussCode c₀)).reverse := by
    rw [hbase.1, gaussShadowOrientedFreeKnot_def,
      gridDiagram_transpose_gaussShadow_eq_reverse hG c₀, ← OrientedFreeKnot.reverse_mk,
      ← gaussShadowOrientedFreeKnot_def]
  refine ⟨hor, ?_⟩
  rw [hbase.2, gaussShadowFreeKnot_def, gridDiagram_transpose_gaussShadow_eq_reverse hG c₀,
    FreeKnot.mk_reverse, ← gaussShadowFreeKnot_def]

end ReversalAndGridTranspose

/-! ### 3. R1, R2, and R3 Append Congruence on Gauss Shadows -/

section AppendCongruence

variable {m n : ℕ}

/-- Left concatenation by a based oriented Gauss shadow preserves elementary `R1Step` moves. -/
theorem gaussShadow_r1Step_append_left (G : BasedOrientedGaussCode m)
    {p : PerfectMatching (Fin (2 * n))} {q : PerfectMatching (Fin (2 * (n + 1)))}
    (h : R1Step p q) :
    R1Step (FreeKnotMatching.append G.partner p)
        (FreeKnotMatching.append (n := m) G.partner q) ∧
      LongFreeKnotStep ((gaussShadow G).append ⟨n, p⟩) ((gaussShadow G).append ⟨n + 1, q⟩) := by
  have h1 :
      R1Step (FreeKnotMatching.append G.partner p)
        (FreeKnotMatching.append (n := m) G.partner q) :=
    h.append_left G.partner
  refine ⟨h1, ?_⟩
  rw [gaussShadow_def, LongFreeKnotDiagram.append_mk, LongFreeKnotDiagram.append_mk]
  exact LongFreeKnotStep.r1 h1

/-- Left concatenation by a based oriented Gauss shadow preserves elementary `R2Step` moves. -/
theorem gaussShadow_r2Step_append_left (G : BasedOrientedGaussCode m)
    {p : PerfectMatching (Fin (2 * n))} {q : PerfectMatching (Fin (2 * (n + 2)))}
    (h : R2Step p q) :
    R2Step (FreeKnotMatching.append G.partner p)
        (FreeKnotMatching.append (n := m) G.partner q) ∧
      LongFreeKnotStep ((gaussShadow G).append ⟨n, p⟩) ((gaussShadow G).append ⟨n + 2, q⟩) := by
  have h2 :
      R2Step (FreeKnotMatching.append G.partner p)
        (FreeKnotMatching.append (n := m) G.partner q) :=
    h.append_left G.partner
  refine ⟨h2, ?_⟩
  rw [gaussShadow_def, LongFreeKnotDiagram.append_mk, LongFreeKnotDiagram.append_mk]
  exact LongFreeKnotStep.r2 h2

/-- Left concatenation by a based oriented Gauss shadow preserves elementary `R3Step` moves. -/
theorem gaussShadow_r3Step_append_left (G : BasedOrientedGaussCode m)
    {p q : PerfectMatching (Fin (2 * n))} (h : R3Step p q) :
    R3Step (FreeKnotMatching.append G.partner p) (FreeKnotMatching.append G.partner q) ∧
      LongFreeKnotStep ((gaussShadow G).append ⟨n, p⟩) ((gaussShadow G).append ⟨n, q⟩) := by
  have h3 :
      R3Step (FreeKnotMatching.append G.partner p) (FreeKnotMatching.append G.partner q) :=
    h.append_left G.partner
  refine ⟨h3, ?_⟩
  rw [gaussShadow_def, LongFreeKnotDiagram.append_mk, LongFreeKnotDiagram.append_mk]
  exact LongFreeKnotStep.r3 h3

/-- **R1/R2/R3 append congruence on Gauss shadows**: concatenating any based oriented Gauss shadow
`gaussShadow G` on either the left or the right preserves every elementary long free-knot
Reidemeister step (`R1Step`, `R2Step`, `R3Step`). -/
theorem gaussShadow_r1r2r3_append_congruence (G : BasedOrientedGaussCode m)
    {d₁ d₂ : LongFreeKnotDiagram} (h : LongFreeKnotStep d₁ d₂) :
    LongFreeKnotStep ((gaussShadow G).append d₁) ((gaussShadow G).append d₂) ∧
      LongFreeKnotStep (d₁.append (gaussShadow G)) (d₂.append (gaussShadow G)) := by
  refine ⟨?_, ?_⟩
  · cases h with
    | r1 h1 => exact (gaussShadow_r1Step_append_left G h1).2
    | r2 h2 => exact (gaussShadow_r2Step_append_left G h2).2
    | r3 h3 => exact (gaussShadow_r3Step_append_left G h3).2
  · exact h.append_right (gaussShadow G)

/-- Append congruence specialized to the PD-code traversal shadow `orientedPDGaussShadow D e`. -/
theorem orientedPDGaussShadow_append_congruence (D : OrientedPDCode m)
    (e : Fin (2 * m) ≃ {h : Fin (4 * m) // D.orientation h = true})
    {d₁ d₂ : LongFreeKnotDiagram} (h : LongFreeKnotStep d₁ d₂) :
    LongFreeKnotStep ((orientedPDGaussShadow D e).append d₁)
        ((orientedPDGaussShadow D e).append d₂) ∧
      LongFreeKnotStep (d₁.append (orientedPDGaussShadow D e))
        (d₂.append (orientedPDGaussShadow D e)) :=
  gaussShadow_r1r2r3_append_congruence (D.gaussCodeOfEquiv e) h

/-- Multi-step Reidemeister equivalence congruence for concatenating Gauss shadows with arbitrary
long free-knot diagrams, descending to connected-sum multiplication in `LongFreeKnot`. -/
theorem gaussShadow_longFreeKnotEquiv_append_compat (G : BasedOrientedGaussCode m)
    {d₁ d₂ : LongFreeKnotDiagram} (h : LongFreeKnotEquiv d₁ d₂) :
    LongFreeKnotEquiv ((gaussShadow G).append d₁) ((gaussShadow G).append d₂) ∧
      LongFreeKnot.mk ((gaussShadow G).append d₁) =
        gaussShadowLongFreeKnot G * LongFreeKnot.mk d₂ := by
  have heq : LongFreeKnotEquiv ((gaussShadow G).append d₁) ((gaussShadow G).append d₂) :=
    (LongFreeKnotEquiv.refl _).append h
  refine ⟨heq, ?_⟩
  rw [LongFreeKnot.mk_eq_iff.mpr heq, LongFreeKnot.mk_append, gaussShadowLongFreeKnot_def]

end AppendCongruence

/-! ### 4. Concrete Unknot, Positive-Kink, and Trefoil-Grid Free-Knot Witnesses -/

section Witnesses

/-- Every `(n + 2) × (n + 2)` unknot grid diagram projects to the empty chord diagram and the
trivial long, oriented, and unoriented free knots. -/
theorem unknotGrid_freeKnot_witness (n : ℕ) (c₀ : Fin (n + 2)) :
    gaussShadow ((GridDiagram.isKnot_unknot n).gaussCode c₀) = LongFreeKnotDiagram.empty ∧
      gaussShadowLongFreeKnot ((GridDiagram.isKnot_unknot n).gaussCode c₀) =
        LongFreeKnot.unknot ∧
      gaussShadowFreeKnot ((GridDiagram.isKnot_unknot n).gaussCode c₀) = FreeKnot.unknot := by
  have hs : gaussShadow ((GridDiagram.isKnot_unknot n).gaussCode c₀) =
      LongFreeKnotDiagram.empty := by
    have hcard : (GridDiagram.unknot n).crossings.card = 0 := GridDiagram.card_crossings_unknot n
    rw [gaussShadow_def, LongFreeKnotDiagram.empty_eq]
    refine sigma_matching_eq hcard fun i ↦ ?_
    exact Fin.elim0 (Fin.cast (congrArg (2 * ·) hcard) i)
  refine ⟨hs, ?_, ?_⟩
  · rw [gaussShadowLongFreeKnot_def, hs, longFreeKnot_mk_empty]
  · rw [gaussShadowFreeKnot_def, hs, freeKnot_mk_empty]

/-- The `1`-crossing positive kink Gauss code projects to `⟨1, oneChordMatching⟩`, which relates to
the empty chord diagram by a single `R1Step` and therefore represents `LongFreeKnot.unknot`. -/
theorem positiveKink_freeKnot_r1_witness :
    gaussShadow BasedOrientedGaussCode.positiveKink = ⟨1, oneChordMatching⟩ ∧
      LongFreeKnotStep LongFreeKnotDiagram.empty
        (gaussShadow BasedOrientedGaussCode.positiveKink) ∧
      gaussShadowLongFreeKnot BasedOrientedGaussCode.positiveKink = LongFreeKnot.unknot := by
  have hs : gaussShadow BasedOrientedGaussCode.positiveKink = ⟨1, oneChordMatching⟩ := by
    rw [gaussShadow_def]
    congr 1
    refine Subtype.ext (Equiv.ext fun i ↦ ?_)
    have hne := BasedOrientedGaussCode.positiveKink.partner.apply_ne i
    rw [oneChordMatching_val]
    fin_cases i
    · have h0 : BasedOrientedGaussCode.positiveKink.partner.val 0 ≠ 0 := hne
      match hv : BasedOrientedGaussCode.positiveKink.partner.val 0 with
      | ⟨0, _⟩ => exact absurd hv h0
      | ⟨1, _⟩ => rfl
    · have h1 : BasedOrientedGaussCode.positiveKink.partner.val 1 ≠ 1 := hne
      match hv : BasedOrientedGaussCode.positiveKink.partner.val 1 with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => exact absurd hv h1
  have hstep : LongFreeKnotStep LongFreeKnotDiagram.empty
      (gaussShadow BasedOrientedGaussCode.positiveKink) := by
    rw [LongFreeKnotDiagram.empty_eq, hs]
    exact LongFreeKnotStep.r1 r1Step_empty_oneChord
  refine ⟨hs, hstep, ?_⟩
  rw [gaussShadowLongFreeKnot_def, ← longFreeKnot_mk_empty]
  exact (LongFreeKnot.mk_eq_iff.mpr (LongFreeKnotEquiv.of_step hstep)).symm

private lemma trefoilMatching_cyclicShift :
    trefoilMatching.cyclicShift = trefoilMatching := by
  refine Subtype.ext (Equiv.ext fun i ↦ ?_)
  rw [PerfectMatching.cyclicShift_val_apply, trefoilMatching_val]
  fin_cases i <;> decide

private lemma trefoilMatching_reverse :
    FreeKnotMatching.reverse trefoilMatching = trefoilMatching := by
  refine Subtype.ext (Equiv.ext fun i ↦ ?_)
  rw [FreeKnotMatching.reverse_val_apply, trefoilMatching_val]
  fin_cases i <;> decide

private lemma torusLink12_componentPerm_apply (x : Fin (1 + 1 + (2 + 1))) :
    (GridDiagram.torusLink 1 2).componentPerm x = x + 2 := by
  rw [GridDiagram.componentPerm_apply]
  have hO : (GridDiagram.torusLink 1 2).O x = x := GridDiagram.torusLink_O_apply 1 2 x
  rw [hO]
  apply (GridDiagram.torusLink 1 2).X.toPerm.injective
  change (GridDiagram.torusLink 1 2).X ((GridDiagram.torusLink 1 2).X.transpose x) =
    (GridDiagram.torusLink 1 2).X (x + 2)
  rw [(GridDiagram.torusLink 1 2).X.apply_transpose_apply]
  apply Fin.ext
  rw [GridDiagram.torusLink_X_val]
  fin_cases x <;> decide

private lemma torusLink12_traversalIndex_2 :
    GridDiagram.isKnot_torusLink_one_two.traversalIndex 0 2 = 1 := by
  rw [GridDiagram.isKnot_torusLink_one_two.traversalIndex_eq_iff (by decide), pow_one,
    torusLink12_componentPerm_apply]
  decide

private lemma torusLink12_traversalIndex_1 :
    GridDiagram.isKnot_torusLink_one_two.traversalIndex 0 1 = 3 := by
  rw [GridDiagram.isKnot_torusLink_one_two.traversalIndex_eq_iff (by decide)]
  simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, torusLink12_componentPerm_apply]
  decide

private lemma torusLink12_traversalIndex_3 :
    GridDiagram.isKnot_torusLink_one_two.traversalIndex 0 3 = 4 := by
  rw [GridDiagram.isKnot_torusLink_one_two.traversalIndex_eq_iff (by decide)]
  simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, torusLink12_componentPerm_apply]
  decide

private lemma torusLink12_visitEquiv_strictMono_aux {m : ℕ} {G : GridDiagram m} (hG : G.IsKnot)
    (c₀ : Fin m) (ψ : Fin (2 * G.crossings.card) ≃ G.crossings × Bool)
    (hψ : StrictMono fun j ↦ hG.visitTime c₀ (ψ j)) :
    hG.visitEquiv c₀ = ψ := by
  have hrange : range (hG.visitTime c₀ ∘ hG.visitEquiv c₀) = range (hG.visitTime c₀ ∘ ψ) := by
    rw [(hG.visitEquiv c₀).surjective.range_comp, ψ.surjective.range_comp]
  have hfun := ((hG.strictMono_visitTime_visitEquiv c₀).range_inj_of_wellFoundedLT hψ).1 hrange
  exact Equiv.ext fun j ↦ hG.visitTime_injective c₀ (congrFun hfun j)

private lemma gaussShadow_torusLink_one_two_zero :
    gaussShadow (GridDiagram.isKnot_torusLink_one_two.gaussCode 0) = ⟨3, trefoilMatching⟩ := by
  let G := GridDiagram.torusLink 1 2
  let hG : G.IsKnot := GridDiagram.isKnot_torusLink_one_two
  have hcross : G.crossings = {(1, 3), (2, 1), (3, 2)} := GridDiagram.crossings_torusLink_one_two
  have hcard : G.crossings.card = 3 := GridDiagram.card_crossings_torusLink_one_two
  let p13 : G.crossings := ⟨(1, 3), by rw [hcross]; decide⟩
  let p21 : G.crossings := ⟨(2, 1), by rw [hcross]; decide⟩
  let p32 : G.crossings := ⟨(3, 2), by rw [hcross]; decide⟩
  let v : Fin 6 → G.crossings × Bool
    | ⟨0, _⟩ => (p21, true)
    | ⟨1, _⟩ => (p32, false)
    | ⟨2, _⟩ => (p13, true)
    | ⟨3, _⟩ => (p21, false)
    | ⟨4, _⟩ => (p32, true)
    | ⟨5, _⟩ => (p13, false)
  let vInv : G.crossings × Bool → Fin 6 := fun u ↦
    if u.1.1 = (2, 1) then (if u.2 then 0 else 3)
    else if u.1.1 = (3, 2) then (if u.2 then 4 else 1)
    else (if u.2 then 2 else 5)
  let e6 : Fin 6 ≃ G.crossings × Bool :=
    { toFun := v
      invFun := vInv
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by
        rintro ⟨⟨p, hp⟩, b⟩
        rw [hcross] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> cases b <;> rfl }
  have hOtr (r : Fin 5) : G.O.transpose r = r := by
    simpa [G] using G.O.transpose_apply_apply r
  have hX (c : Fin 5) : (G.X c : ℕ) = (c.val + 3) % 5 := GridDiagram.torusLink_X_val 1 2 c
  have hvtime : ∀ i : Fin 6, hG.visitTime 0 (e6 i) =
      match i with
      | ⟨0, _⟩ => toLex (2, 1)
      | ⟨1, _⟩ => toLex (3, 1)
      | ⟨2, _⟩ => toLex (6, 1)
      | ⟨3, _⟩ => toLex (7, 1)
      | ⟨4, _⟩ => toLex (8, 1)
      | ⟨5, _⟩ => toLex (9, 2) := by
    intro i
    fin_cases i
    · simp only [e6, Equiv.coe_fn_mk, v, p21, GridDiagram.IsKnot.visitTime_true]
      rw [torusLink12_traversalIndex_2, hX]
      rfl
    · simp only [e6, Equiv.coe_fn_mk, v, p32, GridDiagram.IsKnot.visitTime_false, hOtr]
      rw [torusLink12_traversalIndex_2]
      rfl
    · simp only [e6, Equiv.coe_fn_mk, v, p13, GridDiagram.IsKnot.visitTime_true]
      rw [torusLink12_traversalIndex_1, hX]
      rfl
    · simp only [e6, Equiv.coe_fn_mk, v, p21, GridDiagram.IsKnot.visitTime_false, hOtr]
      rw [torusLink12_traversalIndex_1]
      rfl
    · simp only [e6, Equiv.coe_fn_mk, v, p32, GridDiagram.IsKnot.visitTime_true]
      rw [torusLink12_traversalIndex_3, hX]
      rfl
    · simp only [e6, Equiv.coe_fn_mk, v, p13, GridDiagram.IsKnot.visitTime_false, hOtr]
      rw [torusLink12_traversalIndex_3]
      rfl
  let hc : 2 * G.crossings.card = 6 := by rw [hcard]
  let ψ : Fin (2 * G.crossings.card) ≃ G.crossings × Bool := (finCongr hc).trans e6
  have hψ : StrictMono fun j ↦ hG.visitTime 0 (ψ j) := by
    intro a b hab
    have hab' : finCongr hc a < finCongr hc b := hab
    simp only [ψ, Equiv.trans_apply]
    generalize finCongr hc a = a' at hab' ⊢
    generalize finCongr hc b = b' at hab' ⊢
    rw [hvtime a', hvtime b']
    fin_cases a' <;> fin_cases b' <;>
      first | exact absurd hab' (by decide) | exact Prod.Lex.lt_iff.mpr (Or.inl (by decide))
  have hveq : hG.visitEquiv 0 = ψ := torusLink12_visitEquiv_strictMono_aux hG 0 ψ hψ
  rw [gaussShadow_def]
  refine sigma_matching_eq hcard fun i ↦ ?_
  have hp := hG.visitEquiv_gaussCode_partner 0 i
  rw [hveq] at hp
  simp only [ψ, Equiv.trans_apply, finCongr_apply] at hp
  have hpartner : ∀ x : Fin 6, e6 (trefoilMatching.val x) = ((e6 x).1, !(e6 x).2) := by
    intro x
    rw [trefoilMatching_val]
    fin_cases x <;> rfl
  apply e6.injective
  rw [hpartner]
  exact hp

/-- For every base column `c₀`, the Gauss shadow of the `5 × 5` trefoil grid `torusLink 1 2` is
identically `⟨3, trefoilMatching⟩`. -/
theorem gaussShadow_torusLink_one_two (c₀ : Fin (1 + 1 + (2 + 1))) :
    gaussShadow (GridDiagram.isKnot_torusLink_one_two.gaussCode c₀) = ⟨3, trefoilMatching⟩ := by
  obtain ⟨k, e, hcode⟩ :=
    GridDiagram.isKnot_torusLink_one_two.exists_gaussCode_eq_relabel_rotateBasepoint_pow 0 c₀
  rw [hcode, gaussShadow_relabel, gaussShadow_rotateBasepoint_pow,
    gaussShadow_torusLink_one_two_zero]
  clear hcode e
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, LongFreeKnotDiagram.cyclicShift_mk,
      trefoilMatching_cyclicShift]

/-- Reading the oriented PD-code `gridKnotOrientedPDCode hG c₀` of a knot grid diagram back along
its canonical outgoing equivalence recovers `gaussShadow (hG.gaussCode c₀)` identically. -/
@[simp]
theorem orientedPDGaussShadow_gridKnotOrientedPDCode {m : ℕ} {G : GridDiagram m} (hG : G.IsKnot)
    (c₀ : Fin m) :
    orientedPDGaussShadow (gridKnotOrientedPDCode hG c₀)
        (hG.gaussCode c₀).outgoingHalfEdgeEquiv =
      gaussShadow (hG.gaussCode c₀) :=
  orientedPDGaussShadow_toOrientedPDCode (hG.gaussCode c₀)

/-- **Trefoil Gauss-grid free-knot witness**: on the `5 × 5` trefoil grid `G = torusLink 1 2`,
both `G` and its diagonal reflection `G.transpose` (from arbitrary base columns `c₀, c₁`) have
writhe `-3`, project via both `gaussShadow` and `orientedPDGaussShadow` to `⟨3, trefoilMatching⟩`,
reduce to the trivial `LongFreeKnot.unknot` (via R3 and three R1 moves) and `FreeKnot.unknot`,
and are separated at the chord-diagram level from the `0`-crossing unknot grid and `1`-crossing
positive kink. -/
theorem trefoilGaussGrid_freeKnot_witness (c₀ c₁ : Fin (1 + 1 + (2 + 1))) :
    let G := GridDiagram.torusLink 1 2
    let hG : G.IsKnot := GridDiagram.isKnot_torusLink_one_two
    let hGt : G.transpose.IsKnot := G.isKnot_transpose.mpr hG
    let D := gridKnotOrientedPDCode hG c₀
    let e := (hG.gaussCode c₀).outgoingHalfEdgeEquiv
    gaussShadow (hG.gaussCode c₀) = ⟨3, trefoilMatching⟩ ∧
      orientedPDGaussShadow D e = ⟨3, trefoilMatching⟩ ∧
      gaussShadow (hGt.gaussCode c₁) = ⟨3, trefoilMatching⟩ ∧
      gaussShadowLongFreeKnot (hG.gaussCode c₀) = LongFreeKnot.unknot ∧
      gaussShadowFreeKnot (hGt.gaussCode c₁) = FreeKnot.unknot ∧
      (hG.gaussCode c₀).writhe = -3 ∧
      gaussShadow (hG.gaussCode c₀) ≠ LongFreeKnotDiagram.empty ∧
      gaussShadow (hG.gaussCode c₀) ≠ gaussShadow BasedOrientedGaussCode.positiveKink := by
  intro G hG hGt D e
  have hsh0 : gaussShadow (hG.gaussCode c₀) = ⟨3, trefoilMatching⟩ :=
    gaussShadow_torusLink_one_two c₀
  have hshT : gaussShadow (hGt.gaussCode c₁) = ⟨3, trefoilMatching⟩ := by
    obtain ⟨k, e', hcode⟩ := hGt.exists_gaussCode_eq_relabel_rotateBasepoint_pow (G.X c₀) c₁
    rw [hcode, gaussShadow_relabel, gaussShadow_rotateBasepoint_pow,
      gridDiagram_transpose_gaussShadow_eq_reverse hG c₀, hsh0, LongFreeKnotDiagram.reverse_mk,
      trefoilMatching_reverse]
    clear hcode e'
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, LongFreeKnotDiagram.cyclicShift_mk,
        trefoilMatching_cyclicShift]
  refine ⟨hsh0, ?_, hshT, ?_, ?_, GridDiagram.writhe_gaussCode_torusLink_one_two c₀, ?_, ?_⟩
  · exact (orientedPDGaussShadow_gridKnotOrientedPDCode hG c₀).trans hsh0
  · rw [gaussShadowLongFreeKnot_def, hsh0, trefoil_eq_unknot]
  · rw [gaussShadowFreeKnot_def, hshT, ← LongFreeKnot.toFreeKnot_mk, trefoil_eq_unknot,
      LongFreeKnot.toFreeKnot_unknot]
  · rw [hsh0, LongFreeKnotDiagram.empty_eq]
    intro h
    exact absurd (congrArg Sigma.fst h) (by decide)
  · rw [hsh0, positiveKink_freeKnot_r1_witness.1]
    intro h
    exact absurd (congrArg Sigma.fst h) (by decide)

end Witnesses

end KnotTheory.GridGaussFreeReidInterop
