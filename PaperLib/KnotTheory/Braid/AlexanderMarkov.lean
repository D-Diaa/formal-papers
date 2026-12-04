/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Meta.Megatheorem
public import TauCeti.Geometry.Polygon.DeltaMove
public import TauCeti.KnotTheory.GaussCode.Polygon.Reidemeister
public import TauCeti.KnotTheory.Markov.Closure
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Circle.Orientation
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Symmetry

import PaperLib.KnotTheory.Braid.BraidedDiagram
import PaperLib.KnotTheory.Braid.PlanarConnectivity
import PaperLib.KnotTheory.Braid.VogelMove
import Mathlib.Tactic.FinCases

/-!
# Reidemeister's Diagram Theorem, Alexander's Braiding Theorem, and Markov's Closure Theorem

Diagrammatic, polygonal, and braid-closure foundations for oriented links in 3-space:

1. **Base cases and trefoil symmetry separation**:
   - Crossingless unlinks `OrientedPDCode.unlink s` are Reidemeister equivalent iff they have the
     same component count (`PaperLib.OrientedPDCode.reidemeisterEquiv_unlink_iff_card_eq`), yielding
     the 0-crossing Alexander braiding base case
     (`PaperLib.OrientedPDCode.exists_braidWord_reidemeisterEquiv_closure_of_zero`).
   - Single-strand braid words determine Markov-equivalent bundled braids
     (`PaperLib.BraidWord.markovEquiv_of_one_strand`).
   - The right-handed trefoil diagram `TauCeti.rightHandedTrefoilPDCode` is orientation-reversible
     (`PaperLib.OrientedPDCode.reidemeisterEquiv_rightHandedTrefoilPDCode_reverse`) while chiral and
     nontrivial (`PaperLib.OrientedPDCode.rightHandedTrefoilPDCode_reversible_and_chiral`).
2. **Alexander's braiding theorem (proved unconditionally under standard Lean axioms)**:
   - `PaperLib.OrientedPDCode.exists_braidWord_reidemeisterEquiv_closure`: every nonempty planar
     oriented PD-code is Reidemeister equivalent to a closed braid (Alexander 1923; Yamada 1987;
     Vogel 1990), proved via connectivity reduction, Vogel's defect-decreasing Reidemeister-2 clasp
     move on the Seifert region tree, and braid-word extraction from directed-path Seifert diagrams.
3. **Reidemeister and Markov theorems**:
   - `PaperLib.SimplePolygon.combinatoriallyEquivalent_iff_reidemeisterEquiv`: combinatorial
     equivalence of simple polygons in 3-space iff Reidemeister equivalence of regular projections
     along nonzero viewing directions (Alexander–Briggs 1926/27; Reidemeister 1927).
   - `PaperLib.MarkovEquiv.of_reidemeisterEquiv_closure` and two-sided corollary
     `PaperLib.BraidWord.reidemeisterEquiv_closure_iff_markovEquiv` (Markov 1936; Birman 1974).

## Main results

* `PaperLib.OrientedPDCode.reidemeisterEquiv_unlink_replicate_true`
* `PaperLib.OrientedPDCode.reidemeisterEquiv_unlink_iff_card_eq`
* `PaperLib.OrientedPDCode.exists_braidWord_reidemeisterEquiv_closure_of_zero`
* `PaperLib.BraidWord.markovEquiv_of_one_strand`
* `PaperLib.OrientedPDCode.reidemeisterEquiv_rightHandedTrefoilPDCode_reverse`
* `PaperLib.OrientedPDCode.rightHandedTrefoilPDCode_reversible_and_chiral`
* `PaperLib.SimplePolygon.combinatoriallyEquivalent_iff_reidemeisterEquiv`
* `PaperLib.OrientedPDCode.exists_braidWord_reidemeisterEquiv_closure`
* `PaperLib.MarkovEquiv.of_reidemeisterEquiv_closure`
* `PaperLib.BraidWord.reidemeisterEquiv_closure_iff_markovEquiv`

## References

* J. W. Alexander, *A lemma on systems of knotted curves*, Proc. Natl. Acad. Sci. USA 9 (1923),
  93-95.
* J. W. Alexander and G. B. Briggs, *On types of knotted curves*, Ann. of Math. (2) 28 (1926/27),
  562-586.
* J. S. Birman, *Braids, Links, and Mapping Class Groups*, Annals of Mathematics Studies, vol. 82,
  Princeton University Press, Princeton, NJ, 1974, Theorem 2.3.
* A. A. Markov, *Über die freie Äquivalenz der geschlossenen Zöpfe*, Rec. Math. Moscou 1 (43)
  (1936), 73-78.
* K. Reidemeister, *Elementare Begründung der Knotentheorie*, Abh. Math. Sem. Univ. Hamburg 5
  (1927), 24-32.
* P. Vogel, *Representation of links by braids: a new algorithm*, Comment. Math. Helv. 65 (1990),
  104-113.
* S. Yamada, *The minimal number of Seifert circles equals the braid index of a link*, Invent.
  Math. 89 (1987), 347-356.
-/

public section

open TauCeti

/-! ### 1. Crossingless Alexander Base Case, Single-Strand Markov Base Case, and Trefoil Reversal -/

namespace PaperLib.OrientedPDCode

open TauCeti.OrientedPDCode

/-- Adjoining an oriented circle `o` to `unlink s` yields `unlink (o ::ₘ s)`. -/
@[simp]
theorem adjoinCircle_unlink (s : Multiset Bool) (o : Bool) :
    (unlink s).adjoinCircle o = unlink (o ::ₘ s) := by
  rw [eq_unlink ((unlink s).adjoinCircle o), crossinglessComponents_adjoinCircle,
    crossinglessComponents_unlink]

/-- Total component count of `unlink s` equals `s.card`. -/
@[simp]
theorem componentCount_unlink (s : Multiset Bool) :
    (unlink s).toPDCode.componentCount = s.card := by
  have horb : orbitCount (unlink s).toPDCode.componentPerm = 0 := by
    rw [orbitCount_def]; simp
  rw [PDCode.componentCount_eq, PDCode.crossingComponentCount_def, horb]
  simp only [Nat.zero_div, zero_add]
  rw [← (unlink s).card_crossinglessComponents, crossinglessComponents_unlink]

private lemma reidemeisterEquiv_unlink_aux :
    ∀ (k : ℕ) (s : Multiset Bool), Multiset.count false s = k →
      ReidemeisterEquiv (unlink s) (unlink (Multiset.replicate s.card true))
  | 0, s, hk => by
      have hs : s = Multiset.replicate s.card true :=
        Multiset.eq_replicate.mpr ⟨rfl, fun b hb ↦ by
          cases b
          · exact absurd (Multiset.count_pos.mpr hb) (by omega)
          · rfl⟩
      conv_lhs => rw [hs]
  | k + 1, s, hk => by
      have hf : false ∈ s := Multiset.count_pos.mp (by omega)
      let t : Multiset Bool := s.erase false
      have hs : s = false ::ₘ t := (Multiset.cons_erase hf).symm
      have hstep : ReidemeisterEquiv (unlink s) (unlink (true ::ₘ t)) := by
        rw [hs, ← adjoinCircle_unlink, ← adjoinCircle_unlink]
        exact reidemeisterEquiv_adjoinCircle_not (unlink t) false
      have hcount : Multiset.count false (true ::ₘ t) = k := by
        rw [Multiset.count_cons_of_ne (by decide)]
        have hc : Multiset.count false s = Multiset.count false t + 1 := by
          conv_lhs => rw [hs, Multiset.count_cons_self]
        omega
      have hcard : (true ::ₘ t).card = s.card := by
        rw [hs, Multiset.card_cons, Multiset.card_cons]
      exact hstep.trans (hcard ▸ reidemeisterEquiv_unlink_aux k (true ::ₘ t) hcount)

/-- Every crossingless oriented diagram `unlink s` is Reidemeister equivalent to
`unlink (Multiset.replicate s.card true)`. -/
theorem reidemeisterEquiv_unlink_replicate_true (s : Multiset Bool) :
    ReidemeisterEquiv (unlink s) (unlink (Multiset.replicate s.card true)) :=
  reidemeisterEquiv_unlink_aux (Multiset.count false s) s rfl

/-- Two crossingless oriented diagrams `unlink s₁` and `unlink s₂` are Reidemeister equivalent if
and only if `s₁.card = s₂.card`. -/
theorem reidemeisterEquiv_unlink_iff_card_eq (s₁ s₂ : Multiset Bool) :
    ReidemeisterEquiv (unlink s₁) (unlink s₂) ↔ s₁.card = s₂.card := by
  refine ⟨fun h ↦ ?_, fun hcard ↦ ?_⟩
  · have hc := h.componentCount_eq
    simpa only [componentCount_unlink] using hc
  · exact (reidemeisterEquiv_unlink_replicate_true s₁).trans
      (hcard ▸ (reidemeisterEquiv_unlink_replicate_true s₂).symm)

/-- Every 0-crossing oriented PD-code `D` is Reidemeister equivalent to the closure of the empty
braid word on `D.crossinglessComponentCount` strands. -/
theorem reidemeisterEquiv_closure_nil (D : OrientedPDCode 0) :
    ReidemeisterEquiv D (BraidWord.closure ([] : BraidWord D.crossinglessComponentCount)) := by
  rw [BraidWord.closure_nil, ← D.card_crossinglessComponents]
  conv_lhs => rw [eq_unlink D]
  exact reidemeisterEquiv_unlink_replicate_true D.crossinglessComponents

private lemma reidemeisterEquiv_closure_nil_of_eq {n : ℕ} (D : OrientedPDCode 0)
    (hn : D.crossinglessComponentCount = n) :
    ReidemeisterEquiv D (BraidWord.closure ([] : BraidWord n)) := by
  subst hn
  exact reidemeisterEquiv_closure_nil D

/-- **0-crossing Alexander braiding base case**: every nonempty 0-crossing oriented PD-code `D` is
Reidemeister equivalent to the closure of an empty braid word on `(k + 1)` strands. -/
theorem exists_braidWord_reidemeisterEquiv_closure_of_zero (D : OrientedPDCode 0)
    (hpos : 0 < D.toPDCode.componentCount) :
    ∃ (k : ℕ) (w : BraidWord (k + 1)), ReidemeisterEquiv D (BraidWord.closure w) := by
  have hc : D.toPDCode.componentCount = D.crossinglessComponentCount := by
    conv_lhs => rw [eq_unlink D, componentCount_unlink, D.card_crossinglessComponents]
  exact ⟨D.crossinglessComponentCount - 1, ([] : BraidWord (D.crossinglessComponentCount - 1 + 1)),
    reidemeisterEquiv_closure_nil_of_eq D (by omega)⟩

private def trefoilRevCross : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private def slotHalfTurn : Equiv.Perm (Fin 4) := (finRotate 4).trans (finRotate 4)

private def trefoilRevHalf : Equiv.Perm (Fin (4 * 3)) :=
  (PDCode.crossingSlotEquiv 3).permCongr (Equiv.prodCongr trefoilRevCross slotHalfTurn)

private lemma trefoilRevHalf_apply (j : Fin 3) (s : Fin 4) :
    trefoilRevHalf (PDCode.crossingSlotEquiv 3 (j, s)) =
      PDCode.crossingSlotEquiv 3 (trefoilRevCross j, s + 1 + 1) := by
  simp [trefoilRevHalf, slotHalfTurn]

private lemma trefoilRevHalf_symm_apply (j : Fin 3) (s : Fin 4) :
    trefoilRevHalf.symm (PDCode.crossingSlotEquiv 3 (j, s)) =
      PDCode.crossingSlotEquiv 3 (trefoilRevCross j, s + 1 + 1) := by
  apply trefoilRevHalf.symm_apply_eq.mpr
  rw [trefoilRevHalf_apply]
  congr 1; rw [Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · fin_cases j <;> simp [trefoilRevCross, Equiv.swap_apply_def]
  · fin_cases s <;> decide

private def trefoilHalfRotated : OrientedPDCode 3 :=
  (((((rightHandedTrefoilPDCode.rotateCrossing 0).rotateCrossing 0).rotateCrossing
    1).rotateCrossing 1).rotateCrossing 2).rotateCrossing 2

private lemma trefoilHalfRotated_halfEdge (j : Fin 3) (s : Fin 4) :
    trefoilHalfRotated.toPDCode.halfEdge (PDCode.crossingSlotEquiv 3 (j, s)) =
      PDCode.crossingSlotEquiv 3 (j, s + 1 + 1) := by
  dsimp only [trefoilHalfRotated]
  simp only [toPDCode_rotateCrossing]
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · rw [PDCode.rotateCrossing_crossing_of_ne _ _ (by decide),
      PDCode.rotateCrossing_crossing_of_ne _ _ (by decide),
      PDCode.rotateCrossing_crossing_of_ne _ _ (by decide),
      PDCode.rotateCrossing_crossing_of_ne _ _ (by decide),
      PDCode.rotateCrossing_crossing_self, PDCode.rotateCrossing_crossing_self,
      rightHandedTrefoilPDCode_halfEdge, Equiv.Perm.one_apply]
  · rw [PDCode.rotateCrossing_crossing_of_ne _ _ (by decide),
      PDCode.rotateCrossing_crossing_of_ne _ _ (by decide),
      PDCode.rotateCrossing_crossing_self, PDCode.rotateCrossing_crossing_self,
      PDCode.rotateCrossing_crossing_of_ne _ _ (by decide),
      PDCode.rotateCrossing_crossing_of_ne _ _ (by decide),
      rightHandedTrefoilPDCode_halfEdge, Equiv.Perm.one_apply]
  · rw [PDCode.rotateCrossing_crossing_self, PDCode.rotateCrossing_crossing_self,
      PDCode.rotateCrossing_crossing_of_ne _ _ (by decide),
      PDCode.rotateCrossing_crossing_of_ne _ _ (by decide),
      PDCode.rotateCrossing_crossing_of_ne _ _ (by decide),
      PDCode.rotateCrossing_crossing_of_ne _ _ (by decide),
      rightHandedTrefoilPDCode_halfEdge, Equiv.Perm.one_apply]

private theorem trefoilHalfRotated_relabel_eq_reverse :
    trefoilHalfRotated.relabel trefoilRevHalf trefoilRevCross =
      rightHandedTrefoilPDCode.reverse := by
  apply OrientedPDCode.ext
  · apply PDCode.ext
    · apply Equiv.ext
      intro x
      obtain ⟨⟨j, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 3).surjective x
      rw [relabel_toPDCode, reverse_toPDCode, ← PDCode.crossing_apply, PDCode.crossing_relabel,
        PDCode.crossing_apply, trefoilHalfRotated_halfEdge, trefoilRevHalf_apply,
        rightHandedTrefoilPDCode_halfEdge, Equiv.Perm.one_apply, trefoilRevCross.apply_symm_apply]
      congr 1; rw [Prod.mk.injEq]
      exact ⟨rfl, by fin_cases s <;> decide⟩
    · apply Subtype.ext
      apply Equiv.ext
      intro x
      obtain ⟨⟨j, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 3).surjective x
      simp only [relabel_toPDCode, reverse_toPDCode, PDCode.relabel_edgePair,
        PerfectMatching.congr_val_apply, trefoilHalfRotated, toPDCode_rotateCrossing,
        PDCode.rotateCrossing_edgePair]
      rw [trefoilRevHalf_symm_apply, rightHandedTrefoilPDCode_edgePair_apply,
        rightHandedTrefoilPDCode_edgePair_apply,
        (Prod.eta (rightHandedTrefoilArcPair.val (trefoilRevCross j, s + 1 + 1))).symm,
        trefoilRevHalf_apply]
      congr 1
      fin_cases j <;> fin_cases s <;>
        simp [trefoilRevCross, Equiv.swap_apply_def]
    · simp [trefoilHalfRotated]
    · funext j
      fin_cases j <;> simp [trefoilHalfRotated, trefoilRevCross, Equiv.swap_apply_def]
  · funext x
    obtain ⟨⟨j, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 3).surjective x
    rw [relabel_orientation, reverse_orientation, trefoilRevHalf_symm_apply]
    simp only [trefoilHalfRotated, rotateCrossing_orientation,
      rightHandedTrefoilPDCode_orientation_crossing]
    fin_cases s <;> decide
  · have hcc : rightHandedTrefoilPDCode.crossinglessComponents = 0 :=
      Multiset.card_eq_zero.mp
        (rightHandedTrefoilPDCode.card_crossinglessComponents.trans
          rightHandedTrefoilPDCode_crossinglessComponentCount)
    simp [trefoilHalfRotated, hcc]

/-- **The right-handed trefoil diagram is orientation-reversible (invertible)**: reversing its
strand orientation produces a Reidemeister-equivalent oriented PD-code. -/
theorem reidemeisterEquiv_rightHandedTrefoilPDCode_reverse :
    ReidemeisterEquiv rightHandedTrefoilPDCode.reverse rightHandedTrefoilPDCode := by
  have hrot : ReidemeisterEquiv rightHandedTrefoilPDCode trefoilHalfRotated :=
    (reidemeisterEquiv_rotateCrossing _ 0).trans <|
      (reidemeisterEquiv_rotateCrossing _ 0).trans <|
      (reidemeisterEquiv_rotateCrossing _ 1).trans <|
      (reidemeisterEquiv_rotateCrossing _ 1).trans <|
      (reidemeisterEquiv_rotateCrossing _ 2).trans
      (reidemeisterEquiv_rotateCrossing _ 2)
  have hrel := reidemeisterEquiv_relabel trefoilHalfRotated trefoilRevHalf trefoilRevCross
  rw [trefoilHalfRotated_relabel_eq_reverse] at hrel
  exact (hrot.trans hrel).symm

/-- **Symmetry separation for the right-handed trefoil**: `rightHandedTrefoilPDCode` IS
Reidemeister equivalent to its orientation reversal, while it is NEITHER Reidemeister equivalent
to its mirror image NOR to the unknot. -/
theorem rightHandedTrefoilPDCode_reversible_and_chiral :
    ReidemeisterEquiv rightHandedTrefoilPDCode.reverse rightHandedTrefoilPDCode ∧
      ¬ ReidemeisterEquiv rightHandedTrefoilPDCode rightHandedTrefoilPDCode.mirror ∧
      ¬ ReidemeisterEquiv rightHandedTrefoilPDCode (unknot true) :=
  ⟨reidemeisterEquiv_rightHandedTrefoilPDCode_reverse,
    not_reidemeisterEquiv_rightHandedTrefoilPDCode_mirror,
    not_reidemeisterEquiv_rightHandedTrefoilPDCode_unknot true⟩

end PaperLib.OrientedPDCode

namespace PaperLib.BraidWord

open TauCeti.BraidWord

/-- **1-strand Markov base case**: any two braid words on `1` strand represent Markov-equivalent
bundled braids. -/
theorem markovEquiv_of_one_strand (w₁ w₂ : BraidWord 1) :
    MarkovEquiv ⟨0, w₁.toBraid⟩ ⟨0, w₂.toBraid⟩ := by
  have hw₁ : w₁ = [] := by
    cases w₁ with
    | nil => rfl
    | cons x _ => exact Fin.elim0 x.1
  have hw₂ : w₂ = [] := by
    cases w₂ with
    | nil => rfl
    | cons x _ => exact Fin.elim0 x.1
  rw [hw₁, hw₂]

end PaperLib.BraidWord

/-! ### 2. Reidemeister's Diagram Theorem, Alexander's Theorem, and Markov's Theorem -/

namespace PaperLib.SimplePolygon

open TauCeti.SimplePolygon

/-- **Reidemeister's polygonal diagram theorem** (Alexander–Briggs 1926/27; Reidemeister 1927):
for nonempty simple polygons `p₁, p₂` in a 3-dimensional real affine space `P` with orientation
basis `b : Module.Basis (Fin 3) ℝ V` and regular projections along nonzero viewing directions
`d₁, d₂ ≠ 0`, `p₁` and `p₂` are combinatorially equivalent if and only if their oriented PD-codes
are Reidemeister equivalent. -/
megatheorem combinatoriallyEquivalent_iff_reidemeisterEquiv
    {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (p₁ p₂ : SimplePolygon ℝ P) [NeZero p₁.numVertices] [NeZero p₂.numVertices]
    (b : Module.Basis (Fin 3) ℝ V) (x₁ x₂ : P) {d₁ d₂ : V} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (hπ₁ : p₁.toPolygon.IsRegularProjection ℝ (Polygon.projAlong ℝ x₁ d₁))
    (hπ₂ : p₂.toPolygon.IsRegularProjection ℝ (Polygon.projAlong ℝ x₂ d₂)) :
    SimplePolygon.CombinatoriallyEquivalent p₁ p₂ ↔
      TauCeti.OrientedPDCode.ReidemeisterEquiv
        (Polygon.gaussCode p₁.isSimple hπ₁ b).toOrientedPDCode
        (Polygon.gaussCode p₂.isSimple hπ₂ b).toOrientedPDCode

end PaperLib.SimplePolygon

namespace PaperLib.OrientedPDCode

open TauCeti.OrientedPDCode

private theorem exists_braidWord_reidemeisterEquiv_closure_of_connected
    {n : ℕ} (D : OrientedPDCode n) (hconn : D.toPermutationTriple.IsConnected)
    (hplanar : D.toPDCode.IsPlanar) (hcc : D.crossinglessComponentCount = 0) :
    ∃ k : ℕ, ∃ w : BraidWord (k + 1), ReidemeisterEquiv D w.closure := by
  suffices ∀ (d : ℕ) {m : ℕ} (E : OrientedPDCode m)
      (hconnE : E.toPermutationTriple.IsConnected) (hplanarE : E.toPDCode.IsPlanar),
      E.crossinglessComponentCount = 0 →
      seifertDefectCount E hconnE hplanarE = d →
      ∃ k : ℕ, ∃ w : BraidWord (k + 1), ReidemeisterEquiv E w.closure from
    this (seifertDefectCount D hconn hplanar) D hconn hplanar hcc rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro m E hconnE hplanarE hccE hd
    by_cases h0 : d = 0
    · obtain ⟨s, vEquiv, eEquiv, hpath⟩ :=
        exists_directedPath_of_seifertDefectCount_eq_zero E hconnE
          hplanarE (hd.trans h0)
      exact exists_braidWord_reidemeisterEquiv_closure_of_directedPath E
        hconnE hplanarE hccE s vEquiv eEquiv hpath
    · have hpos : 0 < seifertDefectCount E hconnE hplanarE := by omega
      obtain ⟨E', hconn', hplanar', hEq', hcc', hlt⟩ :=
        exists_vogelMove E hconnE hplanarE hpos
      obtain ⟨k, w, hw⟩ := ih (seifertDefectCount E' hconn' hplanar')
        (by omega) E' hconn' hplanar' (hcc'.trans hccE) rfl
      exact ⟨k, w, hEq'.trans hw⟩

/-- **Alexander's braiding theorem** (Alexander 1923; Yamada 1987; Vogel 1990): every planar
oriented PD-code `D` with at least one component (`0 < D.toPDCode.componentCount`) is Reidemeister
equivalent to the closure of a braid word on `k + 1` strands for some `k : ℕ`. -/
theorem exists_braidWord_reidemeisterEquiv_closure
    {m : ℕ} (D : OrientedPDCode m) (hplanar : D.toPDCode.IsPlanar)
    (hpos : 0 < D.toPDCode.componentCount) :
    ∃ k : ℕ, ∃ w : BraidWord (k + 1), ReidemeisterEquiv D w.closure := by
  rcases exists_connected_planar_reidemeisterEquiv D hplanar hpos with
    ⟨D₀, hEq₀, hpos₀⟩ | ⟨m', D', hEq', hplanar', hconn', hcc'⟩
  · obtain ⟨k, w, hw⟩ := exists_braidWord_reidemeisterEquiv_closure_of_zero D₀ hpos₀
    exact ⟨k, w, hEq₀.trans hw⟩
  · obtain ⟨k, w, hw⟩ :=
      exists_braidWord_reidemeisterEquiv_closure_of_connected D' hconn' hplanar' hcc'
    exact ⟨k, w, hEq'.trans hw⟩

end PaperLib.OrientedPDCode

namespace PaperLib.MarkovEquiv

open TauCeti.MarkovEquiv

/-- **Markov's closure theorem, converse direction** (Markov 1936; Birman 1974, Theorem 2.3):
if the oriented closures of two braid words `w₁ : BraidWord (k₁ + 1)` and `w₂ : BraidWord (k₂ + 1)`
are Reidemeister equivalent, then the bundled braids `⟨k₁, w₁.toBraid⟩` and `⟨k₂, w₂.toBraid⟩` are
Markov equivalent. -/
megatheorem of_reidemeisterEquiv_closure
    {k₁ k₂ : ℕ} {w₁ : BraidWord (k₁ + 1)} {w₂ : BraidWord (k₂ + 1)}
    (h : TauCeti.OrientedPDCode.ReidemeisterEquiv w₁.closure w₂.closure) :
    MarkovEquiv ⟨k₁, w₁.toBraid⟩ ⟨k₂, w₂.toBraid⟩

end PaperLib.MarkovEquiv

namespace PaperLib.BraidWord

open TauCeti.BraidWord

/-- **Two-sided Markov theorem**: the oriented closures of two braid words `w₁ : BraidWord (k₁ + 1)`
and `w₂ : BraidWord (k₂ + 1)` are Reidemeister equivalent if and only if the bundled braids
`⟨k₁, w₁.toBraid⟩` and `⟨k₂, w₂.toBraid⟩` are Markov equivalent. -/
@[megatheorem_corollary]
theorem reidemeisterEquiv_closure_iff_markovEquiv
    {k₁ k₂ : ℕ} (w₁ : BraidWord (k₁ + 1)) (w₂ : BraidWord (k₂ + 1)) :
    TauCeti.OrientedPDCode.ReidemeisterEquiv w₁.closure w₂.closure ↔
      MarkovEquiv ⟨k₁, w₁.toBraid⟩ ⟨k₂, w₂.toBraid⟩ :=
  ⟨PaperLib.MarkovEquiv.of_reidemeisterEquiv_closure, fun h ↦ h.reidemeisterEquiv_closure rfl rfl⟩

end PaperLib.BraidWord

end
