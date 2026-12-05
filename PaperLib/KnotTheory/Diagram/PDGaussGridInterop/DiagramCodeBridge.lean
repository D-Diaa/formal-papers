module

public import PaperLib.KnotTheory.GaussCode.Planar
public import PaperLib.KnotTheory.Grid.Legendrian
public import PaperLib.KnotTheory.PDCode.LinkingNumber.Basic

import PaperLib.KnotTheory.GaussCode.Grid
import PaperLib.KnotTheory.PDCode.Alternating
import PaperLib.KnotTheory.PDCode.SeifertGraph
import TauCeti.KnotTheory.GaussCode.PDCode.Basepoint
import TauCeti.KnotTheory.GaussCode.PDCode.Components
import TauCeti.KnotTheory.GaussCode.PDCode.Kink
import TauCeti.KnotTheory.GaussCode.PDCode.Traversal
import TauCeti.KnotTheory.PDCode.Alexander.Equivalence
import TauCeti.KnotTheory.PDCode.Alexander.Trefoil
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Circle.Orientation
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Symmetry
import TauCeti.KnotTheory.PDCode.Reidemeister.One.Planar
import TauCeti.KnotTheory.PDCode.Reidemeister.Three.Planar
import TauCeti.KnotTheory.PDCode.ResolvedCircle.Planar
import TauCeti.KnotTheory.PDCode.ResolvedCircle.Saddle
import TauCeti.KnotTheory.PDCode.ResolvedCircle.Seifert
import TauCeti.KnotTheory.PDCode.ResolvedCircle.Transport
import TauCeti.KnotTheory.PDCode.Trefoil

/-!
# Planar-Diagram, Gauss-Code, and Grid-Diagram Interoperability Bridge

This module unifies four structural invariants across the planar-diagram (`PDCode`,
`OrientedPDCode`, `FramedOrientedPDCode`), Gauss-code (`BasedOrientedGaussCode`,
`FramedBasedOrientedGaussCode`, `OrientedGaussCode`), and grid-diagram (`GridDiagram`, `GridState`)
representations of knots and links, using standard Lean axioms only:

1. **Smoothing-circle parity for planar PD and Gauss codes**: For any planar PD code `D : PDCode n`
   and any two smoothing states `s t : Fin n → Bool`, the sum of the number of `B`-smoothings and
   the resolved-circle count is invariant modulo `2` (`pdCode_smoothingCircleCount_parity`), with
   single-crossing saddle conservation, all-`A`/all-`B` parity, Seifert-circle parity for positive
   diagrams, Reidemeister-move planarity invariance, and inheritance by planar Gauss codes together
   with Gauss's even-interlace parity theorem.
2. **Gauss-code writhe, self-linking decomposition, and blackboard framing**: Every based oriented
   Gauss code `G : BasedOrientedGaussCode n` (and framed Gauss code
   `F : FramedBasedOrientedGaussCode n`) converts to a single-component oriented PD code whose
   total self-writhe equals `G.writhe` and whose doubled total linking number vanishes
   (`gaussCode_writhe_selfLinking`, `framedGaussCode_writhe_framing_and_parity`), with exact
   blackboard-framing shifts, symmetry laws, `GridDiagram.IsKnot.gaussCode` compatibility, and a
   linking-number contrast against `hopfLinkCode`.
3. **Grid-state Maslov and Alexander grading parity**: For every grid diagram `G : GridDiagram n`
   and grid state `x : GridState n`, the Maslov sum parity satisfies
   `(G.maslovOℤ x + G.maslovXℤ x).negOnePow = ((n : ℤ) + G.componentCount).negOnePow`
   (`gridState_maslovGrading_parity`), accompanied by permutation-sign formulas for `maslovOℤ`,
   `maslovXℤ`, and their differences, the Alexander-grading parity relation, Legendrian
   Thurston–Bennequin / rotation-number Maslov identities, and explicit evaluations on the `2 × 2`
   unknot and `5 × 5` trefoil grids.
4. **Grid crossing-count bound, sharpness, and cross-representation trefoil/Hopf bridge**: Every
   grid diagram `G : GridDiagram n` satisfies `G.crossings.card ≤ n * (n - 2) / 2`
   (`gridDiagram_crossingCount_bound`), which is sharp on `bipartiteGrid m`, bounds both
   `|G.writhe|` and `|(hG.gaussCode c₀).writhe|`, forces small grids (`n ≤ 3`) to represent the
   unknot in both grid-link and PD-code Reidemeister equivalence, and connects the canonical
   `3`-crossing `trefoilGaussCode`, `rightHandedTrefoilPDCode`, and the `5 × 5` trefoil grid
   `GridDiagram.torusLink 1 2` across Jones polynomials and first Alexander ideals alongside
   non-degenerate separation witnesses.

## Main definitions

* `KnotTheory.DiagramKhovanovInterop.hopfLinkCode`: the canonical `2`-crossing planar oriented
  PD-code of the positive Hopf link.
* `KnotTheory.DiagramKhovanovInterop.bipartiteGrid`: the extremal `2m × 2m` bipartite grid diagram
  attaining the quadratic crossing bound `2m * (2m - 2) / 2`.
* `KnotTheory.DiagramKhovanovInterop.trefoilGaussCode`: the canonical `3`-crossing alternating
  right-handed trefoil Gauss code (`O₀, U₁, O₂, U₀, O₁, U₂`, all signs `+1`).

## Main results

* `KnotTheory.DiagramKhovanovInterop.pdCode_smoothingCircleCount_parity`
* `KnotTheory.DiagramKhovanovInterop.gaussCode_writhe_selfLinking`
* `KnotTheory.DiagramKhovanovInterop.gridState_maslovGrading_parity`
* `KnotTheory.DiagramKhovanovInterop.gridDiagram_crossingCount_bound`
* `KnotTheory.DiagramKhovanovInterop.trefoilGaussCode_reidemeisterEquiv_rightHandedTrefoil`
* `KnotTheory.DiagramKhovanovInterop.torusLinkOneTwo_gaussCode_eq_trefoilMirror`
* `KnotTheory.DiagramKhovanovInterop.pdGaussGrid_separation_witnesses`
-/

public section

open Finset LaurentPolynomial TauCeti

namespace KnotTheory.DiagramKhovanovInterop

/-! ### Section 1: Smoothing Circle Parity for Planar PD Codes and Gauss Codes -/

section SmoothingParity

/-- **Smoothing-circle parity invariant for planar PD codes**: for any planar PD code `D` and any
two smoothing states `s, t : Fin n → Bool`, the sum of the number of `B`-smoothings (`false`) and
the resolved-circle count has the same parity in `s` and `t`. -/
theorem pdCode_smoothingCircleCount_parity {n : ℕ} {D : PDCode n} (hD : D.IsPlanar)
    (s t : Fin n → Bool) :
    (#{i | s i = false} + D.stateLoopCount s) % 2 =
      (#{i | t i = false} + D.stateLoopCount t) % 2 :=
  hD.card_false_add_stateLoopCount_mod_two_eq s t

/-- Signed (`±1`) form of the planar smoothing-circle parity invariant in `ℤˣ`. -/
theorem pdCode_smoothingCircleCount_negOnePow {n : ℕ} {D : PDCode n} (hD : D.IsPlanar)
    (s t : Fin n → Bool) :
    ((#{i | s i = false} + D.stateLoopCount s : ℕ) : ℤ).negOnePow =
      ((#{i | t i = false} + D.stateLoopCount t : ℕ) : ℤ).negOnePow := by
  have hpar := pdCode_smoothingCircleCount_parity hD s t
  rw [Int.negOnePow_eq_iff, Int.even_iff]; omega

/-- Comparing an arbitrary smoothing state `s` of a planar PD code to the all-`A` smoothing. -/
theorem pdCode_smoothingCircleCount_parity_allA {n : ℕ} {D : PDCode n} (hD : D.IsPlanar)
    (s : Fin n → Bool) :
    (#{i | s i = false} + D.stateLoopCount s) % 2 = D.allALoopCount % 2 := by
  simpa [PDCode.allALoopCount_def] using pdCode_smoothingCircleCount_parity hD s (fun _ ↦ true)

/-- Parity relation between the all-`A` and all-`B` smoothing circle counts of a planar PD code:
`n + s_B(D) ≡ s_A(D) (mod 2)`. -/
theorem pdCode_allBLoopCount_parity_allA {n : ℕ} {D : PDCode n} (hD : D.IsPlanar) :
    (n + D.allBLoopCount) % 2 = D.allALoopCount % 2 := by
  simpa [PDCode.allBLoopCount_def] using pdCode_smoothingCircleCount_parity_allA hD (fun _ ↦ false)

/-- Local circle-at-crossing conservation across any single-crossing saddle edge of a planar PD
code: exactly three resolved circles meet crossing `c` across the two adjacent smoothings. -/
theorem pdCode_saddle_circlesAt_sum {n : ℕ} {D : PDCode n} (hD : D.IsPlanar)
    {s t : Fin n → Bool} {c : Fin n} (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) :
    #(D.circlesAt s c) + #(D.circlesAt t c) = 3 :=
  hD.card_circlesAt_add_card_circlesAt_eq_three hst hc

/-- Every edge of the resolution cube of a planar PD code changes the resolved-circle count by
precisely `1` (a merge or a split). -/
theorem pdCode_saddle_loopCount_step {n : ℕ} {D : PDCode n} (hD : D.IsPlanar)
    {s t : Fin n → Bool} {c : Fin n} (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) :
    D.stateLoopCount s = D.stateLoopCount t + 1 ∨ D.stateLoopCount t = D.stateLoopCount s + 1 :=
  hD.stateLoopCount_eq_add_one_or_stateLoopCount_eq_add_one hst hc

/-- When a single-crossing flip from `s` to `t` merges two resolved circles passing through `c`,
the cardinality of `D.ResolvedCircle` drops by `1`. -/
theorem pdCode_saddle_resolvedCircle_card {n : ℕ} {D : PDCode n}
    {s t : Fin n → Bool} {c : Fin n} (hst : ∀ j, j ≠ c → s j = t j)
    (ht : #(D.circlesAt t c) = 1) (hs : #(D.circlesAt s c) = 2) :
    Fintype.card (D.ResolvedCircle s) = Fintype.card (D.ResolvedCircle t) + 1 :=
  D.card_resolvedCircle_source_eq_target_add_one hst ht hs

/-- Relabeling half-edges and crossings of a PD code preserves every state's resolved-circle
count via the canonical `SmoothingEquiv` transport bijection. -/
theorem pdCode_smoothingCircleCount_relabel_eq {n m : ℕ} (D : PDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (t : Fin m → Bool) :
    (D.relabel half cross).stateLoopCount t = D.stateLoopCount (t ∘ cross) := by
  rw [← PDCode.card_resolvedCircle, ← PDCode.card_resolvedCircle]
  exact (Fintype.card_congr
    (PDCode.SmoothingEquiv.relabel D half cross t).resolvedCircleCongr).symm

/-- Planarity of a PD code is preserved by the first Reidemeister move. -/
theorem pdCode_reidemeisterOne_isPlanar_iff {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) (b : Bool) :
    (D.reidemeisterOne h b).IsPlanar ↔ D.IsPlanar := D.isPlanar_reidemeisterOne h b

/-- Planarity of a PD code is preserved by the third Reidemeister move across any valid triangle. -/
theorem pdCode_reidemeisterThree_isPlanar_iff {n : ℕ} (D : PDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangleArcs c) :
    (D.reidemeisterThree c).IsPlanar ↔ D.IsPlanar := D.isPlanar_reidemeisterThree_iff c h

/-- For a positive oriented PD code (`∀ i, D.crossingSign i = 1`), the all-`A` smoothing coincides
with the Seifert smoothing, so `s_A(D) - n + c(D)` is always even. -/
theorem orientedPDCode_positive_allALoopCount_parity {n : ℕ} (D : OrientedPDCode n)
    (hpos : ∀ i : Fin n, D.crossingSign i = 1) :
    Even ((D.toPDCode.allALoopCount : ℤ) - n + D.toPDCode.componentCount) := by
  have hseif : D.toPDCode.stateLoopCount D.seifertState = D.toPDCode.allALoopCount := by
    rw [show D.seifertState = fun _ ↦ true from funext fun i ↦ D.seifertState_eq_true_iff.mpr
      (hpos i), PDCode.allALoopCount_def]
  simpa only [hseif] using D.even_seifertCircleCount_sub_crossingCount_add_componentCount

/-- Planar based oriented Gauss codes inherit the smoothing-circle parity invariant on their
associated oriented PD code. -/
theorem gaussCode_smoothingCircleCount_parity {n : ℕ} {G : BasedOrientedGaussCode n}
    (hG : G.IsPlanar) (s t : Fin n → Bool) :
    (#{i | s i = false} + G.toOrientedPDCode.toPDCode.stateLoopCount s) % 2 =
      (#{i | t i = false} + G.toOrientedPDCode.toPDCode.stateLoopCount t) % 2 :=
  pdCode_smoothingCircleCount_parity ((BasedOrientedGaussCode.isPlanar_def G).mp hG) s t

/-- All-`A` / all-`B` smoothing parity for planar based oriented Gauss codes. -/
theorem gaussCode_allBLoopCount_parity_allA {n : ℕ} {G : BasedOrientedGaussCode n}
    (hG : G.IsPlanar) :
    (n + G.toOrientedPDCode.toPDCode.allBLoopCount) % 2 =
      G.toOrientedPDCode.toPDCode.allALoopCount % 2 :=
  pdCode_allBLoopCount_parity_allA ((BasedOrientedGaussCode.isPlanar_def G).mp hG)

/-- Gauss's parity criterion and even-degree interlace property for planar Gauss codes. -/
theorem gaussCode_isPlanar_isEven_and_even_interlaceDegree {n : ℕ}
    {G : BasedOrientedGaussCode n} (hG : G.IsPlanar) :
    G.IsEven ∧ ∀ c : Fin n, Even (G.interlaceGraph.degree c) := ⟨hG.isEven, hG.even_degree⟩

/-- For a positive based oriented Gauss code (`∀ c, G.sign c = 1`), the all-`A` smoothing loop
count satisfies `s_A(G) ≡ n - 1 (mod 2)` since the diagram has `1` component. -/
theorem gaussCode_positive_allALoopCount_parity {n : ℕ} (G : BasedOrientedGaussCode n)
    (hpos : ∀ c : Fin n, G.sign c = 1) :
    Even ((G.toOrientedPDCode.toPDCode.allALoopCount : ℤ) - n + 1) := by
  simpa [G.toOrientedPDCode_componentCount] using
    orientedPDCode_positive_allALoopCount_parity G.toOrientedPDCode fun i ↦ by
      rw [BasedOrientedGaussCode.toOrientedPDCode_crossingSign, hpos i]; rfl

/-- Traversal bridge between single-crossing-component oriented PD codes and based oriented Gauss
codes: any oriented PD code with `crossingComponentCount = 1` admits a Gauss traversal preserving
planarity and writhe. -/
theorem gaussCode_traversal_isPlanar_and_writhe {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.crossingComponentCount = 1) :
    ∃ G : BasedOrientedGaussCode n, (G.IsPlanar ↔ D.toPDCode.IsPlanar) ∧ G.writhe = D.writhe := by
  obtain ⟨e, he⟩ := D.exists_gaussTraversal hD
  exact ⟨D.gaussCodeOfEquiv e, by simpa [BasedOrientedGaussCode.isPlanar_def] using
    D.gaussCodeOfEquiv_isPlanar_iff e he, D.gaussCodeOfEquiv_writhe e⟩

end SmoothingParity

/-! ### Section 2: Gauss-Code Writhe, Self-Linking Decomposition, and Blackboard Framing -/

section WritheSelfLinking

/-- The writhe of `G.toOrientedPDCode` equals `G.writhe`. -/
theorem gaussCode_toOrientedPDCode_writhe {n : ℕ} (G : BasedOrientedGaussCode n) :
    G.toOrientedPDCode.writhe = G.writhe := G.toOrientedPDCode_writhe

/-- The doubled total linking number of `G.toOrientedPDCode` vanishes because every Gauss code
represents a single-component knot diagram. -/
theorem gaussCode_toOrientedPDCode_doubledTotalLinkingNumber {n : ℕ}
    (G : BasedOrientedGaussCode n) :
    G.toOrientedPDCode.doubledTotalLinkingNumber = 0 :=
  OrientedPDCode.doubledTotalLinkingNumber_eq_zero_of_componentCount_le_one
    (by rw [G.toOrientedPDCode_componentCount])

/-- The total self-writhe of `G.toOrientedPDCode` equals `G.writhe`. -/
theorem gaussCode_toOrientedPDCode_totalSelfWrithe {n : ℕ} (G : BasedOrientedGaussCode n) :
    G.toOrientedPDCode.totalSelfWrithe = G.writhe := by
  rw [OrientedPDCode.totalSelfWrithe_eq_writhe_of_componentCount_le_one
      (by rw [G.toOrientedPDCode_componentCount]), G.toOrientedPDCode_writhe]

/-- **Writhe and self-linking decomposition for Gauss codes**: every based oriented Gauss code `G`
realizes its entire writhe as self-writhe with zero inter-component linking number. -/
theorem gaussCode_writhe_selfLinking {n : ℕ} (G : BasedOrientedGaussCode n) :
    G.toOrientedPDCode.totalSelfWrithe = G.writhe ∧
      G.toOrientedPDCode.doubledTotalLinkingNumber = 0 :=
  ⟨gaussCode_toOrientedPDCode_totalSelfWrithe G,
    gaussCode_toOrientedPDCode_doubledTotalLinkingNumber G⟩

/-- When `0 < n`, `G.toOrientedPDCode` has a unique crossing component, whose component self-writhe
equals `G.writhe`. -/
theorem gaussCode_toOrientedPDCode_componentWrithe {n : ℕ} (hn : 0 < n)
    (G : BasedOrientedGaussCode n) (K : G.toOrientedPDCode.CrossingComponent) :
    G.toOrientedPDCode.componentWrithe (.inl K) = G.writhe := by
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  have hsub : Subsingleton G.toOrientedPDCode.CrossingComponent :=
    Finite.card_le_one_iff_subsingleton.mp (le_of_eq <| by
      rw [OrientedPDCode.card_crossingComponent, G.toOrientedPDCode_crossingComponentCount,
        ite_eq_right_iff.mpr fun h ↦ (hne h).elim])
  have hcl : G.toOrientedPDCode.crossinglessComponentCount = 0 := by
    rw [G.toOrientedPDCode_crossinglessComponentCount, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
  have hcomp_eq (c : G.toOrientedPDCode.Component) : c = .inl K := by
    rcases c with K' | i
    · exact congrArg Sum.inl (Subsingleton.elim K' K)
    · exact Fin.elim0 (hcl ▸ i)
  rw [OrientedPDCode.componentWrithe_def, show (∑ i : Fin n,
      if G.toOrientedPDCode.overComponent i = .inl K ∧
          G.toOrientedPDCode.underComponent i = .inl K
      then G.toOrientedPDCode.crossingSign i else 0) =
      ∑ i : Fin n, G.toOrientedPDCode.crossingSign i from Finset.sum_congr rfl fun i _ ↦ by
      simp [hcomp_eq (G.toOrientedPDCode.overComponent i),
        hcomp_eq (G.toOrientedPDCode.underComponent i)],
    ← OrientedPDCode.writhe_def, G.toOrientedPDCode_writhe]

/-- Every crossing component of the blackboard-framed PD code attached to a Gauss code has zero
blackboard-framing shift. -/
theorem gaussCode_blackboardFramingShift_zero {n : ℕ} (G : BasedOrientedGaussCode n)
    (K : G.toOrientedPDCode.CrossingComponent) :
    G.toOrientedPDCode.toBlackboardFramed.blackboardFramingShift K = 0 :=
  FramedOrientedPDCode.blackboardFramingShift_toBlackboardFramed G.toOrientedPDCode K

/-- **Framed Gauss-code writhe, blackboard-framing shift, and planar parity bridge**:
converting `F : FramedBasedOrientedGaussCode n` via `F.toFramedOrientedPDCode` preserves total
self-writhe (`F.forgetFraming.writhe`), has zero doubled total linking number, shifts the
blackboard framing on every crossing component (when `0 < n`) by
`F.framing - F.forgetFraming.writhe`, and inherits even interlace-graph parity when planar. -/
theorem framedGaussCode_writhe_framing_and_parity {n : ℕ} (F : FramedBasedOrientedGaussCode n) :
    F.toFramedOrientedPDCode.toOrientedPDCode.totalSelfWrithe = F.forgetFraming.writhe ∧
      F.toFramedOrientedPDCode.toOrientedPDCode.doubledTotalLinkingNumber = 0 ∧
      (0 < n → ∀ K : F.toFramedOrientedPDCode.toOrientedPDCode.CrossingComponent,
        F.toFramedOrientedPDCode.blackboardFramingShift K =
          F.framing - F.forgetFraming.writhe) ∧
      (F.forgetFraming.IsPlanar → F.forgetFraming.IsEven ∧
        ∀ c : Fin n, Even (F.forgetFraming.interlaceGraph.degree c)) := by
  refine ⟨by rw [F.toFramedOrientedPDCode_toOrientedPDCode,
      gaussCode_toOrientedPDCode_totalSelfWrithe],
    by rw [F.toFramedOrientedPDCode_toOrientedPDCode,
      gaussCode_toOrientedPDCode_doubledTotalLinkingNumber],
    fun hn K ↦ ?_, fun hP ↦ ⟨hP.isEven, hP.even_degree⟩⟩
  rw [FramedOrientedPDCode.blackboardFramingShift_def]
  have hfr : F.toFramedOrientedPDCode.crossingComponentFraming K = F.framing := by
    induction K using Quotient.ind with
    | _ h => rw [FramedOrientedPDCode.crossingComponentFraming_mk, F.toFramedOrientedPDCode_framing]
  rw [hfr, show F.toFramedOrientedPDCode.toOrientedPDCode.componentWrithe (.inl K) =
      F.forgetFraming.writhe from ?_]
  clear hfr
  have hcw := gaussCode_toOrientedPDCode_componentWrithe hn F.forgetFraming
  have hEq := F.toFramedOrientedPDCode_toOrientedPDCode
  generalize F.toFramedOrientedPDCode.toOrientedPDCode = D at K hEq ⊢
  subst hEq; exact hcw K

/-- Mirroring a based oriented Gauss code negates its PD total self-writhe. -/
theorem gaussCode_mirror_totalSelfWrithe {n : ℕ} (G : BasedOrientedGaussCode n) :
    G.mirror.toOrientedPDCode.totalSelfWrithe = -G.writhe := by
  rw [gaussCode_toOrientedPDCode_totalSelfWrithe, BasedOrientedGaussCode.writhe_mirror]

/-- Reversing the orientation of a based oriented Gauss code preserves its PD total self-writhe. -/
theorem gaussCode_reverse_totalSelfWrithe {n : ℕ} (G : BasedOrientedGaussCode n) :
    G.reverse.toOrientedPDCode.totalSelfWrithe = G.writhe := by
  rw [gaussCode_toOrientedPDCode_totalSelfWrithe, BasedOrientedGaussCode.writhe_reverse]

/-- Inserting a kink of sign `s : ℤˣ` shifts the PD total self-writhe by `s`. -/
theorem gaussCode_insertKink_totalSelfWrithe {n : ℕ} (G : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (s : ℤˣ) :
    (G.insertKink k o s).toOrientedPDCode.totalSelfWrithe = G.writhe + s := by
  rw [gaussCode_toOrientedPDCode_totalSelfWrithe, BasedOrientedGaussCode.writhe_insertKink]

/-- Inserting a kink in a Gauss code preserves oriented PD-code Reidemeister equivalence. -/
theorem gaussCode_insertKink_reidemeisterEquiv {n : ℕ} (G : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (s : ℤˣ) :
    OrientedPDCode.ReidemeisterEquiv G.toOrientedPDCode (G.insertKink k o s).toOrientedPDCode :=
  G.reidemeisterEquiv_toOrientedPDCode_insertKink k o s

/-- Rotating the basepoint of a Gauss code preserves its PD total self-writhe. -/
theorem gaussCode_rotateBasepoint_totalSelfWrithe {n : ℕ} (G : BasedOrientedGaussCode n) :
    (BasedOrientedGaussCode.rotateBasepoint n G).toOrientedPDCode.totalSelfWrithe = G.writhe := by
  rw [OrientedPDCode.totalSelfWrithe_eq_writhe_of_componentCount_le_one
      (by rw [(BasedOrientedGaussCode.rotateBasepoint n G).toOrientedPDCode_componentCount]),
    BasedOrientedGaussCode.toOrientedPDCode_rotateBasepoint,
    OrientedPDCode.writhe_relabel, G.toOrientedPDCode_writhe]

/-- A knot grid diagram's Gauss code converts to an oriented PD code whose total self-writhe equals
the grid writhe `G.writhe` and whose doubled total linking number vanishes. -/
theorem gridIsKnot_gaussCode_totalSelfWrithe {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (c₀ : Fin n) :
    (hG.gaussCode c₀).toOrientedPDCode.totalSelfWrithe = G.writhe ∧
      (hG.gaussCode c₀).toOrientedPDCode.doubledTotalLinkingNumber = 0 :=
  let ⟨hw, hl⟩ := gaussCode_writhe_selfLinking (hG.gaussCode c₀)
  ⟨hw.trans (hG.writhe_gaussCode_eq_writhe c₀), hl⟩

/-- Changing the starting column of a knot grid diagram yields Reidemeister-equivalent oriented PD
codes. -/
theorem gridIsKnot_gaussCode_reidemeisterEquiv_basepoint {n : ℕ} {G : GridDiagram n}
    (hG : G.IsKnot) (c₀ c₁ : Fin n) :
    OrientedPDCode.ReidemeisterEquiv
      (hG.gaussCode c₀).toOrientedPDCode (hG.gaussCode c₁).toOrientedPDCode :=
  hG.reidemeisterEquiv_toOrientedPDCode_gaussCode c₀ c₁

private def hopfMatchingMap (p : Fin 2 × Fin 4) : Fin 2 × Fin 4 :=
  (p.1 + 1, if p.2 = 0 then 1 else if p.2 = 1 then 0 else if p.2 = 2 then 3 else 2)

private def hopfMatchingPerm : Equiv.Perm (Fin 2 × Fin 4) :=
  ⟨hopfMatchingMap, hopfMatchingMap, by decide, by decide⟩

private def hopfEdgePair : PerfectMatching (Fin (4 * 2)) :=
  PerfectMatching.congr (PDCode.crossingSlotEquiv 2)
    (PerfectMatching.mk hopfMatchingPerm (by decide) (by decide))

private theorem hopfEdgePair_apply (c : Fin 2) (s : Fin 4) :
    hopfEdgePair.val (PDCode.crossingSlotEquiv 2 (c, s)) =
      PDCode.crossingSlotEquiv 2 (hopfMatchingPerm (c, s)) := by
  rw [hopfEdgePair, PerfectMatching.congr_val_apply, Equiv.symm_apply_apply,
    PerfectMatching.val_mk]

/-- The canonical `2`-crossing planar oriented PD-code of the positive Hopf link (`halfEdge = 1`,
all crossings positive, two linked components). -/
def hopfLinkCode : OrientedPDCode 2 where
  halfEdge := 1
  edgePair := hopfEdgePair
  crossinglessComponentCount := 0
  overPair := fun _ ↦ true
  orientation := fun h ↦ decide (h.val % 4 = 1 ∨ h.val % 4 = 2)
  orientation_edgePair := by
    intro h
    obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 2).surjective h
    rw [hopfEdgePair_apply, PDCode.crossingSlotEquiv_apply_val_mod_four,
      PDCode.crossingSlotEquiv_apply_val_mod_four]
    fin_cases c <;> fin_cases s <;> decide
  orientation_oppositeCrossingSlot := by
    intro i s
    simp only [Equiv.Perm.coe_one, id_eq,
      PDCode.crossingSlotEquiv_apply_val_mod_four, PDCode.oppositeCrossingSlot_apply]
    fin_cases s <;> decide
  crossinglessComponents := 0
  card_crossinglessComponents := rfl

private theorem hopfLinkCode_halfEdge : hopfLinkCode.toPDCode.halfEdge = 1 := rfl

private theorem hopfLinkCode_crossing (c : Fin 2) (s : Fin 4) :
    hopfLinkCode.toPDCode.crossing c s = PDCode.crossingSlotEquiv 2 (c, s) := by
  rw [PDCode.crossing_apply, hopfLinkCode_halfEdge, Equiv.Perm.coe_one, id_eq]

private theorem hopfLinkCode_edgePair_apply (c : Fin 2) (s : Fin 4) :
    hopfLinkCode.edgePair.val (PDCode.crossingSlotEquiv 2 (c, s)) =
      PDCode.crossingSlotEquiv 2 (hopfMatchingPerm (c, s)) :=
  hopfEdgePair_apply c s

private theorem hopfLinkCode_crossingTurn (c : Fin 2) (s : Fin 4) :
    hopfLinkCode.toPDCode.crossingTurn (PDCode.crossingSlotEquiv 2 (c, s)) =
      PDCode.crossingSlotEquiv 2 (c, PDCode.oppositeCrossingSlot s) := by
  have hct := hopfLinkCode.toPDCode.crossingTurn_crossing c s
  rwa [hopfLinkCode_halfEdge, Equiv.Perm.coe_one, id_eq, hopfLinkCode_crossing] at hct

private theorem hopfLinkCode_crossingRotation (c : Fin 2) (s : Fin 4) :
    hopfLinkCode.toPDCode.crossingRotation (PDCode.crossingSlotEquiv 2 (c, s)) =
      PDCode.crossingSlotEquiv 2 (c, s + 1) := by
  have hr := hopfLinkCode.toPDCode.crossingRotation_crossing c s
  rwa [hopfLinkCode_halfEdge, Equiv.Perm.coe_one, id_eq, hopfLinkCode_crossing] at hr

private theorem hopf_orbitCount_eq_four (p : Equiv.Perm (Fin (4 * 2)))
    (forest : List ((Fin 2 × Fin 4) × (Fin 2 × Fin 4)))
    (hfor : forest.IsSwapForest) (hlen : forest.length = 4)
    (hp : ∀ c : Fin 2, ∀ s : Fin 4,
      p (PDCode.crossingSlotEquiv 2 (c, s)) =
        PDCode.crossingSlotEquiv 2
          ((forest.reverse.map (Function.uncurry Equiv.swap)).prod (c, s))) :
    orbitCount p = 4 := by
  have heq : p = (PDCode.crossingSlotEquiv 2).permCongr
      (forest.reverse.map (Function.uncurry Equiv.swap)).prod :=
    Equiv.ext fun h ↦ by
      obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 2).surjective h
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, hp]
  have hcount := hfor.orbitCount_add_length
  have hcard : Nat.card (Fin 2 × Fin 4) = 8 := by simp
  rw [heq, Equiv.orbitCount_permCongr]
  omega

private theorem hopfLinkCode_isConnected :
    hopfLinkCode.toPDCode.toPermutationTriple.IsConnected := by
  rw [PermutationTriple.isConnected_iff]
  refine ⟨by decide, ⟨fun x y ↦ ?_⟩⟩
  have hrot := hopfLinkCode.toPDCode.crossingRotation_mem_monodromyGroup
  have hedg := hopfLinkCode.toPDCode.edgePair_mem_monodromyGroup
  have hzero (z : Fin (4 * 2)) :
      ∃ g : hopfLinkCode.toPDCode.toPermutationTriple.monodromyGroup,
        g • (PDCode.crossingSlotEquiv 2 (0, 0)) = z := by
    have hpow (c : Fin 2) (k : ℕ) :
        (hopfLinkCode.toPDCode.crossingRotation ^ k) (PDCode.crossingSlotEquiv 2 (c, 0)) =
          PDCode.crossingSlotEquiv 2 (c, Fin.ofNat 4 k) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, hopfLinkCode_crossingRotation]
        congr 2
        exact Fin.ext (by simp [Fin.val_add, Nat.add_mod])
    obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 2).surjective z
    fin_cases c
    · exact ⟨⟨hopfLinkCode.toPDCode.crossingRotation ^ s.val, Subgroup.pow_mem _ hrot _⟩,
        by simpa using hpow 0 s.val⟩
    · refine ⟨⟨hopfLinkCode.toPDCode.crossingRotation ^ s.val *
        (hopfLinkCode.toPDCode.edgePair.val * hopfLinkCode.toPDCode.crossingRotation),
        Subgroup.mul_mem _ (Subgroup.pow_mem _ hrot _) (Subgroup.mul_mem _ hedg hrot)⟩, ?_⟩
      change (hopfLinkCode.toPDCode.crossingRotation ^ s.val)
        (hopfLinkCode.toPDCode.edgePair.val
          (hopfLinkCode.toPDCode.crossingRotation (PDCode.crossingSlotEquiv 2 (0, 0)))) = _
      rw [hopfLinkCode_crossingRotation, hopfLinkCode_edgePair_apply]
      simpa [hopfMatchingPerm, hopfMatchingMap] using hpow 1 s.val
  obtain ⟨gx, hgx⟩ := hzero x
  obtain ⟨gy, hgy⟩ := hzero y
  exact ⟨gy * gx⁻¹, by rw [mul_smul, ← hgx, inv_smul_smul, hgy]⟩

/-- The canonical positive Hopf link PD-code `hopfLinkCode` is planar. -/
theorem isPlanar_hopfLinkCode : hopfLinkCode.toPDCode.IsPlanar := by
  rw [PDCode.isPlanar_iff_faceCount_eq_of_isConnected hopfLinkCode_isConnected,
    PDCode.faceCount_def]
  refine hopf_orbitCount_eq_four _
    [((0, 0), (1, 0)), ((0, 1), (1, 3)), ((0, 2), (1, 2)), ((0, 3), (1, 1))]
    (by simp [Equiv.swap_apply_def]) rfl fun c s ↦ ?_
  rw [PDCode.facePerm_apply, hopfLinkCode_crossingRotation, hopfLinkCode_edgePair_apply]
  congr 1; fin_cases c <;> fin_cases s <;>
    simp [hopfMatchingPerm, hopfMatchingMap, Equiv.swap_apply_def]

/-- `hopfLinkCode` has `2` link components. -/
@[simp]
theorem componentCount_hopfLinkCode : hopfLinkCode.toPDCode.componentCount = 2 := by
  have horb : orbitCount hopfLinkCode.toPDCode.componentPerm = 4 :=
    hopf_orbitCount_eq_four _
      [((0, 0), (1, 3)), ((0, 1), (1, 2)), ((0, 2), (1, 1)), ((0, 3), (1, 0))]
      (by simp [Equiv.swap_apply_def]) rfl fun c s ↦ by
      rw [PDCode.componentPerm_apply, hopfLinkCode_edgePair_apply, hopfLinkCode_crossingTurn]
      congr 1
      fin_cases c <;> fin_cases s <;>
        simp [hopfMatchingPerm, hopfMatchingMap, PDCode.oppositeCrossingSlot_apply,
          Equiv.swap_apply_def]
  rw [PDCode.componentCount_eq, PDCode.crossingComponentCount_def, horb]; rfl

/-- `hopfLinkCode` has writhe `2`. -/
@[simp]
theorem writhe_hopfLinkCode : hopfLinkCode.writhe = 2 := by
  rw [OrientedPDCode.writhe_def, Fin.sum_univ_two]
  have hc (i : Fin 2) : hopfLinkCode.crossingSign i = 1 := by
    rw [OrientedPDCode.crossingSign_eq_one_iff]
    change Bool.xor (decide ((hopfLinkCode.toPDCode.crossing i 0).val % 4 = 1 ∨
        (hopfLinkCode.toPDCode.crossing i 0).val % 4 = 2))
      (decide ((hopfLinkCode.toPDCode.crossing i 1).val % 4 = 1 ∨
        (hopfLinkCode.toPDCode.crossing i 1).val % 4 = 2)) = true
    rw [hopfLinkCode_crossing, hopfLinkCode_crossing,
      PDCode.crossingSlotEquiv_apply_val_mod_four, PDCode.crossingSlotEquiv_apply_val_mod_four]
    decide
  rw [hc 0, hc 1]; norm_num

/-- `hopfLinkCode` has zero self-writhe (`totalSelfWrithe = 0`). -/
@[simp]
theorem totalSelfWrithe_hopfLinkCode : hopfLinkCode.totalSelfWrithe = 0 := by
  rw [OrientedPDCode.totalSelfWrithe_def]
  refine Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun hEq ↦ ?_
  have ho (s : Fin 4) (hs : s = 1 ∨ s = 2) :
      hopfLinkCode.orientation (PDCode.crossingSlotEquiv 2 (c, s)) = true := by
    change decide ((PDCode.crossingSlotEquiv 2 (c, s)).val % 4 = 1 ∨
      (PDCode.crossingSlotEquiv 2 (c, s)).val % 4 = 2) = true
    rw [PDCode.crossingSlotEquiv_apply_val_mod_four]; rcases hs with rfl | rfl <;> decide
  have ho1 := ho 1 (.inl rfl)
  have ho2 := ho 2 (.inr rfl)
  have hstep (a : Fin 2) (b : Fin 4) :
      hopfLinkCode.toPDCode.componentPerm (PDCode.crossingSlotEquiv 2 (a, b)) =
        PDCode.crossingSlotEquiv 2 ((hopfMatchingPerm (a, b)).1,
          PDCode.oppositeCrossingSlot (hopfMatchingPerm (a, b)).2) := by
    rw [PDCode.componentPerm_apply, hopfLinkCode_edgePair_apply, hopfLinkCode_crossingTurn]
  rw [← hopfLinkCode.componentOfHalfEdge_crossing_of_isOver (s := 1)
      (by rw [PDCode.isOver_def]; rfl),
    ← hopfLinkCode.componentOfHalfEdge_crossing_of_isOver_eq_false (s := 2)
      (by rw [PDCode.isOver_def]; rfl),
    hopfLinkCode_crossing, hopfLinkCode_crossing,
    hopfLinkCode.componentOfHalfEdge_of_orientation_true ho1,
    hopfLinkCode.componentOfHalfEdge_of_orientation_true ho2,
    OrientedPDCode.componentOfOutgoing_eq_iff] at hEq
  obtain ⟨m, hm⟩ := hEq.exists_nat_pow_eq
  have hpow (r : ℕ) : ((hopfLinkCode.componentPermOutgoing ^ r)
      ⟨PDCode.crossingSlotEquiv 2 (c, 1), ho1⟩).val =
      (hopfLinkCode.toPDCode.componentPerm ^ r) (PDCode.crossingSlotEquiv 2 (c, 1)) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, OrientedPDCode.componentPermOutgoing_apply,
        pow_succ', Equiv.Perm.mul_apply]
      exact congrArg hopfLinkCode.toPDCode.componentPerm ih
  have h2 : hopfLinkCode.toPDCode.componentPerm ^ 2 = 1 :=
    Equiv.ext fun h ↦ by
      obtain ⟨⟨c', s'⟩, rfl⟩ := (PDCode.crossingSlotEquiv 2).surjective h
      change hopfLinkCode.toPDCode.componentPerm
        (hopfLinkCode.toPDCode.componentPerm (PDCode.crossingSlotEquiv 2 (c', s'))) =
        PDCode.crossingSlotEquiv 2 (c', s')
      rw [hstep, hstep]; congr 1
      fin_cases c' <;> fin_cases s' <;>
        simp [hopfMatchingPerm, hopfMatchingMap, PDCode.oppositeCrossingSlot_apply]
  have hval : (hopfLinkCode.toPDCode.componentPerm ^ (m % 2))
      (PDCode.crossingSlotEquiv 2 (c, 1)) = PDCode.crossingSlotEquiv 2 (c, 2) := by
    have hv := congrArg Subtype.val hm
    rw [hpow m] at hv
    have hm2 : hopfLinkCode.toPDCode.componentPerm ^ m =
        hopfLinkCode.toPDCode.componentPerm ^ (m % 2) := by
      conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul, h2, one_pow, one_mul]
    rwa [hm2] at hv
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · rw [h0, pow_zero, Equiv.Perm.coe_one, id_eq] at hval
    have h12 : (1 : Fin 4) = 2 := congrArg Prod.snd ((PDCode.crossingSlotEquiv 2).injective hval)
    exact absurd h12 (by decide)
  · rw [h1, pow_one, hstep] at hval
    have hp := (PDCode.crossingSlotEquiv 2).injective hval
    fin_cases c <;>
      simp [hopfMatchingPerm, hopfMatchingMap, PDCode.oppositeCrossingSlot_apply] at hp

/-- `hopfLinkCode` has doubled total linking number `2`. -/
@[simp]
theorem doubledTotalLinkingNumber_hopfLinkCode : hopfLinkCode.doubledTotalLinkingNumber = 2 := by
  have h := hopfLinkCode.writhe_eq_totalSelfWrithe_add_doubledTotalLinkingNumber
  rw [totalSelfWrithe_hopfLinkCode, writhe_hopfLinkCode] at h
  omega

private theorem hopf_const_stateLoopCount (b : Bool)
    (forest : List ((Fin 2 × Fin 4) × (Fin 2 × Fin 4)))
    (hfor : forest.IsSwapForest) (hlen : forest.length = 4)
    (hstep : ∀ c : Fin 2, ∀ s : Fin 4,
      ((hopfMatchingPerm (c, s)).1, PDCode.slotSmoothing b (hopfMatchingPerm (c, s)).2) =
        (forest.reverse.map (Function.uncurry Equiv.swap)).prod (c, s)) :
    hopfLinkCode.toPDCode.stateLoopCount (fun _ ↦ b) = 2 := by
  have horb : orbitCount (hopfLinkCode.toPDCode.statePerm (fun _ ↦ b)) = 4 :=
    hopf_orbitCount_eq_four _ forest hfor hlen fun c s ↦ by
      rw [PDCode.statePerm_apply, hopfLinkCode_edgePair_apply]
      have hsm := hopfLinkCode.toPDCode.smoothingTurn_crossing
        (hopfLinkCode.toPDCode.smoothingChoice (fun _ ↦ b))
        (hopfMatchingPerm (c, s)).1 (hopfMatchingPerm (c, s)).2
      have hch : hopfLinkCode.toPDCode.smoothingChoice (fun _ ↦ b)
          (hopfMatchingPerm (c, s)).1 = b := by
        cases b
        · rw [PDCode.smoothingChoice_of_false _ rfl]; rfl
        · rw [PDCode.smoothingChoice_of_true _ rfl]; rfl
      rw [hch, hopfLinkCode_halfEdge, Equiv.Perm.coe_one, id_eq, hopfLinkCode_crossing] at hsm
      rw [hsm, hstep]
  rw [PDCode.stateLoopCount_def, horb]; rfl

/-- `hopfLinkCode` has `2` all-`A` smoothing circles. -/
@[simp] theorem allALoopCount_hopfLinkCode : hopfLinkCode.toPDCode.allALoopCount = 2 := by
  rw [PDCode.allALoopCount_def]
  exact hopf_const_stateLoopCount true
    [((0, 0), (1, 0)), ((0, 1), (1, 1)), ((0, 2), (1, 2)), ((0, 3), (1, 3))]
    (by simp [Equiv.swap_apply_def]) rfl fun c s ↦ by
    fin_cases c <;> fin_cases s <;>
      simp [hopfMatchingPerm, hopfMatchingMap, PDCode.slotSmoothing_true, Equiv.swap_apply_def]

/-- `hopfLinkCode` has `2` all-`B` smoothing circles. -/
@[simp] theorem allBLoopCount_hopfLinkCode : hopfLinkCode.toPDCode.allBLoopCount = 2 := by
  rw [PDCode.allBLoopCount_def]
  exact hopf_const_stateLoopCount false
    [((0, 0), (1, 2)), ((0, 1), (1, 3)), ((0, 2), (1, 0)), ((0, 3), (1, 1))]
    (by simp [Equiv.swap_apply_def]) rfl fun c s ↦ by
    fin_cases c <;> fin_cases s <;>
      simp [hopfMatchingPerm, hopfMatchingMap, PDCode.slotSmoothing_false, Equiv.swap_apply_def]

/-- Multi-component contrast: the positive Hopf link `hopfLinkCode` has writhe `2` arising
entirely from inter-component linking (`totalSelfWrithe = 0`, `doubledTotalLinkingNumber = 2`). -/
theorem hopfLink_selfWrithe_linking_contrast :
    hopfLinkCode.totalSelfWrithe = 0 ∧
      hopfLinkCode.doubledTotalLinkingNumber = 2 ∧
      hopfLinkCode.writhe = 2 :=
  ⟨totalSelfWrithe_hopfLinkCode, doubledTotalLinkingNumber_hopfLinkCode, writhe_hopfLinkCode⟩

/-- The positive Hopf link is not Reidemeister equivalent to the PD code of any based oriented
Gauss code, obstructed directly by link component count invariance (`2 ≠ 1`). -/
theorem hopfLink_not_reidemeisterEquiv_gaussCode {n : ℕ} (G : BasedOrientedGaussCode n) :
    ¬ OrientedPDCode.ReidemeisterEquiv hopfLinkCode G.toOrientedPDCode := fun hEq ↦ by
  have hc := hEq.componentCount_eq
  rw [componentCount_hopfLinkCode, G.toOrientedPDCode_componentCount] at hc; omega

/-- Reversing the orientation of an adjoined crossing-free circle yields a Reidemeister-equivalent
oriented PD code. -/
theorem unknot_reidemeisterEquiv_orientation {n : ℕ} (D : OrientedPDCode n) (o : Bool) :
    OrientedPDCode.ReidemeisterEquiv (D.adjoinCircle o) (D.adjoinCircle (!o)) :=
  OrientedPDCode.reidemeisterEquiv_adjoinCircle_not D o

end WritheSelfLinking

/-! ### Section 3: Grid-State Maslov and Alexander Grading Parity -/

section GridGradingParity

/-- Signed parity of the `O`-Maslov grading `G.maslovOℤ x` in terms of permutation signs and grid
size `n`. -/
theorem gridState_maslovO_negOnePow {n : ℕ} (G : GridDiagram n) (x : GridState n) :
    (G.maslovOℤ x).negOnePow =
      Equiv.Perm.sign x.toPerm * Equiv.Perm.sign G.O.toPerm * ((n : ℤ) + 1).negOnePow :=
  G.negOnePow_maslovOℤ x

/-- Signed parity of the `X`-Maslov grading `G.maslovXℤ x` in terms of permutation signs and grid
size `n`. -/
theorem gridState_maslovX_negOnePow {n : ℕ} (G : GridDiagram n) (x : GridState n) :
    (G.maslovXℤ x).negOnePow =
      Equiv.Perm.sign x.toPerm * Equiv.Perm.sign G.X.toPerm * ((n : ℤ) + 1).negOnePow :=
  G.negOnePow_maslovXℤ x

/-- **Maslov grading sum parity theorem for grid diagrams**: for any grid diagram `G` of size `n`
and any grid state `x`, the parity of `M_O(x) + M_X(x)` depends only on `n` and `G.componentCount`,
independently of the state `x`. -/
theorem gridState_maslovGrading_parity {n : ℕ} (G : GridDiagram n) (x : GridState n) :
    (G.maslovOℤ x + G.maslovXℤ x).negOnePow = ((n : ℤ) + G.componentCount).negOnePow := by
  rw [Int.negOnePow_add, gridState_maslovO_negOnePow, gridState_maslovX_negOnePow,
    ← G.sign_O_mul_sign_X]
  rcases Int.units_eq_one_or (Equiv.Perm.sign x.toPerm) with hx | hx <;>
    rcases Int.units_eq_one_or ((n : ℤ) + 1).negOnePow with hn | hn <;> simp [hx, hn]

/-- The parity of the difference `M_O(x) - M_O(y)` between any two grid states equals the product
of their permutation signs. -/
theorem gridState_maslovO_diff_parity {n : ℕ} (G : GridDiagram n) (x y : GridState n) :
    (G.maslovOℤ x - G.maslovOℤ y).negOnePow =
      Equiv.Perm.sign x.toPerm * Equiv.Perm.sign y.toPerm := by
  rw [Int.negOnePow_sub, gridState_maslovO_negOnePow, gridState_maslovO_negOnePow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign G.O.toPerm) with hO | hO <;>
    rcases Int.units_eq_one_or ((n : ℤ) + 1).negOnePow with hn | hn <;> simp [hO, hn]

/-- The parity of the difference `M_X(x) - M_X(y)` between any two grid states equals the product
of their permutation signs. -/
theorem gridState_maslovX_diff_parity {n : ℕ} (G : GridDiagram n) (x y : GridState n) :
    (G.maslovXℤ x - G.maslovXℤ y).negOnePow =
      Equiv.Perm.sign x.toPerm * Equiv.Perm.sign y.toPerm := by
  simpa only [GridDiagram.maslovOℤ_swapMarkings] using
    gridState_maslovO_diff_parity G.swapMarkings x y

/-- Specialization of the Maslov sum parity theorem to knot grid diagrams (`componentCount = 1`). -/
theorem gridState_maslovGrading_parity_isKnot {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (x : GridState n) :
    (G.maslovOℤ x + G.maslovXℤ x).negOnePow = ((n : ℤ) + 1).negOnePow := by
  rw [gridState_maslovGrading_parity, (GridDiagram.isKnot_def G).mp hG]; rfl

/-- Defining Maslov-difference identity for the doubled Alexander grading `2 A(x)`. -/
theorem gridState_alexanderTwo_eq {n : ℕ} (G : GridDiagram n) (x : GridState n) :
    G.alexanderTwoℤ x = G.maslovOℤ x - G.maslovXℤ x - ((n : ℤ) - 1) := G.alexanderTwoℤ_def x

/-- Signed parity of the doubled Alexander grading `2 A(x)`: it is even iff `G.componentCount` is
odd, and in particular always even for knot grids. -/
theorem gridState_alexanderTwo_parity {n : ℕ} (G : GridDiagram n) (x : GridState n) :
    (G.alexanderTwoℤ x).negOnePow = ((G.componentCount : ℤ) + 1).negOnePow :=
  G.negOnePow_alexanderTwoℤ x

/-- Combined Maslov–Alexander evenness relation: `M_O(x) + M_X(x) - 2 A(x) - (n - 1)` is always
even (in fact equal to `2 M_X(x)`). -/
theorem gridState_maslov_alexander_even_relation {n : ℕ} (G : GridDiagram n) (x : GridState n) :
    Even (G.maslovOℤ x + G.maslovXℤ x - G.alexanderTwoℤ x - ((n : ℤ) - 1)) :=
  ⟨G.maslovXℤ x, by rw [gridState_alexanderTwo_eq]; ring⟩

/-- Legendrian half-turn Maslov bridge: rotating a grid diagram by a half-turn preserves
`thurstonBennequin`, negates `doubleRotationNumber`, and transports `M_O(x⁻)` to `M_O(x⁺)`. -/
theorem gridState_legendrian_rotate_maslov_bridge {n : ℕ} (G : GridDiagram n) :
    G.rotate.maslovOℤ G.rotate.X = G.maslovOℤ G.xPlus ∧
      G.rotate.thurstonBennequin = G.thurstonBennequin ∧
      G.rotate.doubleRotationNumber = -G.doubleRotationNumber :=
  ⟨by rw [← G.halfTurn_xPlus, G.maslovOℤ_rotate_halfTurn],
    G.thurstonBennequin_rotate, G.doubleRotationNumber_rotate⟩

/-- Explicit Maslov and Alexander grading parities and canonical state evaluations on the `2 × 2`
unknot grid `GridDiagram.unknot 0`. -/
theorem unknotZero_maslov_alexander_parity (x : GridState 2) :
    ((GridDiagram.unknot 0).maslovOℤ x + (GridDiagram.unknot 0).maslovXℤ x).negOnePow = -1 ∧
      ((GridDiagram.unknot 0).alexanderTwoℤ x).negOnePow = 1 ∧
      (GridDiagram.unknot 0).maslovOℤ (GridDiagram.unknot 0).O = -1 ∧
      (GridDiagram.unknot 0).maslovXℤ (GridDiagram.unknot 0).O = 0 ∧
      (GridDiagram.unknot 0).alexanderTwoℤ (GridDiagram.unknot 0).X = 0 :=
  ⟨by rw [gridState_maslovGrading_parity_isKnot (GridDiagram.isKnot_unknot 0)]; decide,
    by rw [gridState_alexanderTwo_parity,
      (GridDiagram.isKnot_def (GridDiagram.unknot 0)).mp (GridDiagram.isKnot_unknot 0)]; decide,
    by simpa using (GridDiagram.unknot 0).maslovOℤ_O,
    GridDiagram.maslovXℤ_unknot_O 0, GridDiagram.alexanderTwoℤ_unknot_X 0⟩

/-- Explicit Maslov and Alexander grading parities on the `5 × 5` left-handed trefoil grid
`GridDiagram.torusLink 1 2`. -/
theorem torusLinkOneTwo_maslov_alexander_parity (x : GridState (1 + 1 + (2 + 1))) :
    ((GridDiagram.torusLink 1 2).maslovOℤ x +
        (GridDiagram.torusLink 1 2).maslovXℤ x).negOnePow = 1 ∧
      ((GridDiagram.torusLink 1 2).alexanderTwoℤ x).negOnePow = 1 ∧
      (GridDiagram.torusLink 1 2).maslovOℤ (GridDiagram.torusLink 1 2).O = -4 ∧
      (GridDiagram.torusLink 1 2).maslovXℤ (GridDiagram.torusLink 1 2).X = -4 :=
  ⟨by rw [gridState_maslovGrading_parity_isKnot GridDiagram.isKnot_torusLink_one_two]; decide,
    (by
      rw [gridState_alexanderTwo_parity,
        (GridDiagram.isKnot_def (GridDiagram.torusLink 1 2)).mp
          GridDiagram.isKnot_torusLink_one_two]
      decide),
    by simpa using (GridDiagram.torusLink 1 2).maslovOℤ_O,
    by simpa using (GridDiagram.torusLink 1 2).maslovXℤ_X⟩

end GridGradingParity

/-! ### Section 4: Grid Crossing-Count Bound and Cross-Representation Trefoil / Hopf Bridge -/

section CrossingBoundAndTrefoilBridge

private theorem sum_min_crossing_bound : ∀ n : ℕ,
    ∑ c : Fin n, min (min (2 * (c : ℕ)) (2 * (n - 1 - (c : ℕ)))) (n - 2) = n * (n - 2) / 2
  | 0 | 1 | 2 | 3 => rfl
  | n + 4 => by
    rw [Fin.sum_univ_succ, show min (min (2 * ((0 : Fin (n + 4)) : ℕ)) _) _ = 0 by simp, zero_add,
      Fin.sum_univ_castSucc,
      show min (min (2 * (((Fin.last (n + 2)).succ : Fin (n + 4)) : ℕ)) _) _ = 0 by simp, add_zero]
    have hmid (i : Fin (n + 2)) :
        min (min (2 * ((i.castSucc.succ : Fin (n + 4)) : ℕ))
          (2 * (n + 4 - 1 - ((i.castSucc.succ : Fin (n + 4)) : ℕ)))) (n + 4 - 2) =
          min (min (2 * (i : ℕ)) (2 * (n + 2 - 1 - (i : ℕ)))) (n + 2 - 2) + 2 := by
      have hi := i.isLt; simp only [Fin.val_succ, Fin.val_castSucc, min_def]; split_ifs <;> omega
    simp_rw [hmid]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      sum_min_crossing_bound (n + 2)]
    have heq : (n + 4) * (n + 2) = (n + 2) * n + 2 * ((n + 2) * 2) := by ring
    change (n + 2) * n / 2 + (n + 2) * 2 = (n + 4) * (n + 2) / 2
    rw [heq, Nat.add_mul_div_left _ _ Nat.two_pos]

private def gridColCrossings {n : ℕ} (G : GridDiagram n) (c : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun r ↦ G.IsCrossing (c, r)

private theorem sum_card_gridColCrossings {n : ℕ} (G : GridDiagram n) :
    ∑ c : Fin n, (gridColCrossings G c).card = G.crossings.card := by
  have heq : G.crossings = Finset.univ.biUnion fun c : Fin n ↦
      (gridColCrossings G c).image fun r ↦ (c, r) := by ext ⟨c, r⟩; simp [gridColCrossings]
  rw [heq, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun c _ ↦
      (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2).symm
  · intro c₁ _ c₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨_, _, h2⟩
    exact hne (Prod.mk.inj h2).1.symm

private theorem card_gridColCrossings_le {n : ℕ} (G : GridDiagram n) (c : Fin n) :
    (gridColCrossings G c).card ≤
      min (min (2 * (c : ℕ)) (2 * (n - 1 - (c : ℕ)))) (n - 2) := by
  have hside (s : Finset (Fin n)) (hs : gridColCrossings G c ⊆ s.image G.O ∪ s.image G.X) :
      (gridColCrossings G c).card ≤ 2 * s.card :=
    (Finset.card_le_card hs).trans <| (Finset.card_union_le _ _).trans <|
      (add_le_add Finset.card_image_le Finset.card_image_le).trans_eq (two_mul _).symm
  refine le_min (le_min ?_ ?_) ?_
  · rw [← Fin.card_Iio]; refine hside (Finset.Iio c) fun r hr ↦ ?_
    simp only [gridColCrossings, Finset.mem_filter, Finset.mem_univ, true_and,
      GridDiagram.isCrossing_iff_lt] at hr
    rcases min_lt_iff.mp hr.2.1 with hO | hX
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨G.O.transpose r, Finset.mem_Iio.mpr hO, G.O.apply_transpose_apply r⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨G.X.transpose r, Finset.mem_Iio.mpr hX, G.X.apply_transpose_apply r⟩)
  · rw [← Fin.card_Ioi]; refine hside (Finset.Ioi c) fun r hr ↦ ?_
    simp only [gridColCrossings, Finset.mem_filter, Finset.mem_univ, true_and,
      GridDiagram.isCrossing_iff_lt] at hr
    rcases lt_max_iff.mp hr.2.2 with hO | hX
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨G.O.transpose r, Finset.mem_Ioi.mpr hO, G.O.apply_transpose_apply r⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨G.X.transpose r, Finset.mem_Ioi.mpr hX, G.X.apply_transpose_apply r⟩)
  · have hsub : gridColCrossings G c ⊆ (Finset.univ.erase (G.O c)).erase (G.X c) := by
      intro r hr
      simp only [gridColCrossings, Finset.mem_filter, Finset.mem_univ, true_and,
        GridDiagram.isCrossing_iff, Set.mem_uIoo] at hr
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨?_, ?_, Finset.mem_univ r⟩ <;> rintro rfl
      · rcases hr.1 with ⟨_, hlt⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl _ hlt
      · rcases hr.1 with ⟨hlt, _⟩ | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
    calc (gridColCrossings G c).card
        ≤ ((Finset.univ.erase (G.O c)).erase (G.X c)).card := Finset.card_le_card hsub
      _ = (Finset.univ.erase (G.O c)).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(G.disjoint c).symm, Finset.mem_univ _⟩)
      _ = n - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; rfl

/-- **Quadratic crossing-count bound for grid diagrams**: every `n × n` grid diagram has at most
`n * (n - 2) / 2` crossings. -/
theorem gridDiagram_crossingCount_bound {n : ℕ} (G : GridDiagram n) :
    G.crossings.card ≤ n * (n - 2) / 2 := by
  rw [← sum_card_gridColCrossings G, ← sum_min_crossing_bound n]
  exact Finset.sum_le_sum fun c _ ↦ card_gridColCrossings_le G c

private def bipartiteOFun (m : ℕ) (c : Fin (2 * m)) : Fin (2 * m) :=
  ⟨if (c : ℕ) < m then m - 1 - (c : ℕ) else 3 * m - 1 - (c : ℕ),
    by have := c.isLt; split_ifs <;> omega⟩

private def bipartiteXFun (m : ℕ) (c : Fin (2 * m)) : Fin (2 * m) :=
  ⟨if (c : ℕ) < m then m + (c : ℕ) else (c : ℕ) - m, by have := c.isLt; split_ifs <;> omega⟩

private theorem bipartiteOFun_inv (m : ℕ) : Function.Involutive (bipartiteOFun m) :=
  fun c ↦ by have := c.isLt; ext; simp only [bipartiteOFun]; split_ifs <;> omega

private theorem bipartiteXFun_inv (m : ℕ) : Function.Involutive (bipartiteXFun m) :=
  fun c ↦ by have := c.isLt; ext; simp only [bipartiteXFun]; split_ifs <;> omega

/-- The extremal even-size bipartite grid diagram of size `2 * m`, attaining the maximal crossing
count `2 * m * (2 * m - 2) / 2`. -/
def bipartiteGrid (m : ℕ) : GridDiagram (2 * m) where
  O := ⟨(bipartiteOFun_inv m).toPerm⟩
  X := ⟨(bipartiteXFun_inv m).toPerm⟩
  disjoint c := by
    have := c.isLt; intro h; have hv := congrArg Fin.val h
    change (if (c : ℕ) < m then m - 1 - (c : ℕ) else 3 * m - 1 - (c : ℕ)) =
      (if (c : ℕ) < m then m + (c : ℕ) else (c : ℕ) - m) at hv
    split_ifs at hv <;> omega

/-- Exact crossing count of `bipartiteGrid m`: `2 * m * (m - 1)`. -/
@[simp, grind =]
theorem bipartiteGrid_crossings_card (m : ℕ) :
    (bipartiteGrid m).crossings.card = 2 * m * (m - 1) := by
  have hOval (c : Fin (2 * m)) : ((bipartiteGrid m).O c : ℕ) =
      if (c : ℕ) < m then m - 1 - (c : ℕ) else 3 * m - 1 - (c : ℕ) := rfl
  have hXval (c : Fin (2 * m)) : ((bipartiteGrid m).X c : ℕ) =
      if (c : ℕ) < m then m + (c : ℕ) else (c : ℕ) - m := rfl
  have hOtr : (bipartiteGrid m).O.transpose = (bipartiteGrid m).O :=
    GridState.ext fun r ↦ (bipartiteGrid m).O.toPerm.injective (by
      rw [GridState.apply_transpose_apply]; have := r.isLt; ext; rw [hOval, hOval]
      split_ifs <;> omega)
  have hXtr : (bipartiteGrid m).X.transpose = (bipartiteGrid m).X :=
    GridState.ext fun r ↦ (bipartiteGrid m).X.toPerm.injective (by
      rw [GridState.apply_transpose_apply]; have := r.isLt; ext; rw [hXval, hXval]
      split_ifs <;> omega)
  have hcr (c r : Fin (2 * m)) : (bipartiteGrid m).IsCrossing (c, r) ↔
      if (c : ℕ) < m then m - (c : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) < m + (c : ℕ)
      else (c : ℕ) - m + 1 ≤ (r : ℕ) ∧ (r : ℕ) < 3 * m - 1 - (c : ℕ) := by
    have := c.isLt; have := r.isLt
    rw [GridDiagram.isCrossing_iff, hOtr, hXtr, Set.mem_uIoo, Set.mem_uIoo]
    simp only [Fin.lt_def, hOval, hXval]; split_ifs <;> omega
  have hcol (c : Fin (2 * m)) : (gridColCrossings (bipartiteGrid m) c).card =
      if (c : ℕ) < m then 2 * (c : ℕ) else 2 * (2 * m - 1 - (c : ℕ)) := by
    have hc := c.isLt; rw [← Finset.card_image_of_injective _ Fin.val_injective]
    by_cases hcm : (c : ℕ) < m <;> simp only [hcm, ↓reduceIte]
    · rw [show (gridColCrossings (bipartiteGrid m) c).image Fin.val =
          Finset.Ico (m - (c : ℕ)) (m + (c : ℕ)) by
        ext k; simp only [Finset.mem_image, gridColCrossings, Finset.mem_filter, Finset.mem_univ,
          true_and, hcr, hcm, ↓reduceIte, Finset.mem_Ico]
        exact ⟨fun ⟨_, hr, hkr⟩ ↦ hkr ▸ hr, fun hk ↦ ⟨⟨k, by omega⟩, hk, rfl⟩⟩, Nat.card_Ico]
      omega
    · rw [show (gridColCrossings (bipartiteGrid m) c).image Fin.val =
          Finset.Ico ((c : ℕ) - m + 1) (3 * m - 1 - (c : ℕ)) by
        ext k; simp only [Finset.mem_image, gridColCrossings, Finset.mem_filter, Finset.mem_univ,
          true_and, hcr, hcm, ↓reduceIte, Finset.mem_Ico]
        exact ⟨fun ⟨_, hr, hkr⟩ ↦ hkr ▸ hr, fun hk ↦ ⟨⟨k, by omega⟩, hk, rfl⟩⟩, Nat.card_Ico]
      omega
  rw [← sum_card_gridColCrossings]; simp_rw [hcol]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < m then 2 * k else 2 * (2 * m - 1 - k)) (2 * m),
    show Finset.range (2 * m) = Finset.Ico 0 m ∪ Finset.Ico m (2 * m) by
      rw [Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le m) (by omega)],
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 m (2 * m)),
    show ∑ k ∈ Finset.Ico 0 m, (if k < m then 2 * k else 2 * (2 * m - 1 - k)) =
        ∑ k ∈ Finset.range m, 2 * k by
      rw [← Finset.range_eq_Ico]
      exact Finset.sum_congr rfl fun k hk ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) h,
    show ∑ k ∈ Finset.Ico m (2 * m), (if k < m then 2 * k else 2 * (2 * m - 1 - k)) =
        ∑ j ∈ Finset.range m, 2 * j from Finset.sum_bij (fun k _ ↦ 2 * m - 1 - k)
      (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨2 * m - 1 - j, by rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega,
        by rw [Finset.mem_range] at hj; omega⟩)
      (fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ by rw [Finset.mem_Ico] at hk; omega),
    ← two_mul, ← Finset.mul_sum, Finset.sum_range_id]
  rcases m with _ | k
  · simp
  · obtain ⟨d, hd⟩ := (Nat.even_mul_succ_self k).two_dvd
    rw [Nat.add_sub_cancel, Nat.mul_comm (k + 1) k, hd, Nat.mul_div_right d Nat.two_pos]
    calc 2 * (2 * d) = 2 * (k * (k + 1)) := by rw [← hd]
      _ = 2 * (k + 1) * k := by ring

/-- Sharpness of the quadratic grid crossing bound on the even-size bipartite family
`bipartiteGrid m`. -/
theorem gridDiagram_crossingCount_bound_sharp (m : ℕ) :
    (bipartiteGrid m).crossings.card = 2 * m * (2 * m - 2) / 2 := by
  rw [bipartiteGrid_crossings_card]
  have hsub : 2 * m - 2 = 2 * (m - 1) := by omega
  rw [hsub, Nat.mul_left_comm (2 * m) 2 (m - 1), Nat.mul_div_right _ Nat.two_pos]

/-- The absolute value of a grid diagram's writhe is bounded by its crossing count. -/
theorem gridDiagram_writhe_abs_le_crossingCount {n : ℕ} (G : GridDiagram n) :
    |G.writhe| ≤ (G.crossings.card : ℤ) := by
  rw [G.writhe_def]
  calc |∑ p ∈ G.crossings, (G.crossingSign p : ℤ)|
      ≤ ∑ p ∈ G.crossings, |(G.crossingSign p : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _p ∈ G.crossings, (1 : ℤ) := Finset.sum_congr rfl fun p _ ↦ by
        rcases Int.units_eq_one_or (G.crossingSign p) with h | h <;> simp [h]
    _ = (G.crossings.card : ℤ) := by simp

/-- The absolute value of a grid diagram's writhe is bounded by `n * (n - 2) / 2`. -/
theorem gridDiagram_writhe_abs_bound {n : ℕ} (G : GridDiagram n) :
    |G.writhe| ≤ (n * (n - 2) / 2 : ℕ) :=
  (gridDiagram_writhe_abs_le_crossingCount G).trans
    (Nat.cast_le.mpr (gridDiagram_crossingCount_bound G))

/-- For any knot grid diagram `G`, the writhe of its extracted Gauss code is bounded in absolute
value by both `G.crossings.card` and `n * (n - 2) / 2`. -/
theorem gridIsKnot_gaussCode_writhe_abs_bound {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (c₀ : Fin n) :
    |(hG.gaussCode c₀).writhe| ≤ (G.crossings.card : ℤ) ∧
      |(hG.gaussCode c₀).writhe| ≤ (n * (n - 2) / 2 : ℕ) := by
  rw [hG.writhe_gaussCode_eq_writhe c₀]
  exact ⟨gridDiagram_writhe_abs_le_crossingCount G, gridDiagram_writhe_abs_bound G⟩

/-- Every grid diagram of size `n ≤ 2` is crossing-free. -/
theorem gridDiagram_crossingCount_le_two {n : ℕ} (G : GridDiagram n) (hn : n ≤ 2) :
    G.crossings.card = 0 := by
  have hb := gridDiagram_crossingCount_bound G
  have hz : n - 2 = 0 := by omega
  rw [hz, mul_zero, Nat.zero_div] at hb
  omega

private lemma orientedPDCode_zero_ext {D₁ D₂ : OrientedPDCode 0}
    (h : D₁.crossinglessComponents = D₂.crossinglessComponents) : D₁ = D₂ :=
  OrientedPDCode.ext (PDCode.ext (Equiv.ext fun x ↦ Fin.elim0 x)
    (Subtype.ext (Equiv.ext fun x ↦ Fin.elim0 x))
    (by rw [← D₁.card_crossinglessComponents, ← D₂.card_crossinglessComponents, h])
    (funext fun x ↦ Fin.elim0 x)) (funext fun x ↦ Fin.elim0 x) h

private lemma gaussCode_zero_reidemeisterEquiv_unknot (D : BasedOrientedGaussCode 0) :
    OrientedPDCode.ReidemeisterEquiv D.toOrientedPDCode (OrientedPDCode.unknot true) := by
  have hc : D.toOrientedPDCode.crossinglessComponents.card = 1 := by
    rw [D.toOrientedPDCode.card_crossinglessComponents]
    have hcomp := D.toOrientedPDCode_componentCount
    rwa [PDCode.componentCount_eq, PDCode.crossingComponentCount_eq_zero, zero_add] at hcomp
  obtain ⟨o, ho⟩ := Multiset.card_eq_one.mp hc
  rw [orientedPDCode_zero_ext (D₁ := D.toOrientedPDCode) (D₂ := OrientedPDCode.unknot o)
    (by simpa using ho)]
  cases o
  · have hadj := OrientedPDCode.reidemeisterEquiv_adjoinCircle_not OrientedPDCode.empty false
    rwa [orientedPDCode_zero_ext (D₁ := OrientedPDCode.empty.adjoinCircle false)
        (D₂ := OrientedPDCode.unknot false) (by simp),
      orientedPDCode_zero_ext (D₁ := OrientedPDCode.empty.adjoinCircle !false)
        (D₂ := OrientedPDCode.unknot true) (by simp)] at hadj
  · exact OrientedPDCode.ReidemeisterEquiv.refl _

private lemma gaussCode_reidemeisterEquiv_unknot_of_le_one {m : ℕ} (hm : m ≤ 1)
    (D : BasedOrientedGaussCode m) :
    OrientedPDCode.ReidemeisterEquiv D.toOrientedPDCode (OrientedPDCode.unknot true) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · exact gaussCode_zero_reidemeisterEquiv_unknot D
  · have h01 : D.partner.val 0 = 1 := by
      have hne := D.partner.apply_ne 0
      generalize hx : D.partner.val 0 = x at hne; fin_cases x
      · exact (hne rfl).elim
      · rfl
    have hEq : D = BasedOrientedGaussCode.empty.insertKink 0 (D.over 0) (D.sign 0) := by
      apply BasedOrientedGaussCode.ext (funext fun _ ↦ Subsingleton.elim _ _)
      · funext i
        have h0 : BasedOrientedGaussCode.kinkVisitEquiv 0 0 (.inr 0) = 0 :=
          Fin.ext (by rw [BasedOrientedGaussCode.kinkVisitEquiv_apply_inr_val]; rfl)
        have h1 : BasedOrientedGaussCode.kinkVisitEquiv 0 0 (.inr 1) = 1 :=
          Fin.ext (by rw [BasedOrientedGaussCode.kinkVisitEquiv_apply_inr_val]; rfl)
        fin_cases i
        · change D.over 0 =
            (BasedOrientedGaussCode.empty.insertKink 0 (D.over 0) (D.sign 0)).over 0
          rw [← h0, BasedOrientedGaussCode.over_insertKink_inr_zero]
        · change D.over 1 =
            (BasedOrientedGaussCode.empty.insertKink 0 (D.over 0) (D.sign 0)).over 1
          rw [← h1, BasedOrientedGaussCode.over_insertKink_inr_one, h1, ← h01, D.over_partner]
      · funext i; fin_cases i
        exact (BasedOrientedGaussCode.sign_insertKink_last (D := BasedOrientedGaussCode.empty)
          (k := 0) (o := D.over 0) (s := D.sign 0)).symm
    rw [hEq]
    exact (BasedOrientedGaussCode.reidemeisterEquiv_toOrientedPDCode_insertKink
      BasedOrientedGaussCode.empty 0 (D.over 0) (D.sign 0)).symm.trans
      (gaussCode_zero_reidemeisterEquiv_unknot BasedOrientedGaussCode.empty)

/-- Every `3 × 3` grid diagram represents a single-component knot. -/
theorem gridDiagram_three_isKnot (G : GridDiagram 3) : G.IsKnot := by
  rw [GridDiagram.isKnot_def, GridDiagram.componentCount_eq_orbitCount]
  have hne := G.componentPerm_apply_ne_self
  have hp : G.componentPerm = finRotate 3 ∨ G.componentPerm = (finRotate 3)⁻¹ := by
    have h0 := hne 0; have h1 := hne 1; have h2 := hne 2
    have h01 : G.componentPerm 0 ≠ G.componentPerm 1 := fun h ↦
      absurd (G.componentPerm.injective h) (by decide)
    have h02 : G.componentPerm 0 ≠ G.componentPerm 2 := fun h ↦
      absurd (G.componentPerm.injective h) (by decide)
    have h12 : G.componentPerm 1 ≠ G.componentPerm 2 := fun h ↦
      absurd (G.componentPerm.injective h) (by decide)
    revert h0 h1 h2 h01 h02 h12
    generalize ha : G.componentPerm 0 = a, hb : G.componentPerm 1 = b, hc : G.componentPerm 2 = c
    intro h0 h1 h2 h01 h02 h12
    fin_cases a <;> fin_cases b <;> fin_cases c <;> try contradiction
    · left; ext x; fin_cases x <;> simp [ha, hb, hc]
    · right; ext x; fin_cases x <;> simp [ha, hb, hc]
  rcases hp with h | h <;> rw [h]
  · simp
  · rw [Equiv.Perm.orbitCount_inv]; simp

/-- Every `3 × 3` grid diagram has at most `1` crossing and has a Gauss code whose oriented PD
code is Reidemeister equivalent to the standard oriented unknot. -/
theorem gridDiagram_three_crossingCount_and_unknot (G : GridDiagram 3) (c₀ : Fin 3) :
    G.crossings.card ≤ 1 ∧
      OrientedPDCode.ReidemeisterEquiv
        ((gridDiagram_three_isKnot G).gaussCode c₀).toOrientedPDCode
        (OrientedPDCode.unknot true) := by
  have hle : G.crossings.card ≤ 1 := gridDiagram_crossingCount_bound G
  exact ⟨hle, gaussCode_reidemeisterEquiv_unknot_of_le_one hle
    ((gridDiagram_three_isKnot G).gaussCode c₀)⟩

/-! #### Canonical `3`-Crossing Trefoil Gauss Code and Cross-Representation Equivalences -/

private def trefoilPartnerPerm : Equiv.Perm (Fin (2 * 3)) :=
  ⟨fun i ↦ ⟨(i.val + 3) % 6, Nat.mod_lt _ (by decide)⟩,
   fun i ↦ ⟨(i.val + 3) % 6, Nat.mod_lt _ (by decide)⟩, by decide, by decide⟩

/-- The canonical `3`-crossing alternating right-handed trefoil based oriented Gauss code with
traversal word `O₀, U₁, O₂, U₀, O₁, U₂` and all crossing signs `+1`. -/
def trefoilGaussCode : BasedOrientedGaussCode 3 where
  visit i := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
  over i := decide (i.val % 2 = 0)
  sign _ := 1
  partner := ⟨trefoilPartnerPerm, isPerfectMatching_iff.mpr ⟨by decide, by decide⟩⟩
  visit_eq_iff := by decide
  over_partner := by decide

/-- Visit crossing label of `trefoilGaussCode`. -/
@[simp, grind =] theorem trefoilGaussCode_visit (i : Fin (2 * 3)) :
    trefoilGaussCode.visit i = ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩ := by rfl

/-- Over/under indicator of `trefoilGaussCode` (alternating on even/odd visits). -/
@[simp, grind =] theorem trefoilGaussCode_over (i : Fin (2 * 3)) :
    trefoilGaussCode.over i = decide (i.val % 2 = 0) := by rfl

/-- Every crossing sign of `trefoilGaussCode` is `+1`. -/
@[simp, grind =] theorem trefoilGaussCode_sign (c : Fin 3) : trefoilGaussCode.sign c = 1 := by rfl

/-- Partner visit involution of `trefoilGaussCode` (`i ↦ (i + 3) mod 6`). -/
@[simp, grind =] theorem trefoilGaussCode_partner (i : Fin (2 * 3)) :
    trefoilGaussCode.partner.val i = ⟨(i.val + 3) % 6, Nat.mod_lt _ (by decide)⟩ := by rfl

/-- The writhe of `trefoilGaussCode` is `3`. -/
theorem trefoilGaussCode_writhe : trefoilGaussCode.writhe = 3 := by
  rw [BasedOrientedGaussCode.writhe_def]; decide

/-- `trefoilGaussCode` is alternating. -/
theorem trefoilGaussCode_isAlternating : trefoilGaussCode.IsAlternating := by
  rw [BasedOrientedGaussCode.isAlternating_def]; intro i
  simp only [trefoilGaussCode_over]; rw [Fin.coe_finRotate_eq_ite]; revert i; decide

/-- `trefoilGaussCode` is canonical (crossings are labeled in order of first visit). -/
theorem trefoilGaussCode_isCanonical : trefoilGaussCode.IsCanonical := by
  rw [BasedOrientedGaussCode.isCanonical_iff_visit_lt_visit_iff]; intro i j
  simp only [trefoilGaussCode_visit, trefoilGaussCode_partner]; revert i j; decide

private def trefoilVisitSlotFun : Fin (2 * 3) × Bool → Fin 3 × Fin 4
  | (i, b) => (⟨i.val % 3, Nat.mod_lt _ (by decide)⟩,
      if i.val % 2 = 0 then (if b then 2 else 0) else (if b then 3 else 1))

private def trefoilSlotVisitFun : Fin 3 × Fin 4 → Fin (2 * 3) × Bool
  | (c, 0) => (⟨if c.val % 2 = 0 then c.val else c.val + 3, by split_ifs <;> omega⟩, false)
  | (c, 1) => (⟨if c.val % 2 = 0 then c.val + 3 else c.val, by split_ifs <;> omega⟩, false)
  | (c, 2) => (⟨if c.val % 2 = 0 then c.val else c.val + 3, by split_ifs <;> omega⟩, true)
  | (c, 3) => (⟨if c.val % 2 = 0 then c.val + 3 else c.val, by split_ifs <;> omega⟩, true)

private def trefoilVisitSlotEquiv : Fin (2 * 3) × Bool ≃ Fin 3 × Fin 4 :=
  ⟨trefoilVisitSlotFun, trefoilSlotVisitFun, by decide, by decide⟩

private def trefoilHalfEdgeEquiv : Fin (2 * 3) × Bool ≃ Fin (4 * 3) :=
  trefoilVisitSlotEquiv.trans (PDCode.crossingSlotEquiv 3)

private lemma trefoilGaussCode_crossingVisit_eq (c : Fin 3) (slot : Fin 4) :
    trefoilGaussCode.crossingVisit c slot = (trefoilSlotVisitFun (c, slot)).1 := by
  have h1 := trefoilGaussCode.visit_crossingVisit c slot
  have h2 := trefoilGaussCode.over_crossingVisit c slot
  generalize hx : trefoilGaussCode.crossingVisit c slot = i at h1 h2
  fin_cases c <;> fin_cases slot <;> fin_cases i <;> simp_all [trefoilSlotVisitFun]

private lemma trefoilGaussCode_relabel_eq_rightHandedTrefoil :
    trefoilGaussCode.toOrientedPDCode.relabel
        ((visitHalfEdgeEquiv 3).symm.trans trefoilHalfEdgeEquiv) (Equiv.refl (Fin 3)) =
      rightHandedTrefoilPDCode := by
  apply BasedOrientedGaussCode.relabel_toOrientedPDCode_eq (by decide)
    trefoilGaussCode rightHandedTrefoilPDCode trefoilHalfEdgeEquiv
  · intro i
    fin_cases i <;>
      dsimp only [trefoilHalfEdgeEquiv, Equiv.trans_apply, trefoilVisitSlotEquiv,
        trefoilVisitSlotFun] <;>
      rw [rightHandedTrefoilPDCode_edgePair_apply] <;>
      simp [trefoilVisitSlotFun, rightHandedTrefoilArcPair_pairs]
  · intro i b
    fin_cases i <;> cases b <;>
      dsimp only [trefoilHalfEdgeEquiv, Equiv.trans_apply, trefoilVisitSlotEquiv,
        trefoilVisitSlotFun] <;>
      rw [rightHandedTrefoilPDCode_orientation_crossing] <;> rfl
  · intro c slot
    rw [rightHandedTrefoilPDCode_halfEdge, Equiv.Perm.one_apply,
      trefoilGaussCode_crossingVisit_eq, BasedOrientedGaussCode.crossingOutgoing_def]
    simp only [trefoilGaussCode_sign, ↓reduceIte, trefoilHalfEdgeEquiv, Equiv.trans_apply]
    congr 1; fin_cases c <;> fin_cases slot <;> decide
  · exact rightHandedTrefoilPDCode_overPair
  · exact rightHandedTrefoilPDCode_crossinglessComponentCount

/-- **Exact relabeling identity between Gauss-code and PD-code trefoil**:
`trefoilGaussCode.toOrientedPDCode` equals `rightHandedTrefoilPDCode.relabel half cross`. -/
theorem exists_trefoilGaussCode_toOrientedPDCode_eq_relabel :
    ∃ (half : Equiv.Perm (Fin (4 * 3))) (cross : Equiv.Perm (Fin 3)),
      trefoilGaussCode.toOrientedPDCode = rightHandedTrefoilPDCode.relabel half cross := by
  let hEquiv : Equiv.Perm (Fin (4 * 3)) := (visitHalfEdgeEquiv 3).symm.trans trefoilHalfEdgeEquiv
  refine ⟨hEquiv.symm, Equiv.refl (Fin 3), ?_⟩
  rw [← trefoilGaussCode_relabel_eq_rightHandedTrefoil, OrientedPDCode.relabel_relabel,
    Equiv.self_trans_symm, Equiv.refl_trans, OrientedPDCode.relabel_refl]

/-- `trefoilGaussCode` is planar. -/
theorem trefoilGaussCode_isPlanar : trefoilGaussCode.IsPlanar := by
  obtain ⟨half, cross, hEq⟩ := exists_trefoilGaussCode_toOrientedPDCode_eq_relabel
  rw [BasedOrientedGaussCode.isPlanar_def, hEq, OrientedPDCode.relabel_toPDCode,
    PDCode.isPlanar_relabel]
  exact isPlanar_rightHandedTrefoilPDCode

/-- `trefoilGaussCode.toOrientedPDCode` is oriented Reidemeister equivalent to
`rightHandedTrefoilPDCode`. -/
theorem trefoilGaussCode_reidemeisterEquiv_rightHandedTrefoil :
    OrientedPDCode.ReidemeisterEquiv
      trefoilGaussCode.toOrientedPDCode rightHandedTrefoilPDCode := by
  obtain ⟨half, cross, hEq⟩ := exists_trefoilGaussCode_toOrientedPDCode_eq_relabel
  rw [hEq]
  exact (OrientedPDCode.reidemeisterEquiv_relabel rightHandedTrefoilPDCode half cross).symm

/-- The Jones polynomial of `trefoilGaussCode.toOrientedPDCode` is `T² + T⁶ - T⁸`. -/
theorem trefoilGaussCode_jonesPolynomial :
    trefoilGaussCode.toOrientedPDCode.jonesPolynomial = T 2 + T 6 - T 8 := by
  rw [trefoilGaussCode_reidemeisterEquiv_rightHandedTrefoil.jonesPolynomial_eq,
    jonesPolynomial_rightHandedTrefoilPDCode]

/-- The first elementary Alexander ideal of `trefoilGaussCode.toOrientedPDCode` is generated by
`T - 1 + T⁻¹`. -/
theorem trefoilGaussCode_elementaryIdeal_one :
    trefoilGaussCode.toOrientedPDCode.elementaryIdeal 1 =
      Ideal.span {(T 1 - 1 + T (-1) : ℤ[T;T⁻¹])} := by
  rw [trefoilGaussCode_reidemeisterEquiv_rightHandedTrefoil.elementaryIdeal_eq,
    OrientedPDCode.elementaryIdeal_rightHandedTrefoilPDCode_one]

/-- The all-`A` and all-`B` smoothing loop counts of `trefoilGaussCode.toOrientedPDCode` are `2`
and `3` respectively (verifying `(3 + 3) % 2 = 2 % 2`). -/
theorem trefoilGaussCode_allALoopCount_and_allBLoopCount :
    trefoilGaussCode.toOrientedPDCode.toPDCode.allALoopCount = 2 ∧
      trefoilGaussCode.toOrientedPDCode.toPDCode.allBLoopCount = 3 := by
  obtain ⟨half, cross, hEq⟩ := exists_trefoilGaussCode_toOrientedPDCode_eq_relabel
  have hA' : rightHandedTrefoilPDCode.toPDCode.allALoopCount = 2 := by
    have hseif : rightHandedTrefoilPDCode.seifertState = fun _ ↦ true :=
      funext fun i ↦ rightHandedTrefoilPDCode.seifertState_eq_true_iff.mpr
        (rightHandedTrefoilPDCode_crossingSign i)
    rw [PDCode.allALoopCount_def, ← hseif, ← OrientedPDCode.seifertCircleCount_def]
    exact OrientedPDCode.seifertCircleCount_rightHandedTrefoilPDCode
  have hA : trefoilGaussCode.toOrientedPDCode.toPDCode.allALoopCount = 2 := by
    rw [hEq, OrientedPDCode.relabel_toPDCode, PDCode.allALoopCount_relabel, hA']
  have hB : trefoilGaussCode.toOrientedPDCode.toPDCode.allBLoopCount = 3 := by
    rw [hEq, OrientedPDCode.relabel_toPDCode, PDCode.allBLoopCount_relabel]
    have hsum := PDCode.isAlternating_rightHandedTrefoilPDCode.allALoopCount_add_allBLoopCount
    rw [faceCount_rightHandedTrefoilPDCode, rightHandedTrefoilPDCode_crossinglessComponentCount,
      hA'] at hsum
    omega
  exact ⟨hA, hB⟩

/-- The mirror of `trefoilGaussCode` has Jones polynomial `T⁻² + T⁻⁶ - T⁻⁸`. -/
theorem trefoilGaussCode_mirror_jonesPolynomial :
    trefoilGaussCode.mirror.toOrientedPDCode.jonesPolynomial = T (-2) + T (-6) - T (-8) := by
  rw [BasedOrientedGaussCode.jonesPolynomial_toOrientedPDCode_mirror,
    trefoilGaussCode_jonesPolynomial]
  simp [map_add, map_sub]

private lemma trefoilGaussCode_mirror_reidemeisterEquiv_leftHandedTrefoil :
    OrientedPDCode.ReidemeisterEquiv
      trefoilGaussCode.mirror.toOrientedPDCode
      rightHandedTrefoilPDCode.mirror := by
  have hsw : trefoilGaussCode.mirror =
      (BasedOrientedGaussCode.rotateBasepoint 3 trefoilGaussCode.switchAll).relabel
        (finRotate 3).symm := by
    ext i
    · simp only [BasedOrientedGaussCode.visit_mirror, BasedOrientedGaussCode.visit_relabel,
        BasedOrientedGaussCode.visit_rotateBasepoint, BasedOrientedGaussCode.visit_switchAll,
        trefoilGaussCode_visit]; revert i; decide
    · simp only [BasedOrientedGaussCode.over_mirror, BasedOrientedGaussCode.over_relabel,
        BasedOrientedGaussCode.over_rotateBasepoint, BasedOrientedGaussCode.over_switchAll,
        trefoilGaussCode_over]; revert i; decide
    · simp [BasedOrientedGaussCode.sign_relabel, BasedOrientedGaussCode.sign_rotateBasepoint,
        BasedOrientedGaussCode.sign_switchAll]
  rw [hsw]
  refine (BasedOrientedGaussCode.reidemeisterEquiv_toOrientedPDCode_relabel _ _).trans ?_
  rw [BasedOrientedGaussCode.toOrientedPDCode_rotateBasepoint]
  exact ((OrientedPDCode.reidemeisterEquiv_relabel _ _ _).symm.trans
    trefoilGaussCode.reidemeisterEquiv_toOrientedPDCode_switchAll).trans
    trefoilGaussCode_reidemeisterEquiv_rightHandedTrefoil.mirror

/-- Chirality of `trefoilGaussCode`: `trefoilGaussCode.toOrientedPDCode` is not oriented
Reidemeister equivalent to its mirror. -/
theorem not_reidemeisterEquiv_trefoilGaussCode_mirror :
    ¬ OrientedPDCode.ReidemeisterEquiv
      trefoilGaussCode.toOrientedPDCode trefoilGaussCode.mirror.toOrientedPDCode := fun hEq ↦
  OrientedPDCode.not_reidemeisterEquiv_rightHandedTrefoilPDCode_mirror
    (trefoilGaussCode_reidemeisterEquiv_rightHandedTrefoil.symm.trans
      (hEq.trans trefoilGaussCode_mirror_reidemeisterEquiv_leftHandedTrefoil))

/-! #### Exact Identification of the `5 × 5` Trefoil Grid Gauss Code -/

private lemma sigma_mk_gaussCode_eq {m k : ℕ} (hmk : m = k)
    {D : BasedOrientedGaussCode m} {E : BasedOrientedGaussCode k}
    (hvisit : ∀ i : Fin (2 * m), (D.visit i : ℕ) = (E.visit (i.cast (by omega)) : ℕ))
    (hover : ∀ i : Fin (2 * m), D.over i = E.over (i.cast (by omega)))
    (hsign : ∀ c : Fin m, D.sign c = E.sign (c.cast hmk)) :
    (⟨m, D⟩ : Σ r, BasedOrientedGaussCode r) = ⟨k, E⟩ := by
  subst hmk; congr 1
  exact BasedOrientedGaussCode.ext (funext fun i ↦ Fin.ext (hvisit i)) (funext hover) (funext hsign)

private lemma torusLinkOneTwo_visitEquiv_values :
    let T₅ := GridDiagram.torusLink 1 2
    let hT := GridDiagram.isKnot_torusLink_one_two
    let p₀ : T₅.crossings := ⟨(2, 1), by rw [GridDiagram.crossings_torusLink_one_two]; decide⟩
    let p₁ : T₅.crossings := ⟨(3, 2), by rw [GridDiagram.crossings_torusLink_one_two]; decide⟩
    let p₂ : T₅.crossings := ⟨(1, 3), by rw [GridDiagram.crossings_torusLink_one_two]; decide⟩
    let seq : Fin (2 * T₅.crossings.card) → T₅.crossings × Bool := fun i ↦
      match i.val with
      | 0 => (p₀, true) | 1 => (p₁, false) | 2 => (p₂, true)
      | 3 => (p₀, false) | 4 => (p₁, true) | _ => (p₂, false)
    ∀ i : Fin (2 * T₅.crossings.card), hT.visitEquiv 0 i = seq i := by
  intro T₅ hT p₀ p₁ p₂ seq
  have hstep (t : ℕ) (ht : t < 5) (c : Fin (1 + 1 + (2 + 1)))
      (hc : ((GridDiagram.torusLink 1 2).componentPerm ^ t) 0 = c) : hT.traversalIndex 0 c = t :=
    (hT.traversalIndex_eq_iff ht).mpr hc
  have ht2 : hT.traversalIndex 0 2 = 1 :=
    hstep 1 (by decide) 2 (by rw [GridDiagram.componentPerm_torusLink]; decide)
  have ht1 : hT.traversalIndex 0 1 = 3 :=
    hstep 3 (by decide) 1 (by rw [GridDiagram.componentPerm_torusLink]; decide)
  have ht3 : hT.traversalIndex 0 3 = 4 :=
    hstep 4 (by decide) 3 (by rw [GridDiagram.componentPerm_torusLink]; decide)
  have hOtr (r : Fin (1 + 1 + (2 + 1))) : (GridDiagram.torusLink 1 2).O.transpose r = r := by
    rw [GridState.transpose_apply, GridDiagram.torusLink_O_toPerm]; rfl
  have hvt :
      hT.visitTime 0 (p₀, true) = toLex (2, 1) ∧ hT.visitTime 0 (p₁, false) = toLex (3, 1) ∧
      hT.visitTime 0 (p₂, true) = toLex (6, 1) ∧ hT.visitTime 0 (p₀, false) = toLex (7, 1) ∧
      hT.visitTime 0 (p₁, true) = toLex (8, 1) ∧ hT.visitTime 0 (p₂, false) = toLex (9, 2) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [GridDiagram.IsKnot.visitTime_true, p₀, ht2, GridDiagram.torusLink_X_val]; rfl
    · rw [GridDiagram.IsKnot.visitTime_false]; dsimp only [p₁]; rw [hOtr, ht2]; rfl
    · simp only [GridDiagram.IsKnot.visitTime_true, p₂, ht1, GridDiagram.torusLink_X_val]; rfl
    · rw [GridDiagram.IsKnot.visitTime_false]; dsimp only [p₀]; rw [hOtr, ht1]; rfl
    · simp only [GridDiagram.IsKnot.visitTime_true, p₁, ht3, GridDiagram.torusLink_X_val]; rfl
    · rw [GridDiagram.IsKnot.visitTime_false]; dsimp only [p₂]; rw [hOtr, ht3]; rfl
  have hcard : T₅.crossings.card = 3 := GridDiagram.card_crossings_torusLink_one_two
  have hseq_mono : StrictMono (fun i ↦ hT.visitTime 0 (seq i)) := by
    rintro ⟨iv, hi⟩ ⟨jv, hj⟩ hij
    have hi' : iv < 6 := by omega
    have hj' : jv < 6 := by omega
    have hij' : iv < jv := hij
    interval_cases iv <;> interval_cases jv <;> first | omega | (simp only [seq, hvt]; decide)
  have hseq_surj : Function.Surjective seq := by
    intro ⟨⟨x, hx⟩, b⟩
    have hx' : x ∈ ({(1, 3), (2, 1), (3, 2)} : Finset _) := by
      rwa [← GridDiagram.crossings_torusLink_one_two]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl | rfl <;> cases b <;>
      [exact ⟨⟨5, by omega⟩, rfl⟩; exact ⟨⟨2, by omega⟩, rfl⟩; exact ⟨⟨3, by omega⟩, rfl⟩;
       exact ⟨⟨0, by omega⟩, rfl⟩; exact ⟨⟨1, by omega⟩, rfl⟩; exact ⟨⟨4, by omega⟩, rfl⟩]
  let e : Fin (2 * T₅.crossings.card) ≃ Fin (2 * T₅.crossings.card) :=
    Equiv.ofBijective (fun i ↦ (hT.visitEquiv 0).symm (seq i))
      ((hT.visitEquiv 0).symm.bijective.comp ⟨hseq_mono.injective.of_comp, hseq_surj⟩)
  have he_mono : StrictMono e := fun i j hij ↦ by
    change (hT.visitEquiv 0).symm (seq i) < (hT.visitEquiv 0).symm (seq j)
    rw [← hT.visitTime_visitEquiv_lt_visitTime_visitEquiv_iff,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hseq_mono hij
  let hOrder : Fin (2 * T₅.crossings.card) ≃o Fin (2 * T₅.crossings.card) :=
    StrictMono.orderIsoOfSurjective e he_mono e.surjective
  intro i
  have hi : (hT.visitEquiv 0).symm (seq i) = i :=
    congrArg (fun f : Fin (2 * T₅.crossings.card) ≃o Fin (2 * T₅.crossings.card) ↦ f i)
      (Subsingleton.elim hOrder (OrderIso.refl _))
  exact ((hT.visitEquiv 0).symm_apply_eq.mp hi).symm

/-- **Exact grid-to-Gauss identification of the `5 × 5` trefoil**: starting at column `0`, the
based oriented Gauss code of `GridDiagram.torusLink 1 2` coincides on the nose with
`trefoilGaussCode.mirror`. -/
theorem torusLinkOneTwo_gaussCode_eq_trefoilMirror :
    (⟨_, GridDiagram.isKnot_torusLink_one_two.gaussCode 0⟩ : Σ m, BasedOrientedGaussCode m) =
      ⟨3, trefoilGaussCode.mirror⟩ := by
  let T₅ := GridDiagram.torusLink 1 2
  let hT := GridDiagram.isKnot_torusLink_one_two
  let G := hT.gaussCode 0
  have hcard : T₅.crossings.card = 3 := GridDiagram.card_crossings_torusLink_one_two
  have hve := torusLinkOneTwo_visitEquiv_values
  have hv_eq (i j : Fin (2 * T₅.crossings.card)) :
      G.visit i = G.visit j ↔ i.val % 3 = j.val % 3 := by
    rw [hT.gaussCode_visit_eq_visit_iff, hve i, hve j]
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
    have hi' : iv < 6 := by omega
    have hj' : jv < 6 := by omega
    interval_cases iv <;> interval_cases jv <;> simp [Subtype.ext_iff]
  have hv_lt (i j : Fin (2 * T₅.crossings.card)) :
      G.visit i < G.visit j ↔ i.val % 3 < j.val % 3 := by
    rw [(BasedOrientedGaussCode.isCanonical_iff_visit_lt_visit_iff G).mp
      (hT.isCanonical_gaussCode 0)]
    have hmin (k : Fin (2 * T₅.crossings.card)) : (min k (G.partner.val k)).val = k.val % 3 := by
      have hmod := (hv_eq k (G.partner.val k)).mp (G.visit_partner k).symm
      have hne : (G.partner.val k).val ≠ k.val := fun h ↦ G.partner.apply_ne k (Fin.ext h)
      have hk1 : k.val < 6 := by omega
      have hk2 : (G.partner.val k).val < 6 := by omega
      change min k.val (G.partner.val k).val = k.val % 3; simp only [min_def]; split_ifs <;> omega
    change (min i (G.partner.val i)).val < (min j (G.partner.val j)).val ↔ i.val % 3 < j.val % 3
    rw [hmin i, hmin j]
  have hvisit (i : Fin (2 * T₅.crossings.card)) :
      (G.visit i : ℕ) = (trefoilGaussCode.mirror.visit (i.cast (by omega)) : ℕ) := by
    simp only [BasedOrientedGaussCode.visit_mirror, trefoilGaussCode_visit, Fin.val_cast]
    let f0 : Fin (2 * T₅.crossings.card) := ⟨0, by rw [hcard]; decide⟩
    let f1 : Fin (2 * T₅.crossings.card) := ⟨1, by rw [hcard]; decide⟩
    let f2 : Fin (2 * T₅.crossings.card) := ⟨2, by rw [hcard]; decide⟩
    have h01 : (G.visit f0 : ℕ) < (G.visit f1 : ℕ) := (hv_lt f0 f1).mpr (by simp [f0, f1])
    have h12 : (G.visit f1 : ℕ) < (G.visit f2 : ℕ) := (hv_lt f1 f2).mpr (by simp [f1, f2])
    have h2lt : (G.visit f2 : ℕ) < 3 := by rw [← hcard]; exact (G.visit f2).isLt
    have h0 : (G.visit f0 : ℕ) = 0 := by omega
    have h1 : (G.visit f1 : ℕ) = 1 := by omega
    have h2 : (G.visit f2 : ℕ) = 2 := by omega
    rcases i with ⟨iv, hi⟩
    have hi' : iv < 6 := by omega
    interval_cases iv
    · exact h0
    · exact h1
    · exact h2
    · simpa using (congrArg Fin.val ((hv_eq ⟨3, hi⟩ f0).mpr (by simp [f0]))).trans h0
    · simpa using (congrArg Fin.val ((hv_eq ⟨4, hi⟩ f1).mpr (by simp [f1]))).trans h1
    · simpa using (congrArg Fin.val ((hv_eq ⟨5, hi⟩ f2).mpr (by simp [f2]))).trans h2
  have hover (i : Fin (2 * T₅.crossings.card)) :
      G.over i = trefoilGaussCode.mirror.over (i.cast (by omega)) := by
    rw [hT.gaussCode_over, hve i, BasedOrientedGaussCode.over_mirror, trefoilGaussCode_over,
      Fin.val_cast]
    rcases i with ⟨iv, hi⟩
    have hi' : iv < 6 := by omega
    interval_cases iv <;> simp
  have hsign (c : Fin T₅.crossings.card) :
      G.sign c = trefoilGaussCode.mirror.sign (c.cast hcard) := by
    obtain ⟨i, hi⟩ := G.visit_surjective c
    rw [← hi, hT.gaussCode_sign_visit, BasedOrientedGaussCode.sign_mirror, trefoilGaussCode_sign]
    exact GridDiagram.crossingSign_torusLink 1 2 (hT.visitEquiv 0 i).1.2
  exact sigma_mk_gaussCode_eq hcard hvisit hover hsign

/-- For every starting column `c₀`, the oriented PD code of the `5 × 5` trefoil grid's Gauss code
is Reidemeister equivalent to `trefoilGaussCode.mirror.toOrientedPDCode`. -/
theorem torusLinkOneTwo_gaussCode_reidemeisterEquiv_trefoilMirror
    (c₀ : Fin (1 + 1 + (2 + 1))) :
    OrientedPDCode.ReidemeisterEquiv
      (GridDiagram.isKnot_torusLink_one_two.gaussCode c₀).toOrientedPDCode
      trefoilGaussCode.mirror.toOrientedPDCode :=
  (GridDiagram.isKnot_torusLink_one_two.reidemeisterEquiv_toOrientedPDCode_gaussCode c₀ 0).trans
    (BasedOrientedGaussCode.reidemeisterEquiv_toOrientedPDCode_of_sigma_eq
      torusLinkOneTwo_gaussCode_eq_trefoilMirror)

/-- For every starting column `c₀`, the oriented PD code of the `5 × 5` trefoil grid's Gauss code
is Reidemeister equivalent to `rightHandedTrefoilPDCode.mirror` (the left-handed trefoil). -/
theorem torusLinkOneTwo_gaussCode_reidemeisterEquiv_leftHandedTrefoil
    (c₀ : Fin (1 + 1 + (2 + 1))) :
    OrientedPDCode.ReidemeisterEquiv
      (GridDiagram.isKnot_torusLink_one_two.gaussCode c₀).toOrientedPDCode
      rightHandedTrefoilPDCode.mirror :=
  (torusLinkOneTwo_gaussCode_reidemeisterEquiv_trefoilMirror c₀).trans
    trefoilGaussCode_mirror_reidemeisterEquiv_leftHandedTrefoil

/-- Writhe (`-3`) and Jones polynomial (`T⁻² + T⁻⁶ - T⁻⁸`) of the `5 × 5` trefoil grid for every
starting column `c₀`. -/
theorem torusLinkOneTwo_gaussCode_writhe_and_jones (c₀ : Fin (1 + 1 + (2 + 1))) :
    (GridDiagram.isKnot_torusLink_one_two.gaussCode c₀).writhe = -3 ∧
      (GridDiagram.isKnot_torusLink_one_two.gaussCode c₀).toOrientedPDCode.jonesPolynomial =
        T (-2) + T (-6) - T (-8) :=
  ⟨GridDiagram.writhe_gaussCode_torusLink_one_two c₀,
    (torusLinkOneTwo_gaussCode_reidemeisterEquiv_trefoilMirror c₀).jonesPolynomial_eq.trans
      trefoilGaussCode_mirror_jonesPolynomial⟩

/-- Row-reflecting the `5 × 5` trefoil grid recovers the right-handed trefoil Jones polynomial
`T² + T⁶ - T⁸` and writhe `+3` for every starting column `c₀`. -/
theorem torusLinkOneTwo_relabelRows_gaussCode_jones (c₀ : Fin (1 + 1 + (2 + 1))) :
    ((((GridDiagram.torusLink 1 2).isKnot_relabelRows Fin.revPerm).2
        GridDiagram.isKnot_torusLink_one_two).gaussCode c₀).writhe = 3 ∧
      ((((GridDiagram.torusLink 1 2).isKnot_relabelRows Fin.revPerm).2
          GridDiagram.isKnot_torusLink_one_two).gaussCode c₀).toOrientedPDCode.jonesPolynomial =
        T 2 + T 6 - T 8 := by
  refine ⟨GridDiagram.writhe_gaussCode_relabelRows_revPerm_torusLink_one_two c₀, ?_⟩
  let hR := ((GridDiagram.torusLink 1 2).isKnot_relabelRows Fin.revPerm).2
    GridDiagram.isKnot_torusLink_one_two
  rw [hR.jonesPolynomial_toOrientedPDCode_gaussCode_eq c₀ 0]
  have hsig :
      (⟨_, hR.gaussCode 0⟩ : Σ m, BasedOrientedGaussCode m) = ⟨3, trefoilGaussCode⟩ := by
    rw [GridDiagram.isKnot_torusLink_one_two.sigma_mk_gaussCode_relabelRows_revPerm 0]
    have hm := congrArg (fun x : Σ m, BasedOrientedGaussCode m ↦
      (⟨x.1, x.2.mirror⟩ : Σ m, BasedOrientedGaussCode m))
      torusLinkOneTwo_gaussCode_eq_trefoilMirror
    simpa using hm
  exact (BasedOrientedGaussCode.reidemeisterEquiv_toOrientedPDCode_of_sigma_eq
    hsig).jonesPolynomial_eq.trans trefoilGaussCode_jonesPolynomial

/-- **Non-degenerate separation witnesses across PD codes, Gauss codes, and grid diagrams**:
1. `hopfLinkCode` is a planar `2`-component diagram with zero self-writhe and doubled total
   linking number `2` (and `s_A = s_B = 2`, satisfying `(2 + 2) % 2 = 2 % 2`).
2. `gaussNagyFiveCrossing` is a canonical, alternating, even `5`-crossing Gauss code that fails
   planarity (`faceCount = 5 < 7`).
3. `GridDiagram.torusLink 1 2` is a `5 × 5` trefoil knot grid with `3` crossings, writhe `-3`,
   and Jones polynomial `T⁻² + T⁻⁶ - T⁻⁸`.
4. `bipartiteGrid 2` is a `4 × 4` grid attaining the quadratic crossing bound `4`. -/
theorem pdGaussGrid_separation_witnesses :
    (hopfLinkCode.toPDCode.IsPlanar ∧ hopfLinkCode.toPDCode.componentCount = 2 ∧
      hopfLinkCode.totalSelfWrithe = 0 ∧ hopfLinkCode.doubledTotalLinkingNumber = 2 ∧
      hopfLinkCode.toPDCode.allALoopCount = 2 ∧ hopfLinkCode.toPDCode.allBLoopCount = 2) ∧
    (BasedOrientedGaussCode.gaussNagyFiveCrossing.IsCanonical ∧
      BasedOrientedGaussCode.gaussNagyFiveCrossing.IsAlternating ∧
      BasedOrientedGaussCode.gaussNagyFiveCrossing.IsEven ∧
      ¬ BasedOrientedGaussCode.gaussNagyFiveCrossing.IsPlanar ∧
      BasedOrientedGaussCode.gaussNagyFiveCrossing.toOrientedPDCode.toPDCode.faceCount = 5) ∧
    ((GridDiagram.torusLink 1 2).IsKnot ∧ (GridDiagram.torusLink 1 2).crossings.card = 3 ∧
      (GridDiagram.torusLink 1 2).writhe = -3 ∧
      (GridDiagram.isKnot_torusLink_one_two.gaussCode 0).toOrientedPDCode.jonesPolynomial =
        T (-2) + T (-6) - T (-8)) ∧
    ((bipartiteGrid 2).crossings.card = 4 ∧
      (bipartiteGrid 2).crossings.card = 4 * (4 - 2) / 2) := by
  refine ⟨⟨isPlanar_hopfLinkCode, componentCount_hopfLinkCode, totalSelfWrithe_hopfLinkCode,
      doubledTotalLinkingNumber_hopfLinkCode, allALoopCount_hopfLinkCode,
      allBLoopCount_hopfLinkCode⟩,
    ⟨BasedOrientedGaussCode.isCanonical_gaussNagyFiveCrossing,
      BasedOrientedGaussCode.isAlternating_gaussNagyFiveCrossing,
      BasedOrientedGaussCode.isEven_gaussNagyFiveCrossing,
      BasedOrientedGaussCode.not_isPlanar_gaussNagyFiveCrossing,
      BasedOrientedGaussCode.faceCount_gaussNagyFiveCrossing⟩,
    ⟨GridDiagram.isKnot_torusLink_one_two, GridDiagram.card_crossings_torusLink_one_two,
      by rw [← GridDiagram.isKnot_torusLink_one_two.writhe_gaussCode_eq_writhe 0]
         exact GridDiagram.writhe_gaussCode_torusLink_one_two 0,
      (torusLinkOneTwo_gaussCode_writhe_and_jones 0).2⟩,
    ⟨by simpa using bipartiteGrid_crossings_card 2,
      by simpa using gridDiagram_crossingCount_bound_sharp 2⟩⟩

end CrossingBoundAndTrefoilBridge

end KnotTheory.DiagramKhovanovInterop
