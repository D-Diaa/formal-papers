/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.PDCode.Alternating
public import PaperLib.KnotTheory.PDCode.Adequate
public import TauCeti.KnotTheory.PDCode.Basic
public import TauCeti.KnotTheory.PDCode.DisjointUnion.Basic

import PaperLib.KnotTheory.PDCode.Region.Basic
import PaperLib.KnotTheory.FloerHomology.PretzelLSpace.LSpacePoly
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Combinatorics.Enumerative.PerfectMatching
import TauCeti.Combinatorics.PermutationTriple.Basic
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.SwapFactors
import TauCeti.KnotTheory.PDCode.Components
import TauCeti.KnotTheory.PDCode.DisjointUnion.Planar
import TauCeti.KnotTheory.PDCode.Kauffman
import TauCeti.KnotTheory.PDCode.Planar
import TauCeti.KnotTheory.PDCode.ResolvedCircle.Adjacent
import TauCeti.KnotTheory.PDCode.ResolvedCircle.Basic
import TauCeti.KnotTheory.PDCode.RotateCrossing
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Planar Checkerboard Coloring, State-Flip Parity, and Prime Crossing Cuts

This module establishes the checkerboard coloring and crossing-cut foundations for planar link
diagrams (`TauCeti.PDCode` and `TauCeti.OrientedPDCode`), using standard Lean axioms:

1. **Half-edge crossing incidence**: `crossingOfHalfEdge` extracts the crossing index incident to
   any half-edge, together with its equivariance under crossing rotation, mirror, relabeling, and
   crossing-slot rotation.
2. **Planar checkerboard coloring (`exists_checkerboardColoring`)**: via `ZMod 2` cellular
   cohomology of the medial `PDCode` complex (`coboundary0Z2` and `incidenceMatZ2`), every planar
   diagram admits a proper Boolean `2`-coloring of its faces across every arc.
3. **State-flip parity and spread divisibility**: toggling a single crossing in a planar diagram
   satisfies `#(circlesAt s c) + #(circlesAt t c) = 3` and shifts `stateLoopCount` by `±1`
   (`planar_stateLoopCount_flip_parity`), yielding `4 ∣ D.kauffmanSpread` and `2 ∣ E.jonesSpread`.
4. **Crossing cuts and prime diagrams**: `crossingCutSize D S` counts arcs crossing a partition
   `(S, univ \ S)` of crossings (always even), and `IsPrimeDiagram D` formalizes reduced connected
   diagrams of positive crossing number admitting no nontrivial `2`-arc cut (`4 ≤ crossingCutSize`).
5. **Crossing rotations, field invariance, and mirror connected sums**: fourfold periodicity of
   `D.crossingRotation`, cycle preservation under disjoint swaps, invariance of planarity and
   primality under over-strand changes, and `mirrorConnectedSum` (`D # D.mirror`) equivariance.

## Main declarations

* `KnotTheory.ZeckendorfTaitFox.crossingOfHalfEdge`,
  `KnotTheory.ZeckendorfTaitFox.exists_checkerboardColoring`,
  `KnotTheory.ZeckendorfTaitFox.exists_checkerboardColoring_const_parity_of_isAlternating`.
* `KnotTheory.ZeckendorfTaitFox.planar_stateLoopCount_flip_parity`,
  `KnotTheory.ZeckendorfTaitFox.four_dvd_kauffmanSpread_of_isPlanar`,
  `KnotTheory.ZeckendorfTaitFox.even_jonesSpread_of_isPlanar`.
* `KnotTheory.ZeckendorfTaitFox.crossingCutSize`,
  `KnotTheory.ZeckendorfTaitFox.even_crossingCutSize`,
  `KnotTheory.ZeckendorfTaitFox.IsPrimeDiagram`.
* `KnotTheory.ZeckendorfTaitFox.isPlanar_and_isPrimeDiagram_of_fields_eq`,
  `KnotTheory.ZeckendorfTaitFox.mirrorDisjointUnion`,
  `KnotTheory.ZeckendorfTaitFox.mirrorConnectedSum`,
  `KnotTheory.ZeckendorfTaitFox.mirrorConnectedSum_swap_hyps`.
-/

public section

namespace KnotTheory.ZeckendorfTaitFox

open TauCeti TauCeti.PDCode Equiv Equiv.Perm Finset
open scoped LaurentPolynomial

/-! ## Section 1: Half-Edge Crossing Incidence -/

/-- The crossing index `i : Fin n` incident to half-edge `h : Fin (4 * n)`. -/
def crossingOfHalfEdge {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) : Fin n :=
  ((crossingSlotEquiv n).symm (D.halfEdge.symm h)).1

/-- Definitional equation for `crossingOfHalfEdge`. -/
theorem crossingOfHalfEdge_def {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) :
    crossingOfHalfEdge D h = ((crossingSlotEquiv n).symm (D.halfEdge.symm h)).1 := (rfl)

/-- Crossing `i` at slot `s` maps under `crossingOfHalfEdge` to `i`. -/
theorem crossingOfHalfEdge_crossing {n : ℕ} (D : PDCode n) (i : Fin n) (s : Fin 4) :
    crossingOfHalfEdge D (D.crossing i s) = i := by
  simp [crossingOfHalfEdge, crossing_apply]

/-- Crossing rotation preserves the incident crossing index. -/
theorem crossingOfHalfEdge_crossingRotation {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) :
    crossingOfHalfEdge D (D.crossingRotation h) = crossingOfHalfEdge D h := by
  obtain ⟨x, rfl⟩ := D.halfEdge.surjective h
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
  rw [D.crossingRotation_crossing, crossingOfHalfEdge_crossing, ← D.crossing_apply,
    crossingOfHalfEdge_crossing]

/-- Mirroring preserves the incident crossing index. -/
@[simp]
theorem crossingOfHalfEdge_mirror {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) :
    crossingOfHalfEdge D.mirror h = crossingOfHalfEdge D h := by
  simp [crossingOfHalfEdge]

/-- Diagram relabeling commutes with `crossingOfHalfEdge` via `cross`. -/
@[simp]
theorem crossingOfHalfEdge_relabel {n m : ℕ} (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) (h : Fin (4 * m)) :
    crossingOfHalfEdge (D.relabel half cross) h = cross (crossingOfHalfEdge D (half.symm h)) := by
  obtain ⟨x, rfl⟩ := half.surjective h
  obtain ⟨y, rfl⟩ := D.halfEdge.surjective x
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
  have hc : half (D.crossing i s) = (D.relabel half cross).crossing (cross i) s := by
    rw [D.crossing_relabel, Equiv.symm_apply_apply]
  rw [Equiv.symm_apply_apply, ← D.crossing_apply, crossingOfHalfEdge_crossing, hc,
    crossingOfHalfEdge_crossing]

/-- Rotating slots at crossing `j` preserves `crossingOfHalfEdge`. -/
@[simp]
theorem crossingOfHalfEdge_rotateCrossing {n : ℕ} (D : PDCode n) (j : Fin n) (h : Fin (4 * n)) :
    crossingOfHalfEdge (D.rotateCrossing j) h = crossingOfHalfEdge D h := by
  obtain ⟨y, rfl⟩ := D.halfEdge.surjective h
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
  rw [← D.crossing_apply, crossingOfHalfEdge_crossing]
  by_cases hij : i = j
  · subst hij
    have hrot : D.crossing i s = (D.rotateCrossing i).crossing i (s + 3) := by
      simp only [crossing_apply, D.rotateCrossing_crossing_self]
      rw [show (s + 3) + 1 = s from by fin_cases s <;> decide]
    rw [hrot, crossingOfHalfEdge_crossing]
  · have hrot : D.crossing i s = (D.rotateCrossing j).crossing i s := by
      simp only [crossing_apply, D.rotateCrossing_crossing_of_ne j hij s]
    rw [hrot, crossingOfHalfEdge_crossing]

/-- The face on the counter-clockwise side of slot `s + 1` after traversing its paired arc equals
the face on slot `s` of crossing `i`. -/
theorem face_edgePair_crossing_add_one {n : ℕ} (D : PDCode n) (i : Fin n) (s : Fin 4) :
    D.face (D.edgePair.val (D.crossing i (s + 1))) = D.face (D.crossing i s) := by
  rw [← D.crossingRotation_crossing i s, ← D.crossing_apply, ← D.facePerm_apply, D.face_facePerm]

/-! ## Section 2: Planar Checkerboard Coloring via `ZMod 2` Cohomology -/

section CheckerboardCohomology

private abbrev OutHalfEdge {n : ℕ} (E : OrientedPDCode n) : Type :=
  { h : Fin (4 * n) // E.orientation h = true }

private def coboundary0Z2 {n : ℕ} (E : OrientedPDCode n) :
    (E.toPDCode.Face → ZMod 2) →ₗ[ZMod 2] (OutHalfEdge E → ZMod 2) where
  toFun lam e := lam (E.toPDCode.face e.1) - lam (E.toPDCode.face (E.edgePair.val e.1))
  map_add' _ _ := by ext; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private def incidenceMatZ2 {n : ℕ} (E : OrientedPDCode n) :
    Matrix (Fin n) (OutHalfEdge E) (ZMod 2) :=
  fun i e ↦
    (if crossingOfHalfEdge E.toPDCode e.1 = i then (1 : ZMod 2) else 0) -
      (if crossingOfHalfEdge E.toPDCode (E.edgePair.val e.1) = i then (1 : ZMod 2) else 0)

private theorem orientation_edgePair_eq_true {n : ℕ} {E : OrientedPDCode n} {h : Fin (4 * n)}
    (ho : E.orientation h ≠ true) : E.orientation (E.edgePair.val h) = true := by
  rw [E.orientation_edgePair]; cases hc : E.orientation h <;> simp_all

private def outHalfEdgeEquivSlot {n : ℕ} (E : OrientedPDCode n) :
    Fin (4 * n) ≃ OutHalfEdge E ⊕ OutHalfEdge E where
  toFun h :=
    if ho : E.orientation h = true then .inl ⟨h, ho⟩
    else .inr ⟨E.edgePair.val h, orientation_edgePair_eq_true ho⟩
  invFun
    | .inl e => e.1
    | .inr e => E.edgePair.val e.1
  left_inv h := by by_cases ho : E.orientation h = true <;> simp [ho, E.edgePair.prop.apply_apply]
  right_inv x := by
    rcases x with ⟨h, ho⟩ | ⟨h, ho⟩
    · simp [ho]
    · have hne : E.orientation (E.edgePair.val h) ≠ true := by simp [E.orientation_edgePair, ho]
      simp [hne, E.edgePair.prop.apply_apply]

private theorem incidenceMatZ2_mulVec_eq_sum_slots {n : ℕ} (E : OrientedPDCode n)
    (ω : OutHalfEdge E → ZMod 2) (i : Fin n) :
    ((incidenceMatZ2 E).mulVec ω) i =
      ∑ s : Fin 4,
        (if ho : E.orientation (E.crossing i s) = true then ω ⟨E.crossing i s, ho⟩
         else -ω ⟨E.edgePair.val (E.crossing i s), orientation_edgePair_eq_true ho⟩) := by
  let extω : Fin (4 * n) → ZMod 2 := fun h ↦
    if ho : E.orientation h = true then ω ⟨h, ho⟩
    else -ω ⟨E.edgePair.val h, orientation_edgePair_eq_true ho⟩
  have hsum1 : ((incidenceMatZ2 E).mulVec ω) i =
      ∑ h : Fin (4 * n), if crossingOfHalfEdge E.toPDCode h = i then extω h else 0 := by
    rw [← Equiv.sum_comp (outHalfEdgeEquivSlot E).symm, Fintype.sum_sum_type]
    have hl (e : OutHalfEdge E) :
        (if crossingOfHalfEdge E.toPDCode ((outHalfEdgeEquivSlot E).symm (.inl e)) = i then
            extω ((outHalfEdgeEquivSlot E).symm (.inl e)) else 0) =
          (if crossingOfHalfEdge E.toPDCode e.1 = i then (1 : ZMod 2) else 0) * ω e := by
      simp only [outHalfEdgeEquivSlot, Equiv.coe_fn_symm_mk, extω, e.2, ↓reduceDIte, ite_mul,
        one_mul, zero_mul]
    have hr (e : OutHalfEdge E) :
        (if crossingOfHalfEdge E.toPDCode ((outHalfEdgeEquivSlot E).symm (.inr e)) = i then
            extω ((outHalfEdgeEquivSlot E).symm (.inr e)) else 0) =
          -((if crossingOfHalfEdge E.toPDCode (E.edgePair.val e.1) = i then (1 : ZMod 2)
              else 0) * ω e) := by
      have hne : E.orientation (E.edgePair.val e.1) ≠ true := by simp [E.orientation_edgePair, e.2]
      have hext : extω (E.edgePair.val e.1) = -ω e := by
        simp only [extω, hne]
        exact congrArg (fun x ↦ -ω x) (Subtype.ext (E.edgePair.prop.apply_apply e.1))
      change (if crossingOfHalfEdge E.toPDCode (E.edgePair.val e.1) = i then
        extω (E.edgePair.val e.1) else 0) = _
      rw [hext]; split_ifs <;> ring
    simp only [hl, hr, Finset.sum_neg_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
      ← sub_mul]; rfl
  rw [hsum1, ← Equiv.sum_comp ((crossingSlotEquiv n).trans E.halfEdge), Fintype.sum_prod_type]
  have hinner (j : Fin n) :
      (∑ s : Fin 4, if crossingOfHalfEdge E.toPDCode
          (((crossingSlotEquiv n).trans E.halfEdge) (j, s)) = i then
          extω (((crossingSlotEquiv n).trans E.halfEdge) (j, s)) else 0) =
        if j = i then ∑ s : Fin 4, extω (E.crossing j s) else 0 := by
    have he (s : Fin 4) : ((crossingSlotEquiv n).trans E.halfEdge) (j, s) = E.crossing j s := by
      simp [crossing_apply]
    simp only [he, crossingOfHalfEdge_crossing]; split_ifs <;> simp
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl

private theorem range_coboundary0Z2_le_ker_mulVecLin {n : ℕ} (E : OrientedPDCode n) :
    LinearMap.range (coboundary0Z2 E) ≤ LinearMap.ker (incidenceMatZ2 E).mulVecLin := by
  rintro _ ⟨lam, rfl⟩
  rw [LinearMap.mem_ker]; ext i
  change ((incidenceMatZ2 E).mulVec (coboundary0Z2 E lam)) i = 0
  rw [incidenceMatZ2_mulVec_eq_sum_slots]
  have hterm (s : Fin 4) :
      (if ho : E.orientation (E.crossing i s) = true then
          coboundary0Z2 E lam ⟨E.crossing i s, ho⟩
        else -coboundary0Z2 E lam ⟨E.edgePair.val (E.crossing i s),
          orientation_edgePair_eq_true ho⟩) =
        lam (E.toPDCode.face (E.crossing i s)) -
          lam (E.toPDCode.face (E.edgePair.val (E.crossing i s))) := by
    by_cases ho : E.orientation (E.crossing i s) = true
    · simp only [ho, ↓reduceDIte]; rfl
    · simp only [ho]
      change -(lam (E.toPDCode.face (E.edgePair.val (E.crossing i s))) -
        lam (E.toPDCode.face (E.edgePair.val (E.edgePair.val (E.crossing i s))))) = _
      rw [E.edgePair.prop.apply_apply, neg_sub]
  simp only [hterm, Finset.sum_sub_distrib]
  have hshift :
      (∑ s : Fin 4, lam (E.toPDCode.face (E.edgePair.val (E.crossing i s)))) =
        ∑ s : Fin 4, lam (E.toPDCode.face (E.crossing i s)) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 4))]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp only [Equiv.coe_addRight, face_edgePair_crossing_add_one]
  rw [hshift, sub_self]

private theorem mem_ker_coboundary0Z2_iff {n : ℕ} (E : OrientedPDCode n)
    (lam : E.toPDCode.Face → ZMod 2) :
    lam ∈ LinearMap.ker (coboundary0Z2 E) ↔
      ∀ h : Fin (4 * n), lam (E.toPDCode.face (E.edgePair.val h)) = lam (E.toPDCode.face h) := by
  rw [LinearMap.mem_ker]; constructor
  · intro hker h
    by_cases ho : E.orientation h = true
    · have he := congrFun hker ⟨h, ho⟩
      change lam (E.toPDCode.face h) - lam (E.toPDCode.face (E.edgePair.val h)) = 0 at he
      exact (sub_eq_zero.mp he).symm
    · have he := congrFun hker ⟨E.edgePair.val h, orientation_edgePair_eq_true ho⟩
      change lam (E.toPDCode.face (E.edgePair.val h)) -
        lam (E.toPDCode.face (E.edgePair.val (E.edgePair.val h))) = 0 at he
      rw [E.edgePair.prop.apply_apply] at he; exact sub_eq_zero.mp he
  · intro hinv; ext e
    change lam (E.toPDCode.face e.1) - lam (E.toPDCode.face (E.edgePair.val e.1)) = 0
    rw [hinv e.1, sub_self]

private noncomputable def kerCoboundary0Z2Equiv {n : ℕ} (E : OrientedPDCode n) :
    LinearMap.ker (coboundary0Z2 E) ≃ₗ[ZMod 2]
      (E.toPDCode.toPermutationTriple.MonodromyOrbit → ZMod 2) where
  toFun x := Quotient.lift (fun h ↦ x.1 (E.toPDCode.face h)) (by
    intro a b ⟨⟨g, hg⟩, hgb⟩
    have hinv := (mem_ker_coboundary0Z2_iff E x.1).mp x.2
    have h0 (y : Fin (4 * n)) : x.1 (E.toPDCode.face (E.toPDCode.toPermutationTriple.σ0 y)) =
        x.1 (E.toPDCode.face y) := by
      rw [toPermutationTriple_σ0, ← hinv (E.toPDCode.crossingRotation y),
        ← facePerm_apply E.toPDCode y, face_facePerm]
    have h1 (y : Fin (4 * n)) : x.1 (E.toPDCode.face (E.toPDCode.toPermutationTriple.σ1 y)) =
        x.1 (E.toPDCode.face y) := by rw [toPermutationTriple_σ1]; exact hinv y
    have heq := E.toPDCode.toPermutationTriple.apply_eq_of_mem_monodromyGroup
      (f := fun y ↦ x.1 (E.toPDCode.face y)) h0 h1 hg b
    change g b = a at hgb; rwa [hgb] at heq)
  map_add' _ _ := by ext o; exact Quotient.inductionOn o fun _ ↦ rfl
  map_smul' _ _ := by ext o; exact Quotient.inductionOn o fun _ ↦ rfl
  invFun ψ :=
    ⟨faceLift E.toPDCode (fun h ↦ ψ (Quotient.mk _ h)) fun a b hab ↦
        (congrArg ψ (Quotient.sound
          (E.toPDCode.mem_orbit_of_face_eq_face ((face_eq_face_iff E.toPDCode).mpr hab)))).symm,
      (mem_ker_coboundary0Z2_iff E _).mpr fun h ↦ by
        rw [faceLift_face, faceLift_face]
        exact congrArg ψ (Quotient.sound
          ⟨⟨E.edgePair.val, E.toPDCode.edgePair_mem_monodromyGroup⟩, rfl⟩)⟩
  left_inv x := by
    ext f; obtain ⟨h, rfl⟩ := E.toPDCode.face_surjective f; exact faceLift_face E.toPDCode _ _ h
  right_inv ψ := by
    ext o; refine Quotient.inductionOn o fun h ↦ ?_; exact faceLift_face E.toPDCode _ _ h

private theorem mem_ker_transpose_z2_iff {n : ℕ} (E : OrientedPDCode n) (c : Fin n → ZMod 2) :
    c ∈ LinearMap.ker (Matrix.mulVecLin (Matrix.transpose (incidenceMatZ2 E))) ↔
      ∀ h : Fin (4 * n),
        c (crossingOfHalfEdge E.toPDCode (E.edgePair.val h)) =
          c (crossingOfHalfEdge E.toPDCode h) := by
  have hmv (e : OutHalfEdge E) :
      (Matrix.mulVec (Matrix.transpose (incidenceMatZ2 E)) c) e =
        c (crossingOfHalfEdge E.toPDCode e.1) -
          c (crossingOfHalfEdge E.toPDCode (E.edgePair.val e.1)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, incidenceMatZ2, sub_mul, ite_mul,
      one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [LinearMap.mem_ker]; constructor
  · intro hker h
    by_cases ho : E.orientation h = true
    · have he := congrFun hker ⟨h, ho⟩
      change (Matrix.mulVec (Matrix.transpose (incidenceMatZ2 E)) c) ⟨h, ho⟩ = 0 at he
      rw [hmv] at he; exact (sub_eq_zero.mp he).symm
    · have he := congrFun hker ⟨E.edgePair.val h, orientation_edgePair_eq_true ho⟩
      change (Matrix.mulVec (Matrix.transpose (incidenceMatZ2 E)) c)
        ⟨E.edgePair.val h, orientation_edgePair_eq_true ho⟩ = 0 at he
      rw [hmv, E.edgePair.prop.apply_apply] at he; exact sub_eq_zero.mp he
  · intro hinv; ext e
    change (Matrix.mulVec (Matrix.transpose (incidenceMatZ2 E)) c) e = 0
    rw [hmv, hinv e.1, sub_self]

private noncomputable def kerTransposeZ2Equiv {n : ℕ} (E : OrientedPDCode n) :
    LinearMap.ker (Matrix.mulVecLin (Matrix.transpose (incidenceMatZ2 E))) ≃ₗ[ZMod 2]
      (E.toPDCode.toPermutationTriple.MonodromyOrbit → ZMod 2) where
  toFun x := Quotient.lift (fun h ↦ x.1 (crossingOfHalfEdge E.toPDCode h)) (by
    intro a b ⟨⟨g, hg⟩, hgb⟩
    have hinv := (mem_ker_transpose_z2_iff E x.1).mp x.2
    have h0 (y : Fin (4 * n)) :
        x.1 (crossingOfHalfEdge E.toPDCode (E.toPDCode.toPermutationTriple.σ0 y)) =
          x.1 (crossingOfHalfEdge E.toPDCode y) := by
      rw [toPermutationTriple_σ0, crossingOfHalfEdge_crossingRotation]
    have h1 (y : Fin (4 * n)) :
        x.1 (crossingOfHalfEdge E.toPDCode (E.toPDCode.toPermutationTriple.σ1 y)) =
          x.1 (crossingOfHalfEdge E.toPDCode y) := by rw [toPermutationTriple_σ1]; exact hinv y
    have heq := E.toPDCode.toPermutationTriple.apply_eq_of_mem_monodromyGroup
      (f := fun y ↦ x.1 (crossingOfHalfEdge E.toPDCode y)) h0 h1 hg b
    change g b = a at hgb; rwa [hgb] at heq)
  map_add' _ _ := by ext o; exact Quotient.inductionOn o fun _ ↦ rfl
  map_smul' _ _ := by ext o; exact Quotient.inductionOn o fun _ ↦ rfl
  invFun ψ :=
    ⟨fun i ↦ ψ (Quotient.mk _ (E.crossing i 0)),
     (mem_ker_transpose_z2_iff E _).mpr fun h ↦ by
       have hsame (x : Fin (4 * n)) :
           (Quotient.mk _ (E.crossing (crossingOfHalfEdge E.toPDCode x) 0) :
             E.toPDCode.toPermutationTriple.MonodromyOrbit) = Quotient.mk _ x := by
         obtain ⟨y, rfl⟩ := E.halfEdge.surjective x
         obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
         rw [← crossing_apply, crossingOfHalfEdge_crossing]
         have hpow : (E.toPDCode.crossingRotation ^ s.1) (E.toPDCode.crossing i 0) =
             E.toPDCode.crossing i s := by
           fin_cases s
           · rfl
           · simp [crossing_apply]
           · rw [pow_succ', Perm.mul_apply, pow_one]
             have h0 : E.toPDCode.crossingRotation (E.toPDCode.crossing i 0) =
                 E.toPDCode.crossing i 1 := by simp [crossing_apply]
             rw [h0]; simp [crossing_apply]
           · rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, pow_one]
             have h0 : E.toPDCode.crossingRotation (E.toPDCode.crossing i 0) =
                 E.toPDCode.crossing i 1 := by simp [crossing_apply]
             have h1 : E.toPDCode.crossingRotation (E.toPDCode.crossing i 1) =
                 E.toPDCode.crossing i 2 := by simp [crossing_apply]
             rw [h0, h1]; simp [crossing_apply]
         have hq : (Quotient.mk _ (E.toPDCode.crossing i s) :
             E.toPDCode.toPermutationTriple.MonodromyOrbit) =
             Quotient.mk _ (E.toPDCode.crossing i 0) :=
           Quotient.sound ⟨⟨E.toPDCode.crossingRotation ^ s.1,
             pow_mem E.toPDCode.crossingRotation_mem_monodromyGroup s.1⟩, hpow⟩
         exact hq.symm
       have hedge : (Quotient.mk _ (E.edgePair.val h) :
           E.toPDCode.toPermutationTriple.MonodromyOrbit) = Quotient.mk _ h := by
         rw [← toPermutationTriple_σ1 E.toPDCode]
         exact E.toPDCode.toPermutationTriple.mk_σ1_apply h
       rw [hsame (E.edgePair.val h), hsame h, hedge]⟩
  left_inv x := by
    ext i; change x.1 (crossingOfHalfEdge E.toPDCode (E.toPDCode.crossing i 0)) = x.1 i
    rw [crossingOfHalfEdge_crossing]
  right_inv ψ := by
    ext o; refine Quotient.inductionOn o fun h ↦ ?_
    obtain ⟨y, rfl⟩ := E.halfEdge.surjective h
    obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
    change ψ (Quotient.mk _ (E.crossing (crossingOfHalfEdge E.toPDCode
      (E.halfEdge (crossingSlotEquiv n (i, s)))) 0)) = _
    rw [← crossing_apply, crossingOfHalfEdge_crossing]
    have hpow : (E.toPDCode.crossingRotation ^ s.1) (E.toPDCode.crossing i 0) =
        E.toPDCode.crossing i s := by
      fin_cases s
      · rfl
      · simp [crossing_apply]
      · rw [pow_succ', Perm.mul_apply, pow_one]
        have h0 : E.toPDCode.crossingRotation (E.toPDCode.crossing i 0) =
            E.toPDCode.crossing i 1 := by simp [crossing_apply]
        rw [h0]; simp [crossing_apply]
      · rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, pow_one]
        have h0 : E.toPDCode.crossingRotation (E.toPDCode.crossing i 0) =
            E.toPDCode.crossing i 1 := by simp [crossing_apply]
        have h1 : E.toPDCode.crossingRotation (E.toPDCode.crossing i 1) =
            E.toPDCode.crossing i 2 := by simp [crossing_apply]
        rw [h0, h1]; simp [crossing_apply]
    have hq : (Quotient.mk _ (E.toPDCode.crossing i s) :
        E.toPDCode.toPermutationTriple.MonodromyOrbit) =
        Quotient.mk _ (E.toPDCode.crossing i 0) :=
      Quotient.sound ⟨⟨E.toPDCode.crossingRotation ^ s.1,
        pow_mem E.toPDCode.crossingRotation_mem_monodromyGroup s.1⟩, hpow⟩
    exact congrArg ψ hq.symm

private theorem range_coboundary0Z2_eq_ker_mulVecLin {n : ℕ} (E : OrientedPDCode n)
    (hP : E.toPDCode.IsPlanar) :
    LinearMap.range (coboundary0Z2 E) = LinearMap.ker (incidenceMatZ2 E).mulVecLin := by
  classical
  refine Submodule.eq_of_le_of_finrank_eq (range_coboundary0Z2_le_ker_mulVecLin E) ?_
  have hF := (E.toPDCode.isPlanar_iff_faceCount_eq).mp hP
  have hker0 : Module.finrank (ZMod 2) (LinearMap.ker (coboundary0Z2 E)) =
      Nat.card E.toPDCode.toPermutationTriple.MonodromyOrbit := by
    rw [(kerCoboundary0Z2Equiv E).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Nat.card_eq_fintype_card]
  have hkerT : Module.finrank (ZMod 2)
      (LinearMap.ker (Matrix.mulVecLin (Matrix.transpose (incidenceMatZ2 E)))) =
      Nat.card E.toPDCode.toPermutationTriple.MonodromyOrbit := by
    rw [(kerTransposeZ2Equiv E).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Nat.card_eq_fintype_card]
  have hrn0 := LinearMap.finrank_range_add_finrank_ker (coboundary0Z2 E)
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (incidenceMatZ2 E).mulVecLin
  have hrnT := LinearMap.finrank_range_add_finrank_ker
    (Matrix.mulVecLin (Matrix.transpose (incidenceMatZ2 E)))
  have hdom0 : Module.finrank (ZMod 2) (E.toPDCode.Face → ZMod 2) = E.toPDCode.faceCount := by
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, E.toPDCode.card_face]
  have hdom1 : Module.finrank (ZMod 2) (OutHalfEdge E → ZMod 2) = 2 * n := by
    rw [Module.finrank_fintype_fun_eq_card, E.card_outgoingHalfEdges]
  have hdomT : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hrank : Module.finrank (ZMod 2)
      (LinearMap.range (Matrix.mulVecLin (Matrix.transpose (incidenceMatZ2 E)))) =
      Module.finrank (ZMod 2) (LinearMap.range (incidenceMatZ2 E).mulVecLin) :=
    Matrix.rank_transpose (incidenceMatZ2 E)
  omega

end CheckerboardCohomology

/-- **Planar Checkerboard Coloring Theorem**: every planar `PDCode n` admits a Boolean
`2`-coloring `col : D.Face → Bool` whose value flips across every arc `D.edgePair`. -/
theorem exists_checkerboardColoring {n : ℕ} (D : PDCode n) (hP : D.IsPlanar) :
    ∃ col : D.Face → Bool,
      ∀ h : Fin (4 * n), col (D.face (D.edgePair.val h)) = !col (D.face h) := by
  obtain ⟨E, rfl⟩ := D.exists_toPDCode_eq
  have hones :
      (fun _ : OutHalfEdge E ↦ (1 : ZMod 2)) ∈ LinearMap.ker (incidenceMatZ2 E).mulVecLin := by
    rw [LinearMap.mem_ker]; ext i
    change ((incidenceMatZ2 E).mulVec (fun _ ↦ 1)) i = 0
    rw [incidenceMatZ2_mulVec_eq_sum_slots, Fin.sum_univ_four]
    have hterm (s : Fin 4) :
        (if _ : E.orientation (E.crossing i s) = true then (1 : ZMod 2) else -1) = 1 := by
      split_ifs <;> rfl
    simp_rw [hterm]; decide
  have hmem : (fun _ : OutHalfEdge E ↦ (1 : ZMod 2)) ∈ LinearMap.range (coboundary0Z2 E) := by
    rwa [range_coboundary0Z2_eq_ker_mulVecLin E hP]
  rcases hmem with ⟨lam, hlam⟩
  refine ⟨fun f ↦ decide (lam f = 0), fun h ↦ ?_⟩
  have hdiff : lam (E.toPDCode.face h) - lam (E.toPDCode.face (E.edgePair.val h)) = 1 := by
    by_cases ho : E.orientation h = true
    · exact congrFun hlam ⟨h, ho⟩
    · have he := congrFun hlam ⟨E.edgePair.val h, orientation_edgePair_eq_true ho⟩
      change lam (E.toPDCode.face (E.edgePair.val h)) -
        lam (E.toPDCode.face (E.edgePair.val (E.edgePair.val h))) = 1 at he
      rw [E.edgePair.prop.apply_apply] at he
      have h1 : (-1 : ZMod 2) = 1 := rfl
      rw [← neg_sub, he, h1]
  have h2 : ∀ a b : ZMod 2, a - b = 1 → decide (b = 0) = !decide (a = 0) := by decide
  exact h2 _ _ hdiff

/-! ## Section 3: State-Flip Parity and Planar Spread Divisibility -/

/-- Under any checkerboard coloring `col`, crossing rotation flips the face color. -/
theorem checkerboard_crossingRotation {n : ℕ} {D : PDCode n} {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h)) (h : Fin (4 * n)) :
    col (D.face (D.crossingRotation h)) = !col (D.face h) := by
  have h1 := hcol (D.crossingRotation h)
  rw [← D.facePerm_apply, D.face_facePerm] at h1
  rw [h1, Bool.not_not]

/-- Under any checkerboard coloring, stepping one slot counter-clockwise flips the face color. -/
theorem checkerboard_crossing_add_one {n : ℕ} {D : PDCode n} {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h)) (i : Fin n) (s : Fin 4) :
    col (D.face (D.crossing i (s + 1))) = !col (D.face (D.crossing i s)) := by
  rw [← D.crossingRotation_crossing i s, ← D.crossing_apply]
  exact checkerboard_crossingRotation hcol (D.crossing i s)

/-- Under any checkerboard coloring, opposite slots at a crossing lie in equal-color faces. -/
theorem checkerboard_crossing_add_two {n : ℕ} {D : PDCode n} {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h)) (i : Fin n) (s : Fin 4) :
    col (D.face (D.crossing i (s + 2))) = col (D.face (D.crossing i s)) := by
  rw [show s + 2 = (s + 1) + 1 from (add_assoc s 1 1).symm, checkerboard_crossing_add_one hcol,
    checkerboard_crossing_add_one hcol, Bool.not_not]

/-- Under any checkerboard coloring, `smoothingTurn b` flips the face color. -/
theorem checkerboard_smoothingTurn {n : ℕ} {D : PDCode n} {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    (b : Fin n → Bool) (h : Fin (4 * n)) :
    col (D.face (D.smoothingTurn b h)) = !col (D.face h) := by
  obtain ⟨x, rfl⟩ := D.halfEdge.surjective h
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
  rw [D.smoothingTurn_crossing, ← D.crossing_apply]
  have hcases : slotSmoothing (b i) s = s + 1 ∨ slotSmoothing (b i) s = s + 3 := by
    cases b i <;> fin_cases s <;> simp only [slotSmoothing_true, slotSmoothing_false] <;> decide
  rcases hcases with h1 | h3
  · rw [h1]; exact checkerboard_crossing_add_one hcol i s
  · rw [h3, show s + 3 = ((s + 2) + 1 : Fin 4) from by fin_cases s <;> decide,
      checkerboard_crossing_add_one hcol, checkerboard_crossing_add_two hcol]

/-- Under any checkerboard coloring, `statePerm s` preserves the face color. -/
theorem checkerboard_statePerm {n : ℕ} {D : PDCode n} {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    (s : Fin n → Bool) (h : Fin (4 * n)) :
    col (D.face (D.statePerm s h)) = col (D.face h) := by
  rw [D.statePerm_apply, checkerboard_smoothingTurn hcol, hcol, Bool.not_not]

/-- Half-edges in the same cycle of `statePerm s` have equal checkerboard face colors. -/
theorem checkerboard_sameCycle_statePerm {n : ℕ} {D : PDCode n} {col : D.Face → Bool}
    (hcol : ∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h))
    (s : Fin n → Bool) {x y : Fin (4 * n)} (hxy : (D.statePerm s).SameCycle x y) :
    col (D.face x) = col (D.face y) := by
  obtain ⟨k, rfl⟩ := hxy
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, checkerboard_statePerm hcol, ih]
  | pred k ih =>
    have hinv (z : Fin (4 * n)) : col (D.face ((D.statePerm s)⁻¹ z)) = col (D.face z) := by
      have happ : D.statePerm s ((D.statePerm s)⁻¹ z) = z := by simp
      conv_rhs => rw [← happ, checkerboard_statePerm hcol]
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply, hinv, ih]

/-- Every connected planar alternating diagram admits a checkerboard coloring whose face color
at slot `0` has constant agreement parity with `D.overPair` across all crossings. -/
theorem exists_checkerboardColoring_const_parity_of_isAlternating {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (hPlan : D.IsPlanar)
    (hConn : Nat.card D.toPermutationTriple.MonodromyOrbit ≤ 1) :
    ∃ col : D.Face → Bool,
      (∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h)) ∧
        ∃ b : Bool, ∀ i : Fin n, (col (D.face (D.crossing i 0)) == D.overPair i) = b := by
  obtain ⟨col, hcol⟩ := exists_checkerboardColoring D hPlan
  refine ⟨col, hcol, ?_⟩
  by_cases hn : n = 0
  · subst hn; exact ⟨true, fun i ↦ i.elim0⟩
  have hpos : 0 < 4 * n := by omega
  let P : Fin (4 * n) → Bool := fun h ↦ (col (D.face h) == D.halfEdgeIsOver h)
  have h0 (h : Fin (4 * n)) : P (D.toPermutationTriple.σ0 h) = P h := by
    simp only [P, D.toPermutationTriple_σ0, checkerboard_crossingRotation hcol,
      D.halfEdgeIsOver_crossingRotation]
    cases col (D.face h) <;> cases D.halfEdgeIsOver h <;> rfl
  have h1 (h : Fin (4 * n)) : P (D.toPermutationTriple.σ1 h) = P h := by
    simp only [P, D.toPermutationTriple_σ1, hcol, D.isAlternating_iff.mp hAlt]
    cases col (D.face h) <;> cases D.halfEdgeIsOver h <;> rfl
  let h₀ : Fin (4 * n) := ⟨0, hpos⟩
  refine ⟨!P h₀, fun i ↦ ?_⟩
  have hsame : (Quotient.mk _ (D.crossing i 0) : D.toPermutationTriple.MonodromyOrbit) =
      Quotient.mk _ h₀ := by
    classical
    rw [Nat.card_eq_fintype_card] at hConn
    exact Fintype.card_le_one_iff.mp hConn _ _
  obtain ⟨⟨g, hg⟩, hgx⟩ := Quotient.exact hsame
  have hPeq : P (D.crossing i 0) = P h₀ := by
    have heq := D.toPermutationTriple.apply_eq_of_mem_monodromyGroup h0 h1 hg h₀
    change P (g h₀) = P h₀ at heq
    rwa [show g h₀ = D.crossing i 0 from hgx] at heq
  have hPi : P (D.crossing i 0) = (col (D.face (D.crossing i 0)) == !D.overPair i) := by
    simp only [P, D.halfEdgeIsOver_crossing, D.isOver_zero]
  have hnot : ∀ a o : Bool, (a == o) = !(a == !o) := by decide
  rw [hnot, ← hPi, hPeq]

private theorem smoothingTurn_flip_eq {n : ℕ} (D : PDCode n) {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) :
    D.smoothingTurn (D.smoothingChoice t) =
      (Equiv.swap (D.crossing c 0) (D.crossing c 2) *
        Equiv.swap (D.crossing c 1) (D.crossing c 3)) * D.smoothingTurn (D.smoothingChoice s) := by
  refine Equiv.ext fun h ↦ ?_
  obtain ⟨x, rfl⟩ := D.halfEdge.surjective h
  obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
  rw [Perm.mul_apply, D.smoothingTurn_crossing, D.smoothingTurn_crossing]
  by_cases hi : i = c
  · subst hi
    rw [D.smoothingChoice_eq_not_smoothingChoice hc, Perm.mul_apply]
    cases D.smoothingChoice s i <;> fin_cases k <;>
      simp [slotSmoothing_true, slotSmoothing_false, Equiv.swap_apply_def]
  · rw [D.smoothingChoice_eq_smoothingChoice (hst i hi).symm]
    have hne (q : Fin 4) :
        D.crossing i (slotSmoothing (D.smoothingChoice s i) k) ≠ D.crossing c q := by simp [hi]
    rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hne 1) (hne 3),
      Equiv.swap_apply_of_ne_of_ne (hne 0) (hne 2)]

private theorem sameCycle_swap_mul_of_disjoint_pred {α : Type*} [DecidableEq α]
    {σ : Perm α} {P : α → Bool} (hσ : ∀ x, P (σ x) = P x)
    {a b x y : α} (ha : P a = false) (hb : P b = false) (hx : P x = true)
    (hxy : σ.SameCycle x y) : (Equiv.swap a b * σ).SameCycle x y := by
  have hinv (w : α) : P (σ⁻¹ w) = P w := by
    have happ : σ (σ⁻¹ w) = w := by simp
    conv_rhs => rw [← happ, hσ]
  have hpow (m : ℕ) : ∀ u, P u = true →
      ((Equiv.swap a b * σ) ^ m) u = (σ ^ m) u ∧ P ((σ ^ m) u) = true := by
    induction m with
    | zero => intro u hu; simp [hu]
    | succ m ih =>
      intro u hu; obtain ⟨ih1, ih2⟩ := ih u hu
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, ih1]
      have hP' : P (σ ((σ ^ m) u)) = true := by rw [hσ, ih2]
      exact ⟨Equiv.swap_apply_of_ne_of_ne (fun h ↦ by rw [h, ha] at hP'; cases hP')
        (fun h ↦ by rw [h, hb] at hP'; cases hP'), hP'⟩
  obtain ⟨k, rfl⟩ := hxy
  refine ⟨k, ?_⟩
  induction k using Int.induction_on with
  | zero => simp
  | succ k _ => exact_mod_cast (hpow (k + 1) x hx).1
  | pred k ih =>
    have hk : P ((σ ^ (-(k : ℤ))) x) = true := by
      have hsub : ∀ m : ℕ, P ((σ ^ (-(m : ℤ))) x) = true := by
        intro m; induction m with
        | zero => simp [hx]
        | succ m ihm =>
          rw [Nat.cast_succ, neg_add, add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one,
            Perm.mul_apply, hinv, ihm]
      exact hsub k
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
      Perm.mul_apply, Perm.mul_apply, mul_inv_rev, Equiv.swap_inv, Perm.mul_apply, ih,
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ by rw [h, ha] at hk; cases hk)
        (fun h ↦ by rw [h, hb] at hk; cases hk)]

/-- **Planar state-flip parity**: in any planar `PDCode n`, toggling one crossing `c` always
satisfies `#(D.circlesAt s c) + #(D.circlesAt t c) = 3` and flips `stateLoopCount` by `±1`. -/
theorem planar_stateLoopCount_flip_parity {n : ℕ} {D : PDCode n} (hP : D.IsPlanar)
    {s t : Fin n → Bool} {c : Fin n} (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) :
    #(D.circlesAt s c) + #(D.circlesAt t c) = 3 ∧
      (D.stateLoopCount t = D.stateLoopCount s + 1 ∨
        D.stateLoopCount s = D.stateLoopCount t + 1) := by
  obtain ⟨col, hcol⟩ := exists_checkerboardColoring D hP
  have hsum : #(D.circlesAt s c) + #(D.circlesAt t c) = 3 := by
    have hle := D.card_circlesAt_add_card_circlesAt_le_three hst hc
    have hpos_s := (D.circlesAt_nonempty s c).card_pos
    have hpos_t := (D.circlesAt_nonempty t c).card_pos
    suffices hnot : ¬ (#(D.circlesAt s c) = 1 ∧ #(D.circlesAt t c) = 1) by omega
    rintro ⟨hs1, ht1⟩
    have hs_eq := (D.card_circlesAt_eq_one_iff s c).mp hs1
    have ht_eq := (D.card_circlesAt_eq_one_iff t c).mp ht1
    let P0 := col (D.face (D.crossing c 0))
    let P : Fin (4 * n) → Bool := fun h ↦ (col (D.face h) == P0)
    have hP_state (u : Fin n → Bool) (h : Fin (4 * n)) : P (D.statePerm u h) = P h := by
      simp only [P, checkerboard_statePerm hcol u h]
    have h1 : (1 : Fin 4) = 0 + 1 := rfl
    have h2 : (2 : Fin 4) = 0 + 2 := rfl
    have h3 : (3 : Fin 4) = (0 + 2) + 1 := rfl
    have hnot_beq : ∀ b : Bool, ((!b) == b) = false := by decide
    have hP0 : P (D.crossing c 0) = true := by simp [P, P0]
    have hP1 : P (D.crossing c 1) = false := by
      rw [h1]; simp only [P, P0, checkerboard_crossing_add_one hcol, hnot_beq]
    have hP3 : P (D.crossing c 3) = false := by
      rw [h3]; simp only [P, P0, checkerboard_crossing_add_one hcol,
        checkerboard_crossing_add_two hcol, hnot_beq]
    have hsc_of (u : Fin n → Bool)
        (hu : (⟦D.crossing c 0⟧ : D.CrossingCircle u) = ⟦D.crossing c 2⟧) :
        (D.statePerm u).SameCycle (D.crossing c 0) (D.crossing c 2) := by
      rcases CrossingCircle.mk_eq_mk_iff.mp hu with h1' | h2'
      · exact h1'
      · have hbad := checkerboard_sameCycle_statePerm hcol u h2'
        rw [hcol, h2, checkerboard_crossing_add_two hcol] at hbad
        exact absurd hbad (by cases col (D.face (D.crossing c 0)) <;> simp)
    have hperm_t : D.statePerm t = Equiv.swap (D.crossing c 0) (D.crossing c 2) *
        (Equiv.swap (D.crossing c 1) (D.crossing c 3) * D.statePerm s) := by
      rw [D.statePerm_def, D.statePerm_def, smoothingTurn_flip_eq D hst hc, mul_assoc, mul_assoc]
    have hdisj := sameCycle_swap_mul_of_disjoint_pred (hP_state s) hP1 hP3 hP0 (hsc_of s hs_eq)
    have hsc_t := hsc_of t ht_eq
    rw [hperm_t] at hsc_t
    exact TauCeti.not_sameCycle_swap_mul_of_ne_of_sameCycle (by simp) hdisj hsc_t
  refine ⟨hsum, ?_⟩
  have hadd := D.stateLoopCount_add_card_circlesAt hst
  have hs_pos := (D.circlesAt_nonempty s c).card_pos
  have ht_pos := (D.circlesAt_nonempty t c).card_pos
  omega

private theorem jonesDelta_pow_coeff_zmod {m : ℕ} {d : ℤ}
    (hd : (TemperleyLieb.jonesDelta (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ m).coeff d ≠ 0) :
    d ≡ 2 * (m : ℤ) [ZMOD 4] := by
  let u := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
  have hdelta : TemperleyLieb.jonesDelta u =
      -(LaurentPolynomial.T 2 + LaurentPolynomial.T (-2)) := by
    rw [TemperleyLieb.jonesDelta_def, IsUnit.unit_spec, LaurentPolynomial.T_pow]
    have hinv2 : ((u⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 = LaurentPolynomial.T (-2) := by
      simpa [u] using TauCeti.val_isUnit_T_unit_inv_pow (R := ℤ) 1 2
    rw [hinv2]; norm_num
  have hc_add (f g : ℤ[T;T⁻¹]) (k : ℤ) : (f + g).coeff k = f.coeff k + g.coeff k := by simp
  have hc_neg (f : ℤ[T;T⁻¹]) (k : ℤ) : (-f).coeff k = -f.coeff k := by simp
  induction m generalizing d with
  | zero =>
    rw [pow_zero] at hd
    by_cases hd0 : d = 0
    · subst hd0; rfl
    · simp [hd0] at hd
  | succ m ih =>
    rw [pow_succ] at hd
    have hc : (TemperleyLieb.jonesDelta u ^ m * TemperleyLieb.jonesDelta u).coeff d =
        -((TemperleyLieb.jonesDelta u ^ m).coeff (d - 2) +
          (TemperleyLieb.jonesDelta u ^ m).coeff (d + 2)) := by
      rw [hdelta, mul_neg, hc_neg, mul_add, hc_add, mul_comm _ (LaurentPolynomial.T 2),
        LaurentPolynomial.coeff_T_mul, mul_comm _ (LaurentPolynomial.T (-2)),
        LaurentPolynomial.coeff_T_mul, sub_neg_eq_add]
    rw [hc] at hd
    have hor : (TemperleyLieb.jonesDelta u ^ m).coeff (d - 2) ≠ 0 ∨
        (TemperleyLieb.jonesDelta u ^ m).coeff (d + 2) ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hd (by rw [hcon.1, hcon.2, add_zero, neg_zero])
    rcases hor with h2 | hm2
    · obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (ih h2)
      exact Int.modEq_iff_dvd.mpr ⟨k, by push_cast; linarith⟩
    · obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (ih hm2)
      exact Int.modEq_iff_dvd.mpr ⟨k + 1, by push_cast; linarith⟩

private theorem planar_stateLoopCount_mod_two {n : ℕ} {D : PDCode n} (hP : D.IsPlanar)
    (s : Fin n → Bool) :
    ((#{i : Fin n | s i = false} + D.stateLoopCount s : ℕ) : ℤ) ≡
      (D.allALoopCount : ℤ) [ZMOD 2] := by
  suffices h : ∀ k : ℕ, ∀ t : Fin n → Bool, #{i : Fin n | t i = false} = k →
      ((k + D.stateLoopCount t : ℕ) : ℤ) ≡ (D.allALoopCount : ℤ) [ZMOD 2] from h _ s rfl
  intro k; induction k with
  | zero =>
    intro t ht
    have htrue : t = fun _ ↦ true := funext fun i ↦ by
      by_contra hne
      have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ t j = false) := by
        simp [Bool.eq_false_iff.mpr hne]
      rw [Finset.card_eq_zero.mp ht] at hmem; simp at hmem
    subst htrue; simp [D.allALoopCount_def]
  | succ k ih =>
    intro t ht
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < #{i : Fin n | t i = false})
    have htc : t c = false := (Finset.mem_filter.mp hc).2
    let u : Fin n → Bool := Function.update t c true
    have hut : ∀ j, j ≠ c → u j = t j := fun j hj ↦ Function.update_of_ne hj true t
    have hcu : u c ≠ t c := by simp [u, htc]
    have hcard : #{i : Fin n | u i = false} = k := by
      have hfilt : Finset.univ.filter (fun j : Fin n ↦ t j = false) =
          insert c (Finset.univ.filter (fun j : Fin n ↦ u j = false)) := by
        ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hj : j = c <;> simp [u, hj, htc]
      have hcnot : c ∉ Finset.univ.filter (fun j : Fin n ↦ u j = false) := by simp [u]
      rw [hfilt, Finset.card_insert_of_notMem hcnot] at ht; omega
    have hih := ih u hcard
    have hflip := (planar_stateLoopCount_flip_parity hP hut hcu).2
    have hmod : ((k + 1 + D.stateLoopCount t : ℕ) : ℤ) ≡
        ((k + D.stateLoopCount u : ℕ) : ℤ) [ZMOD 2] := by
      rw [Int.modEq_iff_dvd]
      rcases hflip with h | h
      · exact ⟨-1, by push_cast; omega⟩
      · exact ⟨0, by push_cast; omega⟩
    exact hmod.trans hih

private theorem stateWeight_isUnit_T_eq {n : ℕ} (s : Fin n → Bool) :
    ((stateWeight s (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      LaurentPolynomial.T ((n : ℤ) - 2 * (#{i : Fin n | s i = false} : ℤ)) := by
  let u := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
  have hu : (u : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 := IsUnit.unit_spec _
  have huinv : ((u⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T (-1) := by
    simpa [u] using TauCeti.val_isUnit_T_unit_inv_pow (R := ℤ) 1 1
  rw [stateWeight_def]
  have hS : ∀ S : Finset (Fin n),
      (((∏ i ∈ S, (bif s i then u else u⁻¹ : ℤ[T;T⁻¹]ˣ)) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
        LaurentPolynomial.T (∑ i ∈ S, if s i then (1 : ℤ) else -1) := by
    intro S; induction S using Finset.induction_on with
    | empty => simp [LaurentPolynomial.T_zero]
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Units.val_mul, ih, Finset.sum_insert ha, LaurentPolynomial.T_add]
      cases s a
      · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, huinv]
      · simp only [Bool.cond_true, ↓reduceIte, hu]
  rw [hS Finset.univ]; congr 1
  have hterm (i : Fin n) : (if s i then (1 : ℤ) else -1) =
      1 - 2 * (if s i = false then (1 : ℤ) else 0) := by cases s i <;> norm_num
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, Finset.sum_boole, Fintype.card_fin]

private theorem intKauffmanBracket_coeff_zmod_four {n : ℕ} {D : PDCode n}
    (hP : D.IsPlanar) (hc : 0 < D.componentCount) {d : ℤ}
    (hd : D.intKauffmanBracket.coeff d ≠ 0) :
    d ≡ (n : ℤ) + 2 * ((D.allALoopCount : ℤ) - 1) [ZMOD 4] := by
  classical
  have hsum_coeff : ∀ S : Finset (Fin n → Bool), ∀ f : (Fin n → Bool) → ℤ[T;T⁻¹],
      (∑ x ∈ S, f x).coeff d = ∑ x ∈ S, (f x).coeff d := by
    intro S f; induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have hadd (g h : ℤ[T;T⁻¹]) : (g + h).coeff d = g.coeff d + h.coeff d := by simp
      simp only [Finset.sum_insert ha, hadd, ih]
  rw [D.intKauffmanBracket_def, D.kauffmanBracket_def, hsum_coeff] at hd
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [stateWeight_isUnit_T_eq s, LaurentPolynomial.coeff_T_mul] at hs
  have hpow := jonesDelta_pow_coeff_zmod hs
  have hpos : 1 ≤ D.stateLoopCount s := D.one_le_stateLoopCount_of_componentCount_pos hc s
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hpow
  obtain ⟨r, hr⟩ := Int.modEq_iff_dvd.mp (planar_stateLoopCount_mod_two hP s)
  rw [Int.modEq_iff_dvd]
  have hsub1 : (((D.stateLoopCount s - 1 : ℕ) : ℤ)) = (D.stateLoopCount s : ℤ) - 1 := by omega
  push_cast [hsub1] at hq hr
  exact ⟨q + r + (#{i : Fin n | s i = false} : ℤ), by linarith⟩

/-- **Planar Kauffman-spread divisibility**: for every planar diagram `D : PDCode n`,
`4 ∣ D.kauffmanSpread`. -/
theorem four_dvd_kauffmanSpread_of_isPlanar {n : ℕ} {D : PDCode n} (hP : D.IsPlanar) :
    4 ∣ D.kauffmanSpread := by
  by_cases hc : D.componentCount = 0
  · simp [D.kauffmanSpread_eq_zero_of_componentCount_eq_zero hc]
  have hcpos : 0 < D.componentCount := Nat.pos_of_ne_zero hc
  by_cases h0 : D.intKauffmanBracket = 0
  · simp [D.kauffmanSpread_def, h0]
  have hmax : D.kauffmanMaxExp ≡ (n : ℤ) + 2 * ((D.allALoopCount : ℤ) - 1) [ZMOD 4] := by
    rw [D.kauffmanMaxExp_def]
    exact intKauffmanBracket_coeff_zmod_four hP hcpos
      (PaperLib.LaurentPolynomial.coeff_maxExp_ne_zero h0)
  have hmin : D.kauffmanMinExp ≡ (n : ℤ) + 2 * ((D.allALoopCount : ℤ) - 1) [ZMOD 4] := by
    rw [D.kauffmanMinExp_def]
    exact intKauffmanBracket_coeff_zmod_four hP hcpos
      ((PaperLib.LaurentPolynomial.minExp_eq_iff h0 _).mp rfl).1
  have hdiff : (4 : ℤ) ∣ (D.kauffmanSpread : ℤ) := by
    rw [D.natCast_kauffmanSpread]; exact Int.modEq_iff_dvd.mp (hmax.trans hmin.symm).symm
  exact Int.ofNat_dvd.mp hdiff

/-- **Planar Jones-spread divisibility**: for every planar oriented diagram `E : OrientedPDCode n`,
the Jones polynomial Laurent-exponent spread is even (`2 ∣ E.jonesSpread`). -/
theorem even_jonesSpread_of_isPlanar {n : ℕ} {E : OrientedPDCode n} (hP : E.toPDCode.IsPlanar) :
    2 ∣ E.jonesSpread := by
  have h4 := four_dvd_kauffmanSpread_of_isPlanar hP
  rw [E.kauffmanSpread_toPDCode] at h4
  obtain ⟨k, hk⟩ := h4; exact ⟨k, by omega⟩

/-! ## Section 4: Crossing Cuts and Prime Link Diagrams -/

/-- Number of half-edges leaving crossing subset `S : Finset (Fin n)` to `Finset.univ \ S`,
which equals the number of arcs crossing the cut `(S, Sᶜ)`. -/
def crossingCutSize {n : ℕ} (D : PDCode n) (S : Finset (Fin n)) : ℕ :=
  #{h : Fin (4 * n) | crossingOfHalfEdge D h ∈ S ∧ crossingOfHalfEdge D (D.edgePair.val h) ∉ S}

/-- Definitional equation for `crossingCutSize`. -/
theorem crossingCutSize_def {n : ℕ} (D : PDCode n) (S : Finset (Fin n)) :
    crossingCutSize D S =
      #{h : Fin (4 * n) |
        crossingOfHalfEdge D h ∈ S ∧ crossingOfHalfEdge D (D.edgePair.val h) ∉ S} := (rfl)

/-- Taking the mirror diagram preserves `crossingCutSize`. -/
@[simp]
theorem crossingCutSize_mirror {n : ℕ} (D : PDCode n) (S : Finset (Fin n)) :
    crossingCutSize D.mirror S = crossingCutSize D S := by
  simp [crossingCutSize_def]

/-- Rotating slots at one crossing preserves `crossingCutSize`. -/
@[simp]
theorem crossingCutSize_rotateCrossing {n : ℕ} (D : PDCode n) (i : Fin n) (S : Finset (Fin n)) :
    crossingCutSize (D.rotateCrossing i) S = crossingCutSize D S := by
  simp [crossingCutSize_def]

/-- Diagram relabeling transforms `crossingCutSize` via preimage of `cross`. -/
theorem crossingCutSize_relabel {n m : ℕ} (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) (S : Finset (Fin m)) :
    crossingCutSize (D.relabel half cross) S =
      crossingCutSize D (S.map cross.symm.toEmbedding) := by
  simp only [crossingCutSize_def]
  refine Finset.card_bij (fun h _ ↦ half.symm h) ?_ (fun _ _ _ _ h ↦ half.symm.injective h) ?_
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, crossingOfHalfEdge_relabel,
      relabel_edgePair, PerfectMatching.congr_val_apply, Equiv.symm_apply_apply,
      Finset.mem_map, Equiv.toEmbedding_apply] at hh ⊢
    refine ⟨⟨cross (crossingOfHalfEdge D (half.symm h)), hh.1, by simp⟩, ?_⟩
    rintro ⟨x, hx, hxe⟩; apply hh.2
    have hx' : cross (crossingOfHalfEdge D (D.edgePair.val (half.symm h))) = x := by
      simpa using congrArg cross hxe.symm
    rwa [hx']
  · intro y hy
    refine ⟨half y, ?_, half.symm_apply_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, crossingOfHalfEdge_relabel, Equiv.symm_apply_apply,
      relabel_edgePair, PerfectMatching.congr_val_apply] at hy ⊢
    rcases hy with ⟨⟨x, hx, hxe⟩, hy2⟩
    refine ⟨by simpa [← hxe] using hx, fun hx' ↦ hy2 ⟨_, hx', by simp⟩⟩

/-- Replacing `S` with `Finset.univ \ S` preserves `crossingCutSize`. -/
theorem crossingCutSize_compl {n : ℕ} (D : PDCode n) (S : Finset (Fin n)) :
    crossingCutSize D (Finset.univ \ S) = crossingCutSize D S := by
  simp only [crossingCutSize_def]
  refine Finset.card_bij (fun h _ ↦ D.edgePair.val h) ?_
    (fun _ _ _ _ h ↦ D.edgePair.val.injective h) ?_
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      D.edgePair.prop.apply_apply, not_not] at hh ⊢
    exact ⟨hh.2, hh.1⟩
  · intro y hy
    refine ⟨D.edgePair.val y, ?_, D.edgePair.prop.apply_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      D.edgePair.prop.apply_apply, not_not] at hy ⊢
    exact ⟨hy.2, hy.1⟩

/-- Every crossing cut has an even number of boundary arcs. -/
theorem even_crossingCutSize {n : ℕ} (D : PDCode n) (S : Finset (Fin n)) :
    Even (crossingCutSize D S) := by
  let A := Finset.univ.filter (fun h : Fin (4 * n) ↦ crossingOfHalfEdge D h ∈ S)
  have hcardA : #A = 4 * #S := by
    let e : S × Fin 4 ≃ {h : Fin (4 * n) // h ∈ A} :=
      { toFun := fun p ↦ ⟨D.crossing p.1.1 p.2, by
          simp only [A, Finset.mem_filter, Finset.mem_univ, crossingOfHalfEdge_crossing,
            true_and]; exact p.1.2⟩
        invFun := fun q ↦ ⟨⟨crossingOfHalfEdge D q.1, (Finset.mem_filter.mp q.2).2⟩,
          ((crossingSlotEquiv n).symm (D.halfEdge.symm q.1)).2⟩
        left_inv := fun p ↦ by ext <;> simp [crossing_apply, crossingOfHalfEdge]
        right_inv := fun q ↦ by ext; simp [crossing_apply, crossingOfHalfEdge] }
    have h4 := Fintype.card_congr e
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at h4; omega
  have hpart : #A = crossingCutSize D S +
      #{h : Fin (4 * n) |
        crossingOfHalfEdge D h ∈ S ∧ crossingOfHalfEdge D (D.edgePair.val h) ∈ S} := by
    rw [crossingCutSize_def, ← Finset.card_filter_add_card_filter_not
      (p := fun h ↦ crossingOfHalfEdge D (D.edgePair.val h) ∉ S) (s := A)]
    simp only [A, Finset.filter_filter, not_not]
  have heven_in : Even #{h : Fin (4 * n) |
      crossingOfHalfEdge D h ∈ S ∧ crossingOfHalfEdge D (D.edgePair.val h) ∈ S} := by
    refine D.edgePair.prop.even_card_of_mapsTo fun h hh ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, D.edgePair.prop.apply_apply] at hh ⊢
    exact ⟨hh.2, hh.1⟩
  rcases heven_in with ⟨m, hm⟩; exact ⟨2 * #S - m, by omega⟩

/-- A `PDCode n` is a **prime diagram** (`IsPrimeDiagram D`) when it has at least one crossing
(`0 < n`), is diagram-connected (`Nat.card MonodromyOrbit + crossinglessComponentCount ≤ 1`),
is reduced (`D.IsReduced`), and has no nontrivial `2`-arc cut (`4 ≤ crossingCutSize D S` for
every proper nonempty crossing subset `S`). -/
def IsPrimeDiagram {n : ℕ} (D : PDCode n) : Prop :=
  0 < n ∧ Nat.card D.toPermutationTriple.MonodromyOrbit + D.crossinglessComponentCount ≤ 1 ∧
    D.IsReduced ∧ ∀ S : Finset (Fin n), S.Nonempty → (Finset.univ \ S).Nonempty →
      4 ≤ crossingCutSize D S

/-- Definitional equation for `IsPrimeDiagram`. -/
theorem isPrimeDiagram_def {n : ℕ} (D : PDCode n) :
    IsPrimeDiagram D = (0 < n ∧
      Nat.card D.toPermutationTriple.MonodromyOrbit + D.crossinglessComponentCount ≤ 1 ∧
      D.IsReduced ∧ ∀ S : Finset (Fin n), S.Nonempty → (Finset.univ \ S).Nonempty →
        4 ≤ crossingCutSize D S) := (rfl)

/-- Equivalence characterizing `IsPrimeDiagram D`. -/
theorem isPrimeDiagram_iff {n : ℕ} {D : PDCode n} :
    IsPrimeDiagram D ↔ 0 < n ∧
      Nat.card D.toPermutationTriple.MonodromyOrbit + D.crossinglessComponentCount ≤ 1 ∧
      D.IsReduced ∧ ∀ S : Finset (Fin n), S.Nonempty → (Finset.univ \ S).Nonempty →
        4 ≤ crossingCutSize D S := Iff.rfl

/-- A prime diagram has at least one crossing. -/
theorem IsPrimeDiagram.crossing_pos {n : ℕ} {D : PDCode n} (h : IsPrimeDiagram D) : 0 < n := h.1

/-- A prime diagram is diagram-connected. -/
theorem IsPrimeDiagram.monodromyOrbit_add_le_one {n : ℕ} {D : PDCode n} (h : IsPrimeDiagram D) :
    Nat.card D.toPermutationTriple.MonodromyOrbit + D.crossinglessComponentCount ≤ 1 := h.2.1

/-- A prime diagram is reduced. -/
theorem IsPrimeDiagram.isReduced {n : ℕ} {D : PDCode n} (h : IsPrimeDiagram D) :
    D.IsReduced := h.2.2.1

/-- Every nontrivial crossing cut in a prime diagram has size at least `4`. -/
theorem IsPrimeDiagram.four_le_crossingCutSize {n : ℕ} {D : PDCode n} (h : IsPrimeDiagram D)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hSc : (Finset.univ \ S).Nonempty) :
    4 ≤ crossingCutSize D S := h.2.2.2 S hS hSc

/-- Mirroring preserves primality of a link diagram. -/
@[simp]
theorem isPrimeDiagram_mirror_iff {n : ℕ} (D : PDCode n) :
    IsPrimeDiagram D.mirror ↔ IsPrimeDiagram D := by
  simp only [isPrimeDiagram_iff, D.toPermutationTriple_mirror, D.mirror_crossinglessComponentCount,
    D.isReduced_mirror_iff, crossingCutSize_mirror]

/-- Rotating slots at any crossing preserves diagram primality. -/
@[simp]
theorem isPrimeDiagram_rotateCrossing_iff {n : ℕ} (D : PDCode n) (i : Fin n) :
    IsPrimeDiagram (D.rotateCrossing i) ↔ IsPrimeDiagram D := by
  simp only [isPrimeDiagram_iff, D.toPermutationTriple_rotateCrossing,
    D.rotateCrossing_crossinglessComponentCount, D.isReduced_rotateCrossing_iff,
    crossingCutSize_rotateCrossing]

/-- Diagram relabeling preserves diagram primality. -/
theorem isPrimeDiagram_relabel_iff {n m : ℕ} (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) :
    IsPrimeDiagram (D.relabel half cross) ↔ IsPrimeDiagram D := by
  obtain rfl : n = m := by simpa using Fintype.card_congr cross
  have htrip : (D.relabel half cross).toPermutationTriple = half • D.toPermutationTriple := by
    ext x
    · simp only [toPermutationTriple_σ0, D.crossingRotation_relabel,
        PermutationTriple.smul_σ0, Equiv.permCongr_apply, Perm.coe_mul, Function.comp_apply]; rfl
    · simp only [toPermutationTriple_σ1, D.relabel_edgePair, PerfectMatching.congr_val,
        PermutationTriple.smul_σ1, Equiv.permCongr_apply, Perm.coe_mul, Function.comp_apply]; rfl
  have hmono : Nat.card (D.relabel half cross).toPermutationTriple.MonodromyOrbit =
      Nat.card D.toPermutationTriple.MonodromyOrbit := by
    rw [htrip]; exact PermutationTriple.card_monodromyOrbit_smul half D.toPermutationTriple
  simp only [isPrimeDiagram_iff, hmono, D.relabel_crossinglessComponentCount,
    D.isReduced_relabel_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro H S hS hSc
    have hmap : crossingCutSize (D.relabel half cross) (S.map cross.toEmbedding) =
        crossingCutSize D S := by rw [crossingCutSize_relabel]; congr 1; ext; simp
    rw [← hmap]; refine H (S.map cross.toEmbedding) hS.map ?_
    obtain ⟨j, hj⟩ := hSc
    refine ⟨cross j, ?_⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, Equiv.toEmbedding_apply,
      true_and] at hj ⊢
    rintro ⟨k, hk, hke⟩; exact hj (cross.injective hke ▸ hk)
  · intro H S hS hSc
    rw [crossingCutSize_relabel]; refine H (S.map cross.symm.toEmbedding) hS.map ?_
    obtain ⟨j, hj⟩ := hSc
    refine ⟨cross.symm j, ?_⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, Equiv.toEmbedding_apply,
      true_and] at hj ⊢
    rintro ⟨k, hk, hke⟩; exact hj (cross.symm.injective hke ▸ hk)

/-! ## Section 5: Crossing Rotations, Field Invariance, and Mirror Connected Sums -/

/-- Applying `D.crossingRotation` four times returns every half-edge to itself. -/
theorem crossingRotation_pow_four {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) :
    D.crossingRotation (D.crossingRotation (D.crossingRotation (D.crossingRotation h))) = h := by
  obtain ⟨x, rfl⟩ := D.halfEdge.surjective h
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
  rw [D.crossingRotation_crossing, D.crossing_apply, D.crossingRotation_crossing,
    D.crossing_apply, D.crossingRotation_crossing, D.crossing_apply,
    D.crossingRotation_crossing, ← D.crossing_apply]
  congr 1; fin_cases s <;> decide

/-- Stepping `s.1` times by `D.crossingRotation` from slot `0` reaches slot `s`. -/
theorem crossingRotation_pow_crossing_zero {n : ℕ} (D : PDCode n) (i : Fin n) (s : Fin 4) :
    (D.crossingRotation ^ s.1) (D.crossing i 0) = D.crossing i s := by
  have hstep (k : Fin 4) : D.crossingRotation (D.crossing i k) = D.crossing i (k + 1) := by
    rw [D.crossing_apply, D.crossingRotation_crossing]
  fin_cases s <;> dsimp only
  · rfl
  · rw [pow_one]; exact hstep 0
  · rw [pow_succ', Perm.mul_apply, pow_one, hstep 0, show (0 : Fin 4) + 1 = 1 from rfl,
      hstep 1]; rfl
  · rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, pow_one, hstep 0,
      show (0 : Fin 4) + 1 = 1 from rfl, hstep 1, show (1 : Fin 4) + 1 = 2 from rfl,
      hstep 2]; rfl

/-- Stepping two slots around crossing `c` applies `D.crossingRotation` twice. -/
theorem crossing_add_two_eq {n : ℕ} (D : PDCode n) (c : Fin n) (s : Fin 4) :
    D.crossing c (s + 2) = D.crossingRotation (D.crossingRotation (D.crossing c s)) := by
  rw [show s + 2 = (s + 1) + 1 from (add_assoc s 1 1).symm,
    ← D.crossingRotation_crossing, ← D.crossing_apply,
    ← D.crossingRotation_crossing, ← D.crossing_apply]

/-- Multiplying a `P`-invariant permutation by a transposition supported on `P = true` preserves
cycle membership on the `P = false` complement. -/
theorem sameCycle_mul_swap_of_disjoint_pred {α : Type*} [DecidableEq α]
    {σ : Perm α} {P : α → Bool} (hσ : ∀ x, P (σ x) = P x)
    {a b x y : α} (ha : P a = true) (hb : P b = true) (hx : P x = false)
    (hxy : σ.SameCycle x y) : (σ * Equiv.swap a b).SameCycle x y := by
  have hσ_inv (w : α) : P (σ⁻¹ w) = P w := by
    have happ : σ (σ⁻¹ w) = w := by simp
    conv_rhs => rw [← happ, hσ]
  have hswap (w : α) (hw : P w = false) : Equiv.swap a b w = w :=
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ by rw [h, ha] at hw; cases hw)
      (fun h ↦ by rw [h, hb] at hw; cases hw)
  have hpow (m : ℕ) : ∀ u, P u = false →
      ((σ * Equiv.swap a b) ^ m) u = (σ ^ m) u ∧ P ((σ ^ m) u) = false := by
    induction m with
    | zero => intro u hu; simp [hu]
    | succ m ih =>
      intro u hu; obtain ⟨ih1, ih2⟩ := ih u hu
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, ih1, hswap _ ih2]
      exact ⟨rfl, by rw [hσ, ih2]⟩
  obtain ⟨k, rfl⟩ := hxy; refine ⟨k, ?_⟩
  induction k using Int.induction_on with
  | zero => simp
  | succ k _ => exact_mod_cast (hpow (k + 1) x hx).1
  | pred k ih =>
    have hk : P ((σ ^ (-(k : ℤ))) x) = false := by
      have hsub : ∀ m : ℕ, P ((σ ^ (-(m : ℤ))) x) = false := by
        intro m; induction m with
        | zero => simp [hx]
        | succ m ihm =>
          rw [Nat.cast_succ, neg_add, add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one,
            Perm.mul_apply, hσ_inv, ihm]
      exact hsub k
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
      Perm.mul_apply, Perm.mul_apply, mul_inv_rev, Equiv.swap_inv, Perm.mul_apply, ih,
      hswap _ (by rw [hσ_inv, hk])]

/-- Planarity and primality depend only on `halfEdge`, `edgePair`, and
`crossinglessComponentCount` (in particular, they are invariant under flipping `overPair`). -/
theorem isPlanar_and_isPrimeDiagram_of_fields_eq {n : ℕ} {D₁ D₂ : PDCode n}
    (hh : D₁.halfEdge = D₂.halfEdge) (he : D₁.edgePair = D₂.edgePair)
    (hc : D₁.crossinglessComponentCount = D₂.crossinglessComponentCount) :
    (D₁.IsPlanar ↔ D₂.IsPlanar) ∧ (IsPrimeDiagram D₁ ↔ IsPrimeDiagram D₂) := by
  have hcr : D₁.crossingRotation = D₂.crossingRotation := by
    rw [D₁.crossingRotation_def, D₂.crossingRotation_def, hh]
  have htrip : D₁.toPermutationTriple = D₂.toPermutationTriple := by
    refine PermutationTriple.ext_of_two ?_ ?_
    · rw [D₁.toPermutationTriple_σ0, D₂.toPermutationTriple_σ0, hcr]
    · rw [D₁.toPermutationTriple_σ1, D₂.toPermutationTriple_σ1, he]
  have hfp : D₁.facePerm = D₂.facePerm := by
    rw [D₁.facePerm_def, D₂.facePerm_def, he, hcr]
  have hfc : D₁.faceCount = D₂.faceCount := by
    rw [D₁.faceCount_def, D₂.faceCount_def, hfp]
  have hplan : D₁.IsPlanar ↔ D₂.IsPlanar := by
    rw [D₁.isPlanar_iff_faceCount_eq, D₂.isPlanar_iff_faceCount_eq, hfc, htrip]
  have hcross (i : Fin n) (s : Fin 4) : D₁.crossing i s = D₂.crossing i s := by
    rw [D₁.crossing_apply, D₂.crossing_apply, hh]
  have hface_eq (a b : Fin (4 * n)) : (D₁.face a = D₁.face b) ↔ (D₂.face a = D₂.face b) := by
    rw [D₁.face_eq_face_iff, D₂.face_eq_face_iff, hfp]
  have hred : D₁.IsReduced ↔ D₂.IsReduced := by
    simp only [D₁.isReduced_iff, D₂.isReduced_iff, D₁.isNugatoryCrossing_iff,
      D₂.isNugatoryCrossing_iff, hcross, hface_eq]
  have hcoh (h : Fin (4 * n)) : crossingOfHalfEdge D₁ h = crossingOfHalfEdge D₂ h := by
    obtain ⟨y, rfl⟩ := D₁.halfEdge.surjective h
    obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
    have h1 : D₁.halfEdge (crossingSlotEquiv n (i, s)) = D₁.crossing i s :=
      (D₁.crossing_apply i s).symm
    have h2 : D₁.halfEdge (crossingSlotEquiv n (i, s)) = D₂.crossing i s := by
      rw [hh, ← D₂.crossing_apply]
    rw [h1, crossingOfHalfEdge_crossing, ← h1, h2, crossingOfHalfEdge_crossing]
  have hcut (S : Finset (Fin n)) : crossingCutSize D₁ S = crossingCutSize D₂ S := by
    simp only [crossingCutSize_def, hcoh, he]
  refine ⟨hplan, ?_⟩
  simp only [isPrimeDiagram_iff, htrip, hc, hred, hcut]

/-- Disjoint union of a PD-code `D` and its mirror `D.mirror`. -/
def mirrorDisjointUnion {n : ℕ} (D : PDCode n) : PDCode (n + n) :=
  D.disjointUnion D.mirror

/-- Definitional equation for `mirrorDisjointUnion`. -/
theorem mirrorDisjointUnion_def {n : ℕ} (D : PDCode n) :
    mirrorDisjointUnion D = D.disjointUnion D.mirror := (rfl)

/-- Connected sum of `D` and `D.mirror` obtained by reconnecting slot `0` of crossing `i₀` in
`D` with the arc partner of slot `0` of crossing `i₀` in `D.mirror`. -/
def mirrorConnectedSum {n : ℕ} (D : PDCode n) (i₀ : Fin n) : PDCode (n + n) :=
  let U := mirrorDisjointUnion D
  U.reconnect (U.crossing (Fin.castAdd n i₀) 0)
    (U.edgePair.val (U.crossing (Fin.natAdd n i₀) 0))

/-- Definitional equation for `mirrorConnectedSum`. -/
theorem mirrorConnectedSum_def {n : ℕ} (D : PDCode n) (i₀ : Fin n) :
    mirrorConnectedSum D i₀ = (mirrorDisjointUnion D).reconnect
      ((mirrorDisjointUnion D).crossing (Fin.castAdd n i₀) 0)
      ((mirrorDisjointUnion D).edgePair.val
        ((mirrorDisjointUnion D).crossing (Fin.natAdd n i₀) 0)) := (rfl)

/-- Lift a Boolean half-edge coloring on `Fin (4 * n)` symmetrically to `Fin (4 * (n + n))`. -/
def disjointUnionColorLift {n : ℕ} (P : Fin (4 * n) → Bool) (h : Fin (4 * (n + n))) : Bool :=
  match (PDCode.disjointUnionHalfEdgeEquiv n n).symm h with
  | .inl x => P x
  | .inr y => P y

/-- Definitional equation for `disjointUnionColorLift`. -/
theorem disjointUnionColorLift_def {n : ℕ} (P : Fin (4 * n) → Bool) (h : Fin (4 * (n + n))) :
    disjointUnionColorLift P h =
      match (PDCode.disjointUnionHalfEdgeEquiv n n).symm h with
      | .inl x => P x
      | .inr y => P y := (rfl)

/-- Indicator of the left summand in `Fin (4 * (n + n))` under `disjointUnionHalfEdgeEquiv`. -/
def disjointUnionLeftIndicator {n : ℕ} (h : Fin (4 * (n + n))) : Bool :=
  ((PDCode.disjointUnionHalfEdgeEquiv n n).symm h).isLeft

/-- Definitional equation for `disjointUnionLeftIndicator`. -/
theorem disjointUnionLeftIndicator_def {n : ℕ} (h : Fin (4 * (n + n))) :
    disjointUnionLeftIndicator h =
      ((PDCode.disjointUnionHalfEdgeEquiv n n).symm h).isLeft := (rfl)

/-- Evaluation of `disjointUnionColorLift` on the left summand. -/
@[simp]
theorem disjointUnionColorLift_inl {n : ℕ} (P : Fin (4 * n) → Bool) (x : Fin (4 * n)) :
    disjointUnionColorLift P (PDCode.disjointUnionHalfEdgeEquiv n n (.inl x)) = P x := by
  simp [disjointUnionColorLift]

/-- Evaluation of `disjointUnionColorLift` on the right summand. -/
@[simp]
theorem disjointUnionColorLift_inr {n : ℕ} (P : Fin (4 * n) → Bool) (y : Fin (4 * n)) :
    disjointUnionColorLift P (PDCode.disjointUnionHalfEdgeEquiv n n (.inr y)) = P y := by
  simp [disjointUnionColorLift]

/-- Evaluation of `disjointUnionLeftIndicator` on the left summand. -/
@[simp]
theorem disjointUnionLeftIndicator_inl {n : ℕ} (x : Fin (4 * n)) :
    disjointUnionLeftIndicator (PDCode.disjointUnionHalfEdgeEquiv n n (.inl x)) = true := by
  simp [disjointUnionLeftIndicator]

/-- Evaluation of `disjointUnionLeftIndicator` on the right summand. -/
@[simp]
theorem disjointUnionLeftIndicator_inr {n : ℕ} (y : Fin (4 * n)) :
    disjointUnionLeftIndicator (PDCode.disjointUnionHalfEdgeEquiv n n (.inr y)) = false := by
  simp [disjointUnionLeftIndicator]

/-- Arc pairing on `mirrorDisjointUnion D` flips `disjointUnionColorLift P`. -/
theorem disjointUnionColorLift_edgePair_mirrorDisjointUnion {n : ℕ} (D : PDCode n)
    {P : Fin (4 * n) → Bool} (hP : ∀ x, P (D.edgePair.val x) = !P x) (h : Fin (4 * (n + n))) :
    disjointUnionColorLift P ((mirrorDisjointUnion D).edgePair.val h) =
      !disjointUnionColorLift P h := by
  obtain ⟨z, rfl⟩ := (PDCode.disjointUnionHalfEdgeEquiv n n).surjective h
  rcases z with x | y <;>
    simp [mirrorDisjointUnion_def, PDCode.disjointUnion_edgePair_val, PDCode.mirror_edgePair, hP]

/-- Crossing rotation on `mirrorDisjointUnion D` flips `disjointUnionColorLift P`. -/
theorem disjointUnionColorLift_crossingRotation_mirrorDisjointUnion {n : ℕ} (D : PDCode n)
    {P : Fin (4 * n) → Bool} (hP : ∀ x, P (D.crossingRotation x) = !P x)
    (h : Fin (4 * (n + n))) :
    disjointUnionColorLift P ((mirrorDisjointUnion D).crossingRotation h) =
      !disjointUnionColorLift P h := by
  obtain ⟨z, rfl⟩ := (PDCode.disjointUnionHalfEdgeEquiv n n).surjective h
  rcases z with x | y <;>
    simp [mirrorDisjointUnion_def, PDCode.crossingRotation_disjointUnion,
      PDCode.crossingRotation_mirror, hP]

/-- Arc pairing on `mirrorDisjointUnion D` preserves `disjointUnionLeftIndicator`. -/
theorem disjointUnionLeftIndicator_edgePair_mirrorDisjointUnion {n : ℕ} (D : PDCode n)
    (h : Fin (4 * (n + n))) :
    disjointUnionLeftIndicator ((mirrorDisjointUnion D).edgePair.val h) =
      disjointUnionLeftIndicator h := by
  obtain ⟨z, rfl⟩ := (PDCode.disjointUnionHalfEdgeEquiv n n).surjective h
  rcases z with x | y <;>
    simp [mirrorDisjointUnion_def, PDCode.disjointUnion_edgePair_val]

/-- Crossing rotation on `mirrorDisjointUnion D` preserves `disjointUnionLeftIndicator`. -/
theorem disjointUnionLeftIndicator_crossingRotation_mirrorDisjointUnion {n : ℕ} (D : PDCode n)
    (h : Fin (4 * (n + n))) :
    disjointUnionLeftIndicator ((mirrorDisjointUnion D).crossingRotation h) =
      disjointUnionLeftIndicator h := by
  obtain ⟨z, rfl⟩ := (PDCode.disjointUnionHalfEdgeEquiv n n).surjective h
  rcases z with x | y <;>
    simp [mirrorDisjointUnion_def, PDCode.crossingRotation_disjointUnion]

/-- Left-summand crossing slots in `mirrorConnectedSum D i₀`. -/
theorem mirrorConnectedSum_crossing_castAdd {n : ℕ} (D : PDCode n) (i₀ i : Fin n) (s : Fin 4) :
    (mirrorConnectedSum D i₀).crossing (Fin.castAdd n i) s =
      PDCode.disjointUnionHalfEdgeEquiv n n (.inl (D.crossing i s)) := by
  rw [PDCode.crossing_apply, mirrorConnectedSum_def, PDCode.reconnect_halfEdge,
    ← (mirrorDisjointUnion D).crossing_apply, mirrorDisjointUnion_def]
  exact PDCode.crossing_disjointUnion_castAdd D D.mirror i s

/-- Right-summand crossing slots in `mirrorConnectedSum D i₀`. -/
theorem mirrorConnectedSum_crossing_natAdd {n : ℕ} (D : PDCode n) (i₀ i : Fin n) (s : Fin 4) :
    (mirrorConnectedSum D i₀).crossing (Fin.natAdd n i) s =
      PDCode.disjointUnionHalfEdgeEquiv n n (.inr (D.crossing i s)) := by
  rw [PDCode.crossing_apply, mirrorConnectedSum_def, PDCode.reconnect_halfEdge,
    ← (mirrorDisjointUnion D).crossing_apply, mirrorDisjointUnion_def,
    PDCode.crossing_disjointUnion_natAdd, D.crossing_mirror]

/-- Crossing slots in `mirrorConnectedSum D i₀` agree with `mirrorDisjointUnion D`. -/
theorem mirrorConnectedSum_crossing_eq {n : ℕ} (D : PDCode n) (i₀ : Fin n) (c : Fin (n + n))
    (s : Fin 4) :
    (mirrorConnectedSum D i₀).crossing c s = (mirrorDisjointUnion D).crossing c s := by
  rw [PDCode.crossing_apply, mirrorConnectedSum_def, PDCode.reconnect_halfEdge,
    ← (mirrorDisjointUnion D).crossing_apply]

/-- Arc pairing on left-summand crossing slots in `mirrorDisjointUnion D`. -/
theorem edgePair_crossing_castAdd_mirrorDisjointUnion {n : ℕ} (D : PDCode n) (i : Fin n)
    (s : Fin 4) :
    (mirrorDisjointUnion D).edgePair.val ((mirrorDisjointUnion D).crossing (Fin.castAdd n i) s) =
      PDCode.disjointUnionHalfEdgeEquiv n n (.inl (D.edgePair.val (D.crossing i s))) := by
  rw [mirrorDisjointUnion_def, PDCode.crossing_disjointUnion_castAdd,
    PDCode.disjointUnion_edgePair_val, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Perm.sumCongr_apply, Sum.map_inl]

/-- Arc pairing on right-summand crossing slots in `mirrorDisjointUnion D`. -/
theorem edgePair_crossing_natAdd_mirrorDisjointUnion {n : ℕ} (D : PDCode n) (i : Fin n)
    (s : Fin 4) :
    (mirrorDisjointUnion D).edgePair.val ((mirrorDisjointUnion D).crossing (Fin.natAdd n i) s) =
      PDCode.disjointUnionHalfEdgeEquiv n n (.inr (D.edgePair.val (D.crossing i s))) := by
  rw [mirrorDisjointUnion_def, PDCode.crossing_disjointUnion_natAdd, D.crossing_mirror,
    PDCode.disjointUnion_edgePair_val, PDCode.mirror_edgePair, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inr]

/-- Two-swap factorization and parity/block-indicator separation for `mirrorConnectedSum T i₀`. -/
theorem mirrorConnectedSum_swap_hyps {n : ℕ} (T : PDCode n) (i₀ : Fin n)
    {P_T : Fin (4 * n) → Bool} (hP_ep : ∀ x, P_T (T.edgePair.val x) = !P_T x)
    (hP_00 : P_T (T.crossing i₀ 0) = true) :
    let U := mirrorDisjointUnion T
    let p := U.crossing (Fin.castAdd n i₀) 0
    let q := U.crossing (Fin.natAdd n i₀) 0
    let p' := U.edgePair.val p; let q' := U.edgePair.val q
    p ≠ q ∧ p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q' ∧ p' ≠ q' ∧
      disjointUnionColorLift P_T p = true ∧ disjointUnionColorLift P_T q = true ∧
      disjointUnionColorLift P_T p' = false ∧ disjointUnionColorLift P_T q' = false ∧
      disjointUnionLeftIndicator p = true ∧ disjointUnionLeftIndicator q = false ∧
      disjointUnionLeftIndicator p' = true ∧ disjointUnionLeftIndicator q' = false ∧
      (mirrorConnectedSum T i₀).edgePair.val =
        U.edgePair.val * Equiv.swap p q * Equiv.swap p' q' := by
  have hp_inl : (mirrorDisjointUnion T).crossing (Fin.castAdd n i₀) 0 =
      PDCode.disjointUnionHalfEdgeEquiv n n (.inl (T.crossing i₀ 0)) := by
    rw [mirrorDisjointUnion_def]; exact PDCode.crossing_disjointUnion_castAdd T T.mirror i₀ 0
  have hq_inr : (mirrorDisjointUnion T).crossing (Fin.natAdd n i₀) 0 =
      PDCode.disjointUnionHalfEdgeEquiv n n (.inr (T.crossing i₀ 0)) := by
    rw [mirrorDisjointUnion_def, PDCode.crossing_disjointUnion_natAdd, T.crossing_mirror]
  have hp'_inl := edgePair_crossing_castAdd_mirrorDisjointUnion T i₀ 0
  have hq'_inr := edgePair_crossing_natAdd_mirrorDisjointUnion T i₀ 0
  have hPp : disjointUnionColorLift P_T
      ((mirrorDisjointUnion T).crossing (Fin.castAdd n i₀) 0) = true := by
    rw [hp_inl, disjointUnionColorLift_inl, hP_00]
  have hPq : disjointUnionColorLift P_T
      ((mirrorDisjointUnion T).crossing (Fin.natAdd n i₀) 0) = true := by
    rw [hq_inr, disjointUnionColorLift_inr, hP_00]
  have hPp' : disjointUnionColorLift P_T ((mirrorDisjointUnion T).edgePair.val
      ((mirrorDisjointUnion T).crossing (Fin.castAdd n i₀) 0)) = false := by
    rw [disjointUnionColorLift_edgePair_mirrorDisjointUnion T hP_ep, hPp]; rfl
  have hPq' : disjointUnionColorLift P_T ((mirrorDisjointUnion T).edgePair.val
      ((mirrorDisjointUnion T).crossing (Fin.natAdd n i₀) 0)) = false := by
    rw [disjointUnionColorLift_edgePair_mirrorDisjointUnion T hP_ep, hPq]; rfl
  have hBp : disjointUnionLeftIndicator
      ((mirrorDisjointUnion T).crossing (Fin.castAdd n i₀) 0) = true := by
    rw [hp_inl, disjointUnionLeftIndicator_inl]
  have hBq : disjointUnionLeftIndicator
      ((mirrorDisjointUnion T).crossing (Fin.natAdd n i₀) 0) = false := by
    rw [hq_inr, disjointUnionLeftIndicator_inr]
  have hBp' : disjointUnionLeftIndicator ((mirrorDisjointUnion T).edgePair.val
      ((mirrorDisjointUnion T).crossing (Fin.castAdd n i₀) 0)) = true := by
    rw [disjointUnionLeftIndicator_edgePair_mirrorDisjointUnion, hBp]
  have hBq' : disjointUnionLeftIndicator ((mirrorDisjointUnion T).edgePair.val
      ((mirrorDisjointUnion T).crossing (Fin.natAdd n i₀) 0)) = false := by
    rw [disjointUnionLeftIndicator_edgePair_mirrorDisjointUnion, hBq]
  have hep_eq : (mirrorConnectedSum T i₀).edgePair.val = (mirrorDisjointUnion T).edgePair.val *
      Equiv.swap ((mirrorDisjointUnion T).crossing (Fin.castAdd n i₀) 0)
        ((mirrorDisjointUnion T).crossing (Fin.natAdd n i₀) 0) *
      Equiv.swap ((mirrorDisjointUnion T).edgePair.val
          ((mirrorDisjointUnion T).crossing (Fin.castAdd n i₀) 0))
        ((mirrorDisjointUnion T).edgePair.val
          ((mirrorDisjointUnion T).crossing (Fin.natAdd n i₀) 0)) := by
    rw [mirrorConnectedSum_def, PDCode.reconnect_edgePair,
      TauCeti.PerfectMatching.reconnect_val_eq_mul_swap_mul_swap,
      (mirrorDisjointUnion T).edgePair.prop.apply_apply]
    congr 1; exact Equiv.swap_comm _ _
  refine ⟨(fun h ↦ by
      rw [hp_inl, hq_inr] at h; cases (PDCode.disjointUnionHalfEdgeEquiv n n).injective h),
    ((mirrorDisjointUnion T).edgePair.prop.apply_ne _).symm,
    (fun h ↦ by
      rw [hp_inl, hq'_inr] at h; cases (PDCode.disjointUnionHalfEdgeEquiv n n).injective h),
    (fun h ↦ by
      rw [hq_inr, hp'_inl] at h; cases (PDCode.disjointUnionHalfEdgeEquiv n n).injective h),
    ((mirrorDisjointUnion T).edgePair.prop.apply_ne _).symm,
    (fun h ↦ by
      rw [hp'_inl, hq'_inr] at h; cases (PDCode.disjointUnionHalfEdgeEquiv n n).injective h),
    hPp, hPq, hPp', hPq', hBp, hBq, hBp', hBq', hep_eq⟩

end KnotTheory.ZeckendorfTaitFox

end
