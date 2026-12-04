/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Alternating.KauffmanMurasugiThistleth.PlanarCheckerboard
public import PaperLib.KnotTheory.PDCode.Alternating
public import PaperLib.KnotTheory.PDCode.Adequate
public import TauCeti.KnotTheory.PDCode.Basic

import PaperLib.KnotTheory.Alternating.KauffmanMurasugiThistleth.CheckerboardStateGraph
import PaperLib.KnotTheory.PDCode.RegularIsotopy
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Combinatorics.Enumerative.PerfectMatching
import TauCeti.Combinatorics.PermutationTriple.EulerCharacteristic
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.Perm.SwapFactors
import TauCeti.KnotTheory.PDCode.Components
import TauCeti.KnotTheory.PDCode.DisjointUnion.Basic
import TauCeti.KnotTheory.PDCode.DisjointUnion.Planar
import TauCeti.KnotTheory.PDCode.Kauffman
import TauCeti.KnotTheory.PDCode.Planar
import TauCeti.KnotTheory.PDCode.ResolvedCircle.Adjacent
import TauCeti.KnotTheory.PDCode.ResolvedCircle.Basic
import TauCeti.KnotTheory.PDCode.Trefoil
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases

/-!
# Kauffman–Murasugi–Thistlethwaite Reduced Alternating Crossing Theorem

This module completes Kauffman's state-sum proof of the Kauffman–Murasugi–Thistlethwaite
(First Tait) crossing-number theorem for planar link diagrams (`TauCeti.PDCode` and
`TauCeti.OrientedPDCode`), following Lickorish (*An Introduction to Knot Theory*, Ch. 5,
Theorems 5.7–5.10), using standard Lean axioms:

1. **Kauffman–Murasugi upper bound & reduced alternating equality**: every connected diagram
   satisfies `D.kauffmanSpread ≤ 4 * n` (`kauffmanMurasugi_bracketSpan_le_fourCross`) and
   `E.jonesSpread ≤ 2 * n`, with equality for connected reduced planar alternating diagrams
   (`reducedAlternating_bracketSpan_eq_fourCross`, `reducedAlternating_jonesSpread_eq_twoCross`).
2. **Prime non-alternating strict bound**: any connected planar prime non-alternating diagram
   satisfies `D.allALoopCount + D.allBLoopCount ≤ n`, hence `D.kauffmanSpread ≤ 4 * (n - 1)`
   (`kauffmanSpread_le_four_mul_pred_of_isPrime_not_isAlternating`) and
   `E.jonesSpread ≤ 2 * (n - 1)`, proved via `CheckerboardStateGraph`, bipartite tree
   cut-edge obstruction, and `2`-arc cut surgery via `PDCode.reconnect`.
3. **First Tait crossing-number theorem & sharpness witnesses**: reduced planar alternating
   diagrams minimize crossing number under Reidemeister equivalence and have strictly fewer
   crossings than any equivalent planar prime non-alternating diagram
   (`taitFirstConjecture_minCrossing_alternating`), witnessed on the trefoil, a `3`-crossing
   prime non-alternating diagram, a `6`-crossing non-prime adequate connected sum attaining
   `kauffmanSpread = 24`, `PDCode.kink`, and `toroidalGridLink`.

## Main declarations

* `KnotTheory.ZeckendorfTaitFox.kauffmanMurasugi_bracketSpan_le_fourCross`,
  `KnotTheory.ZeckendorfTaitFox.jonesSpread_le_twoCross`,
  `KnotTheory.ZeckendorfTaitFox.reducedAlternating_bracketSpan_eq_fourCross`,
  `KnotTheory.ZeckendorfTaitFox.reducedAlternating_jonesSpread_eq_twoCross`.
* `KnotTheory.ZeckendorfTaitFox.allALoopCount_add_allBLoopCount_le_of_isPrime_not_isAlternating`,
  `KnotTheory.ZeckendorfTaitFox.kauffmanSpread_le_four_mul_pred_of_isPrime_not_isAlternating`,
  `KnotTheory.ZeckendorfTaitFox.jonesSpread_le_two_mul_pred_of_isPrime_not_isAlternating`.
* `KnotTheory.ZeckendorfTaitFox.taitFirstConjecture_minCrossing_alternating`,
  `KnotTheory.ZeckendorfTaitFox.taitFirstConjecture_minCrossing_of_componentCount_le_one`.
* `KnotTheory.ZeckendorfTaitFox.isPrimeDiagram_rightHandedTrefoilPDCode`,
  `KnotTheory.ZeckendorfTaitFox.trefoil_tait_witness`,
  `KnotTheory.ZeckendorfTaitFox.nonAltTrefoilPDCode`,
  `KnotTheory.ZeckendorfTaitFox.nonAltTrefoil_primeNonAlt_witness`,
  `KnotTheory.ZeckendorfTaitFox.trefoilConnectedSumNonAlt`,
  `KnotTheory.ZeckendorfTaitFox.trefoilConnectedSumNonAlt_witness`,
  `KnotTheory.ZeckendorfTaitFox.kink_nonReduced_witness`,
  `KnotTheory.ZeckendorfTaitFox.toroidalGridLink_nonPlanar_witness`.
-/

public section

namespace KnotTheory.ZeckendorfTaitFox

open TauCeti TauCeti.PDCode Equiv Equiv.Perm Finset

/-! ## Section 1: Kauffman–Murasugi Bound and Reduced Alternating Equality -/

/-- **Kauffman–Murasugi Bracket Span Bound**: any connected link diagram `D : PDCode n`
satisfies `D.kauffmanSpread ≤ 4 * n`, every oriented lift `E` obeys `E.jonesSpread ≤ 2 * n`,
and whenever `D` is planar, `4 ∣ D.kauffmanSpread`. -/
theorem kauffmanMurasugi_bracketSpan_le_fourCross {n : ℕ} (D : PDCode n)
    (hConn : Nat.card D.toPermutationTriple.MonodromyOrbit + D.crossinglessComponentCount ≤ 1) :
    D.kauffmanSpread ≤ 4 * n ∧
      (∀ E : OrientedPDCode n, E.toPDCode = D → E.jonesSpread ≤ 2 * n) ∧
      (D.IsPlanar → 4 ∣ D.kauffmanSpread) :=
  ⟨D.kauffmanSpread_le_four_mul_of_monodromyOrbit_add_le_one hConn,
    fun E hE ↦ by
      have h4 := D.kauffmanSpread_le_four_mul_of_monodromyOrbit_add_le_one hConn
      rw [← hE, E.kauffmanSpread_toPDCode] at h4; omega,
    fun hP ↦ four_dvd_kauffmanSpread_of_isPlanar hP⟩

/-- **Kauffman–Murasugi Jones Span Bound**: oriented counterpart `E.jonesSpread ≤ 2 * n`. -/
theorem jonesSpread_le_twoCross {n : ℕ} (E : OrientedPDCode n)
    (hConn : Nat.card E.toPDCode.toPermutationTriple.MonodromyOrbit +
      E.crossinglessComponentCount ≤ 1) :
    E.jonesSpread ≤ 2 * n :=
  (kauffmanMurasugi_bracketSpan_le_fourCross E.toPDCode hConn).2.1 E rfl

/-- **Reduced Alternating Exact Bracket Span**: every connected reduced planar alternating
diagram `D : PDCode n` with `D.crossinglessComponentCount = 0` attains
`D.kauffmanSpread = 4 * n`, oriented lifts attain `E.jonesSpread = 2 * n`, and `D` admits a
checkerboard coloring with constant slot-`0`/over-strand parity across crossings. -/
theorem reducedAlternating_bracketSpan_eq_fourCross {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (hRed : D.IsReduced) (hPlan : D.IsPlanar)
    (hc₀ : D.crossinglessComponentCount = 0)
    (hConn : Nat.card D.toPermutationTriple.MonodromyOrbit ≤ 1) :
    D.kauffmanSpread = 4 * n ∧
      (∀ E : OrientedPDCode n, E.toPDCode = D → E.jonesSpread = 2 * n) ∧
      ∃ col : D.Face → Bool, (∀ h, col (D.face (D.edgePair.val h)) = !col (D.face h)) ∧
        ∃ b : Bool, ∀ i : Fin n, (col (D.face (D.crossing i 0)) == D.overPair i) = b :=
  ⟨hAlt.kauffmanSpread_eq_four_mul hRed hPlan hc₀ hConn,
    fun E hE ↦ hAlt.jonesSpread_eq_two_mul hRed hPlan hc₀ hConn E hE,
    exists_checkerboardColoring_const_parity_of_isAlternating D hAlt hPlan hConn⟩

/-- **Reduced Alternating Exact Jones Span**: oriented counterpart `E.jonesSpread = 2 * n`. -/
theorem reducedAlternating_jonesSpread_eq_twoCross {n : ℕ} (E : OrientedPDCode n)
    (hAlt : E.toPDCode.IsAlternating) (hRed : E.toPDCode.IsReduced) (hPlan : E.toPDCode.IsPlanar)
    (hc₀ : E.crossinglessComponentCount = 0)
    (hConn : Nat.card E.toPDCode.toPermutationTriple.MonodromyOrbit ≤ 1) :
    E.jonesSpread = 2 * n :=
  (reducedAlternating_bracketSpan_eq_fourCross E.toPDCode hAlt hRed hPlan hc₀ hConn).2.1 E rfl

/-! ## Section 2: Prime Non-Alternating Strict Bracket Span Bound -/

section PrimeNonAlternatingBound

private theorem allALoopCount_add_allBLoopCount_le_aux {n : ℕ} {D : PDCode n}
    (hPrime : IsPrimeDiagram D) (hPlan : D.IsPlanar) (hNotAlt : ¬ D.IsAlternating) :
    D.allALoopCount + D.allBLoopCount ≤ n := by
  classical
  have hn : 0 < n := hPrime.crossing_pos
  have hConn := hPrime.monodromyOrbit_add_le_one
  have hc0 : D.crossinglessComponentCount = 0 := by
    have : 1 ≤ Nat.card D.toPermutationTriple.MonodromyOrbit := by
      have : Nonempty (Fin (4 * n)) := ⟨⟨0, by omega⟩⟩
      exact Nat.card_pos_iff.mpr ⟨⟨Quotient.mk _ ⟨0, by omega⟩⟩, inferInstance⟩
    omega
  obtain ⟨col, hcol⟩ := exists_checkerboardColoring D hPlan
  let fP := checkerboardFaceStep D hcol
  let b := orbitCount fP
  let E₁ := aTypeCrossings D col
  let E₂ := bTypeCrossings D col
  obtain ⟨hE1_ne, hE2_ne⟩ := aType_bType_nonempty_of_not_isAlternating hNotAlt hcol
  let c₁ := checkerboardSpanComponentCount D hcol E₁
  let c₂ := checkerboardSpanComponentCount D hcol E₂
  have hA_eq : D.allALoopCount = orbitCount (checkerboardMultiSwap D hcol E₁ * fP) := by
    rw [D.allALoopCount_def, stateLoopCount_eq_orbitCount_restrict D (P := fun h ↦ col (D.face h))
      hcol (checkerboard_crossingRotation hcol) hc0, statePerm_restrict_const_eq D hcol true]; rfl
  have hB_eq : D.allBLoopCount = orbitCount (checkerboardMultiSwap D hcol E₂ * fP) := by
    rw [D.allBLoopCount_def, stateLoopCount_eq_orbitCount_restrict D (P := fun h ↦ col (D.face h))
      hcol (checkerboard_crossingRotation hcol) hc0, statePerm_restrict_const_eq D hcol false]; rfl
  have hA_le := orbitCount_checkerboardMultiSwap_mul_le D hcol E₁
  have hB_le := orbitCount_checkerboardMultiSwap_mul_le D hcol E₂
  have hE_sum : #E₁ + #E₂ = n := card_aTypeCrossings_add_bTypeCrossings D col
  have hc1_lt : c₁ < b :=
    checkerboardSpanComponentCount_lt_of_isReduced hPrime.isReduced hcol hE1_ne
  have hc2_lt : c₂ < b :=
    checkerboardSpanComponentCount_lt_of_isReduced hPrime.isReduced hcol hE2_ne
  let FW := Quotient (Equiv.Perm.SameCycle.setoid fP)
  let Comp₁ := MulAction.orbitRel.Quotient (checkerboardSpanSubgroup D hcol E₁)
    (HalfPlus (fun h ↦ col (D.face h)))
  let Comp₂ := MulAction.orbitRel.Quotient (checkerboardSpanSubgroup D hcol E₂)
    (HalfPlus (fun h ↦ col (D.face h)))
  let q₁ : FW → Comp₁ := Quotient.lift (fun x ↦ Quotient.mk _ x) fun a b ⟨k, hk⟩ ↦ by
    symm; exact Quotient.sound
      ⟨⟨fP ^ k, zpow_mem (checkerboardFaceStep_mem_checkerboardSpanSubgroup D hcol E₁) k⟩, hk⟩
  let q₂ : FW → Comp₂ := Quotient.lift (fun x ↦ Quotient.mk _ x) fun a b ⟨k, hk⟩ ↦ by
    symm; exact Quotient.sound
      ⟨⟨fP ^ k, zpow_mem (checkerboardFaceStep_mem_checkerboardSpanSubgroup D hcol E₂) k⟩, hk⟩
  have hconn_bip : ∀ x y : Comp₁ ⊕ Comp₂,
      Relation.EqvGen (bipartiteSpanAdj q₁ q₂ Finset.univ) x y := by
    let M : Subgroup (Perm (HalfPlus (fun h ↦ col (D.face h)))) :=
      Subgroup.closure (insert fP (Set.range (checkerboardCrossingSwap D hcol)))
    have hM_bip : ∀ (x : HalfPlus (fun h ↦ col (D.face h))) m, m ∈ M →
        Relation.EqvGen (bipartiteSpanAdj q₁ q₂ Finset.univ)
          (.inl (Quotient.mk _ x)) (.inl (Quotient.mk _ (m x))) := by
      intro x m hm
      induction hm using Subgroup.closure_induction generalizing x with
      | mem g hg =>
        rcases hg with rfl | ⟨j, rfl⟩
        · have heq : (Quotient.mk _ (fP x) : Comp₁) = Quotient.mk _ x :=
            Quotient.sound ⟨⟨fP, checkerboardFaceStep_mem_checkerboardSpanSubgroup D hcol E₁⟩, rfl⟩
          rw [heq]; exact Relation.EqvGen.refl _
        · by_cases hj1 : j ∈ E₁
          · have heq : (Quotient.mk _ (checkerboardCrossingSwap D hcol j x) : Comp₁) =
                Quotient.mk _ x :=
              Quotient.sound ⟨⟨checkerboardCrossingSwap D hcol j,
                checkerboardCrossingSwap_mem_checkerboardSpanSubgroup D hcol hj1⟩, rfl⟩
            rw [heq]; exact Relation.EqvGen.refl _
          · have hj1' : col (D.face (D.crossing j 0)) ≠ D.overPair j := fun h ↦
              hj1 (by
                rw [show E₁ = aTypeCrossings D col from rfl, aTypeCrossings_def, Finset.mem_filter]
                exact ⟨Finset.mem_univ _, h⟩)
            have hj2 : j ∈ E₂ := by
              rw [show E₂ = bTypeCrossings D col from rfl, bTypeCrossings_def, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hj1'⟩
            let wx : FW := Quotient.mk _ x
            let wy : FW := Quotient.mk _ (checkerboardCrossingSwap D hcol j x)
            have he2 : q₂ wy = q₂ wx :=
              Quotient.sound ⟨⟨checkerboardCrossingSwap D hcol j,
                checkerboardCrossingSwap_mem_checkerboardSpanSubgroup D hcol hj2⟩, rfl⟩
            have h1 : Relation.EqvGen (bipartiteSpanAdj q₁ q₂ Finset.univ)
                (.inl (q₁ wx)) (.inr (q₂ wx)) :=
              Relation.EqvGen.rel _ _ ((bipartiteSpanAdj_def _ _ _ _ _).mpr
                ⟨wx, Finset.mem_univ wx, .inl ⟨rfl, rfl⟩⟩)
            have h2 : Relation.EqvGen (bipartiteSpanAdj q₁ q₂ Finset.univ)
                (.inr (q₂ wy)) (.inl (q₁ wy)) :=
              Relation.EqvGen.rel _ _ ((bipartiteSpanAdj_def _ _ _ _ _).mpr
                ⟨wy, Finset.mem_univ wy, .inr ⟨rfl, rfl⟩⟩)
            rw [he2] at h2; exact Relation.EqvGen.trans _ _ _ h1 h2
      | one => exact Relation.EqvGen.refl _
      | mul f g _ _ ihf ihg => exact Relation.EqvGen.trans _ _ _ (ihg x) (ihf (g x))
      | inv f _ ihf =>
        have hstep := ihf (f⁻¹ x)
        have happ : f (f⁻¹ x) = x := by simp
        rw [happ] at hstep; exact Relation.EqvGen.symm _ _ hstep
    have hM_trans : ∀ x y : HalfPlus (fun h ↦ col (D.face h)), ∃ m ∈ M, m x = y := by
      intro x y
      let φ : Fin (4 * n) → Quotient (MulAction.orbitRel M (HalfPlus (fun h ↦ col (D.face h)))) :=
        fun z ↦ Quotient.mk _ (toHalfPlus D hcol z)
      have h0 : ∀ z, φ (D.toPermutationTriple.σ0 z) = φ z := by
        intro z; rw [D.toPermutationTriple_σ0]
        by_cases hz : col (D.face z) = true
        · have hcr : col (D.face (D.crossingRotation z)) ≠ true := by
            rw [checkerboard_crossingRotation hcol, hz]; decide
          dsimp only [φ]
          rw [toHalfPlus_of_false D hcol hcr, toHalfPlus_of_true D hcol hz]
          have hfeq : fP ⟨D.edgePair.val (D.crossingRotation z), by simp [hcol, hcr]⟩ =
              checkerboardCrossingSwap D hcol (crossingOfHalfEdge D z) ⟨z, hz⟩ := by
            apply Subtype.ext
            rw [checkerboardCrossingSwap_apply]
            simp only [↓reduceIte, fP, checkerboardFaceStep_apply, D.edgePair.prop.apply_apply]
          have hm1 : fP⁻¹ * checkerboardCrossingSwap D hcol (crossingOfHalfEdge D z) ∈ M :=
            mul_mem (inv_mem (Subgroup.subset_closure (Set.mem_insert _ _)))
              (Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨_, rfl⟩))
          have hm2 : (fP⁻¹ * checkerboardCrossingSwap D hcol (crossingOfHalfEdge D z)) ⟨z, hz⟩ =
              ⟨D.edgePair.val (D.crossingRotation z), by simp [hcol, hcr]⟩ := by
            rw [Perm.mul_apply, ← hfeq]; simp
          exact Quotient.sound ⟨⟨_, hm1⟩, hm2⟩
        · have hcr : col (D.face (D.crossingRotation z)) = true := by
            rw [checkerboard_crossingRotation hcol]; cases hc : col (D.face z) <;> simp_all
          dsimp only [φ]
          rw [toHalfPlus_of_true D hcol hcr, toHalfPlus_of_false D hcol hz]
          have hfeq :
              fP ⟨D.edgePair.val z, by simp [hcol, hz]⟩ = ⟨D.crossingRotation z, hcr⟩ := by
            apply Subtype.ext
            simp [fP, checkerboardFaceStep_apply, D.edgePair.prop.apply_apply]
          exact Quotient.sound ⟨⟨fP, Subgroup.subset_closure (Set.mem_insert _ _)⟩, hfeq⟩
      have h1 : ∀ z, φ (D.toPermutationTriple.σ1 z) = φ z := fun z ↦ by
        rw [D.toPermutationTriple_σ1]; simp [φ, toHalfPlus_edgePair]
      have hsame_mono : (Quotient.mk _ y.1 : D.toPermutationTriple.MonodromyOrbit) =
          Quotient.mk _ x.1 := by
        have hle1 : Nat.card D.toPermutationTriple.MonodromyOrbit ≤ 1 := by omega
        rw [Nat.card_eq_fintype_card] at hle1
        exact Fintype.card_le_one_iff.mp hle1 _ _
      obtain ⟨⟨g, hg⟩, hgx⟩ := Quotient.exact hsame_mono
      have hφ := D.toPermutationTriple.apply_eq_of_mem_monodromyGroup h0 h1 hg x.1
      change φ (g x.1) = φ x.1 at hφ
      have hgy : g x.1 = y.1 := hgx
      have hφx : φ x.1 = Quotient.mk _ x :=
        congrArg (Quotient.mk _) (toHalfPlus_of_true D hcol x.2)
      have hφy : φ y.1 = Quotient.mk _ y :=
        congrArg (Quotient.mk _) (toHalfPlus_of_true D hcol y.2)
      rw [hgy, hφx, hφy] at hφ
      obtain ⟨⟨m, hm⟩, hmxy⟩ := Quotient.exact hφ
      exact ⟨m, hm, hmxy⟩
    intro u v
    have hto_inl (z : Comp₁ ⊕ Comp₂) : ∃ x : HalfPlus (fun h ↦ col (D.face h)),
        Relation.EqvGen (bipartiteSpanAdj q₁ q₂ Finset.univ) z (.inl (Quotient.mk _ x)) := by
      rcases z with c | d
      · refine Quotient.inductionOn c fun x ↦ ⟨x, Relation.EqvGen.refl _⟩
      · refine Quotient.inductionOn d fun x ↦ ⟨x,
          Relation.EqvGen.rel _ _ ((bipartiteSpanAdj_def _ _ _ _ _).mpr
            ⟨Quotient.mk _ x, Finset.mem_univ _, .inr ⟨rfl, rfl⟩⟩)⟩
    obtain ⟨x₁, hx₁⟩ := hto_inl u
    obtain ⟨x₂, hx₂⟩ := hto_inl v
    obtain ⟨m, hm, rfl⟩ := hM_trans x₁ x₂
    exact Relation.EqvGen.trans _ _ _ hx₁ (Relation.EqvGen.trans _ _ _ (hM_bip x₁ m hm) hx₂.symm)
  have hone_bip :
      Nat.card (Quotient (Relation.EqvGen.setoid (bipartiteSpanAdj q₁ q₂ Finset.univ))) = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨Quotient.mk _ (.inl (Quotient.mk _ (toHalfPlus D hcol (D.crossing ⟨0, hn⟩ 0)))),
      fun q ↦ Quotient.inductionOn q fun x ↦ Quotient.sound (hconn_bip _ _)⟩
  have hbip_le := card_quot_bipartiteSpanAdj_le q₁ q₂ Finset.univ
  rw [hone_bip, Finset.card_univ] at hbip_le
  have hFW : Fintype.card FW = b := by
    dsimp only [b, FW]; rw [← Nat.card_eq_fintype_card, ← orbitCount_def]
  have hc1_eq : Fintype.card Comp₁ = c₁ := by
    dsimp only [c₁, Comp₁]; rw [checkerboardSpanComponentCount_def, ← Nat.card_eq_fintype_card]
  have hc2_eq : Fintype.card Comp₂ = c₂ := by
    dsimp only [c₂, Comp₂]; rw [checkerboardSpanComponentCount_def, ← Nat.card_eq_fintype_card]
  rw [hFW, hc1_eq, hc2_eq] at hbip_le
  by_contra hgt; push Not at hgt
  have hA' : D.allALoopCount + b ≤ #E₁ + 2 * c₁ := by simpa [← hA_eq, b, c₁, fP] using hA_le
  have hB' : D.allBLoopCount + b ≤ #E₂ + 2 * c₂ := by simpa [← hB_eq, b, c₂, fP] using hB_le
  have hsum_eq : c₁ + c₂ = b + 1 := by omega
  obtain ⟨w₁, ⟨wv, hwv_ne, hwv_q⟩, ⟨wu, hwu_ne, hwu_q⟩⟩ :=
    exists_cutEdge_bipartiteSpanAdj q₁ q₂ hconn_bip
      (by rw [hc1_eq, hc2_eq, hFW]; exact hsum_eq)
      (by rw [hc1_eq]; omega) (by rw [hc2_eq]; omega)
  have hbridge := bipartiteSpanAdj_erase_bridge q₁ q₂ hconn_bip
    (by rw [hc1_eq, hc2_eq, hFW]; exact hsum_eq) w₁
  let S₀ := Finset.univ.erase w₁
  let R₀ := Relation.EqvGen (bipartiteSpanAdj q₁ q₂ S₀)
  let Fv : Finset FW := Finset.univ.filter fun w ↦ w ≠ w₁ ∧ R₀ (.inl (q₁ w)) (.inl (q₁ w₁))
  let Fu : Finset FW := Finset.univ.filter fun w ↦ w ≠ w₁ ∧ R₀ (.inl (q₁ w)) (.inr (q₂ w₁))
  have hpart (w : FW) (hw : w ≠ w₁) : w ∈ Fv ∨ w ∈ Fu := by
    have h' : Relation.EqvGen (bipartiteSpanAdj q₁ q₂ (insert w₁ S₀))
        (.inl (q₁ w)) (.inl (q₁ w₁)) := by
      simpa [S₀, Finset.insert_erase (Finset.mem_univ w₁)] using
        hconn_bip (.inl (q₁ w)) (.inl (q₁ w₁))
    rcases eqvGen_bipartiteSpanAdj_insert h' with h0 | (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, h0⟩)
    · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, h1⟩)
    · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, h1⟩)
  have hdisj : Disjoint Fv Fu := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    hbridge (Relation.EqvGen.trans _ _ _ (Finset.mem_filter.mp h1).2.2.symm
      (Finset.mem_filter.mp h2).2.2)
  have hw_step (x : HalfPlus (fun h ↦ col (D.face h))) :
      (crossingOfHalfEdge D x.1 ∈ E₁ →
        q₁ (Quotient.mk _ (checkerboardCrossingSwap D hcol (crossingOfHalfEdge D x.1) x)) =
          q₁ (Quotient.mk _ x)) ∧
      (crossingOfHalfEdge D x.1 ∈ E₂ →
        q₂ (Quotient.mk _ (checkerboardCrossingSwap D hcol (crossingOfHalfEdge D x.1) x)) =
          q₂ (Quotient.mk _ x)) := by
    constructor <;> intro hj
    · exact Quotient.sound ⟨⟨checkerboardCrossingSwap D hcol _,
        checkerboardCrossingSwap_mem_checkerboardSpanSubgroup D hcol hj⟩, rfl⟩
    · exact Quotient.sound ⟨⟨checkerboardCrossingSwap D hcol _,
        checkerboardCrossingSwap_mem_checkerboardSpanSubgroup D hcol hj⟩, rfl⟩
  have hτ_ne (x : HalfPlus (fun h ↦ col (D.face h))) :
      (Quotient.mk _ (checkerboardCrossingSwap D hcol (crossingOfHalfEdge D x.1) x) : FW) ≠
        Quotient.mk _ x := fun heq ↦
    checkerboardCrossingSwap_not_sameCycle_checkerboardFaceStep hPrime.isReduced hcol x
      (Quotient.exact heq)
  have hfind_on_w1 {U : Finset (Fin n)}
      {qU : FW → MulAction.orbitRel.Quotient (checkerboardSpanSubgroup D hcol U)
        (HalfPlus (fun h ↦ col (D.face h)))}
      (hqU : ∀ x : HalfPlus (fun h ↦ col (D.face h)), qU (Quotient.mk _ x) = Quotient.mk _ x)
      {w_alt : FW} (hw_ne : w_alt ≠ w₁) (hw_q : qU w_alt = qU w₁) :
      ∃ a : HalfPlus (fun h ↦ col (D.face h)),
        (Quotient.mk _ a : FW) = w₁ ∧ crossingOfHalfEdge D a.1 ∈ U := by
    by_contra hcon; push Not at hcon
    have hclosed : ∀ g ∈ checkerboardSpanSubgroup D hcol U,
        ∀ x : HalfPlus (fun h ↦ col (D.face h)),
          ((Quotient.mk _ x : FW) = w₁ ↔ (Quotient.mk _ (g x) : FW) = w₁) := by
      intro g hg
      rw [checkerboardSpanSubgroup_def] at hg
      induction hg using Subgroup.closure_induction with
      | mem g hg =>
        rcases hg with rfl | ⟨j, hj, rfl⟩
        · intro x
          have heq : (Quotient.mk _ (fP x) : FW) = Quotient.mk _ x := by
            symm; exact Quotient.sound ⟨1, rfl⟩
          rw [heq]
        · intro x; constructor
          · intro hx
            have hne_j : crossingOfHalfEdge D x.1 ≠ j := fun h ↦ hcon x hx (by rw [h]; exact hj)
            rw [checkerboardCrossingSwap_apply]; simp only [eq_false hne_j, ↓reduceIte]; exact hx
          · intro hy
            have hne_j :
                crossingOfHalfEdge D (checkerboardCrossingSwap D hcol j x).1 ≠ j :=
              fun h ↦ hcon (checkerboardCrossingSwap D hcol j x) hy (by rw [h]; exact hj)
            have hne_x : crossingOfHalfEdge D x.1 ≠ j := by
              rwa [crossingOfHalfEdge_checkerboardCrossingSwap] at hne_j
            rw [checkerboardCrossingSwap_apply] at hy
            simpa only [eq_false hne_x, ↓reduceIte] using hy
      | one => intro x; exact Iff.rfl
      | mul f g _ _ ihf ihg => intro x; exact (ihg x).trans (ihf (g x))
      | inv f _ ihf =>
        intro x; have happ := (ihf (f⁻¹ x)).symm
        rwa [show f (f⁻¹ x) = x from by simp] at happ
    obtain ⟨x_alt, hx_alt⟩ := Quotient.exists_rep w_alt
    obtain ⟨x_1, hx_1⟩ := Quotient.exists_rep w₁
    rw [← hx_alt, ← hx_1, hqU x_alt, hqU x_1] at hw_q
    obtain ⟨⟨g, hg⟩, hgx⟩ := Quotient.exact hw_q
    change g x_1 = x_alt at hgx
    have hiff := (hclosed g hg x_1).mp hx_1
    rw [hgx, hx_alt] at hiff; exact hw_ne hiff
  obtain ⟨a, ha_w, ha_E1⟩ := hfind_on_w1 (U := E₁) (qU := q₁) (fun _ ↦ rfl) hwv_ne hwv_q
  obtain ⟨b', hb_w, hb_E2⟩ := hfind_on_w1 (U := E₂) (qU := q₂) (fun _ ↦ rfl) hwu_ne hwu_q
  have hex_nat : ∃ m : ℕ, crossingOfHalfEdge D ((fP ^ m) a).1 ∈ E₂ := by
    obtain ⟨m, hm⟩ := sameCycle_exists_nat_pow fP (Quotient.exact (ha_w.trans hb_w.symm))
    exact ⟨m, hm ▸ hb_E2⟩
  let k_tr := Nat.find hex_nat
  have hk_ne0 : k_tr ≠ 0 := by
    intro h0
    have hE2 := Nat.find_spec hex_nat
    change crossingOfHalfEdge D ((fP ^ k_tr) a).1 ∈ E₂ at hE2
    dsimp only [E₂] at hE2
    rw [h0, pow_zero, Perm.one_apply, bTypeCrossings_def, Finset.mem_filter] at hE2
    dsimp only [E₁] at ha_E1
    rw [aTypeCrossings_def, Finset.mem_filter] at ha_E1
    exact hE2.2 ha_E1.2
  obtain ⟨r_tr, hr_tr⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne0
  let x₁ := (fP ^ r_tr) a
  have hx1_w : (Quotient.mk _ x₁ : FW) = w₁ := by
    rw [← ha_w]; symm; exact Quotient.sound ⟨(r_tr : ℤ), rfl⟩
  have hx1_E1 : crossingOfHalfEdge D x₁.1 ∈ E₁ := by
    have hnot : crossingOfHalfEdge D x₁.1 ∉ E₂ := Nat.find_min hex_nat (by omega)
    dsimp only [E₂] at hnot
    rw [bTypeCrossings_def, Finset.mem_filter, not_and] at hnot
    rw [show E₁ = aTypeCrossings D col from rfl, aTypeCrossings_def, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, not_not.mp (hnot (Finset.mem_univ _))⟩
  have hfx1_E2 : crossingOfHalfEdge D (fP x₁).1 ∈ E₂ := by
    have hspec := Nat.find_spec hex_nat
    change crossingOfHalfEdge D ((fP ^ k_tr) a).1 ∈ E₂ at hspec
    rwa [hr_tr, pow_succ', Perm.mul_apply] at hspec
  let fpO : Perm (HalfPlus (fun h ↦ col (D.face h))) :=
    restrictHalfPlus D.facePerm fun h ↦ by rw [D.face_facePerm]
  have hfpO_fw (z : HalfPlus (fun h ↦ col (D.face h))) :
      (Quotient.mk _ (fpO z) : FW) =
        Quotient.mk _ (checkerboardCrossingSwap D hcol (crossingOfHalfEdge D z.1) z) := by
    have hf_eq : fP (fpO z) = checkerboardCrossingSwap D hcol (crossingOfHalfEdge D z.1) z := by
      apply Subtype.ext; rw [checkerboardCrossingSwap_apply]
      simp only [↓reduceIte, fP, checkerboardFaceStep_apply, fpO, restrictHalfPlus_apply,
        D.facePerm_apply, D.edgePair.prop.apply_apply]
    rw [← hf_eq]; exact Quotient.sound ⟨1, rfl⟩
  have hfpO_inv_eq (z : HalfPlus (fun h ↦ col (D.face h))) :
      fpO⁻¹ z = checkerboardCrossingSwap D hcol (crossingOfHalfEdge D (fP z).1) (fP z) := by
    apply Subtype.ext; rw [checkerboardCrossingSwap_apply]; simp only [↓reduceIte]
    have hlhs : (fpO⁻¹ z).1 = D.facePerm⁻¹ z.1 := by
      refine Perm.eq_inv_iff_eq.mpr ?_
      have h1 : (fpO (fpO⁻¹ z)).1 = z.1 := congrArg Subtype.val (Equiv.apply_symm_apply fpO z)
      rwa [restrictHalfPlus_apply D.facePerm (fun h ↦ by rw [D.face_facePerm]) (fpO⁻¹ z)] at h1
    rw [hlhs, checkerboardFaceStep_apply]
    have hinv_fp : D.facePerm⁻¹ = D.crossingRotation⁻¹ * D.edgePair.val := by
      have hep : D.edgePair.val⁻¹ = D.edgePair.val :=
        Perm.ext fun w ↦ Perm.inv_eq_iff_eq.mpr (D.edgePair.prop.apply_apply w).symm
      rw [D.facePerm_def, mul_inv_rev, hep]
    have hinv_cr : D.crossingRotation⁻¹ (D.edgePair.val z.1) =
        D.crossingRotation (D.crossingRotation (D.crossingRotation (D.edgePair.val z.1))) :=
      Perm.inv_eq_iff_eq.mpr (crossingRotation_pow_four D (D.edgePair.val z.1)).symm
    rw [hinv_fp, Perm.mul_apply, hinv_cr]
  have hnext_Fv : (Quotient.mk _ (fpO x₁) : FW) ∈ Fv := by
    rw [hfpO_fw x₁]
    have hne := hτ_ne x₁; rw [hx1_w] at hne
    have hq1 := (hw_step x₁).1 hx1_E1; rw [hx1_w] at hq1
    rcases hpart _ hne with h | h
    · exact h
    · exfalso
      have hr0 := (Finset.mem_filter.mp h).2.2
      rw [hq1] at hr0; exact hbridge hr0
  have hprev_Fu : (Quotient.mk _ (fpO⁻¹ x₁) : FW) ∈ Fu := by
    rw [hfpO_inv_eq x₁]
    have hfw : (Quotient.mk _ (fP x₁) : FW) = w₁ := by
      rw [← hx1_w]; symm; exact Quotient.sound ⟨1, rfl⟩
    have hne := hτ_ne (fP x₁); rw [hfw] at hne
    have hq2 := (hw_step (fP x₁)).2 hfx1_E2; rw [hfw] at hq2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, ?_⟩
    rw [← hq2]
    exact Relation.EqvGen.rel _ _ ((bipartiteSpanAdj_def _ _ _ _ _).mpr
      ⟨_, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, .inl ⟨rfl, rfl⟩⟩)
  have hstep_Fv : ∀ z : HalfPlus (fun h ↦ col (D.face h)),
      (Quotient.mk _ z : FW) ∈ Fv →
        (Quotient.mk _ (fpO z) : FW) ∈ Fv ∨ (Quotient.mk _ (fpO z) : FW) = w₁ := by
    intro z hz
    by_cases hw1 : (Quotient.mk _ (fpO z) : FW) = w₁
    · exact .inr hw1
    · left; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1, ?_⟩
      have hz_ne : (Quotient.mk _ z : FW) ≠ w₁ := (Finset.mem_filter.mp hz).2.1
      have hz_R : R₀ (.inl (q₁ (Quotient.mk _ z))) (.inl (q₁ w₁)) :=
        (Finset.mem_filter.mp hz).2.2
      rw [hfpO_fw z]
      by_cases hj1 : crossingOfHalfEdge D z.1 ∈ E₁
      · rw [(hw_step z).1 hj1]; exact hz_R
      · have hj1' : col (D.face (D.crossing (crossingOfHalfEdge D z.1) 0)) ≠
            D.overPair (crossingOfHalfEdge D z.1) := fun h ↦
          hj1 (by rw [show E₁ = aTypeCrossings D col from rfl, aTypeCrossings_def,
            Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩)
        have hj2 : crossingOfHalfEdge D z.1 ∈ E₂ := by
          rw [show E₂ = bTypeCrossings D col from rfl, bTypeCrossings_def, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hj1'⟩
        have h1 :
            R₀ (.inl (q₁ (Quotient.mk _ (checkerboardCrossingSwap D hcol
                (crossingOfHalfEdge D z.1) z))))
              (.inr (q₂ (Quotient.mk _ (checkerboardCrossingSwap D hcol
                (crossingOfHalfEdge D z.1) z)))) :=
          Relation.EqvGen.rel _ _ ((bipartiteSpanAdj_def _ _ _ _ _).mpr
            ⟨_, Finset.mem_erase.mpr ⟨by rwa [← hfpO_fw z], Finset.mem_univ _⟩, .inl ⟨rfl, rfl⟩⟩)
        rw [(hw_step z).2 hj2] at h1
        have h2 : R₀ (.inr (q₂ (Quotient.mk _ z))) (.inl (q₁ (Quotient.mk _ z))) :=
          Relation.EqvGen.rel _ _ ((bipartiteSpanAdj_def _ _ _ _ _).mpr
            ⟨_, Finset.mem_erase.mpr ⟨hz_ne, Finset.mem_univ _⟩, .inr ⟨rfl, rfl⟩⟩)
        exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 hz_R)
  have hex_exit : ∃ k : ℕ, 1 ≤ k ∧ (Quotient.mk _ ((fpO ^ k) x₁) : FW) ∉ Fv := by
    refine ⟨orderOf fpO, orderOf_pos fpO, ?_⟩
    rw [pow_orderOf_eq_one, Perm.one_apply, hx1_w]
    intro hmem; exact (Finset.mem_filter.mp hmem).2.1 rfl
  let k_ex := Nat.find hex_exit
  have hk_ge2 : 2 ≤ k_ex := by
    by_contra hlt
    have h1 : k_ex = 1 := by have := (Nat.find_spec hex_exit).1; omega
    have hnFv := (Nat.find_spec hex_exit).2
    change (Quotient.mk _ ((fpO ^ k_ex) x₁) : FW) ∉ Fv at hnFv
    rw [h1, pow_one] at hnFv; exact hnFv hnext_Fv
  let x₂ := (fpO ^ k_ex) x₁
  have hx2_w : (Quotient.mk _ x₂ : FW) = w₁ := by
    let p := (fpO ^ (k_ex - 1)) x₁
    have hp_Fv : (Quotient.mk _ p : FW) ∈ Fv := by
      have hmin := Nat.find_min hex_exit (by omega : k_ex - 1 < k_ex)
      push Not at hmin; exact hmin (by omega)
    have hstep := hstep_Fv p hp_Fv
    have hfp_eq : fpO p = x₂ := by
      dsimp only [x₂, p]; rw [← Perm.mul_apply, ← pow_succ', show k_ex - 1 + 1 = k_ex by omega]
    rw [hfp_eq] at hstep
    rcases hstep with h | h
    · exact absurd h (Nat.find_spec hex_exit).2
    · exact h
  have hx2_ne_x1 : x₂.1 ≠ x₁.1 := by
    intro heq
    have hsub : x₂ = x₁ := Subtype.ext heq
    have hinv_eq : fpO⁻¹ x₂ = fpO⁻¹ x₁ := congrArg (⇑(fpO⁻¹)) hsub
    have hprev2 : (Quotient.mk _ (fpO⁻¹ x₂) : FW) ∈ Fv := by
      have hmin := Nat.find_min hex_exit (by omega : k_ex - 1 < k_ex)
      push Not at hmin
      have happ : fpO⁻¹ x₂ = (fpO ^ (k_ex - 1)) x₁ := by
        dsimp only [x₂]; rw [show k_ex = (k_ex - 1) + 1 by omega, pow_succ', Perm.mul_apply]; simp
      rw [happ]; exact hmin (by omega)
    rw [hinv_eq] at hprev2
    exact Finset.disjoint_left.mp hdisj hprev2 hprev_Fu
  let y₁ := D.edgePair.val x₁.1
  let y₂ := D.edgePair.val x₂.1
  let D' := D.reconnect x₁.1 y₂
  have hy12_ne : y₂ ≠ y₁ := fun h ↦ hx2_ne_x1 (D.edgePair.val.injective h)
  have hpi0_x : (D.crossingRotation * D.edgePair.val).SameCycle x₁.1 x₂.1 :=
    (sameCycle_checkerboardFaceStep_iff D hcol).mp (Quotient.exact (hx1_w.trans hx2_w.symm))
  have hfp_x : D.facePerm.SameCycle x₁.1 x₂.1 :=
    ⟨(k_ex : ℤ), (restrictHalfPlus_zpow D.facePerm (fun h ↦ by rw [D.face_facePerm]) k_ex x₁).symm⟩
  have hpi0_y : (D.crossingRotation * D.edgePair.val).SameCycle y₂ y₁ := by
    rw [D.sameCycle_crossingRotation_mul_edgePair_iff, show D.edgePair.val y₂ = x₂.1 from
      D.edgePair.prop.apply_apply x₂.1, show D.edgePair.val y₁ = x₁.1 from
      D.edgePair.prop.apply_apply x₁.1]
    exact (D.face_eq_face_iff.mpr hfp_x).symm
  have hD'_fc : D'.faceCount = n + 4 := by
    have hcr' : D'.crossingRotation = D.crossingRotation := by
      simp [D', PDCode.crossingRotation_def]
    have hep' : D'.edgePair.val = D.edgePair.val * Equiv.swap x₁.1 x₂.1 * Equiv.swap y₂ y₁ := by
      rw [D.reconnect_edgePair, TauCeti.PerfectMatching.reconnect_val_eq_mul_swap_mul_swap]
      simp [y₁, y₂, D.edgePair.prop.apply_apply]
    have hpi'_eq : D'.crossingRotation * D'.edgePair.val =
        ((D.crossingRotation * D.edgePair.val) * Equiv.swap x₁.1 x₂.1) * Equiv.swap y₂ y₁ := by
      rw [hcr', hep', mul_assoc, mul_assoc, mul_assoc]
    have hinv_col : ∀ z, col (D.face ((D.crossingRotation * D.edgePair.val) z)) = col (D.face z) :=
      fun z ↦ by rw [Perm.mul_apply, checkerboard_crossingRotation hcol, hcol, Bool.not_not]
    have hy2c : col (D.face y₂) = false := by
      have hx2 : col (D.face x₂.1) = true := x₂.2
      dsimp only [y₂]; rw [hcol, hx2]; rfl
    have hsc1 : ((D.crossingRotation * D.edgePair.val) * Equiv.swap x₁.1 x₂.1).SameCycle y₂ y₁ :=
      sameCycle_mul_swap_of_disjoint_pred (P := fun h ↦ col (D.face h)) hinv_col
        x₁.2 x₂.2 hy2c hpi0_y
    have horb1 : orbitCount ((D.crossingRotation * D.edgePair.val) * Equiv.swap x₁.1 x₂.1) =
        orbitCount (D.crossingRotation * D.edgePair.val) + 1 :=
      TauCeti.orbitCount_mul_swap_of_sameCycle hx2_ne_x1.symm hpi0_x
    have horb2 : orbitCount (((D.crossingRotation * D.edgePair.val) * Equiv.swap x₁.1 x₂.1) *
        Equiv.swap y₂ y₁) =
        orbitCount ((D.crossingRotation * D.edgePair.val) * Equiv.swap x₁.1 x₂.1) + 1 :=
      TauCeti.orbitCount_mul_swap_of_sameCycle hy12_ne hsc1
    have hD_fc : D.faceCount = n + 2 := by
      have h1 : Nat.card D.toPermutationTriple.MonodromyOrbit = 1 := by
        have : 1 ≤ Nat.card D.toPermutationTriple.MonodromyOrbit := by
          have : Nonempty (Fin (4 * n)) := ⟨⟨0, by omega⟩⟩
          exact Nat.card_pos_iff.mpr ⟨⟨Quotient.mk _ ⟨0, by omega⟩⟩, inferInstance⟩
        omega
      rw [(D.isPlanar_iff_faceCount_eq).mp hPlan, h1, mul_one]
    rw [D'.faceCount_eq_orbitCount_crossingRotation_mul_edgePair, hpi'_eq, horb2, horb1,
      ← D.faceCount_eq_orbitCount_crossingRotation_mul_edgePair, hD_fc]
  have hmono_ge2 : 2 ≤ Nat.card D'.toPermutationTriple.MonodromyOrbit := by
    have hle := D'.faceCount_le; omega
  let o₀ : D'.toPermutationTriple.MonodromyOrbit := Quotient.mk _ x₁.1
  let A : Finset (Fin n) := Finset.univ.filter fun i ↦
    (Quotient.mk _ (D'.crossing i 0) : D'.toPermutationTriple.MonodromyOrbit) = o₀
  have hA_char (h : Fin (4 * n)) :
      (Quotient.mk _ h : D'.toPermutationTriple.MonodromyOrbit) = o₀ ↔
        crossingOfHalfEdge D h ∈ A := by
    have hsame : (Quotient.mk _ (D'.crossing (crossingOfHalfEdge D h) 0) :
        D'.toPermutationTriple.MonodromyOrbit) = Quotient.mk _ h := by
      obtain ⟨y, rfl⟩ := D'.halfEdge.surjective h
      obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
      have hcr : crossingOfHalfEdge D (D'.halfEdge (crossingSlotEquiv n (i, s))) = i := by
        have heq : D'.halfEdge = D.halfEdge := D.reconnect_halfEdge x₁.1 y₂
        rw [heq, ← D.crossing_apply, crossingOfHalfEdge_crossing]
      rw [hcr, ← D'.crossing_apply]
      symm; exact Quotient.sound ⟨⟨D'.crossingRotation ^ s.1,
        pow_mem D'.crossingRotation_mem_monodromyGroup s.1⟩,
        crossingRotation_pow_crossing_zero D' i s⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hsame]
  have hA_ne : A.Nonempty := ⟨crossingOfHalfEdge D x₁.1, (hA_char x₁.1).mp rfl⟩
  have hAc_ne : (Finset.univ \ A).Nonempty := by
    obtain ⟨o₁, ho₁⟩ : ∃ o₁ : D'.toPermutationTriple.MonodromyOrbit, o₁ ≠ o₀ := by
      by_contra hcon; push Not at hcon
      have hle1 : Nat.card D'.toPermutationTriple.MonodromyOrbit ≤ 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff]
        intro a b; exact (hcon a).trans (hcon b).symm
      omega
    obtain ⟨z, hz⟩ := Quotient.exists_rep o₁
    refine ⟨crossingOfHalfEdge D z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩⟩
    exact ho₁ (hz.symm.trans ((hA_char z).mpr hmem))
  have hcut_le : crossingCutSize D A ≤ 2 := by
    let cutSet := Finset.univ.filter fun h : Fin (4 * n) ↦
      crossingOfHalfEdge D h ∈ A ∧ crossingOfHalfEdge D (D.edgePair.val h) ∉ A
    have hsub : cutSet ⊆ {x₁.1, y₁, x₂.1, y₂} := by
      intro h hh
      obtain ⟨hA, hnotA⟩ := (Finset.mem_filter.mp hh).2
      have ho_h : (Quotient.mk _ h : D'.toPermutationTriple.MonodromyOrbit) = o₀ :=
        (hA_char h).mpr hA
      have ho_ep' : (Quotient.mk _ (D'.edgePair.val h) :
          D'.toPermutationTriple.MonodromyOrbit) = o₀ := by
        rw [← D'.toPermutationTriple_σ1, D'.toPermutationTriple.mk_σ1_apply, ho_h]
      have hne_ep : D'.edgePair.val h ≠ D.edgePair.val h := fun heq ↦
        hnotA ((hA_char (D.edgePair.val h)).mp (heq ▸ ho_ep'))
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hne_ep (by
        rw [D.reconnect_edgePair]
        exact TauCeti.PerfectMatching.reconnect_val_of_ne hnot.1 hnot.2.2.2 hnot.2.1
          (by rw [show D.edgePair.val y₂ = x₂.1 from D.edgePair.prop.apply_apply x₂.1]
              exact hnot.2.2.1))
    have hpair_le (u : Fin (4 * n)) : #(cutSet ∩ {u, D.edgePair.val u}) ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      rcases Finset.mem_inter.mp ha with ⟨ha1, ha2⟩
      rcases Finset.mem_inter.mp hb with ⟨hb1, hb2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha2 hb2
      have ha' := (Finset.mem_filter.mp ha1).2; have hb' := (Finset.mem_filter.mp hb1).2
      rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl <;>
        first | rfl | exact absurd hb'.1 ha'.2 | exact absurd ha'.1 hb'.2
    have hcov : cutSet ⊆ (cutSet ∩ {x₁.1, y₁}) ∪ (cutSet ∩ {x₂.1, y₂}) := by
      intro h hh; have h4 := hsub hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at h4
      rcases h4 with rfl | rfl | rfl | rfl <;>
        simp [Finset.mem_union, Finset.mem_inter, hh]
    have hle2 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have hp1 := hpair_le x₁.1
    have hp2 := hpair_le x₂.1
    dsimp only [y₁, y₂] at hle2
    rw [crossingCutSize_def]
    change #cutSet ≤ 2
    omega
  have hge4 := hPrime.four_le_crossingCutSize hA_ne hAc_ne
  omega

end PrimeNonAlternatingBound

/-- **Prime Non-Alternating Loop Bound**: every connected planar prime non-alternating diagram
`D : PDCode n` satisfies `D.allALoopCount + D.allBLoopCount ≤ n`. -/
theorem allALoopCount_add_allBLoopCount_le_of_isPrime_not_isAlternating {n : ℕ} {D : PDCode n}
    (hPrime : IsPrimeDiagram D) (hPlan : D.IsPlanar) (hNotAlt : ¬ D.IsAlternating) :
    D.allALoopCount + D.allBLoopCount ≤ n :=
  allALoopCount_add_allBLoopCount_le_aux hPrime hPlan hNotAlt

/-- **Kauffman–Murasugi–Thistlethwaite Strict Prime Non-Alternating Bracket Bound**:
every connected planar prime non-alternating diagram `D : PDCode n` satisfies
`D.kauffmanSpread ≤ 4 * (n - 1)`. -/
theorem kauffmanSpread_le_four_mul_pred_of_isPrime_not_isAlternating {n : ℕ} {D : PDCode n}
    (hPrime : IsPrimeDiagram D) (hPlan : D.IsPlanar) (hNotAlt : ¬ D.IsAlternating) :
    D.kauffmanSpread ≤ 4 * (n - 1) := by
  have hn : 0 < n := hPrime.crossing_pos
  have hcpos : 0 < D.componentCount := D.componentCount_pos hn.ne'
  have h1 := D.one_le_stateLoopCount_of_componentCount_pos hcpos (fun _ ↦ true)
  have h2 := D.one_le_stateLoopCount_of_componentCount_pos hcpos (fun _ ↦ false)
  rw [← D.allALoopCount_def] at h1; rw [← D.allBLoopCount_def] at h2
  have hsum := allALoopCount_add_allBLoopCount_le_of_isPrime_not_isAlternating hPrime hPlan hNotAlt
  have hle := D.kauffmanSpread_le_of_componentCount_pos hcpos
  omega

/-- **Strict Prime Non-Alternating Jones Span Bound**: oriented counterpart
`E.jonesSpread ≤ 2 * (n - 1)`. -/
theorem jonesSpread_le_two_mul_pred_of_isPrime_not_isAlternating {n : ℕ} {E : OrientedPDCode n}
    (hPrime : IsPrimeDiagram E.toPDCode) (hPlan : E.toPDCode.IsPlanar)
    (hNotAlt : ¬ E.toPDCode.IsAlternating) :
    E.jonesSpread ≤ 2 * (n - 1) := by
  have h4 := kauffmanSpread_le_four_mul_pred_of_isPrime_not_isAlternating hPrime hPlan hNotAlt
  rw [E.kauffmanSpread_toPDCode] at h4; omega

/-! ## Section 3: First Tait Crossing-Number Theorem and Witnesses -/

/-- **First Tait Crossing-Number Theorem (Kauffman–Murasugi–Thistlethwaite)**:
let `D : PDCode n` be a connected reduced planar alternating diagram with
`D.crossinglessComponentCount = 0` and let `D' : PDCode m` be Reidemeister-equivalent to `D` with
`Nat.card D'.toPermutationTriple.MonodromyOrbit + D'.crossinglessComponentCount ≤ 1`. Then:
1. `n ≤ m` (alternating diagrams minimize crossing number), and
2. if `D'` is planar, prime, and non-alternating, then `n < m` strictly. -/
theorem taitFirstConjecture_minCrossing_alternating {n m : ℕ} {D : PDCode n} {D' : PDCode m}
    (hAlt : D.IsAlternating) (hRed : D.IsReduced) (hPlan : D.IsPlanar)
    (hc₀ : D.crossinglessComponentCount = 0)
    (hConn : Nat.card D.toPermutationTriple.MonodromyOrbit ≤ 1)
    (hEq : D.ReidemeisterEquiv D')
    (hConn' : Nat.card D'.toPermutationTriple.MonodromyOrbit + D'.crossinglessComponentCount ≤ 1) :
    n ≤ m ∧ (IsPrimeDiagram D' → D'.IsPlanar → ¬ D'.IsAlternating → n < m) := by
  refine ⟨hAlt.le_crossing_of_reidemeisterEquiv_of_monodromyOrbit_add_le_one hRed hPlan hc₀ hConn
    hEq hConn', fun hPrime' hPlan' hNotAlt' ↦ ?_⟩
  have hm := hPrime'.crossing_pos
  have heq := (reducedAlternating_bracketSpan_eq_fourCross D hAlt hRed hPlan hc₀ hConn).1
  have hsp : D.kauffmanSpread = D'.kauffmanSpread := hEq.kauffmanSpread_eq
  have hbd := kauffmanSpread_le_four_mul_pred_of_isPrime_not_isAlternating hPrime' hPlan' hNotAlt'
  omega

/-- Single-component form of the **First Tait Crossing-Number Theorem** (`D.componentCount ≤ 1`). -/
theorem taitFirstConjecture_minCrossing_of_componentCount_le_one {n m : ℕ} {D : PDCode n}
    {D' : PDCode m} (hAlt : D.IsAlternating) (hRed : D.IsReduced) (hPlan : D.IsPlanar)
    (hc₀ : D.crossinglessComponentCount = 0) (hc : D.componentCount ≤ 1)
    (hEq : D.ReidemeisterEquiv D') :
    n ≤ m ∧ (IsPrimeDiagram D' → D'.IsPlanar → ¬ D'.IsAlternating → n < m) := by
  have hConn : Nat.card D.toPermutationTriple.MonodromyOrbit ≤ 1 :=
    (D.card_monodromyOrbit_le_crossingComponentCount).trans (by
      rw [D.componentCount_eq] at hc; omega)
  have hc' : D'.componentCount ≤ 1 := hEq.componentCount_eq ▸ hc
  have hConn' : Nat.card D'.toPermutationTriple.MonodromyOrbit +
      D'.crossinglessComponentCount ≤ 1 := by
    have := D'.card_monodromyOrbit_le_crossingComponentCount
    rw [D'.componentCount_eq] at hc'; omega
  exact taitFirstConjecture_minCrossing_alternating hAlt hRed hPlan hc₀ hConn hEq hConn'

private theorem card_monodromyOrbit_rightHandedTrefoilPDCode :
    Nat.card rightHandedTrefoilPDCode.toPDCode.toPermutationTriple.MonodromyOrbit = 1 := by
  have hpt := (TauCeti.PermutationTriple.isConnected_iff.mp isConnected_rightHandedTrefoilPDCode).2
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨Quotient.mk _ 0, fun q ↦ Quotient.inductionOn q fun x ↦ ?_⟩
  obtain ⟨g, hg⟩ := hpt.exists_smul_eq (0 : Fin (4 * 3)) x; exact Quotient.sound ⟨g, hg⟩

private theorem trefoil_edgePair_crossing (i₁ i₂ : Fin 3) (s₁ s₂ : Fin 4)
    (harc : rightHandedTrefoilArcPair.val (i₁, s₁) = (i₂, s₂)) :
    rightHandedTrefoilPDCode.toPDCode.edgePair.val
        (rightHandedTrefoilPDCode.toPDCode.crossing i₁ s₁) =
      rightHandedTrefoilPDCode.toPDCode.crossing i₂ s₂ := by
  rw [PDCode.crossing_apply, PDCode.crossing_apply, rightHandedTrefoilPDCode_halfEdge,
    Perm.one_apply, Perm.one_apply, rightHandedTrefoilPDCode_edgePair_apply, harc]

/-- The standard `3`-crossing right-handed trefoil diagram `rightHandedTrefoilPDCode.toPDCode`
is a prime diagram. -/
theorem isPrimeDiagram_rightHandedTrefoilPDCode :
    IsPrimeDiagram rightHandedTrefoilPDCode.toPDCode := by
  let T := rightHandedTrefoilPDCode.toPDCode
  have hconn :
      Nat.card T.toPermutationTriple.MonodromyOrbit + T.crossinglessComponentCount ≤ 1 := by
    rw [show T.crossinglessComponentCount = 0 from
        rightHandedTrefoilPDCode_crossinglessComponentCount,
      card_monodromyOrbit_rightHandedTrefoilPDCode]
  refine isPrimeDiagram_iff.mpr ⟨by decide, hconn, isReduced_rightHandedTrefoilPDCode,
      fun S hS hSc ↦ ?_⟩
  have hcard1 (i : Fin 3) : 4 ≤ crossingCutSize T {i} := by
    have hne (s : Fin 4) : crossingOfHalfEdge T (T.edgePair.val (T.crossing i s)) ≠ i := by
      rw [trefoil_edgePair_crossing i _ s _ rfl, crossingOfHalfEdge_crossing]
      fin_cases i <;> fin_cases s <;> simp [rightHandedTrefoilArcPair_pairs]
    rw [crossingCutSize_def]
    calc 4 = #(Finset.univ.image (T.crossing i)) := by
          rw [Finset.card_image_of_injective _ fun a b hab ↦ (T.crossing_eq_crossing_iff.mp hab).2,
            Finset.card_fin]
      _ ≤ _ := Finset.card_le_card fun h hh ↦ by
          obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hh
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_singleton.mpr (crossingOfHalfEdge_crossing T i s),
            Finset.notMem_singleton.mpr (hne s)⟩
  have hs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 3)) S
  rw [Finset.univ_inter, Finset.card_fin] at hs
  have hp1 := hS.card_pos; have hp2 := hSc.card_pos
  rcases (by omega : #S = 1 ∨ #(Finset.univ \ S) = 1) with h1 | h2
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1; exact hcard1 i
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h2; rw [← crossingCutSize_compl, hi]; exact hcard1 i

/-- Joint witness for the trefoil: `rightHandedTrefoilPDCode` satisfies all hypotheses of
`taitFirstConjecture_minCrossing_alternating` and attains `kauffmanSpread = 12`,
`jonesSpread = 6`. -/
theorem trefoil_tait_witness :
    IsPrimeDiagram rightHandedTrefoilPDCode.toPDCode ∧
      rightHandedTrefoilPDCode.toPDCode.IsPlanar ∧
      rightHandedTrefoilPDCode.toPDCode.IsAlternating ∧
      rightHandedTrefoilPDCode.toPDCode.kauffmanSpread = 12 ∧
      rightHandedTrefoilPDCode.jonesSpread = 6 ∧
      ∀ {m : ℕ} {D' : PDCode m}, rightHandedTrefoilPDCode.toPDCode.ReidemeisterEquiv D' →
        Nat.card D'.toPermutationTriple.MonodromyOrbit + D'.crossinglessComponentCount ≤ 1 →
        3 ≤ m ∧ (IsPrimeDiagram D' → D'.IsPlanar → ¬ D'.IsAlternating → 3 < m) := by
  have hc0 : rightHandedTrefoilPDCode.toPDCode.crossinglessComponentCount = 0 :=
    rightHandedTrefoilPDCode_crossinglessComponentCount
  have hconn : Nat.card rightHandedTrefoilPDCode.toPDCode.toPermutationTriple.MonodromyOrbit ≤ 1 :=
    card_monodromyOrbit_rightHandedTrefoilPDCode.le
  refine ⟨isPrimeDiagram_rightHandedTrefoilPDCode, isPlanar_rightHandedTrefoilPDCode,
    isAlternating_rightHandedTrefoilPDCode, kauffmanSpread_rightHandedTrefoilPDCode,
    OrientedPDCode.jonesSpread_rightHandedTrefoilPDCode, fun hEq hC' ↦
    taitFirstConjecture_minCrossing_alternating isAlternating_rightHandedTrefoilPDCode
      isReduced_rightHandedTrefoilPDCode isPlanar_rightHandedTrefoilPDCode hc0 hconn hEq hC'⟩

/-- A `3`-crossing prime non-alternating planar diagram obtained by flipping the over/under
assignment at crossing `0` of the right-handed trefoil. -/
def nonAltTrefoilPDCode : PDCode 3 :=
  { rightHandedTrefoilPDCode.toPDCode with overPair := fun i ↦ decide (i = 0) }

/-- Definitional equation for `nonAltTrefoilPDCode`. -/
theorem nonAltTrefoilPDCode_def : nonAltTrefoilPDCode =
    { rightHandedTrefoilPDCode.toPDCode with overPair := fun i ↦ decide (i = 0) } := by rfl

/-- Joint witness for `nonAltTrefoilPDCode`: prime, planar, non-alternating with `n = 3`,
strictly obeying `allALoopCount + allBLoopCount ≤ 3` and `kauffmanSpread ≤ 8`. -/
theorem nonAltTrefoil_primeNonAlt_witness :
    IsPrimeDiagram nonAltTrefoilPDCode ∧ nonAltTrefoilPDCode.IsPlanar ∧
      ¬ nonAltTrefoilPDCode.IsAlternating ∧
      nonAltTrefoilPDCode.allALoopCount + nonAltTrefoilPDCode.allBLoopCount ≤ 3 ∧
      nonAltTrefoilPDCode.kauffmanSpread ≤ 8 := by
  have heq := isPlanar_and_isPrimeDiagram_of_fields_eq
    (D₁ := nonAltTrefoilPDCode) (D₂ := rightHandedTrefoilPDCode.toPDCode) rfl rfl rfl
  have hPrime : IsPrimeDiagram nonAltTrefoilPDCode :=
    heq.2.mpr isPrimeDiagram_rightHandedTrefoilPDCode
  have hPlan : nonAltTrefoilPDCode.IsPlanar := heq.1.mpr isPlanar_rightHandedTrefoilPDCode
  have hNotAlt : ¬ nonAltTrefoilPDCode.IsAlternating := by
    intro hAlt
    have hrel := nonAltTrefoilPDCode.isAlternating_iff.mp hAlt (nonAltTrefoilPDCode.crossing 0 2)
    have h02 : nonAltTrefoilPDCode.halfEdgeIsOver (nonAltTrefoilPDCode.crossing 0 2) = false := by
      rw [PDCode.halfEdgeIsOver_crossing, PDCode.isOver_def]; decide
    have h11 : nonAltTrefoilPDCode.halfEdgeIsOver (nonAltTrefoilPDCode.crossing 1 1) = false := by
      rw [PDCode.halfEdgeIsOver_crossing, PDCode.isOver_def]; decide
    have hep : nonAltTrefoilPDCode.edgePair.val (nonAltTrefoilPDCode.crossing 0 2) =
        nonAltTrefoilPDCode.crossing 1 1 := by
      simpa [nonAltTrefoilPDCode_def, PDCode.crossing_apply] using
        trefoil_edgePair_crossing 0 1 2 1 rightHandedTrefoilArcPair_pairs.1
    rw [hep, h11, h02] at hrel; cases hrel
  exact ⟨hPrime, hPlan, hNotAlt,
    allALoopCount_add_allBLoopCount_le_of_isPrime_not_isAlternating hPrime hPlan hNotAlt,
    kauffmanSpread_le_four_mul_pred_of_isPrime_not_isAlternating hPrime hPlan hNotAlt⟩

/-- A `6`-crossing non-prime planar adequate non-alternating connected sum of the right-handed
trefoil and its mirror, demonstrating sharpness of the primality hypothesis in
`kauffmanSpread_le_four_mul_pred_of_isPrime_not_isAlternating`. -/
def trefoilConnectedSumNonAlt : PDCode 6 :=
  mirrorConnectedSum rightHandedTrefoilPDCode.toPDCode 0

/-- Definitional equation for `trefoilConnectedSumNonAlt`. -/
theorem trefoilConnectedSumNonAlt_def : trefoilConnectedSumNonAlt =
    mirrorConnectedSum rightHandedTrefoilPDCode.toPDCode 0 := by rfl

private theorem trefoilConnectedSum_mono :
    Nat.card trefoilConnectedSumNonAlt.toPermutationTriple.MonodromyOrbit = 1 := by
  let T := rightHandedTrefoilPDCode.toPDCode
  let U := mirrorDisjointUnion T
  let p := U.crossing (Fin.castAdd 3 0) 0
  let q := U.crossing (Fin.natAdd 3 0) 0
  let p' := U.edgePair.val p
  let q' := U.edgePair.val q
  let Dcs := mirrorConnectedSum T 0
  change Nat.card Dcs.toPermutationTriple.MonodromyOrbit = 1
  have hp_inl : p = PDCode.disjointUnionHalfEdgeEquiv 3 3 (.inl (T.crossing 0 0)) := by
    dsimp only [p, U]; rw [mirrorDisjointUnion_def]
    exact PDCode.crossing_disjointUnion_castAdd T T.mirror 0 0
  have hq_inr : q = PDCode.disjointUnionHalfEdgeEquiv 3 3 (.inr (T.crossing 0 0)) := by
    dsimp only [q, U]
    rw [mirrorDisjointUnion_def, PDCode.crossing_disjointUnion_natAdd, T.crossing_mirror]
  have hp'_inl : p' = PDCode.disjointUnionHalfEdgeEquiv 3 3
      (.inl (T.edgePair.val (T.crossing 0 0))) :=
    edgePair_crossing_castAdd_mirrorDisjointUnion T 0 0
  have hq'_inr : q' = PDCode.disjointUnionHalfEdgeEquiv 3 3
      (.inr (T.edgePair.val (T.crossing 0 0))) :=
    edgePair_crossing_natAdd_mirrorDisjointUnion T 0 0
  have hq'_val : q' = Dcs.crossing (Fin.natAdd 3 2) 3 := by
    have h00_23 := trefoil_edgePair_crossing 0 2 0 3 (by simp)
    dsimp only [Dcs]; rw [hq'_inr, h00_23, ← mirrorConnectedSum_crossing_natAdd T 0 2 3]
  rw [Nat.card_eq_one_iff_exists]
  let q₀ : Dcs.toPermutationTriple.MonodromyOrbit := Quotient.mk _ p
  have hrot_cross (c : Fin (3 + 3)) (s : Fin 4) :
      (Quotient.mk _ (Dcs.crossing c s) : Dcs.toPermutationTriple.MonodromyOrbit) =
        Quotient.mk _ (Dcs.crossing c 0) :=
    Quotient.sound ⟨⟨Dcs.crossingRotation ^ s.1,
      pow_mem Dcs.crossingRotation_mem_monodromyGroup s.1⟩,
      crossingRotation_pow_crossing_zero Dcs c s⟩
  have hedge_mk (h : Fin (4 * 6)) :
      (Quotient.mk _ (Dcs.edgePair.val h) : Dcs.toPermutationTriple.MonodromyOrbit) =
        Quotient.mk _ h := by
    rw [← Dcs.toPermutationTriple_σ1]; exact Dcs.toPermutationTriple.mk_σ1_apply h
  have hep_pres {h : Fin (4 * 6)} (hp0 : h ≠ p) (hp0' : h ≠ p') (hq0 : h ≠ q)
      (hq0' : h ≠ q') : Dcs.edgePair.val h = U.edgePair.val h := by
    dsimp only [Dcs, U, p, q']; rw [mirrorConnectedSum_def, PDCode.reconnect_edgePair]
    exact TauCeti.PerfectMatching.reconnect_val_of_ne hp0 hq0' hp0'
      (by rw [(mirrorDisjointUnion T).edgePair.prop.apply_apply q]; exact hq0)
  have hT00_ne (i : Fin 3) (s : Fin 4) (hns : (i, s) ≠ (0, 0))
      (hnp' : rightHandedTrefoilArcPair.val (i, s) ≠ (0, 0)) :
      T.crossing i s ≠ T.crossing 0 0 ∧ T.crossing i s ≠ T.edgePair.val (T.crossing 0 0) := by
    refine ⟨fun heq ↦ hns (by
      have := T.crossing_eq_crossing_iff.mp heq; exact Prod.ext this.1 this.2), fun heq ↦ ?_⟩
    apply hnp'
    have h1 : T.edgePair.val (T.crossing i s) = T.crossing 0 0 := by
      rw [heq, T.edgePair.prop.apply_apply]
    rw [PDCode.crossing_apply, PDCode.crossing_apply,
      show T.halfEdge = 1 from rightHandedTrefoilPDCode_halfEdge, Perm.one_apply,
      show T.edgePair = rightHandedTrefoilPDCode.edgePair from rfl,
      rightHandedTrefoilPDCode_edgePair_apply] at h1
    exact (PDCode.crossingSlotEquiv 3).injective h1
  have hArc (side : Bool) (i₁ i₂ : Fin 3) (s₁ s₂ : Fin 4)
      (harc : rightHandedTrefoilArcPair.val (i₁, s₁) = (i₂, s₂))
      (hns : (i₁, s₁) ≠ (0, 0)) (hnp' : rightHandedTrefoilArcPair.val (i₁, s₁) ≠ (0, 0)) :
      (Quotient.mk _ (Dcs.crossing (if side then Fin.castAdd 3 i₂ else Fin.natAdd 3 i₂) 0) :
        Dcs.toPermutationTriple.MonodromyOrbit) =
        Quotient.mk _ (Dcs.crossing (if side then Fin.castAdd 3 i₁ else Fin.natAdd 3 i₁) 0) := by
    have hne := hT00_ne i₁ s₁ hns hnp'; let e := PDCode.disjointUnionHalfEdgeEquiv 3 3
    cases side
    · have hU_ep : U.edgePair.val (Dcs.crossing (Fin.natAdd 3 i₁) s₁) =
          Dcs.crossing (Fin.natAdd 3 i₂) s₂ := by
        dsimp only [U, Dcs]; rw [mirrorConnectedSum_crossing_eq,
          edgePair_crossing_natAdd_mirrorDisjointUnion,
          trefoil_edgePair_crossing i₁ i₂ s₁ s₂ harc, ← mirrorConnectedSum_crossing_natAdd T 0]
      have hD_ep : Dcs.edgePair.val (Dcs.crossing (Fin.natAdd 3 i₁) s₁) =
          U.edgePair.val (Dcs.crossing (Fin.natAdd 3 i₁) s₁) := by
        refine hep_pres ?_ ?_ ?_ ?_ <;> dsimp only [Dcs] <;> rw [mirrorConnectedSum_crossing_natAdd]
        · rw [hp_inl]; intro h; cases e.injective h
        · rw [hp'_inl]; intro h; cases e.injective h
        · rw [hq_inr]; exact fun h ↦ hne.1 (Sum.inr.inj (e.injective h))
        · rw [hq'_inr]; exact fun h ↦ hne.2 (Sum.inr.inj (e.injective h))
      simpa only [Bool.false_eq_true, ↓reduceIte] using (hrot_cross (Fin.natAdd 3 i₂) s₂).symm.trans
        (by rw [← hU_ep, ← hD_ep, hedge_mk, hrot_cross (Fin.natAdd 3 i₁) s₁])
    · have hU_ep : U.edgePair.val (Dcs.crossing (Fin.castAdd 3 i₁) s₁) =
          Dcs.crossing (Fin.castAdd 3 i₂) s₂ := by
        dsimp only [U, Dcs]; rw [mirrorConnectedSum_crossing_eq,
          edgePair_crossing_castAdd_mirrorDisjointUnion,
          trefoil_edgePair_crossing i₁ i₂ s₁ s₂ harc, ← mirrorConnectedSum_crossing_castAdd T 0]
      have hD_ep : Dcs.edgePair.val (Dcs.crossing (Fin.castAdd 3 i₁) s₁) =
          U.edgePair.val (Dcs.crossing (Fin.castAdd 3 i₁) s₁) := by
        refine hep_pres ?_ ?_ ?_ ?_ <;> dsimp only [Dcs] <;>
          rw [mirrorConnectedSum_crossing_castAdd]
        · rw [hp_inl]; exact fun h ↦ hne.1 (Sum.inl.inj (e.injective h))
        · rw [hp'_inl]; exact fun h ↦ hne.2 (Sum.inl.inj (e.injective h))
        · rw [hq_inr]; intro h; cases e.injective h
        · rw [hq'_inr]; intro h; cases e.injective h
      simpa only [↓reduceIte] using (hrot_cross (Fin.castAdd 3 i₂) s₂).symm.trans
        (by rw [← hU_ep, ← hD_ep, hedge_mk, hrot_cross (Fin.castAdd 3 i₁) s₁])
  have hl01 := hArc true 0 1 2 1 rightHandedTrefoilArcPair_pairs.1 (by decide)
    (by rw [rightHandedTrefoilArcPair_pairs.1]; decide)
  have hl12 := hArc true 1 2 3 0 rightHandedTrefoilArcPair_pairs.2.2.1 (by decide)
    (by rw [rightHandedTrefoilArcPair_pairs.2.2.1]; decide)
  have hr01 := hArc false 0 1 2 1 rightHandedTrefoilArcPair_pairs.1 (by decide)
    (by rw [rightHandedTrefoilArcPair_pairs.1]; decide)
  have hr12 := hArc false 1 2 3 0 rightHandedTrefoilArcPair_pairs.2.2.1 (by decide)
    (by rw [rightHandedTrefoilArcPair_pairs.2.2.1]; decide)
  have hbridge_p : (Quotient.mk _ (Dcs.crossing (Fin.natAdd 3 2) 0) :
      Dcs.toPermutationTriple.MonodromyOrbit) = q₀ := by
    have hne_pq' : (mirrorDisjointUnion T).edgePair.val
        ((mirrorDisjointUnion T).crossing (Fin.natAdd 3 0) 0) ≠
        (mirrorDisjointUnion T).crossing (Fin.castAdd 3 0) 0 := by
      rw [edgePair_crossing_natAdd_mirrorDisjointUnion T 0 0,
        mirrorDisjointUnion_def, PDCode.crossing_disjointUnion_castAdd]
      intro h; cases (PDCode.disjointUnionHalfEdgeEquiv 3 3).injective h
    have hdp : Dcs.edgePair.val p = q' := by
      dsimp only [Dcs, p, q']; rw [mirrorConnectedSum_def, PDCode.reconnect_edgePair,
        TauCeti.PerfectMatching.reconnect_val_self]; exact hne_pq'
    rw [← hrot_cross (Fin.natAdd 3 2) 3, ← hq'_val, ← hdp, hedge_mk]
  have hc_all (c : Fin 6) :
      (Quotient.mk _ (Dcs.crossing c 0) : Dcs.toPermutationTriple.MonodromyOrbit) = q₀ := by
    have hp_cr : (Quotient.mk _ (Dcs.crossing (Fin.castAdd 3 0) 0) :
        Dcs.toPermutationTriple.MonodromyOrbit) = q₀ := by
      dsimp only [Dcs, q₀, p, U]; rw [mirrorConnectedSum_crossing_eq]
    fin_cases c <;> first | exact hp_cr | exact hl01.trans hp_cr |
      exact hl12.trans (hl01.trans hp_cr) | exact hr01.symm.trans (hr12.symm.trans hbridge_p) |
      exact hr12.symm.trans hbridge_p | exact hbridge_p
  refine ⟨q₀, fun obj ↦ Quotient.inductionOn obj fun h ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Dcs.halfEdge.surjective h
  obtain ⟨⟨c, s⟩, rfl⟩ := (crossingSlotEquiv 6).surjective y
  rw [← Dcs.crossing_apply, hrot_cross c s, hc_all c]

private theorem mirrorConnectedSum_faceStep_twoSwap {n : ℕ} (T : PDCode n) (i₀ : Fin n)
    {P_T : Fin (4 * n) → Bool} (hP_ep : ∀ x, P_T (T.edgePair.val x) = !P_T x)
    (hP_cr : ∀ x, P_T (T.crossingRotation x) = !P_T x)
    (hP_00 : P_T (T.crossing i₀ 0) = true) :
    let U := mirrorDisjointUnion T
    let p := U.crossing (Fin.castAdd n i₀) 0; let q := U.crossing (Fin.natAdd n i₀) 0
    let p' := U.edgePair.val p; let q' := U.edgePair.val q
    let σ' := (U.crossingRotation * U.edgePair.val) * Equiv.swap p q * Equiv.swap p' q'
    orbitCount σ' + 2 = orbitCount (U.crossingRotation * U.edgePair.val) ∧
      σ'.SameCycle p q ∧ σ'.SameCycle p' q' ∧
      ∀ x y, disjointUnionLeftIndicator x = disjointUnionLeftIndicator y →
        disjointUnionColorLift P_T x = disjointUnionColorLift P_T y →
        (σ'.SameCycle x y ↔ (U.crossingRotation * U.edgePair.val).SameCycle x y) := by
  obtain ⟨_, _, _, _, _, _, hPp, hPq, hPp', hPq', hBp, hBq, hBp', hBq', _⟩ :=
    mirrorConnectedSum_swap_hyps T i₀ hP_ep hP_00
  exact sameCycle_twoInvariantSwap
    (σ := (mirrorDisjointUnion T).crossingRotation * (mirrorDisjointUnion T).edgePair.val)
    (P := disjointUnionColorLift P_T) (B := disjointUnionLeftIndicator)
    (fun h ↦ by
      rw [Perm.mul_apply, disjointUnionColorLift_crossingRotation_mirrorDisjointUnion T hP_cr,
        disjointUnionColorLift_edgePair_mirrorDisjointUnion T hP_ep, Bool.not_not])
    (fun h ↦ by
      rw [Perm.mul_apply, disjointUnionLeftIndicator_crossingRotation_mirrorDisjointUnion,
        disjointUnionLeftIndicator_edgePair_mirrorDisjointUnion])
    hPp hPq hPp' hPq' hBp hBq hBp' hBq'

private theorem mirrorConnectedSum_isReduced {n : ℕ} (T : PDCode n) (i₀ : Fin n)
    (hRed : T.IsReduced) {P_T : Fin (4 * n) → Bool}
    (hP_ep : ∀ x, P_T (T.edgePair.val x) = !P_T x)
    (hP_cr : ∀ x, P_T (T.crossingRotation x) = !P_T x)
    (hP_00 : P_T (T.crossing i₀ 0) = true) : (mirrorConnectedSum T i₀).IsReduced := by
  obtain ⟨hpq, hpp', hpq', hqp', hqq', hp'q', _, _, _, _, _, _, _, _, hep_Dcs⟩ :=
    mirrorConnectedSum_swap_hyps T i₀ hP_ep hP_00
  have hfp_sw := mirrorConnectedSum_faceStep_twoSwap T i₀ hP_ep hP_cr hP_00
  have hDcs_pi0 : (mirrorConnectedSum T i₀).crossingRotation *
        (mirrorConnectedSum T i₀).edgePair.val =
      ((mirrorDisjointUnion T).crossingRotation * (mirrorDisjointUnion T).edgePair.val) *
        Equiv.swap ((mirrorDisjointUnion T).crossing (Fin.castAdd n i₀) 0)
          ((mirrorDisjointUnion T).crossing (Fin.natAdd n i₀) 0) *
        Equiv.swap ((mirrorDisjointUnion T).edgePair.val
            ((mirrorDisjointUnion T).crossing (Fin.castAdd n i₀) 0))
          ((mirrorDisjointUnion T).edgePair.val
            ((mirrorDisjointUnion T).crossing (Fin.natAdd n i₀) 0)) := by
    rw [show (mirrorConnectedSum T i₀).crossingRotation =
        (mirrorDisjointUnion T).crossingRotation by
      simp [mirrorConnectedSum_def, PDCode.crossingRotation_def], hep_Dcs]; simp only [mul_assoc]
  have hep_Dcs_sc : ∀ z, ((mirrorConnectedSum T i₀).crossingRotation *
        (mirrorConnectedSum T i₀).edgePair.val).SameCycle
      ((mirrorConnectedSum T i₀).edgePair.val z) ((mirrorDisjointUnion T).edgePair.val z) := by
    rw [hDcs_pi0]
    exact sameCycle_edgePair_of_twoInvariantSwap hfp_sw.2.1 hfp_sw.2.2.1 hep_Dcs rfl rfl
      ((mirrorDisjointUnion T).edgePair.prop.apply_apply _)
      ((mirrorDisjointUnion T).edgePair.prop.apply_apply _) hpq hpp' hpq' hqp' hqq' hp'q'
  rw [(mirrorConnectedSum T i₀).isReduced_iff]; intro c
  rw [(mirrorConnectedSum T i₀).isNugatoryCrossing_iff]
  have hopp (s t : Fin 4) (hst : t = s + 2) :
      (mirrorConnectedSum T i₀).face ((mirrorConnectedSum T i₀).crossing c s) ≠
        (mirrorConnectedSum T i₀).face ((mirrorConnectedSum T i₀).crossing c t) := by
    intro hface
    have hsc_Dcs : ((mirrorConnectedSum T i₀).crossingRotation *
          (mirrorConnectedSum T i₀).edgePair.val).SameCycle
        ((mirrorConnectedSum T i₀).edgePair.val ((mirrorConnectedSum T i₀).crossing c s))
        ((mirrorConnectedSum T i₀).edgePair.val ((mirrorConnectedSum T i₀).crossing c t)) := by
      rw [(mirrorConnectedSum T i₀).sameCycle_crossingRotation_mul_edgePair_iff,
        (mirrorConnectedSum T i₀).edgePair.prop.apply_apply,
        (mirrorConnectedSum T i₀).edgePair.prop.apply_apply]; exact hface
    have hsc_Dcs_U : ((mirrorConnectedSum T i₀).crossingRotation *
          (mirrorConnectedSum T i₀).edgePair.val).SameCycle
        ((mirrorDisjointUnion T).edgePair.val ((mirrorDisjointUnion T).crossing c s))
        ((mirrorDisjointUnion T).edgePair.val ((mirrorDisjointUnion T).crossing c t)) := by
      rw [← mirrorConnectedSum_crossing_eq T i₀ c s, ← mirrorConnectedSum_crossing_eq T i₀ c t]
      exact (hep_Dcs_sc _).symm.trans (hsc_Dcs.trans (hep_Dcs_sc _))
    have hU_t : (mirrorDisjointUnion T).crossing c t = (mirrorDisjointUnion T).crossingRotation
        ((mirrorDisjointUnion T).crossingRotation ((mirrorDisjointUnion T).crossing c s)) := by
      rw [hst]; exact crossing_add_two_eq (mirrorDisjointUnion T) c s
    have hBU_eq : disjointUnionLeftIndicator
          ((mirrorDisjointUnion T).edgePair.val ((mirrorDisjointUnion T).crossing c s)) =
        disjointUnionLeftIndicator
          ((mirrorDisjointUnion T).edgePair.val ((mirrorDisjointUnion T).crossing c t)) := by
      simp only [disjointUnionLeftIndicator_edgePair_mirrorDisjointUnion, hU_t,
        disjointUnionLeftIndicator_crossingRotation_mirrorDisjointUnion]
    have hPU_eq : disjointUnionColorLift P_T
          ((mirrorDisjointUnion T).edgePair.val ((mirrorDisjointUnion T).crossing c s)) =
        disjointUnionColorLift P_T
          ((mirrorDisjointUnion T).edgePair.val ((mirrorDisjointUnion T).crossing c t)) := by
      simp only [disjointUnionColorLift_edgePair_mirrorDisjointUnion T hP_ep, hU_t,
        disjointUnionColorLift_crossingRotation_mirrorDisjointUnion T hP_cr, Bool.not_not]
    have hsc_U : ((mirrorDisjointUnion T).crossingRotation *
          (mirrorDisjointUnion T).edgePair.val).SameCycle
        ((mirrorDisjointUnion T).edgePair.val ((mirrorDisjointUnion T).crossing c s))
        ((mirrorDisjointUnion T).edgePair.val ((mirrorDisjointUnion T).crossing c t)) := by
      rw [hDcs_pi0] at hsc_Dcs_U; exact (hfp_sw.2.2.2 _ _ hBU_eq hPU_eq).mp hsc_Dcs_U
    have hface_U : (mirrorDisjointUnion T).face ((mirrorDisjointUnion T).crossing c s) =
        (mirrorDisjointUnion T).face ((mirrorDisjointUnion T).crossing c t) := by
      have := ((mirrorDisjointUnion T).sameCycle_crossingRotation_mul_edgePair_iff
        (h := (mirrorDisjointUnion T).edgePair.val ((mirrorDisjointUnion T).crossing c s))
        (h' := (mirrorDisjointUnion T).edgePair.val
          ((mirrorDisjointUnion T).crossing c t))).mp hsc_U
      rwa [(mirrorDisjointUnion T).edgePair.prop.apply_apply,
        (mirrorDisjointUnion T).edgePair.prop.apply_apply] at this
    rw [(mirrorDisjointUnion T).face_eq_face_iff, mirrorDisjointUnion_def,
      PDCode.facePerm_disjointUnion] at hface_U
    cases c using Fin.addCases with
    | left i =>
      rw [PDCode.crossing_disjointUnion_castAdd, PDCode.crossing_disjointUnion_castAdd] at hface_U
      have hTf : T.face (T.crossing i s) = T.face (T.crossing i t) :=
        T.face_eq_face_iff.mpr (sameCycle_permCongr_sumCongr_inl _ _ _ hface_U)
      have hnr := T.isReduced_iff.mp hRed i; rw [T.isNugatoryCrossing_iff] at hnr
      fin_cases s <;> simp_all
    | right i =>
      rw [PDCode.crossing_disjointUnion_natAdd, PDCode.crossing_disjointUnion_natAdd] at hface_U
      have hTf : T.mirror.face (T.mirror.crossing i s) = T.mirror.face (T.mirror.crossing i t) :=
        T.mirror.face_eq_face_iff.mpr (sameCycle_permCongr_sumCongr_inr _ _ _ hface_U)
      have hnr := T.mirror.isReduced_iff.mp ((T.isReduced_mirror_iff).mpr hRed) i
      rw [T.mirror.isNugatoryCrossing_iff] at hnr; fin_cases s <;> simp_all
  exact not_or.mpr ⟨hopp 0 2 (by decide), hopp 1 3 (by decide)⟩

private theorem mirrorConnectedSum_isAdequate_loop {n : ℕ} (T : PDCode n) (i₀ : Fin n)
    (hAdeq : T.IsAdequate) (hc0_T : T.crossinglessComponentCount = 0)
    {P_T : Fin (4 * n) → Bool} (hP_ep : ∀ x, P_T (T.edgePair.val x) = !P_T x)
    (hP_cr : ∀ x, P_T (T.crossingRotation x) = !P_T x)
    (hP_00 : P_T (T.crossing i₀ 0) = true) (b : Bool) :
    (mirrorConnectedSum T i₀).stateLoopCount (fun _ ↦ b) + 1 =
        (mirrorDisjointUnion T).stateLoopCount (fun _ ↦ b) ∧
      ∀ c : Fin (n + n), #((mirrorConnectedSum T i₀).circlesAt (fun _ ↦ b) c) = 2 := by
  obtain ⟨hpq, hpp', hpq', hqp', hqq', hp'q', hPp, hPq, hPp', hPq', hBp, hBq, hBp', hBq',
    hep_Dcs⟩ := mirrorConnectedSum_swap_hyps T i₀ hP_ep hP_00
  have hc0_U : (mirrorDisjointUnion T).crossinglessComponentCount = 0 := by
    rw [mirrorDisjointUnion_def, PDCode.disjointUnion_crossinglessComponentCount,
      PDCode.mirror_crossinglessComponentCount, hc0_T]
  have hc0 : (mirrorConnectedSum T i₀).crossinglessComponentCount = 0 := by
    rw [mirrorConnectedSum_def, PDCode.reconnect_crossinglessComponentCount, hc0_U]
  let s : Fin (n + n) → Bool := fun _ ↦ b
  have hU_P (h : Fin (4 * (n + n))) : disjointUnionColorLift P_T
      ((mirrorDisjointUnion T).statePerm s h) = disjointUnionColorLift P_T h := by
    obtain ⟨z, rfl⟩ := (PDCode.disjointUnionHalfEdgeEquiv n n).surjective h
    rw [mirrorDisjointUnion_def, PDCode.statePerm_disjointUnion, Equiv.permCongr_apply,
      Equiv.symm_apply_apply]
    rcases z with x | y <;> simp only [Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      disjointUnionColorLift_inl, disjointUnionColorLift_inr, PDCode.statePerm_mirror] <;>
      exact statePerm_invariant_of_altColor T hP_ep hP_cr _ _
  have hU_B (h : Fin (4 * (n + n))) : disjointUnionLeftIndicator
      ((mirrorDisjointUnion T).statePerm s h) = disjointUnionLeftIndicator h := by
    obtain ⟨z, rfl⟩ := (PDCode.disjointUnionHalfEdgeEquiv n n).surjective h
    rcases z with x | y <;> rw [mirrorDisjointUnion_def, PDCode.statePerm_disjointUnion] <;>
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inl,
        Sum.map_inr, disjointUnionLeftIndicator_inl, disjointUnionLeftIndicator_inr]
  have hDcs_sp : (mirrorConnectedSum T i₀).statePerm s = (mirrorDisjointUnion T).statePerm s *
      Equiv.swap ((mirrorDisjointUnion T).crossing (Fin.castAdd n i₀) 0)
        ((mirrorDisjointUnion T).crossing (Fin.natAdd n i₀) 0) *
      Equiv.swap ((mirrorDisjointUnion T).edgePair.val
          ((mirrorDisjointUnion T).crossing (Fin.castAdd n i₀) 0))
        ((mirrorDisjointUnion T).edgePair.val
          ((mirrorDisjointUnion T).crossing (Fin.natAdd n i₀) 0)) := by
    rw [(mirrorConnectedSum T i₀).statePerm_def, show (mirrorConnectedSum T i₀).smoothingTurn
        ((mirrorConnectedSum T i₀).smoothingChoice s) =
      (mirrorDisjointUnion T).smoothingTurn ((mirrorDisjointUnion T).smoothingChoice s) by
      rw [mirrorConnectedSum_def, PDCode.smoothingChoice_reconnect, PDCode.smoothingTurn_reconnect],
      hep_Dcs, (mirrorDisjointUnion T).statePerm_def]; simp only [mul_assoc]
  have hsw := sameCycle_twoInvariantSwap hU_P hU_B hPp hPq hPp' hPq' hBp hBq hBp' hBq'
  refine ⟨?_, fun c ↦ ?_⟩
  · have horb := hsw.1; rw [← hDcs_sp] at horb
    have h2_1 := Nat.div_mul_cancel
      (even_iff_two_dvd.mp ((mirrorConnectedSum T i₀).even_orbitCount_statePerm s))
    have h2_2 := Nat.div_mul_cancel
      (even_iff_two_dvd.mp ((mirrorDisjointUnion T).even_orbitCount_statePerm s))
    dsimp only [s] at horb h2_1 h2_2
    rw [(mirrorConnectedSum T i₀).stateLoopCount_def,
      (mirrorDisjointUnion T).stateLoopCount_def, hc0, hc0_U, add_zero, add_zero]
    omega
  · rw [(mirrorConnectedSum T i₀).card_circlesAt_eq_two_iff]
    intro hmk; rw [CrossingCircle.mk_eq_mk_iff] at hmk
    have hsw_P (u v : Fin (4 * (n + n)))
        (huv : disjointUnionColorLift P_T u = disjointUnionColorLift P_T v)
        (z : Fin (4 * (n + n))) :
        disjointUnionColorLift P_T (Equiv.swap u v z) = disjointUnionColorLift P_T z := by
      simp only [Equiv.swap_apply_def]; split_ifs with h1 h2 <;> simp_all
    have hU_sc : ((mirrorDisjointUnion T).statePerm s).SameCycle
        ((mirrorDisjointUnion T).crossing c 0) ((mirrorDisjointUnion T).crossing c 2) := by
      have hsc_Dcs : ((mirrorConnectedSum T i₀).statePerm s).SameCycle
          ((mirrorDisjointUnion T).crossing c 0) ((mirrorDisjointUnion T).crossing c 2) := by
        rcases hmk with h1 | h2
        · rwa [mirrorConnectedSum_crossing_eq, mirrorConnectedSum_crossing_eq] at h1
        · exfalso
          have hep_sc := sameCycle_edgePair_of_twoInvariantSwap
            (σ' := (mirrorConnectedSum T i₀).statePerm s)
            (hDcs_sp ▸ hsw.2.1) (hDcs_sp ▸ hsw.2.2.1) hep_Dcs rfl rfl
            ((mirrorDisjointUnion T).edgePair.prop.apply_apply _)
            ((mirrorDisjointUnion T).edgePair.prop.apply_apply _)
            hpq hpp' hpq' hqp' hqq' hp'q' ((mirrorConnectedSum T i₀).crossing c 0)
          have hP_Dcs (z : Fin (4 * (n + n))) :
              disjointUnionColorLift P_T ((mirrorConnectedSum T i₀).statePerm s z) =
                disjointUnionColorLift P_T z := by
            rw [hDcs_sp, Perm.mul_apply, Perm.mul_apply, hU_P,
              hsw_P _ _ (by rw [hPp, hPq]), hsw_P _ _ (by rw [hPp', hPq'])]
          have hP_pow (k : ℤ) (x : Fin (4 * (n + n))) :
              disjointUnionColorLift P_T (((mirrorConnectedSum T i₀).statePerm s ^ k) x) =
                disjointUnionColorLift P_T x := by
            induction k using Int.induction_on with
            | zero => simp
            | succ i ih =>
              rw [add_comm (i : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, hP_Dcs, ih]
            | pred i ih =>
              have hP_inv (z : Fin (4 * (n + n))) :
                  disjointUnionColorLift P_T (((mirrorConnectedSum T i₀).statePerm s)⁻¹ z) =
                    disjointUnionColorLift P_T z := by
                have happ : (mirrorConnectedSum T i₀).statePerm s
                    (((mirrorConnectedSum T i₀).statePerm s)⁻¹ z) = z := by simp
                conv_rhs => rw [← happ, hP_Dcs]
              rw [sub_eq_add_neg, add_comm (-(i : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply,
                hP_inv, ih]
          obtain ⟨k, hk⟩ := hep_sc.symm.trans h2
          have hPeq := (hP_pow k _).symm.trans (congrArg (disjointUnionColorLift P_T) hk)
          rw [mirrorConnectedSum_crossing_eq, mirrorConnectedSum_crossing_eq,
            disjointUnionColorLift_edgePair_mirrorDisjointUnion T hP_ep,
            show (2 : Fin 4) = 0 + 2 from rfl, crossing_add_two_eq (mirrorDisjointUnion T) c 0,
            disjointUnionColorLift_crossingRotation_mirrorDisjointUnion T hP_cr,
            disjointUnionColorLift_crossingRotation_mirrorDisjointUnion T hP_cr,
            Bool.not_not] at hPeq
          cases hval : disjointUnionColorLift P_T ((mirrorDisjointUnion T).crossing c 0) <;>
            rw [hval] at hPeq <;> cases hPeq
      have hB02 : disjointUnionLeftIndicator ((mirrorDisjointUnion T).crossing c 0) =
          disjointUnionLeftIndicator ((mirrorDisjointUnion T).crossing c 2) := by
        rw [show (2 : Fin 4) = 0 + 2 from rfl, crossing_add_two_eq (mirrorDisjointUnion T) c 0]
        simp only [disjointUnionLeftIndicator_crossingRotation_mirrorDisjointUnion]
      have hP02 : disjointUnionColorLift P_T ((mirrorDisjointUnion T).crossing c 0) =
          disjointUnionColorLift P_T ((mirrorDisjointUnion T).crossing c 2) := by
        rw [show (2 : Fin 4) = 0 + 2 from rfl, crossing_add_two_eq (mirrorDisjointUnion T) c 0]
        simp only [disjointUnionColorLift_crossingRotation_mirrorDisjointUnion T hP_cr,
          Bool.not_not]
      rw [hDcs_sp] at hsc_Dcs; exact (hsw.2.2.2 _ _ hB02 hP02).mp hsc_Dcs
    rw [mirrorDisjointUnion_def, PDCode.statePerm_disjointUnion] at hU_sc
    cases c using Fin.addCases with
    | left i =>
      rw [PDCode.crossing_disjointUnion_castAdd, PDCode.crossing_disjointUnion_castAdd] at hU_sc
      have hscT := sameCycle_permCongr_sumCongr_inl _ _ _ hU_sc
      have hc2 : #(T.circlesAt (s ∘ Fin.castAdd n) i) = 2 := by
        cases b
        · exact (T.isMinusAdequate_iff.mp (T.isAdequate_iff.mp hAdeq).2) i
        · exact (T.isPlusAdequate_iff.mp (T.isAdequate_iff.mp hAdeq).1) i
      exact (T.card_circlesAt_eq_two_iff (s ∘ Fin.castAdd n) i).mp hc2
        (CrossingCircle.mk_eq_mk_iff.mpr (.inl hscT))
    | right i =>
      rw [PDCode.crossing_disjointUnion_natAdd, PDCode.crossing_disjointUnion_natAdd] at hU_sc
      have hscM := sameCycle_permCongr_sumCongr_inr _ _ _ hU_sc
      have hAdM := (T.isAdequate_mirror_iff).mpr hAdeq
      have hc2 : #(T.mirror.circlesAt (s ∘ Fin.natAdd n) i) = 2 := by
        cases b
        · exact (T.mirror.isMinusAdequate_iff.mp (T.mirror.isAdequate_iff.mp hAdM).2) i
        · exact (T.mirror.isPlusAdequate_iff.mp (T.mirror.isAdequate_iff.mp hAdM).1) i
      exact (T.mirror.card_circlesAt_eq_two_iff (s ∘ Fin.natAdd n) i).mp hc2
        (CrossingCircle.mk_eq_mk_iff.mpr (.inl hscM))

/-- Witness for `trefoilConnectedSumNonAlt`: planar, reduced, connected, adequate,
non-alternating, non-prime, and attaining `kauffmanSpread = 24 = 4 * 6` (violating the prime
bound `20` and matching the general bound `4 * 6`). -/
theorem trefoilConnectedSumNonAlt_witness :
    trefoilConnectedSumNonAlt.IsPlanar ∧ trefoilConnectedSumNonAlt.IsReduced ∧
      Nat.card trefoilConnectedSumNonAlt.toPermutationTriple.MonodromyOrbit = 1 ∧
      trefoilConnectedSumNonAlt.crossinglessComponentCount = 0 ∧
      trefoilConnectedSumNonAlt.IsAdequate ∧
      ¬ trefoilConnectedSumNonAlt.IsAlternating ∧
      ¬ IsPrimeDiagram trefoilConnectedSumNonAlt ∧
      trefoilConnectedSumNonAlt.kauffmanSpread = 4 * 6 := by
  let T := rightHandedTrefoilPDCode.toPDCode
  let Dcs := mirrorConnectedSum T 0
  change Dcs.IsPlanar ∧ Dcs.IsReduced ∧ Nat.card Dcs.toPermutationTriple.MonodromyOrbit = 1 ∧
    Dcs.crossinglessComponentCount = 0 ∧ Dcs.IsAdequate ∧ ¬ Dcs.IsAlternating ∧
    ¬ IsPrimeDiagram Dcs ∧ Dcs.kauffmanSpread = 4 * 6
  have hc0_T : T.crossinglessComponentCount = 0 :=
    rightHandedTrefoilPDCode_crossinglessComponentCount
  have hc0 : Dcs.crossinglessComponentCount = 0 := by
    dsimp only [Dcs]
    rw [mirrorConnectedSum_def, PDCode.reconnect_crossinglessComponentCount,
      mirrorDisjointUnion_def, PDCode.disjointUnion_crossinglessComponentCount,
      PDCode.mirror_crossinglessComponentCount, hc0_T]
  obtain ⟨colT, hcolT⟩ := exists_checkerboardColoring T isPlanar_rightHandedTrefoilPDCode
  let P_T : Fin (4 * 3) → Bool := fun x ↦ colT (T.face x) == colT (T.face (T.crossing 0 0))
  have hP_ep (x : Fin (4 * 3)) : P_T (T.edgePair.val x) = !P_T x := by
    simp only [P_T, hcolT x]
    cases colT (T.face x) <;> cases colT (T.face (T.crossing 0 0)) <;> decide
  have hP_cr (x : Fin (4 * 3)) : P_T (T.crossingRotation x) = !P_T x := by
    simp only [P_T, checkerboard_crossingRotation hcolT]
    cases colT (T.face x) <;> cases colT (T.face (T.crossing 0 0)) <;> decide
  have hP_00 : P_T (T.crossing 0 0) = true := by simp [P_T]
  obtain ⟨_, _, hpq', _, _, _, _, _, _, _, _, _, _, _, hep_Dcs⟩ :=
    mirrorConnectedSum_swap_hyps T 0 hP_ep hP_00
  have hfp_sw := mirrorConnectedSum_faceStep_twoSwap T 0 hP_ep hP_cr hP_00
  have hfc_Dcs : Dcs.faceCount = 8 := by
    have hDcs_pi0 : Dcs.crossingRotation * Dcs.edgePair.val =
        ((mirrorDisjointUnion T).crossingRotation * (mirrorDisjointUnion T).edgePair.val) *
          Equiv.swap ((mirrorDisjointUnion T).crossing (Fin.castAdd 3 0) 0)
            ((mirrorDisjointUnion T).crossing (Fin.natAdd 3 0) 0) *
          Equiv.swap ((mirrorDisjointUnion T).edgePair.val
              ((mirrorDisjointUnion T).crossing (Fin.castAdd 3 0) 0))
            ((mirrorDisjointUnion T).edgePair.val
              ((mirrorDisjointUnion T).crossing (Fin.natAdd 3 0) 0)) := by
      rw [show Dcs.crossingRotation = (mirrorDisjointUnion T).crossingRotation by
          simp [Dcs, mirrorConnectedSum_def, PDCode.crossingRotation_def],
        show Dcs.edgePair.val = (mirrorConnectedSum T 0).edgePair.val from rfl, hep_Dcs]
      simp only [mul_assoc]
    have horb := hfp_sw.1
    rw [← hDcs_pi0, ← Dcs.faceCount_eq_orbitCount_crossingRotation_mul_edgePair,
      ← (mirrorDisjointUnion T).faceCount_eq_orbitCount_crossingRotation_mul_edgePair] at horb
    have hU_fc : (mirrorDisjointUnion T).faceCount = 10 := by
      rw [mirrorDisjointUnion_def, PDCode.faceCount_disjointUnion, PDCode.faceCount_mirror,
        faceCount_rightHandedTrefoilPDCode]
    omega
  have hmono : Nat.card Dcs.toPermutationTriple.MonodromyOrbit = 1 := trefoilConnectedSum_mono
  have hPlan : Dcs.IsPlanar := by rw [Dcs.isPlanar_iff_faceCount_eq, hmono, mul_one, hfc_Dcs]
  have hRed : Dcs.IsReduced :=
    mirrorConnectedSum_isReduced T 0 isReduced_rightHandedTrefoilPDCode hP_ep hP_cr hP_00
  have hAdeqT := mirrorConnectedSum_isAdequate_loop T 0
    isAdequate_rightHandedTrefoilPDCode hc0_T hP_ep hP_cr hP_00 true
  have hAdeqF := mirrorConnectedSum_isAdequate_loop T 0
    isAdequate_rightHandedTrefoilPDCode hc0_T hP_ep hP_cr hP_00 false
  have hAdeq : Dcs.IsAdequate := Dcs.isAdequate_iff.mpr
    ⟨Dcs.isPlusAdequate_iff.mpr hAdeqT.2, Dcs.isMinusAdequate_iff.mpr hAdeqF.2⟩
  have hNotAlt : ¬ Dcs.IsAlternating := by
    intro hAlt
    have hrel := Dcs.isAlternating_iff.mp hAlt
      ((mirrorDisjointUnion T).crossing (Fin.castAdd 3 0) 0)
    have hdp : Dcs.edgePair.val ((mirrorDisjointUnion T).crossing (Fin.castAdd 3 0) 0) =
        (mirrorDisjointUnion T).edgePair.val
          ((mirrorDisjointUnion T).crossing (Fin.natAdd 3 0) 0) := by
      dsimp only [Dcs]; rw [mirrorConnectedSum_def, PDCode.reconnect_edgePair,
        TauCeti.PerfectMatching.reconnect_val_self]; exact hpq'.symm
    have hOver_p :
        Dcs.halfEdgeIsOver ((mirrorDisjointUnion T).crossing (Fin.castAdd 3 0) 0) = true := by
      rw [← mirrorConnectedSum_crossing_eq T 0 (Fin.castAdd 3 0) 0,
        PDCode.halfEdgeIsOver_crossing, PDCode.isOver_zero, show Dcs.overPair (Fin.castAdd 3 0) =
          false from by dsimp only [Dcs]; rw [mirrorConnectedSum_def, PDCode.reconnect_overPair,
          mirrorDisjointUnion_def, PDCode.disjointUnion_overPair_castAdd,
          rightHandedTrefoilPDCode_overPair 0]]; rfl
    have hOver_q' : Dcs.halfEdgeIsOver ((mirrorDisjointUnion T).edgePair.val
        ((mirrorDisjointUnion T).crossing (Fin.natAdd 3 0) 0)) = true := by
      have h00_23 := trefoil_edgePair_crossing 0 2 0 3 (by simp)
      rw [show (mirrorDisjointUnion T).edgePair.val
            ((mirrorDisjointUnion T).crossing (Fin.natAdd 3 0) 0) =
          Dcs.crossing (Fin.natAdd 3 2) 3 from by
        dsimp only [Dcs]; rw [edgePair_crossing_natAdd_mirrorDisjointUnion, h00_23,
          ← mirrorConnectedSum_crossing_natAdd T 0 2 3],
        PDCode.halfEdgeIsOver_crossing, PDCode.isOver_three,
        show Dcs.overPair (Fin.natAdd 3 2) = true from by
          dsimp only [Dcs]; rw [mirrorConnectedSum_def, PDCode.reconnect_overPair,
            mirrorDisjointUnion_def, PDCode.disjointUnion_overPair_natAdd, PDCode.mirror_overPair,
            rightHandedTrefoilPDCode_overPair 2]; rfl]
    rw [hdp, hOver_q', hOver_p] at hrel; cases hrel
  have hSpread : Dcs.kauffmanSpread = 4 * 6 := by
    have hT_sp : T.kauffmanSpread = 12 := kauffmanSpread_rightHandedTrefoilPDCode
    have hT_ad : T.kauffmanSpread = 2 * 3 + 2 * (T.allALoopCount + T.allBLoopCount - 2) :=
      isAdequate_rightHandedTrefoilPDCode.kauffmanSpread_eq (T.componentCount_pos (by decide))
    have hT_a : 1 ≤ T.allALoopCount := T.allALoopCount_def ▸ T.one_le_stateLoopCount (by decide) _
    have hT_b : 1 ≤ T.allBLoopCount := T.allBLoopCount_def ▸ T.one_le_stateLoopCount (by decide) _
    have hUA : (mirrorDisjointUnion T).allALoopCount = T.allALoopCount + T.allBLoopCount := by
      rw [(mirrorDisjointUnion T).allALoopCount_def, mirrorDisjointUnion_def,
        PDCode.stateLoopCount_disjointUnion]
      exact congrArg₂ (· + ·) (T.allALoopCount_def).symm
        ((T.mirror.allALoopCount_def).symm.trans (PDCode.allALoopCount_mirror T))
    have hUB : (mirrorDisjointUnion T).allBLoopCount = T.allBLoopCount + T.allALoopCount := by
      rw [(mirrorDisjointUnion T).allBLoopCount_def, mirrorDisjointUnion_def,
        PDCode.stateLoopCount_disjointUnion]
      exact congrArg₂ (· + ·) (T.allBLoopCount_def).symm
        ((T.mirror.allBLoopCount_def).symm.trans (PDCode.allBLoopCount_mirror T))
    have hDA : Dcs.allALoopCount + 1 = (mirrorDisjointUnion T).allALoopCount :=
      Dcs.allALoopCount_def ▸ (mirrorDisjointUnion T).allALoopCount_def ▸ hAdeqT.1
    have hDB : Dcs.allBLoopCount + 1 = (mirrorDisjointUnion T).allBLoopCount :=
      Dcs.allBLoopCount_def ▸ (mirrorDisjointUnion T).allBLoopCount_def ▸ hAdeqF.1
    have hD_sp : Dcs.kauffmanSpread = 2 * 6 + 2 * (Dcs.allALoopCount + Dcs.allBLoopCount - 2) :=
      hAdeq.kauffmanSpread_eq (Dcs.componentCount_pos (by decide))
    omega
  have hNotPrime : ¬ IsPrimeDiagram Dcs := fun hP ↦
    by have := kauffmanSpread_le_four_mul_pred_of_isPrime_not_isAlternating hP hPlan hNotAlt; omega
  exact ⟨hPlan, hRed, hmono, hc0, hAdeq, hNotAlt, hNotPrime, hSpread⟩

/-- Witness that `IsReduced` cannot be dropped in `reducedAlternating_bracketSpan_eq_fourCross`:
`PDCode.kink` is planar and alternating with `n = 1`, yet `¬ kink.IsReduced` and
`kink.kauffmanSpread = 0 < 4 * 1`. -/
theorem kink_nonReduced_witness :
    PDCode.kink.IsPlanar ∧ PDCode.kink.IsAlternating ∧ ¬ PDCode.kink.IsReduced ∧
      PDCode.kink.kauffmanSpread = 0 ∧ PDCode.kink.kauffmanSpread < 4 * 1 :=
  ⟨PDCode.isPlanar_kink, PDCode.isAlternating_kink, PDCode.not_isReduced_kink,
    PDCode.kauffmanSpread_kink, PDCode.kauffmanSpread_kink_lt_four⟩

/-- Witness that `IsPlanar` cannot be dropped in `reducedAlternating_bracketSpan_eq_fourCross`:
`toroidalGridLink.toPDCode` is connected, reduced, alternating, and adequate with `n = 4`, yet
`¬ toroidalGridLink.toPDCode.IsPlanar` and `toroidalGridLink.toPDCode.kauffmanSpread = 12 < 4 * 4`.
-/
theorem toroidalGridLink_nonPlanar_witness :
    OrientedPDCode.toroidalGridLink.toPDCode.toPermutationTriple.IsConnected ∧
      OrientedPDCode.toroidalGridLink.toPDCode.IsReduced ∧
      OrientedPDCode.toroidalGridLink.toPDCode.IsAlternating ∧
      OrientedPDCode.toroidalGridLink.toPDCode.IsAdequate ∧
      ¬ OrientedPDCode.toroidalGridLink.toPDCode.IsPlanar ∧
      OrientedPDCode.toroidalGridLink.toPDCode.kauffmanSpread = 12 ∧
      OrientedPDCode.toroidalGridLink.toPDCode.kauffmanSpread < 4 * 4 :=
  ⟨OrientedPDCode.isConnected_toroidalGridLink, OrientedPDCode.isReduced_toroidalGridLink,
    OrientedPDCode.isAlternating_toroidalGridLink, OrientedPDCode.isAdequate_toroidalGridLink,
    OrientedPDCode.not_isPlanar_toroidalGridLink, OrientedPDCode.kauffmanSpread_toroidalGridLink,
    by rw [OrientedPDCode.kauffmanSpread_toroidalGridLink]; decide⟩

end KnotTheory.ZeckendorfTaitFox

end
