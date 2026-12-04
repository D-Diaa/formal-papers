/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Braid.DirectedTreeSurgery
public import PaperLib.KnotTheory.Braid.SeifertRegionTree
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Equivalence
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Two.Seifert
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Symmetry
import Mathlib.Data.Fintype.Option
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases

/-!
# Vogel's Move on Planar Oriented Link Diagrams

This module connects the combinatorial tree surgery of
`PaperLib.KnotTheory.Braid.DirectedTreeSurgery` with the Seifert region tree of
`PaperLib.KnotTheory.Braid.SeifertRegionTree` to establish Vogel's defect-decreasing
Reidemeister-2 clasp move on connected planar oriented PD-codes.

## Main definitions

* `PaperLib.OrientedPDCode.seifertRegionTree`: packages the Seifert regions and crossing-bearing
  Seifert circles of a connected planar oriented PD-code into a
  `PaperLib.KnotTheory.Braid.FiniteDirectedTree`.
* `PaperLib.OrientedPDCode.seifertDefectCount`: Vogel's defect count (number of ordered incoherent
  pairs of crossing-bearing Seifert circles) for a connected planar oriented PD-code.

## Main results

* `PaperLib.OrientedPDCode.exists_directedPath_of_seifertDefectCount_eq_zero`: a connected planar
  oriented PD-code with zero Seifert defect count has a directed-path Seifert region tree.
* `PaperLib.OrientedPDCode.exists_vogelMove`: any connected planar oriented PD-code with positive
  Seifert defect count admits a Reidemeister-equivalent connected planar oriented PD-code with two
  more crossings, the same crossing-free component count, and strictly smaller Seifert defect count.

All results are proved under standard Lean axioms.

## References

* P. Vogel, *Representation of links by braids: a new algorithm*, Comment. Math. Helv. 65 (1990),
  104-113.
-/

public section

namespace PaperLib.OrientedPDCode

open Equiv Equiv.Perm TauCeti TauCeti.PDCode TauCeti.OrientedPDCode PaperLib.KnotTheory.Braid

/-! ### The Seifert region tree and defect count -/

/-- The Seifert region tree of a connected planar oriented PD-code, with vertices given by Seifert
regions and directed edges given by crossing-bearing Seifert circles oriented from left region to
right region. -/
noncomputable def seifertRegionTree {n : ℕ} (D : OrientedPDCode n)
    [Fintype (SeifertRegion D)]
    (hconn : D.toPermutationTriple.IsConnected) (hplanar : D.toPDCode.IsPlanar) :
    FiniteDirectedTree (SeifertRegion D) (D.CrossingCircle D.seifertState) where
  src := (seifertLeftRegion D)
  tgt := (seifertRightRegion D)
  connected := (seifertRegion_connected D) hconn
  card_eq := (card_seifertRegion_eq D) hconn hplanar

/-- The source map of the Seifert region tree is `seifertLeftRegion`. -/
@[simp]
theorem seifertRegionTree_src {n : ℕ} (D : OrientedPDCode n) [Fintype (SeifertRegion D)]
    (hconn : D.toPermutationTriple.IsConnected) (hplanar : D.toPDCode.IsPlanar) :
    ((seifertRegionTree D) hconn hplanar).src = (seifertLeftRegion D) := by
  simp [seifertRegionTree]

/-- The target map of the Seifert region tree is `seifertRightRegion`. -/
@[simp]
theorem seifertRegionTree_tgt {n : ℕ} (D : OrientedPDCode n) [Fintype (SeifertRegion D)]
    (hconn : D.toPermutationTriple.IsConnected) (hplanar : D.toPDCode.IsPlanar) :
    ((seifertRegionTree D) hconn hplanar).tgt = (seifertRightRegion D) := by
  simp [seifertRegionTree]

/-- Vogel's defect count of a connected planar oriented PD-code: the number of ordered incoherent
pairs of crossing-bearing Seifert circles in its Seifert region tree. -/
noncomputable def seifertDefectCount {n : ℕ} (D : OrientedPDCode n)
    (hconn : D.toPermutationTriple.IsConnected) (hplanar : D.toPDCode.IsPlanar) : ℕ :=
  let _ : Fintype (SeifertRegion D) := Fintype.ofFinite _
  ((seifertRegionTree D) hconn hplanar).defectCount

/-- `seifertDefectCount` agrees with `FiniteDirectedTree.defectCount` for any `Fintype` instance on
`D.SeifertRegion`. -/
theorem seifertDefectCount_eq {n : ℕ} (D : OrientedPDCode n)
    [inst : Fintype (SeifertRegion D)]
    (hconn : D.toPermutationTriple.IsConnected) (hplanar : D.toPDCode.IsPlanar) :
    (seifertDefectCount D) hconn hplanar = ((seifertRegionTree D) hconn hplanar).defectCount := by
  dsimp only [seifertDefectCount]
  rw [Subsingleton.elim (Fintype.ofFinite (SeifertRegion D)) inst]

/-- A connected planar oriented PD-code with zero Seifert defect count has a directed-path Seifert
region tree. -/
theorem exists_directedPath_of_seifertDefectCount_eq_zero {n : ℕ} (D : OrientedPDCode n)
    (hconn : D.toPermutationTriple.IsConnected) (hplanar : D.toPDCode.IsPlanar)
    (h0 : (seifertDefectCount D) hconn hplanar = 0) :
    ∃ (s : ℕ) (vEquiv : Fin (s + 1) ≃ (SeifertRegion D))
      (eEquiv : Fin s ≃ D.CrossingCircle D.seifertState),
      ∀ i : Fin s, (seifertLeftRegion D) (eEquiv i) = vEquiv i.castSucc ∧
        (seifertRightRegion D) (eEquiv i) = vEquiv i.succ := by
  let _ : Fintype (SeifertRegion D) := Fintype.ofFinite _
  rw [(seifertDefectCount_eq D) hconn hplanar] at h0
  obtain ⟨vEquiv, eEquiv, hpath⟩ :=
    ((seifertRegionTree D) hconn hplanar).exists_directedPath_of_defectCount_eq_zero h0
  exact ⟨Fintype.card (D.CrossingCircle D.seifertState), vEquiv, eEquiv, hpath⟩

/-! ### Reversal invariance of the Seifert defect count -/

private theorem defectCount_eq_of_equiv {V₁ E₁ V₂ E₂ : Type*}
    [Fintype V₁] [Fintype E₁] [Fintype V₂] [Fintype E₂]
    (T₁ : FiniteDirectedTree V₁ E₁) (T₂ : FiniteDirectedTree V₂ E₂)
    (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂)
    (hsrc : ∀ e, T₂.src (eE e) = eV (T₁.src e))
    (htgt : ∀ e, T₂.tgt (eE e) = eV (T₁.tgt e)) :
    T₁.defectCount = T₂.defectCount := by
  classical
  have hadj : ∀ e a b, T₂.AdjWithout (eE e) (eV a) (eV b) ↔ T₁.AdjWithout e a b := by
    intro e a b
    rw [T₂.adjWithout_iff, T₁.adjWithout_iff]
    constructor
    · rintro ⟨e', hne, h | h⟩
      · obtain ⟨e0, rfl⟩ := eE.surjective e'
        exact ⟨e0, fun h0 ↦ hne (congrArg eE h0),
          Or.inl ⟨eV.injective ((hsrc e0).symm.trans h.1),
            eV.injective ((htgt e0).symm.trans h.2)⟩⟩
      · obtain ⟨e0, rfl⟩ := eE.surjective e'
        exact ⟨e0, fun h0 ↦ hne (congrArg eE h0),
          Or.inr ⟨eV.injective ((hsrc e0).symm.trans h.1),
            eV.injective ((htgt e0).symm.trans h.2)⟩⟩
    · rintro ⟨e0, hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨eE e0, fun h0 ↦ hne (eE.injective h0), Or.inl ⟨hsrc e0, htgt e0⟩⟩
      · exact ⟨eE e0, fun h0 ↦ hne (eE.injective h0), Or.inr ⟨hsrc e0, htgt e0⟩⟩
  have hreach : ∀ e a b, T₂.ReachWithout (eE e) (eV a) (eV b) ↔ T₁.ReachWithout e a b := by
    intro e a b
    constructor
    · intro h
      have haux : ∀ x y, Relation.ReflTransGen (T₂.AdjWithout (eE e)) x y →
          T₁.ReachWithout e (eV.symm x) (eV.symm y) := by
        intro x y hxy
        induction hxy with
        | refl => exact T₁.reachWithout_refl e _
        | @tail u w _ step ih =>
          refine T₁.reachWithout_trans ih ?_
          rw [T₁.reachWithout_def]
          refine Relation.ReflTransGen.single ?_
          have step' : T₂.AdjWithout (eE e) (eV (eV.symm u)) (eV (eV.symm w)) := by
            simpa only [Equiv.apply_symm_apply] using step
          exact (hadj e _ _).mp step'
      rw [T₂.reachWithout_def] at h
      simpa only [Equiv.symm_apply_apply] using haux (eV a) (eV b) h
    · intro h
      rw [T₁.reachWithout_def] at h
      induction h with
      | refl => exact T₂.reachWithout_refl (eE e) (eV a)
      | tail _ step ih =>
        refine T₂.reachWithout_trans ih ?_
        rw [T₂.reachWithout_def]
        exact Relation.ReflTransGen.single ((hadj e _ _).mpr step)
  have hL : ∀ e v, T₂.inLeftSide (eE e) (eV v) ↔ T₁.inLeftSide e v := fun e v ↦ by
    rw [T₂.inLeftSide_iff, T₁.inLeftSide_iff, hsrc e, hreach]
  have hR : ∀ e v, T₂.inRightSide (eE e) (eV v) ↔ T₁.inRightSide e v := fun e v ↦ by
    rw [T₂.inRightSide_iff, T₁.inRightSide_iff, htgt e, hreach]
  have hinc : ∀ a b, T₂.IsIncoherent (eE a) (eE b) ↔ T₁.IsIncoherent a b := fun a b ↦ by
    simp only [FiniteDirectedTree.isIncoherent_iff, hsrc, hL, hR, ne_eq, eE.injective.eq_iff]
  rw [T₁.defectCount_eq_card, T₂.defectCount_eq_card]
  refine Finset.card_bij (fun p _ ↦ (eE p.1, eE p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (hinc p.1 p.2).mpr hp
  · intro p₁ _ p₂ _ hp
    exact Prod.ext (eE.injective (congrArg Prod.fst hp)) (eE.injective (congrArg Prod.snd hp))
  · intro p hp
    refine ⟨(eE.symm p.1, eE.symm p.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (hinc _ _).mp (by simpa only [Equiv.apply_symm_apply] using hp)

private theorem seifertPermTriple_reverse {n : ℕ} (D : OrientedPDCode n) :
    (seifertPermTriple D.reverse) = (seifertPermTriple D) := by
  apply PermutationTriple.ext_of_two
  · simp [seifertPermTriple_σ0]
  · simp [seifertPermTriple_σ1, seifertState_reverse]

private noncomputable def seifertRegionQuotEquiv {n : ℕ} (D : OrientedPDCode n)
    (hconn : D.toPermutationTriple.IsConnected) :
    (SeifertRegion D) ≃ (SeifertRegion D) := by
  let f : (SeifertRegion D) → (SeifertRegion D) :=
    Quotient.lift (seifertRegion D) fun x y hxy ↦ by
      obtain ⟨⟨γ, hγ⟩, hγy⟩ := hxy
      have hγy' : γ y = x := hγy
      rw [← hγy']
      exact (seifertPermTriple D).apply_eq_of_mem_monodromyGroup
        (fun z ↦ by rw [seifertPermTriple_σ0, (seifertRegion_facePerm D)])
        (fun z ↦ by rw [seifertPermTriple_σ1, (seifertRegion_statePerm D)]) hγ y
  have hsurj : Function.Surjective f := by
    intro v
    have hpos : 0 < 4 * n := Nat.pos_of_ne_zero (PermutationTriple.isConnected_iff.mp hconn).1
    let x₀ : Fin (4 * n) := ⟨0, hpos⟩
    let v₀ : (SeifertRegion D) := (seifertLeftRegion D) ⟦x₀⟧
    have hv₀ : ∃ x, (seifertRegion D) x = v₀ := by
      change ∃ x, (seifertRegion D) x = (seifertLeftRegion D) ⟦x₀⟧
      rw [seifertLeftRegion_mk]
      split_ifs
      · exact ⟨x₀, rfl⟩
      · exact ⟨D.edgePair.val x₀, rfl⟩
    have hreach := (seifertRegion_connected D) hconn v₀ v
    have hv_range : ∃ x, (seifertRegion D) x = v := by
      induction hreach with
      | refl => exact hv₀
      | tail _ hstep _ =>
        obtain ⟨C, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩ := hstep
        · induction C using Quotient.ind with
          | _ x =>
            rw [seifertRightRegion_mk]
            split_ifs
            · exact ⟨D.edgePair.val x, rfl⟩
            · exact ⟨x, rfl⟩
        · induction C using Quotient.ind with
          | _ x =>
            rw [seifertLeftRegion_mk]
            split_ifs
            · exact ⟨x, rfl⟩
            · exact ⟨D.edgePair.val x, rfl⟩
    obtain ⟨x, rfl⟩ := hv_range
    exact ⟨Quotient.mk _ x, rfl⟩
  exact Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

private theorem seifertRegionQuotEquiv_mk {n : ℕ} (D : OrientedPDCode n)
    (hconn : D.toPermutationTriple.IsConnected) (x : Fin (4 * n)) :
    (seifertRegionQuotEquiv D) hconn (Quotient.mk _ x) = (seifertRegion D) x :=
  rfl

private theorem seifertRegion_surjective {n : ℕ} (D : OrientedPDCode n)
    (hconn : D.toPermutationTriple.IsConnected) :
    Function.Surjective (seifertRegion D) := by
  intro v
  obtain ⟨u, hu⟩ := ((seifertRegionQuotEquiv D) hconn).surjective v
  induction u using Quotient.ind with
  | _ x => exact ⟨x, hu⟩

private lemma cast_mk_monodromy {m : ℕ} {t₁ t₂ : PermutationTriple m} (ht : t₁ = t₂) (x : Fin m) :
    Equiv.cast (congrArg PermutationTriple.MonodromyOrbit ht) (Quotient.mk _ x) =
      Quotient.mk _ x := by
  subst ht
  rfl

private lemma cast_mk_crossingCircle {n : ℕ} {P₁ P₂ : PDCode n} (hP : P₁ = P₂)
    {s₁ s₂ : Fin n → Bool} (hs : s₁ = s₂) (x : Fin (4 * n)) :
    Equiv.cast (by rw [hP, hs]) (⟦x⟧ : P₁.CrossingCircle s₁) =
      (⟦x⟧ : P₂.CrossingCircle s₂) := by
  subst hP
  subst hs
  rfl

private noncomputable def revRegionEquiv {n : ℕ} (D : OrientedPDCode n)
    (hconn : D.toPermutationTriple.IsConnected) :
    (SeifertRegion D.reverse) ≃ (SeifertRegion D) :=
  (((seifertRegionQuotEquiv D.reverse) (by rwa [reverse_toPDCode])).symm.trans
    (Equiv.cast (congrArg PermutationTriple.MonodromyOrbit (seifertPermTriple_reverse D)))).trans
    ((seifertRegionQuotEquiv D) hconn)

private def revCircleEquiv {n : ℕ} (D : OrientedPDCode n) :
    D.reverse.CrossingCircle D.reverse.seifertState ≃ D.CrossingCircle D.seifertState :=
  Equiv.cast (by rw [D.reverse_toPDCode, D.seifertState_reverse])

private theorem revRegionEquiv_seifertRegion {n : ℕ} (D : OrientedPDCode n)
    (hconn : D.toPermutationTriple.IsConnected) (x : Fin (4 * n)) :
    (revRegionEquiv D) hconn ((seifertRegion D.reverse) x) = (seifertRegion D) x := by
  simp only [revRegionEquiv, Equiv.trans_apply]
  rw [← (seifertRegionQuotEquiv_mk D.reverse) (by rwa [reverse_toPDCode]) x,
    Equiv.symm_apply_apply, cast_mk_monodromy (seifertPermTriple_reverse D),
    (seifertRegionQuotEquiv_mk D)]

private theorem revCircleEquiv_mk {n : ℕ} (D : OrientedPDCode n) (x : Fin (4 * n)) :
    (revCircleEquiv D) (⟦x⟧ : D.reverse.CrossingCircle D.reverse.seifertState) =
      (⟦x⟧ : D.CrossingCircle D.seifertState) :=
  cast_mk_crossingCircle D.reverse_toPDCode D.seifertState_reverse x

private theorem revRegionEquiv_seifertLeftRegion {n : ℕ} (D : OrientedPDCode n)
    (hconn : D.toPermutationTriple.IsConnected)
    (C : D.reverse.CrossingCircle D.reverse.seifertState) :
    (revRegionEquiv D) hconn ((seifertLeftRegion D.reverse) C) =
      (seifertRightRegion D) ((revCircleEquiv D) C) := by
  induction C using Quotient.ind with
  | _ x =>
    rw [(revCircleEquiv_mk D) x, seifertLeftRegion_mk, seifertRightRegion_mk, reverse_orientation]
    cases D.orientation x <;> simp [revRegionEquiv_seifertRegion]

private theorem revRegionEquiv_seifertRightRegion {n : ℕ} (D : OrientedPDCode n)
    (hconn : D.toPermutationTriple.IsConnected)
    (C : D.reverse.CrossingCircle D.reverse.seifertState) :
    (revRegionEquiv D) hconn ((seifertRightRegion D.reverse) C) =
      (seifertLeftRegion D) ((revCircleEquiv D) C) := by
  induction C using Quotient.ind with
  | _ x =>
    rw [(revCircleEquiv_mk D) x, seifertRightRegion_mk, seifertLeftRegion_mk, reverse_orientation]
    cases D.orientation x <;> simp [revRegionEquiv_seifertRegion]

private theorem seifertDefectCount_reverse {n : ℕ} (D : OrientedPDCode n)
    (hconn : D.toPermutationTriple.IsConnected) (hplanar : D.toPDCode.IsPlanar) :
    (seifertDefectCount D.reverse) (by rwa [reverse_toPDCode]) (by rwa [reverse_toPDCode]) =
      (seifertDefectCount D) hconn hplanar := by
  let _ : Fintype (SeifertRegion D) := Fintype.ofFinite _
  let _ : Fintype (SeifertRegion D.reverse) := Fintype.ofFinite _
  have hconn' : D.reverse.toPermutationTriple.IsConnected := by rwa [reverse_toPDCode]
  have hplanar' : D.reverse.toPDCode.IsPlanar := by rwa [reverse_toPDCode]
  rw [(seifertDefectCount_eq D.reverse) hconn' hplanar', (seifertDefectCount_eq D) hconn hplanar]
  rw [← ((seifertRegionTree D) hconn hplanar).defectCount_reverse]
  exact defectCount_eq_of_equiv
    ((seifertRegionTree D.reverse) hconn' hplanar')
    ((seifertRegionTree D) hconn hplanar).reverse
    ((revRegionEquiv D) hconn) (revCircleEquiv D)
    (fun C ↦ by
      simp only [FiniteDirectedTree.reverse_src, seifertRegionTree_tgt, seifertRegionTree_src]
      exact ((revRegionEquiv_seifertLeftRegion D) hconn C).symm)
    (fun C ↦ by
      simp only [FiniteDirectedTree.reverse_tgt, seifertRegionTree_src, seifertRegionTree_tgt]
      exact ((revRegionEquiv_seifertRightRegion D) hconn C).symm)

/-! ### Clasp insertion combinatorics for Vogel's move -/

section ClaspSurgery

private def claspEquiv (n : ℕ) : (Fin (4 * n) ⊕ Fin 4) ⊕ Fin 4 ≃ Fin (4 * (n + 2)) :=
  (Equiv.sumCongr (halfEdgeSuccEquiv n) (Equiv.refl (Fin 4))).trans (halfEdgeSuccEquiv (n + 1))

private abbrev claspOld {n : ℕ} (x : Fin (4 * n)) : Fin (4 * (n + 2)) :=
  halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl x)))

private abbrev claspA {n : ℕ} (s : Fin 4) : Fin (4 * (n + 2)) :=
  halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inr s)))

private abbrev claspC {n : ℕ} (s : Fin 4) : Fin (4 * (n + 2)) :=
  halfEdgeSuccEquiv (n + 1) (.inr s)

private lemma claspEquiv_inl_inl {n : ℕ} (x : Fin (4 * n)) :
    claspEquiv n (.inl (.inl x)) = claspOld x :=
  rfl

private lemma claspEquiv_inl_inr {n : ℕ} (s : Fin 4) :
    claspEquiv n (.inl (.inr s)) = claspA s :=
  rfl

private lemma claspEquiv_inr {n : ℕ} (s : Fin 4) :
    claspEquiv n (.inr s) = claspC s :=
  rfl

variable {n : ℕ} (D : OrientedPDCode n) (p q : Fin (4 * n)) (hqp : q ≠ p)
  (hqe : q ≠ D.edgePair.val p)

private lemma crossingRotation_insertClasp_old (x : Fin (4 * n)) :
    (D.insertClasp p q true hqp hqe).crossingRotation (claspOld x) =
      claspOld (D.crossingRotation x) := by
  obtain ⟨y, rfl⟩ := D.halfEdge.surjective x
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
  have h1 := D.toPDCode.insertClasp_crossing_castSucc_castSucc p q true hqp hqe i s
  have h2 := D.toPDCode.insertClasp_crossing_castSucc_castSucc p q true hqp hqe i (s + 1)
  rw [← crossingSlotEquiv_succ_castSucc, ← crossingSlotEquiv_succ_castSucc] at h1 h2
  rw [← toPDCode_insertClasp] at h1 h2
  change _ = claspOld (D.crossing i s) at h1
  change _ = claspOld (D.crossing i (s + 1)) at h2
  rw [crossingRotation_crossing, ← crossing_apply]
  rw [← h1, crossingRotation_crossing, crossing_apply, h2]

private lemma crossingRotation_insertClasp_A (s : Fin 4) :
    (D.insertClasp p q true hqp hqe).crossingRotation (claspA s) = claspA (s + 1) := by
  have h1 : (D.insertClasp p q true hqp hqe).halfEdge
      (crossingSlotEquiv (n + 2) ((Fin.last n).castSucc, s)) = claspA s := by
    rw [crossingSlotEquiv_succ_castSucc, crossingSlotEquiv_succ_last, toPDCode_insertClasp]
    exact D.toPDCode.insertClasp_crossing_castSucc_last p q true hqp hqe s
  have h2 : (D.insertClasp p q true hqp hqe).halfEdge
      (crossingSlotEquiv (n + 2) ((Fin.last n).castSucc, s + 1)) = claspA (s + 1) := by
    rw [crossingSlotEquiv_succ_castSucc, crossingSlotEquiv_succ_last, toPDCode_insertClasp]
    exact D.toPDCode.insertClasp_crossing_castSucc_last p q true hqp hqe (s + 1)
  rw [← h1, crossingRotation_crossing, crossing_apply, h2]

private lemma crossingRotation_insertClasp_C (s : Fin 4) :
    (D.insertClasp p q true hqp hqe).crossingRotation (claspC s) = claspC (s + 1) := by
  have h1 : (D.insertClasp p q true hqp hqe).halfEdge
      (crossingSlotEquiv (n + 2) (Fin.last (n + 1), s)) = claspC s := by
    rw [crossingSlotEquiv_succ_last, toPDCode_insertClasp]
    exact D.toPDCode.insertClasp_crossing_last p q true hqp hqe s
  have h2 : (D.insertClasp p q true hqp hqe).halfEdge
      (crossingSlotEquiv (n + 2) (Fin.last (n + 1), s + 1)) = claspC (s + 1) := by
    rw [crossingSlotEquiv_succ_last, toPDCode_insertClasp]
    exact D.toPDCode.insertClasp_crossing_last p q true hqp hqe (s + 1)
  rw [← h1, crossingRotation_crossing, crossing_apply, h2]

private lemma smoothingChoice_seifertState_insertClasp_castSucc_castSucc (i : Fin n) :
    (D.insertClasp p q true hqp hqe).smoothingChoice
        (D.insertClasp p q true hqp hqe).seifertState i.castSucc.castSucc =
      D.smoothingChoice D.seifertState i := by
  rw [smoothingChoice_seifertState, smoothingChoice_seifertState]
  have h0 : (D.insertClasp p q true hqp hqe).crossing i.castSucc.castSucc 0 =
      claspOld (D.crossing i 0) := by
    rw [crossing_apply, crossingSlotEquiv_succ_castSucc, crossingSlotEquiv_succ_castSucc,
      toPDCode_insertClasp]
    exact D.toPDCode.insertClasp_crossing_castSucc_castSucc p q true hqp hqe i 0
  have h1 : (D.insertClasp p q true hqp hqe).crossing i.castSucc.castSucc 1 =
      claspOld (D.crossing i 1) := by
    rw [crossing_apply, crossingSlotEquiv_succ_castSucc, crossingSlotEquiv_succ_castSucc,
      toPDCode_insertClasp]
    exact D.toPDCode.insertClasp_crossing_castSucc_castSucc p q true hqp hqe i 1
  rw [h0, h1, orientation_insertClasp_inl_inl, orientation_insertClasp_inl_inl]

private lemma smoothingTurn_seifertState_insertClasp_old (x : Fin (4 * n)) :
    (D.insertClasp p q true hqp hqe).smoothingTurn
        ((D.insertClasp p q true hqp hqe).smoothingChoice
          (D.insertClasp p q true hqp hqe).seifertState) (claspOld x) =
      claspOld (D.smoothingTurn (D.smoothingChoice D.seifertState) x) := by
  obtain ⟨y, rfl⟩ := D.halfEdge.surjective x
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
  have h1 := D.toPDCode.insertClasp_crossing_castSucc_castSucc p q true hqp hqe i s
  have h2 := D.toPDCode.insertClasp_crossing_castSucc_castSucc p q true hqp hqe i
    (slotSmoothing (D.smoothingChoice D.seifertState i) s)
  rw [← crossingSlotEquiv_succ_castSucc, ← crossingSlotEquiv_succ_castSucc] at h1 h2
  rw [← toPDCode_insertClasp] at h1 h2
  change _ = claspOld (D.crossing i s) at h1
  change _ = claspOld (D.crossing i (slotSmoothing (D.smoothingChoice D.seifertState i) s)) at h2
  rw [smoothingTurn_crossing, ← crossing_apply, ← h1, smoothingTurn_crossing,
    smoothingChoice_seifertState_insertClasp_castSucc_castSucc D p q hqp hqe i, crossing_apply,
    h2]

private lemma seifertCornerSwap_insertClasp_old (x : Fin (4 * n)) :
    (seifertCornerSwap (D.insertClasp p q true hqp hqe)) (claspOld x) =
      claspOld ((seifertCornerSwap D) x) := by
  apply (D.insertClasp p q true hqp hqe).crossingRotation.injective
  rw [seifertCornerSwap_apply, Perm.inv_def, Equiv.apply_symm_apply,
    (smoothingTurn_seifertState_insertClasp_old D) p q hqp hqe x,
    (crossingRotation_insertClasp_old D) p q hqp hqe,
    seifertCornerSwap_apply, Perm.inv_def, Equiv.apply_symm_apply]

private lemma isConnected_insertClasp
    (hconn : D.toPermutationTriple.IsConnected) :
    (D.insertClasp p q true hqp hqe).toPermutationTriple.IsConnected := by
  have hpq : q ∈ MulAction.orbit D.toPermutationTriple.monodromyGroup p := by
    obtain ⟨g, hg⟩ := hconn.isPretransitive.exists_smul_eq p q
    exact ⟨g, hg⟩
  have hcard1 : Nat.card D.toPermutationTriple.MonodromyOrbit = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b ↦ ?_⟩, ⟨Quotient.mk _ p⟩⟩
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        obtain ⟨g, hg⟩ := hconn.isPretransitive.exists_smul_eq y x
        exact Quotient.sound ⟨g, hg⟩
  have hcard' :
      Nat.card (D.insertClasp p q true hqp hqe).toPermutationTriple.MonodromyOrbit = 1 := by
    rw [toPDCode_insertClasp, D.toPDCode.card_monodromyOrbit_insertClasp p q true hqp hqe hpq,
      hcard1]
  have hsub : Subsingleton (D.insertClasp p q true hqp hqe).toPermutationTriple.MonodromyOrbit :=
    (Nat.card_eq_one_iff_unique.mp hcard').1
  rw [PermutationTriple.isConnected_iff]
  refine ⟨by omega, ⟨fun x y ↦ ?_⟩⟩
  have heq : (Quotient.mk _ y :
      (D.insertClasp p q true hqp hqe).toPermutationTriple.MonodromyOrbit) = Quotient.mk _ x :=
    Subsingleton.elim _ _
  exact Quotient.exact heq

private lemma card_crossingCircle_insertClasp_of_mk_ne
    (hc : (⟦p⟧ : D.CrossingCircle D.seifertState) ≠ ⟦q⟧) :
    Fintype.card ((D.insertClasp p q true hqp hqe).CrossingCircle
        (D.insertClasp p q true hqp hqe).seifertState) =
      Fintype.card (D.CrossingCircle D.seifertState) := by
  have h1 := D.card_seifertCircle_insertClasp_of_mk_ne p q true hqp hqe hc
  simp only [Fintype.card_sum, Fintype.card_fin] at h1
  have hcc : (D.insertClasp p q true hqp hqe).crossinglessComponentCount =
      D.crossinglessComponentCount := by
    simp [toPDCode_insertClasp]
  omega

private lemma exists_vogelMove_of_tgt_fork
    (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p)
    (hconn : D.toPermutationTriple.IsConnected) (hplanar : D.toPDCode.IsPlanar)
    (hp_ori : D.orientation p = true) (hq_ori : D.orientation q = false)
    (hface : D.face (D.edgePair.val p) = D.face q)
    (hc_ne : (⟦p⟧ : D.CrossingCircle D.seifertState) ≠ ⟦q⟧) :
    ∃ (D' : OrientedPDCode (n + 2)) (hconn' : D'.toPermutationTriple.IsConnected)
      (hplanar' : D'.toPDCode.IsPlanar),
      ReidemeisterEquiv D D' ∧
      D'.crossinglessComponentCount = D.crossinglessComponentCount ∧
      (seifertDefectCount D') hconn' hplanar' < (seifertDefectCount D) hconn hplanar := by
  classical
  let D' : OrientedPDCode (n + 2) := D.insertClasp p q true hqp hqe
  have hconn' : D'.toPermutationTriple.IsConnected := (isConnected_insertClasp D) p q hqp hqe hconn
  have hplanar' : D'.toPDCode.IsPlanar := by
    rw [toPDCode_insertClasp, D.toPDCode.isPlanar_insertClasp_iff p q true hqp hqe hface]
    exact hplanar
  have hreid : ReidemeisterEquiv D D' :=
    reidemeisterEquiv_insertClasp D p q true hqp hqe (Or.inl hface)
  have hcc : D'.crossinglessComponentCount = D.crossinglessComponentCount := by
    simp [D', toPDCode_insertClasp]
  refine ⟨D', hconn', hplanar', hreid, hcc, ?_⟩
  let _ : Fintype (SeifertRegion D) := Fintype.ofFinite _
  let _ : Fintype (SeifertRegion D') := Fintype.ofFinite _
  rw [(seifertDefectCount_eq D') hconn' hplanar', (seifertDefectCount_eq D) hconn hplanar]
  let T := (seifertRegionTree D) hconn hplanar
  let T' := (seifertRegionTree D') hconn' hplanar'
  let e₁ : D.CrossingCircle D.seifertState := ⟦p⟧
  let e₂ : D.CrossingCircle D.seifertState := ⟦q⟧
  have hne : e₁ ≠ e₂ := hc_ne
  let A : (SeifertRegion D) := (seifertRegion D) p
  let B : (SeifertRegion D) := (seifertRegion D) (D.edgePair.val q)
  let R : (SeifertRegion D) := (seifertRegion D) q
  have hR_ep : (seifertRegion D) (D.edgePair.val p) = R := (seifertRegion_eq_of_face_eq D) hface
  have hsrc1_eq : T.src e₁ = A := by simp [T, e₁, A, hp_ori]
  have htgt1_eq : T.tgt e₁ = R := by simp [T, e₁, hp_ori, hR_ep]
  have hsrc2_eq : T.src e₂ = B := by simp [T, e₂, B, hq_ori]
  have htgt2_eq : T.tgt e₂ = R := by simp [T, e₂, R, hq_ori]
  have htgt : T.tgt e₁ = T.tgt e₂ := htgt1_eq.trans htgt2_eq.symm
  have hAB : A ≠ B := by
    intro hEq
    have hadj : T.AdjWithout e₁ (T.src e₁) (T.tgt e₁) :=
      (T.adjWithout_iff e₁ _ _).mpr
        ⟨e₂, hne.symm, Or.inl ⟨by rw [hsrc2_eq, ← hEq, hsrc1_eq], htgt.symm⟩⟩
    exact T.not_reachWithout_src_tgt e₁ (by rw [T.reachWithout_def]; exact .single hadj)
  -- Orientations of the 8 new darts in D'.
  have hori_A : ∀ s : Fin 4, D'.orientation (claspA s) = ![false, true, true, false] s := by
    intro s
    simp [D', hp_ori, hq_ori]
  have hori_C : ∀ s : Fin 4, D'.orientation (claspC s) = ![true, false, false, true] s := by
    intro s
    simp [D', hp_ori, hq_ori]
  -- Edge pairs of the 8 new darts and the 4 cut old darts.
  have hep_A0 : D'.edgePair.val (claspA 0) = claspOld p := by
    simp [D', toPDCode_insertClasp]
  have hep_A1 : D'.edgePair.val (claspA 1) = claspOld q := by
    simp [D', toPDCode_insertClasp]
  have hep_A2 : D'.edgePair.val (claspA 2) = claspC 1 := by
    simp [D', toPDCode_insertClasp]
  have hep_A3 : D'.edgePair.val (claspA 3) = claspC 0 := by
    simp [D', toPDCode_insertClasp]
  have hep_C0 : D'.edgePair.val (claspC 0) = claspA 3 := by
    simp [D', toPDCode_insertClasp]
  have hep_C1 : D'.edgePair.val (claspC 1) = claspA 2 := by
    simp [D', toPDCode_insertClasp]
  have hep_C2 : D'.edgePair.val (claspC 2) = claspOld (D.edgePair.val q) := by
    simp [D', toPDCode_insertClasp]
  have hep_C3 : D'.edgePair.val (claspC 3) = claspOld (D.edgePair.val p) := by
    simp [D', toPDCode_insertClasp]
  have hep_p : D'.edgePair.val (claspOld p) = claspA 0 := by
    simp [D', toPDCode_insertClasp]
  have hep_q : D'.edgePair.val (claspOld q) = claspA 1 := by
    simp [D', toPDCode_insertClasp]
  have hep_ep : D'.edgePair.val (claspOld (D.edgePair.val p)) = claspC 3 := by
    simp [D', toPDCode_insertClasp]
  have hep_eq : D'.edgePair.val (claspOld (D.edgePair.val q)) = claspC 2 := by
    simp [D', toPDCode_insertClasp]
  -- Seifert corner swaps on the 8 new darts.
  have hswap_A0 : (seifertCornerSwap D') (claspA 0) = claspA 0 :=
    (seifertCornerSwap_eq_self_of_orientation_ne D') (by
      rw [(crossingRotation_insertClasp_A D) p q hqp hqe, hori_A, hori_A]; decide)
  have hswap_A1 : (seifertCornerSwap D') (claspA 1) = claspA 3 := by
    rw [(seifertCornerSwap_eq_crossingRotation_sq_of_orientation_eq D') (by
      rw [(crossingRotation_insertClasp_A D) p q hqp hqe, hori_A, hori_A]; decide),
      (crossingRotation_insertClasp_A D) p q hqp hqe,
      (crossingRotation_insertClasp_A D) p q hqp hqe]
    rfl
  have hswap_A2 : (seifertCornerSwap D') (claspA 2) = claspA 2 :=
    (seifertCornerSwap_eq_self_of_orientation_ne D') (by
      rw [(crossingRotation_insertClasp_A D) p q hqp hqe, hori_A, hori_A]; decide)
  have hswap_A3 : (seifertCornerSwap D') (claspA 3) = claspA 1 := by
    rw [(seifertCornerSwap_eq_crossingRotation_sq_of_orientation_eq D') (by
      rw [(crossingRotation_insertClasp_A D) p q hqp hqe, hori_A, hori_A]; decide),
      (crossingRotation_insertClasp_A D) p q hqp hqe,
      (crossingRotation_insertClasp_A D) p q hqp hqe]
    rfl
  have hswap_C0 : (seifertCornerSwap D') (claspC 0) = claspC 0 :=
    (seifertCornerSwap_eq_self_of_orientation_ne D') (by
      rw [(crossingRotation_insertClasp_C D) p q hqp hqe, hori_C, hori_C]; decide)
  have hswap_C1 : (seifertCornerSwap D') (claspC 1) = claspC 3 := by
    rw [(seifertCornerSwap_eq_crossingRotation_sq_of_orientation_eq D') (by
      rw [(crossingRotation_insertClasp_C D) p q hqp hqe, hori_C, hori_C]; decide),
      (crossingRotation_insertClasp_C D) p q hqp hqe,
      (crossingRotation_insertClasp_C D) p q hqp hqe]
    rfl
  have hswap_C2 : (seifertCornerSwap D') (claspC 2) = claspC 2 :=
    (seifertCornerSwap_eq_self_of_orientation_ne D') (by
      rw [(crossingRotation_insertClasp_C D) p q hqp hqe, hori_C, hori_C]; decide)
  have hswap_C3 : (seifertCornerSwap D') (claspC 3) = claspC 1 := by
    rw [(seifertCornerSwap_eq_crossingRotation_sq_of_orientation_eq D') (by
      rw [(crossingRotation_insertClasp_C D) p q hqp hqe, hori_C, hori_C]; decide),
      (crossingRotation_insertClasp_C D) p q hqp hqe,
      (crossingRotation_insertClasp_C D) p q hqp hqe]
    rfl
  -- Smoothing turns on the new darts needed for circle equivalences.
  have hsm_A0 : D'.smoothingTurn (D'.smoothingChoice D'.seifertState) (claspA 0) = claspA 1 := by
    have h := congrArg D'.crossingRotation hswap_A0
    rw [seifertCornerSwap_apply, Perm.inv_def, Equiv.apply_symm_apply,
      (crossingRotation_insertClasp_A D) p q hqp hqe 0] at h
    exact h
  have hsm_A2 : D'.smoothingTurn (D'.smoothingChoice D'.seifertState) (claspA 2) = claspA 3 := by
    have h := congrArg D'.crossingRotation hswap_A2
    rw [seifertCornerSwap_apply, Perm.inv_def, Equiv.apply_symm_apply,
      (crossingRotation_insertClasp_A D) p q hqp hqe 2] at h
    exact h
  have hsm_C2 : D'.smoothingTurn (D'.smoothingChoice D'.seifertState) (claspC 2) = claspC 3 := by
    have h := congrArg D'.crossingRotation hswap_C2
    rw [seifertCornerSwap_apply, Perm.inv_def, Equiv.apply_symm_apply,
      (crossingRotation_insertClasp_C D) p q hqp hqe 2] at h
    exact h
  -- Step 1: Build the vertex surgery map via the inverse map `g : Fin (4*(n+2)) → V_surgered`.
  let V_surg := Option {v : (SeifertRegion D) // v ≠ B}
  let q_abs : (SeifertRegion D) → V_surg := fun v ↦
    if h : v = B then some ⟨A, hAB⟩ else some ⟨v, h⟩
  have hq_abs_A : q_abs A = some ⟨A, hAB⟩ := by simp [q_abs, hAB]
  have hq_abs_B : q_abs B = q_abs A := by simp [q_abs, hq_abs_A]
  let gRaw : (Fin (4 * n) ⊕ Fin 4) ⊕ Fin 4 → V_surg
    | .inl (.inl x) => q_abs ((seifertRegion D) x)
    | .inl (.inr s) => ![q_abs R, q_abs A, none, q_abs A] s
    | .inr s => ![none, q_abs A, q_abs R, q_abs A] s
  let g : Fin (4 * (n + 2)) → V_surg := fun z ↦ gRaw ((claspEquiv n).symm z)
  have hg_old : ∀ x, g (claspOld x) = q_abs ((seifertRegion D) x) := fun x ↦ by
    simp [g, gRaw, ← claspEquiv_inl_inl]
  have hg_A : ∀ s, g (claspA s) = ![q_abs R, q_abs A, none, q_abs A] s := fun s ↦ by
    simp [g, gRaw, ← claspEquiv_inl_inr]
  have hg_C : ∀ s, g (claspC s) = ![none, q_abs A, q_abs R, q_abs A] s := fun s ↦ by
    simp [g, gRaw, ← claspEquiv_inr]
  have hg_face : ∀ z, g (D'.facePerm z) = g z := by
    intro z
    obtain ⟨w, rfl⟩ := (claspEquiv n).surjective z
    rcases w with (x | s) | s
    · rw [claspEquiv_inl_inl, facePerm_apply, (crossingRotation_insertClasp_old D) p q hqp hqe x]
      by_cases h1 : D.crossingRotation x = p
      · have hreg : (seifertRegion D) x = R := by
          rw [← (seifertRegion_facePerm D) x, facePerm_apply, h1, hR_ep]
        rw [h1, hep_p, hg_A 0, hg_old, hreg]; rfl
      · by_cases h2 : D.crossingRotation x = D.edgePair.val p
        · have hreg : (seifertRegion D) x = A := by
            rw [← (seifertRegion_facePerm D) x, facePerm_apply, h2, D.edgePair.apply_apply]
          rw [h2, hep_ep, hg_C 3, hg_old, hreg]; rfl
        · by_cases h3 : D.crossingRotation x = q
          · have hreg : (seifertRegion D) x = B := by
              rw [← (seifertRegion_facePerm D) x, facePerm_apply, h3]
            rw [h3, hep_q, hg_A 1, hg_old, hreg, hq_abs_B]; rfl
          · by_cases h4 : D.crossingRotation x = D.edgePair.val q
            · have hreg : (seifertRegion D) x = R := by
                rw [← (seifertRegion_facePerm D) x, facePerm_apply, h4, D.edgePair.apply_apply]
              rw [h4, hep_eq, hg_C 2, hg_old, hreg]; rfl
            · have hep' : D'.edgePair.val (claspOld (D.crossingRotation x)) =
                  claspOld (D.facePerm x) := by
                rw [facePerm_apply]
                simpa [D', toPDCode_insertClasp] using
                  D.toPDCode.insertClasp_edgePair_inl_inl_of_ne p q true hqp hqe h1 h2 h3 h4
              rw [hep', hg_old, hg_old, (seifertRegion_facePerm D)]
    · rw [claspEquiv_inl_inr, facePerm_apply, (crossingRotation_insertClasp_A D) p q hqp hqe s]
      fin_cases s
      · exact (by rw [show (0 : Fin 4) + 1 = 1 by decide, hep_A1, hg_old, hg_A 0]; rfl :
          g (D'.edgePair.val (claspA (0 + 1))) = g (claspA 0))
      · exact (by rw [show (1 : Fin 4) + 1 = 2 by decide, hep_A2, hg_C 1, hg_A 1]; rfl :
          g (D'.edgePair.val (claspA (1 + 1))) = g (claspA 1))
      · exact (by rw [show (2 : Fin 4) + 1 = 3 by decide, hep_A3, hg_C 0, hg_A 2]; rfl :
          g (D'.edgePair.val (claspA (2 + 1))) = g (claspA 2))
      · exact (by rw [show (3 : Fin 4) + 1 = 0 by decide, hep_A0, hg_old, hg_A 3]; rfl :
          g (D'.edgePair.val (claspA (3 + 1))) = g (claspA 3))
    · rw [claspEquiv_inr, facePerm_apply, (crossingRotation_insertClasp_C D) p q hqp hqe s]
      fin_cases s
      · exact (by rw [show (0 : Fin 4) + 1 = 1 by decide, hep_C1, hg_A 2, hg_C 0]; rfl :
          g (D'.edgePair.val (claspC (0 + 1))) = g (claspC 0))
      · exact (by
          rw [show (1 : Fin 4) + 1 = 2 by decide, hep_C2, hg_old, hg_C 1]
          exact hq_abs_B :
          g (D'.edgePair.val (claspC (1 + 1))) = g (claspC 1))
      · exact (by rw [show (2 : Fin 4) + 1 = 3 by decide, hep_C3, hg_old, hg_C 2, hR_ep]; rfl :
          g (D'.edgePair.val (claspC (2 + 1))) = g (claspC 2))
      · exact (by rw [show (3 : Fin 4) + 1 = 0 by decide, hep_C0, hg_A 3, hg_C 3]; rfl :
          g (D'.edgePair.val (claspC (3 + 1))) = g (claspC 3))
  have hswap_A : ∀ s : Fin 4,
      (seifertCornerSwap D') (claspA s) = claspA (![0, 3, 2, 1] s) := by
    intro s; fin_cases s
    · exact hswap_A0
    · exact hswap_A1
    · exact hswap_A2
    · exact hswap_A3
  have hswap_C : ∀ s : Fin 4,
      (seifertCornerSwap D') (claspC s) = claspC (![0, 3, 2, 1] s) := by
    intro s; fin_cases s
    · exact hswap_C0
    · exact hswap_C1
    · exact hswap_C2
    · exact hswap_C3
  have hg_swap : ∀ z, g ((seifertCornerSwap D') z) = g z := by
    intro z
    obtain ⟨w, rfl⟩ := (claspEquiv n).surjective z
    rcases w with (x | s) | s
    · rw [claspEquiv_inl_inl, (seifertCornerSwap_insertClasp_old D) p q hqp hqe x,
        hg_old, hg_old, (seifertRegion_seifertCornerSwap D)]
    · rw [claspEquiv_inl_inr, hswap_A s, hg_A, hg_A]
      fin_cases s <;> rfl
    · rw [claspEquiv_inr, hswap_C s, hg_C, hg_C]
      fin_cases s <;> rfl
  have hg_state : ∀ z, g (D'.statePerm D'.seifertState z) = g z := by
    intro z
    have hprod : D'.statePerm D'.seifertState z = (seifertCornerSwap D') (D'.facePerm⁻¹ z) := by
      have h1 := (seifertPermTriple D').product_eq_one
      have h2 : D'.statePerm D'.seifertState = (seifertCornerSwap D') * D'.facePerm⁻¹ := by
        rw [← (seifertCornerSwap_inv D')]
        simpa only [seifertPermTriple_σ0, seifertPermTriple_σ1, seifertPermTriple_σinf,
          one_mul] using (eq_inv_mul_of_mul_eq (eq_mul_inv_of_mul_eq h1))
      simp [h2]
    rw [hprod, hg_swap]
    have hinv := hg_face (D'.facePerm⁻¹ z)
    simpa only [Perm.inv_def, Equiv.apply_symm_apply] using hinv.symm
  let gBarRaw : (SeifertRegion D') → V_surg :=
    Quotient.lift g fun x y hxy ↦ by
      obtain ⟨⟨γ, hγ⟩, hγy⟩ := hxy
      have hγy' : γ y = x := hγy
      rw [← hγy']
      exact (seifertPermTriple D').apply_eq_of_mem_monodromyGroup
        (by simpa only [seifertPermTriple_σ0] using hg_face)
        (by simpa only [seifertPermTriple_σ1] using hg_state) hγ y
  let gBar : (SeifertRegion D') → V_surg := fun v ↦
    gBarRaw (((seifertRegionQuotEquiv D') hconn').symm v)
  have hgBar_mk : ∀ z, gBar ((seifertRegion D') z) = g z := fun z ↦ by
    change gBarRaw (((seifertRegionQuotEquiv D') hconn').symm
      ((seifertRegionQuotEquiv D') hconn' (Quotient.mk _ z))) = g z
    rw [Equiv.symm_apply_apply]
    rfl
  have hgBar_surj : Function.Surjective gBar := by
    intro v
    cases v with
    | none =>
      refine ⟨(seifertRegion D') (claspA 2), ?_⟩
      rw [hgBar_mk, hg_A 2]; rfl
    | some u =>
      rcases u with ⟨u, hu⟩
      obtain ⟨x, rfl⟩ := (seifertRegion_surjective D) hconn u
      refine ⟨(seifertRegion D') (claspOld x), ?_⟩
      rw [hgBar_mk, hg_old]
      simp [q_abs, hu]
  have hcard_Vsurg : Fintype.card V_surg = Fintype.card (SeifertRegion D) := by
    simp only [V_surg, Fintype.card_option]
    have hc := Fintype.card_subtype_compl (fun v : (SeifertRegion D) ↦ v = B)
    have h1 : Fintype.card {v : (SeifertRegion D) // v = B} = 1 := Fintype.card_unique
    have hpos : 0 < Fintype.card (SeifertRegion D) := Fintype.card_pos_iff.mpr ⟨B⟩
    change Fintype.card {v : (SeifertRegion D) // ¬ v = B} + 1 = Fintype.card (SeifertRegion D)
    omega
  have hcard_circle :
      Fintype.card (D'.CrossingCircle D'.seifertState) =
        Fintype.card (D.CrossingCircle D.seifertState) :=
    (card_crossingCircle_insertClasp_of_mk_ne D) p q hqp hqe hc_ne
  have hcard_reg : Fintype.card (SeifertRegion D') = Fintype.card V_surg := by
    rw [(card_seifertRegion_eq D') hconn' hplanar', hcard_circle,
      ← (card_seifertRegion_eq D) hconn hplanar, hcard_Vsurg]
  let gEquiv : (SeifertRegion D') ≃ V_surg :=
    Equiv.ofBijective gBar ((Fintype.bijective_iff_surjective_and_card gBar).mpr
      ⟨hgBar_surj, hcard_reg⟩)
  let qV : (SeifertRegion D) → (SeifertRegion D') := fun v ↦ gEquiv.symm (q_abs v)
  let vNew : (SeifertRegion D') := gEquiv.symm none
  have hqV_mk : ∀ x : Fin (4 * n), qV ((seifertRegion D) x) = (seifertRegion D') (claspOld x) := by
    intro x
    apply gEquiv.injective
    simp only [qV, Equiv.apply_symm_apply]
    change q_abs ((seifertRegion D) x) = gBar ((seifertRegion D') (claspOld x))
    rw [hgBar_mk, hg_old]
  have hqV_merge : qV (T.src e₁) = qV (T.src e₂) := by
    rw [hsrc1_eq, hsrc2_eq]
    exact congrArg gEquiv.symm hq_abs_B.symm
  have hvNew : ∀ v, qV v ≠ vNew := by
    intro v h
    have h' := congrArg gEquiv h
    simp only [qV, vNew, Equiv.apply_symm_apply, q_abs] at h'
    split_ifs at h'
  -- Step 2: Build the edge bijection `eEquiv : D.CrossingCircle ≃ D'.CrossingCircle`.
  have hmk_pq : (⟦claspOld p⟧ : D'.CrossingCircle D'.seifertState) = ⟦claspOld q⟧ := by
    calc (⟦claspOld p⟧ : D'.CrossingCircle D'.seifertState)
        = ⟦D'.edgePair.val (claspOld p)⟧ := (CrossingCircle.mk_edgePair _).symm
      _ = ⟦claspA 0⟧ := by rw [hep_p]
      _ = ⟦D'.smoothingTurn (D'.smoothingChoice D'.seifertState) (claspA 0)⟧ :=
          (CrossingCircle.mk_smoothingTurn _).symm
      _ = ⟦claspA 1⟧ := by rw [hsm_A0]
      _ = ⟦D'.edgePair.val (claspA 1)⟧ := (CrossingCircle.mk_edgePair _).symm
      _ = ⟦claspOld q⟧ := by rw [hep_A1]
  have hmk_ep_eq : (⟦claspOld (D.edgePair.val p)⟧ : D'.CrossingCircle D'.seifertState) =
      ⟦claspOld (D.edgePair.val q)⟧ := by
    calc (⟦claspOld (D.edgePair.val p)⟧ : D'.CrossingCircle D'.seifertState)
        = ⟦D'.edgePair.val (claspOld (D.edgePair.val p))⟧ := (CrossingCircle.mk_edgePair _).symm
      _ = ⟦claspC 3⟧ := by rw [hep_ep]
      _ = ⟦claspC 2⟧ := by rw [← hsm_C2]; exact CrossingCircle.mk_smoothingTurn _
      _ = ⟦D'.edgePair.val (claspC 2)⟧ := (CrossingCircle.mk_edgePair _).symm
      _ = ⟦claspOld (D.edgePair.val q)⟧ := by rw [hep_C2]
  -- Walking along the cycle `e₁` avoids the cut edge `p — edgePair p`, so
  -- `⟦claspOld p⟧ = ⟦claspOld (edgePair p)⟧`.
  have hmk_p_ep : (⟦claspOld p⟧ : D'.CrossingCircle D'.seifertState) =
      ⟦claspOld (D.edgePair.val p)⟧ := by
    let τ : Perm (Fin (4 * n)) := (D.statePerm D.seifertState)⁻¹
    have hτ_apply : ∀ x,
        τ x = D.edgePair.val (D.smoothingTurn (D.smoothingChoice D.seifertState) x) :=
      fun x ↦ by
        rw [Perm.inv_eq_iff_eq, statePerm_apply, D.edgePair.apply_apply, smoothingTurn_apply_apply]
    have hτ_ori : ∀ j : ℕ, D.orientation ((τ ^ j) p) = true := by
      intro j
      induction j with
      | zero => exact hp_ori
      | succ j ih =>
        rw [pow_succ', Perm.mul_apply, hτ_apply, orientation_edgePair,
          orientation_smoothingTurn_seifertState, Bool.not_not, ih]
    have hτ_circ : ∀ j : ℕ, (⟦(τ ^ j) p⟧ : D.CrossingCircle D.seifertState) = e₁ := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ', Perm.mul_apply, hτ_apply, CrossingCircle.mk_edgePair,
          CrossingCircle.mk_smoothingTurn, ih]
    have hwalk : ∀ j : ℕ,
        (⟦claspOld p⟧ : D'.CrossingCircle D'.seifertState) = ⟦claspOld ((τ ^ j) p)⟧ ∨
        (⟦claspOld p⟧ : D'.CrossingCircle D'.seifertState) = ⟦claspOld (D.edgePair.val p)⟧ := by
      intro j
      induction j with
      | zero => exact Or.inl rfl
      | succ j ih =>
        rcases ih with hj | hdone
        · let x := (τ ^ j) p
          let s := D.smoothingTurn (D.smoothingChoice D.seifertState) x
          have hxs : (⟦claspOld x⟧ : D'.CrossingCircle D'.seifertState) = ⟦claspOld s⟧ := by
            rw [← (smoothingTurn_seifertState_insertClasp_old D) p q hqp hqe x]
            exact (CrossingCircle.mk_smoothingTurn _).symm
          by_cases hsep : s = D.edgePair.val p
          · exact Or.inr (hj.trans (hxs.trans (by rw [hsep])))
          · have hs_ori : D.orientation s = false := by
              rw [orientation_smoothingTurn_seifertState, hτ_ori j]; rfl
            have hs_circ : (⟦s⟧ : D.CrossingCircle D.seifertState) = e₁ := by
              rw [CrossingCircle.mk_smoothingTurn, hτ_circ j]
            have hsp : s ≠ p := fun h ↦ by rw [h, hp_ori] at hs_ori; cases hs_ori
            have hsq : s ≠ q := fun h ↦ hne (hs_circ.symm.trans (by rw [h]))
            have hseq : s ≠ D.edgePair.val q := fun h ↦ by
              have ho := D.orientation_edgePair q
              rw [hq_ori] at ho
              rw [h, ho] at hs_ori
              cases hs_ori
            have hep_s : D'.edgePair.val (claspOld s) = claspOld (D.edgePair.val s) := by
              simpa [D', toPDCode_insertClasp] using
                D.toPDCode.insertClasp_edgePair_inl_inl_of_ne p q true hqp hqe hsp hsep hsq hseq
            left
            rw [pow_succ', Perm.mul_apply, hτ_apply]
            exact hj.trans (hxs.trans ((CrossingCircle.mk_edgePair _).symm.trans (by rw [hep_s])))
        · exact Or.inr hdone
    have hord_pos : 0 < orderOf τ := orderOf_pos τ
    let k := orderOf τ - 1
    have hk_eq : k + 1 = orderOf τ := by omega
    have hstep_k : D.smoothingTurn (D.smoothingChoice D.seifertState) ((τ ^ k) p) =
        D.edgePair.val p := by
      have hpow : (τ ^ (k + 1)) p = p := by rw [hk_eq, pow_orderOf_eq_one]; rfl
      rw [pow_succ', Perm.mul_apply, hτ_apply] at hpow
      simpa only [D.edgePair.apply_apply] using congrArg D.edgePair.val hpow
    rcases hwalk k with hk | hdone
    · rw [hk, ← hstep_k, ← (smoothingTurn_seifertState_insertClasp_old D) p q hqp hqe]
      exact (CrossingCircle.mk_smoothingTurn _).symm
    · exact hdone
  have hmk_q_eq : (⟦claspOld q⟧ : D'.CrossingCircle D'.seifertState) =
      ⟦claspOld (D.edgePair.val q)⟧ :=
    hmk_pq.symm.trans (hmk_p_ep.trans hmk_ep_eq)
  let ιCircle : D.CrossingCircle D.seifertState → D'.CrossingCircle D'.seifertState :=
    Quotient.lift (fun x ↦ (⟦claspOld x⟧ : D'.CrossingCircle D'.seifertState)) fun a b hab ↦ by
      induction hab with
      | rel x y hxy =>
        rcases hxy with rfl | rfl
        · by_cases h1 : x = p
          · subst h1; exact hmk_p_ep
          · by_cases h2 : x = D.edgePair.val p
            · subst h2; rw [D.edgePair.apply_apply]; exact hmk_p_ep.symm
            · by_cases h3 : x = q
              · subst h3; exact hmk_q_eq
              · by_cases h4 : x = D.edgePair.val q
                · subst h4; rw [D.edgePair.apply_apply]; exact hmk_q_eq.symm
                · have hep' : D'.edgePair.val (claspOld x) = claspOld (D.edgePair.val x) := by
                    simpa [D', toPDCode_insertClasp] using
                      D.toPDCode.insertClasp_edgePair_inl_inl_of_ne p q true hqp hqe h1 h2 h3 h4
                  rw [← hep', CrossingCircle.mk_edgePair]
        · rw [← (smoothingTurn_seifertState_insertClasp_old D) p q hqp hqe x,
            CrossingCircle.mk_smoothingTurn]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  let fE : D.CrossingCircle D.seifertState → D'.CrossingCircle D'.seifertState := fun C ↦
    if C = e₂ then (⟦claspA 2⟧ : D'.CrossingCircle D'.seifertState) else ιCircle C
  have hfE_e1 : fE e₁ = (⟦claspOld p⟧ : D'.CrossingCircle D'.seifertState) :=
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))
  have hfE_e2 : fE e₂ = (⟦claspA 2⟧ : D'.CrossingCircle D'.seifertState) :=
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))
  have hfE_surj : Function.Surjective fE := by
    intro C'
    induction C' using Quotient.ind with
    | _ z =>
      obtain ⟨w, rfl⟩ := (claspEquiv n).surjective z
      rcases w with (x | s) | s
      · rw [claspEquiv_inl_inl]
        by_cases hx : (⟦x⟧ : D.CrossingCircle D.seifertState) = e₂
        · refine ⟨e₁, ?_⟩
          rw [hfE_e1, hmk_pq]
          exact (congrArg ιCircle hx).symm
        · exact ⟨⟦x⟧, ite_eq_right_iff.mpr (fun h ↦ False.elim (hx h))⟩
      · rw [claspEquiv_inl_inr]
        fin_cases s
        · exact ⟨e₁, (by rw [hfE_e1, ← hep_p, CrossingCircle.mk_edgePair] :
            fE e₁ = ⟦claspA 0⟧)⟩
        · exact ⟨e₁, (by rw [hfE_e1, hmk_pq, ← hep_q, CrossingCircle.mk_edgePair] :
            fE e₁ = ⟦claspA 1⟧)⟩
        · exact ⟨e₂, hfE_e2⟩
        · exact ⟨e₂, (by rw [hfE_e2, ← hsm_A2, CrossingCircle.mk_smoothingTurn] :
            fE e₂ = ⟦claspA 3⟧)⟩
      · rw [claspEquiv_inr]
        fin_cases s
        · exact ⟨e₂, (by
            rw [hfE_e2, ← hep_A3, CrossingCircle.mk_edgePair, ← hsm_A2,
              CrossingCircle.mk_smoothingTurn] : fE e₂ = ⟦claspC 0⟧)⟩
        · exact ⟨e₂, (by rw [hfE_e2, ← hep_A2, CrossingCircle.mk_edgePair] :
            fE e₂ = ⟦claspC 1⟧)⟩
        · exact ⟨e₁, (by
            rw [hfE_e1, hmk_p_ep, hmk_ep_eq, ← hep_eq, CrossingCircle.mk_edgePair] :
            fE e₁ = ⟦claspC 2⟧)⟩
        · exact ⟨e₁, (by rw [hfE_e1, hmk_p_ep, ← hep_ep, CrossingCircle.mk_edgePair] :
            fE e₁ = ⟦claspC 3⟧)⟩
  let eEquiv : D.CrossingCircle D.seifertState ≃ D'.CrossingCircle D'.seifertState :=
    Equiv.ofBijective fE ((Fintype.bijective_iff_surjective_and_card fE).mpr
      ⟨hfE_surj, hcard_circle.symm⟩)
  -- Step 3: Verify the 5 endpoint equations and invoke `defectCount_lt_of_vogelSurgery_tgt`.
  have hsrc1 : T'.src (eEquiv e₁) = qV (T.src e₁) := by
    change (seifertLeftRegion D') (fE e₁) = qV (T.src e₁)
    rw [hfE_e1, hsrc1_eq, (seifertLeftRegion_mk_of_true D') (claspOld p)
      (by rw [D.orientation_insertClasp_inl_inl p q true hqp hqe p, hp_ori]), hqV_mk]
  have htgt1 : T'.tgt (eEquiv e₁) = qV (T.tgt e₁) := by
    change (seifertRightRegion D') (fE e₁) = qV (T.tgt e₁)
    rw [hfE_e1, hmk_pq, htgt1_eq, (seifertRightRegion_mk_of_false D') (claspOld q)
      (by rw [D.orientation_insertClasp_inl_inl p q true hqp hqe q, hq_ori]), hqV_mk]
  have hsrc2 : T'.src (eEquiv e₂) = vNew := by
    change (seifertLeftRegion D') (fE e₂) = vNew
    rw [hfE_e2, (seifertLeftRegion_mk_of_true D') (claspA 2) (by rw [hori_A 2]; rfl)]
    apply gEquiv.injective
    simp only [vNew, Equiv.apply_symm_apply]
    change gBar ((seifertRegion D') (claspA 2)) = none
    rw [hgBar_mk, hg_A 2]; rfl
  have htgt2 : T'.tgt (eEquiv e₂) = qV (T.src e₁) := by
    change (seifertRightRegion D') (fE e₂) = qV (T.src e₁)
    rw [hfE_e2, hsrc1_eq, (seifertRightRegion_mk_of_true D') (claspA 2) (by rw [hori_A 2]; rfl),
      hep_A2]
    apply gEquiv.injective
    simp only [qV, Equiv.apply_symm_apply]
    change gBar ((seifertRegion D') (claspC 1)) = q_abs A
    rw [hgBar_mk, hg_C 1]; rfl
  have hother : ∀ e, e ≠ e₁ → e ≠ e₂ →
      T'.src (eEquiv e) = qV (T.src e) ∧ T'.tgt (eEquiv e) = qV (T.tgt e) := by
    intro e he1 he2
    induction e using Quotient.ind with
    | _ x =>
      have hxp : x ≠ p := fun h ↦ he1 (by rw [h])
      have hxep : x ≠ D.edgePair.val p := fun h ↦
        he1 (by rw [h, CrossingCircle.mk_edgePair])
      have hxq : x ≠ q := fun h ↦ he2 (by rw [h])
      have hxeq : x ≠ D.edgePair.val q := fun h ↦
        he2 (by rw [h, CrossingCircle.mk_edgePair])
      have hep' : D'.edgePair.val (claspOld x) = claspOld (D.edgePair.val x) := by
        simpa [D', toPDCode_insertClasp] using
          D.toPDCode.insertClasp_edgePair_inl_inl_of_ne p q true hqp hqe hxp hxep hxq hxeq
      have hori' : D'.orientation (claspOld x) = D.orientation x :=
        D.orientation_insertClasp_inl_inl p q true hqp hqe x
      have heval : eEquiv ⟦x⟧ = (⟦claspOld x⟧ : D'.CrossingCircle D'.seifertState) :=
        ite_eq_right_iff.mpr (fun h ↦ False.elim (he2 h))
      constructor
      · change (seifertLeftRegion D') (eEquiv ⟦x⟧) = qV ((seifertLeftRegion D) ⟦x⟧)
        rw [heval, seifertLeftRegion_mk, seifertLeftRegion_mk, hori', hep']
        cases D.orientation x <;> simp [hqV_mk]
      · change (seifertRightRegion D') (eEquiv ⟦x⟧) = qV ((seifertRightRegion D) ⟦x⟧)
        rw [heval, seifertRightRegion_mk, seifertRightRegion_mk, hori', hep']
        cases D.orientation x <;> simp [hqV_mk]
  exact FiniteDirectedTree.defectCount_lt_of_vogelSurgery_tgt T T' hne htgt eEquiv qV vNew
    hqV_merge hvNew hsrc1 htgt1 hsrc2 htgt2 hother

end ClaspSurgery

/-! ### Vogel's main theorem -/

/-- **Vogel's move**: every connected planar oriented PD-code with positive Seifert defect count
admits a Reidemeister-equivalent connected planar oriented PD-code with two additional crossings,
the same number of crossing-free components, and strictly smaller Seifert defect count. -/
theorem exists_vogelMove {n : ℕ} (D : OrientedPDCode n)
    (hconn : D.toPermutationTriple.IsConnected) (hplanar : D.toPDCode.IsPlanar)
    (hpos : 0 < (seifertDefectCount D) hconn hplanar) :
    ∃ (D' : OrientedPDCode (n + 2)) (hconn' : D'.toPermutationTriple.IsConnected)
      (hplanar' : D'.toPDCode.IsPlanar),
      ReidemeisterEquiv D D' ∧
      D'.crossinglessComponentCount = D.crossinglessComponentCount ∧
      (seifertDefectCount D') hconn' hplanar' < (seifertDefectCount D) hconn hplanar := by
  let _ : Fintype (SeifertRegion D) := Fintype.ofFinite _
  have hpos_tree : 0 < ((seifertRegionTree D) hconn hplanar).defectCount := by
    rwa [← (seifertDefectCount_eq D) hconn hplanar]
  rcases ((seifertRegionTree D) hconn hplanar).exists_fork_of_defectCount_pos hpos_tree with
    ⟨C₁, C₂, hC, hR⟩ | ⟨C₁, C₂, hC, hL⟩
  · obtain ⟨q₁, q₂, hq₁, hq₂, hface_q, hc_ne⟩ :=
      (exists_same_face_of_seifertRightRegion_eq D) hC hR
    let p := D.edgePair.val q₁
    let q := q₂
    have hp_ori : D.orientation p = true := by simp [p, hq₁]
    have hqp : q ≠ p := fun h ↦ by rw [show q₂ = p from h, hp_ori] at hq₂; cases hq₂
    have hqe : q ≠ D.edgePair.val p := fun h ↦ by
      rw [D.edgePair.apply_apply] at h
      exact hc_ne (by rw [← h])
    have hface : D.face (D.edgePair.val p) = D.face q := by
      simpa [p, q] using hface_q
    have hc_ne' : (⟦p⟧ : D.CrossingCircle D.seifertState) ≠ ⟦q⟧ := by
      simpa [p, q, CrossingCircle.mk_edgePair] using hc_ne
    exact (exists_vogelMove_of_tgt_fork D) p q hqp hqe hconn hplanar hp_ori hq₂ hface hc_ne'
  · -- Reduce a left-region fork to a right-region fork on `D.reverse`.
    have hconn_rev : D.reverse.toPermutationTriple.IsConnected := by rwa [reverse_toPDCode]
    have hplanar_rev : D.reverse.toPDCode.IsPlanar := by rwa [reverse_toPDCode]
    let C₁' := (revCircleEquiv D).symm C₁
    let C₂' := (revCircleEquiv D).symm C₂
    have hC' : C₁' ≠ C₂' := fun h ↦ hC ((revCircleEquiv D).symm.injective h)
    have hR' : (seifertRightRegion D.reverse) C₁' = (seifertRightRegion D.reverse) C₂' := by
      apply ((revRegionEquiv D) hconn).injective
      rw [(revRegionEquiv_seifertRightRegion D) hconn, (revRegionEquiv_seifertRightRegion D) hconn]
      simpa [C₁', C₂'] using hL
    obtain ⟨q₁, q₂, hq₁, hq₂, hface_q, hc_ne⟩ :=
      (exists_same_face_of_seifertRightRegion_eq D.reverse) hC' hR'
    let p := D.reverse.edgePair.val q₁
    let q := q₂
    have hp_ori : D.reverse.orientation p = true := by
      rw [show p = D.reverse.edgePair.val q₁ from rfl, orientation_edgePair, hq₁]; rfl
    have hqp : q ≠ p := fun h ↦ by rw [show q₂ = p from h, hp_ori] at hq₂; cases hq₂
    have hqe : q ≠ D.reverse.edgePair.val p := fun h ↦ by
      rw [D.reverse.edgePair.apply_apply] at h
      exact hc_ne (by rw [← h])
    have hface : D.reverse.face (D.reverse.edgePair.val p) = D.reverse.face q := by
      simpa [p, q] using hface_q
    have hc_ne' : (⟦p⟧ : D.reverse.CrossingCircle D.reverse.seifertState) ≠ ⟦q⟧ := by
      rw [show p = D.reverse.edgePair.val q₁ from rfl, CrossingCircle.mk_edgePair]
      exact hc_ne
    obtain ⟨D₁, hconn₁, hplanar₁, hreid₁, hcc₁, hdef₁⟩ :=
      (exists_vogelMove_of_tgt_fork D.reverse) p q hqp hqe hconn_rev hplanar_rev hp_ori hq₂
        hface hc_ne'
    have hconn₁_rev : D₁.reverse.toPermutationTriple.IsConnected := by rwa [reverse_toPDCode]
    have hplanar₁_rev : D₁.reverse.toPDCode.IsPlanar := by rwa [reverse_toPDCode]
    refine ⟨D₁.reverse, hconn₁_rev, hplanar₁_rev, ?_, ?_, ?_⟩
    · simpa [reverse_reverse] using hreid₁.reverse
    · simpa [reverse_toPDCode] using hcc₁
    · rw [(seifertDefectCount_reverse D₁) hconn₁ hplanar₁,
        ← (seifertDefectCount_reverse D) hconn hplanar]
      exact hdef₁

end PaperLib.OrientedPDCode
