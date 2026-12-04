module

public import PaperLib.KnotTheory.Khovanov.LadybugCoherence

import PaperLib.KnotTheory.Khovanov.LadybugBridge
import PaperLib.KnotTheory.Khovanov.LadybugCerts
import PaperLib.KnotTheory.Khovanov.LadybugLifts
import TauCeti.KnotTheory.PDCode.RotateCrossing

/-!
# Planar Two-Face Ladybug Dichotomy and Transport

This module classifies planar `2`-crossing ladybug configurations using the kernel-verified
certificate `check_n2_ladybug`, proves the general planar `2`-face ladybug dichotomy (crossing-order
independence of `pdLadybugMatch`), and establishes transport of `pdLadybugMatch` across
`ResolutionEquiv` and `resolveCrossing`.

## Main results

* `PaperLib.KhovanovHomotopy.pdCodeFaceFiber_subsingleton_or_rightTurnEval_bijective`: every
  planar `2`-face fiber is either a subsingleton or a planar ladybug configuration on which
  right-turn evaluations at both active crossings are bijective and induce the same bijection.
* `PaperLib.KhovanovHomotopy.pdLadybugMatch_eval_eq`: evaluation of `pdLadybugMatch` via either
  active crossing's right-turn slot on non-subsingleton fibers.
* `PaperLib.KhovanovHomotopy.pdLadybugMatch_transport`: equivariance of `pdLadybugMatch` under any
  `ResolutionEquiv` preserving the right-turn half-edge at one of the two active crossings.
* `PaperLib.KhovanovHomotopy.pdLadybugMatch_resolveCrossing`: commutation of `pdLadybugMatch` with
  `PDCode.resolveCrossing`.

## References

* R. Lipshitz and S. Sarkar, *A Khovanov stable homotopy type*, J. Amer. Math. Soc. 27 (2014),
  983–1042, Lemma 5.5 (doi:10.1090/s0894-0347-2014-00785-2).
* T. Lawson, R. Lipshitz, and S. Sarkar, *Khovanov homotopy type, Burnside category and products*,
  Geom. Topol. 24 (2020), 623–718, Prop. 6.1 (doi:10.2140/gt.2020.24.623).
-/

public section

noncomputable section

open Finset TauCeti TauCeti.PDCode TauCeti.Khovanov

namespace PaperLib.KhovanovHomotopy

private lemma resolutionEquiv_pdRightTurnEval {n m : ℕ} {D : PDCode n} {D' : PDCode m}
    (E : D.ResolutionEquiv D') (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    {S T U : Finset (Fin n)} (h : S ⋖ T) (h' : T ⋖ U) (c : Fin n)
    (hc_rt : E.halfEdgeEquiv (D.crossing c (pdRightTurnSlot D S c)) =
      D'.crossing (E.crossingEquiv c)
        (pdRightTurnSlot D' (S.map E.crossingEquiv.toEmbedding) (E.crossingEquiv c)))
    {lU : D.ResolvedCircle (cubeState U) → Bool}
    {lS : D.ResolvedCircle (cubeState S) → Bool}
    (q : PDCodeFaceFiber D hD h h' lU lS) :
    pdRightTurnEval D' hD' (covBy_map_equiv E.crossingEquiv h) (covBy_map_equiv E.crossingEquiv h')
      (E.crossingEquiv c) (resolutionEquivFaceFiberEquiv E hD hD' h h' lU lS q) =
      pdRightTurnEval D hD h h' c q := by
  rw [pdRightTurnEval_def, pdRightTurnEval_def, resolutionEquivFaceFiberEquiv_coe_apply]
  dsimp only [Function.comp_apply]
  have hmk : (E.smoothingEquiv (cubeState_map_equiv E.crossingEquiv T)).resolvedCircleCongr
      (.inl ⟦D.crossing c (pdRightTurnSlot D S c)⟧) =
      .inl ⟦D'.crossing (E.crossingEquiv c)
        (pdRightTurnSlot D' (S.map E.crossingEquiv.toEmbedding) (E.crossingEquiv c))⟧ := by
    rw [SmoothingEquiv.resolvedCircleCongr_inl, SmoothingEquiv.crossingCircleCongr_mk,
      E.smoothingEquiv_halfEdgeEquiv, hc_rt]
  rw [← hmk, Equiv.symm_apply_apply]

lemma card_crossingCircle_of_saddle_two {n : ℕ} (D : PDCode n)
    {S T : Finset (Fin n)} (h : S ⋖ T) {a : Fin n} (haS : a ∉ S) (hT : insert a S = T) :
    (#(D.circlesAt (cubeState S) a) = 2 →
      Fintype.card (D.CrossingCircle (cubeState S)) =
        Fintype.card (D.CrossingCircle (cubeState T)) + 1) ∧
    (#(D.circlesAt (cubeState T) a) = 2 →
      Fintype.card (D.CrossingCircle (cubeState T)) =
        Fintype.card (D.CrossingCircle (cubeState S)) + 1) := by
  have hst := cubeState_eq_of_covBy h haS (hT ▸ mem_insert_self a S)
  have hc := cubeState_ne_of_notMem_of_mem haS (hT ▸ mem_insert_self a S)
  have hsum : ∀ u : Fin n → Bool,
      Fintype.card (D.ResolvedCircle u) =
        Fintype.card (D.CrossingCircle u) + D.crossinglessComponentCount := fun u ↦ by
    simp [ResolvedCircle, Fintype.card_sum, Fintype.card_fin]
  constructor
  · intro hs
    have h1 := D.card_resolvedCircle_source_eq_target_add_one hst
      (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs) hs
    rw [hsum, hsum] at h1; omega
  · intro ht
    have hts : ∀ r, r ≠ a → cubeState T r = cubeState S r := fun r hr ↦ (hst r hr).symm
    have h1 := D.card_resolvedCircle_source_eq_target_add_one hts
      (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hts hc.symm ht) ht
    rw [hsum, hsum] at h1; omega

private lemma n2_ladybug_classification (D : PDCode 2) (hD : D.IsPlanar)
    (hh : D.halfEdge = 1) (ho : ∀ i, D.overPair i = true)
    {lU : D.ResolvedCircle (cubeState ({0, 1} : Finset (Fin 2))) → Bool}
    {lS : D.ResolvedCircle (cubeState (∅ : Finset (Fin 2))) → Bool}
    (h1 : (∅ : Finset (Fin 2)) ⋖ {0}) (h1' : ({0} : Finset (Fin 2)) ⋖ {0, 1})
    (h2 : (∅ : Finset (Fin 2)) ⋖ {1}) (h2' : ({1} : Finset (Fin 2)) ⋖ {0, 1})
    (hns : ¬ Subsingleton (PDCodeFaceFiber D hD h1 h1' lU lS)) :
    (edgePairsNat D = L0Pairs ∨ edgePairsNat D = L1Pairs) ∧
    #(D.circlesAt (cubeState ({0} : Finset (Fin 2))) 0) = 2 ∧
    #(D.circlesAt (cubeState ({1} : Finset (Fin 2))) 1) = 2 := by
  classical
  let _ : Fintype (PDCodeFaceFiber D hD h1 h1' lU lS) := Fintype.ofFinite _
  let _ : Fintype (PDCodeFaceFiber D hD h2 h2' lU lS) := Fintype.ofFinite _
  have hcard1 : 1 < Fintype.card (PDCodeFaceFiber D hD h1 h1' lU lS) := by
    by_contra hle; push Not at hle
    exact hns (Fintype.card_le_one_iff_subsingleton.1 hle)
  have hcard2 : 1 < Fintype.card (PDCodeFaceFiber D hD h2 h2' lU lS) := by
    rwa [← card_pdCodeFaceFiber_eq D hD h1 h1' h2 h2' lU lS]
  obtain ⟨q1, q2, hqne⟩ := Fintype.one_lt_card_iff.1 hcard1
  obtain ⟨r1, r2, hrne⟩ := Fintype.one_lt_card_iff.1 hcard2
  have h1_split : #(D.circlesAt (cubeState ({0} : Finset (Fin 2))) 0) = 2 := by
    have hst := cubeState_eq_of_covBy h1 (by decide : (0 : Fin 2) ∉ (∅ : Finset (Fin 2))) (by simp)
    have hc := cubeState_ne_of_notMem_of_mem (by decide : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)))
      (by simp : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)))
    rcases hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc with hm | hs
    · exact absurd (Subtype.ext (isKhovanovEdgeStep_merge_unique D hD h1 (by simp) (by simp) hm
        q1.2.1 q2.2.1)) hqne
    · exact hs
  have h1'_merge : #(D.circlesAt (cubeState ({0} : Finset (Fin 2))) 1) = 2 := by
    have hst := cubeState_eq_of_covBy h1' (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)))
      (by simp)
    have hc := cubeState_ne_of_notMem_of_mem (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)))
      (by simp : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)))
    rcases hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc with hm | hs
    · exact hm
    · exact absurd (Subtype.ext (isKhovanovEdgeStep_split_unique_src D hD h1'
        (by decide) (by ext x; simp [or_comm]) hs q1.2.2 q2.2.2)) hqne
  have h2_split : #(D.circlesAt (cubeState ({1} : Finset (Fin 2))) 1) = 2 := by
    have hst := cubeState_eq_of_covBy h2 (by decide : (1 : Fin 2) ∉ (∅ : Finset (Fin 2))) (by simp)
    have hc := cubeState_ne_of_notMem_of_mem (by decide : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)))
      (by simp : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)))
    rcases hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc with hm | hs
    · exact absurd (Subtype.ext (isKhovanovEdgeStep_merge_unique D hD h2 (by simp) (by simp) hm
        r1.2.1 r2.2.1)) hrne
    · exact hs
  have hcard_eq : ∀ S : Finset (Fin 2),
      Fintype.card (D.CrossingCircle (cubeState S)) =
        orbitCountNat 8 (statePerm2Nat (edgePairsNat D) (decide ((0 : Fin 2) ∉ S))
          (decide ((1 : Fin 2) ∉ S))) / 2 := fun S ↦ by
    have h2c := D.two_mul_card_crossingCircle (cubeState S)
    rw [orbitCount_eq_orbitCountNat (D.statePerm (cubeState S))
      (statePerm2Nat (edgePairsNat D) (decide ((0 : Fin 2) ∉ S)) (decide ((1 : Fin 2) ∉ S)))
      (fun x ↦ by
        rw [statePerm2_val_eq D hh ho (cubeState S) x]
        simp [cubeState_apply])] at h2c
    change 2 * Fintype.card (D.CrossingCircle (cubeState S)) =
      orbitCountNat 8 (statePerm2Nat (edgePairsNat D) (decide ((0 : Fin 2) ∉ S))
        (decide ((1 : Fin 2) ∉ S))) at h2c
    omega
  have hk10 : orbitCountNat 8 (statePerm2Nat (edgePairsNat D) false true) / 2 =
      orbitCountNat 8 (statePerm2Nat (edgePairsNat D) true true) / 2 + 1 := by
    have h := (card_crossingCircle_of_saddle_two D h1 (by simp) (by simp)).2 h1_split
    rw [hcard_eq {0}, hcard_eq ∅] at h; simpa using h
  have hk01 : orbitCountNat 8 (statePerm2Nat (edgePairsNat D) true false) / 2 =
      orbitCountNat 8 (statePerm2Nat (edgePairsNat D) true true) / 2 + 1 := by
    have h := (card_crossingCircle_of_saddle_two D h2 (by simp) (by simp)).2 h2_split
    rw [hcard_eq {1}, hcard_eq ∅] at h; simpa using h
  have hk11 : orbitCountNat 8 (statePerm2Nat (edgePairsNat D) false false) / 2 =
      orbitCountNat 8 (statePerm2Nat (edgePairsNat D) true true) / 2 := by
    have h := (card_crossingCircle_of_saddle_two D h1' (by decide)
      (by ext x; simp [or_comm])).1 h1'_merge
    rw [hcard_eq {0}, hcard_eq {0, 1}] at h
    have h1' : orbitCountNat 8 (statePerm2Nat (edgePairsNat D) false true) / 2 =
        orbitCountNat 8 (statePerm2Nat (edgePairsNat D) false false) / 2 + 1 := by
      simpa using h
    omega
  have hchk := (List.all_eq_true.1 check_n2_ladybug) (edgePairsNat D)
    (edgePairsNat_mem_genMatchingsNat D)
  rw [isPlanar2Nat_of_isPlanar D hh hD] at hchk
  simp only [↓reduceIte, hk10, hk01, hk11, beq_self_eq_true, Bool.and_self,
    Bool.or_eq_true, beq_iff_eq] at hchk
  exact ⟨hchk, h1_split, h2_split⟩

private lemma n2_split_fiber_eval {D : PDCode 2} (hD : D.IsPlanar)
    (hh : D.halfEdge = 1) (ho : ∀ i, D.overPair i = true)
    {T : Finset (Fin 2)} {a : Fin 2} (hT : insert a ∅ = T)
    (h1 : (∅ : Finset (Fin 2)) ⋖ T) (h1' : T ⋖ ({0, 1} : Finset (Fin 2)))
    {lU : D.ResolvedCircle (cubeState ({0, 1} : Finset (Fin 2))) → Bool}
    {lS : D.ResolvedCircle (cubeState (∅ : Finset (Fin 2))) → Bool}
    (hsplit : #(D.circlesAt (cubeState T) a) = 2)
    (hns : ¬ Subsingleton (PDCodeFaceFiber D hD h1 h1' lU lS)) :
    Function.Bijective (pdRightTurnEval D hD h1 h1' a (lU := lU) (lS := lS)) ∧
    ∀ q : PDCodeFaceFiber D hD h1 h1' lU lS,
      q.1 (.inl ⟦D.crossing a 2⟧) = !(pdRightTurnEval D hD h1 h1' a q) := by
  classical
  have haS : a ∉ (∅ : Finset (Fin 2)) := by simp
  have hst := cubeState_eq_of_covBy h1 haS (hT ▸ mem_insert_self a ∅)
  have hc := cubeState_ne_of_notMem_of_mem haS (hT ▸ mem_insert_self a ∅)
  have hts : ∀ r, r ≠ a → cubeState T r = cubeState (∅ : Finset (Fin 2)) r :=
    fun r hr ↦ (hst r hr).symm
  have hs1 := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hts hc.symm hsplit
  let base : D.ResolvedCircle (cubeState T) → Bool :=
    fun C ↦ lS (D.saddleResolvedCircleMap hts hs1 C)
  have hslot : pdRightTurnSlot D (∅ : Finset (Fin 2)) a = 0 := by
    have : D.smoothingChoice (cubeState (∅ : Finset (Fin 2))) a = true := by
      rw [D.smoothingChoice_of_true (by simp [cubeState_apply]), ho a]
    simp only [pdRightTurnSlot_def, this, ↓reduceIte]
  have hc02 : (Sum.inl ⟦D.crossing a 0⟧ : D.ResolvedCircle (cubeState T)) ≠
      .inl ⟦D.crossing a 2⟧ := fun heq ↦
    (D.card_circlesAt_eq_two_iff _ a).mp hsplit (Sum.inl.inj heq)
  have hlS0 : lS (.inl ⟦D.crossing a 0⟧) = false := by
    by_contra htr
    have htr' : lS (.inl ⟦D.crossing a 0⟧) = true := by
      cases hval : lS (.inl ⟦D.crossing a 0⟧) <;> simp_all
    apply hns; constructor; intro q1 q2; apply Subtype.ext
    have hq1 := (isKhovanovEdgeStep_iff_split D hD h1 haS hT hsplit lS q1.1).1 q1.2.1
    have hq2 := (isKhovanovEdgeStep_iff_split D hD h1 haS hT hsplit lS q2.1).1 q2.2.1
    simp only [htr', ↓reduceIte] at hq1 hq2
    exact hq1.trans hq2.symm
  have hbase0 : base (.inl ⟦D.crossing a 0⟧) = false := by
    change lS (D.saddleResolvedCircleMap hts hs1 (.inl ⟦D.crossing a 0⟧)) = false
    rw [(D.saddleResolvedCircleMap_eq_crossing_iff hts hs1 _).mpr (Or.inl rfl), hlS0]
  have hbase2 : base (.inl ⟦D.crossing a 2⟧) = false := by
    change lS (D.saddleResolvedCircleMap hts hs1 (.inl ⟦D.crossing a 2⟧)) = false
    rw [(D.saddleResolvedCircleMap_eq_crossing_iff hts hs1 _).mpr (Or.inr rfl), hlS0]
  have hform : ∀ q : PDCodeFaceFiber D hD h1 h1' lU lS,
      q.1 = Function.update base (.inl ⟦D.crossing a 0⟧) true ∨
      q.1 = Function.update base (.inl ⟦D.crossing a 2⟧) true := fun q ↦ by
    have hq := (isKhovanovEdgeStep_iff_split D hD h1 haS hT hsplit lS q.1).1 q.2.1
    rw [hlS0] at hq
    simpa [base] using hq
  have hnot : ∀ q : PDCodeFaceFiber D hD h1 h1' lU lS,
      q.1 (.inl ⟦D.crossing a 2⟧) = !(pdRightTurnEval D hD h1 h1' a q) := fun q ↦ by
    rw [pdRightTurnEval_def, hslot]
    rcases hform q with hq | hq
    · rw [hq, Function.update_self, Function.update_of_ne hc02.symm, hbase2]; rfl
    · rw [hq, Function.update_self, Function.update_of_ne hc02, hbase0]; rfl
  have hinj : Function.Injective (pdRightTurnEval D hD h1 h1' a (lU := lU) (lS := lS)) := by
    intro q1 q2 heq
    apply Subtype.ext
    rcases hform q1 with hq1 | hq1 <;> rcases hform q2 with hq2 | hq2
    · exact hq1.trans hq2.symm
    · exfalso
      rw [pdRightTurnEval_def, pdRightTurnEval_def, hslot, hq1, hq2, Function.update_self,
        Function.update_of_ne hc02, hbase0] at heq
      cases heq
    · exfalso
      rw [pdRightTurnEval_def, pdRightTurnEval_def, hslot, hq1, hq2, Function.update_self,
        Function.update_of_ne hc02, hbase0] at heq
      cases heq
    · exact hq1.trans hq2.symm
  have hsurj : Function.Surjective (pdRightTurnEval D hD h1 h1' a (lU := lU) (lS := lS)) := by
    let _ : Fintype (PDCodeFaceFiber D hD h1 h1' lU lS) := Fintype.ofFinite _
    have hle : Fintype.card (PDCodeFaceFiber D hD h1 h1' lU lS) ≤ 2 :=
      (Fintype.card_le_of_injective _ hinj).trans (by simp)
    have hgt : 1 < Fintype.card (PDCodeFaceFiber D hD h1 h1' lU lS) := by
      by_contra h1'; push Not at h1'
      exact hns (Fintype.card_le_one_iff_subsingleton.1 h1')
    exact (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp; omega⟩ |>.2
  exact ⟨⟨hinj, hsurj⟩, hnot⟩

private lemma n2_rightTurnEval_bijective_and_indep (D : PDCode 2) (hD : D.IsPlanar)
    (hh : D.halfEdge = 1) (ho : ∀ i, D.overPair i = true)
    {lU : D.ResolvedCircle (cubeState ({0, 1} : Finset (Fin 2))) → Bool}
    {lS : D.ResolvedCircle (cubeState (∅ : Finset (Fin 2))) → Bool}
    (h1 : (∅ : Finset (Fin 2)) ⋖ {0}) (h1' : ({0} : Finset (Fin 2)) ⋖ {0, 1})
    (h2 : (∅ : Finset (Fin 2)) ⋖ {1}) (h2' : ({1} : Finset (Fin 2)) ⋖ {0, 1})
    (hns : ¬ Subsingleton (PDCodeFaceFiber D hD h1 h1' lU lS)) :
    ∃ (hb10 : Function.Bijective (pdRightTurnEval D hD h1 h1' 0 (lU := lU) (lS := lS)))
      (hb20 : Function.Bijective (pdRightTurnEval D hD h2 h2' 0 (lU := lU) (lS := lS)))
      (hb11 : Function.Bijective (pdRightTurnEval D hD h1 h1' 1 (lU := lU) (lS := lS)))
      (hb21 : Function.Bijective (pdRightTurnEval D hD h2 h2' 1 (lU := lU) (lS := lS))),
      (Equiv.ofBijective _ hb10).trans (Equiv.ofBijective _ hb20).symm =
        (Equiv.ofBijective _ hb11).trans (Equiv.ofBijective _ hb21).symm := by
  classical
  let _ : Fintype (PDCodeFaceFiber D hD h1 h1' lU lS) := Fintype.ofFinite _
  let _ : Fintype (PDCodeFaceFiber D hD h2 h2' lU lS) := Fintype.ofFinite _
  have hns2 : ¬ Subsingleton (PDCodeFaceFiber D hD h2 h2' lU lS) := by
    intro hsub
    have hle1 : Fintype.card (PDCodeFaceFiber D hD h1 h1' lU lS) ≤ 1 := by
      rw [card_pdCodeFaceFiber_eq D hD h1 h1' h2 h2' lU lS]
      exact Fintype.card_le_one_iff_subsingleton.2 hsub
    exact hns (Fintype.card_le_one_iff_subsingleton.1 hle1)
  obtain ⟨hcls, hsp0, hsp1⟩ := n2_ladybug_classification D hD hh ho h1 h1' h2 h2' hns
  obtain ⟨hb10, hnot1⟩ := n2_split_fiber_eval hD hh ho (a := 0) (by simp) h1 h1' hsp0 hns
  obtain ⟨hb21, hnot2⟩ := n2_split_fiber_eval hD hh ho (a := 1) (by simp) h2 h2' hsp1 hns2
  have hslot : ∀ i : Fin 2, pdRightTurnSlot D (∅ : Finset (Fin 2)) i = 0 := fun i ↦ by
    have : D.smoothingChoice (cubeState (∅ : Finset (Fin 2))) i = true := by
      rw [D.smoothingChoice_of_true (by simp [cubeState_apply]), ho i]
    simp only [pdRightTurnSlot_def, this, ↓reduceIte]
  have hcr : ∀ (i : Fin 2) (s : Fin 4), D.crossing i s = ⟨s.val + 4 * i.val, by omega⟩ := by
    intro i s; apply Fin.ext
    rw [D.crossing_apply, hh, Equiv.Perm.one_apply, crossingSlotEquiv_apply_val]
  have hcirc_edge : ∀ (u : Fin 2 → Bool) (x : Fin 8),
      (⟦D.edgePair.val x⟧ : D.CrossingCircle u) = ⟦x⟧ := fun u x ↦
    (Quotient.sound (Relation.EqvGen.rel x (D.edgePair.val x) (Or.inl rfl))).symm
  rcases hcls with hL0 | hL1
  · have he04 : D.edgePair.val ⟨0, by omega⟩ = ⟨4, by omega⟩ := by
      apply Fin.ext
      have h := pairLookupNat_edgePairsNat D ⟨0, by omega⟩
      rw [hL0] at h; simpa [L0Pairs_def] using h.symm
    have hq04 : ∀ u : Fin 2 → Bool,
        (⟦D.crossing 1 0⟧ : D.CrossingCircle u) = ⟦D.crossing 0 0⟧ := fun u ↦ by
      rw [hcr 0 0, hcr 1 0]; simpa [← he04] using hcirc_edge u ⟨0, by omega⟩
    have he1 : pdRightTurnEval D hD h1 h1' 1 (lU := lU) (lS := lS) =
        pdRightTurnEval D hD h1 h1' 0 (lU := lU) (lS := lS) := by
      funext q; rw [pdRightTurnEval_def, pdRightTurnEval_def, hslot 0, hslot 1, hq04]
    have he2 : pdRightTurnEval D hD h2 h2' 0 (lU := lU) (lS := lS) =
        pdRightTurnEval D hD h2 h2' 1 (lU := lU) (lS := lS) := by
      funext q; rw [pdRightTurnEval_def, pdRightTurnEval_def, hslot 0, hslot 1, hq04]
    refine ⟨hb10, he2 ▸ hb21, he1 ▸ hb10, hb21, ?_⟩
    apply Equiv.ext
    intro q
    apply (he2 ▸ hb21).1
    simp only [Equiv.trans_apply, Equiv.ofBijective_apply]
    have hL := Equiv.ofBijective_apply_symm_apply _ (he2 ▸ hb21) (pdRightTurnEval D hD h1 h1' 0 q)
    have hR := congrFun he2 ((Equiv.ofBijective _ hb21).symm (pdRightTurnEval D hD h1 h1' 1 q))
    rw [hL, hR, Equiv.ofBijective_apply_symm_apply _ hb21, he1]
  · have he06 : D.edgePair.val ⟨0, by omega⟩ = ⟨6, by omega⟩ := by
      apply Fin.ext
      have h := pairLookupNat_edgePairsNat D ⟨0, by omega⟩
      rw [hL1] at h; simpa [L1Pairs_def] using h.symm
    have he24 : D.edgePair.val ⟨2, by omega⟩ = ⟨4, by omega⟩ := by
      apply Fin.ext
      have h := pairLookupNat_edgePairsNat D ⟨2, by omega⟩
      rw [hL1] at h; simpa [L1Pairs_def] using h.symm
    have he1 : pdRightTurnEval D hD h1 h1' 1 (lU := lU) (lS := lS) =
        Bool.not ∘ pdRightTurnEval D hD h1 h1' 0 (lU := lU) (lS := lS) := by
      funext q
      have hq42 : (⟦D.crossing 1 0⟧ : D.CrossingCircle (cubeState ({0} : Finset (Fin 2)))) =
          ⟦D.crossing 0 2⟧ := by
        rw [hcr 1 0, hcr 0 2]; simpa [← he24] using hcirc_edge _ ⟨2, by omega⟩
      change q.1 (.inl ⟦D.crossing 1 (pdRightTurnSlot D ∅ 1)⟧) = !(pdRightTurnEval D hD h1 h1' 0 q)
      rw [hslot 1, hq42, hnot1 q]
    have he2 : pdRightTurnEval D hD h2 h2' 0 (lU := lU) (lS := lS) =
        Bool.not ∘ pdRightTurnEval D hD h2 h2' 1 (lU := lU) (lS := lS) := by
      funext q
      have hq06 : (⟦D.crossing 0 0⟧ : D.CrossingCircle (cubeState ({1} : Finset (Fin 2)))) =
          ⟦D.crossing 1 2⟧ := by
        rw [hcr 0 0, hcr 1 2]
        exact (hcirc_edge _ ⟨0, by omega⟩).symm.trans (by rw [he06]; rfl)
      change q.1 (.inl ⟦D.crossing 0 (pdRightTurnSlot D ∅ 0)⟧) = !(pdRightTurnEval D hD h2 h2' 1 q)
      rw [hslot 0, hq06, hnot2 q]
    have hnot_bij : Function.Bijective Bool.not :=
      ⟨fun a b h ↦ by cases a <;> cases b <;> simp_all, fun b ↦ ⟨!b, by cases b <;> rfl⟩⟩
    have hb11 : Function.Bijective (pdRightTurnEval D hD h1 h1' 1 (lU := lU) (lS := lS)) :=
      he1 ▸ hnot_bij.comp hb10
    have hb20 : Function.Bijective (pdRightTurnEval D hD h2 h2' 0 (lU := lU) (lS := lS)) :=
      he2 ▸ hnot_bij.comp hb21
    refine ⟨hb10, hb20, hb11, hb21, ?_⟩
    apply Equiv.ext
    intro q
    apply hb20.1
    simp only [Equiv.trans_apply, Equiv.ofBijective_apply]
    have hleft : pdRightTurnEval D hD h2 h2' 0
        ((Equiv.ofBijective _ hb20).symm (pdRightTurnEval D hD h1 h1' 0 q)) =
        pdRightTurnEval D hD h1 h1' 0 q :=
      Equiv.ofBijective_apply_symm_apply _ _ _
    have hright : pdRightTurnEval D hD h2 h2' 0
        ((Equiv.ofBijective _ hb21).symm (pdRightTurnEval D hD h1 h1' 1 q)) =
        !(pdRightTurnEval D hD h1 h1' 1 q) := by
      have h2' := congrFun he2 ((Equiv.ofBijective _ hb21).symm (pdRightTurnEval D hD h1 h1' 1 q))
      rw [h2', Function.comp_apply, Equiv.ofBijective_apply_symm_apply _ hb21]
    have h1' := congrFun he1 q
    rw [hleft, hright, h1', Function.comp_apply, Bool.not_not]

private lemma exists_resolveCrossingVertex_face {n : ℕ} {S T₁ T₂ U : Finset (Fin (n + 1))}
    (h₁ : S ⋖ T₁) (h₁' : T₁ ⋖ U) (h₂ : S ⋖ T₂) (h₂' : T₂ ⋖ U)
    {c₁ c₂ c : Fin (n + 1)} (hc₁S : c₁ ∉ S) (hT₁ : insert c₁ S = T₁)
    (hc₂S : c₂ ∉ S) (hT₂ : insert c₂ S = T₂) (hTne : T₁ ≠ T₂)
    (hc1 : c ≠ c₁) (hc2 : c ≠ c₂) :
    ∃ (t : Bool) (S₀ T₁₀ T₂₀ U₀ : Finset (Fin n)) (i₁ i₂ : Fin n)
      (_ : S₀ ⋖ T₁₀) (_ : T₁₀ ⋖ U₀) (_ : S₀ ⋖ T₂₀) (_ : T₂₀ ⋖ U₀),
      resolveCrossingVertex c t S₀ = S ∧
      resolveCrossingVertex c t T₁₀ = T₁ ∧
      resolveCrossingVertex c t T₂₀ = T₂ ∧
      resolveCrossingVertex c t U₀ = U ∧
      c.succAbove i₁ = c₁ ∧ c.succAbove i₂ = c₂ ∧
      i₁ ∉ S₀ ∧ insert i₁ S₀ = T₁₀ ∧ i₂ ∉ S₀ ∧ insert i₂ S₀ = T₂₀ ∧ T₁₀ ≠ T₂₀ := by
  classical
  obtain ⟨i₁, hi₁⟩ := Fin.exists_succAbove_eq hc1.symm
  obtain ⟨i₂, hi₂⟩ := Fin.exists_succAbove_eq hc2.symm
  let t : Bool := !decide (c ∈ S)
  let S₀ : Finset (Fin n) := S.preimage c.succAbove (c.succAbove_right_injective.injOn)
  have hS₀ : resolveCrossingVertex c t S₀ = S := by
    ext x
    by_cases hx : x = c
    · subst hx; simp [mem_resolveCrossingVertex_self_iff, t]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx
      simp [succAbove_mem_resolveCrossingVertex_iff, S₀]
  have hi₁S : i₁ ∉ S₀ := by simpa [S₀, hi₁] using hc₁S
  have hi₂S : i₂ ∉ S₀ := by simpa [S₀, hi₂] using hc₂S
  have hi12 : i₁ ≠ i₂ := fun heq ↦ hTne (hT₁.symm.trans (by rw [← hi₁, heq, hi₂, hT₂]))
  let T₁₀ := insert i₁ S₀
  let T₂₀ := insert i₂ S₀
  let U₀ := insert i₂ T₁₀
  have hT₁₀ : resolveCrossingVertex c t T₁₀ = T₁ := by
    rw [← hT₁, ← hS₀, ← hi₁]; exact resolveCrossingVertex_insert c t S₀ i₁
  have hT₂₀ : resolveCrossingVertex c t T₂₀ = T₂ := by
    rw [← hT₂, ← hS₀, ← hi₂]; exact resolveCrossingVertex_insert c t S₀ i₂
  have hU₀ : resolveCrossingVertex c t U₀ = U := by
    have hU : T₁ ∪ T₂ = U := union_eq_of_covBy_ne h₁ h₂ h₁' h₂' hTne
    change resolveCrossingVertex c t (insert i₂ T₁₀) = U
    rw [resolveCrossingVertex_insert, hi₂, hT₁₀, ← hU, ← hT₁, ← hT₂]
    ext x; simp [or_left_comm]
  have hg₁ : S₀ ⋖ T₁₀ := covBy_insert hi₁S
  have hg₂ : S₀ ⋖ T₂₀ := covBy_insert hi₂S
  have hi₂T₁ : i₂ ∉ T₁₀ := by simp [T₁₀, hi12.symm, hi₂S]
  have hi₁T₂ : i₁ ∉ T₂₀ := by simp [T₂₀, hi12, hi₁S]
  have hU₀' : insert i₁ T₂₀ = U₀ := by
    ext x; simp [U₀, T₁₀, T₂₀, or_left_comm]
  have hg₁' : T₁₀ ⋖ U₀ := covBy_insert hi₂T₁
  have hg₂' : T₂₀ ⋖ U₀ := hU₀' ▸ covBy_insert hi₁T₂
  have hT₀ne : T₁₀ ≠ T₂₀ := fun heq ↦ hTne (hT₁₀.symm.trans (heq ▸ hT₂₀))
  exact ⟨t, S₀, T₁₀, T₂₀, U₀, i₁, i₂, hg₁, hg₁', hg₂, hg₂',
    hS₀, hT₁₀, hT₂₀, hU₀, hi₁, hi₂, hi₁S, rfl, hi₂S, rfl, hT₀ne⟩

/-- **Planar `2`-Face Ladybug Dichotomy**: on any `2`-face `S ⋖ T₁, T₂ ⋖ U` (`T₁ ≠ T₂`) of a
planar diagram code `D`, either the `2`-step fiber is a subsingleton, or the right-turn evaluations
at both active crossings `c₁, c₂` are bijective on both fibers and induce the exact same matching
bijection `PDCodeFaceFiber ... T₁ ≃ PDCodeFaceFiber ... T₂`. -/
theorem pdCodeFaceFiber_subsingleton_or_rightTurnEval_bijective :
    ∀ {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
      {S T₁ T₂ U : Finset (Fin n)} (h₁ : S ⋖ T₁) (h₁' : T₁ ⋖ U) (h₂ : S ⋖ T₂) (h₂' : T₂ ⋖ U)
      {c₁ c₂ : Fin n}, c₁ ∉ S → insert c₁ S = T₁ →
      c₂ ∉ S → insert c₂ S = T₂ → T₁ ≠ T₂ →
      ∀ (lU : D.ResolvedCircle (cubeState U) → Bool)
        (lS : D.ResolvedCircle (cubeState S) → Bool),
      Subsingleton (PDCodeFaceFiber D hD h₁ h₁' lU lS) ∨
      ∃ (hb11 : Function.Bijective (pdRightTurnEval D hD h₁ h₁' c₁ (lU := lU) (lS := lS)))
        (hb21 : Function.Bijective (pdRightTurnEval D hD h₂ h₂' c₁ (lU := lU) (lS := lS)))
        (hb12 : Function.Bijective (pdRightTurnEval D hD h₁ h₁' c₂ (lU := lU) (lS := lS)))
        (hb22 : Function.Bijective (pdRightTurnEval D hD h₂ h₂' c₂ (lU := lU) (lS := lS))),
        (Equiv.ofBijective _ hb11).trans (Equiv.ofBijective _ hb21).symm =
          (Equiv.ofBijective _ hb12).trans (Equiv.ofBijective _ hb22).symm
  | 0, _, _, _, _, _, _, _, _, _, _, c₁, _, _, _, _, _, _, _, _ => Fin.elim0 c₁
  | 1, _, _, _, _, _, _, _, _, _, _, c₁, c₂, _, hT₁, _, hT₂, hTne, _, _ =>
      absurd (hT₁.symm.trans (Subsingleton.elim c₁ c₂ ▸ hT₂)) hTne
  | 2, D, hD, S, T₁, T₂, U, h₁, h₁', h₂, h₂', c₁, c₂, hc₁S, hT₁, hc₂S, hT₂, hTne, lU, lS => by
      classical
      by_cases hsub : Subsingleton (PDCodeFaceFiber D hD h₁ h₁' lU lS)
      · exact Or.inl hsub
      · right
        have hcne : c₁ ≠ c₂ := fun heq ↦ hTne (hT₁.symm.trans (heq ▸ hT₂))
        have hS : S = ∅ := by
          ext x; simp only [notMem_empty, iff_false]
          have hx : x = c₁ ∨ x = c₂ := by
            by_contra h
            push Not at h
            have h1 : c₁.val ≠ c₂.val := fun e ↦ hcne (Fin.ext e)
            have h2 : x.val ≠ c₁.val := fun e ↦ h.1 (Fin.ext e)
            have h3 : x.val ≠ c₂.val := fun e ↦ h.2 (Fin.ext e)
            omega
          rcases hx with rfl | rfl <;> assumption
        have hU : U = ({0, 1} : Finset (Fin 2)) := by
          rw [← union_eq_of_covBy_ne h₁ h₂ h₁' h₂' hTne, ← hT₁, ← hT₂, hS]
          ext x
          simp only [mem_union, mem_insert, notMem_empty, or_false, mem_singleton]
          constructor
          · intro _; fin_cases x <;> simp
          · intro _
            by_contra h; push Not at h
            have h1 : c₁.val ≠ c₂.val := fun e ↦ hcne (Fin.ext e)
            have h2 : x.val ≠ c₁.val := fun e ↦ h.1 (Fin.ext e)
            have h3 : x.val ≠ c₂.val := fun e ↦ h.2 (Fin.ext e)
            omega
        subst hS hU
        -- Normalize `D` to `D'` with `halfEdge = 1` and `overPair = true`.
        obtain ⟨D', E, ⟨hcr, hpl, hh', ho', hrt⟩⟩ := normalizePDCode D
        have hD' : D'.IsPlanar := hpl.mpr hD
        have hmap_id : ∀ A : Finset (Fin 2), A.map E.crossingEquiv.toEmbedding = A := fun A ↦ by
          ext x; simp [hcr]
        have hcore_eq : ∀ {S' A₁ A₂ U' : Finset (Fin 2)} {i j : Fin 2}
            (g₁ : S' ⋖ A₁) (g₁' : A₁ ⋖ U') (g₂ : S' ⋖ A₂) (g₂' : A₂ ⋖ U')
            (hS' : S' = ∅) (hA₁ : A₁ = {0}) (hA₂ : A₂ = {1}) (hU' : U' = {0, 1})
            (hi : i = 0) (hj : j = 1)
            (lU0 : D'.ResolvedCircle (cubeState U') → Bool)
            (lS0 : D'.ResolvedCircle (cubeState S') → Bool)
            (hns0 : ¬ Subsingleton (PDCodeFaceFiber D' hD' g₁ g₁' lU0 lS0)),
            ∃ (hb1i : Function.Bijective (pdRightTurnEval D' hD' g₁ g₁' i (lU := lU0) (lS := lS0)))
              (hb2i : Function.Bijective (pdRightTurnEval D' hD' g₂ g₂' i (lU := lU0) (lS := lS0)))
              (hb1j : Function.Bijective (pdRightTurnEval D' hD' g₁ g₁' j (lU := lU0) (lS := lS0)))
              (hb2j : Function.Bijective (pdRightTurnEval D' hD' g₂ g₂' j (lU := lU0) (lS := lS0))),
              (Equiv.ofBijective _ hb1i).trans (Equiv.ofBijective _ hb2i).symm =
                (Equiv.ofBijective _ hb1j).trans (Equiv.ofBijective _ hb2j).symm := by
          intro S' A₁ A₂ U' i j g₁ g₁' g₂ g₂' hS' hA₁ hA₂ hU' hi hj lU0 lS0 hns0
          subst hS' hA₁ hA₂ hU' hi hj
          exact n2_rightTurnEval_bijective_and_indep D' hD' hh' ho' g₁ g₁' g₂ g₂' hns0
        let e1 := resolutionEquivFaceFiberEquiv E hD hD' h₁ h₁' lU lS
        let e2 := resolutionEquivFaceFiberEquiv E hD hD' h₂ h₂' lU lS
        have hns' : ¬ Subsingleton (PDCodeFaceFiber D' hD'
            (covBy_map_equiv E.crossingEquiv h₁) (covBy_map_equiv E.crossingEquiv h₁') _ _) :=
          fun h ↦ hsub (@Equiv.subsingleton _ _ e1 h)
        have hrt_eval : ∀ (c : Fin 2),
            (∀ q, pdRightTurnEval D' hD' (covBy_map_equiv E.crossingEquiv h₁)
              (covBy_map_equiv E.crossingEquiv h₁') (E.crossingEquiv c) (e1 q) =
              pdRightTurnEval D hD h₁ h₁' c q) ∧
            (∀ q, pdRightTurnEval D' hD' (covBy_map_equiv E.crossingEquiv h₂)
              (covBy_map_equiv E.crossingEquiv h₂') (E.crossingEquiv c) (e2 q) =
              pdRightTurnEval D hD h₂ h₂' c q) := fun c ↦ by
          have hc_eq : E.halfEdgeEquiv (D.crossing c (pdRightTurnSlot D ∅ c)) =
              D'.crossing (E.crossingEquiv c)
                (pdRightTurnSlot D' ((∅ : Finset (Fin 2)).map E.crossingEquiv.toEmbedding)
                  (E.crossingEquiv c)) := by
            have h1 := hrt ∅ c (by simp)
            simpa [hcr] using h1
          exact ⟨fun q ↦ resolutionEquiv_pdRightTurnEval E hD hD' h₁ h₁' c hc_eq q,
                 fun q ↦ resolutionEquiv_pdRightTurnEval E hD hD' h₂ h₂' c hc_eq q⟩
        let lU' :=
          lU ∘ (E.smoothingEquiv
            (cubeState_map_equiv E.crossingEquiv {0, 1})).resolvedCircleCongr.symm
        let lS' :=
          lS ∘ (E.smoothingEquiv (cubeState_map_equiv E.crossingEquiv ∅)).resolvedCircleCongr.symm
        have htransport_back :
            ∀ {a b : Fin 2}
              (hb1a : Function.Bijective (pdRightTurnEval D' hD'
                (covBy_map_equiv E.crossingEquiv h₁) (covBy_map_equiv E.crossingEquiv h₁')
                (E.crossingEquiv a) (lU := lU') (lS := lS')))
              (hb2a : Function.Bijective (pdRightTurnEval D' hD'
                (covBy_map_equiv E.crossingEquiv h₂) (covBy_map_equiv E.crossingEquiv h₂')
                (E.crossingEquiv a) (lU := lU') (lS := lS')))
              (hb1b : Function.Bijective (pdRightTurnEval D' hD'
                (covBy_map_equiv E.crossingEquiv h₁) (covBy_map_equiv E.crossingEquiv h₁')
                (E.crossingEquiv b) (lU := lU') (lS := lS')))
              (hb2b : Function.Bijective (pdRightTurnEval D' hD'
                (covBy_map_equiv E.crossingEquiv h₂) (covBy_map_equiv E.crossingEquiv h₂')
                (E.crossingEquiv b) (lU := lU') (lS := lS'))),
              (Equiv.ofBijective _ hb1a).trans (Equiv.ofBijective _ hb2a).symm =
                (Equiv.ofBijective _ hb1b).trans (Equiv.ofBijective _ hb2b).symm →
              ∃ (ha1 : Function.Bijective (pdRightTurnEval D hD h₁ h₁' a (lU := lU) (lS := lS)))
                (ha2 : Function.Bijective (pdRightTurnEval D hD h₂ h₂' a (lU := lU) (lS := lS)))
                (hb1 : Function.Bijective (pdRightTurnEval D hD h₁ h₁' b (lU := lU) (lS := lS)))
                (hb2 : Function.Bijective (pdRightTurnEval D hD h₂ h₂' b (lU := lU) (lS := lS))),
                (Equiv.ofBijective _ ha1).trans (Equiv.ofBijective _ ha2).symm =
                  (Equiv.ofBijective _ hb1).trans (Equiv.ofBijective _ hb2).symm := by
          intro a b hb1a hb2a hb1b hb2b heq'
          have h1a : pdRightTurnEval D hD h₁ h₁' a (lU := lU) (lS := lS) =
              pdRightTurnEval D' hD' _ _ (E.crossingEquiv a) ∘ e1 := funext fun q ↦
            ((hrt_eval a).1 q).symm
          have h2a : pdRightTurnEval D hD h₂ h₂' a (lU := lU) (lS := lS) =
              pdRightTurnEval D' hD' _ _ (E.crossingEquiv a) ∘ e2 := funext fun q ↦
            ((hrt_eval a).2 q).symm
          have h1b : pdRightTurnEval D hD h₁ h₁' b (lU := lU) (lS := lS) =
              pdRightTurnEval D' hD' _ _ (E.crossingEquiv b) ∘ e1 := funext fun q ↦
            ((hrt_eval b).1 q).symm
          have h2b : pdRightTurnEval D hD h₂ h₂' b (lU := lU) (lS := lS) =
              pdRightTurnEval D' hD' _ _ (E.crossingEquiv b) ∘ e2 := funext fun q ↦
            ((hrt_eval b).2 q).symm
          have ha1 : Function.Bijective (pdRightTurnEval D hD h₁ h₁' a (lU := lU) (lS := lS)) :=
            h1a ▸ hb1a.comp e1.bijective
          have ha2 : Function.Bijective (pdRightTurnEval D hD h₂ h₂' a (lU := lU) (lS := lS)) :=
            h2a ▸ hb2a.comp e2.bijective
          have hb1 : Function.Bijective (pdRightTurnEval D hD h₁ h₁' b (lU := lU) (lS := lS)) :=
            h1b ▸ hb1b.comp e1.bijective
          have hb2 : Function.Bijective (pdRightTurnEval D hD h₂ h₂' b (lU := lU) (lS := lS)) :=
            h2b ▸ hb2b.comp e2.bijective
          refine ⟨ha1, ha2, hb1, hb2, ?_⟩
          apply Equiv.ext
          intro q
          apply e2.injective
          apply hb2a.1
          have hL : pdRightTurnEval D' hD' _ _ (E.crossingEquiv a)
              (e2 ((Equiv.ofBijective _ ha2).symm (pdRightTurnEval D hD h₁ h₁' a q))) =
              pdRightTurnEval D hD h₁ h₁' a q := by
            rw [(hrt_eval a).2, Equiv.ofBijective_apply_symm_apply _ ha2]
          have hR_step : e2 ((Equiv.ofBijective _ hb2).symm (pdRightTurnEval D hD h₁ h₁' b q)) =
              (Equiv.ofBijective _ hb2b).symm
                (pdRightTurnEval D' hD' _ _ (E.crossingEquiv b) (e1 q)) := by
            apply hb2b.1
            rw [(hrt_eval b).2, Equiv.ofBijective_apply_symm_apply _ hb2, (hrt_eval b).1,
              Equiv.ofBijective_apply_symm_apply _ hb2b]
          have hheq := Equiv.congr_fun heq' (e1 q)
          simp only [Equiv.trans_apply, Equiv.ofBijective_apply] at hheq
          dsimp only [Equiv.trans_apply, Equiv.ofBijective_apply]
          rw [hL, hR_step, ← hheq, Equiv.ofBijective_apply_symm_apply _ hb2a, (hrt_eval a).1]
        have h01_cases : (c₁ = 0 ∧ c₂ = 1) ∨ (c₁ = 1 ∧ c₂ = 0) := by
          fin_cases c₁ <;> fin_cases c₂
          · exact absurd rfl hcne
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hcne
        have heq0 : E.crossingEquiv 0 = 0 := by simp [hcr]
        have heq1 : E.crossingEquiv 1 = 1 := by simp [hcr]
        rcases h01_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hT₁' : T₁.map E.crossingEquiv.toEmbedding = {0} := by
            rw [hmap_id, ← hT₁]; rfl
          have hT₂' : T₂.map E.crossingEquiv.toEmbedding = {1} := by
            rw [hmap_id, ← hT₂]; rfl
          obtain ⟨hb10, hb20, hb11, hb21, heq'⟩ :=
            hcore_eq (covBy_map_equiv E.crossingEquiv h₁) (covBy_map_equiv E.crossingEquiv h₁')
              (covBy_map_equiv E.crossingEquiv h₂) (covBy_map_equiv E.crossingEquiv h₂')
              (hmap_id _) hT₁' hT₂' (hmap_id _) heq0 heq1 lU' lS' hns'
          exact htransport_back hb10 hb20 hb11 hb21 heq'
        · have hT₁' : T₁.map E.crossingEquiv.toEmbedding = {1} := by
            rw [hmap_id, ← hT₁]; rfl
          have hT₂' : T₂.map E.crossingEquiv.toEmbedding = {0} := by
            rw [hmap_id, ← hT₂]; rfl
          have hns2' : ¬ Subsingleton (PDCodeFaceFiber D' hD'
              (covBy_map_equiv E.crossingEquiv h₂) (covBy_map_equiv E.crossingEquiv h₂')
              lU' lS') := by
            intro hsub2
            let _ : Fintype (PDCodeFaceFiber D' hD'
              (covBy_map_equiv E.crossingEquiv h₁) (covBy_map_equiv E.crossingEquiv h₁')
              lU' lS') := Fintype.ofFinite _
            let _ : Fintype (PDCodeFaceFiber D' hD'
              (covBy_map_equiv E.crossingEquiv h₂) (covBy_map_equiv E.crossingEquiv h₂')
              lU' lS') := Fintype.ofFinite _
            have hle1 : Fintype.card (PDCodeFaceFiber D' hD'
                (covBy_map_equiv E.crossingEquiv h₁) (covBy_map_equiv E.crossingEquiv h₁')
                lU' lS') ≤ 1 := by
              rw [card_pdCodeFaceFiber_eq D' hD'
                (covBy_map_equiv E.crossingEquiv h₁) (covBy_map_equiv E.crossingEquiv h₁')
                (covBy_map_equiv E.crossingEquiv h₂) (covBy_map_equiv E.crossingEquiv h₂')]
              exact Fintype.card_le_one_iff_subsingleton.2 hsub2
            exact hns' (Fintype.card_le_one_iff_subsingleton.1 hle1)
          obtain ⟨hb20, hb10, hb21, hb11, heq'⟩ :=
            hcore_eq (covBy_map_equiv E.crossingEquiv h₂) (covBy_map_equiv E.crossingEquiv h₂')
              (covBy_map_equiv E.crossingEquiv h₁) (covBy_map_equiv E.crossingEquiv h₁')
              (hmap_id _) hT₂' hT₁' (hmap_id _) heq0 heq1 lU' lS' hns2'
          have heq_symm : (Equiv.ofBijective _ hb11).trans (Equiv.ofBijective _ hb21).symm =
              (Equiv.ofBijective _ hb10).trans (Equiv.ofBijective _ hb20).symm := by
            have := congrArg Equiv.symm heq'.symm
            simpa [Equiv.symm_trans_apply] using this
          exact htransport_back hb11 hb21 hb10 hb20 heq_symm
  | m + 3, D, hD, S, T₁, T₂, U, h₁, h₁', h₂, h₂', c₁, c₂, hc₁S, hT₁, hc₂S, hT₂, hTne, lU, lS => by
      classical
      by_cases hsub : Subsingleton (PDCodeFaceFiber D hD h₁ h₁' lU lS)
      · exact Or.inl hsub
      · right
        have hex_c : ∃ c : Fin (m + 3), c ≠ c₁ ∧ c ≠ c₂ := by
          have hlt : ({c₁, c₂} : Finset (Fin (m + 3))).card < Fintype.card (Fin (m + 3)) := by
            calc ({c₁, c₂} : Finset (Fin (m + 3))).card ≤ 2 := Finset.card_le_two
              _ < m + 3 := by omega
              _ = Fintype.card (Fin (m + 3)) := (Fintype.card_fin _).symm
          obtain ⟨c, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          exact ⟨c, by simpa [not_or] using hc⟩
        obtain ⟨c, hc1, hc2⟩ := hex_c
        obtain ⟨t, S₀, T₁₀, T₂₀, U₀, i₁, i₂, g₁, g₁', g₂, g₂',
          hS₀, hT₁₀, hT₂₀, hU₀, hi₁, hi₂, hi₁S, hTi₁, hi₂S, hTi₂, hT₀ne⟩ :=
          exists_resolveCrossingVertex_face h₁ h₁' h₂ h₂' hc₁S hT₁ hc₂S hT₂ hTne hc1 hc2
        subst hS₀ hT₁₀ hT₂₀ hU₀ hi₁ hi₂
        let e1 := resolveCrossingFaceFiberEquiv D hD c t g₁ g₁' lU lS
        let e2 := resolveCrossingFaceFiberEquiv D hD c t g₂ g₂' lU lS
        have hns₀ : ¬ Subsingleton (PDCodeFaceFiber (D.resolveCrossing c t)
            (IsPlanar.resolveCrossing D c t hD) g₁ g₁'
            (lU ∘ resolveCircleEquiv D c t U₀) (lS ∘ resolveCircleEquiv D c t S₀)) :=
          fun h ↦ hsub (Equiv.subsingleton e1.symm)
        have ih := pdCodeFaceFiber_subsingleton_or_rightTurnEval_bijective
          (D.resolveCrossing c t) (IsPlanar.resolveCrossing D c t hD) g₁ g₁' g₂ g₂'
          hi₁S hTi₁ hi₂S hTi₂ hT₀ne
          (lU ∘ resolveCircleEquiv D c t U₀) (lS ∘ resolveCircleEquiv D c t S₀)
        obtain ⟨hb11₀, hb21₀, hb12₀, hb22₀, heq₀⟩ := ih.resolve_left hns₀
        have h11 : pdRightTurnEval D hD _ _ (c.succAbove i₁) (lU := lU) (lS := lS) =
            pdRightTurnEval (D.resolveCrossing c t) _ g₁ g₁' i₁ ∘ e1.symm := funext fun q ↦ by
          have := resolveCrossing_pdRightTurnEval D hD c t g₁ g₁' i₁ (e1.symm q)
          change pdRightTurnEval (D.resolveCrossing c t) _ g₁ g₁' i₁ (e1.symm q) =
            pdRightTurnEval D hD _ _ (c.succAbove i₁) (e1 (e1.symm q)) at this
          rw [e1.apply_symm_apply] at this
          exact this.symm
        have h21 : pdRightTurnEval D hD _ _ (c.succAbove i₁) (lU := lU) (lS := lS) =
            pdRightTurnEval (D.resolveCrossing c t) _ g₂ g₂' i₁ ∘ e2.symm := funext fun q ↦ by
          have := resolveCrossing_pdRightTurnEval D hD c t g₂ g₂' i₁ (e2.symm q)
          change pdRightTurnEval (D.resolveCrossing c t) _ g₂ g₂' i₁ (e2.symm q) =
            pdRightTurnEval D hD _ _ (c.succAbove i₁) (e2 (e2.symm q)) at this
          rw [e2.apply_symm_apply] at this
          exact this.symm
        have h12 : pdRightTurnEval D hD _ _ (c.succAbove i₂) (lU := lU) (lS := lS) =
            pdRightTurnEval (D.resolveCrossing c t) _ g₁ g₁' i₂ ∘ e1.symm := funext fun q ↦ by
          have := resolveCrossing_pdRightTurnEval D hD c t g₁ g₁' i₂ (e1.symm q)
          change pdRightTurnEval (D.resolveCrossing c t) _ g₁ g₁' i₂ (e1.symm q) =
            pdRightTurnEval D hD _ _ (c.succAbove i₂) (e1 (e1.symm q)) at this
          rw [e1.apply_symm_apply] at this
          exact this.symm
        have h22 : pdRightTurnEval D hD _ _ (c.succAbove i₂) (lU := lU) (lS := lS) =
            pdRightTurnEval (D.resolveCrossing c t) _ g₂ g₂' i₂ ∘ e2.symm := funext fun q ↦ by
          have := resolveCrossing_pdRightTurnEval D hD c t g₂ g₂' i₂ (e2.symm q)
          change pdRightTurnEval (D.resolveCrossing c t) _ g₂ g₂' i₂ (e2.symm q) =
            pdRightTurnEval D hD _ _ (c.succAbove i₂) (e2 (e2.symm q)) at this
          rw [e2.apply_symm_apply] at this
          exact this.symm
        have hb11 : Function.Bijective (pdRightTurnEval D hD _ _ (c.succAbove i₁)
            (lU := lU) (lS := lS)) := h11 ▸ hb11₀.comp e1.symm.bijective
        have hb21 : Function.Bijective (pdRightTurnEval D hD _ _ (c.succAbove i₁)
            (lU := lU) (lS := lS)) := h21 ▸ hb21₀.comp e2.symm.bijective
        have hb12 : Function.Bijective (pdRightTurnEval D hD _ _ (c.succAbove i₂)
            (lU := lU) (lS := lS)) := h12 ▸ hb12₀.comp e1.symm.bijective
        have hb22 : Function.Bijective (pdRightTurnEval D hD _ _ (c.succAbove i₂)
            (lU := lU) (lS := lS)) := h22 ▸ hb22₀.comp e2.symm.bijective
        refine ⟨hb11, hb21, hb12, hb22, ?_⟩
        apply Equiv.ext
        intro q
        apply e2.symm.injective
        apply hb21₀.1
        have hL : pdRightTurnEval (D.resolveCrossing c t) _ g₂ g₂' i₁
            (e2.symm ((Equiv.ofBijective _ hb21).symm
              (pdRightTurnEval D hD _ _ (c.succAbove i₁) q))) =
            pdRightTurnEval D hD _ _ (c.succAbove i₁) q := by
          have := congrFun h21 ((Equiv.ofBijective _ hb21).symm
            (pdRightTurnEval D hD _ _ (c.succAbove i₁) q))
          dsimp only [Function.comp_apply] at this
          rw [← this, Equiv.ofBijective_apply_symm_apply _ hb21]
        have hR_step : e2.symm ((Equiv.ofBijective _ hb22).symm
              (pdRightTurnEval D hD _ _ (c.succAbove i₂) q)) =
            (Equiv.ofBijective _ hb22₀).symm
              (pdRightTurnEval (D.resolveCrossing c t) _ g₁ g₁' i₂ (e1.symm q)) := by
          apply hb22₀.1
          have := congrFun h22 ((Equiv.ofBijective _ hb22).symm
            (pdRightTurnEval D hD _ _ (c.succAbove i₂) q))
          dsimp only [Function.comp_apply] at this
          rw [← this, Equiv.ofBijective_apply_symm_apply _ hb22,
            Equiv.ofBijective_apply_symm_apply _ hb22₀, congrFun h12 q]; rfl
        have hheq := Equiv.congr_fun heq₀ (e1.symm q)
        simp only [Equiv.trans_apply, Equiv.ofBijective_apply] at hheq
        dsimp only [Equiv.trans_apply, Equiv.ofBijective_apply]
        rw [hL, hR_step, ← hheq, Equiv.ofBijective_apply_symm_apply _ hb21₀, congrFun h11 q]; rfl

/-- **Crossing-Order Independence of `pdLadybugMatch`**: on any non-subsingleton planar `2`-face
with active crossings `c₁, c₂`, `pdLadybugMatch` preserves `pdRightTurnEval` at both `c₁` and `c₂`,
and is uniquely determined by right-turn evaluation at either active crossing. -/
theorem pdLadybugMatch_eval_eq {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T₁ T₂ U : Finset (Fin n)} (h₁ : S ⋖ T₁) (h₁' : T₁ ⋖ U) (h₂ : S ⋖ T₂) (h₂' : T₂ ⋖ U)
    {c₁ c₂ : Fin n} (hc₁S : c₁ ∉ S) (hT₁ : insert c₁ S = T₁)
    (hc₂S : c₂ ∉ S) (hT₂ : insert c₂ S = T₂) (hTne : T₁ ≠ T₂)
    {lU : D.ResolvedCircle (cubeState U) → Bool}
    {lS : D.ResolvedCircle (cubeState S) → Bool}
    (hns : ¬ Subsingleton (PDCodeFaceFiber D hD h₁ h₁' lU lS))
    (c : Fin n) (hc : c = c₁ ∨ c = c₂)
    (q : PDCodeFaceFiber D hD h₁ h₁' lU lS) :
    pdRightTurnEval D hD h₂ h₂' c (pdLadybugMatch D hD h₁ h₁' h₂ h₂' lU lS q) =
      pdRightTurnEval D hD h₁ h₁' c q := by
  classical
  obtain ⟨hb11, hb21, hb12, hb22, heq⟩ :=
    (pdCodeFaceFiber_subsingleton_or_rightTurnEval_bijective D hD h₁ h₁' h₂ h₂'
      hc₁S hT₁ hc₂S hT₂ hTne lU lS).resolve_left hns
  have hc1_ch : h₁.exists_finset_insert.choose = c₁ := edgeCrossing_eq_of_covBy h₁ hc₁S hT₁
  have hc2_ch : h₂.exists_finset_insert.choose = c₂ := edgeCrossing_eq_of_covBy h₂ hc₂S hT₂
  have hmin : min c₁ c₂ = c₁ ∨ min c₁ c₂ = c₂ := min_choice c₁ c₂
  have hmatch_eq : pdLadybugMatch D hD h₁ h₁' h₂ h₂' lU lS =
      (Equiv.ofBijective _ hb11).trans (Equiv.ofBijective _ hb21).symm := by
    rcases hmin with hm | hm
    · have hbij :
          let c₀ := min h₁.exists_finset_insert.choose h₂.exists_finset_insert.choose
          Function.Bijective (pdRightTurnEval D hD h₁ h₁' c₀ (lU := lU) (lS := lS)) ∧
          Function.Bijective (pdRightTurnEval D hD h₂ h₂' c₀ (lU := lU) (lS := lS)) := by
        simpa only [hc1_ch, hc2_ch, hm] using And.intro hb11 hb21
      simpa only [hc1_ch, hc2_ch, hm] using
        pdLadybugMatch_of_bijective D hD h₁ h₁' h₂ h₂' lU lS hTne hbij
    · have hbij :
          let c₀ := min h₁.exists_finset_insert.choose h₂.exists_finset_insert.choose
          Function.Bijective (pdRightTurnEval D hD h₁ h₁' c₀ (lU := lU) (lS := lS)) ∧
          Function.Bijective (pdRightTurnEval D hD h₂ h₂' c₀ (lU := lU) (lS := lS)) := by
        simpa only [hc1_ch, hc2_ch, hm] using And.intro hb12 hb22
      rw [heq]
      simpa only [hc1_ch, hc2_ch, hm] using
        pdLadybugMatch_of_bijective D hD h₁ h₁' h₂ h₂' lU lS hTne hbij
  rcases hc with rfl | rfl
  · rw [hmatch_eq]
    exact Equiv.ofBijective_apply_symm_apply _ hb21 _
  · rw [hmatch_eq, heq]
    exact Equiv.ofBijective_apply_symm_apply _ hb22 _

/-- Transport of `pdLadybugMatch` across any `ResolutionEquiv` preserving the right-turn half-edge
at at least one of the two active crossings of the `2`-face. -/
theorem pdLadybugMatch_transport {n m : ℕ} {D : PDCode n} {D' : PDCode m}
    (E : D.ResolutionEquiv D') (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    {S T₁ T₂ U : Finset (Fin n)} (h₁ : S ⋖ T₁) (h₁' : T₁ ⋖ U) (h₂ : S ⋖ T₂) (h₂' : T₂ ⋖ U)
    (lU : D.ResolvedCircle (cubeState U) → Bool)
    (lS : D.ResolvedCircle (cubeState S) → Bool)
    (hrt : T₁ ≠ T₂ → ∃ c : Fin n,
      (c ∉ S ∧ (insert c S = T₁ ∨ insert c S = T₂)) ∧
      E.halfEdgeEquiv (D.crossing c (pdRightTurnSlot D S c)) =
        D'.crossing (E.crossingEquiv c)
          (pdRightTurnSlot D' (S.map E.crossingEquiv.toEmbedding) (E.crossingEquiv c)))
    (q : PDCodeFaceFiber D hD h₁ h₁' lU lS) :
    resolutionEquivFaceFiberEquiv E hD hD' h₂ h₂' lU lS
        (pdLadybugMatch D hD h₁ h₁' h₂ h₂' lU lS q) =
      pdLadybugMatch D' hD' (covBy_map_equiv E.crossingEquiv h₁)
        (covBy_map_equiv E.crossingEquiv h₁') (covBy_map_equiv E.crossingEquiv h₂)
        (covBy_map_equiv E.crossingEquiv h₂') _ _
        (resolutionEquivFaceFiberEquiv E hD hD' h₁ h₁' lU lS q) := by
  classical
  by_cases hT : T₁ = T₂
  · subst hT
    have hh : h₁ = h₂ := rfl
    have hh' : h₁' = h₂' := rfl
    subst hh hh'
    simp [pdLadybugMatch_refl]
  · by_cases hsub : Subsingleton (PDCodeFaceFiber D hD h₁ h₁' lU lS)
    · let _ : Fintype (PDCodeFaceFiber D hD h₁ h₁' lU lS) := Fintype.ofFinite _
      let _ : Fintype (PDCodeFaceFiber D hD h₂ h₂' lU lS) := Fintype.ofFinite _
      have hsub2 : Subsingleton (PDCodeFaceFiber D hD h₂ h₂' lU lS) :=
        Fintype.card_le_one_iff_subsingleton.1
          ((card_pdCodeFaceFiber_eq D hD h₂ h₂' h₁ h₁' lU lS).trans_le
            (Fintype.card_le_one_iff_subsingleton.2 hsub))
      exact @Subsingleton.elim _
        (@Equiv.subsingleton _ _
          (resolutionEquivFaceFiberEquiv E hD hD' h₂ h₂' lU lS).symm hsub2) _ _
    · obtain ⟨c₁, hc₁S, hT₁⟩ := h₁.exists_finset_insert
      obtain ⟨c₂, hc₂S, hT₂⟩ := h₂.exists_finset_insert
      obtain ⟨c, ⟨hcS, hc12⟩, hrt_c⟩ := hrt hT
      have hc_eq : c = c₁ ∨ c = c₂ := by
        rcases hc12 with h1 | h2
        · left; exact (edgeCrossing_eq_of_covBy h₁ hcS h1).symm.trans
            (edgeCrossing_eq_of_covBy h₁ hc₁S hT₁)
        · right; exact (edgeCrossing_eq_of_covBy h₂ hcS h2).symm.trans
            (edgeCrossing_eq_of_covBy h₂ hc₂S hT₂)
      have hT' : T₁.map E.crossingEquiv.toEmbedding ≠ T₂.map E.crossingEquiv.toEmbedding := by
        intro heq; exact hT (Finset.map_injective _ heq)
      have hc₁S' : E.crossingEquiv c₁ ∉ S.map E.crossingEquiv.toEmbedding := by simpa using hc₁S
      have hc₂S' : E.crossingEquiv c₂ ∉ S.map E.crossingEquiv.toEmbedding := by simpa using hc₂S
      have hT₁' : insert (E.crossingEquiv c₁) (S.map E.crossingEquiv.toEmbedding) =
          T₁.map E.crossingEquiv.toEmbedding := by rw [← hT₁, Finset.map_insert]; rfl
      have hT₂' : insert (E.crossingEquiv c₂) (S.map E.crossingEquiv.toEmbedding) =
          T₂.map E.crossingEquiv.toEmbedding := by rw [← hT₂, Finset.map_insert]; rfl
      let lU' :=
        lU ∘ (E.smoothingEquiv (cubeState_map_equiv E.crossingEquiv U)).resolvedCircleCongr.symm
      let lS' :=
        lS ∘ (E.smoothingEquiv (cubeState_map_equiv E.crossingEquiv S)).resolvedCircleCongr.symm
      have hns' : ¬ Subsingleton (PDCodeFaceFiber D' hD'
          (covBy_map_equiv E.crossingEquiv h₁) (covBy_map_equiv E.crossingEquiv h₁') lU' lS') :=
        fun h ↦ hsub (@Equiv.subsingleton _ _
          (resolutionEquivFaceFiberEquiv E hD hD' h₁ h₁' lU lS) h)
      obtain ⟨hb11', hb21', hb12', hb22', _⟩ :=
        (pdCodeFaceFiber_subsingleton_or_rightTurnEval_bijective D' hD'
          (covBy_map_equiv E.crossingEquiv h₁) (covBy_map_equiv E.crossingEquiv h₁')
          (covBy_map_equiv E.crossingEquiv h₂) (covBy_map_equiv E.crossingEquiv h₂')
          hc₁S' hT₁' hc₂S' hT₂' hT' lU' lS').resolve_left hns'
      have hinj : Function.Injective (pdRightTurnEval D' hD'
          (covBy_map_equiv E.crossingEquiv h₂) (covBy_map_equiv E.crossingEquiv h₂')
          (E.crossingEquiv c) (lU := lU') (lS := lS')) := by
        rcases hc_eq with rfl | rfl
        · exact hb21'.1
        · exact hb22'.1
      apply hinj
      rw [resolutionEquiv_pdRightTurnEval E hD hD' h₂ h₂' c hrt_c,
        pdLadybugMatch_eval_eq D hD h₁ h₁' h₂ h₂' hc₁S hT₁ hc₂S hT₂ hT hsub c hc_eq q,
        pdLadybugMatch_eval_eq D' hD' (covBy_map_equiv E.crossingEquiv h₁)
          (covBy_map_equiv E.crossingEquiv h₁') (covBy_map_equiv E.crossingEquiv h₂)
          (covBy_map_equiv E.crossingEquiv h₂') hc₁S' hT₁' hc₂S' hT₂' hT' hns'
          (E.crossingEquiv c) (hc_eq.imp (congrArg _) (congrArg _)),
        resolutionEquiv_pdRightTurnEval E hD hD' h₁ h₁' c hrt_c]

/-- `pdLadybugMatch` commutes with crossing resolution `D.resolveCrossing c t`. -/
theorem pdLadybugMatch_resolveCrossing {n : ℕ} (D : PDCode (n + 1)) (hD : D.IsPlanar)
    (c : Fin (n + 1)) (t : Bool) {S T₁ T₂ U : Finset (Fin n)}
    (h₁ : S ⋖ T₁) (h₁' : T₁ ⋖ U) (h₂ : S ⋖ T₂) (h₂' : T₂ ⋖ U)
    (lU : D.ResolvedCircle (cubeState (resolveCrossingVertex c t U)) → Bool)
    (lS : D.ResolvedCircle (cubeState (resolveCrossingVertex c t S)) → Bool)
    (q : PDCodeFaceFiber (D.resolveCrossing c t) (IsPlanar.resolveCrossing D c t hD) h₁ h₁'
      (lU ∘ resolveCircleEquiv D c t U) (lS ∘ resolveCircleEquiv D c t S)) :
    resolveCrossingFaceFiberEquiv D hD c t h₂ h₂' lU lS
        (pdLadybugMatch (D.resolveCrossing c t) (IsPlanar.resolveCrossing D c t hD)
          h₁ h₁' h₂ h₂' _ _ q) =
      pdLadybugMatch D hD (covBy_resolveCrossingVertex c t h₁)
        (covBy_resolveCrossingVertex c t h₁') (covBy_resolveCrossingVertex c t h₂)
        (covBy_resolveCrossingVertex c t h₂') lU lS
        (resolveCrossingFaceFiberEquiv D hD c t h₁ h₁' lU lS q) := by
  classical
  by_cases hT : T₁ = T₂
  · subst hT
    have hh : h₁ = h₂ := rfl
    have hh' : h₁' = h₂' := rfl
    subst hh hh'
    simp [pdLadybugMatch_refl]
  · have hD' := IsPlanar.resolveCrossing D c t hD
    let lU' := lU ∘ resolveCircleEquiv D c t U
    let lS' := lS ∘ resolveCircleEquiv D c t S
    by_cases hsub : Subsingleton (PDCodeFaceFiber (D.resolveCrossing c t) hD' h₁ h₁' lU' lS')
    · let _ : Fintype (PDCodeFaceFiber (D.resolveCrossing c t) hD' h₁ h₁' lU' lS') :=
        Fintype.ofFinite _
      let _ : Fintype (PDCodeFaceFiber (D.resolveCrossing c t) hD' h₂ h₂' lU' lS') :=
        Fintype.ofFinite _
      have hsub2 : Subsingleton (PDCodeFaceFiber (D.resolveCrossing c t) hD' h₂ h₂' lU' lS') :=
        Fintype.card_le_one_iff_subsingleton.1
          ((card_pdCodeFaceFiber_eq (D.resolveCrossing c t) hD' h₂ h₂' h₁ h₁' lU' lS').trans_le
            (Fintype.card_le_one_iff_subsingleton.2 hsub))
      exact @Subsingleton.elim _
        (@Equiv.subsingleton _ _
          (resolveCrossingFaceFiberEquiv D hD c t h₂ h₂' lU lS).symm hsub2) _ _
    · obtain ⟨i₁, hi₁S, hT₁⟩ := h₁.exists_finset_insert
      obtain ⟨i₂, hi₂S, hT₂⟩ := h₂.exists_finset_insert
      have hc₁S : c.succAbove i₁ ∉ resolveCrossingVertex c t S := by simpa using hi₁S
      have hc₂S : c.succAbove i₂ ∉ resolveCrossingVertex c t S := by simpa using hi₂S
      have hT₁' : insert (c.succAbove i₁) (resolveCrossingVertex c t S) =
          resolveCrossingVertex c t T₁ := by rw [← hT₁, resolveCrossingVertex_insert]
      have hT₂' : insert (c.succAbove i₂) (resolveCrossingVertex c t S) =
          resolveCrossingVertex c t T₂ := by rw [← hT₂, resolveCrossingVertex_insert]
      have hT' : resolveCrossingVertex c t T₁ ≠ resolveCrossingVertex c t T₂ := by
        intro heq; apply hT; ext x
        have := Finset.ext_iff.1 heq (c.succAbove x)
        simpa [succAbove_mem_resolveCrossingVertex_iff] using this
      have hns' : ¬ Subsingleton (PDCodeFaceFiber D hD (covBy_resolveCrossingVertex c t h₁)
          (covBy_resolveCrossingVertex c t h₁') lU lS) :=
        fun h ↦ hsub (@Equiv.subsingleton _ _
          (resolveCrossingFaceFiberEquiv D hD c t h₁ h₁' lU lS) h)
      obtain ⟨hb11', hb21', _, _, _⟩ :=
        (pdCodeFaceFiber_subsingleton_or_rightTurnEval_bijective D hD
          (covBy_resolveCrossingVertex c t h₁) (covBy_resolveCrossingVertex c t h₁')
          (covBy_resolveCrossingVertex c t h₂) (covBy_resolveCrossingVertex c t h₂')
          hc₁S hT₁' hc₂S hT₂' hT' lU lS).resolve_left hns'
      apply hb21'.1
      rw [← resolveCrossing_pdRightTurnEval D hD c t h₂ h₂' i₁,
        pdLadybugMatch_eval_eq (D.resolveCrossing c t) hD' h₁ h₁' h₂ h₂'
          hi₁S hT₁ hi₂S hT₂ hT hsub i₁ (Or.inl rfl) q,
        pdLadybugMatch_eval_eq D hD (covBy_resolveCrossingVertex c t h₁)
          (covBy_resolveCrossingVertex c t h₁') (covBy_resolveCrossingVertex c t h₂)
          (covBy_resolveCrossingVertex c t h₂') hc₁S hT₁' hc₂S hT₂' hT' hns'
          (c.succAbove i₁) (Or.inl rfl),
        ← resolveCrossing_pdRightTurnEval D hD c t h₁ h₁' i₁]


end PaperLib.KhovanovHomotopy
