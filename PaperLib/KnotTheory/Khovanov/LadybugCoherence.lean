module

public import PaperLib.KnotTheory.Khovanov.BurnsideCube
public import TauCeti.KnotTheory.Khovanov.Resolution.Cube
public import TauCeti.KnotTheory.Khovanov.Resolution.ResolveCrossing
public import TauCeti.KnotTheory.PDCode.Planar
public import TauCeti.KnotTheory.PDCode.ResolvedCircle.Transport

import TauCeti.KnotTheory.PDCode.RotateCrossing

/-!
# Planar Diagram Edge Steps, Two-Face Fibers, and Ladybug Matchings

This module establishes the foundational planar-diagram-level machinery for Lipshitz–Sarkar ladybug
hexagon coherence: unconditional degenerate `3`-cube coherence for arbitrary unitary Burnside cube
functors, the pure Khovanov covering-edge transition relation on enhanced circle labelings,
`2`-face fibers and pure right ladybug matchings, transport across resolution equivalences and
inactive-crossing resolutions, and planar diagram normalization.

## Main definitions

* `PaperLib.KhovanovHomotopy.IsKhovanovEdgeStep`: covering-edge transition relation on enhanced
  circle labelings of a planar diagram code.
* `PaperLib.KhovanovHomotopy.PDCodeFaceFiber`: `2`-step fiber of intermediate circle labelings
  across a `2`-face of the Boolean cube of a planar diagram code.
* `PaperLib.KhovanovHomotopy.pdRightTurnSlot`, `PaperLib.KhovanovHomotopy.pdRightTurnEval`,
  `PaperLib.KhovanovHomotopy.pdLadybugMatch`: right-turn slot, right-turn evaluation, and pure
  right ladybug matching bijection on `PDCodeFaceFiber`.
* `PaperLib.KhovanovHomotopy.resolutionEquivFaceFiberEquiv`,
  `PaperLib.KhovanovHomotopy.resolveCircleEquiv`,
  `PaperLib.KhovanovHomotopy.resolveCrossingFaceFiberEquiv`: transport equivalences on resolved
  circles and `2`-face fibers under resolution equivalences and inactive-crossing resolutions.
* `PaperLib.KhovanovHomotopy.normalizePDCode`: normalization of a planar diagram code to
  `halfEdge = 1` and `overPair = true` at every crossing, preserving planarity and right-turn
  half-edges.

## Main results

* `PaperLib.KhovanovHomotopy.BurnsideCubeFunctor.hexagon_of_not_pairwise_ne`: unconditional
  `3`-cube hexagon coherence on degenerate `3`-subcubes of any unitary Burnside cube functor.
* `PaperLib.KhovanovHomotopy.isKhovanovEdgeStep_iff_merge`,
  `PaperLib.KhovanovHomotopy.isKhovanovEdgeStep_iff_split`: explicit merge and split
  characterizations of `IsKhovanovEdgeStep` (with target/source uniqueness).
* `PaperLib.KhovanovHomotopy.card_pdCodeFaceFiber_eq`: equality of cardinalities of the two
  `2`-face fibers across any `2`-face of a planar diagram code.
* `PaperLib.KhovanovHomotopy.resolutionEquiv_isKhovanovEdgeStep`,
  `PaperLib.KhovanovHomotopy.resolveCrossing_isKhovanovEdgeStep`,
  `PaperLib.KhovanovHomotopy.resolveCrossing_pdRightTurnEval`: invariance of edge steps and
  right-turn evaluations under resolution equivalences and inactive-crossing resolutions.
* `PaperLib.KhovanovHomotopy.pdLadybugMatch_symm`: symmetry (involutivity) of the pure right
  ladybug matching.

## References

* R. Lipshitz and S. Sarkar, *A Khovanov stable homotopy type*, J. Amer. Math. Soc. 27 (2014),
  983–1042, Lemmas 5.5 and 5.7 (doi:10.1090/s0894-0347-2014-00785-2).
* T. Lawson, R. Lipshitz, and S. Sarkar, *Khovanov homotopy type, Burnside category and products*,
  Geom. Topol. 24 (2020), 623–718, Prop. 6.1 (doi:10.2140/gt.2020.24.623).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Bicategory Finset TauCeti TauCeti.PDCode TauCeti.Khovanov

namespace PaperLib.KhovanovHomotopy

/-! ### 1. Degenerate `3`-Cube Coherence for Arbitrary Burnside Cube Functors -/

lemma union_eq_of_covBy_ne {α : Type*} [DecidableEq α] {A B₁ B₂ C : Finset α}
    (h₁ : A ⋖ B₁) (h₂ : A ⋖ B₂) (h₁' : B₁ ⋖ C) (h₂' : B₂ ⋖ C) (hne : B₁ ≠ B₂) :
    B₁ ∪ B₂ = C := by
  have hsub : B₁ ∪ B₂ ⊆ C := union_subset h₁'.le h₂'.le
  have hlt : B₁ ⊂ B₁ ∪ B₂ := Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left, fun heq ↦ by
    have h21 : B₂ ⊆ B₁ := heq.symm ▸ subset_union_right
    have hc : #B₁ = #B₂ := by
      obtain ⟨a, ha, rfl⟩ := h₁.exists_finset_insert
      obtain ⟨b, hb, rfl⟩ := h₂.exists_finset_insert
      simp [card_insert_of_notMem, ha, hb]
    exact hne (eq_of_subset_of_card_le h21 hc.le).symm⟩
  by_contra hneC
  exact h₁'.2 hlt (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hneC⟩)

private lemma covBy_triple_not_pairwise_ne {α : Type*}
    {T U₁ U₂ U₃ W : Finset α}
    (h₁ : T ⋖ U₁) (h₂ : T ⋖ U₂) (h₃ : T ⋖ U₃)
    (h₁' : U₁ ⋖ W) (h₂' : U₂ ⋖ W) (h₃' : U₃ ⋖ W) :
    U₁ = U₂ ∨ U₁ = U₃ ∨ U₂ = U₃ := by
  classical
  by_contra h
  push Not at h
  obtain ⟨h12, h13, h23⟩ := h
  obtain ⟨a₁, ha₁, rfl⟩ := h₁.exists_finset_insert
  obtain ⟨a₂, ha₂, rfl⟩ := h₂.exists_finset_insert
  obtain ⟨a₃, ha₃, rfl⟩ := h₃.exists_finset_insert
  have ha12 : a₁ ≠ a₂ := fun heq ↦ h12 (by rw [heq])
  have ha13 : a₁ ≠ a₃ := fun heq ↦ h13 (by rw [heq])
  have ha23 : a₂ ≠ a₃ := fun heq ↦ h23 (by rw [heq])
  have hW : insert a₁ T ∪ insert a₂ T = W := union_eq_of_covBy_ne h₁ h₂ h₁' h₂' h12
  have ha3W : a₃ ∈ W := h₃'.le (mem_insert_self a₃ T)
  rw [← hW] at ha3W
  simp [ha13.symm, ha23.symm, ha₃] at ha3W

/-- Unconditional `3`-cube hexagon coherence on any degenerate `3`-subcube of a unitary Burnside
cube functor in which the three intermediate vertices `T₁, T₂, T₃` are not pairwise distinct. -/
theorem BurnsideCubeFunctor.hexagon_of_not_pairwise_ne {n : ℕ} (F : BurnsideCubeFunctor n)
    {S T₁ T₂ T₃ U₁₂ U₁₃ U₂₃ W : Finset (Fin n)}
    (h₁ : S ⋖ T₁) (h₂ : S ⋖ T₂) (h₃ : S ⋖ T₃)
    (h₁₂ : T₁ ⋖ U₁₂) (h₂₁ : T₂ ⋖ U₁₂)
    (h₁₃ : T₁ ⋖ U₁₃) (h₃₁ : T₃ ⋖ U₁₃)
    (h₂₃ : T₂ ⋖ U₂₃) (h₃₂ : T₃ ⋖ U₂₃)
    (h₁₂₃ : U₁₂ ⋖ W) (h₁₃₂ : U₁₃ ⋖ W) (h₂₃₁ : U₂₃ ⋖ W)
    (hdeg : ¬ (T₁ ≠ T₂ ∧ T₁ ≠ T₃ ∧ T₂ ≠ T₃)) :
    (whiskerRightIso (F.faceIso h₁₂ h₁₂₃ h₁₃ h₁₃₂) (F.edgeSpan h₁) ≪≫
      α_ (F.edgeSpan h₁₃₂) (F.edgeSpan h₁₃) (F.edgeSpan h₁) ≪≫
      whiskerLeftIso (F.edgeSpan h₁₃₂) (F.faceIso h₁ h₁₃ h₃ h₃₁) ≪≫
      (α_ (F.edgeSpan h₁₃₂) (F.edgeSpan h₃₁) (F.edgeSpan h₃)).symm ≪≫
      whiskerRightIso (F.faceIso h₃₁ h₁₃₂ h₃₂ h₂₃₁) (F.edgeSpan h₃)) =
    (α_ (F.edgeSpan h₁₂₃) (F.edgeSpan h₁₂) (F.edgeSpan h₁) ≪≫
      whiskerLeftIso (F.edgeSpan h₁₂₃) (F.faceIso h₁ h₁₂ h₂ h₂₁) ≪≫
      (α_ (F.edgeSpan h₁₂₃) (F.edgeSpan h₂₁) (F.edgeSpan h₂)).symm ≪≫
      whiskerRightIso (F.faceIso h₂₁ h₁₂₃ h₂₃ h₂₃₁) (F.edgeSpan h₂) ≪≫
      α_ (F.edgeSpan h₂₃₁) (F.edgeSpan h₂₃) (F.edgeSpan h₂) ≪≫
      whiskerLeftIso (F.edgeSpan h₂₃₁) (F.faceIso h₂ h₂₃ h₃ h₃₂) ≪≫
      (α_ (F.edgeSpan h₂₃₁) (F.edgeSpan h₃₂) (F.edgeSpan h₃)).symm) := by
  have hor : T₁ = T₂ ∨ T₁ = T₃ ∨ T₂ = T₃ := by tauto
  apply Iso.ext
  rcases hor with rfl | rfl | rfl
  · by_cases h13 : T₁ = T₃
    · subst h13
      rcases covBy_triple_not_pairwise_ne h₁₂ h₁₃ h₂₃ h₁₂₃ h₁₃₂ h₂₃₁ with rfl | rfl | rfl
      · simp [F.faceIso_refl]
      · simp [F.faceIso_refl, ← F.faceIso_symm h₁₃ h₁₃₂ h₁₂ h₁₂₃]
      · simp [F.faceIso_refl]
    · have hU : U₁₃ = U₂₃ :=
        (union_eq_of_covBy_ne h₁ h₃ h₁₃ h₃₁ h13).symm.trans
          (union_eq_of_covBy_ne h₂ h₃ h₂₃ h₃₂ h13)
      subst hU
      simp [F.faceIso_refl]
  · by_cases h12 : T₁ = T₂
    · subst h12
      rcases covBy_triple_not_pairwise_ne h₁₂ h₁₃ h₂₃ h₁₂₃ h₁₃₂ h₂₃₁ with rfl | rfl | rfl
      · simp [F.faceIso_refl]
      · simp [F.faceIso_refl, ← F.faceIso_symm h₁₃ h₁₃₂ h₁₂ h₁₂₃]
      · simp [F.faceIso_refl]
    · have hU : U₁₂ = U₂₃ :=
        (union_eq_of_covBy_ne h₁ h₂ h₁₂ h₂₁ h12).symm.trans
          ((union_comm T₁ T₂).trans (union_eq_of_covBy_ne h₂ h₃ h₂₃ h₃₂ (Ne.symm h12)))
      subst hU
      have hsym1 : F.faceIso h₃₁ h₁₃₂ h₃₂ h₂₃₁ = (F.faceIso h₁₂ h₁₂₃ h₁₃ h₁₃₂).symm :=
        (F.faceIso_symm h₁₂ h₁₂₃ h₁₃ h₁₃₂).symm
      have hsym2 : F.faceIso h₂ h₂₃ h₃ h₃₂ = (F.faceIso h₁ h₁₂ h₂ h₂₁).symm :=
        (F.faceIso_symm h₁ h₁₂ h₂ h₂₁).symm
      simp [F.faceIso_refl, hsym1, hsym2]
  · by_cases h12 : T₁ = T₂
    · subst h12
      rcases covBy_triple_not_pairwise_ne h₁₂ h₁₃ h₂₃ h₁₂₃ h₁₃₂ h₂₃₁ with rfl | rfl | rfl
      · simp [F.faceIso_refl]
      · simp [F.faceIso_refl, ← F.faceIso_symm h₁₃ h₁₃₂ h₁₂ h₁₂₃]
      · simp [F.faceIso_refl]
    · have hU : U₁₂ = U₁₃ :=
        (union_eq_of_covBy_ne h₁ h₂ h₁₂ h₂₁ h12).symm.trans
          (union_eq_of_covBy_ne h₁ h₃ h₁₃ h₃₁ h12)
      subst hU
      simp [F.faceIso_refl]

/-! ### 2. Pure Planar Diagram Edge Steps, Fibers, and Right Ladybug Matchings -/

private def covByEdgeMap {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T : Finset (Fin n)} (h : S ⋖ T) :
    CircleTensor ℤ (D.ResolvedCircle (cubeState S)) →ₗ[ℤ]
      CircleTensor ℤ (D.ResolvedCircle (cubeState T)) :=
  let a := h.exists_finset_insert.choose
  have haS : a ∉ S := h.exists_finset_insert.choose_spec.1
  have haT : a ∈ T := h.exists_finset_insert.choose_spec.2 ▸ mem_insert_self a S
  have hst := cubeState_eq_of_covBy h haS haT
  have hc := cubeState_ne_of_notMem_of_mem haS haT
  D.resolutionEdgeMap hst hc (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc) ℤ

/-- Covering-edge transition relation on enhanced circle labelings of a planar diagram code `D`:
holds iff `lT` appears with coefficient `1` in `D.resolutionEdgeMap` applied to `lS`. -/
def IsKhovanovEdgeStep {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T : Finset (Fin n)} (h : S ⋖ T)
    (lS : D.ResolvedCircle (cubeState S) → Bool)
    (lT : D.ResolvedCircle (cubeState T) → Bool) : Prop :=
  (circleBasis ℤ _).repr (covByEdgeMap D hD h (circleBasis ℤ _ lS)) lT = 1

lemma edgeCrossing_eq_of_covBy {n : ℕ} {S T : Finset (Fin n)} (h : S ⋖ T) {a : Fin n}
    (_haS : a ∉ S) (hT : insert a S = T) : h.exists_finset_insert.choose = a := by
  set a' := h.exists_finset_insert.choose
  have ha' : a' ∉ S ∧ insert a' S = T := h.exists_finset_insert.choose_spec
  have hmemT : a' ∈ T := ha'.2 ▸ mem_insert_self a' S
  rw [← hT] at hmemT
  rcases mem_insert.1 hmemT with heq | hmemS
  · exact heq
  · exact False.elim (ha'.1 hmemS)

private lemma resolutionEdgeMap_congr_crossing {n : ℕ} (D : PDCode n) {s t : Fin n → Bool}
    {a b : Fin n} (hab : a = b) (hs1 : ∀ j, j ≠ a → s j = t j) (hc1 : s a ≠ t a)
    (h1 : #(D.circlesAt s a) = 2 ∨ #(D.circlesAt t a) = 2)
    (hs2 : ∀ j, j ≠ b → s j = t j) (hc2 : s b ≠ t b)
    (h2 : #(D.circlesAt s b) = 2 ∨ #(D.circlesAt t b) = 2) :
    D.resolutionEdgeMap hs1 hc1 h1 ℤ = D.resolutionEdgeMap hs2 hc2 h2 ℤ := by
  subst hab
  rfl

private lemma covByEdgeMap_eq_of_insert {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T : Finset (Fin n)} (h : S ⋖ T) {a : Fin n} (haS : a ∉ S) (hT : insert a S = T) :
    covByEdgeMap D hD h =
      D.resolutionEdgeMap (cubeState_eq_of_covBy h haS (hT ▸ mem_insert_self a S))
        (cubeState_ne_of_notMem_of_mem haS (hT ▸ mem_insert_self a S))
        (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two
          (cubeState_eq_of_covBy h haS (hT ▸ mem_insert_self a S))
          (cubeState_ne_of_notMem_of_mem haS (hT ▸ mem_insert_self a S))) ℤ :=
  resolutionEdgeMap_congr_crossing D (edgeCrossing_eq_of_covBy h haS hT) _ _ _ _ _ _

private lemma covByEdgeMap_repr_zero_or_one {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T : Finset (Fin n)} (h : S ⋖ T)
    (lS : D.ResolvedCircle (cubeState S) → Bool)
    (lT : D.ResolvedCircle (cubeState T) → Bool) :
    (circleBasis ℤ _).repr (covByEdgeMap D hD h (circleBasis ℤ _ lS)) lT = 0 ∨
      (circleBasis ℤ _).repr (covByEdgeMap D hD h (circleBasis ℤ _ lS)) lT = 1 := by
  classical
  obtain ⟨a, haS, hT⟩ := h.exists_finset_insert
  have hst := cubeState_eq_of_covBy h haS (hT ▸ mem_insert_self a S)
  have hc := cubeState_ne_of_notMem_of_mem haS (hT ▸ mem_insert_self a S)
  rw [covByEdgeMap_eq_of_insert D hD h haS hT, resolutionEdgeMap_def]
  split_ifs with hs
  · rw [AlgHom.toLinearMap_apply, resolutionMergeMap_circleBasis]
    split_ifs
    · simp
    · rw [Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
  · have ht := (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc).resolve_left hs
    rw [resolutionSplitMap_circleBasis]
    split_ifs with hx0
    · rw [Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    · rw [map_add, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.add_apply,
        Finsupp.single_apply, Finsupp.single_apply]
      have hts : ∀ r, r ≠ a → cubeState T r = cubeState S r := fun r hr ↦ (hst r hr).symm
      have hs1 := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hts hc.symm ht
      let base : D.ResolvedCircle (cubeState T) → Bool :=
        fun C ↦ lS (D.saddleResolvedCircleMap hts hs1 C)
      have hc02 : (Sum.inl ⟦D.crossing a 0⟧ : D.ResolvedCircle (cubeState T)) ≠
          .inl ⟦D.crossing a 2⟧ := fun heq ↦
        (D.card_circlesAt_eq_two_iff _ a).mp ht (Sum.inl.inj heq)
      have hbase0 : base (.inl ⟦D.crossing a 0⟧) = false := by
        change lS (D.saddleResolvedCircleMap hts hs1 (.inl ⟦D.crossing a 0⟧)) = false
        rw [(D.saddleResolvedCircleMap_eq_crossing_iff hts hs1 _).mpr (Or.inl rfl)]
        exact Bool.eq_false_iff.mpr hx0
      have hne_upd : Function.update base (.inl ⟦D.crossing a 0⟧) true ≠
          Function.update base (.inl ⟦D.crossing a 2⟧) true := by
        intro heq
        have heval := congrFun heq (.inl ⟦D.crossing a 0⟧)
        rw [Function.update_self, Function.update_of_ne hc02, hbase0] at heval
        exact Bool.noConfusion heval
      split_ifs with h1 h2 h2
      · exact False.elim (hne_upd (h1.trans h2.symm))
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl rfl

lemma isKhovanovEdgeStep_iff_merge {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T : Finset (Fin n)} (h : S ⋖ T) {a : Fin n} (haS : a ∉ S) (hT : insert a S = T)
    (hs : #(D.circlesAt (cubeState S) a) = 2)
    (lS : D.ResolvedCircle (cubeState S) → Bool)
    (lT : D.ResolvedCircle (cubeState T) → Bool) :
    IsKhovanovEdgeStep D hD h lS lT ↔
      ¬ (lS (.inl ⟦D.crossing a 0⟧) = true ∧ lS (.inl ⟦D.crossing a 2⟧) = true) ∧
      lT = fun C ↦ decide (∃ C',
        D.saddleResolvedCircleMap (cubeState_eq_of_covBy h haS (hT ▸ mem_insert_self a S))
          (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two
            (cubeState_eq_of_covBy h haS (hT ▸ mem_insert_self a S))
            (cubeState_ne_of_notMem_of_mem haS (hT ▸ mem_insert_self a S)) hs) C' = C ∧
        lS C' = true) := by
  classical
  have hst := cubeState_eq_of_covBy h haS (hT ▸ mem_insert_self a S)
  have hc := cubeState_ne_of_notMem_of_mem haS (hT ▸ mem_insert_self a S)
  unfold IsKhovanovEdgeStep
  rw [covByEdgeMap_eq_of_insert D hD h haS hT,
    D.resolutionEdgeMap_eq_resolutionMergeMap hst hc _ ℤ hs,
    AlgHom.toLinearMap_apply, resolutionMergeMap_circleBasis]
  split_ifs with hboth
  · simp only [map_zero, Finsupp.zero_apply, zero_ne_one, false_iff, not_and]
    exact fun hnot _ ↦ hnot hboth.1 hboth.2
  · rw [Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with heq
    · exact ⟨fun _ ↦ ⟨hboth, heq.symm⟩, fun _ ↦ rfl⟩
    · exact ⟨fun h0 ↦ by omega, fun ⟨_, heq'⟩ ↦ False.elim (heq heq'.symm)⟩

lemma isKhovanovEdgeStep_iff_split {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T : Finset (Fin n)} (h : S ⋖ T) {a : Fin n} (haS : a ∉ S) (hT : insert a S = T)
    (ht : #(D.circlesAt (cubeState T) a) = 2)
    (lS : D.ResolvedCircle (cubeState S) → Bool)
    (lT : D.ResolvedCircle (cubeState T) → Bool) :
    IsKhovanovEdgeStep D hD h lS lT ↔
      (if lS (.inl ⟦D.crossing a 0⟧) = true then
        lT = fun C ↦ lS (D.saddleResolvedCircleMap
          (fun j hj ↦ (cubeState_eq_of_covBy h haS (hT ▸ mem_insert_self a S) j hj).symm)
          (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two
            (fun j hj ↦ (cubeState_eq_of_covBy h haS (hT ▸ mem_insert_self a S) j hj).symm)
            (cubeState_ne_of_notMem_of_mem haS (hT ▸ mem_insert_self a S)).symm ht) C)
       else
        lT = Function.update (fun C ↦ lS (D.saddleResolvedCircleMap
          (fun j hj ↦ (cubeState_eq_of_covBy h haS (hT ▸ mem_insert_self a S) j hj).symm)
          (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two
            (fun j hj ↦ (cubeState_eq_of_covBy h haS (hT ▸ mem_insert_self a S) j hj).symm)
            (cubeState_ne_of_notMem_of_mem haS (hT ▸ mem_insert_self a S)).symm ht) C))
          (.inl ⟦D.crossing a 0⟧) true ∨
        lT = Function.update (fun C ↦ lS (D.saddleResolvedCircleMap
          (fun j hj ↦ (cubeState_eq_of_covBy h haS (hT ▸ mem_insert_self a S) j hj).symm)
          (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two
            (fun j hj ↦ (cubeState_eq_of_covBy h haS (hT ▸ mem_insert_self a S) j hj).symm)
            (cubeState_ne_of_notMem_of_mem haS (hT ▸ mem_insert_self a S)).symm ht) C))
          (.inl ⟦D.crossing a 2⟧) true) := by
  classical
  have hst := cubeState_eq_of_covBy h haS (hT ▸ mem_insert_self a S)
  have hc' := cubeState_ne_of_notMem_of_mem haS (hT ▸ mem_insert_self a S)
  have hts : ∀ j, j ≠ a → cubeState T j = cubeState S j := fun j hj ↦ (hst j hj).symm
  have hc := hc'.symm
  unfold IsKhovanovEdgeStep
  rw [covByEdgeMap_eq_of_insert D hD h haS hT,
    D.resolutionEdgeMap_eq_resolutionSplitMap hst hc' _ ℤ ht, resolutionSplitMap_circleBasis]
  split_ifs with hx0
  · rw [Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with heq
    · exact ⟨fun _ ↦ heq.symm, fun _ ↦ rfl⟩
    · exact ⟨fun h0 ↦ by omega, fun heq' ↦ False.elim (heq heq'.symm)⟩
  · rw [map_add, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.add_apply,
      Finsupp.single_apply, Finsupp.single_apply]
    have hs1 := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hts hc ht
    let base : D.ResolvedCircle (cubeState T) → Bool :=
      fun C ↦ lS (D.saddleResolvedCircleMap hts hs1 C)
    have hc02 : (Sum.inl ⟦D.crossing a 0⟧ : D.ResolvedCircle (cubeState T)) ≠
        .inl ⟦D.crossing a 2⟧ := fun heq ↦
      (D.card_circlesAt_eq_two_iff _ a).mp ht (Sum.inl.inj heq)
    have hbase0 : base (.inl ⟦D.crossing a 0⟧) = false := by
      change lS (D.saddleResolvedCircleMap hts hs1 (.inl ⟦D.crossing a 0⟧)) = false
      rw [(D.saddleResolvedCircleMap_eq_crossing_iff hts hs1 _).mpr (Or.inl rfl)]
      exact Bool.eq_false_iff.mpr hx0
    have hne_upd : Function.update base (.inl ⟦D.crossing a 0⟧) true ≠
        Function.update base (.inl ⟦D.crossing a 2⟧) true := by
      intro heq
      have heval := congrFun heq (.inl ⟦D.crossing a 0⟧)
      rw [Function.update_self, Function.update_of_ne hc02, hbase0] at heval
      exact Bool.noConfusion heval
    split_ifs with h1 h2 h2
    · exact False.elim (hne_upd (h1.trans h2.symm))
    · exact ⟨fun _ ↦ Or.inl h1.symm, fun _ ↦ rfl⟩
    · exact ⟨fun _ ↦ Or.inr h2.symm, fun _ ↦ rfl⟩
    · exact ⟨fun h0 ↦ by omega, fun hor ↦ by
        rcases hor with heq | heq
        · exact False.elim (h1 heq.symm)
        · exact False.elim (h2 heq.symm)⟩

lemma isKhovanovEdgeStep_merge_unique {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T : Finset (Fin n)} (h : S ⋖ T) {a : Fin n} (haS : a ∉ S) (hT : insert a S = T)
    (hs : #(D.circlesAt (cubeState S) a) = 2)
    {lS : D.ResolvedCircle (cubeState S) → Bool}
    {lT₁ lT₂ : D.ResolvedCircle (cubeState T) → Bool}
    (h1 : IsKhovanovEdgeStep D hD h lS lT₁) (h2 : IsKhovanovEdgeStep D hD h lS lT₂) :
    lT₁ = lT₂ := by
  rw [isKhovanovEdgeStep_iff_merge D hD h haS hT hs] at h1 h2
  exact h1.2.trans h2.2.symm

lemma isKhovanovEdgeStep_split_unique_src {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T : Finset (Fin n)} (h : S ⋖ T) {a : Fin n} (haS : a ∉ S) (hT : insert a S = T)
    (ht : #(D.circlesAt (cubeState T) a) = 2)
    {lS₁ lS₂ : D.ResolvedCircle (cubeState S) → Bool}
    {lT : D.ResolvedCircle (cubeState T) → Bool}
    (h1 : IsKhovanovEdgeStep D hD h lS₁ lT) (h2 : IsKhovanovEdgeStep D hD h lS₂ lT) :
    lS₁ = lS₂ := by
  have hts : ∀ j, j ≠ a → cubeState T j = cubeState S j :=
    fun j hj ↦ (cubeState_eq_of_covBy h haS (hT ▸ mem_insert_self a S) j hj).symm
  have hc := (cubeState_ne_of_notMem_of_mem haS (hT ▸ mem_insert_self a S)).symm
  have hs1 := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hts hc ht
  have hc02 : (Sum.inl ⟦D.crossing a 0⟧ : D.ResolvedCircle (cubeState T)) ≠
      .inl ⟦D.crossing a 2⟧ := fun heq ↦
    (D.card_circlesAt_eq_two_iff _ a).mp ht (Sum.inl.inj heq)
  rw [isKhovanovEdgeStep_iff_split D hD h haS hT ht] at h1 h2
  have hsrc : ∀ (lS : D.ResolvedCircle (cubeState S) → Bool),
      (if lS (.inl ⟦D.crossing a 0⟧) = true then
        lT = fun C ↦ lS (D.saddleResolvedCircleMap hts hs1 C)
      else
        lT = Function.update (fun C ↦ lS (D.saddleResolvedCircleMap hts hs1 C))
          (.inl ⟦D.crossing a 0⟧) true ∨
        lT = Function.update (fun C ↦ lS (D.saddleResolvedCircleMap hts hs1 C))
          (.inl ⟦D.crossing a 2⟧) true) →
      lS (.inl ⟦D.crossing a 0⟧) =
        (lT (.inl ⟦D.crossing a 0⟧) && lT (.inl ⟦D.crossing a 2⟧)) ∧
      ∀ C : D.ResolvedCircle (cubeState T),
        C ≠ .inl ⟦D.crossing a 0⟧ → C ≠ .inl ⟦D.crossing a 2⟧ →
        lS (D.saddleResolvedCircleMap hts hs1 C) = lT C := by
    intro lS hl
    split_ifs at hl with hx
    · constructor
      · have h0 := congrFun hl (.inl ⟦D.crossing a 0⟧)
        have h2 := congrFun hl (.inl ⟦D.crossing a 2⟧)
        rw [(D.saddleResolvedCircleMap_eq_crossing_iff hts hs1 _).mpr (Or.inl rfl)] at h0
        rw [(D.saddleResolvedCircleMap_eq_crossing_iff hts hs1 _).mpr (Or.inr rfl)] at h2
        rw [h0, h2, hx]; rfl
      · intro C _ _
        exact (congrFun hl C).symm
    · have hxf : lS (.inl ⟦D.crossing a 0⟧) = false := Bool.eq_false_iff.mpr hx
      constructor
      · rcases hl with hl | hl
        · have h2 := congrFun hl (.inl ⟦D.crossing a 2⟧)
          rw [Function.update_of_ne hc02.symm,
            (D.saddleResolvedCircleMap_eq_crossing_iff hts hs1 _).mpr (Or.inr rfl), hxf] at h2
          rw [hxf, h2, Bool.and_false]
        · have h0 := congrFun hl (.inl ⟦D.crossing a 0⟧)
          rw [Function.update_of_ne hc02,
            (D.saddleResolvedCircleMap_eq_crossing_iff hts hs1 _).mpr (Or.inl rfl), hxf] at h0
          rw [hxf, h0, Bool.false_and]
      · intro C hC0 hC2
        rcases hl with hl | hl
        · have := congrFun hl C
          rw [Function.update_of_ne hC0] at this
          exact this.symm
        · have := congrFun hl C
          rw [Function.update_of_ne hC2] at this
          exact this.symm
  obtain ⟨ha1, hrest1⟩ := hsrc lS₁ h1
  obtain ⟨ha2, hrest2⟩ := hsrc lS₂ h2
  funext C'
  by_cases hC' : C' = .inl ⟦D.crossing a 0⟧
  · rw [hC', ha1, ha2]
  · obtain ⟨C, rfl⟩ := D.saddleResolvedCircleMap_surjective hts hs1 C'
    have hC0 : C ≠ .inl ⟦D.crossing a 0⟧ := fun h0 ↦
      hC' ((D.saddleResolvedCircleMap_eq_crossing_iff hts hs1 C).mpr (Or.inl h0))
    have hC2 : C ≠ .inl ⟦D.crossing a 2⟧ := fun h2' ↦
      hC' ((D.saddleResolvedCircleMap_eq_crossing_iff hts hs1 C).mpr (Or.inr h2'))
    rw [hrest1 C hC0 hC2, hrest2 C hC0 hC2]

/-- Pure `2`-face fiber of intermediate circle labelings along `S ⋖ T ⋖ U`. -/
abbrev PDCodeFaceFiber {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T U : Finset (Fin n)} (h : S ⋖ T) (h' : T ⋖ U)
    (lU : D.ResolvedCircle (cubeState U) → Bool)
    (lS : D.ResolvedCircle (cubeState S) → Bool) : Type :=
  { lT : D.ResolvedCircle (cubeState T) → Bool //
    IsKhovanovEdgeStep D hD h lS lT ∧ IsKhovanovEdgeStep D hD h' lT lU }

private lemma card_pdCodeFaceFiber_cast {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T U : Finset (Fin n)} (h : S ⋖ T) (h' : T ⋖ U)
    (lU : D.ResolvedCircle (cubeState U) → Bool)
    (lS : D.ResolvedCircle (cubeState S) → Bool)
    [Fintype (PDCodeFaceFiber D hD h h' lU lS)] :
    (Fintype.card (PDCodeFaceFiber D hD h h' lU lS) : ℤ) =
      (circleBasis ℤ _).repr
        (covByEdgeMap D hD h' (covByEdgeMap D hD h (circleBasis ℤ _ lS))) lU := by
  classical
  have hexp : covByEdgeMap D hD h (circleBasis ℤ _ lS) =
      ∑ lT : D.ResolvedCircle (cubeState T) → Bool,
        ((circleBasis ℤ _).repr (covByEdgeMap D hD h (circleBasis ℤ _ lS)) lT) •
          circleBasis ℤ _ lT :=
    ((circleBasis ℤ _).sum_repr (covByEdgeMap D hD h (circleBasis ℤ _ lS))).symm
  rw [hexp, map_sum, map_sum]
  change (Fintype.card (PDCodeFaceFiber D hD h h' lU lS) : ℤ) =
    Finsupp.applyAddHom lU (∑ x, (circleBasis ℤ _).repr
      (covByEdgeMap D hD h' (((circleBasis ℤ _).repr
        (covByEdgeMap D hD h (circleBasis ℤ _ lS)) x) • circleBasis ℤ _ x)))
  rw [map_sum]
  simp_rw [map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul]
  have hterm : ∀ lT : D.ResolvedCircle (cubeState T) → Bool,
      ((circleBasis ℤ _).repr (covByEdgeMap D hD h (circleBasis ℤ _ lS)) lT) *
        ((circleBasis ℤ _).repr (covByEdgeMap D hD h' (circleBasis ℤ _ lT)) lU) =
      if IsKhovanovEdgeStep D hD h lS lT ∧ IsKhovanovEdgeStep D hD h' lT lU then 1 else 0 := by
    intro lT
    rcases covByEdgeMap_repr_zero_or_one D hD h lS lT with h1 | h1 <;>
      rcases covByEdgeMap_repr_zero_or_one D hD h' lT lU with h2 | h2 <;>
      · unfold IsKhovanovEdgeStep
        rw [h1, h2]
        simp
  simp_rw [hterm]
  rw [Finset.sum_boole]
  congr 1
  exact Fintype.card_subtype _

lemma card_pdCodeFaceFiber_eq {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T₁ T₂ U : Finset (Fin n)} (h₁ : S ⋖ T₁) (h₁' : T₁ ⋖ U) (h₂ : S ⋖ T₂) (h₂' : T₂ ⋖ U)
    (lU : D.ResolvedCircle (cubeState U) → Bool)
    (lS : D.ResolvedCircle (cubeState S) → Bool)
    [Fintype (PDCodeFaceFiber D hD h₁ h₁' lU lS)]
    [Fintype (PDCodeFaceFiber D hD h₂ h₂' lU lS)] :
    Fintype.card (PDCodeFaceFiber D hD h₁ h₁' lU lS) =
      Fintype.card (PDCodeFaceFiber D hD h₂ h₂' lU lS) := by
  by_cases hT : T₁ = T₂
  · subst hT
    have h1 : h₁ = h₂ := rfl
    have h1' : h₁' = h₂' := rfl
    subst h1 h1'
    convert Fintype.card_congr (Equiv.refl _)
  · apply Nat.cast_injective (R := ℤ)
    rw [card_pdCodeFaceFiber_cast D hD h₁ h₁' lU lS,
      card_pdCodeFaceFiber_cast D hD h₂ h₂' lU lS]
    obtain ⟨a, haS, hT₁⟩ := h₁.exists_finset_insert
    obtain ⟨b, hbS, hT₂⟩ := h₂.exists_finset_insert
    have hab : a ≠ b := fun heq ↦ hT (hT₁.symm.trans (heq ▸ hT₂))
    have haT₁ : a ∈ T₁ := hT₁ ▸ mem_insert_self a S
    have hbT₂ : b ∈ T₂ := hT₂ ▸ mem_insert_self b S
    have hbT₁ : b ∉ T₁ := by rw [← hT₁]; simp [hab.symm, hbS]
    have haT₂ : a ∉ T₂ := by rw [← hT₂]; simp [hab, haS]
    have hU : T₁ ∪ T₂ = U := union_eq_of_covBy_ne h₁ h₂ h₁' h₂' hT
    have hU1 : insert b T₁ = U := by
      rw [← hU, ← hT₁, ← hT₂]; ext x; simp [or_left_comm]
    have hU2 : insert a T₂ = U := by
      rw [← hU, ← hT₁, ← hT₂]; ext x; simp [or_left_comm]
    rw [covByEdgeMap_eq_of_insert D hD h₁ haS hT₁,
      covByEdgeMap_eq_of_insert D hD h₁' hbT₁ hU1,
      covByEdgeMap_eq_of_insert D hD h₂ hbS hT₂,
      covByEdgeMap_eq_of_insert D hD h₂' haT₂ hU2]
    have h1st := cubeState_eq_of_covBy h₁ haS haT₁
    have h1c := cubeState_ne_of_notMem_of_mem haS haT₁
    have h1'st := cubeState_eq_of_covBy h₁' hbT₁ (hU1 ▸ mem_insert_self b T₁)
    have h1'c := cubeState_ne_of_notMem_of_mem hbT₁ (hU1 ▸ mem_insert_self b T₁)
    have h2st := cubeState_eq_of_covBy h₂ hbS hbT₂
    have h2c := cubeState_ne_of_notMem_of_mem hbS hbT₂
    have h2'st := cubeState_eq_of_covBy h₂' haT₂ (hU2 ▸ mem_insert_self a T₂)
    have h2'c := cubeState_ne_of_notMem_of_mem haT₂ (hU2 ▸ mem_insert_self a T₂)
    have hcomm := LinearMap.congr_fun
      (D.resolutionEdgeMap_comp_resolutionEdgeMap_comm h1st h1c h1'st h1'c h2st h2c h2'st h2'c
        (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two h1st h1c)
        (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two h1'st h1'c)
        (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two h2st h2c)
        (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two h2'st h2'c) ℤ)
      (circleBasis ℤ _ lS)
    dsimp only [LinearMap.comp_apply] at hcomm
    rw [hcomm]

/-- Right-turn slot `Fin 4` of a planar diagram code `D` at cube vertex `S` and crossing `c`. -/
@[expose] def pdRightTurnSlot {n : ℕ} (D : PDCode n) (S : Finset (Fin n)) (c : Fin n) : Fin 4 :=
  if D.smoothingChoice (cubeState S) c then 0 else 1

/-- Evaluation of an intermediate labeling in `PDCodeFaceFiber` at the circle containing
`pdRightTurnSlot D S c`. -/
@[expose] def pdRightTurnEval {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T U : Finset (Fin n)} (h : S ⋖ T) (h' : T ⋖ U) (c : Fin n)
    {lU : D.ResolvedCircle (cubeState U) → Bool}
    {lS : D.ResolvedCircle (cubeState S) → Bool}
    (q : PDCodeFaceFiber D hD h h' lU lS) : Bool :=
  q.1 (.inl ⟦D.crossing c (pdRightTurnSlot D S c)⟧)

/-- Pure right ladybug matching bijection on `PDCodeFaceFiber` across a `2`-face
`S ⋖ T₁, T₂ ⋖ U` of a planar diagram code `D`. -/
@[expose] def pdLadybugMatch {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T₁ T₂ U : Finset (Fin n)}
    (h₁ : S ⋖ T₁) (h₁' : T₁ ⋖ U) (h₂ : S ⋖ T₂) (h₂' : T₂ ⋖ U)
    (lU : D.ResolvedCircle (cubeState U) → Bool)
    (lS : D.ResolvedCircle (cubeState S) → Bool) :
    PDCodeFaceFiber D hD h₁ h₁' lU lS ≃ PDCodeFaceFiber D hD h₂ h₂' lU lS := by
  classical
  let _ : Fintype (PDCodeFaceFiber D hD h₁ h₁' lU lS) := Fintype.ofFinite _
  let _ : Fintype (PDCodeFaceFiber D hD h₂ h₂' lU lS) := Fintype.ofFinite _
  exact if hT : T₁ = T₂ then
    hT ▸ Equiv.refl _
  else
    let c₁ := h₁.exists_finset_insert.choose
    let c₂ := h₂.exists_finset_insert.choose
    let c₀ := min c₁ c₂
    if hbij :
        Function.Bijective (pdRightTurnEval D hD h₁ h₁' c₀ (lU := lU) (lS := lS)) ∧
          Function.Bijective (pdRightTurnEval D hD h₂ h₂' c₀ (lU := lU) (lS := lS)) then
      (Equiv.ofBijective _ hbij.1).trans (Equiv.ofBijective _ hbij.2).symm
    else if c₁ < c₂ then
      Fintype.equivOfCardEq (card_pdCodeFaceFiber_eq D hD h₁ h₁' h₂ h₂' lU lS)
    else
      (Fintype.equivOfCardEq (card_pdCodeFaceFiber_eq D hD h₂ h₂' h₁ h₁' lU lS)).symm

/-! ### 2b. Transport and Normalization of Planar Diagrams -/

private lemma repr_reindex_circleBasis {σ τ : Type*} [Finite σ] [Finite τ] (e : σ ≃ τ)
    (x : CircleTensor ℤ σ) (l : σ → Bool) :
    (circleBasis ℤ τ).repr (PiTensorProduct.reindex ℤ (fun _ ↦ DualNumber ℤ) e x) (l ∘ e.symm) =
      (circleBasis ℤ σ).repr x l := by
  classical
  let _ : Fintype (σ → Bool) := Fintype.ofFinite _
  have hx := ((circleBasis ℤ σ).sum_repr x).symm
  conv_lhs => rw [hx, map_sum, map_sum]
  change Finsupp.applyAddHom (l ∘ e.symm) (∑ i, (circleBasis ℤ τ).repr
    (PiTensorProduct.reindex ℤ (fun _ ↦ DualNumber ℤ) e
      (((circleBasis ℤ σ).repr x i) • circleBasis ℤ σ i))) =
    (circleBasis ℤ σ).repr x l
  rw [map_sum]
  simp_rw [map_smul, reindex_circleBasis, Module.Basis.repr_self, Finsupp.applyAddHom_apply,
    Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hbl
    have hne : b ∘ e.symm ≠ l ∘ e.symm := fun heq ↦
      hbl (funext fun s ↦ by simpa using congrFun heq (e s))
    simp [hne]
  · simp

lemma cubeState_map_equiv {n m : ℕ} (σ : Fin n ≃ Fin m) (S : Finset (Fin n)) (i : Fin n) :
    cubeState (S.map σ.toEmbedding) (σ i) = cubeState S i := by
  simp [cubeState_apply]

lemma covBy_map_equiv {n m : ℕ} (σ : Fin n ≃ Fin m) {S T : Finset (Fin n)} (h : S ⋖ T) :
    S.map σ.toEmbedding ⋖ T.map σ.toEmbedding := by
  obtain ⟨a, haS, rfl⟩ := h.exists_finset_insert
  rw [Finset.map_insert]
  exact covBy_insert (by simpa using haS)

lemma resolutionEquiv_isKhovanovEdgeStep {n m : ℕ} {D : PDCode n} {D' : PDCode m}
    (E : D.ResolutionEquiv D') (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    {S T : Finset (Fin n)} (h : S ⋖ T)
    (lS : D.ResolvedCircle (cubeState S) → Bool)
    (lT : D.ResolvedCircle (cubeState T) → Bool) :
    let es := E.smoothingEquiv (cubeState_map_equiv E.crossingEquiv S)
    let et := E.smoothingEquiv (cubeState_map_equiv E.crossingEquiv T)
    IsKhovanovEdgeStep D hD h lS lT ↔
      IsKhovanovEdgeStep D' hD' (covBy_map_equiv E.crossingEquiv h)
        (lS ∘ es.resolvedCircleCongr.symm) (lT ∘ et.resolvedCircleCongr.symm) := by
  intro es et
  obtain ⟨a, haS, hT⟩ := h.exists_finset_insert
  have haS' : E.crossingEquiv a ∉ S.map E.crossingEquiv.toEmbedding := by simpa using haS
  have hT' : insert (E.crossingEquiv a) (S.map E.crossingEquiv.toEmbedding) =
      T.map E.crossingEquiv.toEmbedding := by
    rw [← hT, Finset.map_insert]; rfl
  obtain ⟨slots, hslots⟩ := E.exists_slots a
  have hhalf : es.halfEdgeEquiv = et.halfEdgeEquiv := by
    rw [E.smoothingEquiv_halfEdgeEquiv, E.smoothingEquiv_halfEdgeEquiv]
  have hiso : es.crossinglessEquiv = et.crossinglessEquiv := by
    rw [E.smoothingEquiv_crossinglessEquiv, E.smoothingEquiv_crossinglessEquiv]
  have hcross : ∀ k, es.halfEdgeEquiv (D.crossing a k) =
      D'.crossing (E.crossingEquiv a) (slots k) := by
    intro k; rw [E.smoothingEquiv_halfEdgeEquiv]; exact hslots k
  have hst := cubeState_eq_of_covBy h haS (hT ▸ mem_insert_self a S)
  have hc := cubeState_ne_of_notMem_of_mem haS (hT ▸ mem_insert_self a S)
  have hst' := cubeState_eq_of_covBy (covBy_map_equiv E.crossingEquiv h) haS'
    (hT' ▸ mem_insert_self _ _)
  have hc' := cubeState_ne_of_notMem_of_mem haS' (hT' ▸ mem_insert_self _ _)
  have hreindex := es.reindex_resolutionEdgeMap et hhalf hiso slots hcross hst hc hst' hc'
    (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc)
    (hD'.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst' hc') ℤ (circleBasis ℤ _ lS)
  rw [reindex_circleBasis] at hreindex
  unfold IsKhovanovEdgeStep
  rw [covByEdgeMap_eq_of_insert D hD h haS hT,
    covByEdgeMap_eq_of_insert D' hD' (covBy_map_equiv E.crossingEquiv h) haS' hT',
    ← hreindex, repr_reindex_circleBasis]

/-- Equivalence of `2`-face fibers induced by a resolution equivalence
`E : D.ResolutionEquiv D'`. -/
@[expose] def resolutionEquivFaceFiberEquiv {n m : ℕ} {D : PDCode n} {D' : PDCode m}
    (E : D.ResolutionEquiv D') (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    {S T U : Finset (Fin n)} (h : S ⋖ T) (h' : T ⋖ U)
    (lU : D.ResolvedCircle (cubeState U) → Bool)
    (lS : D.ResolvedCircle (cubeState S) → Bool) :
    PDCodeFaceFiber D hD h h' lU lS ≃
      PDCodeFaceFiber D' hD' (covBy_map_equiv E.crossingEquiv h)
        (covBy_map_equiv E.crossingEquiv h')
        (lU ∘ (E.smoothingEquiv (cubeState_map_equiv E.crossingEquiv U)).resolvedCircleCongr.symm)
        (lS ∘
          (E.smoothingEquiv (cubeState_map_equiv E.crossingEquiv S)).resolvedCircleCongr.symm) :=
  let et := (E.smoothingEquiv (cubeState_map_equiv E.crossingEquiv T)).resolvedCircleCongr
  { toFun := fun q ↦ ⟨q.1 ∘ et.symm,
      (resolutionEquiv_isKhovanovEdgeStep E hD hD' h lS q.1).mp q.2.1,
      (resolutionEquiv_isKhovanovEdgeStep E hD hD' h' q.1 lU).mp q.2.2⟩
    invFun := fun q' ↦ ⟨q'.1 ∘ et,
      (resolutionEquiv_isKhovanovEdgeStep E hD hD' h lS (q'.1 ∘ et)).mpr (by
        have hcomp : (q'.1 ∘ et) ∘ et.symm = q'.1 := funext fun x ↦ by simp
        simpa [et, hcomp] using q'.2.1),
      (resolutionEquiv_isKhovanovEdgeStep E hD hD' h' (q'.1 ∘ et) lU).mpr (by
        have hcomp : (q'.1 ∘ et) ∘ et.symm = q'.1 := funext fun x ↦ by simp
        simpa [et, hcomp] using q'.2.2)⟩
    left_inv := fun q ↦ Subtype.ext (funext fun x ↦ by simp)
    right_inv := fun q' ↦ Subtype.ext (funext fun x ↦ by simp) }

lemma isKhovanovEdgeStep_inr {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T : Finset (Fin n)} (h : S ⋖ T)
    {lS : D.ResolvedCircle (cubeState S) → Bool}
    {lT : D.ResolvedCircle (cubeState T) → Bool}
    (hstep : IsKhovanovEdgeStep D hD h lS lT)
    (j : Fin D.crossinglessComponentCount) : lT (.inr j) = lS (.inr j) := by
  classical
  obtain ⟨a, haS, hT⟩ := h.exists_finset_insert
  have hst := cubeState_eq_of_covBy h haS (hT ▸ mem_insert_self a S)
  have hc := cubeState_ne_of_notMem_of_mem haS (hT ▸ mem_insert_self a S)
  rcases hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc with hs | ht
  · rw [isKhovanovEdgeStep_iff_merge D hD h haS hT hs] at hstep
    rw [hstep.2]
    have hs1 := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs
    have hiff : (∃ C', D.saddleResolvedCircleMap hst hs1 C' = .inr j ∧ lS C' = true) ↔
        lS (.inr j) = true := by
      constructor
      · rintro ⟨C' | j', hmap, htr⟩
        · rw [D.saddleResolvedCircleMap_inl] at hmap; cases hmap
        · rw [D.saddleResolvedCircleMap_inr] at hmap; cases Sum.inr.inj hmap; exact htr
      · intro htr; exact ⟨.inr j, D.saddleResolvedCircleMap_inr _ _ j, htr⟩
    cases hval : lS (.inr j) <;> simp [hiff, hval]
  · rw [isKhovanovEdgeStep_iff_split D hD h haS hT ht] at hstep
    have hts : ∀ r, r ≠ a → cubeState T r = cubeState S r := fun r hr ↦ (hst r hr).symm
    have hs1 := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hts hc.symm ht
    split_ifs at hstep
    · rw [hstep]; dsimp only; rw [D.saddleResolvedCircleMap_inr]
    · rcases hstep with hstep | hstep <;>
        rw [hstep, Function.update_of_ne (by simp), D.saddleResolvedCircleMap_inr]

/-- Equivalence between resolved circles of `D.resolveCrossing c t` at cube vertex `S` and those of
`D` at the lifted cube vertex `resolveCrossingVertex c t S`. -/
def resolveCircleEquiv {n : ℕ} (D : PDCode (n + 1)) (c : Fin (n + 1)) (t : Bool)
    (S : Finset (Fin n)) :
    (D.resolveCrossing c t).ResolvedCircle (cubeState S) ≃
      D.ResolvedCircle (cubeState (resolveCrossingVertex c t S)) :=
  (D.resolveCrossingResolvedCircleEquiv c t (cubeState S)).trans
    (Equiv.cast (congrArg D.ResolvedCircle (cubeState_resolveCrossingVertex c t S).symm))

private lemma resolveCircleEquiv_inl_mk {n : ℕ} (D : PDCode (n + 1)) (c : Fin (n + 1)) (t : Bool)
    (S : Finset (Fin n)) (i : Fin n) (k : Fin 4) :
    resolveCircleEquiv D c t S (.inl ⟦crossingSlotEquiv n (i, k)⟧) =
      .inl ⟦D.crossing (c.succAbove i) k⟧ := by
  have hcast : ∀ {u v : Fin (n + 1) → Bool} (h : u = v) (x : Fin (4 * (n + 1))),
      Equiv.cast (congrArg D.ResolvedCircle h) (.inl ⟦x⟧) = .inl ⟦x⟧ := by
    rintro u v rfl x; rfl
  rw [resolveCircleEquiv, Equiv.trans_apply, resolveCrossingResolvedCircleEquiv_inl_mk,
    hcast (cubeState_resolveCrossingVertex c t S).symm]

private lemma resolveCrossing_reindex_cast {n : ℕ} (D : PDCode (n + 1)) (c : Fin (n + 1)) (t : Bool)
    {s s' : Fin n → Bool} {u u' : Fin (n + 1) → Bool}
    (hu : c.insertNth t s = u) (hu' : c.insertNth t s' = u') {a : Fin n}
    (hss' : ∀ j, j ≠ a → s j = s' j) (ha : s a ≠ s' a)
    (h1 : #((D.resolveCrossing c t).circlesAt s a) = 2 ∨
      #((D.resolveCrossing c t).circlesAt s' a) = 2)
    (huu' : ∀ j, j ≠ c.succAbove a → u j = u' j) (hua : u (c.succAbove a) ≠ u' (c.succAbove a))
    (h2 : #(D.circlesAt u (c.succAbove a)) = 2 ∨ #(D.circlesAt u' (c.succAbove a)) = 2)
    (lS : D.ResolvedCircle u → Bool) (lT : D.ResolvedCircle u' → Bool) :
    let eS := (D.resolveCrossingResolvedCircleEquiv c t s).trans
      (Equiv.cast (congrArg D.ResolvedCircle hu))
    let eT := (D.resolveCrossingResolvedCircleEquiv c t s').trans
      (Equiv.cast (congrArg D.ResolvedCircle hu'))
    (circleBasis ℤ _).repr ((D.resolveCrossing c t).resolutionEdgeMap hss' ha h1 ℤ
      (circleBasis ℤ _ (lS ∘ eS))) (lT ∘ eT) =
      (circleBasis ℤ _).repr (D.resolutionEdgeMap huu' hua h2 ℤ (circleBasis ℤ _ lS)) lT := by
  subst hu hu'
  intro eS eT
  have hreindex := D.reindex_resolveCrossingResolvedCircleEquiv_resolutionEdgeMap c t hss' ha huu'
    hua ℤ h1 h2 (circleBasis ℤ _ (lS ∘ D.resolveCrossingResolvedCircleEquiv c t s))
  rw [reindex_circleBasis] at hreindex
  have hcompS : (lS ∘ D.resolveCrossingResolvedCircleEquiv c t s) ∘
      (D.resolveCrossingResolvedCircleEquiv c t s).symm = lS := funext fun x ↦ by simp
  rw [hcompS] at hreindex
  have hrepr := repr_reindex_circleBasis (D.resolveCrossingResolvedCircleEquiv c t s')
    ((D.resolveCrossing c t).resolutionEdgeMap hss' ha h1 ℤ
      (circleBasis ℤ _ (lS ∘ D.resolveCrossingResolvedCircleEquiv c t s)))
    (lT ∘ D.resolveCrossingResolvedCircleEquiv c t s')
  have hcompT : (lT ∘ D.resolveCrossingResolvedCircleEquiv c t s') ∘
      (D.resolveCrossingResolvedCircleEquiv c t s').symm = lT := funext fun x ↦ by simp
  rw [hcompT, hreindex] at hrepr
  exact hrepr.symm

lemma resolveCrossing_isKhovanovEdgeStep {n : ℕ} (D : PDCode (n + 1)) (hD : D.IsPlanar)
    (c : Fin (n + 1)) (t : Bool) {S T : Finset (Fin n)} (h : S ⋖ T)
    (lS : D.ResolvedCircle (cubeState (resolveCrossingVertex c t S)) → Bool)
    (lT : D.ResolvedCircle (cubeState (resolveCrossingVertex c t T)) → Bool) :
    IsKhovanovEdgeStep (D.resolveCrossing c t) (IsPlanar.resolveCrossing D c t hD) h
      (lS ∘ resolveCircleEquiv D c t S)
      (lT ∘ resolveCircleEquiv D c t T) ↔
      IsKhovanovEdgeStep D hD (covBy_resolveCrossingVertex c t h) lS lT := by
  obtain ⟨a, haS, hT⟩ := h.exists_finset_insert
  have haS' : c.succAbove a ∉ resolveCrossingVertex c t S := by simpa using haS
  have hT' : insert (c.succAbove a) (resolveCrossingVertex c t S) =
      resolveCrossingVertex c t T := by
    rw [← hT, resolveCrossingVertex_insert]
  have hD' : (D.resolveCrossing c t).IsPlanar := IsPlanar.resolveCrossing D c t hD
  unfold IsKhovanovEdgeStep
  rw [covByEdgeMap_eq_of_insert (D.resolveCrossing c t) hD' h haS hT,
    covByEdgeMap_eq_of_insert D hD (covBy_resolveCrossingVertex c t h) haS' hT']
  have hst := cubeState_eq_of_covBy h haS (hT ▸ mem_insert_self a S)
  have hc := cubeState_ne_of_notMem_of_mem haS (hT ▸ mem_insert_self a S)
  have hVst := cubeState_eq_of_covBy (covBy_resolveCrossingVertex c t h) haS'
    (hT' ▸ mem_insert_self _ _)
  have hVc := cubeState_ne_of_notMem_of_mem haS' (hT' ▸ mem_insert_self _ _)
  dsimp only [resolveCircleEquiv]
  rw [resolveCrossing_reindex_cast D c t (cubeState_resolveCrossingVertex c t S).symm
    (cubeState_resolveCrossingVertex c t T).symm hst hc
    (hD'.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc) hVst hVc
    (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hVst hVc) lS lT]

/-- Equivalence of `2`-face fibers induced by resolving an inactive crossing `c` with smoothing `t`.
-/
@[expose]
def resolveCrossingFaceFiberEquiv {n : ℕ} (D : PDCode (n + 1)) (hD : D.IsPlanar)
    (c : Fin (n + 1)) (t : Bool) {S T U : Finset (Fin n)} (h : S ⋖ T) (h' : T ⋖ U)
    (lU : D.ResolvedCircle (cubeState (resolveCrossingVertex c t U)) → Bool)
    (lS : D.ResolvedCircle (cubeState (resolveCrossingVertex c t S)) → Bool) :
    PDCodeFaceFiber (D.resolveCrossing c t) (IsPlanar.resolveCrossing D c t hD) h h'
      (lU ∘ resolveCircleEquiv D c t U)
      (lS ∘ resolveCircleEquiv D c t S) ≃
      PDCodeFaceFiber D hD (covBy_resolveCrossingVertex c t h)
        (covBy_resolveCrossingVertex c t h') lU lS :=
  let eT := resolveCircleEquiv D c t T
  { toFun := fun q ↦ ⟨q.1 ∘ eT.symm,
      (resolveCrossing_isKhovanovEdgeStep D hD c t h lS (q.1 ∘ eT.symm)).mp (by
        have hcomp : (q.1 ∘ eT.symm) ∘ eT = q.1 := funext fun x ↦ by simp
        simpa [eT, hcomp] using q.2.1),
      (resolveCrossing_isKhovanovEdgeStep D hD c t h' (q.1 ∘ eT.symm) lU).mp (by
        have hcomp : (q.1 ∘ eT.symm) ∘ eT = q.1 := funext fun x ↦ by simp
        simpa [eT, hcomp] using q.2.2)⟩
    invFun := fun q' ↦ ⟨q'.1 ∘ eT,
      (resolveCrossing_isKhovanovEdgeStep D hD c t h lS q'.1).mpr q'.2.1,
      (resolveCrossing_isKhovanovEdgeStep D hD c t h' q'.1 lU).mpr q'.2.2⟩
    left_inv := fun q ↦ Subtype.ext (funext fun x ↦ by simp)
    right_inv := fun q' ↦ Subtype.ext (funext fun x ↦ by simp) }

lemma resolveCrossing_pdRightTurnEval {n : ℕ} (D : PDCode (n + 1)) (hD : D.IsPlanar)
    (c : Fin (n + 1)) (t : Bool) {S T U : Finset (Fin n)} (h : S ⋖ T) (h' : T ⋖ U) (i : Fin n)
    {lU : D.ResolvedCircle (cubeState (resolveCrossingVertex c t U)) → Bool}
    {lS : D.ResolvedCircle (cubeState (resolveCrossingVertex c t S)) → Bool}
    (q : PDCodeFaceFiber (D.resolveCrossing c t) (IsPlanar.resolveCrossing D c t hD) h h'
      (lU ∘ resolveCircleEquiv D c t U)
      (lS ∘ resolveCircleEquiv D c t S)) :
    pdRightTurnEval (D.resolveCrossing c t) (IsPlanar.resolveCrossing D c t hD) h h' i q =
      pdRightTurnEval D hD (covBy_resolveCrossingVertex c t h)
        (covBy_resolveCrossingVertex c t h') (c.succAbove i)
        (resolveCrossingFaceFiberEquiv D hD c t h h' lU lS q) := by
  have hslot : pdRightTurnSlot (D.resolveCrossing c t) S i =
      pdRightTurnSlot D (resolveCrossingVertex c t S) (c.succAbove i) := by
    unfold pdRightTurnSlot
    rw [cubeState_resolveCrossingVertex, D.smoothingChoice_insertNth_succAbove c t (cubeState S) i]
  unfold pdRightTurnEval resolveCrossingFaceFiberEquiv
  dsimp only [Equiv.coe_fn_mk, Function.comp_apply]
  rw [← hslot, ← resolveCircleEquiv_inl_mk D c t T i (pdRightTurnSlot _ S i),
    Equiv.symm_apply_apply]
  have hcr : (D.resolveCrossing c t).crossing i (pdRightTurnSlot (D.resolveCrossing c t) S i) =
      crossingSlotEquiv n (i, pdRightTurnSlot (D.resolveCrossing c t) S i) := by
    simp [crossing_apply, resolveCrossing_halfEdge]
  rw [hcr]

private def rotateOverAux {n : ℕ} (D : PDCode n) : ∀ k ≤ n,
    Σ' (D' : PDCode n),
      (E : D.ResolutionEquiv D') ×'
      PLift (E.crossingEquiv = Equiv.refl _ ∧
        E.halfEdgeEquiv = Equiv.refl _ ∧
        (D'.IsPlanar ↔ D.IsPlanar) ∧
        (∀ i : Fin n, i.val < k → D'.overPair i = true) ∧
        (∀ (S : Finset (Fin n)) (i : Fin n), i ∉ S →
          D'.crossing i (pdRightTurnSlot D' S i) = D.crossing i (pdRightTurnSlot D S i)))
  | 0, _ =>
    ⟨D, ResolutionEquiv.refl D,
      ⟨ResolutionEquiv.refl_crossingEquiv D, ResolutionEquiv.refl_halfEdgeEquiv D,
        Iff.rfl, fun _ h ↦ by omega, fun _ _ _ ↦ rfl⟩⟩
  | k + 1, hk =>
    let ⟨D₁, E₁, ⟨hc₁, hh₁, hp₁, ho₁, hr₁⟩⟩ := rotateOverAux D k (Nat.le_of_succ_le hk)
    let j : Fin n := ⟨k, hk⟩
    if hj : D₁.overPair j = true then
      ⟨D₁, E₁, ⟨hc₁, hh₁, hp₁, fun i hi ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
        · exact ho₁ i hlt
        · have hij : i = j := Fin.ext heq
          exact hij ▸ hj, hr₁⟩⟩
    else
      ⟨D₁.rotateCrossing j, E₁.trans (ResolutionEquiv.rotateCrossing D₁ j),
        ⟨by simp [hc₁], by simp [hh₁], (D₁.isPlanar_rotateCrossing j).trans hp₁,
          fun i hi ↦ by
            by_cases hij : i = j
            · subst hij; simp [Bool.eq_false_iff.2 hj]
            · rw [rotateCrossing_overPair_of_ne D₁ j hij]
              have hne : i.val ≠ k := fun heq ↦ hij (Fin.ext heq)
              exact ho₁ i (by omega),
          fun S i hiS ↦ by
            rw [← hr₁ S i hiS]
            by_cases hij : i = j
            · subst hij
              have hst : cubeState S j = true := by simp [cubeState_apply, hiS]
              have hf : D₁.overPair j = false := Bool.eq_false_iff.2 hj
              have hs1 : pdRightTurnSlot D₁ S j = 1 := by
                simp [pdRightTurnSlot, hst, hf]
              have hs2 : pdRightTurnSlot (D₁.rotateCrossing j) S j = 0 := by
                simp [pdRightTurnSlot, hst, hf]
              rw [hs1, hs2, crossing_apply, crossing_apply, rotateCrossing_crossing_self]
              rfl
            · have hs : pdRightTurnSlot (D₁.rotateCrossing j) S i = pdRightTurnSlot D₁ S i := by
                have hsc := congrFun (D₁.smoothingChoice_rotateCrossing j (cubeState S)) i
                simp [pdRightTurnSlot, hsc, hij]
              rw [hs, crossing_apply, crossing_apply, rotateCrossing_crossing_of_ne D₁ j hij]⟩⟩

/-- Normalize a planar diagram code `D` via crossing rotations and half-edge relabeling so that
`D'.halfEdge = 1` and `D'.overPair i = true` for every crossing `i`, preserving crossing indices,
planarity, and right-turn half-edges. -/
def normalizePDCode {n : ℕ} (D : PDCode n) :
    Σ' (D' : PDCode n),
      (E : D.ResolutionEquiv D') ×'
      PLift (E.crossingEquiv = Equiv.refl _ ∧
        (D'.IsPlanar ↔ D.IsPlanar) ∧
        D'.halfEdge = 1 ∧
        (∀ i : Fin n, D'.overPair i = true) ∧
        (∀ (S : Finset (Fin n)) (i : Fin n), i ∉ S →
          E.halfEdgeEquiv (D.crossing i (pdRightTurnSlot D S i)) =
            D'.crossing i (pdRightTurnSlot D' S i))) :=
  let ⟨D₁, E₁, ⟨hc₁, hh₁, hp₁, ho₁, hr₁⟩⟩ := rotateOverAux D n le_rfl
  let D₂ := D₁.relabel D₁.halfEdge.symm (Equiv.refl _)
  ⟨D₂, E₁.trans (ResolutionEquiv.relabel D₁ D₁.halfEdge.symm (Equiv.refl _)),
    ⟨by simp [hc₁], (D₁.isPlanar_relabel _ _).trans hp₁,
      by simp [D₂, relabel_halfEdge]; rfl,
      fun i ↦ by simpa [D₂, relabel_overPair] using ho₁ i i.isLt,
      fun S i hiS ↦ by
        have hslot : pdRightTurnSlot D₂ S i = pdRightTurnSlot D₁ S i := by
          simp [D₂, pdRightTurnSlot, smoothingChoice_relabel]
        rw [ResolutionEquiv.trans_halfEdgeEquiv, ResolutionEquiv.relabel_halfEdgeEquiv,
          Equiv.trans_apply, hh₁, Equiv.refl_apply, ← hr₁ S i hiS, hslot]
        simp [D₂]⟩⟩

/-! ### 3. Symmetry of the Right Ladybug Matching -/

lemma pdLadybugMatch_symm {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T₁ T₂ U : Finset (Fin n)}
    (h₁ : S ⋖ T₁) (h₁' : T₁ ⋖ U) (h₂ : S ⋖ T₂) (h₂' : T₂ ⋖ U)
    (lU : D.ResolvedCircle (cubeState U) → Bool)
    (lS : D.ResolvedCircle (cubeState S) → Bool) :
    (pdLadybugMatch D hD h₁ h₁' h₂ h₂' lU lS).symm =
      pdLadybugMatch D hD h₂ h₂' h₁ h₁' lU lS := by
  classical
  unfold pdLadybugMatch
  by_cases hT : T₁ = T₂
  · subst hT
    have hh : h₁ = h₂ := rfl
    have hh' : h₁' = h₂' := rfl
    subst hh hh'
    simp
  · have hT' : T₂ ≠ T₁ := Ne.symm hT
    have hc_ne : h₁.exists_finset_insert.choose ≠ h₂.exists_finset_insert.choose :=
      fun hc ↦ hT <| by
        have ht1 := h₁.exists_finset_insert.choose_spec.2
        have ht2 := h₂.exists_finset_insert.choose_spec.2
        rw [← ht1, ← ht2, hc]
    have hmin : min h₂.exists_finset_insert.choose h₁.exists_finset_insert.choose =
        min h₁.exists_finset_insert.choose h₂.exists_finset_insert.choose := min_comm _ _
    rw [dite_eq_right hT, dite_eq_right hT']
    simp_rw [hmin]
    have hbij_iff :
        (Function.Bijective (pdRightTurnEval D hD h₁ h₁'
            (min h₁.exists_finset_insert.choose h₂.exists_finset_insert.choose)
            (lU := lU) (lS := lS)) ∧
          Function.Bijective (pdRightTurnEval D hD h₂ h₂'
            (min h₁.exists_finset_insert.choose h₂.exists_finset_insert.choose)
            (lU := lU) (lS := lS))) ↔
        (Function.Bijective (pdRightTurnEval D hD h₂ h₂'
            (min h₁.exists_finset_insert.choose h₂.exists_finset_insert.choose)
            (lU := lU) (lS := lS)) ∧
          Function.Bijective (pdRightTurnEval D hD h₁ h₁'
            (min h₁.exists_finset_insert.choose h₂.exists_finset_insert.choose)
            (lU := lU) (lS := lS))) := and_comm
    by_cases hbij :
        Function.Bijective (pdRightTurnEval D hD h₁ h₁'
          (min h₁.exists_finset_insert.choose h₂.exists_finset_insert.choose)
          (lU := lU) (lS := lS)) ∧
        Function.Bijective (pdRightTurnEval D hD h₂ h₂'
          (min h₁.exists_finset_insert.choose h₂.exists_finset_insert.choose)
          (lU := lU) (lS := lS))
    · have hbij' := hbij_iff.mp hbij
      rw [dite_eq_left_of_eq_true (eq_true hbij), dite_eq_left_of_eq_true (eq_true hbij')]
      ext q; rfl
    · have hbij' := mt hbij_iff.mpr hbij
      rw [dite_eq_right_of_eq_false (eq_false hbij), dite_eq_right_of_eq_false (eq_false hbij')]
      rcases lt_trichotomy h₁.exists_finset_insert.choose h₂.exists_finset_insert.choose with
        hlt | heq | hgt
      · have hnot : ¬ h₂.exists_finset_insert.choose < h₁.exists_finset_insert.choose := asymm hlt
        simp only [hlt, hnot, ↓reduceIte]
      · exact absurd heq hc_ne
      · have hnot : ¬ h₁.exists_finset_insert.choose < h₂.exists_finset_insert.choose := asymm hgt
        simp only [hnot, hgt, ↓reduceIte, Equiv.symm_symm]

/-! ### 4. Public API Lemmas for Right-Turn Evaluations and Ladybug Matchings -/

lemma pdRightTurnSlot_def {n : ℕ} (D : PDCode n) (S : Finset (Fin n)) (c : Fin n) :
    pdRightTurnSlot D S c = if D.smoothingChoice (cubeState S) c then 0 else 1 := rfl

lemma pdRightTurnEval_def {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T U : Finset (Fin n)} (h : S ⋖ T) (h' : T ⋖ U) (c : Fin n)
    {lU : D.ResolvedCircle (cubeState U) → Bool}
    {lS : D.ResolvedCircle (cubeState S) → Bool}
    (q : PDCodeFaceFiber D hD h h' lU lS) :
    pdRightTurnEval D hD h h' c q = q.1 (.inl ⟦D.crossing c (pdRightTurnSlot D S c)⟧) := rfl

@[simp] lemma pdLadybugMatch_refl {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T U : Finset (Fin n)} (h : S ⋖ T) (h' : T ⋖ U)
    (lU : D.ResolvedCircle (cubeState U) → Bool)
    (lS : D.ResolvedCircle (cubeState S) → Bool) :
    pdLadybugMatch D hD h h' h h' lU lS = Equiv.refl _ := by
  unfold pdLadybugMatch; simp

lemma pdLadybugMatch_of_bijective {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T₁ T₂ U : Finset (Fin n)}
    (h₁ : S ⋖ T₁) (h₁' : T₁ ⋖ U) (h₂ : S ⋖ T₂) (h₂' : T₂ ⋖ U)
    (lU : D.ResolvedCircle (cubeState U) → Bool)
    (lS : D.ResolvedCircle (cubeState S) → Bool)
    (hT : T₁ ≠ T₂)
    (hbij :
      let c₀ := min h₁.exists_finset_insert.choose h₂.exists_finset_insert.choose
      Function.Bijective (pdRightTurnEval D hD h₁ h₁' c₀ (lU := lU) (lS := lS)) ∧
      Function.Bijective (pdRightTurnEval D hD h₂ h₂' c₀ (lU := lU) (lS := lS))) :
    pdLadybugMatch D hD h₁ h₁' h₂ h₂' lU lS =
      (Equiv.ofBijective _ hbij.1).trans (Equiv.ofBijective _ hbij.2).symm := by
  unfold pdLadybugMatch
  rw [dite_eq_right hT, dite_eq_left_of_eq_true (eq_true hbij)]

@[simp] lemma resolutionEquivFaceFiberEquiv_coe_apply {n m : ℕ} {D : PDCode n} {D' : PDCode m}
    (E : D.ResolutionEquiv D') (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    {S T U : Finset (Fin n)} (h : S ⋖ T) (h' : T ⋖ U)
    (lU : D.ResolvedCircle (cubeState U) → Bool)
    (lS : D.ResolvedCircle (cubeState S) → Bool)
    (q : PDCodeFaceFiber D hD h h' lU lS) :
    (resolutionEquivFaceFiberEquiv E hD hD' h h' lU lS q).1 =
      q.1 ∘ (E.smoothingEquiv (cubeState_map_equiv E.crossingEquiv T)).resolvedCircleCongr.symm :=
  rfl

@[simp] lemma resolveCrossingFaceFiberEquiv_coe_apply {n : ℕ} (D : PDCode (n + 1)) (hD : D.IsPlanar)
    (c : Fin (n + 1)) (t : Bool) {S T U : Finset (Fin n)} (h : S ⋖ T) (h' : T ⋖ U)
    (lU : D.ResolvedCircle (cubeState (resolveCrossingVertex c t U)) → Bool)
    (lS : D.ResolvedCircle (cubeState (resolveCrossingVertex c t S)) → Bool)
    (q : PDCodeFaceFiber (D.resolveCrossing c t) (IsPlanar.resolveCrossing D c t hD) h h'
      (lU ∘ resolveCircleEquiv D c t U) (lS ∘ resolveCircleEquiv D c t S)) :
    (resolveCrossingFaceFiberEquiv D hD c t h h' lU lS q).1 =
      q.1 ∘ (resolveCircleEquiv D c t T).symm := rfl

@[simp] lemma resolveCrossingFaceFiberEquiv_symm_coe_apply {n : ℕ} (D : PDCode (n + 1))
    (hD : D.IsPlanar) (c : Fin (n + 1)) (t : Bool)
    {S T U : Finset (Fin n)} (h : S ⋖ T) (h' : T ⋖ U)
    (lU : D.ResolvedCircle (cubeState (resolveCrossingVertex c t U)) → Bool)
    (lS : D.ResolvedCircle (cubeState (resolveCrossingVertex c t S)) → Bool)
    (q' : PDCodeFaceFiber D hD (covBy_resolveCrossingVertex c t h)
      (covBy_resolveCrossingVertex c t h') lU lS) :
    ((resolveCrossingFaceFiberEquiv D hD c t h h' lU lS).symm q').1 =
      q'.1 ∘ resolveCircleEquiv D c t T := rfl

end PaperLib.KhovanovHomotopy
