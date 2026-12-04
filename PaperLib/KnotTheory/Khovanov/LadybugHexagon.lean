module

public import PaperLib.KnotTheory.Khovanov.LadybugCertBridge
public import PaperLib.KnotTheory.Khovanov.BurnsideCube

import PaperLib.KnotTheory.Khovanov.LadybugBridge
import PaperLib.KnotTheory.Khovanov.LadybugCerts
import PaperLib.KnotTheory.Khovanov.LadybugLifts
import TauCeti.KnotTheory.PDCode.RotateCrossing

/-!
# Planar Three-Cube Ladybug Hexagon Coherence

This module completes the unconditional proof (under standard Lean axioms) that the pure
`PDCode`-level right ladybug matching `pdLadybugMatch` satisfies `3`-dimensional cube hexagon
coherence across every non-degenerate `3`-subcube of every planar diagram code `D : PDCode n`,
and provides the Burnside-cube coherence bridge `BurnsideCubeFunctor.isThreeCubeCoherent_of_pdCode`.

## References

* R. Lipshitz and S. Sarkar, *A Khovanov stable homotopy type*, J. Amer. Math. Soc. **27** (2014),
  983–1042, Lemmas 5.5 and 5.7 (doi:10.1090/s0894-0347-2014-00785-2).
* T. Lawson, R. Lipshitz, and S. Sarkar, *Khovanov homotopy type, Burnside category and products*,
  Geom. Topol. **24** (2020), 623–718, Prop. 6.1 (doi:10.2140/gt.2020.24.623).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Bicategory Finset TauCeti TauCeti.PDCode TauCeti.Khovanov

namespace PaperLib.KhovanovHomotopy

/-! ### 3. Non-Ladybug `n = 3` Subsingleton Lemma -/

private lemma pdCodeFaceFiber_subsingleton_of_not_ladybug {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {A B₁ B₂ C : Finset (Fin n)} {a b : Fin n}
    (h₁ : A ⋖ B₁) (h₁' : B₁ ⋖ C) (h₂ : A ⋖ B₂) (h₂' : B₂ ⋖ C)
    (haA : a ∉ A) (hB₁ : insert a A = B₁) (hbA : b ∉ A) (hB₂ : insert b A = B₂)
    (hab : a ≠ b) (hC₁ : insert b B₁ = C) (hC₂ : insert a B₂ = C)
    (hnot : ¬ (Fintype.card (D.CrossingCircle (cubeState B₁)) =
        Fintype.card (D.CrossingCircle (cubeState A)) + 1 ∧
      Fintype.card (D.CrossingCircle (cubeState B₂)) =
        Fintype.card (D.CrossingCircle (cubeState A)) + 1 ∧
      Fintype.card (D.CrossingCircle (cubeState C)) =
        Fintype.card (D.CrossingCircle (cubeState A))))
    (lC : D.ResolvedCircle (cubeState C) → Bool)
    (lA : D.ResolvedCircle (cubeState A) → Bool) :
    Subsingleton (PDCodeFaceFiber D hD h₁ h₁' lC lA) := by
  classical
  have hbB₁ : b ∉ B₁ := by rw [← hB₁, mem_insert]; push Not; exact ⟨hab.symm, hbA⟩
  have haB₂ : a ∉ B₂ := by rw [← hB₂, mem_insert]; push Not; exact ⟨hab, haA⟩
  have h1st := cubeState_eq_of_covBy h₁ haA (hB₁ ▸ mem_insert_self a A)
  have h1c := cubeState_ne_of_notMem_of_mem haA (hB₁ ▸ mem_insert_self a A)
  have h1'st := cubeState_eq_of_covBy h₁' hbB₁ (hC₁ ▸ mem_insert_self b B₁)
  have h1'c := cubeState_ne_of_notMem_of_mem hbB₁ (hC₁ ▸ mem_insert_self b B₁)
  have h2st := cubeState_eq_of_covBy h₂ hbA (hB₂ ▸ mem_insert_self b A)
  have h2c := cubeState_ne_of_notMem_of_mem hbA (hB₂ ▸ mem_insert_self b A)
  have h2'st := cubeState_eq_of_covBy h₂' haB₂ (hC₂ ▸ mem_insert_self a B₂)
  have h2'c := cubeState_ne_of_notMem_of_mem haB₂ (hC₂ ▸ mem_insert_self a B₂)
  rcases hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two h1st h1c with h1m | h1s
  · exact ⟨fun x y ↦ Subtype.ext (isKhovanovEdgeStep_merge_unique D hD h₁ haA hB₁ h1m x.2.1 y.2.1)⟩
  · rcases hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two h1'st h1'c with h1'm | h1's
    · rcases hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two h2st h2c with h2m | h2s
      · let _ : Fintype (PDCodeFaceFiber D hD h₁ h₁' lC lA) := Fintype.ofFinite _
        let _ : Fintype (PDCodeFaceFiber D hD h₂ h₂' lC lA) := Fintype.ofFinite _
        have hs2 : Subsingleton (PDCodeFaceFiber D hD h₂ h₂' lC lA) :=
          ⟨fun x y ↦ Subtype.ext (isKhovanovEdgeStep_merge_unique D hD h₂ hbA hB₂ h2m x.2.1 y.2.1)⟩
        exact Fintype.card_le_one_iff_subsingleton.1
          ((card_pdCodeFaceFiber_eq D hD h₁ h₁' h₂ h₂' lC lA).trans_le
            (Fintype.card_le_one_iff_subsingleton.2 hs2))
      · exfalso; apply hnot
        have hc1 := (card_crossingCircle_of_saddle_two D h₁ haA hB₁).2 h1s
        have hc2 := (card_crossingCircle_of_saddle_two D h₂ hbA hB₂).2 h2s
        have hc1' := (card_crossingCircle_of_saddle_two D h₁' hbB₁ hC₁).1 h1'm
        exact ⟨hc1, hc2, by omega⟩
    · exact ⟨fun x y ↦ Subtype.ext
        (isKhovanovEdgeStep_split_unique_src D hD h₁' hbB₁ hC₁ h1's x.2.2 y.2.2)⟩

private def IsLadybugFace3 (D : PDCode 3) (A B₁ B₂ C : Finset (Fin 3)) : Prop :=
  Fintype.card (D.CrossingCircle (cubeState B₁)) =
    Fintype.card (D.CrossingCircle (cubeState A)) + 1 ∧
  Fintype.card (D.CrossingCircle (cubeState B₂)) =
    Fintype.card (D.CrossingCircle (cubeState A)) + 1 ∧
  Fintype.card (D.CrossingCircle (cubeState C)) =
    Fintype.card (D.CrossingCircle (cubeState A))

/-- If none of the six `2`-faces of a planar `PDCode 3` is a ladybug face, then `PDCodeThreePath`
on the standard `3`-cube is a subsingleton, yielding `3`-cube hexagon coherence immediately. -/
private lemma n3_hexagon_of_no_ladybug_face (D : PDCode 3) (hD : D.IsPlanar)
    (hf01 : ¬ IsLadybugFace3 D ∅ {0} {1} {0, 1})
    (hf02 : ¬ IsLadybugFace3 D ∅ {0} {2} {0, 2})
    (_hf12 : ¬ IsLadybugFace3 D ∅ {1} {2} {1, 2})
    (hf0_12 : ¬ IsLadybugFace3 D {0} {0, 1} {0, 2} {0, 1, 2})
    (hf1_02 : ¬ IsLadybugFace3 D {1} {0, 1} {1, 2} {0, 1, 2})
    (_hf2_01 : ¬ IsLadybugFace3 D {2} {0, 2} {1, 2} {0, 1, 2}) :
    PDCodeThreeCubeCoherentAt D hD
      (by decide : (∅ : Finset (Fin 3)) ⋖ {0})
      (by decide : (∅ : Finset (Fin 3)) ⋖ {1})
      (by decide : (∅ : Finset (Fin 3)) ⋖ {2})
      (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 1})
      (by decide : ({1} : Finset (Fin 3)) ⋖ {0, 1})
      (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 2})
      (by decide : ({2} : Finset (Fin 3)) ⋖ {0, 2})
      (by decide : ({1} : Finset (Fin 3)) ⋖ {1, 2})
      (by decide : ({2} : Finset (Fin 3)) ⋖ {1, 2})
      (by decide : ({0, 1} : Finset (Fin 3)) ⋖ {0, 1, 2})
      (by decide : ({0, 2} : Finset (Fin 3)) ⋖ {0, 1, 2})
      (by decide : ({1, 2} : Finset (Fin 3)) ⋖ {0, 1, 2}) := by
  have hsub01 := fun lC lA ↦ pdCodeFaceFiber_subsingleton_of_not_ladybug D hD
    (a := 0) (b := 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hf01 lC lA
  have hsub02 := fun lC lA ↦ pdCodeFaceFiber_subsingleton_of_not_ladybug D hD
    (a := 0) (b := 2) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hf02 lC lA
  have hsub0_12 := fun lC lA ↦ pdCodeFaceFiber_subsingleton_of_not_ladybug D hD
    (a := 1) (b := 2) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hf0_12 lC lA
  have hsub1_02 := fun lC lA ↦ pdCodeFaceFiber_subsingleton_of_not_ladybug D hD
    (a := 0) (b := 2) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hf1_02 lC lA
  apply pdThreeCube_of_cycle_id
  intro l7 l0 p
  suffices hsub : Subsingleton (PDCodeThreePath D hD
      (by decide : (∅ : Finset (Fin 3)) ⋖ {0})
      (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 1})
      (by decide : ({0, 1} : Finset (Fin 3)) ⋖ {0, 1, 2}) l7 l0) by
    exact hsub.elim _ _
  constructor; intro p q
  have h0st := cubeState_eq_of_covBy (by decide : (∅ : Finset (Fin 3)) ⋖ {0})
    (by decide : (0 : Fin 3) ∉ (∅ : Finset (Fin 3))) (by decide)
  have h0c := cubeState_ne_of_notMem_of_mem (by decide : (0 : Fin 3) ∉ (∅ : Finset (Fin 3)))
    (by decide : (0 : Fin 3) ∈ ({0} : Finset (Fin 3)))
  have h2st := cubeState_eq_of_covBy (by decide : ({0, 1} : Finset (Fin 3)) ⋖ {0, 1, 2})
    (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3))) (by decide)
  have h2c := cubeState_ne_of_notMem_of_mem (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)))
    (by decide : (2 : Fin 3) ∈ ({0, 1, 2} : Finset (Fin 3)))
  rcases hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two h0st h0c with h0m | h0s
  · have hp1 : p.mid1 = q.mid1 :=
      isKhovanovEdgeStep_merge_unique D hD (by decide) (by decide) (by decide) h0m p.step1 q.step1
    have hp2 : p.mid2 = q.mid2 := congrArg Subtype.val
      ((hsub0_12 l7 p.mid1).elim ⟨p.mid2, p.step2, p.step3⟩ ⟨q.mid2, hp1 ▸ q.step2, q.step3⟩)
    exact PDCodeThreePath.ext hp1 hp2
  · rcases hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two h2st h2c with h2m | h2s
    · have h1st := cubeState_eq_of_covBy (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 1})
        (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3))) (by decide)
      have h1c := cubeState_ne_of_notMem_of_mem (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3)))
        (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))
      have hc0 := (card_crossingCircle_of_saddle_two D (by decide : (∅ : Finset (Fin 3)) ⋖ {0})
        (by decide : (0 : Fin 3) ∉ (∅ : Finset (Fin 3))) (by decide)).2 h0s
      have hc2 := (card_crossingCircle_of_saddle_two D
        (by decide : ({0, 1} : Finset (Fin 3)) ⋖ {0, 1, 2})
        (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3))) (by decide)).1 h2m
      rcases hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two h1st h1c with h1m | h1s
      · -- `(split, merge, merge)`: `∅ → {1}` must be merge.
        have hc1 := (card_crossingCircle_of_saddle_two D
          (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 1})
          (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3))) (by decide)).1 h1m
        have h01st := cubeState_eq_of_covBy (by decide : (∅ : Finset (Fin 3)) ⋖ {1})
          (by decide : (1 : Fin 3) ∉ (∅ : Finset (Fin 3))) (by decide)
        have h01c := cubeState_ne_of_notMem_of_mem (by decide : (1 : Fin 3) ∉ (∅ : Finset (Fin 3)))
          (by decide : (1 : Fin 3) ∈ ({1} : Finset (Fin 3)))
        have h01m : #(D.circlesAt (cubeState (∅ : Finset (Fin 3))) 1) = 2 := by
          rcases hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two h01st h01c with hm | hs
          · exact hm
          · exfalso; apply hf01
            have hc1' := (card_crossingCircle_of_saddle_two D
              (by decide : (∅ : Finset (Fin 3)) ⋖ {1})
              (by decide : (1 : Fin 3) ∉ (∅ : Finset (Fin 3))) (by decide)).2 hs
            exact ⟨hc0, hc1', by omega⟩
        let rp := threePathStepBot D hD (by decide : (∅ : Finset (Fin 3)) ⋖ {0}) (by decide)
          (by decide : (∅ : Finset (Fin 3)) ⋖ {1}) (by decide) (by decide) l7 l0 p
        let rq := threePathStepBot D hD (by decide : (∅ : Finset (Fin 3)) ⋖ {0}) (by decide)
          (by decide : (∅ : Finset (Fin 3)) ⋖ {1}) (by decide) (by decide) l7 l0 q
        have hr1 : rp.mid1 = rq.mid1 :=
          isKhovanovEdgeStep_merge_unique D hD (by decide) (by decide) (by decide) h01m
            rp.step1 rq.step1
        have hp2 : p.mid2 = q.mid2 := congrArg Subtype.val
          ((hsub1_02 l7 rp.mid1).elim ⟨p.mid2, rp.step2, p.step3⟩ ⟨q.mid2, hr1 ▸ rq.step2, q.step3⟩)
        have hp1 : p.mid1 = q.mid1 := congrArg Subtype.val
          ((hsub01 p.mid2 l0).elim ⟨p.mid1, p.step1, p.step2⟩ ⟨q.mid1, q.step1, hp2 ▸ q.step2⟩)
        exact PDCodeThreePath.ext hp1 hp2
      · -- `(split, split, merge)`: `{0, 2} → {0, 1, 2}` must be split.
        have hc1 := (card_crossingCircle_of_saddle_two D
          (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 1})
          (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3))) (by decide)).2 h1s
        have h02st := cubeState_eq_of_covBy (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 2})
          (by decide : (2 : Fin 3) ∉ ({0} : Finset (Fin 3))) (by decide)
        have h02c := cubeState_ne_of_notMem_of_mem
          (by decide : (2 : Fin 3) ∉ ({0} : Finset (Fin 3)))
          (by decide : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)))
        have h02m : #(D.circlesAt (cubeState ({0} : Finset (Fin 3))) 2) = 2 := by
          rcases hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two h02st h02c with hm | hs
          · exact hm
          · exfalso; apply hf0_12
            have hc02 := (card_crossingCircle_of_saddle_two D
              (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 2})
              (by decide : (2 : Fin 3) ∉ ({0} : Finset (Fin 3))) (by decide)).2 hs
            exact ⟨hc1, hc02, by omega⟩
        have hc02 := (card_crossingCircle_of_saddle_two D
          (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 2})
          (by decide : (2 : Fin 3) ∉ ({0} : Finset (Fin 3))) (by decide)).1 h02m
        have h02_7st := cubeState_eq_of_covBy (by decide : ({0, 2} : Finset (Fin 3)) ⋖ {0, 1, 2})
          (by decide : (1 : Fin 3) ∉ ({0, 2} : Finset (Fin 3))) (by decide)
        have h02_7c := cubeState_ne_of_notMem_of_mem
          (by decide : (1 : Fin 3) ∉ ({0, 2} : Finset (Fin 3)))
          (by decide : (1 : Fin 3) ∈ ({0, 1, 2} : Finset (Fin 3)))
        have h02_7s : #(D.circlesAt (cubeState ({0, 1, 2} : Finset (Fin 3))) 1) = 2 := by
          rcases hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two h02_7st h02_7c with hm | hs
          · have hcm := (card_crossingCircle_of_saddle_two D
              (by decide : ({0, 2} : Finset (Fin 3)) ⋖ {0, 1, 2})
              (by decide : (1 : Fin 3) ∉ ({0, 2} : Finset (Fin 3))) (by decide)).1 hm
            omega
          · exact hs
        let up := threePathStepTop D hD (by decide : (∅ : Finset (Fin 3)) ⋖ {0}) (by decide)
          (by decide) (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 2}) (by decide) l7 l0 p
        let uq := threePathStepTop D hD (by decide : (∅ : Finset (Fin 3)) ⋖ {0}) (by decide)
          (by decide) (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 2}) (by decide) l7 l0 q
        have hu2 : up.mid2 = uq.mid2 :=
          isKhovanovEdgeStep_split_unique_src D hD (by decide) (by decide) (by decide) h02_7s
            up.step3 uq.step3
        have hp1 : p.mid1 = q.mid1 := congrArg Subtype.val
          ((hsub02 up.mid2 l0).elim ⟨p.mid1, p.step1, up.step2⟩ ⟨q.mid1, q.step1, hu2 ▸ uq.step2⟩)
        have hp2 : p.mid2 = q.mid2 := congrArg Subtype.val
          ((hsub0_12 l7 p.mid1).elim ⟨p.mid2, p.step2, p.step3⟩ ⟨q.mid2, hp1 ▸ q.step2, q.step3⟩)
        exact PDCodeThreePath.ext hp1 hp2
    · have hp2 : p.mid2 = q.mid2 :=
        isKhovanovEdgeStep_split_unique_src D hD (by decide) (by decide) (by decide) h2s
          p.step3 q.step3
      have hp1 : p.mid1 = q.mid1 := congrArg Subtype.val
        ((hsub01 p.mid2 l0).elim ⟨p.mid1, p.step1, p.step2⟩ ⟨q.mid1, q.step1, hp2 ▸ q.step2⟩)
      exact PDCodeThreePath.ext hp1 hp2

/-! ### 4. Full `n = 3` Hexagon Coherence -/

/-- Rotating crossing `1` by `180°` and normalizing transforms a normalized `PDCode 3` with
`edgePairsNat (D.resolveCrossing 0 t) = L1Pairs` into one with `L0Pairs`, via a `ResolutionEquiv`
whose `crossingEquiv = 1` and which preserves right-turn slots at crossings `0` and `2`. -/
private lemma n3_rotate180_L1_to_L0 (D : PDCode 3) (hD : D.IsPlanar) (hh : D.halfEdge = 1)
    (ho : ∀ i, D.overPair i = true) (t : Bool)
    (hL1 : edgePairsNat (D.resolveCrossing 0 t) = L1Pairs) :
    ∃ (D₂ : PDCode 3) (E : D.ResolutionEquiv D₂),
      E.crossingEquiv = Equiv.refl _ ∧
      D₂.IsPlanar ∧
      D₂.halfEdge = 1 ∧
      (∀ i, D₂.overPair i = true) ∧
      edgePairsNat (D₂.resolveCrossing 0 t) = L0Pairs ∧
      (∀ (S : Finset (Fin 3)) (c : Fin 3), c ≠ 1 →
        E.halfEdgeEquiv (D.crossing c (pdRightTurnSlot D S c)) =
          D₂.crossing c (pdRightTurnSlot D₂ S c)) := by
  let D₁ := (D.rotateCrossing 1).rotateCrossing 1
  let D₂ := D₁.relabel D₁.halfEdge.symm (Equiv.refl _)
  let E : D.ResolutionEquiv D₂ :=
    ((ResolutionEquiv.rotateCrossing D 1).trans
      (ResolutionEquiv.rotateCrossing (D.rotateCrossing 1) 1)).trans
      (ResolutionEquiv.relabel D₁ D₁.halfEdge.symm (Equiv.refl _))
  have hcr : E.crossingEquiv = Equiv.refl _ := by
    ext x; simp [E, ResolutionEquiv.trans_crossingEquiv,
      ResolutionEquiv.rotateCrossing_crossingEquiv,
      ResolutionEquiv.relabel_crossingEquiv]
  have hD₂ : D₂.IsPlanar := by
    have h1 : D₁.IsPlanar :=
      ((D.rotateCrossing 1).isPlanar_rotateCrossing 1).mpr ((D.isPlanar_rotateCrossing 1).mpr hD)
    exact (D₁.isPlanar_relabel D₁.halfEdge.symm (Equiv.refl _)).mpr h1
  have hh₂ : D₂.halfEdge = 1 := by
    ext x
    simp [D₂, PDCode.relabel_halfEdge, PDCode.crossingBlockEquiv_refl]
  have ho₂ : ∀ i, D₂.overPair i = true := fun i ↦ by
    by_cases hi : i = 1
    · subst hi; simp [D₂, D₁, ho 1]
    · simp [D₂, D₁, hi, ho i]
  have hD₁_cr : ∀ (j : Fin 3) (s : Fin 4),
      D₁.halfEdge (crossingSlotEquiv 3 (j, s)) =
        crossingSlotEquiv 3 (j, if j = 1 then s + 2 else s) := by
    intro j s
    by_cases hj : j = 1
    · subst hj
      simp only [D₁, PDCode.rotateCrossing_crossing_self, hh, Equiv.Perm.one_apply, ↓reduceIte]
      exact congrArg (crossingSlotEquiv 3) (Prod.ext rfl (by simp [add_assoc]))
    · simp only [D₁, PDCode.rotateCrossing_crossing_of_ne _ _ hj, hh, Equiv.Perm.one_apply,
        hj, ↓reduceIte]
  have hρ_cr : ∀ (j : Fin 3) (s : Fin 4),
      D₁.halfEdge.symm (crossingSlotEquiv 3 (j, s)) =
        crossingSlotEquiv 3 (j, if j = 1 then s + 2 else s) := by
    intro j s
    apply D₁.halfEdge.injective
    rw [Equiv.apply_symm_apply, hD₁_cr]
    by_cases hj : j = 1
    · subst hj
      simp only [↓reduceIte]
      exact congrArg (crossingSlotEquiv 3) (Prod.ext rfl (by fin_cases s <;> decide))
    · simp [hj]
  have hrt : ∀ (S : Finset (Fin 3)) (c : Fin 3), c ≠ 1 →
      E.halfEdgeEquiv (D.crossing c (pdRightTurnSlot D S c)) =
        D₂.crossing c (pdRightTurnSlot D₂ S c) := by
    intro S c hc
    have hslot : pdRightTurnSlot D₂ S c = pdRightTurnSlot D S c := by
      rw [pdRightTurnSlot_def, pdRightTurnSlot_def]
      by_cases hcs : cubeState S c = true
      · rw [D₂.smoothingChoice_of_true hcs, D.smoothingChoice_of_true hcs, ho₂ c, ho c]
      · have hcf : cubeState S c = false := Bool.eq_false_iff.mpr hcs
        rw [D₂.smoothingChoice_of_false hcf, D.smoothingChoice_of_false hcf, ho₂ c, ho c]
    rw [hslot, ResolutionEquiv.trans_halfEdgeEquiv, ResolutionEquiv.trans_halfEdgeEquiv,
      ResolutionEquiv.rotateCrossing_halfEdgeEquiv, ResolutionEquiv.rotateCrossing_halfEdgeEquiv,
      ResolutionEquiv.relabel_halfEdgeEquiv]
    simp only [Equiv.trans_apply, Equiv.refl_apply, PDCode.crossing_apply, hh, hh₂,
      Equiv.Perm.one_apply]
    rw [hρ_cr c _]; simp [hc]
  have hE₂_pair : ∀ x : Fin 12,
      D₂.edgePair.val (D₁.halfEdge.symm x) = D₁.halfEdge.symm (D.edgePair.val x) := fun x ↦ by
    simp [D₂, D₁, PDCode.relabel_edgePair]
  have hD₂_cr : ∀ (j : Fin 3) (s : Fin 4),
      D₂.crossing j s = crossingSlotEquiv 3 (j, s) := fun j s ↦ by
    rw [PDCode.crossing_apply, hh₂, Equiv.Perm.one_apply]
  have hD_cr : ∀ (j : Fin 3) (s : Fin 4),
      D.crossing j s = crossingSlotEquiv 3 (j, s) := fun j s ↦ by
    rw [PDCode.crossing_apply, hh, Equiv.Perm.one_apply]
  have hρ_fix0 : ∀ s : Fin 4, D₁.halfEdge.symm (D.crossing 0 s) = D₂.crossing 0 s := fun s ↦ by
    rw [hD_cr, hD₂_cr, hρ_cr]; simp
  let rot2 : Fin 2 → Fin 4 → Fin 4 := fun i s ↦ if i = 0 then s + 2 else s
  have hρ_succ : ∀ (i : Fin 2) (s : Fin 4),
      D₁.halfEdge.symm (D.crossing ((0 : Fin 3).succAbove i) (rot2 i s)) =
        D₂.crossing ((0 : Fin 3).succAbove i) s := fun i s ↦ by
    rw [hD_cr, hD₂_cr, hρ_cr]
    congr 1; fin_cases i <;> fin_cases s <;> decide
  have hres_pair : ∀ (i j : Fin 2) (k l : Fin 4),
      (D.resolveCrossing 0 t).edgePair.val (crossingSlotEquiv 2 (i, rot2 i k)) =
        crossingSlotEquiv 2 (j, rot2 j l) →
      (D₂.resolveCrossing 0 t).edgePair.val (crossingSlotEquiv 2 (i, k)) =
        crossingSlotEquiv 2 (j, l) := by
    intro i j k l hpair
    have hsm_eq : (bif t then D₂.overPair 0 else !D₂.overPair 0) =
        (bif t then D.overPair 0 else !D.overPair 0) := by rw [ho₂ 0, ho 0]
    set x := D.crossing ((0 : Fin 3).succAbove i) (rot2 i k)
    set y := D.edgePair.val x
    obtain ⟨⟨c₁, s₁⟩, hy⟩ := (crossingSlotEquiv 3).surjective y
    have hy' : D.edgePair.val x = D.crossing c₁ s₁ := by rw [hD_cr c₁ s₁]; exact hy.symm
    by_cases hc₁ : c₁ = 0
    · subst hc₁
      set s₁' := slotSmoothing (bif t then D.overPair 0 else !D.overPair 0) s₁
      obtain ⟨⟨c₂, s₂⟩, hy2⟩ := (crossingSlotEquiv 3).surjective (D.edgePair.val (D.crossing 0 s₁'))
      have hy2' : D.edgePair.val (D.crossing 0 s₁') = D.crossing c₂ s₂ := by
        rw [hD_cr c₂ s₂]; exact hy2.symm
      by_cases hc₂ : c₂ = 0
      · subst hc₂
        set s₂' := slotSmoothing (bif t then D.overPair 0 else !D.overPair 0) s₂
        obtain ⟨⟨c₃, s₃⟩, hy3⟩ :=
          (crossingSlotEquiv 3).surjective (D.edgePair.val (D.crossing 0 s₂'))
        have hy3' : D.edgePair.val (D.crossing 0 s₂') = D.crossing c₃ s₃ := by
          rw [hD_cr c₃ s₃]; exact hy3.symm
        have hc₃_ne : c₃ ≠ 0 := by
          intro h0; subst h0
          have hne_s : s₂ ≠ s₁' := fun heq ↦ by
            have := D.edgePair.property.apply_ne (D.crossing 0 s₁')
            exact this (hy2'.trans (heq ▸ rfl))
          have hne_s1 : s₂ ≠ s₁ := fun heq ↦ by
            have hinv := D.edgePair.val.injective (hy2'.trans (heq ▸ hy'.symm))
            dsimp only [x] at hinv
            rw [hD_cr, hD_cr] at hinv
            have h0eq : (0 : Fin 3) = (0 : Fin 3).succAbove i :=
              congrArg Prod.fst ((crossingSlotEquiv 3).injective hinv)
            exact Fin.succAbove_ne 0 i h0eq.symm
          have hne_s2' : s₃ ≠ s₂' := fun heq ↦
            D.edgePair.property.apply_ne _ (hy3'.trans (heq ▸ rfl))
          have hne_s1' : s₃ ≠ s₁' := fun heq ↦ by
            have hpair_eq : D.edgePair.val (D.crossing 0 s₂') =
                D.edgePair.val (D.crossing 0 s₂) := by
              rw [hy3', heq, ← hy2', D.edgePair.apply_apply]
            have hinv := D.edgePair.val.injective hpair_eq
            rw [hD_cr, hD_cr] at hinv
            exact slotSmoothing_ne _ s₂ (congrArg Prod.snd ((crossingSlotEquiv 3).injective hinv))
          have hne_s2 : s₃ ≠ s₂ := fun heq ↦ by
            have hinv := D.edgePair.val.injective (hy3'.trans (heq ▸ hy2'.symm))
            rw [hD_cr, hD_cr] at hinv
            exact hne_s1 ((slotSmoothing _).injective
              (congrArg Prod.snd ((crossingSlotEquiv 3).injective hinv)))
          have hne_s1_3 : s₃ ≠ s₁ := fun heq ↦ by
            have hinv := D.edgePair.val.injective (hy3'.trans (heq ▸ hy'.symm))
            dsimp only [x] at hinv
            rw [hD_cr, hD_cr] at hinv
            exact Fin.succAbove_ne 0 i
              (congrArg Prod.fst ((crossingSlotEquiv 3).injective hinv)).symm
          dsimp only [s₁', s₂'] at hne_s hne_s1 hne_s2' hne_s1' hne_s2 hne_s1_3
          revert hne_s hne_s1 hne_s2' hne_s1' hne_s2 hne_s1_3
          generalize (bif t then D.overPair 0 else !D.overPair 0) = b
          cases b <;> simp only [slotSmoothing_false, slotSmoothing_true] <;>
            fin_cases s₁ <;> fin_cases s₂ <;> fin_cases s₃ <;> decide
        obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hc₃_ne
        subst hj'
        have hD_res := D.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing_twice 0 t
          hy' hy2' hy3'
        have hj_eq := Prod.mk.inj ((crossingSlotEquiv 2).injective (hD_res.symm.trans hpair))
        have hj1 : j' = j := hj_eq.1
        have hs1 : s₃ = rot2 j l := hj1 ▸ hj_eq.2
        rw [hj1, hs1] at hy3'
        have h1' : D₂.edgePair.val (D₂.crossing ((0 : Fin 3).succAbove i) k) =
            D₂.crossing 0 s₁ := by
          rw [← hρ_succ, hE₂_pair, hy', hρ_fix0]
        have h2' : D₂.edgePair.val (D₂.crossing 0
            (slotSmoothing (bif t then D₂.overPair 0 else !D₂.overPair 0) s₁)) =
            D₂.crossing 0 s₂ := by
          rw [hsm_eq, ← hρ_fix0, hE₂_pair, hy2', hρ_fix0]
        have h3' : D₂.edgePair.val (D₂.crossing 0
            (slotSmoothing (bif t then D₂.overPair 0 else !D₂.overPair 0) s₂)) =
            D₂.crossing ((0 : Fin 3).succAbove j) l := by
          rw [hsm_eq, ← hρ_fix0, hE₂_pair, hy3', hρ_succ]
        exact D₂.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing_twice 0 t h1' h2' h3'
      · obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hc₂
        subst hj'
        have hD_res := D.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing 0 t hy' hy2'
        have hj_eq := Prod.mk.inj ((crossingSlotEquiv 2).injective (hD_res.symm.trans hpair))
        have hj1 : j' = j := hj_eq.1
        have hs1 : s₂ = rot2 j l := hj1 ▸ hj_eq.2
        rw [hj1, hs1] at hy2'
        have h1' : D₂.edgePair.val (D₂.crossing ((0 : Fin 3).succAbove i) k) =
            D₂.crossing 0 s₁ := by
          rw [← hρ_succ, hE₂_pair, hy', hρ_fix0]
        have h2' : D₂.edgePair.val (D₂.crossing 0
            (slotSmoothing (bif t then D₂.overPair 0 else !D₂.overPair 0) s₁)) =
            D₂.crossing ((0 : Fin 3).succAbove j) l := by
          rw [hsm_eq, ← hρ_fix0, hE₂_pair, hy2', hρ_succ]
        exact D₂.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing 0 t h1' h2'
    · obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hc₁
      subst hj'
      have hD_res := D.resolveCrossing_edgePair_val_of_edgePair_val_eq 0 t hy'
      have hj_eq := Prod.mk.inj ((crossingSlotEquiv 2).injective (hD_res.symm.trans hpair))
      have hj1 : j' = j := hj_eq.1
      have hs1 : s₁ = rot2 j l := hj1 ▸ hj_eq.2
      rw [hj1, hs1] at hy'
      have h1' : D₂.edgePair.val (D₂.crossing ((0 : Fin 3).succAbove i) k) =
          D₂.crossing ((0 : Fin 3).succAbove j) l := by
        rw [← hρ_succ, hE₂_pair, hy', hρ_succ]
      exact D₂.resolveCrossing_edgePair_val_of_edgePair_val_eq 0 t h1'
  have hL0 : edgePairsNat (D₂.resolveCrossing 0 t) = L0Pairs := by
    have hlookup : ∀ x : Fin 8,
        ((D₂.resolveCrossing 0 t).edgePair.val x).val = pairLookupNat L0Pairs x.val := by
      intro x
      have hL1_val : ∀ y : Fin 8,
          ((D.resolveCrossing 0 t).edgePair.val y).val = pairLookupNat L1Pairs y.val := fun y ↦ by
        rw [← pairLookupNat_edgePairsNat, hL1]
      have hpair_ij : ∀ (i j : Fin 2) (k l : Fin 4) (m : Fin 8),
          m.val = 4 * i.val + k.val →
          pairLookupNat L1Pairs (4 * i.val + (rot2 i k).val) = 4 * j.val + (rot2 j l).val →
          4 * j.val + l.val = pairLookupNat L0Pairs m.val →
          ((D₂.resolveCrossing 0 t).edgePair.val m).val = pairLookupNat L0Pairs m.val :=
        fun i j k l m hm hp h0 ↦ by
          have hm' : m = crossingSlotEquiv 2 (i, k) :=
            Fin.ext (by rw [crossingSlotEquiv_apply_val]; omega)
          have hp' : pairLookupNat L1Pairs (crossingSlotEquiv 2 (i, rot2 i k)).val =
              (crossingSlotEquiv 2 (j, rot2 j l)).val := by
            rw [crossingSlotEquiv_apply_val, crossingSlotEquiv_apply_val]
            simpa only [Nat.add_comm] using hp
          have hval := congrArg Fin.val (hres_pair i j k l (Fin.ext ((hL1_val _).trans hp')))
          rw [crossingSlotEquiv_apply_val] at hval
          rw [hm'] at h0 ⊢
          rw [hval, ← h0]; omega
      fin_cases x
      · exact hpair_ij 0 1 0 0 _ (by decide) (by decide) (by decide)
      · exact hpair_ij 0 1 1 3 _ (by decide) (by decide) (by decide)
      · exact hpair_ij 0 1 2 2 _ (by decide) (by decide) (by decide)
      · exact hpair_ij 0 1 3 1 _ (by decide) (by decide) (by decide)
      · exact hpair_ij 1 0 0 0 _ (by decide) (by decide) (by decide)
      · exact hpair_ij 1 0 1 3 _ (by decide) (by decide) (by decide)
      · exact hpair_ij 1 0 2 2 _ (by decide) (by decide) (by decide)
      · exact hpair_ij 1 0 3 1 _ (by decide) (by decide) (by decide)
    have hcanon : edgePairsNat (D₂.resolveCrossing 0 t) =
        canonPairs 8 (pairLookupNat L0Pairs) := by
      rw [edgePairsNat_def]
      apply canonPairs_congr
      intro x hx
      simp only [hx, ↓reduceDIte]
      exact hlookup ⟨x, hx⟩
    exact hcanon.trans (by decide)
  exact ⟨D₂, E, hcr, hD₂, hh₂, ho₂, hL0, hrt⟩

/-- Normalized `PDCode 3` with a ladybug face on crossings `{1, 2}` at crossing `0` state `t`
satisfies `3`-cube hexagon coherence on the standard `3`-cube. -/
private lemma n3_hexagon_of_ladybug_face_0 (D : PDCode 3) (hD : D.IsPlanar) (hh : D.halfEdge = 1)
    (ho : ∀ i, D.overPair i = true) (t : Bool)
    (hface : IsLadybugFace3 D
      (resolveCrossingVertex (0 : Fin 3) t ∅)
      (resolveCrossingVertex (0 : Fin 3) t {0})
      (resolveCrossingVertex (0 : Fin 3) t {1})
      (resolveCrossingVertex (0 : Fin 3) t {0, 1})) :
    PDCodeThreeCubeCoherentAt D hD
      (by decide : (∅ : Finset (Fin 3)) ⋖ {0})
      (by decide : (∅ : Finset (Fin 3)) ⋖ {1})
      (by decide : (∅ : Finset (Fin 3)) ⋖ {2})
      (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 1})
      (by decide : ({1} : Finset (Fin 3)) ⋖ {0, 1})
      (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 2})
      (by decide : ({2} : Finset (Fin 3)) ⋖ {0, 2})
      (by decide : ({1} : Finset (Fin 3)) ⋖ {1, 2})
      (by decide : ({2} : Finset (Fin 3)) ⋖ {1, 2})
      (by decide : ({0, 1} : Finset (Fin 3)) ⋖ {0, 1, 2})
      (by decide : ({0, 2} : Finset (Fin 3)) ⋖ {0, 1, 2})
      (by decide : ({1, 2} : Finset (Fin 3)) ⋖ {0, 1, 2}) := by
  let R := D.resolveCrossing 0 t
  have hR_pl : R.IsPlanar := IsPlanar.resolveCrossing D 0 t hD
  have hR_hh : R.halfEdge = 1 := PDCode.resolveCrossing_halfEdge D 0 t
  have hR_ho : ∀ i, R.overPair i = true := fun i ↦ by simp [R, ho]
  have hcard_R : ∀ A : Finset (Fin 2),
      Fintype.card (R.CrossingCircle (cubeState A)) =
        orbitCountNat 8 (statePerm2Nat (edgePairsNat R)
          (decide ((0 : Fin 2) ∉ A)) (decide ((1 : Fin 2) ∉ A))) / 2 := fun A ↦ by
    have h2c := R.two_mul_card_crossingCircle (cubeState A)
    rw [orbitCount_eq_orbitCountNat (R.statePerm (cubeState A))
      (statePerm2Nat (edgePairsNat R) (decide ((0 : Fin 2) ∉ A)) (decide ((1 : Fin 2) ∉ A)))
      (fun x ↦ by rw [statePerm2_val_eq R hR_hh hR_ho (cubeState A) x]; simp [cubeState_apply])]
      at h2c
    change 2 * Fintype.card (R.CrossingCircle (cubeState A)) =
      orbitCountNat 8 (statePerm2Nat (edgePairsNat R)
        (decide ((0 : Fin 2) ∉ A)) (decide ((1 : Fin 2) ∉ A))) at h2c
    omega
  have hcard_eq : ∀ A : Finset (Fin 2),
      Fintype.card (R.CrossingCircle (cubeState A)) + R.crossinglessComponentCount =
        Fintype.card (D.CrossingCircle (cubeState (resolveCrossingVertex (0 : Fin 3) t A))) +
          D.crossinglessComponentCount := fun A ↦ by
    have he := Fintype.card_congr (resolveCircleEquiv D 0 t A)
    dsimp only [PDCode.ResolvedCircle] at he
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at he
    exact he
  have h10 : orbitCountNat 8 (statePerm2Nat (edgePairsNat R) false true) / 2 =
      orbitCountNat 8 (statePerm2Nat (edgePairsNat R) true true) / 2 + 1 := by
    have ha := hcard_eq ∅; have hb := hcard_eq {0}
    rw [hcard_R ∅] at ha; rw [hcard_R {0}] at hb
    have h1 := hface.1
    have h00 : (decide ((0 : Fin 2) ∉ (∅ : Finset (Fin 2)))) = true := by decide
    have h01' : (decide ((1 : Fin 2) ∉ (∅ : Finset (Fin 2)))) = true := by decide
    have h10' : (decide ((0 : Fin 2) ∉ ({0} : Finset (Fin 2)))) = false := by decide
    have h11' : (decide ((1 : Fin 2) ∉ ({0} : Finset (Fin 2)))) = true := by decide
    rw [h00, h01'] at ha; rw [h10', h11'] at hb
    omega
  have h01 : orbitCountNat 8 (statePerm2Nat (edgePairsNat R) true false) / 2 =
      orbitCountNat 8 (statePerm2Nat (edgePairsNat R) true true) / 2 + 1 := by
    have ha := hcard_eq ∅; have hb := hcard_eq {1}
    rw [hcard_R ∅] at ha; rw [hcard_R {1}] at hb
    have h2 := hface.2.1
    have h00 : (decide ((0 : Fin 2) ∉ (∅ : Finset (Fin 2)))) = true := by decide
    have h01' : (decide ((1 : Fin 2) ∉ (∅ : Finset (Fin 2)))) = true := by decide
    have h10' : (decide ((0 : Fin 2) ∉ ({1} : Finset (Fin 2)))) = true := by decide
    have h11' : (decide ((1 : Fin 2) ∉ ({1} : Finset (Fin 2)))) = false := by decide
    rw [h00, h01'] at ha; rw [h10', h11'] at hb
    omega
  have h11 : orbitCountNat 8 (statePerm2Nat (edgePairsNat R) false false) / 2 =
      orbitCountNat 8 (statePerm2Nat (edgePairsNat R) true true) / 2 := by
    have ha := hcard_eq ∅; have hb := hcard_eq {0, 1}
    rw [hcard_R ∅] at ha; rw [hcard_R {0, 1}] at hb
    have h3 := hface.2.2
    have h00 : (decide ((0 : Fin 2) ∉ (∅ : Finset (Fin 2)))) = true := by decide
    have h01' : (decide ((1 : Fin 2) ∉ (∅ : Finset (Fin 2)))) = true := by decide
    have h10' : (decide ((0 : Fin 2) ∉ ({0, 1} : Finset (Fin 2)))) = false := by decide
    have h11' : (decide ((1 : Fin 2) ∉ ({0, 1} : Finset (Fin 2)))) = false := by decide
    rw [h00, h01'] at ha; rw [h10', h11'] at hb
    omega
  have hchk := (List.all_eq_true.1 check_n2_ladybug) (edgePairsNat R)
    (edgePairsNat_mem_genMatchingsNat R)
  rw [isPlanar2Nat_of_isPlanar R hR_hh hR_pl] at hchk
  simp only [↓reduceIte, h10, h01, h11, beq_self_eq_true, Bool.and_self,
    Bool.or_eq_true, beq_iff_eq] at hchk
  have hL0_case : ∀ (D₀ : PDCode 3) (hD₀ : D₀.IsPlanar) (hh₀ : D₀.halfEdge = 1)
      (ho₀ : ∀ i, D₀.overPair i = true),
      edgePairsNat (D₀.resolveCrossing 0 t) = L0Pairs →
      PDCodeThreeCubeCoherentAt D₀ hD₀
        (by decide : (∅ : Finset (Fin 3)) ⋖ {0})
        (by decide : (∅ : Finset (Fin 3)) ⋖ {1})
        (by decide : (∅ : Finset (Fin 3)) ⋖ {2})
        (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 1})
        (by decide : ({1} : Finset (Fin 3)) ⋖ {0, 1})
        (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 2})
        (by decide : ({2} : Finset (Fin 3)) ⋖ {0, 2})
        (by decide : ({1} : Finset (Fin 3)) ⋖ {1, 2})
        (by decide : ({2} : Finset (Fin 3)) ⋖ {1, 2})
        (by decide : ({0, 1} : Finset (Fin 3)) ⋖ {0, 1, 2})
        (by decide : ({0, 2} : Finset (Fin 3)) ⋖ {0, 1, 2})
        (by decide : ({1, 2} : Finset (Fin 3)) ⋖ {0, 1, 2}) := by
    intro D₀ hD₀ hh₀ ho₀ hL0
    have hmem : edgePairsNat D₀ ∈ (allLiftsNat t).filter isPlanar3Nat := by
      rw [List.mem_filter]
      exact ⟨n3_edgePairsNat_mem_allLiftsNat D₀ hh₀ ho₀ t hL0,
        isPlanar3Nat_of_isPlanar D₀ hh₀ hD₀⟩
    obtain ⟨reps, hcert⟩ := by
      cases t
      · exact all_planarFalse_cert _ hmem
      · exact all_planarTrue_cert _ hmem
    exact checkCert3_hexagon D₀ hD₀ hh₀ ho₀ reps hcert
  rcases hchk with hL0 | hL1
  · exact hL0_case D hD hh ho hL0
  · obtain ⟨D₂, E, hcr, hD₂, hh₂, ho₂, hL0, hrt⟩ := n3_rotate180_L1_to_L0 D hD hh ho t hL1
    have hcoh₂ := hL0_case D₂ hD₂ hh₂ ho₂ hL0
    have hmap_id : ∀ A : Finset (Fin 3), A.map E.crossingEquiv.toEmbedding = A := fun A ↦ by
      ext x; simp [hcr]
    apply pdThreeCube_transport E hD hD₂ _ _ _ _ _ _ _ _ _ _ _ _
    · intro A B₁ B₂ C g₁ g₁' g₂ g₂' hne
      obtain ⟨c₁, hc₁A, hB₁⟩ := g₁.exists_finset_insert
      obtain ⟨c₂, hc₂A, hB₂⟩ := g₂.exists_finset_insert
      have hc12 : c₁ ≠ c₂ := fun heq ↦ hne (hB₁.symm.trans (heq ▸ hB₂))
      by_cases h1 : c₁ ≠ 1
      · exact ⟨c₁, ⟨hc₁A, Or.inl hB₁⟩, by simpa [hcr, hmap_id] using hrt A c₁ h1⟩
      · push Not at h1
        have h2 : c₂ ≠ 1 := fun heq ↦ hc12 (h1.trans heq.symm)
        exact ⟨c₂, ⟨hc₂A, Or.inr hB₂⟩, by simpa [hcr, hmap_id] using hrt A c₂ h2⟩
    · convert hcoh₂ <;> exact hmap_id _

/-- Standard `n = 3` hexagon coherence implies hexagon coherence on ALL `6` permutations of
`(0, 1, 2)`. -/
private lemma pdThreeCube_n3_all_perms (D : PDCode 3) (hD : D.IsPlanar)
    (hstd : PDCodeThreeCubeCoherentAt D hD
      (by decide : (∅ : Finset (Fin 3)) ⋖ {0})
      (by decide : (∅ : Finset (Fin 3)) ⋖ {1})
      (by decide : (∅ : Finset (Fin 3)) ⋖ {2})
      (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 1})
      (by decide : ({1} : Finset (Fin 3)) ⋖ {0, 1})
      (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 2})
      (by decide : ({2} : Finset (Fin 3)) ⋖ {0, 2})
      (by decide : ({1} : Finset (Fin 3)) ⋖ {1, 2})
      (by decide : ({2} : Finset (Fin 3)) ⋖ {1, 2})
      (by decide : ({0, 1} : Finset (Fin 3)) ⋖ {0, 1, 2})
      (by decide : ({0, 2} : Finset (Fin 3)) ⋖ {0, 1, 2})
      (by decide : ({1, 2} : Finset (Fin 3)) ⋖ {0, 1, 2}))
    {S T₁ T₂ T₃ U₁₂ U₁₃ U₂₃ W : Finset (Fin 3)}
    (h₁ : S ⋖ T₁) (h₂ : S ⋖ T₂) (h₃ : S ⋖ T₃)
    (h₁₂ : T₁ ⋖ U₁₂) (h₂₁ : T₂ ⋖ U₁₂)
    (h₁₃ : T₁ ⋖ U₁₃) (h₃₁ : T₃ ⋖ U₁₃)
    (h₂₃ : T₂ ⋖ U₂₃) (h₃₂ : T₃ ⋖ U₂₃)
    (h₁₂₃ : U₁₂ ⋖ W) (h₁₃₂ : U₁₃ ⋖ W) (h₂₃₁ : U₂₃ ⋖ W)
    (hne12 : T₁ ≠ T₂) (hne13 : T₁ ≠ T₃) (hne23 : T₂ ≠ T₃) :
    PDCodeThreeCubeCoherentAt D hD h₁ h₂ h₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂ h₁₂₃ h₁₃₂ h₂₃₁ := by
  obtain ⟨c₁, hc₁S, hT₁⟩ := h₁.exists_finset_insert
  obtain ⟨c₂, hc₂S, hT₂⟩ := h₂.exists_finset_insert
  obtain ⟨c₃, hc₃S, hT₃⟩ := h₃.exists_finset_insert
  have hc12 : c₁ ≠ c₂ := fun heq ↦ hne12 (hT₁.symm.trans (heq ▸ hT₂))
  have hc13 : c₁ ≠ c₃ := fun heq ↦ hne13 (hT₁.symm.trans (heq ▸ hT₃))
  have hc23 : c₂ ≠ c₃ := fun heq ↦ hne23 (hT₂.symm.trans (heq ▸ hT₃))
  have hS : S = ∅ := by
    ext x; simp only [notMem_empty, iff_false]
    have hx : x = c₁ ∨ x = c₂ ∨ x = c₃ := by
      fin_cases c₁ <;> fin_cases c₂ <;> fin_cases c₃ <;> fin_cases x <;> simp_all
    rcases hx with rfl | rfl | rfl <;> assumption
  have hU₁₂ : U₁₂ = T₁ ∪ T₂ := (union_eq_of_covBy_ne h₁ h₂ h₁₂ h₂₁ hne12).symm
  have hU₁₃ : U₁₃ = T₁ ∪ T₃ := (union_eq_of_covBy_ne h₁ h₃ h₁₃ h₃₁ hne13).symm
  have hU₂₃ : U₂₃ = T₂ ∪ T₃ := (union_eq_of_covBy_ne h₂ h₃ h₂₃ h₃₂ hne23).symm
  have hU₁₂_ne : U₁₂ ≠ U₁₃ := fun heq ↦ by
    have hc₃U : c₃ ∈ U₁₂ := heq ▸ hU₁₃ ▸ mem_union_right T₁ (hT₃ ▸ mem_insert_self c₃ S)
    rw [hU₁₂, ← hT₁, ← hT₂, hS] at hc₃U
    simp only [mem_union, mem_insert, notMem_empty, or_false] at hc₃U
    rcases hc₃U with h | h
    · exact hc13 h.symm
    · exact hc23 h.symm
  have hW : W = U₁₂ ∪ U₁₃ := (union_eq_of_covBy_ne h₁₂ h₁₃ h₁₂₃ h₁₃₂ hU₁₂_ne).symm
  have hcast : ∀ {S' T₁' T₂' T₃' U₁₂' U₁₃' U₂₃' W' : Finset (Fin 3)}
      (h₁' : S' ⋖ T₁') (h₂' : S' ⋖ T₂') (h₃' : S' ⋖ T₃')
      (h₁₂' : T₁' ⋖ U₁₂') (h₂₁' : T₂' ⋖ U₁₂')
      (h₁₃' : T₁' ⋖ U₁₃') (h₃₁' : T₃' ⋖ U₁₃')
      (h₂₃' : T₂' ⋖ U₂₃') (h₃₂' : T₃' ⋖ U₂₃')
      (h₁₂₃' : U₁₂' ⋖ W') (h₁₃₂' : U₁₃' ⋖ W') (h₂₃₁' : U₂₃' ⋖ W'),
      PDCodeThreeCubeCoherentAt D hD h₁' h₂' h₃' h₁₂' h₂₁' h₁₃' h₃₁' h₂₃' h₃₂' h₁₂₃' h₁₃₂' h₂₃₁' →
      S = S' → T₁ = T₁' → T₂ = T₂' → T₃ = T₃' →
      U₁₂ = U₁₂' → U₁₃ = U₁₃' → U₂₃ = U₂₃' → W = W' →
      PDCodeThreeCubeCoherentAt D hD h₁ h₂ h₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂ h₁₂₃ h₁₃₂ h₂₃₁ := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h rfl rfl rfl rfl rfl rfl rfl rfl; exact h
  have h021 := pdThreeCube_swap23 hstd
  have h102 := pdThreeCube_swap12 hstd
  have h120 := pdThreeCube_swap23 h102
  have h201 := pdThreeCube_swap12 h021
  have h210 := pdThreeCube_swap23 h201
  subst hS hT₁ hT₂ hT₃ hU₁₂ hU₁₃ hU₂₃ hW
  fin_cases c₁ <;> fin_cases c₂ <;> fin_cases c₃
  all_goals first
    | (refine hcast _ _ _ _ _ _ _ _ _ _ _ _ hstd ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide)
    | (refine hcast _ _ _ _ _ _ _ _ _ _ _ _ h021 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide)
    | (refine hcast _ _ _ _ _ _ _ _ _ _ _ _ h102 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide)
    | (refine hcast _ _ _ _ _ _ _ _ _ _ _ _ h120 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide)
    | (refine hcast _ _ _ _ _ _ _ _ _ _ _ _ h201 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide)
    | (refine hcast _ _ _ _ _ _ _ _ _ _ _ _ h210 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide)
    | (exfalso; simp_all)

/-- **Full `n = 3` Planar Ladybug Hexagon Coherence**: every non-degenerate `3`-subcube of any
planar `PDCode 3` satisfies `PDCodeThreeCubeCoherentAt`. -/
private theorem n3_pdLadybugMatch_hexagon (D : PDCode 3) (hD : D.IsPlanar)
    {S T₁ T₂ T₃ U₁₂ U₁₃ U₂₃ W : Finset (Fin 3)}
    (h₁ : S ⋖ T₁) (h₂ : S ⋖ T₂) (h₃ : S ⋖ T₃)
    (h₁₂ : T₁ ⋖ U₁₂) (h₂₁ : T₂ ⋖ U₁₂)
    (h₁₃ : T₁ ⋖ U₁₃) (h₃₁ : T₃ ⋖ U₁₃)
    (h₂₃ : T₂ ⋖ U₂₃) (h₃₂ : T₃ ⋖ U₂₃)
    (h₁₂₃ : U₁₂ ⋖ W) (h₁₃₂ : U₁₃ ⋖ W) (h₂₃₁ : U₂₃ ⋖ W)
    (hne12 : T₁ ≠ T₂) (hne13 : T₁ ≠ T₃) (hne23 : T₂ ≠ T₃) :
    PDCodeThreeCubeCoherentAt D hD h₁ h₂ h₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂ h₁₂₃ h₁₃₂ h₂₃₁ := by
  suffices hstd : PDCodeThreeCubeCoherentAt D hD
      (by decide : (∅ : Finset (Fin 3)) ⋖ {0})
      (by decide : (∅ : Finset (Fin 3)) ⋖ {1})
      (by decide : (∅ : Finset (Fin 3)) ⋖ {2})
      (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 1})
      (by decide : ({1} : Finset (Fin 3)) ⋖ {0, 1})
      (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 2})
      (by decide : ({2} : Finset (Fin 3)) ⋖ {0, 2})
      (by decide : ({1} : Finset (Fin 3)) ⋖ {1, 2})
      (by decide : ({2} : Finset (Fin 3)) ⋖ {1, 2})
      (by decide : ({0, 1} : Finset (Fin 3)) ⋖ {0, 1, 2})
      (by decide : ({0, 2} : Finset (Fin 3)) ⋖ {0, 1, 2})
      (by decide : ({1, 2} : Finset (Fin 3)) ⋖ {0, 1, 2}) by
    exact pdThreeCube_n3_all_perms D hD hstd h₁ h₂ h₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂ h₁₂₃ h₁₃₂ h₂₃₁
      hne12 hne13 hne23
  -- Normalize `D` to `D'` with `halfEdge = 1` and `overPair = true`.
  obtain ⟨D', E, ⟨hcr, hpl, hh', ho', hrt⟩⟩ := normalizePDCode D
  have hD' : D'.IsPlanar := hpl.mpr hD
  have hmap_id : ∀ A : Finset (Fin 3), A.map E.crossingEquiv.toEmbedding = A := fun A ↦ by
    ext x; simp [hcr]
  suffices hstd' : PDCodeThreeCubeCoherentAt D' hD'
      (by decide : (∅ : Finset (Fin 3)) ⋖ {0})
      (by decide : (∅ : Finset (Fin 3)) ⋖ {1})
      (by decide : (∅ : Finset (Fin 3)) ⋖ {2})
      (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 1})
      (by decide : ({1} : Finset (Fin 3)) ⋖ {0, 1})
      (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 2})
      (by decide : ({2} : Finset (Fin 3)) ⋖ {0, 2})
      (by decide : ({1} : Finset (Fin 3)) ⋖ {1, 2})
      (by decide : ({2} : Finset (Fin 3)) ⋖ {1, 2})
      (by decide : ({0, 1} : Finset (Fin 3)) ⋖ {0, 1, 2})
      (by decide : ({0, 2} : Finset (Fin 3)) ⋖ {0, 1, 2})
      (by decide : ({1, 2} : Finset (Fin 3)) ⋖ {0, 1, 2}) by
    apply pdThreeCube_transport E hD hD' _ _ _ _ _ _ _ _ _ _ _ _
    · intro A B₁ B₂ C g₁ _ _ _ _
      obtain ⟨c₁, hc₁A, hB₁⟩ := g₁.exists_finset_insert
      exact ⟨c₁, ⟨hc₁A, Or.inl hB₁⟩, by simpa [hcr, hmap_id] using hrt A c₁ hc₁A⟩
    · convert hstd' <;> exact hmap_id _
  -- Helper: given a crossing permutation `σ` and state `t` such that `D'.relabel 1 σ` has a
  -- ladybug face on `{1, 2}` at crossing `0` state `t`, deduce `hstd'`.
  have hvia_perm : ∀ (σ : Equiv.Perm (Fin 3)) (t : Bool),
      IsLadybugFace3 (D'.relabel 1 σ)
        (resolveCrossingVertex (0 : Fin 3) t ∅)
        (resolveCrossingVertex (0 : Fin 3) t {0})
        (resolveCrossingVertex (0 : Fin 3) t {1})
        (resolveCrossingVertex (0 : Fin 3) t {0, 1}) →
      PDCodeThreeCubeCoherentAt D' hD'
        (by decide : (∅ : Finset (Fin 3)) ⋖ {0})
        (by decide : (∅ : Finset (Fin 3)) ⋖ {1})
        (by decide : (∅ : Finset (Fin 3)) ⋖ {2})
        (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 1})
        (by decide : ({1} : Finset (Fin 3)) ⋖ {0, 1})
        (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 2})
        (by decide : ({2} : Finset (Fin 3)) ⋖ {0, 2})
        (by decide : ({1} : Finset (Fin 3)) ⋖ {1, 2})
        (by decide : ({2} : Finset (Fin 3)) ⋖ {1, 2})
        (by decide : ({0, 1} : Finset (Fin 3)) ⋖ {0, 1, 2})
        (by decide : ({0, 2} : Finset (Fin 3)) ⋖ {0, 1, 2})
        (by decide : ({1, 2} : Finset (Fin 3)) ⋖ {0, 1, 2}) := by
    intro σ t hface
    let Dσ := D'.relabel 1 σ
    have hDσ : Dσ.IsPlanar := (D'.isPlanar_relabel 1 σ).mpr hD'
    -- Normalize `Dσ` (`halfEdge` may no longer be `1` after `relabel 1 σ`).
    let Dσ' := Dσ.relabel Dσ.halfEdge.symm (Equiv.refl _)
    have hDσ' : Dσ'.IsPlanar := (Dσ.isPlanar_relabel Dσ.halfEdge.symm (Equiv.refl _)).mpr hDσ
    have hhσ' : Dσ'.halfEdge = 1 := by
      ext x
      simp [Dσ', PDCode.relabel_halfEdge, PDCode.crossingBlockEquiv_refl]
    have hoσ' : ∀ i, Dσ'.overPair i = true := fun i ↦ by
      simp [Dσ', Dσ, PDCode.relabel_overPair, ho']
    let Eσ : D'.ResolutionEquiv Dσ' :=
      (ResolutionEquiv.relabel D' 1 σ).trans
        (ResolutionEquiv.relabel Dσ Dσ.halfEdge.symm (Equiv.refl _))
    have hface' : IsLadybugFace3 Dσ'
        (resolveCrossingVertex (0 : Fin 3) t ∅)
        (resolveCrossingVertex (0 : Fin 3) t {0})
        (resolveCrossingVertex (0 : Fin 3) t {1})
        (resolveCrossingVertex (0 : Fin 3) t {0, 1}) := by
      have hcard : ∀ A : Finset (Fin 3),
          Fintype.card (Dσ'.CrossingCircle (cubeState A)) =
            Fintype.card (Dσ.CrossingCircle (cubeState A)) := fun A ↦ by
        let E₀ := ResolutionEquiv.relabel Dσ Dσ.halfEdge.symm (Equiv.refl _)
        have hmap : A.map E₀.crossingEquiv.toEmbedding = A := by
          ext x; simp [E₀, ResolutionEquiv.relabel_crossingEquiv]
        have h := (Fintype.card_congr
          (E₀.smoothingEquiv (cubeState_map_equiv E₀.crossingEquiv A)).crossingCircleCongr).symm
        rwa [hmap] at h
      exact ⟨by rw [hcard, hcard]; exact hface.1,
             by rw [hcard, hcard]; exact hface.2.1,
             by rw [hcard, hcard]; exact hface.2.2⟩
    have hcohσ' := n3_hexagon_of_ladybug_face_0 Dσ' hDσ' hhσ' hoσ' t hface'
    have hne12' : ({0} : Finset (Fin 3)).map Eσ.crossingEquiv.toEmbedding ≠
        ({1} : Finset (Fin 3)).map Eσ.crossingEquiv.toEmbedding :=
      fun heq ↦ (by decide : ({0} : Finset (Fin 3)) ≠ {1}) (Finset.map_injective _ heq)
    have hne13' : ({0} : Finset (Fin 3)).map Eσ.crossingEquiv.toEmbedding ≠
        ({2} : Finset (Fin 3)).map Eσ.crossingEquiv.toEmbedding :=
      fun heq ↦ (by decide : ({0} : Finset (Fin 3)) ≠ {2}) (Finset.map_injective _ heq)
    have hne23' : ({1} : Finset (Fin 3)).map Eσ.crossingEquiv.toEmbedding ≠
        ({2} : Finset (Fin 3)).map Eσ.crossingEquiv.toEmbedding :=
      fun heq ↦ (by decide : ({1} : Finset (Fin 3)) ≠ {2}) (Finset.map_injective _ heq)
    have hcoh_mapped := pdThreeCube_n3_all_perms Dσ' hDσ' hcohσ'
      (covBy_map_equiv Eσ.crossingEquiv (by decide : (∅ : Finset (Fin 3)) ⋖ {0}))
      (covBy_map_equiv Eσ.crossingEquiv (by decide : (∅ : Finset (Fin 3)) ⋖ {1}))
      (covBy_map_equiv Eσ.crossingEquiv (by decide : (∅ : Finset (Fin 3)) ⋖ {2}))
      (covBy_map_equiv Eσ.crossingEquiv (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 1}))
      (covBy_map_equiv Eσ.crossingEquiv (by decide : ({1} : Finset (Fin 3)) ⋖ {0, 1}))
      (covBy_map_equiv Eσ.crossingEquiv (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 2}))
      (covBy_map_equiv Eσ.crossingEquiv (by decide : ({2} : Finset (Fin 3)) ⋖ {0, 2}))
      (covBy_map_equiv Eσ.crossingEquiv (by decide : ({1} : Finset (Fin 3)) ⋖ {1, 2}))
      (covBy_map_equiv Eσ.crossingEquiv (by decide : ({2} : Finset (Fin 3)) ⋖ {1, 2}))
      (covBy_map_equiv Eσ.crossingEquiv (by decide : ({0, 1} : Finset (Fin 3)) ⋖ {0, 1, 2}))
      (covBy_map_equiv Eσ.crossingEquiv (by decide : ({0, 2} : Finset (Fin 3)) ⋖ {0, 1, 2}))
      (covBy_map_equiv Eσ.crossingEquiv (by decide : ({1, 2} : Finset (Fin 3)) ⋖ {0, 1, 2}))
      hne12' hne13' hne23'
    apply pdThreeCube_transport Eσ hD' hDσ' _ _ _ _ _ _ _ _ _ _ _ _ _ hcoh_mapped
    intro A B₁ _ _ g₁ _ _ _ _
    obtain ⟨c₁, hc₁A, hB₁⟩ := g₁.exists_finset_insert
    refine ⟨c₁, ⟨hc₁A, Or.inl hB₁⟩, ?_⟩
    have hcrE : Eσ.crossingEquiv = σ := by
      ext x; simp [Eσ, ResolutionEquiv.trans_crossingEquiv, ResolutionEquiv.relabel_crossingEquiv]
    have hslot1 : pdRightTurnSlot D' A c₁ = 0 := by
      have hsc : D'.smoothingChoice (cubeState A) c₁ = true := by
        rw [D'.smoothingChoice_of_true (by simp [cubeState_apply, hc₁A]), ho' c₁]
      simp only [pdRightTurnSlot_def, hsc, ↓reduceIte]
    have hslot2 : pdRightTurnSlot Dσ' (A.map Eσ.crossingEquiv.toEmbedding)
        (Eσ.crossingEquiv c₁) = 0 := by
      have hsc : Dσ'.smoothingChoice (cubeState (A.map Eσ.crossingEquiv.toEmbedding))
          (Eσ.crossingEquiv c₁) = true := by
        rw [Dσ'.smoothingChoice_of_true (by simp [cubeState_apply, hcrE, hc₁A]), hoσ']
      simp only [pdRightTurnSlot_def, hsc, ↓reduceIte]
    rw [hslot1, hslot2, ResolutionEquiv.trans_halfEdgeEquiv,
      ResolutionEquiv.relabel_halfEdgeEquiv, ResolutionEquiv.relabel_halfEdgeEquiv]
    simp only [Equiv.trans_apply, Equiv.Perm.one_apply, hcrE, PDCode.crossing_apply, hhσ']
    change Dσ.halfEdge.symm (D'.halfEdge (crossingSlotEquiv 3 (c₁, 0))) =
      crossingSlotEquiv 3 (σ c₁, 0)
    apply Dσ.halfEdge.injective
    rw [Equiv.apply_symm_apply]
    simp only [Dσ, PDCode.relabel_halfEdge, Equiv.equivCongr_apply_apply, Equiv.Perm.one_apply,
      PDCode.crossingBlockEquiv_symm, PDCode.crossingBlockEquiv_apply_crossingSlotEquiv,
      Equiv.symm_apply_apply]
  have hcard_relabel : ∀ (σ : Equiv.Perm (Fin 3)) (A : Finset (Fin 3)),
      Fintype.card ((D'.relabel 1 σ).CrossingCircle (cubeState (A.map σ.toEmbedding))) =
        Fintype.card (D'.CrossingCircle (cubeState A)) := fun σ A ↦ by
    let E₀ := ResolutionEquiv.relabel D' 1 σ
    have hcr₀ : E₀.crossingEquiv = σ := ResolutionEquiv.relabel_crossingEquiv D' 1 σ
    have h := (Fintype.card_congr
      (E₀.smoothingEquiv (cubeState_map_equiv E₀.crossingEquiv A)).crossingCircleCongr).symm
    rwa [hcr₀] at h
  have hrt0 : resolveCrossingVertex (0 : Fin 3) true ∅ = ∅ := by
    rw [resolveCrossingVertex_true]; decide
  have hrt1 : resolveCrossingVertex (0 : Fin 3) true {0} = {1} := by
    rw [resolveCrossingVertex_true]; decide
  have hrt2 : resolveCrossingVertex (0 : Fin 3) true {1} = {2} := by
    rw [resolveCrossingVertex_true]; decide
  have hrt3 : resolveCrossingVertex (0 : Fin 3) true {0, 1} = {1, 2} := by
    rw [resolveCrossingVertex_true]; decide
  have hrf0 : resolveCrossingVertex (0 : Fin 3) false ∅ = {0} := by
    rw [resolveCrossingVertex_false]; decide
  have hrf1 : resolveCrossingVertex (0 : Fin 3) false {0} = {0, 1} := by
    rw [resolveCrossingVertex_false]; decide
  have hrf2 : resolveCrossingVertex (0 : Fin 3) false {1} = {0, 2} := by
    rw [resolveCrossingVertex_false]; decide
  have hrf3 : resolveCrossingVertex (0 : Fin 3) false {0, 1} = {0, 1, 2} := by
    rw [resolveCrossingVertex_false]; decide
  have hmap1 : ∀ A : Finset (Fin 3), A.map (1 : Equiv.Perm (Fin 3)).toEmbedding = A := fun A ↦ by
    ext x; simp [Equiv.Perm.one_def]
  -- Case split on whether any of the 6 `2`-faces of `D'` is a ladybug face.
  by_cases hf12 : IsLadybugFace3 D' ∅ {1} {2} {1, 2}
  · exact hvia_perm 1 true (by
      rw [hrt0, hrt1, hrt2, hrt3]
      have hcard1 := fun A ↦ by simpa [hmap1] using hcard_relabel 1 A
      exact ⟨by rw [hcard1, hcard1]; exact hf12.1,
             by rw [hcard1, hcard1]; exact hf12.2.1,
             by rw [hcard1, hcard1]; exact hf12.2.2⟩)
  · by_cases hf0_12 : IsLadybugFace3 D' {0} {0, 1} {0, 2} {0, 1, 2}
    · exact hvia_perm 1 false (by
        rw [hrf0, hrf1, hrf2, hrf3]
        have hcard1 := fun A ↦ by simpa [hmap1] using hcard_relabel 1 A
        exact ⟨by rw [hcard1, hcard1]; exact hf0_12.1,
               by rw [hcard1, hcard1]; exact hf0_12.2.1,
               by rw [hcard1, hcard1]; exact hf0_12.2.2⟩)
    · by_cases hf02 : IsLadybugFace3 D' ∅ {0} {2} {0, 2}
      · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
        exact hvia_perm σ true (by
          rw [hrt0, hrt1, hrt2, hrt3]
          have hm0 : (∅ : Finset (Fin 3)) = (∅ : Finset (Fin 3)).map σ.toEmbedding := by decide
          have hm1 : ({1} : Finset (Fin 3)) = ({0} : Finset (Fin 3)).map σ.toEmbedding := by decide
          have hm2 : ({2} : Finset (Fin 3)) = ({2} : Finset (Fin 3)).map σ.toEmbedding := by decide
          have hm3 : ({1, 2} : Finset (Fin 3)) = ({0, 2} : Finset (Fin 3)).map σ.toEmbedding := by
            decide
          rw [hm3, hm2, hm1, hm0]
          exact ⟨by rw [hcard_relabel σ, hcard_relabel σ]; exact hf02.1,
                 by rw [hcard_relabel σ, hcard_relabel σ]; exact hf02.2.1,
                 by rw [hcard_relabel σ, hcard_relabel σ]; exact hf02.2.2⟩)
      · by_cases hf1_02 : IsLadybugFace3 D' {1} {0, 1} {1, 2} {0, 1, 2}
        · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
          exact hvia_perm σ false (by
            rw [hrf0, hrf1, hrf2, hrf3]
            have hm0 : ({0} : Finset (Fin 3)) = ({1} : Finset (Fin 3)).map σ.toEmbedding := by
              decide
            have hm1 : ({0, 1} : Finset (Fin 3)) = ({0, 1} : Finset (Fin 3)).map σ.toEmbedding := by
              decide
            have hm2 : ({0, 2} : Finset (Fin 3)) = ({1, 2} : Finset (Fin 3)).map σ.toEmbedding := by
              decide
            have hm3 : ({0, 1, 2} : Finset (Fin 3)) =
                ({0, 1, 2} : Finset (Fin 3)).map σ.toEmbedding := by decide
            rw [hm3, hm2, hm1, hm0]
            exact ⟨by rw [hcard_relabel σ, hcard_relabel σ]; exact hf1_02.1,
                   by rw [hcard_relabel σ, hcard_relabel σ]; exact hf1_02.2.1,
                   by rw [hcard_relabel σ, hcard_relabel σ]; exact hf1_02.2.2⟩)
        · by_cases hf01 : IsLadybugFace3 D' ∅ {0} {1} {0, 1}
          · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
            exact hvia_perm σ true (by
              rw [hrt0, hrt1, hrt2, hrt3]
              have hm0 : (∅ : Finset (Fin 3)) = (∅ : Finset (Fin 3)).map σ.toEmbedding := by decide
              have hm1 : ({1} : Finset (Fin 3)) = ({1} : Finset (Fin 3)).map σ.toEmbedding := by
                decide
              have hm2 : ({2} : Finset (Fin 3)) = ({0} : Finset (Fin 3)).map σ.toEmbedding := by
                decide
              have hm3 : ({1, 2} : Finset (Fin 3)) = ({0, 1} : Finset (Fin 3)).map σ.toEmbedding :=
                by decide
              rw [hm3, hm2, hm1, hm0]
              exact ⟨by rw [hcard_relabel σ, hcard_relabel σ]; exact hf01.2.1,
                     by rw [hcard_relabel σ, hcard_relabel σ]; exact hf01.1,
                     by rw [hcard_relabel σ, hcard_relabel σ]; exact hf01.2.2⟩)
          · by_cases hf2_01 : IsLadybugFace3 D' {2} {0, 2} {1, 2} {0, 1, 2}
            · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
              exact hvia_perm σ false (by
                rw [hrf0, hrf1, hrf2, hrf3]
                have hm0 : ({0} : Finset (Fin 3)) = ({2} : Finset (Fin 3)).map σ.toEmbedding := by
                  decide
                have hm1 : ({0, 1} : Finset (Fin 3)) =
                    ({1, 2} : Finset (Fin 3)).map σ.toEmbedding := by decide
                have hm2 : ({0, 2} : Finset (Fin 3)) =
                    ({0, 2} : Finset (Fin 3)).map σ.toEmbedding := by decide
                have hm3 : ({0, 1, 2} : Finset (Fin 3)) =
                    ({0, 1, 2} : Finset (Fin 3)).map σ.toEmbedding := by decide
                rw [hm3, hm2, hm1, hm0]
                exact ⟨by rw [hcard_relabel σ, hcard_relabel σ]; exact hf2_01.2.1,
                       by rw [hcard_relabel σ, hcard_relabel σ]; exact hf2_01.1,
                       by rw [hcard_relabel σ, hcard_relabel σ]; exact hf2_01.2.2⟩)
            · exact n3_hexagon_of_no_ladybug_face D' hD' hf01 hf02 hf12 hf0_12 hf1_02 hf2_01

/-! ### 5. General `n` Planar Three-Cube Ladybug Hexagon Coherence -/

/-- Lift a non-degenerate `3`-subcube in `Fin (n + 1)` across a crossing `c` outside its three
active crossings `c₁, c₂, c₃`. -/
private lemma exists_resolveCrossingVertex_cube {n : ℕ}
    {S T₁ T₂ T₃ U₁₂ U₁₃ U₂₃ W : Finset (Fin (n + 1))}
    (h₁ : S ⋖ T₁) (h₂ : S ⋖ T₂) (h₃ : S ⋖ T₃)
    (h₁₂ : T₁ ⋖ U₁₂) (h₂₁ : T₂ ⋖ U₁₂)
    (h₁₃ : T₁ ⋖ U₁₃) (h₃₁ : T₃ ⋖ U₁₃)
    (h₂₃ : T₂ ⋖ U₂₃) (h₃₂ : T₃ ⋖ U₂₃)
    (h₁₂₃ : U₁₂ ⋖ W) (h₁₃₂ : U₁₃ ⋖ W) (_h₂₃₁ : U₂₃ ⋖ W)
    {c₁ c₂ c₃ c : Fin (n + 1)}
    (hc₁S : c₁ ∉ S) (hT₁ : insert c₁ S = T₁)
    (hc₂S : c₂ ∉ S) (hT₂ : insert c₂ S = T₂)
    (hc₃S : c₃ ∉ S) (hT₃ : insert c₃ S = T₃)
    (hne12 : T₁ ≠ T₂) (hne13 : T₁ ≠ T₃) (hne23 : T₂ ≠ T₃)
    (hc1 : c ≠ c₁) (hc2 : c ≠ c₂) (hc3 : c ≠ c₃) :
    ∃ (t : Bool) (S₀ T₁₀ T₂₀ T₃₀ U₁₂₀ U₁₃₀ U₂₃₀ W₀ : Finset (Fin n))
      (_ : S₀ ⋖ T₁₀) (_ : S₀ ⋖ T₂₀) (_ : S₀ ⋖ T₃₀)
      (_ : T₁₀ ⋖ U₁₂₀) (_ : T₂₀ ⋖ U₁₂₀)
      (_ : T₁₀ ⋖ U₁₃₀) (_ : T₃₀ ⋖ U₁₃₀)
      (_ : T₂₀ ⋖ U₂₃₀) (_ : T₃₀ ⋖ U₂₃₀)
      (_ : U₁₂₀ ⋖ W₀) (_ : U₁₃₀ ⋖ W₀) (_ : U₂₃₀ ⋖ W₀),
      resolveCrossingVertex c t S₀ = S ∧
      resolveCrossingVertex c t T₁₀ = T₁ ∧
      resolveCrossingVertex c t T₂₀ = T₂ ∧
      resolveCrossingVertex c t T₃₀ = T₃ ∧
      resolveCrossingVertex c t U₁₂₀ = U₁₂ ∧
      resolveCrossingVertex c t U₁₃₀ = U₁₃ ∧
      resolveCrossingVertex c t U₂₃₀ = U₂₃ ∧
      resolveCrossingVertex c t W₀ = W ∧
      T₁₀ ≠ T₂₀ ∧ T₁₀ ≠ T₃₀ ∧ T₂₀ ≠ T₃₀ := by
  classical
  obtain ⟨i₁, hi₁⟩ := Fin.exists_succAbove_eq hc1.symm
  obtain ⟨i₂, hi₂⟩ := Fin.exists_succAbove_eq hc2.symm
  obtain ⟨i₃, hi₃⟩ := Fin.exists_succAbove_eq hc3.symm
  let t : Bool := !decide (c ∈ S)
  let S₀ : Finset (Fin n) := S.preimage c.succAbove (c.succAbove_right_injective.injOn)
  have hS₀ : resolveCrossingVertex c t S₀ = S := by
    ext x
    by_cases hxc : x = c
    · rw [hxc, mem_resolveCrossingVertex_self_iff]
      simp only [t, Bool.not_eq_false', decide_eq_true_eq]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxc
      simp [S₀, succAbove_mem_resolveCrossingVertex_iff]
  have hi₁S : i₁ ∉ S₀ := fun h ↦ hc₁S (hi₁ ▸ Finset.mem_preimage.mp h)
  have hi₂S : i₂ ∉ S₀ := fun h ↦ hc₂S (hi₂ ▸ Finset.mem_preimage.mp h)
  have hi₃S : i₃ ∉ S₀ := fun h ↦ hc₃S (hi₃ ▸ Finset.mem_preimage.mp h)
  have hi12 : i₁ ≠ i₂ := fun heq ↦ hne12 (hT₁.symm.trans (by rw [← hi₁, heq, hi₂, hT₂]))
  have hi13 : i₁ ≠ i₃ := fun heq ↦ hne13 (hT₁.symm.trans (by rw [← hi₁, heq, hi₃, hT₃]))
  have hi23 : i₂ ≠ i₃ := fun heq ↦ hne23 (hT₂.symm.trans (by rw [← hi₂, heq, hi₃, hT₃]))
  let T₁₀ := insert i₁ S₀; let T₂₀ := insert i₂ S₀; let T₃₀ := insert i₃ S₀
  let U₁₂₀ := insert i₂ T₁₀; let U₁₃₀ := insert i₃ T₁₀; let U₂₃₀ := insert i₃ T₂₀
  let W₀ := insert i₃ U₁₂₀
  have hT₁₀ : resolveCrossingVertex c t T₁₀ = T₁ := by
    rw [← hT₁, ← hS₀, ← hi₁]; exact resolveCrossingVertex_insert c t S₀ i₁
  have hT₂₀ : resolveCrossingVertex c t T₂₀ = T₂ := by
    rw [← hT₂, ← hS₀, ← hi₂]; exact resolveCrossingVertex_insert c t S₀ i₂
  have hT₃₀ : resolveCrossingVertex c t T₃₀ = T₃ := by
    rw [← hT₃, ← hS₀, ← hi₃]; exact resolveCrossingVertex_insert c t S₀ i₃
  have hU₁₂₀ : resolveCrossingVertex c t U₁₂₀ = U₁₂ := by
    have hU := union_eq_of_covBy_ne h₁ h₂ h₁₂ h₂₁ hne12
    change resolveCrossingVertex c t (insert i₂ T₁₀) = U₁₂
    rw [resolveCrossingVertex_insert, hi₂, hT₁₀, ← hU, ← hT₁, ← hT₂]
    ext x; simp [or_left_comm]
  have hU₁₃₀ : resolveCrossingVertex c t U₁₃₀ = U₁₃ := by
    have hU := union_eq_of_covBy_ne h₁ h₃ h₁₃ h₃₁ hne13
    change resolveCrossingVertex c t (insert i₃ T₁₀) = U₁₃
    rw [resolveCrossingVertex_insert, hi₃, hT₁₀, ← hU, ← hT₁, ← hT₃]
    ext x; simp [or_left_comm]
  have hU₂₃₀ : resolveCrossingVertex c t U₂₃₀ = U₂₃ := by
    have hU := union_eq_of_covBy_ne h₂ h₃ h₂₃ h₃₂ hne23
    change resolveCrossingVertex c t (insert i₃ T₂₀) = U₂₃
    rw [resolveCrossingVertex_insert, hi₃, hT₂₀, ← hU, ← hT₂, ← hT₃]
    ext x; simp [or_left_comm]
  have hU₁₂_ne : U₁₂ ≠ U₁₃ := fun heq ↦ by
    have hmem : c₃ ∈ U₁₂ := by
      rw [heq, ← union_eq_of_covBy_ne h₁ h₃ h₁₃ h₃₁ hne13]
      exact mem_union_right T₁ (hT₃ ▸ mem_insert_self c₃ S)
    rw [← union_eq_of_covBy_ne h₁ h₂ h₁₂ h₂₁ hne12, ← hT₁, ← hT₂] at hmem
    simp only [mem_union, mem_insert] at hmem
    rcases hmem with (h | h) | (h | h)
    · exact hi13 (c.succAbove_right_injective (hi₁.trans (h.symm.trans hi₃.symm)))
    · exact hc₃S h
    · exact hi23 (c.succAbove_right_injective (hi₂.trans (h.symm.trans hi₃.symm)))
    · exact hc₃S h
  have hW₀ : resolveCrossingVertex c t W₀ = W := by
    have hW := union_eq_of_covBy_ne h₁₂ h₁₃ h₁₂₃ h₁₃₂ hU₁₂_ne
    change resolveCrossingVertex c t (insert i₃ U₁₂₀) = W
    rw [resolveCrossingVertex_insert, hi₃, hU₁₂₀, ← hW,
      ← union_eq_of_covBy_ne h₁ h₂ h₁₂ h₂₁ hne12, ← union_eq_of_covBy_ne h₁ h₃ h₁₃ h₃₁ hne13,
      ← hT₁, ← hT₂, ← hT₃]
    ext x; simp only [mem_insert, mem_union]; tauto
  have hU₁₂_2 : insert i₁ T₂₀ = U₁₂₀ := by ext x; simp [U₁₂₀, T₁₀, T₂₀, or_left_comm]
  have hU₁₃_3 : insert i₁ T₃₀ = U₁₃₀ := by ext x; simp [U₁₃₀, T₁₀, T₃₀, or_left_comm]
  have hU₂₃_3 : insert i₂ T₃₀ = U₂₃₀ := by ext x; simp [U₂₃₀, T₂₀, T₃₀, or_left_comm]
  have hW_13 : insert i₂ U₁₃₀ = W₀ := by
    ext x; simp only [W₀, U₁₂₀, U₁₃₀, T₁₀, mem_insert]; tauto
  have hW_23 : insert i₁ U₂₃₀ = W₀ := by
    ext x; simp only [W₀, U₁₂₀, U₂₃₀, T₁₀, T₂₀, mem_insert]; tauto
  refine ⟨t, S₀, T₁₀, T₂₀, T₃₀, U₁₂₀, U₁₃₀, U₂₃₀, W₀,
    covBy_insert hi₁S, covBy_insert hi₂S, covBy_insert hi₃S,
    covBy_insert (by simp [T₁₀, hi12.symm, hi₂S]),
    hU₁₂_2 ▸ covBy_insert (by simp [T₂₀, hi12, hi₁S]),
    covBy_insert (by simp [T₁₀, hi13.symm, hi₃S]),
    hU₁₃_3 ▸ covBy_insert (by simp [T₃₀, hi13, hi₁S]),
    covBy_insert (by simp [T₂₀, hi23.symm, hi₃S]),
    hU₂₃_3 ▸ covBy_insert (by simp [T₃₀, hi23, hi₂S]),
    covBy_insert (by simp [U₁₂₀, T₁₀, hi13.symm, hi23.symm, hi₃S]),
    hW_13 ▸ covBy_insert (by simp [U₁₃₀, T₁₀, hi12.symm, hi23, hi₂S]),
    hW_23 ▸ covBy_insert (by simp [U₂₃₀, T₂₀, hi12, hi13, hi₁S]),
    hS₀, hT₁₀, hT₂₀, hT₃₀, hU₁₂₀, hU₁₃₀, hU₂₃₀, hW₀,
    fun heq ↦ hne12 (hT₁₀.symm.trans (heq ▸ hT₂₀)),
    fun heq ↦ hne13 (hT₁₀.symm.trans (heq ▸ hT₃₀)),
    fun heq ↦ hne23 (hT₂₀.symm.trans (heq ▸ hT₃₀))⟩

/-- **Planar Three-Cube Ladybug Hexagon Coherence Theorem** (Lipshitz–Sarkar, *J. Amer. Math.
Soc.* **27** (2014), Lemmas 5.5 and 5.7; Lawson–Lipshitz–Sarkar, *Geom. Topol.* **24** (2020),
Prop. 6.1): for every `n : ℕ`, every planar diagram code `D : PDCode n`, and every non-degenerate
`3`-subcube of `{0, 1}^n`, `pdLadybugMatch` satisfies the `3`-cube hexagon coherence identity. -/
theorem pdLadybugMatch_threeCube_coherent :
    ∀ {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
      {S T₁ T₂ T₃ U₁₂ U₁₃ U₂₃ W : Finset (Fin n)}
      (h₁ : S ⋖ T₁) (h₂ : S ⋖ T₂) (h₃ : S ⋖ T₃)
      (h₁₂ : T₁ ⋖ U₁₂) (h₂₁ : T₂ ⋖ U₁₂)
      (h₁₃ : T₁ ⋖ U₁₃) (h₃₁ : T₃ ⋖ U₁₃)
      (h₂₃ : T₂ ⋖ U₂₃) (h₃₂ : T₃ ⋖ U₂₃)
      (h₁₂₃ : U₁₂ ⋖ W) (h₁₃₂ : U₁₃ ⋖ W) (h₂₃₁ : U₂₃ ⋖ W),
      T₁ ≠ T₂ → T₁ ≠ T₃ → T₂ ≠ T₃ →
      PDCodeThreeCubeCoherentAt D hD h₁ h₂ h₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂ h₁₂₃ h₁₃₂ h₂₃₁ := by
  intro n
  induction n with
  | zero =>
    intro D _ S T₁ _ _ U₁₂ _ _ W h₁ _ _ h₁₂ _ _ _ _ _ h₁₂₃ _ _ _ _ _
    have c1 := Finset.card_lt_card h₁.lt
    have c2 := Finset.card_lt_card h₁₂.lt
    have c3 := Finset.card_lt_card h₁₂₃.lt
    have c4 := Finset.card_le_univ W
    rw [Fintype.card_fin] at c4; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro D _ S T₁ _ _ U₁₂ _ _ W h₁ _ _ h₁₂ _ _ _ _ _ h₁₂₃ _ _ _ _ _
      have c1 := Finset.card_lt_card h₁.lt
      have c2 := Finset.card_lt_card h₁₂.lt
      have c3 := Finset.card_lt_card h₁₂₃.lt
      have c4 := Finset.card_le_univ W
      rw [Fintype.card_fin] at c4; omega
    | succ m =>
      cases m with
      | zero =>
        intro D _ S T₁ _ _ U₁₂ _ _ W h₁ _ _ h₁₂ _ _ _ _ _ h₁₂₃ _ _ _ _ _
        have c1 := Finset.card_lt_card h₁.lt
        have c2 := Finset.card_lt_card h₁₂.lt
        have c3 := Finset.card_lt_card h₁₂₃.lt
        have c4 := Finset.card_le_univ W
        rw [Fintype.card_fin] at c4; omega
      | succ m =>
        cases m with
        | zero =>
          intro D hD S T₁ T₂ T₃ U₁₂ U₁₃ U₂₃ W h₁ h₂ h₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂
            h₁₂₃ h₁₃₂ h₂₃₁ hne12 hne13 hne23
          exact n3_pdLadybugMatch_hexagon D hD h₁ h₂ h₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂
            h₁₂₃ h₁₃₂ h₂₃₁ hne12 hne13 hne23
        | succ m =>
          intro D hD S T₁ T₂ T₃ U₁₂ U₁₃ U₂₃ W h₁ h₂ h₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂
            h₁₂₃ h₁₃₂ h₂₃₁ hne12 hne13 hne23
          obtain ⟨c₁, hc₁S, hT₁⟩ := h₁.exists_finset_insert
          obtain ⟨c₂, hc₂S, hT₂⟩ := h₂.exists_finset_insert
          obtain ⟨c₃, hc₃S, hT₃⟩ := h₃.exists_finset_insert
          have hex : ∃ c : Fin (m + 4), c ∉ ({c₁, c₂, c₃} : Finset (Fin (m + 4))) := by
            by_contra hall
            push Not at hall
            have huniv : (Finset.univ : Finset (Fin (m + 4))) ⊆ {c₁, c₂, c₃} :=
              fun x _ ↦ hall x
            have hcard := Finset.card_le_card huniv
            have hle : #({c₁, c₂, c₃} : Finset (Fin (m + 4))) ≤ 3 :=
              (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_insert_le _ _).trans (by simp)) 1)
            rw [Finset.card_univ, Fintype.card_fin] at hcard
            omega
          obtain ⟨c, hc⟩ := hex
          simp only [mem_insert, mem_singleton, not_or] at hc
          obtain ⟨t, S₀, T₁₀, T₂₀, T₃₀, U₁₂₀, U₁₃₀, U₂₃₀, W₀,
            g₁, g₂, g₃, g₁₂, g₂₁, g₁₃, g₃₁, g₂₃, g₃₂, g₁₂₃, g₁₃₂, g₂₃₁,
            hS₀, hT₁₀, hT₂₀, hT₃₀, hU₁₂₀, hU₁₃₀, hU₂₃₀, hW₀, hn12, hn13, hn23⟩ :=
            exists_resolveCrossingVertex_cube h₁ h₂ h₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂
              h₁₂₃ h₁₃₂ h₂₃₁ hc₁S hT₁ hc₂S hT₂ hc₃S hT₃ hne12 hne13 hne23 hc.1 hc.2.1 hc.2.2
          subst hS₀ hT₁₀ hT₂₀ hT₃₀ hU₁₂₀ hU₁₃₀ hU₂₃₀ hW₀
          have hih := ih (D.resolveCrossing c t) (IsPlanar.resolveCrossing D c t hD)
            g₁ g₂ g₃ g₁₂ g₂₁ g₁₃ g₃₁ g₂₃ g₃₂ g₁₂₃ g₁₃₂ g₂₃₁ hn12 hn13 hn23
          exact pdThreeCube_resolveCrossing D hD c t
            g₁ g₂ g₃ g₁₂ g₂₁ g₁₃ g₃₁ g₂₃ g₃₂ g₁₂₃ g₁₃₂ g₂₃₁ hih

/-! ### 6. Quantum-Degree Preservation and Burnside-Cube Coherence Bridge -/

/-- For any covering edge `S ⋖ insert a S` of a planar `PDCode n`, every basis coefficient of
`D.resolutionEdgeMap` lies in `{0, 1}` and equals `1` iff `IsKhovanovEdgeStep` holds. -/
lemma resolutionEdgeMap_repr_zero_or_one {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S : Finset (Fin n)} {a : Fin n} (haS : a ∉ S)
    (lS : D.ResolvedCircle (cubeState S) → Bool)
    (lT : D.ResolvedCircle (cubeState (insert a S)) → Bool) :
    let hst := cubeState_eq_of_covBy (covBy_insert haS) haS (mem_insert_self a S)
    let hc := cubeState_ne_of_notMem_of_mem haS (mem_insert_self a S)
    let r := (circleBasis ℤ _).repr
      (D.resolutionEdgeMap hst hc (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc) ℤ
        (circleBasis ℤ _ lS)) lT
    (r = 0 ∨ r = 1) ∧ (r = 1 ↔ IsKhovanovEdgeStep D hD (covBy_insert haS) lS lT) := by
  classical
  dsimp only
  set hst := cubeState_eq_of_covBy (covBy_insert haS) haS (mem_insert_self a S)
  set hc := cubeState_ne_of_notMem_of_mem haS (mem_insert_self a S)
  by_cases hs : #(D.circlesAt (cubeState S) a) = 2
  · rw [D.resolutionEdgeMap_eq_resolutionMergeMap hst hc _ ℤ hs,
      isKhovanovEdgeStep_iff_merge D hD (covBy_insert haS) haS rfl hs,
      AlgHom.toLinearMap_apply, resolutionMergeMap_circleBasis]
    split_ifs with hboth
    · simp only [map_zero, Finsupp.zero_apply, true_or, true_and, zero_ne_one, false_iff, not_and]
      exact fun h _ ↦ h hboth.1 hboth.2
    · rw [Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs with heq
      · exact ⟨Or.inr rfl, ⟨fun _ ↦ ⟨hboth, heq.symm⟩, fun _ ↦ rfl⟩⟩
      · exact ⟨Or.inl rfl, ⟨fun h0 ↦ by omega, fun ⟨_, heq'⟩ ↦ False.elim (heq heq'.symm)⟩⟩
  · have ht := (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc).resolve_left hs
    rw [D.resolutionEdgeMap_eq_resolutionSplitMap hst hc _ ℤ ht,
      isKhovanovEdgeStep_iff_split D hD (covBy_insert haS) haS rfl ht,
      resolutionSplitMap_circleBasis]
    split_ifs with hx0
    · rw [Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs with heq
      · exact ⟨Or.inr rfl, ⟨fun _ ↦ heq.symm, fun _ ↦ rfl⟩⟩
      · exact ⟨Or.inl rfl, ⟨fun h0 ↦ by omega, fun heq' ↦ False.elim (heq heq'.symm)⟩⟩
    · rw [map_add, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.add_apply,
        Finsupp.single_apply, Finsupp.single_apply]
      have hts : ∀ r, r ≠ a → cubeState (insert a S) r = cubeState S r :=
        fun r hr ↦ (hst r hr).symm
      have hs1 := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hts hc.symm ht
      let base : D.ResolvedCircle (cubeState (insert a S)) → Bool :=
        fun C ↦ lS (D.saddleResolvedCircleMap hts hs1 C)
      have hc02 : (Sum.inl ⟦D.crossing a 0⟧ : D.ResolvedCircle (cubeState (insert a S))) ≠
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
      · exact ⟨Or.inr rfl, ⟨fun _ ↦ Or.inl h1.symm, fun _ ↦ rfl⟩⟩
      · exact ⟨Or.inr rfl, ⟨fun _ ↦ Or.inr h2.symm, fun _ ↦ rfl⟩⟩
      · refine ⟨Or.inl rfl, ⟨fun h0 ↦ by omega, fun hor ↦ ?_⟩⟩
        rcases hor with heq | heq
        · exact False.elim (h1 heq.symm)
        · exact False.elim (h2 heq.symm)

/-- Every covering-edge Khovanov step drops the circle-labeling quantum degree by `1`. -/
lemma isKhovanovEdgeStep_quantumDegree {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T : Finset (Fin n)} (h : S ⋖ T)
    {lS : D.ResolvedCircle (cubeState S) → Bool}
    {lT : D.ResolvedCircle (cubeState T) → Bool}
    (hstep : IsKhovanovEdgeStep D hD h lS lT) :
    labelingQuantumDegree _ lT = labelingQuantumDegree _ lS - 1 := by
  obtain ⟨a, haS, rfl⟩ := h.exists_finset_insert
  have h1 := ((resolutionEdgeMap_repr_zero_or_one D hD haS lS lT).2).2 hstep
  have hst := cubeState_eq_of_covBy (covBy_insert haS) haS (mem_insert_self a S)
  have hc := cubeState_ne_of_notMem_of_mem haS (mem_insert_self a S)
  have hmem := (TauCeti.LinearMap.isHomogeneous_def.1
    (D.isHomogeneous_resolutionEdgeMap hst hc
      (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc) ℤ))
    (labelingQuantumDegree _ lS) (circleBasis ℤ _ lS)
    (circleBasis_mem_circleQuantumGrading_piece (R := ℤ) lS)
  have hdeg := (mem_circleQuantumGrading_piece_iff.1 hmem) lT (by rw [h1]; decide)
  omega

/-- **Burnside-Cube `3`-Coherence Bridge**: any `BurnsideCubeFunctor n` whose vertex sets embed
injectively into enhanced circle labelings of a planar `PDCode n`, whose covering-edge spans are
`{0, 1}`-valued on `IsKhovanovEdgeStep`, and whose `2`-face isomorphisms preserve `pdRightTurnEval`
whenever right-turn evaluation is bijective satisfies `F.IsThreeCubeCoherent`. -/
theorem BurnsideCubeFunctor.isThreeCubeCoherent_of_pdCode {n : ℕ} (F : BurnsideCubeFunctor n)
    (D : PDCode n) (hD : D.IsPlanar)
    (val : ∀ (S : Finset (Fin n)), (F.obj (OrderDual.toDual S)).carrier →
      (D.ResolvedCircle (cubeState S) → Bool))
    (hval_inj : ∀ S, Function.Injective (val S))
    (hedge_sub : ∀ {S T : Finset (Fin n)} (h : S ⋖ T) (e₁ e₂ : (F.edgeSpan h).apex),
      (F.edgeSpan h).src e₁ = (F.edgeSpan h).src e₂ →
      (F.edgeSpan h).tgt e₁ = (F.edgeSpan h).tgt e₂ → e₁ = e₂)
    (hedge_step : ∀ {S T : Finset (Fin n)} (h : S ⋖ T) (e : (F.edgeSpan h).apex),
      IsKhovanovEdgeStep D hD h
        (val S ((F.edgeSpan h).tgt e)) (val T ((F.edgeSpan h).src e)))
    (hface_rt : ∀ {S T₁ T₂ U : Finset (Fin n)} (h₁ : S ⋖ T₁) (h₁' : T₁ ⋖ U)
      (h₂ : S ⋖ T₂) (h₂' : T₂ ⋖ U), T₁ ≠ T₂ →
      ∀ (q : (F.edgeSpan h₁' ≫ F.edgeSpan h₁).apex),
        let c₀ := min h₁.exists_finset_insert.choose h₂.exists_finset_insert.choose
        let lU := val U ((F.edgeSpan h₁' ≫ F.edgeSpan h₁).src q)
        let lS := val S ((F.edgeSpan h₁' ≫ F.edgeSpan h₁).tgt q)
        Function.Bijective (pdRightTurnEval D hD h₁ h₁' c₀ (lU := lU) (lS := lS)) →
        Function.Bijective (pdRightTurnEval D hD h₂ h₂' c₀ (lU := lU) (lS := lS)) →
        val T₂ ((F.edgeSpan h₂').tgt ((F.faceIso h₁ h₁' h₂ h₂').hom.map q).1.1)
          (.inl ⟦D.crossing c₀ (pdRightTurnSlot D S c₀)⟧) =
        val T₁ ((F.edgeSpan h₁').tgt q.1.1)
          (.inl ⟦D.crossing c₀ (pdRightTurnSlot D S c₀)⟧)) :
    F.IsThreeCubeCoherent := by
  classical
  have hface_pd : ∀ {S T₁ T₂ U : Finset (Fin n)} (h₁ : S ⋖ T₁) (h₁' : T₁ ⋖ U)
      (h₂ : S ⋖ T₂) (h₂' : T₂ ⋖ U) (q : (F.edgeSpan h₁' ≫ F.edgeSpan h₁).apex)
      {lU : D.ResolvedCircle (cubeState U) → Bool}
      {lS : D.ResolvedCircle (cubeState S) → Bool}
      (hlU : val U ((F.edgeSpan h₁' ≫ F.edgeSpan h₁).src q) = lU)
      (hlS : val S ((F.edgeSpan h₁' ≫ F.edgeSpan h₁).tgt q) = lS),
      let q' := (F.faceIso h₁ h₁' h₂ h₂').hom.map q
      val T₂ ((F.edgeSpan h₂').tgt q'.1.1) =
        (pdLadybugMatch D hD h₁ h₁' h₂ h₂' lU lS
          ⟨val T₁ ((F.edgeSpan h₁').tgt q.1.1),
            by
              have h1 := hedge_step h₁ q.1.2
              have hq2 : (F.edgeSpan h₁).src q.1.2 = (F.edgeSpan h₁').tgt q.1.1 := q.2.symm
              rw [hq2] at h1
              exact hlS ▸ h1,
            hlU ▸ hedge_step h₁' q.1.1⟩).1 := by
    intro S T₁ T₂ U h₁ h₁' h₂ h₂' q lU lS hlU hlS
    subst hlU hlS
    set q' := (F.faceIso h₁ h₁' h₂ h₂').hom.map q
    set lU := val U ((F.edgeSpan h₁' ≫ F.edgeSpan h₁).src q)
    set lS := val S ((F.edgeSpan h₁' ≫ F.edgeSpan h₁).tgt q)
    let fq : PDCodeFaceFiber D hD h₁ h₁' lU lS :=
      ⟨val T₁ ((F.edgeSpan h₁').tgt q.1.1),
        by
          have h1 := hedge_step h₁ q.1.2
          have hq2 : (F.edgeSpan h₁).src q.1.2 = (F.edgeSpan h₁').tgt q.1.1 := q.2.symm
          rwa [hq2] at h1,
        hedge_step h₁' q.1.1⟩
    let fq' : PDCodeFaceFiber D hD h₂ h₂' lU lS :=
      ⟨val T₂ ((F.edgeSpan h₂').tgt q'.1.1),
        by
          have h2 := hedge_step h₂ q'.1.2
          have hq2 : (F.edgeSpan h₂).src q'.1.2 = (F.edgeSpan h₂').tgt q'.1.1 := q'.2.symm
          have htgt : (F.edgeSpan h₂).tgt q'.1.2 = (F.edgeSpan h₁).tgt q.1.2 :=
            (F.faceIso h₁ h₁' h₂ h₂').hom.comm_tgt q
          rwa [hq2, htgt] at h2,
        by
          have h2' := hedge_step h₂' q'.1.1
          have hsrc : (F.edgeSpan h₂').src q'.1.1 = (F.edgeSpan h₁').src q.1.1 :=
            (F.faceIso h₁ h₁' h₂ h₂').hom.comm_src q
          rwa [hsrc] at h2'⟩
    suffices h : fq' = pdLadybugMatch D hD h₁ h₁' h₂ h₂' lU lS fq from congrArg Subtype.val h
    by_cases hT : T₁ = T₂
    · subst hT
      have hh1 : h₁ = h₂ := rfl
      have hh1' : h₁' = h₂' := rfl
      subst hh1 hh1'
      have hq' : q' = q := by
        simp [q', F.faceIso_refl]
        rfl
      apply Subtype.ext
      simp [fq, fq', pdLadybugMatch_refl, hq']
    · obtain ⟨c₁, hc₁S, hT₁⟩ := h₁.exists_finset_insert
      obtain ⟨c₂, hc₂S, hT₂⟩ := h₂.exists_finset_insert
      rcases pdCodeFaceFiber_subsingleton_or_rightTurnEval_bijective D hD h₁ h₁' h₂ h₂'
          hc₁S hT₁ hc₂S hT₂ hT lU lS with hsub | ⟨hb11, hb21, hb12, hb22, _⟩
      · let _ : Fintype (PDCodeFaceFiber D hD h₁ h₁' lU lS) := Fintype.ofFinite _
        let _ : Fintype (PDCodeFaceFiber D hD h₂ h₂' lU lS) := Fintype.ofFinite _
        have hsub₂ : Subsingleton (PDCodeFaceFiber D hD h₂ h₂' lU lS) :=
          Fintype.card_le_one_iff_subsingleton.mp
            ((card_pdCodeFaceFiber_eq D hD h₂ h₂' h₁ h₁' lU lS).le.trans
              (Fintype.card_le_one_iff_subsingleton.mpr hsub))
        exact @Subsingleton.elim _ hsub₂ _ _
      · have hc1_ch : h₁.exists_finset_insert.choose = c₁ := edgeCrossing_eq_of_covBy h₁ hc₁S hT₁
        have hc2_ch : h₂.exists_finset_insert.choose = c₂ := edgeCrossing_eq_of_covBy h₂ hc₂S hT₂
        set c₀ := min h₁.exists_finset_insert.choose h₂.exists_finset_insert.choose
        have hc₀ : c₀ = c₁ ∨ c₀ = c₂ := by rw [← hc1_ch, ← hc2_ch]; exact min_choice _ _
        have hbij_c₀ : Function.Bijective (pdRightTurnEval D hD h₁ h₁' c₀ (lU := lU) (lS := lS)) ∧
            Function.Bijective (pdRightTurnEval D hD h₂ h₂' c₀ (lU := lU) (lS := lS)) := by
          rcases hc₀ with h | h <;> rw [h]
          · exact ⟨hb11, hb21⟩
          · exact ⟨hb12, hb22⟩
        have hns : ¬ Subsingleton (PDCodeFaceFiber D hD h₁ h₁' lU lS) := fun hsub ↦ by
          obtain ⟨a, ha⟩ := hbij_c₀.1.2 false
          obtain ⟨b, hb⟩ := hbij_c₀.1.2 true
          have hab : a = b := hsub.elim a b
          rw [hab, hb] at ha
          exact Bool.noConfusion ha
        apply hbij_c₀.2.1
        rw [pdLadybugMatch_eval_eq D hD h₁ h₁' h₂ h₂' hc₁S hT₁ hc₂S hT₂ hT hns c₀ hc₀ fq]
        exact hface_rt h₁ h₁' h₂ h₂' hT q hbij_c₀.1 hbij_c₀.2
  intro S T₁ T₂ T₃ U₁₂ U₁₃ U₂₃ W h₁ h₂ h₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂ h₁₂₃ h₁₃₂ h₂₃₁
  by_cases hne : T₁ ≠ T₂ ∧ T₁ ≠ T₃ ∧ T₂ ≠ T₃
  · have hcoh := pdLadybugMatch_threeCube_coherent D hD h₁ h₂ h₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂
      h₁₂₃ h₁₃₂ h₂₃₁ hne.1 hne.2.1 hne.2.2
    apply Iso.ext
    refine burnsideSpan_hom_ext fun p ↦ ?_
    set y := ((F.edgeSpan h₁₂₃ ≫ F.edgeSpan h₁₂) ≫ F.edgeSpan h₁).src p
    set x := ((F.edgeSpan h₁₂₃ ≫ F.edgeSpan h₁₂) ≫ F.edgeSpan h₁).tgt p
    let toPath : ∀ {T U : Finset (Fin n)} (hb : S ⋖ T) (hm : T ⋖ U) (ht : U ⋖ W)
        (r : ((F.edgeSpan ht ≫ F.edgeSpan hm) ≫ F.edgeSpan hb).apex),
        ((F.edgeSpan ht ≫ F.edgeSpan hm) ≫ F.edgeSpan hb).src r = y →
        ((F.edgeSpan ht ≫ F.edgeSpan hm) ≫ F.edgeSpan hb).tgt r = x →
        PDCodeThreePath D hD hb hm ht (val W y) (val S x) :=
      fun {T U} hb hm ht r hsrc htgt ↦
        ⟨val T ((F.edgeSpan hm).tgt r.1.1.1.2), val U ((F.edgeSpan ht).tgt r.1.1.1.1),
         by
           have h := hedge_step hb r.1.2
           have h1 : (F.edgeSpan hb).src r.1.2 = (F.edgeSpan hm).tgt r.1.1.1.2 := r.2.symm
           have h2 : (F.edgeSpan hb).tgt r.1.2 = x := htgt
           rwa [h1, h2] at h,
         by
           have h := hedge_step hm r.1.1.1.2
           have h1 : (F.edgeSpan hm).src r.1.1.1.2 = (F.edgeSpan ht).tgt r.1.1.1.1 := r.1.1.2.symm
           rwa [h1] at h,
         by
           have h := hedge_step ht r.1.1.1.1
           have h1 : (F.edgeSpan ht).src r.1.1.1.1 = y := hsrc
           rwa [h1] at h⟩
    have hstep_top : ∀ {T U₁ U₂ : Finset (Fin n)} (hb : S ⋖ T) (hm₁ : T ⋖ U₁) (ht₁ : U₁ ⋖ W)
        (hm₂ : T ⋖ U₂) (ht₂ : U₂ ⋖ W)
        (r : ((F.edgeSpan ht₁ ≫ F.edgeSpan hm₁) ≫ F.edgeSpan hb).apex)
        (hsrc : ((F.edgeSpan ht₁ ≫ F.edgeSpan hm₁) ≫ F.edgeSpan hb).src r = y)
        (htgt : ((F.edgeSpan ht₁ ≫ F.edgeSpan hm₁) ≫ F.edgeSpan hb).tgt r = x),
        let r' := (whiskerRightIso (F.faceIso hm₁ ht₁ hm₂ ht₂) (F.edgeSpan hb)).hom.map r
        toPath hb hm₂ ht₂ r'
          (((whiskerRightIso (F.faceIso hm₁ ht₁ hm₂ ht₂) (F.edgeSpan hb)).hom.comm_src r).trans
            hsrc)
          (((whiskerRightIso (F.faceIso hm₁ ht₁ hm₂ ht₂) (F.edgeSpan hb)).hom.comm_tgt r).trans
            htgt) =
          threePathStepTop D hD hb hm₁ ht₁ hm₂ ht₂ (val W y) (val S x)
            (toPath hb hm₁ ht₁ r hsrc htgt) := by
      intro T U₁ U₂ hb hm₁ ht₁ hm₂ ht₂ r hsrc htgt
      refine PDCodeThreePath.ext ?_ ?_
      · exact congrArg (val T) ((F.faceIso hm₁ ht₁ hm₂ ht₂).hom.comm_tgt r.1.1)
      · exact hface_pd hm₁ ht₁ hm₂ ht₂ r.1.1 (congrArg (val W) hsrc) rfl
    have hstep_bot : ∀ {T₁ T₂ U : Finset (Fin n)} (hb₁ : S ⋖ T₁) (hm₁ : T₁ ⋖ U)
        (hb₂ : S ⋖ T₂) (hm₂ : T₂ ⋖ U) (ht : U ⋖ W)
        (r : ((F.edgeSpan ht ≫ F.edgeSpan hm₁) ≫ F.edgeSpan hb₁).apex)
        (hsrc : ((F.edgeSpan ht ≫ F.edgeSpan hm₁) ≫ F.edgeSpan hb₁).src r = y)
        (htgt : ((F.edgeSpan ht ≫ F.edgeSpan hm₁) ≫ F.edgeSpan hb₁).tgt r = x),
        let α := α_ (F.edgeSpan ht) (F.edgeSpan hm₁) (F.edgeSpan hb₁) ≪≫
          whiskerLeftIso (F.edgeSpan ht) (F.faceIso hb₁ hm₁ hb₂ hm₂) ≪≫
          (α_ (F.edgeSpan ht) (F.edgeSpan hm₂) (F.edgeSpan hb₂)).symm
        let r' := α.hom.map r
        toPath hb₂ hm₂ ht r'
          ((α.hom.comm_src r).trans hsrc) ((α.hom.comm_tgt r).trans htgt) =
          threePathStepBot D hD hb₁ hm₁ hb₂ hm₂ ht (val W y) (val S x)
            (toPath hb₁ hm₁ ht r hsrc htgt) := by
      intro T₁ T₂ U hb₁ hm₁ hb₂ hm₂ ht r hsrc htgt
      refine PDCodeThreePath.ext ?_ rfl
      exact hface_pd hb₁ hm₁ hb₂ hm₂ ⟨(r.1.1.1.2, r.1.2), r.2⟩
        (congrArg (val U) r.1.1.2.symm) (congrArg (val S) htgt)
    set L₁ := whiskerRightIso (F.faceIso h₁₂ h₁₂₃ h₁₃ h₁₃₂) (F.edgeSpan h₁)
    set L₂ := α_ (F.edgeSpan h₁₃₂) (F.edgeSpan h₁₃) (F.edgeSpan h₁) ≪≫
      whiskerLeftIso (F.edgeSpan h₁₃₂) (F.faceIso h₁ h₁₃ h₃ h₃₁) ≪≫
      (α_ (F.edgeSpan h₁₃₂) (F.edgeSpan h₃₁) (F.edgeSpan h₃)).symm
    set L₃ := whiskerRightIso (F.faceIso h₃₁ h₁₃₂ h₃₂ h₂₃₁) (F.edgeSpan h₃)
    set R₁ := α_ (F.edgeSpan h₁₂₃) (F.edgeSpan h₁₂) (F.edgeSpan h₁) ≪≫
      whiskerLeftIso (F.edgeSpan h₁₂₃) (F.faceIso h₁ h₁₂ h₂ h₂₁) ≪≫
      (α_ (F.edgeSpan h₁₂₃) (F.edgeSpan h₂₁) (F.edgeSpan h₂)).symm
    set R₂ := whiskerRightIso (F.faceIso h₂₁ h₁₂₃ h₂₃ h₂₃₁) (F.edgeSpan h₂)
    set R₃ := α_ (F.edgeSpan h₂₃₁) (F.edgeSpan h₂₃) (F.edgeSpan h₂) ≪≫
      whiskerLeftIso (F.edgeSpan h₂₃₁) (F.faceIso h₂ h₂₃ h₃ h₃₂) ≪≫
      (α_ (F.edgeSpan h₂₃₁) (F.edgeSpan h₃₂) (F.edgeSpan h₃)).symm
    set pL₁ := L₁.hom.map p
    set pL₂ := L₂.hom.map pL₁
    set pL₃ := L₃.hom.map pL₂
    set pR₁ := R₁.hom.map p
    set pR₂ := R₂.hom.map pR₁
    set pR₃ := R₃.hom.map pR₂
    have hL₁_s : _ = y := L₁.hom.comm_src p
    have hL₁_t : _ = x := L₁.hom.comm_tgt p
    have hL₂_s : _ = y := (L₂.hom.comm_src pL₁).trans hL₁_s
    have hL₂_t : _ = x := (L₂.hom.comm_tgt pL₁).trans hL₁_t
    have hL₃_s : _ = y := (L₃.hom.comm_src pL₂).trans hL₂_s
    have hL₃_t : _ = x := (L₃.hom.comm_tgt pL₂).trans hL₂_t
    have hR₁_s : _ = y := R₁.hom.comm_src p
    have hR₁_t : _ = x := R₁.hom.comm_tgt p
    have hR₂_s : _ = y := (R₂.hom.comm_src pR₁).trans hR₁_s
    have hR₂_t : _ = x := (R₂.hom.comm_tgt pR₁).trans hR₁_t
    have hR₃_s : _ = y := (R₃.hom.comm_src pR₂).trans hR₂_s
    have hR₃_t : _ = x := (R₃.hom.comm_tgt pR₂).trans hR₂_t
    have hpathL : toPath h₃ h₃₂ h₂₃₁ pL₃ hL₃_s hL₃_t =
        ((threePathStepTop D hD h₁ h₁₂ h₁₂₃ h₁₃ h₁₃₂ (val W y) (val S x)).trans
          ((threePathStepBot D hD h₁ h₁₃ h₃ h₃₁ h₁₃₂ (val W y) (val S x)).trans
            (threePathStepTop D hD h₃ h₃₁ h₁₃₂ h₃₂ h₂₃₁ (val W y) (val S x))))
          (toPath h₁ h₁₂ h₁₂₃ p rfl rfl) := by
      change toPath h₃ h₃₂ h₂₃₁ pL₃ hL₃_s hL₃_t =
        threePathStepTop D hD h₃ h₃₁ h₁₃₂ h₃₂ h₂₃₁ (val W y) (val S x)
          (threePathStepBot D hD h₁ h₁₃ h₃ h₃₁ h₁₃₂ (val W y) (val S x)
            (threePathStepTop D hD h₁ h₁₂ h₁₂₃ h₁₃ h₁₃₂ (val W y) (val S x)
              (toPath h₁ h₁₂ h₁₂₃ p rfl rfl)))
      rw [← hstep_top h₁ h₁₂ h₁₂₃ h₁₃ h₁₃₂ p rfl rfl,
        ← hstep_bot h₁ h₁₃ h₃ h₃₁ h₁₃₂ pL₁ hL₁_s hL₁_t,
        ← hstep_top h₃ h₃₁ h₁₃₂ h₃₂ h₂₃₁ pL₂ hL₂_s hL₂_t]
    have hpathR : toPath h₃ h₃₂ h₂₃₁ pR₃ hR₃_s hR₃_t =
        ((threePathStepBot D hD h₁ h₁₂ h₂ h₂₁ h₁₂₃ (val W y) (val S x)).trans
          ((threePathStepTop D hD h₂ h₂₁ h₁₂₃ h₂₃ h₂₃₁ (val W y) (val S x)).trans
            (threePathStepBot D hD h₂ h₂₃ h₃ h₃₂ h₂₃₁ (val W y) (val S x))))
          (toPath h₁ h₁₂ h₁₂₃ p rfl rfl) := by
      change toPath h₃ h₃₂ h₂₃₁ pR₃ hR₃_s hR₃_t =
        threePathStepBot D hD h₂ h₂₃ h₃ h₃₂ h₂₃₁ (val W y) (val S x)
          (threePathStepTop D hD h₂ h₂₁ h₁₂₃ h₂₃ h₂₃₁ (val W y) (val S x)
            (threePathStepBot D hD h₁ h₁₂ h₂ h₂₁ h₁₂₃ (val W y) (val S x)
              (toPath h₁ h₁₂ h₁₂₃ p rfl rfl)))
      rw [← hstep_bot h₁ h₁₂ h₂ h₂₁ h₁₂₃ p rfl rfl,
        ← hstep_top h₂ h₂₁ h₁₂₃ h₂₃ h₂₃₁ pR₁ hR₁_s hR₁_t,
        ← hstep_bot h₂ h₂₃ h₃ h₃₂ h₂₃₁ pR₂ hR₂_s hR₂_t]
    have hpath_eq : toPath h₃ h₃₂ h₂₃₁ pL₃ hL₃_s hL₃_t = toPath h₃ h₃₂ h₂₃₁ pR₃ hR₃_s hR₃_t := by
      rw [hpathL, hpathR, hcoh (val W y) (val S x)]
    have ht_eq : (F.edgeSpan h₃₂).tgt pL₃.1.1.1.2 = (F.edgeSpan h₃₂).tgt pR₃.1.1.1.2 :=
      hval_inj T₃ (congrArg PDCodeThreePath.mid1 hpath_eq)
    have hu_eq : (F.edgeSpan h₂₃₁).tgt pL₃.1.1.1.1 = (F.edgeSpan h₂₃₁).tgt pR₃.1.1.1.1 :=
      hval_inj U₂₃ (congrArg PDCodeThreePath.mid2 hpath_eq)
    have he3 : pL₃.1.1.1.1 = pR₃.1.1.1.1 :=
      hedge_sub h₂₃₁ _ _ (hL₃_s.trans hR₃_s.symm) hu_eq
    have he2 : pL₃.1.1.1.2 = pR₃.1.1.1.2 :=
      hedge_sub h₃₂ _ _ (pL₃.1.1.2.symm.trans (hu_eq.trans pR₃.1.1.2)) ht_eq
    have he1 : pL₃.1.2 = pR₃.1.2 :=
      hedge_sub h₃ _ _ (pL₃.2.symm.trans (ht_eq.trans pR₃.2)) (hL₃_t.trans hR₃_t.symm)
    exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext he3 he2)) he1)
  · exact F.hexagon_of_not_pairwise_ne h₁ h₂ h₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂ h₁₂₃ h₁₃₂ h₂₃₁ hne

end PaperLib.KhovanovHomotopy
