module

public import PaperLib.KnotTheory.PDCode.Region.Basic

import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Planar Regions and Oriented Corner Actions for Two-Circle Clasps

Explicit `Fin 4` face bijections and oriented corner-face equations for the isolated two-circle
clasp (`twoCircleClasp`) and disjoint two-circle clasp adjunction (`adjoinTwoCircleClasp`) on
`TauCeti.PDCode` and `TauCeti.OrientedPDCode`.

## Main declarations

* `TauCeti.PDCode.twoCircleClaspFaceEquiv`, `TauCeti.PDCode.twoCircleClaspFaceEquiv_apply`,
  `TauCeti.PDCode.face_twoCircleClasp_one`.
* `TauCeti.PDCode.adjoinTwoCircleClaspFaceEquiv`,
  `TauCeti.PDCode.adjoinTwoCircleClaspFaceEquiv_inl_face`,
  `TauCeti.PDCode.adjoinTwoCircleClaspFaceEquiv_inr`.
* `TauCeti.OrientedPDCode.cornerFace_twoCircleClasp_eq`,
  `TauCeti.OrientedPDCode.adjoinTwoCircleClaspFaceEquiv`,
  `TauCeti.OrientedPDCode.adjoinTwoCircleClaspFaceEquiv_inl_face`,
  `TauCeti.OrientedPDCode.cornerFace_adjoinTwoCircleClasp`.
-/

@[expose] public section

namespace TauCeti

open Equiv Equiv.Perm

namespace PDCode

variable {n : ℕ}

/-- Explicit `Fin 4` face bijection for `PDCode.twoCircleClasp b`. -/
noncomputable def twoCircleClaspFaceEquiv (b : Bool) : Fin 4 ≃ (twoCircleClasp b).Face := by
  let σ : Perm (Fin 2 × Fin 4) :=
    (Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) Fin.revPerm) *
      (Equiv.prodCongrRight fun _ : Fin 2 ↦ finRotate 4)
  have hfp : (twoCircleClasp b).facePerm = (crossingSlotEquiv 2).permCongr σ := by
    ext x; obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv 2).surjective x
    have hr : (twoCircleClasp b).crossingRotation (crossingSlotEquiv 2 (i, s)) =
        crossingSlotEquiv 2 (i, s + 1) := by
      simpa [crossing_apply] using (twoCircleClasp b).crossingRotation_crossing i s
    rw [facePerm_apply, hr, twoCircleClasp_edgePair_val, Equiv.permCongr_apply,
      Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hrev : i.rev = Equiv.swap (0 : Fin 2) 1 i := by fin_cases i <;> decide
    simp [σ, Perm.mul_apply, finRotate_apply, hrev]
  exact faceEquivOfPerm (twoCircleClasp b) (crossingSlotEquiv 2) σ hfp
    (fun s ↦ (0, s)) (fun p ↦ if p.1 = 0 then p.2 else ![2, 1, 0, 3] p.2)
    (by decide) (fun _ ↦ rfl) (fun ⟨i, s⟩ ↦ by
      fin_cases i
      · exact SameCycle.refl _ _
      · fin_cases s <;> exact ⟨1, by decide⟩)

@[simp] theorem twoCircleClaspFaceEquiv_apply (b : Bool) (s : Fin 4) :
    twoCircleClaspFaceEquiv b s = (twoCircleClasp b).face ((twoCircleClasp b).crossing 0 s) := by
  simp [twoCircleClaspFaceEquiv, faceEquivOfPerm_apply, crossing_apply]

/-- Face identification at the second crossing of `PDCode.twoCircleClasp b`. -/
theorem face_twoCircleClasp_one (b : Bool) (s : Fin 4) :
    (twoCircleClasp b).face ((twoCircleClasp b).crossing 1 s) =
      twoCircleClaspFaceEquiv b ((![2, 1, 0, 3] : Fin 4 → Fin 4) s) := by
  rw [twoCircleClaspFaceEquiv_apply, face_eq_face_iff]
  refine ⟨1, ?_⟩
  have hr : (twoCircleClasp b).crossingRotation (crossingSlotEquiv 2 (1, s)) =
      crossingSlotEquiv 2 (1, s + 1) := by
    simpa [crossing_apply] using (twoCircleClasp b).crossingRotation_crossing 1 s
  simp only [zpow_one, facePerm_apply, crossing_apply, twoCircleClasp_halfEdge, Perm.coe_one,
    id_eq, hr, twoCircleClasp_edgePair_val, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  fin_cases s <;> exact congrArg (crossingSlotEquiv 2) (by decide)

/-- Explicit face bijection `D.Face ⊕ Fin 4 ≃ (D.adjoinTwoCircleClasp b).Face`. -/
noncomputable def adjoinTwoCircleClaspFaceEquiv (D : PDCode n) (b : Bool) :
    D.Face ⊕ Fin 4 ≃ (D.adjoinTwoCircleClasp b).Face := by
  let D' := D.adjoinTwoCircleClasp b
  have hfp : D'.facePerm = (disjointUnionHalfEdgeEquiv n 2).permCongr
      (Perm.sumCongr D.facePerm (twoCircleClasp b).facePerm) := by
    rw [show D' = D.disjointUnion (twoCircleClasp b) from adjoinTwoCircleClasp_def D b,
      facePerm_disjointUnion]
  have hinvOld : ∀ x y, D.facePerm.SameCycle x y →
      D'.face (disjointUnionHalfEdgeEquiv n 2 (.inl x)) =
        D'.face (disjointUnionHalfEdgeEquiv n 2 (.inl y)) := fun x y hxy ↦
    (D'.face_eq_face_iff).mpr (by
      rw [hfp, sameCycle_permCongr, Perm.sameCycle_sumCongr_inl]; exact hxy)
  have hinvBack : ∀ x y, D'.facePerm.SameCycle x y →
      Sum.map D.face (fun z ↦ (twoCircleClaspFaceEquiv b).symm ((twoCircleClasp b).face z))
          ((disjointUnionHalfEdgeEquiv n 2).symm x) =
        Sum.map D.face (fun z ↦ (twoCircleClaspFaceEquiv b).symm ((twoCircleClasp b).face z))
          ((disjointUnionHalfEdgeEquiv n 2).symm y) := by
    intro x y hxy; rw [hfp, sameCycle_permCongr_symm] at hxy
    rcases h1 : (disjointUnionHalfEdgeEquiv n 2).symm x with a | a <;>
      rcases h2 : (disjointUnionHalfEdgeEquiv n 2).symm y with a' | a' <;> rw [h1, h2] at hxy
    · exact congrArg Sum.inl ((D.face_eq_face_iff).mpr (Perm.sameCycle_sumCongr_inl.mp hxy))
    · exact absurd hxy (Perm.not_sameCycle_sumCongr_inl_inr _ _ _ _)
    · exact absurd hxy.symm (Perm.not_sameCycle_sumCongr_inl_inr _ _ _ _)
    · exact congrArg (fun f ↦ Sum.inr ((twoCircleClaspFaceEquiv b).symm f))
        (((twoCircleClasp b).face_eq_face_iff).mpr (Perm.sameCycle_sumCongr_inr.mp hxy))
  exact
    { toFun := Sum.elim
        (faceLift D (fun x ↦ D'.face (disjointUnionHalfEdgeEquiv n 2 (.inl x))) hinvOld)
        (fun s ↦ D'.face (D'.crossing (Fin.natAdd n 0) s))
      invFun := faceLift D' (fun y ↦ Sum.map D.face
        (fun z ↦ (twoCircleClaspFaceEquiv b).symm ((twoCircleClasp b).face z))
        ((disjointUnionHalfEdgeEquiv n 2).symm y)) hinvBack
      left_inv := fun u ↦ by
        rcases u with c | s
        · obtain ⟨x, rfl⟩ := D.face_surjective c
          rw [Sum.elim_inl, faceLift_face D _ hinvOld, faceLift_face D' _ hinvBack,
            symm_apply_apply, Sum.map_inl]
        · rw [Sum.elim_inr, faceLift_face D' _ hinvBack]
          have hcr : D'.crossing (Fin.natAdd n 0) s =
              disjointUnionHalfEdgeEquiv n 2 (.inr ((twoCircleClasp b).crossing 0 s)) := by
            rw [show D' = D.disjointUnion (twoCircleClasp b) from adjoinTwoCircleClasp_def D b,
              crossing_disjointUnion_natAdd]
          rw [hcr, symm_apply_apply, Sum.map_inr, ← twoCircleClaspFaceEquiv_apply,
            symm_apply_apply]
      right_inv := fun c ↦ by
        obtain ⟨y, rfl⟩ := D'.face_surjective c
        obtain ⟨x | z, rfl⟩ := (disjointUnionHalfEdgeEquiv n 2).surjective y
        · rw [faceLift_face D' _ hinvBack, symm_apply_apply, Sum.map_inl, Sum.elim_inl,
            faceLift_face D _ hinvOld]
        · rw [faceLift_face D' _ hinvBack, symm_apply_apply, Sum.map_inr, Sum.elim_inr]
          have hfeq : (twoCircleClasp b).face ((twoCircleClasp b).crossing 0
              ((twoCircleClaspFaceEquiv b).symm ((twoCircleClasp b).face z))) =
              (twoCircleClasp b).face z := by
            rw [← twoCircleClaspFaceEquiv_apply, apply_symm_apply]
          have hcr : D'.crossing (Fin.natAdd n 0)
              ((twoCircleClaspFaceEquiv b).symm ((twoCircleClasp b).face z)) =
              disjointUnionHalfEdgeEquiv n 2 (.inr ((twoCircleClasp b).crossing 0
                ((twoCircleClaspFaceEquiv b).symm ((twoCircleClasp b).face z)))) := by
            rw [show D' = D.disjointUnion (twoCircleClasp b) from adjoinTwoCircleClasp_def D b,
              crossing_disjointUnion_natAdd]
          rw [hcr, D'.face_eq_face_iff, hfp, sameCycle_permCongr, Perm.sameCycle_sumCongr_inr]
          exact ((twoCircleClasp b).face_eq_face_iff).mp hfeq }

@[simp] theorem adjoinTwoCircleClaspFaceEquiv_inl_face (D : PDCode n) (b : Bool) (x : Fin (4 * n)) :
    D.adjoinTwoCircleClaspFaceEquiv b (.inl (D.face x)) =
      (D.adjoinTwoCircleClasp b).face (disjointUnionHalfEdgeEquiv n 2 (.inl x)) := by
  simp [adjoinTwoCircleClaspFaceEquiv]

@[simp] theorem adjoinTwoCircleClaspFaceEquiv_inr (D : PDCode n) (b : Bool) (s : Fin 4) :
    D.adjoinTwoCircleClaspFaceEquiv b (.inr s) =
      (D.adjoinTwoCircleClasp b).face ((D.adjoinTwoCircleClasp b).crossing (Fin.natAdd n 0) s) :=
  rfl

end PDCode

namespace OrientedPDCode

variable {n : ℕ}

/-- The two crossings of `twoCircleClasp o₁ o₂ b` have identical 4-corner tuples. -/
theorem cornerFace_twoCircleClasp_eq (o₁ o₂ b : Bool) (k : Fin 4) :
    (twoCircleClasp o₁ o₂ b).cornerFace 0 k = (twoCircleClasp o₁ o₂ b).cornerFace 1 k := by
  have hsgn0 : (twoCircleClasp o₁ o₂ b).crossingSign 0 = if (o₁ ^^ o₂) = b then 1 else -1 := by
    simp only [crossingSign_def, PDCode.crossing_apply, toPDCode_twoCircleClasp,
      PDCode.twoCircleClasp_halfEdge, PDCode.twoCircleClasp_overPair, Perm.one_apply,
      orientation_twoCircleClasp]
    cases o₁ <;> cases o₂ <;> cases b <;> simp
  have hslot_rel :
      (![2, 1, 0, 3] : Fin 4 → Fin 4) ((twoCircleClasp o₁ o₂ b).cornerSlot 1 k) =
        (twoCircleClasp o₁ o₂ b).cornerSlot 0 k := by
    rw [cornerSlot_def, cornerSlot_def, overOutgoingSlot_def, overOutgoingSlot_def,
      crossingSign_twoCircleClasp_one, hsgn0]
    simp only [PDCode.crossing_apply, toPDCode_twoCircleClasp, PDCode.twoCircleClasp_halfEdge,
      PDCode.twoCircleClasp_overPair, Perm.one_apply, orientation_twoCircleClasp]
    cases o₁ <;> cases o₂ <;> cases b <;> fin_cases k <;> decide
  have hf := congrArg (PDCode.faceCast (toPDCode_twoCircleClasp o₁ o₂ b).symm)
    ((PDCode.face_twoCircleClasp_one b ((twoCircleClasp o₁ o₂ b).cornerSlot 1 k)).trans
      (PDCode.twoCircleClaspFaceEquiv_apply b _))
  simpa [cornerFace_def, hslot_rel, toPDCode_twoCircleClasp] using hf.symm

/-- Explicit face bijection `D.toPDCode.Face ⊕ Fin 4 ≃ (D.adjoinTwoCircleClasp o₁ o₂ b).Face`. -/
noncomputable def adjoinTwoCircleClaspFaceEquiv (D : OrientedPDCode n) (o₁ o₂ b : Bool) :
    D.toPDCode.Face ⊕ Fin 4 ≃ (D.adjoinTwoCircleClasp o₁ o₂ b).toPDCode.Face :=
  (D.toPDCode.adjoinTwoCircleClaspFaceEquiv b).trans
    (PDCode.faceCast (D.toPDCode_adjoinTwoCircleClasp o₁ o₂ b).symm)

@[simp] theorem adjoinTwoCircleClaspFaceEquiv_inl_face (D : OrientedPDCode n) (o₁ o₂ b : Bool)
    (x : Fin (4 * n)) :
    D.adjoinTwoCircleClaspFaceEquiv o₁ o₂ b (.inl (D.toPDCode.face x)) =
      (D.adjoinTwoCircleClasp o₁ o₂ b).toPDCode.face
        (PDCode.disjointUnionHalfEdgeEquiv n 2 (.inl x)) := by
  simp [adjoinTwoCircleClaspFaceEquiv]

/-- Oriented corner-face transport under `adjoinTwoCircleClasp`. -/
theorem cornerFace_adjoinTwoCircleClasp (D : OrientedPDCode n) (o₁ o₂ b : Bool) :
    (∀ (i : Fin n) (k : Fin 4),
      (D.adjoinTwoCircleClasp o₁ o₂ b).cornerFace (Fin.castAdd 2 i) k =
        D.adjoinTwoCircleClaspFaceEquiv o₁ o₂ b (.inl (D.cornerFace i k))) ∧
    (∀ k : Fin 4,
      (D.adjoinTwoCircleClasp o₁ o₂ b).cornerFace (Fin.natAdd n 0) k =
        (D.adjoinTwoCircleClasp o₁ o₂ b).cornerFace (Fin.natAdd n 1) k) := by
  constructor
  · intro i k
    have hcr (s : Fin 4) : (D.adjoinTwoCircleClasp o₁ o₂ b).crossing (Fin.castAdd 2 i) s =
        PDCode.disjointUnionHalfEdgeEquiv n 2 (.inl (D.crossing i s)) := by
      rw [toPDCode_adjoinTwoCircleClasp, PDCode.adjoinTwoCircleClasp_def,
        PDCode.crossing_disjointUnion_castAdd]
    have hori (s : Fin 4) :
        (D.adjoinTwoCircleClasp o₁ o₂ b).orientation
            ((D.adjoinTwoCircleClasp o₁ o₂ b).crossing (Fin.castAdd 2 i) s) =
          D.orientation (D.crossing i s) := by
      rw [hcr s, adjoinTwoCircleClasp_def, orientation_disjointUnion_inl]
    have hslot : (D.adjoinTwoCircleClasp o₁ o₂ b).cornerSlot (Fin.castAdd 2 i) k =
        D.cornerSlot i k := by
      rw [cornerSlot_def, cornerSlot_def, overOutgoingSlot_def, overOutgoingSlot_def, hori 1,
        hori 0]
      simp [adjoinTwoCircleClasp_def, crossingSign_disjointUnion_castAdd,
        PDCode.disjointUnion_overPair_castAdd, toPDCode_disjointUnion]
    rw [cornerFace_def, cornerFace_def, hslot, adjoinTwoCircleClaspFaceEquiv_inl_face, hcr]
  · intro k
    have hcr (j : Fin 2) (s : Fin 4) :
        (D.adjoinTwoCircleClasp o₁ o₂ b).crossing (Fin.natAdd n j) s =
          PDCode.disjointUnionHalfEdgeEquiv n 2 (.inr ((twoCircleClasp o₁ o₂ b).crossing j s)) := by
      rw [toPDCode_adjoinTwoCircleClasp, PDCode.adjoinTwoCircleClasp_def,
        PDCode.crossing_disjointUnion_natAdd, toPDCode_twoCircleClasp]
    have hori (j : Fin 2) (s : Fin 4) :
        (D.adjoinTwoCircleClasp o₁ o₂ b).orientation
            ((D.adjoinTwoCircleClasp o₁ o₂ b).crossing (Fin.natAdd n j) s) =
          (twoCircleClasp o₁ o₂ b).orientation ((twoCircleClasp o₁ o₂ b).crossing j s) := by
      rw [hcr j s, adjoinTwoCircleClasp_def, orientation_disjointUnion_inr]
    have hslot (j : Fin 2) :
        (D.adjoinTwoCircleClasp o₁ o₂ b).cornerSlot (Fin.natAdd n j) k =
          (twoCircleClasp o₁ o₂ b).cornerSlot j k := by
      rw [cornerSlot_def, cornerSlot_def, overOutgoingSlot_def, overOutgoingSlot_def, hori j 1,
        hori j 0]
      simp [adjoinTwoCircleClasp_def, crossingSign_disjointUnion_natAdd,
        PDCode.disjointUnion_overPair_natAdd, toPDCode_disjointUnion]
    have hEq := cornerFace_twoCircleClasp_eq o₁ o₂ b k
    rw [cornerFace_def, cornerFace_def, PDCode.face_eq_face_iff] at hEq
    rw [cornerFace_def, cornerFace_def, hslot 0, hslot 1, hcr 0, hcr 1, PDCode.face_eq_face_iff,
      toPDCode_adjoinTwoCircleClasp, PDCode.adjoinTwoCircleClasp_def, PDCode.facePerm_disjointUnion,
      sameCycle_permCongr, Perm.sameCycle_sumCongr_inr]
    simpa [toPDCode_twoCircleClasp] using hEq

end OrientedPDCode

end TauCeti
