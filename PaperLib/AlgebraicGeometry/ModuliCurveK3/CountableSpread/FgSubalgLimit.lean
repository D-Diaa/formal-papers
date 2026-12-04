/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Basic.Complex.Basic

import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Cofiltered Limit Descent over Finitely Generated Subalgebras

Represents `Spec ℂ` as the cofiltered limit of `Spec C` over finitely generated `K₀`-subalgebras
`C ⊆ ℂ` and spreads out any `ℂ`-isomorphism between proper `K₀`-schemes to a finitely generated
subalgebra `C`.

## Main declarations

* `AlgebraicGeometry.exists_fgSubalg_iso_of_complex_iso`: spreads a `ℂ`-isomorphism between base
  changes of proper `K₀`-schemes to a finitely generated `K₀`-subalgebra `C ⊆ ℂ`.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

namespace AlgebraicGeometry

section FgSubalgLimit

private abbrev FgSubalg (K₀ : Type 0) [Field K₀] [Algebra K₀ ℂ] :=
  {C : Subalgebra K₀ ℂ // Algebra.FiniteType K₀ C}

private lemma fgSubalg_sup (K₀ : Type 0) [Field K₀] [Algebra K₀ ℂ]
    (C₁ C₂ : FgSubalg K₀) :
    Algebra.FiniteType K₀ (C₁.1 ⊔ C₂.1 : Subalgebra K₀ ℂ) := by
  obtain ⟨s₁, hs₁⟩ := C₁.2.out
  obtain ⟨s₂, hs₂⟩ := C₂.2.out
  let t : Finset (C₁.1 ⊔ C₂.1 : Subalgebra K₀ ℂ) :=
    s₁.image (fun x ↦ ⟨x.1, Algebra.mem_sup_left x.2⟩) ∪
    s₂.image (fun y ↦ ⟨y.1, Algebra.mem_sup_right y.2⟩)
  refine ⟨⟨t, eq_top_iff.mpr fun z _ ↦ ?_⟩⟩
  have hsub : (C₁.1 ⊔ C₂.1 : Subalgebra K₀ ℂ) ≤
      (Algebra.adjoin K₀ (t : Set (C₁.1 ⊔ C₂.1 : Subalgebra K₀ ℂ))).map
        (C₁.1 ⊔ C₂.1 : Subalgebra K₀ ℂ).val := by
    refine sup_le ?_ ?_
    · intro x hx
      have hx' : (⟨x, hx⟩ : C₁.1) ∈ Algebra.adjoin K₀ (s₁ : Set C₁.1) := by
        rw [hs₁]; trivial
      have hle : Algebra.adjoin K₀ (s₁ : Set C₁.1) ≤
          ((Algebra.adjoin K₀ (t : Set (C₁.1 ⊔ C₂.1 : Subalgebra K₀ ℂ))).map
            (C₁.1 ⊔ C₂.1 : Subalgebra K₀ ℂ).val).comap C₁.1.val :=
        Algebra.adjoin_le fun a ha ↦
          ⟨⟨a.1, Algebra.mem_sup_left a.2⟩,
            Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ ha))), rfl⟩
      exact hle hx'
    · intro y hy
      have hy' : (⟨y, hy⟩ : C₂.1) ∈ Algebra.adjoin K₀ (s₂ : Set C₂.1) := by
        rw [hs₂]; trivial
      have hle : Algebra.adjoin K₀ (s₂ : Set C₂.1) ≤
          ((Algebra.adjoin K₀ (t : Set (C₁.1 ⊔ C₂.1 : Subalgebra K₀ ℂ))).map
            (C₁.1 ⊔ C₂.1 : Subalgebra K₀ ℂ).val).comap C₂.1.val :=
        Algebra.adjoin_le fun a ha ↦
          ⟨⟨a.1, Algebra.mem_sup_right a.2⟩,
            Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ ha))), rfl⟩
      exact hle hy'
  obtain ⟨w, hw, hwz⟩ := hsub z.2
  have hweq : w = z := Subtype.ext hwz
  exact hweq ▸ hw

private noncomputable def isColimit_fgSubalg (K₀ : Type 0) [Field K₀] [Algebra K₀ ℂ] :
    let F : FgSubalg K₀ ⥤ CommRingCat.{0} :=
      { obj := fun C ↦ CommRingCat.of C.1
        map := fun f ↦ CommRingCat.ofHom (Subalgebra.inclusion f.le).toRingHom }
    let cc : Cocone F :=
      { pt := CommRingCat.of ℂ
        ι := { app := fun C ↦ CommRingCat.ofHom C.1.val.toRingHom } }
    IsColimit cc := by
  intro F cc
  have hfg_single (z : ℂ) : Algebra.FiniteType K₀ (Algebra.adjoin K₀ ({z} : Set ℂ)) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton z)
  refine IsColimit.mk (fun s ↦ ?_) (fun s C ↦ ?_) (fun s m hm ↦ ?_)
  · have hcompat :
        ∀ (C₁ C₂ : FgSubalg K₀) (z : ℂ) (h₁ : z ∈ C₁.1) (h₂ : z ∈ C₂.1),
        (s.ι.app C₁).hom ⟨z, h₁⟩ = (s.ι.app C₂).hom ⟨z, h₂⟩ := by
      intro C₁ C₂ z h₁ h₂
      let C₃ : FgSubalg K₀ := ⟨C₁.1 ⊔ C₂.1, fgSubalg_sup K₀ C₁ C₂⟩
      have h13 : C₁ ≤ C₃ := show C₁.1 ≤ C₁.1 ⊔ C₂.1 from le_sup_left
      have h23 : C₂ ≤ C₃ := show C₂.1 ≤ C₁.1 ⊔ C₂.1 from le_sup_right
      have hw₁ :=
        congrArg (fun f : F.obj C₁ ⟶ s.pt ↦ f.hom ⟨z, h₁⟩) (s.w (homOfLE h13))
      have hw₂ :=
        congrArg (fun f : F.obj C₂ ⟶ s.pt ↦ f.hom ⟨z, h₂⟩) (s.w (homOfLE h23))
      exact hw₁.symm.trans hw₂
    let f : ℂ →+* s.pt :=
      { toFun := fun z ↦
          (s.ι.app ⟨Algebra.adjoin K₀ {z}, hfg_single z⟩).hom
            ⟨z, Algebra.subset_adjoin (Set.mem_singleton z)⟩
        map_one' := by
          have h := hcompat ⟨Algebra.adjoin K₀ {1}, hfg_single 1⟩
            ⟨⊥, inferInstance⟩ 1 (Algebra.subset_adjoin rfl) (Subalgebra.one_mem _)
          exact h.trans (map_one (s.ι.app ⟨⊥, inferInstance⟩).hom)
        map_zero' := by
          have h := hcompat ⟨Algebra.adjoin K₀ {0}, hfg_single 0⟩
            ⟨⊥, inferInstance⟩ 0 (Algebra.subset_adjoin rfl) (Subalgebra.zero_mem _)
          exact h.trans (map_zero (s.ι.app ⟨⊥, inferInstance⟩).hom)
        map_add' := fun x y ↦ by
          let Cx : FgSubalg K₀ := ⟨Algebra.adjoin K₀ {x}, hfg_single x⟩
          let Cy : FgSubalg K₀ := ⟨Algebra.adjoin K₀ {y}, hfg_single y⟩
          let Cxy : FgSubalg K₀ := ⟨Cx.1 ⊔ Cy.1, fgSubalg_sup K₀ Cx Cy⟩
          have hx : x ∈ Cxy.1 := Algebra.mem_sup_left (Algebra.subset_adjoin rfl)
          have hy : y ∈ Cxy.1 := Algebra.mem_sup_right (Algebra.subset_adjoin rfl)
          rw [hcompat ⟨Algebra.adjoin K₀ {x + y}, hfg_single (x + y)⟩ Cxy (x + y) _
              (add_mem hx hy),
            hcompat Cx Cxy x _ hx, hcompat Cy Cxy y _ hy]
          exact map_add (s.ι.app Cxy).hom ⟨x, hx⟩ ⟨y, hy⟩
        map_mul' := fun x y ↦ by
          let Cx : FgSubalg K₀ := ⟨Algebra.adjoin K₀ {x}, hfg_single x⟩
          let Cy : FgSubalg K₀ := ⟨Algebra.adjoin K₀ {y}, hfg_single y⟩
          let Cxy : FgSubalg K₀ := ⟨Cx.1 ⊔ Cy.1, fgSubalg_sup K₀ Cx Cy⟩
          have hx : x ∈ Cxy.1 := Algebra.mem_sup_left (Algebra.subset_adjoin rfl)
          have hy : y ∈ Cxy.1 := Algebra.mem_sup_right (Algebra.subset_adjoin rfl)
          rw [hcompat ⟨Algebra.adjoin K₀ {x * y}, hfg_single (x * y)⟩ Cxy (x * y) _
              (mul_mem hx hy),
            hcompat Cx Cxy x _ hx, hcompat Cy Cxy y _ hy]
          exact map_mul (s.ι.app Cxy).hom ⟨x, hx⟩ ⟨y, hy⟩ }
    exact CommRingCat.ofHom f
  · ext ⟨z, hz⟩
    let Cz : FgSubalg K₀ := ⟨Algebra.adjoin K₀ {z}, hfg_single z⟩
    let Csup : FgSubalg K₀ := ⟨C.1 ⊔ Cz.1, fgSubalg_sup K₀ C Cz⟩
    have h1 : C ≤ Csup := show C.1 ≤ C.1 ⊔ Cz.1 from le_sup_left
    have h2 : Cz ≤ Csup := show Cz.1 ≤ C.1 ⊔ Cz.1 from le_sup_right
    have hw₁ := congrArg (fun g : F.obj C ⟶ s.pt ↦ g.hom ⟨z, hz⟩) (s.w (homOfLE h1))
    have hw₂ := congrArg (fun g : F.obj Cz ⟶ s.pt ↦ g.hom ⟨z, Algebra.subset_adjoin rfl⟩)
      (s.w (homOfLE h2))
    exact hw₂.symm.trans hw₁
  · ext z
    let Cz : FgSubalg K₀ := ⟨Algebra.adjoin K₀ {z}, hfg_single z⟩
    have h :=
      congrArg (fun g : F.obj Cz ⟶ s.pt ↦ g.hom ⟨z, Algebra.subset_adjoin rfl⟩) (hm Cz)
    exact h

private lemma isCofiltered_fgSubalg_op (K₀ : Type 0) [Field K₀] [Algebra K₀ ℂ] :
    IsCofiltered (FgSubalg K₀)ᵒᵖ := by
  refine { cone_objs := fun C₁ C₂ ↦ ?_, cone_maps := fun _ _ f g ↦ ?_, nonempty := ?_ }
  · let C₃ : FgSubalg K₀ :=
      ⟨C₁.unop.1 ⊔ C₂.unop.1, fgSubalg_sup K₀ C₁.unop C₂.unop⟩
    have h13 : C₁.unop ≤ C₃ := show C₁.unop.1 ≤ C₁.unop.1 ⊔ C₂.unop.1 from le_sup_left
    have h23 : C₂.unop ≤ C₃ := show C₂.unop.1 ≤ C₁.unop.1 ⊔ C₂.unop.1 from le_sup_right
    exact ⟨Opposite.op C₃, (homOfLE h13).op, (homOfLE h23).op, trivial⟩
  · exact ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
  · exact ⟨Opposite.op ⟨⊥, inferInstance⟩⟩

private noncomputable abbrev fgSubalgRingFunctor (K₀ : Type 0) [Field K₀] [Algebra K₀ ℂ] :
    FgSubalg K₀ ⥤ CommRingCat.{0} where
  obj C := CommRingCat.of C.1
  map f := CommRingCat.ofHom (Subalgebra.inclusion f.le).toRingHom

private noncomputable abbrev fgSubalgSpecCone (K₀ : Type 0) [Field K₀] [Algebra K₀ ℂ] :
    Cone ((fgSubalgRingFunctor K₀).op ⋙ Scheme.Spec) :=
  Scheme.Spec.mapCone
    { pt := Opposite.op (CommRingCat.of ℂ)
      π :=
        { app := fun C ↦ (CommRingCat.ofHom C.unop.1.val.toRingHom).op
          naturality := fun _ _ _ ↦ rfl } }

private noncomputable def isLimit_fgSubalgSpecCone (K₀ : Type 0) [Field K₀] [Algebra K₀ ℂ] :
    IsLimit (fgSubalgSpecCone K₀) := by
  let Fring := fgSubalgRingFunctor K₀
  let ccRing : Cocone Fring :=
    { pt := CommRingCat.of ℂ
      ι := { app := fun C ↦ CommRingCat.ofHom C.1.val.toRingHom } }
  have hccRing : IsColimit ccRing := isColimit_fgSubalg K₀
  let unopCone : Cone Fring.op → Cocone Fring := fun s ↦
    { pt := s.pt.unop
      ι :=
        { app := fun C ↦ (s.π.app (Opposite.op C)).unop
          naturality := fun _ _ g ↦ Quiver.Hom.op_inj (by
            have h := s.π.naturality g.op
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
              Functor.op_map] at h
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
              op_comp, Quiver.Hom.op_unop]
            exact h.symm) } }
  have hcRingOp : IsLimit
      ({ pt := Opposite.op (CommRingCat.of ℂ)
         π :=
           { app := fun C ↦ (CommRingCat.ofHom C.unop.1.val.toRingHom).op
             naturality := fun _ _ _ ↦ rfl } } : Cone Fring.op) :=
    IsLimit.mk
      (fun s ↦ (hccRing.desc (unopCone s)).op)
      (fun s C ↦ Quiver.Hom.unop_inj (hccRing.fac (unopCone s) C.unop))
      (fun s m hm ↦ Quiver.Hom.unop_inj (by
        rw [Quiver.Hom.unop_op]
        refine hccRing.uniq (unopCone s) m.unop fun C ↦ Quiver.Hom.op_inj ?_
        rw [op_comp, Quiver.Hom.op_unop]
        exact hm (Opposite.op C)))
  exact isLimitOfPreserves Scheme.Spec hcRingOp

private noncomputable abbrev fgSubalgDiag (K₀ : Type 0) [Field K₀] [Algebra K₀ ℂ]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of K₀)) : (FgSubalg K₀)ᵒᵖ ⥤ Scheme.{0} where
  obj C := Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap K₀ C.unop.1)))
  map {C₂ C₁} g :=
    Limits.pullback.map _ _ _ _ (𝟙 X)
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion g.unop.le).toRingHom)) (𝟙 _)
      (by simp)
      (by rw [Category.comp_id, ← Spec.map_comp]; congr 1)
  map_id C := by
    apply Limits.pullback.hom_ext
    · simp
    · simp only [Limits.pullback.lift_snd, Category.id_comp]
      have : Subalgebra.inclusion (le_refl C.unop.1) = AlgHom.id K₀ C.unop.1 := rfl
      rw [this]; simp
  map_comp {C₃ C₂ C₁} g h := by
    apply Limits.pullback.hom_ext
    · simp
    · simp only [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc,
        ← Spec.map_comp]
      congr 2

private noncomputable abbrev fgSubalgCone (K₀ : Type 0) [Field K₀] [Algebra K₀ ℂ]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of K₀)) : Cone (fgSubalgDiag K₀ f) where
  pt := Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap K₀ ℂ)))
  π :=
    { app := fun C ↦
        Limits.pullback.map _ _ _ _ (𝟙 X)
          (Spec.map (CommRingCat.ofHom C.unop.1.val.toRingHom)) (𝟙 _)
          (by simp) (by rw [Category.comp_id, ← Spec.map_comp]; congr 1)
      naturality := fun C₂ C₁ g ↦ by
        apply Limits.pullback.hom_ext
        · simp [fgSubalgDiag]
        · simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
            Category.assoc, fgSubalgDiag, Limits.pullback.lift_snd,
            Limits.pullback.lift_snd_assoc, ← Spec.map_comp]
          congr 2 }

private noncomputable def isLimit_fgSubalgCone (K₀ : Type 0) [Field K₀] [Algebra K₀ ℂ]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of K₀)) : IsLimit (fgSubalgCone K₀ f) := by
  have hcSpec : IsLimit (fgSubalgSpecCone K₀) := isLimit_fgSubalgSpecCone K₀
  let C₀ : (FgSubalg K₀)ᵒᵖ := Opposite.op ⟨⊥, inferInstance⟩
  let mkSpecCone : Cone (fgSubalgDiag K₀ f) →
      Cone ((fgSubalgRingFunctor K₀).op ⋙ Scheme.Spec) := fun s ↦
    { pt := s.pt
      π :=
        { app := fun C ↦ s.π.app C ≫ Limits.pullback.snd f
            (Spec.map (CommRingCat.ofHom (algebraMap K₀ C.unop.1)))
          naturality := fun C₂ C₁ g ↦ by
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
            have hw := s.w g
            rw [← hw, Category.assoc]
            have hsnd : (fgSubalgDiag K₀ f).map g ≫ Limits.pullback.snd f
                  (Spec.map (CommRingCat.ofHom (algebraMap K₀ C₁.unop.1))) =
                Limits.pullback.snd f
                  (Spec.map (CommRingCat.ofHom (algebraMap K₀ C₂.unop.1))) ≫
                  ((fgSubalgRingFunctor K₀).op ⋙ Scheme.Spec).map g :=
              Limits.pullback.lift_snd _ _ _
            rw [hsnd, ← Category.assoc] } }
  refine IsLimit.mk (fun s ↦ ?_) (fun s C ↦ ?_) (fun s m hm ↦ ?_)
  · let toSpec : s.pt ⟶ Spec (.of ℂ) := hcSpec.lift (mkSpecCone s)
    have hcomm : (s.π.app C₀ ≫ Limits.pullback.fst _ _) ≫ f =
        toSpec ≫ Spec.map (CommRingCat.ofHom (algebraMap K₀ ℂ)) := by
      have hC₀ : toSpec ≫ (fgSubalgSpecCone K₀).π.app C₀ =
          s.π.app C₀ ≫ Limits.pullback.snd _ _ := hcSpec.fac (mkSpecCone s) C₀
      calc (s.π.app C₀ ≫ Limits.pullback.fst _ _) ≫ f
          = s.π.app C₀ ≫ Limits.pullback.snd _ _ ≫
              Spec.map (CommRingCat.ofHom (algebraMap K₀ C₀.unop.1)) := by
            rw [Category.assoc, Limits.pullback.condition]
        _ = (toSpec ≫ (fgSubalgSpecCone K₀).π.app C₀) ≫
              Spec.map (CommRingCat.ofHom (algebraMap K₀ C₀.unop.1)) := by
            rw [← Category.assoc, ← hC₀]
        _ = toSpec ≫ Spec.map (CommRingCat.ofHom (algebraMap K₀ ℂ)) := by
            rw [Category.assoc]
            change toSpec ≫ Spec.map (CommRingCat.ofHom C₀.unop.1.val.toRingHom) ≫
              Spec.map (CommRingCat.ofHom (algebraMap K₀ C₀.unop.1)) = _
            rw [← Spec.map_comp]
            congr 2
    exact Limits.pullback.lift (s.π.app C₀ ≫ Limits.pullback.fst _ _) toSpec hcomm
  · apply Limits.pullback.hom_ext
    · dsimp only [fgSubalgCone]
      rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc,
        Limits.pullback.lift_fst, Category.comp_id]
      have hle : C₀.unop ≤ C.unop := show (⊥ : Subalgebra K₀ ℂ) ≤ C.unop.1 from bot_le
      have hw := s.w (homOfLE hle).op
      rw [← hw, Category.assoc]
      have hfst : (fgSubalgDiag K₀ f).map (homOfLE hle).op ≫ Limits.pullback.fst _ _ =
          Limits.pullback.fst _ _ := by
        dsimp only [fgSubalgDiag]
        rw [Limits.pullback.lift_fst, Category.comp_id]
      rw [hfst]
    · rw [Category.assoc]
      have hsnd : (fgSubalgCone K₀ f).π.app C ≫ Limits.pullback.snd _ _ =
          Limits.pullback.snd _ _ ≫ (fgSubalgSpecCone K₀).π.app C :=
        Limits.pullback.lift_snd _ _ _
      rw [hsnd, Limits.pullback.lift_snd_assoc]
      exact hcSpec.fac (mkSpecCone s) C
  · apply Limits.pullback.hom_ext
    · have h0 := hm C₀
      rw [Limits.pullback.lift_fst, ← h0, Category.assoc]
      dsimp only [fgSubalgCone]
      rw [Limits.pullback.lift_fst, Category.comp_id]
    · rw [Limits.pullback.lift_snd]
      apply hcSpec.hom_ext
      intro C
      rw [hcSpec.fac]
      have hC := hm C
      dsimp only [mkSpecCone]
      rw [← hC, Category.assoc, Category.assoc]
      have hsnd : (fgSubalgCone K₀ f).π.app C ≫ Limits.pullback.snd _ _ =
          Limits.pullback.snd _ _ ≫ (fgSubalgSpecCone K₀).π.app C :=
        Limits.pullback.lift_snd _ _ _
      rw [hsnd]

/-- **Spreading out an isomorphism along a cofiltered limit of finitely generated subalgebras**:
given a field `K₀` with an algebra structure `Algebra K₀ ℂ`, proper `K₀`-schemes
`f₁ : X₁ ⟶ Spec (.of K₀)` and `f₂ : X₂ ⟶ Spec (.of K₀)`, and an isomorphism `eℂ` between their
base changes to `Spec (.of ℂ)` commuting with the projections to `Spec (.of ℂ)` (`heℂ`), there
exist a finitely generated `K₀`-subalgebra `C ⊆ ℂ` and an isomorphism `eC` between the base
changes of `X₁` and `X₂` to `Spec (.of C)` commuting with the projections to `Spec (.of C)`. -/
theorem exists_fgSubalg_iso_of_complex_iso (K₀ : Type 0) [Field K₀] [Algebra K₀ ℂ]
    {X₁ X₂ : Scheme.{0}} (f₁ : X₁ ⟶ Spec (.of K₀)) (f₂ : X₂ ⟶ Spec (.of K₀))
    [IsProper f₁] [IsProper f₂]
    (eℂ : Limits.pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap K₀ ℂ))) ≅
      Limits.pullback f₂ (Spec.map (CommRingCat.ofHom (algebraMap K₀ ℂ))))
    (heℂ : eℂ.hom ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _) :
    ∃ (C : {C : Subalgebra K₀ ℂ // Algebra.FiniteType K₀ C})
      (eC : Limits.pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap K₀ C.1))) ≅
        Limits.pullback f₂ (Spec.map (CommRingCat.ofHom (algebraMap K₀ C.1)))),
      eC.hom ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ := by
  let _ : IsCofiltered (FgSubalg K₀)ᵒᵖ := isCofiltered_fgSubalg_op K₀
  have _ : LocallyOfFinitePresentation f₁ :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := f₁)).mpr inferInstance
  have _ : LocallyOfFinitePresentation f₂ :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := f₂)).mpr inferInstance
  let mkDiag := @fgSubalgDiag K₀ _ _
  let mkCone := @fgSubalgCone K₀ _ _
  have hAff : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (.of K₀)) {C₂ C₁ : (FgSubalg K₀)ᵒᵖ}
      (g : C₂ ⟶ C₁), IsAffineHom ((mkDiag f).map g) := by
    intro X f C₂ C₁ g
    have hpb : IsPullback ((mkDiag f).map g) (Limits.pullback.snd _ _) (Limits.pullback.snd _ _)
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion g.unop.le).toRingHom)) := by
      refine IsPullback.of_right ?_ (by simp [mkDiag, fgSubalgDiag])
        (IsPullback.of_hasPullback _ _)
      have hcomm : Spec.map (CommRingCat.ofHom (Subalgebra.inclusion g.unop.le).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K₀ C₁.unop.1)) =
          Spec.map (CommRingCat.ofHom (algebraMap K₀ C₂.unop.1)) := by
        rw [← Spec.map_comp]; congr 1
      have heq : (mkDiag f).map g ≫ Limits.pullback.fst _ _ = Limits.pullback.fst _ _ := by
        simp [mkDiag, fgSubalgDiag]
      simpa only [heq, hcomm] using IsPullback.of_hasPullback f
        (Spec.map (CommRingCat.ofHom (algebraMap K₀ C₂.unop.1)))
    exact MorphismProperty.of_isPullback hpb.flip (inferInstanceAs (IsAffineHom (Spec.map _)))
  have hComp : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (.of K₀)) [IsProper f]
      (C : (FgSubalg K₀)ᵒᵖ), CompactSpace ((mkDiag f).obj C) := by
    intro X f _ C
    exact QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap K₀ C.unop.1))))
  have hQS : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (.of K₀)) [IsProper f]
      (C : (FgSubalg K₀)ᵒᵖ), QuasiSeparatedSpace ((mkDiag f).obj C) := by
    intro X f _ C
    exact quasiSeparatedSpace_of_quasiSeparated (Limits.pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap K₀ C.unop.1))))
  let D₁ := mkDiag f₁
  let D₂ := mkDiag f₂
  let c₁ := mkCone f₁
  let c₂ := mkCone f₂
  have hc₁ : IsLimit c₁ := isLimit_fgSubalgCone K₀ f₁
  have hc₂ : IsLimit c₂ := isLimit_fgSubalgCone K₀ f₂
  have _ : ∀ {C₂ C₁} (g : C₂ ⟶ C₁), IsAffineHom (D₁.map g) := fun g ↦ hAff f₁ g
  have _ : ∀ {C₂ C₁} (g : C₂ ⟶ C₁), IsAffineHom (D₂.map g) := fun g ↦ hAff f₂ g
  have _ : ∀ C, CompactSpace (D₁.obj C) := fun C ↦ hComp f₁ C
  have _ : ∀ C, CompactSpace (D₂.obj C) := fun C ↦ hComp f₂ C
  have _ : ∀ C, QuasiSeparatedSpace (D₁.obj C) := fun C ↦ hQS f₁ C
  have _ : ∀ C, QuasiSeparatedSpace (D₂.obj C) := fun C ↦ hQS f₂ C
  let t₁ : D₁ ⟶ (Functor.const _).obj (Spec (.of K₀)) :=
    { app := fun C ↦ Limits.pullback.snd _ _ ≫
        Spec.map (CommRingCat.ofHom (algebraMap K₀ C.unop.1))
      naturality := fun C₂ C₁ g ↦ by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id, D₁, mkDiag,
          fgSubalgDiag, Limits.pullback.lift_snd_assoc, Category.assoc, ← Spec.map_comp]
        congr 2 }
  let t₂ : D₂ ⟶ (Functor.const _).obj (Spec (.of K₀)) :=
    { app := fun C ↦ Limits.pullback.snd _ _ ≫
        Spec.map (CommRingCat.ofHom (algebraMap K₀ C.unop.1))
      naturality := fun C₂ C₁ g ↦ by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id, D₂, mkDiag,
          fgSubalgDiag, Limits.pullback.lift_snd_assoc, Category.assoc, ← Spec.map_comp]
        congr 2 }
  -- Spread `eℂ.hom` to some `C₁`.
  have ha₁ : c₁.π ≫ t₁ = (Functor.const _).map
      ((eℂ.hom ≫ Limits.pullback.fst _ _) ≫ f₂) := by
    ext C
    simp only [NatTrans.comp_app, Functor.const_map_app, c₁, mkCone, fgSubalgCone, t₁,
      Limits.pullback.lift_snd_assoc, Category.assoc, Limits.pullback.condition, ← Spec.map_comp]
    rw [← Category.assoc eℂ.hom, heℂ]
    congr 2
  obtain ⟨C₁, u₁', hu₁'_lim, hu₁'_base⟩ :=
    Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation D₁ t₁ f₂ c₁ hc₁
      (eℂ.hom ≫ Limits.pullback.fst _ _) ha₁
  let u₁ : D₁.obj C₁ ⟶ D₂.obj C₁ :=
    Limits.pullback.lift u₁' (Limits.pullback.snd _ _) hu₁'_base
  have hu₁_lim : c₁.π.app C₁ ≫ u₁ = eℂ.hom ≫ c₂.π.app C₁ := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, hu₁'_lim]
      simp [c₂, mkCone]
    · rw [Category.assoc, Limits.pullback.lift_snd]
      simp only [c₁, c₂, mkCone, fgSubalgCone, Limits.pullback.lift_snd, Category.assoc]
      rw [← Category.assoc eℂ.hom, heℂ]
  -- Spread `eℂ.inv` to some `C₂`.
  have heℂ_inv : eℂ.inv ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ := by
    rw [Iso.inv_comp_eq, heℂ]
  have ha₂ : c₂.π ≫ t₂ = (Functor.const _).map
      ((eℂ.inv ≫ Limits.pullback.fst _ _) ≫ f₁) := by
    ext C
    simp only [NatTrans.comp_app, Functor.const_map_app, c₂, mkCone, fgSubalgCone, t₂,
      Limits.pullback.lift_snd_assoc, Category.assoc, Limits.pullback.condition, ← Spec.map_comp]
    rw [← Category.assoc eℂ.inv, heℂ_inv]
    congr 2
  obtain ⟨C₂, v₂', hv₂'_lim, hv₂'_base⟩ :=
    Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation D₂ t₂ f₁ c₂ hc₂
      (eℂ.inv ≫ Limits.pullback.fst _ _) ha₂
  let v₂ : D₂.obj C₂ ⟶ D₁.obj C₂ :=
    Limits.pullback.lift v₂' (Limits.pullback.snd _ _) hv₂'_base
  have hv₂_lim : c₂.π.app C₂ ≫ v₂ = eℂ.inv ≫ c₁.π.app C₂ := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, hv₂'_lim]
      simp [c₁, mkCone]
    · rw [Category.assoc, Limits.pullback.lift_snd]
      simp only [c₁, c₂, mkCone, fgSubalgCone, Limits.pullback.lift_snd, Category.assoc]
      rw [← Category.assoc eℂ.inv, heℂ_inv]
  -- Pull both `u₁` and `v₂` back to a common upper bound `C₃`.
  let C₃ : (FgSubalg K₀)ᵒᵖ := Opposite.op
    ⟨C₁.unop.1 ⊔ C₂.unop.1, fgSubalg_sup K₀ C₁.unop C₂.unop⟩
  let g₃₁ : C₃ ⟶ C₁ := (homOfLE (show C₁.unop.1 ≤ C₁.unop.1 ⊔ C₂.unop.1 from le_sup_left)).op
  let g₃₂ : C₃ ⟶ C₂ := (homOfLE (show C₂.unop.1 ≤ C₁.unop.1 ⊔ C₂.unop.1 from le_sup_right)).op
  let u₃ : D₁.obj C₃ ⟶ D₂.obj C₃ :=
    Limits.pullback.lift (D₁.map g₃₁ ≫ u₁ ≫ Limits.pullback.fst _ _)
      (Limits.pullback.snd _ _)
      (by
        rw [Category.assoc, Category.assoc, Limits.pullback.condition, ← Category.assoc u₁,
          Limits.pullback.lift_snd]
        exact t₁.naturality g₃₁)
  let v₃ : D₂.obj C₃ ⟶ D₁.obj C₃ :=
    Limits.pullback.lift (D₂.map g₃₂ ≫ v₂ ≫ Limits.pullback.fst _ _)
      (Limits.pullback.snd _ _)
      (by
        rw [Category.assoc, Category.assoc, Limits.pullback.condition, ← Category.assoc v₂,
          Limits.pullback.lift_snd]
        exact t₂.naturality g₃₂)
  have hu₃_lim : c₁.π.app C₃ ≫ u₃ = eℂ.hom ≫ c₂.π.app C₃ := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc, c₁.w g₃₁,
        ← Category.assoc, hu₁_lim, Category.assoc, Category.assoc]
      simp [c₂, mkCone]
    · rw [Category.assoc, Limits.pullback.lift_snd]
      simp only [c₁, c₂, mkCone, fgSubalgCone, Limits.pullback.lift_snd, Category.assoc]
      rw [← Category.assoc eℂ.hom, heℂ]
  have hv₃_lim : c₂.π.app C₃ ≫ v₃ = eℂ.inv ≫ c₁.π.app C₃ := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc, c₂.w g₃₂,
        ← Category.assoc, hv₂_lim, Category.assoc, Category.assoc]
      simp [c₁, mkCone]
    · rw [Category.assoc, Limits.pullback.lift_snd]
      simp only [c₁, c₂, mkCone, fgSubalgCone, Limits.pullback.lift_snd, Category.assoc]
      rw [← Category.assoc eℂ.inv, heℂ_inv]
  -- Spread `u₃ ≫ v₃ = 𝟙` and `v₃ ≫ u₃ = 𝟙` to `C₄` and `C₅`.
  obtain ⟨C₄, g₄₃, hg₄₃⟩ :=
    Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType D₁ t₁ f₁ c₁ hc₁
      ((u₃ ≫ v₃) ≫ Limits.pullback.fst _ _) (Limits.pullback.fst _ _)
      (by
        rw [Category.assoc, Limits.pullback.condition]
        simp only [t₁, u₃, v₃, Category.assoc, Limits.pullback.lift_snd_assoc])
      (Limits.pullback.condition.symm)
      (by
        rw [← Category.assoc, ← Category.assoc, hu₃_lim, Category.assoc eℂ.hom, hv₃_lim,
          Iso.hom_inv_id_assoc])
  obtain ⟨C₅, g₅₃, hg₅₃⟩ :=
    Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType D₂ t₂ f₂ c₂ hc₂
      ((v₃ ≫ u₃) ≫ Limits.pullback.fst _ _) (Limits.pullback.fst _ _)
      (by
        rw [Category.assoc, Limits.pullback.condition]
        simp only [t₂, u₃, v₃, Category.assoc, Limits.pullback.lift_snd_assoc])
      (Limits.pullback.condition.symm)
      (by
        rw [← Category.assoc, ← Category.assoc, hv₃_lim, Category.assoc eℂ.inv, hu₃_lim,
          Iso.inv_hom_id_assoc])
  let C₆ : (FgSubalg K₀)ᵒᵖ := Opposite.op
    ⟨C₄.unop.1 ⊔ C₅.unop.1, fgSubalg_sup K₀ C₄.unop C₅.unop⟩
  let g₆₄ : C₆ ⟶ C₄ := (homOfLE (show C₄.unop.1 ≤ C₄.unop.1 ⊔ C₅.unop.1 from le_sup_left)).op
  let g₆₅ : C₆ ⟶ C₅ := (homOfLE (show C₅.unop.1 ≤ C₄.unop.1 ⊔ C₅.unop.1 from le_sup_right)).op
  have hcomp_eq : g₆₄ ≫ g₄₃ = g₆₅ ≫ g₅₃ := Subsingleton.elim _ _
  let g₆₃ : C₆ ⟶ C₃ := g₆₄ ≫ g₄₃
  let u₆ : D₁.obj C₆ ⟶ D₂.obj C₆ :=
    Limits.pullback.lift (D₁.map g₆₃ ≫ u₃ ≫ Limits.pullback.fst _ _)
      (Limits.pullback.snd _ _)
      (by
        rw [Category.assoc, Category.assoc, Limits.pullback.condition, ← Category.assoc u₃,
          Limits.pullback.lift_snd]
        exact t₁.naturality g₆₃)
  let v₆ : D₂.obj C₆ ⟶ D₁.obj C₆ :=
    Limits.pullback.lift (D₂.map g₆₃ ≫ v₃ ≫ Limits.pullback.fst _ _)
      (Limits.pullback.snd _ _)
      (by
        rw [Category.assoc, Category.assoc, Limits.pullback.condition, ← Category.assoc v₃,
          Limits.pullback.lift_snd]
        exact t₂.naturality g₆₃)
  have hu₆_nat : u₆ ≫ D₂.map g₆₃ = D₁.map g₆₃ ≫ u₃ := by
    apply Limits.pullback.hom_ext
    · simp [u₆, D₂, mkDiag, fgSubalgDiag]
    · simp [u₆, u₃, D₁, D₂, mkDiag, fgSubalgDiag]
  have hv₆_nat : v₆ ≫ D₁.map g₆₃ = D₂.map g₆₃ ≫ v₃ := by
    apply Limits.pullback.hom_ext
    · simp [v₆, D₁, mkDiag, fgSubalgDiag]
    · simp [v₆, v₃, D₁, D₂, mkDiag, fgSubalgDiag]
  have huv : u₆ ≫ v₆ = 𝟙 (D₁.obj C₆) := by
    apply Limits.pullback.hom_ext
    · rw [Category.id_comp, Category.assoc, Limits.pullback.lift_fst, ← Category.assoc u₆,
        hu₆_nat, Category.assoc, ← Category.assoc u₃]
      change D₁.map (g₆₄ ≫ g₄₃) ≫ _ = _
      rw [D₁.map_comp, Category.assoc, hg₄₃]
      simp [D₁, mkDiag, fgSubalgDiag]
    · rw [Category.id_comp, Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd]
  have hvu : v₆ ≫ u₆ = 𝟙 (D₂.obj C₆) := by
    apply Limits.pullback.hom_ext
    · rw [Category.id_comp, Category.assoc, Limits.pullback.lift_fst, ← Category.assoc v₆,
        hv₆_nat, Category.assoc, ← Category.assoc v₃]
      change D₂.map (g₆₄ ≫ g₄₃) ≫ _ = _
      rw [hcomp_eq, D₂.map_comp, Category.assoc, hg₅₃]
      simp [D₂, mkDiag, fgSubalgDiag]
    · rw [Category.id_comp, Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd]
  exact ⟨C₆.unop, ⟨u₆, v₆, huv, hvu⟩, Limits.pullback.lift_snd _ _ _⟩

end FgSubalgLimit

end AlgebraicGeometry
