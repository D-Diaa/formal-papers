module

public import PaperLib.Condensed.CondensedAb.Exactness.GeneratorsInternalHom
public import Mathlib.Condensed.Solid

import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Solid Condensed Modules: Universal Property and Categorical Closure

This module develops the universal-property API and categorical closure theorems for solid
condensed `R`-modules (`CondensedMod.IsSolid R`) on top of Mathlib's solidification right Kan
extension `Condensed.profiniteSolid`.

## Main results

* **Universal property & localization API**: `Condensed.SolidStability.isSolid_iff_bijective`,
  `Condensed.SolidStability.isSolid_iff_existsUnique`, `Condensed.SolidStability.solidLift`,
  `Condensed.SolidStability.solidLiftEquiv`, `Condensed.SolidStability.solidLiftAddEquiv`, and
  `Condensed.SolidStability.solidSectionEquiv`.
* **Categorical closure**: invariance under isomorphism (`isSolid_of_iso`, `isSolid_iff_of_iso`),
  closure under retracts (`isSolid_retract`), zero objects (`isSolid_of_isZero`, `isSolid_zero`),
  arbitrary limits (`isSolid_of_isLimit`, `isSolid_limit`), arbitrary products (`isSolid_prod`,
  `isSolid_binProd`, `isSolid_biprod`), kernels (`isSolid_kernel`), equalizers
  (`isSolid_equalizer`), and pullbacks (`isSolid_pullback`).
-/

public section

universe u v w

open CategoryTheory Limits Opposite Condensed PaperLib.Condensed.AbExactness
open scoped ZeroObject

namespace Condensed.SolidStability

noncomputable section

section UniversalProperty

variable {R : Type (u + 1)} [Ring R]

private def profiniteFreeHomEquiv (X : Profinite.{u}) (A : CondensedMod.{u} R) :
    ((profiniteFree R).obj X ⟶ A) ≃ A.obj.obj ⟨profiniteToCompHaus.obj X⟩ :=
  freeCondensedModAdjunctionHomEquiv R (profiniteToCompHaus.obj X) A

private lemma profiniteFreeHomEquiv_comp_right (X : Profinite.{u}) {A B : CondensedMod.{u} R}
    (f : (profiniteFree R).obj X ⟶ A) (φ : A ⟶ B) :
    profiniteFreeHomEquiv X B (f ≫ φ) =
      φ.hom.app ⟨profiniteToCompHaus.obj X⟩ (profiniteFreeHomEquiv X A f) :=
  freeCondensedModAdjunctionHomEquiv_comp_right R (profiniteToCompHaus.obj X) f φ

private lemma profiniteFreeHomEquiv_comp_left {X Y : Profinite.{u}} (φ : X ⟶ Y)
    (A : CondensedMod.{u} R) (f : (profiniteFree R).obj Y ⟶ A) :
    profiniteFreeHomEquiv X A ((profiniteFree R).map φ ≫ f) =
      A.obj.map (profiniteToCompHaus.map φ).op (profiniteFreeHomEquiv Y A f) :=
  freeCondensedModAdjunctionHomEquiv_comp_left R (profiniteToCompHaus.map φ) A f

/-- A condensed `R`-module `A` is solid if and only if precomposition with the solidification map
`R[X] ⟶ R[X]^\solid` is bijective for every profinite space `X`. -/
theorem isSolid_iff_bijective (A : CondensedMod.{u} R) :
    CondensedMod.IsSolid R A ↔
      ∀ X : Profinite.{u},
        Function.Bijective
          (fun f : (profiniteSolid R).obj X ⟶ A ↦ (profiniteSolidification R).app X ≫ f) :=
  ⟨fun h X ↦ (isIso_iff_bijective _).mp (h.isIso_solidification_map X),
   fun h ↦ ⟨fun X ↦ (isIso_iff_bijective _).mpr (h X)⟩⟩

/-- A condensed `R`-module `A` is solid if and only if every morphism `R[X] ⟶ A` from a free
condensed `R`-module on a profinite space `X` extends uniquely across `R[X] ⟶ R[X]^\solid`. -/
theorem isSolid_iff_existsUnique (A : CondensedMod.{u} R) :
    CondensedMod.IsSolid R A ↔
      ∀ (X : Profinite.{u}) (g : (profiniteFree R).obj X ⟶ A),
        ∃! f : (profiniteSolid R).obj X ⟶ A,
          (profiniteSolidification R).app X ≫ f = g := by
  rw [isSolid_iff_bijective]
  refine ⟨fun h X g ↦ ?_, fun h X ↦ ⟨fun f₁ f₂ heq ↦ ?_, fun g ↦ ?_⟩⟩
  · obtain ⟨f, hf⟩ := (h X).2 g
    exact ⟨f, hf, fun f' hf' ↦ (h X).1 (hf'.trans hf.symm)⟩
  · obtain ⟨_, _, huniq⟩ := h X ((profiniteSolidification R).app X ≫ f₁)
    exact (huniq f₁ rfl).trans (huniq f₂ heq.symm).symm
  · obtain ⟨f, hf, _⟩ := h X g
    exact ⟨f, hf⟩

/-- The unique extension of a morphism `R[X] ⟶ A` to `R[X]^\solid ⟶ A` when `A` is solid. -/
def solidLift (A : CondensedMod.{u} R) [CondensedMod.IsSolid R A]
    (X : Profinite.{u}) (g : (profiniteFree R).obj X ⟶ A) :
    (profiniteSolid R).obj X ⟶ A :=
  ((isSolid_iff_existsUnique A).mp inferInstance X g).choose

@[simp]
lemma solidification_comp_solidLift (A : CondensedMod.{u} R) [CondensedMod.IsSolid R A]
    (X : Profinite.{u}) (g : (profiniteFree R).obj X ⟶ A) :
    (profiniteSolidification R).app X ≫ solidLift A X g = g :=
  ((isSolid_iff_existsUnique A).mp inferInstance X g).choose_spec.1

lemma solidLift_unique (A : CondensedMod.{u} R) [CondensedMod.IsSolid R A]
    (X : Profinite.{u}) {f : (profiniteSolid R).obj X ⟶ A}
    {g : (profiniteFree R).obj X ⟶ A}
    (hf : (profiniteSolidification R).app X ≫ f = g) :
    f = solidLift A X g :=
  ((isSolid_iff_existsUnique A).mp inferInstance X g).choose_spec.2 f hf

@[simp]
lemma solidLift_solidification_comp (A : CondensedMod.{u} R) [CondensedMod.IsSolid R A]
    (X : Profinite.{u}) (f : (profiniteSolid R).obj X ⟶ A) :
    solidLift A X ((profiniteSolidification R).app X ≫ f) = f :=
  (solidLift_unique A X rfl).symm

/-- Two morphisms out of `R[X]^\solid` into a solid module `A` agree if and only if their
precompositions with `R[X] ⟶ R[X]^\solid` agree. -/
lemma solidExt_of_solidification_eq {A : CondensedMod.{u} R}
    {X : Profinite.{u}} {f₁ f₂ : (profiniteSolid R).obj X ⟶ A}
    (h : (profiniteSolidification R).app X ≫ f₁ = (profiniteSolidification R).app X ≫ f₂)
    [CondensedMod.IsSolid R A] :
    f₁ = f₂ :=
  ((isSolid_iff_bijective A).mp inferInstance X).1 h

lemma solidLift_comp_right {A B : CondensedMod.{u} R}
    (X : Profinite.{u}) (g : (profiniteFree R).obj X ⟶ A) (φ : A ⟶ B)
    [CondensedMod.IsSolid R A] [CondensedMod.IsSolid R B] :
    solidLift B X (g ≫ φ) = solidLift A X g ≫ φ :=
  (solidLift_unique B X (by rw [← Category.assoc, solidification_comp_solidLift])).symm

lemma solidLift_comp_left (A : CondensedMod.{u} R) [CondensedMod.IsSolid R A]
    {X Y : Profinite.{u}} (φ : X ⟶ Y) (g : (profiniteFree R).obj Y ⟶ A) :
    solidLift A X ((profiniteFree R).map φ ≫ g) =
      (profiniteSolid R).map φ ≫ solidLift A Y g :=
  (solidLift_unique A X (by
    rw [← Category.assoc, ← (profiniteSolidification R).naturality φ, Category.assoc,
      solidification_comp_solidLift])).symm

@[simp]
lemma solidLift_zero (A : CondensedMod.{u} R) [CondensedMod.IsSolid R A] (X : Profinite.{u}) :
    solidLift A X 0 = 0 :=
  (solidLift_unique A X (by simp)).symm

lemma solidLift_add (A : CondensedMod.{u} R) [CondensedMod.IsSolid R A]
    (X : Profinite.{u}) (g₁ g₂ : (profiniteFree R).obj X ⟶ A) :
    solidLift A X (g₁ + g₂) = solidLift A X g₁ + solidLift A X g₂ :=
  (solidLift_unique A X (by
    rw [Preadditive.comp_add, solidification_comp_solidLift, solidification_comp_solidLift])).symm

/-- The canonical bijection `Hom(R[X]^\solid, A) ≃ Hom(R[X], A)` for a solid module `A`. -/
def solidLiftEquiv (A : CondensedMod.{u} R) [CondensedMod.IsSolid R A] (X : Profinite.{u}) :
    ((profiniteSolid R).obj X ⟶ A) ≃
      ((Condensed.free R).obj (profiniteToCondensed.obj X) ⟶ A) where
  toFun f := (profiniteSolidification R).app X ≫ f
  invFun g := solidLift A X g
  left_inv f := solidLift_solidification_comp A X f
  right_inv g := solidification_comp_solidLift A X g

@[simp]
lemma solidLiftEquiv_apply (A : CondensedMod.{u} R) [CondensedMod.IsSolid R A]
    (X : Profinite.{u}) (f : (profiniteSolid R).obj X ⟶ A) :
    solidLiftEquiv A X f = (profiniteSolidification R).app X ≫ f := by rfl

@[simp]
lemma solidLiftEquiv_symm_apply (A : CondensedMod.{u} R) [CondensedMod.IsSolid R A]
    (X : Profinite.{u}) (g : (Condensed.free R).obj (profiniteToCondensed.obj X) ⟶ A) :
    (solidLiftEquiv A X).symm g = solidLift A X g := by rfl

/-- The canonical additive group isomorphism `Hom(R[X]^\solid, A) ≃+ Hom(R[X], A)` for solid `A`. -/
def solidLiftAddEquiv (A : CondensedMod.{u} R) [CondensedMod.IsSolid R A] (X : Profinite.{u}) :
    ((profiniteSolid R).obj X ⟶ A) ≃+
      ((Condensed.free R).obj (profiniteToCondensed.obj X) ⟶ A) where
  toEquiv := solidLiftEquiv A X
  map_add' f₁ f₂ := by
    change (profiniteSolidification R).app X ≫ (f₁ + f₂) =
      (profiniteSolidification R).app X ≫ f₁ + (profiniteSolidification R).app X ≫ f₂
    rw [Preadditive.comp_add]

@[simp]
lemma solidLiftAddEquiv_apply (A : CondensedMod.{u} R) [CondensedMod.IsSolid R A]
    (X : Profinite.{u}) (f : (profiniteSolid R).obj X ⟶ A) :
    solidLiftAddEquiv A X f = (profiniteSolidification R).app X ≫ f := by rfl

/-- For a solid module `A` and profinite space `X`, morphisms `R[X]^\solid ⟶ A` correspond
canonically to `X`-sections `A(X)`. -/
def solidSectionEquiv (A : CondensedMod.{u} R) [CondensedMod.IsSolid R A] (X : Profinite.{u}) :
    ((profiniteSolid R).obj X ⟶ A) ≃ A.obj.obj ⟨profiniteToCompHaus.obj X⟩ :=
  (solidLiftEquiv A X).trans (profiniteFreeHomEquiv X A)

@[simp]
lemma solidSectionEquiv_apply (A : CondensedMod.{u} R) [CondensedMod.IsSolid R A]
    (X : Profinite.{u}) (f : (profiniteSolid R).obj X ⟶ A) :
    solidSectionEquiv A X f =
      freeCondensedModAdjunctionHomEquiv R (profiniteToCompHaus.obj X) A
        ((profiniteSolidification R).app X ≫ f) := by rfl

@[simp]
lemma solidSectionEquiv_symm_apply (A : CondensedMod.{u} R) [CondensedMod.IsSolid R A]
    (X : Profinite.{u}) (x : A.obj.obj ⟨profiniteToCompHaus.obj X⟩) :
    (solidSectionEquiv A X).symm x =
      solidLift A X
        ((freeCondensedModAdjunctionHomEquiv R (profiniteToCompHaus.obj X) A).symm x) := by rfl

lemma solidSectionEquiv_comp_right {A B : CondensedMod.{u} R}
    (X : Profinite.{u}) (f : (profiniteSolid R).obj X ⟶ A) (φ : A ⟶ B)
    [CondensedMod.IsSolid R A] [CondensedMod.IsSolid R B] :
    solidSectionEquiv B X (f ≫ φ) = φ.hom.app ⟨profiniteToCompHaus.obj X⟩
      (solidSectionEquiv A X f) := by
  change profiniteFreeHomEquiv X B ((profiniteSolidification R).app X ≫ f ≫ φ) = _
  rw [← Category.assoc]
  exact profiniteFreeHomEquiv_comp_right X ((profiniteSolidification R).app X ≫ f) φ

end UniversalProperty

section CategoricalClosure

variable {R : Type (u + 1)} [Ring R]

/-- Solidness is invariant under isomorphism of condensed `R`-modules. -/
theorem isSolid_of_iso {A B : CondensedMod.{u} R} (e : A ≅ B) [CondensedMod.IsSolid R A] :
    CondensedMod.IsSolid R B := by
  rw [isSolid_iff_bijective]
  intro X
  have hA := (isSolid_iff_bijective A).mp inferInstance X
  refine ⟨fun f₁ f₂ hf ↦ ?_, fun g ↦ ?_⟩
  · have h2 : f₁ ≫ e.inv = f₂ ≫ e.inv :=
      hA.1 (by dsimp only at hf ⊢; simp [← Category.assoc, hf])
    simpa [Category.assoc] using congr_arg (· ≫ e.hom) h2
  · obtain ⟨f, hf⟩ := hA.2 (g ≫ e.inv)
    refine ⟨f ≫ e.hom, ?_⟩
    dsimp only at hf ⊢
    rw [← Category.assoc, hf, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- Solidness is preserved and reflected by isomorphisms. -/
theorem isSolid_iff_of_iso {A B : CondensedMod.{u} R} (e : A ≅ B) :
    CondensedMod.IsSolid R A ↔ CondensedMod.IsSolid R B :=
  ⟨fun _ ↦ isSolid_of_iso e, fun _ ↦ isSolid_of_iso e.symm⟩

/-- Retracts of solid condensed `R`-modules are solid. -/
theorem isSolid_retract {A B : CondensedMod.{u} R} (r : Retract B A)
    [CondensedMod.IsSolid R A] :
    CondensedMod.IsSolid R B := by
  rw [isSolid_iff_bijective]
  intro X
  have hA := (isSolid_iff_bijective A).mp inferInstance X
  refine ⟨fun f₁ f₂ hf ↦ ?_, fun g ↦ ?_⟩
  · have h2 : f₁ ≫ r.i = f₂ ≫ r.i :=
      hA.1 (by dsimp only at hf ⊢; simp [← Category.assoc, hf])
    simpa [Category.assoc, r.retract] using congr_arg (· ≫ r.r) h2
  · obtain ⟨f, hf⟩ := hA.2 (g ≫ r.i)
    refine ⟨f ≫ r.r, ?_⟩
    dsimp only at hf ⊢
    rw [← Category.assoc, hf, Category.assoc, r.retract, Category.comp_id]

/-- Every zero object in `CondensedMod.{u} R` is solid. -/
theorem isSolid_of_isZero {A : CondensedMod.{u} R} (hA : IsZero A) :
    CondensedMod.IsSolid R A :=
  (isSolid_iff_bijective A).mpr fun _ ↦
    ⟨fun f₁ f₂ _ ↦ hA.eq_of_tgt f₁ f₂, fun g ↦ ⟨0, hA.eq_of_tgt _ g⟩⟩

/-- The canonical zero object `0 : CondensedMod.{u} R` is solid. -/
theorem isSolid_zero :
    CondensedMod.IsSolid R (0 : CondensedMod.{u} R) :=
  isSolid_of_isZero (Limits.isZero_zero _)

/-- The limit of any diagram of solid condensed `R`-modules is solid (for any limit cone, over an
arbitrary indexing category `J`). -/
theorem isSolid_of_isLimit {J : Type w} [Category.{v} J]
    {F : J ⥤ CondensedMod.{u} R} {c : Cone F} (hc : IsLimit c)
    (hF : ∀ j : J, CondensedMod.IsSolid R (F.obj j)) :
    CondensedMod.IsSolid R c.pt := by
  rw [isSolid_iff_bijective]
  intro X
  refine ⟨fun f₁ f₂ hf ↦ hc.hom_ext fun j ↦ ?_, fun g ↦ ?_⟩
  · have : CondensedMod.IsSolid R (F.obj j) := hF j
    dsimp only at hf
    exact solidExt_of_solidification_eq (by rw [← Category.assoc, ← Category.assoc, hf])
  · let coneX : Cone F :=
      { pt := (profiniteSolid R).obj X
        π :=
          { app := fun j ↦
              have : CondensedMod.IsSolid R (F.obj j) := hF j
              solidLift (F.obj j) X (g ≫ c.π.app j)
            naturality := fun {j k} φ ↦ by
              have : CondensedMod.IsSolid R (F.obj j) := hF j
              have : CondensedMod.IsSolid R (F.obj k) := hF k
              dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
              rw [Category.id_comp]
              apply solidExt_of_solidification_eq
              rw [← Category.assoc, solidification_comp_solidLift,
                solidification_comp_solidLift, Category.assoc, c.w φ] } }
    refine ⟨hc.lift coneX, hc.hom_ext fun j ↦ ?_⟩
    have : CondensedMod.IsSolid R (F.obj j) := hF j
    dsimp only
    rw [Category.assoc, hc.fac coneX j]
    exact solidification_comp_solidLift (F.obj j) X (g ≫ c.π.app j)

/-- Small limits of diagrams of solid condensed `R`-modules are solid. -/
theorem isSolid_limit {J : Type w} [Category.{v} J]
    (F : J ⥤ CondensedMod.{u} R) [HasLimit F]
    (hF : ∀ j : J, CondensedMod.IsSolid R (F.obj j)) :
    CondensedMod.IsSolid R (limit F) :=
  isSolid_of_isLimit (limit.isLimit F) hF

/-- Arbitrary products of solid condensed `R`-modules are solid. -/
theorem isSolid_prod {ι : Type w} (f : ι → CondensedMod.{u} R) [HasProduct f]
    (hf : ∀ i : ι, CondensedMod.IsSolid R (f i)) :
    CondensedMod.IsSolid R (∏ᶜ f) :=
  isSolid_of_isLimit (limit.isLimit (Discrete.functor f)) (fun j ↦ hf j.as)

/-- Binary products of solid condensed `R`-modules are solid. -/
theorem isSolid_binProd (A B : CondensedMod.{u} R)
    [CondensedMod.IsSolid R A] [CondensedMod.IsSolid R B] :
    CondensedMod.IsSolid R (A ⨯ B) :=
  isSolid_of_isLimit (limit.isLimit (pair A B)) fun j ↦ by
    cases j with
    | mk p => cases p <;> dsimp <;> infer_instance

/-- Binary biproducts of solid condensed `R`-modules are solid. -/
theorem isSolid_biprod (A B : CondensedMod.{u} R)
    [CondensedMod.IsSolid R A] [CondensedMod.IsSolid R B] :
    CondensedMod.IsSolid R (A ⊞ B) :=
  have : CondensedMod.IsSolid R (A ⨯ B) := isSolid_binProd A B
  isSolid_of_iso (biprod.isoProd A B).symm

/-- Kernels of morphisms between solid condensed `R`-modules are solid. -/
theorem isSolid_kernel {A B : CondensedMod.{u} R} (f : A ⟶ B)
    [CondensedMod.IsSolid R A] [CondensedMod.IsSolid R B] :
    CondensedMod.IsSolid R (kernel f) :=
  isSolid_of_isLimit (limit.isLimit (parallelPair f 0)) fun j ↦ by
    cases j <;> dsimp <;> infer_instance

/-- Equalizers of parallel morphisms between solid condensed `R`-modules are solid. -/
theorem isSolid_equalizer {A B : CondensedMod.{u} R} (f g : A ⟶ B)
    [CondensedMod.IsSolid R A] [CondensedMod.IsSolid R B] :
    CondensedMod.IsSolid R (equalizer f g) :=
  isSolid_of_isLimit (limit.isLimit (parallelPair f g)) fun j ↦ by
    cases j <;> dsimp <;> infer_instance

/-- Pullbacks of solid condensed `R`-modules over a solid base are solid. -/
theorem isSolid_pullback {A B C : CondensedMod.{u} R} (f : A ⟶ C) (g : B ⟶ C)
    [CondensedMod.IsSolid R A] [CondensedMod.IsSolid R B] [CondensedMod.IsSolid R C] :
    CondensedMod.IsSolid R (pullback f g) :=
  isSolid_of_isLimit (limit.isLimit (cospan f g)) fun j ↦ by
    cases j with
    | none => dsimp; infer_instance
    | some p => cases p <;> dsimp <;> infer_instance

end CategoricalClosure

end

end Condensed.SolidStability
