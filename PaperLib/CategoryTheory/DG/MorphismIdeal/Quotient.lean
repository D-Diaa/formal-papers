module

public import PaperLib.CategoryTheory.DG.MorphismIdeal.Basic
public import TauCeti.CategoryTheory.DG.HomComplexData
public import TauCeti.CategoryTheory.DG.QuasiEquivalence

import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Quotient Differential Graded Categories, Universal Factorization, and First Isomorphism

This module constructs the strict quotient differential graded category
`TauCeti.DGMorphismIdeal.Quotient` of a differential graded category `C` modulo a differential
graded two-sided morphism ideal `I`, the canonical quotient functor
`TauCeti.DGMorphismIdeal.quotientFunctor`, the short exact sequence
`TauCeti.DGMorphismIdeal.homShortComplex_shortExact` of Hom complexes, the universal quotient
factorization `TauCeti.DGMorphismIdeal.quotientLift` and equivalence `quotientLiftEquiv`, and the
First Isomorphism criteria for `CategoryTheory.EnrichedFunctor`.

## Main declarations

- `TauCeti.DGMorphismIdeal.Quotient`, `TauCeti.DGMorphismIdeal.Quotient.equiv`,
  `TauCeti.DGMorphismIdeal.quotientHomComplex`, `TauCeti.DGMorphismIdeal.quotientComp`,
  `TauCeti.DGMorphismIdeal.quotientCategoryData`,
  `TauCeti.DGMorphismIdeal.instDGCategoryQuotient`, `TauCeti.DGMorphismIdeal.Quotient.dgHomEquiv`.
- `TauCeti.DGMorphismIdeal.quotientDGMap`, `TauCeti.DGMorphismIdeal.quotientFunctor`,
  `TauCeti.DGMorphismIdeal.quotientFunctor_dgMap_surjective`,
  `TauCeti.DGMorphismIdeal.quotientFunctor_dgMap_eq_zero_iff`,
  `TauCeti.DGMorphismIdeal.quotientFunctor_dgMap_eq_iff`,
  `TauCeti.DGMorphismIdeal.dgKerIdeal_quotientFunctor`,
  `TauCeti.DGMorphismIdeal.essSurj_mapDGHomotopyCategory_quotientFunctor`,
  `TauCeti.DGMorphismIdeal.homShortComplex`,
  `TauCeti.DGMorphismIdeal.homShortComplex_shortExact`.
- `TauCeti.DGMorphismIdeal.quotientLift`,
  `TauCeti.DGMorphismIdeal.quotientFunctor_comp_quotientLift`,
  `TauCeti.DGMorphismIdeal.quotientLift_unique`,
  `TauCeti.DGMorphismIdeal.existsUnique_quotientFunctor_comp`,
  `TauCeti.DGMorphismIdeal.le_dgKerIdeal_iff_exists_quotientFunctor_comp`,
  `TauCeti.DGMorphismIdeal.quotientLiftEquiv`,
  `TauCeti.DGMorphismIdeal.dgKerIdeal_quotientLift_hom`.
- `CategoryTheory.EnrichedFunctor.dgMap_quotientLift_dgKerIdeal_injective`,
  `CategoryTheory.EnrichedFunctor.dgMap_quotientLift_dgKerIdeal_surjective`,
  `CategoryTheory.EnrichedFunctor.isIso_quotientLift_dgKerIdeal_map_of_surjective`,
  `CategoryTheory.EnrichedFunctor.isQuasiFullyFaithful_quotientLift_dgKerIdeal_of_surjective`,
  `CategoryTheory.EnrichedFunctor.isQuasiEquivalence_quotientLift_dgKerIdeal_of_surjective`.
-/

@[expose] public section

open CategoryTheory HomologicalComplex

universe v u u₁ u₂

namespace TauCeti

/-! ### Quotient differential graded categories, universal factorization, and First Isomorphism -/

namespace DGMorphismIdeal
section Quotient
variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C]
/-- The **quotient differential graded category** `I.Quotient` of `C` modulo `I`, having objects of
`C` and homogeneous morphism modules `(DGHom R n X.obj Y.obj) ⧸ (I.hom X.obj Y.obj n)`. -/
@[ext]
structure Quotient (I : DGMorphismIdeal R C) where
  /-- The underlying object of `C`. -/
  obj : C
namespace Quotient
/-- `I.Quotient` inherits an `Inhabited` instance from `C`. -/
instance instInhabited [Inhabited C] (I : DGMorphismIdeal R C) : Inhabited I.Quotient :=
  ⟨⟨default⟩⟩

/-- Canonical bijection between objects of `I.Quotient` and objects of `C`. -/
def equiv (I : DGMorphismIdeal R C) : I.Quotient ≃ C where
  toFun := Quotient.obj; invFun := Quotient.mk; left_inv _ := rfl; right_inv _ := rfl

/-- Forward direction of `Quotient.equiv I` extracts the underlying object. -/
@[simp, grind =] theorem equiv_apply (I : DGMorphismIdeal R C) (X : I.Quotient) :
    equiv I X = X.obj := rfl

/-- Inverse direction of `Quotient.equiv I` wraps an object of `C` in `Quotient.mk`. -/
@[simp, grind =] theorem equiv_symm_apply (I : DGMorphismIdeal R C) (X : C) :
    (equiv I).symm X = ⟨X⟩ := rfl
end Quotient
/-- Cochain complex of quotient homogeneous morphisms `(DGHom R n X Y) ⧸ (I.hom X Y n)`. -/
noncomputable def quotientHomComplex (I : DGMorphismIdeal R C) (X Y : C) :
    CochainComplex (ModuleCat.{v} R) ℤ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (DGHom R n X Y ⧸ I.hom X Y n))
    (fun n ↦ ModuleCat.ofHom ((I.hom X Y n).mapQ (I.hom X Y (n + 1)) (dgDifferential R n)
      fun _ hf ↦ I.dgDifferential_mem hf))
    (fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext <| (Submodule.Quotient.forall _).mpr fun _ ↦ by
      simp)

/-- Degree-`n` term of `I.quotientHomComplex X Y` is `DGHom R n X Y ⧸ I.hom X Y n`. -/
@[simp, grind =] theorem quotientHomComplex_X (I : DGMorphismIdeal R C) (X Y : C) (n : ℤ) :
    (I.quotientHomComplex X Y).X n = ModuleCat.of R (DGHom R n X Y ⧸ I.hom X Y n) := rfl

private lemma quotientHomComplex_d_mk (I : DGMorphismIdeal R C) (X Y : C) (n : ℤ)
    (f : DGHom R n X Y) :
    ((I.quotientHomComplex X Y).d n (n + 1)).hom (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (dgDifferential R n f) := by
  have hd : (I.quotientHomComplex X Y).d n (n + 1) =
      ModuleCat.ofHom ((I.hom X Y n).mapQ (I.hom X Y (n + 1)) (dgDifferential R n)
        fun _ hf ↦ I.dgDifferential_mem hf) :=
    CochainComplex.of_d (fun k ↦ ModuleCat.of R (DGHom R k X Y ⧸ I.hom X Y k))
      (fun k ↦ ModuleCat.ofHom ((I.hom X Y k).mapQ (I.hom X Y (k + 1)) (dgDifferential R k)
        fun _ hf ↦ I.dgDifferential_mem hf)) n
  exact congrArg (fun φ : (I.quotientHomComplex X Y).X n ⟶ (I.quotientHomComplex X Y).X (n + 1) ↦
    φ.hom (Submodule.Quotient.mk f)) hd

/-- Descended bilinear homogeneous composition on quotient morphism modules. -/
noncomputable def quotientComp (I : DGMorphismIdeal R C) {X Y Z : C} (p q n : ℤ) (h : p + q = n) :
    (DGHom R p X Y ⧸ I.hom X Y p) →ₗ[R] (DGHom R q Y Z ⧸ I.hom Y Z q) →ₗ[R]
      (DGHom R n X Z ⧸ I.hom X Z n) :=
  (((dgCategoryData R C).comp (X := X) (Y := Y) (Z := Z) p q n h).compr₂
    (I.hom X Z n).mkQ).liftQ₂ (I.hom X Y p) (I.hom Y Z q)
    (fun _ hf ↦ LinearMap.ext fun g ↦ (Submodule.Quotient.mk_eq_zero _).mpr
      (I.dgComp_mem_right g h hf))
    (fun _ hg ↦ LinearMap.ext fun f ↦ (Submodule.Quotient.mk_eq_zero _).mpr
      (I.dgComp_mem_left f h hg))

/-- Quotient composition evaluates on quotient classes via `dgComp`. -/
@[simp, grind =] theorem quotientComp_mk (I : DGMorphismIdeal R C) {X Y Z : C}
    (p q n : ℤ) (h : p + q = n) (f : DGHom R p X Y) (g : DGHom R q Y Z) :
    I.quotientComp p q n h (Submodule.Quotient.mk f) (Submodule.Quotient.mk g) =
      Submodule.Quotient.mk (dgComp R f g h) := rfl

/-- Explicit Hom-complex data for the quotient differential graded category `I.Quotient`. -/
noncomputable def quotientCategoryData (I : DGMorphismIdeal R C) : DGCategoryData R I.Quotient where
  hom X Y := I.quotientHomComplex X.obj Y.obj
  comp {_ _ _} p q n h := I.quotientComp p q n h
  id X := Submodule.Quotient.mk (dgId R X.obj)
  d_comp {X Y Z p q n} h f g := by
    induction f using Submodule.Quotient.induction_on with | _ f =>
    induction g using Submodule.Quotient.induction_on with | _ g =>
    change ((I.quotientHomComplex X.obj Z.obj).d n (n + 1)).hom
        (I.quotientComp p q n h (Submodule.Quotient.mk f) (Submodule.Quotient.mk g)) =
      I.quotientComp (p + 1) q (n + 1) _
        (((I.quotientHomComplex X.obj Y.obj).d p (p + 1)).hom (Submodule.Quotient.mk f))
        (Submodule.Quotient.mk g) +
      p.negOnePow • I.quotientComp p (q + 1) (n + 1) _ (Submodule.Quotient.mk f)
        (((I.quotientHomComplex Y.obj Z.obj).d q (q + 1)).hom (Submodule.Quotient.mk g))
    rw [quotientComp_mk, quotientHomComplex_d_mk, quotientHomComplex_d_mk, quotientHomComplex_d_mk,
      quotientComp_mk, quotientComp_mk, dgDifferential_dgComp, ← Submodule.mkQ_apply, map_add,
      Units.smul_def, map_zsmul, ← Units.smul_def, Submodule.mkQ_apply, Submodule.mkQ_apply]
  comp_assoc {_ _ _ _ p q r pq qr n} hpq hqr h f g k := by
    induction f using Submodule.Quotient.induction_on with | _ f =>
    induction g using Submodule.Quotient.induction_on with | _ g =>
    induction k using Submodule.Quotient.induction_on with | _ k =>
    exact congrArg Submodule.Quotient.mk (dgComp_assoc R f g k hpq hqr h)
  id_comp {_ _ _} g := by
    induction g using Submodule.Quotient.induction_on with | _ g =>
    exact congrArg Submodule.Quotient.mk (dgId_dgComp R g)
  comp_id {_ _ _} f := by
    induction f using Submodule.Quotient.induction_on with | _ f =>
    exact congrArg Submodule.Quotient.mk (dgComp_dgId R f)

/-- Canonical `DGCategory` instance on `I.Quotient`. -/
noncomputable instance instDGCategoryQuotient (I : DGMorphismIdeal R C) : DGCategory R I.Quotient :=
  I.quotientCategoryData.toDGCategory

namespace Quotient
/-- Canonical `R`-linear identification between degree-`n` morphisms in `I.Quotient` and
`DGHom R n X.obj Y.obj ⧸ I.hom X.obj Y.obj n`. -/
noncomputable def dgHomEquiv {I : DGMorphismIdeal R C} (X Y : I.Quotient) (n : ℤ) :
    DGHom R n X Y ≃ₗ[R] (DGHom R n X.obj Y.obj ⧸ I.hom X.obj Y.obj n) :=
  LinearEquiv.refl R (DGHom R n X.obj Y.obj ⧸ I.hom X.obj Y.obj n)

/-- Definitional formula for `DGMorphismIdeal.Quotient.dgHomEquiv`. -/
theorem dgHomEquiv_def {I : DGMorphismIdeal R C} (X Y : I.Quotient) (n : ℤ) :
    dgHomEquiv X Y n = LinearEquiv.refl R (DGHom R n X.obj Y.obj ⧸ I.hom X.obj Y.obj n) := rfl

/-- The differential in `I.Quotient` corresponds via `dgHomEquiv` to `dgDifferential` on `C`. -/
@[simp↓, grind =] theorem dgHomEquiv_dgDifferential {I : DGMorphismIdeal R C} {X Y : I.Quotient}
    (n : ℤ) (f : DGHom R n X.obj Y.obj) :
    dgHomEquiv X Y (n + 1)
      (dgDifferential R n ((dgHomEquiv X Y n).symm (Submodule.Quotient.mk f))) =
      Submodule.Quotient.mk (dgDifferential R n f) := by
  rw [I.quotientCategoryData.dgDifferential_toDGCategory]
  exact I.quotientHomComplex_d_mk X.obj Y.obj n f

/-- The identity morphism in `I.Quotient` corresponds via `dgHomEquiv` to `[dgId R X.obj]`. -/
@[simp↓, grind =] theorem dgHomEquiv_dgId {I : DGMorphismIdeal R C} (X : I.Quotient) :
    dgHomEquiv X X 0 (dgId R X) = Submodule.Quotient.mk (dgId R X.obj) :=
  I.quotientCategoryData.dgId_toDGCategory X

/-- Homogeneous composition in `I.Quotient` corresponds via `dgHomEquiv` to `dgComp` on `C`. -/
@[simp↓, grind =] theorem dgHomEquiv_dgComp {I : DGMorphismIdeal R C} {X Y Z : I.Quotient}
    {p q n : ℤ} (f : DGHom R p X.obj Y.obj) (g : DGHom R q Y.obj Z.obj) (h : p + q = n) :
    dgHomEquiv X Z n (dgComp R ((dgHomEquiv X Y p).symm (Submodule.Quotient.mk f))
      ((dgHomEquiv Y Z q).symm (Submodule.Quotient.mk g)) h) =
      Submodule.Quotient.mk (dgComp R f g h) :=
  I.quotientCategoryData.dgComp_toDGCategory _ _ h
end Quotient

/-- Homogeneous projection map sending a degree-`n` morphism in `C` to `I.Quotient`. -/
noncomputable def quotientDGMap (I : DGMorphismIdeal R C) {X Y : C} (n : ℤ) :
    DGHom R n X Y →ₗ[R] DGHom R n (⟨X⟩ : I.Quotient) (⟨Y⟩ : I.Quotient) :=
  (Quotient.dgHomEquiv (I := I) ⟨X⟩ ⟨Y⟩ n).symm.toLinearMap.comp (I.hom X Y n).mkQ

/-- `I.quotientDGMap` commutes with `dgDifferential`. -/
theorem quotientDGMap_dgDifferential (I : DGMorphismIdeal R C) {X Y : C} (n : ℤ)
    (f : DGHom R n X Y) :
    I.quotientDGMap (n + 1) (dgDifferential R n f) = dgDifferential R n (I.quotientDGMap n f) :=
  (Quotient.dgHomEquiv (I := I) ⟨X⟩ ⟨Y⟩ (n + 1)).injective <| by
    simp only [quotientDGMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, Submodule.mkQ_apply]
    exact (Quotient.dgHomEquiv_dgDifferential (I := I) (X := ⟨X⟩) (Y := ⟨Y⟩) n f).symm

/-- `I.quotientDGMap` preserves identities. -/
theorem quotientDGMap_dgId (I : DGMorphismIdeal R C) (X : C) :
    I.quotientDGMap 0 (dgId R X) = dgId R (⟨X⟩ : I.Quotient) :=
  (Quotient.dgHomEquiv (I := I) ⟨X⟩ ⟨X⟩ 0).injective <| by
    simp only [quotientDGMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, Submodule.mkQ_apply]
    exact (Quotient.dgHomEquiv_dgId (I := I) ⟨X⟩).symm

/-- `I.quotientDGMap` preserves homogeneous composition `dgComp`. -/
theorem quotientDGMap_dgComp (I : DGMorphismIdeal R C) {X Y Z : C} {p q n : ℤ}
    (f : DGHom R p X Y) (g : DGHom R q Y Z) (h : p + q = n) :
    I.quotientDGMap n (dgComp R f g h) = dgComp R (I.quotientDGMap p f) (I.quotientDGMap q g) h :=
  (Quotient.dgHomEquiv (I := I) ⟨X⟩ ⟨Z⟩ n).injective <| by
    simp only [quotientDGMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, Submodule.mkQ_apply]
    exact (Quotient.dgHomEquiv_dgComp (I := I) (X := ⟨X⟩) (Y := ⟨Y⟩) (Z := ⟨Z⟩) f g h).symm

/-- The canonical **quotient differential graded functor** `I.quotientFunctor : C → I.Quotient`. -/
noncomputable def quotientFunctor (I : DGMorphismIdeal R C) :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C I.Quotient :=
  EnrichedFunctor.ofDGMap (fun X : C ↦ (⟨X⟩ : I.Quotient))
    (fun {X Y} n ↦ I.quotientDGMap (X := X) (Y := Y) n)
    I.quotientDGMap_dgDifferential I.quotientDGMap_dgId I.quotientDGMap_dgComp

/-- `I.quotientFunctor` acts on objects by `⟨X⟩`. -/
@[simp, grind =] theorem quotientFunctor_obj (I : DGMorphismIdeal R C) (X : C) :
    I.quotientFunctor.obj X = ⟨X⟩ := rfl

/-- `Quotient.dgHomEquiv` evaluates on `I.quotientFunctor.dgMap n f` to `(I.hom X Y n).mkQ f`. -/
@[simp↓, grind =] theorem dgHomEquiv_quotientFunctor_dgMap (I : DGMorphismIdeal R C) {X Y : C}
    (n : ℤ) (f : DGHom R n X Y) :
    Quotient.dgHomEquiv (I := I) (I.quotientFunctor.obj X) (I.quotientFunctor.obj Y) n
      (I.quotientFunctor.dgMap n f) = (I.hom X Y n).mkQ f :=
  (congrArg (Quotient.dgHomEquiv ⟨X⟩ ⟨Y⟩ n)
    (EnrichedFunctor.dgMap_ofDGMap _ _ _ _ _ n f)).trans (LinearEquiv.apply_symm_apply _ _)

/-- `I.quotientFunctor.dgMap n` is `(I.hom X Y n).mkQ` under `Quotient.dgHomEquiv`. -/
theorem quotientFunctor_dgMap_def (I : DGMorphismIdeal R C) (X Y : C) (n : ℤ) :
    (Quotient.dgHomEquiv (I := I) (I.quotientFunctor.obj X)
      (I.quotientFunctor.obj Y) n).toLinearMap.comp
      (I.quotientFunctor.dgMap (X := X) (Y := Y) n) = (I.hom X Y n).mkQ :=
  LinearMap.ext (I.dgHomEquiv_quotientFunctor_dgMap n)

/-- Every homogeneous morphism map `I.quotientFunctor.dgMap n` is surjective. -/
theorem quotientFunctor_dgMap_surjective (I : DGMorphismIdeal R C) (X Y : C) (n : ℤ) :
    Function.Surjective (I.quotientFunctor.dgMap (X := X) (Y := Y) n) := fun q ↦ by
  obtain ⟨f, hf⟩ := Submodule.mkQ_surjective (I.hom X Y n)
    (Quotient.dgHomEquiv (I.quotientFunctor.obj X) (I.quotientFunctor.obj Y) n q)
  exact ⟨f, (Quotient.dgHomEquiv (I.quotientFunctor.obj X)
    (I.quotientFunctor.obj Y) n).injective ((I.dgHomEquiv_quotientFunctor_dgMap n f).trans hf)⟩

/-- Each degree component of `I.quotientFunctor.map X Y` is an epimorphism in `ModuleCat R`. -/
instance epi_quotientFunctor_map_f (I : DGMorphismIdeal R C) (X Y : C) (n : ℤ) :
    Epi ((I.quotientFunctor.map X Y).f n) := by
  rw [ModuleCat.epi_iff_surjective]; intro q
  obtain ⟨f, hf⟩ := I.quotientFunctor_dgMap_surjective X Y n q
  exact ⟨f, (I.quotientFunctor.dgMap_apply f).symm.trans hf⟩

/-- `I.quotientFunctor.map X Y` is an epimorphism in `CochainComplex (ModuleCat R) ℤ`. -/
instance epi_quotientFunctor_map (I : DGMorphismIdeal R C) (X Y : C) :
    Epi (C := CochainComplex (ModuleCat.{v} R) ℤ) (I.quotientFunctor.map X Y) :=
  HomologicalComplex.epi_of_epi_f _ fun n ↦ I.epi_quotientFunctor_map_f X Y n

/-- `I.quotientFunctor.dgMap n` kills `f` iff `f ∈ I.hom X Y n`. -/
@[simp↓, grind =] theorem quotientFunctor_dgMap_eq_zero_iff (I : DGMorphismIdeal R C) {X Y : C}
    {n : ℤ} {f : DGHom R n X Y} : I.quotientFunctor.dgMap n f = 0 ↔ f ∈ I.hom X Y n := by
  rw [← (Quotient.dgHomEquiv (I := I) (I.quotientFunctor.obj X)
    (I.quotientFunctor.obj Y) n).map_eq_zero_iff, I.dgHomEquiv_quotientFunctor_dgMap n f]
  exact Submodule.Quotient.mk_eq_zero (I.hom X Y n)

/-- Two degree-`n` morphisms have the same image under `I.quotientFunctor.dgMap n` if and only if
their difference lies in `I.hom X Y n`. -/
theorem quotientFunctor_dgMap_eq_iff (I : DGMorphismIdeal R C) {X Y : C} {n : ℤ}
    {f g : DGHom R n X Y} :
    I.quotientFunctor.dgMap n f = I.quotientFunctor.dgMap n g ↔ f - g ∈ I.hom X Y n := by
  rw [← sub_eq_zero, ← map_sub, quotientFunctor_dgMap_eq_zero_iff]

/-- The kernel ideal of the canonical quotient functor `I.quotientFunctor` is `I`. -/
@[simp] theorem dgKerIdeal_quotientFunctor (I : DGMorphismIdeal R C) :
    I.quotientFunctor.dgKerIdeal = I := by
  rw [eq_iff_forall_mem]; intro X Y n f
  rw [EnrichedFunctor.mem_dgKerIdeal_hom, quotientFunctor_dgMap_eq_zero_iff]

/-- `I.quotientFunctor.mapDGHomotopyCategory` is essentially surjective. -/
instance essSurj_mapDGHomotopyCategory_quotientFunctor (I : DGMorphismIdeal R C) :
    I.quotientFunctor.mapDGHomotopyCategory.EssSurj where
  mem_essImage Y := ⟨DGHomotopyCategory.of R (DGHomotopyCategory.underlying R Y).obj,
    ⟨eqToIso (by apply DGHomotopyCategory.ext; ext; rfl)⟩⟩

/-- The canonical short complex `I.homComplex X Y ⟶ dgHomComplex R X Y ⟶ dgHomComplex R ⟨X⟩ ⟨Y⟩`. -/
noncomputable abbrev homShortComplex (I : DGMorphismIdeal R C) (X Y : C) :
    ShortComplex (CochainComplex (ModuleCat.{v} R) ℤ) :=
  ShortComplex.mk (I.homComplexIncl X Y) (I.quotientFunctor.map X Y) <| by
    ext n f
    change ((I.quotientFunctor.map X Y).f n).hom (((I.homComplexIncl X Y).f n).hom f) = 0
    rw [I.homComplexIncl_f_apply, ← I.quotientFunctor.dgMap_apply]
    exact (I.quotientFunctor_dgMap_eq_zero_iff).mpr (I.homComplexXEquiv X Y n f).2

/-- For every `X, Y : C`, `0 → I.homComplex X Y → dgHomComplex R X Y → dgHomComplex R ⟨X⟩ ⟨Y⟩ → 0`
is short exact in `CochainComplex (ModuleCat R) ℤ`. -/
theorem homShortComplex_shortExact (I : DGMorphismIdeal R C) (X Y : C) :
    (I.homShortComplex X Y).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    { mono_f := I.mono_homComplexIncl_f X Y n, epi_g := I.epi_quotientFunctor_map_f X Y n
      exact := (ShortComplex.moduleCat_exact_iff _).mpr fun f hf ↦ ?_ }
  have hf_mem := (I.quotientFunctor_dgMap_eq_zero_iff).mp
    ((I.quotientFunctor.dgMap_apply f).trans hf)
  exact ⟨(I.homComplexXEquiv X Y n).symm ⟨f, hf_mem⟩, rfl⟩
section Universal
variable {D : Type u₂} [DGCategory R D]
/-- Inclusion of `I.hom X Y n` in `LinearMap.ker (F.dgMap n)` when `I ≤ F.dgKerIdeal`. -/
theorem hom_le_ker_dgMap (I : DGMorphismIdeal R C)
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (hF : I ≤ F.dgKerIdeal) (X Y : C) (n : ℤ) :
    I.hom X Y n ≤ LinearMap.ker (F.dgMap (X := X) (Y := Y) n) := fun f hf ↦ by
  rw [LinearMap.mem_ker, ← EnrichedFunctor.mem_dgKerIdeal_hom]; exact hF X Y n hf

/-- Homogeneous lifted map on `I.Quotient` induced by `F` when `I ≤ F.dgKerIdeal`. -/
noncomputable def quotientLiftDGMap (I : DGMorphismIdeal R C)
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (hF : I ≤ F.dgKerIdeal) {X Y : I.Quotient} (n : ℤ) :
    DGHom R n X Y →ₗ[R] DGHom R n (F.obj X.obj) (F.obj Y.obj) :=
  ((I.hom X.obj Y.obj n).liftQ (F.dgMap n)
    (I.hom_le_ker_dgMap F hF X.obj Y.obj n)).comp (Quotient.dgHomEquiv X Y n).toLinearMap

/-- `I.quotientLiftDGMap` commutes with `dgDifferential`. -/
theorem quotientLiftDGMap_dgDifferential (I : DGMorphismIdeal R C)
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (hF : I ≤ F.dgKerIdeal) {X Y : I.Quotient} (n : ℤ) (f : DGHom R n X Y) :
    I.quotientLiftDGMap F hF (n + 1) (dgDifferential R n f) =
      dgDifferential R n (I.quotientLiftDGMap F hF n f) := by
  obtain ⟨f₀, hf₀⟩ := Submodule.Quotient.mk_surjective _ (Quotient.dgHomEquiv X Y n f)
  have hf : f = (Quotient.dgHomEquiv X Y n).symm (Submodule.Quotient.mk f₀) :=
    (Quotient.dgHomEquiv X Y n).injective (hf₀.symm.trans (LinearEquiv.apply_symm_apply _ _).symm)
  rw [hf, quotientLiftDGMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Quotient.dgHomEquiv_dgDifferential, quotientLiftDGMap, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, Submodule.liftQ_apply,
    Submodule.liftQ_apply, F.dgMap_dgDifferential]

/-- `I.quotientLiftDGMap` preserves identities. -/
theorem quotientLiftDGMap_dgId (I : DGMorphismIdeal R C)
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (hF : I ≤ F.dgKerIdeal) (X : I.Quotient) :
    I.quotientLiftDGMap F hF 0 (dgId R X) = dgId R (F.obj X.obj) := by
  rw [quotientLiftDGMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Quotient.dgHomEquiv_dgId, Submodule.liftQ_apply, F.dgMap_dgId]

/-- `I.quotientLiftDGMap` preserves homogeneous composition `dgComp`. -/
theorem quotientLiftDGMap_dgComp (I : DGMorphismIdeal R C)
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (hF : I ≤ F.dgKerIdeal) {X Y Z : I.Quotient} {p q n : ℤ}
    (f : DGHom R p X Y) (g : DGHom R q Y Z) (h : p + q = n) :
    I.quotientLiftDGMap F hF n (dgComp R f g h) =
      dgComp R (I.quotientLiftDGMap F hF p f) (I.quotientLiftDGMap F hF q g) h := by
  obtain ⟨f₀, hf₀⟩ := Submodule.Quotient.mk_surjective _ (Quotient.dgHomEquiv X Y p f)
  obtain ⟨g₀, hg₀⟩ := Submodule.Quotient.mk_surjective _ (Quotient.dgHomEquiv Y Z q g)
  have hf : f = (Quotient.dgHomEquiv X Y p).symm (Submodule.Quotient.mk f₀) :=
    (Quotient.dgHomEquiv X Y p).injective (hf₀.symm.trans (LinearEquiv.apply_symm_apply _ _).symm)
  have hg : g = (Quotient.dgHomEquiv Y Z q).symm (Submodule.Quotient.mk g₀) :=
    (Quotient.dgHomEquiv Y Z q).injective (hg₀.symm.trans (LinearEquiv.apply_symm_apply _ _).symm)
  simp only [hf, hg, quotientLiftDGMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, Quotient.dgHomEquiv_dgComp, Submodule.liftQ_apply, F.dgMap_dgComp]

/-- Universal quotient lift `I.quotientLift F hF : I.Quotient → D` when `I ≤ F.dgKerIdeal`. -/
noncomputable def quotientLift (I : DGMorphismIdeal R C)
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) (hF : I ≤ F.dgKerIdeal) :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) I.Quotient D :=
  EnrichedFunctor.ofDGMap (fun X : I.Quotient ↦ F.obj X.obj)
    (fun {X Y} n ↦ I.quotientLiftDGMap F hF (X := X) (Y := Y) n)
    (I.quotientLiftDGMap_dgDifferential F hF) (I.quotientLiftDGMap_dgId F hF)
    (I.quotientLiftDGMap_dgComp F hF)

/-- `I.quotientLift F hF` acts on objects as `F.obj X.obj`. -/
@[simp, grind =] theorem quotientLift_obj (I : DGMorphismIdeal R C)
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (hF : I ≤ F.dgKerIdeal) (X : I.Quotient) : (I.quotientLift F hF).obj X = F.obj X.obj := rfl

/-- `(I.quotientLift F hF).dgMap n` composed with `I.quotientFunctor.dgMap n` equals `F.dgMap n`. -/
@[simp↓, grind =] theorem quotientLift_dgMap_quotientFunctor_dgMap (I : DGMorphismIdeal R C)
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (hF : I ≤ F.dgKerIdeal) {X Y : C} (n : ℤ) (f : DGHom R n X Y) :
    (I.quotientLift F hF).dgMap n (I.quotientFunctor.dgMap n f) = F.dgMap n f := by
  refine (EnrichedFunctor.dgMap_ofDGMap _ _ _ _ _ n (I.quotientFunctor.dgMap n f)).trans ?_
  rw [quotientLiftDGMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    I.dgHomEquiv_quotientFunctor_dgMap n f]
  exact Submodule.liftQ_apply (I.hom X Y n) (F.dgMap n) f

/-- Composing `I.quotientFunctor` with `I.quotientLift F hF` recovers `F` strictly. -/
@[simp] theorem quotientFunctor_comp_quotientLift (I : DGMorphismIdeal R C)
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) (hF : I ≤ F.dgKerIdeal) :
    I.quotientFunctor.comp (CochainComplex (ModuleCat.{v} R) ℤ) (I.quotientLift F hF) = F := by
  have hobj : ∀ X : C,
      (I.quotientFunctor.comp (CochainComplex (ModuleCat.{v} R) ℤ) (I.quotientLift F hF)).obj X =
        F.obj X := fun _ ↦ rfl
  refine EnrichedFunctor.ext (V := CochainComplex (ModuleCat.{v} R) ℤ) hobj fun X Y ↦ ?_
  ext n f
  have h1 : (((I.quotientFunctor.comp (CochainComplex (ModuleCat.{v} R) ℤ)
      (I.quotientLift F hF)).map X Y ≫ eqToHom (by rw [hobj, hobj])).f n).hom f =
      ((I.quotientFunctor.comp (CochainComplex (ModuleCat.{v} R) ℤ)
        (I.quotientLift F hF)).dgMap n) f := by
    rw [eqToHom_refl, Category.comp_id]; exact (EnrichedFunctor.dgMap_apply _ f).symm
  exact h1.trans <| (EnrichedFunctor.comp_dgMap I.quotientFunctor (I.quotientLift F hF) f).trans
    ((I.quotientLift_dgMap_quotientFunctor_dgMap F hF n f).trans (F.dgMap_apply f))

/-- Uniqueness of the descended differential graded functor on `I.Quotient`. -/
theorem quotientLift_unique (I : DGMorphismIdeal R C)
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) (hF : I ≤ F.dgKerIdeal)
    {G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) I.Quotient D}
    (hG : I.quotientFunctor.comp (CochainComplex (ModuleCat.{v} R) ℤ) G = F) :
    G = I.quotientLift F hF := by
  subst hG
  have hobj : ∀ X : I.Quotient, G.obj X =
      (I.quotientLift (I.quotientFunctor.comp (CochainComplex (ModuleCat.{v} R) ℤ) G) hF).obj X :=
    fun _ ↦ rfl
  refine EnrichedFunctor.ext (V := CochainComplex (ModuleCat.{v} R) ℤ) hobj fun X Y ↦ ?_
  ext n x; rcases X with ⟨X⟩; rcases Y with ⟨Y⟩
  obtain ⟨f, rfl⟩ := I.quotientFunctor_dgMap_surjective X Y n x
  have h1 : ((G.map (I.quotientFunctor.obj X) (I.quotientFunctor.obj Y) ≫
      eqToHom (by rw [hobj, hobj])).f n).hom (I.quotientFunctor.dgMap n f) =
      G.dgMap n (I.quotientFunctor.dgMap n f) := by
    rw [eqToHom_refl, Category.comp_id]; exact (G.dgMap_apply _).symm
  exact h1.trans <| (EnrichedFunctor.comp_dgMap I.quotientFunctor G f).symm.trans <|
    (I.quotientLift_dgMap_quotientFunctor_dgMap _ hF n f).symm.trans
      ((I.quotientLift _ hF).dgMap_apply (I.quotientFunctor.dgMap n f))

/-- Universal factorization with existence and uniqueness (`∃!`) for `I.Quotient`. -/
theorem existsUnique_quotientFunctor_comp (I : DGMorphismIdeal R C)
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) (hF : I ≤ F.dgKerIdeal) :
    ∃! G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) I.Quotient D,
      I.quotientFunctor.comp (CochainComplex (ModuleCat.{v} R) ℤ) G = F :=
  ⟨I.quotientLift F hF, I.quotientFunctor_comp_quotientLift F hF,
    fun _ hG ↦ I.quotientLift_unique F hF hG⟩

/-- `F` factors through `I.quotientFunctor` if and only if `I ≤ F.dgKerIdeal`. -/
theorem le_dgKerIdeal_iff_exists_quotientFunctor_comp (I : DGMorphismIdeal R C)
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    I ≤ F.dgKerIdeal ↔ ∃ G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) I.Quotient D,
      I.quotientFunctor.comp (CochainComplex (ModuleCat.{v} R) ℤ) G = F := by
  refine ⟨fun hF ↦ ⟨I.quotientLift F hF, I.quotientFunctor_comp_quotientLift F hF⟩, ?_⟩
  rintro ⟨G, rfl⟩ X Y n f hf
  rw [EnrichedFunctor.mem_dgKerIdeal_hom, EnrichedFunctor.comp_dgMap,
    (I.quotientFunctor_dgMap_eq_zero_iff).mpr hf, map_zero]; rfl

/-- Universal property equivalence for `I.Quotient`: differential graded functors `I.Quotient → D`
correspond bijectively via `I.quotientFunctor` to functors `C → D` with `I ≤ F.dgKerIdeal`. -/
noncomputable def quotientLiftEquiv (I : DGMorphismIdeal R C) :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) I.Quotient D ≃
      {F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D // I ≤ F.dgKerIdeal} where
  toFun G := ⟨I.quotientFunctor.comp (CochainComplex (ModuleCat.{v} R) ℤ) G,
    (I.le_dgKerIdeal_iff_exists_quotientFunctor_comp _).mpr ⟨G, rfl⟩⟩
  invFun F := I.quotientLift F.1 F.2
  left_inv _ := (I.quotientLift_unique _ _ rfl).symm
  right_inv F := Subtype.ext (I.quotientFunctor_comp_quotientLift F.1 F.2)

/-- Forward map of `I.quotientLiftEquiv` precomposes with `I.quotientFunctor`. -/
@[simp, grind =] theorem quotientLiftEquiv_apply (I : DGMorphismIdeal R C)
    (G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) I.Quotient D) :
    (I.quotientLiftEquiv G).1 =
      I.quotientFunctor.comp (CochainComplex (ModuleCat.{v} R) ℤ) G := rfl

/-- Inverse map of `I.quotientLiftEquiv` forms `I.quotientLift F.1 F.2`. -/
@[simp, grind =] theorem quotientLiftEquiv_symm_apply (I : DGMorphismIdeal R C)
    (F : {F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D // I ≤ F.dgKerIdeal}) :
    I.quotientLiftEquiv.symm F = I.quotientLift F.1 F.2 := rfl

/-- Explicit kernel formula for `I.quotientLift F hF`: under `Quotient.dgHomEquiv`, the degree-`n`
kernel submodule at `(⟨X⟩, ⟨Y⟩)` equals `(F.dgKerIdeal.hom X Y n).map (I.hom X Y n).mkQ`. -/
theorem dgKerIdeal_quotientLift_hom (I : DGMorphismIdeal R C)
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (hF : I ≤ F.dgKerIdeal) (X Y : C) (n : ℤ) :
    ((I.quotientLift F hF).dgKerIdeal.hom ⟨X⟩ ⟨Y⟩ n).map
        (Quotient.dgHomEquiv (I := I) ⟨X⟩ ⟨Y⟩ n).toLinearMap =
      (F.dgKerIdeal.hom X Y n).map (I.hom X Y n).mkQ := by
  ext q; obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [Submodule.mem_map, EnrichedFunctor.mem_dgKerIdeal_hom, Submodule.mkQ_apply]
  refine ⟨fun ⟨x, hx, hxq⟩ ↦ ?_, fun ⟨g, hg, hgf⟩ ↦ ?_⟩
  · have hx_eq := (Quotient.dgHomEquiv (I := I) ⟨X⟩ ⟨Y⟩ n).injective
      (hxq.trans (I.dgHomEquiv_quotientFunctor_dgMap n f).symm)
    exact ⟨f, by rw [← I.quotientLift_dgMap_quotientFunctor_dgMap F hF n f]; exact hx_eq ▸ hx, rfl⟩
  · exact ⟨I.quotientFunctor.dgMap n g,
      (I.quotientLift_dgMap_quotientFunctor_dgMap F hF n g).trans hg,
      (I.dgHomEquiv_quotientFunctor_dgMap n g).trans hgf⟩
end Universal

end Quotient

end DGMorphismIdeal

end TauCeti

namespace CategoryTheory.EnrichedFunctor
open TauCeti
variable {R : Type v} [CommRing R] {C : Type u₁} {D : Type u₂}
  [DGCategory R C] [DGCategory R D]
/-- **First Isomorphism Criterion (injectivity)**: descending `F` modulo `F.dgKerIdeal` is
injective on homogeneous morphisms in every degree. -/
theorem dgMap_quotientLift_dgKerIdeal_injective
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (X Y : F.dgKerIdeal.Quotient) (n : ℤ) :
    Function.Injective ((F.dgKerIdeal.quotientLift F le_rfl).dgMap (X := X) (Y := Y) n) := by
  rcases X with ⟨X⟩; rcases Y with ⟨Y⟩; rw [injective_iff_map_eq_zero]; intro x hx
  obtain ⟨f, rfl⟩ := F.dgKerIdeal.quotientFunctor_dgMap_surjective X Y n x
  exact (F.dgKerIdeal.quotientFunctor_dgMap_eq_zero_iff).mpr
    ((F.dgKerIdeal.quotientLift_dgMap_quotientFunctor_dgMap F le_rfl n f).symm.trans hx)

/-- **First Isomorphism Criterion (surjectivity)**: `(F.dgKerIdeal.quotientLift F le_rfl).dgMap n`
is surjective whenever `F.dgMap n` is surjective. -/
theorem dgMap_quotientLift_dgKerIdeal_surjective
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    {X Y : C} {n : ℤ} (hsurj : Function.Surjective (F.dgMap (X := X) (Y := Y) n)) :
    Function.Surjective ((F.dgKerIdeal.quotientLift F le_rfl).dgMap (X := ⟨X⟩) (Y := ⟨Y⟩) n) := by
  intro g; obtain ⟨f, rfl⟩ := hsurj g
  exact ⟨F.dgKerIdeal.quotientFunctor.dgMap n f,
    F.dgKerIdeal.quotientLift_dgMap_quotientFunctor_dgMap F le_rfl n f⟩

/-- **First Isomorphism Criterion (cochain complex isomorphism)**: if `F.dgMap n` is surjective for
all `X, Y : C` and `n : ℤ`, then `(F.dgKerIdeal.quotientLift F le_rfl).map X Y` is an isomorphism in
`CochainComplex (ModuleCat R) ℤ` for all `X, Y : F.dgKerIdeal.Quotient`. -/
theorem isIso_quotientLift_dgKerIdeal_map_of_surjective
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (hsurj : ∀ (X Y : C) (n : ℤ), Function.Surjective (F.dgMap (X := X) (Y := Y) n))
    (X Y : F.dgKerIdeal.Quotient) :
    IsIso ((F.dgKerIdeal.quotientLift F le_rfl).map X Y) := by
  have hcomp : ∀ n : ℤ, IsIso (((F.dgKerIdeal.quotientLift F le_rfl).map X Y).f n) := fun n ↦ by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun x y hxy ↦ F.dgMap_quotientLift_dgKerIdeal_injective X Y n ?_, fun z ↦ ?_⟩
    · exact ((F.dgKerIdeal.quotientLift F le_rfl).dgMap_apply x).trans
        (hxy.trans ((F.dgKerIdeal.quotientLift F le_rfl).dgMap_apply y).symm)
    · rcases X with ⟨X⟩; rcases Y with ⟨Y⟩
      obtain ⟨a, ha⟩ := F.dgMap_quotientLift_dgKerIdeal_surjective (hsurj X Y n) z
      exact ⟨a, ((F.dgKerIdeal.quotientLift F le_rfl).dgMap_apply a).symm.trans ha⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Under degreewise surjectivity of `F.dgMap`, `F.dgKerIdeal.quotientLift F le_rfl` is quasi-fully
faithful. -/
theorem isQuasiFullyFaithful_quotientLift_dgKerIdeal_of_surjective
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (hsurj : ∀ (X Y : C) (n : ℤ), Function.Surjective (F.dgMap (X := X) (Y := Y) n)) :
    (F.dgKerIdeal.quotientLift F le_rfl).IsQuasiFullyFaithful :=
  isQuasiFullyFaithful_of_isIso_map (F.isIso_quotientLift_dgKerIdeal_map_of_surjective hsurj)

/-- Under degreewise surjectivity of `F.dgMap` and essential surjectivity of `H⁰(F)`, the descended
functor `F.dgKerIdeal.quotientLift F le_rfl` is a quasi-equivalence. -/
theorem isQuasiEquivalence_quotientLift_dgKerIdeal_of_surjective
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (hsurj : ∀ (X Y : C) (n : ℤ), Function.Surjective (F.dgMap (X := X) (Y := Y) n))
    (hess : F.mapDGHomotopyCategory.EssSurj) :
    (F.dgKerIdeal.quotientLift F le_rfl).IsQuasiEquivalence := by
  rw [isQuasiEquivalence_iff_isQuasiFullyFaithful_and_essSurj]
  refine ⟨F.isQuasiFullyFaithful_quotientLift_dgKerIdeal_of_surjective hsurj, ⟨fun Y ↦ ?_⟩⟩
  obtain ⟨X, ⟨e⟩⟩ := hess.mem_essImage Y
  refine ⟨DGHomotopyCategory.of R ⟨DGHomotopyCategory.underlying R X⟩, ⟨?_⟩⟩
  have hobj : (F.dgKerIdeal.quotientLift F le_rfl).mapDGHomotopyCategory.obj
      (DGHomotopyCategory.of R ⟨DGHomotopyCategory.underlying R X⟩) =
      F.mapDGHomotopyCategory.obj X := by
    rw [mapDGHomotopyCategory_obj_of, DGMorphismIdeal.quotientLift_obj]
    conv_rhs => rw [← DGHomotopyCategory.of_underlying R X, mapDGHomotopyCategory_obj_of]
  exact eqToIso hobj ≪≫ e
end CategoryTheory.EnrichedFunctor
