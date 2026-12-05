module

public import PaperLib.AlgebraicGeometry.DerivedCategory.CoherentSubcategory
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Real.Cardinality

/-!
# Scheme Isomorphisms, `K`-Linear Module Categories, and Bounded Derived Equivalence

proved under standard Lean axioms foundational bridge between scheme isomorphisms over `Spec K`,
birational equivalence
(`Scheme.BirationalOver`), `K`-linear enrichment of `X.Modules`, `K`-linear triangulated
equivalences of bounded coherent derived categories `Dᵇ_fp(X) ≌ Dᵇ_fp(Y)`, and complex scheme
fibers.

## Main declarations

* `AlgebraicGeometry.AreSchemesIsoOver` with `areSchemesIsoOver_iff`, equivalence lemmas (`refl`,
  `symm`, `trans`), `AreSchemesIsoOver.birationalOver`, and non-vacuity witness
  `AlgebraicGeometry.not_areSchemesIsoOver_spec_prod`.
* `AlgebraicGeometry.Scheme.Modules.structureSectionHom`,
  `AlgebraicGeometry.Scheme.Modules.instLinearModulesOverSpec`,
  `AlgebraicGeometry.Scheme.Modules.smul_hom_app_apply`, and
  `AlgebraicGeometry.Scheme.Modules.restrictFunctor_linear_of_isOver`.
* `AlgebraicGeometry.AreDerivedEquivOver` with `areDerivedEquivOver_def`, equivalence lemmas
  (`refl`, `symm`, `trans`), and `AreSchemesIsoOver.areDerivedEquivOver`.
* `AlgebraicGeometry.ComplexPoint`, `AlgebraicGeometry.schemeFiber`,
  `AlgebraicGeometry.schemeFiber_def`, `AlgebraicGeometry.instOverSpecComplexSchemeFiber`, and
  `AlgebraicGeometry.uncountable_complexPoint_affineLine`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Two `K`-schemes `X` and `Y` are isomorphic over `Spec K`. -/
def AreSchemesIsoOver (K : Type u) [Field K] (X Y : Scheme.{u})
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] : Prop :=
  ∃ e : X ≅ Y, e.hom ≫ (Y ↘ Spec (.of K)) = (X ↘ Spec (.of K))

/-- Unfolding characterization of `AreSchemesIsoOver K X Y`. -/
@[grind =] theorem areSchemesIsoOver_iff (K : Type u) [Field K] (X Y : Scheme.{u})
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] :
    AreSchemesIsoOver K X Y ↔ ∃ e : X ≅ Y, e.hom ≫ (Y ↘ Spec (.of K)) = (X ↘ Spec (.of K)) :=
  Iff.rfl

/-- Reflexivity of scheme isomorphism over `Spec K`. -/
theorem AreSchemesIsoOver.refl (K : Type u) [Field K] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of K))] : AreSchemesIsoOver K X X := ⟨Iso.refl X, Category.id_comp _⟩

/-- Symmetry of scheme isomorphism over `Spec K`. -/
theorem AreSchemesIsoOver.symm {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (h : AreSchemesIsoOver K X Y) :
    AreSchemesIsoOver K Y X := let ⟨e, he⟩ := h; ⟨e.symm, by rw [Iso.symm_hom, Iso.inv_comp_eq, he]⟩

/-- Transitivity of scheme isomorphism over `Spec K`. -/
theorem AreSchemesIsoOver.trans {K : Type u} [Field K] {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] [Scheme.Over Z (Spec (.of K))]
    (h₁ : AreSchemesIsoOver K X Y) (h₂ : AreSchemesIsoOver K Y Z) : AreSchemesIsoOver K X Z :=
  let ⟨e₁, he₁⟩ := h₁; let ⟨e₂, he₂⟩ := h₂
  ⟨e₁ ≪≫ e₂, by rw [Iso.trans_hom, Category.assoc, he₂, he₁]⟩

/-- Isomorphic `K`-schemes are birational over `Spec K` (`Scheme.BirationalOver`). -/
theorem AreSchemesIsoOver.birationalOver {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (h : AreSchemesIsoOver K X Y) :
    Scheme.BirationalOver (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) := by
  rcases h with ⟨e, he⟩; refine ⟨Scheme.PartialIso.ofIso e, ?_⟩
  change (X.topIso.hom ≫ e.hom ≫ Y.topIso.inv) ≫ (⊤ : Y.Opens).ι ≫ (Y ↘ Spec (.of K)) =
    (⊤ : X.Opens).ι ≫ (X ↘ Spec (.of K))
  rw [Category.assoc, Category.assoc, ← Category.assoc Y.topIso.inv,
    show Y.topIso.inv ≫ (⊤ : Y.Opens).ι = 𝟙 Y from Y.topIso.inv_hom_id, Category.id_comp, he]; rfl

/-- **Under standard Lean axioms, non-vacuity witness**: `Spec K` and `Spec (K × K)` are not
isomorphic over `Spec K`
for any field `K`. -/
theorem not_areSchemesIsoOver_spec_prod (K : Type u) [Field K] :
    let X : Scheme.{u} := Spec (.of (K × K))
    let _ : Scheme.Over X (Spec (.of K)) :=
      ⟨Spec.map (CommRingCat.ofHom (RingHom.prod (RingHom.id K) (RingHom.id K)))⟩
    ¬ AreSchemesIsoOver K (Spec (.of K)) X := by
  intro X _ ⟨e, _⟩
  let φ : CommRingCat.of (K × K) ⟶ CommRingCat.of K :=
    (Scheme.ΓSpecIso (.of (K × K))).inv ≫ e.hom.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom
  let ψ : CommRingCat.of K ⟶ CommRingCat.of (K × K) :=
    (Scheme.ΓSpecIso (.of K)).inv ≫ e.inv.appTop ≫ (Scheme.ΓSpecIso (.of (K × K))).hom
  have hφψ : φ ≫ ψ = 𝟙 (CommRingCat.of (K × K)) := by
    have happ : e.hom.appTop ≫ e.inv.appTop = 𝟙 Γ(X, ⊤) := by
      rw [← Scheme.Hom.comp_appTop, e.inv_hom_id]; rfl
    simp only [φ, ψ, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc e.hom.appTop, happ, Category.id_comp, Iso.inv_hom_id]
  have hmul : φ.hom (1, 0) * φ.hom (0, 1) = 0 := by
    rw [← map_mul, show ((1, 0) : K × K) * (0, 1) = 0 from Prod.ext (mul_zero 1) (zero_mul 1),
      map_zero]
  rcases mul_eq_zero.mp hmul with h | h
  · have h1 : (1, (0 : K)) = (0, 0) := by
      have h' := congrArg (fun f : CommRingCat.of (K × K) ⟶ CommRingCat.of (K × K) ↦ f.hom (1, 0))
        hφψ
      simpa [CommRingCat.hom_comp, h] using h'.symm
    exact one_ne_zero (congrArg Prod.fst h1)
  · have h2 : ((0 : K), 1) = (0, 0) := by
      have h' := congrArg (fun f : CommRingCat.of (K × K) ⟶ CommRingCat.of (K × K) ↦ f.hom (0, 1))
        hφψ
      simpa [CommRingCat.hom_comp, h] using h'.symm
    exact one_ne_zero (congrArg Prod.snd h2)

namespace Scheme.Modules

/-- Canonical structure ring map `K ⟶ Γ(X, U)` for a `K`-scheme `X` and open `U : X.Opens`. -/
noncomputable def structureSectionHom (K : Type u) [Field K] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of K))] (U : X.Opens) : CommRingCat.of K ⟶ Γ(X, U) :=
  (Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫ X.presheaf.map (homOfLE le_top).op

private lemma structureSectionHom_comp_map {K : Type u} [Field K] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] {U V : X.Opens} (i : Opposite.op V ⟶ Opposite.op U) :
    structureSectionHom K X V ≫ X.presheaf.map i = structureSectionHom K X U := by
  simp only [structureSectionHom, Category.assoc, ← Functor.map_comp]; rfl

/-- Canonical `K`-linear enrichment of `X.Modules` induced by `X ↘ Spec (.of K)`. -/
noncomputable instance instLinearModulesOverSpec (K : Type u) [Field K] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of K))] : CategoryTheory.Linear K X.Modules where
  homModule M N :=
    let mkSmul {R : CommRingCat.{u}} {A B : ModuleCat.{u} (RingCat.of R)}
        (r : R) (f : A ⟶ B) : A ⟶ B :=
      ModuleCat.ofHom
        { toFun := fun x ↦ r • f x, map_add' := fun _ _ ↦ by rw [f.hom.map_add, smul_add]
          map_smul' := fun s x ↦ by
            change r • f (s • x) = s • (r • f x); rw [f.hom.map_smul, smul_comm] }
    let smulHom (c : K) (φ : M ⟶ N) : M ⟶ N :=
      ⟨{ app U := mkSmul (R := Γ(X, U.unop)) (structureSectionHom K X U.unop c) (φ.val.app U)
         naturality {U V} f := by
          ext x
          let rU : X.ringCatSheaf.obj.obj U := structureSectionHom K X U.unop c
          let rV : X.ringCatSheaf.obj.obj V := structureSectionHom K X V.unop c
          have hres : X.ringCatSheaf.obj.map f rU = rV := congrArg
            (fun g : CommRingCat.of K ⟶ Γ(X, V.unop) ↦ g c) (structureSectionHom_comp_map f)
          change rV • φ.val.app V (M.val.map f x) = N.val.map f (rU • φ.val.app U x)
          rw [PresheafOfModules.naturality_apply φ.val f x,
            N.val.map_smul f rU (φ.val.app U x), hres]; rfl }⟩
    { smul := smulHom
      one_smul φ := hom_ext _ _ fun U ↦ by
        ext x; change (structureSectionHom K X U 1) • φ.app U x = _; rw [map_one, one_smul]
      mul_smul c₁ c₂ φ := hom_ext _ _ fun U ↦ by
        ext x; change (structureSectionHom K X U (c₁ * c₂)) • φ.app U x = _
        rw [map_mul, mul_smul]; rfl
      smul_zero c := hom_ext _ _ fun U ↦ by
        ext x; change (structureSectionHom K X U c) • (0 : Γ(N, U)) = 0; exact smul_zero _
      smul_add c φ₁ φ₂ := hom_ext _ _ fun U ↦ by
        ext x; change (structureSectionHom K X U c) • (φ₁.app U x + φ₂.app U x) = _
        exact smul_add _ _ _
      add_smul c₁ c₂ φ := hom_ext _ _ fun U ↦ by
        ext x; change (structureSectionHom K X U (c₁ + c₂)) • φ.app U x = _
        rw [map_add, add_smul]; rfl
      zero_smul φ := hom_ext _ _ fun U ↦ by
        ext x; change (structureSectionHom K X U 0) • φ.app U x = 0; rw [map_zero, zero_smul] }
  smul_comp _ _ _ c f g := hom_ext _ _ fun U ↦ by
    ext x; exact g.app_smul (structureSectionHom K X U c) (f.app U x)
  comp_smul _ _ _ f c g := hom_ext _ _ fun U ↦ by ext x; rfl

/-- Scalar action of `c : K` on sections of a morphism in `X.Modules`. -/
@[simp] theorem smul_hom_app_apply {K : Type u} [Field K] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] {M N : X.Modules} (c : K) (φ : M ⟶ N) (U : X.Opens)
    (x : Γ(M, U)) : (c • φ).app U x = (structureSectionHom K X U c) • φ.app U x := rfl

/-- Restriction of `𝒪`-modules along an open immersion over `Spec K` is a `K`-linear functor. -/
theorem restrictFunctor_linear_of_isOver {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    (f : X ⟶ Y) [IsOpenImmersion f] (hf : f ≫ (Y ↘ Spec (.of K)) = (X ↘ Spec (.of K))) :
    (restrictFunctor f).Linear K where
  map_smul {M N} φ c := hom_ext _ _ fun U ↦ by
    ext x
    change (structureSectionHom K Y (f ''ᵁ U) c) • φ.app (f ''ᵁ U) x =
      ((f.appIso U).inv (structureSectionHom K X U c)) • φ.app (f ''ᵁ U) x
    have hcomm : structureSectionHom K Y (f ''ᵁ U) ≫ (f.appIso U).hom =
        structureSectionHom K X U := by
      have happ : (Y ↘ Spec (.of K)).appTop ≫ f.app ⊤ = (X ↘ Spec (.of K)).appTop := by
        rw [← hf]; rfl
      simp only [structureSectionHom, Category.assoc]; congr 1
      rw [f.appIso_hom, ← Category.assoc (Y.presheaf.map _), f.naturality, Category.assoc,
        ← Functor.map_comp, ← Category.assoc, happ]; rfl
    have heq : structureSectionHom K X U ≫ (f.appIso U).inv = structureSectionHom K Y (f ''ᵁ U) :=
      by rw [← hcomm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hinv : (f.appIso U).inv (structureSectionHom K X U c) =
        structureSectionHom K Y (f ''ᵁ U) c :=
      congrArg (fun g : CommRingCat.of K ⟶ Γ(Y, f ''ᵁ U) ↦ g c) heq
    rw [hinv]

end Scheme.Modules

/-- Two locally-of-finite-type `K`-schemes are **bounded coherent derived equivalent over `K`**
if there exists a `K`-linear triangulated equivalence `Dᵇ_fp(X) ≌ Dᵇ_fp(Y)`. -/
def AreDerivedEquivOver (K : Type u) [Field K] (X Y : Scheme.{u})
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))] : Prop :=
  let _ := HasDerivedCategory.standard X.Modules; let _ := HasDerivedCategory.standard Y.Modules
  let _ := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  let _ := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  ∃ (E : (Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory ≌
         (Scheme.Modules.derivedFinitePresentationBounded Y).FullSubcategory)
    (_ : E.functor.CommShift ℤ), E.functor.Linear K ∧ E.functor.IsTriangulated

/-- Definitional unfolding of `AreDerivedEquivOver K X Y`. -/
theorem areDerivedEquivOver_def (K : Type u) [Field K] (X Y : Scheme.{u})
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))] :
    AreDerivedEquivOver K X Y =
      let _ := HasDerivedCategory.standard X.Modules; let _ := HasDerivedCategory.standard Y.Modules
      let _ := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
      let _ := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
      ∃ (E : (Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory ≌
             (Scheme.Modules.derivedFinitePresentationBounded Y).FullSubcategory)
        (_ : E.functor.CommShift ℤ), E.functor.Linear K ∧ E.functor.IsTriangulated := rfl

/-- Reflexivity of bounded coherent derived equivalence over `K`. -/
theorem AreDerivedEquivOver.refl (K : Type u) [Field K] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))] :
    AreDerivedEquivOver K X X := by
  let _ := HasDerivedCategory.standard X.Modules
  let _ := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  exact ⟨CategoryTheory.Equivalence.refl, Functor.CommShift.id _, ⟨fun _ _ ↦ rfl⟩, inferInstance⟩

/-- Symmetry of bounded coherent derived equivalence over `K`. -/
theorem AreDerivedEquivOver.symm {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (h : AreDerivedEquivOver K X Y) : AreDerivedEquivOver K Y X := by
  let _ := HasDerivedCategory.standard X.Modules; let _ := HasDerivedCategory.standard Y.Modules
  let _ := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  let _ := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  rcases h with ⟨E, _, _, _⟩
  let _ : E.inverse.CommShift ℤ := E.commShiftInverse ℤ
  have _ : E.CommShift ℤ := E.commShift_of_functor ℤ
  have _ : E.IsTriangulated := Equivalence.IsTriangulated.mk' E inferInstance
  exact ⟨E.symm, E.commShiftInverse ℤ, Equivalence.inverseLinear K E, inferInstance⟩

/-- Transitivity of bounded coherent derived equivalence over `K`. -/
theorem AreDerivedEquivOver.trans {K : Type u} [Field K] {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] [Scheme.Over Z (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    [LocallyOfFiniteType (Z ↘ Spec (.of K))]
    (h₁ : AreDerivedEquivOver K X Y) (h₂ : AreDerivedEquivOver K Y Z) :
    AreDerivedEquivOver K X Z := by
  let _ := HasDerivedCategory.standard X.Modules; let _ := HasDerivedCategory.standard Y.Modules
  let _ := HasDerivedCategory.standard Z.Modules
  let _ := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  let _ := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  let _ := LocallyOfFiniteType.isLocallyNoetherian (Z ↘ Spec (.of K))
  rcases h₁ with ⟨E₁, _, _, _⟩; rcases h₂ with ⟨E₂, _, _, _⟩
  exact ⟨E₁.trans E₂, Functor.CommShift.comp E₁.functor E₂.functor,
    inferInstanceAs ((E₁.functor ⋙ E₂.functor).Linear K),
    inferInstanceAs ((E₁.functor ⋙ E₂.functor).IsTriangulated)⟩

private noncomputable def isoDerivedEquiv {X Y : Scheme.{u}} (e : X ≅ Y)
    [HasDerivedCategory X.Modules] [HasDerivedCategory Y.Modules] :
    (Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory ≌
      (Scheme.Modules.derivedFinitePresentationBounded Y).FullSubcategory :=
  let RX := Scheme.Modules.restrictFunctor e.inv; let RY := Scheme.Modules.restrictFunctor e.hom
  let PX := Scheme.Modules.derivedFinitePresentationBounded X
  let PY := Scheme.Modules.derivedFinitePresentationBounded Y
  let F := PY.lift (PX.ι ⋙ RX.mapDerivedCategory) fun C ↦
    Scheme.Modules.derivedFinitePresentationBounded_restrictFunctor e.inv C.property
  let G := PX.lift (PY.ι ⋙ RY.mapDerivedCategory) fun C ↦
    Scheme.Modules.derivedFinitePresentationBounded_restrictFunctor e.hom C.property
  let liftIso {A B : Scheme.{u}} [HasDerivedCategory A.Modules] [HasDerivedCategory B.Modules]
      {F₁ F₂ : A.Modules ⥤ B.Modules} [F₁.Additive] [Limits.PreservesFiniteLimits F₁]
      [Limits.PreservesFiniteColimits F₁] [F₂.Additive] [Limits.PreservesFiniteLimits F₂]
      [Limits.PreservesFiniteColimits F₂] (α : F₁ ≅ F₂) :
      F₁.mapDerivedCategory ≅ F₂.mapDerivedCategory :=
    Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ _) _ _ _ _
      (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex α (.up ℤ)) DerivedCategory.Q)
  let ηD := Functor.mapDerivedCategoryCompIso RX RY ≪≫
    liftIso (Scheme.Modules.restrictFunctorInvCompHomIso e) ≪≫
    Functor.mapDerivedCategoryIdIso (C₁ := X.Modules)
  let εD := Functor.mapDerivedCategoryCompIso RY RX ≪≫
    liftIso (Scheme.Modules.restrictFunctorInvCompHomIso e.symm) ≪≫
    Functor.mapDerivedCategoryIdIso (C₁ := Y.Modules)
  CategoryTheory.Equivalence.mk F G
    (NatIso.ofComponents (fun C ↦ PX.isoMk (ηD.symm.app C.obj)) fun f ↦ by
      ext; exact ηD.symm.hom.naturality f.hom)
    (NatIso.ofComponents (fun C ↦ PY.isoMk (εD.app C.obj)) fun f ↦ by
      ext; exact εD.hom.naturality f.hom)

/-- **A `K`-isomorphism implies a `K`-linear triangulated derived equivalence (in Lean with standard
axioms)**. -/
theorem AreSchemesIsoOver.areDerivedEquivOver {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (h : AreSchemesIsoOver K X Y) : AreDerivedEquivOver K X Y := by
  rcases h with ⟨e, he⟩
  let _ := HasDerivedCategory.standard X.Modules; let _ := HasDerivedCategory.standard Y.Modules
  let _ := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  let _ := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  have _ : (Scheme.Modules.restrictFunctor e.inv).Linear K :=
    Scheme.Modules.restrictFunctor_linear_of_isOver e.inv (by rw [Iso.inv_comp_eq, he])
  let PX := Scheme.Modules.derivedFinitePresentationBounded X
  let PY := Scheme.Modules.derivedFinitePresentationBounded Y
  let F := PY.lift (PX.ι ⋙ (Scheme.Modules.restrictFunctor e.inv).mapDerivedCategory) fun C ↦
    Scheme.Modules.derivedFinitePresentationBounded_restrictFunctor e.inv C.property
  have hFlin : F.Linear K := ⟨fun f r ↦ by
    ext; exact (PX.ι ⋙ (Scheme.Modules.restrictFunctor e.inv).mapDerivedCategory).map_smul r f⟩
  exact ⟨isoDerivedEquiv e, Functor.CommShift.ofComp (PY.liftCompιIso _ _) ℤ, hFlin,
    inferInstanceAs (F.IsTriangulated)⟩

/-- A `ℂ`-rational point `b : Spec ℂ ⟶ B` of a `ℂ`-scheme `B`. -/
abbrev ComplexPoint (B : Scheme.{0}) [Scheme.Over B (Spec (.of ℂ))] : Type 0 :=
  { b : Spec (.of ℂ) ⟶ B // b ≫ (B ↘ Spec (.of ℂ)) = 𝟙 (Spec (.of ℂ)) }

/-- The scheme-theoretic fiber `𝒳_b := Limits.pullback f b` of `f : 𝒳 ⟶ B` over `b`. -/
noncomputable def schemeFiber {𝒳 B : Scheme.{0}} [Scheme.Over B (Spec (.of ℂ))] (f : 𝒳 ⟶ B)
    (b : ComplexPoint B) : Scheme.{0} := Limits.pullback f b.1

/-- Definitional unfolding of `schemeFiber f b` as `Limits.pullback f b.1`. -/
theorem schemeFiber_def {𝒳 B : Scheme.{0}} [Scheme.Over B (Spec (.of ℂ))] (f : 𝒳 ⟶ B)
    (b : ComplexPoint B) : schemeFiber f b = Limits.pullback f b.1 := rfl

/-- Canonical `Spec ℂ`-scheme structure on `schemeFiber f b` via the second pullback projection. -/
noncomputable instance instOverSpecComplexSchemeFiber {𝒳 B : Scheme.{0}}
    [Scheme.Over B (Spec (.of ℂ))] (f : 𝒳 ⟶ B) (b : ComplexPoint B) :
    Scheme.Over (schemeFiber f b) (Spec (.of ℂ)) := ⟨Limits.pullback.snd f b.1⟩

/-- **Under standard Lean axioms, witness**: `𝔸¹_ℂ = Spec ℂ[X]` has uncountably many `ℂ`-points.
-/
theorem uncountable_complexPoint_affineLine :
    let A1 : Scheme.{0} := Spec (.of (Polynomial ℂ))
    let _ : Scheme.Over A1 (Spec (.of ℂ)) :=
      ⟨Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ))⟩
    Uncountable (ComplexPoint A1) := by
  intro A1 instO
  let emb : ℂ → ComplexPoint A1 := fun c ↦
    ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c)), by
      change Spec.map _ ≫ Spec.map _ = 𝟙 _
      rw [← Spec.map_comp, ← Spec.map_id]; congr 1; ext z; simp⟩
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  exact Function.Injective.uncountable (f := emb) fun c₁ c₂ h ↦ by
    simpa using RingHom.congr_fun
      (congrArg CommRingCat.Hom.hom (Spec.map_injective (congrArg Subtype.val h))) Polynomial.X

end AlgebraicGeometry
