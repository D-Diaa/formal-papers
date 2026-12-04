module

public import PaperLib.CategoryTheory.Galois.Correspondence

import Mathlib.GroupTheory.IndexNormal
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Intermediate Subgroup Quotients and Galois Closures in Galois Categories

This module develops the finite Galois theory of intermediate connected quotients of a Galois
object and the existence, uniqueness, normal-core characterization, and factorial degree bound for
Galois closures of connected objects in a Grothendieck Galois category
(`CategoryTheory.GaloisCategory`), building on
`PaperLib.CategoryTheory.Galois.{Basic,Correspondence}`:

1. **Relative automorphism groups, categorical subgroup quotients, and Galois closures**:
   `relAut f ≤ Aut A`, finiteness of hom-sets and automorphism groups in any Galois category,
   categorical quotients `galoisQuotient A H` with projection `galoisQuotientProj A H`, universal
   descent `galoisQuotientDesc`, and the domination predicate `IsGaloisClosure p`.
2. **Finite Galois theory of intermediate covers**:
   free and transitive fiber action (`relAutFiberEquiv`), degree/index formulas
   `card_relAut_mul_degree` and `index_relAut_eq_degree`, canonical quotient isomorphism
   `galoisQuotientRelAutIso : galoisQuotient A (relAut f) ≅ B`, normality criterion
   `isGalois_iff_relAut_normal`, quotient group isomorphism `quotientRelAutMulEquivAut`, and
   subgroup recovery `degree_galoisQuotient`, `relAut_galoisQuotientProj`, and
   `isGalois_galoisQuotient_iff_normal`.
3. **Galois closures via open normal cores and Poincaré's factorial bound**:
   `openNormalCore U : OpenNormalSubgroup G`, normal-core characterizations
   `isGaloisClosure_iff_galoisKernel_eq_normalCore` and
   `isGaloisClosure_iff_openStabilizer_eq_normalCore`, canonical `galoisClosure X` and
   `galoisClosureProj X`, unpointed and pointed uniqueness (`exists_iso_over`,
   `existsUnique_iso_over`), and degree bounds `degree_dvd` and `degree_dvd_factorial`.
4. **Domain-authentic `[Nontrivial]` $S_3$ witnesses**:
   `regToStdPermThreeHom : regPermThreeAction ⟶ stdPermThreeAction` (`σ ↦ σ 0`) attaining the sharp
   bound `6 = 3!`, alongside non-Galois and non-minimal negative witnesses.

## Main declarations

- `PreGaloisCategory.relAut`, `PreGaloisCategory.galoisQuotient`,
  `PreGaloisCategory.galoisQuotientProj`, `PreGaloisCategory.galoisQuotientDesc`,
  `PreGaloisCategory.IsGaloisClosure`
- `PreGaloisCategory.relAutFiberEquiv`, `PreGaloisCategory.card_relAut_mul_degree`,
  `PreGaloisCategory.index_relAut_eq_degree`, `PreGaloisCategory.galoisQuotientRelAutHom`,
  `PreGaloisCategory.galoisQuotientRelAutIso`, `PreGaloisCategory.isGalois_iff_relAut_normal`,
  `PreGaloisCategory.ker_autMapHom_eq_relAut`, `PreGaloisCategory.quotientRelAutMulEquivAut`
- `PreGaloisCategory.instIsConnectedGaloisQuotient`, `PreGaloisCategory.degree_galoisQuotient`,
  `PreGaloisCategory.relAut_galoisQuotientProj`,
  `PreGaloisCategory.isGalois_galoisQuotient_iff_normal`
- `PreGaloisCategory.openNormalCore`,
  `PreGaloisCategory.isGaloisClosure_iff_galoisKernel_eq_normalCore`,
  `PreGaloisCategory.isGaloisClosure_iff_openStabilizer_eq_normalCore`,
  `PreGaloisCategory.galoisClosure`, `PreGaloisCategory.galoisClosureProj`,
  `PreGaloisCategory.isGaloisClosure_galoisClosureProj`,
  `PreGaloisCategory.exists_isGaloisClosure`, `PreGaloisCategory.IsGaloisClosure.exists_iso_over`,
  `PreGaloisCategory.IsGaloisClosure.existsUnique_iso_over`,
  `PreGaloisCategory.IsGaloisClosure.degree_dvd`,
  `PreGaloisCategory.IsGaloisClosure.degree_dvd_factorial`
- `GaloisCategory.regToStdPermThreeHom`, `GaloisCategory.isGaloisClosure_regToStdPermThreeHom`,
  `GaloisCategory.not_isGaloisClosure_id_stdPermThreeAction`
-/

@[expose] public section

universe u₁ u₂ w

namespace CategoryTheory

open Limits PreGaloisCategory

namespace PreGaloisCategory

/-! ### 1. Relative Automorphism Group, Subgroup Quotients, and `IsGaloisClosure` -/

section RelAut

variable {C : Type u₁} [Category.{u₂} C]

/-- Relative automorphism group `Aut_B(A) = {σ ∈ Aut A | σ.hom ≫ f = f} ≤ Aut A` of `f : A ⟶ B`. -/
def relAut {A B : C} (f : A ⟶ B) : Subgroup (Aut A) where
  carrier := {σ : Aut A | σ.asIso.hom ≫ f = f}
  one_mem' := Category.id_comp f
  mul_mem' {σ τ} hσ hτ := by
    change (τ.asIso.hom ≫ σ.asIso.hom) ≫ f = f
    rw [Category.assoc, hσ, hτ]
  inv_mem' {σ} hσ := (Iso.inv_comp_eq σ.asIso).mpr hσ.symm

/-- Defining equation for `relAut f`. -/
theorem relAut_def {A B : C} (f : A ⟶ B) :
    (relAut f : Set (Aut A)) = {σ : Aut A | σ.asIso.hom ≫ f = f} := rfl

/-- Membership characterization for `relAut f`. -/
@[simp, grind =] theorem mem_relAut_iff {A B : C} (f : A ⟶ B) {σ : Aut A} :
    σ ∈ relAut f ↔ σ.asIso.hom ≫ f = f := Iff.rfl

/-- The relative automorphism group of the identity morphism `𝟙 A` is trivial. -/
@[simp] theorem relAut_id (A : C) : relAut (𝟙 A) = ⊥ := by
  ext σ
  rw [mem_relAut_iff, Category.comp_id, Subgroup.mem_bot]
  exact ⟨fun h ↦ Aut.ext (Iso.ext h), fun h ↦ by rw [h]; rfl⟩

/-- Post-composing `f : A ⟶ B` with any `g : B ⟶ D` enlarges `relAut`. -/
theorem relAut_le_of_comp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    relAut f ≤ relAut (f ≫ g) := fun _ hσ ↦ by
  rw [mem_relAut_iff] at hσ ⊢
  rw [← Category.assoc, hσ]

/-- Post-composing `f : A ⟶ B` with a monomorphism `g : B ⟶ D` preserves `relAut`. -/
@[simp] theorem relAut_comp_of_mono {A B D : C} (f : A ⟶ B) (g : B ⟶ D) [Mono g] :
    relAut (f ≫ g) = relAut f :=
  le_antisymm (fun _ hσ ↦ (cancel_mono g).mp (by simpa [Category.assoc] using hσ))
    (relAut_le_of_comp f g)

end RelAut

section FiniteAut

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]

/-- In any Galois category, every morphism type `X ⟶ Y` is finite. -/
instance instFiniteHom (X Y : C) : Finite (X ⟶ Y) := by
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  exact Finite.of_injective (fun (f : X ⟶ Y) (x : F.obj X) ↦ F.map f x) fun _ _ h ↦
    F.map_injective (FintypeCat.hom_ext _ _ (congrFun h))

/-- In any Galois category, the automorphism group `Aut A` of every object `A : C` is finite. -/
instance instFiniteAut (A : C) : Finite (Aut A) :=
  Finite.of_injective (fun σ : Aut A ↦ σ.asIso.hom) fun _ _ h ↦ Aut.ext (Iso.ext h)

end FiniteAut

section GaloisQuotient

variable {C : Type u₁} [Category.{u₂} C] [PreGaloisCategory C]

/-- Categorical quotient `A / H` of `A : C` by a finite subgroup `H ≤ Aut A`. -/
noncomputable def galoisQuotient (A : C) (H : Subgroup (Aut A)) [Finite H] : C :=
  colimit (SingleObj.functor (Aut.toEnd.comp H.subtype))

/-- Defining equation for `galoisQuotient A H`. -/
theorem galoisQuotient_def (A : C) (H : Subgroup (Aut A)) [Finite H] :
    galoisQuotient A H = colimit (SingleObj.functor (Aut.toEnd.comp H.subtype)) := rfl

/-- Canonical quotient projection `π_H : A ⟶ galoisQuotient A H`. -/
noncomputable def galoisQuotientProj (A : C) (H : Subgroup (Aut A)) [Finite H] :
    A ⟶ galoisQuotient A H :=
  colimit.ι (SingleObj.functor (Aut.toEnd.comp H.subtype)) (SingleObj.star H)

/-- Defining equation for `galoisQuotientProj A H`. -/
theorem galoisQuotientProj_def (A : C) (H : Subgroup (Aut A)) [Finite H] :
    galoisQuotientProj A H =
      colimit.ι (SingleObj.functor (Aut.toEnd.comp H.subtype)) (SingleObj.star H) := rfl

/-- Every automorphism `σ ∈ H` is absorbed by `galoisQuotientProj A H`. -/
@[simp, reassoc] theorem hom_comp_galoisQuotientProj {A : C} {H : Subgroup (Aut A)} [Finite H]
    {σ : Aut A} (hσ : σ ∈ H) :
    σ.asIso.hom ≫ galoisQuotientProj A H = galoisQuotientProj A H :=
  colimit.w (SingleObj.functor (Aut.toEnd.comp H.subtype))
    (⟨σ, hσ⟩ : SingleObj.star H ⟶ SingleObj.star H)

/-- Universal descent of an `H`-invariant morphism `f : A ⟶ B` to `galoisQuotient A H ⟶ B`. -/
noncomputable def galoisQuotientDesc {A B : C} {H : Subgroup (Aut A)} [Finite H]
    (f : A ⟶ B) (hf : ∀ ⦃σ : Aut A⦄, σ ∈ H → σ.asIso.hom ≫ f = f) :
    galoisQuotient A H ⟶ B :=
  colimit.desc (SingleObj.functor (Aut.toEnd.comp H.subtype))
    { pt := B
      ι := { app := fun _ ↦ f,
             naturality := fun _ _ g ↦ (hf g.property).trans (Category.comp_id f).symm } }

/-- Defining equation for `galoisQuotientDesc f hf`. -/
theorem galoisQuotientDesc_def {A B : C} {H : Subgroup (Aut A)} [Finite H]
    (f : A ⟶ B) (hf : ∀ ⦃σ : Aut A⦄, σ ∈ H → σ.asIso.hom ≫ f = f) :
    galoisQuotientDesc f hf = colimit.desc (SingleObj.functor (Aut.toEnd.comp H.subtype))
      { pt := B
        ι := { app := fun _ ↦ f,
               naturality := fun _ _ g ↦ (hf g.property).trans (Category.comp_id f).symm } } := rfl

/-- Composing `galoisQuotientProj A H` with `galoisQuotientDesc f hf` recovers `f`. -/
@[simp, reassoc] theorem galoisQuotientProj_desc {A B : C} {H : Subgroup (Aut A)} [Finite H]
    (f : A ⟶ B) (hf : ∀ ⦃σ : Aut A⦄, σ ∈ H → σ.asIso.hom ≫ f = f) :
    galoisQuotientProj A H ≫ galoisQuotientDesc f hf = f :=
  colimit.ι_desc _ (SingleObj.star H)

/-- Morphisms out of `galoisQuotient A H` are determined by precomposition with `π_H`. -/
theorem galoisQuotient_hom_ext {A B : C} {H : Subgroup (Aut A)} [Finite H]
    {g₁ g₂ : galoisQuotient A H ⟶ B}
    (h : galoisQuotientProj A H ≫ g₁ = galoisQuotientProj A H ≫ g₂) : g₁ = g₂ :=
  colimit.hom_ext fun ⟨⟩ ↦ h

/-- The canonical projection `galoisQuotientProj A H : A ⟶ galoisQuotient A H` is epic. -/
instance instEpiGaloisQuotientProj (A : C) (H : Subgroup (Aut A)) [Finite H] :
    Epi (galoisQuotientProj A H) :=
  ⟨fun _ _ h ↦ galoisQuotient_hom_ext h⟩

/-- Canonical comparison morphism `A / Aut_B(A) ⟶ B` induced by `f : A ⟶ B`. -/
noncomputable def galoisQuotientRelAutHom {A B : C} (f : A ⟶ B) [Finite (relAut f)] :
    galoisQuotient A (relAut f) ⟶ B :=
  galoisQuotientDesc f fun _ hσ ↦ hσ

/-- Defining equation for `galoisQuotientRelAutHom f`. -/
theorem galoisQuotientRelAutHom_def {A B : C} (f : A ⟶ B) [Finite (relAut f)] :
    galoisQuotientRelAutHom f = galoisQuotientDesc f fun _ hσ ↦ hσ := rfl

/-- Composing `galoisQuotientProj A (relAut f)` with `galoisQuotientRelAutHom f` recovers `f`. -/
@[simp, reassoc]
theorem galoisQuotientProj_galoisQuotientRelAutHom {A B : C} (f : A ⟶ B) [Finite (relAut f)] :
    galoisQuotientProj A (relAut f) ≫ galoisQuotientRelAutHom f = f :=
  galoisQuotientProj_desc f _

/-- Every fiber functor `F` identifies `F.obj (galoisQuotient A H)` with the orbit quotient
`MulAction.orbitRel.Quotient H (F.obj A)` by `(G5)`. -/
noncomputable def fiberGaloisQuotientEquiv (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    (A : C) (H : Subgroup (Aut A)) [Finite H] :
    F.obj (galoisQuotient A H) ≃ MulAction.orbitRel.Quotient H (F.obj A) :=
  let J : SingleObj H ⥤ C := SingleObj.functor (Aut.toEnd.comp H.subtype)
  (preservesColimitIso (F ⋙ FintypeCat.incl) J).toEquiv.trans
    (SingleObj.Types.colimitEquivQuotient (J ⋙ F ⋙ FintypeCat.incl))

/-- `fiberGaloisQuotientEquiv F A H` maps the image of `a` under `galoisQuotientProj A H` to the
orbit class `⟦a⟧`. -/
@[simp] theorem fiberGaloisQuotientEquiv_proj_apply (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    (A : C) (H : Subgroup (Aut A)) [Finite H] (a : F.obj A) :
    fiberGaloisQuotientEquiv F A H (F.map (galoisQuotientProj A H) a) = ⟦a⟧ := by
  let J : SingleObj H ⥤ C := SingleObj.functor (Aut.toEnd.comp H.subtype)
  have h1 : (preservesColimitIso (F ⋙ FintypeCat.incl) J).hom
      ((F ⋙ FintypeCat.incl).map (galoisQuotientProj A H) a) =
      colimit.ι (J ⋙ F ⋙ FintypeCat.incl) (SingleObj.star H) a :=
    ConcreteCategory.congr_hom
      (ι_preservesColimitIso_hom (F ⋙ FintypeCat.incl) J (SingleObj.star H)) a
  change SingleObj.colimitTypeRelEquivOrbitRelQuotient _
    (Types.colimitEquivColimitType _
      ((preservesColimitIso (F ⋙ FintypeCat.incl) J).hom
        ((F ⋙ FintypeCat.incl).map (galoisQuotientProj A H) a))) = ⟦a⟧
  rw [h1, Types.colimitEquivColimitType_apply]
  rfl

end GaloisQuotient

section IsGaloisClosureDef

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]

/-- A morphism `p : A ⟶ X` is a *Galois closure* of `X` if `A` is Galois and every morphism
`q : B ⟶ X` from a Galois object `B` factors through `p`. -/
def IsGaloisClosure {A X : C} (p : A ⟶ X) : Prop :=
  IsGalois A ∧ ∀ ⦃B : C⦄ [IsGalois B] (q : B ⟶ X), ∃ r : B ⟶ A, r ≫ p = q

/-- Defining equivalence for `PreGaloisCategory.IsGaloisClosure`. -/
@[grind =] theorem isGaloisClosure_iff {A X : C} (p : A ⟶ X) :
    IsGaloisClosure p ↔
      IsGalois A ∧ ∀ ⦃B : C⦄ [IsGalois B] (q : B ⟶ X), ∃ r : B ⟶ A, r ≫ p = q := Iff.rfl

/-- The source object of a Galois closure `p : A ⟶ X` is Galois. -/
theorem IsGaloisClosure.isGalois {A X : C} {p : A ⟶ X} (hp : IsGaloisClosure p) : IsGalois A :=
  hp.1

/-- Universal factorization property of a Galois closure `p : A ⟶ X` for Galois `B`. -/
theorem IsGaloisClosure.exists_fac {A X : C} {p : A ⟶ X} (hp : IsGaloisClosure p)
    {B : C} [IsGalois B] (q : B ⟶ X) : ∃ r : B ⟶ A, r ≫ p = q :=
  hp.2 q

/-- Transport of `IsGaloisClosure` along an isomorphism `e : A₁ ≅ A₂` over `X`. -/
theorem IsGaloisClosure.of_iso {A₁ A₂ X : C} {p₁ : A₁ ⟶ X} {p₂ : A₂ ⟶ X}
    (hp₁ : IsGaloisClosure p₁) (e : A₁ ≅ A₂) (he : e.hom ≫ p₂ = p₁) :
    IsGaloisClosure p₂ := by
  have : IsGalois A₁ := hp₁.isGalois
  refine ⟨IsGalois.of_iso e, fun B _ q ↦ ?_⟩
  obtain ⟨r, hr⟩ := hp₁.exists_fac q
  exact ⟨r ≫ e.hom, by rw [Category.assoc, he, hr]⟩

/-- Invariance of `IsGaloisClosure` under isomorphism over `X`. -/
theorem isGaloisClosure_congr {A₁ A₂ X : C} {p₁ : A₁ ⟶ X} {p₂ : A₂ ⟶ X}
    (e : A₁ ≅ A₂) (he : e.hom ≫ p₂ = p₁) :
    IsGaloisClosure p₁ ↔ IsGaloisClosure p₂ :=
  ⟨fun hp₁ ↦ hp₁.of_iso e he,
   fun hp₂ ↦ hp₂.of_iso e.symm ((Iso.inv_comp_eq e).mpr he.symm)⟩

end IsGaloisClosureDef

/-! ### 2. Finite Galois Theory of Intermediate Covers -/

section RelAutFiberAction

variable {C : Type u₁} [Category.{u₂} C]

/-- Natural action of `relAut f` on each point-fiber `{a : F.obj A // F.map f a = b}`. -/
instance instMulActionRelAutFiber (F : C ⥤ FintypeCat.{w}) {A B : C} (f : A ⟶ B) (b : F.obj B) :
    MulAction (relAut f) {a : F.obj A // F.map f a = b} where
  smul σ a := ⟨F.map σ.val.asIso.hom a.val, by
    rw [← FintypeCat.comp_apply, ← F.map_comp, σ.property, a.property]⟩
  one_smul a := Subtype.ext <| by
    change F.map (1 : Aut A).asIso.hom a.val = a.val
    rw [Aut.one_asIso, Iso.refl_hom, F.map_id, FintypeCat.id_apply]
  mul_smul σ τ a := Subtype.ext <| by
    change F.map (σ * τ).val.asIso.hom a.val = F.map σ.val.asIso.hom (F.map τ.val.asIso.hom a.val)
    rw [Subgroup.coe_mul, Aut.mul_asIso, Iso.trans_hom, F.map_comp, FintypeCat.comp_apply]

/-- Coercion of the `relAut f`-action on a point-fiber of `F.map f`. -/
@[simp, grind =]
theorem relAut_smul_fiber_coe (F : C ⥤ FintypeCat.{w}) {A B : C} (f : A ⟶ B) {b : F.obj B}
    (σ : relAut f) (a : {a : F.obj A // F.map f a = b}) :
    ((σ • a : {a : F.obj A // F.map f a = b}) : F.obj A) = F.map σ.val.asIso.hom a.val := rfl

section PreGaloisFiber

variable [PreGaloisCategory C] (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]

/-- Every point-fiber `{a : F.obj A // F.map f a = b}` between connected objects is nonempty. -/
instance instNonemptyRelAutFiber {A B : C} [IsConnected A] [IsConnected B]
    (f : A ⟶ B) (b : F.obj B) : Nonempty {a : F.obj A // F.map f a = b} :=
  let ⟨a, ha⟩ := surjective_of_nonempty_fiber_of_isConnected F f b
  ⟨⟨a, ha⟩⟩

/-- When `A` is connected, `relAut f` acts freely on every point-fiber of `F.map f`. -/
theorem relAut_smul_fiber_injective {A B : C} [IsConnected A] (f : A ⟶ B) {b : F.obj B}
    (a : {a : F.obj A // F.map f a = b}) :
    Function.Injective (fun σ : relAut f ↦ σ • a) := by
  intro σ₁ σ₂ h
  exact Subtype.ext <| evaluation_aut_injective_of_isConnected F A a.val <| by
    simpa only [relAut_smul_fiber_coe] using congrArg Subtype.val h

end PreGaloisFiber

section GaloisFiber

variable [GaloisCategory C] (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]

/-- When `A` is Galois, `relAut f` acts transitively on every point-fiber of `F.map f`. -/
instance instIsPretransitiveRelAutFiber {A B : C} [IsGalois A] (f : A ⟶ B) (b : F.obj B) :
    MulAction.IsPretransitive (relAut f) {a : F.obj A // F.map f a = b} where
  exists_smul_eq a₁ a₂ := by
    obtain ⟨σ, hσ⟩ := evaluation_aut_surjective_of_isGalois F A a₁.val a₂.val
    dsimp only at hσ
    have hmem : σ ∈ relAut f := by
      rw [mem_relAut_iff]
      apply evaluation_injective_of_isConnected F A B a₁.val
      dsimp only
      rw [F.map_comp, FintypeCat.comp_apply, hσ, a₂.property, a₁.property]
    exact ⟨⟨σ, hmem⟩, Subtype.ext hσ⟩

/-- Explicit evaluation bijection `relAut f ≃ {a : F.obj A // F.map f a = F.map f a₀}` for a
Galois object `A` and basepoint `a₀ : F.obj A`, witnessing free and transitive fiber action. -/
noncomputable def relAutFiberEquiv {A B : C} [IsGalois A] (f : A ⟶ B) (a₀ : F.obj A) :
    relAut f ≃ {a : F.obj A // F.map f a = F.map f a₀} where
  toFun σ := σ • ⟨a₀, rfl⟩
  invFun a := ⟨(evaluationEquivOfIsGalois F A a₀).symm a.val, by
    rw [mem_relAut_iff]
    apply evaluation_injective_of_isConnected F A B a₀
    dsimp only
    rw [F.map_comp, FintypeCat.comp_apply, evaluationEquivOfIsGalois_symm_fiber, a.property]⟩
  left_inv σ := Subtype.ext <|
    evaluation_aut_injective_of_isConnected F A a₀ (evaluationEquivOfIsGalois_symm_fiber F A a₀ _)
  right_inv a := Subtype.ext (evaluationEquivOfIsGalois_symm_fiber F A a₀ a.val)

/-- Underlying fiber element of `relAutFiberEquiv F f a₀ σ`. -/
@[simp] theorem relAutFiberEquiv_apply_coe {A B : C} [IsGalois A] (f : A ⟶ B) (a₀ : F.obj A)
    (σ : relAut f) :
    ((relAutFiberEquiv F f a₀ σ : {a : F.obj A // F.map f a = F.map f a₀}) : F.obj A) =
      F.map σ.val.asIso.hom a₀ := rfl

/-- Underlying automorphism of `(relAutFiberEquiv F f a₀).symm a`. -/
@[simp] theorem relAutFiberEquiv_symm_apply_coe {A B : C} [IsGalois A] (f : A ⟶ B) (a₀ : F.obj A)
    (a : {a : F.obj A // F.map f a = F.map f a₀}) :
    ((relAutFiberEquiv F f a₀).symm a : Aut A) =
      (evaluationEquivOfIsGalois F A a₀).symm a.val := rfl

end GaloisFiber

end RelAutFiberAction

section IntermediateQuotients

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]

/-- For `f : A ⟶ B` with `A` Galois and `B` connected, `|Aut_B(A)| * deg(B) = deg(A)`. -/
theorem card_relAut_mul_degree {A B : C} [IsGalois A] [IsConnected B] (f : A ⟶ B) :
    Nat.card (relAut f) * GaloisCategory.degree B = GaloisCategory.degree A := by
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  obtain ⟨a₀⟩ := nonempty_fiber_of_isConnected F A
  rw [Nat.card_congr (relAutFiberEquiv F f a₀),
    GaloisCategory.card_fiber_preimage_mul_degree F f (F.map f a₀)]

/-- For `f : A ⟶ B` with `A` Galois and `B` connected, `[Aut(A) : Aut_B(A)] = deg(B)`. -/
theorem index_relAut_eq_degree {A B : C} [IsGalois A] [IsConnected B] (f : A ⟶ B) :
    (relAut f).index = GaloisCategory.degree B := by
  apply Nat.mul_right_cancel (Nat.card_pos (α := relAut f))
  rw [Subgroup.index_mul_card, card_aut_eq_degree_of_isGalois A, mul_comm, card_relAut_mul_degree f]

/-- For `f : A ⟶ B` from Galois `A` to connected `B`, `galoisQuotientRelAutHom f` is an iso. -/
instance instIsIsoGaloisQuotientRelAutHom {A B : C} [IsGalois A] [IsConnected B] (f : A ⟶ B) :
    IsIso (galoisQuotientRelAutHom f) := by
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  rw [FiberFunctor.isIso_iff_bijective F]
  let eQ := fiberGaloisQuotientEquiv F A (relAut f)
  have hcomp (a : F.obj A) :
      F.map (galoisQuotientRelAutHom f) (eQ.symm ⟦a⟧) = F.map f a := by
    rw [← fiberGaloisQuotientEquiv_proj_apply F A (relAut f) a, eQ.symm_apply_apply,
      ← FintypeCat.comp_apply, ← F.map_comp, galoisQuotientProj_galoisQuotientRelAutHom]
  have hbij : Function.Bijective (F.map (galoisQuotientRelAutHom f) ∘ eQ.symm) := by
    refine ⟨?_, fun b ↦ ?_⟩
    · intro q₁ q₂
      refine Quotient.inductionOn₂ q₁ q₂ fun a₁ a₂ h ↦ ?_
      dsimp only [Function.comp_apply] at h
      rw [hcomp, hcomp] at h
      obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (relAut f)
        (⟨a₂, h.symm⟩ : {a : F.obj A // F.map f a = F.map f a₁}) ⟨a₁, rfl⟩
      exact Quotient.sound ⟨σ, congrArg Subtype.val hσ⟩
    · obtain ⟨a, ha⟩ := surjective_of_nonempty_fiber_of_isConnected F f b
      exact ⟨⟦a⟧, (hcomp a).trans ha⟩
  simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using
    hbij.comp eQ.bijective

/-- Canonical isomorphism `A / Aut_B(A) ≅ B` for `f : A ⟶ B` with `A` Galois and `B` connected. -/
noncomputable def galoisQuotientRelAutIso {A B : C} [IsGalois A] [IsConnected B] (f : A ⟶ B) :
    galoisQuotient A (relAut f) ≅ B :=
  asIso (galoisQuotientRelAutHom f)

/-- The forward morphism of `galoisQuotientRelAutIso f` is `galoisQuotientRelAutHom f`. -/
@[simp] theorem galoisQuotientRelAutIso_hom {A B : C} [IsGalois A] [IsConnected B] (f : A ⟶ B) :
    (galoisQuotientRelAutIso f).hom = galoisQuotientRelAutHom f := rfl

/-- Composing `galoisQuotientProj A (relAut f)` with `(galoisQuotientRelAutIso f).hom` recovers
`f`. -/
@[reassoc]
theorem galoisQuotientProj_galoisQuotientRelAutIso_hom {A B : C} [IsGalois A] [IsConnected B]
    (f : A ⟶ B) :
    galoisQuotientProj A (relAut f) ≫ (galoisQuotientRelAutIso f).hom = f :=
  galoisQuotientProj_galoisQuotientRelAutHom f

/-- For `f : A ⟶ B` from connected `A` to Galois `B`, `(autMapHom f).ker = relAut f`. -/
@[simp, grind =]
theorem ker_autMapHom_eq_relAut {A B : C} [IsConnected A] [IsGalois B] (f : A ⟶ B) :
    (autMapHom f).ker = relAut f := by
  ext σ
  rw [MonoidHom.mem_ker, autMapHom_apply, mem_relAut_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ autMap_unique f σ 1 ((Category.comp_id f).trans h.symm)⟩
  have hc := comp_autMap f σ
  rw [h, Aut.one_asIso, Iso.refl_hom, Category.comp_id] at hc
  exact hc.symm

/-- When `A` is connected and `B` is Galois, `relAut f` is a normal subgroup of `Aut A`. -/
instance instNormalRelAutOfIsGalois {A B : C} [IsConnected A] [IsGalois B] (f : A ⟶ B) :
    (relAut f).Normal :=
  ker_autMapHom_eq_relAut f ▸ (autMapHom f).normal_ker

/-- For `f : A ⟶ B` with `A` Galois and `B` connected, `IsGalois B ↔ (relAut f).Normal`. -/
theorem isGalois_iff_relAut_normal {A B : C} [IsGalois A] [IsConnected B] (f : A ⟶ B) :
    IsGalois B ↔ (relAut f).Normal := by
  refine ⟨fun _ ↦ inferInstance, fun hNorm ↦ ?_⟩
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  obtain ⟨a₀⟩ := nonempty_fiber_of_isConnected F A
  let b₀ : F.obj B := F.map f a₀
  rw [isGalois_iff_normal_openStabilizer F (Aut F) b₀]
  let φ : Aut F →* Aut A :=
    (MulEquiv.inv' (Aut A)).symm.toMonoidHom.comp (toAutOpHom F (Aut F) A a₀)
  have hU : (openStabilizer F (Aut F) B b₀).toSubgroup = (relAut f).comap φ := by
    ext g
    rw [OpenSubgroup.mem_toSubgroup, mem_openStabilizer_iff, Subgroup.mem_comap, mem_relAut_iff]
    let σg : Aut A := (evaluationEquivOfIsGalois F A a₀).symm (g • a₀)
    have hφ : φ g = σg⁻¹ := rfl
    rw [hφ, Aut.inv_asIso, Iso.symm_hom, Iso.inv_comp_eq]
    refine ⟨fun hg ↦ evaluation_injective_of_isConnected F A B a₀ ?_, fun h ↦ ?_⟩
    · dsimp only
      rw [F.map_comp, FintypeCat.comp_apply,
        show F.map σg.asIso.hom a₀ = g • a₀ from evaluationEquivOfIsGalois_symm_fiber F A a₀ _,
        ← mulAction_naturality, hg]
    · have ha := congr(F.map $h a₀)
      rw [F.map_comp, FintypeCat.comp_apply,
        show F.map σg.asIso.hom a₀ = g • a₀ from evaluationEquivOfIsGalois_symm_fiber F A a₀ _,
        ← mulAction_naturality] at ha
      exact ha.symm
  rw [hU]
  exact ⟨fun n hn g ↦ by
    rw [Subgroup.mem_comap] at hn ⊢
    rw [map_mul, map_mul, map_inv]
    exact hNorm.conj_mem _ hn (φ g)⟩

/-- Canonical group isomorphism `(Aut A ⧸ relAut f) ≃* Aut B` for `f : A ⟶ B` between Galois
objects. -/
noncomputable def quotientRelAutMulEquivAut {A B : C} [IsGalois A] [IsGalois B] (f : A ⟶ B) :
    (Aut A ⧸ relAut f) ≃* Aut B :=
  QuotientGroup.liftEquiv (relAut f) (autMap_surjective_of_isGalois f)
    (ker_autMapHom_eq_relAut f).symm

/-- `quotientRelAutMulEquivAut f` maps the coset of `σ : Aut A` to `autMap f σ`. -/
@[simp] theorem quotientRelAutMulEquivAut_mk {A B : C} [IsGalois A] [IsGalois B] (f : A ⟶ B)
    (σ : Aut A) :
    quotientRelAutMulEquivAut f (σ : Aut A ⧸ relAut f) = autMap f σ := rfl

/-- Any epimorphic image of a connected object in a Galois category is connected. -/
theorem isConnected_of_epi {X Y : C} [IsConnected X] (p : X ⟶ Y) [Epi p] : IsConnected Y := by
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  obtain ⟨x₀⟩ := nonempty_fiber_of_isConnected F X
  refine ⟨not_initial_of_inhabited F (F.map p x₀), fun Z i _ hZ ↦ ?_⟩
  obtain ⟨z₀⟩ := (not_initial_iff_fiber_nonempty F Z).mp hZ
  have hsurj_p : Function.Surjective (F.map p) := surjective_on_fiber_of_epi F p
  obtain ⟨x₁, hx₁⟩ := hsurj_p (F.map i z₀)
  rw [FiberFunctor.isIso_iff_bijective F i]
  refine ⟨(FiberFunctor.mono_iff_injective F i).mp inferInstance, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj_p y
  obtain ⟨σ, rfl⟩ := MulAction.exists_smul_eq (Aut F) x₁ x
  exact ⟨σ • z₀, by rw [← mulAction_naturality, ← hx₁, mulAction_naturality]⟩

/-- For every connected object `A` and subgroup `H ≤ Aut A`, `galoisQuotient A H` is connected. -/
instance instIsConnectedGaloisQuotient (A : C) [IsConnected A] (H : Subgroup (Aut A)) :
    IsConnected (galoisQuotient A H) :=
  isConnected_of_epi (galoisQuotientProj A H)

/-- Explicit bijection `F.obj (galoisQuotient A H) ≃ Aut A ⧸ H` relative to `a₀ : F.obj A`. -/
noncomputable def fiberGaloisQuotientEquivQuotientGroup (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    (A : C) [IsGalois A] (H : Subgroup (Aut A)) (a₀ : F.obj A) :
    F.obj (galoisQuotient A H) ≃ Aut A ⧸ H :=
  (fiberGaloisQuotientEquiv F A H).trans
    { toFun := Quotient.lift
        (fun a : F.obj A ↦
          ((((evaluationEquivOfIsGalois F A a₀).symm a)⁻¹ : Aut A) : Aut A ⧸ H))
        fun a₁ a₂ ⟨h, hh⟩ ↦ by
          rw [QuotientGroup.eq, inv_inv]
          let σ₁ := (evaluationEquivOfIsGalois F A a₀).symm a₁
          let σ₂ := (evaluationEquivOfIsGalois F A a₀).symm a₂
          have hmul : h.val * σ₂ = σ₁ := by
            apply evaluation_aut_injective_of_isConnected F A a₀
            dsimp only
            rw [Aut.mul_asIso, Iso.trans_hom, F.map_comp, FintypeCat.comp_apply,
              show F.map σ₂.asIso.hom a₀ = a₂ from evaluationEquivOfIsGalois_symm_fiber F A a₀ a₂,
              show F.map σ₁.asIso.hom a₀ = a₁ from evaluationEquivOfIsGalois_symm_fiber F A a₀ a₁]
            exact hh
          have hmem : σ₁ * σ₂⁻¹ = h.val := by rw [← hmul, mul_inv_cancel_right]
          rw [hmem]
          exact h.property
      invFun := Quotient.lift
        (fun σ : Aut A ↦
          (⟦evaluationEquivOfIsGalois F A a₀ σ⁻¹⟧ : MulAction.orbitRel.Quotient H (F.obj A)))
        fun σ₁ σ₂ hrel ↦ by
          have hmem : σ₁⁻¹ * σ₂ ∈ H := QuotientGroup.eq.mp (Quotient.sound hrel)
          refine Quotient.sound ⟨⟨σ₁⁻¹ * σ₂, hmem⟩, ?_⟩
          change F.map (σ₁⁻¹ * σ₂).asIso.hom (F.map σ₂⁻¹.asIso.hom a₀) = F.map σ₁⁻¹.asIso.hom a₀
          rw [← FintypeCat.comp_apply, ← F.map_comp, ← Iso.trans_hom, ← Aut.mul_asIso,
            mul_inv_cancel_right]
      left_inv := Quotient.ind fun a ↦ by
        dsimp only [Quotient.lift_mk]
        rw [inv_inv, Equiv.apply_symm_apply]
      right_inv := Quotient.ind fun σ ↦ by
        dsimp only [Quotient.lift_mk]
        rw [Equiv.symm_apply_apply, inv_inv] }

/-- For a Galois object `A` and any subgroup `H ≤ Aut A`, `deg(A / H) = [Aut(A) : H]`. -/
@[simp, grind =] theorem degree_galoisQuotient (A : C) [IsGalois A] (H : Subgroup (Aut A)) :
    GaloisCategory.degree (galoisQuotient A H) = H.index := by
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  obtain ⟨a₀⟩ := nonempty_fiber_of_isConnected F A
  rw [GaloisCategory.degree_def,
    Nat.card_congr (fiberGaloisQuotientEquivQuotientGroup F A H a₀), Subgroup.index_eq_card]

/-- Galois recovery of subgroups: `Aut_{A / H}(A) = H` for every subgroup `H ≤ Aut A` of a Galois
object `A`. -/
@[simp, grind =] theorem relAut_galoisQuotientProj (A : C) [IsGalois A] (H : Subgroup (Aut A)) :
    relAut (galoisQuotientProj A H) = H := by
  have hle : H ≤ relAut (galoisQuotientProj A H) := fun _ hσ ↦ hom_comp_galoisQuotientProj hσ
  have hpos : 0 < H.index :=
    degree_galoisQuotient A H ▸ GaloisCategory.degree_pos_of_isConnected (galoisQuotient A H)
  have hcard : Nat.card (relAut (galoisQuotientProj A H)) = Nat.card H := by
    apply Nat.mul_right_cancel hpos
    rw [← degree_galoisQuotient A H, card_relAut_mul_degree (galoisQuotientProj A H),
      degree_galoisQuotient A H, ← card_aut_eq_degree_of_isGalois A, ← H.card_mul_index]
  have hmul := Subgroup.relIndex_mul_card H (relAut (galoisQuotientProj A H))
  rw [inf_of_le_left hle, hcard] at hmul
  have hrel : H.relIndex (relAut (galoisQuotientProj A H)) = 1 :=
    Nat.mul_right_cancel (Nat.card_pos (α := H)) (hmul.trans (one_mul _).symm)
  exact le_antisymm (Subgroup.relIndex_eq_one.mp hrel) hle

/-- For a Galois object `A` and subgroup `H ≤ Aut A`, `IsGalois (galoisQuotient A H) ↔ H.Normal`. -/
theorem isGalois_galoisQuotient_iff_normal (A : C) [IsGalois A] (H : Subgroup (Aut A)) :
    IsGalois (galoisQuotient A H) ↔ H.Normal := by
  rw [isGalois_iff_relAut_normal (galoisQuotientProj A H), relAut_galoisQuotientProj]

end IntermediateQuotients

/-! ### 3. Open Normal Core, Galois Closure Existence, Uniqueness, and Factorial Bound -/

section OpenNormalCore

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace G]

/-- The normal core `U.toSubgroup.normalCore` of an open subgroup `U` of a compact topological
group `G` is open in `G`. -/
theorem isOpen_normalCore (U : OpenSubgroup G) : IsOpen (U.toSubgroup.normalCore : Set G) :=
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  U.toSubgroup.normalCore.isOpen_of_isClosed_of_finiteIndex
    (U.toSubgroup.normalCore_isClosed U.isClosed)

/-- The normal core `U.toSubgroup.normalCore` of an open subgroup `U` of a compact topological
group `G` is an open normal subgroup of `G`. -/
def openNormalCore (U : OpenSubgroup G) : OpenNormalSubgroup G :=
  ⟨⟨U.toSubgroup.normalCore, isOpen_normalCore U⟩, U.toSubgroup.normalCore_normal⟩

/-- Defining equation for `openNormalCore U`. -/
theorem openNormalCore_def (U : OpenSubgroup G) :
    openNormalCore U =
      ⟨⟨U.toSubgroup.normalCore, isOpen_normalCore U⟩, U.toSubgroup.normalCore_normal⟩ := rfl

/-- The underlying subgroup of `openNormalCore U` is `U.toSubgroup.normalCore`. -/
@[simp, grind =] theorem openNormalCore_toSubgroup (U : OpenSubgroup G) :
    (openNormalCore U).toSubgroup = U.toSubgroup.normalCore := rfl

/-- Membership characterization for `openNormalCore U`. -/
@[simp, grind =] theorem mem_openNormalCore_iff (U : OpenSubgroup G) {g : G} :
    g ∈ openNormalCore U ↔ g ∈ U.toSubgroup.normalCore := Iff.rfl

/-- `openNormalCore U` is contained in `U`. -/
theorem toOpenSubgroup_openNormalCore_le (U : OpenSubgroup G) :
    (openNormalCore U).toOpenSubgroup ≤ U :=
  U.toSubgroup.normalCore_le

end OpenNormalCore

section NormalCoreCharacterization

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]
  (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
  (G : Type*) [Group G] [∀ Y, MulAction G (F.obj Y)]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsFundamentalGroup F G]

/-- For any `p : A ⟶ X` from Galois `A` to connected `X` and `x : F.obj X`,
`(galoisKernel F G A).toSubgroup ≤ (openStabilizer F G X x).toSubgroup.normalCore`. -/
theorem galoisKernel_le_normalCore_openStabilizer {A X : C} [IsGalois A] [IsConnected X]
    (x : F.obj X) (p : A ⟶ X) :
    (galoisKernel F G A).toSubgroup ≤ (openStabilizer F G X x).toSubgroup.normalCore := by
  obtain ⟨a₀, ha₀⟩ := surjective_of_nonempty_fiber_of_isConnected F p x
  let pPt : ({ obj := A, pt := a₀ } : PointedConnectedObject F) ⟶ { obj := X, pt := x } :=
    { val := p, comp := ha₀ }
  have hle : (openStabilizer F G A a₀).toSubgroup ≤ (openStabilizer F G X x).toSubgroup :=
    OpenSubgroup.toSubgroup_le.mpr <|
      (PointedConnectedObject.nonempty_hom_iff_openStabilizer_le F G
        { obj := A, pt := a₀ } { obj := X, pt := x }).mp ⟨pPt⟩
  rw [openStabilizer_toSubgroup_eq_galoisKernel F G A a₀] at hle
  exact Subgroup.normal_le_normalCore.mpr hle

/-- Normal-core characterization via `galoisKernel`: `p : A ⟶ X` from Galois `A` to connected `X`
is a Galois closure iff `ker_G(A) = Core_G(Stab_G(X, x))`. -/
theorem isGaloisClosure_iff_galoisKernel_eq_normalCore {A X : C} [IsGalois A] [IsConnected X]
    (x : F.obj X) (p : A ⟶ X) :
    IsGaloisClosure p ↔
      (galoisKernel F G A).toSubgroup = (openStabilizer F G X x).toSubgroup.normalCore := by
  let U := openStabilizer F G X x
  refine ⟨fun hp ↦ ?_, fun hker ↦ ⟨inferInstance, fun B _ q ↦ ?_⟩⟩
  · let N₀ := openNormalCore U
    let P₀ := pointedConnectedObjectOfOpenSubgroup F G N₀.toOpenSubgroup
    have hN₀ : (openStabilizer F G P₀.obj P₀.pt).toSubgroup.Normal := by
      rw [congrArg OpenSubgroup.toSubgroup
        (openStabilizer_pointedConnectedObjectOfOpenSubgroup F G N₀.toOpenSubgroup)]
      exact N₀.isNormal'
    have : IsGalois P₀.obj := (isGalois_iff_normal_openStabilizer F G P₀.pt).mpr hN₀
    obtain ⟨q₀Pt⟩ := (PointedConnectedObject.nonempty_hom_iff_openStabilizer_le F G
      P₀ { obj := X, pt := x }).mpr <| by
        rw [openStabilizer_pointedConnectedObjectOfOpenSubgroup]
        exact toOpenSubgroup_openNormalCore_le U
    obtain ⟨r, _⟩ := hp.exists_fac q₀Pt.val
    let rPt : P₀ ⟶ { obj := A, pt := F.map r P₀.pt } := { val := r, comp := rfl }
    have hge : U.toSubgroup.normalCore ≤ (galoisKernel F G A).toSubgroup := by
      have h1 := (PointedConnectedObject.nonempty_hom_iff_openStabilizer_le F G
        P₀ { obj := A, pt := F.map r P₀.pt }).mp ⟨rPt⟩
      rw [openStabilizer_pointedConnectedObjectOfOpenSubgroup,
        openStabilizer_eq_galoisKernel F G A (F.map r P₀.pt)] at h1
      exact OpenSubgroup.toSubgroup_le.mpr h1
    exact le_antisymm (galoisKernel_le_normalCore_openStabilizer F G x p) hge
  · obtain ⟨a₀, ha₀⟩ := surjective_of_nonempty_fiber_of_isConnected F p x
    obtain ⟨b₀, hb₀⟩ := surjective_of_nonempty_fiber_of_isConnected F q x
    have hle : openStabilizer F G B b₀ ≤ openStabilizer F G A a₀ := by
      rw [← OpenSubgroup.toSubgroup_le, openStabilizer_toSubgroup_eq_galoisKernel F G B b₀,
        openStabilizer_toSubgroup_eq_galoisKernel F G A a₀, hker]
      exact galoisKernel_le_normalCore_openStabilizer F G x q
    obtain ⟨rPt⟩ := (PointedConnectedObject.nonempty_hom_iff_openStabilizer_le F G
      { obj := B, pt := b₀ } { obj := A, pt := a₀ }).mpr hle
    refine ⟨rPt.val, evaluation_injective_of_isConnected F B X b₀ ?_⟩
    dsimp only
    rw [F.map_comp, FintypeCat.comp_apply, rPt.comp, ha₀, hb₀]

/-- Normal-core characterization via point stabilizers: for `a : F.obj A` and `x : F.obj X`,
`p : A ⟶ X` from Galois `A` to connected `X` is a Galois closure iff
`Stab_G(A, a) = Core_G(Stab_G(X, x))`. -/
theorem isGaloisClosure_iff_openStabilizer_eq_normalCore {A X : C} [IsGalois A] [IsConnected X]
    (x : F.obj X) (p : A ⟶ X) (a : F.obj A) :
    IsGaloisClosure p ↔
      (openStabilizer F G A a).toSubgroup = (openStabilizer F G X x).toSubgroup.normalCore := by
  rw [openStabilizer_toSubgroup_eq_galoisKernel F G A a,
    isGaloisClosure_iff_galoisKernel_eq_normalCore F G x p]

/-- The intrinsic degree of any Galois closure `p : A ⟶ X` of a connected object `X` equals
`[G : Core_G(Stab_G(X, x))]`. -/
theorem IsGaloisClosure.degree_eq_index_normalCore {A X : C} [IsConnected X] (x : F.obj X)
    {p : A ⟶ X} (hp : IsGaloisClosure p) :
    GaloisCategory.degree A = (openStabilizer F G X x).toSubgroup.normalCore.index := by
  have : IsGalois A := hp.isGalois
  obtain ⟨a⟩ := nonempty_fiber_of_isConnected F A
  rw [← index_openStabilizer_eq_degree F G A a,
    (isGaloisClosure_iff_openStabilizer_eq_normalCore F G x p a).mp hp]

end NormalCoreCharacterization

section ExistenceUniquenessAndBounds

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]

/-- Chosen pointed Galois closure of a connected object `X` with respect to
`CategoryTheory.GaloisCategory.getFiberFunctor C`. -/
noncomputable def pointedGaloisClosure (X : C) [IsConnected X] :
    PointedConnectedObject (CategoryTheory.GaloisCategory.getFiberFunctor C) :=
  let F₀ := CategoryTheory.GaloisCategory.getFiberFunctor C
  pointedConnectedObjectOfOpenSubgroup F₀ (Aut F₀)
    (openNormalCore
      (openStabilizer F₀ (Aut F₀) X (nonempty_fiber_of_isConnected F₀ X).some)).toOpenSubgroup

/-- The open point stabilizer of `pointedGaloisClosure X` is the open normal core of the chosen
point stabilizer of `X`. -/
@[simp] theorem openStabilizer_pointedGaloisClosure (X : C) [IsConnected X] :
    let F₀ := CategoryTheory.GaloisCategory.getFiberFunctor C
    openStabilizer F₀ (Aut F₀) (pointedGaloisClosure X).obj (pointedGaloisClosure X).pt =
      (openNormalCore
        (openStabilizer F₀ (Aut F₀) X (nonempty_fiber_of_isConnected F₀ X).some)).toOpenSubgroup :=
  openStabilizer_pointedConnectedObjectOfOpenSubgroup _ _ _

/-- Chosen Galois closure object `galoisClosure X` of a connected object `X`. -/
noncomputable def galoisClosure (X : C) [IsConnected X] : C := (pointedGaloisClosure X).obj

/-- Defining equation for `galoisClosure X`. -/
theorem galoisClosure_def (X : C) [IsConnected X] :
    galoisClosure X = (pointedGaloisClosure X).obj := rfl

/-- `galoisClosure X` is a Galois object. -/
instance instIsGaloisGaloisClosure (X : C) [IsConnected X] : IsGalois (galoisClosure X) := by
  let F₀ := CategoryTheory.GaloisCategory.getFiberFunctor C
  refine (isGalois_iff_normal_openStabilizer F₀ (Aut F₀) (pointedGaloisClosure X).pt).mpr ?_
  rw [congrArg OpenSubgroup.toSubgroup (openStabilizer_pointedGaloisClosure X)]
  exact (openNormalCore _).isNormal'

/-- Canonical projection `galoisClosure X ⟶ X` exhibiting `galoisClosure X` as a Galois closure. -/
noncomputable def galoisClosureProj (X : C) [IsConnected X] : galoisClosure X ⟶ X :=
  let F₀ := CategoryTheory.GaloisCategory.getFiberFunctor C
  have hle := (openStabilizer_pointedGaloisClosure X).le.trans (toOpenSubgroup_openNormalCore_le _)
  ((PointedConnectedObject.nonempty_hom_iff_openStabilizer_le F₀ (Aut F₀)
    (pointedGaloisClosure X) { obj := X, pt := (nonempty_fiber_of_isConnected F₀ X).some }).mpr
      hle).some.val

/-- The canonical projection `galoisClosureProj X : galoisClosure X ⟶ X` is a Galois closure. -/
theorem isGaloisClosure_galoisClosureProj (X : C) [IsConnected X] :
    IsGaloisClosure (galoisClosureProj X) := by
  let F₀ := CategoryTheory.GaloisCategory.getFiberFunctor C
  rw [isGaloisClosure_iff_openStabilizer_eq_normalCore F₀ (Aut F₀)
    (nonempty_fiber_of_isConnected F₀ X).some (galoisClosureProj X) (pointedGaloisClosure X).pt]
  exact congrArg OpenSubgroup.toSubgroup (openStabilizer_pointedGaloisClosure X)

/-- Every connected object `X` in a Galois category admits a Galois closure `p : A ⟶ X`. -/
theorem exists_isGaloisClosure (X : C) [IsConnected X] :
    ∃ (A : C) (p : A ⟶ X), IsGaloisClosure p :=
  ⟨galoisClosure X, galoisClosureProj X, isGaloisClosure_galoisClosureProj X⟩

/-- Uniqueness of Galois closures up to isomorphism over `X`. -/
theorem IsGaloisClosure.exists_iso_over {A₁ A₂ X : C} {p₁ : A₁ ⟶ X} {p₂ : A₂ ⟶ X}
    (hp₁ : IsGaloisClosure p₁) (hp₂ : IsGaloisClosure p₂) :
    ∃ e : A₁ ≅ A₂, e.hom ≫ p₂ = p₁ := by
  have : IsGalois A₁ := hp₁.isGalois
  have : IsGalois A₂ := hp₂.isGalois
  obtain ⟨r₁, hr₁⟩ := hp₂.exists_fac p₁
  obtain ⟨r₂, _⟩ := hp₁.exists_fac p₂
  have hdeg : GaloisCategory.degree A₁ = GaloisCategory.degree A₂ :=
    Nat.dvd_antisymm (GaloisCategory.degree_dvd_of_hom r₂) (GaloisCategory.degree_dvd_of_hom r₁)
  have : IsIso r₁ := (GaloisCategory.isIso_iff_degree_eq_of_isConnected r₁).mpr hdeg
  exact ⟨asIso r₁, hr₁⟩

/-- Pointed uniqueness of Galois closures: given `F.map p₁ a₁ = x` and `F.map p₂ a₂ = x`, there is
a unique isomorphism `e : A₁ ≅ A₂` over `X` carrying `a₁` to `a₂`. -/
theorem IsGaloisClosure.existsUnique_iso_over (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    {A₁ A₂ X : C} {p₁ : A₁ ⟶ X} {p₂ : A₂ ⟶ X}
    (hp₁ : IsGaloisClosure p₁) (hp₂ : IsGaloisClosure p₂)
    {a₁ : F.obj A₁} {a₂ : F.obj A₂} {x : F.obj X}
    (ha₁ : F.map p₁ a₁ = x) (ha₂ : F.map p₂ a₂ = x) :
    ∃! e : A₁ ≅ A₂, e.hom ≫ p₂ = p₁ ∧ F.map e.hom a₁ = a₂ := by
  have : IsGalois A₁ := hp₁.isGalois
  have : IsGalois A₂ := hp₂.isGalois
  obtain ⟨e₀, he₀⟩ := hp₁.exists_iso_over hp₂
  have hmap : F.map p₂ (F.map e₀.hom a₁) = x := by
    rw [← FintypeCat.comp_apply, ← F.map_comp, he₀, ha₁]
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (relAut p₂)
    (⟨F.map e₀.hom a₁, hmap⟩ : {a : F.obj A₂ // F.map p₂ a = x}) ⟨a₂, ha₂⟩
  refine ⟨e₀ ≪≫ σ.val.asIso, ⟨?_, ?_⟩, fun e' ⟨_, he'a⟩ ↦ ?_⟩
  · rw [Iso.trans_hom, Category.assoc, σ.property, he₀]
  · rw [Iso.trans_hom, F.map_comp, FintypeCat.comp_apply]
    exact congrArg Subtype.val hσ
  · refine Iso.ext (evaluation_injective_of_isConnected F A₁ A₂ a₁ ?_)
    dsimp only
    rw [he'a, Iso.trans_hom, F.map_comp, FintypeCat.comp_apply]
    exact (congrArg Subtype.val hσ).symm

/-- For every Galois closure `p : A ⟶ X` of a connected object `X`, `deg(X)` divides `deg(A)`. -/
theorem IsGaloisClosure.degree_dvd {A X : C} [IsConnected X] {p : A ⟶ X}
    (hp : IsGaloisClosure p) :
    GaloisCategory.degree X ∣ GaloisCategory.degree A := by
  let F₀ := CategoryTheory.GaloisCategory.getFiberFunctor C
  obtain ⟨x₀⟩ := nonempty_fiber_of_isConnected F₀ X
  rw [hp.degree_eq_index_normalCore F₀ (Aut F₀) x₀,
    ← index_openStabilizer_eq_degree F₀ (Aut F₀) X x₀]
  exact Subgroup.index_dvd_of_le (openStabilizer F₀ (Aut F₀) X x₀).toSubgroup.normalCore_le

/-- Poincaré's factorial bound: for every Galois closure `p : A ⟶ X` of a connected object `X`,
`deg(A)` divides `(deg(X))!`. -/
theorem IsGaloisClosure.degree_dvd_factorial {A X : C} [IsConnected X] {p : A ⟶ X}
    (hp : IsGaloisClosure p) :
    GaloisCategory.degree A ∣ (GaloisCategory.degree X).factorial := by
  let F₀ := CategoryTheory.GaloisCategory.getFiberFunctor C
  obtain ⟨x₀⟩ := nonempty_fiber_of_isConnected F₀ X
  let U := (openStabilizer F₀ (Aut F₀) X x₀).toSubgroup
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  rw [hp.degree_eq_index_normalCore F₀ (Aut F₀) x₀,
    ← index_openStabilizer_eq_degree F₀ (Aut F₀) X x₀]
  exact U.index_normalCore_dvd_factorial_index

end ExistenceUniquenessAndBounds

end PreGaloisCategory

/-! ### 4. Domain-Authentic `[Nontrivial]` $S_3$ Witnesses -/

namespace GaloisCategory
section PermThreeWitnesses

open scoped GaloisCategory

/-- Evaluation morphism `regPermThreeAction ⟶ stdPermThreeAction` sending `σ ↦ σ 0` in
`Action FintypeCat.{0} (Equiv.Perm (Fin 3))`. -/
def regToStdPermThreeHom : regPermThreeAction ⟶ stdPermThreeAction where
  hom := FintypeCat.homMk (fun σ : Equiv.Perm (Fin 3) ↦ σ 0)
  comm g := FintypeCat.hom_ext _ _ fun σ : Equiv.Perm (Fin 3) ↦ Equiv.Perm.mul_apply g σ 0

/-- Defining equation for `regToStdPermThreeHom`. -/
theorem regToStdPermThreeHom_def :
    regToStdPermThreeHom =
      { hom := FintypeCat.homMk (fun σ : Equiv.Perm (Fin 3) ↦ σ 0)
        comm := fun g ↦ FintypeCat.hom_ext _ _ fun σ : Equiv.Perm (Fin 3) ↦
          Equiv.Perm.mul_apply g σ 0 } := rfl

/-- `regToStdPermThreeHom` evaluates each `σ : Equiv.Perm (Fin 3)` at `(0 : Fin 3)`. -/
theorem regToStdPermThreeHom_hom_apply (σ : Equiv.Perm (Fin 3)) :
    regToStdPermThreeHom.hom σ = σ 0 := rfl

/-- `regToStdPermThreeHom : regPermThreeAction ⟶ stdPermThreeAction` is a Galois closure of
`stdPermThreeAction`, attaining the sharp factorial bound `6 = 3!`. -/
theorem isGaloisClosure_regToStdPermThreeHom : IsGaloisClosure regToStdPermThreeHom := by
  let F₀ := Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3))
  let G := Aut F₀
  let pt₀ : F₀.obj stdPermThreeAction := (0 : Fin 3)
  rw [isGaloisClosure_iff_galoisKernel_eq_normalCore F₀ G pt₀ regToStdPermThreeHom]
  let U := (openStabilizer F₀ G stdPermThreeAction pt₀).toSubgroup
  let K := (galoisKernel F₀ G regPermThreeAction).toSubgroup
  have hKU : K ≤ U.normalCore :=
    galoisKernel_le_normalCore_openStabilizer F₀ G pt₀ regToStdPermThreeHom
  have hFinK : K.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hFinCore : U.normalCore.FiniteIndex := Subgroup.finiteIndex_of_le hKU
  have hU_idx : U.index = 3 := by
    rw [index_openStabilizer_eq_degree F₀ G stdPermThreeAction pt₀, degree_stdPermThreeAction]
  have hK_idx : K.index = 6 := by
    rw [Subgroup.index_eq_card, card_quotientGaloisKernel_regPermThreeAction]
  have hne_one : U.normalCore.relIndex U ≠ 1 := fun h1 ↦
    not_normal_openStabilizer_stdPermThreeAction <| by
      have heq : U.normalCore = U := le_antisymm U.normalCore_le (Subgroup.relIndex_eq_one.mp h1)
      change U.Normal
      rw [← heq]
      exact U.normalCore_normal
  have hcore_mul : U.normalCore.relIndex U * 3 = U.normalCore.index :=
    calc U.normalCore.relIndex U * 3
        = U.normalCore.relIndex U * U.index := by rw [hU_idx]
      _ = U.normalCore.index := Subgroup.relIndex_mul_index U.normalCore_le
  have hcore_le6 : U.normalCore.index ≤ 6 :=
    Nat.le_of_dvd (by decide) (hK_idx ▸ Subgroup.index_dvd_of_le hKU)
  have hrel_pos : 0 < U.normalCore.relIndex U := by
    by_contra h0
    exact hFinCore.index_ne_zero (by omega)
  have hcore_eq6 : U.normalCore.index = 6 := by omega
  have hrelK : K.relIndex U.normalCore = 1 := by
    apply Nat.mul_right_cancel (by omega : 0 < U.normalCore.index)
    rw [one_mul, Subgroup.relIndex_mul_index hKU, hK_idx, hcore_eq6]
  exact le_antisymm hKU (Subgroup.relIndex_eq_one.mp hrelK)

/-- Sharpness of Poincaré's factorial bound:
`degree regPermThreeAction = (degree stdPermThreeAction).factorial = 6`. -/
theorem degree_regPermThreeAction_eq_factorial_stdPermThreeAction :
    degree regPermThreeAction = (degree stdPermThreeAction).factorial := by
  rw [degree_regPermThreeAction, degree_stdPermThreeAction]
  rfl

/-- Negative witness: `𝟙 stdPermThreeAction` is **not** a Galois closure because
`stdPermThreeAction` is not Galois. -/
theorem not_isGaloisClosure_id_stdPermThreeAction :
    ¬ IsGaloisClosure (𝟙 stdPermThreeAction) := fun h ↦
  not_isGalois_stdPermThreeAction h.isGalois

/-- Negative witness with Galois source: `terminal.from regPermThreeAction` is **not** a Galois
closure of `⊤_ _` because its degree `6` exceeds `(degree (⊤_ _)).factorial = 1`. -/
theorem not_isGaloisClosure_terminalFrom_regPermThreeAction :
    ¬ IsGaloisClosure (terminal.from regPermThreeAction) := fun h ↦ by
  have hdvd := h.degree_dvd_factorial
  rw [degree_regPermThreeAction, degree_top] at hdvd
  exact absurd hdvd (by decide)

/-- Combined `[Nontrivial]` witness in `Action FintypeCat.{0} (Equiv.Perm (Fin 3))` verifying
positive and negative instances of `IsGaloisClosure`, sharpness of the factorial bound, and the
intermediate-quotient isomorphism for `regToStdPermThreeHom`. -/
theorem exists_nontrivial_galois_closure_witness :
    Nontrivial stdPermThreeAction.V ∧
    Nontrivial regPermThreeAction.V ∧
    IsGaloisClosure regToStdPermThreeHom ∧
    degree regPermThreeAction = (degree stdPermThreeAction).factorial ∧
    ¬ IsGaloisClosure (𝟙 stdPermThreeAction) ∧
    ¬ IsGaloisClosure (terminal.from regPermThreeAction) ∧
    Nat.card (relAut regToStdPermThreeHom) = 2 ∧
    (relAut regToStdPermThreeHom).index = 3 ∧
    ¬ (relAut regToStdPermThreeHom).Normal ∧
    Nonempty (galoisQuotient regPermThreeAction (relAut regToStdPermThreeHom) ≅
      stdPermThreeAction) := by
  have hmul : Nat.card (relAut regToStdPermThreeHom) * 3 = 6 := by
    have h := card_relAut_mul_degree regToStdPermThreeHom
    rwa [degree_stdPermThreeAction, degree_regPermThreeAction] at h
  have hidx : (relAut regToStdPermThreeHom).index = 3 := by
    rw [index_relAut_eq_degree, degree_stdPermThreeAction]
  have hnotN : ¬ (relAut regToStdPermThreeHom).Normal := by
    rw [← isGalois_iff_relAut_normal]
    exact not_isGalois_stdPermThreeAction
  exact ⟨inferInstance, inferInstance, isGaloisClosure_regToStdPermThreeHom,
    degree_regPermThreeAction_eq_factorial_stdPermThreeAction,
    not_isGaloisClosure_id_stdPermThreeAction,
    not_isGaloisClosure_terminalFrom_regPermThreeAction,
    by omega, hidx, hnotN, ⟨galoisQuotientRelAutIso regToStdPermThreeHom⟩⟩

end PermThreeWitnesses
end GaloisCategory

end CategoryTheory

end
