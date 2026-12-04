module

public import PaperLib.AlgebraicGeometry.AdicThickeningSystem.AdicProjectiveLimit
public import PaperLib.AlgebraicGeometry.AdicThickeningSystem.CoherentModule
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Affine
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.RingTheory.AdicCompletion.Noetherian

import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Grothendieck's Affine Equivalence and Abelianity for Coherent Formal Modules

For an adic ring `A` with finitely generated ideal of definition `I = A.ideal`, we construct the
levelwise global-sections inverse system `(levelSections M n, levelTransition M n)` and the
additive formal global-sections functor
`formalSectionsFunctor A : CoherentFormalModule (Spf A) ⥤ FGModuleCat A.carrier` (valid without
Noetherianity). When `A.carrier` is Noetherian, we construct the additive formalization functor
`formalizationFunctor A : FGModuleCat A.carrier ⥤ CoherentFormalModule (Spf A)` and prove
Grothendieck's affine equivalence `affineEquivalence A`, deducing abelianity for
`CoherentFormalModule (Spf A)` and `CoherentFormalModule ((Spec R).formalCompletion I)`.

## Main declarations
- `TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule`:
  - `formalizationFunctor`, `formalizationFunctor_def`, `formalizationFunctor_obj_obj`,
    `formalizationFunctor_map_app`, `instAdditiveFormalizationFunctor`;
  - `levelSections`, `levelSections_def`, `levelTransition`, `levelTransition_def`,
    `levelTransition_apply`, `levelTransition_naturality`, `pow_smul_top_levelSections`,
    `levelTransition_surjective`, `ker_levelTransition`, `instFiniteLevelSectionsZero`,
    `formalSections`, `formalSections_def`, `mem_formalSections_iff`, `instFiniteFormalSections`,
    `formalSectionsMap`, `formalSectionsMap_def`, `formalSectionsMap_apply_val`,
    `formalSectionsFunctor`, `formalSectionsFunctor_def`, `formalSectionsFunctor_obj`,
    `formalSectionsFunctor_map`, `instAdditiveFormalSectionsFunctor`;
  - `affineEquivalenceUnitIso`, `affineEquivalenceUnitIso_def`,
    `affineEquivalenceCounitIso`,
    `affineEquivalenceCounitIso_def`, `affineEquivalence`, `affineEquivalence_def`,
    `affineEquivalence_functor`, `affineEquivalence_inverse`;
  - `instAbelianSpf`, `nontrivial_formalSections_formalizationFunctor_self`,
    `not_isZero_formalizationFunctor_self`.
- `AlgebraicGeometry.Scheme.formalCompletion`:
  - `formalCompletionSpecEquiv`, `formalCompletionSpecEquiv_def`,
    `instAbelianFormalCompletionSpec`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.AdicThickeningSystem
open scoped TensorProduct ChangeOfRings

universe u

namespace TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule

local notation:max f "^*" => Scheme.Modules.pullback f
local notation "pbId" => Scheme.Modules.pullbackId
local notation "pbComp" => Scheme.Modules.pullbackComp
local notation "pbCongr" => Scheme.Modules.pullbackCongr

/-! ### Private base-change and pullback-extensionality helpers -/

private noncomputable def extendScalarsQuotEquiv {R S : Type u} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Surjective f) (X : ModuleCat.{u} R) :
    (ModuleCat.restrictScalars f).obj ((ModuleCat.extendScalars f).obj X) ≃ₗ[R]
      X ⧸ (RingHom.ker f • (⊤ : Submodule R X)) :=
  let : Algebra R S := f.toAlgebra
  let eRS : (R ⧸ RingHom.ker f) ≃ₗ[R] S :=
    { RingHom.quotientKerEquivOfSurjective hf with
      map_smul' r x := by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change f (r * a) = f r * f a; exact map_mul f r a }
  let e1 : (ModuleCat.restrictScalars f).obj ((ModuleCat.extendScalars f).obj X) ≃ₗ[R]
      (S ⊗[R] X) :=
    { (ModuleCat.extendScalarsAlgebraMapIso X).toLinearEquiv.toAddEquiv with
      map_smul' r z := by
        let z' : (ModuleCat.extendScalars (algebraMap R S)).obj X := z
        exact ((ModuleCat.extendScalarsAlgebraMapIso X).hom.hom.map_smul (f r) z').trans
          (algebraMap_smul S r _) }
  e1.trans ((TensorProduct.congr eRS.symm (LinearEquiv.refl R X)).trans
    (TensorProduct.quotTensorEquivQuotSMul X (RingHom.ker f)))

private lemma extendScalarsQuotEquiv_unit {R S : Type u} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Surjective f) (X : ModuleCat.{u} R) (x : X) :
    extendScalarsQuotEquiv hf X ((ModuleCat.extendRestrictScalarsAdj f).unit.app X x) =
      Submodule.Quotient.mk x := by
  let : Algebra R S := f.toAlgebra
  have h1 : (RingHom.quotientKerEquivOfSurjective hf).symm (1 : S) = 1 := map_one _
  have htmul : (ModuleCat.extendScalarsAlgebraMapIso X).hom
      ((1 : S) ⊗ₜ[R, algebraMap R S] x) = (1 : S) ⊗ₜ[R] x :=
    ModuleCat.extendScalarsAlgebraMapIso_hom_tmul X 1 x
  dsimp only [extendScalarsQuotEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_mk,
    AddEquiv.toFun_eq_coe, AddEquiv.coe_mk]
  change TensorProduct.quotTensorEquivQuotSMul X (RingHom.ker f)
    ((TensorProduct.congr _ (LinearEquiv.refl R X))
      ((ModuleCat.extendScalarsAlgebraMapIso X).hom ((1 : S) ⊗ₜ[R, algebraMap R S] x))) = _
  rw [htmul, TensorProduct.congr_tmul]
  change TensorProduct.quotTensorEquivQuotSMul X (RingHom.ker f)
    ((RingHom.quotientKerEquivOfSurjective hf).symm 1 ⊗ₜ[R] x) = _
  rw [h1, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]

private lemma surjective_extendRestrictScalarsAdj_unit {R S : Type u} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Surjective f) (X : ModuleCat.{u} R) :
    Function.Surjective ((ModuleCat.extendRestrictScalarsAdj f).unit.app X).hom := by
  intro y
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (extendScalarsQuotEquiv hf X y)
  exact ⟨x, (extendScalarsQuotEquiv hf X).injective
    ((extendScalarsQuotEquiv_unit hf X x).trans hx)⟩

private lemma ker_extendRestrictScalarsAdj_unit {R S : Type u} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Surjective f) (X : ModuleCat.{u} R) :
    LinearMap.ker ((ModuleCat.extendRestrictScalarsAdj f).unit.app X).hom =
      (RingHom.ker f • (⊤ : Submodule R X)) := by
  have hcomp : (extendScalarsQuotEquiv hf X).toLinearMap.comp
      ((ModuleCat.extendRestrictScalarsAdj f).unit.app X).hom =
      Submodule.mkQ (RingHom.ker f • (⊤ : Submodule R X)) :=
    LinearMap.ext (extendScalarsQuotEquiv_unit hf X)
  rw [← Submodule.ker_mkQ (RingHom.ker f • (⊤ : Submodule R X)), ← hcomp,
    LinearEquiv.ker_comp]

private lemma tildeFunctorCompPullbackIso_inv_app_toOpen_unit {R S : CommRingCat.{u}} (f : R ⟶ S)
    (N : ModuleCat.{u} R) (x : N) :
    ((tildeFunctorCompPullbackIso f).inv.app N).val.app (.op ⊤)
        (tilde.toOpen ((ModuleCat.extendScalars f.hom).obj N) ⊤
          (((ModuleCat.extendRestrictScalarsAdj f.hom).unit.app N) x)) =
      (Spec.map f).pullbackSections (tilde N) ⊤ (tilde.toOpen N ⊤ x) := by
  let s : Γ(tilde N, ⊤) := tilde.toOpen N ⊤ x
  have hu := tildeFunctorCompPullbackIso_hom_app_unit_toOpen f N x
  have h1 := congrArg (((tildeFunctorCompPullbackIso f).inv.app N).val.app (.op ⊤)) hu.symm
  have hpb : ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)).unit.app
      (tilde N)).val.app (.op ⊤) (tilde.toOpen N ⊤ x) =
      (Spec.map f).pullbackSections (tilde N) ⊤ s :=
    (Scheme.Hom.pullbackSections_apply (Spec.map f) (tilde N) ⊤ s).symm
  rw [hpb] at h1
  exact h1.trans (congr($((tildeFunctorCompPullbackIso f).hom_inv_id_app N).val.app (.op ⊤)
    ((Spec.map f).pullbackSections (tilde N) ⊤ s)))

private lemma pullback_tilde_hom_ext {R S : CommRingCat.{u}} {f : R ⟶ S}
    (hf : Function.Surjective f.hom) {g : Spec S ⟶ Spec R} (hg : g = Spec.map f)
    {N : ModuleCat.{u} R} {P : (Spec S).Modules} {α β : g^*.obj (tilde N) ⟶ P}
    (h : ∀ x : N, α.app ⊤ (g.pullbackSections (tilde N) ⊤ (tilde.toOpen N ⊤ x)) =
      β.app ⊤ (g.pullbackSections (tilde N) ⊤ (tilde.toOpen N ⊤ x))) : α = β := by
  subst hg
  refine (cancel_epi ((tildeFunctorCompPullbackIso f).inv.app N)).mp ?_
  refine tilde_hom_ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := surjective_extendRestrictScalarsAdj_unit hf N y
  change α.app ⊤ (((tildeFunctorCompPullbackIso f).inv.app N).val.app (.op ⊤) _) =
    β.app ⊤ (((tildeFunctorCompPullbackIso f).inv.app N).val.app (.op ⊤) _)
  rw [tildeFunctorCompPullbackIso_inv_app_toOpen_unit f N x]
  exact h x

private lemma pullbackSections_congr_top {X Y : Scheme.{u}} {g g' : Y ⟶ X} (h : g = g')
    (M : X.Modules) (s : Γ(M, ⊤)) :
    ((pbCongr h).hom.app M).app ⊤ (g.pullbackSections M ⊤ s) = g'.pullbackSections M ⊤ s := by
  cases h; rfl

private abbrev quotRing (A : AdicRing.{u}) (n : ℕ) : CommRingCat.{u} :=
  CommRingCat.of (A.carrier ⧸ A.ideal ^ (n + 1))

private noncomputable abbrev quotMk (A : AdicRing.{u}) (n : ℕ) :
    CommRingCat.of A.carrier ⟶ quotRing A n :=
  CommRingCat.ofHom (Ideal.Quotient.mk (A.ideal ^ (n + 1)))

private noncomputable abbrev quotFactor (A : AdicRing.{u}) (n : ℕ) :
    quotRing A (n + 1) ⟶ quotRing A n :=
  CommRingCat.ofHom (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))))

private lemma quotMk_surjective (A : AdicRing.{u}) (n : ℕ) :
    Function.Surjective (quotMk A n).hom := Ideal.Quotient.mk_surjective

private lemma quotFactor_surjective (A : AdicRing.{u}) (n : ℕ) :
    Function.Surjective (quotFactor A n).hom := by
  intro y; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk _ a, rfl⟩

private lemma quotFactor_comp_quotMk (A : AdicRing.{u}) (n : ℕ) :
    (quotMk A n).hom = (quotFactor A n).hom.comp (quotMk A (n + 1)).hom := by ext a; rfl

private noncomputable def levelMod {A : AdicRing.{u}} (M : CoherentFormalModule (Spf A)) (n : ℕ) :
    (Spec (quotRing A n)).Modules := M.obj n

private noncomputable def levelTransIso {A : AdicRing.{u}} (M : CoherentFormalModule (Spf A))
    (n : ℕ) : (Spec.map (quotFactor A n))^*.obj (levelMod M (n + 1)) ≅ levelMod M n :=
  M.transitionIso n

private lemma isQuasicoherent_levelMod {A : AdicRing.{u}}
    (M : CoherentFormalModule (Spf A)) (n : ℕ) : (levelMod M n).IsQuasicoherent :=
  have : (levelMod M n).IsFinitePresentation := M.isFinitePresentation n
  SheafOfModules.instIsQuasicoherentOfIsFinitePresentation (levelMod M n)

private noncomputable abbrev toSpecApp (A : AdicRing.{u}) (n : ℕ) :
    (Spf A).X n ⟶ Spec (CommRingCat.of A.carrier) := (Spf.toSpec A).app n

private lemma iso_hom_inv_app_top {X : Scheme.{u}} {F G : X.Modules} (e : F ≅ G)
    (s : Γ(G, ⊤)) :
    e.hom.app ⊤ (e.inv.app ⊤ s) = s :=
  congrArg (fun φ : G ⟶ G ↦ φ.app ⊤ s) e.inv_hom_id

private lemma mem_map_smul_top_restrictScalars {R S : Type u} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Surjective f) (I : Ideal R)
    (X : ModuleCat.{u} S) (x : (ModuleCat.restrictScalars f).obj X) :
    ((x : X) ∈ (I.map f • (⊤ : Submodule S X))) ↔
      x ∈ (I • (⊤ : Submodule R ((ModuleCat.restrictScalars f).obj X))) := by
  let : Module R X := Module.compHom X f
  change x ∈ I.map f • (⊤ : Submodule S X) ↔ x ∈ I • (⊤ : Submodule R X)
  constructor
  · intro hx
    refine Submodule.smul_induction_on (p := fun z : X ↦ z ∈ I • (⊤ : Submodule R X)) hx ?_
      (fun _ _ ha hb ↦ add_mem ha hb)
    intro r hr y _
    refine Submodule.span_induction (p := fun r _ ↦ r • y ∈ I • (⊤ : Submodule R X)) ?_
      (by rw [zero_smul]; exact Submodule.zero_mem _)
      (fun r₁ r₂ _ _ ha hb ↦ by rw [add_smul]; exact Submodule.add_mem _ ha hb)
      (fun s r _ ha ↦ by
        obtain ⟨a, rfl⟩ := hf s
        rw [smul_eq_mul, mul_smul]
        exact Submodule.smul_mem _ a ha) hr
    rintro _ ⟨a, ha, rfl⟩
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  · intro hx
    refine Submodule.smul_induction_on
      (p := fun z : X ↦ z ∈ I.map f • (⊤ : Submodule S X)) hx ?_
      (fun _ _ ha hb ↦ add_mem ha hb)
    intro a ha y _
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem f ha) Submodule.mem_top

/-! ### Part 1: Affine formalization functor -/

section FormalizationFunctor

/-- The affine formalization functor `FGModuleCat A.carrier ⥤ CoherentFormalModule (Spf A)` for a
Noetherian adic ring `A`, obtained by associating a finitely presented sheaf on `Spec A`, embedding
into the constant system, and pulling back along `Spf.toSpec A`. -/
@[expose] noncomputable def formalizationFunctor (A : AdicRing.{u}) [IsNoetherianRing A.carrier] :
    FGModuleCat.{u} A.carrier ⥤ CoherentFormalModule (Spf A) :=
  FinitelyPresentedSheaf.tildeFunctor (CommRingCat.of A.carrier) ⋙
    ofSchemeFunctor (Spec (CommRingCat.of A.carrier)) ⋙ pullback (Spf.toSpec A)

/-- Explicit composition formula for `formalizationFunctor`. -/
theorem formalizationFunctor_def (A : AdicRing.{u}) [IsNoetherianRing A.carrier] :
    formalizationFunctor A =
      FinitelyPresentedSheaf.tildeFunctor (CommRingCat.of A.carrier) ⋙
        ofSchemeFunctor (Spec (CommRingCat.of A.carrier)) ⋙ pullback (Spf.toSpec A) := rfl

@[simp, grind =]
theorem formalizationFunctor_obj_obj (A : AdicRing.{u}) [IsNoetherianRing A.carrier]
    (N : FGModuleCat.{u} A.carrier) (n : ℕ) :
    ((formalizationFunctor A).obj N).obj n =
      ((Spf.toSpec A).app n)^*.obj (tilde (R := CommRingCat.of A.carrier) N.obj) := rfl

@[simp, grind =]
theorem formalizationFunctor_map_app (A : AdicRing.{u}) [IsNoetherianRing A.carrier]
    {M N : FGModuleCat.{u} A.carrier} (φ : M ⟶ N) (n : ℕ) :
    ((formalizationFunctor A).map φ).app n =
      ((Spf.toSpec A).app n)^*.map (tilde.map (R := CommRingCat.of A.carrier) φ.hom) := rfl

private lemma tildeFunctor_map_add (R : CommRingCat.{u}) [IsNoetherianRing R]
    {M N : FGModuleCat.{u} R} (f g : M ⟶ N) :
    (FinitelyPresentedSheaf.tildeFunctor R).map (f + g) =
      (FinitelyPresentedSheaf.tildeFunctor R).map f +
        (FinitelyPresentedSheaf.tildeFunctor R).map g :=
  Functor.map_add _

/-- The affine formalization functor `formalizationFunctor A` is additive. -/
instance instAdditiveFormalizationFunctor (A : AdicRing.{u}) [IsNoetherianRing A.carrier] :
    (formalizationFunctor A).Additive where
  map_add {M N f g} := by
    let R : CommRingCat.{u} := CommRingCat.of A.carrier
    have h1 := tildeFunctor_map_add R f g
    have h2 : (ofSchemeFunctor (Spec R)).map
          ((FinitelyPresentedSheaf.tildeFunctor R).map f +
            (FinitelyPresentedSheaf.tildeFunctor R).map g) =
        (ofSchemeFunctor (Spec R)).map ((FinitelyPresentedSheaf.tildeFunctor R).map f) +
          (ofSchemeFunctor (Spec R)).map ((FinitelyPresentedSheaf.tildeFunctor R).map g) :=
      Functor.map_add _
    have h3 : (CoherentFormalModule.pullback (Spf.toSpec A)).map
          ((ofSchemeFunctor (Spec R)).map ((FinitelyPresentedSheaf.tildeFunctor R).map f) +
            (ofSchemeFunctor (Spec R)).map ((FinitelyPresentedSheaf.tildeFunctor R).map g)) =
        (formalizationFunctor A).map f + (formalizationFunctor A).map g :=
      Functor.map_add _
    exact (congrArg (fun φ ↦ (CoherentFormalModule.pullback (Spf.toSpec A)).map
      ((ofSchemeFunctor (Spec R)).map φ)) h1).trans
      ((congrArg (CoherentFormalModule.pullback (Spf.toSpec A)).map h2).trans h3)

end FormalizationFunctor

/-! ### Part 2: Levelwise global sections, transitions, and formal global sections functor -/

section FormalSections

variable {A : AdicRing.{u}}

/-- The `A`-module of global sections of a coherent formal module `M` on `Spf A` at level `n`,
with `A.carrier` acting through `A.carrier →+* A.carrier ⧸ A.ideal ^ (n + 1)`. -/
@[expose] noncomputable def levelSections (M : CoherentFormalModule (Spf A)) (n : ℕ) :
    ModuleCat.{u} A.carrier :=
  (ModuleCat.restrictScalars (Ideal.Quotient.mk (A.ideal ^ (n + 1)))).obj
    ((moduleSpecΓFunctor (R := CommRingCat.of (A.carrier ⧸ A.ideal ^ (n + 1)))).obj (M.obj n))

/-- Explicit unfolding of `levelSections`. -/
theorem levelSections_def (M : CoherentFormalModule (Spf A)) (n : ℕ) :
    levelSections M n =
      (ModuleCat.restrictScalars (Ideal.Quotient.mk (A.ideal ^ (n + 1)))).obj
        ((moduleSpecΓFunctor (R := CommRingCat.of (A.carrier ⧸ A.ideal ^ (n + 1)))).obj
          (M.obj n)) := rfl

private noncomputable def levelTransitionCat (M : CoherentFormalModule (Spf A)) (n : ℕ) :
    (moduleSpecΓFunctor (R := quotRing A (n + 1))).obj (levelMod M (n + 1)) ⟶
      (ModuleCat.restrictScalars (quotFactor A n).hom).obj
        ((moduleSpecΓFunctor (R := quotRing A n)).obj (levelMod M n)) :=
  (moduleSpecΓFunctor (R := quotRing A (n + 1))).map
    ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (quotFactor A n))).homEquiv _ _
      (levelTransIso M n).hom) ≫
    (pushforwardCompModuleSpecΓFunctorIso (quotFactor A n)).hom.app (levelMod M n)

private noncomputable def levelTransitionHom (M : CoherentFormalModule (Spf A)) (n : ℕ) :
    levelSections M (n + 1) ⟶ levelSections M n :=
  (ModuleCat.restrictScalars (quotMk A (n + 1)).hom).map (levelTransitionCat M n) ≫
    (ModuleCat.restrictScalarsComp'App (quotMk A (n + 1)).hom (quotFactor A n).hom
      (quotMk A n).hom (quotFactor_comp_quotMk A n) _).inv

/-- The canonical `A`-linear transition homomorphism `levelSections M (n + 1) →ₗ[A.carrier]
levelSections M n` induced on global sections by the reduction isomorphism `M.transitionIso n`. -/
noncomputable def levelTransition (M : CoherentFormalModule (Spf A)) (n : ℕ) :
    levelSections M (n + 1) →ₗ[A.carrier] levelSections M n :=
  (levelTransitionHom M n).hom

/-- Evaluation of `levelTransition M n` on a global section `x` pulls `x` back along `(Spf A).ι n`
and applies the reduction isomorphism `(M.transitionIso n).hom`. -/
theorem levelTransition_apply (M : CoherentFormalModule (Spf A)) (n : ℕ)
    (x : levelSections M (n + 1)) :
    levelTransition M n x =
      (M.transitionIso n).hom.app ⊤ (((Spf A).ι n).pullbackSections (M.obj (n + 1)) ⊤ x) := by
  let x' : (ModuleCat.restrictScalars (quotMk A (n + 1)).hom).obj
      ((moduleSpecΓFunctor (R := quotRing A (n + 1))).obj (levelMod M (n + 1))) := x
  let x₀ : (moduleSpecΓFunctor (R := quotRing A (n + 1))).obj (levelMod M (n + 1)) := x
  let f := (ModuleCat.restrictScalars (quotMk A (n + 1)).hom).map (levelTransitionCat M n)
  let r := (ModuleCat.restrictScalarsComp'App (quotMk A (n + 1)).hom (quotFactor A n).hom
    (quotMk A n).hom (quotFactor_comp_quotMk A n)
    ((moduleSpecΓFunctor (R := quotRing A n)).obj (levelMod M n))).inv
  have h1 : levelTransition M n x = r (f x') := ModuleCat.comp_apply f r x'
  have h2 : r (f x') = levelTransitionCat M n x₀ :=
    (ModuleCat.restrictScalarsComp'App_inv_apply _ _ _ _ _ _).trans
      (ModuleCat.restrictScalars.map_apply _ (levelTransitionCat M n) x')
  have h3 : levelTransitionCat M n x₀ =
      (moduleSpecΓFunctor (R := quotRing A (n + 1))).map
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (quotFactor A n))).homEquiv _ _
          (levelTransIso M n).hom) x₀ := by
    rw [levelTransitionCat, ModuleCat.comp_apply,
      pushforwardCompModuleSpecΓFunctorIso_hom_app_apply]
  have h4 : (moduleSpecΓFunctor (R := quotRing A (n + 1))).map
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (quotFactor A n))).homEquiv _ _
          (levelTransIso M n).hom) x₀ =
      (levelTransIso M n).hom.app ⊤
        ((Spec.map (quotFactor A n)).pullbackSections (levelMod M (n + 1)) ⊤ x₀) := by
    rw [Adjunction.homEquiv_unit, Functor.map_comp, ModuleCat.comp_apply]
    exact congrArg ((levelTransIso M n).hom.app ⊤)
      (Scheme.Hom.pullbackSections_apply (Spec.map (quotFactor A n))
        (levelMod M (n + 1)) ⊤ x₀).symm
  exact h1.trans (h2.trans (h3.trans h4))

/-- Explicit function-level formula for `levelTransition`. -/
theorem levelTransition_def (M : CoherentFormalModule (Spf A)) (n : ℕ) :
    (levelTransition M n : levelSections M (n + 1) → levelSections M n) = fun x ↦
      (M.transitionIso n).hom.app ⊤ (((Spf A).ι n).pullbackSections (M.obj (n + 1)) ⊤ x) :=
  funext (levelTransition_apply M n)

private noncomputable def levelTransitionTailIso (M : CoherentFormalModule (Spf A)) (n : ℕ) :
    (ModuleCat.restrictScalars (quotMk A (n + 1)).hom).obj
      ((ModuleCat.restrictScalars (quotFactor A n).hom).obj
        ((ModuleCat.extendScalars (quotFactor A n).hom).obj
          ((moduleSpecΓFunctor (R := quotRing A (n + 1))).obj (levelMod M (n + 1))))) ≅
      (ModuleCat.restrictScalars (quotMk A n).hom).obj
        ((moduleSpecΓFunctor (R := quotRing A n)).obj (levelMod M n)) :=
  have := isQuasicoherent_levelMod M (n + 1)
  (ModuleCat.restrictScalars (quotMk A (n + 1)).hom).mapIso
      ((ModuleCat.restrictScalars (quotFactor A n).hom).mapIso
        (CommRingCat.Hom.moduleSpecΓPullbackIso (quotFactor A n) (levelMod M (n + 1)) ≪≫
          (moduleSpecΓFunctor (R := quotRing A n)).mapIso (levelTransIso M n))) ≪≫
    (ModuleCat.restrictScalarsComp'App (quotMk A (n + 1)).hom (quotFactor A n).hom
      (quotMk A n).hom (quotFactor_comp_quotMk A n) _).symm

private lemma levelTransitionHom_eq_comp_unit (M : CoherentFormalModule (Spf A)) (n : ℕ) :
    levelTransitionHom M n =
      ((ModuleCat.restrictScalars (quotMk A (n + 1)).hom).map
          ((ModuleCat.extendRestrictScalarsAdj (quotFactor A n).hom).unit.app
            ((moduleSpecΓFunctor (R := quotRing A (n + 1))).obj (levelMod M (n + 1))) :
              (moduleSpecΓFunctor (R := quotRing A (n + 1))).obj (levelMod M (n + 1)) ⟶ _) :
          levelSections M (n + 1) ⟶ _) ≫
        (levelTransitionTailIso M n).hom := by
  have := isQuasicoherent_levelMod M (n + 1)
  let X := (moduleSpecΓFunctor (R := quotRing A (n + 1))).obj (levelMod M (n + 1))
  let r := (ModuleCat.restrictScalarsComp'App (quotMk A (n + 1)).hom (quotFactor A n).hom
    (quotMk A n).hom (quotFactor_comp_quotMk A n)
    ((moduleSpecΓFunctor (R := quotRing A n)).obj (levelMod M n))).inv
  have hinner : levelTransitionCat M n =
      ((ModuleCat.extendRestrictScalarsAdj (quotFactor A n).hom).unit.app X : X ⟶ _) ≫
        (ModuleCat.restrictScalars (quotFactor A n).hom).map
          ((CommRingCat.Hom.moduleSpecΓPullback (quotFactor A n)).app (levelMod M (n + 1)) ≫
            (moduleSpecΓFunctor (R := quotRing A n)).map (levelTransIso M n).hom) := by
    rw [levelTransitionCat, Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
    have hnat := (pushforwardCompModuleSpecΓFunctorIso (quotFactor A n)).hom.naturality
      (levelTransIso M n).hom
    dsimp only [Functor.comp_map] at hnat
    rw [hnat, ← Category.assoc, ← CommRingCat.Hom.unit_moduleSpecΓPullback_app, Category.assoc,
      ← Functor.map_comp]
  have hmap := congrArg (fun g ↦ (ModuleCat.restrictScalars (quotMk A (n + 1)).hom).map g ≫ r)
    hinner
  have hcomp : (ModuleCat.restrictScalars (quotMk A (n + 1)).hom).map
        (((ModuleCat.extendRestrictScalarsAdj (quotFactor A n).hom).unit.app X : X ⟶ _) ≫
          (ModuleCat.restrictScalars (quotFactor A n).hom).map
            ((CommRingCat.Hom.moduleSpecΓPullback (quotFactor A n)).app (levelMod M (n + 1)) ≫
              (moduleSpecΓFunctor (R := quotRing A n)).map (levelTransIso M n).hom)) ≫ r =
      ((ModuleCat.restrictScalars (quotMk A (n + 1)).hom).map
          ((ModuleCat.extendRestrictScalarsAdj (quotFactor A n).hom).unit.app X : X ⟶ _) ≫
        (ModuleCat.restrictScalars (quotMk A (n + 1)).hom).map
          ((ModuleCat.restrictScalars (quotFactor A n).hom).map
            ((CommRingCat.Hom.moduleSpecΓPullback (quotFactor A n)).app (levelMod M (n + 1)) ≫
              (moduleSpecΓFunctor (R := quotRing A n)).map (levelTransIso M n).hom))) ≫ r := by
    rw [Functor.map_comp]
  have htail : (levelTransitionTailIso M n).hom =
      (ModuleCat.restrictScalars (quotMk A (n + 1)).hom).map
        ((ModuleCat.restrictScalars (quotFactor A n).hom).map
          ((CommRingCat.Hom.moduleSpecΓPullback (quotFactor A n)).app (levelMod M (n + 1)) ≫
            (moduleSpecΓFunctor (R := quotRing A n)).map (levelTransIso M n).hom)) ≫ r := by
    rw [levelTransitionTailIso]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      CommRingCat.Hom.moduleSpecΓPullbackIso_hom]
    rfl
  exact hmap.trans (hcomp.trans ((Category.assoc _ _ r).trans (congrArg (_ ≫ ·) htail.symm)))

/-- The `(n + 1)`-st power of `A.ideal` annihilates the level-`n` global sections
`levelSections M n`. -/
theorem pow_smul_top_levelSections (M : CoherentFormalModule (Spf A)) (n : ℕ) :
    (A.ideal ^ (n + 1) • ⊤ : Submodule A.carrier (levelSections M n)) = ⊥ := by
  rw [eq_bot_iff, Submodule.smul_le]
  intro a ha x _
  let X := (moduleSpecΓFunctor (R := quotRing A n)).obj (levelMod M n)
  let x' : X := x
  have hsmul : (a : A.carrier) • x = (Ideal.Quotient.mk (A.ideal ^ (n + 1)) a) • x' := rfl
  rw [Submodule.mem_bot, hsmul, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_smul]
  rfl

/-- Every levelwise transition map `levelTransition M n` is surjective. -/
theorem levelTransition_surjective (M : CoherentFormalModule (Spf A)) (n : ℕ) :
    Function.Surjective (levelTransition M n) := by
  let X := (moduleSpecΓFunctor (R := quotRing A (n + 1))).obj (levelMod M (n + 1))
  let u : (ModuleCat.restrictScalars (quotMk A (n + 1)).hom).obj X ⟶ _ :=
    (ModuleCat.restrictScalars (quotMk A (n + 1)).hom).map
      ((ModuleCat.extendRestrictScalarsAdj (quotFactor A n).hom).unit.app X : X ⟶ _)
  have hfac_apply (x : levelSections M (n + 1)) :
      levelTransition M n x = (levelTransitionTailIso M n).hom.hom (u.hom x) :=
    congrArg (fun f ↦ f x)
      ((congrArg ModuleCat.Hom.hom (levelTransitionHom_eq_comp_unit M n)).trans
        (ModuleCat.hom_comp u (levelTransitionTailIso M n).hom))
  intro y
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso (levelTransitionTailIso M n).hom).2 y
  obtain ⟨x, hx⟩ := surjective_extendRestrictScalarsAdj_unit (quotFactor_surjective A n) X z
  exact ⟨x, (hfac_apply x).trans ((congrArg (levelTransitionTailIso M n).hom.hom hx).trans hz)⟩

/-- The kernel of `levelTransition M n` is `A.ideal ^ (n + 1) • ⊤` inside
`levelSections M (n + 1)`. -/
theorem ker_levelTransition (M : CoherentFormalModule (Spf A)) (n : ℕ) :
    LinearMap.ker (levelTransition M n) =
      (A.ideal ^ (n + 1) • ⊤ : Submodule A.carrier (levelSections M (n + 1))) := by
  let X := (moduleSpecΓFunctor (R := quotRing A (n + 1))).obj (levelMod M (n + 1))
  let Xr := (ModuleCat.restrictScalars (quotMk A (n + 1)).hom).obj X
  let u : Xr ⟶ _ :=
    (ModuleCat.restrictScalars (quotMk A (n + 1)).hom).map
      ((ModuleCat.extendRestrictScalarsAdj (quotFactor A n).hom).unit.app X : X ⟶ _)
  have hfac_apply (x : levelSections M (n + 1)) :
      levelTransition M n x = (levelTransitionTailIso M n).hom.hom (u.hom x) :=
    congrArg (fun f ↦ f x)
      ((congrArg ModuleCat.Hom.hom (levelTransitionHom_eq_comp_unit M n)).trans
        (ModuleCat.hom_comp u (levelTransitionTailIso M n).hom))
  have hker := ker_extendRestrictScalarsAdj_unit (quotFactor_surjective A n) X
  have hfk : RingHom.ker (quotFactor A n).hom =
      (A.ideal ^ (n + 1)).map (Ideal.Quotient.mk (A.ideal ^ (n + 2))) :=
    Ideal.Quotient.factor_ker (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))
  ext x
  let x0 : Xr := x
  let x' : X := x
  have hzero : levelTransition M n x = 0 ↔ u.hom x0 = 0 := by
    rw [hfac_apply x]
    exact map_eq_zero_iff (levelTransitionTailIso M n).hom.hom
      (ConcreteCategory.bijective_of_isIso (levelTransitionTailIso M n).hom).1
  have hmem : u.hom x0 = 0 ↔
      x' ∈ ((A.ideal ^ (n + 1)).map (Ideal.Quotient.mk (A.ideal ^ (n + 2))) •
        (⊤ : Submodule (quotRing A (n + 1)) X)) := by
    change ((ModuleCat.extendRestrictScalarsAdj (quotFactor A n).hom).unit.app X).hom x' = 0 ↔ _
    rw [← LinearMap.mem_ker, hker, hfk]
  rw [LinearMap.mem_ker, hzero, hmem]
  exact mem_map_smul_top_restrictScalars (quotMk_surjective A (n + 1)) (A.ideal ^ (n + 1)) X x0

/-- Level-`0` global sections of a coherent formal module on `Spf A` form a finitely generated
`A.carrier`-module. -/
instance instFiniteLevelSectionsZero (M : CoherentFormalModule (Spf A)) :
    Module.Finite A.carrier (levelSections M 0) := by
  let F : (Spec (quotRing A 0)).Modules := M.obj 0
  have : F.IsFinitePresentation := M.isFinitePresentation 0
  have : Module.FinitePresentation (quotRing A 0)
      ((moduleSpecΓFunctor (R := quotRing A 0)).obj F) :=
    Scheme.Modules.finitePresentation_moduleSpecΓ F
  exact ((Ideal.Quotient.mk (A.ideal ^ 1)).finite_restrictScalars_iff
    Ideal.Quotient.mk_surjective _).mpr inferInstance

/-- The `A`-module of formal global sections of a coherent formal module `M` on `Spf A`, defined
as the projective limit of `(levelSections M n, levelTransition M n)`. -/
@[expose] noncomputable def formalSections (M : CoherentFormalModule (Spf A)) :
    Submodule A.carrier (∀ n : ℕ, levelSections M n) :=
  IsAdicComplete.adicProjectiveLimit (levelTransition M)

/-- Explicit unfolding of `formalSections`. -/
theorem formalSections_def (M : CoherentFormalModule (Spf A)) :
    formalSections M = IsAdicComplete.adicProjectiveLimit (levelTransition M) := rfl

@[simp, grind =]
theorem mem_formalSections_iff (M : CoherentFormalModule (Spf A))
    (x : ∀ n : ℕ, levelSections M n) :
    x ∈ formalSections M ↔ ∀ n : ℕ, levelTransition M n (x (n + 1)) = x n := by
  rw [formalSections_def]
  exact IsAdicComplete.mem_adicProjectiveLimit_iff (levelTransition M) x

/-- For any adic ring `A` and coherent formal module `M` on `Spf A`, `formalSections M` is a
finitely generated `A.carrier`-module (without requiring `A.carrier` to be Noetherian). -/
instance instFiniteFormalSections (M : CoherentFormalModule (Spf A)) :
    Module.Finite A.carrier (formalSections M) :=
  IsAdicComplete.finite_adicProjectiveLimit (I := A.ideal)
    (pow_smul_top_levelSections M) (levelTransition_surjective M) (ker_levelTransition M)

/-- The levelwise transition maps `levelTransition` are natural with respect to morphisms of
coherent formal modules on `Spf A`. -/
theorem levelTransition_naturality {M N : CoherentFormalModule (Spf A)} (φ : M ⟶ N)
    (n : ℕ) (x : levelSections M (n + 1)) :
    levelTransition N n (((ModuleCat.restrictScalars (Ideal.Quotient.mk (A.ideal ^ (n + 2)))).map
        ((moduleSpecΓFunctor (R := CommRingCat.of (A.carrier ⧸ A.ideal ^ (n + 2)))).map
          (φ.app (n + 1)))) x) =
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (A.ideal ^ (n + 1)))).map
        ((moduleSpecΓFunctor (R := CommRingCat.of (A.carrier ⧸ A.ideal ^ (n + 1)))).map
          (φ.app n))) (levelTransition M n x) := by
  have hL := levelTransition_apply N n
    (((ModuleCat.restrictScalars (Ideal.Quotient.mk (A.ideal ^ (n + 2)))).map
      ((moduleSpecΓFunctor (R := CommRingCat.of (A.carrier ⧸ A.ideal ^ (n + 2)))).map
        (φ.app (n + 1)))) x)
  have hR := congrArg (fun y ↦
    ((ModuleCat.restrictScalars (Ideal.Quotient.mk (A.ideal ^ (n + 1)))).map
      ((moduleSpecΓFunctor (R := CommRingCat.of (A.carrier ⧸ A.ideal ^ (n + 1)))).map
        (φ.app n))) y) (levelTransition_apply M n x)
  have h1 := ((Spf A).ι n).pullbackSections_naturality _ ⊤ (φ.app (n + 1)) x
  have h2 := congr($(φ.naturality n).app ⊤
    (((Spf A).ι n).pullbackSections (M.obj (n + 1)) ⊤ x))
  exact hL.trans ((congrArg ((N.transitionIso n).hom.app ⊤) h1.symm).trans (h2.trans hR.symm))

/-- The `A`-linear map `formalSections M →ₗ[A.carrier] formalSections N` induced levelwise by a
morphism `φ : M ⟶ N` of coherent formal modules on `Spf A`. -/
noncomputable def formalSectionsMap {M N : CoherentFormalModule (Spf A)} (φ : M ⟶ N) :
    formalSections M →ₗ[A.carrier] formalSections N :=
  IsAdicComplete.adicProjectiveLimitMap
    (fun n ↦ ((ModuleCat.restrictScalars (Ideal.Quotient.mk (A.ideal ^ (n + 1)))).map
      ((moduleSpecΓFunctor (R := CommRingCat.of (A.carrier ⧸ A.ideal ^ (n + 1)))).map
        (φ.app n))).hom)
    (levelTransition_naturality φ)

/-- Explicit unfolding of `formalSectionsMap`. -/
theorem formalSectionsMap_def {M N : CoherentFormalModule (Spf A)} (φ : M ⟶ N) :
    formalSectionsMap φ = IsAdicComplete.adicProjectiveLimitMap
      (fun n ↦ ((ModuleCat.restrictScalars (Ideal.Quotient.mk (A.ideal ^ (n + 1)))).map
        ((moduleSpecΓFunctor (R := CommRingCat.of (A.carrier ⧸ A.ideal ^ (n + 1)))).map
          (φ.app n))).hom)
      (levelTransition_naturality φ) := by unfold formalSectionsMap; rfl

@[simp, grind =]
theorem formalSectionsMap_apply_val {M N : CoherentFormalModule (Spf A)} (φ : M ⟶ N)
    (x : formalSections M) (n : ℕ) :
    (formalSectionsMap φ x).1 n = (φ.app n).app ⊤ (x.1 n) :=
  IsAdicComplete.adicProjectiveLimitMap_apply_val
    (fun k ↦ ((ModuleCat.restrictScalars (Ideal.Quotient.mk (A.ideal ^ (k + 1)))).map
      ((moduleSpecΓFunctor (R := quotRing A k)).map (φ.app k))).hom)
    (levelTransition_naturality φ) x n

/-- The formal global-sections functor `CoherentFormalModule (Spf A) ⥤ FGModuleCat A.carrier` for
any adic ring `A` (without requiring `A.carrier` to be Noetherian). -/
@[expose] noncomputable def formalSectionsFunctor (A : AdicRing.{u}) :
    CoherentFormalModule (Spf A) ⥤ FGModuleCat.{u} A.carrier where
  obj M := FGModuleCat.of A.carrier (formalSections M)
  map φ := FGModuleCat.ofHom (formalSectionsMap φ)
  map_id M := by
    refine FGModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_))
    let x' : formalSections M := x
    change (formalSectionsMap (𝟙 M) x').1 n = x'.1 n
    exact (formalSectionsMap_apply_val (𝟙 M) x' n).trans rfl
  map_comp φ ψ := by
    refine FGModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_))
    let x' : formalSections _ := x
    change (formalSectionsMap (φ ≫ ψ) x').1 n =
      (formalSectionsMap ψ (formalSectionsMap φ x')).1 n
    rw [formalSectionsMap_apply_val, formalSectionsMap_apply_val, formalSectionsMap_apply_val]
    rfl

@[simp, grind =]
theorem formalSectionsFunctor_obj (A : AdicRing.{u}) (M : CoherentFormalModule (Spf A)) :
    (formalSectionsFunctor A).obj M = FGModuleCat.of A.carrier (formalSections M) := rfl

@[simp, grind =]
theorem formalSectionsFunctor_map (A : AdicRing.{u}) {M N : CoherentFormalModule (Spf A)}
    (φ : M ⟶ N) :
    (formalSectionsFunctor A).map φ = FGModuleCat.ofHom (formalSectionsMap φ) := rfl

/-- Explicit structural unfolding of `formalSectionsFunctor`. -/
theorem formalSectionsFunctor_def (A : AdicRing.{u}) :
    formalSectionsFunctor A =
      { obj := fun M ↦ FGModuleCat.of A.carrier (formalSections M)
        map := fun φ ↦ FGModuleCat.ofHom (formalSectionsMap φ)
        map_id := fun M ↦ by
          simpa only [formalSectionsFunctor_obj, formalSectionsFunctor_map] using
            (formalSectionsFunctor A).map_id M
        map_comp := fun φ ψ ↦ by
          simpa only [formalSectionsFunctor_obj, formalSectionsFunctor_map] using
            (formalSectionsFunctor A).map_comp φ ψ } := rfl

/-- The formal global-sections functor `formalSectionsFunctor A` is additive. -/
instance instAdditiveFormalSectionsFunctor (A : AdicRing.{u}) :
    (formalSectionsFunctor A).Additive where
  map_add {M N f g} := by
    refine FGModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_))
    let x' : formalSections M := x
    change (formalSectionsMap (f + g) x').1 n =
      (formalSectionsMap f x' + formalSectionsMap g x').1 n
    rw [Submodule.coe_add, Pi.add_apply, formalSectionsMap_apply_val, formalSectionsMap_apply_val,
      formalSectionsMap_apply_val, add_app]
    rfl

end FormalSections

section LevelProjExtend

variable (A : AdicRing.{u})

private noncomputable def levelProjExtendHom (M : CoherentFormalModule (Spf A)) (n : ℕ) :
    (ModuleCat.extendScalars (quotMk A n).hom).obj (ModuleCat.of A.carrier (formalSections M)) ⟶
      (moduleSpecΓFunctor (R := quotRing A n)).obj (levelMod M n) :=
  let Y := (moduleSpecΓFunctor (R := quotRing A n)).obj (levelMod M n)
  ((ModuleCat.extendRestrictScalarsAdj (quotMk A n).hom).homEquiv
    (ModuleCat.of A.carrier (formalSections M)) Y).symm
    (ModuleCat.ofHom (X := ModuleCat.of A.carrier (formalSections M))
      (Y := (ModuleCat.restrictScalars (quotMk A n).hom).obj Y)
      ((LinearMap.proj (R := A.carrier) n).comp (formalSections M).subtype))

private lemma levelProjExtendHom_unit_apply (M : CoherentFormalModule (Spf A)) (n : ℕ)
    (x : formalSections M) :
    (levelProjExtendHom A M n)
      (((ModuleCat.extendRestrictScalarsAdj (quotMk A n).hom).unit.app
        (ModuleCat.of A.carrier (formalSections M))) x) = x.1 n := by
  let G := ModuleCat.of A.carrier (formalSections M)
  let Y := (moduleSpecΓFunctor (R := quotRing A n)).obj (levelMod M n)
  have hadj := ((ModuleCat.extendRestrictScalarsAdj (quotMk A n).hom).homEquiv_unit G Y
    (levelProjExtendHom A M n)).symm
  have happ : ((ModuleCat.extendRestrictScalarsAdj (quotMk A n).hom).homEquiv G Y)
      (levelProjExtendHom A M n) =
      ModuleCat.ofHom (X := G) (Y := (ModuleCat.restrictScalars (quotMk A n).hom).obj Y)
        ((LinearMap.proj (R := A.carrier) n).comp (formalSections M).subtype) :=
    Equiv.apply_symm_apply _ _
  exact congr($(hadj.trans happ) x)

private lemma isIso_levelProjExtendHom (M : CoherentFormalModule (Spf A)) (n : ℕ) :
    IsIso (levelProjExtendHom A M n) := by
  let hq : (formalSections M ⧸ (A.ideal ^ (n + 1) •
      (⊤ : Submodule A.carrier (formalSections M)))) ≃ₗ[A.carrier] levelSections M n :=
    IsAdicComplete.adicProjectiveLimitQuotEquiv (I := A.ideal) A.fg
      (pow_smul_top_levelSections M) (levelTransition_surjective M) (ker_levelTransition M) n
  let he := extendScalarsQuotEquiv (quotMk_surjective A n)
    (ModuleCat.of A.carrier (formalSections M))
  have hker_eq : RingHom.ker (quotMk A n).hom = A.ideal ^ (n + 1) := Ideal.mk_ker
  let eqQuot : (formalSections M ⧸ (RingHom.ker (quotMk A n).hom •
      (⊤ : Submodule A.carrier (formalSections M)))) ≃ₗ[A.carrier]
      (formalSections M ⧸
        (A.ideal ^ (n + 1) • (⊤ : Submodule A.carrier (formalSections M)))) :=
    Submodule.quotEquivOfEq _ _ (by rw [hker_eq])
  have hcomp : ((ModuleCat.restrictScalars (quotMk A n).hom).map
      (levelProjExtendHom A M n)).hom = (hq.toLinearMap.comp eqQuot.toLinearMap).comp
        he.toLinearMap := by
    have hsurj := surjective_extendRestrictScalarsAdj_unit (quotMk_surjective A n)
      (ModuleCat.of A.carrier (formalSections M))
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hsurj y
    have hL : ((ModuleCat.restrictScalars (quotMk A n).hom).map (levelProjExtendHom A M n))
        (((ModuleCat.extendRestrictScalarsAdj (quotMk A n).hom).unit.app
          (ModuleCat.of A.carrier (formalSections M))) x) = x.1 n :=
      levelProjExtendHom_unit_apply A M n x
    have hR : (hq.toLinearMap.comp eqQuot.toLinearMap)
        (he (((ModuleCat.extendRestrictScalarsAdj (quotMk A n).hom).unit.app
          (ModuleCat.of A.carrier (formalSections M))) x)) = x.1 n := by
      have hu := extendScalarsQuotEquiv_unit (quotMk_surjective A n)
        (ModuleCat.of A.carrier (formalSections M)) x
      change hq (eqQuot (he (((ModuleCat.extendRestrictScalarsAdj (quotMk A n).hom).unit.app
        (ModuleCat.of A.carrier (formalSections M))) x))) = x.1 n
      rw [show he _ = Submodule.Quotient.mk x from hu]
      exact IsAdicComplete.adicProjectiveLimitQuotEquiv_mk (I := A.ideal) A.fg
        (pow_smul_top_levelSections M) (levelTransition_surjective M) (ker_levelTransition M) n x
    exact hL.trans hR.symm
  have hbij : Function.Bijective (levelProjExtendHom A M n) := by
    change Function.Bijective ((ModuleCat.restrictScalars (quotMk A n).hom).map
      (levelProjExtendHom A M n)).hom
    rw [hcomp]
    exact (hq.bijective.comp eqQuot.bijective).comp he.bijective
  exact (ConcreteCategory.isIso_iff_bijective _).mpr hbij

end LevelProjExtend

/-! ### Part 3: Grothendieck's affine equivalence -/

section AffineEquivalence

variable (A : AdicRing.{u}) [IsNoetherianRing A.carrier]

private lemma formalization_transitionIso_hom (N : FGModuleCat.{u} A.carrier) (n : ℕ) :
    (((formalizationFunctor A).obj N).transitionIso n).hom =
      (pbComp ((Spf A).ι n) (toSpecApp A (n + 1))).hom.app
          (tilde (R := CommRingCat.of A.carrier) N.obj) ≫
        (pbCongr (((Spf.toSpec A).naturality n).trans (Category.comp_id _))).hom.app
          (tilde (R := CommRingCat.of A.carrier) N.obj) := by
  let E : (Spec (CommRingCat.of A.carrier)).Modules := tilde (R := CommRingCat.of A.carrier) N.obj
  let g₁ := toSpecApp A (n + 1); let g₀ := toSpecApp A n; let ιn := (Spf A).ι n
  have h1 : ιn ≫ g₁ = g₀ ≫ 𝟙 (Spec (CommRingCat.of A.carrier)) :=
    (Spf.toSpec A).naturality n
  have h2 : ιn ≫ g₁ = g₀ := h1.trans (Category.comp_id _)
  change (pbComp ιn g₁).hom.app E ≫ (pbCongr h1).hom.app E ≫
      (pbComp g₀ (𝟙 _)).inv.app E ≫ g₀^*.map ((pbId _).hom.app E) =
    (pbComp ιn g₁).hom.app E ≫ (pbCongr h2).hom.app E
  rw [AlgebraicGeometry.Scheme.formalCompletion.pullbackCongr_right_id ιn g₁ g₀ h1 h2 E]

private noncomputable def unitLevelTailIso (N : FGModuleCat.{u} A.carrier) (n : ℕ) :
    (ModuleCat.restrictScalars (quotMk A n).hom).obj
        ((ModuleCat.extendScalars (quotMk A n).hom).obj N.obj) ≅
      levelSections ((formalizationFunctor A).obj N) n :=
  let N' : ModuleCat.{u} (CommRingCat.of A.carrier) := N.obj
  let E : (Spec (CommRingCat.of A.carrier)).Modules := tilde N'
  (ModuleCat.restrictScalars (quotMk A n).hom).mapIso
    ((tilde.toTildeΓNatIso (R := quotRing A n)).app
        ((ModuleCat.extendScalars (quotMk A n).hom).obj N') ≪≫
      ((moduleSpecΓFunctor (R := quotRing A n)).mapIso
        ((tildeFunctorCompPullbackIso (quotMk A n)).app N')).symm ≪≫
      (moduleSpecΓFunctor (R := quotRing A n)).mapIso
        ((pbCongr (Spf.toSpec_app A n).symm).app E))

private noncomputable def unitLevelHom (N : FGModuleCat.{u} A.carrier) (n : ℕ) :
    N.obj ⟶ levelSections ((formalizationFunctor A).obj N) n :=
  ((ModuleCat.extendRestrictScalarsAdj (quotMk A n).hom).unit.app N.obj : N.obj ⟶ _) ≫
    (unitLevelTailIso A N n).hom

private lemma unitLevelHom_apply (N : FGModuleCat.{u} A.carrier) (n : ℕ) (x : N) :
    unitLevelHom A N n x =
      (toSpecApp A n).pullbackSections (tilde (R := CommRingCat.of A.carrier) N.obj) ⊤
        (tilde.toOpen (R := CommRingCat.of A.carrier)
          (N.obj : ModuleCat.{u} (CommRingCat.of A.carrier)) ⊤ x) := by
  let N' : ModuleCat.{u} (CommRingCat.of A.carrier) := N.obj
  let E : (Spec (CommRingCat.of A.carrier)).Modules := tilde N'
  let s : Γ(E, ⊤) := tilde.toOpen N' ⊤ x
  let u := ((ModuleCat.extendRestrictScalarsAdj (quotMk A n).hom).unit.app N' : N' ⟶ _)
  let y := u x
  let g1 := (tilde.toTildeΓNatIso (R := quotRing A n)).hom.app
    ((ModuleCat.extendScalars (quotMk A n).hom).obj N')
  let g2 := (moduleSpecΓFunctor (R := quotRing A n)).map
    ((tildeFunctorCompPullbackIso (quotMk A n)).inv.app N')
  let g3 := (moduleSpecΓFunctor (R := quotRing A n)).map
    ((pbCongr (Spf.toSpec_app A n).symm).hom.app E)
  have htail : (unitLevelTailIso A N n).hom =
      (ModuleCat.restrictScalars (quotMk A n).hom).map (g1 ≫ g2 ≫ g3) := by
    dsimp only [unitLevelTailIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Functor.mapIso_inv, Iso.app_hom, Iso.app_inv]; rfl
  have h1 : unitLevelHom A N n x = g3 (g2 (g1 y)) :=
    (ModuleCat.comp_apply u (unitLevelTailIso A N n).hom x).trans <|
      (congrArg (fun f ↦ f y) htail).trans <|
        (ModuleCat.restrictScalars.map_apply _ (g1 ≫ g2 ≫ g3) y).trans <|
          (ModuleCat.comp_apply g1 (g2 ≫ g3) y).trans (ModuleCat.comp_apply g2 g3 (g1 y))
  have hinv : g2 (g1 y) = (Spec.map (quotMk A n)).pullbackSections E ⊤ s :=
    tildeFunctorCompPullbackIso_inv_app_toOpen_unit (quotMk A n) N' x
  exact h1.trans ((congrArg (((pbCongr (Spf.toSpec_app A n).symm).hom.app E).app ⊤) hinv).trans
    (pullbackSections_congr_top (Spf.toSpec_app A n).symm E s))

private lemma unitLevelHom_compat (N : FGModuleCat.{u} A.carrier) (n : ℕ) (x : N) :
    levelTransition ((formalizationFunctor A).obj N) n (unitLevelHom A N (n + 1) x) =
      unitLevelHom A N n x := by
  let N' : ModuleCat.{u} (CommRingCat.of A.carrier) := N.obj
  let E : (Spec (CommRingCat.of A.carrier)).Modules := tilde N'
  let s : Γ(E, ⊤) := tilde.toOpen N' ⊤ x
  have hnat : (Spf A).ι n ≫ toSpecApp A (n + 1) = toSpecApp A n :=
    ((Spf.toSpec A).naturality n).trans (Category.comp_id _)
  let e1 := (pbComp ((Spf A).ι n) (toSpecApp A (n + 1))).app E
  let e2 := (pbCongr hnat).app E
  let τ : ((Spf A).ι n)^*.obj ((toSpecApp A (n + 1))^*.obj E) ⟶ (toSpecApp A n)^*.obj E :=
    e1.hom ≫ e2.hom
  let F := (formalizationFunctor A).obj N
  have hL : levelTransition F n (unitLevelHom A N (n + 1) x) =
      τ.app ⊤ (((Spf A).ι n).pullbackSections ((toSpecApp A (n + 1))^*.obj E) ⊤
        ((toSpecApp A (n + 1)).pullbackSections E ⊤ s)) := by
    have h1 := levelTransition_apply F n (unitLevelHom A N (n + 1) x)
    have h2 : (F.transitionIso n).hom.app ⊤
          (((Spf A).ι n).pullbackSections (F.obj (n + 1)) ⊤ (unitLevelHom A N (n + 1) x)) =
        τ.app ⊤ (((Spf A).ι n).pullbackSections ((toSpecApp A (n + 1))^*.obj E) ⊤
          (unitLevelHom A N (n + 1) x)) :=
      congrArg (fun f : ((Spf A).ι n)^*.obj (F.obj (n + 1)) ⟶ F.obj n ↦
        f.app ⊤ (((Spf A).ι n).pullbackSections (F.obj (n + 1)) ⊤
          (unitLevelHom A N (n + 1) x)))
        (formalization_transitionIso_hom A N n)
    have h3 : τ.app ⊤ (((Spf A).ι n).pullbackSections ((toSpecApp A (n + 1))^*.obj E) ⊤
          (unitLevelHom A N (n + 1) x)) =
        τ.app ⊤ (((Spf A).ι n).pullbackSections ((toSpecApp A (n + 1))^*.obj E) ⊤
          ((toSpecApp A (n + 1)).pullbackSections E ⊤ s)) :=
      congrArg (fun z ↦
        τ.app ⊤ (((Spf A).ι n).pullbackSections ((toSpecApp A (n + 1))^*.obj E) ⊤ z))
        (unitLevelHom_apply A N (n + 1) x)
    exact h1.trans (h2.trans h3)
  have hcomp := Scheme.Hom.pullbackSections_comp_of_eq (toSpecApp A (n + 1)) E
    ((Spf A).ι n) hnat s
  have hmid :
      τ.app ⊤ (e1.inv.app ⊤ (e2.inv.app ⊤ ((toSpecApp A n).pullbackSections E ⊤ s))) =
        (toSpecApp A n).pullbackSections E ⊤ s :=
    (congrArg (e2.hom.app ⊤) (iso_hom_inv_app_top e1 _)).trans (iso_hom_inv_app_top e2 _)
  exact hL.trans ((congrArg (τ.app ⊤) hcomp.symm).trans
    (hmid.trans (unitLevelHom_apply A N n x).symm))

private lemma unitLevelHom_surjective (N : FGModuleCat.{u} A.carrier) (n : ℕ) :
    Function.Surjective (unitLevelHom A N n).hom := by
  have hfac : (unitLevelHom A N n).hom = (unitLevelTailIso A N n).hom.hom.comp
      ((ModuleCat.extendRestrictScalarsAdj (quotMk A n).hom).unit.app N.obj).hom :=
    ModuleCat.hom_comp _ (unitLevelTailIso A N n).hom
  rw [hfac, LinearMap.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso (unitLevelTailIso A N n).hom).2.comp
    (surjective_extendRestrictScalarsAdj_unit (quotMk_surjective A n) N.obj)

private lemma ker_unitLevelHom (N : FGModuleCat.{u} A.carrier) (n : ℕ) :
    LinearMap.ker (unitLevelHom A N n).hom =
      (A.ideal ^ (n + 1) • ⊤ : Submodule A.carrier N) := by
  have hfac : (unitLevelHom A N n).hom = (unitLevelTailIso A N n).hom.hom.comp
      ((ModuleCat.extendRestrictScalarsAdj (quotMk A n).hom).unit.app N.obj).hom :=
    ModuleCat.hom_comp _ (unitLevelTailIso A N n).hom
  ext x
  rw [hfac, LinearMap.mem_ker, LinearMap.comp_apply,
    map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (unitLevelTailIso A N n).hom).1,
    ← LinearMap.mem_ker, ker_extendRestrictScalarsAdj_unit (quotMk_surjective A n) N.obj]
  have hker : RingHom.ker (quotMk A n).hom = A.ideal ^ (n + 1) := Ideal.mk_ker
  rw [hker]

private noncomputable def unitComponentEquiv (N : FGModuleCat.{u} A.carrier) :
    N ≃ₗ[A.carrier] formalSections ((formalizationFunctor A).obj N) :=
  have : IsAdicComplete A.ideal N := IsAdicComplete.of_finite A.ideal N
  IsAdicComplete.equivAdicProjectiveLimitOfComplete (I := A.ideal)
    (fun n ↦ (unitLevelHom A N n).hom) (unitLevelHom_compat A N)
    (unitLevelHom_surjective A N) (ker_unitLevelHom A N)

private lemma unitComponentEquiv_apply_val (N : FGModuleCat.{u} A.carrier) (x : N) (n : ℕ) :
    (unitComponentEquiv A N x).1 n = unitLevelHom A N n x := by
  have : IsAdicComplete A.ideal N := IsAdicComplete.of_finite A.ideal N
  unfold unitComponentEquiv
  exact IsAdicComplete.equivAdicProjectiveLimitOfComplete_apply_val (I := A.ideal)
    (fun k ↦ (unitLevelHom A N k).hom) (unitLevelHom_compat A N)
    (unitLevelHom_surjective A N) (ker_unitLevelHom A N) x n

/-- Unit natural isomorphism `𝟭 (FGModuleCat A.carrier) ≅ formalizationFunctor A ⋙
formalSectionsFunctor A` for a Noetherian adic ring `A`. -/
noncomputable def affineEquivalenceUnitIso :
    𝟭 (FGModuleCat.{u} A.carrier) ≅ formalizationFunctor A ⋙ formalSectionsFunctor A :=
  NatIso.ofComponents (fun N ↦ (unitComponentEquiv A N).toFGModuleCatIso) fun {M N} φ ↦ by
    refine FGModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_))
    let x' : M.obj := x
    let M' : ModuleCat.{u} (CommRingCat.of A.carrier) := M.obj
    let s : Γ(tilde M', ⊤) := tilde.toOpen M' ⊤ x'
    change (unitComponentEquiv A N (φ.hom x')).1 n =
      (formalSectionsMap ((formalizationFunctor A).map φ) (unitComponentEquiv A M x')).1 n
    have hL := (unitComponentEquiv_apply_val A N (φ.hom x') n).trans
      (unitLevelHom_apply A N n (φ.hom x'))
    have hR1 := (formalSectionsMap_apply_val ((formalizationFunctor A).map φ)
      (unitComponentEquiv A M x') n).trans
      (congrArg (((toSpecApp A n)^*.map (tilde.map (R := CommRingCat.of A.carrier) φ.hom)).app ⊤)
        ((unitComponentEquiv_apply_val A M x' n).trans (unitLevelHom_apply A M n x')))
    have hR2 := ((toSpecApp A n).pullbackSections_naturality _ ⊤
      (tilde.map (R := CommRingCat.of A.carrier) φ.hom) s).trans
      (congrArg ((toSpecApp A n).pullbackSections _ ⊤)
        (tilde_map_val_app_toOpen (R := CommRingCat.of A.carrier) φ.hom ⊤ x'))
    exact hL.trans (hR1.trans hR2).symm

/-- Explicit formula for the component of `affineEquivalenceUnitIso` at a finite `A`-module `N`. -/
theorem affineEquivalenceUnitIso_def (N : FGModuleCat.{u} A.carrier) (x : N) (n : ℕ) :
    (((affineEquivalenceUnitIso A).hom.app N).hom x).1 n =
      ((Spf.toSpec A).app n).pullbackSections (tilde (R := CommRingCat.of A.carrier) N.obj) ⊤
        (tilde.toOpen (R := CommRingCat.of A.carrier)
          (N.obj : ModuleCat.{u} (CommRingCat.of A.carrier)) ⊤ x) :=
  (unitComponentEquiv_apply_val A N x n).trans (unitLevelHom_apply A N n x)

private noncomputable def counitLevelIso (M : CoherentFormalModule (Spf A)) (n : ℕ) :
    ((formalizationFunctor A).obj ((formalSectionsFunctor A).obj M)).obj n ≅ M.obj n :=
  have := isIso_levelProjExtendHom A M n
  have := isQuasicoherent_levelMod M n
  (pbCongr (Spf.toSpec_app A n)).app (tilde (ModuleCat.of A.carrier (formalSections M))) ≪≫
    (tildeFunctorCompPullbackIso (quotMk A n)).app
      (ModuleCat.of A.carrier (formalSections M)) ≪≫
    (tilde.functor (quotRing A n)).mapIso (asIso (levelProjExtendHom A M n)) ≪≫
    @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ (R := quotRing A n) (levelMod M n))
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (levelMod M n))

private lemma counitLevelIso_hom_app_pullbackSections (M : CoherentFormalModule (Spf A)) (n : ℕ)
    (x : formalSections M) :
    (counitLevelIso A M n).hom.app ⊤
      ((toSpecApp A n).pullbackSections
        (tilde (R := CommRingCat.of A.carrier)
          (ModuleCat.of (CommRingCat.of A.carrier) (formalSections M))) ⊤
        (tilde.toOpen (R := CommRingCat.of A.carrier)
          (ModuleCat.of (CommRingCat.of A.carrier) (formalSections M)) ⊤ x)) = x.1 n := by
  let G : ModuleCat.{u} (CommRingCat.of A.carrier) :=
    ModuleCat.of (CommRingCat.of A.carrier) (formalSections M)
  let s : Γ(tilde G, ⊤) := tilde.toOpen G ⊤ x
  let t := (1 : quotRing A n) ⊗ₜ[CommRingCat.of A.carrier, (quotMk A n).hom] x
  have h1' := pullbackSections_congr_top (Spf.toSpec_app A n) (tilde G) s
  have h2 := tildeFunctorCompPullbackIso_hom_app_unit_toOpen (quotMk A n) G x
  have hpb : ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (quotMk A n))).unit.app
      (tilde G)).val.app (.op ⊤) (tilde.toOpen G ⊤ x) =
      (Spec.map (quotMk A n)).pullbackSections (tilde G) ⊤ s :=
    (Scheme.Hom.pullbackSections_apply (Spec.map (quotMk A n)) (tilde G) ⊤ s).symm
  rw [hpb] at h2
  have h3 := tilde_map_val_app_toOpen (levelProjExtendHom A M n) ⊤ t
  have h4 := Scheme.Modules.fromTildeΓ_val_app_toOpen_top (levelMod M n)
    ((levelProjExtendHom A M n) t)
  have h5 : (levelProjExtendHom A M n) t = x.1 n := levelProjExtendHom_unit_apply A M n x
  let f1 := ((pbCongr (Spf.toSpec_app A n)).hom.app (tilde G)).app ⊤
  let f2 := ((tildeFunctorCompPullbackIso (quotMk A n)).hom.app G).val.app (.op ⊤)
  let f3 := ((tilde.functor (quotRing A n)).map (levelProjExtendHom A M n)).val.app (.op ⊤)
  let f4 := (Scheme.Modules.fromTildeΓ (R := quotRing A n) (levelMod M n)).val.app (.op ⊤)
  change f4 (f3 (f2 (f1 ((toSpecApp A n).pullbackSections (tilde G) ⊤ s)))) = x.1 n
  exact (congrArg (fun z ↦ f4 (f3 (f2 z))) h1').trans <|
    (congrArg (fun z ↦ f4 (f3 z)) h2).trans <|
      (congrArg f4 h3).trans (h4.trans h5)

private lemma counitLevelIso_transition (M : CoherentFormalModule (Spf A)) (n : ℕ) :
    ((Spf A).ι n)^*.map (counitLevelIso A M (n + 1)).hom ≫ (M.transitionIso n).hom =
      (((formalizationFunctor A).obj ((formalSectionsFunctor A).obj M)).transitionIso n).hom ≫
        (counitLevelIso A M n).hom := by
  let G : ModuleCat.{u} (CommRingCat.of A.carrier) :=
    ModuleCat.of (CommRingCat.of A.carrier) (formalSections M)
  have hnat : (Spf A).ι n ≫ toSpecApp A (n + 1) = toSpecApp A n :=
    ((Spf.toSpec A).naturality n).trans (Category.comp_id _)
  let c0 : (toSpecApp A n)^*.obj (tilde G) ⟶ M.obj n := (counitLevelIso A M n).hom
  let c1 : (toSpecApp A (n + 1))^*.obj (tilde G) ⟶ M.obj (n + 1) :=
    (counitLevelIso A M (n + 1)).hom
  have hgoal : ((Spf A).ι n)^*.map c1 ≫ (M.transitionIso n).hom =
      ((pbComp ((Spf A).ι n) (toSpecApp A (n + 1))).hom.app (tilde G) ≫
        (pbCongr hnat).hom.app (tilde G)) ≫ c0 := by
    let e : (toSpecApp A n)^*.obj (tilde G) ≅
        ((Spf A).ι n)^*.obj ((toSpecApp A (n + 1))^*.obj (tilde G)) :=
      ((pbCongr hnat).app (tilde G)).symm ≪≫
        ((pbComp ((Spf A).ι n) (toSpecApp A (n + 1))).app (tilde G)).symm
    refine (cancel_epi e.hom).mp ?_
    have heRHS : e.hom ≫ ((pbComp ((Spf A).ι n) (toSpecApp A (n + 1))).hom.app (tilde G) ≫
        (pbCongr hnat).hom.app (tilde G)) ≫ c0 = c0 := by
      dsimp only [e]
      rw [Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Iso.app_inv, Iso.app_inv, Category.assoc,
        Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc]
    rw [heRHS]
    refine pullback_tilde_hom_ext (g := toSpecApp A n) (N := G) (quotMk_surjective A n)
      (Spf.toSpec_app A n) fun x ↦ ?_
    let s : Γ(tilde G, ⊤) := tilde.toOpen G ⊤ x
    let s1 : Γ((toSpecApp A (n + 1))^*.obj (tilde G), ⊤) :=
      (toSpecApp A (n + 1)).pullbackSections (tilde G) ⊤ s
    have hcomp := Scheme.Hom.pullbackSections_comp_of_eq (toSpecApp A (n + 1)) (tilde G)
      ((Spf A).ι n) hnat s
    have hL : (e.hom ≫ ((Spf A).ι n)^*.map c1 ≫ (M.transitionIso n).hom).app ⊤
        ((toSpecApp A n).pullbackSections (tilde G) ⊤ s) = levelTransition M n (x.1 (n + 1)) := by
      change (M.transitionIso n).hom.app ⊤
        ((((Spf A).ι n)^*.map c1).app ⊤
          (((pbComp ((Spf A).ι n) (toSpecApp A (n + 1))).inv.app (tilde G)).app ⊤
            (((pbCongr hnat).inv.app (tilde G)).app ⊤
              ((toSpecApp A n).pullbackSections (tilde G) ⊤ s)))) = _
      have hstep1 := congrArg ((((Spf A).ι n)^*.map c1).app ⊤) hcomp
      have hstep2 := ((Spf A).ι n).pullbackSections_naturality _ ⊤ c1 s1
      have hstep3 := congrArg (((Spf A).ι n).pullbackSections (M.obj (n + 1)) ⊤)
        (counitLevelIso_hom_app_pullbackSections A M (n + 1) x)
      exact (congrArg ((M.transitionIso n).hom.app ⊤)
        (hstep1.trans (hstep2.trans hstep3))).trans
        (levelTransition_apply M n (x.1 (n + 1))).symm
    exact hL.trans (((mem_formalSections_iff M x.1).mp x.2 n).trans
      (counitLevelIso_hom_app_pullbackSections A M n x).symm)
  exact hgoal.trans (congrArg (· ≫ (counitLevelIso A M n).hom)
    (formalization_transitionIso_hom A ((formalSectionsFunctor A).obj M) n).symm)

private lemma counitLevelIso_naturality {M N : CoherentFormalModule (Spf A)}
    (φ : M ⟶ N) (n : ℕ) :
    ((formalizationFunctor A).map ((formalSectionsFunctor A).map φ)).app n ≫
        (counitLevelIso A N n).hom =
      (counitLevelIso A M n).hom ≫ φ.app n := by
  let GM : ModuleCat.{u} (CommRingCat.of A.carrier) :=
    ModuleCat.of (CommRingCat.of A.carrier) (formalSections M)
  let GN : ModuleCat.{u} (CommRingCat.of A.carrier) :=
    ModuleCat.of (CommRingCat.of A.carrier) (formalSections N)
  let fG : GM ⟶ GN := ModuleCat.ofHom (formalSectionsMap φ)
  refine pullback_tilde_hom_ext (g := toSpecApp A n) (N := GM) (quotMk_surjective A n)
    (Spf.toSpec_app A n) fun x ↦ ?_
  let s : Γ(tilde GM, ⊤) := tilde.toOpen GM ⊤ x
  let cM : (toSpecApp A n)^*.obj (tilde GM) ⟶ M.obj n := (counitLevelIso A M n).hom
  let cN : (toSpecApp A n)^*.obj (tilde GN) ⟶ N.obj n := (counitLevelIso A N n).hom
  change cN.app ⊤ (((toSpecApp A n)^*.map (tilde.map fG)).app (toSpecApp A n ⁻¹ᵁ ⊤)
      ((toSpecApp A n).pullbackSections (tilde GM) ⊤ s)) =
    (φ.app n).app ⊤ (cM.app ⊤ ((toSpecApp A n).pullbackSections (tilde GM) ⊤ s))
  have hnat := (toSpecApp A n).pullbackSections_naturality _ ⊤ (tilde.map fG) s
  have hmap : (tilde.map fG).app ⊤ s = tilde.toOpen GN ⊤ (formalSectionsMap φ x) :=
    tilde_map_val_app_toOpen fG ⊤ x
  rw [hnat, hmap]
  exact (counitLevelIso_hom_app_pullbackSections A N n (formalSectionsMap φ x)).trans
    ((formalSectionsMap_apply_val φ x n).trans
      (congrArg ((φ.app n).app ⊤) (counitLevelIso_hom_app_pullbackSections A M n x).symm))

/-- Counit natural isomorphism `formalSectionsFunctor A ⋙ formalizationFunctor A ≅
𝟭 (CoherentFormalModule (Spf A))` for a Noetherian adic ring `A`. -/
noncomputable def affineEquivalenceCounitIso :
    formalSectionsFunctor A ⋙ formalizationFunctor A ≅ 𝟭 (CoherentFormalModule (Spf A)) :=
  NatIso.ofComponents (fun M ↦ isoMk (counitLevelIso A M) (counitLevelIso_transition A M))
    fun {M N} φ ↦ hom_ext fun n ↦ by
      rw [comp_app, comp_app]
      exact (congrArg _ (isoMk_hom_app _ _ n)).trans
        ((counitLevelIso_naturality A φ n).trans (congrArg (· ≫ _) (isoMk_hom_app _ _ n).symm))

/-- Explicit characterization of `affineEquivalenceCounitIso` on pulled-back global sections. -/
theorem affineEquivalenceCounitIso_def (M : CoherentFormalModule (Spf A)) (n : ℕ)
    (x : formalSections M) :
    (((affineEquivalenceCounitIso A).hom.app M).app n).app ⊤
      (((Spf.toSpec A).app n).pullbackSections
        (tilde (R := CommRingCat.of A.carrier)
          (ModuleCat.of (CommRingCat.of A.carrier) (formalSections M))) ⊤
        (tilde.toOpen (R := CommRingCat.of A.carrier)
          (ModuleCat.of (CommRingCat.of A.carrier) (formalSections M)) ⊤ x)) = x.1 n := by
  have happ : ((affineEquivalenceCounitIso A).hom.app M).app n = (counitLevelIso A M n).hom :=
    isoMk_hom_app (counitLevelIso A M) (counitLevelIso_transition A M) n
  exact (congrArg (fun f ↦ f.app ⊤ (((Spf.toSpec A).app n).pullbackSections
      (tilde (R := CommRingCat.of A.carrier)
        (ModuleCat.of (CommRingCat.of A.carrier) (formalSections M))) ⊤
      (tilde.toOpen (R := CommRingCat.of A.carrier)
        (ModuleCat.of (CommRingCat.of A.carrier) (formalSections M)) ⊤ x))) happ).trans
    (counitLevelIso_hom_app_pullbackSections A M n x)

/-- Grothendieck's affine equivalence `FGModuleCat A.carrier ≌ CoherentFormalModule (Spf A)` for
any Noetherian adic ring `A`. -/
noncomputable def affineEquivalence :
    FGModuleCat.{u} A.carrier ≌ CoherentFormalModule (Spf A) :=
  CategoryTheory.Equivalence.mk (formalizationFunctor A) (formalSectionsFunctor A)
    (affineEquivalenceUnitIso A) (affineEquivalenceCounitIso A)

/-- Explicit formula for `affineEquivalence`. -/
theorem affineEquivalence_def :
    affineEquivalence A =
      CategoryTheory.Equivalence.mk (formalizationFunctor A) (formalSectionsFunctor A)
        (affineEquivalenceUnitIso A) (affineEquivalenceCounitIso A) := by
  rw [affineEquivalence]

@[simp, grind =]
theorem affineEquivalence_functor :
    (affineEquivalence A).functor = formalizationFunctor A := by
  rw [affineEquivalence]; rfl

@[simp, grind =]
theorem affineEquivalence_inverse :
    (affineEquivalence A).inverse = formalSectionsFunctor A := by
  rw [affineEquivalence]; rfl

/-! ### Part 4: Abelianity on `Spf A` and non-vacuity witnesses -/

/-- For any Noetherian adic ring `A`, the category `CoherentFormalModule (Spf A)` is abelian. -/
noncomputable instance instAbelianSpf : Abelian (CoherentFormalModule (Spf A)) :=
  abelianOfEquivalence (affineEquivalence A).symm.functor

/-- Non-vacuity witness: over any nontrivial Noetherian adic ring `A`, the formal global sections of
the formalization of the rank-one free `A`-module `A` are nontrivial. -/
theorem nontrivial_formalSections_formalizationFunctor_self [Nontrivial A.carrier] :
    Nontrivial (formalSections ((formalizationFunctor A).obj
      (FGModuleCat.of A.carrier A.carrier))) := by
  let e : A.carrier ≃ formalSections ((formalizationFunctor A).obj
      (FGModuleCat.of A.carrier A.carrier)) :=
    (FGModuleCat.isoToLinearEquiv ((affineEquivalenceUnitIso A).app
      (FGModuleCat.of A.carrier A.carrier))).toEquiv
  exact e.symm.nontrivial

/-- Non-vacuity witness: over any nontrivial Noetherian adic ring `A`, the formalization of the
rank-one free `A`-module `A` is not a zero object in `CoherentFormalModule (Spf A)`. -/
theorem not_isZero_formalizationFunctor_self [Nontrivial A.carrier] :
    ¬ IsZero ((formalizationFunctor A).obj (FGModuleCat.of A.carrier A.carrier)) := by
  intro h
  have hzero : IsZero ((formalSectionsFunctor A).obj
      ((formalizationFunctor A).obj (FGModuleCat.of A.carrier A.carrier))) :=
    (formalSectionsFunctor A).map_isZero h
  have hsub : Subsingleton (formalSections ((formalizationFunctor A).obj
      (FGModuleCat.of A.carrier A.carrier))) := by
    refine ⟨fun x y ↦ ?_⟩
    have hid : (𝟙 ((formalSectionsFunctor A).obj
        ((formalizationFunctor A).obj (FGModuleCat.of A.carrier A.carrier)))) = 0 :=
      hzero.eq_of_src _ _
    exact (congrArg (fun f ↦ f.hom x) hid).trans (congrArg (fun f ↦ f.hom y) hid).symm
  have := nontrivial_formalSections_formalizationFunctor_self A
  exact not_subsingleton _ hsub

end AffineEquivalence

end TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule

/-! ### Part 5: Affine Noetherian formal completions -/

namespace AlgebraicGeometry.Scheme.formalCompletion

open TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule

/-- Grothendieck's affine equivalence for the formal completion of `Spec R` along `V(J)` over a
Noetherian commutative ring `R`, identifying `FGModuleCat (AdicCompletion J R)` with
`CoherentFormalModule ((Spec R).formalCompletion (ofIdealTop (J.map (ΓSpecIso R).inv.hom)))`. -/
noncomputable def formalCompletionSpecEquiv (R : Type u) [CommRing R] [IsNoetherianRing R]
    (J : Ideal R) :
    FGModuleCat.{u} (AdicCompletion J R) ≌
      CoherentFormalModule ((Spec (CommRingCat.of R)).formalCompletion
        (Scheme.IdealSheafData.ofIdealTop (J.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom))) :=
  have : IsNoetherianRing (AdicRing.completion J (IsNoetherian.noetherian J)).carrier :=
    Ideal.isNoetherianRing_adicCompletion J
  (affineEquivalence (AdicRing.completion J (IsNoetherian.noetherian J))).trans
    (equivOfIso (specIsoSpfCompletion J (IsNoetherian.noetherian J)))

/-- Explicit composition formula for `formalCompletionSpecEquiv`. -/
theorem formalCompletionSpecEquiv_def (R : Type u) [CommRing R] [IsNoetherianRing R] (J : Ideal R) :
    formalCompletionSpecEquiv R J =
      (have : IsNoetherianRing (AdicRing.completion J (IsNoetherian.noetherian J)).carrier :=
        Ideal.isNoetherianRing_adicCompletion J
      (affineEquivalence (AdicRing.completion J (IsNoetherian.noetherian J))).trans
        (equivOfIso (specIsoSpfCompletion J (IsNoetherian.noetherian J)))) := by
  rw [formalCompletionSpecEquiv]

/-- For any Noetherian commutative ring `R` and any ideal sheaf `I` on `Spec R`, the category of
coherent formal modules on `(Spec R).formalCompletion I` is abelian. -/
noncomputable instance instAbelianFormalCompletionSpec (R : Type u) [CommRing R]
    [IsNoetherianRing R] (I : (Spec (CommRingCat.of R)).IdealSheafData) :
    Abelian (CoherentFormalModule ((Spec (CommRingCat.of R)).formalCompletion I)) := by
  let J : Ideal R :=
    (Scheme.IdealSheafData.equivOfIsAffine I).map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
  have hI : Scheme.IdealSheafData.ofIdealTop
      (J.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) = I := by
    have hJ : J.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom =
        Scheme.IdealSheafData.equivOfIsAffine I := by
      dsimp only [J]
      rw [Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]
    rw [hJ]
    exact Scheme.IdealSheafData.equivOfIsAffine.left_inv I
  have : IsNoetherianRing (AdicRing.completion J (IsNoetherian.noetherian J)).carrier :=
    Ideal.isNoetherianRing_adicCompletion J
  let e := (affineEquivalence (AdicRing.completion J (IsNoetherian.noetherian J))).trans
    (equivOfIso (congr hI.symm ≪≫ specIsoSpfCompletion J (IsNoetherian.noetherian J)))
  exact abelianOfEquivalence e.symm.functor

end AlgebraicGeometry.Scheme.formalCompletion

end
