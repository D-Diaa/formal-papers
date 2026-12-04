module

public import PaperLib.AlgebraicTopology.SingularHomology.SphereDegree.Basic

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.Ulift
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients

/-!
# Algebraic Mapping Degree on Spheres: Generator Action and Coefficient Change

Building on `PaperLib.AlgebraicTopology.SingularHomology.SphereDegree.Basic`, this module
establishes naturality of the sphere orientation isomorphism under coefficient-module homomorphisms
and deduces the generator-action and coefficient-change laws for algebraic mapping degree on `S^n`:

1. **Unlifted generator actions (`R : Type w`)**: when the coefficient ring `R` lives in the same
   universe `w` as `TopCat.sphere.{w} n`, `sphereDegree R f` agrees directly with the conjugated
   action on `ModuleCat.of R R`, so `H̃_n(f; R)` sends `θ⁻¹(1)` to `sphereDegree R f • θ⁻¹(1)` and,
   in positive dimension `m + 1`, `H_{m+1}(f; R)` sends `singularHomologyTopCatSphereGenerator R m`
   to `sphereDegree R f • singularHomologyTopCatSphereGenerator R m`.
2. **Universal integral scalar action**: for any ring `R`, any `R`-module `M`, and any continuous
   self-map `f` of `S^n` (`n ≥ 0`), `H̃_n(f; M) = sphereIntDegree f • 𝟙 _`, proved by universe-lift
   and restriction-of-scalars comparison on singular homology in positive dimension and by direct
   classification of self-maps of `S^0` in dimension `0`.
3. **Coefficient-change compatibility**: `sphereDegree R f = (sphereIntDegree f : R)` for every
   ring `R`, `φ (sphereDegree R f) = sphereDegree S f` for every ring homomorphism `φ : R →+* S`,
   and over a commutative ring `R`, both `H̃_n(f; M)` and `H_{m+1}(f; M)` act by
   `sphereDegree R f • 𝟙 _`.

## Main declarations

- `TauCeti.sphereDegree_eq_reducedSingularHomologyTopCatSphereIso_apply`,
  `TauCeti.reducedSingularHomologyFunctor_map_topCatSphere_apply_generator`,
  `TauCeti.singularHomologyFunctor_map_topCatSphereGenerator`: unlifted degree formula and action
  on standard reduced and ordinary top-homology generators.
- `TauCeti.reducedSingularHomologyFunctor_map_topCatSphere_eq_zsmul`: universal `ℤ`-linear scalar
  action `H̃_n(f; M) = sphereIntDegree f • 𝟙 _` for arbitrary `R`-modules `M`.
- `TauCeti.sphereDegree_eq_intCast`, `TauCeti.map_sphereDegree`: integer-cast and
  ring-homomorphism compatibility of sphere degree.
- `TauCeti.reducedSingularHomologyFunctor_map_topCatSphere_eq_sphereDegree_smul`,
  `TauCeti.singularHomologyFunctor_map_topCatSphere_eq_sphereDegree_smul`: `R`-linear scalar
  action on reduced and positive-dimensional ordinary homology over commutative rings.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Metric DirectSum

universe w v u u'

namespace TauCeti

/-! ### Internal coefficient-change helpers -/

section CoeffHelpers

private instance {E : Type*} [AddCommGroup E] [Module ℝ E] : HasUniqueDiv E :=
  .of_isTorsionFree ℝ E

private instance restrictScalars_preservesCoproducts {R₀ : Type*} {S₀ : Type*}
    [Ring R₀] [Ring S₀] (φ : R₀ →+* S₀) (T : Type w) :
    PreservesColimitsOfShape (Discrete T) (ModuleCat.restrictScalars.{max w v} φ) := by
  classical
  suffices ∀ Z : T → ModuleCat.{max w v} S₀, PreservesColimit (Discrete.functor Z)
      (ModuleCat.restrictScalars.{max w v} φ) from
    ⟨fun {K} ↦ preservesColimit_of_iso_diagram _ Discrete.natIsoFunctor.symm⟩
  intro Z
  let F := ModuleCat.restrictScalars.{max w v} φ
  let e : (⨁ i : T, F.obj (Z i)) ≃ₗ[R₀] F.obj (ModuleCat.of S₀ (⨁ i : T, Z i)) :=
    { toFun := fun z ↦ z.mapRange (fun _ m ↦ m) (fun _ ↦ rfl)
      invFun := fun z ↦
        DFinsupp.mapRange (fun _ m ↦ m) (fun _ ↦ rfl) (z : ⨁ i : T, Z i)
      left_inv := fun z ↦ DFinsupp.ext fun _ ↦ rfl
      right_inv := fun z ↦ DFinsupp.ext fun _ ↦ rfl
      map_add' := fun z₁ z₂ ↦ DFinsupp.ext fun _ ↦ rfl
      map_smul' := fun r z ↦ DFinsupp.ext fun _ ↦ rfl }
  refine preservesColimit_of_preserves_colimit_cocone (ModuleCat.coproductCoconeIsColimit Z) ?_
  refine (isColimitMapCoconeCofanMkEquiv F Z _).symm ?_
  refine IsColimit.ofIsoColimit
    (ModuleCat.coproductCoconeIsColimit (fun i ↦ F.obj (Z i))) ?_
  refine Cofan.ext e.toModuleIso fun i ↦ ?_
  ext x
  refine DFinsupp.ext fun k ↦ ?_
  have h1 : (DirectSum.lof R₀ T (fun j ↦ F.obj (Z j)) i x) k =
      (DirectSum.of (fun j ↦ F.obj (Z j)) i x) k :=
    congrFun (congrArg DFunLike.coe (DirectSum.lof_eq_of R₀ T (fun j ↦ F.obj (Z j)) i x)) k
  have h2 : (DirectSum.lof S₀ T (fun j ↦ Z j) i (show Z i from x)) k =
      (DirectSum.of (fun j ↦ Z j) i (show Z i from x)) k :=
    congrFun (congrArg DFunLike.coe
      (DirectSum.lof_eq_of S₀ T (fun j ↦ Z j) i (show Z i from x))) k
  exact h1.trans h2.symm

private instance uliftFunctor_preservesCoproducts (R : Type*) [Ring R] (T : Type w) :
    PreservesColimitsOfShape (Discrete T) (ModuleCat.uliftFunctor.{v, w} R) := by
  classical
  suffices ∀ Z : T → ModuleCat.{w} R, PreservesColimit (Discrete.functor Z)
      (ModuleCat.uliftFunctor.{v, w} R) from
    ⟨fun {K} ↦ preservesColimit_of_iso_diagram _ Discrete.natIsoFunctor.symm⟩
  intro Z
  let F := ModuleCat.uliftFunctor.{v, w} R
  let e : (⨁ i : T, F.obj (Z i)) ≃ₗ[R] ULift.{v} (⨁ i : T, Z i) :=
    (DirectSum.congrLinearEquiv fun i ↦
      (ULift.moduleEquiv : F.obj (Z i) ≃ₗ[R] Z i)) ≪≫ₗ ULift.moduleEquiv.symm
  refine preservesColimit_of_preserves_colimit_cocone (ModuleCat.coproductCoconeIsColimit Z) ?_
  refine (isColimitMapCoconeCofanMkEquiv F Z _).symm ?_
  refine IsColimit.ofIsoColimit
    (ModuleCat.coproductCoconeIsColimit (fun i ↦ F.obj (Z i))) ?_
  refine Cofan.ext e.toModuleIso fun i ↦ ?_
  ext ⟨x⟩
  change ULift.up ((DirectSum.congrLinearEquiv fun j : T ↦
      (ULift.moduleEquiv : ULift.{v} (Z j) ≃ₗ[R] Z j))
      (DirectSum.lof R T (fun j ↦ ULift.{v} (Z j)) i ⟨x⟩)) =
    ULift.up (DirectSum.lof R T (fun j ↦ Z j) i x)
  rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof]
  rfl

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R₁ R₂ : C}

private lemma sset_ιHomology₀_coeff_naturality (α : R₁ ⟶ R₂) {S : SSet.{w}}
    (v : S.obj (.op (SimplexCategory.mk 0))) :
    S.ιHomology₀ R₁ v ≫
        HomologicalComplex.homologyMap (((SSet.chainComplexFunctor C).map α).app S) 0 =
      α ≫ S.ιHomology₀ R₂ v := by
  rw [SSet.ιHomology₀_def, SSet.ιHomology₀_def, Category.assoc,
    HomologicalComplex.homologyπ_naturality]
  have hcyc : (S.chainComplex R₁).liftCycles (S.ιChainComplex v) 0 (by simp) (by simp) ≫
        HomologicalComplex.cyclesMap (((SSet.chainComplexFunctor C).map α).app S) 0 =
      α ≫ (S.chainComplex R₂).liftCycles (S.ιChainComplex v) 0 (by simp) (by simp) := by
    apply (cancel_mono ((S.chainComplex R₂).iCycles 0)).1
    simp
  rw [← Category.assoc, hcyc, Category.assoc]

private lemma singularHomology₀Section_coeff_naturality (α : R₁ ⟶ R₂) {X : TopCat.{w}} (x : X) :
    singularHomology₀Section R₁ x ≫ ((singularHomologyFunctor C 0).map α).app X =
      α ≫ singularHomology₀Section R₂ x := by
  rw [singularHomology₀Section_def, singularHomology₀Section_def]
  exact sset_ιHomology₀_coeff_naturality α (TopCat.toSSetObj₀Equiv.symm x)

private lemma singularHomology₀ε_naturality_coeff (α : R₁ ⟶ R₂) (X : TopCat.{w}) :
    X.singularHomology₀ε R₁ ≫ α =
      ((singularHomologyFunctor C 0).map α).app X ≫ X.singularHomology₀ε R₂ := by
  apply singularHomology₀_hom_ext R₁
  intro x
  rw [← Category.assoc, singularHomology₀Section_singularHomology₀ε, Category.id_comp,
    ← Category.assoc, singularHomology₀Section_coeff_naturality, Category.assoc,
    singularHomology₀Section_singularHomology₀ε, Category.comp_id]

private noncomputable def reducedSingularHomologyMapCoeff (α : R₁ ⟶ R₂) :
    (n : ℕ) → reducedSingularHomologyFunctor.{w} R₁ n ⟶ reducedSingularHomologyFunctor.{w} R₂ n
  | 0 =>
    { app X := eqToHom (reducedSingularHomologyFunctor_zero_obj R₁ X) ≫
        kernel.map (X.singularHomology₀ε R₁) (X.singularHomology₀ε R₂)
          (((singularHomologyFunctor C 0).map α).app X) α
          (singularHomology₀ε_naturality_coeff α X) ≫
        eqToHom (reducedSingularHomologyFunctor_zero_obj R₂ X).symm
      naturality {X Y} f := by
        apply (cancel_mono ((reducedSingularHomologyι R₂ 0).app Y)).1
        have hnat₁ := (reducedSingularHomologyι R₁ 0).naturality f
        have hnat₂ := (reducedSingularHomologyι R₂ 0).naturality f
        have hlhs : (reducedSingularHomologyFunctor R₁ 0).map f ≫
            (eqToHom (reducedSingularHomologyFunctor_zero_obj R₁ Y) ≫
              kernel.map (Y.singularHomology₀ε R₁) (Y.singularHomology₀ε R₂)
                (((singularHomologyFunctor C 0).map α).app Y) α
                (singularHomology₀ε_naturality_coeff α Y) ≫
              eqToHom (reducedSingularHomologyFunctor_zero_obj R₂ Y).symm) ≫
            (reducedSingularHomologyι R₂ 0).app Y =
            (reducedSingularHomologyι R₁ 0).app X ≫
              ((singularHomologyFunctor C 0).obj R₁).map f ≫
                (((singularHomologyFunctor C 0).map α).app Y) := by
          rw [reducedSingularHomologyι_zero_app R₂ Y]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            kernel.lift_ι]
          rw [← Category.assoc (eqToHom _), ← reducedSingularHomologyι_zero_app R₁ Y,
            ← Category.assoc, hnat₁, Category.assoc]
        have hrhs : ((eqToHom (reducedSingularHomologyFunctor_zero_obj R₁ X) ≫
            kernel.map (X.singularHomology₀ε R₁) (X.singularHomology₀ε R₂)
              (((singularHomologyFunctor C 0).map α).app X) α
              (singularHomology₀ε_naturality_coeff α X) ≫
            eqToHom (reducedSingularHomologyFunctor_zero_obj R₂ X).symm) ≫
            (reducedSingularHomologyFunctor R₂ 0).map f) ≫
            (reducedSingularHomologyι R₂ 0).app Y =
            (reducedSingularHomologyι R₁ 0).app X ≫
              (((singularHomologyFunctor C 0).map α).app X) ≫
                ((singularHomologyFunctor C 0).obj R₂).map f := by
          rw [Category.assoc, Category.assoc, Category.assoc, hnat₂,
            reducedSingularHomologyι_zero_app R₂ X]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            kernel.lift_ι_assoc]
          rw [← Category.assoc (eqToHom _), ← reducedSingularHomologyι_zero_app R₁ X]
        rw [Category.assoc, hlhs, hrhs, ((singularHomologyFunctor C 0).map α).naturality f] }
  | m + 1 =>
    eqToHom (reducedSingularHomologyFunctor_succ R₁ m) ≫
      (singularHomologyFunctor C (m + 1)).map α ≫
        eqToHom (reducedSingularHomologyFunctor_succ R₂ m).symm

private lemma reducedSingularHomologyMapCoeff_comp_ι (α : R₁ ⟶ R₂) (n : ℕ) (X : TopCat.{w}) :
    (reducedSingularHomologyMapCoeff α n).app X ≫ (reducedSingularHomologyι R₂ n).app X =
      (reducedSingularHomologyι R₁ n).app X ≫ ((singularHomologyFunctor C n).map α).app X := by
  cases n with
  | zero =>
    dsimp only [reducedSingularHomologyMapCoeff]
    rw [reducedSingularHomologyι_zero_app R₂ X, reducedSingularHomologyι_zero_app R₁ X]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, kernel.lift_ι]
  | succ m =>
    dsimp only [reducedSingularHomologyMapCoeff]
    rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app,
      reducedSingularHomologyι_succ_app R₂ m X, reducedSingularHomologyι_succ_app R₁ m X]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private lemma sset_mayerVietorisδ_coeff_naturality (α : R₁ ⟶ R₂) {X₁ X₂ X₃ X₄ : SSet.{w}}
    {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    (sq : IsPushout t l r b) [Mono t] (n m : ℕ) (h : m + 1 = n) :
    SSet.mayerVietorisδ R₁ sq n m h ≫
        HomologicalComplex.homologyMap (((SSet.chainComplexFunctor C).map α).app X₁) m =
      HomologicalComplex.homologyMap (((SSet.chainComplexFunctor C).map α).app X₄) n ≫
        SSet.mayerVietorisδ R₂ sq n m h := by
  rw [SSet.mayerVietorisδ_def R₁ sq n m h, SSet.mayerVietorisδ_def R₂ sq n m h]
  let ψ : (sq.map ((SSet.chainComplexFunctor C).obj R₁)).shortComplex ⟶
      (sq.map ((SSet.chainComplexFunctor C).obj R₂)).shortComplex :=
    { τ₁ := ((SSet.chainComplexFunctor C).map α).app X₁
      τ₂ := biprod.map (((SSet.chainComplexFunctor C).map α).app X₂)
        (((SSet.chainComplexFunctor C).map α).app X₃)
      τ₃ := ((SSet.chainComplexFunctor C).map α).app X₄
      comm₁₂ := by
        change ((SSet.chainComplexFunctor C).map α).app X₁ ≫
            biprod.lift (SSet.chainComplexMap t R₂) (-SSet.chainComplexMap l R₂) =
          biprod.lift (SSet.chainComplexMap t R₁) (-SSet.chainComplexMap l R₁) ≫
            biprod.map (((SSet.chainComplexFunctor C).map α).app X₂)
              (((SSet.chainComplexFunctor C).map α).app X₃)
        apply biprod.hom_ext <;> simp [NatTrans.naturality]
      comm₂₃ := by
        change biprod.map (((SSet.chainComplexFunctor C).map α).app X₂)
            (((SSet.chainComplexFunctor C).map α).app X₃) ≫
            biprod.desc (SSet.chainComplexMap r R₂) (SSet.chainComplexMap b R₂) =
          biprod.desc (SSet.chainComplexMap r R₁) (SSet.chainComplexMap b R₁) ≫
            ((SSet.chainComplexFunctor C).map α).app X₄
        apply biprod.hom_ext' <;> simp [NatTrans.naturality] }
  exact HomologicalComplex.HomologySequence.δ_naturality ψ
    (SSet.shortExact_mayerVietorisShortComplex R₁ sq)
    (SSet.shortExact_mayerVietorisShortComplex R₂ sq) n m h

private lemma topCat_mayerVietorisδ_coeff_naturality (α : R₁ ⟶ R₂) {X : TopCat.{w}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n m : ℕ) (h : m + 1 = n) :
    X.mayerVietorisδ R₁ hU hV hUV n m h ≫
        HomologicalComplex.homologyMap
          (((SSet.chainComplexFunctor C).map α).app (TopCat.toSSet.obj (TopCat.of ↥(U ∩ V)))) m =
      HomologicalComplex.homologyMap
          (((SSet.chainComplexFunctor C).map α).app (TopCat.toSSet.obj X)) n ≫
        X.mayerVietorisδ R₂ hU hV hUV n m h := by
  have hι_iso : IsIso (SSet.homologyMap (X.smallSingularSubcomplex ![U, V]).ι R₁ n) := by
    rw [SSet.homologyMap, ← smallSingularHomologyIso_hom R₁ ![U, V] (hU.vecCons hV)
      ((U.iUnion_vecCons_pair V).trans hUV) n]
    infer_instance
  rw [← cancel_epi (SSet.homologyMap (X.smallSingularSubcomplex ![U, V]).ι R₁ n),
    TopCat.homologyMap_ι_comp_mayerVietorisδ_assoc R₁ hU hV hUV n m h]
  have hcomm : SSet.homologyMap (X.smallSingularSubcomplex ![U, V]).ι R₁ n ≫
      HomologicalComplex.homologyMap
        (((SSet.chainComplexFunctor C).map α).app (TopCat.toSSet.obj X)) n =
      HomologicalComplex.homologyMap (((SSet.chainComplexFunctor C).map α).app _) n ≫
        SSet.homologyMap (X.smallSingularSubcomplex ![U, V]).ι R₂ n := by
    change HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n =
      HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (HomologicalComplex.homologyMap · n)
      (((SSet.chainComplexFunctor C).map α).naturality (X.smallSingularSubcomplex ![U, V]).ι)
  rw [← Category.assoc, hcomm, Category.assoc,
    TopCat.homologyMap_ι_comp_mayerVietorisδ R₂ hU hV hUV n m h]
  exact sset_mayerVietorisδ_coeff_naturality α _ n m h

private lemma reducedSingularHomologySphereIso_coeff_naturality (α : R₁ ⟶ R₂) {n : ℕ}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis (Fin (n + 1)) ℝ E) :
    (reducedSingularHomologyMapCoeff α n).app (TopCat.of (sphere (0 : E) 1)) ≫
        (reducedSingularHomologySphereIso R₂ b).hom =
      (reducedSingularHomologySphereIso R₁ b).hom ≫ α := by
  induction n generalizing E with
  | zero =>
    rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
    apply (cancel_mono ((reducedSingularHomologyι R₂ 0).app _)).1
    rw [Category.assoc, reducedSingularHomologyMapCoeff_comp_ι,
      reducedSingularHomologySphereIso_inv_ι_assoc R₁ b, Preadditive.sub_comp,
      singularHomology₀Section_coeff_naturality, singularHomology₀Section_coeff_naturality,
      ← Preadditive.comp_sub, Category.assoc, reducedSingularHomologySphereIso_inv_ι R₂ b]
  | succ m ih =>
    let p : sphere (0 : E) 1 := ⟨b (Fin.last _), by simp⟩
    have hδ : (reducedSingularHomologyMapCoeff α (m + 1)).app (TopCat.of (sphere (0 : E) 1)) ≫
        (reducedSingularHomologySphereSuccIso R₂ p m).hom =
        (reducedSingularHomologySphereSuccIso R₁ p m).hom ≫
          (reducedSingularHomologyMapCoeff α m).app
            (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)) := by
      rw [reducedSingularHomologySphereSuccIso_hom, reducedSingularHomologySphereSuccIso_hom]
      have hnat_eq := (reducedSingularHomologyMapCoeff α m).naturality
        (TopCat.ofHom (equatorHomotopyEquiv p).toFun)
      let S : TopCat.{w} := TopCat.of (sphere (0 : E) 1)
      let I : TopCat.{w} := TopCat.of ↥(({p}ᶜ : Set (sphere (0 : E) 1)) ∩ {-p}ᶜ)
      let EqS : TopCat.{w} := TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)
      let δ₁ := TopCat.reducedMayerVietorisδ R₁ (X := S) isOpen_compl_singleton
        isOpen_compl_singleton (compl_singleton_union_compl_singleton_neg one_ne_zero p) m
      let δ₂ := TopCat.reducedMayerVietorisδ R₂ (X := S) isOpen_compl_singleton
        isOpen_compl_singleton (compl_singleton_union_compl_singleton_neg one_ne_zero p) m
      let eqMap : I ⟶ EqS := TopCat.ofHom (equatorHomotopyEquiv p).toFun
      let c₁ := (reducedSingularHomologyMapCoeff α (m + 1)).app S
      let cI := (reducedSingularHomologyMapCoeff α m).app I
      let cEq := (reducedSingularHomologyMapCoeff α m).app EqS
      let ι₁S : (reducedSingularHomologyFunctor R₁ (m + 1)).obj S ⟶
          (TopCat.toSSet.obj S).homology R₁ (m + 1) := (reducedSingularHomologyι R₁ (m + 1)).app S
      let ι₂S : (reducedSingularHomologyFunctor R₂ (m + 1)).obj S ⟶
          (TopCat.toSSet.obj S).homology R₂ (m + 1) := (reducedSingularHomologyι R₂ (m + 1)).app S
      have hmv : c₁ ≫ ι₂S ≫ δ₂ = ι₁S ≫ δ₁ ≫ cI := by
        apply (cancel_mono ((reducedSingularHomologyι R₂ m).app I)).1
        let αS := HomologicalComplex.homologyMap
          (((SSet.chainComplexFunctor C).map α).app (TopCat.toSSet.obj S)) (m + 1)
        let αI := HomologicalComplex.homologyMap
          (((SSet.chainComplexFunctor C).map α).app (TopCat.toSSet.obj I)) m
        let ι₁I : (reducedSingularHomologyFunctor R₁ m).obj I ⟶
            (TopCat.toSSet.obj I).homology R₁ m := (reducedSingularHomologyι R₁ m).app I
        let ι₂I : (reducedSingularHomologyFunctor R₂ m).obj I ⟶
            (TopCat.toSSet.obj I).homology R₂ m := (reducedSingularHomologyι R₂ m).app I
        let δtop₁ := S.mayerVietorisδ R₁ isOpen_compl_singleton isOpen_compl_singleton
          (compl_singleton_union_compl_singleton_neg one_ne_zero p) (m + 1) m rfl
        let δtop₂ := S.mayerVietorisδ R₂ isOpen_compl_singleton isOpen_compl_singleton
          (compl_singleton_union_compl_singleton_neg one_ne_zero p) (m + 1) m rfl
        have hι : c₁ ≫ ι₂S = ι₁S ≫ αS := reducedSingularHomologyMapCoeff_comp_ι α (m + 1) S
        have hδ₁ : δ₁ ≫ ι₁I = δtop₁ :=
          TopCat.reducedMayerVietorisδ_comp_ι R₁ (X := S) isOpen_compl_singleton
            isOpen_compl_singleton (compl_singleton_union_compl_singleton_neg one_ne_zero p) m
        have hδ₂ : δ₂ ≫ ι₂I = δtop₂ :=
          TopCat.reducedMayerVietorisδ_comp_ι R₂ (X := S) isOpen_compl_singleton
            isOpen_compl_singleton (compl_singleton_union_compl_singleton_neg one_ne_zero p) m
        have hιm : cI ≫ ι₂I = ι₁I ≫ αI := reducedSingularHomologyMapCoeff_comp_ι α m I
        have hmv_top : δtop₁ ≫ αI = αS ≫ δtop₂ :=
          topCat_mayerVietorisδ_coeff_naturality α (X := S) isOpen_compl_singleton
            isOpen_compl_singleton (compl_singleton_union_compl_singleton_neg one_ne_zero p)
            (m + 1) m rfl
        change (c₁ ≫ ι₂S ≫ δ₂) ≫ ι₂I = (ι₁S ≫ δ₁ ≫ cI) ≫ ι₂I
        rw [Category.assoc c₁, Category.assoc ι₂S, hδ₂, ← Category.assoc c₁, hι,
          Category.assoc ι₁S, ← hmv_top, ← hδ₁, Category.assoc δ₁, ← hιm,
          Category.assoc ι₁S, Category.assoc δ₁]
      change c₁ ≫ ι₂S ≫ δ₂ ≫ (reducedSingularHomologyFunctor R₂ m).map eqMap =
        (ι₁S ≫ δ₁ ≫ (reducedSingularHomologyFunctor R₁ m).map eqMap) ≫ cEq
      have hnat_eq' : (reducedSingularHomologyFunctor R₁ m).map eqMap ≫ cEq =
          cI ≫ (reducedSingularHomologyFunctor R₂ m).map eqMap := hnat_eq
      rw [← Category.assoc ι₂S, ← Category.assoc c₁, hmv]
      simp only [Category.assoc, hnat_eq']
    rw [reducedSingularHomologySphereIso_succ, reducedSingularHomologySphereIso_succ,
      Iso.trans_hom, Iso.trans_hom, ← Category.assoc, hδ, Category.assoc, ih b.orthogonalLast,
      Category.assoc]

private lemma reducedSingularHomologyTopCatSphereIso_coeff_naturality (α : R₁ ⟶ R₂) (n : ℕ) :
    (reducedSingularHomologyMapCoeff α n).app (TopCat.sphere.{w} n) ≫
        (reducedSingularHomologyTopCatSphereIso R₂ n).hom =
      (reducedSingularHomologyTopCatSphereIso R₁ n).hom ≫ α := by
  let g : TopCat.sphere.{w} n ⟶
      TopCat.of (sphere (0 : EuclideanSpace ℝ (ULift.{w} (Fin (n + 1)))) 1) :=
    TopCat.ofHom (diskBoundaryHomeomorph (n + 1)).toHomotopyEquiv.toFun
  let b := (EuclideanSpace.basisFun (ULift.{w} (Fin (n + 1))) ℝ).reindex Equiv.ulift
  have hhom₁ : (reducedSingularHomologyTopCatSphereIso R₁ n).hom =
      (reducedSingularHomologyFunctor R₁ n).map g ≫ (reducedSingularHomologySphereIso R₁ b).hom :=
    reducedSingularHomologyTopCatSphereIso_hom R₁ n
  have hhom₂ : (reducedSingularHomologyTopCatSphereIso R₂ n).hom =
      (reducedSingularHomologyFunctor R₂ n).map g ≫ (reducedSingularHomologySphereIso R₂ b).hom :=
    reducedSingularHomologyTopCatSphereIso_hom R₂ n
  have hnat := (reducedSingularHomologyMapCoeff α n).naturality g
  rw [hhom₁, hhom₂, ← Category.assoc, ← hnat, Category.assoc,
    reducedSingularHomologySphereIso_coeff_naturality, Category.assoc]

private lemma reducedSingularHomology_succ_map_eq_zsmul_iff
    {C₀ : Type*} [Category* C₀] [HasCoproducts.{w} C₀] [Abelian C₀]
    (N₀ : C₀) (m : ℕ) {X : TopCat.{w}} (g : X ⟶ X) (d : ℤ) :
    (reducedSingularHomologyFunctor N₀ (m + 1)).map g = d • 𝟙 _ ↔
      ((singularHomologyFunctor C₀ (m + 1)).obj N₀).map g = d • 𝟙 _ := by
  have hn := (reducedSingularHomologySuccIso N₀ m).hom.naturality g
  let φ := (reducedSingularHomologySuccIso N₀ m).app X
  have hn' : (reducedSingularHomologyFunctor N₀ (m + 1)).map g ≫ φ.hom =
      φ.hom ≫ ((singularHomologyFunctor C₀ (m + 1)).obj N₀).map g := hn
  constructor
  · intro h
    rw [h, Preadditive.zsmul_comp, Category.id_comp] at hn'
    have hinv := φ.inv ≫= hn'
    rw [Preadditive.comp_zsmul, Iso.inv_hom_id, Iso.inv_hom_id_assoc] at hinv
    exact hinv.symm
  · intro h
    rw [h, Preadditive.comp_zsmul, Category.comp_id] at hn'
    have hinv := hn' =≫ φ.inv
    rw [Preadditive.zsmul_comp, Iso.hom_inv_id, Category.assoc, Iso.hom_inv_id,
      Category.comp_id] at hinv
    exact hinv

private lemma singularHomology_map_eq_zsmul_iff_of_functor
    {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] [Abelian C₁] [Abelian C₂]
    [HasCoproducts.{w} C₁] [HasCoproducts.{w} C₂]
    (F : C₁ ⥤ C₂) [F.Additive] [F.Faithful] [F.PreservesHomology]
    [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F]
    (M : C₁) (m : ℕ) {X : TopCat.{w}} (g : X ⟶ X) (d : ℤ) :
    ((singularHomologyFunctor C₁ (m + 1)).obj M).map g = d • 𝟙 _ ↔
      ((singularHomologyFunctor C₂ (m + 1)).obj (F.obj M)).map g = d • 𝟙 _ := by
  have hnat := (Functor.singularHomologyFunctorObjCompIso F M (m + 1)).hom.naturality g
  dsimp only [Functor.comp_map] at hnat
  let φ := (F.singularHomologyFunctorObjCompIso M (m + 1)).app X
  have hnat' : F.map (((singularHomologyFunctor C₁ (m + 1)).obj M).map g) ≫ φ.hom =
      φ.hom ≫ ((singularHomologyFunctor C₂ (m + 1)).obj (F.obj M)).map g := hnat
  constructor
  · intro h
    rw [h, Functor.map_zsmul, CategoryTheory.Functor.map_id, Preadditive.zsmul_comp,
      Category.id_comp] at hnat'
    have hinv := φ.inv ≫= hnat'
    rw [Preadditive.comp_zsmul, Iso.inv_hom_id, Iso.inv_hom_id_assoc] at hinv
    exact hinv.symm
  · intro h
    apply F.map_injective
    rw [Functor.map_zsmul, CategoryTheory.Functor.map_id]
    rw [h, Preadditive.comp_zsmul, Category.comp_id] at hnat'
    have hinv := hnat' =≫ φ.inv
    rw [Preadditive.zsmul_comp, Iso.hom_inv_id, Category.assoc, Iso.hom_inv_id,
      Category.comp_id] at hinv
    exact hinv

end CoeffHelpers

/-! ### Unlifted generator action and coefficient-change laws -/

section CoeffChangeLaws

private abbrev sphereHomOf {n : ℕ} (f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) :
    TopCat.sphere.{w} n ⟶ TopCat.sphere.{w} n :=
  TopCat.ofHom f

/-- When `R` lives in the same universe `w` as `TopCat.sphere.{w} n`, `sphereDegree R f` agrees
directly with `θ_{R, n}(H̃_n(f; R)(θ_{R, n}⁻¹(1)))` on the unlifted module `ModuleCat.of R R`. -/
theorem sphereDegree_eq_reducedSingularHomologyTopCatSphereIso_apply (R : Type w) [Ring R] {n : ℕ}
    (f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) :
    sphereDegree R f =
      (reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) n).hom
        (((reducedSingularHomologyFunctor (ModuleCat.of R R) n).map (TopCat.ofHom f))
          ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) n).inv (1 : R))) := by
  let M : ModuleCat.{w} R := ModuleCat.of R (ULift.{w, w} R)
  let N : ModuleCat.{w} R := ModuleCat.of R R
  let α : M ⟶ N := ModuleCat.ofHom (ULift.moduleEquiv : ULift.{w, w} R ≃ₗ[R] R).toLinearMap
  have hnat := reducedSingularHomologyTopCatSphereIso_coeff_naturality α n
  have hinv : α ≫ (reducedSingularHomologyTopCatSphereIso N n).inv =
      (reducedSingularHomologyTopCatSphereIso M n).inv ≫
        (reducedSingularHomologyMapCoeff α n).app (TopCat.sphere.{w} n) := by
    apply (cancel_mono (reducedSingularHomologyTopCatSphereIso N n).hom).1
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, hnat,
      Iso.inv_hom_id_assoc]
  have hcomm : ((reducedSingularHomologyTopCatSphereIso M n).inv ≫
      (reducedSingularHomologyFunctor M n).map (sphereHomOf f) ≫
        (reducedSingularHomologyTopCatSphereIso M n).hom) ≫ α =
      α ≫ (reducedSingularHomologyTopCatSphereIso N n).inv ≫
        (reducedSingularHomologyFunctor N n).map (sphereHomOf f) ≫
          (reducedSingularHomologyTopCatSphereIso N n).hom := by
    simp only [Category.assoc]
    rw [← hnat, ← Category.assoc ((reducedSingularHomologyFunctor M n).map _),
      (reducedSingularHomologyMapCoeff α n).naturality (sphereHomOf f)]
    simp only [← Category.assoc]
    exact congrArg (· ≫ _) (congrArg (· ≫ _) hinv.symm)
  have hev := ConcreteCategory.congr_hom hcomm (ULift.up (1 : R))
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply] at hev
  rw [sphereDegree_def]
  exact hev

/-- **Action on the standard generator of reduced homology.** For `R : Type w` and any continuous
self-map `f` of `TopCat.sphere.{w} n`, `H̃_n(f; R)` sends the standard generator `g_n = θ⁻¹(1)` to
`sphereDegree R f • g_n`. -/
theorem reducedSingularHomologyFunctor_map_topCatSphere_apply_generator
    (R : Type w) [Ring R] {n : ℕ} (f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) :
    let e := reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) n
    ((reducedSingularHomologyFunctor (ModuleCat.of R R) n).map (TopCat.ofHom f)) (e.inv (1 : R)) =
      sphereDegree R f • e.inv (1 : R) := by
  intro e
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  rw [map_smul, Iso.inv_hom_id_apply, smul_eq_mul, mul_one,
    sphereDegree_eq_reducedSingularHomologyTopCatSphereIso_apply]

/-- **Action on the standard generator of ordinary top homology in positive dimension.** For
`R : Type w` and `m : ℕ`, `H_{m+1}(f; R)` sends `singularHomologyTopCatSphereGenerator R m` to
`sphereDegree R f • singularHomologyTopCatSphereGenerator R m`. -/
theorem singularHomologyFunctor_map_topCatSphereGenerator (R : Type w) [Ring R] (m : ℕ)
    (f : C(TopCat.sphere.{w} (m + 1), TopCat.sphere.{w} (m + 1))) :
    (((singularHomologyFunctor (ModuleCat.{w} R) (m + 1)).obj (ModuleCat.of R R)).map
        (TopCat.ofHom f)) (singularHomologyTopCatSphereGenerator R m) =
      sphereDegree R f • singularHomologyTopCatSphereGenerator R m := by
  have hnat := (reducedSingularHomologyι (ModuleCat.of R R) (m + 1)).naturality (sphereHomOf f)
  have hev := ConcreteCategory.congr_hom hnat
    ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) (m + 1)).inv (1 : R))
  have hgen : ((reducedSingularHomologyFunctor (ModuleCat.of R R) (m + 1)).map (sphereHomOf f))
      ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) (m + 1)).inv (1 : R)) =
      sphereDegree R f •
        (reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) (m + 1)).inv (1 : R) :=
    reducedSingularHomologyFunctor_map_topCatSphere_apply_generator R f
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hgen, map_smul] at hev
  exact (singularHomologyTopCatSphereGenerator_def R m ▸ hev).symm

private lemma eq_id_or_neg_or_const_topCatSphere_zero
    (f : C(TopCat.sphere.{w} 0, TopCat.sphere.{w} 0)) :
    f = ContinuousMap.id _ ∨ f = (diskBoundaryNeg.{w} 1).hom ∨
      ∃ c, f = ContinuousMap.const _ c := by
  let p : TopCat.sphere.{w} 0 := ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩
  have htwo (x : TopCat.sphere.{w} 0) : x = p ∨ x = diskBoundaryNeg.{w} 1 p := by
    rcases sq_eq_one_iff.mp (sq_diskBoundary_one_eq_one x) with hx1 | hx1
    · exact Or.inl (diskBoundary_one_ext (by simpa [p] using hx1))
    · refine Or.inr (diskBoundary_one_ext ?_)
      have hnp : ((diskBoundaryNeg.{w} 1 p).down : EuclideanSpace ℝ (Fin 1)) 0 = -1 := by
        rw [diskBoundaryNeg_apply_down (n := 1) p]
        simp [p]
      exact hx1.trans hnp.symm
  rcases htwo (f p) with hfp | hfp <;> rcases htwo (f (diskBoundaryNeg.{w} 1 p)) with hfq | hfq
  · refine Or.inr (Or.inr ⟨p, ContinuousMap.ext fun x ↦ ?_⟩)
    rcases htwo x with rfl | rfl <;> [exact hfp; exact hfq]
  · refine Or.inl (ContinuousMap.ext fun x ↦ ?_)
    rcases htwo x with rfl | rfl <;> [exact hfp; exact hfq]
  · refine Or.inr (Or.inl (ContinuousMap.ext fun x ↦ ?_))
    rcases htwo x with rfl | rfl
    · exact hfp
    · exact hfq.trans (diskBoundaryNeg_diskBoundaryNeg_apply p).symm
  · refine Or.inr (Or.inr ⟨diskBoundaryNeg.{w} 1 p, ContinuousMap.ext fun x ↦ ?_⟩)
    rcases htwo x with rfl | rfl <;> [exact hfp; exact hfq]

/-- **Universal integral scalar action on reduced homology of spheres.** For any ring `R : Type u`,
any module `M : ModuleCat.{max w v} R`, and any continuous self-map
`f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)`, the induced endomorphism on `H̃_n(S^n; M)` is
`sphereIntDegree f • 𝟙 _`. -/
theorem reducedSingularHomologyFunctor_map_topCatSphere_eq_zsmul {R : Type u} [Ring R] {n : ℕ}
    (M : ModuleCat.{max w v} R) (f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) :
    (reducedSingularHomologyFunctor M n).map (TopCat.ofHom f) = sphereIntDegree f • 𝟙 _ := by
  have : HasCoproducts.{w} (ModuleCat.{max w v} R) := inferInstance
  cases n with
  | zero =>
    rcases eq_id_or_neg_or_const_topCatSphere_zero f with rfl | rfl | ⟨c, rfl⟩
    · rw [sphereIntDegree_id, one_smul]
      exact (reducedSingularHomologyFunctor M 0).map_id (TopCat.sphere.{w} 0)
    · have hneg : (reducedSingularHomologyFunctor M 0).map
          (sphereHomOf (n := 0) (diskBoundaryNeg.{w} 1).hom) = -𝟙 _ := by
        have h := reducedSingularHomologyFunctor_map_diskBoundaryNeg.{w} M 0
        rw [pow_one] at h
        exact h.trans (neg_one_smul ℤ _)
      let MZ : ModuleCat.{w} ℤ := ModuleCat.of ℤ (ULift.{w, 0} ℤ)
      have hMZ : (reducedSingularHomologyFunctor MZ 0).map
          (sphereHomOf (n := 0) (diskBoundaryNeg.{w} 1).hom) = -𝟙 _ := by
        have h := reducedSingularHomologyFunctor_map_diskBoundaryNeg.{w} MZ 0
        rw [pow_one] at h
        exact h.trans (neg_one_smul ℤ _)
      have hdeg : sphereIntDegree (n := 0) (diskBoundaryNeg.{w} 1).hom = -1 := by
        refine (sphereIntDegree_def (n := 0) (diskBoundaryNeg.{w} 1).hom).trans <|
          (sphereDegree_def ℤ (n := 0) (diskBoundaryNeg.{w} 1).hom).trans ?_
        dsimp only
        change (((reducedSingularHomologyTopCatSphereIso.{w} MZ 0).inv ≫
          (reducedSingularHomologyFunctor MZ 0).map
            (sphereHomOf (n := 0) (diskBoundaryNeg.{w} 1).hom) ≫
            (reducedSingularHomologyTopCatSphereIso.{w} MZ 0).hom)
              (ULift.up (1 : ℤ))).down = -1
        rw [hMZ, Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, Iso.inv_hom_id]
        rfl
      rw [hdeg, neg_one_smul]
      exact hneg
    · rw [sphereIntDegree_const, zero_smul]
      let pt : TopCat.{w} := TopCat.of PUnit
      let p₁ : TopCat.sphere.{w} 0 ⟶ pt := TopCat.ofHom (.const _ PUnit.unit)
      let p₂ : pt ⟶ TopCat.sphere.{w} 0 := TopCat.ofHom (.const _ c)
      have hfac : sphereHomOf (ContinuousMap.const (TopCat.sphere.{w} 0) c) = p₁ ≫ p₂ := rfl
      have hz : IsZero ((reducedSingularHomologyFunctor M 0).obj pt) :=
        isZero_reducedSingularHomologyFunctor_of_contractibleSpace M pt 0
      change (reducedSingularHomologyFunctor M 0).map (sphereHomOf (.const _ c)) = 0
      rw [hfac, Functor.map_comp, hz.eq_of_tgt ((reducedSingularHomologyFunctor M 0).map p₁) 0,
        zero_comp]
  | succ m =>
    let MZ : ModuleCat.{w} ℤ := ModuleCat.of ℤ (ULift.{w, 0} ℤ)
    let eZ := reducedSingularHomologyTopCatSphereIso.{w} MZ (m + 1)
    have hMZ_red : (reducedSingularHomologyFunctor MZ (m + 1)).map (sphereHomOf f) =
        sphereIntDegree f • 𝟙 _ := by
      have h1 : eZ.inv ≫ (reducedSingularHomologyFunctor MZ (m + 1)).map (sphereHomOf f) ≫
            eZ.hom =
          eZ.inv ≫ (sphereIntDegree f • 𝟙 _) ≫ eZ.hom := by
        ext ⟨k⟩
        have hk : (eZ.inv ≫ (reducedSingularHomologyFunctor MZ (m + 1)).map (sphereHomOf f) ≫
            eZ.hom) (ULift.up k) = ULift.up (k * sphereIntDegree f) := by
          have hk1 : (ULift.up k : MZ) = k • (ULift.up (1 : ℤ) : MZ) :=
            ULift.ext (mul_one k).symm
          rw [hk1, map_smul, sphereIntDegree_def, sphereDegree_def]
          exact ULift.ext rfl
        have hrhs : (eZ.inv ≫ (sphereIntDegree f • 𝟙 _) ≫ eZ.hom) (ULift.up k) =
            ULift.up (k * sphereIntDegree f) := by
          rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Iso.inv_hom_id]
          exact ULift.ext (mul_comm (sphereIntDegree f) k)
        exact congrArg ULift.down (hk.trans hrhs.symm)
      have h2 := (cancel_epi eZ.inv).1 h1
      exact (cancel_mono eZ.hom).1 h2
    have hMZ := (reducedSingularHomology_succ_map_eq_zsmul_iff MZ m (sphereHomOf f)
      (sphereIntDegree f)).mp hMZ_red
    let U := ModuleCat.uliftFunctor.{v, w} ℤ
    have hUZ := (singularHomology_map_eq_zsmul_iff_of_functor U MZ m (sphereHomOf f)
      (sphereIntDegree f)).mp hMZ
    have hUZ_red := (reducedSingularHomology_succ_map_eq_zsmul_iff (U.obj MZ) m (sphereHomOf f)
      (sphereIntDegree f)).mpr hUZ
    let Res := ModuleCat.restrictScalars.{max w v} (Int.castRingHom R)
    let A : ModuleCat.{max w v} ℤ := Res.obj M
    have hA_red : (reducedSingularHomologyFunctor A (m + 1)).map (sphereHomOf f) =
        sphereIntDegree f • 𝟙 _ := by
      let eUZ := reducedSingularHomologyTopCatSphereIso.{w} (U.obj MZ) (m + 1)
      let eA := reducedSingularHomologyTopCatSphereIso.{w} A (m + 1)
      apply (cancel_epi eA.inv).1
      ext a
      let μ_lin : (U.obj MZ : Type _) →ₗ[ℤ] (A : Type _) :=
        (LinearMap.toSpanSingleton ℤ (A : Type _) a).comp
          (ULift.moduleEquiv.trans ULift.moduleEquiv : U.obj MZ ≃ₗ[ℤ] ℤ).toLinearMap
      let μ : U.obj MZ ⟶ A := ModuleCat.ofHom (X := U.obj MZ) (Y := A) μ_lin
      have hμ1 : μ ⟨⟨(1 : ℤ)⟩⟩ = a :=
        (LinearMap.toSpanSingleton_apply ℤ (A : Type _) a 1).trans
          (@MulAction.one_smul ℤ (A : Type _) _ A.isModule.toDistribMulAction.toMulAction a)
      have hnat_iso := reducedSingularHomologyTopCatSphereIso_coeff_naturality.{w} μ (m + 1)
      have hinv_μ : μ ≫ eA.inv =
          eUZ.inv ≫
            (reducedSingularHomologyMapCoeff μ (m + 1)).app (TopCat.sphere.{w} (m + 1)) := by
        apply (cancel_mono eA.hom).1
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact (eUZ.inv_hom_id_assoc μ).symm.trans (eUZ.inv ≫= hnat_iso).symm
      have hsq : μ ≫ (eA.inv ≫ (reducedSingularHomologyFunctor A (m + 1)).map (sphereHomOf f)) =
          μ ≫ (eA.inv ≫ (sphereIntDegree f • 𝟙 _)) := by
        have hl : μ ≫ (eA.inv ≫ (reducedSingularHomologyFunctor A (m + 1)).map (sphereHomOf f)) =
            sphereIntDegree f •
              (eUZ.inv ≫
                (reducedSingularHomologyMapCoeff μ (m + 1)).app (TopCat.sphere.{w} (m + 1))) := by
          rw [← Category.assoc μ, hinv_μ, Category.assoc,
            ← (reducedSingularHomologyMapCoeff μ (m + 1)).naturality (sphereHomOf f),
            ← Category.assoc eUZ.inv, hUZ_red, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
            Category.comp_id]
        have hr : μ ≫ (eA.inv ≫ (sphereIntDegree f • 𝟙 _)) =
            sphereIntDegree f •
              (eUZ.inv ≫
                (reducedSingularHomologyMapCoeff μ (m + 1)).app (TopCat.sphere.{w} (m + 1))) := by
          rw [Preadditive.comp_zsmul, Category.comp_id, Preadditive.comp_zsmul, hinv_μ]
        exact hl.trans hr.symm
      have heval := ConcreteCategory.congr_hom hsq ⟨⟨(1 : ℤ)⟩⟩
      change (eA.inv ≫ (reducedSingularHomologyFunctor A (m + 1)).map (sphereHomOf f))
          (μ ⟨⟨(1 : ℤ)⟩⟩) =
        (eA.inv ≫ (sphereIntDegree f • 𝟙 _)) (μ ⟨⟨(1 : ℤ)⟩⟩) at heval
      rwa [hμ1] at heval
    have hResM := (reducedSingularHomology_succ_map_eq_zsmul_iff A m (sphereHomOf f)
      (sphereIntDegree f)).mp hA_red
    have hM := (singularHomology_map_eq_zsmul_iff_of_functor Res M m (sphereHomOf f)
      (sphereIntDegree f)).mpr hResM
    exact (reducedSingularHomology_succ_map_eq_zsmul_iff M m (sphereHomOf f)
      (sphereIntDegree f)).mpr hM

/-- **Integer cast compatibility.** Over any ring `R`, `sphereDegree R f` is the canonical image
`(sphereIntDegree f : R)` of the integral degree `sphereIntDegree f ∈ ℤ`. -/
theorem sphereDegree_eq_intCast (R : Type u) [Ring R] {n : ℕ}
    (f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) :
    sphereDegree R f = (sphereIntDegree f : R) := by
  let M : ModuleCat.{max w u} R := ModuleCat.of R (ULift.{w, u} R)
  have hz : (reducedSingularHomologyFunctor M n).map (sphereHomOf f) = sphereIntDegree f • 𝟙 _ :=
    reducedSingularHomologyFunctor_map_topCatSphere_eq_zsmul M f
  rw [sphereDegree_def]
  dsimp only
  change (((reducedSingularHomologyTopCatSphereIso.{w} M n).inv ≫
    (reducedSingularHomologyFunctor M n).map (sphereHomOf f) ≫
      (reducedSingularHomologyTopCatSphereIso.{w} M n).hom) (ULift.up (1 : R))).down =
    (sphereIntDegree f : R)
  rw [hz, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Iso.inv_hom_id]
  have hsmul : ((sphereIntDegree f • 𝟙 M) (ULift.up (1 : R))).down =
      sphereIntDegree f • (1 : R) := rfl
  rw [hsmul, zsmul_one]

/-- **Compatibility with ring homomorphisms.** Any unital ring homomorphism `φ : R →+* S` preserves
sphere degree: `φ (sphereDegree R f) = sphereDegree S f`. -/
@[simp]
theorem map_sphereDegree {R : Type u} {S : Type u'} [Ring R] [Ring S] (φ : R →+* S) {n : ℕ}
    (f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) :
    φ (sphereDegree R f) = sphereDegree S f := by
  rw [sphereDegree_eq_intCast R f, sphereDegree_eq_intCast S f, map_intCast]

/-- Over a commutative ring `R`, any continuous self-map `f` of `TopCat.sphere.{w} n` induces
scalar multiplication `sphereDegree R f • 𝟙 _` on `H̃_n(S^n; M)`. -/
theorem reducedSingularHomologyFunctor_map_topCatSphere_eq_sphereDegree_smul
    {R : Type u} [CommRing R] {n : ℕ} (M : ModuleCat.{max w v} R)
    (f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) :
    (reducedSingularHomologyFunctor M n).map (TopCat.ofHom f) = sphereDegree R f • 𝟙 _ := by
  rw [reducedSingularHomologyFunctor_map_topCatSphere_eq_zsmul M f, sphereDegree_eq_intCast R f,
    Int.cast_smul_eq_zsmul]

/-- Over a commutative ring `R`, in positive dimension `m + 1`, any continuous self-map `f` of
`TopCat.sphere.{w} (m + 1)` induces `sphereDegree R f • 𝟙 _` on ordinary top homology
`H_{m+1}(S^{m+1}; M)`. -/
theorem singularHomologyFunctor_map_topCatSphere_eq_sphereDegree_smul
    {R : Type u} [CommRing R] (m : ℕ) (M : ModuleCat.{max w v} R)
    (f : C(TopCat.sphere.{w} (m + 1), TopCat.sphere.{w} (m + 1))) :
    ((singularHomologyFunctor (ModuleCat.{max w v} R) (m + 1)).obj M).map (TopCat.ofHom f) =
      sphereDegree R f • 𝟙 _ := by
  have h : (reducedSingularHomologyFunctor M (m + 1)).map (sphereHomOf f) =
      sphereDegree R f • 𝟙 _ :=
    reducedSingularHomologyFunctor_map_topCatSphere_eq_sphereDegree_smul M f
  let φ := (reducedSingularHomologySuccIso M m).app (TopCat.sphere.{w} (m + 1))
  have hn : (reducedSingularHomologyFunctor M (m + 1)).map (sphereHomOf f) ≫ φ.hom =
      φ.hom ≫ ((singularHomologyFunctor (ModuleCat.{max w v} R) (m + 1)).obj M).map
        (sphereHomOf f) :=
    (reducedSingularHomologySuccIso M m).hom.naturality (sphereHomOf f)
  have hinv := φ.inv ≫= hn
  rw [Iso.inv_hom_id_assoc] at hinv
  refine hinv.symm.trans ?_
  rw [h]
  ext z
  simp

end CoeffChangeLaws

end TauCeti
