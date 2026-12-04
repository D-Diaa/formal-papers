module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.NodalSmoothingCohom
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.NodalSmoothingGeneric
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import Mathlib.RingTheory.Kaehler.TensorProduct
import all PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace

/-!
# Base Change of Relative Differentials and Projective Space Tangent Cohomology

This module establishes:

1. **Base change of projective space and closed subschemes**: `projSpaceBaseChange`,
   `isPullback_projSpaceBaseChange`, `projClosedImmersion_comp_projSpaceBaseChange`, and
   `isPullback_projClosedImmersion_baseChange`.
2. **Base change of relative differentials and tangent sheaves**: `relativeDifferentialsPullbackIso`
   for any Cartesian base-change square along `Spec S ⟶ Spec R`, and `tangentSheafPullbackIso` for
   smooth schemes over `Spec R`.
3. **Vanishing of `H¹(𝒳_K, i_K^* T_{ℙʳ_K/K})`**: transfers `H¹(X, i^* T_{ℙʳ_k/k}) = 0` from the
   special fiber to the generic fiber of `Proj (formalHomogIdeal L)` via
   `subsingleton_cohomology_one_genericFiber_of_specialFiber`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace MvPolynomial
open scoped _root_.AlgebraicGeometry TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry.BrillNoetherModuli

open _root_.AlgebraicGeometry
open PaperLib.AlgebraicGeometry.BrillNoetherModuli

universe u

/-! ### Section 1: Base Change of Projective Space and Closed Subschemes -/

section ProjSpaceBaseChange

variable {R : Type u} [CommRing R] {r : ℕ}

/-- Base-change graded ring homomorphism `(R[Z] / ⊥) →+*ᵍ (S[Z] / ⊥)` induced by
`algebraMap R S`. -/
def projSpaceBaseChangeGradedHom (S : Type u) [CommRing S] [Algebra R S] (r : ℕ) :
    (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)).quotientGrading →+*ᵍ
      (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) S)).quotientGrading
  where
  toRingHom := Ideal.quotientMap
    (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) S)).toIdeal
    (MvPolynomial.map (algebraMap R S)) (by simp)
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
      ((MvPolynomial.mem_homogeneousSubmodule d _).mpr
        (((MvPolynomial.mem_homogeneousSubmodule d p).mp hp).map _))

lemma projSpaceBaseChangeGradedHom_mk (S : Type u) [CommRing S] [Algebra R S] (r : ℕ)
    (p : MvPolynomial (Fin (r + 1)) R) :
    projSpaceBaseChangeGradedHom S r
        (Ideal.Quotient.mk
          (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)).toIdeal p) =
      Ideal.Quotient.mk
        (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) S)).toIdeal
        (MvPolynomial.map (algebraMap R S) p) :=
  rfl

lemma projSpaceBaseChangeGradedHom_algebraMap (S : Type u) [CommRing S] [Algebra R S] (r : ℕ)
    (a : R) :
    projSpaceBaseChangeGradedHom S r
        (algebraMap R
          (MvPolynomial (Fin (r + 1)) R ⧸
            (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)).toIdeal) a) =
      algebraMap R
        (MvPolynomial (Fin (r + 1)) S ⧸
          (⊥ : HomogeneousIdeal
            (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) S)).toIdeal) a := by
  change Ideal.Quotient.mk
      (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) S)).toIdeal
      (MvPolynomial.map (algebraMap R S) (MvPolynomial.C a)) = _
  rw [MvPolynomial.map_C, IsScalarTower.algebraMap_apply R S]
  rfl

lemma isBaseChange_projSpaceBaseChangeGradedHom (S : Type u) [CommRing S] [Algebra R S] (r : ℕ) :
    IsBaseChange S (AlgHom.mk (R := R) (projSpaceBaseChangeGradedHom S r).toRingHom
      (projSpaceBaseChangeGradedHom_algebraMap S r)).toLinearMap := by
  let I_R : Ideal (MvPolynomial (Fin (r + 1)) R) :=
    (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)).toIdeal
  let I_S : Ideal (MvPolynomial (Fin (r + 1)) S) :=
    (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) S)).toIdeal
  let e1 := mvPolyQuotBaseChangeEquiv (R := R) S I_R
  have hbot : I_R.map (MvPolynomial.map (algebraMap R S)) = I_S := Ideal.map_bot
  let e := e1.trans (Ideal.quotientEquivAlgOfEq S hbot)
  refine IsBaseChange.of_equiv e.toLinearEquiv fun x => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change e (1 ⊗ₜ[R] Ideal.Quotient.mk I_R p) =
    Ideal.Quotient.mk I_S (MvPolynomial.map (algebraMap R S) p)
  dsimp only [e, e1]
  rw [AlgEquiv.trans_apply, mvPolyQuotBaseChangeEquiv_tmul, one_smul]
  rfl

/-- Canonical base-change morphism `ℙʳ_S ⟶ ℙʳ_R` along `R → S`. -/
def projSpaceBaseChange (S : Type u) [CommRing S] [Algebra R S] (r : ℕ) :
    projectiveSpace S r ⟶ projectiveSpace R r :=
  Proj.map (projSpaceBaseChangeGradedHom S r)
    (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange
      (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)).quotientGrading
      (projSpaceBaseChangeGradedHom S r)
      (projSpaceBaseChangeGradedHom_algebraMap S r)
      (isBaseChange_projSpaceBaseChangeGradedHom S r))

/-- Base-change morphism `Proj (S[Z]/J_S) ⟶ Proj (R[Z]/J)` along `R → S`. -/
def projBaseChangeMap (S : Type u) [CommRing S] [Algebra R S]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)) :
    Proj (baseChangeHomogIdeal S J).quotientGrading ⟶ Proj J.quotientGrading :=
  Proj.map (baseChangeQuotientGradedHom S J)
    (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange J.quotientGrading
      (baseChangeQuotientGradedHom S J) (baseChangeQuotientGradedHom_algebraMap S J)
      (isBaseChange_baseChangeQuotientGradedHom S J))

/-- The projective space base-change square is Cartesian. -/
theorem isPullback_projSpaceBaseChange (S : Type u) [CommRing S] [Algebra R S] (r : ℕ) :
    IsPullback (projSpaceBaseChange S r)
      (projectiveSpace S r ↘ Spec (.of S))
      (projectiveSpace R r ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  Proj.isPullback_map_of_isBaseChange
    (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)).quotientGrading
    (projSpaceBaseChangeGradedHom S r)
    (projSpaceBaseChangeGradedHom_algebraMap S r)
    (isBaseChange_projSpaceBaseChangeGradedHom S r)

/-- Closed immersion of `Proj (R[Z]/J)` commutes with base change to `S`. -/
@[reassoc, simp]
theorem projClosedImmersion_comp_projSpaceBaseChange (S : Type u) [CommRing S] [Algebra R S]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)) :
    projClosedImmersion (baseChangeHomogIdeal S J) ≫ projSpaceBaseChange S r =
      projBaseChangeMap S J ≫ projClosedImmersion J := by
  change Proj.map (quotientFactorGradedHom (baseChangeHomogIdeal S J)) _ ≫
      Proj.map (projSpaceBaseChangeGradedHom S r) _ =
    Proj.map (baseChangeQuotientGradedHom S J) _ ≫ Proj.map (quotientFactorGradedHom J) _
  rw [← Proj.map_comp, ← Proj.map_comp]
  refine Proj.map_congr ?_ _ _
  ext x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- The base-change square for `Proj (R[Z]/J) ↪ ℙʳ_R` along `R → S` is Cartesian. -/
theorem isPullback_projClosedImmersion_baseChange (S : Type u) [CommRing S] [Algebra R S]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)) :
    IsPullback (projClosedImmersion (baseChangeHomogIdeal S J))
      (projBaseChangeMap S J)
      (projSpaceBaseChange S r)
      (projClosedImmersion J) := by
  have houter : IsPullback (projBaseChangeMap S J)
      (Proj (baseChangeHomogIdeal S J).quotientGrading ↘ Spec (.of S))
      (Proj J.quotientGrading ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    isPullback_proj_baseChange S J
  have houter' : IsPullback
      (projClosedImmersion (baseChangeHomogIdeal S J) ≫ (projectiveSpace S r ↘ Spec (.of S)))
      (projBaseChangeMap S J)
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (projClosedImmersion J ≫ (projectiveSpace R r ↘ Spec (.of R))) := by
    rw [comp_over (projClosedImmersion (baseChangeHomogIdeal S J)) (Spec (.of S)),
      comp_over (projClosedImmersion J) (Spec (.of R))]
    exact houter.flip
  exact houter'.of_right (projClosedImmersion_comp_projSpaceBaseChange S J)
    (isPullback_projSpaceBaseChange S r).flip

@[simp]
lemma projSpaceBaseChange_preimage_basicOpen (S : Type u) [CommRing S] [Algebra R S] (r : ℕ)
    (j : Fin (r + 1)) :
    projSpaceBaseChange S r ⁻¹ᵁ projectiveSpaceBasicOpen R r j =
      projectiveSpaceBasicOpen S r j := by
  let I_R : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R) := ⊥
  let I_S : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) S) := ⊥
  change Proj.map (projSpaceBaseChangeGradedHom S r) _ ⁻¹ᵁ
      Proj.basicOpen I_R.quotientGrading (Ideal.Quotient.mk I_R.toIdeal (MvPolynomial.X j)) =
    Proj.basicOpen I_S.quotientGrading (Ideal.Quotient.mk I_S.toIdeal (MvPolynomial.X j))
  rw [Proj.map_preimage_basicOpen, projSpaceBaseChangeGradedHom_mk, MvPolynomial.map_X]

end ProjSpaceBaseChange

/-! ### Section 2: Base Change of Relative Differentials and Tangent Sheaves -/

section DifferentialsBaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
  {g : Y ⟶ X}

/-- Pushing forward the universal `S`-derivation on `Y` gives an `R`-derivation on `X` in any
commuting square over `Spec S ⟶ Spec R`. -/
def baseChangePushforwardDerivation
    (C : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    ((Scheme.Modules.pushforward g).obj (Y.relativeDifferentials S)).Derivation R where
  d {U} := ((Y.universalDerivation S).d (X := op (g ⁻¹ᵁ U.unop))).comp
    (g.app U.unop).hom.toAddMonoidHom
  d_mul a b := by
    change (Y.universalDerivation S).d (g.app _ (a * b)) =
      g.app _ a • (Y.universalDerivation S).d (g.app _ b) +
      g.app _ b • (Y.universalDerivation S).d (g.app _ a)
    rw [map_mul, (Y.universalDerivation S).d_mul]
  d_map {U V} i a := by
    change (Y.universalDerivation S).d (g.app V.unop (X.presheaf.map i a)) =
      (Y.relativeDifferentials S).val.map ((TopologicalSpace.Opens.map g.base).map i.unop).op
        ((Y.universalDerivation S).d (g.app U.unop a))
    rw [← ConcreteCategory.comp_apply, g.naturality i, ConcreteCategory.comp_apply,
      (Y.universalDerivation S).d_map]
  d_app {U} r := by
    change (Y.universalDerivation S).d
      (g.app U.unop ((X.baseRingToStructurePresheaf R).app U r)) = 0
    have hst : g.app U.unop ((X.baseRingToStructurePresheaf R).app U r) =
        (Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U.unop)) (algebraMap R S r) := by
      let _ : Algebra R Γ(X, U.unop) := ((X.baseRingToStructurePresheaf R).app U).hom.toAlgebra
      let _ : Algebra S Γ(Y, g ⁻¹ᵁ U.unop) :=
        ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U.unop))).hom.toAlgebra
      let _ : Algebra R Γ(Y, g ⁻¹ᵁ U.unop) :=
        ((g.app U.unop).hom.comp (algebraMap R Γ(X, U.unop))).toAlgebra
      have _ := Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g U.unop C
      exact IsScalarTower.algebraMap_apply R S Γ(Y, g ⁻¹ᵁ U.unop) r
    rw [hst]
    exact (Y.universalDerivation S).d_app (algebraMap R S r)

@[simp]
lemma baseChangePushforwardDerivation_d
    (C : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (U : X.Opens) (a : Γ(X, U)) :
    (baseChangePushforwardDerivation C).d (X := op U) a =
      (Y.universalDerivation S).d (X := op (g ⁻¹ᵁ U)) (g.app U a) :=
  rfl

/-- Canonical comparison morphism `g^* Ω_{X/R} ⟶ Ω_{Y/S}` in a base-change square. -/
def relativeDifferentialsPullbackHom
    (C : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    (Scheme.Modules.pullback g).obj (X.relativeDifferentials R) ⟶ Y.relativeDifferentials S :=
  ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
    ((X.relativeDifferentialsHomEquiv R _).symm (baseChangePushforwardDerivation C))

@[simp]
lemma relativeDifferentialsPullbackHom_app_pullbackSections_d
    (C : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (U : X.Opens) (a : Γ(X, U)) :
    (relativeDifferentialsPullbackHom C).app (g ⁻¹ᵁ U)
        (g.pullbackSections (X.relativeDifferentials R) U
          ((X.universalDerivation R).d (X := op U) a)) =
      (Y.universalDerivation S).d (X := op (g ⁻¹ᵁ U)) (g.app U a) := by
  have hadj : (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
        (X.relativeDifferentials R) ≫
      (Scheme.Modules.pushforward g).map (relativeDifferentialsPullbackHom C) =
      (X.relativeDifferentialsHomEquiv R _).symm (baseChangePushforwardDerivation C) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)
  have hder := congrArg (X.relativeDifferentialsHomEquiv R _) hadj
  rw [Scheme.relativeDifferentialsHomEquiv_apply, Equiv.apply_symm_apply] at hder
  have hd := PresheafOfModulesOfCommRing.Derivation.congr_d hder a
  change ((Scheme.Modules.pushforward g).map (relativeDifferentialsPullbackHom C)).app U
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
        (X.relativeDifferentials R)).app U ((X.universalDerivation R).d (X := op U) a)) = _ at hd
  have hpb : g.pullbackSections (X.relativeDifferentials R) U
        ((X.universalDerivation R).d (X := op U) a) =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (X.relativeDifferentials R)).app U
        ((X.universalDerivation R).d (X := op U) a) :=
    g.pullbackSections_apply (X.relativeDifferentials R) U _
  rw [hpb]
  exact hd

theorem isIso_relativeDifferentialsPullbackHom
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    IsIso (relativeDifferentialsPullbackHom H.toCommSq) := by
  have _ : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have hcov : ⨆ U : X.affineOpens, g ⁻¹ᵁ U.val = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hgy : g y ∈ ⨆ U : X.affineOpens, U.val := by
      rw [iSup_affineOpens_eq_top X]; trivial
    obtain ⟨U, hU⟩ := Opens.mem_iSup.mp hgy
    exact Opens.mem_iSup.mpr ⟨U, hU⟩
  refine Scheme.Modules.Hom.isIso_of_bijective_app (relativeDifferentialsPullbackHom H.toCommSq)
    (U := fun U : X.affineOpens => g ⁻¹ᵁ U.val) (fun U => U.property.preimage g) hcov fun U => ?_
  have hV : IsAffineOpen (g ⁻¹ᵁ U.val) := U.property.preimage g
  let _ : Algebra R Γ(X, U.val) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  let _ : Algebra S Γ(Y, g ⁻¹ᵁ U.val) :=
    ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U.val))).hom.toAlgebra
  let _ : Algebra Γ(X, U.val) Γ(Y, g ⁻¹ᵁ U.val) := (g.app U.val).hom.toAlgebra
  let _ : Algebra R Γ(Y, g ⁻¹ᵁ U.val) :=
    ((g.app U.val).hom.comp (algebraMap R Γ(X, U.val))).toAlgebra
  have _ : IsScalarTower R Γ(X, U.val) Γ(Y, g ⁻¹ᵁ U.val) := .of_algebraMap_eq' rfl
  have _ := Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g U.val H.toCommSq
  have _ : Algebra.IsPushout R S Γ(X, U.val) Γ(Y, g ⁻¹ᵁ U.val) :=
    CommRingCat.isPushout_iff_isPushout.mp
      (Scheme.isPushout_baseRingToStructurePresheaf_of_isAffineOpen H U.property)
  let ePull : Γ(Y, g ⁻¹ᵁ U.val) ⊗[Γ(X, U.val)] Γ(X.relativeDifferentials R, U.val) ≃ₗ[
        Γ(Y, g ⁻¹ᵁ U.val)]
      Γ((Scheme.Modules.pullback g).obj (X.relativeDifferentials R), g ⁻¹ᵁ U.val) :=
    g.pullbackSectionsEquiv (X.relativeDifferentials R) U.property hV
  let eΩX : Ω[Γ(X, U.val)⁄R] ≃ₗ[Γ(X, U.val)] Γ(X.relativeDifferentials R, U.val) :=
    relativeDifferentialsSectionsEquiv R X U
  let eΩY : Ω[Γ(Y, g ⁻¹ᵁ U.val)⁄S] ≃ₗ[Γ(Y, g ⁻¹ᵁ U.val)]
      Γ(Y.relativeDifferentials S, g ⁻¹ᵁ U.val) :=
    relativeDifferentialsSectionsEquiv S Y ⟨g ⁻¹ᵁ U.val, hV⟩
  let eTens : Γ(Y, g ⁻¹ᵁ U.val) ⊗[Γ(X, U.val)] Ω[Γ(X, U.val)⁄R] ≃ₗ[Γ(Y, g ⁻¹ᵁ U.val)]
      Γ((Scheme.Modules.pullback g).obj (X.relativeDifferentials R), g ⁻¹ᵁ U.val) :=
    (LinearEquiv.baseChange Γ(X, U.val) Γ(Y, g ⁻¹ᵁ U.val) _ _ eΩX).trans ePull
  let φV : Γ((Scheme.Modules.pullback g).obj (X.relativeDifferentials R), g ⁻¹ᵁ U.val) →ₗ[
        Γ(Y, g ⁻¹ᵁ U.val)]
      Γ(Y.relativeDifferentials S, g ⁻¹ᵁ U.val) :=
    ((relativeDifferentialsPullbackHom H.toCommSq).val.app (op (g ⁻¹ᵁ U.val))).hom
  have heq : eΩY.symm.toLinearMap.comp (φV.comp eTens.toLinearMap) =
      (KaehlerDifferential.tensorKaehlerEquiv R S Γ(X, U.val) Γ(Y, g ⁻¹ᵁ U.val)).toLinearMap := by
    apply LinearMap.ext
    intro t
    refine TensorProduct.inductionOn t (fun b ω => ?_) (fun x y hx hy => by
      simp only [map_add, hx, hy])
    have htmul : b ⊗ₜ[Γ(X, U.val)] ω = b • ((1 : Γ(Y, g ⁻¹ᵁ U.val)) ⊗ₜ[Γ(X, U.val)] ω) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [htmul, map_smul, map_smul]
    congr 1
    have hω : ω ∈ Submodule.span Γ(X, U.val) (Set.range (KaehlerDifferential.D R Γ(X, U.val))) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction (p := fun ω _ =>
      eΩY.symm (φV (eTens ((1 : Γ(Y, g ⁻¹ᵁ U.val)) ⊗ₜ[Γ(X, U.val)] ω))) =
        KaehlerDifferential.tensorKaehlerEquiv R S Γ(X, U.val) Γ(Y, g ⁻¹ᵁ U.val)
          ((1 : Γ(Y, g ⁻¹ᵁ U.val)) ⊗ₜ[Γ(X, U.val)] ω)) ?_ (by simp)
      (fun x y _ _ hx hy => by simp only [TensorProduct.tmul_add, map_add, hx, hy])
      (fun c x _ hx => by
        have hsm : (1 : Γ(Y, g ⁻¹ᵁ U.val)) ⊗ₜ[Γ(X, U.val)] (c • x) =
            (algebraMap Γ(X, U.val) Γ(Y, g ⁻¹ᵁ U.val) c) •
              ((1 : Γ(Y, g ⁻¹ᵁ U.val)) ⊗ₜ[Γ(X, U.val)] x) := by
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
            TensorProduct.smul_tmul', smul_eq_mul]
        rw [hsm, map_smul, map_smul, map_smul, map_smul, hx]) hω
    rintro _ ⟨a, rfl⟩
    rw [KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul]
    apply eΩY.injective
    rw [LinearEquiv.apply_symm_apply, relativeDifferentialsSectionsEquiv_D]
    have hepull : ePull ((1 : Γ(Y, g ⁻¹ᵁ U.val)) ⊗ₜ[Γ(X, U.val)]
          eΩX (KaehlerDifferential.D R Γ(X, U.val) a)) =
        g.pullbackSections (X.relativeDifferentials R) U.val
          ((X.universalDerivation R).d (X := op U.val) a) := by
      rw [relativeDifferentialsSectionsEquiv_D]
      exact g.pullbackSectionsEquiv_one_tmul (X.relativeDifferentials R) U.property hV _
    change φV (ePull ((1 : Γ(Y, g ⁻¹ᵁ U.val)) ⊗ₜ[Γ(X, U.val)]
      eΩX (KaehlerDifferential.D R Γ(X, U.val) a))) = _
    rw [hepull]
    exact relativeDifferentialsPullbackHom_app_pullbackSections_d H.toCommSq U.val a
  have hbij : Function.Bijective (eΩY.symm ∘ φV ∘ eTens) := by
    have hfun : (eΩY.symm ∘ φV ∘ eTens) =
        KaehlerDifferential.tensorKaehlerEquiv R S Γ(X, U.val) Γ(Y, g ⁻¹ᵁ U.val) :=
      congrArg DFunLike.coe heq
    rw [hfun]
    exact (KaehlerDifferential.tensorKaehlerEquiv R S Γ(X, U.val) Γ(Y, g ⁻¹ᵁ U.val)).bijective
  have hbij1 : Function.Bijective (φV ∘ eTens) :=
    (Function.Bijective.of_comp_iff' eΩY.symm.bijective _).mp hbij
  exact (Function.Bijective.of_comp_iff φV eTens.bijective).mp hbij1

/-- **Base change of relative differentials**: `g^* Ω_{X/R} ≅ Ω_{Y/S}` for any Cartesian
base-change square over `Spec S ⟶ Spec R`. -/
def relativeDifferentialsPullbackIso
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    (Scheme.Modules.pullback g).obj (X.relativeDifferentials R) ≅ Y.relativeDifferentials S :=
  have _ : IsIso (relativeDifferentialsPullbackHom H.toCommSq) :=
    isIso_relativeDifferentialsPullbackHom H
  asIso (relativeDifferentialsPullbackHom H.toCommSq)

@[simp]
lemma relativeDifferentialsPullbackIso_hom
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    (relativeDifferentialsPullbackIso H).hom = relativeDifferentialsPullbackHom H.toCommSq :=
  rfl

/-- **Base change of tangent sheaves** for smooth schemes: `g^* T_{X/R} ≅ T_{Y/S}`. -/
def tangentSheafPullbackIso [Smooth (X ↘ Spec (.of R))]
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    (Scheme.Modules.pullback g).obj (X.tangentSheaf R) ≅ Y.tangentSheaf S :=
  have _ : Smooth (Y ↘ Spec (.of S)) := MorphismProperty.of_isPullback H inferInstance
  let ΩX : FiniteLocallyFreeSheaf X := FiniteLocallyFreeSheaf.relativeDifferentials R X
  let ΩY : FiniteLocallyFreeSheaf Y := FiniteLocallyFreeSheaf.relativeDifferentials S Y
  have hΩX : ΩX.obj = X.relativeDifferentials R :=
    FiniteLocallyFreeSheaf.relativeDifferentials_obj R X
  have hΩY : ΩY.obj = Y.relativeDifferentials S :=
    FiniteLocallyFreeSheaf.relativeDifferentials_obj S Y
  let eΩ : (FiniteLocallyFreeSheaf.pullback g).obj ΩX ≅ ΩY :=
    ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g ΩX) ≪≫
      (Scheme.Modules.pullback g).mapIso (eqToIso hΩX) ≪≫
      relativeDifferentialsPullbackIso H ≪≫ (eqToIso hΩY).symm)
  let eDual : (FiniteLocallyFreeSheaf.pullback g).obj (FiniteLocallyFreeSheaf.dual ΩX) ≅
      FiniteLocallyFreeSheaf.dual ΩY :=
    FiniteLocallyFreeSheaf.pullbackDualIso g ΩX ≪≫
      FiniteLocallyFreeSheaf.dualFunctor.mapIso eΩ.symm.op
  have hTX : (FiniteLocallyFreeSheaf.dual ΩX).obj = X.tangentSheaf R := by
    rw [FiniteLocallyFreeSheaf.dual_obj, hΩX, Scheme.tangentSheaf_def]
  have hTY : (FiniteLocallyFreeSheaf.dual ΩY).obj = Y.tangentSheaf S := by
    rw [FiniteLocallyFreeSheaf.dual_obj, hΩY, Scheme.tangentSheaf_def]
  (Scheme.Modules.pullback g).mapIso (eqToIso hTX).symm ≪≫
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g (FiniteLocallyFreeSheaf.dual ΩX))).symm ≪≫
    (ObjectProperty.ι _).mapIso eDual ≪≫ eqToIso hTY

end DifferentialsBaseChange

section ProjSpaceTangent

variable {R : Type u} [CommRing R] {r : ℕ}

/-- Base-change isomorphism for the tangent sheaf of projective space:
`(projSpaceBaseChange S r)^* T_{ℙʳ_R/R} ≅ T_{ℙʳ_S/S}`. -/
def projSpaceTangentBaseChangeIso (S : Type u) [CommRing S] [Algebra R S] (r : ℕ) :
    (Scheme.Modules.pullback (projSpaceBaseChange S r)).obj
        ((projectiveSpace R r).tangentSheaf R) ≅
      (projectiveSpace S r).tangentSheaf S :=
  have _ : Smooth (projectiveSpace R r ↘ Spec (.of R)) := smooth_projectiveSpace R r
  tangentSheafPullbackIso (isPullback_projSpaceBaseChange S r)

/-- Pullback of `T_{ℙʳ_R/R}` to `Proj (R[Z]/J)` commutes with base change along `R → S`. -/
def projPullbackTangentBaseChangeIso (S : Type u) [CommRing S] [Algebra R S]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)) :
    (Scheme.Modules.pullback (projBaseChangeMap S J)).obj
        ((Scheme.Modules.pullback (projClosedImmersion J)).obj
          ((projectiveSpace R r).tangentSheaf R)) ≅
      (Scheme.Modules.pullback (projClosedImmersion (baseChangeHomogIdeal S J))).obj
        ((projectiveSpace S r).tangentSheaf S) :=
  (Scheme.Modules.pullbackComp (projBaseChangeMap S J) (projClosedImmersion J)).app _ ≪≫
    (Scheme.Modules.pullbackCongr (projClosedImmersion_comp_projSpaceBaseChange S J).symm).app _ ≪≫
    ((Scheme.Modules.pullbackComp (projClosedImmersion (baseChangeHomogIdeal S J))
      (projSpaceBaseChange S r)).app _).symm ≪≫
    (Scheme.Modules.pullback (projClosedImmersion (baseChangeHomogIdeal S J))).mapIso
      (projSpaceTangentBaseChangeIso S r)

end ProjSpaceTangent

/-! ### Section 3: Vanishing of `H¹(𝒳_K, i_K^* T_{ℙʳ_K/K})` -/

section TangentCohomologyVanishing

theorem subsingleton_cohomology_one_pullback_of_iso_over {k : Type u} [Field k]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (e : Y ≅ X)
    (he : e.hom ≫ (X ↘ Spec (.of k)) = (Y ↘ Spec (.of k)))
    (M : X.Modules) [M.IsQuasicoherent]
    (h1 : Subsingleton (Scheme.Modules.Cohomology M 1)) :
    Subsingleton (Scheme.Modules.Cohomology ((Scheme.Modules.pullback e.hom).obj M) 1) := by
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have _ : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of k))
  have hpb_e : IsPullback e.hom (Y ↘ Spec (.of k)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
    simpa only [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id] using
      IsPullback.of_horiz_isIso (fst := e.hom) (snd := Y ↘ Spec (.of k))
        (f := X ↘ Spec (.of k)) (g := 𝟙 (Spec (.of k)))
        ⟨by rw [Category.comp_id]; exact he⟩
  have hsub_tens : Subsingleton (k ⊗[k] Scheme.Modules.Cohomology M 1) :=
    (TensorProduct.lid k (Scheme.Modules.Cohomology M 1)).toEquiv.subsingleton_congr.mpr h1
  exact (cohomologyBaseChangeLinearEquiv hpb_e M 1).toEquiv.subsingleton_congr.mp hsub_tens

theorem subsingleton_cohomology_one_of_pullbacks
    {k : Type u} [Field k]
    {𝒳 𝒳₀ 𝒳_K : Scheme.{u}}
    [𝒳.Over (Spec (.of (PowerSeries k)))]
    [𝒳₀.Over (Spec (.of k))]
    [𝒳_K.Over (Spec (.of (FractionRing (PowerSeries k))))]
    [IsProper (𝒳 ↘ Spec (.of (PowerSeries k)))]
    {g₀ : 𝒳₀ ⟶ 𝒳}
    (H₀ : let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
      IsPullback g₀ (𝒳₀ ↘ Spec (.of k)) (𝒳 ↘ Spec (.of (PowerSeries k)))
        (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) k))))
    {g_K : 𝒳_K ⟶ 𝒳}
    (H_K : IsPullback g_K (𝒳_K ↘ Spec (.of (FractionRing (PowerSeries k))))
      (𝒳 ↘ Spec (.of (PowerSeries k)))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (PowerSeries k) (FractionRing (PowerSeries k))))))
    {U V : 𝒳.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (M : 𝒳.Modules) [M.IsQuasicoherent]
    (M₀ : 𝒳₀.Modules) (M_K : 𝒳_K.Modules)
    (e₀ : (Scheme.Modules.pullback g₀).obj M ≅ M₀)
    (e_K : (Scheme.Modules.pullback g_K).obj M ≅ M_K)
    [Module.Finite (PowerSeries k) (Scheme.Modules.Cohomology M 1)]
    (h0 : Subsingleton (Scheme.Modules.Cohomology M₀ 1)) :
    Subsingleton (Scheme.Modules.Cohomology M_K 1) := by
  let R := PowerSeries k
  let K := FractionRing R
  let π : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  have _ : IsSeparated (terminal.from 𝒳) := by rw [← terminal.comp_from π]; infer_instance
  have hInter : IsAffineOpen (U ⊓ V) := hU.inf hV
  have h0' : Subsingleton (Scheme.Modules.Cohomology ((Scheme.Modules.pullback g₀).obj M) 1) :=
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso k e₀ 1).toEquiv.subsingleton_congr.mpr h0
  let _ : Algebra R k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  have hK' := (subsingleton_cohomology_one_genericFiber_of_specialFiber
    (powerSeriesQuotMaximalEquiv k) H₀ H_K M hU hV hInter hUV h0').2
  exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso K e_K 1).toEquiv.subsingleton_congr.mp hK'

/-- Vanishing of `H¹(𝒳_K, i_K^* T_{ℙʳ_K/K})` for any abstract homogeneous ideal `J` over `k⟦t⟧`
with two-chart cover and special fiber isomorphic to an unobstructed projective curve
`i : X ↪ ℙʳ_k`. -/
theorem subsingleton_cohomology_one_pullback_projSpaceTangent_of_ideal
    {k : Type u} [Field k] {r : ℕ}
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (i : X ⟶ projectiveSpace k r) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (hT : Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback i).obj ((projectiveSpace k r).tangentSheaf k)) 1))
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) (PowerSeries k)))
    (hcov_X :
      Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0)) ⊔
        Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 1)) = ⊤)
    (hker_eq :
      let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
      (projClosedImmersion (baseChangeHomogIdeal k J)).ker = i.ker) :
    let K := FractionRing (PowerSeries k)
    let J_K := baseChangeHomogIdeal K J
    Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback (projClosedImmersion J_K)).obj
        ((projectiveSpace K r).tangentSheaf K)) 1) := by
  intro K J_K
  let R := PowerSeries k
  let J₀ := @baseChangeHomogIdeal R _ r k _ (PowerSeries.constantCoeff (R := k)).toAlgebra J
  let 𝒳 := Proj J.quotientGrading
  let 𝒳₀ := Proj J₀.quotientGrading
  let lift_hom : 𝒳₀ ⟶ X := IsClosedImmersion.lift i (projClosedImmersion J₀) hker_eq.symm.le
  have _ : IsIso lift_hom := IsClosedImmersion.isIso_lift i (projClosedImmersion J₀) hker_eq.symm
  let e_proj : 𝒳₀ ≅ X := asIso lift_hom
  have he_proj_i : e_proj.hom ≫ i = projClosedImmersion J₀ :=
    IsClosedImmersion.lift_fac i (projClosedImmersion J₀) hker_eq.symm.le
  have he_proj_over : e_proj.hom ≫ (X ↘ Spec (.of k)) = (𝒳₀ ↘ Spec (.of k)) := by
    rw [← comp_over i (Spec (.of k)), ← Category.assoc, he_proj_i,
      comp_over (projClosedImmersion J₀) (Spec (.of k))]
  have _ : Smooth (projectiveSpace R r ↘ Spec (.of R)) := smooth_projectiveSpace R r
  have _ : Smooth (projectiveSpace k r ↘ Spec (.of k)) := smooth_projectiveSpace k r
  let T_PR : FiniteLocallyFreeSheaf (projectiveSpace R r) :=
    FiniteLocallyFreeSheaf.dual
      (FiniteLocallyFreeSheaf.relativeDifferentials R (projectiveSpace R r))
  let T_Pk : FiniteLocallyFreeSheaf (projectiveSpace k r) :=
    FiniteLocallyFreeSheaf.dual
      (FiniteLocallyFreeSheaf.relativeDifferentials k (projectiveSpace k r))
  have hT_PR : T_PR.obj = (projectiveSpace R r).tangentSheaf R := by
    rw [FiniteLocallyFreeSheaf.dual_obj, FiniteLocallyFreeSheaf.relativeDifferentials_obj,
      Scheme.tangentSheaf_def]
  have hT_Pk : T_Pk.obj = (projectiveSpace k r).tangentSheaf k := by
    rw [FiniteLocallyFreeSheaf.dual_obj, FiniteLocallyFreeSheaf.relativeDifferentials_obj,
      Scheme.tangentSheaf_def]
  let M_T : 𝒳.Modules := (Scheme.Modules.pullback (projClosedImmersion J)).obj
    ((projectiveSpace R r).tangentSheaf R)
  have hMT_eq : ((FiniteLocallyFreeSheaf.pullback (projClosedImmersion J)).obj T_PR).obj = M_T := by
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj, hT_PR]
  have hMT_flf : Scheme.Modules.isFiniteLocallyFree 𝒳 M_T :=
    hMT_eq ▸ ((FiniteLocallyFreeSheaf.pullback (projClosedImmersion J)).obj T_PR).property
  have _ : M_T.IsQuasicoherent :=
    let F : _root_.SheafOfModules 𝒳.ringCatSheaf := M_T
    have _ : F.IsLocallyFree := hMT_flf.1
    inferInstanceAs F.IsQuasicoherent
  have _ : M_T.IsFiniteType :=
    let F : _root_.SheafOfModules 𝒳.ringCatSheaf := M_T
    have _ : F.IsFinitePresentation := hMT_flf.2
    inferInstanceAs F.IsFiniteType
  have hMi_eq : ((FiniteLocallyFreeSheaf.pullback i).obj T_Pk).obj =
      (Scheme.Modules.pullback i).obj ((projectiveSpace k r).tangentSheaf k) := by
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj, hT_Pk]
  have hMi_flf : Scheme.Modules.isFiniteLocallyFree X
      ((Scheme.Modules.pullback i).obj ((projectiveSpace k r).tangentSheaf k)) :=
    hMi_eq ▸ ((FiniteLocallyFreeSheaf.pullback i).obj T_Pk).property
  have _ :
      ((Scheme.Modules.pullback i).obj
        ((projectiveSpace k r).tangentSheaf k)).IsQuasicoherent :=
    let F : _root_.SheafOfModules X.ringCatSheaf :=
      (Scheme.Modules.pullback i).obj ((projectiveSpace k r).tangentSheaf k)
    have _ : F.IsLocallyFree := hMi_flf.1
    inferInstanceAs F.IsQuasicoherent
  have _ : Module.Finite R (Scheme.Modules.Cohomology M_T 1) :=
    moduleFinite_cohomology_proj J M_T 1
  have hU : IsAffineOpen
      (Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0))) :=
    Proj.isAffineOpen_basicOpen J.quotientGrading _ (J.mk_X_mem_quotientGrading 0) one_pos
  have hV : IsAffineOpen
      (Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 1))) :=
    Proj.isAffineOpen_basicOpen J.quotientGrading _ (J.mk_X_mem_quotientGrading 1) one_pos
  have hsub_e : Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback e_proj.hom).obj
        ((Scheme.Modules.pullback i).obj ((projectiveSpace k r).tangentSheaf k))) 1) :=
    subsingleton_cohomology_one_pullback_of_iso_over e_proj he_proj_over _ hT
  let eIso0 : (Scheme.Modules.pullback e_proj.hom).obj
        ((Scheme.Modules.pullback i).obj ((projectiveSpace k r).tangentSheaf k)) ≅
      (Scheme.Modules.pullback (projClosedImmersion J₀)).obj
        ((projectiveSpace k r).tangentSheaf k) :=
    (Scheme.Modules.pullbackComp e_proj.hom i).app _ ≪≫
      (Scheme.Modules.pullbackCongr he_proj_i).app _
  have hsub₀ : Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback (projClosedImmersion J₀)).obj
        ((projectiveSpace k r).tangentSheaf k)) 1) :=
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso k eIso0 1).toEquiv.subsingleton_congr.mp hsub_e
  let eBC0 := @projPullbackTangentBaseChangeIso R _ r k _
    (PowerSeries.constantCoeff (R := k)).toAlgebra J
  let eBCK := projPullbackTangentBaseChangeIso K J
  exact subsingleton_cohomology_one_of_pullbacks
    (@isPullback_proj_baseChange R _ r k _ (PowerSeries.constantCoeff (R := k)).toAlgebra J)
    (isPullback_proj_baseChange K J) hU hV hcov_X M_T _ _ eBC0 eBCK hsub₀

/-- **Pillar 5b-1**: `H¹(𝒳_K, i_K^* T_{ℙʳ_K/K}) = 0` for the algebraized deformation
`Proj (formalHomogIdeal L)`. -/
theorem subsingleton_cohomology_one_pullback_projSpaceTangent_genericFiber
    {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (i : X ⟶ projectiveSpace k r) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (hcov :
      let Sf := (projectiveSpaceUniversalFamily k r).pullback i
      Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0) ⊔
        Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 1) = ⊤)
    (hT : Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback i).obj ((projectiveSpace k r).tangentSheaf k)) 1))
    {ξ₀ : (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
        ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
        ((projectiveSpaceUniversalFamily k r).pullback i).sections 0)).Cotangent →ₗ[_] _}
    {ξ₁ : (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
        ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
        ((projectiveSpaceUniversalFamily k r).pullback i).sections 1)).Cotangent →ₗ[_] _}
    (L : GluedFormalCurveLift _ _ ξ₀ ξ₁) :
    let K := FractionRing (PowerSeries k)
    let J_K := baseChangeHomogIdeal K (formalHomogIdeal L)
    Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback (projClosedImmersion J_K)).obj
        ((projectiveSpace K r).tangentSheaf K)) 1) := by
  have hcov_X := (formalCurveAlgebraization i hcov L).2.2.2.2.2.1
  exact subsingleton_cohomology_one_pullback_projSpaceTangent_of_ideal i hT (formalHomogIdeal L)
    hcov_X (specialFiber_projClosedImmersion_ker_eq i hcov L)

end TangentCohomologyVanishing

end TauCeti.AlgebraicGeometry.BrillNoetherModuli
