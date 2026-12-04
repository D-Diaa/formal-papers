/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivForgetBridge
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import TauCeti.AlgebraicGeometry.Sites.EtaleSepClosed
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Projective-Space Model Comparison, Monoidal Scaling, and Étale-Local `Ext` Vanishing

Following A. Grothendieck (EGA II; SGA 4, Exposé VIII) and P. Deligne (SGA 4½, 1977), we compare
the polynomial and symmetric-algebra models of $\mathbb{P}^{N-1}_R$, establish monoidal scaling
endomorphisms `scaleBy f M` on braided monoidal abelian categories, and prove that every
positive-degree étale `Ext` class on a base scheme vanishes on an étale neighborhood of any
geometric point. All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.MonoidalCategory
  Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal CategoryTheory.Abelian
  Opposite Additive AlgebraicGeometry Scheme TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Scheme
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleBaseChange
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivForgetBridge
open scoped TensorProduct ZeroObject PaperLib

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.ProjModelComp

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev Ab := AddCommGrpCat.{u}
private abbrev S2P := @sheafToPresheaf
private abbrev MMod (n : ℕ) := ModuleCat.{u} (ZModLift.{u} n)

private lemma sh_ext {C A : Type*} [Category* C] [Category* A] {J : GrothendieckTopology C}
    {F G : Sheaf J A} {f g : F ⟶ G} (h : ∀ U, f.hom.app U = g.hom.app U) : f = g :=
  ObjectProperty.hom_ext (Presheaf.IsSheaf J) (NatTrans.ext (funext h))

/-! ### 1. Polynomial vs. Symmetric-Algebra Model Comparison for $\mathbb{P}^{N-1}_R$ -/

section ModelComparison

variable (R : Type u) [CommRing R] (N : ℕ)

/-- Graded ring isomorphism `Sym_R(R^N) →+*ᵍ R[X_0, ..., X_{N-1}]` induced by the standard basis. -/
@[expose] def symToMvGraded :
    projSpaceGrading R N →+*ᵍ MvPolynomial.homogeneousSubmodule (Fin N) R where
  toRingHom := (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin N))).toRingHom
  map_mem {d x} hx := (MvPolynomial.mem_homogeneousSubmodule d _).mpr <|
    (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R (Fin N → R)
      (Pi.basisFun R (Fin N)) d x).mpr hx

/-- Inverse graded ring isomorphism `R[X_0, ..., X_{N-1}] →+*ᵍ Sym_R(R^N)`. -/
@[expose] def mvToSymGraded :
    MvPolynomial.homogeneousSubmodule (Fin N) R →+*ᵍ projSpaceGrading R N where
  toRingHom := (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin N))).symm.toRingHom
  map_mem {d p} hp := (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R (Fin N → R)
      (Pi.basisFun R (Fin N)) d _).mp <| by
    have hp' : p.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d p).mp hp
    change ((SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin N)))
      ((SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin N))).symm p)).IsHomogeneous d
    rwa [AlgEquiv.apply_symm_apply]

private lemma symToMvGraded_apply_ι (i : Fin N) :
    symToMvGraded R N (SymmetricAlgebra.ι R (Fin N → R) (Pi.single i 1)) = MvPolynomial.X i := by
  change SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin N))
    (SymmetricAlgebra.ι R (Fin N → R) (Pi.single i 1)) = MvPolynomial.X i
  rw [SymmetricAlgebra.equivMvPolynomial_ι]
  have hsingle : Pi.single i (1 : R) = Pi.basisFun R (Fin N) i := by
    ext j; simp [Pi.basisFun_apply, Pi.single_apply]
  rw [hsingle, Module.Basis.constr_basis]

/-- Canonical scheme isomorphism `mvProjSpace R N ≅ projSpaceScheme R N` comparing polynomial and
symmetric-algebra models of $\mathbb{P}^{N-1}_R$. -/
@[expose] def mvProjSpaceIsoProjSpaceScheme : mvProjSpace R N ≅ projSpaceScheme R N :=
  Proj.mapIso (symToMvGraded R N) (mvToSymGraded R N)
    (fun p ↦ show (symToMvGraded R N) ((mvToSymGraded R N) p) = p from
      (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin N))).apply_symm_apply p)
    (fun x ↦ show (mvToSymGraded R N) ((symToMvGraded R N) x) = x from
      (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin N))).symm_apply_apply x)

@[reassoc (attr := simp)]
theorem mvProjSpaceIsoProjSpaceScheme_hom_toSpec :
    (mvProjSpaceIsoProjSpaceScheme R N).hom ≫ projSpaceToSpec R N = mvProjToSpec R N := by
  change (mvProjSpaceIsoProjSpaceScheme R N).hom ≫
      TauCeti.SymmetricAlgebra.projToSpec R (Fin N → R) =
    Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin N) R)
  rw [← Proj.toSpecCoeff_homogeneousSubmodule R (Fin N → R), mvProjSpaceIsoProjSpaceScheme,
    Proj.mapIso_hom, Proj.toSpecCoeff_def, Proj.toSpecCoeff_def,
    Proj.map_toSpecZero_assoc, ← Spec.map_comp]
  congr 1; congr 1; apply CommRingCat.hom_ext
  refine RingHom.ext fun r ↦ Subtype.ext ?_
  change (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin N))) (algebraMap R _ r) = _
  rw [AlgEquiv.commutes]; rfl

/-- Canonical scheme isomorphism `mvProjSpace R N ≅ projSpaceOver (Spec (.of R)) N` over
`Spec R`. -/
@[expose] def mvProjSpaceIsoProjSpaceOver :
    mvProjSpace R N ≅ projSpaceOver (Spec (.of R)) N :=
  mvProjSpaceIsoProjSpaceScheme R N ≪≫ projSpaceSchemeIsoOver R N

@[reassoc (attr := simp)]
theorem mvProjSpaceIsoProjSpaceOver_hom_proj :
    (mvProjSpaceIsoProjSpaceOver R N).hom ≫ projSpaceProj (Spec (.of R)) N = mvProjToSpec R N := by
  rw [mvProjSpaceIsoProjSpaceOver, Iso.trans_hom, assoc, projSpaceSchemeIsoOver_hom_proj,
    mvProjSpaceIsoProjSpaceScheme_hom_toSpec]

private lemma uliftInt_ringHom_ext {A : Type u} [CommRing A] {f g : ULift.{u} ℤ →+* A} :
    f = g := by
  ext ⟨z⟩
  have h1 : (⟨z⟩ : ULift.{u} ℤ) = (z : ULift.{u} ℤ) := rfl
  rw [h1, map_intCast, map_intCast]

private lemma symULiftZ_ringHom_ext {A : Type u} [CommRing A]
    {f g : SymmetricAlgebra (ULift.{u} ℤ) (Fin N → ULift.{u} ℤ) →+* A}
    (hι : ∀ j : Fin N,
      f (SymmetricAlgebra.ι (ULift.{u} ℤ) (Fin N → ULift.{u} ℤ) (Pi.single j 1)) =
      g (SymmetricAlgebra.ι (ULift.{u} ℤ) (Fin N → ULift.{u} ℤ) (Pi.single j 1))) :
    f = g := by
  let e := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun (ULift.{u} ℤ) (Fin N))
  have hcomp : f.comp e.symm.toRingHom = g.comp e.symm.toRingHom :=
    MvPolynomial.ringHom_ext (fun z ↦ by
      change f (e.symm (algebraMap (ULift.{u} ℤ) (MvPolynomial (Fin N) (ULift.{u} ℤ)) z)) =
        g (e.symm (algebraMap (ULift.{u} ℤ) (MvPolynomial (Fin N) (ULift.{u} ℤ)) z))
      rw [AlgEquiv.commutes]
      exact RingHom.congr_fun
        (uliftInt_ringHom_ext
          (f := f.comp (algebraMap (ULift.{u} ℤ)
            (SymmetricAlgebra (ULift.{u} ℤ) (Fin N → ULift.{u} ℤ))))
          (g := g.comp (algebraMap (ULift.{u} ℤ)
            (SymmetricAlgebra (ULift.{u} ℤ) (Fin N → ULift.{u} ℤ))))) z)
      fun j ↦ by
        have hsingle : e (SymmetricAlgebra.ι (ULift.{u} ℤ) (Fin N → ULift.{u} ℤ)
            (Pi.single j 1)) = MvPolynomial.X j := symToMvGraded_apply_ι (ULift.{u} ℤ) N j
        change f (e.symm (MvPolynomial.X j)) = g (e.symm (MvPolynomial.X j))
        rw [← hsingle, e.symm_apply_apply]; exact hι j
  refine RingHom.ext fun x ↦ ?_
  have hx : f (e.symm (e x)) = g (e.symm (e x)) := RingHom.congr_fun hcomp (e x)
  rwa [e.symm_apply_apply] at hx

private def mvToZGraded (S : Type u) [CommRing S] (N : ℕ) :
    projSpaceGrading (ULift.{u} ℤ) N →+*ᵍ MvPolynomial.homogeneousSubmodule (Fin N) S :=
  let _ := uliftIntAlgebra S
  (symToMvGraded S N).comp <|
    (SymmetricAlgebra.gradedMap S (projSpaceVecBaseChangeEquiv S N).symm.toLinearMap).comp <|
      (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom
        (R := ULift.{u} ℤ) (S := S) (M := Fin N → ULift.{u} ℤ)).toGradedRingHom.comp
        (TauCeti.GradedAlgebra.baseChangeMap S (projSpaceGrading (ULift.{u} ℤ) N))

private lemma irrel_mvToZGraded (S : Type u) [CommRing S] (N : ℕ) :
    HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin N) S) ≤
      (HomogeneousIdeal.irrelevant (projSpaceGrading (ULift.{u} ℤ) N)).map (mvToZGraded S N) := by
  let _ := uliftIntAlgebra S
  have h1 := HomogeneousIdeal.irrelevant_le_map_baseChangeMap S
    (projSpaceGrading (ULift.{u} ℤ) N)
  have h2 := HomogeneousIdeal.irrelevant_le_map_of_surjective
    (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom
      (R := ULift.{u} ℤ) (S := S) (M := Fin N → ULift.{u} ℤ)).toGradedRingHom
    (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom_rightInverse
      (R := ULift.{u} ℤ) (S := S) (M := Fin N → ULift.{u} ℤ)).surjective
  have h3 := HomogeneousIdeal.irrelevant_le_map_of_surjective
    (SymmetricAlgebra.gradedMap S (projSpaceVecBaseChangeEquiv S N).symm.toLinearMap)
    (by
      simpa only [Function.Surjective, SymmetricAlgebra.gradedMap_apply] using
        (SymmetricAlgebra.map_surjective S
          (projSpaceVecBaseChangeEquiv S N).symm.toLinearMap
          (projSpaceVecBaseChangeEquiv S N).symm.surjective))
  have h4 := HomogeneousIdeal.irrelevant_le_map_of_surjective
    (symToMvGraded S N)
    (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun S (Fin N))).surjective
  exact h4.trans ((HomogeneousIdeal.map_mono _ h3).trans
    ((HomogeneousIdeal.map_comp _ _).symm.le.trans
      ((HomogeneousIdeal.map_mono _ h2).trans
        ((HomogeneousIdeal.map_comp _ _).symm.le.trans
          ((HomogeneousIdeal.map_mono _ h1).trans
            (HomogeneousIdeal.map_comp _ _).symm.le)))))

private lemma mvProjSpaceIsoProjSpaceOver_toZ (S : Type u) [CommRing S] (N : ℕ) :
    (mvProjSpaceIsoProjSpaceOver S N).hom ≫ projSpaceToZ (Spec (.of S)) N =
      Proj.map (mvToZGraded S N) (irrel_mvToZGraded S N) := by
  let _ := uliftIntAlgebra S
  have hSch : (projSpaceSchemeIsoOver S N).hom ≫ projSpaceToZ (Spec (.of S)) N =
      (Proj.symmetricAlgebraMapIso S (projSpaceVecBaseChangeEquiv S N).symm).hom ≫
      (Proj.symmetricAlgebraScalarTensorIso (ULift.{u} ℤ) S (Fin N → ULift.{u} ℤ)).hom ≫
      Proj.baseChangeProjection (projSpaceGrading (ULift.{u} ℤ) N) S := by
    change (Proj.symmetricAlgebraMapIso S (projSpaceVecBaseChangeEquiv S N).symm ≪≫
        Proj.symmetricAlgebraBaseChangeIso (ULift.{u} ℤ) S (Fin N → ULift.{u} ℤ) ≪≫
        pullback.congrHom
          (Proj.toSpecCoeff_homogeneousSubmodule (ULift.{u} ℤ) (Fin N → ULift.{u} ℤ))
          (specULiftZIsTerminal.hom_ext _ _)).hom ≫ projSpaceToZ (Spec (.of S)) N = _
    rw [Iso.trans_hom, Iso.trans_hom, assoc, assoc, pullback.congrHom_hom,
      pullback.lift_fst, comp_id, Proj.symmetricAlgebraBaseChangeIso_hom_fst]
  rw [mvProjSpaceIsoProjSpaceOver, Iso.trans_hom, assoc, hSch,
    mvProjSpaceIsoProjSpaceScheme, Proj.mapIso_hom,
    Proj.symmetricAlgebraMapIso_hom, Proj.symmetricAlgebraScalarTensorIso_hom,
    Proj.baseChangeProjection_def, ← Proj.map_comp, ← Proj.map_comp, ← Proj.map_comp]
  exact Proj.map_congr (GradedRingHom.ext fun _ ↦ rfl) _ _

/-- Compatibility of `mvProjSpaceIsoProjSpaceOver` with arbitrary base change `φ : R →+* R'`. -/
theorem mvProjSpaceIsoProjSpaceOver_baseChange {R' : Type u} [CommRing R'] (φ : R →+* R') :
    mvProjBaseChange R φ N ≫ (mvProjSpaceIsoProjSpaceOver R N).hom =
      (mvProjSpaceIsoProjSpaceOver R' N).hom ≫
        projSpaceBaseChangeMap (Spec.map (CommRingCat.ofHom φ)) N := by
  apply pullback.hom_ext
  · rw [assoc, assoc, projSpaceBaseChangeMap_toZ]
    have hEval (S : Type u) [CommRing S] (j : Fin N) :
        mvToZGraded S N
          (SymmetricAlgebra.ι (ULift.{u} ℤ) (Fin N → ULift.{u} ℤ) (Pi.single j 1)) =
          MvPolynomial.X j := by
      let _ := uliftIntAlgebra S
      have hsc : TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom
            (R := ULift.{u} ℤ) (S := S) (M := Fin N → ULift.{u} ℤ)
            (TauCeti.GradedAlgebra.baseChangeMap S (projSpaceGrading (ULift.{u} ℤ) N)
              (SymmetricAlgebra.ι (ULift.{u} ℤ) (Fin N → ULift.{u} ℤ) (Pi.single j 1))) =
          SymmetricAlgebra.ι S (S ⊗[ULift.{u} ℤ] (Fin N → ULift.{u} ℤ))
            ((1 : S) ⊗ₜ[ULift.{u} ℤ] Pi.single j 1) :=
        (TensorProduct.scalarTensorGradedAlgHom_apply
            (R := ULift.{u} ℤ) (S := S) (M := Fin N → ULift.{u} ℤ) _).trans
          (SymmetricAlgebra.scalarTensorBialgEquiv_tmul_ι (k := ULift.{u} ℤ) (K := S)
            (M := Fin N → ULift.{u} ℤ) (1 : S) (Pi.single j (1 : ULift.{u} ℤ)))
      have hvec : (projSpaceVecBaseChangeEquiv S N).symm
            ((1 : S) ⊗ₜ[ULift.{u} ℤ] Pi.single j 1) = Pi.single j (1 : S) := by
        apply (projSpaceVecBaseChangeEquiv S N).injective
        rw [LinearEquiv.apply_symm_apply]; symm
        change (∑ i : Fin N, (Pi.single j (1 : S) i) ⊗ₜ[ULift.{u} ℤ]
          Pi.single i (1 : ULift.{u} ℤ)) = _
        rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij])
          (fun h ↦ absurd (Finset.mem_univ j) h), Pi.single_eq_same]
      change symToMvGraded S N
        (SymmetricAlgebra.gradedMap S (projSpaceVecBaseChangeEquiv S N).symm.toLinearMap
          (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom
            (TauCeti.GradedAlgebra.baseChangeMap S (projSpaceGrading (ULift.{u} ℤ) N)
              (SymmetricAlgebra.ι (ULift.{u} ℤ) (Fin N → ULift.{u} ℤ) (Pi.single j 1))))) = _
      rw [hsc, SymmetricAlgebra.gradedMap_apply, SymmetricAlgebra.map_apply_ι,
        LinearEquiv.coe_coe, hvec, symToMvGraded_apply_ι]
    rw [mvProjSpaceIsoProjSpaceOver_toZ R N, mvProjSpaceIsoProjSpaceOver_toZ R' N]
    let bG : MvPolynomial.homogeneousSubmodule (Fin N) R →+*ᵍ
        MvPolynomial.homogeneousSubmodule (Fin N) R' :=
      ⟨MvPolynomial.map φ, fun {d p} hp ↦
        (MvPolynomial.mem_homogeneousSubmodule d _).mpr
          (((MvPolynomial.mem_homogeneousSubmodule d p).mp hp).map φ)⟩
    have hbGI : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin N) R') ≤
        (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin N) R)).map bG := by
      classical
      intro p hp
      have hp0 : p.coeff 0 = 0 := by
        have hd0 := (HomogeneousIdeal.mem_irrelevant_iff _ p).mp hp
        have hsum := congrArg (MvPolynomial.coeffAddMonoidHom (R := R') 0)
          (DirectSum.sum_support_decompose (MvPolynomial.homogeneousSubmodule (Fin N) R') p)
        change (MvPolynomial.coeffAddMonoidHom (R := R') 0) p = 0
        rw [← hsum, map_sum]
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        by_cases h0 : d = 0
        · subst h0
          exact (congrArg (MvPolynomial.coeffAddMonoidHom (R := R') 0) hd0).trans (map_zero _)
        · exact MvPolynomial.IsHomogeneous.coeff_eq_zero
            ((MvPolynomial.mem_homogeneousSubmodule d _).mp
              (DirectSum.decompose _ p d).2) (by simp [Ne.symm h0])
      rw [p.as_sum]
      refine Ideal.sum_mem _ fun m hm ↦ ?_
      have hm0 : m ≠ 0 := fun h ↦ MvPolynomial.mem_support_iff.mp hm (h ▸ hp0)
      obtain ⟨j, hj⟩ : ∃ j : Fin N, m j ≠ 0 := by
        by_contra h; push Not at h; exact hm0 (Finsupp.ext h)
      have hfac : MvPolynomial.monomial m (p.coeff m) =
          MvPolynomial.monomial (m - Finsupp.single j 1) (p.coeff m) *
            MvPolynomial.X j := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
        refine congrArg (fun d ↦ MvPolynomial.monomial d (p.coeff m)) (Finsupp.ext fun i ↦ ?_)
        rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hij : j = i
        · subst hij; simp only [↓reduceIte]; omega
        · simp only [hij, ↓reduceIte]; omega
      rw [hfac]
      have hXj : MvPolynomial.X j ∈
          (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin N) R)).toIdeal.map
            bG.toRingHom := by
        rw [show (MvPolynomial.X j : MvPolynomial (Fin N) R') = bG.toRingHom (MvPolynomial.X j)
          from (MvPolynomial.map_X φ j).symm]
        exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem
          (𝒜 := MvPolynomial.homogeneousSubmodule (Fin N) R) one_pos
          ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X R j)))
      exact Ideal.mul_mem_left _ _ hXj
    rw [mvProjBaseChange_eq_map R φ N bG rfl hbGI, ← Proj.map_comp]
    refine Proj.map_congr (GradedRingHom.ext fun x ↦ ?_) _ _
    exact RingHom.congr_fun (symULiftZ_ringHom_ext N fun j ↦ by
      change MvPolynomial.map φ (mvToZGraded R N _) = mvToZGraded R' N _
      rw [hEval R j, hEval R' j, MvPolynomial.map_X]) x
  · rw [assoc, assoc, projSpaceBaseChangeMap_proj, mvProjSpaceIsoProjSpaceOver_hom_proj,
      mvProjSpaceIsoProjSpaceOver_hom_proj_assoc, mvProjBaseChange_mvProjToSpec]

end ModelComparison

/-! ### 2. Monoidal Unit-Endomorphism Scaling (`scaleBy`) -/

section ScaleBy

/-- Canonical endomorphism `M ⟶ M` induced by an endomorphism `f : 𝟙_ C ⟶ 𝟙_ C` of the monoidal
unit via the left unitor `M ≅ 𝟙_ C ⊗ M`. -/
@[expose] def scaleBy {C : Type*} [Category* C] [MonoidalCategory C]
    (f : 𝟙_ C ⟶ 𝟙_ C) (M : C) : M ⟶ M :=
  (λ_ M).inv ≫ (f ▷ M) ≫ (λ_ M).hom

/-- Natural transformation `scaleBy f : 𝟭 C ⟶ 𝟭 C`. -/
@[expose] def scaleByNatTrans {C : Type*} [Category* C] [MonoidalCategory C]
    (f : 𝟙_ C ⟶ 𝟙_ C) : 𝟭 C ⟶ 𝟭 C where
  app M := scaleBy f M
  naturality {M N} g := by
    dsimp only [Functor.id_obj, Functor.id_map, scaleBy]
    rw [assoc, assoc, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      leftUnitor_naturality]

@[simp] theorem scaleBy_unit {C : Type*} [Category* C] [MonoidalCategory C] (f : 𝟙_ C ⟶ 𝟙_ C) :
    scaleBy f (𝟙_ C) = f := by
  dsimp only [scaleBy]
  rw [unitors_equal, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]

@[simp] theorem scaleBy_id {C : Type*} [Category* C] [MonoidalCategory C] (M : C) :
    scaleBy (𝟙 (𝟙_ C)) M = 𝟙 M := by
  simp [scaleBy]

theorem scaleBy_comp {C : Type*} [Category* C] [MonoidalCategory C]
    (f g : 𝟙_ C ⟶ 𝟙_ C) (M : C) :
    scaleBy (f ≫ g) M = scaleBy f M ≫ scaleBy g M := by
  simp only [scaleBy, comp_whiskerRight, assoc, Iso.hom_inv_id_assoc]

instance isIso_scaleBy {C : Type*} [Category* C] [MonoidalCategory C]
    (f : 𝟙_ C ⟶ 𝟙_ C) [IsIso f] (M : C) : IsIso (scaleBy f M) := by
  dsimp only [scaleBy]; infer_instance

theorem scaleBy_tensor_left {C : Type*} [Category* C] [MonoidalCategory C]
    (f : 𝟙_ C ⟶ 𝟙_ C) (M N : C) :
    scaleBy f (M ⊗ N) = scaleBy f M ▷ N := by
  dsimp only [scaleBy]
  rw [comp_whiskerRight, comp_whiskerRight, leftUnitor_tensor_inv, assoc,
    ← associator_naturality_left_assoc]
  congr 1; congr 1
  rw [leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]

theorem scaleBy_tensor_right {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    (f : 𝟙_ C ⟶ 𝟙_ C) (M N : C) :
    scaleBy f (M ⊗ N) = M ◁ scaleBy f N := by
  have hnat := (scaleByNatTrans f).naturality (β_ M N).hom
  dsimp only [Functor.id_map, scaleByNatTrans] at hnat
  rw [← cancel_mono (β_ M N).hom, ← hnat, scaleBy_tensor_left,
    ← BraidedCategory.braiding_naturality_right]

theorem scaleBy_tensor {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    (f g : 𝟙_ C ⟶ 𝟙_ C) (M N : C) :
    scaleBy f M ⊗ₘ scaleBy g N = scaleBy (f ≫ g) (M ⊗ N) := by
  rw [tensorHom_def, ← scaleBy_tensor_left, ← scaleBy_tensor_right, ← scaleBy_comp]

theorem scaleBy_map_monoidal {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    (f : 𝟙_ C ⟶ 𝟙_ C) (M : C) :
    F.map (scaleBy f M) = scaleBy ((εIso F).hom ≫ F.map f ≫ (εIso F).inv) (F.obj M) := by
  dsimp only [scaleBy]
  rw [F.map_comp, F.map_comp]
  have h1 : F.map (λ_ M).inv = (λ_ (F.obj M)).inv ≫ ((εIso F).hom ▷ F.obj M) ≫ μ F (𝟙_ C) M := by
    rw [← cancel_epi (λ_ (F.obj M)).hom, Iso.hom_inv_id_assoc, ← cancel_mono (F.map (λ_ M).hom),
      assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, comp_id, assoc]
    exact Functor.LaxMonoidal.left_unitality F M
  have h2 : μ F (𝟙_ C) M ≫ F.map (λ_ M).hom = ((εIso F).inv ▷ F.obj M) ≫ (λ_ (F.obj M)).hom := by
    rw [← cancel_epi ((εIso F).hom ▷ F.obj M), ← comp_whiskerRight_assoc, Iso.hom_inv_id,
      id_whiskerRight, id_comp]
    exact (Functor.LaxMonoidal.left_unitality F M).symm
  rw [h1, assoc, assoc, ← μ_natural_left_assoc F f M, h2, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, assoc]

theorem ext_mk₀_comp_eq_comp_scaleBy {C : Type*} [Category* C] [MonoidalCategory C] [Abelian C]
    [HasExt.{u} C] (f : 𝟙_ C ⟶ 𝟙_ C) {M : C} {q : ℕ} (α : Ext.{u} (𝟙_ C) M q) :
    (Ext.mk₀ f).comp α (zero_add q) = α.comp (Ext.mk₀ (scaleBy f M)) (add_zero q) := by
  have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp α (scaleByNatTrans f)
  rw [Ext.id_mapExactFunctor] at hnat
  have h1 : (scaleByNatTrans f).app (𝟙_ C) = f := scaleBy_unit f
  have h2 : (scaleByNatTrans f).app M = scaleBy f M := rfl
  rw [h1, h2] at hnat
  exact hnat.symm

end ScaleBy

/-! ### 3. Étale-Local Vanishing of Positive-Degree `Ext` Classes -/

section EtaleLocalExtVanishing

private lemma etaleRestrictAdj_unit_comp_map {B U : Scheme.{u}} (ι : U ⟶ B) [Etale ι]
    (A : Type*) [Category.{u} A] (G : Sheaf B.smallEtaleTopology A)
    (W : (Scheme.Etale.mk ι).left.Etale) :
    let adjR := etaleRestrictAdj ι A
    let Fsite := Scheme.Etale.overBackward (Scheme.Etale.mk ι) ⋙ Over.forget (Scheme.Etale.mk ι)
    let R := Scheme.Etale.sheafRestrict (Scheme.Etale.mk ι) A
    (adjR.unit.app G).hom.app (op (Fsite.obj W)) ≫
      (R.obj G).obj.map ((etaleRestrictSiteAdj ι).unit.app W).op = 𝟙 _ := by
  intro adjR Fsite R
  have hcounit := (etaleRestrictSiteAdj ι).left_triangle_components W
  have hunit : (adjR.unit.app G).hom =
      ((Adjunction.whiskerLeft A (etaleRestrictSiteAdj ι).op).unit.app G.obj) ≫ 𝟙 _ ≫ 𝟙 _ :=
    Adjunction.map_restrictFullyFaithful_unit_app
      (Adjunction.whiskerLeft A (etaleRestrictSiteAdj ι).op)
      (fullyFaithfulSheafToPresheaf B.smallEtaleTopology A)
      (fullyFaithfulSheafToPresheaf U.smallEtaleTopology A) _ _ G
  have happ : (adjR.unit.app G).hom.app (op (Fsite.obj W)) =
      G.obj.map ((etaleRestrictSiteAdj ι).counit.app (Fsite.obj W)).op := by
    have h1 := congrArg (fun τ ↦ τ.app (op (Fsite.obj W))) hunit
    refine h1.trans ?_
    simp only [NatTrans.comp_app, comp_id, Adjunction.whiskerLeft,
      Functor.leftUnitor, Functor.associator, Functor.whiskerRight_app, id_comp]
    rfl
  refine (congrArg (· ≫ (R.obj G).obj.map ((etaleRestrictSiteAdj ι).unit.app W).op) happ).trans ?_
  exact (G.obj.map_comp _ _).symm.trans
    ((congrArg G.obj.map (op_comp.symm.trans (congrArg op hcounit))).trans (G.obj.map_id _))

private lemma isIso_etaleRestrict_unit {B U : Scheme.{u}} (ι : U ⟶ B) [Etale ι] (n : ℕ) :
    let Λ := ZModLift.{u} n
    let R := Scheme.Etale.sheafRestrict (Scheme.Etale.mk ι) (ModuleCat.{u} Λ)
    let _ : (S2P B.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
      (sheafificationAdjunction B.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
    let Fsite := Scheme.Etale.overBackward (Scheme.Etale.mk ι) ⋙ Over.forget (Scheme.Etale.mk ι)
    let α : 𝟙_ (Sheaf U.smallEtaleTopology (ModuleCat.{u} Λ)) ⟶ R.obj (𝟙_ _) :=
      (εIso (presheafToSheaf U.smallEtaleTopology (ModuleCat.{u} Λ))).inv ≫
        ((sheafificationAdjunction U.smallEtaleTopology (ModuleCat.{u} Λ)).homEquiv _ _).symm
          (Functor.whiskerLeft Fsite.op (ε (S2P B.smallEtaleTopology (ModuleCat.{u} Λ))))
    IsIso α := by
  intro Λ R _ Fsite α
  let pb := ι.smallEtalePullback (ModuleCat.{u} Λ)
  let pf := ι.smallEtalePushforward (ModuleCat.{u} Λ)
  let eR : R ≅ pb := etaleRestrictIsoPullback ι (ModuleCat.{u} Λ)
  let eηR : R.obj (𝟙_ _) ≅ 𝟙_ (Sheaf U.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    eR.app (𝟙_ _) ≪≫ (εIso pb).symm
  let ηR : R.obj (𝟙_ _) ⟶ 𝟙_ (Sheaf U.smallEtaleTopology (ModuleCat.{u} Λ)) := eηR.hom
  suffices h : α ≫ ηR = 𝟙 _ by
    have hinv : α = eηR.inv :=
      (Iso.cancel_iso_hom_right α eηR.inv eηR).mp (h.trans eηR.inv_hom_id.symm)
    exact hinv ▸ eηR.isIso_inv
  let adjU := sheafificationAdjunction U.smallEtaleTopology (ModuleCat.{u} Λ)
  let adjR := etaleRestrictAdj ι (ModuleCat.{u} Λ)
  let adjPb := ι.smallEtaleAdjunction (ModuleCat.{u} Λ)
  let _ : (S2P U.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
    adjU.rightAdjointLaxMonoidal
  let φε : 𝟙_ (U.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) ⟶ (R.obj (𝟙_ _)).obj :=
    Functor.whiskerLeft Fsite.op (ε (S2P B.smallEtaleTopology (ModuleCat.{u} Λ)))
  have hηR_adj : adjR.homEquiv (𝟙_ _) (𝟙_ _) ηR = ε pf := by
    have h1 : adjR.homEquiv (𝟙_ _) (𝟙_ _) ηR =
        adjR.homEquiv (𝟙_ _) (pb.obj (𝟙_ _)) (eR.hom.app (𝟙_ _)) ≫ pf.map (εIso pb).inv :=
      adjR.homEquiv_naturality_right (eR.hom.app (𝟙_ _)) (εIso pb).inv
    have h2 : adjR.homEquiv (𝟙_ _) (pb.obj (𝟙_ _)) (eR.hom.app (𝟙_ _)) = adjPb.unit.app (𝟙_ _) :=
      Adjunction.homEquiv_leftAdjointUniq_hom_app adjR adjPb (𝟙_ _)
    have h3 : adjPb.unit.app (𝟙_ _) ≫ pf.map (εIso pb).inv = ε pf :=
      (adjPb.homEquiv_unit (𝟙_ _) (𝟙_ _) (η pb)).symm.trans
        (by
          let _ := adjPb.leftAdjointOplaxMonoidal
          exact (adjPb.homEquiv (𝟙_ _) (𝟙_ _)).apply_symm_apply (ε pf))
    exact h1.trans ((congrArg (· ≫ pf.map (εIso pb).inv) h2).trans h3)
  refine (cancel_epi (εIso (presheafToSheaf U.smallEtaleTopology (ModuleCat.{u} Λ))).hom).mp ?_
  refine (adjU.homEquiv (𝟙_ (U.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ))
    (𝟙_ (Sheaf U.smallEtaleTopology (ModuleCat.{u} Λ)))).injective ?_
  have hLHS : adjU.homEquiv (𝟙_ _) (𝟙_ _)
      ((εIso (presheafToSheaf U.smallEtaleTopology (ModuleCat.{u} Λ))).hom ≫ α ≫ ηR) =
      φε ≫ ηR.hom := by
    have ha : (εIso (presheafToSheaf U.smallEtaleTopology (ModuleCat.{u} Λ))).hom ≫ α ≫ ηR =
        ((adjU.homEquiv (𝟙_ _) (R.obj (𝟙_ _))).symm φε) ≫ ηR :=
      (assoc _ _ _).symm.trans
        (congrArg (· ≫ ηR) ((assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (Iso.hom_inv_id _)).trans (id_comp _))))
    exact (congrArg (adjU.homEquiv (𝟙_ _) (𝟙_ _)) ha).trans
      ((adjU.homEquiv_naturality_right _ ηR).trans
        (congrArg (· ≫ ηR.hom) ((adjU.homEquiv (𝟙_ _) (R.obj (𝟙_ _))).apply_symm_apply φε)))
  have hRHS : adjU.homEquiv (𝟙_ _) (𝟙_ _)
      ((εIso (presheafToSheaf U.smallEtaleTopology (ModuleCat.{u} Λ))).hom ≫
        𝟙 (𝟙_ (Sheaf U.smallEtaleTopology (ModuleCat.{u} Λ)))) =
      ε (S2P U.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    (congrArg (adjU.homEquiv (𝟙_ _) (𝟙_ _)) (comp_id _)).trans
      (Adjunction.rightAdjointLaxMonoidal_ε adjU).symm
  refine hLHS.trans (Eq.trans ?_ hRHS.symm)
  refine NatTrans.ext <| funext fun W ↦ ?_
  have hεW : (ε (S2P B.smallEtaleTopology (ModuleCat.{u} Λ))).app (op (Fsite.obj W.unop)) ≫
      (ε pf).hom.app (op (Fsite.obj W.unop)) =
      (ε (S2P U.smallEtaleTopology (ModuleCat.{u} Λ))).app
        (op (ι.smallEtaleBaseChange.obj (Fsite.obj W.unop))) :=
    ε_sheafToPresheaf_comp_pushforward ι Λ (Fsite.obj W.unop)
  have htri : (adjR.unit.app (𝟙_ _)).hom.app (op (Fsite.obj W.unop)) ≫
      ηR.hom.app (op (ι.smallEtaleBaseChange.obj (Fsite.obj W.unop))) =
      (ε pf).hom.app (op (Fsite.obj W.unop)) :=
    (congrArg
      (fun τ : 𝟙_ (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) ⟶ pf.obj (𝟙_ _) ↦
        τ.hom.app (op (Fsite.obj W.unop)))
      ((adjR.homEquiv_unit (𝟙_ _) (𝟙_ _) ηR).symm.trans hηR_adj))
  have hnatη := ηR.hom.naturality ((etaleRestrictSiteAdj ι).unit.app W.unop).op
  have hnatε := (ε (S2P U.smallEtaleTopology (ModuleCat.{u} Λ))).naturality
    ((etaleRestrictSiteAdj ι).unit.app W.unop).op
  have hcompW : ((ε (S2P B.smallEtaleTopology (ModuleCat.{u} Λ))).app (op (Fsite.obj W.unop)) ≫
      (ε pf).hom.app (op (Fsite.obj W.unop))) ≫
      (𝟙_ (Sheaf U.smallEtaleTopology (ModuleCat.{u} Λ))).obj.map
        ((etaleRestrictSiteAdj ι).unit.app W.unop).op =
      (ε (S2P U.smallEtaleTopology (ModuleCat.{u} Λ))).app W :=
    (congrArg (· ≫ _) hεW).trans (hnatε.symm.trans (id_comp _))
  have hidR : (adjR.unit.app (𝟙_ _)).hom.app (op (Fsite.obj W.unop)) ≫
      (R.obj (𝟙_ _)).obj.map ((etaleRestrictSiteAdj ι).unit.app W.unop).op = 𝟙 _ :=
    etaleRestrictAdj_unit_comp_map ι (ModuleCat.{u} Λ) (𝟙_ _) W.unop
  let eBW := (ε (S2P B.smallEtaleTopology (ModuleCat.{u} Λ))).app (op (Fsite.obj W.unop))
  let uBW := (adjR.unit.app (𝟙_ _)).hom.app (op (Fsite.obj W.unop))
  let ηBW := ηR.hom.app (op (ι.smallEtaleBaseChange.obj (Fsite.obj W.unop)))
  let mUW := (𝟙_ (Sheaf U.smallEtaleTopology (ModuleCat.{u} Λ))).obj.map
    ((etaleRestrictSiteAdj ι).unit.app W.unop).op
  have hL1 : eBW ≫ ηR.hom.app W = (eBW ≫ uBW ≫ ηBW) ≫ mUW :=
    (congrArg (eBW ≫ ·) ((id_comp _).symm.trans
      ((congrArg (· ≫ ηR.hom.app W) hidR.symm).trans
        ((assoc _ _ _).trans ((congrArg (uBW ≫ ·) hnatη).trans (assoc uBW ηBW mUW).symm))))).trans
      (assoc eBW (uBW ≫ ηBW) mUW).symm
  exact hL1.trans ((congrArg (fun m ↦ (eBW ≫ m) ≫ mUW) htri).trans hcompW)

private lemma ext_mapExactFunctor_eq_zero_of_lift {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasExt.{u} C] [HasExt.{u} D]
    (F : C ⥤ D) [F.Additive] [F.PreservesZeroMorphisms] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F]
    {I : C} {S : ShortComplex C} (hS : S.ShortExact) {σ : I ⟶ S.X₃} {γ : Ext.{u} I S.X₁ 1}
    (hγ : (Ext.mk₀ σ).comp hS.extClass (zero_add 1) = γ)
    {J : D} {α : J ⟶ F.obj I} [IsIso α] {τ : J ⟶ F.obj S.X₂}
    (hlift : τ ≫ F.map S.g = α ≫ F.map σ) :
    γ.mapExactFunctor F = 0 := by
  have h1 : (Ext.mk₀ α).comp (γ.mapExactFunctor F) (zero_add 1) = 0 := by
    rw [← hγ, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      ← Ext.comp_assoc (Ext.mk₀ α) (Ext.mk₀ (F.map σ)) _ (zero_add 0) (zero_add 1) (zero_add 1),
      Ext.mk₀_comp_mk₀, ← hlift, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc (Ext.mk₀ τ) (Ext.mk₀ (F.map S.g)) _ (zero_add 0) (zero_add 1) (zero_add 1),
      Ext.mapExactFunctor_extClass]
    change (Ext.mk₀ τ).comp ((Ext.mk₀ (S.map F).g).comp (hS.map_of_exact F).extClass (zero_add 1))
      (zero_add 1) = 0
    rw [(hS.map_of_exact F).comp_extClass, Ext.comp_zero]
  have h2 := congrArg (fun z ↦ (Ext.mk₀ (inv α)).comp z (zero_add 1)) h1
  rw [Ext.comp_zero, ← Ext.comp_assoc (Ext.mk₀ (inv α)) (Ext.mk₀ α) _
    (zero_add 0) (zero_add 1) (zero_add 1), Ext.mk₀_comp_mk₀, IsIso.inv_hom_id,
    Ext.mk₀_id_comp] at h2
  exact h2

private lemma ext_mapExactFunctor_comp_eq_zero {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasExt.{u} C] [HasExt.{u} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {X Y Z : C} {a b c : ℕ} (h : a + b = c)
    {α : Ext.{u} X Y a} {β : Ext.{u} Y Z b} {γ : Ext.{u} X Z c}
    (hγ : α.comp β h = γ) (hα : α.mapExactFunctor F = 0) :
    γ.mapExactFunctor F = 0 := by
  rw [← hγ, Ext.mapExactFunctor_comp, hα, Ext.zero_comp]

private lemma exists_hom_comp_extClass_eq {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    [HasExt.{u} C] (I F : C) (γ : Ext.{u} I F 1) :
    ∃ σ : I ⟶ (TauCeti.injectiveCokernelSequence F).X₃,
      (Ext.mk₀ σ).comp (TauCeti.injectiveCokernelSequence_shortExact F).extClass (zero_add 1) =
        γ := by
  let S := TauCeti.injectiveCokernelSequence F
  have hS : S.ShortExact := TauCeti.injectiveCokernelSequence_shortExact F
  have hγf : γ.comp (Ext.mk₀ S.f) (add_zero 1) = 0 := Ext.eq_zero_of_injective _
  obtain ⟨γ', hγ'⟩ := Ext.covariant_sequence_exact₁ I hS γ hγf rfl
  refine ⟨Ext.addEquiv₀ γ', ?_⟩
  exact (congrArg (fun z ↦ z.comp hS.extClass (zero_add 1))
    (Ext.addEquiv₀.symm_apply_apply γ')).trans hγ'

private lemma exists_ext_pred_comp_extClass_eq {C : Type*} [Category* C] [Abelian C]
    [EnoughInjectives C] [HasExt.{u} C] (I F : C) (q : ℕ) (γ : Ext.{u} I F (q + 2)) :
    ∃ γ' : Ext.{u} I (TauCeti.injectiveCokernelSequence F).X₃ (q + 1),
      γ'.comp (TauCeti.injectiveCokernelSequence_shortExact F).extClass rfl = γ := by
  let S := TauCeti.injectiveCokernelSequence F
  have hS : S.ShortExact := TauCeti.injectiveCokernelSequence_shortExact F
  have hγf : γ.comp (Ext.mk₀ S.f) (add_zero (q + 2)) = 0 := Ext.eq_zero_of_injective _
  exact Ext.covariant_sequence_exact₁ I hS γ hγf rfl

private lemma exists_etale_nhd_pullback_ext1_eq_zero {B : Scheme.{u}} (n : ℕ)
    (F : Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZModLift.{u} n)))
    (γ : Ext.{u} (𝟙_ (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZModLift.{u} n)))) F 1)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ B) :
    ∃ (U : Scheme.{u}) (ι : U ⟶ B) (_ : Etale ι) (t : Spec (.of Ω) ⟶ U),
      t ≫ ι = s ∧
      γ.mapExactFunctor (ι.smallEtalePullback (ModuleCat.{u} (ZModLift.{u} n))) = 0 := by
  let Λ := ZModLift.{u} n
  let S := TauCeti.injectiveCokernelSequence F
  have hS : S.ShortExact := TauCeti.injectiveCokernelSequence_shortExact F
  obtain ⟨σ, hγ_eq⟩ := exists_hom_comp_extClass_eq (𝟙_ _) F γ
  have _ : Epi S.g := hS.epi_g
  have hEpiAb : Epi ((forgetModSheaf B Λ).map S.g) := inferInstance
  have hLocSurj : Presheaf.IsLocallySurjective B.smallEtaleTopology
      ((forgetModSheaf B Λ).map S.g).hom :=
    (Sheaf.isLocallySurjective_iff_epi' _ _).mpr hEpiAb
  rw [Presheaf.isLocallySurjective_iff_whisker_forget] at hLocSurj
  let _ : (S2P B.smallEtaleTopology (ModuleCat.{u} Λ)).LaxMonoidal :=
    (sheafificationAdjunction B.smallEtaleTopology (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal
  let T_B : B.Etale := Scheme.Etale.mk (𝟙 B)
  let u1 : (𝟙_ (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ))).obj.obj (op T_B) :=
    ((ε (S2P B.smallEtaleTopology (ModuleCat.{u} Λ))).app (op T_B)).hom (1 : Λ)
  let q0 : S.X₃.obj.obj (op T_B) := (σ.hom.app (op T_B)).hom u1
  have hSieve := hLocSurj.imageSieve_mem (U := T_B) q0
  let pt0 : (Scheme.pointSmallEtale s).fiber.obj T_B := Over.homMk s (comp_id s)
  obtain ⟨U, ψ, hψ, t_ov, ht_ov⟩ :=
    (Scheme.pointSmallEtale s).jointly_surjective _ hSieve pt0
  obtain ⟨xU, hxU⟩ := hψ
  have _ : Etale U.hom := U.prop
  refine ⟨U.left, U.hom, U.prop, t_ov.left, ?_, ?_⟩
  · have hψ_left : ψ.left = U.hom := (comp_id ψ.left).symm.trans (MorphismProperty.Over.w ψ)
    have hcomp := congrArg Over.Hom.left ht_ov
    change t_ov.left ≫ ψ.left = s at hcomp
    rwa [hψ_left] at hcomp
  · let U' := Scheme.Etale.mk U.hom
    let R := Scheme.Etale.sheafRestrict U' (ModuleCat.{u} Λ)
    let Fsite := Scheme.Etale.overBackward U' ⋙ Over.forget U'
    let adjU := sheafificationAdjunction U.left.smallEtaleTopology (ModuleCat.{u} Λ)
    let toU (W : U.left.Etale) : Fsite.obj W ⟶ U :=
      MorphismProperty.Over.homMk W.hom rfl
    let φx : 𝟙_ (U.left.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) ⟶ (R.obj S.X₂).obj :=
      { app := fun W ↦ ModuleCat.ofHom
          { toFun := fun r : Λ ↦ r • (S.X₂.obj.map (toU W.unop).op).hom xU
            map_add' := fun r₁ r₂ ↦ add_smul r₁ r₂ _
            map_smul' := fun r₁ r₂ ↦ mul_smul r₁ r₂ _ }
        naturality := fun {W₁ W₂} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun (r : Λ) ↦ by
          have hmap : toU W₂.unop = Fsite.map f.unop ≫ toU W₁.unop :=
            MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w f.unop).symm
          change r • (S.X₂.obj.map (toU W₂.unop).op).hom xU =
            (S.X₂.obj.map (Fsite.map f.unop).op).hom
              (r • (S.X₂.obj.map (toU W₁.unop).op).hom xU)
          rw [map_smul, ← ConcreteCategory.comp_apply, ← S.X₂.obj.map_comp, ← op_comp, hmap] }
    let φε : 𝟙_ (U.left.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) ⟶ (R.obj (𝟙_ _)).obj :=
      Functor.whiskerLeft Fsite.op (ε (S2P B.smallEtaleTopology (ModuleCat.{u} Λ)))
    let τ : 𝟙_ (Sheaf U.left.smallEtaleTopology (ModuleCat.{u} Λ)) ⟶ R.obj S.X₂ :=
      (εIso (presheafToSheaf U.left.smallEtaleTopology (ModuleCat.{u} Λ))).inv ≫
        (adjU.homEquiv (𝟙_ _) (R.obj S.X₂)).symm φx
    let αU : 𝟙_ (Sheaf U.left.smallEtaleTopology (ModuleCat.{u} Λ)) ⟶ R.obj (𝟙_ _) :=
      (εIso (presheafToSheaf U.left.smallEtaleTopology (ModuleCat.{u} Λ))).inv ≫
        (adjU.homEquiv (𝟙_ _) (R.obj (𝟙_ _))).symm φε
    have _ : IsIso αU := isIso_etaleRestrict_unit U.hom n
    have hlift : τ ≫ R.map S.g = αU ≫ R.map σ := by
      refine (cancel_epi (εIso (presheafToSheaf U.left.smallEtaleTopology
        (ModuleCat.{u} Λ))).hom).mp ?_
      have hL : (εIso (presheafToSheaf U.left.smallEtaleTopology (ModuleCat.{u} Λ))).hom ≫
          τ ≫ R.map S.g = ((adjU.homEquiv (𝟙_ _) (R.obj S.X₂)).symm φx) ≫ R.map S.g :=
        (assoc _ _ _).symm.trans (congrArg (· ≫ R.map S.g) ((assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (Iso.hom_inv_id _)).trans (id_comp _))))
      have hR : (εIso (presheafToSheaf U.left.smallEtaleTopology (ModuleCat.{u} Λ))).hom ≫
          αU ≫ R.map σ = ((adjU.homEquiv (𝟙_ _) (R.obj (𝟙_ _))).symm φε) ≫ R.map σ :=
        (assoc _ _ _).symm.trans (congrArg (· ≫ R.map σ) ((assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (Iso.hom_inv_id _)).trans (id_comp _))))
      refine hL.trans (Eq.trans ?_ hR.symm)
      refine (adjU.homEquiv (𝟙_ _) (R.obj S.X₃)).injective ?_
      have hL2 : adjU.homEquiv (𝟙_ _) (R.obj S.X₃)
          (((adjU.homEquiv (𝟙_ _) (R.obj S.X₂)).symm φx) ≫ R.map S.g) =
          φx ≫ (R.map S.g).hom :=
        (adjU.homEquiv_naturality_right _ (R.map S.g)).trans
          (congrArg (· ≫ (R.map S.g).hom) ((adjU.homEquiv (𝟙_ _) (R.obj S.X₂)).apply_symm_apply
            φx))
      have hR2 : adjU.homEquiv (𝟙_ _) (R.obj S.X₃)
          (((adjU.homEquiv (𝟙_ _) (R.obj (𝟙_ _))).symm φε) ≫ R.map σ) =
          φε ≫ (R.map σ).hom :=
        (adjU.homEquiv_naturality_right _ (R.map σ)).trans
          (congrArg (· ≫ (R.map σ).hom) ((adjU.homEquiv (𝟙_ _) (R.obj (𝟙_ _))).apply_symm_apply
            φε))
      refine hL2.trans (Eq.trans ?_ hR2.symm)
      refine NatTrans.ext <| funext fun W ↦ ModuleCat.hom_ext <| LinearMap.ext fun (r : Λ) ↦ ?_
      change (S.g.hom.app (op (Fsite.obj W.unop))).hom
          (r • (S.X₂.obj.map (toU W.unop).op).hom xU) =
        (σ.hom.app (op (Fsite.obj W.unop))).hom
          (((ε (S2P B.smallEtaleTopology (ModuleCat.{u} Λ))).app (op (Fsite.obj W.unop))).hom r)
      have hnatg : (S.g.hom.app (op (Fsite.obj W.unop))).hom
          ((S.X₂.obj.map (toU W.unop).op).hom xU) =
          (S.X₃.obj.map (toU W.unop).op).hom ((S.g.hom.app (op U)).hom xU) :=
        ConcreteCategory.congr_hom (S.g.hom.naturality (toU W.unop).op) xU
      have hgx : (S.g.hom.app (op U)).hom xU = (S.X₃.obj.map ψ.op).hom q0 := hxU
      have hcomp3 : (S.X₃.obj.map (toU W.unop).op).hom ((S.X₃.obj.map ψ.op).hom q0) =
          (S.X₃.obj.map (toU W.unop ≫ ψ).op).hom q0 :=
        (ConcreteCategory.comp_apply _ _ _).symm.trans
          (ConcreteCategory.congr_hom ((S.X₃.obj.map_comp ψ.op (toU W.unop).op).symm.trans
            (congrArg S.X₃.obj.map op_comp.symm)) q0)
      have hnatσ : (σ.hom.app (op (Fsite.obj W.unop))).hom
          (((𝟙_ (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ))).obj.map
            (toU W.unop ≫ ψ).op).hom u1) =
          (S.X₃.obj.map (toU W.unop ≫ ψ).op).hom q0 :=
        ConcreteCategory.congr_hom (σ.hom.naturality (toU W.unop ≫ ψ).op) u1
      have hnatε : ((ε (S2P B.smallEtaleTopology (ModuleCat.{u} Λ))).app
          (op (Fsite.obj W.unop))).hom (1 : Λ) =
          ((𝟙_ (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ))).obj.map
            (toU W.unop ≫ ψ).op).hom u1 :=
        ConcreteCategory.congr_hom
          ((ε (S2P B.smallEtaleTopology (ModuleCat.{u} Λ))).naturality
            (toU W.unop ≫ ψ).op) (1 : Λ)
      have hr1 : r • ((ε (S2P B.smallEtaleTopology (ModuleCat.{u} Λ))).app
          (op (Fsite.obj W.unop))).hom (1 : Λ) =
          ((ε (S2P B.smallEtaleTopology (ModuleCat.{u} Λ))).app
            (op (Fsite.obj W.unop))).hom r :=
        (map_smul _ r (1 : Λ)).symm.trans
          (congrArg ((ε (S2P B.smallEtaleTopology (ModuleCat.{u} Λ))).app
            (op (Fsite.obj W.unop))).hom ((smul_eq_mul r 1).trans (mul_one r)))
      have hstep := hnatg.trans ((congrArg _ hgx).trans (hcomp3.trans hnatσ.symm))
      exact (map_smul _ r _).trans <|
        (congrArg (r • ·) hstep).trans <|
          (map_smul _ r _).symm.trans <|
            congrArg (σ.hom.app (op (Fsite.obj W.unop))).hom <|
              (congrArg (r • ·) hnatε.symm).trans hr1
    let pb := U.hom.smallEtalePullback (ModuleCat.{u} Λ)
    let eR : R ≅ pb := etaleRestrictIsoPullback U.hom (ModuleCat.{u} Λ)
    let τpb : 𝟙_ (Sheaf U.left.smallEtaleTopology (ModuleCat.{u} Λ)) ⟶ pb.obj S.X₂ :=
      τ ≫ eR.hom.app S.X₂
    let αpb : 𝟙_ (Sheaf U.left.smallEtaleTopology (ModuleCat.{u} Λ)) ⟶ pb.obj (𝟙_ _) :=
      αU ≫ eR.hom.app (𝟙_ _)
    have hIso_eR : IsIso (eR.hom.app (𝟙_ _)) := (eR.app (𝟙_ _)).isIso_hom
    have hIso_αpb : IsIso αpb := @IsIso.comp_isIso _ _ _ _ _ αU (eR.hom.app (𝟙_ _)) _ hIso_eR
    have hlift_pb : τpb ≫ pb.map S.g = αpb ≫ pb.map σ :=
      (assoc τ (eR.hom.app S.X₂) (pb.map S.g)).trans
        ((congrArg (τ ≫ ·) (eR.hom.naturality S.g).symm).trans
          ((assoc _ _ _).symm.trans
            ((congrArg (· ≫ eR.hom.app S.X₃) hlift).trans
              ((assoc αU (R.map σ) (eR.hom.app S.X₃)).trans
                ((congrArg (αU ≫ ·) (eR.hom.naturality σ)).trans (assoc _ _ _).symm)))))
    exact @ext_mapExactFunctor_eq_zero_of_lift _ _ _ _ _ _ _ _ pb _ _ _ _ _ _ hS _ _ hγ_eq
      _ αpb hIso_αpb τpb hlift_pb

private theorem exists_etale_nhd_pullback_ext_eq_zero_aux {B : Scheme.{u}} (n : ℕ) :
    ∀ (q : ℕ) (F : Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZModLift.{u} n)))
      (γ : Ext.{u} (𝟙_ (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZModLift.{u} n)))) F (q + 1))
      {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ B),
      ∃ (U : Scheme.{u}) (ι : U ⟶ B) (_ : Etale ι) (t : Spec (.of Ω) ⟶ U),
        t ≫ ι = s ∧
        γ.mapExactFunctor (ι.smallEtalePullback (ModuleCat.{u} (ZModLift.{u} n))) = 0
  | 0, F, γ, _, _, _, s => exists_etale_nhd_pullback_ext1_eq_zero n F γ s
  | q + 1, F, γ, _, _, _, s => by
      obtain ⟨γ', hγ'⟩ := exists_ext_pred_comp_extClass_eq (𝟙_ _) F q γ
      obtain ⟨U, ι, hEt, t, ht, hγ'0⟩ :=
        exists_etale_nhd_pullback_ext_eq_zero_aux n q
          (TauCeti.injectiveCokernelSequence F).X₃ γ' s
      exact ⟨U, ι, hEt, t, ht,
        ext_mapExactFunctor_comp_eq_zero (ι.smallEtalePullback (ModuleCat.{u} (ZModLift.{u} n)))
          rfl hγ' hγ'0⟩

/-- **Étale-Local Vanishing of Positive-Degree `Ext` Classes**: for any scheme `B`, `n ≠ 0`,
`q : ℕ`, `ZModLift n`-module sheaf `F`, class `γ ∈ Ext^{q+1}(𝟙_ B, F)`, and geometric point
`s : Spec Ω ⟶ B`, there is an étale neighborhood `ι : U ⟶ B` of `s` on which `ι^* γ = 0`. -/
theorem exists_etale_nhd_pullback_ext_eq_zero {B : Scheme.{u}} (n : ℕ) [NeZero n] :
    ∀ (q : ℕ) (F : Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZModLift.{u} n)))
      (γ : Ext.{u} (𝟙_ (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZModLift.{u} n)))) F (q + 1))
      {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ B),
      ∃ (U : Scheme.{u}) (ι : U ⟶ B) (_ : Etale ι) (t : Spec (.of Ω) ⟶ U),
        t ≫ ι = s ∧
        γ.mapExactFunctor (ι.smallEtalePullback (ModuleCat.{u} (ZModLift.{u} n))) = 0 :=
  match n, ‹NeZero n› with
  | 0, h => fun _ _ _ _ _ _ _ ↦ absurd rfl h.out
  | k + 1, _ => exists_etale_nhd_pullback_ext_eq_zero_aux (k + 1)

end EtaleLocalExtVanishing

end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.ProjModelComp
