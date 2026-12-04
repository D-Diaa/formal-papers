module

public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleCupProduct
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Equivalence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Over

/-!
# Affine Comparison, Relative $\mathrm{GL}_N$-Action, and Open Complement of a Hyperplane
This module compares the affine-base projective space $\mathbb{P}^{N-1}_R$ with the relative fiber
product $\mathbb{P}^{N-1}_{\mathrm{Spec}(R)}$ (including pullback of $\mathcal{O}(1)$, powers of
the hyperplane class, and the $\mathrm{GL}_N(R)$-action), constructs the affine open complement
$\mathbb{A}^d_R \cong D_+(X_d) \hookrightarrow \mathbb{P}^d_{\mathrm{Spec}(R)}$ of the standard
hyperplane, proves open-immersion localization of `Sheaf.H'` for abelian étale sheaves and Tate
twists, and constructs modulus reduction $\mu_{m'}^{\otimes i} \to \mu_m^{\otimes i}$ ($m \mid m'$).
All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
* `projSpaceVecBaseChangeEquiv`, `projSpaceSchemeIsoOver`, `projSpaceSchemeIsoOver_hom_proj`,
  `projSpaceSchemeIsoOverO1Iso`, `projSpaceHyperplaneClass_spec_eq`,
  `projSpaceHyperplanePow_spec_eq`, `projSpaceOverGLAut`, `projSpaceOverGLAut_hom_proj`,
  `bijective_projSpaceToSpec_appTop`, `bijective_projSpaceProj_appTop`,
  `isIso_smallEtaleMuPushforwardHom_projSpaceProj`.
* `affineSpaceScheme`, `affineSpaceToSpec`, `projSpaceLastChartImmersion`,
  `projSpaceDehomogenizeHom`, `projSpaceLastChartRingEquiv`, `projSpaceLastChartIsoAffineSpace`,
  `projSpaceAffineComplementIncl`, `projSpaceOpenComplementIncl`,
  `projSpaceOpenComplementEtaleObj`, `projSpaceOpenComplementEtaleHom`, `affineSpaceZeroIso`.
* `etaleSheafRestrictSiteAdj`, `etaleSheafRestrictAdj`, `etaleSheafRestrictIsoPullback`,
  `openImmersionH'AddEquiv`, `etaleSmallEtaleTateTwistPullbackIso`,
  `openImmersionTateTwistH'AddEquiv`, `zmodLiftModReduction`, `smallEtaleMuModReductionMod`,
  `smallEtaleMuTensorPowerModReduction`, `smallEtaleTateTwistModReduction`,
  `smallEtaleTateTwistModReduction_zero_one`, `smallEtaleTateTwistModReduction_one`,
  `smallEtaleTateTwistModReduction_self`.
## References
* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 2–3, LNM **270, 305**, 1972–1973;
  J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Chapter II & Chapter VI.
-/
public noncomputable section
open CategoryTheory Abelian Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
open scoped TensorProduct PaperLib
universe u
namespace PaperLib
/-! ### 1. Affine Comparison and Relative $\mathrm{GL}_N$-Action -/
section AffineComparison
private lemma bijective_finPiBaseChange (A R : Type u) [CommRing A] [CommRing R] [Algebra A R]
    (N : ℕ) :
    Function.Bijective (fun v : Fin N → R ↦ ∑ i : Fin N, v i ⊗ₜ[A] Pi.single i (1 : A)) := by
  let toFun : (Fin N → R) →ₗ[R] (R ⊗[A] (Fin N → A)) :=
    { toFun := fun v ↦ ∑ i : Fin N, v i ⊗ₜ[A] Pi.single i (1 : A)
      map_add' := fun _ _ ↦ by
        simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
          TensorProduct.smul_tmul'] }
  let invBilin : R →ₗ[A] (Fin N → A) →ₗ[A] (Fin N → R) :=
    { toFun := fun r ↦
        { toFun := fun w i ↦ r * algebraMap A R (w i)
          map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add]
          map_smul' := fun _ _ ↦ funext fun _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]
            ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ add_mul _ _ _
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by
        simp only [Algebra.smul_def, Pi.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, RingHom.id_apply]; ring }
  let invFun : (R ⊗[A] (Fin N → A)) →ₗ[A] (Fin N → R) := TensorProduct.lift invBilin
  have hLeft : Function.LeftInverse invFun toFun := fun v ↦ funext fun j ↦ by
    dsimp only [toFun, invFun, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · rw [TensorProduct.lift.tmul]; dsimp only [invBilin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Pi.single_eq_same, map_one, mul_one]
    · intro i _ hij; rw [TensorProduct.lift.tmul]; dsimp only [invBilin, LinearMap.coe_mk,
        AddHom.coe_mk]; rw [Pi.single_eq_of_ne (Ne.symm hij), map_zero, mul_zero]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  have hRight : Function.RightInverse invFun toFun := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul r w =>
        have hw : w = ∑ i : Fin N, w i • Pi.single i (1 : A) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hw]
        rw [TensorProduct.tmul_sum]; dsimp only [invFun, toFun, LinearMap.coe_mk, AddHom.coe_mk]
        rw [TensorProduct.lift.tmul]; dsimp only [invBilin, LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
  exact Function.bijective_iff_has_inverse.mpr ⟨invFun, hLeft, hRight⟩
/-- Base-change $R$-linear equivalence $R^N \simeq_R R \otimes_{\mathbb{Z}} \mathbb{Z}^N$. -/
@[expose] def projSpaceVecBaseChangeEquiv (R : Type u) [CommRing R] (N : ℕ) :
    let _ : Algebra (ULift.{u} ℤ) R := uliftIntAlgebra R
    (Fin N → R) ≃ₗ[R] (R ⊗[ULift.{u} ℤ] (Fin N → ULift.{u} ℤ)) :=
  let _ : Algebra (ULift.{u} ℤ) R := uliftIntAlgebra R
  LinearEquiv.ofBijective
    { toFun := fun v ↦ ∑ i : Fin N, v i ⊗ₜ[ULift.{u} ℤ] Pi.single i (1 : ULift.{u} ℤ)
      map_add' := fun _ _ ↦ by
        simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
          TensorProduct.smul_tmul'] }
    (by exact bijective_finPiBaseChange (ULift.{u} ℤ) R N)
/-- Canonical isomorphism $\mathbb{P}^{N-1}_R \cong \mathbb{P}^{N-1}_{\mathrm{Spec}(R)}$ between
the affine-base symmetric-algebra model and the fiber-product model over $\mathrm{Spec}(R)$. -/
@[expose] def projSpaceSchemeIsoOver (R : Type u) [CommRing R] (N : ℕ) :
    projSpaceScheme R N ≅ projSpaceOver (Spec (.of R)) N :=
  let _ : Algebra (ULift.{u} ℤ) R := uliftIntAlgebra R
  Proj.symmetricAlgebraMapIso R (projSpaceVecBaseChangeEquiv R N).symm ≪≫
    Proj.symmetricAlgebraBaseChangeIso (ULift.{u} ℤ) R (Fin N → ULift.{u} ℤ) ≪≫
    pullback.congrHom (Proj.toSpecCoeff_homogeneousSubmodule (ULift.{u} ℤ) (Fin N → ULift.{u} ℤ))
      (specULiftZIsTerminal.hom_ext _ _)
/-- Compatibility of `projSpaceSchemeIsoOver` with the structure morphisms to `Spec R`. -/
@[reassoc (attr := simp)] lemma projSpaceSchemeIsoOver_hom_proj (R : Type u) [CommRing R] (N : ℕ) :
    (projSpaceSchemeIsoOver R N).hom ≫ projSpaceProj (Spec (.of R)) N = projSpaceToSpec R N := by
  let _ : Algebra (ULift.{u} ℤ) R := uliftIntAlgebra R
  dsimp only [projSpaceSchemeIsoOver]
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, pullback.congrHom_hom,
    pullback.lift_snd, Category.comp_id, Proj.symmetricAlgebraBaseChangeIso_hom_snd,
    Proj.toSpecCoeff_homogeneousSubmodule, Proj.symmetricAlgebraMapIso_hom_projToSpec]
private def projSpaceBaseChangeO1Step3 (A R : Type u) [CommRing A] [CommRing R] [Algebra A R]
    (N : ℕ) :
    (Scheme.Modules.pullback (Proj.baseChangeProjection (projSpaceGrading A N) R)).obj
        (projSpaceO1Scheme A N).obj ≅
      Proj.twistingSheaf (fun k ↦ (projSpaceGrading A N k).baseChange R) 1 :=
  (Scheme.Modules.pullbackCongr (Proj.baseChangeProjection_def (projSpaceGrading A N) R)).app
      (projSpaceO1Scheme A N).obj ≪≫
    @asIso _ _ _ _
      (Proj.pullbackTwistingSheafMap
        (TauCeti.GradedAlgebra.baseChangeMap R (projSpaceGrading A N))
        (HomogeneousIdeal.irrelevant_le_map_baseChangeMap R (projSpaceGrading A N)) 1)
      (TauCeti.SymmetricAlgebra.isIso_pullbackTwistingSheafMap _ _ 1)
private def projSpaceBaseChangeO1Step2 (A R : Type u) [CommRing A] [CommRing R] [Algebra A R]
    (N : ℕ) :
    (Scheme.Modules.pullback (Proj.symmetricAlgebraScalarTensorIso A R (Fin N → A)).hom).obj
        (Proj.twistingSheaf (fun k ↦ (projSpaceGrading A N k).baseChange R) 1) ≅
      Proj.twistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (R ⊗[A] (Fin N → A))) 1 :=
  let iso2 := Proj.symmetricAlgebraScalarTensorIso A R (Fin N → A)
  let L_ten := Proj.twistingSheaf
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (R ⊗[A] (Fin N → A))) 1
  let g2 := TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHomSymm (R := A) (S := R) (M := Fin N → A)
  let hg2 := HomogeneousIdeal.irrelevant_le_map_of_surjective g2.toGradedRingHom
    (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom_leftInverse
      (R := A) (S := R) (M := Fin N → A)).surjective
  let e2_inv : (Scheme.Modules.pullback iso2.inv).obj L_ten ≅
      Proj.twistingSheaf (fun k ↦ (projSpaceGrading A N k).baseChange R) 1 :=
    (Scheme.Modules.pullbackCongr (Proj.symmetricAlgebraScalarTensorIso_inv A R _)).app L_ten ≪≫
      asIso (Proj.pullbackTwistingSheafMap g2.toGradedRingHom hg2 1)
  (Scheme.Modules.pullback iso2.hom).mapIso e2_inv.symm ≪≫
    (Scheme.Modules.pullbackComp iso2.hom iso2.inv).app L_ten ≪≫
    (Scheme.Modules.pullbackCongr iso2.hom_inv_id).app L_ten ≪≫ (Scheme.Modules.pullbackId _).app _
private def projSpaceBaseChangeO1Step1 (A R : Type u) [CommRing A] [CommRing R] [Algebra A R]
    (N : ℕ) (eVec : (Fin N → R) ≃ₗ[R] (R ⊗[A] (Fin N → A))) :
    (Scheme.Modules.pullback (Proj.symmetricAlgebraMapIso R eVec.symm).hom).obj
        (Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (R ⊗[A] (Fin N → A))) 1) ≅
      (projSpaceO1Scheme R N).obj :=
  have hsurj : Function.Surjective (SymmetricAlgebra.gradedMap R eVec.symm.toLinearMap) := by
    simpa only [Function.Surjective, SymmetricAlgebra.gradedMap_apply] using
      SymmetricAlgebra.map_surjective R eVec.symm.toLinearMap eVec.symm.surjective
  (Scheme.Modules.pullbackCongr (Proj.symmetricAlgebraMapIso_hom R eVec.symm)).app _ ≪≫
    @asIso _ _ _ _
      (Proj.pullbackTwistingSheafMap (SymmetricAlgebra.gradedMap R eVec.symm.toLinearMap)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _ hsurj) 1)
      (TauCeti.SymmetricAlgebra.isIso_pullbackTwistingSheafMap _ _ 1)
/-- Pulling back $\mathcal{O}(1)$ along $\mathbb{P}^{N-1}_R \xrightarrow{\sim}
\mathbb{P}^{N-1}_{\mathrm{Spec}(R)}$ recovers $\mathcal{O}_{\mathbb{P}^{N-1}_R}(1)$. -/
def projSpaceSchemeIsoOverO1Iso (R : Type u) [CommRing R] (N : ℕ) :
    (InvertibleSheaf.pullback (projSpaceSchemeIsoOver R N).hom).obj
        (projSpaceO1 (Spec (.of R)) N) ≅
      projSpaceO1Scheme R N := by
  let _ : Algebra (ULift.{u} ℤ) R := uliftIntAlgebra R
  let eVec := projSpaceVecBaseChangeEquiv R N
  let f1 := (Proj.symmetricAlgebraMapIso R eVec.symm).hom
  let f2 := (Proj.symmetricAlgebraScalarTensorIso (ULift.{u} ℤ) R (Fin N → ULift.{u} ℤ)).hom
  let f3 := Proj.baseChangeProjection (projSpaceGrading (ULift.{u} ℤ) N) R
  have hToZ : (projSpaceSchemeIsoOver R N).hom ≫ projSpaceToZ (Spec (.of R)) N =
      f1 ≫ f2 ≫ f3 := by
    dsimp only [projSpaceSchemeIsoOver, f1, f2, f3]
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, pullback.congrHom_hom,
      pullback.lift_fst, Category.comp_id, Proj.symmetricAlgebraBaseChangeIso_hom_fst]
  refine ObjectProperty.isoMk (SheafOfModules.isInvertible _) <|
    eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
    (Scheme.Modules.pullback (projSpaceSchemeIsoOver R N).hom).mapIso
      (eqToIso (InvertibleSheaf.pullback_obj_obj _ _)) ≪≫
    (Scheme.Modules.pullbackComp (projSpaceSchemeIsoOver R N).hom
      (projSpaceToZ (Spec (.of R)) N)).app _ ≪≫
    (Scheme.Modules.pullbackCongr hToZ).app _ ≪≫
    ((Scheme.Modules.pullbackComp f1 (f2 ≫ f3)).app _).symm ≪≫
    (Scheme.Modules.pullback f1).mapIso
      (((Scheme.Modules.pullbackComp f2 f3).app _).symm ≪≫
        (Scheme.Modules.pullback f2).mapIso (projSpaceBaseChangeO1Step3 (ULift.{u} ℤ) R N) ≪≫
        projSpaceBaseChangeO1Step2 (ULift.{u} ℤ) R N) ≪≫
    projSpaceBaseChangeO1Step1 (ULift.{u} ℤ) R N eVec
/-- Pulling back the relative hyperplane class $\xi$ along `projSpaceSchemeIsoOver` recovers the
affine-model hyperplane class $\xi_R$. -/
theorem projSpaceHyperplaneClass_spec_eq (R : Type u) [CommRing R] (N n : ℕ)
    (hn : IsUnit (n : R)) :
    let hnSpec : IsUnit (n : Γ(Spec (.of R), ⊤)) := by
      simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of R)).inv.hom
    smallEtaleMuCohomologyPullback (projSpaceSchemeIsoOver R N).hom n 2
        (projSpaceHyperplaneClass (Spec (.of R)) N n hnSpec) =
      projSpaceHyperplaneClassScheme R N n hn := by
  intro hnSpec
  change smallEtaleMuCohomologyPullback (projSpaceSchemeIsoOver R N).hom n 2
      (etaleFirstChernClass (projSpaceOver (Spec (.of R)) N) n _
        (Additive.ofMul (LineBundleClass.mk (projSpaceO1 (Spec (.of R)) N)))) =
    etaleFirstChernClass (projSpaceScheme R N) n _
      (Additive.ofMul (LineBundleClass.mk (projSpaceO1Scheme R N)))
  rw [etaleFirstChernClass_pullback, toMul_ofMul, LineBundleClass.pullback_mk]; congr 1
  exact congrArg Additive.ofMul (LineBundleClass.mk_eq_mk_iff.mpr
    ⟨((SheafOfModules.isInvertible _).ι).mapIso (projSpaceSchemeIsoOverO1Iso R N)⟩)
/-- Pulling back $\xi^j$ along `projSpaceSchemeIsoOver` recovers the affine-model power
$\xi_R^j$. -/
theorem projSpaceHyperplanePow_spec_eq (R : Type u) [CommRing R] (N n : ℕ) [NeZero n]
    (hn : IsUnit (n : R)) (j : ℕ) :
    let hnSpec : IsUnit (n : Γ(Spec (.of R), ⊤)) := by
      simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of R)).inv.hom
    smallEtaleTateTwistCohomologyPullback (projSpaceSchemeIsoOver R N).hom n
        (isUnit_natCast_of_hom (projSpaceProj (Spec (.of R)) N) hnSpec) j (2 * j)
        (projSpaceHyperplanePow (Spec (.of R)) N n hnSpec j) =
      projSpaceHyperplanePowScheme R N n hn j := by
  intro hnSpec; induction j with
  | zero =>
      exact smallEtaleTateTwistCohomologyPullback_one_unit (projSpaceSchemeIsoOver R N).hom n _
  | succ j ih =>
      have h1 : smallEtaleTateTwistCohomologyPullback (projSpaceSchemeIsoOver R N).hom n
            (isUnit_natCast_of_hom (projSpaceProj (Spec (.of R)) N) hnSpec) 1 2
            (projSpaceHyperplaneClassTate (Spec (.of R)) N n hnSpec) =
          projSpaceHyperplaneClassSchemeTate R N n hn :=
        (smallEtaleTateTwistCohomologyPullback_one (projSpaceSchemeIsoOver R N).hom n
          (isUnit_natCast_of_hom (projSpaceProj (Spec (.of R)) N) hnSpec) 2
          (projSpaceHyperplaneClass (Spec (.of R)) N n hnSpec)).trans
          (congrArg (Sheaf.H.map (smallEtaleTateTwistOneIso (projSpaceScheme R N) n).inv 2)
            (projSpaceHyperplaneClass_spec_eq R N n hn))
      have hcast : ∀ {a b : ℤ} (h : a = b) (α : (smallEtaleTateTwist
            (projSpaceOver (Spec (.of R)) N) n a).H (2 * j + 2)),
          smallEtaleTateTwistCohomologyPullback (projSpaceSchemeIsoOver R N).hom n
            (isUnit_natCast_of_hom (projSpaceProj (Spec (.of R)) N) hnSpec) b (2 * j + 2)
            (Sheaf.H.map (eqToHom (by rw [h])) (2 * j + 2) α) =
          Sheaf.H.map (eqToHom (by rw [h])) (2 * j + 2)
            (smallEtaleTateTwistCohomologyPullback (projSpaceSchemeIsoOver R N).hom n
              (isUnit_natCast_of_hom (projSpaceProj (Spec (.of R)) N) hnSpec) a (2 * j + 2) α) := by
        rintro a _ rfl α; simp
      exact (hcast (by omega : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ))
        (etaleTateCup (projSpaceOver (Spec (.of R)) N) n
          (isUnit_natCast_of_hom (projSpaceProj (Spec (.of R)) N) hnSpec)
          j 1 (2 * j) 2 (projSpaceHyperplanePow (Spec (.of R)) N n hnSpec j)
          (projSpaceHyperplaneClassTate (Spec (.of R)) N n hnSpec))).trans
        (congrArg (Sheaf.H.map (eqToHom (by rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by omega]))
          (2 * j + 2)) ((etaleTateCup_pullback _ _ _ _ _ _ _ _ _).trans (by rw [ih, h1])))
/-- The $\mathrm{GL}_N(R)$-action on the relative model $\mathbb{P}^{N-1}_{\mathrm{Spec}(R)}$
over $\mathrm{Spec}(R)$, transported along `projSpaceSchemeIsoOver R N`. -/
@[expose] def projSpaceOverGLAut (R : Type u) [CommRing R] (N : ℕ) :
    Matrix.GeneralLinearGroup (Fin N) R →* Aut (projSpaceOver (Spec (.of R)) N) :=
  (projSpaceSchemeIsoOver R N).conjAut.toMonoidHom.comp (projSpaceGLAut R N)
/-- Every $g \in \mathrm{GL}_N(R)$ preserves the structure morphism to $\mathrm{Spec}(R)$. -/
@[reassoc (attr := simp)] lemma projSpaceOverGLAut_hom_proj (R : Type u) [CommRing R] (N : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin N) R) :
    (projSpaceOverGLAut R N g).asIso.hom ≫ projSpaceProj (Spec (.of R)) N =
      projSpaceProj (Spec (.of R)) N := by
  have hinv : (projSpaceSchemeIsoOver R N).inv ≫ projSpaceToSpec R N =
      projSpaceProj (Spec (.of R)) N := by
    rw [← projSpaceSchemeIsoOver_hom_proj R N, Iso.inv_hom_id_assoc]
  change ((projSpaceSchemeIsoOver R N).inv ≫ (projSpaceGLAut R N g).asIso.hom ≫
    (projSpaceSchemeIsoOver R N).hom) ≫ projSpaceProj (Spec (.of R)) N = _
  rw [Category.assoc, Category.assoc, projSpaceSchemeIsoOver_hom_proj,
    projSpaceGLAut_hom_toSpec, hinv]
private lemma isIso_appTop_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] : IsIso f.appTop :=
  ⟨(inv f).appTop, by rw [← Scheme.Hom.comp_appTop, IsIso.inv_hom_id, Scheme.Hom.id_appTop],
    by rw [← Scheme.Hom.comp_appTop, IsIso.hom_inv_id, Scheme.Hom.id_appTop]⟩
private lemma isIso_projSpaceBaseChangeMap {S T : Scheme.{u}} (f : S ⟶ T) [IsIso f] (N : ℕ) :
    IsIso (projSpaceBaseChangeMap f N) := ⟨projSpaceBaseChangeMap (inv f) N,
  by rw [← projSpaceBaseChangeMap_comp, IsIso.hom_inv_id, projSpaceBaseChangeMap_id],
  by rw [← projSpaceBaseChangeMap_comp, IsIso.inv_hom_id, projSpaceBaseChangeMap_id]⟩
/-- For $N \ge 1$, $\mathbb{P}^{N-1}_R \to \mathrm{Spec}(R)$ is bijective on global sections. -/
theorem bijective_projSpaceToSpec_appTop (R : Type u) [CommRing R] (N : ℕ) (hN : 1 ≤ N) :
    Function.Bijective (projSpaceToSpec R N).appTop := by
  by_cases h1 : N = 1
  · subst h1; exact (ConcreteCategory.isIso_iff_bijective (projSpaceToSpec R 1).appTop).mp
      (isIso_appTop_of_isIso _)
  · have : Nontrivial (Fin N) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    let 𝒜 := projSpaceGrading R N; let b := Pi.basisFun R (Fin N)
    let e0 := TauCeti.SymmetricAlgebra.homogeneousSubmoduleZeroEquiv R (Fin N → R)
    let eTw := TauCeti.SymmetricAlgebra.homogeneousSubmoduleLinearEquivTwistingSheafTop 0 b
    let eSec := Proj.sectionsLinearEquivTwistingSheafZero 𝒜 ⊤
    let eSpec := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
    have hcomm : ⇑eSec ∘ ⇑(projSpaceToSpec R N).appTop = ⇑eTw ∘ ⇑e0.symm ∘ ⇑eSpec :=
      funext fun s ↦ Proj.twistingSheaf.ext fun x ↦ by
        change (((projSpaceToSpec R N).appTop s).1 x).val = (eTw (e0.symm (eSpec s))).1 x
        rw [TauCeti.SymmetricAlgebra.homogeneousSubmoduleLinearEquivTwistingSheafTop_apply,
          Proj.toTwistingSheaf_apply_apply]
        have hval := TauCeti.SymmetricAlgebra.val_baseRingToGlobalSections_apply (R := R)
          (M := Fin N → R) (eSpec s) x
        have hbase : Scheme.Modules.baseRingToGlobalSections R (projSpaceScheme R N) (eSpec s) =
            (projSpaceToSpec R N).appTop s := by
          rw [Scheme.Modules.baseRingToGlobalSections_apply,
            TauCeti.SymmetricAlgebra.over_eq_projToSpec]
          exact congrArg (projSpaceToSpec R N).appTop ((Scheme.ΓSpecIso (.of R)).hom_inv_id_apply s)
        rw [hbase] at hval
        exact hval.trans (congrArg (Localization.mk · 1)
          (TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleZeroEquiv_symm_apply R (Fin N → R)
            (eSpec s)).symm)
    exact (Function.Bijective.of_comp_iff' eSec.bijective _).mp <| by
      rw [hcomm]; exact eTw.bijective.comp (e0.symm.bijective.comp eSpec.bijective)
/-- For every base scheme $S$ and every $N \ge 1$, the projection $\pi : \mathbb{P}^{N-1}_S \to S$
induces a bijection $\Gamma(S, \top) \xrightarrow{\sim} \Gamma(\mathbb{P}^{N-1}_S, \top)$. -/
theorem bijective_projSpaceProj_appTop (S : Scheme.{u}) (N : ℕ) (hN : 1 ≤ N) :
    Function.Bijective (projSpaceProj S N).appTop := by
  let π := projSpaceProj S N; let cov := S.affineCover
  have hOpen (U : S.Opens) (hU : IsAffineOpen U) : Function.Bijective (π.app U) := by
    have _ : IsAffine U.toScheme := hU
    have hUiso : projSpaceProj U.toScheme N ≫ U.ι = projSpaceBaseChangeMap U.ι N ≫ π :=
      (projSpaceBaseChangeMap_proj U.ι N).symm
    have h1 : Function.Bijective (projSpaceProj U.toScheme N).appTop := by
      have hSpec : (projSpaceSchemeIsoOver Γ(U.toScheme, ⊤) N).hom ≫
          projSpaceBaseChangeMap U.toScheme.isoSpec.inv N ≫ projSpaceProj U.toScheme N =
          projSpaceToSpec Γ(U.toScheme, ⊤) N ≫ U.toScheme.isoSpec.inv := by
        rw [projSpaceBaseChangeMap_proj, ← Category.assoc]
        exact congrArg (· ≫ U.toScheme.isoSpec.inv) (projSpaceSchemeIsoOver_hom_proj _ N)
      have hcomp := congrArg Scheme.Hom.appTop hSpec; simp only [Scheme.Hom.comp_appTop] at hcomp
      have hbij1 := bijective_projSpaceToSpec_appTop Γ(U.toScheme, ⊤) N hN
      have hbij2 : Function.Bijective U.toScheme.isoSpec.inv.appTop :=
        (ConcreteCategory.isIso_iff_bijective _).mp (isIso_appTop_of_isIso _)
      have hbij3 : Function.Bijective (projSpaceSchemeIsoOver Γ(U.toScheme, ⊤) N).hom.appTop :=
        (ConcreteCategory.isIso_iff_bijective _).mp (isIso_appTop_of_isIso _)
      have _ := isIso_projSpaceBaseChangeMap U.toScheme.isoSpec.inv N
      have hbij4 : Function.Bijective (projSpaceBaseChangeMap U.toScheme.isoSpec.inv N).appTop :=
        (ConcreteCategory.isIso_iff_bijective _).mp (isIso_appTop_of_isIso _)
      refine (Function.Bijective.of_comp_iff' (hbij3.comp hbij4) _).mp ?_
      have : (⇑(projSpaceSchemeIsoOver Γ(U.toScheme, ⊤) N).hom.appTop ∘
          ⇑(projSpaceBaseChangeMap U.toScheme.isoSpec.inv N).appTop ∘
          ⇑(projSpaceProj U.toScheme N).appTop) =
          ⇑(projSpaceToSpec Γ(U.toScheme, ⊤) N).appTop ∘ ⇑U.toScheme.isoSpec.inv.appTop :=
        funext fun x ↦ by simpa only [Function.comp_apply, ← ConcreteCategory.comp_apply] using
          ConcreteCategory.congr_hom hcomp x
      rw [Function.comp_assoc, this]; exact hbij1.comp hbij2
    have _ : IsOpenImmersion (projSpaceBaseChangeMap U.ι N) :=
      MorphismProperty.of_isPullback (isPullback_projSpaceBaseChange U.ι N).flip inferInstance
    have hRange : (projSpaceBaseChangeMap U.ι N).opensRange = π ⁻¹ᵁ U := by
      have hEq : projSpaceBaseChangeMap U.ι N = (projSpaceBaseChangeIso U.ι N).hom ≫
          pullback.fst π U.ι := ((isPullback_projSpaceBaseChange U.ι N).isoPullback_hom_fst).symm
      have hPB : ((projSpaceBaseChangeIso U.ι N).hom ≫ pullback.fst π U.ι).opensRange =
          π ⁻¹ᵁ U := by
        rw [Scheme.Hom.opensRange_comp_of_isIso]; apply Opens.ext
        change Set.range (pullback.fst π U.ι) = (π ⁻¹ᵁ U : Set _)
        rw [IsOpenImmersion.range_pullbackFst, U.opensRange_ι]
      exact Opens.ext ((congrArg (fun m : projSpaceOver U.toScheme N ⟶ projSpaceOver S N ↦
        Set.range m) hEq).trans (congrArg SetLike.coe hPB))
    have hPreU : U.ι ⁻¹ᵁ U = ⊤ := by ext x; simp
    have h1' : Function.Bijective ((projSpaceProj U.toScheme N).app (U.ι ⁻¹ᵁ U)) := by
      have hnatTop := (projSpaceProj U.toScheme N).naturality (eqToIso hPreU).hom.op
      have hBijL : Function.Bijective (U.toScheme.presheaf.map (eqToIso hPreU).hom.op) :=
        (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
      have hBijR : Function.Bijective ((projSpaceOver U.toScheme N).presheaf.map
          ((Opens.map (projSpaceProj U.toScheme N).base).map (eqToIso hPreU).hom).op) :=
        (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
      refine (Function.Bijective.of_comp_iff _ hBijL).mp ?_
      have : ⇑((projSpaceProj U.toScheme N).app (U.ι ⁻¹ᵁ U)) ∘
          ⇑(U.toScheme.presheaf.map (eqToIso hPreU).hom.op) =
          ⇑((projSpaceOver U.toScheme N).presheaf.map
            ((Opens.map (projSpaceProj U.toScheme N).base).map (eqToIso hPreU).hom).op) ∘
          ⇑(projSpaceProj U.toScheme N).appTop :=
        funext fun x ↦ ConcreteCategory.congr_hom hnatTop x
      rw [this]; exact hBijR.comp h1
    have hnat := Scheme.Hom.congr_app hUiso U; rw [Scheme.Hom.comp_app, Scheme.Hom.comp_app] at hnat
    have hBijIota : Function.Bijective (U.ι.app U) :=
      (ConcreteCategory.isIso_iff_bijective _).mp (U.ι.isIso_app U U.opensRange_ι.symm.le)
    have hBijBC : Function.Bijective ((projSpaceBaseChangeMap U.ι N).app (π ⁻¹ᵁ U)) :=
      (ConcreteCategory.isIso_iff_bijective _).mp
        ((projSpaceBaseChangeMap U.ι N).isIso_app (π ⁻¹ᵁ U) hRange.symm.le)
    have hPreEq : (projSpaceProj U.toScheme N ≫ U.ι) ⁻¹ᵁ U =
        (projSpaceBaseChangeMap U.ι N ≫ π) ⁻¹ᵁ U := by rw [hUiso]
    have hBijEq : Function.Bijective ((projSpaceOver U.toScheme N).presheaf.map
        (eqToHom hPreEq).op) := (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
    exact (Function.Bijective.of_comp_iff' (hBijEq.comp hBijBC) _).mp <| by
      have : (⇑((projSpaceOver U.toScheme N).presheaf.map (eqToHom hPreEq).op) ∘
          ⇑((projSpaceBaseChangeMap U.ι N).app (π ⁻¹ᵁ U))) ∘ ⇑(π.app U) =
          ⇑((projSpaceProj U.toScheme N).app (U.ι ⁻¹ᵁ U)) ∘ ⇑(U.ι.app U) :=
        funext fun x ↦ (ConcreteCategory.congr_hom hnat x).symm
      rw [this]; exact h1'.comp hBijIota
  have hCov : ⨆ i : cov.I₀, (cov.f i).opensRange = ⊤ := by
    rw [eq_top_iff]; intro x _; obtain ⟨i, y, hy⟩ := cov.exists_eq x
    exact Opens.mem_iSup.mpr ⟨i, y, hy⟩
  have hCovPB : ⨆ i : cov.I₀, π ⁻¹ᵁ (cov.f i).opensRange = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hCov, Scheme.Hom.preimage_top]
  refine ⟨fun a b hab ↦ ?_, fun s ↦ ?_⟩
  · refine S.sheaf.eq_of_locally_eq' (fun i ↦ (cov.f i).opensRange) ⊤
      (fun i ↦ homOfLE le_top) hCov.ge a b fun i ↦ ?_
    apply (hOpen (cov.f i).opensRange (isAffineOpen_opensRange (cov.f i))).1
    change (π.app _) (S.presheaf.map _ a) = (π.app _) (S.presheaf.map _ b)
    have h1 := ConcreteCategory.congr_hom
      (π.naturality (homOfLE (le_top (a := (cov.f i).opensRange))).op) a
    have h2 := ConcreteCategory.congr_hom
      (π.naturality (homOfLE (le_top (a := (cov.f i).opensRange))).op) b
    change (π.app _) (S.presheaf.map _ a) = (projSpaceOver S N).presheaf.map _ (π.appTop a) at h1
    change (π.app _) (S.presheaf.map _ b) = (projSpaceOver S N).presheaf.map _ (π.appTop b) at h2
    rw [h1, h2, hab]
  · let U (i : cov.I₀) := (cov.f i).opensRange
    have hsec (i : cov.I₀) := (hOpen (U i) (isAffineOpen_opensRange (cov.f i))).2
      ((projSpaceOver S N).presheaf.map (homOfLE le_top).op s)
    let a (i : cov.I₀) : Γ(S, U i) := (hsec i).choose
    have ha (i : cov.I₀) : π.app (U i) (a i) =
        (projSpaceOver S N).presheaf.map (homOfLE le_top).op s := (hsec i).choose_spec
    have hcompat (i j : cov.I₀) :
        S.presheaf.map (homOfLE inf_le_left : U i ⊓ U j ⟶ U i).op (a i) =
          S.presheaf.map (homOfLE inf_le_right : U i ⊓ U j ⟶ U j).op (a j) := by
      have hcovIJ : U i ⊓ U j ≤
          ⨆ (V : {V : S.Opens // IsAffineOpen V ∧ V ≤ U i ⊓ U j}), V.1 := fun x hx ↦ by
        obtain ⟨_, ⟨V, hVaff, rfl⟩, hxV, hVle⟩ :=
          S.isBasis_affineOpens.exists_subset_of_mem_open hx (U i ⊓ U j).isOpen
        exact Opens.mem_iSup.mpr ⟨⟨V, hVaff, hVle⟩, hxV⟩
      refine S.sheaf.eq_of_locally_eq' (fun V : {V : S.Opens // IsAffineOpen V ∧ V ≤ U i ⊓ U j} ↦
        V.1) (U i ⊓ U j) (fun V ↦ homOfLE V.2.2) hcovIJ _ _ fun V ↦ ?_
      apply (hOpen V.1 V.2.1).1
      change (π.app V.1) (S.presheaf.map _ (S.presheaf.map _ (a i))) =
        (π.app V.1) (S.presheaf.map _ (S.presheaf.map _ (a j)))
      have hL : S.presheaf.map (homOfLE V.2.2).op (S.presheaf.map (homOfLE inf_le_left :
            U i ⊓ U j ⟶ U i).op (a i)) = S.presheaf.map (homOfLE (V.2.2.trans inf_le_left)).op
            (a i) := by rw [← ConcreteCategory.comp_apply, ← S.presheaf.map_comp]; rfl
      have hR : S.presheaf.map (homOfLE V.2.2).op (S.presheaf.map (homOfLE inf_le_right :
            U i ⊓ U j ⟶ U j).op (a j)) = S.presheaf.map (homOfLE (V.2.2.trans inf_le_right)).op
            (a j) := by rw [← ConcreteCategory.comp_apply, ← S.presheaf.map_comp]; rfl
      rw [hL, hR]
      have h1 := ConcreteCategory.congr_hom
        (π.naturality (homOfLE (V.2.2.trans inf_le_left)).op) (a i)
      have h2 := ConcreteCategory.congr_hom
        (π.naturality (homOfLE (V.2.2.trans inf_le_right)).op) (a j)
      change π.app V.1 (S.presheaf.map _ (a i)) = _ at h1
      change π.app V.1 (S.presheaf.map _ (a j)) = _ at h2
      rw [h1, h2, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ha i, ha j,
        ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← (projSpaceOver S N).presheaf.map_comp, ← (projSpaceOver S N).presheaf.map_comp]; rfl
    obtain ⟨t, ht⟩ := S.sheaf.existsUnique_gluing U a hcompat
    refine ⟨S.presheaf.map (eqToHom hCov.symm).op t, (projSpaceOver S N).sheaf.eq_of_locally_eq'
      (fun i ↦ π ⁻¹ᵁ U i) ⊤ (fun i ↦ homOfLE le_top) hCovPB.ge _ _ fun i ↦ ?_⟩
    change (projSpaceOver S N).presheaf.map (homOfLE le_top).op (π.appTop (S.presheaf.map _ t)) =
      (projSpaceOver S N).presheaf.map (homOfLE le_top).op s
    have h1 := ConcreteCategory.congr_hom (π.naturality (homOfLE (le_top (a := U i))).op)
      (S.presheaf.map (eqToHom hCov.symm).op t)
    change π.app (U i) (S.presheaf.map _ (S.presheaf.map _ t)) =
      (projSpaceOver S N).presheaf.map (homOfLE le_top).op (π.appTop (S.presheaf.map _ t)) at h1
    have hS : S.presheaf.map (homOfLE (le_top (a := U i))).op
        (S.presheaf.map (eqToHom hCov.symm).op t) = a i := by
      rw [← ConcreteCategory.comp_apply, ← S.presheaf.map_comp]; exact ht.1 i
    rw [← h1, hS, ha i]
/-- **Unconditional $\mu_n \xrightarrow{\sim} \pi_{*, \mathrm{ét}} \mu_n$**: for every $S$,
$N \ge 1$, and $n \in \mathbb{N}$, $\mu_{n, S} \to \pi_{*, \mathrm{ét}} \mu_{n, \mathbb{P}}$ is an
isomorphism of small étale abelian sheaves. -/
theorem isIso_smallEtaleMuPushforwardHom_projSpaceProj (S : Scheme.{u}) (N : ℕ) (hN : 1 ≤ N)
    (n : ℕ) : IsIso (smallEtaleMuPushforwardHom (projSpaceProj S N) n) := by
  let π := projSpaceProj S N
  have hApp (U : S.Etaleᵒᵖ) : IsIso ((smallEtaleMuPushforwardHom π n).hom.app U) := by
    let V := ((Scheme.Etale.forget S).obj U.unop).left
    let v : V ⟶ S := ((Scheme.Etale.forget S).obj U.unop).hom
    let W := ((Scheme.Etale.forget (projSpaceOver S N)).obj
      (π.smallEtaleBaseChange.obj U.unop)).left
    let eW : projSpaceOver V N ≅ W := projSpaceBaseChangeIso v N ≪≫ pullbackSymmetry π v ≪≫
      (Comma.leftIso (π.smallEtaleBaseChangeCompForgetIso.app U.unop)).symm
    have hcomm : eW.hom ≫ (Comma.leftIso (π.smallEtaleBaseChangeCompForgetIso.app U.unop)).hom ≫
        pullback.fst v π = projSpaceProj V N := by
      dsimp only [eW]; simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
        pullbackSymmetry_hom_comp_fst]
      exact (isPullback_projSpaceBaseChange v N).isoPullback_hom_snd
    have hAppTop : Function.Bijective ((Comma.leftIso
        (π.smallEtaleBaseChangeCompForgetIso.app U.unop)).hom ≫ pullback.fst v π).appTop := by
      have h2 := congrArg Scheme.Hom.appTop hcomm; rw [Scheme.Hom.comp_appTop] at h2
      have h3 : Function.Bijective eW.hom.appTop :=
        (ConcreteCategory.isIso_iff_bijective _).mp (isIso_appTop_of_isIso eW.hom)
      exact (Function.Bijective.of_comp_iff' h3 _).mp <| by
        have : ⇑eW.hom.appTop ∘ ⇑(((Comma.leftIso
            (π.smallEtaleBaseChangeCompForgetIso.app U.unop)).hom ≫
            pullback.fst v π).appTop) = ⇑(projSpaceProj V N).appTop := funext fun x ↦ by
          simpa only [Function.comp_apply, ← ConcreteCategory.comp_apply] using
            ConcreteCategory.congr_hom h2 x
        rw [this]; exact bijective_projSpaceProj_appTop V N hN
    rw [ConcreteCategory.isIso_iff_bijective]
    have hRing : ⇑(π.smallEtaleStructureSheafPushforwardHom.hom.app U) = ⇑((Comma.leftIso
        (π.smallEtaleBaseChangeCompForgetIso.app U.unop)).hom ≫ pullback.fst v π).appTop :=
      funext fun x ↦ by rw [Scheme.Hom.smallEtaleStructureSheafPushforwardHom_app]; rfl
    let φ := (π.smallEtaleStructureSheafPushforwardHom.hom.app U).hom
    have hRingBij : Function.Bijective φ := hRing.symm ▸ hAppTop
    let e := RingEquiv.ofBijective φ hRingBij
    change Function.Bijective (MonoidHom.toAdditive (restrictRootsOfUnity φ n))
    refine ⟨fun _ _ hab ↦ Additive.toMul.injective <| Subtype.ext <| Units.ext <|
        hRingBij.1 (congrArg (fun u ↦ u.toMul.1.1) hab), fun y ↦ ?_⟩
    refine ⟨Additive.ofMul ⟨Units.map e.symm.toMonoidHom y.toMul.1, by
        rw [mem_rootsOfUnity, ← map_pow, (mem_rootsOfUnity n y.toMul.1).mp y.toMul.2, map_one]⟩,
      Additive.toMul.injective <| Subtype.ext <| Units.ext (e.apply_symm_apply y.toMul.1.1)⟩
  have : IsIso ((sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u}).map
      (smallEtaleMuPushforwardHom π n)) := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ hApp
  exact isIso_of_fully_faithful (sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u}) _
end AffineComparison
section AffineComplement
/-- Affine $d$-space $\mathbb{A}^d_R = \mathrm{Spec}(R[T_0, \dots, T_{d-1}])$. -/
abbrev affineSpaceScheme (R : Type u) [CommRing R] (d : ℕ) : Scheme.{u} :=
  Spec (.of (MvPolynomial (Fin d) R))
/-- Structure morphism $\mathbb{A}^d_R \to \mathrm{Spec}(R)$. -/
abbrev affineSpaceToSpec (R : Type u) [CommRing R] (d : ℕ) :
    affineSpaceScheme R d ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin d) R))
/-- Standard affine open chart $D_+(X_d) \hookrightarrow \mathbb{P}^d_R$. -/
@[expose] def projSpaceLastChartImmersion (R : Type u) [CommRing R] (d : ℕ) :
    Spec (.of (HomogeneousLocalization.Away (projSpaceGrading R (d + 1))
      (projSpaceLastCoord R d))) ⟶ projSpaceScheme R (d + 1) :=
  Proj.awayι (projSpaceGrading R (d + 1)) (projSpaceLastCoord R d)
    (projSpaceLastCoord_mem R d) one_pos
/-- The standard chart immersion $D_+(X_d) \hookrightarrow \mathbb{P}^d_R$ is open. -/
instance instIsOpenImmersionProjSpaceLastChart (R : Type u) [CommRing R] (d : ℕ) :
    IsOpenImmersion (projSpaceLastChartImmersion R d) :=
  inferInstanceAs (IsOpenImmersion (Proj.awayι _ _ _ _))
/-- Evaluation $\mathrm{Sym}_R(R^{d+1}) \to R[T_0, \dots, T_{d-1}]$ sending $X_i \mapsto T_i$
($i < d$) and $X_d \mapsto 1$. -/
@[expose] def projSpaceDehomogenizeHom (R : Type u) [CommRing R] (d : ℕ) :
    SymmetricAlgebra R (Fin (d + 1) → R) →ₐ[R] MvPolynomial (Fin d) R :=
  SymmetricAlgebra.lift (R := R)
    { toFun := fun v ↦ (∑ i : Fin d, MvPolynomial.C (v i.castSucc) * MvPolynomial.X i) +
        MvPolynomial.C (v (Fin.last d))
      map_add' := fun v w ↦ by simp [map_add, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun r v ↦ by
        simp [map_mul, Algebra.smul_def, mul_add, Finset.mul_sum, mul_assoc] }
/-- Dehomogenization sends $X_d$ to $1$. -/
@[simp] lemma projSpaceDehomogenizeHom_lastCoord (R : Type u) [CommRing R] (d : ℕ) :
    projSpaceDehomogenizeHom R d (projSpaceLastCoord R d) = 1 := by
  change projSpaceDehomogenizeHom R d
    (SymmetricAlgebra.ι R (Fin (d + 1) → R) (Pi.single (Fin.last d) (1 : R))) = 1
  simp only [projSpaceDehomogenizeHom, SymmetricAlgebra.lift_ι_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same, map_one]
  rw [Finset.sum_eq_zero (fun i _ ↦ by
    rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i), map_zero, zero_mul]), zero_add]
/-- Dehomogenization sends $X_i$ ($i < d$) to $T_i$. -/
@[simp] lemma projSpaceDehomogenizeHom_castSucc (R : Type u) [CommRing R] (d : ℕ) (i : Fin d) :
    projSpaceDehomogenizeHom R d
      (SymmetricAlgebra.ι R (Fin (d + 1) → R) (Pi.single i.castSucc (1 : R))) =
      MvPolynomial.X i := by
  simp only [projSpaceDehomogenizeHom, SymmetricAlgebra.lift_ι_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm, map_zero, add_zero, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne (fun h ↦ hji (Fin.castSucc_injective d h)), map_zero, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi
/-- Ring equivalence $(\mathrm{Sym}_R(R^{d+1}))_{(X_d)} \simeq R[T_0, \dots, T_{d-1}]$. -/
@[expose] def projSpaceLastChartRingEquiv (R : Type u) [CommRing R] (d : ℕ) :
    HomogeneousLocalization.Away (projSpaceGrading R (d + 1)) (projSpaceLastCoord R d) ≃+*
      MvPolynomial (Fin d) R :=
  let toFun : HomogeneousLocalization.Away (projSpaceGrading R (d + 1))
      (projSpaceLastCoord R d) →+* MvPolynomial (Fin d) R :=
    HomogeneousLocalization.Away.lift (projSpaceGrading R (d + 1))
      (projSpaceDehomogenizeHom R d).toRingHom
      (by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, projSpaceDehomogenizeHom_lastCoord]
          exact isUnit_one)
  let invFun : MvPolynomial (Fin d) R →+*
      HomogeneousLocalization.Away (projSpaceGrading R (d + 1)) (projSpaceLastCoord R d) :=
    (MvPolynomial.aeval fun i : Fin d ↦
      HomogeneousLocalization.Away.mk (projSpaceGrading R (d + 1)) (projSpaceLastCoord_mem R d) 1
        (SymmetricAlgebra.ι R (Fin (d + 1) → R) (Pi.single i.castSucc (1 : R))) (by simp)).toRingHom
  have hRight : Function.RightInverse invFun toFun := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C r =>
      have h1 : invFun (MvPolynomial.C r) = algebraMap R _ r := MvPolynomial.aeval_C _ r
      rw [h1, HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply]
      exact (HomogeneousLocalization.Away.lift_algebraMap ..).trans
        ((projSpaceDehomogenizeHom R d).commutes r)
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp]; congr 1
      have h1 : invFun (MvPolynomial.X i) = HomogeneousLocalization.Away.mk
          (projSpaceGrading R (d + 1)) (projSpaceLastCoord_mem R d) 1
          (SymmetricAlgebra.ι R (Fin (d + 1) → R) (Pi.single i.castSucc (1 : R))) (by simp) :=
        MvPolynomial.aeval_X _ i
      rw [h1]; change HomogeneousLocalization.Away.lift _ _ _ _ = _
      rw [HomogeneousLocalization.Away.lift_mk]; simp [projSpaceDehomogenizeHom_lastCoord]
  have hLeft : Function.LeftInverse invFun toFun := by
    let A := SymmetricAlgebra R (Fin (d + 1) → R); let f := projSpaceLastCoord R d
    let L := Localization.Away f; let g : A →+* L := algebraMap A L
    let u : L := Localization.mk 1 (⟨f, ⟨1, pow_one _⟩⟩ : Submonoid.powers f)
    have hu_pow (k : ℕ) : u ^ k = Localization.mk 1 (⟨f ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers f) := by
      induction k with
      | zero =>
        rw [pow_zero, show (⟨f ^ 0, ⟨0, rfl⟩⟩ : Submonoid.powers f) = 1 from
          Subtype.ext (pow_zero f)]
        exact (Localization.mk_self (1 : Submonoid.powers f)).symm
      | succ k ih => rw [pow_succ, ih, Localization.mk_mul, mul_one]; congr 1; ext; simp [pow_succ]
    have hval_mk (k : ℕ) (a : A) (ha : a ∈ projSpaceGrading R (d + 1) k) :
        (HomogeneousLocalization.Away.mk (projSpaceGrading R (d + 1))
          (projSpaceLastCoord_mem R d) k a (by simpa using ha)).val = g a * u ^ k := by
      rw [HomogeneousLocalization.Away.val_mk, hu_pow]
      change Localization.mk a _ = Localization.mk a 1 * Localization.mk 1 _
      rw [Localization.mk_mul, mul_one, one_mul]
    have hfu : g f * u = 1 := by
      change Localization.mk f 1 * Localization.mk 1 (⟨f, ⟨1, pow_one _⟩⟩ : Submonoid.powers f) = 1
      rw [Localization.mk_mul, mul_one, one_mul]
      exact Localization.mk_self (⟨f, ⟨1, pow_one _⟩⟩ : Submonoid.powers f)
    let b := Pi.basisFun R (Fin (d + 1)); let e := SymmetricAlgebra.equivMvPolynomial b
    let ψ : MvPolynomial (Fin (d + 1)) R →+* L :=
      ((algebraMap (HomogeneousLocalization.Away (projSpaceGrading R (d + 1)) f) L).comp
        invFun).comp ((projSpaceDehomogenizeHom R d).toRingHom.comp e.symm.toRingHom)
    have he_X (j : Fin (d + 1)) : e.symm (MvPolynomial.X j) =
        SymmetricAlgebra.ι R (Fin (d + 1) → R) (Pi.single j (1 : R)) := e.injective <| by
      rw [AlgEquiv.apply_symm_apply, ← Pi.basisFun_apply R (Fin (d + 1)) j]
      exact (SymmetricAlgebra.equivMvPolynomial_ι_apply b j).symm
    have hψ_C (c : R) : ψ (MvPolynomial.C c) = g (e.symm (MvPolynomial.C c)) := by
      change (invFun (projSpaceDehomogenizeHom R d (e.symm (MvPolynomial.C c)))).val = _
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, AlgHom.commutes,
        MvPolynomial.algebraMap_eq, show invFun (MvPolynomial.C c) = algebraMap R _ c from
          MvPolynomial.aeval_C _ c, HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply,
        HomogeneousLocalization.val_fromZeroRingHom, SetLike.GradeZero.coe_algebraMap]
    have hψ_X (j : Fin (d + 1)) : ψ (MvPolynomial.X j) = g (e.symm (MvPolynomial.X j)) * u := by
      change (invFun (projSpaceDehomogenizeHom R d (e.symm (MvPolynomial.X j)))).val = _
      rw [he_X j]; refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · change (invFun (projSpaceDehomogenizeHom R d f)).val = g f * u
        rw [projSpaceDehomogenizeHom_lastCoord, map_one, hfu]; exact HomogeneousLocalization.val_one
      · rw [projSpaceDehomogenizeHom_castSucc, show invFun (MvPolynomial.X i) =
            HomogeneousLocalization.Away.mk (projSpaceGrading R (d + 1))
              (projSpaceLastCoord_mem R d) 1
              (SymmetricAlgebra.ι R (Fin (d + 1) → R) (Pi.single i.castSucc (1 : R))) (by simp)
            from MvPolynomial.aeval_X _ i,
          hval_mk 1 _ (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ _), pow_one]
    have hψ_hom (q : MvPolynomial (Fin (d + 1)) R) (k : ℕ) (hq : q.IsHomogeneous k) :
        ψ q = g (e.symm q) * u ^ k := by
      conv_lhs => rw [q.as_sum]
      conv_rhs => rw [q.as_sum]
      rw [map_sum, map_sum, map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hdeg : (∑ j : Fin (d + 1), s j) = k := by
        simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum_fintype] using
          hq (MvPolynomial.mem_support_iff.mp hs)
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        map_mul, map_prod, map_mul, map_prod, map_mul, map_prod, hψ_C]
      simp only [map_pow, hψ_X, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg,
        mul_assoc]
    intro z; obtain ⟨m, num, hnum, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
      (projSpaceGrading R (d + 1)) (projSpaceLastCoord_mem R d) z
    have hnum' : num ∈ projSpaceGrading R (d + 1) m := by simpa using hnum
    apply HomogeneousLocalization.val_injective
    have hlift : toFun (HomogeneousLocalization.Away.mk (projSpaceGrading R (d + 1))
        (projSpaceLastCoord_mem R d) m num hnum) = projSpaceDehomogenizeHom R d num := by
      change HomogeneousLocalization.Away.lift _ _ _ _ = _
      rw [HomogeneousLocalization.Away.lift_mk]; simp [projSpaceDehomogenizeHom_lastCoord]
    rw [hlift, hval_mk m num hnum']
    have hres := hψ_hom (e num) m
      ((SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R _ b m num).mpr hnum')
    change (invFun (projSpaceDehomogenizeHom R d (e.symm (e num)))).val =
      g (e.symm (e num)) * u ^ m at hres
    rwa [e.symm_apply_apply] at hres
  { toFun, invFun, left_inv := hLeft, right_inv := hRight,
    map_mul' := toFun.map_mul', map_add' := toFun.map_add' }
/-- Canonical isomorphism $D_+(X_d) \cong \mathbb{A}^d_R$. -/
@[expose] def projSpaceLastChartIsoAffineSpace (R : Type u) [CommRing R] (d : ℕ) :
    Spec (.of (HomogeneousLocalization.Away (projSpaceGrading R (d + 1))
      (projSpaceLastCoord R d))) ≅ affineSpaceScheme R d :=
  Scheme.Spec.mapIso (projSpaceLastChartRingEquiv R d).symm.toCommRingCatIso.op
/-- Open immersion $\mathbb{A}^d_R \hookrightarrow \mathbb{P}^d_R$ complementing the hyperplane. -/
@[expose] def projSpaceAffineComplementIncl (R : Type u) [CommRing R] (d : ℕ) :
    affineSpaceScheme R d ⟶ projSpaceScheme R (d + 1) :=
  (projSpaceLastChartIsoAffineSpace R d).inv ≫ projSpaceLastChartImmersion R d
/-- The complement immersion $\mathbb{A}^d_R \hookrightarrow \mathbb{P}^d_R$ is open. -/
instance instIsOpenImmersionProjSpaceAffineComplementIncl (R : Type u) [CommRing R] (d : ℕ) :
    IsOpenImmersion (projSpaceAffineComplementIncl R d) :=
  inferInstanceAs (IsOpenImmersion ((projSpaceLastChartIsoAffineSpace R d).inv ≫
    projSpaceLastChartImmersion R d))
/-- Open immersion $\mathbb{A}^d_R \hookrightarrow \mathbb{P}^d_{\mathrm{Spec}(R)}$. -/
@[expose] def projSpaceOpenComplementIncl (R : Type u) [CommRing R] (d : ℕ) :
    affineSpaceScheme R d ⟶ projSpaceOver (Spec (.of R)) (d + 1) :=
  projSpaceAffineComplementIncl R d ≫ (projSpaceSchemeIsoOver R (d + 1)).hom
/-- The complement immersion $\mathbb{A}^d_R \hookrightarrow \mathbb{P}^d_{\mathrm{Spec}(R)}$
is open. -/
instance instIsOpenImmersionProjSpaceOpenComplementIncl (R : Type u) [CommRing R] (d : ℕ) :
    IsOpenImmersion (projSpaceOpenComplementIncl R d) :=
  inferInstanceAs (IsOpenImmersion (projSpaceAffineComplementIncl R d ≫
    (projSpaceSchemeIsoOver R (d + 1)).hom))
/-- Compatibility of `projSpaceOpenComplementIncl` with the structure morphisms to `Spec R`. -/
@[reassoc (attr := simp)] lemma projSpaceOpenComplementIncl_proj (R : Type u) [CommRing R]
    (d : ℕ) : projSpaceOpenComplementIncl R d ≫ projSpaceProj (Spec (.of R)) (d + 1) =
      affineSpaceToSpec R d := by
  dsimp only [projSpaceOpenComplementIncl, projSpaceAffineComplementIncl]
  rw [Category.assoc, projSpaceSchemeIsoOver_hom_proj]
  have h1 : projSpaceLastChartImmersion R d ≫ projSpaceToSpec R (d + 1) =
      Spec.map (CommRingCat.ofHom (algebraMap R (HomogeneousLocalization.Away
        (projSpaceGrading R (d + 1)) (projSpaceLastCoord R d)))) := by
    change Proj.awayι (projSpaceGrading R (d + 1)) (projSpaceLastCoord R d)
        (projSpaceLastCoord_mem R d) one_pos ≫
        TauCeti.SymmetricAlgebra.projToSpec R (Fin (d + 1) → R) = _
    rw [← Proj.toSpecCoeff_homogeneousSubmodule, Proj.awayι_toSpecCoeff]
  rw [Category.assoc, h1]; dsimp only [projSpaceLastChartIsoAffineSpace, affineSpaceToSpec,
    Functor.mapIso_inv]; change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
  change (projSpaceLastChartRingEquiv R d) (algebraMap R _ r) = MvPolynomial.C r
  dsimp only [projSpaceLastChartRingEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply]
  exact (HomogeneousLocalization.Away.lift_algebraMap ..).trans
    ((projSpaceDehomogenizeHom R d).commutes r)
/-- The open complement $\mathbb{A}^d_R$ as an object of the small étale site of
$\mathbb{P}^d_{\mathrm{Spec}(R)}$. -/
abbrev projSpaceOpenComplementEtaleObj (R : Type u) [CommRing R] (d : ℕ) :
    (projSpaceOver (Spec (.of R)) (d + 1)).Etale :=
  Scheme.Etale.mk (projSpaceOpenComplementIncl R d)
/-- The canonical monomorphism $\mathbb{A}^d_R \hookrightarrow \mathbb{P}^d_{\mathrm{Spec}(R)}$
in the small étale site of $\mathbb{P}^d_{\mathrm{Spec}(R)}$. -/
@[expose] def projSpaceOpenComplementEtaleHom (R : Type u) [CommRing R] (d : ℕ) :
    projSpaceOpenComplementEtaleObj R d ⟶
      Scheme.Etale.mk (𝟙 (projSpaceOver (Spec (.of R)) (d + 1))) :=
  (Scheme.Etale.mkIdTerminal (projSpaceOver (Spec (.of R)) (d + 1))).from _
/-- `projSpaceOpenComplementEtaleHom R d` is a monomorphism in the small étale site. -/
instance instMonoProjSpaceOpenComplementEtaleHom (R : Type u) [CommRing R] (d : ℕ) :
    Mono (projSpaceOpenComplementEtaleHom R d) :=
  ⟨fun {_} f g _ ↦ (Scheme.Etale.forget _).map_injective <| Over.OverMorphism.ext <|
    (cancel_mono (projSpaceOpenComplementIncl R d)).mp
      ((MorphismProperty.Over.w f).trans (MorphismProperty.Over.w g).symm)⟩
/-- Canonical isomorphism $\mathbb{A}^0_R \cong \mathrm{Spec}(R)$. -/
def affineSpaceZeroIso (R : Type u) [CommRing R] : affineSpaceScheme R 0 ≅ Spec (.of R) :=
  Scheme.Spec.mapIso (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm.toCommRingCatIso.op
@[simp] lemma affineSpaceZeroIso_hom_eq (R : Type u) [CommRing R] :
    (affineSpaceZeroIso R).hom = affineSpaceToSpec R 0 := by
  dsimp only [affineSpaceZeroIso, affineSpaceToSpec, Functor.mapIso_hom]; congr 1
/-! #### Open-immersion localization of `Sheaf.H'` -/
private lemma subsingleton_hom_of_isOpenImmersion {X U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (V : X.Etale) : Subsingleton (V ⟶ Scheme.Etale.mk j) :=
  ⟨fun f g ↦ (Scheme.Etale.forget X).map_injective <| Over.OverMorphism.ext <|
    (cancel_mono j).mp ((MorphismProperty.Over.w f).trans (MorphismProperty.Over.w g).symm)⟩
private lemma isZero_pUnitGrp : IsZero (AddCommGrpCat.of PUnit.{u + 1}) :=
  AddCommGrpCat.isZero_iff_subsingleton.mpr inferInstance
private def openExtZeroObj {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (G : (Over (Scheme.Etale.mk j))ᵒᵖ ⥤ AddCommGrpCat.{u}) (V : X.Etaleᵒᵖ) : AddCommGrpCat.{u} :=
  @dite _ (Nonempty (V.unop ⟶ Scheme.Etale.mk j)) (Classical.propDecidable _)
    (fun h ↦ G.obj (op (Over.mk h.some))) (fun _ ↦ AddCommGrpCat.of PUnit)
private def openExtZeroObjIsoPos {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (G : (Over (Scheme.Etale.mk j))ᵒᵖ ⥤ AddCommGrpCat.{u}) {V : X.Etaleᵒᵖ}
    (h : Nonempty (V.unop ⟶ Scheme.Etale.mk j)) :
    openExtZeroObj j G V ≅ G.obj (op (Over.mk h.some)) :=
  eqToIso (by dsimp only [openExtZeroObj]; simp only [h, ↓reduceDIte])
private lemma isZero_openExtZeroObj_of_not {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (G : (Over (Scheme.Etale.mk j))ᵒᵖ ⥤ AddCommGrpCat.{u}) {V : X.Etaleᵒᵖ}
    (h : ¬ Nonempty (V.unop ⟶ Scheme.Etale.mk j)) : IsZero (openExtZeroObj j G V) :=
  isZero_pUnitGrp.of_iso (eqToIso (by dsimp only [openExtZeroObj]; simp only [h, ↓reduceDIte]))
private def openExtZeroObjOverIso {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (G : (Over (Scheme.Etale.mk j))ᵒᵖ ⥤ AddCommGrpCat.{u}) (W : (Over (Scheme.Etale.mk j))ᵒᵖ) :
    openExtZeroObj j G (op W.unop.left) ≅ G.obj W :=
  openExtZeroObjIsoPos j G ⟨W.unop.hom⟩ ≪≫ G.mapIso (Over.isoMk (Iso.refl _)
    ((subsingleton_hom_of_isOpenImmersion j W.unop.left).elim _ _) :
    Over.mk (⟨W.unop.hom⟩ : Nonempty _).some ≅ W.unop).symm.op
private def openExtZeroPresheaf {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    ((Over (Scheme.Etale.mk j))ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ (X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) where
  obj G :=
    { obj V := openExtZeroObj j G V
      map {V W} f := @dite (openExtZeroObj j G V ⟶ openExtZeroObj j G W)
        (Nonempty (V.unop ⟶ Scheme.Etale.mk j)) (Classical.propDecidable _)
        (fun hV ↦ (openExtZeroObjIsoPos j G hV).hom ≫ G.map (Over.homMk f.unop
          ((subsingleton_hom_of_isOpenImmersion j W.unop).elim _ _) :
          Over.mk (⟨f.unop ≫ hV.some⟩ : Nonempty _).some ⟶ Over.mk hV.some).op ≫
          (openExtZeroObjIsoPos j G ⟨f.unop ≫ hV.some⟩).inv) (fun _ ↦ 0)
      map_id V := by
        by_cases hV : Nonempty (V.unop ⟶ Scheme.Etale.mk j)
        · simp only [hV, ↓reduceDIte]
          have h1 : (Over.homMk (𝟙 V).unop
              ((subsingleton_hom_of_isOpenImmersion j V.unop).elim _ _) :
              Over.mk (⟨(𝟙 V).unop ≫ hV.some⟩ : Nonempty _).some ⟶ Over.mk hV.some) = 𝟙 _ := by
            ext1; exact unop_id
          rw [h1, op_id, G.map_id, Category.id_comp, Iso.hom_inv_id]
        · exact (isZero_openExtZeroObj_of_not j G hV).eq_of_src _ _
      map_comp {V W Z} f g := by
        by_cases hV : Nonempty (V.unop ⟶ Scheme.Etale.mk j)
        · have hW : Nonempty (W.unop ⟶ Scheme.Etale.mk j) := ⟨f.unop ≫ hV.some⟩
          simp only [hV, hW, ↓reduceDIte, Category.assoc, Iso.inv_hom_id_assoc]
          congr 1; rw [← Category.assoc, ← G.map_comp, ← op_comp]; congr 3
        · exact (isZero_openExtZeroObj_of_not j G hV).eq_of_src _ _ }
  map {G₁ G₂} α :=
    { app V := @dite (openExtZeroObj j G₁ V ⟶ openExtZeroObj j G₂ V)
        (Nonempty (V.unop ⟶ Scheme.Etale.mk j)) (Classical.propDecidable _)
        (fun hV ↦ (openExtZeroObjIsoPos j G₁ hV).hom ≫ α.app (op (Over.mk hV.some)) ≫
          (openExtZeroObjIsoPos j G₂ hV).inv) (fun _ ↦ 0)
      naturality {V W} f := by
        by_cases hV : Nonempty (V.unop ⟶ Scheme.Etale.mk j)
        · have hW : Nonempty (W.unop ⟶ Scheme.Etale.mk j) := ⟨f.unop ≫ hV.some⟩
          dsimp only; simp only [hV, hW, ↓reduceDIte, Category.assoc, Iso.inv_hom_id_assoc,
            α.naturality_assoc]
        · exact (isZero_openExtZeroObj_of_not j G₁ hV).eq_of_src _ _ }
  map_id G := NatTrans.ext <| funext fun V ↦ by
    by_cases hV : Nonempty (V.unop ⟶ Scheme.Etale.mk j)
    · dsimp only; simp only [hV, ↓reduceDIte, NatTrans.id_app, Category.id_comp, Iso.hom_inv_id]
    · exact (isZero_openExtZeroObj_of_not j G hV).eq_of_src _ _
  map_comp α β := NatTrans.ext <| funext fun V ↦ by
    by_cases hV : Nonempty (V.unop ⟶ Scheme.Etale.mk j)
    · dsimp only
      simp only [hV, ↓reduceDIte, NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_assoc]
    · exact (isZero_openExtZeroObj_of_not j _ hV).eq_of_src _ _
private def openExtZeroPresheafAdj {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    openExtZeroPresheaf j ⊣
      (Functor.whiskeringLeft (Over (Scheme.Etale.mk j))ᵒᵖ X.Etaleᵒᵖ AddCommGrpCat.{u}).obj
        (Over.forget (Scheme.Etale.mk j)).op :=
  Adjunction.mkOfHomEquiv {
    homEquiv G P := {
      toFun φ := {
        app W := (openExtZeroObjOverIso j G W).inv ≫ φ.app (op W.unop.left)
        naturality {W₁ W₂} f := by
          have h₁ : Nonempty (W₁.unop.left ⟶ Scheme.Etale.mk j) := ⟨W₁.unop.hom⟩
          have hnat := φ.naturality f.unop.left.op
          dsimp only [openExtZeroPresheaf, Functor.whiskeringLeft_obj_obj, Functor.comp_obj,
            Functor.comp_map, Functor.op_obj, Functor.op_map, Over.forget_obj,
            Over.forget_map] at hnat ⊢
          simp only [h₁, ↓reduceDIte] at hnat
          rw [Category.assoc, ← hnat, ← Category.assoc, ← Category.assoc]; congr 1
          dsimp only [openExtZeroObjOverIso]
          simp only [Iso.trans_inv, Functor.mapIso_inv, Category.assoc, Iso.inv_hom_id_assoc]
          rw [← Category.assoc, ← Category.assoc]; congr 1; rw [← G.map_comp, ← G.map_comp]
          congr 1 }
      invFun ψ := {
        app V := @dite (openExtZeroObj j G V ⟶ P.obj V)
          (Nonempty (V.unop ⟶ Scheme.Etale.mk j)) (Classical.propDecidable _)
          (fun hV ↦ (openExtZeroObjIsoPos j G hV).hom ≫ ψ.app (op (Over.mk hV.some))) (fun _ ↦ 0)
        naturality {V W} f := by
          by_cases hV : Nonempty (V.unop ⟶ Scheme.Etale.mk j)
          · have hW : Nonempty (W.unop ⟶ Scheme.Etale.mk j) := ⟨f.unop ≫ hV.some⟩
            dsimp only [openExtZeroPresheaf]
            simp only [hV, hW, ↓reduceDIte, Category.assoc, Iso.inv_hom_id_assoc]
            exact congrArg ((openExtZeroObjIsoPos j G hV).hom ≫ ·) (ψ.naturality (Over.homMk f.unop
              ((subsingleton_hom_of_isOpenImmersion j W.unop).elim _ _) :
              Over.mk hW.some ⟶ Over.mk hV.some).op)
          · exact (isZero_openExtZeroObj_of_not j G hV).eq_of_src _ _ }
      left_inv φ := NatTrans.ext <| funext fun V ↦ by
        by_cases hV : Nonempty (V.unop ⟶ Scheme.Etale.mk j)
        · dsimp only [openExtZeroPresheaf, openExtZeroObjOverIso, Iso.trans_inv,
            Functor.mapIso_inv, Iso.symm_inv]; simp only [hV, ↓reduceDIte]
          have hid : (Over.isoMk (Iso.refl (Over.mk hV.some).left)
              ((subsingleton_hom_of_isOpenImmersion j V.unop).elim _ _) :
              Over.mk (⟨(Over.mk hV.some).hom⟩ : Nonempty _).some ≅
                Over.mk hV.some).symm.op.inv = 𝟙 _ := by apply Quiver.Hom.unop_inj; ext1; rfl
          rw [hid, G.map_id, Category.id_comp, Iso.hom_inv_id_assoc]; rfl
        · exact (isZero_openExtZeroObj_of_not j G hV).eq_of_src _ _
      right_inv ψ := NatTrans.ext <| funext fun W ↦ by
        have hW : Nonempty (W.unop.left ⟶ Scheme.Etale.mk j) := ⟨W.unop.hom⟩
        dsimp only [openExtZeroPresheaf, openExtZeroObjOverIso, Iso.trans_inv,
          Functor.mapIso_inv, Iso.symm_inv]
        simp only [hW, ↓reduceDIte, Category.assoc, Iso.inv_hom_id_assoc]
        exact (ψ.naturality _).trans <|
          (congrArg (ψ.app W ≫ ·) (P.map_id (op W.unop.left))).trans (Category.comp_id _) }
    homEquiv_naturality_left_symm {G₁ G₂ P} f ψ := NatTrans.ext <| funext fun V ↦ by
      by_cases hV : Nonempty (V.unop ⟶ Scheme.Etale.mk j)
      · change @dite (openExtZeroObj j G₁ V ⟶ P.obj V)
            (Nonempty (V.unop ⟶ Scheme.Etale.mk j)) (Classical.propDecidable _) _ _ =
          @dite (openExtZeroObj j G₁ V ⟶ openExtZeroObj j G₂ V)
            (Nonempty (V.unop ⟶ Scheme.Etale.mk j)) (Classical.propDecidable _) _ _ ≫
          @dite (openExtZeroObj j G₂ V ⟶ P.obj V)
            (Nonempty (V.unop ⟶ Scheme.Etale.mk j)) (Classical.propDecidable _) _ _
        simp only [hV, ↓reduceDIte, NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_assoc]
      · exact (isZero_openExtZeroObj_of_not j G₁ hV).eq_of_src _ _
    homEquiv_naturality_right {G P₁ P₂} φ g :=
      NatTrans.ext <| funext fun _ ↦ (Category.assoc _ _ _).symm }
private instance instPreservesFiniteLimitsOpenExtZero {X U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] : PreservesFiniteLimits (openExtZeroPresheaf j) := by
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ preservesLimit_of_evaluation _ K fun V ↦ ?_⟩⟩
  by_cases hV : Nonempty (V.unop ⟶ Scheme.Etale.mk j)
  · let e : openExtZeroPresheaf j ⋙ (evaluation X.Etaleᵒᵖ AddCommGrpCat.{u}).obj V ≅
        (evaluation (Over (Scheme.Etale.mk j))ᵒᵖ AddCommGrpCat.{u}).obj (op (Over.mk hV.some)) :=
      NatIso.ofComponents (fun G ↦ openExtZeroObjIsoPos j G hV) fun {G₁ G₂} α ↦ by
        dsimp only [openExtZeroPresheaf, Functor.comp_map, evaluation_obj_map]
        simp only [hV, ↓reduceDIte, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact preservesLimit_of_natIso K e.symm
  · have : PreservesLimit K ((Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1})) :=
      ⟨fun {_} _ ↦ ⟨{ lift _ := 0, fac _ _ := isZero_pUnitGrp.eq_of_tgt _ _,
                      uniq _ _ _ := isZero_pUnitGrp.eq_of_tgt _ _ }⟩⟩
    let e : openExtZeroPresheaf j ⋙ (evaluation X.Etaleᵒᵖ AddCommGrpCat.{u}).obj V ≅
        (Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1}) :=
      NatIso.ofComponents (fun G ↦ (isZero_openExtZeroObj_of_not j G hV).iso isZero_pUnitGrp)
        (fun _ ↦ isZero_pUnitGrp.eq_of_tgt _ _)
    exact preservesLimit_of_natIso K e.symm
private def etaleSheafRestrictSiteAdjAux {X : Scheme.{u}} (U₀ : X.Etale) :
    ((Scheme.Etale.overEquivalence U₀).inverse ⋙ Over.forget U₀) ⊣ U₀.hom.smallEtaleBaseChange :=
  Adjunction.mkOfHomEquiv
    { homEquiv W V :=
        let eV := Comma.leftIso (U₀.hom.smallEtaleBaseChangeCompForgetIso.app V)
        { toFun f := MorphismProperty.Over.homMk
            (pullback.lift f.left W.hom (MorphismProperty.Over.w f) ≫ eV.inv) <|
              (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·)
                (Over.w (U₀.hom.smallEtaleBaseChangeCompForgetIso.inv.app V))).trans
                (pullback.lift_snd _ _ _)
          invFun g := MorphismProperty.Over.homMk (g.left ≫ eV.hom ≫ pullback.fst V.hom U₀.hom) <|
            (Category.assoc _ _ _).trans <| (congrArg (g.left ≫ ·) <| (Category.assoc _ _ _).trans
              <| (congrArg (eV.hom ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm).trans
              <| (Category.assoc _ _ _).symm.trans <| congrArg (· ≫ U₀.hom) <|
                (Category.assoc _ _ _).trans <| (congrArg (g.left ≫ ·)
                  (Over.w (U₀.hom.smallEtaleBaseChangeCompForgetIso.hom.app V))).trans
                  (MorphismProperty.Over.w g)
          left_inv f := MorphismProperty.Over.Hom.ext <| (Category.assoc _ _ _).trans <|
            (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc eV _)).trans (pullback.lift_fst _ _ _)
          right_inv g := MorphismProperty.Over.Hom.ext <| (cancel_mono eV.hom).mp <|
            ((Category.assoc _ _ _).trans <|
              (congrArg (_ ≫ ·) eV.inv_hom_id).trans (Category.comp_id _)).trans <| by
              apply pullback.hom_ext
              · exact (pullback.lift_fst _ _ _).trans (Category.assoc _ _ _).symm
              · exact (pullback.lift_snd _ _ _).trans <| ((Category.assoc _ _ _).trans <|
                  (congrArg (g.left ≫ ·)
                    (Over.w (U₀.hom.smallEtaleBaseChangeCompForgetIso.hom.app V))).trans
                    (MorphismProperty.Over.w g)).symm }
      homEquiv_naturality_left_symm {W' W V} h g := MorphismProperty.Over.Hom.ext <| by
        change (h.left ≫ g.left) ≫ _ = h.left ≫ (g.left ≫ _); rw [Category.assoc]
      homEquiv_naturality_right {W V V'} f k := MorphismProperty.Over.Hom.ext <| by
        let eV := Comma.leftIso (U₀.hom.smallEtaleBaseChangeCompForgetIso.app V)
        let eV' := Comma.leftIso (U₀.hom.smallEtaleBaseChangeCompForgetIso.app V')
        have hnat : ((U₀.hom.smallEtaleBaseChange.map k).left) ≫ eV'.hom =
            eV.hom ≫ pullback.lift (pullback.fst V.hom U₀.hom ≫ k.left)
              (pullback.snd V.hom U₀.hom) (by simp [pullback.condition]) :=
          congrArg Over.Hom.left (U₀.hom.smallEtaleBaseChangeCompForgetIso.hom.naturality k)
        refine (cancel_mono eV'.hom).mp <| ((Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) eV'.inv_hom_id).trans (Category.comp_id _)).trans ?_
        refine Eq.trans ?_ ((Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
          (Category.assoc _ _ _).trans <| (congrArg (eV.inv ≫ ·) hnat).trans
            (Iso.inv_hom_id_assoc eV _)).symm
        apply pullback.hom_ext
        · exact (pullback.lift_fst _ _ _).trans <| ((Category.assoc _ _ _).trans <|
            (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans <| (Category.assoc _ _ _).symm.trans
              <| congrArg (· ≫ k.left) (pullback.lift_fst _ _ _)).symm
        · exact (pullback.lift_snd _ _ _).trans <| ((Category.assoc _ _ _).trans <|
            (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _)).symm }
/-- Site-level adjunction between the slice forgetful functor for an étale morphism
$j : U \to X$ and small étale base change along $j$. -/
def etaleSheafRestrictSiteAdj {X U : Scheme.{u}} (j : U ⟶ X) [Etale j] :
    ((Scheme.Etale.overEquivalence (Scheme.Etale.mk j)).inverse ⋙
      Over.forget (Scheme.Etale.mk j)) ⊣ j.smallEtaleBaseChange :=
  etaleSheafRestrictSiteAdjAux (Scheme.Etale.mk j)
private def etaleSheafRestrictAdjAux {X : Scheme.{u}} (U₀ : X.Etale)
    (A : Type*) [Category.{u} A] :
    Scheme.Etale.sheafRestrict U₀ A ⊣ U₀.hom.smallEtalePushforward A :=
  (Adjunction.whiskerLeft A (etaleSheafRestrictSiteAdjAux U₀).op).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf X.smallEtaleTopology A)
    (fullyFaithfulSheafToPresheaf U₀.left.smallEtaleTopology A)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)
/-- Sheaf-level adjunction `Scheme.Etale.sheafRestrict (mk j) A ⊣ j.smallEtalePushforward A`
for an étale morphism $j : U \to X$. -/
def etaleSheafRestrictAdj {X U : Scheme.{u}} (j : U ⟶ X) [Etale j]
    (A : Type*) [Category.{u} A] :
    Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) A ⊣ j.smallEtalePushforward A :=
  etaleSheafRestrictAdjAux (Scheme.Etale.mk j) A
/-- For an étale morphism $j : U \to X$, restricting sheaves along `Scheme.Etale.mk j` is
naturally isomorphic to $j^*_{\mathrm{ét}}$. -/
def etaleSheafRestrictIsoPullback {X U : Scheme.{u}} (j : U ⟶ X) [Etale j]
    (A : Type*) [Category.{u} A] [HasLimitsOfSize.{u, u} A] [HasColimitsOfSize.{u, u} A]
    [HasWeakSheafify U.smallEtaleTopology A] :
    Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) A ≅ j.smallEtalePullback A :=
  (etaleSheafRestrictAdj j A).leftAdjointUniq (j.smallEtaleAdjunction A)
/-- For an open immersion $j : U \hookrightarrow X$ and any abelian étale sheaf $F$ on $X$,
$H^q(U, F) = F.\mathrm{H}'(q, U) \simeq H^q_{\mathrm{ét}}(U, j^* F)$. -/
def openImmersionH'AddEquiv {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    F.H' q (Scheme.Etale.mk j) ≃+ ((j.smallEtalePullback AddCommGrpCat.{u}).obj F).H q := by
  let U₀ : X.Etale := Scheme.Etale.mk j
  have _ : HasSheafify (X.smallEtaleTopology.over U₀) AddCommGrpCat.{u} :=
    (Scheme.Etale.overEquivalence U₀).hasSheafify
      (X.smallEtaleTopology.over U₀) U₀.left.smallEtaleTopology AddCommGrpCat.{u}
  have _ : IsGrothendieckAbelian.{u} (Sheaf (X.smallEtaleTopology.over U₀) AddCommGrpCat.{u}) :=
    IsGrothendieckAbelian.of_equivalence (Scheme.Etale.sheafEquivOver U₀ AddCommGrpCat.{u}).symm
  have _ : HasExt.{u} (Sheaf (X.smallEtaleTopology.over U₀) AddCommGrpCat.{u}) := inferInstance
  let adjOver : (sheafToPresheaf (X.smallEtaleTopology.over U₀) AddCommGrpCat.{u} ⋙
      openExtZeroPresheaf j ⋙ presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}) ⊣
      X.smallEtaleTopology.overPullback AddCommGrpCat.{u} U₀ :=
    ((openExtZeroPresheafAdj j).comp
      (sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u})).restrictFullyFaithful
      (fullyFaithfulSheafToPresheaf _ _) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)
  have := adjOver.isRightAdjoint
  have _ : PreservesFiniteLimits ((Over.forget U₀).sheafPullback AddCommGrpCat.{u}
      (X.smallEtaleTopology.over U₀) X.smallEtaleTopology) :=
    preservesFiniteLimits_of_natIso
      (((Over.forget U₀).sheafAdjunctionContinuous AddCommGrpCat.{u}
        (X.smallEtaleTopology.over U₀) X.smallEtaleTopology).leftAdjointUniq adjOver).symm
  have : PreservesFiniteColimits (X.smallEtaleTopology.overPullback AddCommGrpCat.{u} U₀) := by
    have h1 : PreservesColimitsOfSize.{0, 0} (j.smallEtalePullback AddCommGrpCat.{u}) :=
      (j.smallEtaleAdjunction AddCommGrpCat.{u}).leftAdjoint_preservesColimits.{0, 0}
    have h2 : PreservesColimitsOfSize.{0, 0}
        (Scheme.Etale.sheafEquivOver U₀ AddCommGrpCat.{u}).inverse :=
      (Scheme.Etale.sheafEquivOver U₀
        AddCommGrpCat.{u}).symm.toAdjunction.leftAdjoint_preservesColimits.{0, 0}
    have hPC : PreservesFiniteColimits (j.smallEtalePullback AddCommGrpCat.{u} ⋙
        (Scheme.Etale.sheafEquivOver U₀ AddCommGrpCat.{u}).inverse) :=
      ⟨fun _ _ _ ↦ @comp_preservesColimitsOfShape _ _ _ _ _ _ _ _ _ _
        h1.preservesColimitsOfShape h2.preservesColimitsOfShape⟩
    exact @preservesFiniteColimits_of_natIso _ _ _ _ _ _ ((Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _ (Scheme.Etale.sheafEquivOver U₀ AddCommGrpCat.{u}).unitIso ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (etaleSheafRestrictIsoPullback j AddCommGrpCat.{u}) _).symm hPC
  let eBack : ((Scheme.Etale.overEquivalence U₀).inverse.obj (Scheme.Etale.mk (𝟙 U₀.left))) ≅
      Over.mk (𝟙 U₀) := Over.isoMk (MorphismProperty.Over.isoMk (Iso.refl U₀.left) rfl)
    (by apply (Scheme.Etale.forget X).map_injective; ext1; rfl)
  exact (F.cohomologyPresheafObjIsoOverH q U₀ ≪≫
    ((F.over U₀).cohomologyPresheafObjIsoH q (Over.mkIdTerminal (X := U₀))).symm ≪≫
    (((F.over U₀).cohomologyPresheaf q).mapIso eBack.symm.op).symm ≪≫
    (TauCeti.CategoryTheory.cohomologyPresheafObjIsoSheafCongr (X.smallEtaleTopology.over U₀)
      U₀.left.smallEtaleTopology (Scheme.Etale.overEquivalence U₀) (F.over U₀) q _).symm ≪≫
    ((Scheme.Etale.sheafEquivOver U₀ AddCommGrpCat.{u}).functor.obj
      (F.over U₀)).cohomologyPresheafObjIsoH q (Scheme.Etale.mkIdTerminal U₀.left) ≪≫
    (Sheaf.functorH U₀.left.smallEtaleTopology q).mapIso
      ((etaleSheafRestrictIsoPullback j AddCommGrpCat.{u}).app F)).addCommGroupIsoToAddEquiv
/-- For an étale morphism $j : U \to X$, pulling back the abelian Tate twist
$\mu_{n, X}^{\otimes i}$ recovers $\mu_{n, U}^{\otimes i}$. -/
def etaleSmallEtaleTateTwistPullbackIso {X U : Scheme.{u}} (j : U ⟶ X) [Etale j] (n : ℕ) [NeZero n]
    (hnX : IsUnit (n : Γ(X, ⊤))) (i : ℤ) :
    (j.smallEtalePullback AddCommGrpCat.{u}).obj (smallEtaleTateTwist X n i) ≅
      smallEtaleTateTwist U n i :=
  let U₀ := Scheme.Etale.mk j
  let eComm : (Scheme.Etale.sheafRestrict U₀ AddCommGrpCat.{u}).obj
        ((forgetModSheaf X (ZModLift n)).obj (smallEtaleTateTwistMod X n i)) ≅
      (forgetModSheaf U (ZModLift n)).obj ((Scheme.Etale.sheafRestrict U₀
        (ModuleCat.{u} (ZModLift n))).obj (smallEtaleTateTwistMod X n i)) :=
    ObjectProperty.isoMk _ (Iso.refl _)
  ((etaleSheafRestrictIsoPullback j AddCommGrpCat.{u}).symm.app _).trans <| eComm.trans <|
    (forgetModSheaf U (ZModLift n)).mapIso ((etaleSheafRestrictIsoPullback j
      (ModuleCat.{u} (ZModLift n))).app _ ≪≫ smallEtaleTateTwistModPullbackIso j n hnX i)
/-- Open-immersion localization of `Sheaf.H'` for Tate twists:
$H^q(U, \mu_{n, X}^{\otimes i}) \simeq H^q_{\mathrm{ét}}(U, \mu_{n, U}^{\otimes i})$. -/
def openImmersionTateTwistH'AddEquiv {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (n : ℕ)
    [NeZero n] (hnX : IsUnit (n : Γ(X, ⊤))) (i : ℤ) (q : ℕ) :
    (smallEtaleTateTwist X n i).H' q (Scheme.Etale.mk j) ≃+ (smallEtaleTateTwist U n i).H q :=
  (openImmersionH'AddEquiv j (smallEtaleTateTwist X n i) q).trans
    ((Sheaf.functorH U.smallEtaleTopology q).mapIso
      (etaleSmallEtaleTateTwistPullbackIso j n hnX i)).addCommGroupIsoToAddEquiv
end AffineComplement
/-! ### 3. Modulus Reduction $\mu_{m'}^{\otimes i} \to \mu_m^{\otimes i}$ ($m \mid m'$) -/
section ModulusReduction
/-- `ModuleCat.restrictScalars φ` preserves small étale sheaves. -/
scoped instance instHasSheafComposeRestrictScalars (S : Scheme.{u}) {R₁ R₂ : Type u} [Ring R₁]
    [Ring R₂] (φ : R₁ →+* R₂) : S.smallEtaleTopology.HasSheafCompose
      (ModuleCat.restrictScalars φ : ModuleCat.{u} R₂ ⥤ ModuleCat.{u} R₁) :=
  let _ : PreservesLimitsOfSize.{u, u}
      (ModuleCat.restrictScalars φ : ModuleCat.{u} R₂ ⥤ ModuleCat.{u} R₁) :=
    ⟨fun {_ _} ↦ ⟨fun {F} ↦ ModuleCat.preservesLimit_restrictScalars φ F⟩⟩
  Scheme.hasSheafCompose_smallEtaleTopology S _
/-- Ring homomorphism $\mathbb{Z}/m'\mathbb{Z} \to \mathbb{Z}/m\mathbb{Z}$ for $m \mid m'$. -/
@[expose] def zmodLiftModReduction {m m' : ℕ} (h : m ∣ m') : ZModLift.{u} m' →+* ZModLift.{u} m :=
  (ULift.ringEquiv (R := ZMod m)).symm.toRingHom.comp
    ((ZMod.castHom h (ZMod m)).comp (ULift.ringEquiv (R := ZMod m')).toRingHom)
/-- Modulus reduction $\mu_{m'} \to \mu_m$ as a morphism of `ZModLift m'`-module sheaves. -/
@[expose] def smallEtaleMuModReductionMod (S : Scheme.{u}) {m m' : ℕ} [NeZero m] [NeZero m']
    (h : m ∣ m') : smallEtaleMuMod S m' ⟶ (sheafCompose S.smallEtaleTopology
      (ModuleCat.restrictScalars (zmodLiftModReduction.{u} h) :
        ModuleCat.{u} (ZModLift m) ⥤ ModuleCat.{u} (ZModLift m'))).obj (smallEtaleMuMod S m) :=
  ObjectProperty.homMk {
    app U :=
      let _ := rootsOfUnityZModModule Γ(U.unop.left, ⊤) m'
      let _ := rootsOfUnityZModModule Γ(U.unop.left, ⊤) m
      let φ : Additive (rootsOfUnity m' Γ(U.unop.left, ⊤)) →+
          Additive (rootsOfUnity m Γ(U.unop.left, ⊤)) :=
        ((smallEtaleMuModReduction S h).hom.app U).hom
      ModuleCat.ofHom (X := (smallEtaleMuMod S m').obj.obj U)
        (Y := (ModuleCat.restrictScalars (zmodLiftModReduction.{u} h) :
          ModuleCat.{u} (ZModLift m) ⥤ ModuleCat.{u} (ZModLift m')).obj
          ((smallEtaleMuMod S m).obj.obj U))
        { toFun := φ, map_add' := φ.map_add', map_smul' := fun c x ↦ by
            let x' : Additive (rootsOfUnity m' Γ(U.unop.left, ⊤)) := x
            change φ (c • x') = (zmodLiftModReduction.{u} h c) • φ x'
            conv_lhs => rw [zmodLift_eq_natCast c, Nat.cast_smul_eq_nsmul, map_nsmul]
            conv_rhs => rw [zmodLift_eq_natCast c, map_natCast, Nat.cast_smul_eq_nsmul] }
    naturality {U V} g := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      let x' : Additive (rootsOfUnity m' Γ(U.unop.left, ⊤)) := x
      exact ConcreteCategory.congr_hom ((smallEtaleMuModReduction S h).hom.naturality g) x' }
/-- On sections over any étale $S$-scheme $U$, `smallEtaleMuModReductionMod` agrees with
`smallEtaleMuModReduction`. -/
lemma smallEtaleMuModReductionMod_app_apply (S : Scheme.{u}) {m m' : ℕ} [NeZero m]
    [NeZero m'] (h : m ∣ m') (U : S.Etaleᵒᵖ) (ζ : Additive (rootsOfUnity m' Γ(U.unop.left, ⊤))) :
    ((smallEtaleMuModReductionMod S h).hom.app U ζ : Additive (rootsOfUnity m Γ(U.unop.left, ⊤))) =
      (smallEtaleMuModReduction S h).hom.app U ζ := rfl
/-- Modulus reduction $\mu_{m'}^{\otimes k} \to \mathrm{Res}(\mu_m^{\otimes k})$ on tensor powers
of `smallEtaleMuMod` for all $k \in \mathbb{N}$ and $m \mid m'$. -/
@[expose] def smallEtaleMuTensorPowerModReduction (S : Scheme.{u}) {m m' : ℕ} [NeZero m] [NeZero m']
    (h : m ∣ m') : ∀ k : ℕ, sheafTensorPower (smallEtaleMuMod S m') k ⟶
      (sheafCompose S.smallEtaleTopology (ModuleCat.restrictScalars (zmodLiftModReduction.{u} h) :
        ModuleCat.{u} (ZModLift m) ⥤ ModuleCat.{u} (ZModLift m'))).obj
        (sheafTensorPower (smallEtaleMuMod S m) k)
  | 0 =>
      let φ := zmodLiftModReduction.{u} h
      let R : ModuleCat.{u} (ZModLift m) ⥤ ModuleCat.{u} (ZModLift m') :=
        ModuleCat.restrictScalars φ
      let unitM : 𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} (ZModLift m)) ⟶
          (𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift m)))).obj :=
        toSheafify S.smallEtaleTopology (𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} (ZModLift m))) ≫
          (Functor.Monoidal.εIso (presheafToSheaf S.smallEtaleTopology
            (ModuleCat.{u} (ZModLift m)))).inv.hom
      show 𝟙_ _ ⟶ (sheafCompose S.smallEtaleTopology R).obj (𝟙_ _) from
      (Functor.Monoidal.εIso (presheafToSheaf S.smallEtaleTopology
        (ModuleCat.{u} (ZModLift m')))).hom ≫ ((sheafificationAdjunction S.smallEtaleTopology
          (ModuleCat.{u} (ZModLift m'))).homEquiv _ _).symm
          { app U := ModuleCat.ofHom (X := 𝟙_ (ModuleCat.{u} (ZModLift m')))
              (Y := R.obj ((𝟙_ (Sheaf S.smallEtaleTopology
                (ModuleCat.{u} (ZModLift m)))).obj.obj U))
              { toFun := fun r ↦ unitM.app U (φ r), map_add' := fun a b ↦
                  (congrArg (unitM.app U) (map_add _ a b)).trans ((unitM.app U).hom.map_add _ _)
                map_smul' := fun c r ↦ by
                  change unitM.app U (φ (c * r)) = (φ c) • unitM.app U (φ r)
                  rw [map_mul, ← smul_eq_mul, map_smul] }
            naturality {U V} g := ModuleCat.hom_ext <| LinearMap.ext fun r ↦
              ConcreteCategory.congr_hom (unitM.naturality g) (φ r) }
  | k + 1 =>
      let φ := zmodLiftModReduction.{u} h
      let R : ModuleCat.{u} (ZModLift m) ⥤ ModuleCat.{u} (ZModLift m') :=
        ModuleCat.restrictScalars φ
      let G := sheafTensorPower (smallEtaleMuMod S m) k; let μm := smallEtaleMuMod S m
      let adjm := sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} (ZModLift m))
      let adjm' := sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} (ZModLift m'))
      let toSh : G.obj ⊗ μm.obj ⟶ (G ⊗ μm).obj := toSheafify S.smallEtaleTopology (G.obj ⊗ μm.obj)
        ≫ ((Functor.Monoidal.μIso (presheafToSheaf S.smallEtaleTopology
            (ModuleCat.{u} (ZModLift m))) G.obj μm.obj).inv ≫
          (adjm.counit.app G ⊗ₘ adjm.counit.app μm)).hom
      let G' := (sheafCompose S.smallEtaleTopology R).obj G
      let μm' := (sheafCompose S.smallEtaleTopology R).obj μm
      let toTen : G' ⊗ μm' ⟶ (sheafCompose S.smallEtaleTopology R).obj (G ⊗ μm) :=
        ((asIso (adjm'.counit.app G')).inv ⊗ₘ (asIso (adjm'.counit.app μm')).inv) ≫
          (Functor.Monoidal.μIso (presheafToSheaf S.smallEtaleTopology
            (ModuleCat.{u} (ZModLift m'))) G'.obj μm'.obj).hom ≫
          (adjm'.homEquiv (G'.obj ⊗ μm'.obj) _).symm {
            app U :=
              let M₁ := R.obj (G.obj.obj U); let N₁ := R.obj (μm.obj.obj U)
              let P := R.obj (MonoidalCategory.tensorObj (G.obj.obj U) (μm.obj.obj U))
              let f : M₁ →ₗ[ZModLift m'] N₁ →ₗ[ZModLift m'] P := {
                toFun := fun a ↦ {
                  toFun := fun b ↦ ((show G.obj.obj U from a) ⊗ₜ[ZModLift m]
                    (show μm.obj.obj U from b) : P),
                  map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _,
                  map_smul' := fun c _ ↦ TensorProduct.tmul_smul (φ c) _ _ },
                map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ TensorProduct.add_tmul _ _ _,
                map_smul' := fun c _ ↦
                  LinearMap.ext fun _ ↦ TensorProduct.smul_tmul' (φ c) _ _ }
              ModuleCat.ofHom (R := ZModLift m') (X := M₁ ⊗[ZModLift m'] N₁) (Y := P)
                (TensorProduct.lift f) ≫ R.map (toSh.app U)
            naturality {U V} g := by
              apply ModuleCat.MonoidalCategory.tensor_ext; intro a b
              exact ConcreteCategory.congr_hom (toSh.naturality g)
                ((show G.obj.obj U from a) ⊗ₜ[ZModLift m] (show μm.obj.obj U from b)) }
      show sheafTensorPower (smallEtaleMuMod S m') k ⊗ smallEtaleMuMod S m' ⟶
        (sheafCompose S.smallEtaleTopology R).obj (G ⊗ μm) from
        (smallEtaleMuTensorPowerModReduction S h k ⊗ₘ smallEtaleMuModReductionMod S h) ≫ toTen
/-- Modulus reduction $\mu_{m'}^{\otimes i} \to \mu_m^{\otimes i}$ on abelian étale sheaves
for all $i \in \mathbb{Z}$ and $m \mid m'$ when $m' \in \Gamma(S, \top)^\times$. -/
@[expose] def smallEtaleTateTwistModReduction (S : Scheme.{u}) {m m' : ℕ} [NeZero m] [NeZero m']
    (h : m ∣ m') (hm' : IsUnit (m' : Γ(S, ⊤))) (i : ℤ) :
    smallEtaleTateTwist S m' i ⟶ smallEtaleTateTwist S m i :=
  let R : ModuleCat.{u} (ZModLift m) ⥤ ModuleCat.{u} (ZModLift m') :=
    ModuleCat.restrictScalars (zmodLiftModReduction.{u} h)
  let hm : IsUnit (m : Γ(S, ⊤)) := by
    obtain ⟨k, rfl⟩ := h; rw [Nat.cast_mul] at hm'; exact isUnit_of_mul_isUnit_left hm'
  let U_m' := sheafCompose S.smallEtaleTopology
    (forget₂ (ModuleCat.{u} (ZModLift m')) AddCommGrpCat.{u})
  match i with
  | Int.ofNat k => U_m'.map (smallEtaleMuTensorPowerModReduction S h k)
  | Int.negSucc k =>
      let r := (Nat.totient_dvd_of_dvd h).choose
      have hr : Nat.totient m' = Nat.totient m * r := (Nat.totient_dvd_of_dvd h).choose_spec
      have hrpos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, mul_zero] at hr; exact (Nat.totient_pos.mpr (NeZero.pos m')).ne' hr
      have hφm : 1 ≤ Nat.totient m := Nat.totient_pos.mpr (NeZero.pos m)
      have heq_exp : (Nat.totient m' - 1) * (k + 1) =
          (Nat.totient m - 1) * (k + 1) + ((r - 1) * (k + 1)) * Nat.totient m := by
        have hmr := Nat.mul_pos hφm hrpos; rw [hr]; zify [hφm, hrpos, hmr]; ring
      let eCancel : sheafTensorPower (smallEtaleMuMod S m) ((Nat.totient m' - 1) * (k + 1)) ≅
          sheafTensorPower (smallEtaleMuMod S m) ((Nat.totient m - 1) * (k + 1)) :=
        eqToIso (by rw [heq_exp]) ≪≫
          sheafTensorPowerTotientCancel S m hm ((Nat.totient m - 1) * (k + 1)) ((r - 1) * (k + 1))
      U_m'.map (smallEtaleMuTensorPowerModReduction S h ((Nat.totient m' - 1) * (k + 1)) ≫
        (sheafCompose S.smallEtaleTopology R).map eCancel.hom)
private lemma sheafLeftUnitor_comp_counit {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) :
    let L := presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} Λ)
    let adj := sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} Λ)
    (Functor.Monoidal.μIso L (𝟙_ _) F.obj).inv ≫
        ((Functor.Monoidal.εIso L).inv ⊗ₘ adj.counit.app F) ≫ (λ_ F).hom =
      (adj.homEquiv (𝟙_ _ ⊗ F.obj) F).symm (λ_ F.obj).hom := by
  intro L adj
  have hlu_inv : (λ_ (L.obj F.obj)).inv = L.map (λ_ F.obj).inv ≫
      (Functor.Monoidal.μIso L (𝟙_ _) F.obj).inv ≫ ((Functor.Monoidal.εIso L).inv ▷ L.obj F.obj) :=
    Functor.OplaxMonoidal.oplax_left_unitality L F.obj
  have hlu : (Functor.Monoidal.μIso L (𝟙_ _) F.obj).inv ≫
      ((Functor.Monoidal.εIso L).inv ▷ L.obj F.obj) ≫ (λ_ (L.obj F.obj)).hom =
      L.map (λ_ F.obj).hom := by
    rw [← cancel_epi (L.map (λ_ F.obj).inv), ← Category.assoc, ← L.map_comp, Iso.inv_hom_id,
      L.map_id, ← Category.assoc, Category.assoc (L.map (λ_ F.obj).inv), ← hlu_inv, Iso.inv_hom_id]
  rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality,
    ← Category.assoc ((Functor.Monoidal.εIso L).inv ▷ L.obj F.obj),
    ← Category.assoc (Functor.Monoidal.μIso L (𝟙_ _) F.obj).inv, hlu]
  exact (adj.homEquiv_counit (𝟙_ _ ⊗ F.obj) F (λ_ F.obj).hom).symm
private lemma sheafification_counit_conj {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    {X Y : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)} (f : X ⟶ Y) :
    let adj := sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} Λ)
    (adj.counit.app X ≫ f) ≫ (asIso (adj.counit.app Y)).inv =
      (presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} Λ)).map f.hom := by
  intro adj; rw [← adj.counit_naturality f, Category.assoc, asIso_inv, IsIso.hom_inv_id,
    Category.comp_id]; rfl
private lemma sheafTensor_homEquiv_comp {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    {A A' B B' : S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ} {Z W : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)}
    (u : A ⟶ A') (v : B ⟶ B') (t : A' ⊗ B' ⟶ Z.obj) (w : Z ⟶ W) :
    let L := presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} Λ)
    let adj := sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} Λ)
    (Functor.Monoidal.μIso L A B).inv ≫ (L.map u ⊗ₘ L.map v) ≫
        (Functor.Monoidal.μIso L A' B').hom ≫ (adj.homEquiv (A' ⊗ B') Z).symm t ≫ w =
      (adj.homEquiv (A ⊗ B) W).symm ((u ⊗ₘ v) ≫ t ≫ w.hom) := by
  intro L adj; rw [← Category.assoc (L.map u ⊗ₘ L.map v), Functor.Monoidal.μIso_hom,
    Functor.LaxMonoidal.μ_natural, ← Functor.Monoidal.μIso_hom, Category.assoc,
    ← Category.assoc (Functor.Monoidal.μIso L A B).inv, Iso.inv_hom_id, Category.id_comp,
    ← Adjunction.homEquiv_naturality_right_symm, ← Adjunction.homEquiv_naturality_left_symm]; rfl
/-- At twist $i = 0$, modulus reduction preserves $1 \in H^0_{\mathrm{ét}}(S, \mu^{\otimes 0})$. -/
@[simp] theorem smallEtaleTateTwistModReduction_zero_one (S : Scheme.{u}) {m m' : ℕ} [NeZero m]
    [NeZero m'] (h : m ∣ m') (hm' : IsUnit (m' : Γ(S, ⊤))) :
    Sheaf.H.map (smallEtaleTateTwistModReduction S h hm' 0) 0 (etaleTateOne S m') =
      etaleTateOne S m := by
  have hone (n : ℕ) [NeZero n] : (etaleTateOne S n : ((forgetModSheaf S (ZModLift n)).obj
      (𝟙_ _)).H 0) = Ext.mk₀ (constantIntToForgetUnit S (ZModLift n)) := by
    change forgetModuleExtAddEquiv S (ZModLift n) (𝟙_ _) 0 (Ext.mk₀ (𝟙 _)) = _
    rw [forgetModuleExtAddEquiv_apply, Ext.mapExactFunctor_mk₀, CategoryTheory.Functor.map_id,
      Ext.comp_mk₀_id]
  let r0 : (forgetModSheaf S (ZModLift m')).obj (𝟙_ _) ⟶
      (forgetModSheaf S (ZModLift m)).obj (𝟙_ _) := smallEtaleTateTwistModReduction S h hm' 0
  change Sheaf.H.map r0 0 (etaleTateOne S m' : ((forgetModSheaf S (ZModLift m')).obj (𝟙_ _)).H 0) =
    (etaleTateOne S m : ((forgetModSheaf S (ZModLift m)).obj (𝟙_ _)).H 0)
  rw [hone m', hone m]
  change (Ext.mk₀ (constantIntToForgetUnit S (ZModLift m'))).comp (Ext.mk₀ r0) (add_zero 0) = _
  rw [Ext.mk₀_comp_mk₀]; congr 1
  let adjAb := sheafificationAdjunction S.smallEtaleTopology AddCommGrpCat.{u}
  let adjm' := sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} (ZModLift m'))
  let L_m' := presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift m'))
  apply (adjAb.homEquiv _ _).injective; rw [Adjunction.homEquiv_naturality_right]
  change ((adjAb.homEquiv _ _) ((adjAb.homEquiv _ _).symm _)) ≫ _ =
    (adjAb.homEquiv _ _) ((adjAb.homEquiv _ _).symm _)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; ext U z
  let R_sh := sheafCompose S.smallEtaleTopology (ModuleCat.restrictScalars
    (zmodLiftModReduction.{u} h) : ModuleCat.{u} (ZModLift m) ⥤ ModuleCat.{u} (ZModLift m'))
  let r0_mod : 𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift m'))) ⟶ R_sh.obj
      (𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift m)))) :=
    smallEtaleMuTensorPowerModReduction S h 0
  obtain ⟨uPre, huPre, hr0⟩ : ∃ u : 𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} (ZModLift m')) ⟶
        (R_sh.obj (𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift m))))).obj,
      (∀ W r, (u.app W r : (𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift m)))).obj.obj W)
        = (toSheafify S.smallEtaleTopology (𝟙_ _) ≫ (Functor.Monoidal.εIso (presheafToSheaf
          S.smallEtaleTopology (ModuleCat.{u} (ZModLift m)))).inv.hom).app W
          (zmodLiftModReduction.{u} h r)) ∧
      r0_mod = (Functor.Monoidal.εIso L_m').hom ≫ (adjm'.homEquiv _ (R_sh.obj (𝟙_ _))).symm u :=
    ⟨_, fun _ _ ↦ rfl, rfl⟩
  have hunit : (toSheafify S.smallEtaleTopology (𝟙_ _) ≫ (Functor.Monoidal.εIso L_m').inv.hom) ≫
      r0_mod.hom = uPre := by
    rw [Category.assoc, hr0]
    change adjm'.unit.app _ ≫ (sheafToPresheaf _ _).map ((Functor.Monoidal.εIso L_m').inv ≫
      (Functor.Monoidal.εIso L_m').hom ≫ (adjm'.homEquiv _ (R_sh.obj (𝟙_ _))).symm uPre) = uPre
    rw [Iso.inv_hom_id_assoc]
    exact (adjm'.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  have hL : ((smallEtaleMuTensorPowerModReduction S h 0).hom.app U)
      ((toSheafify S.smallEtaleTopology (𝟙_ _) ≫ (Functor.Monoidal.εIso L_m').inv.hom).app U
        (z.down : ZModLift.{u} m')) = (uPre.app U (z.down : ZModLift.{u} m') : _) :=
    congrArg (fun τ ↦ (τ.app U (z.down : ZModLift.{u} m') : _)) hunit
  exact hL.trans ((huPre U _).trans (congrArg _ (map_intCast (zmodLiftModReduction.{u} h) z.down)))
/-- At twist $i = 1$, `smallEtaleTateTwistModReduction` agrees with `smallEtaleMuModReduction`
under `smallEtaleTateTwistOneIso`. -/
@[reassoc (attr := simp)] theorem smallEtaleTateTwistModReduction_one (S : Scheme.{u}) {m m' : ℕ}
    [NeZero m] [NeZero m'] (h : m ∣ m') (hm' : IsUnit (m' : Γ(S, ⊤))) :
    smallEtaleTateTwistModReduction S h hm' 1 ≫ (smallEtaleTateTwistOneIso S m).hom =
      (smallEtaleTateTwistOneIso S m').hom ≫ smallEtaleMuModReduction S h := by
  let φ := zmodLiftModReduction.{u} h
  let R : ModuleCat.{u} (ZModLift m) ⥤ ModuleCat.{u} (ZModLift m') := ModuleCat.restrictScalars φ
  let R_sh := sheafCompose S.smallEtaleTopology R
  let U_m' := sheafCompose S.smallEtaleTopology
    (forget₂ (ModuleCat.{u} (ZModLift m')) AddCommGrpCat.{u})
  let μm := smallEtaleMuMod S m; let μm' := smallEtaleMuMod S m'
  let adjm := sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} (ZModLift m))
  let adjm' := sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} (ZModLift m'))
  let L_m := presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift m))
  let L_m' := presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift m'))
  let G0 := sheafTensorPower μm 0; let G0' := sheafTensorPower μm' 0
  let luM' : G0' ⊗ μm' ⟶ μm' := (λ_ μm').hom; let luM : G0 ⊗ μm ⟶ μm := (λ_ μm).hom
  let redPow1 : G0' ⊗ μm' ⟶ R_sh.obj (G0 ⊗ μm) := smallEtaleMuTensorPowerModReduction S h 1
  have hMod : redPow1 ≫ R_sh.map luM = luM' ≫ smallEtaleMuModReductionMod S h := by
    let red1 := smallEtaleMuModReductionMod S h
    let εInv : L_m'.obj (𝟙_ _) ⟶ G0' := (Functor.Monoidal.εIso L_m').inv
    let εHom : G0' ⟶ L_m'.obj (𝟙_ _) := (Functor.Monoidal.εIso L_m').hom
    have hε : εInv ≫ εHom = 𝟙 _ := Iso.inv_hom_id (Functor.Monoidal.εIso L_m')
    let unitM0 : 𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} (ZModLift m)) ⟶ G0.obj :=
      toSheafify S.smallEtaleTopology (𝟙_ _) ≫ (Functor.Monoidal.εIso L_m).inv.hom
    let toSh : G0.obj ⊗ μm.obj ⟶ (G0 ⊗ μm).obj := toSheafify S.smallEtaleTopology _ ≫
      ((Functor.Monoidal.μIso L_m _ μm.obj).inv ≫ (adjm.counit.app G0 ⊗ₘ adjm.counit.app μm)).hom
    obtain ⟨uPre, huPre, hr0⟩ : ∃ u : 𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} (ZModLift m')) ⟶
          (R_sh.obj G0).obj, (∀ U r, (u.app U r : G0.obj.obj U) = unitM0.app U (φ r)) ∧
        smallEtaleMuTensorPowerModReduction S h 0 =
          εHom ≫ (adjm'.homEquiv _ (R_sh.obj G0)).symm u := ⟨_, fun _ _ ↦ rfl, rfl⟩
    obtain ⟨toTenPre, hTenPre, hr1⟩ : ∃ t : (R_sh.obj G0).obj ⊗ (R_sh.obj μm).obj ⟶
          (R_sh.obj (G0 ⊗ μm)).obj, (∀ U a b, (t.app U (a ⊗ₜ[ZModLift m'] b) : (G0 ⊗ μm).obj.obj U)
            = toSh.app U ((a : G0.obj.obj U) ⊗ₜ[ZModLift m] (b : μm.obj.obj U))) ∧
        redPow1 = (smallEtaleMuTensorPowerModReduction S h 0 ⊗ₘ red1) ≫
          ((asIso (adjm'.counit.app (R_sh.obj G0))).inv ⊗ₘ
            (asIso (adjm'.counit.app (R_sh.obj μm))).inv) ≫
          (Functor.Monoidal.μIso L_m' (R_sh.obj G0).obj (R_sh.obj μm).obj).hom ≫
          (adjm'.homEquiv _ (R_sh.obj (G0 ⊗ μm))).symm t := ⟨_, fun _ _ _ ↦ rfl, rfl⟩
    let eSrc : L_m'.obj (𝟙_ _ ⊗ μm'.obj) ⟶ G0' ⊗ μm' :=
      (Functor.Monoidal.μIso L_m' (𝟙_ _) μm'.obj).inv ≫ (εInv ⊗ₘ adjm'.counit.app μm')
    have _ : IsIso εInv := Iso.isIso_inv (Functor.Monoidal.εIso L_m')
    have _ : IsIso eSrc := by dsimp only [eSrc]; infer_instance
    have hR : eSrc ≫ luM' = (adjm'.homEquiv _ _).symm (λ_ μm'.obj).hom :=
      sheafLeftUnitor_comp_counit μm'
    rw [← cancel_epi eSrc, ← Category.assoc eSrc luM', hR,
      ← Adjunction.homEquiv_naturality_right_symm, hr1, hr0]; dsimp only [eSrc]
    have hred1c : (adjm'.counit.app μm' ≫ red1) ≫ (asIso (adjm'.counit.app (R_sh.obj μm))).inv =
        L_m'.map red1.hom := sheafification_counit_conj red1
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, ← Category.assoc εInv εHom,
      hε, Category.id_comp, Adjunction.homEquiv_counit, Category.assoc, asIso_inv, IsIso.hom_inv_id,
      Category.comp_id, hred1c]
    refine (sheafTensor_homEquiv_comp uPre red1.hom toTenPre (R_sh.map luM)).trans
      (congrArg (adjm'.homEquiv _ _).symm ?_)
    have hShM : (unitM0 ▷ μm.obj) ≫ toSh ≫ luM.hom = (λ_ μm.obj).hom := by
      have hto : toSh = (adjm.homEquiv (G0.obj ⊗ μm.obj) (G0 ⊗ μm)) ((Functor.Monoidal.μIso L_m
          G0.obj μm.obj).inv ≫ ((adjm.counit.app G0 : L_m.obj G0.obj ⟶ G0) ⊗ₘ
          (adjm.counit.app μm : L_m.obj μm.obj ⟶ μm))) := (adjm.homEquiv_unit _ _ _).symm
      rw [hto]; change (unitM0 ▷ μm.obj) ≫ (adjm.homEquiv (G0.obj ⊗ μm.obj) (G0 ⊗ μm)) _ ≫
        (sheafToPresheaf S.smallEtaleTopology _).map luM = (λ_ μm.obj).hom
      rw [← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_left]
      dsimp only [L_m]
      rw [Category.assoc, Functor.Monoidal.μIso_inv, ← Functor.OplaxMonoidal.δ_natural_left_assoc,
        ← Functor.Monoidal.μIso_inv, MonoidalCategory.whiskerRight_comp_tensorHom_assoc]
      have hu : (presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift m))).map unitM0 ≫
          (adjm.counit.app G0 : L_m.obj G0.obj ⟶ G0) = (Functor.Monoidal.εIso L_m).inv :=
        ((adjm.homEquiv_counit _ G0 unitM0).symm).trans <| (congrArg (adjm.homEquiv _ G0).symm
          (adjm.homEquiv_unit _ G0 (Functor.Monoidal.εIso L_m).inv).symm).trans
            ((adjm.homEquiv _ G0).symm_apply_apply _)
      rw [hu]; exact (congrArg (adjm.homEquiv _ μm) (sheafLeftUnitor_comp_counit μm)).trans
        (Equiv.apply_symm_apply _ _)
    refine NatTrans.ext (funext fun U ↦ ModuleCat.MonoidalCategory.tensor_ext fun r x ↦ ?_)
    let y : μm.obj.obj U := red1.hom.app U x
    have hM := congrArg (fun τ ↦ τ.app U
      ((φ r : (𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} (ZModLift m))).obj U) ⊗ₜ[ZModLift m] y)) hShM
    change (luM.hom.app U) (toTenPre.app U (uPre.app U r ⊗ₜ[ZModLift m'] red1.hom.app U x)) = _
    rw [hTenPre, huPre]; exact hM.trans ((red1.hom.app U).hom.map_smul r x).symm
  rw [smallEtaleTateTwistOneIso_eq, smallEtaleTateTwistOneIso_eq]
  let fgM : U_m'.obj (R_sh.obj μm) ⟶ S.smallEtaleMu m := (smallEtaleMuModForgetIso S m).hom
  change (U_m'.map redPow1 ≫ U_m'.map (R_sh.map luM)) ≫ fgM =
    (U_m'.map luM' ≫ (smallEtaleMuModForgetIso S m').hom) ≫ smallEtaleMuModReduction S h
  rw [← U_m'.map_comp, hMod, U_m'.map_comp, Category.assoc, Category.assoc]; congr 1
private lemma smallEtaleMuTensorPowerModReduction_self_eq (S : Scheme.{u}) (m : ℕ) [NeZero m]
    (k : ℕ) :
    let φ := zmodLiftModReduction.{u} (dvd_refl m)
    let R_sh := sheafCompose S.smallEtaleTopology
      (ModuleCat.restrictScalars φ : ModuleCat.{u} (ZModLift m) ⥤ ModuleCat.{u} (ZModLift m))
    ∀ (eR : R_sh ≅ 𝟭 _),
      (∀ F U (x : (R_sh.obj F).obj.obj U), ((eR.hom.app F).hom.app U x : F.obj.obj U) = x) →
      (∀ F U (x : F.obj.obj U), ((eR.inv.app F).hom.app U x : F.obj.obj U) = x) →
      smallEtaleMuTensorPowerModReduction S (dvd_refl m) k ≫
          eR.hom.app (sheafTensorPower (smallEtaleMuMod S m) k) =
        𝟙 (sheafTensorPower (smallEtaleMuMod S m) k) := by
  intro φ R_sh eR heR_hom heR_inv
  have hφ : ∀ r : ZModLift.{u} m, φ r = r := fun r ↦
    ULift.ext (RingHom.congr_fun (ZMod.castHom_self (n := m)) r.down)
  let adj := sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} (ZModLift m))
  let L := presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift m))
  let μm := smallEtaleMuMod S m
  have hred1 : smallEtaleMuModReductionMod S (dvd_refl m) ≫ eR.hom.app μm = 𝟙 μm := by
    ext U x; let x' : Additive (rootsOfUnity m Γ(U.unop.left, ⊤)) := x
    change (eR.hom.app μm).hom.app U ((smallEtaleMuModReductionMod S (dvd_refl m)).hom.app U x) = x
    rw [heR_hom]; apply Additive.toMul.injective; apply Subtype.ext
    change ((smallEtaleMuModReduction S (dvd_refl m)).hom.app U x' :
        Additive (rootsOfUnity m Γ(U.unop.left, ⊤))).toMul.1 = x'.toMul.1
    rw [smallEtaleMuModReduction_app_apply, Nat.div_self (NeZero.pos m), pow_one]
  induction k with
  | zero =>
      let r0_mod : 𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift m))) ⟶ R_sh.obj (𝟙_ _) :=
        smallEtaleMuTensorPowerModReduction S (dvd_refl m) 0
      obtain ⟨uPre, huPre, hr0⟩ : ∃ u : 𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} (ZModLift m)) ⟶
            (R_sh.obj (𝟙_ _)).obj, (∀ U r, (u.app U r : _) = (toSheafify S.smallEtaleTopology (𝟙_ _)
              ≫ (Functor.Monoidal.εIso L).inv.hom).app U (φ r)) ∧
          r0_mod = (Functor.Monoidal.εIso L).hom ≫ (adj.homEquiv _ (R_sh.obj (𝟙_ _))).symm u :=
        ⟨_, fun _ _ ↦ rfl, rfl⟩
      change r0_mod ≫ eR.hom.app (𝟙_ _) = 𝟙 (𝟙_ _)
      rw [hr0, Category.assoc, ← Adjunction.homEquiv_naturality_right_symm]
      have hu : (adj.homEquiv (𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} (ZModLift m))) (𝟙_ _)).symm
          (uPre ≫ (eR.hom.app (𝟙_ _)).hom) = (Functor.Monoidal.εIso L).inv := by
        apply (adj.homEquiv _ _).injective; rw [Equiv.apply_symm_apply]
        refine NatTrans.ext (funext fun U ↦ ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_)
        change (eR.hom.app (𝟙_ _)).hom.app U (uPre.app U r) =
          (adj.unit.app (𝟙_ _) ≫ (Functor.Monoidal.εIso L).inv.hom).app U r
        rw [heR_hom, huPre, hφ]
      exact (congrArg ((Functor.Monoidal.εIso L).hom ≫ ·) hu).trans (Iso.hom_inv_id _)
  | succ k ih =>
      let G := sheafTensorPower μm k; let G' := R_sh.obj G; let μm' := R_sh.obj μm
      have hik : smallEtaleMuTensorPowerModReduction S (dvd_refl m) k = eR.inv.app G := by
        rw [← cancel_mono (eR.hom.app G), ih, Iso.inv_hom_id_app]; rfl
      have h1k : smallEtaleMuModReductionMod S (dvd_refl m) = eR.inv.app μm := by
        rw [← cancel_mono (eR.hom.app μm), hred1, Iso.inv_hom_id_app]; rfl
      let eSrc : L.obj (G.obj ⊗ μm.obj) ⟶ G ⊗ μm :=
        (Functor.Monoidal.μIso L G.obj μm.obj).inv ≫ (adj.counit.app G ⊗ₘ adj.counit.app μm)
      have _ : IsIso eSrc := by dsimp only [eSrc]; infer_instance
      let toSh : G.obj ⊗ μm.obj ⟶ (G ⊗ μm).obj := toSheafify S.smallEtaleTopology _ ≫ eSrc.hom
      let redS : G ⊗ μm ⟶ R_sh.obj (G ⊗ μm) :=
        smallEtaleMuTensorPowerModReduction S (dvd_refl m) (k + 1)
      obtain ⟨toTenPre, hTenPre, hrS⟩ : ∃ t : G'.obj ⊗ μm'.obj ⟶ (R_sh.obj (G ⊗ μm)).obj,
          (∀ U a b, (t.app U (a ⊗ₜ[ZModLift m] b) : (G ⊗ μm).obj.obj U) =
            toSh.app U ((a : G.obj.obj U) ⊗ₜ[ZModLift m] (b : μm.obj.obj U))) ∧
          redS = (smallEtaleMuTensorPowerModReduction S (dvd_refl m) k ⊗ₘ
              smallEtaleMuModReductionMod S (dvd_refl m)) ≫
            ((asIso (adj.counit.app G')).inv ⊗ₘ (asIso (adj.counit.app μm')).inv) ≫
            (Functor.Monoidal.μIso L G'.obj μm'.obj).hom ≫
            (adj.homEquiv _ (R_sh.obj (G ⊗ μm))).symm t := ⟨_, fun _ _ _ ↦ rfl, rfl⟩
      change redS ≫ eR.hom.app (G ⊗ μm) = 𝟙 (G ⊗ μm)
      rw [← cancel_epi eSrc, Category.comp_id, hrS, hik, h1k]; dsimp only [eSrc]
      have hcG : (adj.counit.app G ≫ eR.inv.app G) ≫ (asIso (adj.counit.app G')).inv =
          L.map (eR.inv.app G).hom := sheafification_counit_conj (eR.inv.app G)
      have hcM : (adj.counit.app μm ≫ eR.inv.app μm) ≫ (asIso (adj.counit.app μm')).inv =
          L.map (eR.inv.app μm).hom := sheafification_counit_conj (eR.inv.app μm)
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, hcG, hcM]
      refine (sheafTensor_homEquiv_comp (eR.inv.app G).hom (eR.inv.app μm).hom toTenPre
        (eR.hom.app (G ⊗ μm) : R_sh.obj (G ⊗ μm) ⟶ G ⊗ μm)).trans ?_
      apply (adj.homEquiv (G.obj ⊗ μm.obj) (G ⊗ μm)).injective; dsimp only [Functor.id_obj]
      change (adj.homEquiv _ _) ((adj.homEquiv _ _).symm _) = _
      rw [Equiv.apply_symm_apply, adj.homEquiv_unit]
      refine NatTrans.ext (funext fun U ↦ ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_)
      change (eR.hom.app (G ⊗ μm)).hom.app U (toTenPre.app U ((eR.inv.app G).hom.app U a
        ⊗ₜ[ZModLift m] (eR.inv.app μm).hom.app U b)) = toSh.app U (a ⊗ₜ[ZModLift m] b)
      rw [heR_hom, hTenPre, heR_inv, heR_inv]
/-- For $m = m' \ge 1$, modulus reduction on $\mu_m^{\otimes i}$ is the identity. -/
@[simp] theorem smallEtaleTateTwistModReduction_self (S : Scheme.{u}) (m : ℕ) [NeZero m]
    (hm : IsUnit (m : Γ(S, ⊤))) (i : ℤ) :
    smallEtaleTateTwistModReduction S (dvd_refl m) hm i = 𝟙 (smallEtaleTateTwist S m i) := by
  let φ := zmodLiftModReduction.{u} (dvd_refl m)
  have hφ_id : φ = RingHom.id (ZModLift.{u} m) :=
    RingHom.ext fun r ↦ ULift.ext (RingHom.congr_fun (ZMod.castHom_self (n := m)) r.down)
  let R : ModuleCat.{u} (ZModLift m) ⥤ ModuleCat.{u} (ZModLift m) := ModuleCat.restrictScalars φ
  let R_sh := sheafCompose S.smallEtaleTopology R
  let eR_mod : R ≅ 𝟭 (ModuleCat.{u} (ZModLift m)) := ModuleCat.restrictScalarsId' φ hφ_id
  have heR : ∀ (ψ : ZModLift.{u} m →+* ZModLift.{u} m) (hψ : ψ = RingHom.id _)
      (M : ModuleCat.{u} (ZModLift m)), (∀ x : (ModuleCat.restrictScalars ψ).obj M,
        ((ModuleCat.restrictScalarsId' ψ hψ).hom.app M x : M) = x) ∧
      (∀ x : M, ((ModuleCat.restrictScalarsId' ψ hψ).inv.app M x : M) = x) := by
    rintro _ rfl _; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eR : R_sh ≅ 𝟭 (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift m))) :=
    NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ (Functor.isoWhiskerLeft F.obj eR_mod))
      (fun f ↦ by ext U x; exact ConcreteCategory.congr_hom (eR_mod.hom.naturality (f.hom.app U)) x)
  have heR_hom F U (x : (R_sh.obj F).obj.obj U) : ((eR.hom.app F).hom.app U x : F.obj.obj U) = x :=
    (heR φ hφ_id (F.obj.obj U)).1 x
  have heR_inv F U (x : F.obj.obj U) : ((eR.inv.app F).hom.app U x : F.obj.obj U) = x :=
    (heR φ hφ_id (F.obj.obj U)).2 x
  let U_m := sheafCompose S.smallEtaleTopology (forget₂ (ModuleCat.{u} (ZModLift m)) AddCommGrpCat)
  have hU_of_eR (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZModLift m))) (g : F ⟶ R_sh.obj F)
      (hg : g ≫ eR.hom.app F = 𝟙 F) :
      (U_m.map (X := F) (Y := R_sh.obj F) g : U_m.obj F ⟶ U_m.obj F) = 𝟙 (U_m.obj F) := by
    ext U x; exact (heR_hom F U (g.hom.app U x)).symm.trans (congrArg (fun τ ↦ τ.hom.app U x) hg)
  let μm := smallEtaleMuMod S m
  have hPow (k : ℕ) := smallEtaleMuTensorPowerModReduction_self_eq S m k eR heR_hom heR_inv
  cases i with
  | ofNat k => exact hU_of_eR (sheafTensorPower μm k) _ (hPow k)
  | negSucc k =>
      let r := (Nat.totient_dvd_of_dvd (dvd_refl m)).choose
      have hr1 : r = 1 := Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (NeZero.pos m))
        (by simpa using (Nat.totient_dvd_of_dvd (dvd_refl m)).choose_spec.symm)
      have hCancel : ∀ {a q : ℕ} (hm' : IsUnit (m : Γ(S, ⊤))) (hq : q = 0)
          (hF : sheafTensorPower μm a = sheafTensorPower μm (a + q * Nat.totient m)),
          eqToHom hF ≫ (sheafTensorPowerTotientCancel S m hm' a q).hom = 𝟙 _ := by
        rintro a _ _ rfl _; rw [sheafTensorPowerTotientCancel_zero]; simp
      let M := (Nat.totient m - 1) * (k + 1); have hq0 : (r - 1) * (k + 1) = 0 := by simp [hr1]
      dsimp only [smallEtaleTateTwistModReduction]; refine hU_of_eR (sheafTensorPower μm M) _ ?_
      rw [Iso.trans_hom, eqToIso.hom, hCancel _ hq0, (sheafCompose _ _).map_id, Category.comp_id]
      exact hPow M
end ModulusReduction
end PaperLib
