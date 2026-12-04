module

public import PaperLib.AlgebraicGeometry.Cohomology.ProjectiveFiniteness
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

import PaperLib.AlgebraicGeometry.Compactification.Existence
import PaperLib.AlgebraicGeometry.ProjectiveSpace.Segre
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange

/-!
# Acyclic Čech Comparison, Relative Projective Serre Vanishing, and Chow's Lemma

This module provides the three geometric pillars bridging projective cohomology finiteness
(`ProjectiveFiniteness.lean`) and Grothendieck's proper finiteness theorem:

1. **Acyclic Čech comparison (`cohomologyPushforwardBaseLinearEquivOfAcyclic`)**: for any
   morphism `f : X ⟶ Y` over `Spec R` and finite affine open cover `U` of `Y` (closed under
   nonempty finite intersections), if `f_* M` is quasi-coherent and
   `H^{k+1}(f⁻¹(⋂_{i∈s} U_i), M)` vanishes for every nonempty `s`, then
   `H^n(Y, f_* M) ≃ₗ[R] H^n(X, M)` as `R`-modules.
2. **Base change of `ℙ^{n+1}_R` and relative projective finiteness / vanishing**: identifying
   `ℙ^{n+1}_S` with `ℙ^{n+1}_R ×_{Spec R} Spec S` via a single graded homomorphism whose
   pullback sends `𝒪(d)` to `𝒪(d)`, we deduce both coherence of `π_* G`
   (`isCoherent_pushforward_of_closedImmersion_projSpace`) and relative Serre vanishing on
   preimages of affine opens (`exists_serre_vanishing_preimage_affineOpen`) whenever `X'` embeds
   as a closed subscheme of `ℙ^{N+1}_R` over a locally Noetherian separated `Spec R`-scheme `X`.
3. **Chow's lemma (`exists_chow_cover_of_isIntegral_isProper`)**: every integral proper scheme `X`
   over a Noetherian ring `R` is dominated by a projective `R`-scheme `X'` via a proper birational
   morphism `π : X' ⟶ X` that is an isomorphism over a nonempty open `U₀ ⊆ X` and admits a closed
   immersion `ι' : X' ⟶ ℙ^{N+1}_R` over `Spec R`.

## Main declarations

* `AlgebraicGeometry.ProperFiniteness.subsingleton_cohomologyOn_of_subsingleton_restrict`,
  `AlgebraicGeometry.ProperFiniteness.cohomologyPushforwardIsoOfAcyclic`,
  `AlgebraicGeometry.ProperFiniteness.cohomologyPushforwardIsoOfAcyclic_naturality`,
  `AlgebraicGeometry.ProperFiniteness.cohomologyPushforwardIsoOfAcyclic_hom_smul`,
  `AlgebraicGeometry.ProperFiniteness.cohomologyPushforwardBaseLinearEquivOfAcyclic`:
  acyclic direct-image Čech cohomology comparison, naturality, and `R`-linear equivalence.
* `AlgebraicGeometry.ProperFiniteness.symModBaseChangeEquiv`,
  `AlgebraicGeometry.ProperFiniteness.projSpaceBaseChangeHom`,
  `AlgebraicGeometry.ProperFiniteness.projSpaceBaseChangeHom_irrelevant`,
  `AlgebraicGeometry.ProperFiniteness.projSpaceBaseChangeMap`,
  `AlgebraicGeometry.ProperFiniteness.isPullback_projSpaceBaseChange`,
  `AlgebraicGeometry.ProperFiniteness.pullbackTwistingSheafBaseChangeIso`,
  `AlgebraicGeometry.ProperFiniteness.pullbackTwistingSheafBaseChangeIso_hom`:
  affine base change of `ℙ^{n+1}_R` and pullback identification of twisting sheaves `𝒪(d)`.
* `AlgebraicGeometry.ProperFiniteness.isCoherent_pushforward_of_closedImmersion_projSpace`,
  `AlgebraicGeometry.ProperFiniteness.exists_serre_vanishing_preimage_affineOpen`:
  coherence of direct image and relative Serre vanishing on preimages of affine opens for schemes
  closed in `ℙ^{N+1}_R`.
* `AlgebraicGeometry.ProperFiniteness.exists_chow_cover_of_isIntegral_isProper`:
  Chow's lemma over a Noetherian affine base producing a closed immersion into `ℙ^{N+1}_R`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
  TopologicalSpace
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.ProperFiniteness

open AlgebraicGeometry.Scheme.Modules
open PaperLib.AlgebraicGeometry.ProperFiniteness

noncomputable section

/-! ### Section 1 — Acyclic Čech Cohomology Comparison -/

section AcyclicCech

open TauCeti TauCeti.AlgebraicGeometry.Scheme.Modules

/-- Vanishing of cohomology on an open subscheme `V` transfers to `cohomologyOn M k V`. -/
theorem subsingleton_cohomologyOn_of_subsingleton_restrict {X : Scheme.{u}}
    (M : X.Modules) (V : X.Opens) (k : ℕ)
    (h : Subsingleton (Cohomology (M.restrict V.ι) k)) :
    Subsingleton (cohomologyOn M k V) := by
  have e := cohomologyOnOpensRangeIso V.ι M k
  rw [V.opensRange_ι] at e
  exact e.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr h

private def cechComplexPushforwardIso {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u}
    (U : ι → Y.Opens) (M : X.Modules) :
    (cechComplexFunctor U).obj
        ((SheafOfModules.toSheaf Y.ringCatSheaf).obj ((pushforward f).obj M)).obj ≅
      (cechComplexFunctor fun i ↦ f ⁻¹ᵁ U i).obj
        ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).obj :=
  (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map f.base) U
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).obj
    fun _ _ ↦ inferInstance).symm

private lemma cechComplexPushforwardIso_naturality {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u}
    (U : ι → Y.Opens) {M N : X.Modules} (α : M ⟶ N) :
    (cechComplexFunctor U).map
          ((SheafOfModules.toSheaf Y.ringCatSheaf).map ((pushforward f).map α)).hom ≫
        (cechComplexPushforwardIso f U N).hom =
      (cechComplexPushforwardIso f U M).hom ≫ (cechComplexFunctor fun i ↦ f ⁻¹ᵁ U i).map
        ((SheafOfModules.toSheaf X.ringCatSheaf).map α).hom :=
  (Iso.eq_inv_comp _).2 <| (Category.assoc _ _ _).symm.trans <| (Iso.comp_inv_eq _).2 <|
    (TauCeti.CategoryTheory.cechComplexFunctor_map_comp_cechComplexCompIso_hom (Opens.map f.base)
      U _ (fun _ _ ↦ inferInstance)
      ((SheafOfModules.toSheaf X.ringCatSheaf).map α).hom).symm

/-- **Cohomology comparison for an acyclic direct image**: if `U` is a finite affine open cover of
`Y` closed under nonempty finite intersections, `f_* M` is quasi-coherent, and `M` has vanishing
higher cohomology on `f⁻¹(⋂_{i∈s} U_i)` for every nonempty finite `s`, then
`Hⁿ(Y, f_* M) ≅ Hⁿ(X, M)` as abelian groups. -/
def cohomologyPushforwardIsoOfAcyclic {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u} [Finite ι]
    (U : ι → Y.Opens) (hU_inf : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤) (M : X.Modules) [((pushforward f).obj M).IsQuasicoherent]
    (hacyc : ∀ s : Finset ι, s.Nonempty → ∀ k : ℕ,
      Subsingleton (cohomologyOn M (k + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i)))
    (n : ℕ) :
    AddCommGrpCat.of (Cohomology ((pushforward f).obj M) n) ≅
      AddCommGrpCat.of (Cohomology M n) :=
  (homologyCechComplexIsoCohomology U hU_inf hcover ((pushforward f).obj M) n).symm ≪≫
    HomologicalComplex.homologyMapIso (cechComplexPushforwardIso f U M) n ≪≫
    TauCeti.Topology.homologyCechComplexIsoH (fun i ↦ f ⁻¹ᵁ U i)
      (f.iSup_preimage_eq_top hcover) _ hacyc n

/-- Naturality of `cohomologyPushforwardIsoOfAcyclic` in the coefficient sheaf. -/
theorem cohomologyPushforwardIsoOfAcyclic_naturality {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u}
    [Finite ι] (U : ι → Y.Opens)
    (hU_inf : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    {M N : X.Modules} [((pushforward f).obj M).IsQuasicoherent]
    [((pushforward f).obj N).IsQuasicoherent]
    (hM : ∀ s : Finset ι, s.Nonempty → ∀ k : ℕ,
      Subsingleton (cohomologyOn M (k + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i)))
    (hN : ∀ s : Finset ι, s.Nonempty → ∀ k : ℕ,
      Subsingleton (cohomologyOn N (k + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i)))
    (α : M ⟶ N) (n : ℕ) :
    (cohomologyFunctor Y n).map ((pushforward f).map α) ≫
        (cohomologyPushforwardIsoOfAcyclic f U hU_inf hcover N hN n).hom =
      (cohomologyPushforwardIsoOfAcyclic f U hU_inf hcover M hM n).hom ≫
        (cohomologyFunctor X n).map α := by
  have hY := homologyMap_comp_homologyCechComplexIsoCohomology_hom U hU_inf hcover
    ((pushforward f).map α) n
  have hC := congrArg (HomologicalComplex.homologyMap · n)
    (cechComplexPushforwardIso_naturality f U α)
  have hX := TauCeti.Topology.homologyMap_comp_homologyCechComplexIsoH_hom
    (fun i ↦ f ⁻¹ᵁ U i) (f.iSup_preimage_eq_top hcover) hM hN
    ((SheafOfModules.toSheaf X.ringCatSheaf).map α) n
  simp only [HomologicalComplex.homologyMap_comp] at hC
  simp only [cohomologyPushforwardIsoOfAcyclic, Iso.trans_hom, Iso.symm_hom,
    HomologicalComplex.homologyMapIso_hom]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine (Iso.eq_inv_comp _).2 ?_
  exact (Category.assoc _ _ _).symm.trans <| (hY.symm =≫ _).trans <|
    (Category.assoc _ _ _).trans <| (_ ≫= Iso.hom_inv_id_assoc _ _).trans <|
    (Category.assoc _ _ _).symm.trans <| (hC =≫ _).trans <| (Category.assoc _ _ _).trans <|
    (_ ≫= hX).trans (Category.assoc _ _ _).symm

/-- Scalar compatibility of `cohomologyPushforwardIsoOfAcyclic`. -/
lemma cohomologyPushforwardIsoOfAcyclic_hom_smul {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u}
    [Finite ι] (U : ι → Y.Opens)
    (hU_inf : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (M : X.Modules) [((pushforward f).obj M).IsQuasicoherent]
    (hacyc : ∀ s : Finset ι, s.Nonempty → ∀ k : ℕ,
      Subsingleton (cohomologyOn M (k + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i)))
    (n : ℕ) (r : Γ(Y, ⊤)) (x : Cohomology ((pushforward f).obj M) n) :
    (cohomologyPushforwardIsoOfAcyclic f U hU_inf hcover M hacyc n).hom (r • x) =
      f.appTop r • (cohomologyPushforwardIsoOfAcyclic f U hU_inf hcover M hacyc n).hom x := by
  have h := ConcreteCategory.congr_hom (cohomologyPushforwardIsoOfAcyclic_naturality f U hU_inf
    hcover hacyc hacyc (M.globalSectionsSmul (f.appTop r)) n) x
  rw [pushforward_map_globalSectionsSmul] at h
  erw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply] at h
  rw [cohomology_smul, cohomology_smul]
  exact h

/-- **Base-ring linear cohomology comparison for an acyclic direct image**: under the hypotheses of
`cohomologyPushforwardIsoOfAcyclic` over `Spec R`, `Hⁿ(Y, f_* M) ≃ₗ[R] Hⁿ(X, M)`. -/
def cohomologyPushforwardBaseLinearEquivOfAcyclic (R : Type u) [CommRing R]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of R))] {ι : Type u} [Finite ι] (U : ι → Y.Opens)
    (hU_inf : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (M : X.Modules) [((pushforward f).obj M).IsQuasicoherent]
    (hacyc : ∀ s : Finset ι, s.Nonempty → ∀ k : ℕ,
      Subsingleton (cohomologyOn M (k + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i)))
    (n : ℕ) :
    Cohomology ((pushforward f).obj M) n ≃ₗ[R] Cohomology M n where
  __ := (cohomologyPushforwardIsoOfAcyclic f U hU_inf hcover M hacyc n).addCommGroupIsoToAddEquiv
  map_smul' r x := by
    have hr : f.appTop (baseRingToGlobalSections R Y r) = baseRingToGlobalSections R X r := by
      rw [baseRingToGlobalSections_apply, baseRingToGlobalSections_apply,
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, HomIsOver.comp_over]
    change (cohomologyPushforwardIsoOfAcyclic f U hU_inf hcover M hacyc n).hom (r • x) =
      r • (cohomologyPushforwardIsoOfAcyclic f U hU_inf hcover M hacyc n).hom x
    simp only [base_smul_cohomology]
    rw [cohomologyPushforwardIsoOfAcyclic_hom_smul, hr]

end AcyclicCech

/-! ### Section 2 — Base Change of `ℙ^{n+1}_R` and Relative Serre Vanishing -/

section ProjectiveBaseChange

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ)

/-- The canonical `S`-linear identification
`S ⊗[R] (Fin (n + 2) → R) ≃ₗ[S] (Fin (n + 2) → S)`. -/
def symModBaseChangeEquiv : S ⊗[R] symMod R n ≃ₗ[S] symMod S n :=
  ((Pi.basisFun R (Fin (n + 2))).baseChange S).equivFun

private def projSpaceBaseChangeHomStep1 :
    symGraded R n →+*ᵍ (fun k ↦ (symGraded R n k).baseChange S) :=
  TauCeti.GradedAlgebra.baseChangeMap S (symGraded R n)

private def projSpaceBaseChangeHomStep2 :
    (fun k ↦ (symGraded R n k).baseChange S) →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule S (S ⊗[R] symMod R n) :=
  TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom.toGradedRingHom

private def projSpaceBaseChangeHomStep3 :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule S (S ⊗[R] symMod R n) →+*ᵍ symGraded S n :=
  SymmetricAlgebra.gradedMap S (symModBaseChangeEquiv R S n).toLinearMap

private def projSpaceBaseChangeHomStep3Inv :
    symGraded S n →+*ᵍ TauCeti.SymmetricAlgebra.homogeneousSubmodule S (S ⊗[R] symMod R n) :=
  SymmetricAlgebra.gradedMap S (symModBaseChangeEquiv R S n).symm.toLinearMap

private lemma projSpaceBaseChangeHomStep3_surjective :
    Function.Surjective (projSpaceBaseChangeHomStep3 R S n) := fun x ↦ by
  obtain ⟨y, rfl⟩ := SymmetricAlgebra.map_surjective S
    (symModBaseChangeEquiv R S n).toLinearMap (symModBaseChangeEquiv R S n).surjective x
  exact ⟨y, SymmetricAlgebra.gradedMap_apply S _ y⟩

private lemma projSpaceBaseChangeHomStep3_leftInverse :
    Function.LeftInverse (projSpaceBaseChangeHomStep3Inv R S n)
      (projSpaceBaseChangeHomStep3 R S n) := fun x ↦ by
  dsimp only [projSpaceBaseChangeHomStep3, projSpaceBaseChangeHomStep3Inv]
  rw [SymmetricAlgebra.gradedMap_apply, SymmetricAlgebra.gradedMap_apply]
  exact SymmetricAlgebra.map_leftInverse S (symModBaseChangeEquiv R S n).left_inv x

private lemma projSpaceBaseChangeHomStep3_rightInverse :
    Function.RightInverse (projSpaceBaseChangeHomStep3Inv R S n)
      (projSpaceBaseChangeHomStep3 R S n) := fun x ↦ by
  dsimp only [projSpaceBaseChangeHomStep3, projSpaceBaseChangeHomStep3Inv]
  rw [SymmetricAlgebra.gradedMap_apply, SymmetricAlgebra.gradedMap_apply]
  exact SymmetricAlgebra.map_rightInverse S (symModBaseChangeEquiv R S n).right_inv x

private lemma projSpaceBaseChangeHomStep1_irrelevant :
    HomogeneousIdeal.irrelevant (fun k ↦ (symGraded R n k).baseChange S) ≤
      (HomogeneousIdeal.irrelevant (symGraded R n)).map (projSpaceBaseChangeHomStep1 R S n) :=
  HomogeneousIdeal.irrelevant_le_map_baseChangeMap S (symGraded R n)

private lemma projSpaceBaseChangeHomStep2_irrelevant :
    HomogeneousIdeal.irrelevant
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (S ⊗[R] symMod R n)) ≤
      (HomogeneousIdeal.irrelevant (fun k ↦ (symGraded R n k).baseChange S)).map
        (projSpaceBaseChangeHomStep2 R S n) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective _
    TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom_rightInverse.surjective

private lemma projSpaceBaseChangeHomStep3_irrelevant :
    HomogeneousIdeal.irrelevant (symGraded S n) ≤
      (HomogeneousIdeal.irrelevant
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (S ⊗[R] symMod R n))).map
        (projSpaceBaseChangeHomStep3 R S n) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective _
    (projSpaceBaseChangeHomStep3_surjective R S n)

private lemma irrelevant_le_map_comp {A B C τ₁ τ₂ τ₃ : Type u}
    [CommRing A] [CommRing B] [CommRing C]
    [SetLike τ₁ A] [AddSubgroupClass τ₁ A] [SetLike τ₂ B] [AddSubgroupClass τ₂ B]
    [SetLike τ₃ C] [AddSubgroupClass τ₃ C]
    {𝒜 : ℕ → τ₁} {ℬ : ℕ → τ₂} {𝒞 : ℕ → τ₃}
    [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]
    {f : 𝒜 →+*ᵍ ℬ} {g : ℬ →+*ᵍ 𝒞}
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hg : HomogeneousIdeal.irrelevant 𝒞 ≤ (HomogeneousIdeal.irrelevant ℬ).map g) :
    HomogeneousIdeal.irrelevant 𝒞 ≤ (HomogeneousIdeal.irrelevant 𝒜).map (g.comp f) := by
  change (HomogeneousIdeal.irrelevant 𝒞).toIdeal ≤
    Ideal.map (g.toRingHom.comp f.toRingHom) (HomogeneousIdeal.irrelevant 𝒜).toIdeal
  rw [← Ideal.map_map]
  exact le_trans hg (Ideal.map_mono (show (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ _ from hf))

/-- The composite graded ring homomorphism `Sym_R(R^{n+2}) →+*ᵍ Sym_S(S^{n+2})` inducing the
base change projection `ℙ^{n+1}_S ⟶ ℙ^{n+1}_R`. -/
def projSpaceBaseChangeHom : symGraded R n →+*ᵍ symGraded S n :=
  (projSpaceBaseChangeHomStep3 R S n).comp
    ((projSpaceBaseChangeHomStep2 R S n).comp (projSpaceBaseChangeHomStep1 R S n))

/-- The irrelevant-ideal condition for `projSpaceBaseChangeHom`. -/
theorem projSpaceBaseChangeHom_irrelevant :
    HomogeneousIdeal.irrelevant (symGraded S n) ≤
      (HomogeneousIdeal.irrelevant (symGraded R n)).map (projSpaceBaseChangeHom R S n) :=
  irrelevant_le_map_comp
    (irrelevant_le_map_comp (projSpaceBaseChangeHomStep1_irrelevant R S n)
      (projSpaceBaseChangeHomStep2_irrelevant R S n))
    (projSpaceBaseChangeHomStep3_irrelevant R S n)

/-- The canonical projection `ℙ^{n+1}_S ⟶ ℙ^{n+1}_R` induced by `projSpaceBaseChangeHom`. -/
@[expose] def projSpaceBaseChangeMap : projSpace S n ⟶ projSpace R n :=
  Proj.map (projSpaceBaseChangeHom R S n) (projSpaceBaseChangeHom_irrelevant R S n)

/-- **Base change of projective space**: `ℙ^{n+1}_S` is the fiber product of `ℙ^{n+1}_R` along
`Spec S ⟶ Spec R`, with first projection `projSpaceBaseChangeMap R S n`. -/
theorem isPullback_projSpaceBaseChange :
    IsPullback (projSpaceBaseChangeMap R S n) (projSpace S n ↘ Spec (.of S))
      (projSpace R n ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  let eLin : projSpace S n ≅
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (S ⊗[R] symMod R n)) :=
    Proj.mapIso (projSpaceBaseChangeHomStep3 R S n) (projSpaceBaseChangeHomStep3Inv R S n)
      (projSpaceBaseChangeHomStep3_rightInverse R S n)
      (projSpaceBaseChangeHomStep3_leftInverse R S n)
  have hpbSym := Proj.isPullback_symmetricAlgebra_baseChange R S (symMod R n)
  have heLin_over : eLin.hom ≫ TauCeti.SymmetricAlgebra.projToSpec S (S ⊗[R] symMod R n) =
      (projSpace S n ↘ Spec (.of S)) := by
    dsimp only [eLin]
    rw [Proj.mapIso_hom, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
      TauCeti.SymmetricAlgebra.projToSpec_def, TauCeti.SymmetricAlgebra.projToSpec_def,
      ← Proj.toSpecCoeff_def, ← Proj.toSpecCoeff_def]
    refine Proj.map_toSpecCoeff _ (projSpaceBaseChangeHomStep3 R S n)
      (projSpaceBaseChangeHomStep3_irrelevant R S n) fun s ↦ Subtype.ext ?_
    change projSpaceBaseChangeHomStep3 R S n (algebraMap S _ s) = algebraMap S _ s
    rw [projSpaceBaseChangeHomStep3, SymmetricAlgebra.gradedMap_apply, AlgHom.commutes]
  have hfst : eLin.hom ≫ (Proj.symmetricAlgebraScalarTensorIso R S (symMod R n)).hom ≫
        Proj.baseChangeProjection (symGraded R n) S = projSpaceBaseChangeMap R S n := by
    dsimp only [eLin, projSpaceBaseChangeMap, projSpaceBaseChangeHom]
    rw [Proj.mapIso_hom, Proj.symmetricAlgebraScalarTensorIso_hom, Proj.baseChangeProjection_def,
      ← Proj.map_comp, ← Proj.map_comp]
    rfl
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, TauCeti.SymmetricAlgebra.over_eq_projToSpec]
  exact hpbSym.of_iso' eLin (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rw [Iso.refl_hom, Category.comp_id]; exact hfst)
    (by
      rw [Iso.refl_hom, Category.comp_id, heLin_over,
        TauCeti.SymmetricAlgebra.over_eq_projToSpec])
    (by simp) (by simp)

/-- **Twisting sheaves pull back along `projSpaceBaseChangeMap`**:
`(projSpaceBaseChangeMap R S n)^* 𝒪_{ℙ^{n+1}_R}(d) ≅ 𝒪_{ℙ^{n+1}_S}(d)`. -/
@[expose] def pullbackTwistingSheafBaseChangeIso (d : ℤ) :
    (Scheme.Modules.pullback (projSpaceBaseChangeMap R S n)).obj
        (Proj.twistingSheaf (symGraded R n) d) ≅
      Proj.twistingSheaf (symGraded S n) d :=
  @asIso _ _ _ _
    (Proj.pullbackTwistingSheafMap (projSpaceBaseChangeHom R S n)
      (projSpaceBaseChangeHom_irrelevant R S n) d)
    (TauCeti.SymmetricAlgebra.isIso_pullbackTwistingSheafMap
      (R := R) (M := symMod R n) (projSpaceBaseChangeHom R S n)
      (projSpaceBaseChangeHom_irrelevant R S n) d)

/-- The forward morphism of `pullbackTwistingSheafBaseChangeIso` is
`Proj.pullbackTwistingSheafMap` induced by `projSpaceBaseChangeHom`. -/
@[simp]
lemma pullbackTwistingSheafBaseChangeIso_hom (d : ℤ) :
    (pullbackTwistingSheafBaseChangeIso R S n d).hom =
      Proj.pullbackTwistingSheafMap (projSpaceBaseChangeHom R S n)
        (projSpaceBaseChangeHom_irrelevant R S n) d :=
  rfl

end ProjectiveBaseChange

section RelativeProjectiveFinitenessAndVanishing

open TauCeti.AlgebraicGeometry.Scheme.Modules

/-- Internal construction: given an affine open `W` of `X` whose coordinate ring `S = Γ(X, W)` is
an `R`-algebra with `Spec S ⟶ Spec R` equal to `W ⟶ X ⟶ Spec R`, any closed immersion
`ι' : X' ⟶ ℙ^{N+1}_R` over `Spec R` induces a closed immersion
`j_W : π⁻¹ W ⟶ ℙ^{N+1}_S` over `Spec S` compatible with `projSpaceBaseChangeMap`. -/
private theorem exists_closedImmersion_preimage_projSpace_aux
    {R : Type u} [CommRing R] {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of R))] [Scheme.Over X (Spec (.of R))]
    [IsSeparated (X ↘ Spec (.of R))] (π : X' ⟶ X) [Scheme.Hom.IsOver π (Spec (.of R))] {N : ℕ}
    (ι' : X' ⟶ projSpace R N) [Scheme.Hom.IsOver ι' (Spec (.of R))] [IsClosedImmersion ι']
    (W : X.Opens) (hW : IsAffineOpen W) [Algebra R Γ(X, W)]
    (hRS : Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W))) =
      hW.fromSpec ≫ (X ↘ Spec (.of R))) :
    ∃ jW : (π ⁻¹ᵁ W : Scheme) ⟶ projSpace Γ(X, W) N,
      IsClosedImmersion jW ∧
      jW ≫ (projSpace Γ(X, W) N ↘ Spec (.of Γ(X, W))) = (π ∣_ W) ≫ hW.isoSpec.hom ∧
      jW ≫ projSpaceBaseChangeMap R Γ(X, W) N = (π ⁻¹ᵁ W).ι ≫ ι' := by
  let S : Type u := Γ(X, W)
  let P : Scheme.{u} := projSpace R N
  let PS : Scheme.{u} := projSpace S N
  let pP : PS ⟶ P := projSpaceBaseChangeMap R S N
  have hpbP : IsPullback pP (PS ↘ Spec (.of S)) (P ↘ Spec (.of R))
      (hW.fromSpec ≫ (X ↘ Spec (.of R))) := by
    rw [← hRS]
    exact isPullback_projSpaceBaseChange R S N
  let XP := Limits.pullback (X ↘ Spec (.of R)) (P ↘ Spec (.of R))
  let qP : PS ⟶ XP :=
    pullback.lift ((PS ↘ Spec (.of S)) ≫ hW.fromSpec) pP (by rw [Category.assoc, ← hpbP.w])
  have hpb_qP : IsPullback qP (PS ↘ Spec (.of S)) (pullback.fst _ _) hW.fromSpec :=
    IsPullback.of_right (by simpa [qP] using hpbP) (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback (X ↘ Spec (.of R)) (P ↘ Spec (.of R))).flip
  let γ : X' ⟶ XP := pullback.lift π ι' (by simp)
  have hγClosed : IsClosedImmersion γ := by
    have : IsSeparated (pullback.snd (X ↘ Spec (.of R)) (P ↘ Spec (.of R))) := inferInstance
    have hcomp : IsClosedImmersion (γ ≫ pullback.snd _ _) := by
      simpa [γ] using ‹IsClosedImmersion ι'›
    exact IsClosedImmersion.of_comp γ (pullback.snd _ _)
  let jW : (π ⁻¹ᵁ W : Scheme) ⟶ PS :=
    hpb_qP.lift ((π ⁻¹ᵁ W).ι ≫ γ) ((π ∣_ W) ≫ hW.isoSpec.hom) (by
      rw [Category.assoc, pullback.lift_fst, Category.assoc, hW.isoSpec_hom_fromSpec,
        morphismRestrict_ι])
  have hjW_qP : jW ≫ qP = (π ⁻¹ᵁ W).ι ≫ γ := hpb_qP.lift_fst _ _ _
  have hjW_toS : jW ≫ (PS ↘ Spec (.of S)) = (π ∣_ W) ≫ hW.isoSpec.hom :=
    hpb_qP.lift_snd _ _ _
  have hjW_pP : jW ≫ pP = (π ⁻¹ᵁ W).ι ≫ ι' := by
    have h1 := congrArg (· ≫ pullback.snd (X ↘ Spec (.of R)) (P ↘ Spec (.of R))) hjW_qP
    simpa [qP, γ, Category.assoc] using h1
  have hpb_jW : IsPullback jW (π ⁻¹ᵁ W).ι qP γ := by
    have houter : IsPullback ((π ∣_ W) ≫ hW.isoSpec.hom) (π ⁻¹ᵁ W).ι hW.fromSpec π :=
      (isPullback_morphismRestrict π W).of_iso (Iso.refl _) hW.isoSpec (Iso.refl _)
        (Iso.refl _) (by simp) (by simp) (by simp [hW.isoSpec_hom_fromSpec]) (by simp)
    exact IsPullback.of_right (by simpa [hjW_toS, γ] using houter) hjW_qP hpb_qP.flip
  have hjWClosed : IsClosedImmersion jW := MorphismProperty.of_isPullback hpb_jW.flip hγClosed
  exact ⟨jW, hjWClosed, hjW_toS, hjW_pP⟩

private lemma moduleFinite_pushforward_sections_aux
    {R : Type u} [CommRing R] {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of R))] [Scheme.Over X (Spec (.of R))]
    [IsSeparated (X ↘ Spec (.of R))] [IsLocallyNoetherian X]
    (π : X' ⟶ X) [Scheme.Hom.IsOver π (Spec (.of R))] {N : ℕ}
    (ι' : X' ⟶ projSpace R N) [Scheme.Hom.IsOver ι' (Spec (.of R))] [IsClosedImmersion ι']
    (G : X'.Modules) [G.IsCoherent] (W : X.Opens) (hW : IsAffineOpen W) [Algebra R Γ(X, W)]
    (hRS : Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W))) =
      hW.fromSpec ≫ (X ↘ Spec (.of R))) :
    Module.Finite Γ(X, W) Γ((pushforward π).obj G, W) := by
  let S : Type u := Γ(X, W)
  have hSNoeth : IsNoetherianRing S := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  obtain ⟨jW, hjWClosed, hjWOver, _⟩ :=
    exists_closedImmersion_preimage_projSpace_aux π ι' W hW hRS
  let _ : (π ⁻¹ᵁ W : Scheme).Over (Spec (.of S)) := ⟨(π ∣_ W) ≫ hW.isoSpec.hom⟩
  have _ : jW.IsOver (Spec (.of S)) := ⟨hjWOver⟩
  have _ : (π ⁻¹ᵁ W : Scheme).IsProjectiveOver S :=
    Scheme.IsProjectiveOver.of_isClosedImmersion S jW
  have _ : (G.restrict (π ⁻¹ᵁ W).ι).IsCoherent := inferInstance
  have hFinH0 : Module.Finite S (Cohomology (G.restrict (π ⁻¹ᵁ W).ι) 0) :=
    moduleFinite_cohomology_of_isProjectiveOver (G.restrict (π ⁻¹ᵁ W).ι) 0
  have hFinΓ : Module.Finite S Γ(G.restrict (π ⁻¹ᵁ W).ι, ⊤) :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv S (π ⁻¹ᵁ W : Scheme)
      (G.restrict (π ⁻¹ᵁ W).ι))
  have hUeq : (π ⁻¹ᵁ W).ι ''ᵁ ⊤ = π ⁻¹ᵁ W := (π ⁻¹ᵁ W).ι_image_top
  let isoG : Γ(G.restrict (π ⁻¹ᵁ W).ι, ⊤) ≅ Γ(G, π ⁻¹ᵁ W) :=
    G.restrictAppIso (π ⁻¹ᵁ W).ι ⊤ ≪≫ G.presheaf.mapIso (eqToIso hUeq.symm).op
  let eSec : Γ(G.restrict (π ⁻¹ᵁ W).ι, ⊤) ≃ₗ[S] Γ((pushforward π).obj G, W) :=
    { toFun := fun s ↦ isoG.hom s
      invFun := fun t ↦ isoG.inv t
      left_inv := fun s ↦ ConcreteCategory.congr_hom isoG.hom_inv_id s
      right_inv := fun t ↦ ConcreteCategory.congr_hom isoG.inv_hom_id t
      map_add' := fun s₁ s₂ ↦ map_add isoG.hom.hom s₁ s₂
      map_smul' := fun r s ↦ by
        change isoG.hom (r • s) = π.app W r • isoG.hom s
        rw [base_smul_globalSections]
        dsimp only [isoG]
        rw [Iso.trans_hom, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
          Functor.mapIso_hom, Iso.op_hom,
          Scheme.Modules.smul_restrictAppIso_hom_apply, G.map_smul]
        congr 1
        have hring : X'.presheaf.map (eqToIso hUeq.symm).hom.op
            (((π ⁻¹ᵁ W).ι.appIso ⊤).inv
              (baseRingToGlobalSections S (π ⁻¹ᵁ W : Scheme) r)) =
            π.app W r := by
          have hι : ((π ⁻¹ᵁ W).ι.appIso ⊤).inv
              (baseRingToGlobalSections S (π ⁻¹ᵁ W : Scheme) r) =
              (baseRingToGlobalSections S (π ⁻¹ᵁ W : Scheme) r :
                Γ(X', (π ⁻¹ᵁ W).ι ''ᵁ ⊤)) :=
            ConcreteCategory.congr_hom (congrArg Iso.inv ((π ⁻¹ᵁ W).ι_appIso ⊤)) _
          rw [hι, baseRingToGlobalSections_apply]
          change X'.presheaf.map (eqToHom hUeq.symm).op
            (((π ∣_ W) ≫ hW.isoSpec.hom).appTop
              ((Scheme.ΓSpecIso (.of S)).inv r)) = π.app W r
          rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hW.isoSpec_hom_appTop,
            CommRingCat.comp_apply]
          have hΓ : (Scheme.ΓSpecIso Γ(X, W)).hom ((Scheme.ΓSpecIso (.of S)).inv r) = r :=
            ConcreteCategory.congr_hom (Scheme.ΓSpecIso Γ(X, W)).inv_hom_id r
          rw [hΓ]
          have hUeq' : (π ⁻¹ᵁ W).ι ''ᵁ ((π ∣_ W) ⁻¹ᵁ ⊤) = π ⁻¹ᵁ W :=
            (image_morphismRestrict_preimage π W ⊤).trans
              (congrArg (π ⁻¹ᵁ ·) W.ι_image_top)
          have h0 : ((π ∣_ W).appTop :
              Γ(X, W.ι ''ᵁ ⊤) ⟶
                Γ(X', (π ⁻¹ᵁ W).ι ''ᵁ ((π ∣_ W) ⁻¹ᵁ ⊤))) =
              π.app (W.ι ''ᵁ ⊤) ≫
                X'.presheaf.map
                  (eqToHom (image_morphismRestrict_preimage π W ⊤)).op :=
            morphismRestrict_appTop π W
          have hcomp1 : X.presheaf.map (eqToHom W.ι_image_top).op ≫
              π.app (W.ι ''ᵁ ⊤) ≫
              X'.presheaf.map
                (eqToHom (image_morphismRestrict_preimage π W ⊤)).op ≫
              X'.presheaf.map (eqToHom hUeq'.symm).op = π.app W := by
            rw [← Category.assoc, π.naturality (eqToHom W.ι_image_top).op,
              Category.assoc, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
              Subsingleton.elim (_ ≫ _) (𝟙 (op (π ⁻¹ᵁ W))), CategoryTheory.Functor.map_id,
              Category.comp_id]
          have hstep1 := ConcreteCategory.congr_hom h0 (W.topIso.inv r)
          have hstep2 := congrArg (X'.presheaf.map (eqToHom hUeq'.symm).op) hstep1
          exact hstep2.trans (ConcreteCategory.congr_hom hcomp1 r)
        exact hring }
  exact Module.Finite.equiv eSec

/-- **Coherence of direct image for a morphism factoring through `ℙ^{N+1}_R`**: if `π : X' ⟶ X`
is proper over `Spec R`, `X` is locally Noetherian and separated over `Spec R`, and `X'` admits a
closed immersion `ι' : X' ⟶ ℙ^{N+1}_R` over `Spec R`, then `π_* G` is coherent for every
coherent sheaf `G` on `X'`. -/
theorem isCoherent_pushforward_of_closedImmersion_projSpace
    {R : Type u} [CommRing R] {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of R))] [Scheme.Over X (Spec (.of R))]
    [IsSeparated (X ↘ Spec (.of R))] [IsLocallyNoetherian X]
    (π : X' ⟶ X) [Scheme.Hom.IsOver π (Spec (.of R))] [IsProper π] {N : ℕ}
    (ι' : X' ⟶ projSpace R N) [Scheme.Hom.IsOver ι' (Spec (.of R))] [IsClosedImmersion ι']
    (G : X'.Modules) [G.IsCoherent] :
    ((pushforward π).obj G).IsCoherent := by
  have hqc : ((pushforward π).obj G).IsQuasicoherent := inferInstance
  rw [isCoherent_iff_isQuasicoherent_and_forall_isAffineOpen]
  refine ⟨hqc, fun W hW ↦ ?_⟩
  have hNoeth : IsNoetherianRing Γ(X, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  let g : Spec (.of Γ(X, W)) ⟶ Spec (.of R) := hW.fromSpec ≫ (X ↘ Spec (.of R))
  let φ : CommRingCat.of R ⟶ CommRingCat.of Γ(X, W) := (Spec.fullyFaithful.preimage g).unop
  have hRS : Spec.map (CommRingCat.ofHom φ.hom) = hW.fromSpec ≫ (X ↘ Spec (.of R)) :=
    Spec.fullyFaithful.map_preimage g
  have hfin : Module.Finite Γ(X, W) Γ((pushforward π).obj G, W) :=
    @moduleFinite_pushforward_sections_aux R _ X' X _ _ _ _ π _ N ι' _ _ G _ W hW φ.hom.toAlgebra
      hRS
  exact Module.isCoherent_of_finite

private lemma exists_serre_vanishing_preimage_affineOpen_aux
    {R : Type u} [CommRing R] {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of R))] [Scheme.Over X (Spec (.of R))]
    [IsSeparated (X ↘ Spec (.of R))] [IsLocallyNoetherian X]
    (π : X' ⟶ X) [Scheme.Hom.IsOver π (Spec (.of R))] {N : ℕ}
    (ι' : X' ⟶ projSpace R N) [Scheme.Hom.IsOver ι' (Spec (.of R))] [IsClosedImmersion ι']
    (G : X'.Modules) [G.IsCoherent] (W : X.Opens) (hW : IsAffineOpen W) [Algebra R Γ(X, W)]
    (hRS : Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W))) =
      hW.fromSpec ≫ (X ↘ Spec (.of R))) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ k : ℕ,
      Subsingleton (cohomologyOn
        (G ⊗ (Scheme.Modules.pullback ι').obj (Proj.twistingSheaf (symGraded R N) (d : ℤ)))
        (k + 1) (π ⁻¹ᵁ W)) := by
  let S : Type u := Γ(X, W)
  have _ : IsNoetherianRing S := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  obtain ⟨jW, hjWClosed, _, hjW_pP⟩ :=
    exists_closedImmersion_preimage_projSpace_aux π ι' W hW hRS
  have _ : (G.restrict (π ⁻¹ᵁ W).ι).IsCoherent := inferInstance
  obtain ⟨d₀, hd₀⟩ :=
    serre_vanishing_of_closedImmersion_projSpace jW (G.restrict (π ⁻¹ᵁ W).ι)
  refine ⟨d₀, fun d hd k ↦ ?_⟩
  let OdR := Proj.twistingSheaf (symGraded R N) (d : ℤ)
  let OdS := Proj.twistingSheaf (symGraded S N) (d : ℤ)
  have hL_iso : ((Scheme.Modules.pullback ι').obj OdR).restrict (π ⁻¹ᵁ W).ι ≅
      (Scheme.Modules.pullback jW).obj OdS :=
    ((restrictFunctorIsoPullback (π ⁻¹ᵁ W).ι).app
        ((Scheme.Modules.pullback ι').obj OdR)) ≪≫
      ((pullbackComp (π ⁻¹ᵁ W).ι ι').app OdR) ≪≫
      eqToIso (by rw [← hjW_pP]) ≪≫
      ((pullbackComp jW (projSpaceBaseChangeMap R S N)).symm.app OdR) ≪≫
      ((Scheme.Modules.pullback jW).mapIso (pullbackTwistingSheafBaseChangeIso R S N (d : ℤ)))
  have hT_iso :
      (G ⊗ (Scheme.Modules.pullback ι').obj OdR).restrict (π ⁻¹ᵁ W).ι ≅
        G.restrict (π ⁻¹ᵁ W).ι ⊗ (Scheme.Modules.pullback jW).obj OdS :=
    ((restrictFunctorIsoPullback (π ⁻¹ᵁ W).ι).app
        (G ⊗ (Scheme.Modules.pullback ι').obj OdR)) ≪≫
      ((pullbackTensorRightIso (π ⁻¹ᵁ W).ι
        ((Scheme.Modules.pullback ι').obj OdR)).app G) ≪≫
      tensorIso
        ((restrictFunctorIsoPullback (π ⁻¹ᵁ W).ι).symm.app G)
        ((restrictFunctorIsoPullback (π ⁻¹ᵁ W).ι).symm.app
          ((Scheme.Modules.pullback ι').obj OdR) ≪≫ hL_iso)
  have hvanS : Subsingleton
      (Cohomology (G.restrict (π ⁻¹ᵁ W).ι ⊗
        (Scheme.Modules.pullback jW).obj OdS) (k + 1)) :=
    hd₀ d hd (k + 1) (Nat.succ_pos k)
  have hvanRes :
      Subsingleton (Cohomology ((G ⊗ (Scheme.Modules.pullback ι').obj OdR).restrict
        (π ⁻¹ᵁ W).ι) (k + 1)) :=
    (subsingleton_cohomology_iff_of_iso hT_iso (k + 1)).mpr hvanS
  exact subsingleton_cohomologyOn_of_subsingleton_restrict _ (π ⁻¹ᵁ W) (k + 1) hvanRes

/-- **Relative Serre vanishing on preimages of affine opens**: if `π : X' ⟶ X` is a
`Spec R`-morphism into a locally Noetherian scheme `X` separated over `Spec R`, and
`ι' : X' ⟶ ℙ^{N+1}_R` is a closed immersion over `Spec R`, then for every affine open `W` of `X`
and every coherent sheaf `G` on `X'`, there exists `d₀ : ℕ` such that
`H^{k+1}(π⁻¹ W, G ⊗ ι'^* 𝒪(d)) = 0` for all `d ≥ d₀` and all `k : ℕ`. -/
theorem exists_serre_vanishing_preimage_affineOpen
    {R : Type u} [CommRing R] {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of R))] [Scheme.Over X (Spec (.of R))]
    [IsSeparated (X ↘ Spec (.of R))] [IsLocallyNoetherian X]
    (π : X' ⟶ X) [Scheme.Hom.IsOver π (Spec (.of R))] {N : ℕ}
    (ι' : X' ⟶ projSpace R N) [Scheme.Hom.IsOver ι' (Spec (.of R))] [IsClosedImmersion ι']
    (G : X'.Modules) [G.IsCoherent] (W : X.Opens) (hW : IsAffineOpen W) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ k : ℕ,
      Subsingleton (cohomologyOn
        (G ⊗ (Scheme.Modules.pullback ι').obj (Proj.twistingSheaf (symGraded R N) (d : ℤ)))
        (k + 1) (π ⁻¹ᵁ W)) := by
  let g : Spec (.of Γ(X, W)) ⟶ Spec (.of R) := hW.fromSpec ≫ (X ↘ Spec (.of R))
  let φ : CommRingCat.of R ⟶ CommRingCat.of Γ(X, W) := (Spec.fullyFaithful.preimage g).unop
  have hRS : Spec.map (CommRingCat.ofHom φ.hom) = hW.fromSpec ≫ (X ↘ Spec (.of R)) :=
    Spec.fullyFaithful.map_preimage g
  exact @exists_serre_vanishing_preimage_affineOpen_aux R _ X' X _ _ _ _ π _ N ι' _ _ G _ W hW
    φ.hom.toAlgebra hRS

end RelativeProjectiveFinitenessAndVanishing

/-! ### Section 3 — Chow's Lemma for Integral Proper Schemes over a Noetherian Ring -/

section ChowsLemma

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma isProjectiveOver_proj_quotientGrading {R : Type u} [CommRing R] {d : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R)) :
    (Proj I.quotientGrading).IsProjectiveOver R := by
  let M : Type u := Fin (d + 1) → R
  let f : M →ₗ[R] I.quotientGrading 1 :=
    (Pi.basisFun R (Fin (d + 1))).constr R fun i ↦
      ⟨Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i), I.mk_X_mem_quotientGrading i⟩
  have hall : ∀ q : MvPolynomial (Fin (d + 1)) R,
      Ideal.Quotient.mk I.toIdeal q ∈
        Algebra.adjoin R (Set.range fun m ↦
          (f m : MvPolynomial (Fin (d + 1)) R ⧸ I.toIdeal)) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul]
      refine mul_mem hp (Algebra.subset_adjoin ⟨Pi.basisFun R (Fin (d + 1)) j, ?_⟩)
      exact congrArg Subtype.val (Module.Basis.constr_basis (Pi.basisFun R (Fin (d + 1))) R _ j)
  have hf : ∀ i, 0 < i →
      (I.quotientGrading i : Set (MvPolynomial (Fin (d + 1)) R ⧸ I.toIdeal)) ⊆
      Algebra.adjoin R (Set.range fun m ↦
        (f m : MvPolynomial (Fin (d + 1)) R ⧸ I.toIdeal)) := by
    intro _ _ x _
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hall q
  let g := SymmetricAlgebra.gradedLift R I.quotientGrading f
  have hg_irr : HomogeneousIdeal.irrelevant I.quotientGrading ≤
      (HomogeneousIdeal.irrelevant (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)).map g :=
    HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _ fun i hi ↦
      (hf i hi).trans (SymmetricAlgebra.adjoin_range_subset_range_gradedLift R _ f)
  have _ : IsClosedImmersion (Proj.map g hg_irr) :=
    Proj.isClosedImmersion_map_gradedLift I.quotientGrading hf
  have _ : (Proj.map g hg_irr).IsOver (Spec (.of R)) := ⟨by
    rw [HomogeneousIdeal.over_proj_quotientGrading, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
      ← Proj.toSpecCoeff_homogeneousSubmodule]
    exact Proj.map_toSpecCoeff _ g hg_irr
      (SymmetricAlgebra.gradedLift_gradedZeroRingHom_algebraMap R I.quotientGrading f)⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion R (Proj.map g hg_irr)

private lemma exists_projective_openImmersion_of_isAffine_aux
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    (U : X.Opens) (hU : IsAffineOpen U) [Algebra R Γ(X, U)] [Algebra.FiniteType R Γ(X, U)]
    (hRS : Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U))) =
      hU.fromSpec ≫ (X ↘ Spec (.of R))) :
    ∃ (P : Scheme.{u}) (_ : P.Over (Spec (.of R))) (j : (U : Scheme) ⟶ P),
      P.IsProjectiveOver R ∧ IsOpenImmersion j ∧
      j ≫ (P ↘ Spec (.of R)) = U.ι ≫ (X ↘ Spec (.of R)) := by
  obtain ⟨d, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R Γ(X, U))
  let e := Ideal.quotientKerAlgEquivOfSurjective hp
  let C := TauCeti.DenseCompactification.projectiveClosure (RingHom.ker p)
  let P : Scheme.{u} := Proj ((RingHom.ker p).homogenization 0).quotientGrading
  have hPproj : P.IsProjectiveOver R :=
    isProjectiveOver_proj_quotientGrading ((RingHom.ker p).homogenization 0)
  let jC : Spec (.of (MvPolynomial (Fin d) R ⧸ RingHom.ker p)) ⟶ P := C.obj.j
  have hjCOpen : IsOpenImmersion jC := inferInstanceAs (IsOpenImmersion C.obj.j)
  refine ⟨P, inferInstance,
    hU.isoSpec.hom ≫ Spec.map e.toRingEquiv.toCommRingCatIso.hom ≫ jC,
    hPproj, inferInstance, ?_⟩
  have hC : jC ≫ (P ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom
        (algebraMap R (MvPolynomial (Fin d) R ⧸ RingHom.ker p))) := C.obj.obj.ι_π
  rw [Category.assoc, Category.assoc, hC, ← Spec.map_comp]
  have he : CommRingCat.ofHom (algebraMap R _) ≫ e.toRingEquiv.toCommRingCatIso.hom =
      CommRingCat.ofHom (algebraMap R Γ(X, U)) := by
    ext1
    exact e.toAlgHom.comp_algebraMap
  rw [he, hRS, ← Category.assoc, hU.isoSpec_hom_fromSpec]

private lemma exists_projective_openImmersion_of_isAffine
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [LocallyOfFiniteType (X ↘ Spec (.of R))] (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ (P : Scheme.{u}) (_ : P.Over (Spec (.of R))) (j : (U : Scheme) ⟶ P),
      P.IsProjectiveOver R ∧ IsOpenImmersion j ∧
      j ≫ (P ↘ Spec (.of R)) = U.ι ≫ (X ↘ Spec (.of R)) := by
  let g : Spec (.of Γ(X, U)) ⟶ Spec (.of R) := hU.fromSpec ≫ (X ↘ Spec (.of R))
  have _ : LocallyOfFiniteType g := inferInstance
  let φ : CommRingCat.of R ⟶ CommRingCat.of Γ(X, U) := (Spec.fullyFaithful.preimage g).unop
  have hRS : Spec.map φ = g := Spec.fullyFaithful.map_preimage g
  have hft : φ.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hRS]
    exact inferInstance
  exact @exists_projective_openImmersion_of_isAffine_aux R _ X _ U hU φ.hom.toAlgebra hft hRS

/-- Iterated fiber product of a nonempty finite family of projective `R`-schemes over `Spec R`. -/
private structure ProjFinProduct (R : Type u) [CommRing R] {m : ℕ}
    (P : Fin (m + 1) → Scheme.{u}) [∀ i, (P i).Over (Spec (.of R))] where
  obj : Scheme.{u}
  over : obj.Over (Spec (.of R))
  proj : obj.IsProjectiveOver R
  pr : ∀ i : Fin (m + 1), obj ⟶ P i
  pr_over : ∀ i : Fin (m + 1), pr i ≫ (P i ↘ Spec (.of R)) = obj ↘ Spec (.of R)
  lift : ∀ {T : Scheme.{u}} (toR : T ⟶ Spec (.of R)) (f : ∀ i : Fin (m + 1), T ⟶ P i),
    (∀ i, f i ≫ (P i ↘ Spec (.of R)) = toR) →
    { g : T ⟶ obj // g ≫ (obj ↘ Spec (.of R)) = toR ∧ ∀ i, g ≫ pr i = f i }

private def mkProjFinProduct (R : Type u) [CommRing R] :
    ∀ {m : ℕ} (P : Fin (m + 1) → Scheme.{u}) [∀ i, (P i).Over (Spec (.of R))]
      [∀ i, (P i).IsProjectiveOver R],
      ProjFinProduct R P
  | 0, P, _, _ =>
    { obj := P 0
      over := inferInstance
      proj := inferInstance
      pr := fun i ↦ eqToHom (by rw [Fin.eq_zero i])
      pr_over := fun i ↦ by
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        exact Category.id_comp _
      lift := fun toR f hf ↦ ⟨f 0, hf 0, fun i ↦ by
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        exact Category.comp_id _⟩ }
  | m + 1, P, _, _ =>
    let tail := mkProjFinProduct R (fun k : Fin (m + 1) ↦ P k.succ)
    let _ : tail.obj.Over (Spec (.of R)) := tail.over
    let _ : tail.obj.IsProjectiveOver R := tail.proj
    let Q := Limits.pullback (P 0 ↘ Spec (.of R)) (tail.obj ↘ Spec (.of R))
    let _ : Q.Over (Spec (.of R)) := inferInstance
    let _ : Q.IsProjectiveOver R := Scheme.instIsProjectiveOverPullback R
    { obj := Q
      over := inferInstance
      proj := inferInstance
      pr := Fin.cases (pullback.fst _ _) (fun k ↦ pullback.snd _ _ ≫ tail.pr k)
      pr_over := Fin.cases pullback.condition (fun k ↦ by
        simp only [Fin.cases_succ, Category.assoc, tail.pr_over]
        rfl)
      lift := fun toR f hf ↦
        let lt := tail.lift toR (fun k ↦ f k.succ) (fun k ↦ hf k.succ)
        let g : _ ⟶ Q := pullback.lift (f 0) lt.1 (by rw [hf 0, lt.2.1])
        ⟨g, by
          change g ≫ pullback.snd _ _ ≫ (tail.obj ↘ Spec (.of R)) = toR
          rw [← Category.assoc, pullback.lift_snd, lt.2.1],
          Fin.cases (by simp [g]) (fun k ↦ by
            simp only [Fin.cases_succ, ← Category.assoc, g, pullback.lift_snd, lt.2.2])⟩ }

private lemma exists_finite_nonempty_affineCover {X : Scheme.{u}} [CompactSpace X] [Nonempty X] :
    ∃ (m : ℕ) (U : Fin (m + 1) → X.Opens),
      (∀ i, IsAffineOpen (U i)) ∧ (∀ i, (U i : Set X).Nonempty) ∧ (⨆ i, U i) = ⊤ := by
  have hcov : (⋃ U : X.affineOpens, (U.1 : Set X)) = Set.univ := by
    rw [← Opens.coe_iSup, iSup_affineOpens_eq_top, Opens.coe_top]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens ↦ (U.1 : Set X))
    (fun U ↦ U.1.isOpen) (hcov ▸ Set.Subset.rfl)
  classical
  let t' := t.filter fun U : X.affineOpens ↦ (U.1 : Set X).Nonempty
  have ht'_cov : Set.univ ⊆ ⋃ U ∈ t', (U.1 : Set X) := by
    intro x hx
    obtain ⟨U, hUt, hxU⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact Set.mem_iUnion₂.mpr ⟨U, Finset.mem_filter.mpr ⟨hUt, ⟨x, hxU⟩⟩, hxU⟩
  have ht'_ne : t'.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨U, hUt', _⟩ := Set.mem_iUnion₂.mp (ht'_cov (Set.mem_univ x))
    exact ⟨U, hUt'⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr ht'_ne)
  let e : Fin (m + 1) ≃ { U // U ∈ t' } := (t'.equivFin.trans (finCongr hm)).symm
  refine ⟨m, fun i ↦ (e i).1.1, fun i ↦ (e i).1.2,
    fun i ↦ (Finset.mem_filter.mp (e i).2).2, ?_⟩
  apply top_unique
  intro x _
  obtain ⟨U, hUt', hxU⟩ := Set.mem_iUnion₂.mp (ht'_cov (Set.mem_univ x))
  exact Opens.mem_iSup.mpr ⟨e.symm ⟨U, hUt'⟩, by simpa using hxU⟩

/-- **Chow's lemma for integral proper schemes over a Noetherian ring**: for any integral proper
scheme `X` over `Spec R` (`R` Noetherian), there exist `N : ℕ`, a projective `R`-scheme `X'`, a
proper morphism `π : X' ⟶ X` over `Spec R`, a closed immersion `ι' : X' ⟶ ℙ^{N+1}_R` over
`Spec R`, and a nonempty open `U₀ ⊆ X` over which `π ∣_ U₀` is an isomorphism. -/
theorem exists_chow_cover_of_isIntegral_isProper
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))] [IsIntegral X] :
    ∃ (N : ℕ) (X' : Scheme.{u}) (_ : X'.Over (Spec (.of R)))
      (π : X' ⟶ X) (ι' : X' ⟶ projSpace R N) (U₀ : X.Opens),
      π.IsOver (Spec (.of R)) ∧ IsProper π ∧
      ι'.IsOver (Spec (.of R)) ∧ IsClosedImmersion ι' ∧
      X'.IsProjectiveOver R ∧ (U₀ : Set X).Nonempty ∧ IsIso (π ∣_ U₀) := by
  have _ : IsLocallyNoetherian (Spec (.of R)) :=
    isLocallyNoetherian_Spec.mpr ‹IsNoetherianRing R›
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have _ : IsNoetherian X := ⟨⟩
  have _ : NoetherianSpace X := inferInstance
  obtain ⟨m, U, hU, hUne, hUcov⟩ := exists_finite_nonempty_affineCover (X := X)
  let U₀ : X.Opens := Finset.univ.inf U
  have hU₀_ne : (U₀ : Set X).Nonempty := by
    have hinf : ∀ s : Finset (Fin (m + 1)), ((s.inf U : X.Opens) : Set X).Nonempty := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp
      | insert a s _ ih =>
        rw [Finset.inf_insert, Opens.coe_inf]
        exact nonempty_preirreducible_inter (U a).isOpen (s.inf U).isOpen (hUne a) ih
    exact hinf Finset.univ
  have hU₀_le (i : Fin (m + 1)) : U₀ ≤ U i := Finset.inf_le (Finset.mem_univ i)
  have hPex (i : Fin (m + 1)) := exists_projective_openImmersion_of_isAffine (R := R) (U i) (hU i)
  choose P Pover j Pproj hjOpen hjOver using hPex
  let _ (i : Fin (m + 1)) : (P i).Over (Spec (.of R)) := Pover i
  let _ (i : Fin (m + 1)) : (P i).IsProjectiveOver R := Pproj i
  let _ (i : Fin (m + 1)) : IsOpenImmersion (j i) := hjOpen i
  let prod := mkProjFinProduct R P
  let Pall : Scheme.{u} := prod.obj
  let _ : Pall.Over (Spec (.of R)) := prod.over
  let _ : Pall.IsProjectiveOver R := prod.proj
  have _ : IsProper (Pall ↘ Spec (.of R)) := inferInstance
  let pr : ∀ i : Fin (m + 1), Pall ⟶ P i := prod.pr
  let glift := prod.lift (U₀.ι ≫ (X ↘ Spec (.of R)))
    (fun i ↦ X.homOfLE (hU₀_le i) ≫ j i)
    (fun i ↦ by rw [Category.assoc, hjOver i, ← Category.assoc, Scheme.homOfLE_ι])
  let gall : (U₀ : Scheme) ⟶ Pall := glift.1
  let XP := Limits.pullback (X ↘ Spec (.of R)) (Pall ↘ Spec (.of R))
  let p₁ : XP ⟶ X := pullback.fst _ _
  let p₂ : XP ⟶ Pall := pullback.snd _ _
  let h : (U₀ : Scheme) ⟶ XP := pullback.lift U₀.ι gall glift.2.1.symm
  have h_p₁ : h ≫ p₁ = U₀.ι := pullback.lift_fst _ _ _
  have h_p₂ : h ≫ p₂ = gall := pullback.lift_snd _ _ _
  have _ : IsProper p₁ := inferInstance
  have _ : IsProper p₂ := inferInstance
  have h_imm : IsImmersion h := by
    have hrange : Set.range h ⊆ Set.range (p₁ ⁻¹ᵁ U₀).ι := by
      rintro _ ⟨x, rfl⟩
      refine ⟨⟨h x, ?_⟩, rfl⟩
      change p₁ (h x) ∈ U₀
      rw [← Scheme.Hom.comp_apply, h_p₁]
      exact x.2
    let h0 : (U₀ : Scheme) ⟶ (p₁ ⁻¹ᵁ U₀ : Scheme) :=
      IsOpenImmersion.lift (p₁ ⁻¹ᵁ U₀).ι h hrange
    have hh0_fac : h0 ≫ (p₁ ⁻¹ᵁ U₀).ι = h := IsOpenImmersion.lift_fac _ _ hrange
    have hh0_sec : h0 ≫ (p₁ ∣_ U₀) = 𝟙 (U₀ : Scheme) := by
      rw [← cancel_mono U₀.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
        hh0_fac, h_p₁, Category.id_comp]
    have _ : IsSeparated (p₁ ∣_ U₀) := inferInstance
    have hcomp_closed : IsClosedImmersion (h0 ≫ (p₁ ∣_ U₀)) := by
      rw [hh0_sec]
      infer_instance
    have _ : IsClosedImmersion h0 := IsClosedImmersion.of_comp h0 (p₁ ∣_ U₀)
    rw [← hh0_fac]
    exact inferInstance
  have _ : NoetherianSpace (U₀ : Scheme) :=
    (U₀.ι.isOpenEmbedding.isInducing).noetherianSpace
  have _ : QuasiCompact h := inferInstance
  let X' : Scheme.{u} := h.image
  let ιImg : X' ⟶ XP := h.imageι
  let π : X' ⟶ X := ιImg ≫ p₁
  let q : X' ⟶ Pall := ιImg ≫ p₂
  let _ : X'.Over (Spec (.of R)) := ⟨π ≫ (X ↘ Spec (.of R))⟩
  have hπOver : π.IsOver (Spec (.of R)) := ⟨rfl⟩
  have hqOver : q.IsOver (Spec (.of R)) := ⟨by
    change ιImg ≫ p₂ ≫ (Pall ↘ Spec (.of R)) = ιImg ≫ p₁ ≫ (X ↘ Spec (.of R))
    rw [← pullback.condition]⟩
  have _ : IsProper π := inferInstance
  have _ : IsProper q := inferInstance
  have _ : IsReduced (U₀ : Scheme) := inferInstance
  have _ : IsReduced X' := inferInstance
  have htoImg_π : h.toImage ≫ π = U₀.ι := by
    rw [← Category.assoc, h.toImage_imageι, h_p₁]
  have htoImg_q : h.toImage ≫ q = gall := by
    rw [← Category.assoc, h.toImage_imageι, h_p₂]
  -- Property A: `π ∣_ U₀` is an isomorphism.
  have hu₀_range : Set.range h.toImage ⊆ Set.range (π ⁻¹ᵁ U₀).ι := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨h.toImage x, ?_⟩, rfl⟩
    change π (h.toImage x) ∈ U₀
    rw [← Scheme.Hom.comp_apply, htoImg_π]
    exact x.2
  let u₀ : (U₀ : Scheme) ⟶ (π ⁻¹ᵁ U₀ : Scheme) :=
    IsOpenImmersion.lift (π ⁻¹ᵁ U₀).ι h.toImage hu₀_range
  have hu₀_fac : u₀ ≫ (π ⁻¹ᵁ U₀).ι = h.toImage :=
    IsOpenImmersion.lift_fac _ _ hu₀_range
  have hu₀_sec : u₀ ≫ (π ∣_ U₀) = 𝟙 (U₀ : Scheme) := by
    rw [← cancel_mono U₀.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
      hu₀_fac, htoImg_π, Category.id_comp]
  have hIsoU₀ : IsIso (π ∣_ U₀) := by
    have _ : IsDominant (u₀ ≫ (π ⁻¹ᵁ U₀).ι) := by rw [hu₀_fac]; infer_instance
    have _ : IsDominant u₀ := IsDominant.of_comp_of_isOpenImmersion u₀ (π ⁻¹ᵁ U₀).ι
    have _ : IsSeparated (π ∣_ U₀) := inferInstance
    have hcomp_closed : IsClosedImmersion (u₀ ≫ (π ∣_ U₀)) := by
      rw [hu₀_sec]
      infer_instance
    have _ : IsClosedImmersion u₀ := IsClosedImmersion.of_comp u₀ (π ∣_ U₀)
    have _ : Surjective u₀ :=
      surjective_of_isDominant_of_isClosed_range u₀ u₀.isClosedEmbedding.isClosed_range
    have _ : IsReduced (π ⁻¹ᵁ U₀ : Scheme) := inferInstance
    have _ : IsIso u₀ := isIso_of_isClosedImmersion_of_surjective u₀
    have heq : π ∣_ U₀ = inv u₀ := by
      rw [← cancel_epi u₀, hu₀_sec, IsIso.hom_inv_id]
    rw [heq]
    infer_instance
  -- Property B: `q : X' ⟶ Pall` is a closed immersion.
  let V (i : Fin (m + 1)) : Pall.Opens := pr i ⁻¹ᵁ (j i).opensRange
  have hB1 (i : Fin (m + 1)) : π ⁻¹ᵁ U i ≤ q ⁻¹ᵁ V i := by
    let Wi := π ⁻¹ᵁ U i
    let ti : (U₀ : Scheme) ⟶ (Wi : Scheme) :=
      u₀ ≫ X'.homOfLE (π.preimage_mono (hU₀_le i))
    have hti_fac : ti ≫ Wi.ι = h.toImage := by
      rw [Category.assoc, Scheme.homOfLE_ι, hu₀_fac]
    have _ : IsDominant (ti ≫ Wi.ι) := by rw [hti_fac]; infer_instance
    have _ : IsDominant ti := IsDominant.of_comp_of_isOpenImmersion ti Wi.ι
    have _ : IsReduced (Wi : Scheme) := inferInstance
    have hti_π : ti ≫ (π ∣_ U i) = X.homOfLE (hU₀_le i) := by
      rw [← cancel_mono (U i).ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
        hti_fac, htoImg_π, Scheme.homOfLE_ι]
    have heq_Pi : (π ∣_ U i) ≫ j i = Wi.ι ≫ q ≫ pr i := by
      refine ext_of_isDominant_of_isSeparated (P i ↘ Spec (.of R)) ?_ ti ?_
      · rw [Category.assoc, hjOver i, morphismRestrict_ι_assoc]
        simp only [Wi, pr, Category.assoc, prod.pr_over i, hπOver.comp_over]
        change (π ⁻¹ᵁ U i).ι ≫ (X' ↘ Spec (.of R)) =
          (π ⁻¹ᵁ U i).ι ≫ q ≫ (Pall ↘ Spec (.of R))
        rw [hqOver.comp_over]
      · rw [← Category.assoc, hti_π, ← Category.assoc, ← Category.assoc, hti_fac]
        change X.homOfLE (hU₀_le i) ≫ j i = (h.toImage ≫ q) ≫ pr i
        rw [htoImg_q, glift.2.2 i]
    intro x' hx'
    change pr i (q x') ∈ (j i).opensRange
    have hx_eq : (Wi.ι ≫ q ≫ pr i) ⟨x', hx'⟩ = ((π ∣_ U i) ≫ j i) ⟨x', hx'⟩ := by
      rw [heq_Pi]
    change pr i (q x') = j i ((π ∣_ U i) ⟨x', hx'⟩) at hx_eq
    rw [hx_eq]
    exact ⟨(π ∣_ U i) ⟨x', hx'⟩, rfl⟩
  have hB2 (i : Fin (m + 1)) : IsClosedImmersion (q ∣_ V i) := by
    let ri : (V i : Scheme) ⟶ X :=
      (pr i ∣_ (j i).opensRange) ≫ (j i).isoOpensRange.inv ≫ (U i).ι
    have hri_over : ri ≫ (X ↘ Spec (.of R)) = (V i).ι ≫ (Pall ↘ Spec (.of R)) := by
      rw [Category.assoc, Category.assoc, ← hjOver i, ← Category.assoc (j i).isoOpensRange.inv,
        Scheme.Hom.isoOpensRange_inv_comp, morphismRestrict_ι_assoc, prod.pr_over i]
    let si : (U₀ : Scheme) ⟶ (q ⁻¹ᵁ V i : Scheme) :=
      u₀ ≫ X'.homOfLE ((π.preimage_mono (hU₀_le i)).trans (hB1 i))
    have hsi_fac : si ≫ (q ⁻¹ᵁ V i).ι = h.toImage := by
      rw [Category.assoc, Scheme.homOfLE_ι, hu₀_fac]
    have _ : IsDominant (si ≫ (q ⁻¹ᵁ V i).ι) := by rw [hsi_fac]; infer_instance
    have _ : IsDominant si := IsDominant.of_comp_of_isOpenImmersion si (q ⁻¹ᵁ V i).ι
    have _ : IsReduced (q ⁻¹ᵁ V i : Scheme) := inferInstance
    have hsi_eq : si ≫ (q ∣_ V i) ≫ ri = U₀.ι := by
      have h1 : si ≫ (q ∣_ V i) ≫ (pr i ∣_ (j i).opensRange) =
          X.homOfLE (hU₀_le i) ≫ (j i).isoOpensRange.hom := by
        rw [← cancel_mono (j i).opensRange.ι, Category.assoc si, Category.assoc (q ∣_ V i),
          morphismRestrict_ι, morphismRestrict_ι_assoc, ← Category.assoc si, hsi_fac,
          ← Category.assoc, htoImg_q, glift.2.2 i, Category.assoc,
          Scheme.Hom.isoOpensRange_hom_ι]
      change si ≫ (q ∣_ V i) ≫ (pr i ∣_ (j i).opensRange) ≫
        (j i).isoOpensRange.inv ≫ (U i).ι = U₀.ι
      rw [← Category.assoc (q ∣_ V i), ← Category.assoc si, h1,
        Category.assoc, Iso.hom_inv_id_assoc, Scheme.homOfLE_ι]
    have heq_X : (q ⁻¹ᵁ V i).ι ≫ π = (q ∣_ V i) ≫ ri := by
      refine ext_of_isDominant_of_isSeparated (X ↘ Spec (.of R)) ?_ si ?_
      · rw [Category.assoc (q ∣_ V i), hri_over, morphismRestrict_ι_assoc, hqOver.comp_over,
          ← hπOver.comp_over, Category.assoc]
      · rw [← Category.assoc, hsi_fac, htoImg_π, hsi_eq]
    let Γi : (V i : Scheme) ⟶ XP := pullback.lift ri (V i).ι hri_over
    have hΓi_range : Set.range Γi ⊆ Set.range (p₂ ⁻¹ᵁ V i).ι := by
      rintro _ ⟨v, rfl⟩
      refine ⟨⟨Γi v, ?_⟩, rfl⟩
      change p₂ (Γi v) ∈ V i
      rw [← Scheme.Hom.comp_apply, pullback.lift_snd]
      exact v.2
    let Γi' : (V i : Scheme) ⟶ (p₂ ⁻¹ᵁ V i : Scheme) :=
      IsOpenImmersion.lift (p₂ ⁻¹ᵁ V i).ι Γi hΓi_range
    have hΓi'_fac : Γi' ≫ (p₂ ⁻¹ᵁ V i).ι = Γi :=
      IsOpenImmersion.lift_fac _ _ hΓi_range
    have hΓi'_sec : Γi' ≫ (p₂ ∣_ V i) = 𝟙 (V i : Scheme) := by
      rw [← cancel_mono (V i).ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
        hΓi'_fac, pullback.lift_snd, Category.id_comp]
    have _ : IsSeparated (p₂ ∣_ V i) := inferInstance
    have hΓi'_comp_closed : IsClosedImmersion (Γi' ≫ (p₂ ∣_ V i)) := by
      rw [hΓi'_sec]
      infer_instance
    have _ : IsClosedImmersion Γi' := IsClosedImmersion.of_comp Γi' (p₂ ∣_ V i)
    have hqV : q ⁻¹ᵁ V i = ιImg ⁻¹ᵁ (p₂ ⁻¹ᵁ V i) :=
      Scheme.Hom.comp_preimage ιImg p₂ (V i)
    have hfac : (q ∣_ V i) ≫ Γi' =
        (X'.isoOfEq hqV).hom ≫ (ιImg ∣_ (p₂ ⁻¹ᵁ V i)) := by
      rw [← cancel_mono (p₂ ⁻¹ᵁ V i).ι, Category.assoc, hΓi'_fac, Category.assoc,
        morphismRestrict_ι, ← Category.assoc, Scheme.isoOfEq_hom_ι]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc]
        exact heq_X.symm
      · rw [Category.assoc, pullback.lift_snd, morphismRestrict_ι, Category.assoc]
    have _ : IsClosedImmersion (ιImg ∣_ (p₂ ⁻¹ᵁ V i)) :=
      MorphismProperty.of_isPullback (isPullback_morphismRestrict ιImg (p₂ ⁻¹ᵁ V i)).flip
        inferInstance
    have hcomp_closed : IsClosedImmersion ((q ∣_ V i) ≫ Γi') := by
      rw [hfac]
      exact inferInstance
    exact IsClosedImmersion.of_comp (q ∣_ V i) Γi'
  have hqClosed : IsClosedImmersion q := by
    let Wcompl : Pall.Opens := ⟨(Set.range q)ᶜ, q.isClosedMap.isClosed_range.isOpen_compl⟩
    have hEmpty : IsEmpty (q ⁻¹ᵁ Wcompl : Scheme) :=
      ⟨fun x ↦ x.2 ⟨x.1, rfl⟩⟩
    let cov : Option (Fin (m + 1)) → Pall.Opens := Option.elim' Wcompl V
    have hcov : (⨆ o : Option (Fin (m + 1)), cov o) = ⊤ := by
      apply top_unique
      intro y _
      by_cases hy : y ∈ Set.range q
      · obtain ⟨x', rfl⟩ := hy
        obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hUcov.symm ▸ Opens.mem_top (π x'))
        exact Opens.mem_iSup.mpr ⟨some i, hB1 i hi⟩
      · exact Opens.mem_iSup.mpr ⟨none, hy⟩
    refine IsZariskiLocalAtTarget.of_iSup_eq_top cov hcov fun o ↦ ?_
    cases o with
    | none =>
      have _ : IsEmpty (q ⁻¹ᵁ cov none : Scheme) := hEmpty
      exact inferInstance
    | some i =>
      exact hB2 i
  have _ : X'.IsProjectiveOver R := Scheme.IsProjectiveOver.of_isClosedImmersion R q
  obtain ⟨N, ι', hι'Closed, hι'Over⟩ :=
    exists_closedImmersion_projSpace_of_isProjectiveOver (R := R) (X := X')
  exact ⟨N, X', inferInstance, π, ι', U₀, hπOver, inferInstance, ⟨hι'Over⟩, hι'Closed,
    inferInstance, hU₀_ne, hIsoU₀⟩

end ChowsLemma

end

end AlgebraicGeometry.ProperFiniteness
