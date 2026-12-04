/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.AlgebraicGeometry.RelativeProj.Proper
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pushforward
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.TensorProduct
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.SymmetricEuler

/-!
# Projective Bundle Pushforward and Euler Characteristic

For a finite locally free sheaf `E` on a separated quasi-compact scheme `X` over a field `k` with
rank at least `2` everywhere, this file constructs its projective bundle
`p : ℙ(E) := Proj_X(Sym E) ⟶ X` together with its twisting sheaves `𝒪(n)` (`projBundleO E n`),
and proves:

1. **Acyclic Leray pushforward** (`cohomologyPushforwardBaseLinearEquivOfAcyclic`): if `U` is a
   finite affine open cover of a separated scheme `Y` and `H^{q+1}(f⁻¹(⋂_{i∈s} Uᵢ), M) = 0` for
   all nonempty `s` and `q`, then `Hⁿ(Y, f_* M) ≃ₗ[R] Hⁿ(X, M)`.
2. **Direct image isomorphism** (`projBundlePushforwardTwistingIso`): for `E` of rank `≥ 2` and
   `m : ℕ`, `Symᵐ E ≅ p_* 𝒪(m)`.
3. **Cohomology and Euler characteristic pushforward** (`projBundleCohomologyLinearEquiv`,
   `hasFiniteCohom_projBundle_tensorPow_iff`, `eulerChar_projBundle_tensorPow_eq`): for any finite
   locally free sheaf `G` on `X` and `m : ℕ`,
   `Hᵠ(X, G ⊗ Symᵐ E) ≃ₗ[k] Hᵠ(ℙ(E), p^* G ⊗ 𝒪(1)^{⊗m})`,
   so `χ(ℙ(E), p^* G ⊗ 𝒪(1)^{⊗m}) = χ(X, G ⊗ Symᵐ E)`.

## Main declarations

In `AlgebraicGeometry.BrillNoetherModuli.ProjBundlePush`:

* `hasFiniteCohomBelow_iff_of_linearEquiv`, `hasFiniteCohom_iff_of_linearEquiv`,
  `eulerCharBelow_eq_of_linearEquiv`, `eulerChar_eq_of_linearEquiv`: transfer of finite cohomology
  and Euler characteristics across degreewise `k`-linear equivalences.
* `cohomologyPushforwardIsoOfAcyclic`, `cohomologyPushforwardBaseLinearEquivOfAcyclic`: Leray
  cohomology comparison for morphisms with an acyclic finite affine cover.
* `projBundleAlg`, `projBundle`, `projBundleToBase`, `projBundleO`, `projBundleOTensorIso`,
  `projBundleOZeroIso`, `tensorPowProjBundleOIso`, `isGeneratedInDegreeOne_projBundleAlg`,
  `isProper_projBundleToBase`: the projective bundle `p : ℙ(E) := Proj_X(Sym E) ⟶ X`, its
  twisting sheaves `𝒪_{ℙ(E)}(n)`, tensor-power identifications, and properness.
* `projBundleSectionsGradedHom`, `projBundleSectionsGradedHomInv`, `projBundleChartIso`,
  `sectionsBasisOfGeneratingSections`: affine chart identifications and local section bases.
* `projBundlePushforwardTwistingIso`, `projBundleCohomologyLinearEquiv`,
  `hasFiniteCohom_projBundle_iff`, `eulerChar_projBundle_eq`,
  `hasFiniteCohom_projBundle_tensorPow_iff`, `eulerChar_projBundle_tensorPow_eq`: direct image
  isomorphism `Symᵐ E ≅ p_* 𝒪(m)` and cohomology/Euler characteristic pushforward for `ℙ(E)`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite DirectSum
open AlgebraicGeometry Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.BrillNoetherModuli.KoszulComplex
open AlgebraicGeometry.BrillNoetherModuli.SymmetricFiltration
open AlgebraicGeometry.BrillNoetherModuli.SymmetricEuler

namespace AlgebraicGeometry.BrillNoetherModuli.ProjBundlePush

universe u

section EulerTransfer

variable (k : Type u) [Field k]
  {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]

private lemma hasFiniteCohomBelow_of_linearEquiv {N : ℕ} {M : X.Modules} {M' : Y.Modules}
    (e : ∀ i : ℕ, Cohomology M i ≃ₗ[k] Cohomology M' i)
    (h : HasFiniteCohomBelow k X N M) : HasFiniteCohomBelow k Y N M' :=
  ⟨fun i hi ↦ have : Module.Finite k (Cohomology M i) := h.1 i hi; Module.Finite.equiv (e i),
    fun i hi ↦ have : Subsingleton (Cohomology M i) := h.2 i hi
      (e i).symm.toEquiv.subsingleton⟩

/-- Finite cohomology below degree `N` transfers across degreewise `k`-linear equivalences. -/
lemma hasFiniteCohomBelow_iff_of_linearEquiv {N : ℕ} {M : X.Modules} {M' : Y.Modules}
    (e : ∀ i : ℕ, Cohomology M i ≃ₗ[k] Cohomology M' i) :
    HasFiniteCohomBelow k X N M ↔ HasFiniteCohomBelow k Y N M' :=
  ⟨hasFiniteCohomBelow_of_linearEquiv k e,
    hasFiniteCohomBelow_of_linearEquiv k fun i ↦ (e i).symm⟩

/-- Finite cohomology transfers across degreewise `k`-linear equivalences. -/
theorem hasFiniteCohom_iff_of_linearEquiv {M : X.Modules} {M' : Y.Modules}
    (e : ∀ i : ℕ, Cohomology M i ≃ₗ[k] Cohomology M' i) :
    HasFiniteCohom k X M ↔ HasFiniteCohom k Y M' :=
  exists_congr fun _ ↦ hasFiniteCohomBelow_iff_of_linearEquiv k e

/-- Truncated Euler characteristics agree under degreewise `k`-linear equivalences. -/
lemma eulerCharBelow_eq_of_linearEquiv {M : X.Modules} {M' : Y.Modules}
    (e : ∀ i : ℕ, Cohomology M i ≃ₗ[k] Cohomology M' i) (N : ℕ) :
    eulerCharBelow k X M N = eulerCharBelow k Y M' N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [eulerCharBelow_succ, eulerCharBelow_succ, ih, (e N).finrank_eq]

/-- Euler characteristics agree under degreewise `k`-linear equivalences. -/
theorem eulerChar_eq_of_linearEquiv {M : X.Modules} {M' : Y.Modules}
    (e : ∀ i : ℕ, Cohomology M i ≃ₗ[k] Cohomology M' i) :
    eulerChar k X M = eulerChar k Y M' := by
  classical
  by_cases hM : HasFiniteCohom k X M
  · obtain ⟨N, hN⟩ := hM
    have hN' : HasFiniteCohomBelow k Y N M' :=
      (hasFiniteCohomBelow_iff_of_linearEquiv k e).mp hN
    rw [eulerChar_eq_eulerCharBelow k hN, eulerChar_eq_eulerCharBelow k hN',
      eulerCharBelow_eq_of_linearEquiv k e N]
  · have hM' : ¬ HasFiniteCohom k Y M' :=
      fun h ↦ hM ((hasFiniteCohom_iff_of_linearEquiv k e).mpr h)
    change (if h : HasFiniteCohom k X M then eulerCharBelow k X M h.choose else 0) =
      (if h : HasFiniteCohom k Y M' then eulerCharBelow k Y M' h.choose else 0)
    rw [dite_eq_right fun h ↦ absurd h hM, dite_eq_right fun h ↦ absurd h hM']

end EulerTransfer

section AcyclicLeray

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u} (U : ι → Y.Opens)

private def cechPushIso (M : X.Modules) :
    (cechComplexFunctor U).obj
        ((SheafOfModules.toSheaf Y.ringCatSheaf).obj ((pushforward f).obj M)).obj ≅
      (cechComplexFunctor fun i ↦ f ⁻¹ᵁ U i).obj
        ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).obj :=
  (TauCeti.CategoryTheory.cechComplexCompIso (TopologicalSpace.Opens.map f.base) U
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).obj
    fun _ _ ↦ inferInstance).symm

private lemma cechPushIso_naturality {M N : X.Modules} (α : M ⟶ N) :
    (cechComplexFunctor U).map
          ((SheafOfModules.toSheaf Y.ringCatSheaf).map ((pushforward f).map α)).hom ≫
        (cechPushIso f U N).hom =
      (cechPushIso f U M).hom ≫ (cechComplexFunctor fun i ↦ f ⁻¹ᵁ U i).map
        ((SheafOfModules.toSheaf X.ringCatSheaf).map α).hom :=
  (Iso.eq_inv_comp _).2 <| (Category.assoc _ _ _).symm.trans <| (Iso.comp_inv_eq _).2 <|
    (TauCeti.CategoryTheory.cechComplexFunctor_map_comp_cechComplexCompIso_hom
      (TopologicalSpace.Opens.map f.base) U _ (fun _ _ ↦ inferInstance)
      ((SheafOfModules.toSheaf X.ringCatSheaf).map α).hom).symm

/-- **Leray cohomology comparison for an acyclic finite affine cover**: if `U` is a finite affine
open cover of `Y` (with affine diagonal), `f_* M` is quasicoherent, and `M` has vanishing higher
cohomology on every nonempty finite intersection `⋂_{i∈s} f⁻¹(Uᵢ)`, then
`Hⁿ(Y, f_* M) ≅ Hⁿ(X, M)`. -/
def cohomologyPushforwardIsoOfAcyclic
    [IsAffineHom (pullback.diagonal (terminal.from Y))] [Finite ι]
    (hU : ∀ i, IsAffineOpen (U i)) (hcover : ⨆ i, U i = ⊤)
    (M : X.Modules) [((pushforward f).obj M).IsQuasicoherent]
    (hacyc : ∀ s : Finset ι, s.Nonempty → ∀ k : ℕ,
      Subsingleton (cohomologyOn M (k + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i)))
    (n : ℕ) :
    AddCommGrpCat.of (Cohomology ((pushforward f).obj M) n) ≅
      AddCommGrpCat.of (Cohomology M n) :=
  (homologyCechComplexIsoCohomology U
      (fun s hs ↦ IsAffineOpen.finset_inf s hs fun i _ ↦ hU i)
      hcover ((pushforward f).obj M) n).symm ≪≫
    HomologicalComplex.homologyMapIso (cechPushIso f U M) n ≪≫
    TauCeti.Topology.homologyCechComplexIsoH (fun i ↦ f ⁻¹ᵁ U i)
      (f.iSup_preimage_eq_top hcover) _ hacyc n

private lemma cohomologyPushforwardIsoOfAcyclic_endo_naturality
    [IsAffineHom (pullback.diagonal (terminal.from Y))] [Finite ι]
    (hU : ∀ i, IsAffineOpen (U i)) (hcover : ⨆ i, U i = ⊤)
    (M : X.Modules) [((pushforward f).obj M).IsQuasicoherent]
    (hacyc : ∀ s : Finset ι, s.Nonempty → ∀ k : ℕ,
      Subsingleton (cohomologyOn M (k + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i)))
    (α : M ⟶ M) (n : ℕ) :
    (cohomologyFunctor Y n).map ((pushforward f).map α) ≫
        (cohomologyPushforwardIsoOfAcyclic f U hU hcover M hacyc n).hom =
      (cohomologyPushforwardIsoOfAcyclic f U hU hcover M hacyc n).hom ≫
        (cohomologyFunctor X n).map α := by
  have hY := homologyMap_comp_homologyCechComplexIsoCohomology_hom U
    (fun s hs ↦ IsAffineOpen.finset_inf s hs fun i _ ↦ hU i) hcover ((pushforward f).map α) n
  have hC := congrArg (HomologicalComplex.homologyMap · n) (cechPushIso_naturality f U α)
  have hX := TauCeti.Topology.homologyMap_comp_homologyCechComplexIsoH_hom
    (fun i ↦ f ⁻¹ᵁ U i) (f.iSup_preimage_eq_top hcover) hacyc hacyc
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

private lemma cohomologyPushforwardIsoOfAcyclic_hom_smul
    [IsAffineHom (pullback.diagonal (terminal.from Y))] [Finite ι]
    (hU : ∀ i, IsAffineOpen (U i)) (hcover : ⨆ i, U i = ⊤)
    (M : X.Modules) [((pushforward f).obj M).IsQuasicoherent]
    (hacyc : ∀ s : Finset ι, s.Nonempty → ∀ k : ℕ,
      Subsingleton (cohomologyOn M (k + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i)))
    (n : ℕ) (r : Γ(Y, ⊤)) (x : Cohomology ((pushforward f).obj M) n) :
    (cohomologyPushforwardIsoOfAcyclic f U hU hcover M hacyc n).hom (r • x) =
      f.appTop r • (cohomologyPushforwardIsoOfAcyclic f U hU hcover M hacyc n).hom x := by
  have h := ConcreteCategory.congr_hom
    (cohomologyPushforwardIsoOfAcyclic_endo_naturality f U hU hcover M hacyc
      (M.globalSectionsSmul (f.appTop r)) n) x
  rw [pushforward_map_globalSectionsSmul] at h
  erw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply] at h
  rw [cohomology_smul, cohomology_smul]
  exact h

private def linearEquivOfAddCommGrpIso {R A B : Type u} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (e : AddCommGrpCat.of A ≅ AddCommGrpCat.of B)
    (hsmul : ∀ (r : R) (x : A), e.hom.hom (r • x) = r • e.hom.hom x) :
    A ≃ₗ[R] B where
  toFun := e.hom.hom
  map_add' := e.hom.hom.map_add'
  map_smul' r x := hsmul r x
  invFun := e.inv.hom
  left_inv x := ConcreteCategory.congr_hom e.hom_inv_id x
  right_inv x := ConcreteCategory.congr_hom e.inv_hom_id x

private lemma cohomologyPushforwardIsoOfAcyclic_base_smul
    (R : Type u) [CommRing R] [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))]
    [f.IsOver (Spec (.of R))]
    [IsAffineHom (pullback.diagonal (terminal.from Y))] [Finite ι]
    (hU : ∀ i, IsAffineOpen (U i)) (hcover : ⨆ i, U i = ⊤)
    (M : X.Modules) [((pushforward f).obj M).IsQuasicoherent]
    (hacyc : ∀ s : Finset ι, s.Nonempty → ∀ k : ℕ,
      Subsingleton (cohomologyOn M (k + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i)))
    (n : ℕ) (r : R) (x : Cohomology ((pushforward f).obj M) n) :
    (cohomologyPushforwardIsoOfAcyclic f U hU hcover M hacyc n).hom.hom (r • x) =
      r • (cohomologyPushforwardIsoOfAcyclic f U hU hcover M hacyc n).hom.hom x := by
  have hr : f.appTop (baseRingToGlobalSections R Y r) = baseRingToGlobalSections R X r := by
    rw [baseRingToGlobalSections_apply, baseRingToGlobalSections_apply,
      ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, HomIsOver.comp_over]
  simp only [base_smul_cohomology]
  change (cohomologyPushforwardIsoOfAcyclic f U hU hcover M hacyc n).hom _ =
    _ • (cohomologyPushforwardIsoOfAcyclic f U hU hcover M hacyc n).hom x
  rw [cohomologyPushforwardIsoOfAcyclic_hom_smul, hr]

/-- **`R`-linear Leray cohomology comparison for an acyclic finite affine cover**: for a morphism
`f : X ⟶ Y` over `Spec R` with affine diagonal on `Y`, a finite affine open cover `U` of `Y`,
and a module `M` on `X` with `f_* M` quasicoherent and vanishing higher cohomology on every
nonempty finite intersection `⋂_{i∈s} f⁻¹(Uᵢ)`, we have `Hⁿ(Y, f_* M) ≃ₗ[R] Hⁿ(X, M)`. -/
def cohomologyPushforwardBaseLinearEquivOfAcyclic
    (R : Type u) [CommRing R] [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))]
    [f.IsOver (Spec (.of R))]
    [IsAffineHom (pullback.diagonal (terminal.from Y))] [Finite ι]
    (hU : ∀ i, IsAffineOpen (U i)) (hcover : ⨆ i, U i = ⊤)
    (M : X.Modules) [((pushforward f).obj M).IsQuasicoherent]
    (hacyc : ∀ s : Finset ι, s.Nonempty → ∀ k : ℕ,
      Subsingleton (cohomologyOn M (k + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i)))
    (n : ℕ) :
    Cohomology ((pushforward f).obj M) n ≃ₗ[R] Cohomology M n :=
  linearEquivOfAddCommGrpIso (cohomologyPushforwardIsoOfAcyclic f U hU hcover M hacyc n)
    (cohomologyPushforwardIsoOfAcyclic_base_smul f U R hU hcover M hacyc n)

end AcyclicLeray

section ProjBundleDefs

variable {X : Scheme.{u}}

/-- The graded symmetric algebra `Sym E` of a finite locally free sheaf `E`, as a commutative
monoid in `ℕ`-graded `𝒪_X`-modules. -/
@[expose]
def projBundleAlg (E : FiniteLocallyFreeSheaf X) : CommMon (GradedObject ℕ X.Modules) :=
  ((gradedSymmetricAlgebra X).obj ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E)).obj

/-- Each graded piece `(Sym E)ₙ` of `projBundleAlg E` is quasicoherent. -/
instance instIsQuasicoherentProjBundleAlg (E : FiniteLocallyFreeSheaf X) (n : ℕ) :
    ((projBundleAlg E).X n).IsQuasicoherent :=
  (isGradedQuasicoherentAlgebra_iff _).mp
    ((gradedSymmetricAlgebra X).obj ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E)).property n

/-- The projective bundle `ℙ(E) := Proj_X(Sym E)` associated to a finite locally free sheaf `E`. -/
@[expose]
def projBundle (E : FiniteLocallyFreeSheaf X) : Scheme.{u} :=
  (projBundleAlg E).relativeProj

/-- The structure morphism `p : ℙ(E) ⟶ X` of the projective bundle of `E`. -/
@[expose]
def projBundleToBase (E : FiniteLocallyFreeSheaf X) : projBundle E ⟶ X :=
  (projBundleAlg E).relativeProjToBase

/-- Over a base scheme `S`, `ℙ(E)` is an `S`-scheme via `p ≫ X ↘ S`. -/
instance instOverProjBundle {S : Scheme.{u}} [X.Over S] (E : FiniteLocallyFreeSheaf X) :
    (projBundle E).Over S :=
  ⟨projBundleToBase E ≫ X ↘ S⟩

/-- The structure morphism `p : ℙ(E) ⟶ X` is a morphism over `S`. -/
instance instIsOverProjBundleToBase {S : Scheme.{u}} [X.Over S] (E : FiniteLocallyFreeSheaf X) :
    (projBundleToBase E).IsOver S :=
  ⟨rfl⟩

/-- `Sym E` is generated in degree `1` over every affine open of `X`. -/
theorem isGeneratedInDegreeOne_projBundleAlg (E : FiniteLocallyFreeSheaf X) :
    (projBundleAlg E).IsGeneratedInDegreeOne := by
  refine CommMon.isGeneratedInDegreeOne_of_adjoin_eq_top fun U hU ↦ ?_
  let F := (FiniteLocallyFreeSheaf.toQuasicoherent X).obj E
  let e := gradedSymmetricAlgebraSectionsEquiv F hU
  refine top_unique fun y _ ↦ ?_
  have hmem : ∀ z, z ∈ Algebra.adjoin Γ(X, U)
      (Set.range (SymmetricAlgebra.ι Γ(X, U) ((sectionsFunctor U).obj F.obj))) →
      e z ∈ Algebra.adjoin Γ(X, U)
        ((((gradedSymmetricAlgebra X).obj F).obj.gradedSectionsGrading U 1 : Set _)) := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem w hw =>
      rcases hw with ⟨m, rfl⟩
      refine Algebra.subset_adjoin ?_
      change e (SymmetricAlgebra.ι Γ(X, U) ((sectionsFunctor U).obj F.obj) m) ∈
        ((gradedSymmetricAlgebra X).obj F).obj.gradedSectionsGrading U 1
      rw [gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff F hU 1]
      exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule _ _ m
    | algebraMap r =>
      rw [AlgEquiv.commutes]
      exact Subalgebra.algebraMap_mem _ r
    | add a b _ _ ha hb =>
      rw [map_add]
      exact add_mem ha hb
    | mul a b _ _ ha hb =>
      rw [map_mul]
      exact mul_mem ha hb
  have hx : e.symm y ∈ Algebra.adjoin Γ(X, U)
      (Set.range (SymmetricAlgebra.ι Γ(X, U) ((sectionsFunctor U).obj F.obj))) := by
    rw [SymmetricAlgebra.adjoin_range_ι]
    exact Algebra.mem_top
  exact (e.apply_symm_apply y) ▸ hmem (e.symm y) hx

/-- Over any affine open `U` of `X`, the sections `Γ(E, U)` form a finite `Γ(X, U)`-module. -/
lemma moduleFinite_sections_of_isAffineOpen (E : FiniteLocallyFreeSheaf X) {U : X.Opens}
    (hU : IsAffineOpen U) : Module.Finite Γ(X, U) Γ(E.obj, U) := by
  let E' : FiniteLocallyFreeSheaf (Spec (.of Γ(X, U))) :=
    (FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj E
  have hfin : Module.Finite Γ(X, U) (moduleSpecΓFunctor.obj E'.obj) :=
    (FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ E').1
  let e1 : E.obj.restrict hU.fromSpec ≅ E'.obj :=
    (restrictFunctorIsoPullback hU.fromSpec).app E.obj ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec E).symm
  let e2 : Γ(E.obj, U) ≃ₗ[Γ(X, U)] moduleSpecΓFunctor.obj E'.obj :=
    (E.obj.fromSpecSectionsEquiv hU).trans (moduleSpecΓFunctor.mapIso e1).toLinearEquiv
  exact Module.Finite.equiv e2.symm

/-- The structure morphism `p : ℙ(E) ⟶ X` is proper. -/
instance isProper_projBundleToBase (E : FiniteLocallyFreeSheaf X) :
    IsProper (projBundleToBase E) := by
  refine CommMon.isProper_relativeProjToBase (fun U hU ↦ ?_) (fun U hU ↦ ?_)
  · let F := (FiniteLocallyFreeSheaf.toQuasicoherent X).obj E
    have : Module.Finite Γ(X, U) ((sectionsFunctor U).obj F.obj) :=
      moduleFinite_sections_of_isAffineOpen E hU
    have : Algebra.FiniteType Γ(X, U)
        (SymmetricAlgebra Γ(X, U) ((sectionsFunctor U).obj F.obj)) :=
      TauCeti.SymmetricAlgebra.instFiniteType Γ(X, U) _
    exact Algebra.FiniteType.equiv this (gradedSymmetricAlgebraSectionsEquiv F hU)
  · let F := (FiniteLocallyFreeSheaf.toQuasicoherent X).obj E
    let e0 : (projBundleAlg E).X 0 ≅ 𝟙_ X.Modules :=
      eqToIso (gradedSymmetricAlgebra_obj_obj_X F 0) ≪≫
        (SheafOfModules.symmetricPowerZeroIso X.sheaf).app E.obj
    let eSec : Γ((projBundleAlg E).X 0, U) ≃ₗ[Γ(X, U)] Γ(X, U) :=
      ((sectionsFunctor U).mapIso e0).toLinearEquiv
    exact Module.Finite.equiv eSec.symm

/-- If `X` is separated, then `ℙ(E)` is separated. -/
instance instIsSeparatedProjBundle [X.IsSeparated] (E : FiniteLocallyFreeSheaf X) :
    (projBundle E).IsSeparated :=
  Scheme.IsSeparated.of_isSeparated (projBundleToBase E)

/-- If `X` is quasi-compact, then `ℙ(E)` is quasi-compact. -/
instance instCompactSpaceProjBundle [CompactSpace X] (E : FiniteLocallyFreeSheaf X) :
    CompactSpace (projBundle E) :=
  QuasiCompact.compactSpace_of_compactSpace (projBundleToBase E)

/-- The twisting invertible sheaf `𝒪_{ℙ(E)}(n)` on `ℙ(E)`. -/
@[expose]
def projBundleO (E : FiniteLocallyFreeSheaf X) (n : ℤ) : InvertibleSheaf (projBundle E) :=
  ⟨(projBundleAlg E).relativeProjTwistingSheaf n,
    (projBundleAlg E).isInvertible_relativeProjTwistingSheaf
      (isGeneratedInDegreeOne_projBundleAlg E) n⟩

/-- The underlying `𝒪_{ℙ(E)}`-module of `projBundleO E n` is the relative `Proj` twisting sheaf
`(projBundleAlg E).relativeProjTwistingSheaf n`. -/
@[simp]
lemma projBundleO_obj (E : FiniteLocallyFreeSheaf X) (n : ℤ) :
    (projBundleO E n).obj = (projBundleAlg E).relativeProjTwistingSheaf n :=
  rfl

/-- Every twisting sheaf `𝒪_{ℙ(E)}(n)` on `ℙ(E)` is quasicoherent. -/
instance instIsQuasicoherentProjBundleO (E : FiniteLocallyFreeSheaf X) (n : ℤ) :
    (projBundleO E n).obj.IsQuasicoherent :=
  CommMon.isQuasicoherent_relativeProjTwistingSheaf (projBundleAlg E) n

/-- Multiplication of twisting sheaves on `ℙ(E)`: `𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(m + n)`. -/
def projBundleOTensorIso (E : FiniteLocallyFreeSheaf X) (m n : ℤ) :
    (projBundleO E m).obj ⊗ (projBundleO E n).obj ≅ (projBundleO E (m + n)).obj :=
  (InvertibleSheaf.tensorProductObjIso (projBundleO E m) (projBundleO E n)).symm ≪≫
    eqToIso (InvertibleSheaf.tensorProduct_obj (projBundleO E m) (projBundleO E n)) ≪≫
    (projBundleAlg E).relativeProjTwistingSheafTensorProductIso m n fun U hU ↦
      Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top _
        (CommMon.isGeneratedInDegreeOne_iff.mp (isGeneratedInDegreeOne_projBundleAlg E) U hU)

/-- `𝒪_{ℙ(E)}(0) ≅ 𝒪_{ℙ(E)}`. -/
def projBundleOZeroIso (E : FiniteLocallyFreeSheaf X) :
    (projBundleO E 0).obj ≅ 𝟙_ (projBundle E).Modules := by
  have h0 : TauCeti.AlgebraicGeometry.LineBundleClass.mk (projBundleO E 0) = 1 := by
    have h := (projBundleAlg E).lineBundleClass_relativeProjTwistingSheaf_eq_zpow
      (isGeneratedInDegreeOne_projBundleAlg E) 0
    rwa [zpow_zero] at h
  exact Classical.choice (TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_one_iff.mp h0)

/-- For every `m : ℕ`, `𝒪(1)^{⊗m} ≅ 𝒪(m)` on `ℙ(E)`. -/
def tensorPowProjBundleOIso (E : FiniteLocallyFreeSheaf X) :
    ∀ m : ℕ, tensorPow (projBundleO E 1).obj m ≅ (projBundleO E (m : ℤ)).obj
  | 0 => eqToIso (tensorPow_zero _) ≪≫ (projBundleOZeroIso E).symm
  | m + 1 =>
    eqToIso (tensorPow_succ _ m) ≪≫
      (tensorPowProjBundleOIso E m ⊗ᵢ Iso.refl (projBundleO E 1).obj) ≪≫
      projBundleOTensorIso E (m : ℤ) 1 ≪≫
      eqToIso (by push_cast; rfl)

end ProjBundleDefs

section ChartEquivalences

variable {X : Scheme.{u}}

/-- The graded ring isomorphism `Sym(Γ(E, U)) →+*ᵍ ⨁ n, Γ(Symⁿ E, U)` on an affine open `U`. -/
def projBundleSectionsGradedHom (E : FiniteLocallyFreeSheaf X) {U : X.Opens}
    (hU : IsAffineOpen U) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, U)
        ((sectionsFunctor U).obj E.obj) →+*ᵍ
      (projBundleAlg E).gradedSectionsGrading U where
  __ := (gradedSymmetricAlgebraSectionsEquiv
    ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E) hU).toRingHom
  map_mem hx := (gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff
    ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E) hU _ _).mpr hx

/-- The inverse graded ring isomorphism `⨁ n, Γ(Symⁿ E, U) →+*ᵍ Sym(Γ(E, U))`. -/
def projBundleSectionsGradedHomInv (E : FiniteLocallyFreeSheaf X) {U : X.Opens}
    (hU : IsAffineOpen U) :
    (projBundleAlg E).gradedSectionsGrading U →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, U)
        ((sectionsFunctor U).obj E.obj) where
  __ := (gradedSymmetricAlgebraSectionsEquiv
    ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E) hU).symm.toRingHom
  map_mem {i x} hx := by
    let F := (FiniteLocallyFreeSheaf.toQuasicoherent X).obj E
    let e := gradedSymmetricAlgebraSectionsEquiv F hU
    refine (gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff F hU i (e.symm x)).mp ?_
    exact (e.apply_symm_apply x).symm ▸ hx

/-- `projBundleSectionsGradedHomInv E hU` is a right inverse to
`projBundleSectionsGradedHom E hU`. -/
lemma projBundleSectionsGradedHom_rightInverse (E : FiniteLocallyFreeSheaf X) {U : X.Opens}
    (hU : IsAffineOpen U) :
    Function.RightInverse (projBundleSectionsGradedHomInv E hU)
      (projBundleSectionsGradedHom E hU) :=
  (gradedSymmetricAlgebraSectionsEquiv
    ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E) hU).apply_symm_apply

/-- `projBundleSectionsGradedHomInv E hU` is a left inverse to
`projBundleSectionsGradedHom E hU`. -/
lemma projBundleSectionsGradedHom_leftInverse (E : FiniteLocallyFreeSheaf X) {U : X.Opens}
    (hU : IsAffineOpen U) :
    Function.LeftInverse (projBundleSectionsGradedHomInv E hU)
      (projBundleSectionsGradedHom E hU) :=
  (gradedSymmetricAlgebraSectionsEquiv
    ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E) hU).symm_apply_apply

/-- The scheme isomorphism between the chart `Proj (⨁ n, Γ(Symⁿ E, U))` over an affine open `U`
and `Proj (Sym Γ(E, U))`. -/
def projBundleChartIso (E : FiniteLocallyFreeSheaf X) {U : X.Opens} (hU : IsAffineOpen U) :
    Proj ((projBundleAlg E).gradedSectionsGrading U) ≅
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, U)
        ((sectionsFunctor U).obj E.obj)) :=
  Proj.mapIso (projBundleSectionsGradedHom E hU) (projBundleSectionsGradedHomInv E hU)
    (projBundleSectionsGradedHom_rightInverse E hU)
    (projBundleSectionsGradedHom_leftInverse E hU)

/-- From finite generating sections `σ` of an `𝒪_X`-module `M` over an open `U` with `IsIso σ.π`,
extract a `Γ(X, U)`-basis of `Γ(M, U)` indexed by `σ.I`. -/
def sectionsBasisOfGeneratingSections {M : X.Modules} {U : X.Opens}
    (σ : (M.over U).GeneratingSections) [IsIso σ.π] [Finite σ.I] :
    Module.Basis σ.I Γ(X, U) ((sectionsFunctor U).obj M) := by
  classical
  have : Fintype σ.I := Fintype.ofFinite σ.I
  let R := X.sheaf.over U
  let W : (Over U)ᵒᵖ := op (Over.mk (𝟙 U))
  let e : _root_.SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf R) σ.I ≅ M.over U :=
    (asIso σ.π :)
  let iso :
      ModuleCat.of ((TauCeti.SheafOfModules.ringCatSheaf R).obj.obj W)
        (σ.I → (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj W) ≅
      (_root_.SheafOfModules.evaluation (TauCeti.SheafOfModules.ringCatSheaf R) W).obj
        (M.over U) :=
    (TauCeti.SheafOfModules.evaluationFreeIso (R := R) σ.I W).symm ≪≫
      (_root_.SheafOfModules.evaluation (TauCeti.SheafOfModules.ringCatSheaf R) W).mapIso e
  let l : (σ.I → Γ(X, U)) ≃ₗ[Γ(X, U)] ((sectionsFunctor U).obj M) :=
    { toFun := fun v ↦ iso.hom.hom v
      invFun := fun x ↦ iso.inv.hom x
      left_inv := fun v ↦ ConcreteCategory.congr_hom iso.hom_inv_id v
      right_inv := fun x ↦ ConcreteCategory.congr_hom iso.inv_hom_id x
      map_add' := fun v w ↦ iso.hom.hom.map_add' v w
      map_smul' := fun r v ↦ iso.hom.hom.map_smul' r v }
  exact (Pi.basisFun Γ(X, U) σ.I).map l

end ChartEquivalences

section DirectImage

variable {X : Scheme.{u}}

private lemma twistingSheafMap_top_leftInverse
    {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜)
    (hfg : Function.RightInverse g f) (hgf : Function.LeftInverse g f) (n : ℤ) :
    Function.LeftInverse
      ((Proj.twistingSheafMap f
        (HomogeneousIdeal.irrelevant_le_map_of_surjective f hfg.surjective) n).app ⊤)
      ((Proj.twistingSheafMap g
        (HomogeneousIdeal.irrelevant_le_map_of_surjective g hgf.surjective) n).app ⊤) := by
  intro s
  have hf := HomogeneousIdeal.irrelevant_le_map_of_surjective f hfg.surjective
  have hg := HomogeneousIdeal.irrelevant_le_map_of_surjective g hgf.surjective
  have hid := HomogeneousIdeal.irrelevant_le_map_of_surjective (GradedRingHom.id ℬ)
    Function.surjective_id
  have hcomp_fg : f.comp g = (GradedRingHom.id ℬ).comp (GradedRingHom.id ℬ) :=
    GradedRingHom.ext hfg
  have hidB : (⊤ : (Proj ℬ).Opens) = Proj.map (GradedRingHom.id ℬ) hid ⁻¹ᵁ ⊤ := rfl
  have h := Proj.res_twistingSheafMap_app_res_of_comp_eq g hg f hf
    (GradedRingHom.id ℬ) hid (GradedRingHom.id ℬ) hid hcomp_fg n
    (𝟙 ⊤) (𝟙 ⊤) (eqToHom hidB) (eqToHom hidB) s
  refine h.trans ?_
  rw [Proj.twistingSheafMap_app_apply_of_eq_id _ _ rfl n ⊤ s,
    Proj.twistingSheafMap_app_apply_of_eq_id _ _ rfl n ⊤ s]

private lemma bijective_twistingSheafMap_top_of_inverse
    {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜)
    (hfg : Function.RightInverse g f) (hgf : Function.LeftInverse g f) (n : ℤ) :
    Function.Bijective ((Proj.twistingSheafMap g
      (HomogeneousIdeal.irrelevant_le_map_of_surjective g hgf.surjective) n).app ⊤) :=
  ⟨(twistingSheafMap_top_leftInverse f g hfg hgf n).injective,
    (twistingSheafMap_top_leftInverse g f hgf hfg n).surjective⟩

private lemma bijective_relativeProjToTwistingSheaf_app_of_basis
    (E : FiniteLocallyFreeSheaf X) {U : X.Opens} (hU : IsAffineOpen U)
    {κ : Type*} [Nontrivial κ]
    (b : Module.Basis κ Γ(X, U) ((sectionsFunctor U).obj E.obj)) (m : ℕ) :
    Function.Bijective (((projBundleAlg E).relativeProjToTwistingSheaf
      (j := m) (n := (m : ℤ)) rfl).app U) := by
  let A := projBundleAlg E
  let Ua : X.AffineZariskiSite := ⟨U, hU⟩
  let fGr := projBundleSectionsGradedHom E hU
  let gGr := projBundleSectionsGradedHomInv E hU
  have hfg := projBundleSectionsGradedHom_rightInverse E hU
  have hgf := projBundleSectionsGradedHom_leftInverse E hU
  have hg := HomogeneousIdeal.irrelevant_le_map_of_surjective gGr hgf.surjective
  have hpre : colimit.ι A.relativeProjGluingData.functor Ua ⁻¹ᵁ
      (A.relativeProjToBase ⁻¹ᵁ U) = ⊤ := by
    change A.relativeProjCover.f Ua ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ Ua.toOpens) = ⊤
    rw [A.relativeProjToBase_preimage Ua]
    ext z
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨z, rfl⟩⟩
  let πU := ((A.relativeProjTwistingSheafGlueData (m : ℤ)).π Ua).app (A.relativeProjToBase ⁻¹ᵁ U)
  have hπU : Function.Bijective πU :=
    (A.relativeProjTwistingSheafGlueData (m : ℤ)).bijective_π_app
      (A.bijective_relativeProjTwistingSheafGlueData_map_app (m : ℤ))
      (A.relativeProjToBase_preimage Ua).le
  let resTop := (Proj.twistingSheaf (A.gradedSectionsGrading U) (m : ℤ)).presheaf.map
    (eqToHom hpre.symm).op
  have hresTop : Function.Bijective resTop :=
    (ConcreteCategory.isIso_iff_bijective _).mp
      (((Proj.twistingSheaf (A.gradedSectionsGrading U) (m : ℤ)).presheaf.mapIso
        (eqToIso hpre.symm).op).isIso_hom)
  let tMap := (Proj.twistingSheafMap gGr hg (m : ℤ)).app ⊤
  have htMap : Function.Bijective tMap :=
    bijective_twistingSheafMap_top_of_inverse fGr gGr hfg hgf (m : ℤ)
  let gradeMap : Γ(A.X m, U) →
      TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, U) ((sectionsFunctor U).obj E.obj) m :=
    fun a ↦ ⟨gGr (DirectSum.of _ m a),
      Graded.map_mem gGr (A.of_mem_gradedSectionsGrading m a)⟩
  have hgradeMap : Function.Bijective gradeMap := by
    let invMap : TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, U)
        ((sectionsFunctor U).obj E.obj) m → Γ(A.X m, U) := fun x ↦ (fGr x.1) m
    refine ⟨Function.LeftInverse.injective (g := invMap) fun a ↦ ?_,
      Function.RightInverse.surjective (g := invMap) fun x ↦ ?_⟩
    · dsimp only [invMap, gradeMap]
      rw [hfg (DirectSum.of (fun n ↦ Γ(A.X n, U)) m a), DirectSum.of_eq_same]
    · apply Subtype.ext
      dsimp only [gradeMap, invMap]
      have hmem : fGr x.1 ∈ A.gradedSectionsGrading U m := Graded.map_mem fGr x.2
      obtain ⟨a, ha⟩ := DirectSum.mem_summand.mp hmem
      have hcoord : (fGr x.1) m = a := by
        rw [← ha, DirectSum.of_eq_same]
      rw [hcoord, ha, hgf x.1]
  have hToTw := TauCeti.SymmetricAlgebra.bijective_toTwistingSheaf_top m b
  have hcompEq : (tMap ∘ resTop ∘ πU) ∘
      ((A.relativeProjToTwistingSheaf (j := m) (n := (m : ℤ)) rfl).app U) =
      Proj.toTwistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, U) ((sectionsFunctor U).obj E.obj))
        (rfl : (m : ℤ) = m) ⊤ ∘ gradeMap := by
    funext a
    refine (congrArg (tMap ∘ resTop)
      (CommMon.π_app_relativeProjToTwistingSheaf_app A (rfl : (m : ℤ) = m) Ua a)).trans ?_
    refine (congrArg tMap (Proj.res_toTwistingSheaf (rfl : (m : ℤ) = m)
      (eqToHom hpre.symm) _)).trans ?_
    exact Proj.twistingSheafMap_app_toTwistingSheaf gGr hg ⊤ (rfl : (m : ℤ) = m)
      ⟨DirectSum.of _ m a, A.of_mem_gradedSectionsGrading m a⟩
  have hcompBij : Function.Bijective ((tMap ∘ resTop ∘ πU) ∘
      ((A.relativeProjToTwistingSheaf (j := m) (n := (m : ℤ)) rfl).app U)) := by
    rw [hcompEq]
    exact hToTw.comp hgradeMap
  exact (Function.Bijective.of_comp_iff' (htMap.comp (hresTop.comp hπU)) _).mp hcompBij

private def restrictGeneratingSections {M : X.Modules} {U W : X.Opens}
    (hle : W ≤ U) (σ : (M.over U).GeneratingSections) : (M.over W).GeneratingSections :=
  σ.restrict (homOfLE hle)

private lemma restrictGeneratingSections_props {M : X.Modules} {U W : X.Opens}
    (hle : W ≤ U) (σ : (M.over U).GeneratingSections) [IsIso σ.π] [Finite σ.I] :
    IsIso (restrictGeneratingSections hle σ).π ∧ Finite (restrictGeneratingSections hle σ).I ∧
      (restrictGeneratingSections hle σ).I = σ.I := by
  have : σ.IsFiniteType := ⟨inferInstance⟩
  exact ⟨SheafOfModules.GeneratingSections.isIso_restrict_π σ (homOfLE hle),
    (SheafOfModules.GeneratingSections.isFiniteType_restrict σ (homOfLE hle)).finite,
    SheafOfModules.GeneratingSections.restrict_I σ (homOfLE hle)⟩

private lemma isIso_relativeProjToTwistingSheaf (E : FiniteLocallyFreeSheaf X)
    (hE : ∀ x : X, 2 ≤ E.rank x) (m : ℕ) :
    IsIso ((projBundleAlg E).relativeProjToTwistingSheaf (j := m) (n := (m : ℤ)) rfl :
      (projBundleAlg E).X m ⟶
        (pushforward (projBundleToBase E)).obj (projBundleO E (m : ℤ)).obj) := by
  let φ : (projBundleAlg E).X m ⟶
      (pushforward (projBundleToBase E)).obj (projBundleO E (m : ℤ)).obj :=
    (projBundleAlg E).relativeProjToTwistingSheaf (j := m) (n := (m : ℤ)) rfl
  have hqc2 :
      ((pushforward (projBundleToBase E)).obj (projBundleO E (m : ℤ)).obj).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward (projBundleO E (m : ℤ)).obj (projBundleToBase E)
  have hcover : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧
      Function.Bijective (φ.app U) := by
    intro x
    obtain ⟨V, hxV, σ, hσ, hI⟩ := E.exists_generatingSections x
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
    let σU := restrictGeneratingSections hUV σ
    obtain ⟨hσU, hIU, hIeq⟩ := restrictGeneratingSections_props hUV σ
    have hcard : 2 ≤ Nat.card σU.I := by
      have hr := E.rank_apply_eq_natCard hxV σ
      have h2 := hE x
      rw [hIeq, ← hr]
      exact h2
    have hnt : Nontrivial σU.I := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    exact ⟨U, hxU, hU, bijective_relativeProjToTwistingSheaf_app_of_basis E hU
      (sectionsBasisOfGeneratingSections σU) m⟩
  choose U hxU hU hbij using hcover
  have hsup : ⨆ x : X, U x = ⊤ :=
    top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxU x⟩
  exact φ.isIso_of_bijective_app hU hsup hbij

/-- **Direct image of twisting sheaves on a projective bundle**: if `E` has rank `≥ 2` everywhere,
then `Symᵐ E ≅ p_* 𝒪_{ℙ(E)}(m)` for every `m : ℕ`. -/
def projBundlePushforwardTwistingIso (E : FiniteLocallyFreeSheaf X)
    (hE : ∀ x : X, 2 ≤ E.rank x) (m : ℕ) :
    (symPow X m).obj E.obj ≅
      (pushforward (projBundleToBase E)).obj (projBundleO E (m : ℤ)).obj :=
  (symPowIso m E.obj) ≪≫
    eqToIso (gradedSymmetricAlgebra_obj_obj_X
      ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E) m).symm ≪≫
    @asIso _ _ _ _ _ (isIso_relativeProjToTwistingSheaf E hE m)

end DirectImage

section Acyclicity

variable {X : Scheme.{u}}

private def biproductTensorRightIso {Y : Scheme.{u}} {I : Type u} [Finite I]
    (F : I → Y.Modules) (M : Y.Modules) [HasBiproduct F] [HasBiproduct fun i ↦ F i ⊗ M] :
    (⨁ F) ⊗ M ≅ ⨁ fun i ↦ F i ⊗ M where
  hom := biproduct.lift fun i ↦ biproduct.π F i ▷ M
  inv := biproduct.desc fun i ↦ biproduct.ι F i ▷ M
  hom_inv_id := by
    have : Fintype I := Fintype.ofFinite I
    have : MonoidalPreadditive Y.Modules := TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
    rw [biproduct.lift_desc]
    calc ∑ i, (biproduct.π F i ▷ M) ≫ (biproduct.ι F i ▷ M)
        = ∑ i, (biproduct.π F i ≫ biproduct.ι F i) ▷ M := by
            refine Finset.sum_congr rfl fun i _ ↦ (MonoidalCategory.comp_whiskerRight _ _ M).symm
      _ = (∑ i, biproduct.π F i ≫ biproduct.ι F i) ▷ M := by
            rw [CategoryTheory.sum_whiskerRight]
      _ = (𝟙 (⨁ F)) ▷ M := by rw [biproduct.total]
      _ = 𝟙 ((⨁ F) ⊗ M) := MonoidalCategory.id_whiskerRight _ _
  inv_hom_id := by
    classical
    have : MonoidalPreadditive Y.Modules := TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
    refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ ?_
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp,
      biproduct.ι_π, ← MonoidalCategory.comp_whiskerRight]
    split_ifs with h
    · subst h
      simp [MonoidalCategory.id_whiskerRight]
    · simp [MonoidalPreadditive.zero_whiskerRight]

private lemma subsingleton_cohomology_biproduct {Y : Scheme.{u}} {I : Type u} [Finite I]
    (F : I → Y.Modules) [HasBiproduct F] (q : ℕ)
    (hF : ∀ i, Subsingleton (Cohomology (F i) q)) :
    Subsingleton (Cohomology (⨁ F) q) := by
  have : Fintype I := Fintype.ofFinite I
  have hzero (i : I) : IsZero ((cohomologyFunctor Y q).obj (F i)) :=
    @AddCommGrpCat.isZero_of_subsingleton _ (hF i)
  refine AddCommGrpCat.subsingleton_of_isZero
    (G := (cohomologyFunctor Y q).obj (⨁ F)) ?_
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← biproduct.total,
    Functor.map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [CategoryTheory.Functor.map_comp,
    (hzero i).eq_of_tgt ((cohomologyFunctor Y q).map (biproduct.π F i)) 0, zero_comp]

private lemma subsingleton_cohomology_of_iso {Y : Scheme.{u}} {M N : Y.Modules}
    (e : M ≅ N) (q : ℕ) (hN : Subsingleton (Cohomology N q)) :
    Subsingleton (Cohomology M q) := by
  have hzero : IsZero ((cohomologyFunctor Y q).obj N) :=
    @AddCommGrpCat.isZero_of_subsingleton _ hN
  exact AddCommGrpCat.subsingleton_of_isZero
    (hzero.of_iso ((cohomologyFunctor Y q).mapIso e))

private lemma subsingleton_cohomology_restrict_of_isIso {Y Z : Scheme.{u}} (e : Y ≅ Z)
    (M : Z.Modules) (q : ℕ) (hM : Subsingleton (Cohomology M q)) :
    Subsingleton (Cohomology (M.restrict e.hom) q) := by
  have hop : e.hom.opensRange = ⊤ := by
    ext z
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.inv z, by
      rw [← Scheme.Hom.comp_apply, e.inv_hom_id]
      rfl⟩⟩
  let iso1 : AddCommGrpCat.of (Cohomology (M.restrict e.hom) q) ≅
      AddCommGrpCat.of (Cohomology M q) :=
    (cohomologyOnOpensRangeIso e.hom M q).symm ≪≫
      eqToIso (congrArg (cohomologyOn M q) hop) ≪≫
      cohomologyOnTopIso M q
  have hzero : IsZero (AddCommGrpCat.of (Cohomology M q)) :=
    @AddCommGrpCat.isZero_of_subsingleton _ hM
  exact AddCommGrpCat.subsingleton_of_isZero (hzero.of_iso iso1)

private lemma subsingleton_cohomologyOn_projBundle_preimage
    (E G : FiniteLocallyFreeSheaf X) (m q : ℕ) {W : X.Opens} (hW : IsAffineOpen W)
    (σE : (E.obj.over W).GeneratingSections) [IsIso σE.π] [Finite σE.I] (hcard : 1 ≤ Nat.card σE.I)
    (σG : (G.obj.over W).GeneratingSections) [IsIso σG.π] [Finite σG.I] :
    Subsingleton (cohomologyOn
      (((FiniteLocallyFreeSheaf.pullback (projBundleToBase E)).obj G).obj ⊗
        (projBundleO E (m : ℤ)).obj) (q + 1) (projBundleToBase E ⁻¹ᵁ W)) := by
  let A := projBundleAlg E
  let p := projBundleToBase E
  let Wa : X.AffineZariskiSite := ⟨W, hW⟩
  let fW : Proj (A.gradedSectionsGrading W) ⟶ projBundle E := A.relativeProjCover.f Wa
  have : IsOpenImmersion fW := A.isOpenImmersion_relativeProjCover_f Wa
  let M : (projBundle E).Modules :=
    ((FiniteLocallyFreeSheaf.pullback p).obj G).obj ⊗ (projBundleO E (m : ℤ)).obj
  have hpre : p ⁻¹ᵁ W = fW.opensRange := A.relativeProjToBase_preimage Wa
  -- Step 1: reduce `cohomologyOn M (q + 1) (p ⁻¹ᵁ W)` to `Cohomology (M.restrict fW) (q + 1)`.
  let isoOpen : cohomologyOn M (q + 1) (p ⁻¹ᵁ W) ≅
      AddCommGrpCat.of (Cohomology (M.restrict fW) (q + 1)) :=
    eqToIso (congrArg (cohomologyOn M (q + 1)) hpre) ≪≫
      cohomologyOnOpensRangeIso fW M (q + 1)
  -- Step 2: identify `M.restrict fW` with a finite biproduct of copies of `Proj.twistingSheaf`.
  let gW : Proj (A.gradedSectionsGrading W) ⟶ W.toScheme :=
    Proj.toSpecCoeff (A.gradedSectionsGrading W) ≫ hW.isoSpec.inv
  have hcomm : fW ≫ p = gW ≫ W.ι := by
    change A.relativeProjCover.f Wa ≫ A.relativeProjToBase =
      (Proj.toSpecCoeff (A.gradedSectionsGrading W) ≫ hW.isoSpec.inv) ≫ W.ι
    rw [A.relativeProjCover_f_relativeProjToBase Wa, Category.assoc, hW.isoSpec_inv_ι]
  let eGW : G.obj.restrict W.ι ≅ SheafOfModules.free σG.I :=
    restrictIsoFreeOfOverIsoFree G.obj W (asIso σG.π).symm
  have : Fintype σG.I := Fintype.ofFinite σG.I
  have : HasFiniteBiproducts (Proj (A.gradedSectionsGrading W)).Modules :=
    Abelian.hasFiniteBiproducts
  have : HasBiproductsOfShape σG.I (Proj (A.gradedSectionsGrading W)).Modules :=
    hasBiproductsOfShape_of_equiv (Proj (A.gradedSectionsGrading W)).Modules (Fintype.equivFin σG.I)
  let ePullG : (((FiniteLocallyFreeSheaf.pullback p).obj G).obj).restrict fW ≅
      ⨁ (fun _ : σG.I ↦ 𝟙_ (Proj (A.gradedSectionsGrading W)).Modules) :=
    (restrictFunctor fW).mapIso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p G)) ≪≫
      (restrictFunctorIsoPullback fW).app ((Scheme.Modules.pullback p).obj G.obj) ≪≫
      (pullbackComp fW p).app G.obj ≪≫
      (pullbackCongr hcomm).app G.obj ≪≫
      ((pullbackComp gW W.ι).app G.obj).symm ≪≫
      (Scheme.Modules.pullback gW).mapIso
        ((restrictFunctorIsoPullback W.ι).symm.app G.obj ≪≫ eGW) ≪≫
      SheafOfModules.pullbackObjFreeIso gW.toRingCatSheafHom σG.I ≪≫
      (TauCeti.SheafOfModules.biproductIsoFree
        (R := (Proj (A.gradedSectionsGrading W)).sheaf) σG.I).symm
  let twW : (Proj (A.gradedSectionsGrading W)).Modules :=
    Proj.twistingSheaf (A.gradedSectionsGrading W) (m : ℤ)
  let eTw : (projBundleO E (m : ℤ)).obj.restrict fW ≅ twW :=
    A.restrictRelativeProjTwistingSheafIso (m : ℤ) Wa
  let eM : M.restrict fW ≅ ⨁ (fun _ : σG.I ↦ twW) :=
    (@asIso _ _ _ _
        (Functor.LaxMonoidal.μ (restrictFunctor fW)
          ((FiniteLocallyFreeSheaf.pullback p).obj G).obj (projBundleO E (m : ℤ)).obj)
        (isIso_restrictFunctor_μ fW _ _)).symm ≪≫
      (ePullG ⊗ᵢ eTw) ≪≫
      biproductTensorRightIso (fun _ : σG.I ↦ 𝟙_ _) twW ≪≫
      biproduct.mapIso fun _ ↦ λ_ twW
  -- Step 3: show `H^{q+1}(Proj (A.gradedSectionsGrading W), 𝒪(m)) = 0` via `projBundleChartIso`.
  let eChart := projBundleChartIso E hW
  let twSym := Proj.twistingSheaf
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, W) ((sectionsFunctor W).obj E.obj)) (m : ℤ)
  let eTwChart : twSym.restrict eChart.hom ≅ twW :=
    (restrictFunctorIsoPullback eChart.hom).app twSym ≪≫
      (pullbackCongr (Proj.mapIso_hom (projBundleSectionsGradedHom E hW)
        (projBundleSectionsGradedHomInv E hW)
        (projBundleSectionsGradedHom_rightInverse E hW)
        (projBundleSectionsGradedHom_leftInverse E hW))).app twSym ≪≫
      asIso (Proj.pullbackTwistingSheafMap (projBundleSectionsGradedHom E hW)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (projBundleSectionsGradedHom_rightInverse E hW).surjective) (m : ℤ))
  have : Fintype σE.I := Fintype.ofFinite σE.I
  let bE := sectionsBasisOfGeneratingSections σE
  have hm : -(Fintype.card σE.I : ℤ) < (m : ℤ) := by
    have hpos : 1 ≤ Fintype.card σE.I := by rwa [← Nat.card_eq_fintype_card]
    omega
  have hSubSym : Subsingleton (Cohomology twSym (q + 1)) :=
    bE.subsingleton_cohomology_twistingSheaf_of_neg_card_lt hm (Nat.succ_pos q)
  have hSubChart : Subsingleton (Cohomology (twSym.restrict eChart.hom) (q + 1)) :=
    subsingleton_cohomology_restrict_of_isIso eChart twSym (q + 1) hSubSym
  have hSubTwW : Subsingleton (Cohomology twW (q + 1)) :=
    subsingleton_cohomology_of_iso eTwChart.symm (q + 1) hSubChart
  have hSubBip : Subsingleton (Cohomology (⨁ fun _ : σG.I ↦ twW) (q + 1)) :=
    subsingleton_cohomology_biproduct (fun _ : σG.I ↦ twW) (q + 1) fun _ ↦ hSubTwW
  have hSubRes : Subsingleton (Cohomology (M.restrict fW) (q + 1)) :=
    subsingleton_cohomology_of_iso eM (q + 1) hSubBip
  have hzero : IsZero (AddCommGrpCat.of (Cohomology (M.restrict fW) (q + 1))) :=
    @AddCommGrpCat.isZero_of_subsingleton _ hSubRes
  exact AddCommGrpCat.subsingleton_of_isZero (hzero.of_iso isoOpen)

private lemma exists_common_trivializing_affine_open
    (E G : FiniteLocallyFreeSheaf X) (x : X) :
    ∃ (W : X.Opens) (_ : x ∈ W) (_ : IsAffineOpen W)
      (σE : (E.obj.over W).GeneratingSections) (σG : (G.obj.over W).GeneratingSections),
      IsIso σE.π ∧ Finite σE.I ∧ IsIso σG.π ∧ Finite σG.I := by
  obtain ⟨UE, hxE, σE, hσE, hIE⟩ := E.exists_generatingSections x
  obtain ⟨UG, hxG, σG, hσG, hIG⟩ := G.exists_generatingSections x
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWsub⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ (UE ⊓ UG : X.Opens) from ⟨hxE, hxG⟩) (UE ⊓ UG).isOpen
  have hE' := restrictGeneratingSections_props (hWsub.trans inf_le_left) σE
  have hG' := restrictGeneratingSections_props (hWsub.trans inf_le_right) σG
  exact ⟨W, hxW, hW, _, _, hE'.1, hE'.2.1, hG'.1, hG'.2.1⟩

private lemma subsingleton_cohomologyOn_congr {Y : Scheme.{u}} (M : Y.Modules) (n : ℕ)
    {U V : Y.Opens} (h : U = V) (hV : Subsingleton (cohomologyOn M n V)) :
    Subsingleton (cohomologyOn M n U) := by
  subst h
  exact hV

private lemma subsingleton_cohomologyOn_projBundle_preimage_of_le
    (E G : FiniteLocallyFreeSheaf X) (hE : ∀ x : X, 2 ≤ E.rank x) (m d : ℕ)
    {W U₀ : X.Opens} (hW : IsAffineOpen W) (hle : W ≤ U₀)
    {pt : X} (hpt : pt ∈ U₀)
    (σE : (E.obj.over U₀).GeneratingSections) [IsIso σE.π] [Finite σE.I]
    (σG : (G.obj.over U₀).GeneratingSections) [IsIso σG.π] [Finite σG.I] :
    Subsingleton (cohomologyOn
      (((FiniteLocallyFreeSheaf.pullback (projBundleToBase E)).obj G).obj ⊗
        (projBundleO E (m : ℤ)).obj) (d + 1) (projBundleToBase E ⁻¹ᵁ W)) := by
  let σEW := restrictGeneratingSections hle σE
  let σGW := restrictGeneratingSections hle σG
  obtain ⟨hσEs, hIEs, hIeq⟩ := restrictGeneratingSections_props hle σE
  obtain ⟨hσGs, hIGs, -⟩ := restrictGeneratingSections_props hle σG
  have hcard : 1 ≤ Nat.card σEW.I := by
    have hr := E.rank_apply_eq_natCard hpt σE
    have h2 := hE pt
    rw [hIeq]
    omega
  exact @subsingleton_cohomologyOn_projBundle_preimage X E G m d W hW σEW hσEs hIEs hcard
    σGW hσGs hIGs

private lemma subsingleton_cohomologyOn_projBundle_finset_inf
    [X.IsSeparated] (E G : FiniteLocallyFreeSheaf X) (hE : ∀ x : X, 2 ≤ E.rank x) (m : ℕ)
    {ι : Type u} (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (pt : ι → X) (hpt : ∀ i, pt i ∈ U i)
    (σE : ∀ i, (E.obj.over (U i)).GeneratingSections)
    (hσE : ∀ i, IsIso (σE i).π) (hIE : ∀ i, Finite (σE i).I)
    (σG : ∀ i, (G.obj.over (U i)).GeneratingSections)
    (hσG : ∀ i, IsIso (σG i).π) (hIG : ∀ i, Finite (σG i).I)
    (s : Finset ι) (hs : s.Nonempty) (d : ℕ) :
    Subsingleton (cohomologyOn
      (((FiniteLocallyFreeSheaf.pullback (projBundleToBase E)).obj G).obj ⊗
        (projBundleO E (m : ℤ)).obj) (d + 1) (s.inf fun i ↦ projBundleToBase E ⁻¹ᵁ U i)) := by
  have ⟨i₀, hi₀⟩ := hs
  have hAff : IsAffineOpen (s.inf U) := IsAffineOpen.finset_inf s hs fun i _ ↦ hU i
  have h1 : Subsingleton (cohomologyOn
      (((FiniteLocallyFreeSheaf.pullback (projBundleToBase E)).obj G).obj ⊗
        (projBundleO E (m : ℤ)).obj) (d + 1) (projBundleToBase E ⁻¹ᵁ s.inf U)) :=
    @subsingleton_cohomologyOn_projBundle_preimage_of_le X E G hE m d (s.inf U) (U i₀)
      hAff (Finset.inf_le hi₀) (pt i₀) (hpt i₀)
      (σE i₀) (hσE i₀) (hIE i₀) (σG i₀) (hσG i₀) (hIG i₀)
  exact subsingleton_cohomologyOn_congr _ (d + 1)
    (((projBundleToBase E).preimage_finset_inf s U).symm) h1

end Acyclicity

section CohomologyPushforward

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [CompactSpace X] [X.IsSeparated]

/-- **Cohomology pushforward for projective bundles**: for a finite locally free sheaf `E` of rank
`≥ 2` on a quasi-compact separated `k`-scheme `X`, any finite locally free sheaf `G`, and
`m, q : ℕ`, `Hᵠ(X, G ⊗ Symᵐ E) ≃ₗ[k] Hᵠ(ℙ(E), p^* G ⊗ 𝒪(m))`. -/
def projBundleCohomologyLinearEquiv
    (E G : FiniteLocallyFreeSheaf X) (hE : ∀ x : X, 2 ≤ E.rank x) (m q : ℕ) :
    Cohomology (G.obj ⊗ (symPow X m).obj E.obj) q ≃ₗ[k]
      Cohomology (((FiniteLocallyFreeSheaf.pullback (projBundleToBase E)).obj G).obj ⊗
        (projBundleO E (m : ℤ)).obj) q := by
  let p := projBundleToBase E
  let M : (projBundle E).Modules :=
    ((FiniteLocallyFreeSheaf.pullback p).obj G).obj ⊗ (projBundleO E (m : ℤ)).obj
  choose W hxW hW σE σG hσE hIE hσG hIG using exists_common_trivializing_affine_open E G
  have hfinSub := isCompact_univ.elim_finite_subcover (fun x : X ↦ (W x : Set X))
    (fun x ↦ (W x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxW x⟩)
  let s₀ := Classical.choose hfinSub
  have hs₀ := Classical.choose_spec hfinSub
  let ι := {x : X // x ∈ s₀}
  have : Finite ι := Finset.finite_toSet s₀
  let U : ι → X.Opens := fun i ↦ W i.1
  have hU : ∀ i : ι, IsAffineOpen (U i) := fun i ↦ hW i.1
  have hcover : ⨆ i : ι, U i = ⊤ := top_unique fun x _ ↦ by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs₀ (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxy⟩
  have hqcM : M.IsQuasicoherent := inferInstance
  have hqcPush : ((pushforward p).obj M).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward M p
  have hacyc : ∀ s : Finset ι, s.Nonempty → ∀ d : ℕ,
      Subsingleton (cohomologyOn M (d + 1) (s.inf fun i ↦ p ⁻¹ᵁ U i)) :=
    subsingleton_cohomologyOn_projBundle_finset_inf E G hE m U hU (fun i ↦ i.1) (fun i ↦ hxW i.1)
      (fun i ↦ σE i.1) (fun i ↦ hσE i.1) (fun i ↦ hIE i.1)
      (fun i ↦ σG i.1) (fun i ↦ hσG i.1) (fun i ↦ hIG i.1)
  let eProj : G.obj ⊗ (symPow X m).obj E.obj ≅ (pushforward p).obj M :=
    (Iso.refl G.obj ⊗ᵢ projBundlePushforwardTwistingIso E hE m) ≪≫
      (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso p G).app (projBundleO E (m : ℤ)).obj
  exact (cohomologyBaseLinearEquivOfIso k eProj q).trans
    (cohomologyPushforwardBaseLinearEquivOfAcyclic p U k hU hcover M hacyc q)

/-- On `ℙ(E)` for `E` of rank `≥ 2` everywhere over a quasi-compact separated `k`-scheme `X`,
`p^* G ⊗ 𝒪(m)` has finite cohomology if and only if `G ⊗ Symᵐ E` does. -/
theorem hasFiniteCohom_projBundle_iff
    (E G : FiniteLocallyFreeSheaf X) (hE : ∀ x : X, 2 ≤ E.rank x) (m : ℕ) :
    HasFiniteCohom k (projBundle E)
        (((FiniteLocallyFreeSheaf.pullback (projBundleToBase E)).obj G).obj ⊗
          (projBundleO E (m : ℤ)).obj) ↔
      HasFiniteCohom k X (G.obj ⊗ (symPow X m).obj E.obj) :=
  (hasFiniteCohom_iff_of_linearEquiv k (projBundleCohomologyLinearEquiv k E G hE m)).symm

/-- Euler characteristic pushforward `χ(ℙ(E), p^* G ⊗ 𝒪(m)) = χ(X, G ⊗ Symᵐ E)`. -/
theorem eulerChar_projBundle_eq
    (E G : FiniteLocallyFreeSheaf X) (hE : ∀ x : X, 2 ≤ E.rank x) (m : ℕ) :
    eulerChar k (projBundle E)
        (((FiniteLocallyFreeSheaf.pullback (projBundleToBase E)).obj G).obj ⊗
          (projBundleO E (m : ℤ)).obj) =
      eulerChar k X (G.obj ⊗ (symPow X m).obj E.obj) :=
  (eulerChar_eq_of_linearEquiv k (projBundleCohomologyLinearEquiv k E G hE m)).symm

/-- Finite cohomology pushforward with `𝒪(1)^{⊗m}`: `p^* G ⊗ 𝒪(1)^{⊗m}` has finite cohomology on
`ℙ(E)` if and only if `G ⊗ Symᵐ E` does on `X`. -/
theorem hasFiniteCohom_projBundle_tensorPow_iff
    (E G : FiniteLocallyFreeSheaf X) (hE : ∀ x : X, 2 ≤ E.rank x) (m : ℕ) :
    HasFiniteCohom k (projBundle E)
        (((FiniteLocallyFreeSheaf.pullback (projBundleToBase E)).obj G).obj ⊗
          tensorPow (projBundleO E 1).obj m) ↔
      HasFiniteCohom k X (G.obj ⊗ (symPow X m).obj E.obj) :=
  (hasFiniteCohom_congr k (Iso.refl _ ⊗ᵢ tensorPowProjBundleOIso E m)).trans
    (hasFiniteCohom_projBundle_iff k E G hE m)

/-- **Euler characteristic pushforward with `𝒪(1)^{⊗m}`**:
`χ(ℙ(E), p^* G ⊗ 𝒪(1)^{⊗m}) = χ(X, G ⊗ Symᵐ E)`. -/
theorem eulerChar_projBundle_tensorPow_eq
    (E G : FiniteLocallyFreeSheaf X) (hE : ∀ x : X, 2 ≤ E.rank x) (m : ℕ) :
    eulerChar k (projBundle E)
        (((FiniteLocallyFreeSheaf.pullback (projBundleToBase E)).obj G).obj ⊗
          tensorPow (projBundleO E 1).obj m) =
      eulerChar k X (G.obj ⊗ (symPow X m).obj E.obj) :=
  (eulerChar_congr k (Iso.refl _ ⊗ᵢ tensorPowProjBundleOIso E m)).trans
    (eulerChar_projBundle_eq k E G hE m)

end CohomologyPushforward

end AlgebraicGeometry.BrillNoetherModuli.ProjBundlePush
