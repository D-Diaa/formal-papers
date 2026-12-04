module

public import PaperLib.AlgebraicGeometry.DerivedSheaves.DerivedTensor.Basic
public import PaperLib.AlgebraicGeometry.DerivedSheaves.Quasicoherent.Basic
public import PaperLib.AlgebraicGeometry.DerivedSheaves.Quasicoherent.Counterexample
public import PaperLib.AlgebraicGeometry.DerivedSheaves.Quasicoherent.Functoriality

import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.ExactColimits
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
import TauCeti.AlgebraicGeometry.Modules.Pullback.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Tilde.Monoidal
import TauCeti.CategoryTheory.Abelian.Exact
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# Scheme Derived Tensor Products, Sheaf Tor, and Quasi-Coherence

Specialization of the derived tensor bifunctor to the category `X.Modules` of `𝒪_X`-modules on an
arbitrary scheme `X`, definition and amplitude/collapse properties of sheaf Tor
`AlgebraicGeometry.Scheme.Modules.sheafTor`, quasi-coherence of sheaf Tor for quasi-coherent
sheaves on arbitrary schemes (with `D⁻_QCoh(X)` membership), and an explicit nontrivial witness for
`(ℤ/2ℤ)~` on `Spec ℤ` exhibiting nonvanishing `Tor_0` and `Tor_1` alongside flat vanishing.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.derivedTensor`, `AlgebraicGeometry.Scheme.Modules.sheafTor`,
  `AlgebraicGeometry.Scheme.Modules.isLE_derivedTensor`,
  `AlgebraicGeometry.Scheme.Modules.mem_minus_derivedTensor`,
  `AlgebraicGeometry.Scheme.Modules.derivedTensorMinus`,
  `AlgebraicGeometry.Scheme.Modules.isZero_sheafTor_single_of_neg`,
  `AlgebraicGeometry.Scheme.Modules.sheafTorSingleZeroIso`,
  `AlgebraicGeometry.Scheme.Modules.isZero_sheafTor_single_of_flat_of_ne`.
* `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_homology_derivedTensor_single`,
  `AlgebraicGeometry.Scheme.Modules.derivedQuasicoherentMinus_derivedTensor_single`,
  `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_sheafTor_single`.
* `AlgebraicGeometry.Scheme.Modules.specZModTwoSheaf`,
  `AlgebraicGeometry.Scheme.Modules.sheafTorSpecZModTwoZeroIso`,
  `AlgebraicGeometry.Scheme.Modules.sheafTorSpecZModTwoOneIso`,
  `AlgebraicGeometry.Scheme.Modules.not_isZero_sheafTor_specZModTwoSheaf_zero`,
  `AlgebraicGeometry.Scheme.Modules.not_isZero_sheafTor_specZModTwoSheaf_one`,
  `AlgebraicGeometry.Scheme.Modules.isZero_sheafTor_unit_specZModTwoSheaf_one`,
  `AlgebraicGeometry.Scheme.Modules.derivedQuasicoherentBounded_specZModTwoSheaf_derivedTensor`.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Functor Limits MonoidalCategory HomologicalComplex
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

section SchemeDerivedTensor

variable (X : Scheme.{u}) [HasDerivedCategory X.Modules]

/-- The canonical derived tensor bifunctor on `DerivedCategory X.Modules` for a scheme `X`. -/
@[expose] def derivedTensor :
    DerivedCategory X.Modules ⥤ DerivedCategory X.Modules ⥤ DerivedCategory X.Modules :=
  DerivedCategory.derivedTensor X.Modules

/-- Defining equality of `Scheme.Modules.derivedTensor` with `DerivedCategory.derivedTensor`. -/
theorem derivedTensor_def : derivedTensor X = DerivedCategory.derivedTensor X.Modules := (rfl)

variable {X} in
/-- The `i`-th sheaf Tor object `𝒯or_i^{𝒪_X}(K, L) := H^{-i}(K ⊗^L_{𝒪_X} L)` in `X.Modules`. -/
def sheafTor (K L : DerivedCategory X.Modules) (i : ℤ) : X.Modules :=
  (DerivedCategory.homologyFunctor X.Modules (-i)).obj (((derivedTensor X).obj K).obj L)

variable {X} in
/-- Defining formula for `sheafTor` as degree-`(-i)` cohomology of the derived tensor product. -/
theorem sheafTor_def (K L : DerivedCategory X.Modules) (i : ℤ) :
    sheafTor K L i =
      (DerivedCategory.homologyFunctor X.Modules (-i)).obj (((derivedTensor X).obj K).obj L) :=
  (rfl)

variable {X} in
/-- Degree-`0` sheaf Tor equals `H^0` of the derived tensor product. -/
@[simp, grind =]
theorem sheafTor_zero (K L : DerivedCategory X.Modules) :
    sheafTor K L 0 =
      (DerivedCategory.homologyFunctor X.Modules 0).obj (((derivedTensor X).obj K).obj L) := by
  rw [sheafTor_def, neg_zero]

variable {X} in
/-- Bounded-above cohomological amplitude on `X`: `K ∈ D^{≤ a}`, `L ∈ D^{≤ b}` imply
`K ⊗^L L ∈ D^{≤ a + b}`. -/
instance isLE_derivedTensor (K L : DerivedCategory X.Modules) (a b : ℤ) [K.IsLE a] [L.IsLE b] :
    (((derivedTensor X).obj K).obj L).IsLE (a + b) :=
  let _ : HasDerivedCategory (SheafOfModules.{u} X.ringCatSheaf) :=
    inferInstanceAs (HasDerivedCategory X.Modules)
  @DerivedCategory.isLE_derivedTensor_sheafOfModules _ _ _ _ _ _ X.sheaf _ K L a b ‹_› ‹_›

variable {X} in
/-- The scheme derived tensor product preserves bounded-above complexes (`D^-`). -/
theorem mem_minus_derivedTensor {K L : DerivedCategory X.Modules}
    (hK : (DerivedCategory.TStructure.t (C := X.Modules)).minus K)
    (hL : (DerivedCategory.TStructure.t (C := X.Modules)).minus L) :
    (DerivedCategory.TStructure.t (C := X.Modules)).minus (((derivedTensor X).obj K).obj L) := by
  obtain ⟨a, _⟩ := hK; obtain ⟨b, _⟩ := hL; exact ⟨a + b, isLE_derivedTensor K L a b⟩

/-- Restriction of `Scheme.Modules.derivedTensor X` to `DerivedCategory.Minus X.Modules`. -/
@[expose] def derivedTensorMinus :
    DerivedCategory.Minus X.Modules ⥤
      DerivedCategory.Minus X.Modules ⥤ DerivedCategory.Minus X.Modules :=
  let _ : HasDerivedCategory (SheafOfModules.{u} X.ringCatSheaf) :=
    inferInstanceAs (HasDerivedCategory X.Modules)
  DerivedCategory.Minus.derivedTensorSheafOfModules X.sheaf

/-- Defining equality of `Scheme.Modules.derivedTensorMinus`. -/
theorem derivedTensorMinus_def :
    let _ : HasDerivedCategory (SheafOfModules.{u} X.ringCatSheaf) :=
      inferInstanceAs (HasDerivedCategory X.Modules)
    derivedTensorMinus X = DerivedCategory.Minus.derivedTensorSheafOfModules X.sheaf := (rfl)

/-- On objects, `derivedTensorMinus X` agrees with `derivedTensor X` on underlying objects. -/
@[simp, grind =]
theorem derivedTensorMinus_obj_obj_obj (K L : DerivedCategory.Minus X.Modules) :
    ((((derivedTensorMinus X).obj K).obj L).obj) = (((derivedTensor X).obj K.obj).obj L.obj) :=
  (rfl)

/-- On morphisms in the right variable, `derivedTensorMinus X` agrees with `derivedTensor X`. -/
@[simp, grind =]
theorem derivedTensorMinus_obj_map_hom (K : DerivedCategory.Minus X.Modules)
    {L₁ L₂ : DerivedCategory.Minus X.Modules} (ψ : L₁ ⟶ L₂) :
    ((((derivedTensorMinus X).obj K).map ψ).hom) = (((derivedTensor X).obj K.obj).map ψ.hom) :=
  (rfl)

/-- On morphisms in the left variable, `derivedTensorMinus X` agrees with `derivedTensor X`. -/
@[simp, grind =]
theorem derivedTensorMinus_map_app_hom {K₁ K₂ : DerivedCategory.Minus X.Modules} (φ : K₁ ⟶ K₂)
    (L : DerivedCategory.Minus X.Modules) :
    ((((derivedTensorMinus X).map φ).app L).hom) = (((derivedTensor X).map φ.hom).app L.obj) :=
  (rfl)

variable {X} in
/-- Vanishing of sheaf Tor in negative homological degrees (`i < 0`) for single sheaves. -/
theorem isZero_sheafTor_single_of_neg (F G : X.Modules) (i : ℤ) (hi : i < 0) :
    IsZero (sheafTor ((DerivedCategory.singleFunctor X.Modules 0).obj F)
      ((DerivedCategory.singleFunctor X.Modules 0).obj G) i) := by
  rw [sheafTor_def]
  have : (((derivedTensor X).obj ((DerivedCategory.singleFunctor X.Modules 0).obj F)).obj
      ((DerivedCategory.singleFunctor X.Modules 0).obj G)).IsLE 0 := by
    simpa using isLE_derivedTensor ((DerivedCategory.singleFunctor X.Modules 0).obj F)
      ((DerivedCategory.singleFunctor X.Modules 0).obj G) 0 0
  exact DerivedCategory.isZero_of_isLE _ 0 (-i) (by omega)

variable {X} in
/-- Canonical degree-`0` sheaf Tor isomorphism `sheafTor (F[0]) (G[0]) 0 ≅ F ⊗ G` on `X`. -/
def sheafTorSingleZeroIso (F G : X.Modules) :
    sheafTor ((DerivedCategory.singleFunctor X.Modules 0).obj F)
      ((DerivedCategory.singleFunctor X.Modules 0).obj G) 0 ≅ F ⊗ G :=
  let _ : HasDerivedCategory (SheafOfModules.{u} X.ringCatSheaf) :=
    inferInstanceAs (HasDerivedCategory X.Modules)
  eqToIso (sheafTor_zero _ _) ≪≫
    DerivedCategory.homologyZeroDerivedTensorSingleSheafOfModulesIso (R := X.sheaf) F G

variable {X} in
/-- Flat single-complex collapse for sheaf Tor: `sheafTor (F[0]) (G[0]) i` vanishes for `i ≠ 0`. -/
theorem isZero_sheafTor_single_of_flat_of_ne (F G : X.Modules)
    [PreservesFiniteLimits (tensorLeft F)] (i : ℤ) (hi : i ≠ 0) :
    IsZero (sheafTor ((DerivedCategory.singleFunctor X.Modules 0).obj F)
      ((DerivedCategory.singleFunctor X.Modules 0).obj G) i) := by
  rw [sheafTor_def, derivedTensor_def]
  exact DerivedCategory.isZero_homology_derivedTensor_single_of_ne_of_monoidalClosed
    F G (-i) (neg_ne_zero.mpr hi)

end SchemeDerivedTensor

section QuasicoherenceOfSheafTor

open Functor.LaxMonoidal TauCeti.AlgebraicGeometry

private lemma isQuasicoherent_homology_of_terms {X : Scheme.{u}}
    (K : CochainComplex X.Modules ℤ) [∀ n, (K.X n).IsQuasicoherent] (n : ℤ) :
    (K.homology n).IsQuasicoherent := by
  have : (kernel (K.d n (n + 1))).IsQuasicoherent := inferInstance
  let f' : K.X (n - 1) ⟶ kernel (K.d n (n + 1)) :=
    kernel.lift (K.d n (n + 1)) (K.d (n - 1) n) (K.d_comp_d (n - 1) n (n + 1))
  have : (cokernel f').IsQuasicoherent := inferInstance
  let hd : (K.sc' (n - 1) n (n + 1)).LeftHomologyData :=
    ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel _
  have e : K.homology n ≅ cokernel f' :=
    K.homologyIsoSc' (n - 1) n (n + 1) (by simp) (by simp) ≪≫ hd.homologyIso
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e.symm inferInstance

private def mapHomologicalComplexTensorRightIso
    {C₁ C₂ : Type*} [Category* C₁] [Abelian C₁] [MonoidalCategory C₁] [MonoidalPreadditive C₁]
    [Category* C₂] [Abelian C₂] [MonoidalCategory C₂] [MonoidalPreadditive C₂]
    (Φ : C₁ ⥤ C₂) [Φ.LaxMonoidal] [∀ X Y, IsIso (μ Φ X Y)] [Φ.Additive]
    (P : CochainComplex C₁ ℤ) (G : C₁) :
    ((tensorRight (Φ.obj G)).mapHomologicalComplex (.up ℤ)).obj
        ((Φ.mapHomologicalComplex (.up ℤ)).obj P) ≅
      (Φ.mapHomologicalComplex (.up ℤ)).obj
        (((tensorRight G).mapHomologicalComplex (.up ℤ)).obj P) :=
  Hom.isoOfComponents (fun j ↦ asIso (μ Φ (P.X j) G))
    (fun j j' _ ↦ (μ_natural_left Φ (P.d j j') G).symm)

private lemma preservesFiniteLimits_tensorLeft_restrict_of_isOpenImmersion
    {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (F : X.Modules)
    [PreservesFiniteLimits (tensorLeft F)] :
    PreservesFiniteLimits (tensorLeft ((restrictFunctor j).obj F)) := by
  let R_j := restrictFunctor j; let P_j := pushforward j
  have : (tensorLeft (R_j.obj F)).PreservesMonomorphisms :=
    { preserves {A B} f _ := by
        have : Mono (P_j.map f) := P_j.map_mono f
        have : Mono (F ◁ P_j.map f) := (tensorLeft F).map_mono (P_j.map f)
        have : Mono (R_j.map (F ◁ P_j.map f)) := R_j.map_mono (F ◁ P_j.map f)
        let ε := (restrictAdjunction j).counit
        let u (M : U.Modules) : R_j.obj F ⊗ M ⟶ R_j.obj (F ⊗ P_j.obj M) :=
          (R_j.obj F ◁ inv (ε.app M)) ≫ μ R_j F (P_j.obj M)
        have : IsIso (u B) := by dsimp [u]; infer_instance
        have hnat : R_j.map (P_j.map f) ≫ ε.app B = ε.app A ≫ f := ε.naturality f
        have hε : f ≫ inv (ε.app B) = inv (ε.app A) ≫ R_j.map (P_j.map f) := by
          rw [IsIso.comp_inv_eq, Category.assoc, hnat, IsIso.inv_hom_id_assoc]
        have hcomm : (R_j.obj F ◁ f) ≫ u B = u A ≫ R_j.map (F ◁ P_j.map f) := by
          dsimp only [u]; rw [← MonoidalCategory.whiskerLeft_comp_assoc, hε,
            MonoidalCategory.whiskerLeft_comp_assoc]
          exact congrArg (R_j.obj F ◁ inv (ε.app A) ≫ ·) (μ_natural_right R_j F (P_j.map f))
        have : Mono ((R_j.obj F ◁ f) ≫ u B) := hcomm.symm ▸ mono_comp _ _
        exact mono_of_mono (R_j.obj F ◁ f) (u B) }
  exact Functor.preservesFiniteLimits_of_preservesMonomorphisms _

private lemma preservesFiniteLimits_tensorLeft_free {X : Scheme.{u}} (ι : Type u) :
    PreservesFiniteLimits
      (tensorLeft (SheafOfModules.free (R := X.ringCatSheaf) ι : X.Modules)) := by
  have : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
  have : AB5OfSize.{u, u} X.Modules :=
    inferInstanceAs (AB5OfSize.{u, u} (SheafOfModules.{u} X.ringCatSheaf))
  have : AB4OfSize.{u} X.Modules := AB4.of_AB5 X.Modules
  have : PreservesColimitsOfShape (Discrete ι) (curriedTensor X.Modules) :=
    preservesColimitsOfShape_of_evaluation _ _ fun M ↦ by
      have := Functor.isLeftAdjoint_of_iso (BraidedCategory.tensorLeftIsoTensorRight M)
      exact (Adjunction.ofIsLeftAdjoint (tensorRight M)).leftAdjoint_preservesColimits.1
  let Q : ObjectProperty X.Modules :=
    ObjectProperty.preservesFiniteLimits.inverseImage (curriedTensor X.Modules)
  exact Q.prop_of_isColimit
    (SheafOfModules.isColimitFreeCofan (R := X.ringCatSheaf) ι :
      IsColimit (SheafOfModules.freeCofan (R := X.ringCatSheaf) ι :
        Cofan fun _ : ι ↦ (SheafOfModules.unit X.ringCatSheaf : X.Modules)))
    fun _ ↦ preservesFiniteLimits_of_natIso (MonoidalCategory.leftUnitorNatIso X.Modules).symm

private lemma preservesFiniteLimits_tensorLeft_tilde_of_projective
    {R : CommRingCat.{u}} (P : ModuleCat.{u} R) [Projective P] :
    PreservesFiniteLimits (tensorLeft ((tilde.functor R).obj P)) := by
  let π : ModuleCat.of R (P →₀ R) ⟶ P :=
    ModuleCat.ofHom (Finsupp.linearCombination R (fun x : P ↦ x))
  have : Epi π := (ModuleCat.epi_iff_surjective π).2 fun x ↦ ⟨Finsupp.single x 1, by simp [π]⟩
  let r : Retract P (ModuleCat.of R (P →₀ R)) :=
    ⟨Projective.factorThru (𝟙 P) π, π, Projective.factorThru_comp (𝟙 P) π⟩
  let Q : ObjectProperty (Spec R).Modules :=
    ObjectProperty.preservesFiniteLimits.inverseImage (curriedTensor (Spec R).Modules)
  exact ObjectProperty.preservesFiniteLimits.prop_of_retract
    ((r.map (tilde.functor R)).map (curriedTensor (Spec R).Modules))
    (Q.prop_of_iso (tildeFinsupp (R := R) P).symm (preservesFiniteLimits_tensorLeft_free P))

private lemma isQuasicoherent_homology_spec_single
    {R : CommRingCat.{u}} [HasDerivedCategory (Spec R).Modules]
    (F G : (Spec R).Modules) [F.IsQuasicoherent] [G.IsQuasicoherent] (n : ℤ) :
    ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj
      (((derivedTensor (Spec R)).obj ((DerivedCategory.singleFunctor _ 0).obj F)).obj
        ((DerivedCategory.singleFunctor _ 0).obj G))).IsQuasicoherent := by
  let M : ModuleCat.{u} R := (moduleSpecΓFunctor (R := R)).obj F; let F_tilde := tilde.functor R
  have : PreservesColimitsOfSize.{0, 0} F_tilde :=
    (tilde.adjunction (R := R)).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits F_tilde :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} F_tilde
  have : F_tilde.Additive := F_tilde.additive_of_preserves_binary_products
  obtain ⟨P_mod, π_mod, hπ_mod, hP_proj, _⟩ :=
    CochainComplex.exists_quasiIso_projective ((CochainComplex.singleFunctor _ 0).obj M) 0
  have : QuasiIso π_mod := hπ_mod
  let P_sh : CochainComplex (Spec R).Modules ℤ := (F_tilde.mapHomologicalComplex (.up ℤ)).obj P_mod
  have : P_sh.IsStrictlyLE 0 := (CochainComplex.isStrictlyLE_iff P_sh 0).2 fun i hi ↦
    F_tilde.map_isZero (P_mod.isZero_of_isStrictlyLE 0 i hi)
  have (i : ℤ) : PreservesFiniteLimits (tensorLeft (P_sh.X i)) := by
    have := hP_proj i; exact preservesFiniteLimits_tensorLeft_tilde_of_projective (P_mod.X i)
  have : AB5OfSize.{0, 0} (Spec R).Modules :=
    AB5OfSize_of_univLE.{0, 0, u, u} (SheafOfModules.{u} (Spec R).ringCatSheaf)
  have : P_sh.IsKFlat := CochainComplex.isKFlat_of_boundedAbove_flat P_sh 0
  have := HomologicalComplex.quasiIso_map_of_preservesHomology π_mod F_tilde
  let eF_tilde : F_tilde.obj M ≅ F :=
    @asIso _ _ _ _ F.fromTildeΓ (isIso_fromTildeΓ_of_isQuasicoherent (R := R) F)
  let π_sh : P_sh ⟶ (CochainComplex.singleFunctor (Spec R).Modules 0).obj F :=
    (F_tilde.mapHomologicalComplex (.up ℤ)).map π_mod ≫
      ((HomologicalComplex.singleMapHomologicalComplex F_tilde (.up ℤ) 0).app M ≪≫
        (CochainComplex.singleFunctor (Spec R).Modules 0).mapIso eF_tilde).hom
  have : QuasiIso π_sh := inferInstance
  let Q_sh := ((tensorRight G).mapHomologicalComplex (.up ℤ)).obj P_sh
  have (k : ℤ) : (Q_sh.X k).IsQuasicoherent := by
    have : (P_sh.X k).IsQuasicoherent := inferInstanceAs (tilde (P_mod.X k)).IsQuasicoherent
    exact inferInstanceAs (P_sh.X k ⊗ G).IsQuasicoherent
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    (DerivedCategory.homologyDerivedTensorSingleIsoOfKFlatRes G π_sh n).symm
    (isQuasicoherent_homology_of_terms Q_sh n)

private def restrictHomologyDerivedTensorSingleIso {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [HasDerivedCategory X.Modules] (F G : X.Modules) (n : ℤ) :
    let _ : HasDerivedCategory U.Modules := HasDerivedCategory.standard U.Modules
    (restrictFunctor j).obj
      ((DerivedCategory.homologyFunctor X.Modules n).obj
        (((derivedTensor X).obj ((DerivedCategory.singleFunctor X.Modules 0).obj F)).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj G))) ≅
      (DerivedCategory.homologyFunctor U.Modules n).obj
        (((derivedTensor U).obj
          ((DerivedCategory.singleFunctor U.Modules 0).obj ((restrictFunctor j).obj F))).obj
          ((DerivedCategory.singleFunctor U.Modules 0).obj ((restrictFunctor j).obj G))) := by
  let _ : HasDerivedCategory U.Modules := HasDerivedCategory.standard U.Modules
  let R_j := restrictFunctor j
  have : PreservesColimitsOfSize.{0, 0} R_j :=
    (restrictAdjunction j).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits R_j :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} R_j
  let A : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ :=
    (CochainComplex.singleFunctor X.Modules 0).obj F
  have : A.IsStrictlyLE 0 :=
    inferInstanceAs (((CochainComplex.singleFunctor X.Modules 0).obj F).IsStrictlyLE 0)
  let hres :=
    CochainComplex.exists_quasiIso_isKFlat_sheafOfModules_of_isStrictlyLE (R := X.sheaf) A 0
  let P : CochainComplex X.Modules ℤ := hres.choose
  let π : P ⟶ (CochainComplex.singleFunctor X.Modules 0).obj F := hres.choose_spec.choose
  have : QuasiIso π := hres.choose_spec.choose_spec.choose
  have hP_flat : ∀ i, PreservesFiniteLimits (tensorLeft (P.X i)) :=
    hres.choose_spec.choose_spec.choose_spec.choose
  have : P.IsKFlat := hres.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have : P.IsStrictlyLE 0 := hres.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let P_U : CochainComplex U.Modules ℤ := (R_j.mapHomologicalComplex (.up ℤ)).obj P
  have : P_U.IsStrictlyLE 0 := (CochainComplex.isStrictlyLE_iff P_U 0).2 fun i hi ↦
    R_j.map_isZero (P.isZero_of_isStrictlyLE 0 i hi)
  have (i : ℤ) : PreservesFiniteLimits (tensorLeft (P_U.X i)) := by
    have := hP_flat i; exact preservesFiniteLimits_tensorLeft_restrict_of_isOpenImmersion j (P.X i)
  have : AB5OfSize.{0, 0} U.Modules :=
    AB5OfSize_of_univLE.{0, 0, u, u} (SheafOfModules.{u} U.ringCatSheaf)
  have : P_U.IsKFlat := CochainComplex.isKFlat_of_boundedAbove_flat P_U 0
  have := HomologicalComplex.quasiIso_map_of_preservesHomology π R_j
  let π_U : P_U ⟶ (CochainComplex.singleFunctor U.Modules 0).obj (R_j.obj F) :=
    (R_j.mapHomologicalComplex (.up ℤ)).map π ≫
      ((HomologicalComplex.singleMapHomologicalComplex R_j (.up ℤ) 0).app F).hom
  have : QuasiIso π_U := inferInstance
  let Q_X : CochainComplex X.Modules ℤ := ((tensorRight G).mapHomologicalComplex (.up ℤ)).obj P
  exact R_j.mapIso (DerivedCategory.homologyDerivedTensorSingleIsoOfKFlatRes G π n) ≪≫
    ((Q_X.sc n).mapHomologyIso R_j).symm ≪≫
    (HomologicalComplex.homologyFunctor U.Modules (.up ℤ) n).mapIso
      (mapHomologicalComplexTensorRightIso R_j P G).symm ≪≫
    (DerivedCategory.homologyDerivedTensorSingleIsoOfKFlatRes (R_j.obj G) π_U n).symm

/-- On any scheme `X`, for any two quasi-coherent `𝒪_X`-modules `F` and `G`, every cohomology
sheaf `H^n(F[0] ⊗^L_{𝒪_X} G[0])` (`n : ℤ`) is quasi-coherent. -/
instance isQuasicoherent_homology_derivedTensor_single {X : Scheme.{u}}
    [HasDerivedCategory X.Modules] (F G : X.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]
    (n : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules n).obj
      (((derivedTensor X).obj ((DerivedCategory.singleFunctor X.Modules 0).obj F)).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj G))).IsQuasicoherent := by
  refine (isQuasicoherent_iff_forall_affineOpens _).2 fun U ↦ ?_
  have : IsAffine U.1.toScheme := U.2
  let _ : HasDerivedCategory U.1.toScheme.Modules := HasDerivedCategory.standard _
  let _ : HasDerivedCategory (Spec Γ(U.1.toScheme, ⊤)).Modules := HasDerivedCategory.standard _
  let F_U := (restrictFunctor U.1.ι).obj F; let G_U := (restrictFunctor U.1.ι).obj G
  let jSpec : Spec Γ(U.1.toScheme, ⊤) ⟶ U.1.toScheme := U.1.toScheme.isoSpec.inv
  exact (SheafOfModules.isQuasicoherent U.1.toScheme.ringCatSheaf).prop_of_iso
    (restrictHomologyDerivedTensorSingleIso U.1.ι F G n).symm <|
    (isQuasicoherent_restrict_iff_of_isIso _ jSpec).1 <|
      (SheafOfModules.isQuasicoherent (Spec Γ(U.1.toScheme, ⊤)).ringCatSheaf).prop_of_iso
        (restrictHomologyDerivedTensorSingleIso jSpec F_U G_U n).symm
        (isQuasicoherent_homology_spec_single _ _ n)

/-- On any scheme `X`, for quasi-coherent `F, G : X.Modules`, `F[0] ⊗^L G[0]` lies in `D⁻_QCoh(X)`.
-/
theorem derivedQuasicoherentMinus_derivedTensor_single {X : Scheme.{u}}
    [HasDerivedCategory X.Modules] (F G : X.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent] :
    derivedQuasicoherentMinus X
      (((derivedTensor X).obj ((DerivedCategory.singleFunctor X.Modules 0).obj F)).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj G)) :=
  ⟨fun n ↦ inferInstance, ⟨0, (by
    simpa using isLE_derivedTensor
      ((DerivedCategory.singleFunctor X.Modules 0).obj F)
      ((DerivedCategory.singleFunctor X.Modules 0).obj G) 0 0)⟩⟩

/-- On any scheme `X`, for any two quasi-coherent `𝒪_X`-modules `F` and `G`, every sheaf Tor
object `sheafTor (F[0]) (G[0]) i` (`i : ℤ`) is quasi-coherent. -/
instance isQuasicoherent_sheafTor_single {X : Scheme.{u}} [HasDerivedCategory X.Modules]
    (F G : X.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent] (i : ℤ) :
    (sheafTor ((DerivedCategory.singleFunctor X.Modules 0).obj F)
      ((DerivedCategory.singleFunctor X.Modules 0).obj G) i).IsQuasicoherent := by
  rw [sheafTor_def]; infer_instance

end QuasicoherenceOfSheafTor

section SpecZTorWitness

open TauCeti.AlgebraicGeometry

/-- The torsion quasi-coherent sheaf `(ℤ/2ℤ)~` on `Spec ℤ`. -/
def specZModTwoSheaf : (Spec (CommRingCat.of ℤ)).Modules :=
  tilde (ModuleCat.of (CommRingCat.of ℤ) (ZMod 2))

/-- Unfolding identity for `specZModTwoSheaf`. -/
theorem specZModTwoSheaf_def :
    specZModTwoSheaf = tilde (ModuleCat.of (CommRingCat.of ℤ) (ZMod 2)) := (rfl)

/-- `specZModTwoSheaf` is quasi-coherent on `Spec ℤ`. -/
instance isQuasicoherent_specZModTwoSheaf : specZModTwoSheaf.IsQuasicoherent := by
  dsimp only [specZModTwoSheaf]; infer_instance

private def zmod2MulTwo :
    ModuleCat.of (CommRingCat.of ℤ) ℤ ⟶ ModuleCat.of (CommRingCat.of ℤ) ℤ := (2 : ℕ) • 𝟙 _

private def zmod2Quot :
    ModuleCat.of (CommRingCat.of ℤ) ℤ ⟶ ModuleCat.of (CommRingCat.of ℤ) (ZMod 2) :=
  ModuleCat.ofHom (Int.castRingHom (ZMod 2)).toIntLinearMap

private lemma zmod2MulTwo_comp_quot : zmod2MulTwo ≫ zmod2Quot = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro (x : ℤ)
  change (((2 : ℕ) • x : ℤ) : ZMod 2) = 0
  rw [nsmul_eq_mul, Int.cast_mul, show ((2 : ℕ) : ℤ) = 2 from rfl, Int.cast_ofNat,
    show (2 : ZMod 2) = 0 from rfl, zero_mul]

private lemma zmod2ShortExact :
    (ShortComplex.mk zmod2MulTwo zmod2Quot zmod2MulTwo_comp_quot).ShortExact where
  mono_f := (ModuleCat.mono_iff_injective _).2 fun a b hab ↦ by
    change (2 : ℕ) • (a : ℤ) = (2 : ℕ) • (b : ℤ) at hab; rw [nsmul_eq_mul, nsmul_eq_mul] at hab
    exact mul_left_cancel₀ (by decide : ((2 : ℕ) : ℤ) ≠ 0) hab
  epi_g := (ModuleCat.epi_iff_surjective _).2 fun y ↦
    let y' : ZMod 2 := y; ⟨(y'.val : ℤ), ZMod.natCast_zmod_val y'⟩
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]; intro x hx
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x : ℤ) 2).1 hx
    exact ⟨k, by change (2 : ℕ) • k = x; rw [nsmul_eq_mul]; exact hk.symm⟩

private lemma not_isZero_specZModTwoSheaf : ¬ IsZero specZModTwoSheaf := fun h0 ↦ by
  let ZRing : CommRingCat.{0} := CommRingCat.of ℤ
  let ZMod2Obj : ModuleCat.{0} ZRing := ModuleCat.of ZRing (ZMod 2)
  have hZ2 : IsZero ZMod2Obj := by
    rw [IsZero.iff_id_eq_zero]; apply (tildeEquiv (R := ZRing)).functor.map_injective
    rw [(tildeEquiv (R := ZRing)).functor.map_id, (tildeEquiv (R := ZRing)).functor.map_zero]
    exact ObjectProperty.hom_ext _ (h0.eq_of_src (𝟙 specZModTwoSheaf) 0)
  exact one_ne_zero (ConcreteCategory.congr_hom (hZ2.eq_of_src (𝟙 ZMod2Obj) 0) (1 : ZMod 2))

private def specZTwoTermComplex : CochainComplex (Spec (CommRingCat.of ℤ)).Modules ℤ :=
  CochainComplex.mappingCone ((CochainComplex.singleFunctor (Spec (CommRingCat.of ℤ)).Modules 0).map
    ((tilde.functor (CommRingCat.of ℤ)).map zmod2MulTwo))

private lemma isKFlat_specZTwoTermComplex : specZTwoTermComplex.IsKFlat := by
  let ZRing : CommRingCat.{0} := CommRingCat.of ℤ
  let ZFreeObj : ModuleCat.{0} ZRing := ModuleCat.of ZRing ℤ
  let F_tilde := tilde.functor ZRing
  let Q : ObjectProperty (Spec ZRing).Modules :=
    ObjectProperty.preservesFiniteLimits.inverseImage (curriedTensor (Spec ZRing).Modules)
  have : PreservesFiniteLimits (tensorLeft (F_tilde.obj ZFreeObj)) :=
    Q.prop_of_iso (tildeSelf (R := ZRing)).symm
      (preservesFiniteLimits_of_natIso (MonoidalCategory.leftUnitorNatIso _).symm)
  have := CochainComplex.isKFlat_single_of_flat_of_monoidalClosed (F_tilde.obj ZFreeObj) 0
  dsimp only [specZTwoTermComplex]; infer_instance

/-- Explicit isomorphism `sheafTor (ℱ[0]) (ℱ[0]) 0 ≅ ℱ` for `ℱ = (ℤ/2ℤ)~` on `Spec ℤ`. -/
def sheafTorSpecZModTwoZeroIso [HasDerivedCategory (Spec (CommRingCat.of ℤ)).Modules] :
    sheafTor
      ((DerivedCategory.singleFunctor (Spec (CommRingCat.of ℤ)).Modules 0).obj specZModTwoSheaf)
      ((DerivedCategory.singleFunctor (Spec (CommRingCat.of ℤ)).Modules 0).obj specZModTwoSheaf)
      0 ≅ specZModTwoSheaf := by
  let ZRing : CommRingCat.{0} := CommRingCat.of ℤ
  let ZMod2Obj : ModuleCat.{0} ZRing := ModuleCat.of ZRing (ZMod 2)
  let F_tilde := tilde.functor ZRing; have : F_tilde.Monoidal := tildeMonoidal (R := ZRing)
  let fMul : ZMod 2 →ₗ[ℤ] ZMod 2 →ₗ[ℤ] ZMod 2 := LinearMap.mul ℤ (ZMod 2)
  let eLin : TensorProduct ℤ (ZMod 2) (ZMod 2) ≃ₗ[ℤ] ZMod 2 :=
    { toLinearMap := TensorProduct.lift fMul
      invFun x := (1 : ZMod 2) ⊗ₜ[ℤ] x
      left_inv t := TensorProduct.inductionOn t
        (fun r s ↦ by
          change (1 : ZMod 2) ⊗ₜ[ℤ] (r * s) = r ⊗ₜ[ℤ] s; fin_cases r
          · change (1 : ZMod 2) ⊗ₜ[ℤ] ((0 : ZMod 2) * s) = (0 : ZMod 2) ⊗ₜ[ℤ] s
            rw [zero_mul, TensorProduct.tmul_zero, TensorProduct.zero_tmul]
          · change (1 : ZMod 2) ⊗ₜ[ℤ] ((1 : ZMod 2) * s) = (1 : ZMod 2) ⊗ₜ[ℤ] s; rw [one_mul])
        (fun x y hx hy ↦ by
          change (1 : ZMod 2) ⊗ₜ[ℤ] ((TensorProduct.lift fMul) x) = x at hx
          change (1 : ZMod 2) ⊗ₜ[ℤ] ((TensorProduct.lift fMul) y) = y at hy
          change (1 : ZMod 2) ⊗ₜ[ℤ] ((TensorProduct.lift fMul) (x + y)) = x + y
          rw [_root_.map_add, TensorProduct.tmul_add, hx, hy])
      right_inv x := one_mul x }
  exact sheafTorSingleZeroIso specZModTwoSheaf specZModTwoSheaf ≪≫
    Functor.Monoidal.μIso F_tilde ZMod2Obj ZMod2Obj ≪≫ F_tilde.mapIso eLin.toModuleIso

/-- Explicit isomorphism `sheafTor (ℱ[0]) (ℱ[0]) 1 ≅ ℱ` for `ℱ = (ℤ/2ℤ)~` on `Spec ℤ`. -/
def sheafTorSpecZModTwoOneIso [HasDerivedCategory (Spec (CommRingCat.of ℤ)).Modules] :
    sheafTor
      ((DerivedCategory.singleFunctor (Spec (CommRingCat.of ℤ)).Modules 0).obj specZModTwoSheaf)
      ((DerivedCategory.singleFunctor (Spec (CommRingCat.of ℤ)).Modules 0).obj specZModTwoSheaf)
      1 ≅ specZModTwoSheaf := by
  let ZRing : CommRingCat.{0} := CommRingCat.of ℤ
  let ZFreeObj : ModuleCat.{0} ZRing := ModuleCat.of ZRing ℤ
  let ZMod2Obj : ModuleCat.{0} ZRing := ModuleCat.of ZRing (ZMod 2)
  let F_tilde := tilde.functor ZRing
  have : PreservesFiniteLimits F_tilde := preservesFiniteLimits_tildeFunctor
  have : PreservesColimitsOfSize.{0, 0} F_tilde :=
    (tilde.adjunction (R := ZRing)).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits F_tilde :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} F_tilde
  have : F_tilde.Additive := F_tilde.additive_of_preserves_binary_products
  let S0 := CochainComplex.singleFunctor (Spec ZRing).Modules 0
  let π : specZTwoTermComplex ⟶ S0.obj specZModTwoSheaf :=
    CochainComplex.mappingCone.descShortComplex
      (((ShortComplex.mk zmod2MulTwo zmod2Quot zmod2MulTwo_comp_quot).map F_tilde).map S0)
  have : QuasiIso π := CochainComplex.mappingCone.quasiIso_descShortComplex
    ((zmod2ShortExact.map_of_exact F_tilde).map_of_exact S0)
  have : specZTwoTermComplex.IsKFlat := isKFlat_specZTwoTermComplex
  let L0 := S0.obj (F_tilde.obj ZFreeObj); let φ : L0 ⟶ L0 := S0.map (F_tilde.map zmod2MulTwo)
  have hφ2 : φ = (2 : ℕ) • 𝟙 L0 := by
    dsimp only [φ, L0, zmod2MulTwo]
    rw [F_tilde.map_nsmul, CategoryTheory.Functor.map_id, S0.map_nsmul,
      CategoryTheory.Functor.map_id]
  have h2ℱ : (2 : ℕ) • 𝟙 specZModTwoSheaf = 0 := by
    have h2m : (2 : ℕ) • 𝟙 ZMod2Obj = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro (x : ZMod 2); change (2 : ℕ) • x = 0
      rw [nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
    change (2 : ℕ) • 𝟙 (F_tilde.obj ZMod2Obj) = 0
    rw [← CategoryTheory.Functor.map_id F_tilde, ← F_tilde.map_nsmul, h2m, F_tilde.map_zero]
  let Q_cx := ((tensorRight specZModTwoSheaf).mapHomologicalComplex (.up ℤ)).obj specZTwoTermComplex
  have hQd (i j : ℤ) : Q_cx.d i j = 0 := by
    by_cases hij : (ComplexShape.up ℤ).Rel i j
    · obtain rfl : i + 1 = j := hij
      change ((CochainComplex.mappingCone φ).d i (i + 1)) ▷ specZModTwoSheaf = 0
      have hid := CochainComplex.mappingCone.id_X φ i (i + 1) rfl
      have hdinl := CochainComplex.mappingCone.inl_v_d φ (i + 1) i (i + 2) (by omega) (by omega)
      have hdinr := CochainComplex.mappingCone.inr_f_d φ i (i + 1)
      rw [HomologicalComplex.single_obj_d, zero_comp, sub_zero] at hdinl
      rw [HomologicalComplex.single_obj_d, zero_comp] at hdinr
      have hPd : (CochainComplex.mappingCone φ).d i (i + 1) =
          (CochainComplex.mappingCone.fst φ).1.v i (i + 1) rfl ≫
            φ.f (i + 1) ≫ (CochainComplex.mappingCone.inr φ).f (i + 1) := by
        rw [← Category.id_comp ((CochainComplex.mappingCone φ).d i (i + 1)), ← hid,
          Preadditive.add_comp, Category.assoc, hdinl, Category.assoc, hdinr, comp_zero, add_zero]
      have hφf : φ.f (i + 1) = (2 : ℕ) • 𝟙 (L0.X (i + 1)) := by rw [hφ2]; rfl
      rw [hPd, comp_whiskerRight, comp_whiskerRight, hφf, nsmul_whiskerRight,
        MonoidalCategory.id_whiskerRight, nsmul_id_tensor_eq_zero_of_right h2ℱ, zero_comp,
        comp_zero]
    · exact Q_cx.shape i j hij
  let hPm1 : (CochainComplex.mappingCone φ).X (-1) ≅ F_tilde.obj ZFreeObj :=
    { hom := (CochainComplex.mappingCone.fst φ).1.v (-1) 0 (neg_add_cancel 1)
      inv := (CochainComplex.mappingCone.inl φ).v 0 (-1) (zero_add (-1))
      hom_inv_id := by
        have hid := CochainComplex.mappingCone.id_X φ (-1) 0 (neg_add_cancel 1)
        have hz :=
          HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (F_tilde.obj ZFreeObj) (-1) (by omega)
        have h2 : (CochainComplex.mappingCone.snd φ).v (-1) (-1) (add_zero (-1)) ≫
            (CochainComplex.mappingCone.inr φ).f (-1) = 0 := by
          rw [hz.eq_of_tgt ((CochainComplex.mappingCone.snd φ).v (-1) (-1) _) 0, zero_comp]
        simpa [h2] using hid
      inv_hom_id := CochainComplex.mappingCone.inl_v_fst_v φ 0 (-1) (neg_add_cancel 1) } ≪≫
      HomologicalComplex.singleObjXSelf (.up ℤ) 0 (F_tilde.obj ZFreeObj)
  exact eqToIso (sheafTor_def _ _ 1) ≪≫
    DerivedCategory.homologyDerivedTensorSingleIsoOfKFlatRes specZModTwoSheaf π (-1) ≪≫
    Q_cx.isoHomologyι (-1) 0 (by simp) (hQd (-1) 0) ≪≫
    (Q_cx.pOpcyclesIso (-2) (-1) (by simp) (hQd (-2) (-1))).symm ≪≫
    (tensorRight specZModTwoSheaf).mapIso (hPm1 ≪≫ tildeSelf) ≪≫ λ_ specZModTwoSheaf

/-- Nontriviality of degree-`0` sheaf Tor for `ℱ = (ℤ/2ℤ)~` on `Spec ℤ`. -/
theorem not_isZero_sheafTor_specZModTwoSheaf_zero
    [HasDerivedCategory (Spec (CommRingCat.of ℤ)).Modules] :
    ¬ IsZero (sheafTor
      ((DerivedCategory.singleFunctor (Spec (CommRingCat.of ℤ)).Modules 0).obj specZModTwoSheaf)
      ((DerivedCategory.singleFunctor (Spec (CommRingCat.of ℤ)).Modules 0).obj specZModTwoSheaf)
      0) :=
  fun hz ↦ not_isZero_specZModTwoSheaf (hz.of_iso sheafTorSpecZModTwoZeroIso.symm)

/-- Nontriviality of degree-`1` sheaf Tor for `ℱ = (ℤ/2ℤ)~` on `Spec ℤ`. -/
theorem not_isZero_sheafTor_specZModTwoSheaf_one
    [HasDerivedCategory (Spec (CommRingCat.of ℤ)).Modules] :
    ¬ IsZero (sheafTor
      ((DerivedCategory.singleFunctor (Spec (CommRingCat.of ℤ)).Modules 0).obj specZModTwoSheaf)
      ((DerivedCategory.singleFunctor (Spec (CommRingCat.of ℤ)).Modules 0).obj specZModTwoSheaf)
      1) :=
  fun hz ↦ not_isZero_specZModTwoSheaf (hz.of_iso sheafTorSpecZModTwoOneIso.symm)

/-- Vanishing of first sheaf Tor of the flat structure sheaf `𝒪_{Spec ℤ}` against `(ℤ/2ℤ)~`. -/
theorem isZero_sheafTor_unit_specZModTwoSheaf_one
    [HasDerivedCategory (Spec (CommRingCat.of ℤ)).Modules] :
    IsZero (sheafTor
      ((DerivedCategory.singleFunctor (Spec (CommRingCat.of ℤ)).Modules 0).obj
        (𝟙_ (Spec (CommRingCat.of ℤ)).Modules))
      ((DerivedCategory.singleFunctor (Spec (CommRingCat.of ℤ)).Modules 0).obj specZModTwoSheaf)
      1) := by
  have : PreservesFiniteLimits (tensorLeft (𝟙_ (Spec (CommRingCat.of ℤ)).Modules)) :=
    preservesFiniteLimits_of_natIso (MonoidalCategory.leftUnitorNatIso _).symm
  exact isZero_sheafTor_single_of_flat_of_ne
    (𝟙_ (Spec (CommRingCat.of ℤ)).Modules) specZModTwoSheaf 1 one_ne_zero

/-- For `ℱ = (ℤ/2ℤ)~` on `Spec ℤ`, `ℱ[0] ⊗^L ℱ[0]` belongs to `Dᵇ_QCoh(Spec ℤ)`. -/
theorem derivedQuasicoherentBounded_specZModTwoSheaf_derivedTensor
    [HasDerivedCategory (Spec (CommRingCat.of ℤ)).Modules] :
    derivedQuasicoherentBounded (Spec (CommRingCat.of ℤ))
      (((derivedTensor (Spec (CommRingCat.of ℤ))).obj
        ((DerivedCategory.singleFunctor _ 0).obj specZModTwoSheaf)).obj
        ((DerivedCategory.singleFunctor _ 0).obj specZModTwoSheaf)) := by
  let X := Spec (CommRingCat.of ℤ); let F_tilde := tilde.functor (CommRingCat.of ℤ)
  have : PreservesFiniteLimits F_tilde := preservesFiniteLimits_tildeFunctor
  have : PreservesColimitsOfSize.{0, 0} F_tilde :=
    (tilde.adjunction (R := .of ℤ)).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits F_tilde :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} F_tilde
  have : F_tilde.Additive := F_tilde.additive_of_preserves_binary_products
  let S0 := CochainComplex.singleFunctor X.Modules 0
  let π : specZTwoTermComplex ⟶ S0.obj specZModTwoSheaf :=
    CochainComplex.mappingCone.descShortComplex
      (((ShortComplex.mk zmod2MulTwo zmod2Quot zmod2MulTwo_comp_quot).map F_tilde).map S0)
  have : QuasiIso π := CochainComplex.mappingCone.quasiIso_descShortComplex
    ((zmod2ShortExact.map_of_exact F_tilde).map_of_exact S0)
  have : specZTwoTermComplex.IsKFlat := isKFlat_specZTwoTermComplex
  let Q_cx : CochainComplex X.Modules ℤ :=
    ((tensorRight specZModTwoSheaf).mapHomologicalComplex (.up ℤ)).obj specZTwoTermComplex
  have : Q_cx.IsStrictlyGE (-1) := (CochainComplex.isStrictlyGE_iff Q_cx (-1)).2 fun i hi ↦ by
    have hzP : IsZero (specZTwoTermComplex.X i) := by
      dsimp only [specZTwoTermComplex]; rw [CochainComplex.mappingCone.isZero_X_iff]
      exact ⟨HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ (i + 1) (by omega),
        HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ i (by omega)⟩
    exact (tensorRight specZModTwoSheaf).map_isZero hzP
  have hhm := derivedQuasicoherentMinus_derivedTensor_single (X := X)
    specZModTwoSheaf specZModTwoSheaf
  refine ⟨hhm.1, ⟨-1, (DerivedCategory.isGE_iff _ (-1)).2 fun i hi ↦ ?_⟩, hhm.2⟩
  exact ((CochainComplex.exactAt_of_isGE Q_cx (-1) i hi).isZero_homology).of_iso
    (DerivedCategory.homologyDerivedTensorSingleIsoOfKFlatRes specZModTwoSheaf π i)

end SpecZTorWitness

end AlgebraicGeometry.Scheme.Modules
