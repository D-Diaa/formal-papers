module

public import PaperLib.AlgebraicGeometry.AnalyticSpace.CoherenceTransfer
public import PaperLib.AlgebraicGeometry.Cohomology.SerreGAGA
public import PaperLib.AlgebraicGeometry.DerivedSheaves.WeakSerre
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Stalk
import TauCeti.Topology.Sheaves.Over

/-!
# Coherent Sheaves, Weak Serre Closure, and Abelianity

This module develops the abelian theory of coherent sheaves of `𝒪_Z`-modules on a general
locally ringed space `Z : LocallyRingedSpace.{u}` under standard Lean axioms:

* **Stalkwise exactness criteria and finite-type descent**:
  `epi_of_surjective_moduleStalkMap`, `epi_iff_surjective_moduleStalkMap`,
  `mono_of_injective_moduleStalkMap`, `mono_iff_injective_moduleStalkMap`,
  `isFiniteType_of_iSup_eq_top`, `isFiniteType_of_epi`, and
  `IsCoherent.of_mono_of_isFiniteType`.
* **Weak Serre closure of `Coh(Z)`**: for any `Z : LocallyRingedSpace.{u}`,
  `PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent Z` is closed under kernels
  (`IsCoherent.kernel`, `instIsCoherentKernel`, `instIsClosedUnderKernelsIsCoherent`), cokernels
  (`isCoherent_cokernel_of_isFiniteType`, `instIsCoherentCokernel`,
  `instIsClosedUnderCokernelsIsCoherent`), images (`instIsCoherentImage`), finite products and
  biproducts (`instIsClosedUnderBinaryProductsIsCoherent`,
  `instIsClosedUnderFiniteProductsIsCoherent`, `instIsCoherentBiprod`), and short exact sequences
  (`isFiniteType_X₂_of_shortExact`, `isCoherent_X₂_of_shortExact`,
  `isCoherent_X₁_of_shortExact`, `isCoherent_X₃_of_shortExact`,
  `instIsClosedUnderExtensionsIsCoherent`), forming a weak Serre class
  (`instIsWeakSerreClassIsCoherent`).
* **Abelianity of `CoherentSheaf Z`**:
  `PaperLib.AlgebraicGeometry.LocallyRingedSpace.CoherentSheaf Z` is an abelian category
  (`LocallyRingedSpace.CoherentSheaf.abelian`) whose inclusion into `Z.Modules` preserves finite
  limits and finite colimits (`LocallyRingedSpace.CoherentSheaf.preservesFiniteLimits_ι`,
  `LocallyRingedSpace.CoherentSheaf.preservesFiniteColimits_ι`).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace AlgebraicGeometry

universe u

/-!
## 1. Weak Serre Closure and Abelianity of `CoherentSheaf`
-/

namespace LocallyRingedSpace.Modules

section StalksAndLimits

private def stalkExactFunctor (Z : LocallyRingedSpace.{u}) (x : Z) :
    Z.Modules ⥤ Ab.{u} :=
  SheafOfModules.toSheaf.{u} Z.ringCatSheaf ⋙
    (TopCat.Sheaf.forget Ab.{u} Z.carrier ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x)

private lemma preservesFiniteLimits_stalkExactFunctor
    (Z : LocallyRingedSpace.{u}) (x : Z) :
    PreservesFiniteLimits (stalkExactFunctor Z x) :=
  comp_preservesFiniteLimits _ _

private lemma preservesFiniteColimits_stalkExactFunctor
    (Z : LocallyRingedSpace.{u}) (x : Z) :
    PreservesFiniteColimits (stalkExactFunctor Z x) :=
  @comp_preservesFiniteColimits _ _ _ _ _ _ _ _
    TauCeti.SheafOfModules.preservesFiniteColimits_toSheaf inferInstance

private def stalkExactIso (Z : LocallyRingedSpace.{u}) (x : Z) :
    stalkExactFunctor Z x ≅
      (SheafOfModules.forget Z.ringCatSheaf ⋙
        PresheafOfModules.toPresheaf Z.ringCatSheaf.obj) ⋙
          TopCat.Presheaf.stalkFunctor Ab.{u} x :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (SheafOfModules.toSheafCompSheafToPresheafIso Z.ringCatSheaf)
      (TopCat.Presheaf.stalkFunctor Ab.{u} x)

private lemma surjective_stalkExact_iff {Z : LocallyRingedSpace.{u}} {M N : Z.Modules}
    (φ : M ⟶ N) (x : Z) :
    Function.Surjective ((stalkExactFunctor Z x).map φ) ↔
      Function.Surjective (Z.moduleStalkMap φ x) := by
  let hM := (stalkExactIso Z x).app M
  let hN := (stalkExactIso Z x).app N
  have hnat : (stalkExactFunctor Z x).map φ ≫ hN.hom = hM.hom ≫ Z.moduleStalkMap φ x :=
    (stalkExactIso Z x).hom.naturality φ
  rw [← AddCommGrpCat.epi_iff_surjective, ← AddCommGrpCat.epi_iff_surjective]
  constructor <;> intro h
  · have he : Epi (hM.hom ≫ Z.moduleStalkMap φ x) :=
      hnat ▸ @epi_comp _ _ _ _ _ ((stalkExactFunctor Z x).map φ) h hN.hom inferInstance
    exact @epi_of_epi _ _ _ _ _ hM.hom (Z.moduleStalkMap φ x) he
  · have hE1 : Epi (hM.hom ≫ Z.moduleStalkMap φ x) :=
      @epi_comp _ _ _ _ _ hM.hom inferInstance (Z.moduleStalkMap φ x) h
    have hE2 : Epi (((stalkExactFunctor Z x).map φ ≫ hN.hom) ≫ hN.inv) :=
      @epi_comp _ _ _ _ _ ((stalkExactFunctor Z x).map φ ≫ hN.hom) (hnat.symm ▸ hE1) hN.inv
        inferInstance
    have hfac : ((stalkExactFunctor Z x).map φ ≫ hN.hom) ≫ hN.inv =
        (stalkExactFunctor Z x).map φ := by
      rw [Category.assoc, hN.hom_inv_id, Category.comp_id]
    exact hfac ▸ hE2

private lemma injective_stalkExact_iff {Z : LocallyRingedSpace.{u}} {M N : Z.Modules}
    (φ : M ⟶ N) (x : Z) :
    Function.Injective ((stalkExactFunctor Z x).map φ) ↔
      Function.Injective (Z.moduleStalkMap φ x) := by
  let hM := (stalkExactIso Z x).app M
  let hN := (stalkExactIso Z x).app N
  have hnat : (stalkExactFunctor Z x).map φ ≫ hN.hom = hM.hom ≫ Z.moduleStalkMap φ x :=
    (stalkExactIso Z x).hom.naturality φ
  rw [← AddCommGrpCat.mono_iff_injective, ← AddCommGrpCat.mono_iff_injective]
  constructor <;> intro h
  · have hM1 : Mono ((stalkExactFunctor Z x).map φ ≫ hN.hom) :=
      @mono_comp _ _ _ _ _ ((stalkExactFunctor Z x).map φ) h hN.hom inferInstance
    have hM2 : Mono (hM.inv ≫ ((stalkExactFunctor Z x).map φ ≫ hN.hom)) :=
      @mono_comp _ _ _ _ _ hM.inv inferInstance ((stalkExactFunctor Z x).map φ ≫ hN.hom) hM1
    have hfac : hM.inv ≫ ((stalkExactFunctor Z x).map φ ≫ hN.hom) =
        Z.moduleStalkMap φ x := by
      have h1 : hM.inv ≫ ((stalkExactFunctor Z x).map φ ≫ hN.hom) =
          hM.inv ≫ (hM.hom ≫ Z.moduleStalkMap φ x) := congrArg (hM.inv ≫ ·) hnat
      have h2 := Category.assoc hM.inv hM.hom (Z.moduleStalkMap φ x)
      have h3 : (hM.inv ≫ hM.hom) ≫ Z.moduleStalkMap φ x = Z.moduleStalkMap φ x := by
        have h4 : hM.inv ≫ hM.hom = 𝟙 _ := hM.inv_hom_id
        exact (congrArg (· ≫ Z.moduleStalkMap φ x) h4).trans (Category.id_comp _)
      exact h1.trans (h2.symm.trans h3)
    exact hfac ▸ hM2
  · have hm : Mono ((stalkExactFunctor Z x).map φ ≫ hN.hom) :=
      hnat.symm ▸ @mono_comp _ _ _ _ _ hM.hom inferInstance (Z.moduleStalkMap φ x) h
    exact @mono_of_mono _ _ _ _ _ ((stalkExactFunctor Z x).map φ) hN.hom hm

/-- A morphism of sheaves of `𝒪_Z`-modules is an epimorphism if it induces surjections on
all module stalks. -/
theorem epi_of_surjective_moduleStalkMap {Z : LocallyRingedSpace.{u}} {M N : Z.Modules}
    (φ : M ⟶ N) (h : ∀ x : Z, Function.Surjective (Z.moduleStalkMap φ x)) :
    Epi φ := by
  have hloc : TopCat.Presheaf.IsLocallySurjective
      (((SheafOfModules.toSheaf.{u} Z.ringCatSheaf).map φ).hom) := by
    rw [TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks]
    intro x
    exact (surjective_stalkExact_iff φ x).mpr (h x)
  have hepi : Epi ((SheafOfModules.toSheaf.{u} Z.ringCatSheaf).map φ) :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp hloc
  exact (SheafOfModules.toSheaf.{u} Z.ringCatSheaf).epi_of_epi_map hepi

/-- A morphism of sheaves of `𝒪_Z`-modules is an epimorphism iff it is stalkwise surjective. -/
theorem epi_iff_surjective_moduleStalkMap {Z : LocallyRingedSpace.{u}} {M N : Z.Modules}
    (φ : M ⟶ N) :
    Epi φ ↔ ∀ x : Z, Function.Surjective (Z.moduleStalkMap φ x) :=
  ⟨fun _ x ↦ Z.surjective_moduleStalkMap_of_epi φ x, epi_of_surjective_moduleStalkMap φ⟩

/-- A morphism of sheaves of `𝒪_Z`-modules is a monomorphism if it induces injections on all
module stalks. -/
theorem mono_of_injective_moduleStalkMap {Z : LocallyRingedSpace.{u}} {M N : Z.Modules}
    (φ : M ⟶ N) (h : ∀ x : Z, Function.Injective (Z.moduleStalkMap φ x)) :
    Mono φ := by
  have hstalk : ∀ x : Z,
      Mono ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map
        (((SheafOfModules.toSheaf.{u} Z.ringCatSheaf).map φ).hom)) := fun x ↦
    (AddCommGrpCat.mono_iff_injective _).mpr ((injective_stalkExact_iff φ x).mpr (h x))
  have hmono : Mono ((SheafOfModules.toSheaf.{u} Z.ringCatSheaf).map φ) :=
    (TopCat.Presheaf.mono_iff_stalk_mono _).mpr hstalk
  exact (SheafOfModules.toSheaf.{u} Z.ringCatSheaf).mono_of_mono_map hmono

/-- A morphism of sheaves of `𝒪_Z`-modules is a monomorphism iff it is stalkwise injective. -/
theorem mono_iff_injective_moduleStalkMap {Z : LocallyRingedSpace.{u}} {M N : Z.Modules}
    (φ : M ⟶ N) :
    Mono φ ↔ ∀ x : Z, Function.Injective (Z.moduleStalkMap φ x) := by
  refine ⟨fun _ x ↦ ?_, mono_of_injective_moduleStalkMap φ⟩
  have := preservesFiniteLimits_stalkExactFunctor Z x
  have hmono : Mono ((stalkExactFunctor Z x).map φ) := Functor.map_mono _ φ
  exact (injective_stalkExact_iff φ x).mp ((AddCommGrpCat.mono_iff_injective _).mp hmono)

private lemma moduleStalkMap_comp_apply {Z : LocallyRingedSpace.{u}} {A B C : Z.Modules}
    (f : A ⟶ B) (g : B ⟶ C) (x : Z) (a : Z.moduleStalk A x) :
    Z.moduleStalkMap g x (Z.moduleStalkMap f x a) = Z.moduleStalkMap (f ≫ g) x a := by
  rw [Z.moduleStalkMap_comp]
  rfl

private lemma moduleStalkMap_eq_zero_apply {Z : LocallyRingedSpace.{u}} {A B : Z.Modules}
    {f : A ⟶ B} (hf : f = 0) (x : Z) (a : Z.moduleStalk A x) :
    Z.moduleStalkMap f x a = 0 := by
  subst hf
  rw [Z.moduleStalkMap_zero]
  rfl

private lemma moduleStalkMap_eq_id_apply {Z : LocallyRingedSpace.{u}} {A : Z.Modules}
    {f : A ⟶ A} (hf : f = 𝟙 A) (x : Z) (a : Z.moduleStalk A x) :
    Z.moduleStalkMap f x a = a := by
  subst hf
  rw [Z.moduleStalkMap_id]
  rfl

end StalksAndLimits

section OverAndRestrictHelpers

private lemma isLeftAdjoint_overFunctor (Z : LocallyRingedSpace.{u}) (U : Opens Z.carrier) :
    (SheafOfModules.overFunctor.{u} Z.ringCatSheaf U).IsLeftAdjoint := by
  have hAdj : (restrictFunctor (Z.ofRestrict U.isOpenEmbedding) ⋙
      (overEquiv Z U).inverse).IsLeftAdjoint :=
    ((restrictAdjunction (Z.ofRestrict U.isOpenEmbedding)).comp
      (overEquiv Z U).symm.toAdjunction).isLeftAdjoint
  have e : restrictFunctor (Z.ofRestrict U.isOpenEmbedding) ⋙ (overEquiv Z U).inverse ≅
      SheafOfModules.overFunctor.{u} Z.ringCatSheaf U :=
    (Functor.isoWhiskerRight (overFunctorEquiv Z U).symm (overEquiv Z U).inverse) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (overEquiv Z U).unitIso.symm ≪≫
      (Functor.rightUnitor _).symm
  exact Functor.isLeftAdjoint_of_iso e

private lemma preservesFiniteColimits_overFunctor (Z : LocallyRingedSpace.{u})
    (U : Opens Z.carrier) :
    PreservesFiniteColimits (SheafOfModules.overFunctor.{u} Z.ringCatSheaf U) := by
  have := isLeftAdjoint_overFunctor Z U
  infer_instance

private lemma preservesFiniteLimits_overFunctor (Z : LocallyRingedSpace.{u})
    (U : Opens Z.carrier) :
    PreservesFiniteLimits (SheafOfModules.overFunctor.{u} Z.ringCatSheaf U) := by
  let e : SheafOfModules.overFunctor.{u} Z.ringCatSheaf U ≅
      restrictFunctor (Z.ofRestrict U.isOpenEmbedding) ⋙ (overEquiv Z U).inverse :=
    (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _ (overEquiv Z U).unitIso ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (overFunctorEquiv Z U) (overEquiv Z U).inverse
  have : PreservesFiniteLimits
      (restrictFunctor (Z.ofRestrict U.isOpenEmbedding) ⋙ (overEquiv Z U).inverse) :=
    comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso e.symm

/-- A sheaf of `𝒪_Z`-modules is of finite type if it is of finite type on every piece of an
open cover. -/
theorem isFiniteType_of_iSup_eq_top {Z : LocallyRingedSpace.{u}} (M : Z.Modules)
    {ι : Sort*} (U : ι → Opens Z.carrier) (hU : ⨆ i, U i = ⊤)
    (h : ∀ i, (M.over (U i)).IsFiniteType) :
    M.IsFiniteType := by
  let V : Set.range U → Opens Z.carrier := Subtype.val
  have hVtop : ⨆ v, V v = ⊤ := by rw [← hU]; exact iSup_range' (fun x : Opens Z.carrier ↦ x) U
  have hVcov : (Opens.grothendieckTopology Z.carrier).CoversTop V := by
    intro W x hxW
    have hxtop : x ∈ (⨆ v, V v : Opens Z.carrier) := hVtop.symm ▸ Opens.mem_top x
    obtain ⟨v, hxv⟩ := Opens.mem_iSup.mp hxtop
    refine ⟨W ⊓ V v, homOfLE inf_le_left, ⟨v, ⟨homOfLE inf_le_right⟩⟩, hxW, hxv⟩
  have hVover (v : Set.range U) : (M.over (V v)).IsFiniteType := by
    rcases v with ⟨_, i, rfl⟩
    exact h i
  exact SheafOfModules.IsFiniteType.of_coversTop (R := Z.ringCatSheaf) V hVcov

/-- The image of a finite-type sheaf of `𝒪_Z`-modules under an epimorphism is of finite type. -/
theorem isFiniteType_of_epi {Z : LocallyRingedSpace.{u}} {M N : Z.Modules}
    (p : M ⟶ N) [Epi p] [hM : M.IsFiniteType] :
    N.IsFiniteType := by
  obtain ⟨σ, hσ⟩ := hM.exists_localGeneratorsData
  have hEpi (i : σ.I) : Epi (p.over (σ.X i)) := by
    have := preservesFiniteColimits_overFunctor Z (σ.X i)
    exact (SheafOfModules.overFunctor Z.ringCatSheaf (σ.X i)).map_epi p
  let q : N.LocalGeneratorsData :=
    { I := σ.I
      X := σ.X
      coversTop := σ.coversTop
      generators := fun i ↦
        have : Epi (p.over (σ.X i)) := hEpi i
        (σ.generators i).ofEpi (p.over (σ.X i)) }
  have : q.IsFiniteType :=
    { isFiniteType := fun i ↦
        have : (σ.generators i).IsFiniteType := hσ.isFiniteType i
        have : Epi (p.over (σ.X i)) := hEpi i
        inferInstance }
  exact q.isFiniteType

end OverAndRestrictHelpers

section StalkExactnessAndSections

private lemma exact_moduleStalkMap_of_isKernel {Z : LocallyRingedSpace.{u}}
    {K M N : Z.Modules} (k : K ⟶ M) (f : M ⟶ N) (hk : k ≫ f = 0)
    (hl : IsLimit (KernelFork.ofι k hk)) (x : Z) (m : Z.moduleStalk M x)
    (hm : Z.moduleStalkMap f x m = 0) :
    ∃ u : Z.moduleStalk K x, Z.moduleStalkMap k x u = m := by
  let F := stalkExactFunctor Z x
  have hLim := preservesFiniteLimits_stalkExactFunctor Z x
  let S : ShortComplex Z.Modules := ShortComplex.mk k f hk
  have hEx : (S.map F).Exact :=
    ShortComplex.exact_of_f_is_kernel (S.map F) (KernelFork.mapIsLimit _ hl F)
  let eK := (stalkExactIso Z x).app K
  let eM := (stalkExactIso Z x).app M
  let eN := (stalkExactIso Z x).app N
  have hnatK := (stalkExactIso Z x).hom.naturality k
  have hnatF := (stalkExactIso Z x).hom.naturality f
  let y : F.obj M := eM.inv m
  have hy0 : F.map f y = 0 := by
    have h1 : (F.map f ≫ eN.hom) y = (eM.hom ≫ Z.moduleStalkMap f x) y :=
      ConcreteCategory.congr_hom hnatF y
    have h2 : eN.hom (F.map f y) = Z.moduleStalkMap f x (eM.hom (eM.inv m)) := h1
    have h3 : eM.hom (eM.inv m) = m := ConcreteCategory.congr_hom eM.inv_hom_id m
    rw [h3, hm] at h2
    have h4 : eN.inv (eN.hom (F.map f y)) = eN.inv 0 := congrArg eN.inv h2
    have h5 : eN.inv (eN.hom (F.map f y)) = F.map f y :=
      ConcreteCategory.congr_hom eN.hom_inv_id (F.map f y)
    exact h5.symm.trans (h4.trans (map_zero eN.inv.hom))
  obtain ⟨z, hz⟩ := ((S.map F).ab_exact_iff).mp hEx y hy0
  refine ⟨eK.hom z, ?_⟩
  have h1 : (F.map k ≫ eM.hom) z = (eK.hom ≫ Z.moduleStalkMap k x) z :=
    ConcreteCategory.congr_hom hnatK z
  have h2 : eM.hom (F.map k z) = Z.moduleStalkMap k x (eK.hom z) := h1
  have h3 : eM.hom (eM.inv m) = m := ConcreteCategory.congr_hom eM.inv_hom_id m
  exact h2.symm.trans ((congrArg eM.hom hz).trans h3)

private lemma exact_moduleStalkMap_of_isCokernel {Z : LocallyRingedSpace.{u}}
    {M N Q : Z.Modules} (f : M ⟶ N) (g : N ⟶ Q) (hg : f ≫ g = 0)
    (hc : IsColimit (CokernelCofork.ofπ g hg)) (x : Z) (n : Z.moduleStalk N x)
    (hn : Z.moduleStalkMap g x n = 0) :
    ∃ m : Z.moduleStalk M x, Z.moduleStalkMap f x m = n := by
  let F := stalkExactFunctor Z x
  have hCol := preservesFiniteColimits_stalkExactFunctor Z x
  let S : ShortComplex Z.Modules := ShortComplex.mk f g hg
  have hEx : (S.map F).Exact :=
    ShortComplex.exact_of_g_is_cokernel (S.map F) (CokernelCofork.mapIsColimit _ hc F)
  let eM := (stalkExactIso Z x).app M
  let eN := (stalkExactIso Z x).app N
  let eQ := (stalkExactIso Z x).app Q
  have hnatF := (stalkExactIso Z x).hom.naturality f
  have hnatG := (stalkExactIso Z x).hom.naturality g
  let y : F.obj N := eN.inv n
  have hy0 : F.map g y = 0 := by
    have h1 : (F.map g ≫ eQ.hom) y = (eN.hom ≫ Z.moduleStalkMap g x) y :=
      ConcreteCategory.congr_hom hnatG y
    have h2 : eQ.hom (F.map g y) = Z.moduleStalkMap g x (eN.hom (eN.inv n)) := h1
    have h3 : eN.hom (eN.inv n) = n := ConcreteCategory.congr_hom eN.inv_hom_id n
    rw [h3, hn] at h2
    have h4 : eQ.inv (eQ.hom (F.map g y)) = eQ.inv 0 := congrArg eQ.inv h2
    have h5 : eQ.inv (eQ.hom (F.map g y)) = F.map g y :=
      ConcreteCategory.congr_hom eQ.hom_inv_id (F.map g y)
    exact h5.symm.trans (h4.trans (map_zero eQ.inv.hom))
  obtain ⟨z, hz⟩ := ((S.map F).ab_exact_iff).mp hEx y hy0
  refine ⟨eM.hom z, ?_⟩
  have h1 : (F.map f ≫ eN.hom) z = (eM.hom ≫ Z.moduleStalkMap f x) z :=
    ConcreteCategory.congr_hom hnatF z
  have h2 : eN.hom (F.map f z) = Z.moduleStalkMap f x (eM.hom z) := h1
  have h3 : eN.hom (eN.inv n) = n := ConcreteCategory.congr_hom eN.inv_hom_id n
  exact h2.symm.trans ((congrArg eN.hom hz).trans h3)

private lemma freeMap_inl_comp_sum_elim {C : Type*} [Category* C]
    {J₀ : GrothendieckTopology C} {R : Sheaf J₀ RingCat.{u}}
    [HasWeakSheafify J₀ AddCommGrpCat.{u}] [J₀.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {I J : Type u} {M : SheafOfModules.{u} R} (s₁ : I → M.sections) (s₂ : J → M.sections) :
    SheafOfModules.freeMap Sum.inl ≫
        (SheafOfModules.freeHomEquiv M).symm (Sum.elim s₁ s₂) =
      (SheafOfModules.freeHomEquiv M).symm s₁ := by
  refine CategoryTheory.Limits.Cofan.IsColimit.hom_ext
    (SheafOfModules.isColimitFreeCofan I) _ _ fun i ↦ ?_
  change SheafOfModules.ιFree i ≫ _ = SheafOfModules.ιFree i ≫ _
  rw [← Category.assoc, SheafOfModules.ιFree_freeMap,
    ← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply,
    ← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply]
  simp

private lemma freeMap_inr_comp_sum_elim {C : Type*} [Category* C]
    {J₀ : GrothendieckTopology C} {R : Sheaf J₀ RingCat.{u}}
    [HasWeakSheafify J₀ AddCommGrpCat.{u}] [J₀.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {I J : Type u} {M : SheafOfModules.{u} R} (s₁ : I → M.sections) (s₂ : J → M.sections) :
    SheafOfModules.freeMap Sum.inr ≫
        (SheafOfModules.freeHomEquiv M).symm (Sum.elim s₁ s₂) =
      (SheafOfModules.freeHomEquiv M).symm s₂ := by
  refine CategoryTheory.Limits.Cofan.IsColimit.hom_ext
    (SheafOfModules.isColimitFreeCofan J) _ _ fun j ↦ ?_
  change SheafOfModules.ιFree j ≫ _ = SheafOfModules.ιFree j ≫ _
  rw [← Category.assoc, SheafOfModules.ιFree_freeMap,
    ← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply,
    ← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply]
  simp

private lemma iSup_eq_top_of_coversTop {Z : LocallyRingedSpace.{u}} {ι : Type*}
    {X : ι → Opens Z.carrier} (hX : (Opens.grothendieckTopology Z.carrier).CoversTop X) :
    ⨆ i, X i = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  obtain ⟨V, _, hf, hxV⟩ := hX ⊤ x trivial
  obtain ⟨i, ⟨g⟩⟩ := (Sieve.mem_ofObjects_iff X _).mp hf
  exact Opens.mem_iSup.mpr ⟨i, g.le hxV⟩

end StalkExactnessAndSections

section WeakSerre

private lemma IsCoherent.isFiniteType_kernel' {Z : LocallyRingedSpace.{u}} {M : Z.Modules}
    (hM : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent M)
    (U : Opens Z.carrier) (I : Type u) [Finite I]
    (φ : SheafOfModules.free (R := Z.ringCatSheaf.over U) I ⟶ M.over U) :
    (Limits.kernel φ).IsFiniteType :=
  hM.isFiniteType_kernel U I φ

private lemma IsCoherent.isFiniteType_kernel_of_isLimit {Z : LocallyRingedSpace.{u}}
    {M : Z.Modules}
    (hM : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent M)
    (U : Opens Z.carrier) (I : Type u) [Finite I]
    (φ : SheafOfModules.free (R := Z.ringCatSheaf.over U) I ⟶ M.over U)
    {K : SheafOfModules.{u} (Z.ringCatSheaf.over U)} (k : K ⟶ _) (hk : k ≫ φ = 0)
    (hl : IsLimit (KernelFork.ofι k hk)) :
    K.IsFiniteType :=
  @SheafOfModules.IsFiniteType.of_iso _ _ _ _ _ _
    (Limits.kernel φ) K
    (IsLimit.conePointUniqueUpToIso (limit.isLimit _) hl)
    (hM.isFiniteType_kernel U I φ)

/-- A finite-type submodule of a coherent sheaf of `𝒪_Z`-modules is coherent. -/
theorem IsCoherent.of_mono_of_isFiniteType {Z : LocallyRingedSpace.{u}} {K N : Z.Modules}
    (i : K ⟶ N) [Mono i] [hK : K.IsFiniteType]
    [hN : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent N] :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent K where
  toIsFiniteType := hK
  isFiniteType_kernel U I _ φ := by
    have : PreservesFiniteLimits (SheafOfModules.overFunctor Z.ringCatSheaf U) :=
      preservesFiniteLimits_overFunctor Z U
    have hi : Mono ((SheafOfModules.overFunctor Z.ringCatSheaf U).map i) :=
      Functor.map_mono _ i
    have hK' :
        (Limits.kernel (φ ≫ (SheafOfModules.overFunctor Z.ringCatSheaf U).map i)).IsFiniteType :=
      IsCoherent.isFiniteType_kernel' hN U I _
    exact @SheafOfModules.IsFiniteType.of_iso _ _ _ _ _ _
      (Limits.kernel (φ ≫ (SheafOfModules.overFunctor Z.ringCatSheaf U).map i))
      (Limits.kernel φ)
      (@kernelCompMono _ _ _ _ _ _ φ ((SheafOfModules.overFunctor Z.ringCatSheaf U).map i)
        inferInstance hi)
      hK'

private lemma isFiniteType_of_epi_over {Z : LocallyRingedSpace.{u}} (U : Opens Z.carrier)
    {M N : SheafOfModules.{u} (Z.ringCatSheaf.over U)} (p : M ⟶ N)
    (hp : Epi ((overEquiv Z U).functor.map p))
    (hM : M.IsFiniteType) :
    N.IsFiniteType := by
  let EU := overEquiv Z U
  have h1 : (EU.functor.obj M).IsFiniteType := isFiniteType_overEquiv_functor Z U M
  have h2 : (EU.functor.obj N).IsFiniteType :=
    @isFiniteType_of_epi (Z.restrict U.isOpenEmbedding) _ _ (EU.functor.map p) hp h1
  have : ((EU.functor ⋙ EU.inverse).obj N).IsFiniteType :=
    isFiniteType_overEquiv_inverse Z U (EU.functor.obj N)
  exact SheafOfModules.IsFiniteType.of_iso (R := Z.ringCatSheaf.over U) (EU.unitIso.app N).symm

private lemma preservesFiniteColimits_restrictFunctor {Y Z : LocallyRingedSpace.{u}} (j : Y ⟶ Z)
    [LocallyRingedSpace.IsOpenImmersion j] :
    PreservesFiniteColimits (restrictFunctor j) := by
  have : (restrictFunctor j).IsLeftAdjoint := (restrictAdjunction j).isLeftAdjoint
  infer_instance

private lemma exists_local_lift_of_epi {Z : LocallyRingedSpace.{u}} {A B : Z.Modules}
    (p : A ⟶ B) [Epi p] {U₀ : Opens Z.carrier} (x : Z) (hx₀ : x ∈ U₀)
    (s : B.val.obj (op U₀)) :
    ∃ (W : Opens Z.carrier) (_ : x ∈ W) (hWU : W ≤ U₀) (a : A.val.obj (op W)),
      p.val.app (op W) a = B.val.map (homOfLE hWU).op s := by
  obtain ⟨t, ht⟩ := Z.surjective_moduleStalkMap_of_epi p x ((modulePresheaf B).germ U₀ x hx₀ s)
  obtain ⟨V, hxV, a₀, ha₀⟩ := (modulePresheaf A).exists_germ_eq t
  have hgerm : (modulePresheaf B).germ V x hxV ((moduleHomPresheaf p).app (op V) a₀) =
      (modulePresheaf B).germ U₀ x hx₀ s := by
    have hg : (modulePresheaf B).germ V x hxV ((moduleHomPresheaf p).app (op V) a₀) =
        Z.moduleStalkMap p x ((modulePresheaf A).germ V x hxV a₀) :=
      (TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV (moduleHomPresheaf p) a₀).symm
    rw [hg, ha₀, ht]
  obtain ⟨W, hxW, hWV, hWU, hEq⟩ := (modulePresheaf B).germ_eq x hxV hx₀ _ _ hgerm
  refine ⟨W, hxW, hWU.le, A.val.map hWV.op a₀, ?_⟩
  change B.val.map hWV.op (p.val.app (op V) a₀) = B.val.map hWU.op s at hEq
  exact (PresheafOfModules.naturality_apply p.val hWV.op a₀).trans hEq

private lemma exists_open_le_iInter {Z : LocallyRingedSpace.{u}} {ι : Type u} [Finite ι]
    {U₀ V₀ : Opens Z.carrier} {W_i : ι → Opens Z.carrier} {x : Z}
    (hxU : x ∈ U₀) (hxV : x ∈ V₀) (hxW : ∀ i, x ∈ W_i i) :
    ∃ (W : Opens Z.carrier) (_ : x ∈ W) (_ : W ≤ U₀) (_ : W ≤ V₀), ∀ i, W ≤ W_i i :=
  ⟨(U₀ ⊓ V₀) ⊓ ⟨⋂ i, (W_i i : Set Z.carrier), isOpen_iInter_of_finite fun i ↦ (W_i i).isOpen⟩,
    ⟨⟨hxU, hxV⟩, Set.mem_iInter.mpr hxW⟩, le_trans inf_le_left inf_le_left,
    le_trans inf_le_left inf_le_right, fun i _ hmem ↦ Set.mem_iInter.mp hmem.2 i⟩

private lemma exists_local_lift_family_of_epi {Z : LocallyRingedSpace.{u}} {A B : Z.Modules}
    (p : A ⟶ B) [Epi p] {U₀ V₀ : Opens Z.carrier} (x : Z) (hxU : x ∈ U₀) (hxV : x ∈ V₀)
    {ι : Type u} [Finite ι] (s : ι → B.val.obj (op U₀)) :
    ∃ (W : Opens Z.carrier) (_ : x ∈ W) (hWU : W ≤ U₀) (_ : W ≤ V₀) (a : ι → A.val.obj (op W)),
      ∀ i, p.val.app (op W) (a i) = B.val.map (homOfLE hWU).op (s i) := by
  have hlift (i : ι) := exists_local_lift_of_epi p x hxU (s i)
  choose W_i hxW_i hWU_i a₀ ha₀ using hlift
  obtain ⟨W, hxW, hWU, hWV, hWWi⟩ := exists_open_le_iInter hxU hxV hxW_i
  refine ⟨W, hxW, hWU, hWV, fun i ↦ A.val.map (homOfLE (hWWi i)).op (a₀ i), fun i ↦ ?_⟩
  have h1 := PresheafOfModules.naturality_apply p.val (homOfLE (hWWi i)).op (a₀ i)
  have h2 := congrArg (B.val.map (homOfLE (hWWi i)).op) (ha₀ i)
  have h3 := (B.val.map_comp_apply (homOfLE (hWU_i i)).op (homOfLE (hWWi i)).op (s i)).symm
  have h4 := B.val.congr_map_apply
    (f := (homOfLE (hWU_i i)).op ≫ (homOfLE (hWWi i)).op) (g := (homOfLE hWU).op)
    (Subsingleton.elim _ _) (s i)
  exact h1.trans (h2.trans (h3.trans h4))

private lemma ιFree_comp_eqToHom {C : Type*} [Category* C] {J₀ : GrothendieckTopology C}
    {R : Sheaf J₀ RingCat.{u}} [HasWeakSheafify J₀ AddCommGrpCat.{u}]
    [J₀.WEqualsLocallyBijective AddCommGrpCat.{u}] {I₁ I₂ : Type u} (h : I₁ = I₂) (j : I₁) :
    SheafOfModules.ιFree (R := R) j ≫ eqToHom (congrArg SheafOfModules.free h) =
      SheafOfModules.ιFree (cast h j) := by
  subst h
  simp

private lemma freeHom_over_top_eq {Z : LocallyRingedSpace.{u}} (W : Opens Z.carrier)
    {A B : Z.Modules} (p : A ⟶ B) {I : Type u}
    (φ : SheafOfModules.free (R := Z.ringCatSheaf) I ⟶ B)
    (a : I → A.val.obj (op W))
    (ha : ∀ i, p.val.app (op W) (a i) =
      B.val.map (homOfLE le_top).op ((B.freeHomEquiv φ i).eval (op ⊤))) :
    let F := SheafOfModules.overFunctor.{u} Z.ringCatSheaf W
    have := isLeftAdjoint_overFunctor Z W
    let eFree : SheafOfModules.free (R := Z.ringCatSheaf.over W) I ≅
        (SheafOfModules.free (R := Z.ringCatSheaf) I).over W :=
      SheafOfModules.mapFreeIso F I (Iso.refl _)
    let α : SheafOfModules.free (R := Z.ringCatSheaf.over W) I ⟶ A.over W :=
      (SheafOfModules.freeHomEquiv _).symm fun i ↦ (A.overSectionsEquiv W).symm (a i)
    α ≫ F.map p = eFree.hom ≫ F.map φ := by
  intro F _ eFree α
  refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan I) _ _ fun i ↦ ?_
  change SheafOfModules.ιFree i ≫ α ≫ F.map p = SheafOfModules.ιFree i ≫ eFree.hom ≫ F.map φ
  have hL : SheafOfModules.ιFree i ≫ α ≫ F.map p =
      (A.over W).unitHomEquiv.symm ((A.overSectionsEquiv W).symm (a i)) ≫ F.map p := by
    rw [← Category.assoc, ← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply,
      Equiv.apply_symm_apply]
  have hR : SheafOfModules.ιFree i ≫ eFree.hom ≫ F.map φ =
      F.map (B.unitHomEquiv.symm (B.freeHomEquiv φ i)) := by
    dsimp only [eFree]
    rw [← Category.assoc, SheafOfModules.ιFree_mapFreeIso_hom F I (Iso.refl _) i,
      Category.assoc, ← F.map_comp, ← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply]
    exact Category.id_comp _
  rw [hL, hR]
  refine SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun Y ↦
    ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_
  let rW : (Z.ringCatSheaf.over W).obj.obj Y := r
  let r' : Z.ringCatSheaf.obj.obj (op Y.unop.left) := r
  have hL1 : ((A.over W).unitHomEquiv.symm ((A.overSectionsEquiv W).symm (a i))).val.app Y rW =
      rW • ((A.overSectionsEquiv W).symm (a i)).eval Y :=
    TauCeti.SheafOfModules.unitHomEquiv_symm_val_app _ Y rW
  have hneval : ((A.overSectionsEquiv W).symm (a i)).eval Y = A.val.map Y.unop.hom.op (a i) :=
    SheafOfModules.overSectionsEquiv_symm_apply_eval A W (a i) Y.unop
  have hnat : ((F.map p).val.app Y) (A.val.map Y.unop.hom.op (a i)) =
      B.val.map Y.unop.hom.op (p.val.app (op W) (a i)) :=
    PresheafOfModules.naturality_apply p.val Y.unop.hom.op (a i)
  have h1 : B.val.map Y.unop.hom.op
      (B.val.map (homOfLE le_top).op ((B.freeHomEquiv φ i).eval (op ⊤))) =
      ((B.freeHomEquiv φ i).eval (op Y.unop.left)) := by
    rw [← B.val.map_comp_apply, B.val.congr_map_apply (Subsingleton.elim _ _)]
    exact (B.freeHomEquiv φ i).property (homOfLE le_top).op
  have hR1 : (B.unitHomEquiv.symm (B.freeHomEquiv φ i)).val.app (op Y.unop.left) r =
      r' • ((B.freeHomEquiv φ i).eval (op Y.unop.left)) :=
    TauCeti.SheafOfModules.unitHomEquiv_symm_val_app (B.freeHomEquiv φ i) (op Y.unop.left) r'
  change (F.map p).val.app Y
      (((A.over W).unitHomEquiv.symm ((A.overSectionsEquiv W).symm (a i))).val.app Y rW) =
    (B.unitHomEquiv.symm (B.freeHomEquiv φ i)).val.app (op Y.unop.left) r
  rw [hL1, map_smul, hneval, hnat, ha i, h1, hR1]
  rfl

private lemma freeHom_over_restrict_eq {Z : LocallyRingedSpace.{u}} {W U₀ : Opens Z.carrier}
    (hWU : W ≤ U₀) {A B : Z.Modules} (p : A ⟶ B)
    (G : (B.over U₀).GeneratingSections)
    (a : (G.restrict.{u, u, u} (homOfLE hWU)).I → A.val.obj (op W))
    (ha : ∀ i, p.val.app (op W) (a i) =
      B.val.map (homOfLE hWU).op ((B.overSectionsEquiv U₀)
        (G.s (cast (SheafOfModules.GeneratingSections.restrict_I G (homOfLE hWU)) i)))) :
    let G' := G.restrict (homOfLE hWU)
    let α : SheafOfModules.free (R := Z.ringCatSheaf.over W) G'.I ⟶ A.over W :=
      (SheafOfModules.freeHomEquiv _).symm fun i ↦ (A.overSectionsEquiv W).symm (a i)
    α ≫ (SheafOfModules.overFunctor.{u} Z.ringCatSheaf W).map p = G'.π := by
  intro G' α
  have eI : G'.I = G.I := SheafOfModules.GeneratingSections.restrict_I G (homOfLE hWU)
  rw [← cancel_epi (eqToHom (congrArg
    (SheafOfModules.free (R := Z.ringCatSheaf.over W)) eI.symm))]
  refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan G.I) _ _ fun j ↦ ?_
  let F := SheafOfModules.overFunctor.{u} Z.ringCatSheaf W
  change SheafOfModules.ιFree j ≫
      eqToHom (congrArg (SheafOfModules.free (R := Z.ringCatSheaf.over W)) eI.symm) ≫
        (α ≫ F.map p) =
    SheafOfModules.ιFree j ≫
      eqToHom (congrArg (SheafOfModules.free (R := Z.ringCatSheaf.over W)) eI.symm) ≫ G'.π
  have hL : SheafOfModules.ιFree j ≫
      eqToHom (congrArg (SheafOfModules.free (R := Z.ringCatSheaf.over W)) eI.symm) ≫
        (α ≫ F.map p) =
      (A.over W).unitHomEquiv.symm ((A.overSectionsEquiv W).symm (a (cast eI.symm j))) ≫
        F.map p := by
    rw [← Category.assoc, ιFree_comp_eqToHom eI.symm j, ← Category.assoc,
      ← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply, Equiv.apply_symm_apply]
  have hπ : eqToHom (congrArg (SheafOfModules.free (R := Z.ringCatSheaf.over W)) eI.symm) ≫
      G'.π =
      ((SheafOfModules.mapFreeIso (SheafOfModules.overMap Z.ringCatSheaf (homOfLE hWU)) G.I
        (SheafOfModules.overMapUnitIso (homOfLE hWU)).symm).hom ≫
        (SheafOfModules.overMap Z.ringCatSheaf (homOfLE hWU)).map G.π) ≫
        ((SheafOfModules.overFunctorMap Z.ringCatSheaf (homOfLE hWU)).app B).hom :=
    SheafOfModules.GeneratingSections.restrict_π G (homOfLE hWU)
  have hR : SheafOfModules.ιFree j ≫
      eqToHom (congrArg (SheafOfModules.free (R := Z.ringCatSheaf.over W)) eI.symm) ≫
        G'.π =
      (SheafOfModules.overMapUnitIso (R := Z.ringCatSheaf) (homOfLE hWU)).symm.hom ≫
        (SheafOfModules.overMap Z.ringCatSheaf (homOfLE hWU)).map
          ((B.over U₀).unitHomEquiv.symm (G.s j)) ≫
        ((SheafOfModules.overFunctorMap Z.ringCatSheaf (homOfLE hWU)).app B).hom := by
    rw [hπ, ← Category.assoc, ← Category.assoc,
      SheafOfModules.ιFree_mapFreeIso_hom (SheafOfModules.overMap Z.ringCatSheaf (homOfLE hWU))
        G.I (SheafOfModules.overMapUnitIso (homOfLE hWU)).symm j,
      Category.assoc, Category.assoc, ← Functor.map_comp_assoc,
      ← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply, Equiv.apply_symm_apply]
  rw [hL, hR]
  refine SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun Y ↦
    ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_
  let rW : (Z.ringCatSheaf.over W).obj.obj Y := r
  let rU₀ : (Z.ringCatSheaf.over U₀).obj.obj (op ((Over.map (homOfLE hWU)).obj Y.unop)) := r
  have hL1 : ((A.over W).unitHomEquiv.symm
      ((A.overSectionsEquiv W).symm (a (cast eI.symm j)))).val.app Y rW =
      rW • ((A.overSectionsEquiv W).symm (a (cast eI.symm j))).eval Y :=
    TauCeti.SheafOfModules.unitHomEquiv_symm_val_app _ Y rW
  have hneval : ((A.overSectionsEquiv W).symm (a (cast eI.symm j))).eval Y =
      A.val.map Y.unop.hom.op (a (cast eI.symm j)) :=
    SheafOfModules.overSectionsEquiv_symm_apply_eval A W (a (cast eI.symm j)) Y.unop
  have hnat : ((F.map p).val.app Y) (A.val.map Y.unop.hom.op (a (cast eI.symm j))) =
      B.val.map Y.unop.hom.op (p.val.app (op W) (a (cast eI.symm j))) :=
    PresheafOfModules.naturality_apply p.val Y.unop.hom.op _
  have hcast : cast eI (cast eI.symm j) = j := by rw [cast_cast, cast_eq]
  have hR1 : ((SheafOfModules.overMapUnitIso (R := Z.ringCatSheaf)
      (homOfLE hWU)).symm.hom.val.app Y r) = rU₀ := rfl
  have hR2 : ((SheafOfModules.overMap Z.ringCatSheaf (homOfLE hWU)).map
      ((B.over U₀).unitHomEquiv.symm (G.s j))).val.app Y rU₀ =
      rU₀ • ((G.s j).eval (op ((Over.map (homOfLE hWU)).obj Y.unop))) :=
    TauCeti.SheafOfModules.unitHomEquiv_symm_val_app _ _ rU₀
  have hsec : G.s j = (B.overSectionsEquiv U₀).symm ((B.overSectionsEquiv U₀) (G.s j)) :=
    ((B.overSectionsEquiv U₀).symm_apply_apply _).symm
  have hs_eval : (G.s j).eval (op ((Over.map (homOfLE hWU)).obj Y.unop)) =
      B.val.map (Y.unop.hom ≫ homOfLE hWU).op ((B.overSectionsEquiv U₀) (G.s j)) :=
    (congrArg (fun s ↦ s.eval (op ((Over.map (homOfLE hWU)).obj Y.unop))) hsec).trans <|
      SheafOfModules.overSectionsEquiv_symm_apply_eval B U₀
        ((B.overSectionsEquiv U₀) (G.s j)) ((Over.map (homOfLE hWU)).obj Y.unop)
  change (F.map p).val.app Y (((A.over W).unitHomEquiv.symm _).val.app Y rW) =
    ((SheafOfModules.overFunctorMap Z.ringCatSheaf (homOfLE hWU)).app B).hom.val.app Y
      (((SheafOfModules.overMap Z.ringCatSheaf (homOfLE hWU)).map
        ((B.over U₀).unitHomEquiv.symm (G.s j))).val.app Y
          ((SheafOfModules.overMapUnitIso (R := Z.ringCatSheaf)
            (homOfLE hWU)).symm.hom.val.app Y r))
  rw [hL1, map_smul, hneval, hnat, ha (cast eI.symm j), hcast, hR1, hR2, hs_eval,
    ← B.val.map_comp_apply]
  have hmap := B.val.congr_map_apply
    (f := (homOfLE hWU).op ≫ Y.unop.hom.op) (g := (Y.unop.hom ≫ homOfLE hWU).op)
    (Subsingleton.elim _ _) ((B.overSectionsEquiv U₀) (G.s j))
  rw [hmap]
  rfl

private lemma epi_of_cokernel_diag_stalk {Y : LocallyRingedSpace.{u}}
    {FI FJ FIJ M N Q Kψ Kφ : Y.Modules}
    (f : M ⟶ N) (π : N ⟶ Q) (hfπ : f ≫ π = 0) (hcok : IsColimit (CokernelCofork.ofπ π hfπ))
    (p_M : FJ ⟶ M) [Epi p_M] (α : FI ⟶ N) (φ' : FI ⟶ Q) (hα : α ≫ π = φ')
    (ψ : FIJ ⟶ N) (proj : FIJ ⟶ FI) (inl : FI ⟶ FIJ) (inr : FJ ⟶ FIJ)
    (hψL : inl ≫ ψ = α) (hψR : inr ≫ ψ = p_M ≫ f)
    (hprojL : inl ≫ proj = 𝟙 FI) (hprojR : inr ≫ proj = 0)
    (kφ : Kφ ⟶ FI) [Mono kφ] (hkφ : kφ ≫ φ' = 0)
    (kψ : Kψ ⟶ FIJ) (hkψ : kψ ≫ ψ = 0) (hlψ : IsLimit (KernelFork.ofι kψ hkψ))
    (q : Kψ ⟶ Kφ) (hq : q ≫ kφ = kψ ≫ proj) :
    Epi q := by
  refine epi_of_surjective_moduleStalkMap q fun y k ↦ ?_
  let u := Y.moduleStalkMap kφ y k
  have hu0 : Y.moduleStalkMap φ' y u = 0 := by
    dsimp only [u]
    rw [moduleStalkMap_comp_apply]
    exact moduleStalkMap_eq_zero_apply hkφ y k
  let v := Y.moduleStalkMap α y u
  have hv0 : Y.moduleStalkMap π y v = 0 := by
    dsimp only [v]
    rw [moduleStalkMap_comp_apply, hα]
    exact hu0
  obtain ⟨m, hm⟩ := exact_moduleStalkMap_of_isCokernel f π hfπ hcok y v hv0
  obtain ⟨j, hj⟩ := Y.surjective_moduleStalkMap_of_epi p_M y m
  let w := Y.moduleStalkMap inl y u - Y.moduleStalkMap inr y j
  have hw0 : Y.moduleStalkMap ψ y w = 0 := by
    dsimp only [w]
    rw [map_sub, moduleStalkMap_comp_apply inl ψ, moduleStalkMap_comp_apply inr ψ, hψL, hψR,
      ← moduleStalkMap_comp_apply p_M f, hj, hm, sub_self]
  obtain ⟨z, hz⟩ := exact_moduleStalkMap_of_isKernel kψ ψ hkψ hlψ y w hw0
  refine ⟨z, ?_⟩
  apply (mono_iff_injective_moduleStalkMap kφ).mp inferInstance y
  rw [moduleStalkMap_comp_apply q kφ, hq, ← moduleStalkMap_comp_apply kψ proj, hz]
  dsimp only [w]
  rw [map_sub, moduleStalkMap_comp_apply inl proj, moduleStalkMap_comp_apply inr proj,
    moduleStalkMap_eq_id_apply hprojL, moduleStalkMap_eq_zero_apply hprojR, sub_zero]

private lemma epi_kernel_lift_of_cokernel_diag {Z : LocallyRingedSpace.{u}}
    (W : Opens Z.carrier) {M N : Z.Modules} (f : M ⟶ N)
    {I J : Type u}
    (p_M : SheafOfModules.free (R := Z.ringCatSheaf.over W) J ⟶ M.over W) [Epi p_M]
    (α : SheafOfModules.free (R := Z.ringCatSheaf.over W) I ⟶ N.over W)
    (φ' : SheafOfModules.free (R := Z.ringCatSheaf.over W) I ⟶ (cokernel f).over W)
    (hα_comm : α ≫ (SheafOfModules.overFunctor.{u} Z.ringCatSheaf W).map (cokernel.π f) = φ')
    (ψ : SheafOfModules.free (R := Z.ringCatSheaf.over W) (I ⊕ J) ⟶ N.over W)
    (proj : SheafOfModules.free (R := Z.ringCatSheaf.over W) (I ⊕ J) ⟶
      SheafOfModules.free (R := Z.ringCatSheaf.over W) I)
    (hψL : SheafOfModules.freeMap Sum.inl ≫ ψ = α)
    (hψR : SheafOfModules.freeMap Sum.inr ≫ ψ = p_M ≫ f.over W)
    (hprojL : SheafOfModules.freeMap Sum.inl ≫ proj = 𝟙 _)
    (hprojR : SheafOfModules.freeMap Sum.inr ≫ proj = 0)
    (hq_cond : (kernel.ι ψ ≫ proj) ≫ φ' = 0) :
    Epi ((overEquiv Z W).functor.map (kernel.lift φ' (kernel.ι ψ ≫ proj) hq_cond)) := by
  let F := SheafOfModules.overFunctor.{u} Z.ringCatSheaf W
  let q : Limits.kernel ψ ⟶ Limits.kernel φ' := kernel.lift φ' (kernel.ι ψ ≫ proj) hq_cond
  let EW := overEquiv Z W
  have : PreservesFiniteColimits F := preservesFiniteColimits_overFunctor Z W
  have : Epi (EW.functor.map p_M) := Functor.map_epi EW.functor p_M
  have : Mono (EW.functor.map (kernel.ι φ')) := Functor.map_mono EW.functor (kernel.ι φ')
  have hfπ : EW.functor.map (F.map f) ≫ EW.functor.map (F.map (cokernel.π f)) = 0 :=
    (EW.functor.map_comp _ _).symm.trans <|
      (congrArg EW.functor.map
        ((F.map_comp _ _).symm.trans <|
          (congrArg F.map (cokernel.condition f)).trans (F.map_zero _ _))).trans
        (EW.functor.map_zero _ _)
  have hcokF := CokernelCofork.mapIsColimit _ (cokernelIsCokernel f) F
  let hcok : IsColimit (CokernelCofork.ofπ (EW.functor.map (F.map (cokernel.π f))) hfπ) :=
    CokernelCofork.mapIsColimit
      ((CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f)).map F)
      hcokF EW.functor
  have hα' : EW.functor.map α ≫ EW.functor.map (F.map (cokernel.π f)) = EW.functor.map φ' :=
    (EW.functor.map_comp _ _).symm.trans (congrArg EW.functor.map hα_comm)
  have hψL' : EW.functor.map (SheafOfModules.freeMap (R := Z.ringCatSheaf.over W) Sum.inl) ≫
      EW.functor.map ψ = EW.functor.map α :=
    (EW.functor.map_comp _ _).symm.trans (congrArg EW.functor.map hψL)
  have hψR' : EW.functor.map (SheafOfModules.freeMap (R := Z.ringCatSheaf.over W) Sum.inr) ≫
      EW.functor.map ψ = EW.functor.map p_M ≫ EW.functor.map (F.map f) :=
    (EW.functor.map_comp _ _).symm.trans <|
      (congrArg EW.functor.map hψR).trans (EW.functor.map_comp _ _)
  have hprojL' : EW.functor.map (SheafOfModules.freeMap (R := Z.ringCatSheaf.over W) Sum.inl) ≫
      EW.functor.map proj = 𝟙 _ :=
    (EW.functor.map_comp _ _).symm.trans <|
      (congrArg EW.functor.map hprojL).trans (EW.functor.map_id _)
  have hprojR' : EW.functor.map (SheafOfModules.freeMap (R := Z.ringCatSheaf.over W) Sum.inr) ≫
      EW.functor.map proj = 0 :=
    (EW.functor.map_comp _ _).symm.trans <|
      (congrArg EW.functor.map hprojR).trans (EW.functor.map_zero _ _)
  have hkφ : EW.functor.map (kernel.ι φ') ≫ EW.functor.map φ' = 0 :=
    (EW.functor.map_comp _ _).symm.trans <|
      (congrArg EW.functor.map (kernel.condition φ')).trans (EW.functor.map_zero _ _)
  have hkψ : EW.functor.map (kernel.ι ψ) ≫ EW.functor.map ψ = 0 :=
    (EW.functor.map_comp _ _).symm.trans <|
      (congrArg EW.functor.map (kernel.condition ψ)).trans (EW.functor.map_zero _ _)
  have hq' : EW.functor.map q ≫ EW.functor.map (kernel.ι φ') =
      EW.functor.map (kernel.ι ψ) ≫ EW.functor.map proj :=
    (EW.functor.map_comp _ _).symm.trans <|
      (congrArg EW.functor.map (kernel.lift_ι _ _ _)).trans (EW.functor.map_comp _ _)
  exact epi_of_cokernel_diag_stalk (EW.functor.map (F.map f))
    (EW.functor.map (F.map (cokernel.π f))) hfπ hcok (EW.functor.map p_M) (EW.functor.map α)
    (EW.functor.map φ') hα' (EW.functor.map ψ) (EW.functor.map proj)
    (EW.functor.map (SheafOfModules.freeMap (R := Z.ringCatSheaf.over W) Sum.inl))
    (EW.functor.map (SheafOfModules.freeMap (R := Z.ringCatSheaf.over W) Sum.inr))
    hψL' hψR' hprojL' hprojR' (EW.functor.map (kernel.ι φ')) hkφ
    (EW.functor.map (kernel.ι ψ)) hkψ (KernelFork.mapIsLimit _ (kernelIsKernel ψ) EW.functor)
    (EW.functor.map q) hq'

private lemma exists_cokernel_diag_sum {Z : LocallyRingedSpace.{u}}
    (W : Opens Z.carrier) {M N : Z.Modules} (f : M ⟶ N)
    {I J : Type u}
    (p_M : SheafOfModules.free (R := Z.ringCatSheaf.over W) J ⟶ M.over W)
    (α : SheafOfModules.free (R := Z.ringCatSheaf.over W) I ⟶ N.over W)
    (φ' : SheafOfModules.free (R := Z.ringCatSheaf.over W) I ⟶ (cokernel f).over W)
    (hα_comm : α ≫ (SheafOfModules.overFunctor.{u} Z.ringCatSheaf W).map (cokernel.π f) = φ') :
    ∃ (ψ : SheafOfModules.free (R := Z.ringCatSheaf.over W) (I ⊕ J) ⟶ N.over W)
      (proj : SheafOfModules.free (R := Z.ringCatSheaf.over W) (I ⊕ J) ⟶
        SheafOfModules.free (R := Z.ringCatSheaf.over W) I),
      SheafOfModules.freeMap Sum.inl ≫ ψ = α ∧
      SheafOfModules.freeMap Sum.inr ≫ ψ = p_M ≫ f.over W ∧
      SheafOfModules.freeMap Sum.inl ≫ proj = 𝟙 _ ∧
      SheafOfModules.freeMap Sum.inr ≫ proj = 0 ∧
      proj ≫ φ' = ψ ≫ (SheafOfModules.overFunctor.{u} Z.ringCatSheaf W).map (cokernel.π f) := by
  let F := SheafOfModules.overFunctor.{u} Z.ringCatSheaf W
  let ψ : SheafOfModules.free (R := Z.ringCatSheaf.over W) (I ⊕ J) ⟶ N.over W :=
    (SheafOfModules.freeHomEquiv _).symm
      (Sum.elim (SheafOfModules.freeHomEquiv _ α) (SheafOfModules.freeHomEquiv _ (p_M ≫ f.over W)))
  have hψL : SheafOfModules.freeMap Sum.inl ≫ ψ = α :=
    (freeMap_inl_comp_sum_elim _ _).trans ((SheafOfModules.freeHomEquiv _).left_inv α)
  have hψR : SheafOfModules.freeMap Sum.inr ≫ ψ = p_M ≫ f.over W :=
    (freeMap_inr_comp_sum_elim _ _).trans ((SheafOfModules.freeHomEquiv _).left_inv _)
  let zeroSec : (SheafOfModules.free (R := Z.ringCatSheaf.over W) I).sections :=
    PresheafOfModules.sectionsMk (fun _ ↦ 0) (fun {_ _} _ ↦ map_zero _)
  let proj : SheafOfModules.free (R := Z.ringCatSheaf.over W) (I ⊕ J) ⟶
      SheafOfModules.free (R := Z.ringCatSheaf.over W) I :=
    (SheafOfModules.freeHomEquiv _).symm
      (Sum.elim (SheafOfModules.freeSection (R := Z.ringCatSheaf.over W)) fun _ ↦ zeroSec)
  have hprojL : SheafOfModules.freeMap Sum.inl ≫ proj = 𝟙 _ :=
    (freeMap_inl_comp_sum_elim _ _).trans ((SheafOfModules.freeHomEquiv _).left_inv (𝟙 _))
  have hprojR : SheafOfModules.freeMap Sum.inr ≫ proj = 0 := by
    refine (freeMap_inr_comp_sum_elim _ _).trans ?_
    refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan J) _ _ fun j ↦ ?_
    change SheafOfModules.ιFree j ≫ _ = SheafOfModules.ιFree j ≫ 0
    rw [← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply, Equiv.apply_symm_apply,
      comp_zero]
    exact SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun Y ↦ ModuleCat.hom_ext <|
      LinearMap.ext fun r ↦ by
        let r' : (Z.ringCatSheaf.over W).obj.obj Y := r
        change ((SheafOfModules.free (R := Z.ringCatSheaf.over W) I).unitHomEquiv.symm
          zeroSec).val.app Y r' = 0
        rw [TauCeti.SheafOfModules.unitHomEquiv_symm_val_app]
        exact @smul_zero ((Z.ringCatSheaf.over W).obj.obj Y)
          ((SheafOfModules.free (R := Z.ringCatSheaf.over W) I).val.obj Y) _ _ r'
  have hproj_comm : proj ≫ φ' = ψ ≫ F.map (cokernel.π f) := by
    refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (I ⊕ J)) _ _ fun s ↦ ?_
    rcases s with i | j
    · have h1 : SheafOfModules.ιFree (R := Z.ringCatSheaf.over W) (Sum.inl (β := J) i) =
          SheafOfModules.ιFree i ≫ SheafOfModules.freeMap (Sum.inl (β := J)) :=
        (SheafOfModules.ιFree_freeMap (Sum.inl (β := J)) i).symm
      change SheafOfModules.ιFree (Sum.inl (β := J) i) ≫ proj ≫ φ' =
        SheafOfModules.ιFree (Sum.inl (β := J) i) ≫ ψ ≫ F.map (cokernel.π f)
      rw [h1, Category.assoc, ← Category.assoc (SheafOfModules.freeMap (Sum.inl (β := J))), hprojL,
        Category.id_comp, Category.assoc,
        ← Category.assoc (SheafOfModules.freeMap (Sum.inl (β := J))), hψL, hα_comm]
    · have h1 : SheafOfModules.ιFree (R := Z.ringCatSheaf.over W) (Sum.inr (α := I) j) =
          SheafOfModules.ιFree j ≫ SheafOfModules.freeMap (Sum.inr (α := I)) :=
        (SheafOfModules.ιFree_freeMap (Sum.inr (α := I)) j).symm
      change SheafOfModules.ιFree (Sum.inr (α := I) j) ≫ proj ≫ φ' =
        SheafOfModules.ιFree (Sum.inr (α := I) j) ≫ ψ ≫ F.map (cokernel.π f)
      rw [h1, Category.assoc, ← Category.assoc (SheafOfModules.freeMap (Sum.inr (α := I))), hprojR,
        zero_comp, Category.assoc, ← Category.assoc (SheafOfModules.freeMap (Sum.inr (α := I))),
        hψR, comp_zero, Category.assoc]
      change 0 = SheafOfModules.ιFree j ≫ p_M ≫ F.map f ≫ F.map (cokernel.π f)
      rw [← F.map_comp, cokernel.condition, F.map_zero, comp_zero, comp_zero]
  exact ⟨ψ, proj, hψL, hψR, hprojL, hprojR, hproj_comm⟩

private lemma isFiniteType_kernel_to_cokernel_diag {Z : LocallyRingedSpace.{u}}
    (W : Opens Z.carrier) {M N : Z.Modules} (f : M ⟶ N)
    [hN : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent N]
    {I J : Type u} [Finite I] [Finite J]
    (p_M : SheafOfModules.free (R := Z.ringCatSheaf.over W) J ⟶ M.over W) [Epi p_M]
    (α : SheafOfModules.free (R := Z.ringCatSheaf.over W) I ⟶ N.over W)
    (φ' : SheafOfModules.free (R := Z.ringCatSheaf.over W) I ⟶ (cokernel f).over W)
    (hα_comm : α ≫ (SheafOfModules.overFunctor.{u} Z.ringCatSheaf W).map (cokernel.π f) = φ') :
    (Limits.kernel φ').IsFiniteType := by
  let F := SheafOfModules.overFunctor.{u} Z.ringCatSheaf W
  obtain ⟨ψ, proj, hψL, hψR, hprojL, hprojR, hproj_comm⟩ :=
    exists_cokernel_diag_sum W f p_M α φ' hα_comm
  have hq_cond : (kernel.ι ψ ≫ proj) ≫ φ' = 0 :=
    (Category.assoc _ _ _).trans <|
      (congrArg (kernel.ι ψ ≫ ·) hproj_comm).trans <|
        (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ F.map (cokernel.π f)) (kernel.condition ψ)).trans zero_comp
  have hEpiQ := epi_kernel_lift_of_cokernel_diag W f p_M α φ' hα_comm ψ proj
    hψL hψR hprojL hprojR hq_cond
  have hKψ : (Limits.kernel ψ).IsFiniteType :=
    IsCoherent.isFiniteType_kernel_of_isLimit hN W (I ⊕ J) ψ (kernel.ι ψ) (kernel.condition ψ)
      (kernelIsKernel ψ)
  exact isFiniteType_of_epi_over W _ hEpiQ hKψ

private def kernel_over_iso_of_freeIso {Z : LocallyRingedSpace.{u}} (W : Opens Z.carrier)
    {M : Z.Modules} {I : Type u} (φ : SheafOfModules.free (R := Z.ringCatSheaf) I ⟶ M)
    (eFree : SheafOfModules.free (R := Z.ringCatSheaf.over W) I ≅
      (SheafOfModules.free (R := Z.ringCatSheaf) I).over W) :
    (Limits.kernel φ).over W ≅
      Limits.kernel (eFree.hom ≫ (SheafOfModules.overFunctor.{u} Z.ringCatSheaf W).map φ) := by
  let F := SheafOfModules.overFunctor.{u} Z.ringCatSheaf W
  have : PreservesFiniteLimits F := preservesFiniteLimits_overFunctor Z W
  have hsq : F.map φ ≫ (Iso.refl (M.over W)).hom =
      eFree.symm.hom ≫ (eFree.hom ≫ F.map φ) := by
    rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  exact PreservesKernel.iso F φ ≪≫
    kernel.mapIso (F.map φ) (eFree.hom ≫ F.map φ) eFree.symm (Iso.refl _) hsq

private lemma exists_restrict_generatingSections {Z : LocallyRingedSpace.{u}}
    {M : Z.Modules} {U₀ W : Opens Z.carrier} (hW : W ≤ U₀)
    (G₀ : (M.over U₀).GeneratingSections) [G₀.IsFiniteType] :
    ∃ (I : Type u) (_ : Finite I)
      (p : SheafOfModules.free (R := Z.ringCatSheaf.over W) I ⟶ M.over W)
      (_ : Epi p),
      ∀ {A : Z.Modules} (g : A ⟶ M) (b₀ : G₀.I → A.val.obj (op W))
        (_ : ∀ j, g.val.app (op W) (b₀ j) =
          M.val.map (homOfLE hW).op ((M.overSectionsEquiv U₀) (G₀.s j))),
        ∃ α : SheafOfModules.free (R := Z.ringCatSheaf.over W) I ⟶ A.over W,
          α ≫ (SheafOfModules.overFunctor.{u} Z.ringCatSheaf W).map g = p := by
  let G := G₀.restrict (homOfLE hW)
  have : G.IsFiniteType := SheafOfModules.GeneratingSections.isFiniteType_restrict.{u, u, u} _ _
  have : Finite G.I := SheafOfModules.GeneratingSections.IsFiniteType.finite
  have : Epi G.π := G.epi
  refine ⟨G.I, inferInstance, G.π, inferInstance, fun {A} g b₀ hb₀ ↦ ?_⟩
  let eI : G.I = G₀.I := SheafOfModules.GeneratingSections.restrict_I G₀ (homOfLE hW)
  let b : G.I → A.val.obj (op W) := fun j ↦ b₀ (cast eI j)
  let α : SheafOfModules.free (R := Z.ringCatSheaf.over W) G.I ⟶ A.over W :=
    (SheafOfModules.freeHomEquiv _).symm fun j ↦ (A.overSectionsEquiv W).symm (b j)
  exact ⟨α, freeHom_over_restrict_eq hW g G₀ b fun j ↦ hb₀ (cast eI j)⟩

private lemma exists_local_isFiniteType_kernel_to_cokernel {Z : LocallyRingedSpace.{u}}
    {M N : Z.Modules} (f : M ⟶ N) [hM : M.IsFiniteType]
    [hN : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent N]
    {I : Type u} [Finite I] (φ : SheafOfModules.free (R := Z.ringCatSheaf) I ⟶ cokernel f)
    (x : Z) :
    ∃ W : Opens Z.carrier, x ∈ W ∧ ((Limits.kernel φ).over W).IsFiniteType := by
  obtain ⟨σ, hσ⟩ := hM.exists_localGeneratorsData
  obtain ⟨k₀, hxk₀⟩ := Opens.mem_iSup.mp
    ((iSup_eq_top_of_coversTop σ.coversTop).symm ▸ Opens.mem_top x)
  have : (σ.generators k₀).IsFiniteType := hσ.isFiniteType k₀
  obtain ⟨W, hxW, _, hWk₀, n, hn_eq⟩ := exists_local_lift_family_of_epi (cokernel.π f) x
    (Opens.mem_top x) hxk₀ fun i ↦ ((cokernel f).freeHomEquiv φ i).eval (op ⊤)
  obtain ⟨I₀, _, p₀, _, _⟩ := exists_restrict_generatingSections hWk₀ (σ.generators k₀)
  let F := SheafOfModules.overFunctor.{u} Z.ringCatSheaf W
  have : F.IsLeftAdjoint := isLeftAdjoint_overFunctor Z W
  let eFree : SheafOfModules.free (R := Z.ringCatSheaf.over W) I ≅
      (SheafOfModules.free (R := Z.ringCatSheaf) I).over W :=
    SheafOfModules.mapFreeIso F I (Iso.refl _)
  let α : SheafOfModules.free (R := Z.ringCatSheaf.over W) I ⟶ N.over W :=
    (SheafOfModules.freeHomEquiv _).symm fun i ↦ (N.overSectionsEquiv W).symm (n i)
  have hα_comm : α ≫ F.map (cokernel.π f) = eFree.hom ≫ F.map φ :=
    freeHom_over_top_eq W (cokernel.π f) φ n hn_eq
  have hKφ' : (Limits.kernel (eFree.hom ≫ F.map φ)).IsFiniteType :=
    isFiniteType_kernel_to_cokernel_diag W f p₀ α (eFree.hom ≫ F.map φ) hα_comm
  have eOver := kernel_over_iso_of_freeIso W φ eFree
  exact ⟨W, hxW, @SheafOfModules.IsFiniteType.of_iso _ _ _ _ _ _
    (Limits.kernel (eFree.hom ≫ F.map φ)) ((Limits.kernel φ).over W) eOver.symm hKφ'⟩

private lemma isFiniteType_kernel_to_cokernel_global {Z : LocallyRingedSpace.{u}}
    {M N : Z.Modules} (f : M ⟶ N) [hM : M.IsFiniteType]
    [hN : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent N]
    {I : Type u} [Finite I] (φ : SheafOfModules.free (R := Z.ringCatSheaf) I ⟶ cokernel f) :
    (Limits.kernel φ).IsFiniteType := by
  choose W hxW hWft using exists_local_isFiniteType_kernel_to_cokernel f φ
  have htop : ⨆ x : Z, W x = ⊤ := top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxW x⟩
  exact isFiniteType_of_iSup_eq_top _ W htop hWft

/-- The cokernel of a morphism from a finite-type `𝒪_Z`-module into a coherent `𝒪_Z`-module is
coherent. -/
theorem isCoherent_cokernel_of_isFiniteType {Z : LocallyRingedSpace.{u}} {M N : Z.Modules}
    (f : M ⟶ N) [hM : M.IsFiniteType]
    [hN : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent N] :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent (cokernel f) where
  toIsFiniteType := by
    have hEpi : Epi (cokernel.π f) := Limits.coequalizer.π_epi
    exact @isFiniteType_of_epi Z _ _ (cokernel.π f) hEpi hN.toIsFiniteType
  isFiniteType_kernel U I _ φ := by
    let EU := overEquiv Z U
    let jU := Z.ofRestrict U.isOpenEmbedding
    let R := restrictFunctor jU
    have : (R.obj M).IsFiniteType := instIsFiniteTypeRestrict jU M
    have : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent (R.obj N) :=
      instIsCoherentRestrict jU N
    have : PreservesFiniteColimits R := preservesFiniteColimits_restrictFunctor jU
    let eCok : R.obj (cokernel f) ≅ cokernel (R.map f) := Limits.PreservesCokernel.iso R f
    let eFree : EU.functor.obj (SheafOfModules.free (R := Z.ringCatSheaf.over U) I) ≅
        SheafOfModules.free (R := (Z.restrict U.isOpenEmbedding).ringCatSheaf) I :=
      overEquivFunctorObjFreeIso Z U I
    let φU : SheafOfModules.free (R := (Z.restrict U.isOpenEmbedding).ringCatSheaf) I ⟶
        cokernel (R.map f) :=
      eFree.inv ≫ EU.functor.map φ ≫ ((overFunctorEquiv Z U).app (cokernel f)).hom ≫ eCok.hom
    have hKφU : (Limits.kernel φU).IsFiniteType :=
      isFiniteType_kernel_to_cokernel_global (R.map f) φU
    have hsq : eFree.hom ≫ φU =
        EU.functor.map φ ≫ ((overFunctorEquiv Z U).app (cokernel f) ≪≫ eCok).hom := by
      dsimp only [φU]
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, Iso.trans_hom]
      rfl
    let eKer : EU.functor.obj (Limits.kernel φ) ≅ Limits.kernel φU :=
      PreservesKernel.iso EU.functor φ ≪≫
        kernel.mapIso (EU.functor.map φ) φU eFree ((overFunctorEquiv Z U).app (cokernel f) ≪≫ eCok)
          hsq.symm
    have hEK : (EU.functor.obj (Limits.kernel φ)).IsFiniteType :=
      SheafOfModules.IsFiniteType.of_iso (R := (Z.restrict U.isOpenEmbedding).ringCatSheaf)
        eKer.symm
    have : ((EU.functor ⋙ EU.inverse).obj (Limits.kernel φ)).IsFiniteType :=
      isFiniteType_overEquiv_inverse Z U _
    exact SheafOfModules.IsFiniteType.of_iso (R := Z.ringCatSheaf.over U)
      (EU.unitIso.app (Limits.kernel φ)).symm

/-- The cokernel of a morphism between coherent `𝒪_Z`-modules is coherent. -/
instance instIsCoherentCokernel {Z : LocallyRingedSpace.{u}} {M N : Z.Modules}
    (f : M ⟶ N) [hM : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent M]
    [hN : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent N] :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent (cokernel f) :=
  have : M.IsFiniteType := hM.toIsFiniteType
  isCoherent_cokernel_of_isFiniteType f

private lemma epi_of_kernel_lift_stalk {Y : LocallyRingedSpace.{u}}
    {F M N Kψ Kf : Y.Modules} (f : M ⟶ N) (p : F ⟶ M) [Epi p] (ψ : F ⟶ N) (hψ : ψ = p ≫ f)
    (kψ : Kψ ⟶ F) (hkψ : kψ ≫ ψ = 0) (hlψ : IsLimit (KernelFork.ofι kψ hkψ))
    (kf : Kf ⟶ M) [Mono kf] (hkf : kf ≫ f = 0) (q : Kψ ⟶ Kf) (hq : q ≫ kf = kψ ≫ p) :
    Epi q := by
  refine epi_of_surjective_moduleStalkMap q fun y x₀ ↦ ?_
  let m := Y.moduleStalkMap kf y x₀
  have hm0 : Y.moduleStalkMap f y m = 0 := by
    dsimp only [m]
    rw [moduleStalkMap_comp_apply]
    exact moduleStalkMap_eq_zero_apply hkf y x₀
  obtain ⟨u, hu⟩ := Y.surjective_moduleStalkMap_of_epi p y m
  have hu0 : Y.moduleStalkMap ψ y u = 0 := by
    rw [hψ, ← moduleStalkMap_comp_apply, hu, hm0]
  obtain ⟨z, hz⟩ := exact_moduleStalkMap_of_isKernel kψ ψ hkψ hlψ y u hu0
  refine ⟨z, ?_⟩
  apply (mono_iff_injective_moduleStalkMap kf).mp inferInstance y
  rw [moduleStalkMap_comp_apply, hq, ← moduleStalkMap_comp_apply, hz, hu]

private lemma isFiniteType_kernel_over_of_epi_local {Z : LocallyRingedSpace.{u}}
    (U : Opens Z.carrier) {M N : Z.Modules} (f : M ⟶ N)
    [hN : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent N]
    {I : Type u} [Finite I]
    (p : SheafOfModules.free (R := Z.ringCatSheaf.over U) I ⟶ M.over U) [Epi p] :
    ((Limits.kernel f).over U).IsFiniteType := by
  let F := SheafOfModules.overFunctor.{u} Z.ringCatSheaf U
  let EU := overEquiv Z U
  obtain ⟨ψ, hψ_eq⟩ : ∃ ψ : SheafOfModules.free (R := Z.ringCatSheaf.over U) I ⟶ N.over U,
      ψ = p ≫ F.map f := ⟨_, rfl⟩
  have hKψ : (Limits.kernel ψ).IsFiniteType :=
    IsCoherent.isFiniteType_kernel_of_isLimit hN U I ψ (kernel.ι ψ) (kernel.condition ψ)
      (kernelIsKernel ψ)
  have hq_cond : (kernel.ι ψ ≫ p) ≫ F.map f = 0 :=
    (Category.assoc _ _ _).trans <|
      (congrArg (kernel.ι ψ ≫ ·) hψ_eq.symm).trans (kernel.condition ψ)
  let q : Limits.kernel ψ ⟶ Limits.kernel (F.map f) :=
    kernel.lift (F.map f) (kernel.ι ψ ≫ p) hq_cond
  have : Epi (EU.functor.map p) := Functor.map_epi EU.functor p
  have : Mono (EU.functor.map (kernel.ι (F.map f))) := Functor.map_mono EU.functor _
  have hker0 : EU.functor.map (kernel.ι ψ) ≫ EU.functor.map ψ = 0 :=
    (EU.functor.map_comp _ _).symm.trans <|
      (congrArg EU.functor.map (kernel.condition ψ)).trans (EU.functor.map_zero _ _)
  have hkf0 : EU.functor.map (kernel.ι (F.map f)) ≫ EU.functor.map (F.map f) = 0 :=
    (EU.functor.map_comp _ _).symm.trans <|
      (congrArg EU.functor.map (kernel.condition (F.map f))).trans (EU.functor.map_zero _ _)
  have hψ' : EU.functor.map ψ = EU.functor.map p ≫ EU.functor.map (F.map f) :=
    (congrArg EU.functor.map hψ_eq).trans (EU.functor.map_comp _ _)
  have hq' : EU.functor.map q ≫ EU.functor.map (kernel.ι (F.map f)) =
      EU.functor.map (kernel.ι ψ) ≫ EU.functor.map p :=
    (EU.functor.map_comp _ _).symm.trans <|
      (congrArg EU.functor.map (kernel.lift_ι _ _ _)).trans (EU.functor.map_comp _ _)
  have hEpiQ : Epi (EU.functor.map q) :=
    epi_of_kernel_lift_stalk (EU.functor.map (F.map f)) (EU.functor.map p) (EU.functor.map ψ) hψ'
      (EU.functor.map (kernel.ι ψ)) hker0
      (KernelFork.mapIsLimit _ (kernelIsKernel ψ) EU.functor)
      (EU.functor.map (kernel.ι (F.map f))) hkf0 (EU.functor.map q) hq'
  have hKftU : (Limits.kernel (F.map f)).IsFiniteType := isFiniteType_of_epi_over U q hEpiQ hKψ
  have : PreservesFiniteLimits F := preservesFiniteLimits_overFunctor Z U
  exact SheafOfModules.IsFiniteType.of_iso (R := Z.ringCatSheaf.over U)
    (PreservesKernel.iso F f).symm

private theorem isFiniteType_kernel_of_isFiniteType {Z : LocallyRingedSpace.{u}}
    {M N : Z.Modules} (f : M ⟶ N) [hM : M.IsFiniteType]
    [hN : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent N] :
    (Limits.kernel f).IsFiniteType := by
  obtain ⟨σ, hσ⟩ := hM.exists_localGeneratorsData
  have htop : ⨆ k, σ.X k = ⊤ := iSup_eq_top_of_coversTop σ.coversTop
  refine isFiniteType_of_iSup_eq_top (Limits.kernel f) σ.X htop fun k ↦ ?_
  have : (σ.generators k).IsFiniteType := hσ.isFiniteType k
  have : Finite (σ.generators k).I := SheafOfModules.GeneratingSections.IsFiniteType.finite
  have : Epi (σ.generators k).π := (σ.generators k).epi
  exact isFiniteType_kernel_over_of_epi_local (σ.X k) f (σ.generators k).π

/-- The kernel of a morphism between coherent `𝒪_Z`-modules is coherent. -/
theorem IsCoherent.kernel {Z : LocallyRingedSpace.{u}} {M N : Z.Modules}
    (f : M ⟶ N) [hM : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent M]
    [hN : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent N] :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent (Limits.kernel f) := by
  have : M.IsFiniteType := hM.toIsFiniteType
  have hK : (Limits.kernel f).IsFiniteType := isFiniteType_kernel_of_isFiniteType f
  have hMono : Mono (kernel.ι f) := Limits.equalizer.ι_mono
  exact @IsCoherent.of_mono_of_isFiniteType Z _ _ (kernel.ι f) hMono hK hM

/-- The kernel of a morphism between coherent `𝒪_Z`-modules is coherent. -/
instance instIsCoherentKernel {Z : LocallyRingedSpace.{u}} {M N : Z.Modules}
    (f : M ⟶ N) [hM : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent M]
    [hN : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent N] :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent (Limits.kernel f) :=
  IsCoherent.kernel f

private lemma isFiniteType_kernel_global {Z : LocallyRingedSpace.{u}} {M : Z.Modules}
    [hM : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent M]
    {I : Type u} [Finite I]
    (φ : SheafOfModules.free (R := Z.ringCatSheaf) I ⟶ M) :
    (Limits.kernel φ).IsFiniteType := by
  refine isFiniteType_of_iSup_eq_top (Limits.kernel φ) (fun _ : PUnit.{u} ↦ ⊤) (by simp) fun _ ↦ ?_
  let F := SheafOfModules.overFunctor.{u} Z.ringCatSheaf ⊤
  have : F.IsLeftAdjoint := isLeftAdjoint_overFunctor Z ⊤
  let eFree : SheafOfModules.free (R := Z.ringCatSheaf.over ⊤) I ≅
      F.obj (SheafOfModules.free I) :=
    SheafOfModules.mapFreeIso F I (Iso.refl _)
  have hK : (Limits.kernel (eFree.hom ≫ F.map φ)).IsFiniteType :=
    IsCoherent.isFiniteType_kernel_of_isLimit hM ⊤ I (eFree.hom ≫ F.map φ)
      (kernel.ι _) (kernel.condition _) (kernelIsKernel _)
  have eK := kernel_over_iso_of_freeIso ⊤ φ eFree
  exact @SheafOfModules.IsFiniteType.of_iso _ _ _ _ _ _
    (Limits.kernel (eFree.hom ≫ F.map φ)) ((Limits.kernel φ).over ⊤) eK.symm hK

private lemma epi_free_sum_of_shortExact_local {Z : LocallyRingedSpace.{u}} (W : Opens Z.carrier)
    {S : ShortComplex Z.Modules} (hS : S.ShortExact) {I₁ I₃ : Type u}
    (p₁ : SheafOfModules.free (R := Z.ringCatSheaf.over W) I₁ ⟶ S.X₁.over W) [Epi p₁]
    (p₃ : SheafOfModules.free (R := Z.ringCatSheaf.over W) I₃ ⟶ S.X₃.over W) [Epi p₃]
    (α₂ : SheafOfModules.free (R := Z.ringCatSheaf.over W) I₃ ⟶ S.X₂.over W)
    (hα₂ : α₂ ≫ (SheafOfModules.overFunctor.{u} Z.ringCatSheaf W).map S.g = p₃)
    (ψ : SheafOfModules.free (R := Z.ringCatSheaf.over W) (I₁ ⊕ I₃) ⟶ S.X₂.over W)
    (hψL : SheafOfModules.freeMap Sum.inl ≫ ψ =
      p₁ ≫ (SheafOfModules.overFunctor.{u} Z.ringCatSheaf W).map S.f)
    (hψR : SheafOfModules.freeMap Sum.inr ≫ ψ = α₂) :
    Epi ((overEquiv Z W).functor.map ψ) := by
  let F := SheafOfModules.overFunctor.{u} Z.ringCatSheaf W
  have : PreservesFiniteColimits F := preservesFiniteColimits_overFunctor Z W
  let EW := overEquiv Z W
  refine epi_of_surjective_moduleStalkMap (EW.functor.map ψ) fun y m₂ ↦ ?_
  have hcokF := CokernelCofork.mapIsColimit _ hS.gIsCokernel F
  let hcok : IsColimit (CokernelCofork.ofπ (EW.functor.map (F.map S.g))
      (by rw [← EW.functor.map_comp, ← F.map_comp, S.zero, F.map_zero, EW.functor.map_zero])) :=
    CokernelCofork.mapIsColimit ((CokernelCofork.ofπ S.g S.zero).map F) hcokF EW.functor
  let m₃ := (Z.restrict W.isOpenEmbedding).moduleStalkMap (EW.functor.map (F.map S.g)) y m₂
  have : Epi (EW.functor.map p₃) := Functor.map_epi EW.functor p₃
  obtain ⟨u₃, hu₃⟩ :=
    (Z.restrict W.isOpenEmbedding).surjective_moduleStalkMap_of_epi (EW.functor.map p₃) y m₃
  let m₂' := m₂ - (Z.restrict W.isOpenEmbedding).moduleStalkMap (EW.functor.map α₂) y u₃
  have hm₂' :
      (Z.restrict W.isOpenEmbedding).moduleStalkMap (EW.functor.map (F.map S.g)) y m₂' = 0 := by
    dsimp only [m₂']
    rw [map_sub, moduleStalkMap_comp_apply, ← EW.functor.map_comp, hα₂, hu₃]
    exact sub_self m₃
  obtain ⟨m₁, hm₁⟩ := exact_moduleStalkMap_of_isCokernel (EW.functor.map (F.map S.f))
    (EW.functor.map (F.map S.g))
    (by rw [← EW.functor.map_comp, ← F.map_comp, S.zero, F.map_zero, EW.functor.map_zero])
    hcok y m₂' hm₂'
  have : Epi (EW.functor.map p₁) := Functor.map_epi EW.functor p₁
  obtain ⟨u₁, hu₁⟩ :=
    (Z.restrict W.isOpenEmbedding).surjective_moduleStalkMap_of_epi (EW.functor.map p₁) y m₁
  let u := (Z.restrict W.isOpenEmbedding).moduleStalkMap
      (EW.functor.map (SheafOfModules.freeMap (R := Z.ringCatSheaf.over W) Sum.inl)) y u₁ +
    (Z.restrict W.isOpenEmbedding).moduleStalkMap
      (EW.functor.map (SheafOfModules.freeMap (R := Z.ringCatSheaf.over W) Sum.inr)) y u₃
  refine ⟨u, ?_⟩
  dsimp only [u]
  rw [map_add, moduleStalkMap_comp_apply, moduleStalkMap_comp_apply,
    ← EW.functor.map_comp, ← EW.functor.map_comp, hψL, hψR, EW.functor.map_comp,
    ← moduleStalkMap_comp_apply, hu₁, hm₁]
  exact sub_add_cancel m₂ _

private lemma isFiniteType_X₂_local {Z : LocallyRingedSpace.{u}} (W : Opens Z.carrier)
    {S : ShortComplex Z.Modules} (hS : S.ShortExact) {I₁ I₃ : Type u} [Finite I₁] [Finite I₃]
    (p₁ : SheafOfModules.free (R := Z.ringCatSheaf.over W) I₁ ⟶ S.X₁.over W) [Epi p₁]
    (p₃ : SheafOfModules.free (R := Z.ringCatSheaf.over W) I₃ ⟶ S.X₃.over W) [Epi p₃]
    (α₂ : SheafOfModules.free (R := Z.ringCatSheaf.over W) I₃ ⟶ S.X₂.over W)
    (hα₂ : α₂ ≫ (SheafOfModules.overFunctor.{u} Z.ringCatSheaf W).map S.g = p₃) :
    (S.X₂.over W).IsFiniteType := by
  let F := SheafOfModules.overFunctor.{u} Z.ringCatSheaf W
  let ψ : SheafOfModules.free (R := Z.ringCatSheaf.over W) (I₁ ⊕ I₃) ⟶ S.X₂.over W :=
    (SheafOfModules.freeHomEquiv _).symm
      (Sum.elim (SheafOfModules.freeHomEquiv _ (p₁ ≫ F.map S.f))
        (SheafOfModules.freeHomEquiv _ α₂))
  have hψL : SheafOfModules.freeMap Sum.inl ≫ ψ = p₁ ≫ F.map S.f :=
    (freeMap_inl_comp_sum_elim _ _).trans ((SheafOfModules.freeHomEquiv _).left_inv _)
  have hψR : SheafOfModules.freeMap Sum.inr ≫ ψ = α₂ :=
    (freeMap_inr_comp_sum_elim _ _).trans ((SheafOfModules.freeHomEquiv _).left_inv _)
  have hEpiψ := epi_free_sum_of_shortExact_local W hS p₁ p₃ α₂ hα₂ ψ hψL hψR
  have hFreeFt : (SheafOfModules.free (R := Z.ringCatSheaf.over W) (I₁ ⊕ I₃)).IsFiniteType :=
    SheafOfModules.instIsFiniteTypeOfIsFinitePresentation.{u, u, u} _
  exact isFiniteType_of_epi_over W ψ hEpiψ hFreeFt

private lemma exists_local_isFiniteType_X₂_of_shortExact {Z : LocallyRingedSpace.{u}}
    {S : ShortComplex Z.Modules} (hS : S.ShortExact)
    (h₁ : S.X₁.IsFiniteType) (h₃ : S.X₃.IsFiniteType) (x : Z) :
    ∃ W : Opens Z.carrier, x ∈ W ∧ (S.X₂.over W).IsFiniteType := by
  obtain ⟨σ₁, hσ₁⟩ := h₁.exists_localGeneratorsData
  obtain ⟨σ₃, hσ₃⟩ := h₃.exists_localGeneratorsData
  obtain ⟨k₁, hxk₁⟩ := Opens.mem_iSup.mp
    ((iSup_eq_top_of_coversTop σ₁.coversTop).symm ▸ Opens.mem_top x)
  obtain ⟨k₃, hxk₃⟩ := Opens.mem_iSup.mp
    ((iSup_eq_top_of_coversTop σ₃.coversTop).symm ▸ Opens.mem_top x)
  have : (σ₁.generators k₁).IsFiniteType := hσ₁.isFiniteType k₁
  have : (σ₃.generators k₃).IsFiniteType := hσ₃.isFiniteType k₃
  have : Finite (σ₃.generators k₃).I := SheafOfModules.GeneratingSections.IsFiniteType.finite
  have : Epi S.g := hS.epi_g
  obtain ⟨W, hxW, hWk₃', hWk₁', bW, hbW_eq⟩ := exists_local_lift_family_of_epi S.g x hxk₃ hxk₁
    fun j ↦ (S.X₃.overSectionsEquiv (σ₃.X k₃)) ((σ₃.generators k₃).s j)
  obtain ⟨I₁, _, p₁, _, _⟩ := exists_restrict_generatingSections hWk₁' (σ₁.generators k₁)
  obtain ⟨I₃, _, p₃, _, hlift₃⟩ := exists_restrict_generatingSections hWk₃' (σ₃.generators k₃)
  obtain ⟨α₂, hα₂⟩ := hlift₃ S.g bW hbW_eq
  exact ⟨W, hxW, isFiniteType_X₂_local W hS p₁ p₃ α₂ hα₂⟩

/-- In a short exact sequence of `𝒪_Z`-modules, if the outer terms are of finite type, then the
middle term is of finite type. -/
theorem isFiniteType_X₂_of_shortExact {Z : LocallyRingedSpace.{u}} {S : ShortComplex Z.Modules}
    (hS : S.ShortExact) (h₁ : S.X₁.IsFiniteType) (h₃ : S.X₃.IsFiniteType) :
    S.X₂.IsFiniteType := by
  choose W hxW hWft using exists_local_isFiniteType_X₂_of_shortExact hS h₁ h₃
  have htop : ⨆ x : Z, W x = ⊤ := top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxW x⟩
  exact isFiniteType_of_iSup_eq_top S.X₂ W htop hWft

private lemma isFiniteType_kernel_shortExact_aux {Z : LocallyRingedSpace.{u}}
    {S : ShortComplex Z.Modules} (hS : S.ShortExact)
    (h₁ : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent S.X₁)
    (h₃ : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent S.X₃)
    {I : Type u} [Finite I] (φ : SheafOfModules.free (R := Z.ringCatSheaf) I ⟶ S.X₂) :
    (Limits.kernel φ).IsFiniteType := by
  let K := Limits.kernel φ
  let K₃ := Limits.kernel (φ ≫ S.g)
  have hK₃ : K₃.IsFiniteType := isFiniteType_kernel_global (φ ≫ S.g)
  let i : K ⟶ K₃ := kernel.lift (φ ≫ S.g) (kernel.ι φ)
    (by rw [← Category.assoc, kernel.condition, zero_comp])
  let ψ₀ : K₃ ⟶ S.X₂ := kernel.ι (φ ≫ S.g) ≫ φ
  let l := KernelFork.IsLimit.lift' hS.fIsKernel ψ₀
    (by dsimp only [ψ₀]; rw [Category.assoc, kernel.condition])
  let ψ : K₃ ⟶ S.X₁ := l.1
  have hψf : ψ ≫ S.f = ψ₀ := l.2
  have hiψ : i ≫ ψ = 0 := by
    have : Mono S.f := hS.mono_f
    rw [← cancel_mono S.f, Category.assoc, hψf, zero_comp]
    dsimp only [ψ₀]
    rw [← Category.assoc, kernel.lift_ι, kernel.condition]
  have hi_mono : Mono i := by
    have : Mono (kernel.ι φ) := Limits.equalizer.ι_mono
    exact mono_of_mono_fac (kernel.lift_ι _ _ _)
  have hLim : IsLimit (KernelFork.ofι i hiψ) := KernelFork.IsLimit.ofι' i hiψ
    (fun {T} t ht ↦ ⟨kernel.lift φ (t ≫ kernel.ι (φ ≫ S.g)) (by
      rw [Category.assoc, show kernel.ι (φ ≫ S.g) ≫ φ = ψ₀ from rfl, ← hψf, ← Category.assoc,
        ht, zero_comp]),
      by rw [← cancel_mono (kernel.ι (φ ≫ S.g)), Category.assoc, kernel.lift_ι, kernel.lift_ι]⟩)
  let eKψ : K ≅ Limits.kernel ψ := IsLimit.conePointUniqueUpToIso hLim (limit.isLimit _)
  have hKψ : (Limits.kernel ψ).IsFiniteType := isFiniteType_kernel_of_isFiniteType ψ
  exact SheafOfModules.IsFiniteType.of_iso (R := Z.ringCatSheaf) eKψ.symm

/-- Extension closure for coherent `𝒪_Z`-modules: in a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, if `X₁` and `X₃` are coherent, then `X₂` is coherent. -/
theorem isCoherent_X₂_of_shortExact {Z : LocallyRingedSpace.{u}} {S : ShortComplex Z.Modules}
    (hS : S.ShortExact)
    (h₁ : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent S.X₁)
    (h₃ : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent S.X₃) :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent S.X₂ where
  toIsFiniteType := isFiniteType_X₂_of_shortExact hS h₁.toIsFiniteType h₃.toIsFiniteType
  isFiniteType_kernel U I _ φ := by
    let EU := overEquiv Z U
    let jU := Z.ofRestrict U.isOpenEmbedding
    let R := restrictFunctor jU
    have : PreservesFiniteColimits R := preservesFiniteColimits_restrictFunctor jU
    let eS := (R.mapShortComplex).obj S
    have heS : eS.ShortExact := hS.map_of_exact R
    have heS₁ : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent eS.X₁ :=
      instIsCoherentRestrict jU S.X₁
    have heS₃ : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent eS.X₃ :=
      instIsCoherentRestrict jU S.X₃
    let eFree : EU.functor.obj (SheafOfModules.free (R := Z.ringCatSheaf.over U) I) ≅
        SheafOfModules.free (R := (Z.restrict U.isOpenEmbedding).ringCatSheaf) I :=
      overEquivFunctorObjFreeIso Z U I
    let φU : SheafOfModules.free (R := (Z.restrict U.isOpenEmbedding).ringCatSheaf) I ⟶
        R.obj S.X₂ :=
      eFree.inv ≫ EU.functor.map φ ≫ ((overFunctorEquiv Z U).app S.X₂).hom
    have hKft : (Limits.kernel φU).IsFiniteType :=
      isFiniteType_kernel_shortExact_aux heS heS₁ heS₃ φU
    have hsq : eFree.hom ≫ φU = EU.functor.map φ ≫ ((overFunctorEquiv Z U).app S.X₂).hom := by
      dsimp only [φU]
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      rfl
    let eKer : EU.functor.obj (Limits.kernel φ) ≅ Limits.kernel φU :=
      PreservesKernel.iso EU.functor φ ≪≫
        kernel.mapIso (EU.functor.map φ) φU eFree ((overFunctorEquiv Z U).app S.X₂) hsq.symm
    have hEK : (EU.functor.obj (Limits.kernel φ)).IsFiniteType :=
      SheafOfModules.IsFiniteType.of_iso (R := (Z.restrict U.isOpenEmbedding).ringCatSheaf)
        eKer.symm
    have : ((EU.functor ⋙ EU.inverse).obj (Limits.kernel φ)).IsFiniteType :=
      isFiniteType_overEquiv_inverse Z U _
    exact SheafOfModules.IsFiniteType.of_iso (R := Z.ringCatSheaf.over U)
      (EU.unitIso.app (Limits.kernel φ)).symm

/-- Left two-out-of-three short-exact closure for coherent `𝒪_Z`-modules. -/
theorem isCoherent_X₁_of_shortExact {Z : LocallyRingedSpace.{u}} {S : ShortComplex Z.Modules}
    (hS : S.ShortExact)
    (h₂ : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent S.X₂)
    (h₃ : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent S.X₃) :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent S.X₁ :=
  let hK : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent (Limits.kernel S.g) :=
    IsCoherent.kernel S.g
  let e : S.X₁ ≅ Limits.kernel S.g := IsLimit.conePointUniqueUpToIso hS.fIsKernel (limit.isLimit _)
  @PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent.of_iso _ _ _ e.symm hK

/-- Right two-out-of-three short-exact closure for coherent `𝒪_Z`-modules. -/
theorem isCoherent_X₃_of_shortExact {Z : LocallyRingedSpace.{u}} {S : ShortComplex Z.Modules}
    (hS : S.ShortExact)
    (h₁ : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent S.X₁)
    (h₂ : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent S.X₂) :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent S.X₃ :=
  let hC : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
      (Limits.cokernel S.f) :=
    instIsCoherentCokernel S.f
  let e : S.X₃ ≅ Limits.cokernel S.f :=
    IsColimit.coconePointUniqueUpToIso hS.gIsCokernel (colimit.isColimit _)
  @PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent.of_iso _ _ _ e.symm hC

/-- `PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent Z` is closed under
kernels. -/
instance instIsClosedUnderKernelsIsCoherent (Z : LocallyRingedSpace.{u}) :
    (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent Z).IsClosedUnderKernels
    where
  kernels_le := by
    rintro _ ⟨f, k, hk, hM, hN⟩
    have hM' := (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent_apply _).mp hM
    have hN' := (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent_apply _).mp hN
    exact (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent Z).prop_of_iso
      (limit.isoLimitCone ⟨k, hk⟩)
      ((PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent_apply _).mpr
        (@instIsCoherentKernel Z _ _ f hM' hN'))

/-- `PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent Z` is closed under
cokernels. -/
instance instIsClosedUnderCokernelsIsCoherent (Z : LocallyRingedSpace.{u}) :
    (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent Z).IsClosedUnderCokernels
    where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hM, hN⟩
    have hM' := (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent_apply _).mp hM
    have hN' := (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent_apply _).mp hN
    exact (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent Z).prop_of_iso
      (colimit.isoColimitCocone ⟨k, hk⟩)
      ((PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent_apply _).mpr
        (@instIsCoherentCokernel Z _ _ f hM' hN'))

/-- `PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent Z` is closed under
extensions. -/
instance instIsClosedUnderExtensionsIsCoherent (Z : LocallyRingedSpace.{u}) :
    (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent Z).IsClosedUnderExtensions
    where
  prop_X₂_of_shortExact hS h₁ h₃ :=
    (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent_apply _).mpr
      (isCoherent_X₂_of_shortExact hS
        ((PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent_apply _).mp h₁)
        ((PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent_apply _).mp h₃))

/-- **Weak Serre structure of `Coh(Z)`**:
`PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent Z` is a weak Serre class in
`Z.Modules` for every locally ringed space `Z`. -/
instance instIsWeakSerreClassIsCoherent (Z : LocallyRingedSpace.{u}) :
    (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent Z).IsWeakSerreClass where

/-- The image `Limits.image f` of a morphism between coherent `𝒪_Z`-modules is coherent. -/
instance instIsCoherentImage {Z : LocallyRingedSpace.{u}} {M N : Z.Modules} (f : M ⟶ N)
    [hM : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent M]
    [hN : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent N] :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
      (@Limits.image Z.Modules _ _ _ f (@HasImages.has_image Z.Modules _ _ _ _ f)) :=
  (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent_apply _).mp
    ((PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent Z).prop_image f
      ((PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent_apply _).mpr hM)
      ((PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent_apply _).mpr hN))

/-- `PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent Z` is closed under binary
products. -/
instance instIsClosedUnderBinaryProductsIsCoherent (Z : LocallyRingedSpace.{u}) :
    ObjectProperty.IsClosedUnderBinaryProducts
      (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent Z) :=
  inferInstance

/-- `PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent Z` is closed under finite
products. -/
instance instIsClosedUnderFiniteProductsIsCoherent (Z : LocallyRingedSpace.{u}) :
    ObjectProperty.IsClosedUnderFiniteProducts
      (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent Z) :=
  inferInstance

/-- The binary biproduct `M ⊞ N` of two coherent `𝒪_Z`-modules is coherent. -/
instance instIsCoherentBiprod {Z : LocallyRingedSpace.{u}} (M N : Z.Modules)
    [hM : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent M]
    [hN : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent N] :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
      (@Limits.biprod Z.Modules _ _ M N
        (@HasBinaryBiproducts.has_binary_biproduct Z.Modules _ _ _ M N)) :=
  (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent_apply _).mp
    ((PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent Z).prop_of_isLimit
      (@BinaryBiproduct.isLimit Z.Modules _ _ M N
        (@HasBinaryBiproducts.has_binary_biproduct Z.Modules _ _ _ M N)) fun
      | ⟨.left⟩ =>
        (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent_apply _).mpr hM
      | ⟨.right⟩ =>
        (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent_apply _).mpr hN)

end WeakSerre

end LocallyRingedSpace.Modules

namespace LocallyRingedSpace.CoherentSheaf

/-- **Abelianity of `Coh(Z)`**: for any locally ringed space `Z`,
`PaperLib.AlgebraicGeometry.LocallyRingedSpace.CoherentSheaf Z` is an abelian category. -/
instance abelian (Z : LocallyRingedSpace.{u}) :
    Abelian (PaperLib.AlgebraicGeometry.LocallyRingedSpace.CoherentSheaf Z) :=
  inferInstance

/-- The inclusion `CoherentSheaf Z ⥤ Z.Modules` preserves finite limits. -/
instance preservesFiniteLimits_ι (Z : LocallyRingedSpace.{u}) :
    PreservesFiniteLimits
      (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent Z).ι :=
  ObjectProperty.preservesFiniteLimits_ι_of_isWeakSerreClass
    (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent Z)

/-- The inclusion `CoherentSheaf Z ⥤ Z.Modules` preserves finite colimits. -/
instance preservesFiniteColimits_ι (Z : LocallyRingedSpace.{u}) :
    PreservesFiniteColimits
      (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent Z).ι :=
  ObjectProperty.preservesFiniteColimits_ι_of_isWeakSerreClass
    (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent Z)

end LocallyRingedSpace.CoherentSheaf

end AlgebraicGeometry
