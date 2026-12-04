/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.DeRhamComplex
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.CechCartier
public import PaperLib.AlgebraicGeometry.Picard.Basic
public import TauCeti.AlgebraicGeometry.Modules.LocallyBijective
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Localization
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory

/-!
# Affine Sections of Exterior Powers, Tensor Products, and Ordered Čech Cohomology

This module establishes the three algebraic-geometric bridges connecting the algebraic double
complexes of `CechCartier` to the sheaf cohomology `Scheme.Modules.Cohomology`:
1. Affine sections of exterior powers: `⋀[Γ(X, U)]^n Γ(M, U) ≃ Γ(⋀^n M, U)` for quasi-coherent
   `M` whose `n`-th exterior power is quasi-coherent (in particular for `Ω^1_{X/R}` when `X/R`
   is smooth), compatible with open restrictions.
2. Affine sections of tensor products: `Γ(M, U) ⊗[Γ(X, U)] Γ(N, U) ≃ Γ(M ⊗ N, U)` for
   quasi-coherent `M, N`, compatible with open restrictions.
3. Naturality of `relativeDifferentialsSectionsEquiv`, yielding the combined functorial
   identification `(⋀[Γ(X, U)]^a Ω[Γ(X, U)⁄R]) ⊗ Γ(F, U) ≃ Γ(Ω^a_{X/R} ⊗ F, U)`.
4. Ordered Čech cohomology bridge: for a finite open cover `U : Fin N → X.Opens` with affine
   nonempty intersections, any concrete ordered Čech `CochainComplex0` naturally isomorphic on
   intersections to `Γ(M, openInter U I)` is acyclic at degree `b` iff `Subsingleton (H^b(X, M))`.
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct MonoidalCategory

namespace AlgebraicGeometry.NoriConnectivityLefschetz

namespace CechDeRham

universe u

/-! ### 1. Affine Sections of Exterior Powers -/

section ExteriorPowerSections

variable {X : Scheme.{u}}

/-- **Sections of exterior powers over affine opens.** For a quasi-coherent `M` whose `n`-th
exterior power is quasi-coherent and an affine open `U`, the sheafification unit
`⋀ⁿ_{Γ(X, U)} Γ(M, U) → Γ(⋀ⁿ M, U)` is bijective. -/
theorem bijective_exteriorPower_unit_app (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (n : ℕ)
    [((SheafOfModules.exteriorPower X.sheaf n).obj M).IsQuasicoherent] :
    Function.Bijective
      (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj M.val)).app
          (op U)) := by
  let P := (PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj M.val
  let S : X.Modules := (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P
  have : S.IsQuasicoherent := (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (SheafOfModules.exteriorPowerIso n M) inferInstance
  let η : P ⟶ S.val :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P
  have : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf (X.presheaf ⋙ forget₂ CommRingCat RingCat)).map η) :=
    (PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app
      (𝟙 X.ringCatSheaf.obj) P).symm ▸
      Presheaf.isLocallyInjective_toSheafify' (J := Opens.grothendieckTopology X) P.presheaf
  have : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf (X.presheaf ⋙ forget₂ CommRingCat RingCat)).map η) :=
    (PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app
      (𝟙 X.ringCatSheaf.obj) P).symm ▸
      Presheaf.isLocallySurjective_toSheafify' (J := Opens.grothendieckTopology X) P.presheaf
  exact hU.bijective_app_of_isLocalizedModule (M := S) η fun f ↦
    M.isLocalizedModule_exteriorPower_map_basicOpen hU f n

/-- The canonical isomorphism `⋀ⁿ_{Γ(X, U)} Γ(M, U) ≅ Γ(⋀ⁿ M, U)` over an affine open `U`. -/
noncomputable def exteriorPowerSectionsIso (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (n : ℕ)
    [((SheafOfModules.exteriorPower X.sheaf n).obj M).IsQuasicoherent] :
    (PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)).exteriorPower n ≅
      (Scheme.Modules.sectionsFunctor U).obj ((SheafOfModules.exteriorPower X.sheaf n).obj M) :=
  (LinearEquiv.ofBijective
    (PresheafOfModules.Hom.app' (R := X.presheaf)
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj M.val)) (op U)).hom
    (bijective_exteriorPower_unit_app M hU n)).toModuleIso ≪≫
  (Scheme.Modules.sectionsFunctor U).mapIso (SheafOfModules.exteriorPowerIso n M).symm

/-- Compatibility of `exteriorPowerSectionsIso` with restriction to a smaller affine open `V ≤ U`.
-/
lemma exteriorPowerSectionsIso_hom_restrict (M : X.Modules) [M.IsQuasicoherent]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (i : V ⟶ U) (n : ℕ)
    [((SheafOfModules.exteriorPower X.sheaf n).obj M).IsQuasicoherent]
    (x : (PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)).exteriorPower n) :
    ((SheafOfModules.exteriorPower X.sheaf n).obj M).val.map i.op
        ((exteriorPowerSectionsIso M hU n).hom x) =
      (exteriorPowerSectionsIso M hV n).hom
        (((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj M.val).map i.op
          x) :=
  Eq.trans
    (PresheafOfModules.naturality_apply (SheafOfModules.exteriorPowerIso n M).inv.val i.op _).symm
    (congrArg _ (PresheafOfModules.naturality_apply
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj M.val)) i.op x).symm)

/-- Helper alias typing `(SheafOfModules.exteriorPower X.sheaf n).obj M` in `X.Modules`. -/
noncomputable abbrev exteriorPowerObj (M : X.Modules) (n : ℕ) : X.Modules :=
  (SheafOfModules.exteriorPower X.sheaf n).obj M

/-- For a smooth scheme `X` over `Spec R`, every exterior power `⋀^n Ω_{X/R}` is
quasi-coherent. -/
instance isQuasicoherent_exteriorPower_relativeDifferentials (R : Type u) [CommRing R]
    (X : Scheme.{u}) [X.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))] (n : ℕ) :
    (exteriorPowerObj (X.relativeDifferentials R) n).IsQuasicoherent := by
  let E := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials R X
  let En := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower X n).obj E
  have hprop :=
    ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent X).obj En).property
  rw [FiniteLocallyFreeSheaf.toQuasicoherent_obj_obj,
    FiniteLocallyFreeSheaf.exteriorPower_obj_obj,
    FiniteLocallyFreeSheaf.relativeDifferentials_obj] at hprop
  exact hprop

end ExteriorPowerSections

/-! ### 2. Affine Sections of Tensor Products -/

section TensorSections

variable {X : Scheme.{u}}

/-- The restriction map of the sectionwise tensor presheaf `M.val ⊗ N.val` from an affine open `U`
to a basic open `D(f)` is localization at `powers f`. -/
theorem isLocalizedModule_tensorObj_map_basicOpen (M N : X.Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, U)) :
    IsLocalizedModule (.powers f)
      (((M.val ⊗ N.val : PresheafOfModulesOfCommRing.{u} X.presheaf).map
        (homOfLE (X.basicOpen_le f)).op).hom) := by
  let i : X.basicOpen f ⟶ U := homOfLE (X.basicOpen_le f)
  let _ : IsLocalization (.powers f) Γ(X, X.basicOpen f) := hU.isLocalization_basicOpen f
  let M₀ := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)
  let N₀ := PresheafOfModulesOfCommRing.obj (R := X.presheaf) N.val (op U)
  let M₁ := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op (X.basicOpen f))
  let N₁ := PresheafOfModulesOfCommRing.obj (R := X.presheaf) N.val (op (X.basicOpen f))
  let _ : Module Γ(X, U) M₁ := Module.compHom M₁ (X.presheaf.map i.op).hom
  let _ : Module Γ(X, U) N₁ := Module.compHom N₁ (X.presheaf.map i.op).hom
  have _ : IsScalarTower Γ(X, U) Γ(X, X.basicOpen f) M₁ :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : IsScalarTower Γ(X, U) Γ(X, X.basicOpen f) N₁ :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let φM : M₀ →ₗ[Γ(X, U)] M₁ := (PresheafOfModulesOfCommRing.map M.val i.op).hom
  let φN : N₀ →ₗ[Γ(X, U)] N₁ := (PresheafOfModulesOfCommRing.map N.val i.op).hom
  have hφM : φM = M.basicOpenRestrict f := by
    ext m; exact (M.basicOpenRestrict_apply f m).symm
  have hφN : φN = N.basicOpenRestrict f := by
    ext n; exact (N.basicOpenRestrict_apply f n).symm
  have _ : IsLocalizedModule (.powers f) φM := hφM.symm ▸ M.isLocalizedModule_basicOpenRestrict hU f
  have _ : IsLocalizedModule (.powers f) φN := hφN.symm ▸ N.isLocalizedModule_basicOpenRestrict hU f
  have hloc : IsLocalizedModule (.powers f) (TensorProduct.map φM φN) := inferInstance
  let e : M₁ ⊗[Γ(X, X.basicOpen f)] N₁ ≃ₗ[Γ(X, X.basicOpen f)] M₁ ⊗[Γ(X, U)] N₁ :=
    IsLocalization.moduleTensorEquiv (.powers f) Γ(X, X.basicOpen f) M₁ N₁
  let eR : (M₁ ⊗[Γ(X, U)] N₁) ≃ₗ[Γ(X, U)]
      (ModuleCat.restrictScalars (X.presheaf.map i.op).hom).obj
        ((M.val ⊗ N.val : PresheafOfModulesOfCommRing.{u} X.presheaf).obj (op (X.basicOpen f))) :=
    { toFun := e.symm
      invFun := e
      left_inv := e.apply_symm_apply
      right_inv := e.symm_apply_apply
      map_add' := e.symm.map_add
      map_smul' := fun r x ↦ by
        change e.symm (r • x) = (X.presheaf.map i.op).hom r • e.symm x
        rw [← algebraMap_smul Γ(X, X.basicOpen f) r x, e.symm.map_smul]
        rfl }
  have hcomp : eR.toLinearMap.comp (TensorProduct.map φM φN) =
      ((M.val ⊗ N.val : PresheafOfModulesOfCommRing.{u} X.presheaf).map i.op).hom := by
    apply TensorProduct.ext'
    intro m n
    change e.symm (φM m ⊗ₜ[Γ(X, U)] φN n) =
      (M.val ⊗ N.val : PresheafOfModulesOfCommRing.{u} X.presheaf).map i.op (m ⊗ₜ[Γ(X, U)] n)
    exact e.symm_apply_eq.mpr rfl
  rw [← hcomp]
  exact IsLocalizedModule.of_linearEquiv (.powers f) (TensorProduct.map φM φN) eR

/-- On any affine open `U`, the lax monoidal tensor pairing
`Γ(M, U) ⊗[Γ(X, U)] Γ(N, U) → Γ(M ⊗ N, U)` is bijective for quasi-coherent `M, N`. -/
theorem bijective_sectionsFunctor_μ (M N : X.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M N) := by
  let P : PresheafOfModulesOfCommRing.{u} X.presheaf := M.val ⊗ N.val
  let S : X.Modules := (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P
  have hMN : (M ⊗ N).IsQuasicoherent := Scheme.Modules.isQuasicoherent_tensorObj X M N
  have : S.IsQuasicoherent := (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (M.tensorUnderlyingIso N) hMN
  let adj := PresheafOfModules.sheafificationAdjunction
    (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)
  let η : P ⟶ S.val := adj.unit.app P
  have : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf (X.presheaf ⋙ forget₂ CommRingCat RingCat)).map η) :=
    (PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app
      (𝟙 X.ringCatSheaf.obj) P).symm ▸
      Presheaf.isLocallyInjective_toSheafify' (J := Opens.grothendieckTopology X) P.presheaf
  have : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf (X.presheaf ⋙ forget₂ CommRingCat RingCat)).map η) :=
    (PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app
      (𝟙 X.ringCatSheaf.obj) P).symm ▸
      Presheaf.isLocallySurjective_toSheafify' (J := Opens.grothendieckTopology X) P.presheaf
  have hη : Function.Bijective (η.app (op U)) :=
    hU.bijective_app_of_isLocalizedModule (M := S) η fun f ↦
      isLocalizedModule_tensorObj_map_basicOpen M N hU f
  have hiso : Function.Bijective ((M.tensorUnderlyingIso N).inv.val.app (op U)) := by
    let e := (Scheme.Modules.sectionsFunctor U).mapIso (M.tensorUnderlyingIso N).symm
    exact e.toLinearEquiv.bijective
  let adj' := TauCeti.SheafOfModules.sheafificationForgetAdjunction X.sheaf
  let u : S ⟶ S := (adj.homEquiv P S).symm (adj'.unit.app P)
  let v : S ⟶ S := (adj'.homEquiv P S).symm (adj.unit.app P)
  have hu : η ≫ u.val = adj'.unit.app P :=
    (adj.homEquiv_unit P S u).symm.trans ((adj.homEquiv P S).apply_symm_apply _)
  have hv : adj'.unit.app P ≫ v.val = η :=
    (adj'.homEquiv_unit P S v).symm.trans ((adj'.homEquiv P S).apply_symm_apply _)
  have huv : u ≫ v = 𝟙 S := (adj.homEquiv P S).injective <|
    (adj.homEquiv_unit P S (u ≫ v)).trans <|
      (((Category.assoc η u.val v.val).symm.trans (congrArg (· ≫ v.val) hu)).trans
        (hv.trans (Category.comp_id η).symm)).trans
        (adj.homEquiv_unit P S (𝟙 S)).symm
  have hvu : v ≫ u = 𝟙 S := (adj'.homEquiv P S).injective <|
    (adj'.homEquiv_unit P S (v ≫ u)).trans <|
      (((Category.assoc (adj'.unit.app P) v.val u.val).symm.trans (congrArg (· ≫ u.val) hv)).trans
        (hu.trans (Category.comp_id (adj'.unit.app P)).symm)).trans
        (adj'.homEquiv_unit P S (𝟙 S)).symm
  let uIso : S ≅ S := ⟨u, v, huv, hvu⟩
  have hu_bij : Function.Bijective (uIso.hom.val.app (op U)) :=
    ((Scheme.Modules.sectionsFunctor U).mapIso uIso).toLinearEquiv.bijective
  have hμ : (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M N : _ → _) =
      ((M.tensorUnderlyingIso N).inv.val.app (op U)) ∘
        (uIso.hom.val.app (op U)) ∘ (η.app (op U)) := by
    funext x
    have hfm := congrArg (fun α ↦ α.app (op U) x)
      (TauCeti.SheafOfModules.forget_μ (R := X.sheaf) M N)
    have hη' := congrArg (fun α ↦ α.app (op U) x) hu
    exact hfm.trans (congrArg ((M.tensorUnderlyingIso N).inv.val.app (op U)) hη'.symm)
  rw [hμ]
  exact hiso.comp (hu_bij.comp hη)

/-- The canonical `Γ(X, U)`-linear equivalence `Γ(M, U) ⊗[Γ(X, U)] Γ(N, U) ≃ₗ[Γ(X, U)] Γ(M ⊗ N, U)`
on an affine open `U` for quasi-coherent `M, N`. -/
noncomputable def tensorSectionsEquiv (M N : X.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) :
    (Γ(M, U) ⊗[Γ(X, U)] Γ(N, U)) ≃ₗ[Γ(X, U)] Γ(M ⊗ N, U) :=
  LinearEquiv.ofBijective
    (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M N).hom
    (bijective_sectionsFunctor_μ M N hU)

@[simp]
lemma tensorSectionsEquiv_tmul (M N : X.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (s : Γ(M, U)) (t : Γ(N, U)) :
    tensorSectionsEquiv M N hU (s ⊗ₜ[Γ(X, U)] t) =
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M N (s ⊗ₜ[Γ(X, U)] t) := rfl

lemma tensorSectionsEquiv_restrict (M N : X.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (j : V ⟶ U)
    (s : Γ(M, U)) (t : Γ(N, U)) :
    (M ⊗ N).presheaf.map j.op (tensorSectionsEquiv M N hU (s ⊗ₜ[Γ(X, U)] t)) =
      tensorSectionsEquiv M N hV (M.presheaf.map j.op s ⊗ₜ[Γ(X, V)] N.presheaf.map j.op t) :=
  Scheme.Modules.presheaf_map_sectionsFunctor_μ_tmul M N j s t

end TensorSections

/-! ### 3. Naturality of Relative Differentials and Exterior Powers on Affine Opens -/

section DeRhamSections

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

/-- The `R`-algebra structure on `Γ(X, U)` induced by `X ↘ Spec R`. -/
noncomputable abbrev sectionsAlgebra (U : X.Opens) : Algebra R Γ(X, U) :=
  ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra

/-- The restriction map `Γ(X, U) →ₐ[R] Γ(X, V)` along an inclusion `i : V ⟶ U` of opens. -/
noncomputable def restrictAlgHom {U V : X.Opens} (i : V ⟶ U) :
    let _ := sectionsAlgebra R X U
    let _ := sectionsAlgebra R X V
    Γ(X, U) →ₐ[R] Γ(X, V) :=
  let _ := sectionsAlgebra R X U
  let _ := sectionsAlgebra R X V
  { (X.presheaf.map i.op).hom with
    commutes' := fun r ↦ by
      have h := congrArg (fun f ↦ f.hom r) ((X.baseRingToStructurePresheaf R).naturality i.op)
      simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
        CommRingCat.hom_comp, RingHom.comp_apply] at h
      exact h.symm }

@[simp]
lemma restrictAlgHom_apply {U V : X.Opens} (i : V ⟶ U) (a : Γ(X, U)) :
    restrictAlgHom R X i a = X.presheaf.map i.op a := rfl

/-- Naturality of `TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv` under restriction
to a smaller affine open `V ⟶ U`. -/
lemma relativeDifferentialsSectionsEquiv_restrict {U V : X.affineOpens} (i : V.1 ⟶ U.1)
    (ω : let _ := sectionsAlgebra R X U.1; Ω[Γ(X, U.1)⁄R]) :
    let _ := sectionsAlgebra R X U.1
    let _ := sectionsAlgebra R X V.1
    (X.relativeDifferentials R).presheaf.map i.op
        (TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv R X U ω) =
      TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv R X V
        (kaehlerMapAlgHom (restrictAlgHom R X i) ω) := by
  let _ := sectionsAlgebra R X U.1
  let _ := sectionsAlgebra R X V.1
  have hω : ω ∈ Submodule.span Γ(X, U.1) (Set.range (KaehlerDifferential.D R Γ(X, U.1))) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    rw [TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv_D,
      kaehlerMapAlgHom_D, restrictAlgHom_apply,
      TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv_D]
    exact ((X.universalDerivation R).d_map i.op a).symm
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
  | smul b y _ hy =>
    rw [map_smul, (X.relativeDifferentials R).map_smul, hy, kaehlerMapAlgHom_smul,
      restrictAlgHom_apply, map_smul]

/-- Functorial identification of sections of `⋀^a Ω_{X/R}` on an affine open `U` of a smooth
scheme `X / Spec R` with `⋀[Γ(X, U)]^a Ω[Γ(X, U)⁄R]`. -/
noncomputable def exteriorDiffSectionsEquiv [Smooth (X ↘ Spec (.of R))] (U : X.affineOpens)
    (a : ℕ) :
    let _ := sectionsAlgebra R X U.1
    (⋀[Γ(X, U.1)]^a Ω[Γ(X, U.1)⁄R]) ≃ₗ[Γ(X, U.1)]
      Γ(exteriorPowerObj (X.relativeDifferentials R) a, U.1) :=
  let _ := sectionsAlgebra R X U.1
  ((TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv R X U).exteriorPower a).trans
    (exteriorPowerSectionsIso (X.relativeDifferentials R) U.2 a).toLinearEquiv

lemma exteriorDiffSectionsEquiv_ιMulti [Smooth (X ↘ Spec (.of R))] (U : X.affineOpens) (a : ℕ)
    (v : Fin a → (let _ := sectionsAlgebra R X U.1; Ω[Γ(X, U.1)⁄R])) :
    let _ := sectionsAlgebra R X U.1
    exteriorDiffSectionsEquiv R X U a (exteriorPower.ιMulti Γ(X, U.1) a v) =
      (exteriorPowerSectionsIso (X.relativeDifferentials R) U.2 a).hom
        (ModuleCat.exteriorPower.mk (n := a)
          (fun j ↦ TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv R X U (v j))) := by
  let _ := sectionsAlgebra R X U.1
  change (exteriorPowerSectionsIso (X.relativeDifferentials R) U.2 a).hom
      (((TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv R X U).exteriorPower a)
        (exteriorPower.ιMulti Γ(X, U.1) a v)) = _
  rw [LinearEquiv.exteriorPower_apply_ιMulti]
  rfl

private lemma presheaf_map_smul_aux {Y : Scheme.{u}} (M : Y.Modules) {U V : Y.Opens} (i : V ⟶ U)
    (r : Γ(Y, U)) (s : Γ(M, U)) :
    M.presheaf.map i.op (r • s) = Y.presheaf.map i.op r • M.presheaf.map i.op s :=
  M.map_smul i r s

/-- Compatibility of `exteriorDiffSectionsEquiv` with restriction `V ⟶ U` of affine opens. -/
lemma exteriorDiffSectionsEquiv_restrict [Smooth (X ↘ Spec (.of R))] {U V : X.affineOpens}
    (i : V.1 ⟶ U.1) (a : ℕ)
    (ω : let _ := sectionsAlgebra R X U.1; ⋀[Γ(X, U.1)]^a Ω[Γ(X, U.1)⁄R]) :
    let _ := sectionsAlgebra R X U.1
    let _ := sectionsAlgebra R X V.1
    (exteriorPowerObj (X.relativeDifferentials R) a).presheaf.map i.op
        (exteriorDiffSectionsEquiv R X U a ω) =
      exteriorDiffSectionsEquiv R X V a
        (CechCartier.extFormHom (restrictAlgHom R X i) a ω) := by
  let _ := sectionsAlgebra R X U.1
  let _ := sectionsAlgebra R X V.1
  let M : X.Modules := exteriorPowerObj (X.relativeDifferentials R) a
  let eU := exteriorDiffSectionsEquiv R X U a
  let eV := exteriorDiffSectionsEquiv R X V a
  let f := CechCartier.extFormHom (restrictAlgHom R X i) a
  have hω : ω ∈ Submodule.span Γ(X, U.1) (Set.range (exteriorPower.ιMulti Γ(X, U.1) a)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hω using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    rw [CechCartier.extFormHom_ιMulti, exteriorDiffSectionsEquiv_ιMulti,
      exteriorDiffSectionsEquiv_ιMulti]
    refine (exteriorPowerSectionsIso_hom_restrict
      (X.relativeDifferentials R) U.2 V.2 i a _).trans ?_
    apply congrArg (exteriorPowerSectionsIso (X.relativeDifferentials R) V.2 a).hom
    have hmk := PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk (R := X.presheaf) a
      (X.relativeDifferentials R).val i.op
      (fun j ↦ TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv R X U (v j))
    refine hmk.trans ?_
    apply congrArg (ModuleCat.exteriorPower.mk (n := a))
    funext j
    exact relativeDifferentialsSectionsEquiv_restrict R X i (v j)
  | zero =>
    calc M.presheaf.map i.op (eU 0)
        = M.presheaf.map i.op 0 := congrArg (M.presheaf.map i.op) eU.map_zero
      _ = 0 := map_zero (M.presheaf.map i.op).hom
      _ = eV 0 := eV.map_zero.symm
      _ = eV (f 0) := congrArg eV f.map_zero.symm
  | add y z _ _ hy hz =>
    calc M.presheaf.map i.op (eU (y + z))
        = M.presheaf.map i.op (eU y + eU z) := congrArg (M.presheaf.map i.op) (eU.map_add y z)
      _ = M.presheaf.map i.op (eU y) + M.presheaf.map i.op (eU z) :=
          map_add (M.presheaf.map i.op).hom (eU y) (eU z)
      _ = eV (f y) + eV (f z) := congrArg₂ (· + ·) hy hz
      _ = eV (f y + f z) := (eV.map_add (f y) (f z)).symm
      _ = eV (f (y + z)) := congrArg eV (f.map_add y z).symm
  | smul b y _ hy =>
    calc M.presheaf.map i.op (eU (b • y))
        = M.presheaf.map i.op (b • eU y) := congrArg (M.presheaf.map i.op) (eU.map_smul b y)
      _ = X.presheaf.map i.op b • M.presheaf.map i.op (eU y) :=
          presheaf_map_smul_aux M i b (eU y)
      _ = X.presheaf.map i.op b • eV (f y) := congrArg (X.presheaf.map i.op b • ·) hy
      _ = restrictAlgHom R X i b • eV (f y) :=
          congrArg (· • eV (f y)) (restrictAlgHom_apply R X i b).symm
      _ = eV (restrictAlgHom R X i b • f y) := (eV.map_smul (restrictAlgHom R X i b) (f y)).symm
      _ = eV (f (b • y)) :=
          congrArg eV (CechCartier.extFormHom_smul (restrictAlgHom R X i) a b y).symm

/-- Functorial identification of sections of `⋀^a Ω_{X/R} ⊗ F` on an affine open `U` of a smooth
scheme `X / Spec R` for any quasi-coherent `F`. -/
noncomputable def deRhamTensorSectionsEquiv [Smooth (X ↘ Spec (.of R))] (U : X.affineOpens)
    (a : ℕ) (F : X.Modules) [F.IsQuasicoherent] :
    let _ := sectionsAlgebra R X U.1
    ((⋀[Γ(X, U.1)]^a Ω[Γ(X, U.1)⁄R]) ⊗[Γ(X, U.1)] Γ(F, U.1)) ≃ₗ[Γ(X, U.1)]
      Γ(exteriorPowerObj (X.relativeDifferentials R) a ⊗ F, U.1) :=
  let _ := sectionsAlgebra R X U.1
  (TensorProduct.congr (exteriorDiffSectionsEquiv R X U a)
    (LinearEquiv.refl Γ(X, U.1) Γ(F, U.1))).trans
    (tensorSectionsEquiv (exteriorPowerObj (X.relativeDifferentials R) a) F U.2)

/-- Compatibility of `deRhamTensorSectionsEquiv` with restriction `V ⟶ U` on pure tensors. -/
lemma deRhamTensorSectionsEquiv_restrict_tmul [Smooth (X ↘ Spec (.of R))] {U V : X.affineOpens}
    (i : V.1 ⟶ U.1) (a : ℕ) (F : X.Modules) [F.IsQuasicoherent]
    (ω : let _ := sectionsAlgebra R X U.1; ⋀[Γ(X, U.1)]^a Ω[Γ(X, U.1)⁄R]) (s : Γ(F, U.1)) :
    let _ := sectionsAlgebra R X U.1
    let _ := sectionsAlgebra R X V.1
    (exteriorPowerObj (X.relativeDifferentials R) a ⊗ F).presheaf.map i.op
        (deRhamTensorSectionsEquiv R X U a F (ω ⊗ₜ[Γ(X, U.1)] s)) =
      deRhamTensorSectionsEquiv R X V a F
        (CechCartier.extFormHom (restrictAlgHom R X i) a ω ⊗ₜ[Γ(X, V.1)]
          F.presheaf.map i.op s) := by
  let _ := sectionsAlgebra R X U.1
  let _ := sectionsAlgebra R X V.1
  dsimp only [deRhamTensorSectionsEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply]
  exact (tensorSectionsEquiv_restrict _ F U.2 V.2 i _ s).trans (by
    rw [exteriorDiffSectionsEquiv_restrict])

end DeRhamSections

/-! ### 4. Ordered Čech Cohomology Bridge -/

section OrderedCechBridge

variable {X : Scheme.{u}} {N : ℕ}

/-- The intersection `⋂_{u ∈ I} U u` associated to a nonempty subset `I : CechCartier.Idx N`. -/
def openInter (U : Fin N → X.Opens) (I : CechCartier.Idx N) : X.Opens :=
  I.1.inf U

lemma openInter_antitone (U : Fin N → X.Opens) {I J : CechCartier.Idx N} (hIJ : I.1 ⊆ J.1) :
    openInter U J ≤ openInter U I :=
  Finset.inf_mono hIJ

/-- Equivalence between strictly increasing simplices `Fin (b + 1) ↪o Fin N` and strictly increasing
tuples `Fin (b + 1) → ULift.{u} (Fin N)`. -/
def uliftSimplexEquiv (N b : ℕ) :
    (Fin (b + 1) ↪o Fin N) ≃ {a : Fin (b + 1) → ULift.{u} (Fin N) // StrictMono a} where
  toFun τ := ⟨fun j ↦ ULift.up (τ j), fun _ _ h ↦ τ.strictMono h⟩
  invFun a := OrderEmbedding.ofStrictMono (fun j ↦ (a.1 j).down) (fun _ _ h ↦ a.2 h)
  left_inv τ := by ext j; rfl
  right_inv a := by ext j; rfl

/-- The categorical product `∏ᶜ (fun j ↦ U (a j).down)` in `X.Opens` equals
`openInter U (supp τ)`. -/
private lemma pi_eq_openInter (U : Fin N → X.Opens) (b : ℕ) (τ : Fin (b + 1) ↪o Fin N) :
    (∏ᶜ fun j : Fin (b + 1) ↦ U ((uliftSimplexEquiv.{u} N b τ).1 j).down) =
      openInter U (CechCartier.supp τ) := by
  apply le_antisymm
  · refine Finset.le_inf fun u hu ↦ ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact leOfHom
      (Pi.π (fun j : Fin (b + 1) ↦ U ((uliftSimplexEquiv.{u} N b τ).1 j).down) j)
  · exact leOfHom (Pi.lift fun j : Fin (b + 1) ↦
      homOfLE (Finset.inf_le (Finset.mem_image_of_mem τ (Finset.mem_univ j))))

/-- Evaluation of a finite sum of morphisms in `AddCommGrpCat`. -/
private lemma addCommGrpCat_sum_apply {A B : AddCommGrpCat.{u}} {ι : Type*}
    (s : Finset ι) (f : ι → (A ⟶ B)) (x : A) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddCommGrpCat.hom_add_apply, ih]

/-- For a `CochainComplex AddCommGrpCat ℕ`, exactness at `b` matches the elementwise
cocycle/coboundary condition. -/
private lemma exactAt_iff_elementwise (K : CochainComplex AddCommGrpCat.{u} ℕ) (b : ℕ) :
    K.ExactAt b ↔
      match b with
      | 0 => ∀ x : K.X 0, K.d 0 1 x = 0 → x = 0
      | b' + 1 => ∀ x : K.X (b' + 1), K.d (b' + 1) (b' + 2) x = 0 →
          ∃ y : K.X b', K.d b' (b' + 1) y = x := by
  have hnext (n : ℕ) : (ComplexShape.up ℕ).next n = n + 1 :=
    ComplexShape.next_eq' (ComplexShape.up ℕ) rfl
  cases b with
  | zero =>
    rw [K.exactAt_iff' 0 0 1 CochainComplex.prev_nat_zero (hnext 0), ShortComplex.ab_exact_iff]
    change (∀ x : K.X 0, K.d 0 1 x = 0 → ∃ y : K.X 0, K.d 0 0 y = x) ↔ _
    have hd0 : K.d 0 0 = 0 := K.shape 0 0 (by simp)
    rw [hd0]
    constructor
    · intro h x hx
      obtain ⟨y, hy⟩ := h x hx
      exact hy.symm
    · intro h x hx
      exact ⟨0, (h x hx).symm⟩
  | succ b' =>
    rw [K.exactAt_iff' b' (b' + 1) (b' + 2) (CochainComplex.prev_nat_succ b') (hnext (b' + 1)),
      ShortComplex.ab_exact_iff]
    rfl

/-- **Ordered Čech Cohomology Bridge**: let `U : Fin N → X.Opens` be a finite open cover of `X`
with affine nonempty intersections `openInter U I`, and let `M` be a quasi-coherent `𝒪_X`-module.
Suppose `C : CochainComplex0` is an ordered Čech cochain complex on a family of abelian groups
`G I` equipped with restriction-compatible additive equivalences `e I : G I ≃+ Γ(M, openInter U I)`.
Then for every degree `b : ℕ`, `C.AcyclicAt b ↔ Subsingleton (Scheme.Modules.Cohomology M b)`. -/
theorem orderedCech_acyclicAt_iff_subsingleton_cohomology
    (U : Fin N → X.Opens)
    (hU : ∀ I : CechCartier.Idx N, IsAffineOpen (openInter U I))
    (hcover : ⨆ i : Fin N, U i = ⊤)
    (M : X.Modules) [M.IsQuasicoherent]
    (G : CechCartier.Idx N → Type u) [∀ I, AddCommGroup (G I)]
    (res : ∀ {I J : CechCartier.Idx N}, I.1 ⊆ J.1 → G I →+ G J)
    (e : ∀ I : CechCartier.Idx N, G I ≃+ Γ(M, openInter U I))
    (he : ∀ {I J : CechCartier.Idx N} (hIJ : I.1 ⊆ J.1) (x : G I),
      e J (res hIJ x) = M.presheaf.map (homOfLE (openInter_antitone U hIJ)).op (e I x))
    (C : CochainComplex0.{u})
    (eX : ∀ b, C.X b ≃+ (∀ τ : Fin (b + 1) ↪o Fin N, G (CechCartier.supp τ)))
    (hCd : ∀ b (x : C.X b) (τ : Fin (b + 2) ↪o Fin N),
      eX (b + 1) (C.d b x) τ =
        ∑ i : Fin (b + 2), (-1 : ℤ) ^ i.1 •
          res (CechCartier.supp_face_subset τ i) (eX b x (CechCartier.face τ i)))
    (b : ℕ) :
    C.AcyclicAt b ↔ Subsingleton (Scheme.Modules.Cohomology M b) := by
  let U' : ULift.{u} (Fin N) → X.Opens := fun i ↦ U i.down
  have hU' : ∀ s : Finset (ULift.{u} (Fin N)), s.Nonempty → IsAffineOpen (s.inf U') := by
    intro s hs
    have hinf : s.inf U' = openInter U ⟨s.image ULift.down, hs.image ULift.down⟩ := by
      simp [openInter, U', Finset.inf_image]
      rfl
    rw [hinf]
    exact hU ⟨s.image ULift.down, hs.image ULift.down⟩
  have hcover' : ⨆ i : ULift.{u} (Fin N), U' i = ⊤ := by
    rw [← hcover]
    apply le_antisymm
    · exact iSup_le fun i ↦ le_iSup U i.down
    · exact iSup_le fun i ↦ le_iSup U' (ULift.up i)
  let P : X.Opensᵒᵖ ⥤ AddCommGrpCat.{u} :=
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).obj
  let K : CochainComplex AddCommGrpCat.{u} ℕ :=
    (TauCeti.CategoryTheory.strictMonoCechComplexFunctor U').obj P
  -- Step 1: `Subsingleton (Cohomology M b) ↔ K.ExactAt b`.
  have hcoh_iff : Subsingleton (Scheme.Modules.Cohomology M b) ↔ K.ExactAt b := by
    let iso1 : ((cechComplexFunctor U').obj P).homology b ≅
        AddCommGrpCat.of (Scheme.Modules.Cohomology M b) :=
      Scheme.Modules.homologyCechComplexIsoCohomology U' hU' hcover' M b
    let iso2 : ((cechComplexFunctor U').obj P).homology b ≅ K.homology b :=
      (TauCeti.CategoryTheory.strictMonoCechComplexHomotopyEquiv U' P).toHomologyIso b
    let isoK : K.homology b ≅ AddCommGrpCat.of (Scheme.Modules.Cohomology M b) :=
      iso2.symm ≪≫ iso1
    rw [HomologicalComplex.exactAt_iff_isZero_homology,
      ← AddCommGrpCat.isZero_of_iff_subsingleton]
    exact ⟨fun h ↦ h.of_iso isoK, fun h ↦ h.of_iso isoK.symm⟩
  -- Step 2: Construct degreewise additive equivalences `φ n : C.X n ≃+ K.X n`.
  let W (n : ℕ) (a : {a : Fin (n + 1) → ULift.{u} (Fin N) // StrictMono a}) : X.Opens :=
    ∏ᶜ fun j : Fin (n + 1) ↦ U' (a.1 j)
  let prodIso (n : ℕ) : K.X n ≅ AddCommGrpCat.of (∀ a, P.obj (op (W n a))) :=
    IsLimit.conePointUniqueUpToIso
      (TauCeti.CategoryTheory.isLimitStrictMonoCechComplexFan U' P n)
      (AddCommGrpCat.HasLimit.productLimitCone (fun a ↦ P.obj (op (W n a)))).isLimit
  have hprodIso_π (n : ℕ) (y : K.X n) (a) :
      ((prodIso n).hom y) a =
        (TauCeti.CategoryTheory.strictMonoCechComplexπ U' P a) y := by
    have h := IsLimit.conePointUniqueUpToIso_hom_comp
      (TauCeti.CategoryTheory.isLimitStrictMonoCechComplexFan U' P n)
      (AddCommGrpCat.HasLimit.productLimitCone (fun a ↦ P.obj (op (W n a)))).isLimit ⟨a⟩
    exact ConcreteCategory.congr_hom h y
  have hW (n : ℕ) (τ : Fin (n + 1) ↪o Fin N) :
      W n (uliftSimplexEquiv.{u} N n τ) = openInter U (CechCartier.supp τ) :=
    pi_eq_openInter U n τ
  let fiberEquiv (n : ℕ) (τ : Fin (n + 1) ↪o Fin N) :
      G (CechCartier.supp τ) ≃+ P.obj (op (W n (uliftSimplexEquiv.{u} N n τ))) :=
    (e (CechCartier.supp τ)).trans
      ((P.mapIso (eqToIso (hW n τ)).op).addCommGroupIsoToAddEquiv)
  let ψHom (n : ℕ) : K.X n →+ (∀ τ : Fin (n + 1) ↪o Fin N, G (CechCartier.supp τ)) :=
    { toFun := fun y τ ↦ (fiberEquiv n τ).symm
        (TauCeti.CategoryTheory.strictMonoCechComplexπ U' P (uliftSimplexEquiv.{u} N n τ) y)
      map_zero' := by funext τ; simp
      map_add' := fun y₁ y₂ ↦ by funext τ; simp }
  have hψ_bij (n : ℕ) : Function.Bijective (ψHom n) := by
    let f1 : K.X n → (∀ a, P.obj (op (W n a))) := (prodIso n).hom
    let f2 : (∀ a, P.obj (op (W n a))) →
        (∀ τ : Fin (n + 1) ↪o Fin N, P.obj (op (W n (uliftSimplexEquiv.{u} N n τ)))) :=
      Equiv.piCongrLeft' (fun a ↦ (P.obj (op (W n a)) : Type u)) (uliftSimplexEquiv.{u} N n).symm
    let f3 : (∀ τ : Fin (n + 1) ↪o Fin N, P.obj (op (W n (uliftSimplexEquiv.{u} N n τ)))) →
        (∀ τ : Fin (n + 1) ↪o Fin N, G (CechCartier.supp τ)) :=
      Equiv.piCongrRight fun τ ↦ (fiberEquiv n τ).symm.toEquiv
    have hcomp : (ψHom n : _ → _) = f3 ∘ f2 ∘ f1 := by
      funext y τ
      change (fiberEquiv n τ).symm
          (TauCeti.CategoryTheory.strictMonoCechComplexπ U' P (uliftSimplexEquiv.{u} N n τ) y) =
        (fiberEquiv n τ).symm (((prodIso n).hom y) (uliftSimplexEquiv.{u} N n τ))
      rw [hprodIso_π]
    rw [hcomp]
    have hf1 : Function.Bijective f1 := (prodIso n).addCommGroupIsoToAddEquiv.bijective
    have hf2 : Function.Bijective f2 :=
      (Equiv.piCongrLeft' (fun a ↦ (P.obj (op (W n a)) : Type u))
        (uliftSimplexEquiv.{u} N n).symm).bijective
    have hf3 : Function.Bijective f3 :=
      (Equiv.piCongrRight fun τ ↦ (fiberEquiv n τ).symm.toEquiv).bijective
    exact hf3.comp (hf2.comp hf1)
  let ψ (n : ℕ) : K.X n ≃+ (∀ τ : Fin (n + 1) ↪o Fin N, G (CechCartier.supp τ)) :=
    AddEquiv.ofBijective (ψHom n) (hψ_bij n)
  let φ (n : ℕ) : C.X n ≃+ K.X n := (eX n).trans (ψ n).symm
  have hπ_φ (n : ℕ) (x : C.X n) (τ : Fin (n + 1) ↪o Fin N) :
      TauCeti.CategoryTheory.strictMonoCechComplexπ U' P (uliftSimplexEquiv.{u} N n τ) (φ n x) =
        fiberEquiv n τ (eX n x τ) := by
    have h1 : ψ n (φ n x) = eX n x := (ψ n).apply_symm_apply (eX n x)
    have h2 : (fiberEquiv n τ).symm
        (TauCeti.CategoryTheory.strictMonoCechComplexπ U' P (uliftSimplexEquiv.{u} N n τ)
          (φ n x)) = eX n x τ := congrFun h1 τ
    exact (fiberEquiv n τ).symm_apply_eq.mp h2
  -- Step 3: Differential compatibility `φ (n + 1) (C.d n x) = K.d n (n + 1) (φ n x)`.
  have hφ_d (n : ℕ) (x : C.X n) : φ (n + 1) (C.d n x) = K.d n (n + 1) (φ n x) := by
    apply (ψ (n + 1)).injective
    funext τ
    apply (fiberEquiv (n + 1) τ).injective
    have hL : fiberEquiv (n + 1) τ (ψ (n + 1) (φ (n + 1) (C.d n x)) τ) =
        fiberEquiv (n + 1) τ (eX (n + 1) (C.d n x) τ) := by
      rw [show ψ (n + 1) (φ (n + 1) (C.d n x)) = eX (n + 1) (C.d n x) from
        (ψ (n + 1)).apply_symm_apply _]
    have hR : fiberEquiv (n + 1) τ (ψ (n + 1) (K.d n (n + 1) (φ n x)) τ) =
        TauCeti.CategoryTheory.strictMonoCechComplexπ U' P (uliftSimplexEquiv.{u} N (n + 1) τ)
          (K.d n (n + 1) (φ n x)) :=
      (fiberEquiv (n + 1) τ).apply_symm_apply _
    rw [hL, hR, hCd, map_sum]
    have hdπ := ConcreteCategory.congr_hom
      (TauCeti.CategoryTheory.strictMonoCechComplexFunctor_obj_d_comp_π U' P n
        (uliftSimplexEquiv.{u} N (n + 1) τ)) (φ n x)
    rw [ConcreteCategory.comp_apply, addCommGrpCat_sum_apply] at hdπ
    rw [hdπ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul]
    apply congrArg
      (fun g : P.obj (op (W (n + 1) (uliftSimplexEquiv.{u} N (n + 1) τ))) ↦
        (-1 : ℤ) ^ i.1 • g)
    rw [ConcreteCategory.comp_apply]
    have harg : TauCeti.CategoryTheory.strictMonoCechComplexπ U' P
          ⟨(uliftSimplexEquiv.{u} N (n + 1) τ).1 ∘ i.succAbove,
            (uliftSimplexEquiv.{u} N (n + 1) τ).2.comp (Fin.strictMono_succAbove i)⟩ (φ n x) =
        fiberEquiv n (CechCartier.face τ i) (eX n x (CechCartier.face τ i)) :=
      hπ_φ n x (CechCartier.face τ i)
    rw [harg]
    let z := eX n x (CechCartier.face τ i)
    have hLHS : fiberEquiv (n + 1) τ (res (CechCartier.supp_face_subset τ i) z) =
        P.map (eqToHom (hW (n + 1) τ) ≫
          homOfLE (openInter_antitone U (CechCartier.supp_face_subset τ i))).op
          (e (CechCartier.supp (CechCartier.face τ i)) z) := by
      change P.map (eqToHom (hW (n + 1) τ)).op
          (e (CechCartier.supp τ) (res (CechCartier.supp_face_subset τ i) z)) = _
      rw [he (CechCartier.supp_face_subset τ i) z]
      change P.map (eqToHom (hW (n + 1) τ)).op
          (P.map (homOfLE (openInter_antitone U (CechCartier.supp_face_subset τ i))).op
            (e (CechCartier.supp (CechCartier.face τ i)) z)) = _
      rw [op_comp, P.map_comp]
      rfl
    have hRHS : P.map (Pi.lift fun j ↦
          Pi.π (fun j' ↦ U' ((uliftSimplexEquiv.{u} N (n + 1) τ).1 j')) (i.succAbove j)).op
          (fiberEquiv n (CechCartier.face τ i) z) =
        P.map ((Pi.lift fun j ↦
          Pi.π (fun j' ↦ U' ((uliftSimplexEquiv.{u} N (n + 1) τ).1 j')) (i.succAbove j)) ≫
          eqToHom (hW n (CechCartier.face τ i))).op
          (e (CechCartier.supp (CechCartier.face τ i)) z) := by
      change P.map _ (P.map (eqToHom (hW n (CechCartier.face τ i))).op
          (e (CechCartier.supp (CechCartier.face τ i)) z)) = _
      rw [op_comp, P.map_comp]
      rfl
    rw [hLHS, hRHS]
    have hmorph : (eqToHom (hW (n + 1) τ) ≫
        homOfLE (openInter_antitone U (CechCartier.supp_face_subset τ i)) :
          W (n + 1) (uliftSimplexEquiv.{u} N (n + 1) τ) ⟶
            openInter U (CechCartier.supp (CechCartier.face τ i))) =
        (Pi.lift fun j ↦
          Pi.π (fun j' ↦ U' ((uliftSimplexEquiv.{u} N (n + 1) τ).1 j')) (i.succAbove j)) ≫
          eqToHom (hW n (CechCartier.face τ i)) :=
      Subsingleton.elim _ _
    rw [hmorph]
  -- Step 4: Conclude `C.AcyclicAt b ↔ K.ExactAt b ↔ Subsingleton (Cohomology M b)`.
  rw [hcoh_iff, exactAt_iff_elementwise]
  cases b with
  | zero =>
    constructor
    · intro h y hy
      apply (φ 0).symm.injective
      rw [map_zero]
      apply h ((φ 0).symm y)
      apply (φ 1).injective
      rw [map_zero, hφ_d, (φ 0).apply_symm_apply, hy]
    · intro h x hx
      apply (φ 0).injective
      rw [map_zero]
      apply h (φ 0 x)
      rw [← hφ_d, hx, map_zero]
  | succ b' =>
    constructor
    · intro h x' hx'
      have hx : C.d (b' + 1) ((φ (b' + 1)).symm x') = 0 := by
        apply (φ (b' + 2)).injective
        rw [map_zero, hφ_d, (φ (b' + 1)).apply_symm_apply, hx']
      obtain ⟨y, hy⟩ := h ((φ (b' + 1)).symm x') hx
      refine ⟨φ b' y, ?_⟩
      rw [← hφ_d, hy, (φ (b' + 1)).apply_symm_apply]
    · intro h x hx
      have hx' : K.d (b' + 1) (b' + 2) (φ (b' + 1) x) = 0 := by
        rw [← hφ_d, hx, map_zero]
      obtain ⟨y', hy'⟩ := h (φ (b' + 1) x) hx'
      refine ⟨(φ b').symm y', ?_⟩
      apply (φ (b' + 1)).injective
      rw [hφ_d, (φ b').apply_symm_apply, hy']

end OrderedCechBridge

end CechDeRham

end AlgebraicGeometry.NoriConnectivityLefschetz
