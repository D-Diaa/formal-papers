module

public import PaperLib.RepresentationTheory.Tensor.ProjectiveIdeal
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Finrank
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.GreenRing

import Mathlib.LinearAlgebra.TensorProduct.Pi
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.StableEquivalent
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Universal

/-!
# Diagonal Tensor `G₀(k[G])`-Module on `K₀(proj k[G])` and the Cartan Ideal

For a field `k` and finite group `G`, let `G₀(k[G]) = ExactK0 (finiteModulesExactStructure k[G])`
be the exact Grothendieck ring of finitely generated `k[G]`-modules under the diagonal tensor
product, and `K₀(proj k[G]) = ExactK0 (finiteProjectiveModulesExactStructure k[G])` be the
Grothendieck group of finitely generated projective `k[G]`-modules, linked by the Cartan
homomorphism `TauCeti.cartanMap k[G] : K₀(proj k[G]) →+ G₀(k[G])`.

This module constructs the diagonal tensor `G₀(k[G])`-module and `repRing k G`-module structures
on `K₀(proj k[G])`, proves `G₀(k[G])`-linearity of `cartanMap k[G]`, defines the Cartan ideal
`cartanIdealK0` and the commutative associative projective tensor product `projMulK0`, and
establishes regular absorption `x • [k[G]] = finrankK0 k k[G] x • [k[G]]`.

## Main declarations

- `TauCeti.projObjToFDRep`, `TauCeti.cartanMap_of_eq_fdRepK0RingEquiv_projObjToFDRep`
- `TauCeti.fdRepTensorProjObj`, `TauCeti.groupAlgebraProjSMulHom`,
  `TauCeti.instSMulGroupAlgebraK0ProjK0`, `TauCeti.instModuleGroupAlgebraK0ProjK0`,
  `TauCeti.instModuleRepRingProjK0`
- `TauCeti.cartanMap_smul`, `TauCeti.cartanLinearMapK0`, `TauCeti.cartanIdealK0`,
  `TauCeti.projMulK0`, `TauCeti.projMulK0_assoc`, `TauCeti.projMulK0_comm`,
  `TauCeti.groupAlgebraRegularProjObj`, `TauCeti.smul_groupAlgebraRegularProjObj`
-/
public section

open CategoryTheory MonoidalCategory
open scoped MonoidAlgebra TensorProduct

namespace TauCeti

universe u

section DiagonalTensorModule

variable {k G : Type u} [Field k] [Group G] [Finite G]

/-- Underlying finite-dimensional `G`-representation of a finitely generated projective
`k[G]`-module `P`. -/
noncomputable abbrev projObjToFDRep (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    FDRep k G :=
  let : Module k P.obj := Module.restrictScalars k k[G] P.obj
  have : IsScalarTower k k[G] P.obj := IsScalarTower.restrictScalars k k[G] P.obj
  have : Module.Finite k P.obj := Module.Finite.trans k[G] P.obj
  FDRep.of (_root_.Representation.ofModule' (k := k) (G := G) P.obj)

/-- Under `TauCeti.fdRepK0RingEquiv`, `cartanMap k[G] [P]` corresponds to `[projObjToFDRep P]`. -/
theorem cartanMap_of_eq_fdRepK0RingEquiv_projObjToFDRep
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    cartanMap k[G] (ExactK0.of.{u} P) =
      fdRepK0RingEquiv k G (ExactK0.of.{u} (projObjToFDRep P)) := by
  let : Module k P.obj := Module.restrictScalars k k[G] P.obj
  have : IsScalarTower k k[G] P.obj := IsScalarTower.restrictScalars k k[G] P.obj
  have : Module.Finite k P.obj := Module.Finite.trans k[G] P.obj
  let ρP := _root_.Representation.ofModule' (k := k) (G := G) P.obj
  have : Module.Finite k[G] ρP.asModule := Module.Finite.of_restrictScalars_finite k k[G] _
  let VP := projObjToFDRep P
  have : Module.Finite k[G] (_root_.Representation.asModule VP.ρ) :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  let eAs : ρP.asModule ≃ₗ[k[G]] P.obj := TauCeti.Representation.ofModule'AsModuleEquiv P.obj
  have hIso : (⟨P.obj, (ModuleCat.isFG_iff P.obj).mpr
      (finiteProjectiveModules_iff.mp P.property).1⟩ : FGModuleCat.{u} k[G]) ≅
      FGModuleCat.of k[G] (_root_.Representation.asModule VP.ρ) := eAs.symm.toFGModuleCatIso
  rw [cartanMap_of, fdRepK0RingEquiv_of VP, ExactK0.of_congr hIso]

private noncomputable def projToFDRepFunctor :
    (finiteProjectiveModules k[G]).FullSubcategory ⥤ FDRep k G where
  obj := projObjToFDRep
  map {P Q} f :=
    let : Module k P.obj := Module.restrictScalars k k[G] P.obj
    have : IsScalarTower k k[G] P.obj := IsScalarTower.restrictScalars k k[G] P.obj
    let : Module k Q.obj := Module.restrictScalars k k[G] Q.obj
    have : IsScalarTower k k[G] Q.obj := IsScalarTower.restrictScalars k k[G] Q.obj
    have : Module.Finite k P.obj := Module.Finite.trans k[G] P.obj
    have : Module.Finite k Q.obj := Module.Finite.trans k[G] Q.obj
    let ρP := _root_.Representation.ofModule' (k := k) (G := G) P.obj
    let ρQ := _root_.Representation.ofModule' (k := k) (G := G) Q.obj
    let hf : ρP.IntertwiningMap ρQ :=
      { toLinearMap := f.hom.hom.restrictScalars k
        isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
            TauCeti.Representation.ofModule'_apply, TauCeti.Representation.ofModule'_apply]
          exact f.hom.hom.map_smul _ _ }
    FDRep.forget₂HomLinearEquiv (projObjToFDRep P) (projObjToFDRep Q) (Rep.ofHom hf)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private instance : (projToFDRepFunctor (k := k) (G := G)).Additive where
  map_add := by intros; ext; rfl

/-- Diagonal tensor product `V ⊗[k] P` of `V : FDRep k G` with a finitely generated projective
`k[G]`-module `P`, bundled in `(finiteProjectiveModules k[G]).FullSubcategory`. -/
noncomputable def fdRepTensorProjObj (V : FDRep k G)
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    (finiteProjectiveModules k[G]).FullSubcategory := by
  let : Module k P.obj := Module.restrictScalars k k[G] P.obj
  have : IsScalarTower k k[G] P.obj := IsScalarTower.restrictScalars k k[G] P.obj
  let ρP := _root_.Representation.ofModule' (k := k) (G := G) P.obj
  let ρV : _root_.Representation k G V := V.ρ
  have : Module.Finite k P.obj := Module.Finite.trans k[G] P.obj
  have hfin : Module.Finite k[G] (ρV.tprod ρP).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  have : Module.Projective k[G] ρP.asModule :=
    Module.Projective.of_equiv (TauCeti.Representation.ofModule'AsModuleEquiv P.obj).symm
  exact ⟨ModuleCat.of k[G] (ρV.tprod ρP).asModule,
    finiteProjectiveModules_iff.mpr ⟨hfin, inferInstance⟩⟩

/-- Underlying `k[G]`-module of `TauCeti.fdRepTensorProjObj V P`. -/
@[simp, grind =]
theorem fdRepTensorProjObj_obj (V : FDRep k G)
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    (fdRepTensorProjObj V P).obj =
      (let : Module k P.obj := Module.restrictScalars k k[G] P.obj
      have : IsScalarTower k k[G] P.obj := IsScalarTower.restrictScalars k k[G] P.obj
      ModuleCat.of k[G]
        (_root_.Representation.tprod V.ρ
          (_root_.Representation.ofModule' (k := k) (G := G) P.obj)).asModule) := (rfl)

private noncomputable def fdRepTensorRightProjFunctor
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    FDRep k G ⥤ (finiteProjectiveModules k[G]).FullSubcategory :=
  (finiteProjectiveModules k[G]).lift
    (tensorRight (projObjToFDRep P) ⋙
      forget₂ (FDRep k G) (Rep.{u} k G) ⋙ Rep.toModuleMonoidAlgebra.{u, u, u})
    fun V ↦ (fdRepTensorProjObj V P).property

private instance (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    (fdRepTensorRightProjFunctor P).Additive := by
  have : (fdRepTensorRightProjFunctor P ⋙ (finiteProjectiveModules k[G]).ι).Additive :=
    inferInstanceAs (tensorRight (projObjToFDRep P) ⋙
      forget₂ (FDRep k G) (Rep.{u} k G) ⋙ Rep.toModuleMonoidAlgebra.{u, u, u}).Additive
  exact Functor.additive_of_comp_faithful _ (finiteProjectiveModules k[G]).ι

private theorem isConflationExact_fdRepTensorRightProjFunctor
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    (ExactStructure.abelian (FDRep k G)).IsConflationExact
      (finiteProjectiveModulesExactStructure k[G]) (fdRepTensorRightProjFunctor P) where
  map_conflation {S} hS := by
    rw [ExactStructure.abelian_conflation] at hS
    rw [finiteProjectiveModulesExactStructure_conflation_iff, ← ShortComplex.map_comp]
    have h1 := FDRep.shortExact_map_tensorRight hS (projObjToFDRep P)
    have h2 := (isConflationExact_fdRepEquivalence_functor k G).map_conflation
      ((ExactStructure.abelian_conflation _).mpr h1)
    rw [finiteModulesExactStructure_conflation_iff, ← ShortComplex.map_comp] at h2
    exact ShortComplex.shortExact_of_iso
      ((S.map (tensorRight (projObjToFDRep P))).mapNatIso
        (eqToIso (fdRepEquivalence_functor_comp_ι k G))) h2

private noncomputable def fdRepTensorLeftProjFunctor (V : FDRep k G) :
    (finiteProjectiveModules k[G]).FullSubcategory ⥤
      (finiteProjectiveModules k[G]).FullSubcategory :=
  (finiteProjectiveModules k[G]).lift
    (projToFDRepFunctor ⋙ tensorLeft V ⋙
      forget₂ (FDRep k G) (Rep.{u} k G) ⋙ Rep.toModuleMonoidAlgebra.{u, u, u})
    fun P ↦ (fdRepTensorProjObj V P).property

private instance (V : FDRep k G) : (fdRepTensorLeftProjFunctor V).Additive := by
  have : (fdRepTensorLeftProjFunctor V ⋙ (finiteProjectiveModules k[G]).ι).Additive :=
    inferInstanceAs (projToFDRepFunctor ⋙ tensorLeft V ⋙
      forget₂ (FDRep k G) (Rep.{u} k G) ⋙ Rep.toModuleMonoidAlgebra.{u, u, u}).Additive
  exact Functor.additive_of_comp_faithful _ (finiteProjectiveModules k[G]).ι

private noncomputable def fdRepProjBiadditiveInvariant :
    ExactK0.BiadditiveInvariant (ExactStructure.abelian (FDRep k G))
      (finiteProjectiveModulesExactStructure k[G])
      (ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) where
  obj V P := ExactK0.of.{u} (fdRepTensorProjObj V P)
  map_iso₁ {V V'} e P := ExactK0.of_congr.{u} ((fdRepTensorRightProjFunctor P).mapIso e)
  map_conflation₂ V {S} hS := by
    have hexact : (finiteProjectiveModulesExactStructure k[G]).IsConflationExact
        (finiteProjectiveModulesExactStructure k[G]) (fdRepTensorLeftProjFunctor V) := by
      rw [finiteProjectiveModulesExactStructure_eq_split]
      exact ExactStructure.isConflationExact_split _
    exact ExactK0.of_conflation.{u} (hexact.map_conflation hS)
  map_conflation₁ {S} hS P :=
    ExactK0.of_conflation.{u} ((isConflationExact_fdRepTensorRightProjFunctor P).map_conflation hS)

variable (k G) in
/-- Biadditive action homomorphism `G₀(k[G]) →+ K₀(proj k[G]) →+ K₀(proj k[G])` induced by
diagonal tensoring of representations with finitely generated projective `k[G]`-modules. -/
noncomputable def groupAlgebraProjSMulHom :
    ExactK0.{u} (finiteModulesExactStructure k[G]) →+
      ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]) →+
        ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]) :=
  (ExactK0.BiadditiveInvariant.bilift.{u, u}
    (fdRepProjBiadditiveInvariant (k := k) (G := G))).comp
      (fdRepK0RingEquiv k G).symm.toAddMonoidHom

/-- On generator classes `[V]` and `[P]`, `groupAlgebraProjSMulHom` sends `([V], [P])` to
`[V ⊗_k P]`. -/
theorem groupAlgebraProjSMulHom_fdRepK0RingEquiv_of_of (V : FDRep k G)
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    groupAlgebraProjSMulHom k G (fdRepK0RingEquiv k G (ExactK0.of.{u} V)) (ExactK0.of.{u} P) =
      ExactK0.of.{u} (fdRepTensorProjObj V P) := by
  have h : (fdRepK0RingEquiv k G).symm.toAddMonoidHom
      (fdRepK0RingEquiv k G (ExactK0.of.{u} V)) = ExactK0.of.{u} V :=
    (fdRepK0RingEquiv k G).symm_apply_apply (ExactK0.of.{u} V)
  rw [groupAlgebraProjSMulHom, AddMonoidHom.comp_apply, h,
    ExactK0.BiadditiveInvariant.bilift_of_of]
  rfl

/-- Unitality of `groupAlgebraProjSMulHom`: `1` in `G₀(k[G])` acts as the identity on
`K₀(proj k[G])`. -/
theorem groupAlgebraProjSMulHom_one
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    groupAlgebraProjSMulHom k G 1 u = u := by
  refine DFunLike.congr_fun (ExactK0.hom_ext
    (f := groupAlgebraProjSMulHom k G 1) (g := AddMonoidHom.id _) fun P ↦ ?_) u
  rw [← map_one (fdRepK0RingEquiv k G), ExactK0.one_def,
    groupAlgebraProjSMulHom_fdRepK0RingEquiv_of_of, AddMonoidHom.id_apply]
  let : Module k P.obj := Module.restrictScalars k k[G] P.obj
  have : IsScalarTower k k[G] P.obj := IsScalarTower.restrictScalars k k[G] P.obj
  let ρP := _root_.Representation.ofModule' (k := k) (G := G) P.obj
  let U : FDRep k G := 𝟙_ (FDRep k G)
  let e2 : (_root_.Representation.tprod U.ρ ρP).asModule ≃ₗ[k[G]] P.obj :=
    (TauCeti.Representation.asModuleLinearEquivOfEquiv
      (_root_.Representation.TensorProduct.lid k ρP)).trans
      (TauCeti.Representation.ofModule'AsModuleEquiv P.obj)
  exact ExactK0.of_congr.{u} (ObjectProperty.isoMk _
    (eqToIso (fdRepTensorProjObj_obj U P) ≪≫ e2.toModuleIso))

/-- Multiplicativity of `groupAlgebraProjSMulHom` in the `G₀(k[G])` variable. -/
theorem groupAlgebraProjSMulHom_mul
    (x y : ExactK0.{u} (finiteModulesExactStructure k[G]))
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    groupAlgebraProjSMulHom k G (x * y) u =
      groupAlgebraProjSMulHom k G x (groupAlgebraProjSMulHom k G y u) := by
  refine DFunLike.congr_fun (AddMonoidHom.ext_iff₂.1
    (fdRepK0RingEquiv_hom_ext₂
      (f := AddMonoidHom.mul.compr₂ (groupAlgebraProjSMulHom k G))
      (g := ((AddMonoidHom.compHom (M := ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]))
        ).comp (groupAlgebraProjSMulHom k G)).compl₂ (groupAlgebraProjSMulHom k G))
      fun V W ↦ ExactK0.hom_ext fun P ↦ ?_) x y) u
  simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.mul_apply, AddMonoidHom.compHom_apply_apply, ← map_mul, ExactK0.of_mul_of,
    groupAlgebraProjSMulHom_fdRepK0RingEquiv_of_of]
  let : Module k P.obj := Module.restrictScalars k k[G] P.obj
  have : IsScalarTower k k[G] P.obj := IsScalarTower.restrictScalars k k[G] P.obj
  let : Module k (fdRepTensorProjObj W P).obj :=
    Module.restrictScalars k k[G] (fdRepTensorProjObj W P).obj
  have : IsScalarTower k k[G] (fdRepTensorProjObj W P).obj :=
    IsScalarTower.restrictScalars k k[G] (fdRepTensorProjObj W P).obj
  let ρP := _root_.Representation.ofModule' (k := k) (G := G) P.obj
  let ρWP := _root_.Representation.ofModule' (k := k) (G := G) (fdRepTensorProjObj W P).obj
  let eWP : ρWP.Equiv (_root_.Representation.tprod W.ρ ρP) :=
    TauCeti.Representation.equivOfAsModuleLinearEquiv
      (TauCeti.Representation.ofModule'AsModuleEquiv (fdRepTensorProjObj W P).obj)
  let VW : FDRep k G := V ⊗ W
  let eAssoc : (_root_.Representation.tprod VW.ρ ρP).Equiv
      (_root_.Representation.tprod V.ρ ρWP) :=
    (_root_.Representation.TensorProduct.assoc V.ρ W.ρ ρP).trans
      (_root_.Representation.Equiv.tprod (.refl V.ρ) eWP.symm)
  exact ExactK0.of_congr.{u} (ObjectProperty.isoMk _
    (eqToIso (fdRepTensorProjObj_obj VW P) ≪≫
      (TauCeti.Representation.asModuleLinearEquivOfEquiv eAssoc).toModuleIso ≪≫
      eqToIso (fdRepTensorProjObj_obj V (fdRepTensorProjObj W P)).symm))

/-- Diagonal tensor scalar multiplication of `G₀(k[G])` on `K₀(proj k[G])`. -/
noncomputable instance instSMulGroupAlgebraK0ProjK0 :
    SMul (ExactK0.{u} (finiteModulesExactStructure k[G]))
      (ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) where
  smul x u := groupAlgebraProjSMulHom k G x u

/-- Definitional unfolding of scalar multiplication of `G₀(k[G])` on `K₀(proj k[G])`. -/
theorem smul_projK0_def (x : ExactK0.{u} (finiteModulesExactStructure k[G]))
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    x • u = groupAlgebraProjSMulHom k G x u := (rfl)

/-- Canonical `G₀(k[G])`-module structure on `K₀(proj k[G])` given by the diagonal tensor product
of finite-dimensional representations with finitely generated projective `k[G]`-modules. -/
noncomputable instance instModuleGroupAlgebraK0ProjK0 :
    Module (ExactK0.{u} (finiteModulesExactStructure k[G]))
      (ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) where
  one_smul := groupAlgebraProjSMulHom_one
  mul_smul := groupAlgebraProjSMulHom_mul
  smul_zero x := map_zero (groupAlgebraProjSMulHom k G x)
  smul_add x := map_add (groupAlgebraProjSMulHom k G x)
  add_smul x y u := by
    rw [smul_projK0_def, smul_projK0_def, smul_projK0_def, map_add, AddMonoidHom.add_apply]
  zero_smul u := by rw [smul_projK0_def, map_zero, AddMonoidHom.zero_apply]

/-- Scalar action of `fdRepK0RingEquiv k G [V]` on `[P]` in `K₀(proj k[G])` equals `[V ⊗_k P]`. -/
theorem fdRepK0RingEquiv_of_smul_of (V : FDRep k G)
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    fdRepK0RingEquiv k G (ExactK0.of.{u} V) •
        (ExactK0.of.{u} P : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) =
      ExactK0.of.{u} (fdRepTensorProjObj V P) :=
  groupAlgebraProjSMulHom_fdRepK0RingEquiv_of_of V P

/-- Diagonal tensor evaluation on the group-algebra module class of a representation `V` and a
finitely generated projective `k[G]`-module `P`. -/
@[simp, grind =]
theorem of_asModule_smul_of (V : FDRep k G) (P : (finiteProjectiveModules k[G]).FullSubcategory)
    [Module.Finite k[G] (_root_.Representation.asModule V.ρ)] :
    (ExactK0.of.{u} (FGModuleCat.of k[G] (_root_.Representation.asModule V.ρ)) :
        ExactK0.{u} (finiteModulesExactStructure k[G])) •
        (ExactK0.of.{u} P : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) =
      ExactK0.of.{u} (fdRepTensorProjObj V P) := by
  rw [← fdRepK0RingEquiv_of, fdRepK0RingEquiv_of_smul_of]

/-- Canonical `repRing k G`-module structure on `K₀(proj k[G])` obtained by pulling back the
`G₀(k[G])`-action along `repRingToGroupAlgebraK0 k G`. -/
noncomputable instance instModuleRepRingProjK0 :
    Module (repRing k G) (ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :=
  Module.compHom (ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]))
    (repRingToGroupAlgebraK0 k G)

/-- Definitional unfolding of scalar multiplication of `repRing k G` on `K₀(proj k[G])`. -/
theorem repRing_smul_projK0_def (r : repRing k G)
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    r • u = repRingToGroupAlgebraK0 k G r • u := (rfl)

/-- Action of a representation-ring generator `[V]` on a projective class `[P]` in `K₀(proj k[G])`.
-/
@[simp, grind =]
theorem splitK0_of_smul_projK0_of (V : FDRep k G)
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    (SplitK0.of V : repRing k G) •
        (ExactK0.of.{u} P : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) =
      ExactK0.of.{u} (fdRepTensorProjObj V P) := by
  have : Module.Finite k[G] (_root_.Representation.asModule V.ρ) :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  rw [repRing_smul_projK0_def, repRingToGroupAlgebraK0_of, of_asModule_smul_of]

/-- **The Cartan map is `G₀(k[G])`-linear**: `cartanMap k[G] (x • u) = x * cartanMap k[G] u`. -/
@[simp, grind =]
theorem cartanMap_smul (x : ExactK0.{u} (finiteModulesExactStructure k[G]))
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    cartanMap k[G] (x • u) = x * cartanMap k[G] u := by
  refine AddMonoidHom.ext_iff₂.1 (hom_ext_fdRep
    (F := (groupAlgebraProjSMulHom k G).compr₂ (cartanMap k[G]))
    (F' := AddMonoidHom.mul.compl₂ (cartanMap k[G]))
    fun V ↦ ExactK0.hom_ext fun P ↦ ?_) x u
  simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.mul_apply]
  rw [← smul_projK0_def, of_asModule_smul_of, cartanMap_of,
    cartanMap_of_eq_fdRepK0RingEquiv_projObjToFDRep, ← fdRepK0RingEquiv_of V, ← map_mul,
    ExactK0.of_mul_of, fdRepK0RingEquiv_of]
  rfl

variable (k G) in
/-- `cartanMap k[G]` bundled as a `G₀(k[G])`-linear map `K₀(proj k[G]) →ₗ[G₀(k[G])] G₀(k[G])`. -/
noncomputable def cartanLinearMapK0 :
    ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]) →ₗ[
      ExactK0.{u} (finiteModulesExactStructure k[G])]
      ExactK0.{u} (finiteModulesExactStructure k[G]) where
  toFun := cartanMap k[G]
  map_add' := map_add (cartanMap k[G])
  map_smul' x u := by simp [cartanMap_smul]

variable (k G) in
/-- Definitional unfolding of `TauCeti.cartanLinearMapK0`. -/
theorem cartanLinearMapK0_def (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    cartanLinearMapK0 k G u = cartanMap k[G] u := (rfl)

/-- The underlying function of `TauCeti.cartanLinearMapK0` is `TauCeti.cartanMap`. -/
@[simp, grind =]
theorem coe_cartanLinearMapK0 : ⇑(cartanLinearMapK0 k G) = cartanMap k[G] := (rfl)

/-- The underlying additive homomorphism of `TauCeti.cartanLinearMapK0` is `TauCeti.cartanMap`. -/
@[simp, grind =]
theorem toAddMonoidHom_cartanLinearMapK0 :
    (cartanLinearMapK0 k G).toAddMonoidHom = cartanMap k[G] := (rfl)

variable (k G) in
/-- **The Cartan ideal** `cartanIdealK0 k G` of `G₀(k[G])`, defined as the `G₀(k[G])`-linear range
of `cartanLinearMapK0 k G`. -/
noncomputable def cartanIdealK0 : Ideal (ExactK0.{u} (finiteModulesExactStructure k[G])) :=
  LinearMap.range (cartanLinearMapK0 k G)

variable (k G) in
/-- Definitional unfolding of `TauCeti.cartanIdealK0` as `LinearMap.range (cartanLinearMapK0 k G)`.
-/
theorem cartanIdealK0_def : cartanIdealK0 k G = LinearMap.range (cartanLinearMapK0 k G) := (rfl)

/-- Membership in `TauCeti.cartanIdealK0 k G` coincides with membership in the range of
`TauCeti.cartanMap k[G]`. -/
@[simp, grind =]
theorem mem_cartanIdealK0_iff {x : ExactK0.{u} (finiteModulesExactStructure k[G])} :
    x ∈ cartanIdealK0 k G ↔ x ∈ (cartanMap k[G]).range := by
  rw [cartanIdealK0_def, LinearMap.mem_range, AddMonoidHom.mem_range]; rfl

/-- Symmetric associative product `u ⋆ v = cartanMap k[G] u • v` on `K₀(proj k[G])`. -/
noncomputable def projMulK0 (u v : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]) :=
  cartanMap k[G] u • v

/-- Definitional unfolding of `TauCeti.projMulK0`. -/
theorem projMulK0_def (u v : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    projMulK0 u v = cartanMap k[G] u • v := (rfl)

/-- `TauCeti.cartanMap k[G]` carries `TauCeti.projMulK0` to multiplication in `G₀(k[G])`. -/
@[simp, grind =]
theorem cartanMap_projMulK0 (u v : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    cartanMap k[G] (projMulK0 u v) = cartanMap k[G] u * cartanMap k[G] v := by
  rw [projMulK0_def, cartanMap_smul]

/-- The product of two Cartan images lifts to `cartanMap k[G] u • v` in `K₀(proj k[G])`. -/
theorem cartanMap_mul_cartanMap (u v : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    cartanMap k[G] u * cartanMap k[G] v = cartanMap k[G] (cartanMap k[G] u • v) :=
  (cartanMap_projMulK0 u v).symm

/-- Associativity of the projective tensor product `projMulK0`. -/
theorem projMulK0_assoc (u v w : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    projMulK0 (projMulK0 u v) w = projMulK0 u (projMulK0 v w) := by
  rw [projMulK0_def, cartanMap_projMulK0, mul_smul, ← projMulK0_def, ← projMulK0_def]

/-- Commutativity of the projective tensor product `projMulK0`. -/
theorem projMulK0_comm (u v : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    projMulK0 u v = projMulK0 v u := by
  refine AddMonoidHom.ext_iff₂.1
    (ExactK0.hom_ext
      (f := (groupAlgebraProjSMulHom k G).comp (cartanMap k[G]))
      (g := ((groupAlgebraProjSMulHom k G).comp (cartanMap k[G])).flip)
      fun P ↦ ExactK0.hom_ext fun Q ↦ ?_) u v
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.flip_apply,
    cartanMap_of_eq_fdRepK0RingEquiv_projObjToFDRep, groupAlgebraProjSMulHom_fdRepK0RingEquiv_of_of]
  let : Module k P.obj := Module.restrictScalars k k[G] P.obj
  have : IsScalarTower k k[G] P.obj := IsScalarTower.restrictScalars k k[G] P.obj
  let : Module k Q.obj := Module.restrictScalars k k[G] Q.obj
  have : IsScalarTower k k[G] Q.obj := IsScalarTower.restrictScalars k k[G] Q.obj
  exact ExactK0.of_congr.{u} (ObjectProperty.isoMk _
    (eqToIso (fdRepTensorProjObj_obj (projObjToFDRep P) Q) ≪≫
      (TauCeti.Representation.asModuleLinearEquivOfEquiv
        (_root_.Representation.TensorProduct.comm
          (projObjToFDRep P).ρ (projObjToFDRep Q).ρ)).toModuleIso ≪≫
      eqToIso (fdRepTensorProjObj_obj (projObjToFDRep Q) P).symm))

/-- Left additivity of `TauCeti.projMulK0`. -/
@[simp, grind =]
theorem projMulK0_add_left (u₁ u₂ v : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    projMulK0 (u₁ + u₂) v = projMulK0 u₁ v + projMulK0 u₂ v := by
  rw [projMulK0_def, map_add, add_smul, ← projMulK0_def, ← projMulK0_def]

/-- Right additivity of `TauCeti.projMulK0`. -/
@[simp, grind =]
theorem projMulK0_add_right (u v₁ v₂ : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    projMulK0 u (v₁ + v₂) = projMulK0 u v₁ + projMulK0 u v₂ := by
  rw [projMulK0_def, smul_add, ← projMulK0_def, ← projMulK0_def]

/-- Left zero absorption for `TauCeti.projMulK0`. -/
@[simp, grind =]
theorem projMulK0_zero_left (v : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    projMulK0 0 v = 0 := by rw [projMulK0_def, map_zero, zero_smul]

/-- Right zero absorption for `TauCeti.projMulK0`. -/
@[simp, grind =]
theorem projMulK0_zero_right (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    projMulK0 u 0 = 0 := by rw [projMulK0_def, smul_zero]

variable (k G) in
/-- The rank-one free left `k[G]`-module `k[G]` bundled as an object of
`(finiteProjectiveModules k[G]).FullSubcategory`. -/
noncomputable def groupAlgebraRegularProjObj :
    (finiteProjectiveModules k[G]).FullSubcategory :=
  ⟨ModuleCat.of k[G] k[G], finiteProjectiveModules_iff.mpr ⟨Module.Finite.self k[G], inferInstance⟩⟩

omit [Finite G] in
/-- Underlying `k[G]`-module of `TauCeti.groupAlgebraRegularProjObj k G`. -/
@[simp, grind =]
theorem groupAlgebraRegularProjObj_obj :
    (groupAlgebraRegularProjObj k G).obj = ModuleCat.of k[G] k[G] := (rfl)

/-- **Regular absorption in `K₀(proj k[G])`**: for every virtual class `x : G₀(k[G])`,
`x • [k[G]] = finrankK0 k k[G] x • [k[G]]`. -/
theorem smul_groupAlgebraRegularProjObj (x : ExactK0.{u} (finiteModulesExactStructure k[G])) :
    x • (ExactK0.of.{u} (groupAlgebraRegularProjObj k G) :
        ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) =
      finrankK0 k k[G] x •
        (ExactK0.of.{u} (groupAlgebraRegularProjObj k G) :
          ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) := by
  refine DFunLike.congr_fun (hom_ext_fdRep
    (F := (groupAlgebraProjSMulHom k G).flip (ExactK0.of.{u} (groupAlgebraRegularProjObj k G)))
    (F' := (zmultiplesHom _ (ExactK0.of.{u} (groupAlgebraRegularProjObj k G))).comp
      (finrankK0 k k[G]))
    fun V ↦ ?_) x
  simp only [AddMonoidHom.flip_apply, AddMonoidHom.comp_apply, zmultiplesHom_apply]
  rw [← smul_projK0_def, of_asModule_smul_of, ← fdRepK0RingEquiv_of V,
    finrankK0_fdRepK0RingEquiv_of, natCast_zsmul]
  let : Module k (groupAlgebraRegularProjObj k G).obj :=
    Module.restrictScalars k k[G] (groupAlgebraRegularProjObj k G).obj
  have : IsScalarTower k k[G] (groupAlgebraRegularProjObj k G).obj :=
    IsScalarTower.restrictScalars k k[G] (groupAlgebraRegularProjObj k G).obj
  let ρReg := _root_.Representation.ofModule' (k := k) (G := G)
    (groupAlgebraRegularProjObj k G).obj
  let eReg : ρReg.Equiv (_root_.Representation.leftRegular k G) :=
    TauCeti.Representation.equivOfAsModuleLinearEquiv
      ((TauCeti.Representation.ofModule'AsModuleEquiv
        (groupAlgebraRegularProjObj k G).obj).trans
        _root_.Representation.ofMulActionSelfAsModuleEquiv.symm)
  let e1 : (_root_.Representation.tprod V.ρ ρReg).Equiv
      (_root_.Representation.tprod (_root_.Representation.leftRegular k G) V.ρ) :=
    (_root_.Representation.TensorProduct.comm V.ρ ρReg).trans
      (_root_.Representation.Equiv.tprod eReg (.refl V.ρ))
  let bV := Module.finBasis k V
  let n := Module.finrank k V
  let eK : (k[G] ⊗[k] (Fin n → k)) ≃ₗ[k] (Fin n → k[G]) :=
    TensorProduct.piScalarRight k k k[G] (Fin n)
  let ePi : (k[G] ⊗[k] (Fin n → k)) ≃ₗ[k[G]] (Fin n → k[G]) :=
    { __ := eK
      map_smul' := fun r z ↦ z.inductionOn
        (fun a f ↦ funext fun i ↦ by
          change eK ((r * a) ⊗ₜ[k] f) i = r * eK (a ⊗ₜ[k] f) i
          simp [eK])
        (fun z₁ z₂ hz₁ hz₂ ↦ by
          change eK (r • (z₁ + z₂)) = r • eK (z₁ + z₂)
          rw [smul_add, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) hz₁ hz₂) }
  let eBase : (k[G] ⊗[k] V) ≃ₗ[k[G]] (Fin n → k[G]) :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl k[G] k[G]) bV.equivFun).trans ePi
  let eMod : (_root_.Representation.tprod V.ρ ρReg).asModule ≃ₗ[k[G]] (Fin n → k[G]) :=
    (TauCeti.Representation.asModuleLinearEquivOfEquiv e1).trans
      ((_root_.Representation.leftRegularTprodEquiv V.ρ).trans eBase)
  simpa only [map_nsmul, ExactK0.fromSplit_of.{u}] using
    congrArg (ExactK0.fromSplit.{u} (finiteProjectiveModulesExactStructure k[G]))
      (SplitK0.of_eq_nsmul_of_linearEquiv_fin
        (X := fdRepTensorProjObj V (groupAlgebraRegularProjObj k G))
        (R' := groupAlgebraRegularProjObj k G) eMod (.refl _ _))

end DiagonalTensorModule

end TauCeti
