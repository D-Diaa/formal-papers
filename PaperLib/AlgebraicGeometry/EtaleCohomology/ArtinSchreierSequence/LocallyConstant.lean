module

public import PaperLib.AlgebraicGeometry.Sites.Kummer
public import Mathlib.Topology.LocallyConstant.Algebra

import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf

/-!
# Locally Constant Abelian Sheaves on Big fpqc and Small Étale / Nisnevich Sites

This module constructs the big fpqc sheaf of locally constant abelian-group-valued functions on
`Scheme.{u}`, restricts it to the small étale and small Nisnevich sites of a scheme `S`,
specializes to the constant `ℤ/nℤ`-sheaves `(ℤ/nℤ)_{S_ét}` and `(ℤ/nℤ)_{S_Nis}`, and establishes
the degree-`0` étale cohomology identifications for locally constant sheaves and `𝔾_a`.

## Main declarations

- `AlgebraicGeometry.locallyConstantPresheafAb`, `AlgebraicGeometry.locallyConstantPresheafAbMap`,
  `AlgebraicGeometry.isSheaf_fpqcTopology_locallyConstantPresheafAb`,
  `AlgebraicGeometry.locallyConstantFpqcSheafAb`
- `AlgebraicGeometry.Scheme.instIsContinuousForgetCompOverForgetSmallEtaleFpqc`,
  `AlgebraicGeometry.Scheme.instIsContinuousForgetCompOverForgetSmallNisnevichFpqc`
- `AlgebraicGeometry.Scheme.smallEtaleLocallyConstantAb`,
  `AlgebraicGeometry.Scheme.smallEtaleLocallyConstantAbMap`,
  `AlgebraicGeometry.Scheme.smallNisnevichLocallyConstantAb`,
  `AlgebraicGeometry.Scheme.smallNisnevichLocallyConstantAbMap`,
  `AlgebraicGeometry.Scheme.zmodSheaf`, `AlgebraicGeometry.Scheme.smallEtaleZMod`,
  `AlgebraicGeometry.Scheme.smallNisnevichZMod`
- `AlgebraicGeometry.Scheme.smallEtaleLocallyConstantH0AddEquiv`,
  `AlgebraicGeometry.Scheme.smallEtaleLocallyConstantH0AddEquivOfConnected`,
  `AlgebraicGeometry.Scheme.smallEtaleZModH0AddEquiv`,
  `AlgebraicGeometry.Scheme.smallEtaleZModH0AddEquivOfConnected`,
  `AlgebraicGeometry.Scheme.smallEtaleGaH0AddEquiv`
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe v u

/-! ### 1. Big fpqc Presheaf and Sheaf of Locally Constant Abelian-Group-Valued Functions -/

namespace AlgebraicGeometry

/-- The presheaf of abelian groups `U ↦ LocallyConstant U A` on `Scheme.{u}` sending a morphism of
schemes to precomposition by its underlying continuous map. -/
@[expose] def locallyConstantPresheafAb (A : Type v) [AddCommGroup A] :
    Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{max v u} where
  obj U := AddCommGrpCat.of (LocallyConstant U.unop A)
  map f := AddCommGrpCat.ofHom (LocallyConstant.comapAddMonoidHom f.unop.base.hom)

/-- On a scheme `U`, `locallyConstantPresheafAb A` evaluates to `LocallyConstant U A`. -/
@[grind =] lemma locallyConstantPresheafAb_obj (A : Type v) [AddCommGroup A] (U : Scheme.{u}) :
    (locallyConstantPresheafAb.{v, u} A).obj (op U) = AddCommGrpCat.of (LocallyConstant U A) := rfl

/-- Restriction along `f : U ⟶ V` in `locallyConstantPresheafAb A` acts by precomposition with
`f.base.hom`. -/
@[simp, grind =] lemma locallyConstantPresheafAb_map_apply (A : Type v) [AddCommGroup A]
    {U V : Scheme.{u}} (f : U ⟶ V) (c : LocallyConstant V A) :
    (locallyConstantPresheafAb.{v, u} A).map f.op c = c.comap f.base.hom := rfl

/-- Pushforward of `locallyConstantPresheafAb` along a group homomorphism `α : A →+ B`. -/
@[expose] def locallyConstantPresheafAbMap {A B : Type v} [AddCommGroup A] [AddCommGroup B]
    (α : A →+ B) : locallyConstantPresheafAb.{v, u} A ⟶ locallyConstantPresheafAb.{v, u} B where
  app U := AddCommGrpCat.ofHom (LocallyConstant.mapAddMonoidHom (X := U.unop) α)
  naturality _ _ _ := by ext; rfl

/-- On sections over `U`, `locallyConstantPresheafAbMap α` acts by postcomposition with `α`. -/
@[simp, grind =] lemma locallyConstantPresheafAbMap_app_apply {A B : Type v} [AddCommGroup A]
    [AddCommGroup B] (α : A →+ B) (U : Scheme.{u}) (c : LocallyConstant U A) :
    (locallyConstantPresheafAbMap.{v, u} α).app (op U) c = c.map α := rfl

/-- `locallyConstantPresheafAbMap` sends the identity homomorphism to the identity morphism. -/
@[simp] lemma locallyConstantPresheafAbMap_id (A : Type v) [AddCommGroup A] :
    locallyConstantPresheafAbMap.{v, u} (AddMonoidHom.id A) =
      𝟙 (locallyConstantPresheafAb.{v, u} A) := by ext; rfl

/-- `locallyConstantPresheafAbMap` preserves composition of additive group homomorphisms. -/
@[simp, grind =] lemma locallyConstantPresheafAbMap_comp {A B C : Type v} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup C] (α : A →+ B) (β : B →+ C) :
    locallyConstantPresheafAbMap.{v, u} (β.comp α) =
      locallyConstantPresheafAbMap.{v, u} α ≫ locallyConstantPresheafAbMap.{v, u} β := by ext; rfl

/-- Endowing `A` with the discrete topology identifies `locallyConstantPresheafAb A` with
`continuousMapPresheafAb A`, so `locallyConstantPresheafAb A` is an fpqc sheaf on `Scheme.{u}`. -/
theorem isSheaf_fpqcTopology_locallyConstantPresheafAb (A : Type v) [AddCommGroup A] :
    Presheaf.IsSheaf Scheme.fpqcTopology (locallyConstantPresheafAb.{v, u} A) := by
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := discreteTopology_bot A
  have : ContinuousAdd A := ⟨continuous_of_discreteTopology⟩
  have : ContinuousNeg A := ⟨continuous_of_discreteTopology⟩
  have : IsTopologicalAddGroup A := {}
  let e : locallyConstantPresheafAb.{v, u} A ≅ continuousMapPresheafAb.{v, u} A :=
    NatIso.ofComponents
      (fun U ↦ AddEquiv.toAddCommGrpIso (X := AddCommGrpCat.of (LocallyConstant U.unop A))
        (Y := AddCommGrpCat.of C(U.unop, A))
        { toFun := fun (c : LocallyConstant U.unop A) ↦ (c : C(U.unop, A))
          invFun := fun (f : C(U.unop, A)) ↦
            LocallyConstant.mk f ((IsLocallyConstant.iff_continuous f).mpr f.continuous)
          left_inv := fun _ ↦ LocallyConstant.ext fun _ ↦ rfl
          right_inv := fun _ ↦ ContinuousMap.ext fun _ ↦ rfl
          map_add' := fun (_ _ : LocallyConstant U.unop A) ↦ ContinuousMap.ext fun _ ↦ rfl })
      (fun _ ↦ by ext; rfl)
  exact (Presheaf.isSheaf_of_iso_iff e).mpr (isSheaf_fpqcTopology_continuousMapPresheafAb A)

/-- The sheaf of locally constant `A`-valued functions on `(Scheme.{u}, Scheme.fpqcTopology)`. -/
@[expose] def locallyConstantFpqcSheafAb (A : Type v) [AddCommGroup A] :
    Sheaf Scheme.fpqcTopology AddCommGrpCat.{max v u} :=
  ⟨locallyConstantPresheafAb.{v, u} A, isSheaf_fpqcTopology_locallyConstantPresheafAb A⟩

/-- Definitional unfolding of `locallyConstantFpqcSheafAb A`. -/
theorem locallyConstantFpqcSheafAb_def (A : Type v) [AddCommGroup A] :
    locallyConstantFpqcSheafAb.{v, u} A =
      ⟨locallyConstantPresheafAb.{v, u} A, isSheaf_fpqcTopology_locallyConstantPresheafAb A⟩ := rfl

end AlgebraicGeometry

/-! ### 2. Small Étale and Small Nisnevich Locally Constant Abelian Sheaves and `H^0` -/

namespace AlgebraicGeometry.Scheme

/-- `Etale.forget S ⋙ Over.forget S : S.Etale ⥤ Scheme.{u}` is continuous from
`S.smallEtaleTopology` to `Scheme.fpqcTopology`. -/
instance instIsContinuousForgetCompOverForgetSmallEtaleFpqc (S : Scheme.{u}) :
    (Etale.forget S ⋙ Over.forget S).IsContinuous S.smallEtaleTopology fpqcTopology :=
  Functor.isContinuous_comp (Etale.forget S) (Over.forget S)
    S.smallEtaleTopology (fpqcTopology.over S) fpqcTopology

/-- `Etale.forget S ⋙ Over.forget S : S.Etale ⥤ Scheme.{u}` is continuous from
`S.smallNisnevichTopology` to `Scheme.fpqcTopology`. -/
instance instIsContinuousForgetCompOverForgetSmallNisnevichFpqc (S : Scheme.{u}) :
    (Etale.forget S ⋙ Over.forget S).IsContinuous S.smallNisnevichTopology fpqcTopology :=
  Functor.isContinuous_comp (Etale.forget S) (Over.forget S)
    S.smallNisnevichTopology (fpqcTopology.over S) fpqcTopology

section SmallLocallyConstant

variable (S : Scheme.{u})

/-- The locally constant abelian sheaf `A_{S_ét}` on `S_ét`, obtained by restricting
`locallyConstantFpqcSheafAb A` along `Etale.forget S ⋙ Over.forget S`. -/
@[expose] def smallEtaleLocallyConstantAb (A : Type v) [AddCommGroup A] :
    Sheaf S.smallEtaleTopology AddCommGrpCat.{max v u} :=
  ((Etale.forget S ⋙ Over.forget S).sheafPushforwardContinuous
    AddCommGrpCat.{max v u} S.smallEtaleTopology fpqcTopology).obj
    (locallyConstantFpqcSheafAb.{v, u} A)

/-- Definitional unfolding of `S.smallEtaleLocallyConstantAb A` as an fpqc sheaf pushforward. -/
theorem smallEtaleLocallyConstantAb_def (A : Type v) [AddCommGroup A] :
    S.smallEtaleLocallyConstantAb A =
      ((Etale.forget S ⋙ Over.forget S).sheafPushforwardContinuous
        AddCommGrpCat.{max v u} S.smallEtaleTopology fpqcTopology).obj
        (locallyConstantFpqcSheafAb.{v, u} A) := rfl

/-- On `U : S.Etale`, `S.smallEtaleLocallyConstantAb A` evaluates to `LocallyConstant U.left A`. -/
@[grind =] lemma smallEtaleLocallyConstantAb_obj (A : Type v) [AddCommGroup A] (U : S.Etale) :
    (S.smallEtaleLocallyConstantAb A).obj.obj (op U) =
      AddCommGrpCat.of (LocallyConstant U.left A) := rfl

/-- Restriction along `f : U ⟶ V` in `S.smallEtaleLocallyConstantAb A` acts by precomposition
with `f.left.base.hom`. -/
@[simp, grind =] lemma smallEtaleLocallyConstantAb_map_apply (A : Type v) [AddCommGroup A]
    {U V : S.Etale} (f : U ⟶ V) (c : LocallyConstant V.left A) :
    (S.smallEtaleLocallyConstantAb A).obj.map f.op c = c.comap f.left.base.hom := rfl

/-- Pushforward `A_{S_ét} ⟶ B_{S_ét}` of small étale locally constant sheaves along `α : A →+ B`. -/
@[expose] def smallEtaleLocallyConstantAbMap {A B : Type v} [AddCommGroup A] [AddCommGroup B]
    (α : A →+ B) : S.smallEtaleLocallyConstantAb A ⟶ S.smallEtaleLocallyConstantAb B :=
  ((Etale.forget S ⋙ Over.forget S).sheafPushforwardContinuous
    AddCommGrpCat.{max v u} S.smallEtaleTopology fpqcTopology).map
    ⟨locallyConstantPresheafAbMap.{v, u} α⟩

/-- Definitional unfolding of `S.smallEtaleLocallyConstantAbMap α`. -/
theorem smallEtaleLocallyConstantAbMap_def {A B : Type v} [AddCommGroup A] [AddCommGroup B]
    (α : A →+ B) : S.smallEtaleLocallyConstantAbMap α =
      ((Etale.forget S ⋙ Over.forget S).sheafPushforwardContinuous
        AddCommGrpCat.{max v u} S.smallEtaleTopology fpqcTopology).map
        ⟨locallyConstantPresheafAbMap.{v, u} α⟩ := rfl

/-- On sections over `U : S.Etale`, `S.smallEtaleLocallyConstantAbMap α` acts by postcomposition
with `α`. -/
@[simp, grind =] lemma smallEtaleLocallyConstantAbMap_app_apply {A B : Type v}
    [AddCommGroup A] [AddCommGroup B] (α : A →+ B) (U : S.Etale) (c : LocallyConstant U.left A) :
    (S.smallEtaleLocallyConstantAbMap α).hom.app (op U) c = c.map α := rfl

/-- `S.smallEtaleLocallyConstantAbMap` sends `AddMonoidHom.id A` to the identity morphism. -/
@[simp] lemma smallEtaleLocallyConstantAbMap_id (A : Type v) [AddCommGroup A] :
    S.smallEtaleLocallyConstantAbMap (AddMonoidHom.id A) = 𝟙 (S.smallEtaleLocallyConstantAb A) := by
  ext U c; exact LocallyConstant.ext fun _ ↦ rfl

/-- `S.smallEtaleLocallyConstantAbMap` preserves composition of group homomorphisms. -/
@[simp, grind =] lemma smallEtaleLocallyConstantAbMap_comp {A B C : Type v}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (α : A →+ B) (β : B →+ C) :
    S.smallEtaleLocallyConstantAbMap (β.comp α) =
      S.smallEtaleLocallyConstantAbMap α ≫ S.smallEtaleLocallyConstantAbMap β := by
  ext U c; exact LocallyConstant.ext fun _ ↦ rfl

/-- The locally constant abelian sheaf `A_{S_Nis}` on `S_Nis`. -/
@[expose] def smallNisnevichLocallyConstantAb (A : Type v) [AddCommGroup A] :
    Sheaf S.smallNisnevichTopology AddCommGrpCat.{max v u} :=
  ((Etale.forget S ⋙ Over.forget S).sheafPushforwardContinuous
    AddCommGrpCat.{max v u} S.smallNisnevichTopology fpqcTopology).obj
    (locallyConstantFpqcSheafAb.{v, u} A)

/-- Definitional unfolding of `S.smallNisnevichLocallyConstantAb A` as an fpqc sheaf
pushforward. -/
theorem smallNisnevichLocallyConstantAb_def (A : Type v) [AddCommGroup A] :
    S.smallNisnevichLocallyConstantAb A =
      ((Etale.forget S ⋙ Over.forget S).sheafPushforwardContinuous
        AddCommGrpCat.{max v u} S.smallNisnevichTopology fpqcTopology).obj
        (locallyConstantFpqcSheafAb.{v, u} A) := rfl

/-- On `U : S.Etale`, `S.smallNisnevichLocallyConstantAb A` evaluates to
`LocallyConstant U.left A`. -/
@[grind =] lemma smallNisnevichLocallyConstantAb_obj (A : Type v) [AddCommGroup A] (U : S.Etale) :
    (S.smallNisnevichLocallyConstantAb A).obj.obj (op U) =
      AddCommGrpCat.of (LocallyConstant U.left A) := rfl

/-- Restriction along `f : U ⟶ V` in `S.smallNisnevichLocallyConstantAb A` acts by
precomposition with `f.left.base.hom`. -/
@[simp, grind =] lemma smallNisnevichLocallyConstantAb_map_apply (A : Type v) [AddCommGroup A]
    {U V : S.Etale} (f : U ⟶ V) (c : LocallyConstant V.left A) :
    (S.smallNisnevichLocallyConstantAb A).obj.map f.op c = c.comap f.left.base.hom := rfl

/-- Pushforward `A_{S_Nis} ⟶ B_{S_Nis}` along `α : A →+ B`. -/
@[expose] def smallNisnevichLocallyConstantAbMap {A B : Type v} [AddCommGroup A] [AddCommGroup B]
    (α : A →+ B) : S.smallNisnevichLocallyConstantAb A ⟶ S.smallNisnevichLocallyConstantAb B :=
  ((Etale.forget S ⋙ Over.forget S).sheafPushforwardContinuous
    AddCommGrpCat.{max v u} S.smallNisnevichTopology fpqcTopology).map
    ⟨locallyConstantPresheafAbMap.{v, u} α⟩

/-- Definitional unfolding of `S.smallNisnevichLocallyConstantAbMap α`. -/
theorem smallNisnevichLocallyConstantAbMap_def {A B : Type v} [AddCommGroup A] [AddCommGroup B]
    (α : A →+ B) : S.smallNisnevichLocallyConstantAbMap α =
      ((Etale.forget S ⋙ Over.forget S).sheafPushforwardContinuous
        AddCommGrpCat.{max v u} S.smallNisnevichTopology fpqcTopology).map
        ⟨locallyConstantPresheafAbMap.{v, u} α⟩ := rfl

/-- On sections over `U : S.Etale`, `S.smallNisnevichLocallyConstantAbMap α` acts by
postcomposition with `α`. -/
@[simp, grind =] lemma smallNisnevichLocallyConstantAbMap_app_apply {A B : Type v}
    [AddCommGroup A] [AddCommGroup B] (α : A →+ B) (U : S.Etale) (c : LocallyConstant U.left A) :
    (S.smallNisnevichLocallyConstantAbMap α).hom.app (op U) c = c.map α := rfl

/-- `S.smallNisnevichLocallyConstantAbMap` sends `AddMonoidHom.id A` to the identity morphism. -/
@[simp] lemma smallNisnevichLocallyConstantAbMap_id (A : Type v) [AddCommGroup A] :
    S.smallNisnevichLocallyConstantAbMap (AddMonoidHom.id A) =
      𝟙 (S.smallNisnevichLocallyConstantAb A) := by
  ext U c; exact LocallyConstant.ext fun _ ↦ rfl

/-- `S.smallNisnevichLocallyConstantAbMap` preserves composition of group homomorphisms. -/
@[simp, grind =] lemma smallNisnevichLocallyConstantAbMap_comp {A B C : Type v}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (α : A →+ B) (β : B →+ C) :
    S.smallNisnevichLocallyConstantAbMap (β.comp α) =
      S.smallNisnevichLocallyConstantAbMap α ≫ S.smallNisnevichLocallyConstantAbMap β := by
  ext U c; exact LocallyConstant.ext fun _ ↦ rfl

/-- The locally constant `ℤ/nℤ`-sheaf `(ℤ/nℤ)` on `(Over S, fpqcTopology.over S)`. -/
@[expose] def zmodSheaf (n : ℕ) : Sheaf (fpqcTopology.over S) AddCommGrpCat.{u} :=
  ((Over.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    (fpqcTopology.over S) fpqcTopology).obj (locallyConstantFpqcSheafAb.{0, u} (ZMod n))

/-- Definitional unfolding of `S.zmodSheaf n` as an fpqc sheaf pushforward. -/
theorem zmodSheaf_def (n : ℕ) : S.zmodSheaf n =
    ((Over.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
      (fpqcTopology.over S) fpqcTopology).obj (locallyConstantFpqcSheafAb.{0, u} (ZMod n)) := rfl

/-- On `T : Over S`, `S.zmodSheaf n` evaluates to `LocallyConstant T.left (ZMod n)`. -/
@[grind =] lemma zmodSheaf_obj (n : ℕ) (T : Over S) :
    (S.zmodSheaf n).obj.obj (op T) = AddCommGrpCat.of (LocallyConstant T.left (ZMod n)) := rfl

/-- Restriction along `f : T ⟶ T'` in `S.zmodSheaf n` acts by precomposition with
`f.left.base.hom`. -/
@[simp, grind =] lemma zmodSheaf_map_apply (n : ℕ) {T T' : Over S} (f : T ⟶ T')
    (c : LocallyConstant T'.left (ZMod n)) :
    (S.zmodSheaf n).obj.map f.op c = c.comap f.left.base.hom := rfl

/-- The locally constant `ℤ/nℤ`-sheaf `(ℤ/nℤ)_{S_ét}` on `S_ét` in `AddCommGrpCat.{u}`. -/
@[expose] def smallEtaleZMod (n : ℕ) : Sheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
  S.smallEtaleLocallyConstantAb (ZMod n)

/-- Definitional unfolding of `S.smallEtaleZMod n` as `S.smallEtaleLocallyConstantAb (ZMod n)`. -/
theorem smallEtaleZMod_def (n : ℕ) : S.smallEtaleZMod n = S.smallEtaleLocallyConstantAb (ZMod n) :=
  rfl

/-- On `U : S.Etale`, `S.smallEtaleZMod n` evaluates to `LocallyConstant U.left (ZMod n)`. -/
@[grind =] lemma smallEtaleZMod_obj (n : ℕ) (U : S.Etale) :
    (S.smallEtaleZMod n).obj.obj (op U) = AddCommGrpCat.of (LocallyConstant U.left (ZMod n)) := rfl

/-- Restriction along `f : U ⟶ V` in `S.smallEtaleZMod n` acts by precomposition with
`f.left.base.hom`. -/
@[simp, grind =] lemma smallEtaleZMod_map_apply (n : ℕ) {U V : S.Etale} (f : U ⟶ V)
    (c : LocallyConstant V.left (ZMod n)) :
    (S.smallEtaleZMod n).obj.map f.op c = c.comap f.left.base.hom := rfl

/-- The locally constant `ℤ/nℤ`-sheaf `(ℤ/nℤ)_{S_Nis}` on `S_Nis` in `AddCommGrpCat.{u}`. -/
@[expose] def smallNisnevichZMod (n : ℕ) : Sheaf S.smallNisnevichTopology AddCommGrpCat.{u} :=
  S.smallNisnevichLocallyConstantAb (ZMod n)

/-- Definitional unfolding of `S.smallNisnevichZMod n` as
`S.smallNisnevichLocallyConstantAb (ZMod n)`. -/
theorem smallNisnevichZMod_def (n : ℕ) :
    S.smallNisnevichZMod n = S.smallNisnevichLocallyConstantAb (ZMod n) := rfl

/-- On `U : S.Etale`, `S.smallNisnevichZMod n` evaluates to `LocallyConstant U.left (ZMod n)`. -/
@[grind =] lemma smallNisnevichZMod_obj (n : ℕ) (U : S.Etale) :
    (S.smallNisnevichZMod n).obj.obj (op U) =
      AddCommGrpCat.of (LocallyConstant U.left (ZMod n)) := rfl

/-- Restriction along `f : U ⟶ V` in `S.smallNisnevichZMod n` acts by precomposition with
`f.left.base.hom`. -/
@[simp, grind =] lemma smallNisnevichZMod_map_apply (n : ℕ) {U V : S.Etale} (f : U ⟶ V)
    (c : LocallyConstant V.left (ZMod n)) :
    (S.smallNisnevichZMod n).obj.map f.op c = c.comap f.left.base.hom := rfl

private def locallyConstantAddEquivOfConnected (X : Type*) [TopologicalSpace X] [ConnectedSpace X]
    (A : Type*) [AddCommGroup A] : LocallyConstant X A ≃+ A :=
  AddEquiv.symm
    { LocallyConstant.constAddMonoidHom with
      toFun := LocallyConstant.const X
      invFun := fun c ↦ c (Classical.arbitrary X)
      left_inv := fun _ ↦ rfl
      right_inv := fun c ↦ (c.eq_const (Classical.arbitrary X)).symm }

private lemma locallyConstantAddEquivOfConnected_symm_apply (X : Type*) [TopologicalSpace X]
    [ConnectedSpace X] (A : Type*) [AddCommGroup A] (a : A) :
    (locallyConstantAddEquivOfConnected X A).symm a = LocallyConstant.const X a := rfl

/-- Degree-`0` étale cohomology `H^0(S_ét, A_{S_ét})` identifies with `LocallyConstant S A`. -/
@[expose] def smallEtaleLocallyConstantH0AddEquiv (A : Type u) [AddCommGroup A] :
    (S.smallEtaleLocallyConstantAb A).H 0 ≃+ LocallyConstant S A :=
  Sheaf.H.equiv₀ (S.smallEtaleLocallyConstantAb A) (Etale.mkIdTerminal S)

/-- Definitional unfolding of `S.smallEtaleLocallyConstantH0AddEquiv A`. -/
theorem smallEtaleLocallyConstantH0AddEquiv_def (A : Type u) [AddCommGroup A] :
    S.smallEtaleLocallyConstantH0AddEquiv A =
      Sheaf.H.equiv₀ (S.smallEtaleLocallyConstantAb A) (Etale.mkIdTerminal S) := rfl

/-- When `S` is connected (hence nonempty), `H^0(S_ét, A_{S_ét})` identifies with `A`. -/
def smallEtaleLocallyConstantH0AddEquivOfConnected [ConnectedSpace S]
    (A : Type u) [AddCommGroup A] : (S.smallEtaleLocallyConstantAb A).H 0 ≃+ A :=
  (S.smallEtaleLocallyConstantH0AddEquiv A).trans (locallyConstantAddEquivOfConnected S A)

/-- Under `S.smallEtaleLocallyConstantH0AddEquiv A`, the inverse of
`S.smallEtaleLocallyConstantH0AddEquivOfConnected A` sends `a : A` to the constant function
`a`. -/
@[simp, grind =] lemma smallEtaleLocallyConstantH0AddEquivOfConnected_symm_apply [ConnectedSpace S]
    (A : Type u) [AddCommGroup A] (a : A) :
    S.smallEtaleLocallyConstantH0AddEquiv A
      ((S.smallEtaleLocallyConstantH0AddEquivOfConnected A).symm a) =
      LocallyConstant.const S a := by
  simp [smallEtaleLocallyConstantH0AddEquivOfConnected,
    locallyConstantAddEquivOfConnected_symm_apply]

/-- On a connected scheme `S`, the constant function attached to
`S.smallEtaleLocallyConstantH0AddEquivOfConnected A x` recovers
`S.smallEtaleLocallyConstantH0AddEquiv A x`. -/
@[simp, grind =] lemma const_smallEtaleLocallyConstantH0AddEquivOfConnected [ConnectedSpace S]
    (A : Type u) [AddCommGroup A] (x : (S.smallEtaleLocallyConstantAb A).H 0) :
    LocallyConstant.const S (S.smallEtaleLocallyConstantH0AddEquivOfConnected A x) =
      S.smallEtaleLocallyConstantH0AddEquiv A x := by
  rw [← S.smallEtaleLocallyConstantH0AddEquivOfConnected_symm_apply A
    (S.smallEtaleLocallyConstantH0AddEquivOfConnected A x), AddEquiv.symm_apply_apply]

/-- On a connected scheme `S`, evaluating `S.smallEtaleLocallyConstantH0AddEquiv A x` at any
point `s : S` yields `S.smallEtaleLocallyConstantH0AddEquivOfConnected A x`. -/
@[grind =] lemma smallEtaleLocallyConstantH0AddEquiv_apply_of_connected [ConnectedSpace S]
    (A : Type u) [AddCommGroup A] (x : (S.smallEtaleLocallyConstantAb A).H 0) (s : S) :
    S.smallEtaleLocallyConstantH0AddEquiv A x s =
      S.smallEtaleLocallyConstantH0AddEquivOfConnected A x := by
  rw [← const_smallEtaleLocallyConstantH0AddEquivOfConnected S A x, LocallyConstant.coe_const,
    Function.const_apply]

/-- Degree-`0` étale cohomology `H^0(S_ét, (ℤ/nℤ)_{S_ét})` identifies with
`LocallyConstant S (ZMod n)`. -/
@[expose] def smallEtaleZModH0AddEquiv (n : ℕ) :
    (S.smallEtaleZMod n).H 0 ≃+ LocallyConstant S (ZMod n) :=
  Sheaf.H.equiv₀ (S.smallEtaleZMod n) (Etale.mkIdTerminal S)

/-- Definitional unfolding of `S.smallEtaleZModH0AddEquiv n`. -/
theorem smallEtaleZModH0AddEquiv_def (n : ℕ) :
    S.smallEtaleZModH0AddEquiv n = Sheaf.H.equiv₀ (S.smallEtaleZMod n) (Etale.mkIdTerminal S) := rfl

/-- When `S` is connected, `H^0(S_ét, (ℤ/nℤ)_{S_ét})` identifies with `ZMod n`. -/
def smallEtaleZModH0AddEquivOfConnected [ConnectedSpace S] (n : ℕ) :
    (S.smallEtaleZMod n).H 0 ≃+ ZMod n :=
  (S.smallEtaleZModH0AddEquiv n).trans (locallyConstantAddEquivOfConnected S (ZMod n))

/-- Under `S.smallEtaleZModH0AddEquiv n`, the inverse of
`S.smallEtaleZModH0AddEquivOfConnected n` sends `k : ZMod n` to the constant function `k`. -/
@[simp, grind =] lemma smallEtaleZModH0AddEquivOfConnected_symm_apply [ConnectedSpace S] (n : ℕ)
    (k : ZMod n) : S.smallEtaleZModH0AddEquiv n
      ((S.smallEtaleZModH0AddEquivOfConnected n).symm k) = LocallyConstant.const S k := by
  simp [smallEtaleZModH0AddEquivOfConnected, locallyConstantAddEquivOfConnected_symm_apply]

/-- On a connected scheme `S`, the constant function attached to
`S.smallEtaleZModH0AddEquivOfConnected n x` recovers `S.smallEtaleZModH0AddEquiv n x`. -/
@[simp, grind =] lemma const_smallEtaleZModH0AddEquivOfConnected [ConnectedSpace S] (n : ℕ)
    (x : (S.smallEtaleZMod n).H 0) :
    LocallyConstant.const S (S.smallEtaleZModH0AddEquivOfConnected n x) =
      S.smallEtaleZModH0AddEquiv n x := by
  rw [← S.smallEtaleZModH0AddEquivOfConnected_symm_apply n
    (S.smallEtaleZModH0AddEquivOfConnected n x), AddEquiv.symm_apply_apply]

/-- On a connected scheme `S`, evaluating `S.smallEtaleZModH0AddEquiv n x` at any point `s : S`
yields `S.smallEtaleZModH0AddEquivOfConnected n x`. -/
@[grind =] lemma smallEtaleZModH0AddEquiv_apply_of_connected [ConnectedSpace S] (n : ℕ)
    (x : (S.smallEtaleZMod n).H 0) (s : S) :
    S.smallEtaleZModH0AddEquiv n x s = S.smallEtaleZModH0AddEquivOfConnected n x := by
  rw [← const_smallEtaleZModH0AddEquivOfConnected S n x, LocallyConstant.coe_const,
    Function.const_apply]

/-- Degree-`0` étale cohomology `H^0(S_ét, 𝔾_a)` canonically identifies with `Γ(S, ⊤)`. -/
@[expose] def smallEtaleGaH0AddEquiv : S.smallEtaleGa.H 0 ≃+ Γ(S, ⊤) :=
  Sheaf.H.equiv₀ S.smallEtaleGa (Etale.mkIdTerminal S)

/-- Definitional unfolding of `S.smallEtaleGaH0AddEquiv`. -/
theorem smallEtaleGaH0AddEquiv_def :
    S.smallEtaleGaH0AddEquiv = Sheaf.H.equiv₀ S.smallEtaleGa (Etale.mkIdTerminal S) := rfl

end SmallLocallyConstant

end AlgebraicGeometry.Scheme
