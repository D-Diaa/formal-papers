/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Action.Closed
public import PaperLib.RepresentationTheory.Character.Determinant
public import PaperLib.RepresentationTheory.RepresentationRing.LambdaRing
public import TauCeti.RepresentationTheory.GrothendieckGroup.FDRep

import Mathlib.LinearAlgebra.Charpoly.BaseChange
import PaperLib.RepresentationTheory.Induction.Duality
import TauCeti.CategoryTheory.Monoidal.Rigid.Closed

/-!
# Determinant Characters, Unimodularity, and Functorial Exterior Powers in `FDRep`

For a commutative ring $R$ and a monoid or group $G$, this module builds on the determinant
homomorphisms `Representation.detEnd`, `Representation.detChar`, `FDRep.detChar`, and
`FDRep.detFDRep` from `PaperLib.RepresentationTheory.Character.Determinant` to develop
unimodularity (special linear type), Grothendieck-group determinant homomorphisms over fields, and
the functorial and top-degree theory of exterior powers on `FDRep R G`. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `Representation.IsUnimodular`, `FDRep.IsUnimodular`: unimodularity (trivial determinant character
  $\det_\rho = 1$) for unbundled representations and bundled objects of `FDRep R G`.
* `FDRep.exteriorPowerHom`, `FDRep.exteriorPowerFunctor`: functorial lift of `FDRep.exteriorPower`
  to an endofunctor $\Lambda_R^n : \mathrm{FDRep}_R(G) \to \mathrm{FDRep}_R(G)$ for any commutative
  ring $R$, monoid $G$, and degree $n \in \mathbb{N}$.
* `FDRep.exteriorPowerActionResNatIso`: natural isomorphism commuting restriction along a monoid
  homomorphism with `FDRep.exteriorPowerFunctor`.
* `FDRep.detFDRepLinearEquiv`, `FDRep.exteriorPowerTopIsoOfBasis`: equivariant top exterior power
  isomorphism $\omega_b : \Lambda_R^d V \xrightarrow{\sim} R(\det_V)$ induced by an ordered
  $R$-basis $b = (b_1, \dots, b_d)$ of $V \in \mathrm{FDRep}_R(G)$.
* `TauCeti.repRingDet`, `TauCeti.exactK0FDRepDet`: determinant group homomorphisms out of the split
  representation ring `TauCeti.repRing k G` and the exact Grothendieck group
  `TauCeti.ExactK0 (TauCeti.ExactStructure.abelian (FDRep k G))`.

## Main results

* `Representation.Equiv.isUnimodular_iff`, `FDRep.isUnimodular_congr`, `FDRep.detChar_tensorUnit`,
  `Representation.detChar_baseChange`, `FDRep.detChar_biprod`: isomorphism invariance, unit law,
  scalar extension, and biproduct multiplicativity of determinant characters over commutative rings.
* `FDRep.detChar_eq_mul_of_shortExact`, `FDRep.detChar_tensor`, `FDRep.detChar_rightDual`,
  `Representation.detChar_linHom`, `FDRep.detChar_linHom`, `FDRep.detChar_ihom`: short-exact
  multiplicativity and tensor, dual, and internal-$\mathrm{Hom}$ power laws over fields.
* `TauCeti.exactK0FDRepDet_comp_fromSplit`, `TauCeti.exactK0FDRepDet_fromSplit`: compatibility of
  the split and exact Grothendieck-group determinant homomorphisms along `ExactK0.fromSplit`.
* `FDRep.isUnimodular_shortExact_iff`, `FDRep.instIsUnimodularBiprod`,
  `FDRep.instIsUnimodularRightDual`, `FDRep.instIsUnimodularTensor`,
  `FDRep.instIsUnimodularIhom`, `FDRep.not_isUnimodular_zmod_two_sign`,
  `FDRep.exists_nontrivial_isUnimodular`, `FDRep.exists_nontrivial_not_isUnimodular`: permanence
  properties of unimodularity and nontrivial separation witnesses over $\mathbb{Q}$ on
  `Multiplicative (ZMod 2)`.
* `FDRep.instAdditiveExteriorPowerFunctorOne`, `FDRep.instLinearExteriorPowerFunctorOne`,
  `FDRep.actionRes_obj_exteriorPower`,
  `FDRep.detFDRepLinearEquiv_exteriorPowerTopIsoOfBasis_ιMulti`,
  `FDRep.detFDRepLinearEquiv_exteriorPowerTopIsoOfBasis_basis`,
  `FDRep.nonempty_exteriorPower_finrank_iso_detFDRep`: $R$-linearity of $\Lambda_R^1$, restriction
  commutation, and the top exterior determinant isomorphism.

## Implementation notes

Over a general commutative ring $R$, Mathlib's `LinearMap.det` defaults to $1$ on modules without a
finite free basis; accordingly, `FDRep.detChar_biprod` assumes
`[Module.Free R V] [Module.Free R W]`, whereas over a field $k$, `FDRep.detChar_biprod_field` holds
unconditionally.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer-Verlag, New York, 1977, `doi:10.1007/978-1-4684-9458-7`, ISBN 978-0-387-90190-9.
* W. Fulton and J. Harris, *Representation Theory: A First Course*, Graduate Texts in Mathematics
  129, Springer, 2004, `doi:10.1007/978-1-4612-0979-9`, ISBN 0-387-97495-4.
* N. Bourbaki, *Algebra. I. Chapters 1–3*, Elements of Mathematics, Springer-Verlag, Berlin, 1998
  (softcover edition of the 2nd printing 1989), ISBN 3-540-64243-9.
-/

public section

open scoped TensorProduct PaperLib.Action
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonoidalClosed

/-! ### Unbundled Unimodularity and Base Change -/

namespace Representation

section GroupDet

variable {R G H V W : Type*} [CommRing R] [Group G] [Group H]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- A group representation $(\rho, V)$ is unimodular (of special linear type) if its determinant
character $\det_\rho : G \to R^\times$ is trivial. -/
class IsUnimodular (ρ : Representation R G V) : Prop where
  /-- Vanishing (triviality) of the determinant character $\det_\rho = 1$. -/
  detChar_eq_one : ρ.detChar = 1

/-- `Representation.IsUnimodular ρ` holds if and only if `ρ.detChar = 1`. -/
@[simp, grind =]
theorem isUnimodular_iff (ρ : Representation R G V) :
    ρ.IsUnimodular ↔ ρ.detChar = 1 :=
  ⟨fun h ↦ h.detChar_eq_one, fun h ↦ ⟨h⟩⟩

/-- Elementwise criterion for unimodularity of a group representation. -/
theorem isUnimodular_iff_forall (ρ : Representation R G V) :
    ρ.IsUnimodular ↔ ∀ g : G, LinearMap.det (ρ g) = 1 := by
  rw [isUnimodular_iff, MonoidHom.ext_iff]
  exact forall_congr' fun g ↦ by rw [← Units.val_inj, coe_detChar_apply, MonoidHom.one_apply,
    Units.val_one]

/-- Every operator in a unimodular group representation has determinant $1$. -/
theorem IsUnimodular.det_apply_eq_one (ρ : Representation R G V) [h : ρ.IsUnimodular] (g : G) :
    LinearMap.det (ρ g) = 1 :=
  (isUnimodular_iff_forall ρ).mp h g

/-- Unimodularity is invariant across equivalences of group representations. -/
theorem Equiv.isUnimodular_iff {ρ : Representation R G V} {σ : Representation R G W}
    (e : ρ.Equiv σ) : ρ.IsUnimodular ↔ σ.IsUnimodular := by
  rw [Representation.isUnimodular_iff, Representation.isUnimodular_iff, detChar_eq_of_equiv e]

/-- The trivial representation on any $R$-module is unimodular. -/
instance instIsUnimodularTrivial : (trivial R G V).IsUnimodular :=
  ⟨detChar_trivial⟩

/-- A linear-character representation `Representation.ofLinearCharacter χ` is unimodular if and
only if $\chi = 1$. -/
@[grind =]
theorem isUnimodular_ofLinearCharacter_iff (χ : G →* Rˣ) :
    (ofLinearCharacter χ).IsUnimodular ↔ χ = 1 := by
  rw [isUnimodular_iff, detChar_ofLinearCharacter]

/-- Restriction of a unimodular representation along a group homomorphism remains unimodular. -/
instance instIsUnimodularComp (ρ : Representation R G V) [hρ : ρ.IsUnimodular] (φ : H →* G) :
    IsUnimodular (ρ.comp φ) := by
  rw [isUnimodular_iff, detChar_comp, hρ.detChar_eq_one]
  ext; rfl

/-- On a finite free $R$-module, scalar extension along a commutative $R$-algebra $S$ maps the
determinant character via `Units.map (algebraMap R S)`. -/
@[simp, grind =]
theorem detChar_baseChange [Module.Free R V] [Module.Finite R V]
    (S : Type*) [CommRing S] [Algebra R S] (ρ : Representation R G V) (g : G) :
    (Representation.baseChange S ρ).detChar g =
      Units.map (algebraMap R S : R →* S) (ρ.detChar g) := by
  ext
  simp [Representation.baseChange_apply, LinearMap.det_baseChange]

end GroupDet

end Representation

/-! ### Bundled Determinant Characters, Exterior-Power Functors, and Algebraic Laws in `FDRep` -/

namespace FDRep

universe u v v'

section ExteriorFunctor

variable {R : Type u} {G : Type v} {H : Type v'} [CommRing R] [Monoid G] [Monoid H]

private def mkFDRepHom {X Y : FDRep R G} (f : X →ₗ[R] Y)
    (hf : ∀ (g : G) (x : X), f (X.ρ g x) = Y.ρ g (f x)) : X ⟶ Y where
  hom := InducedCategory.homMk (ModuleCat.ofHom f)
  comm g := by
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    exact LinearMap.ext (hf g)

private lemma fdrep_hom_ext_linearMap {X Y : FDRep R G} {f₁ f₂ : X ⟶ Y}
    (h : f₁.hom.hom.hom = f₂.hom.hom.hom) : f₁ = f₂ := by
  apply Action.hom_ext
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  exact h

private lemma fdrep_hom_ext {X Y : FDRep R G} {f₁ f₂ : X ⟶ Y}
    (h : ∀ x : X, f₁.hom.hom.hom x = f₂.hom.hom.hom x) : f₁ = f₂ :=
  fdrep_hom_ext_linearMap (LinearMap.ext h)

/-- Equivariant morphism $\Lambda_R^n(\varphi) : \Lambda_R^n V \to \Lambda_R^n W$ induced on
$n$-th exterior powers by a morphism $\varphi : V \to W$ in `FDRep R G`. -/
noncomputable def exteriorPowerHom {V W : FDRep R G} (φ : V ⟶ W) (n : ℕ) :
    V.exteriorPower n ⟶ W.exteriorPower n :=
  mkFDRepHom (_root_.exteriorPower.map n φ.hom.hom.hom) fun g x ↦ by
    have h := (_root_.exteriorPower.map_comp (V.ρ g) φ.hom.hom.hom (n := n)).symm.trans <|
      (congrArg (_root_.exteriorPower.map n) (FDRep.hom_hom_hom_comm φ g)).trans
        (_root_.exteriorPower.map_comp φ.hom.hom.hom (W.ρ g))
    rw [exteriorPower_ρ_apply, exteriorPower_ρ_apply]
    exact LinearMap.congr_fun h x

/-- Underlying $R$-linear map of `FDRep.exteriorPowerHom`. -/
@[simp, grind =]
theorem exteriorPowerHom_hom {V W : FDRep R G} (φ : V ⟶ W) (n : ℕ) :
    (exteriorPowerHom φ n).hom.hom.hom = _root_.exteriorPower.map n φ.hom.hom.hom := (rfl)

/-- `FDRep.exteriorPowerHom` preserves identity morphisms in `FDRep R G`. -/
@[simp]
theorem exteriorPowerHom_id (V : FDRep R G) (n : ℕ) :
    exteriorPowerHom (𝟙 V) n = 𝟙 (V.exteriorPower n) :=
  fdrep_hom_ext_linearMap (_root_.exteriorPower.map_id (R := R) (M := V) (n := n))

/-- `FDRep.exteriorPowerHom` preserves composition of morphisms in `FDRep R G`. -/
@[simp]
theorem exteriorPowerHom_comp {U V W : FDRep R G} (f : U ⟶ V) (g : V ⟶ W) (n : ℕ) :
    exteriorPowerHom (f ≫ g) n = exteriorPowerHom f n ≫ exteriorPowerHom g n :=
  fdrep_hom_ext_linearMap (_root_.exteriorPower.map_comp f.hom.hom.hom g.hom.hom.hom)

variable (R G) in
/-- The $n$-th exterior power endofunctor $\Lambda_R^n : \mathrm{FDRep}_R(G) \to
\mathrm{FDRep}_R(G)$ for any commutative ring $R$, monoid $G$, and degree $n \in \mathbb{N}$. -/
@[expose] noncomputable def exteriorPowerFunctor (n : ℕ) : FDRep R G ⥤ FDRep R G where
  obj V := V.exteriorPower n
  map φ := exteriorPowerHom φ n
  map_id V := exteriorPowerHom_id V n
  map_comp f g := exteriorPowerHom_comp f g n

/-- Definitional characterization of `FDRep.exteriorPowerFunctor` on objects and morphisms. -/
theorem exteriorPowerFunctor_def (n : ℕ) :
    (∀ V : FDRep R G, (exteriorPowerFunctor R G n).obj V = V.exteriorPower n) ∧
      ∀ {V W : FDRep R G} (φ : V ⟶ W),
        (exteriorPowerFunctor R G n).map φ = exteriorPowerHom φ n :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Object action of `FDRep.exteriorPowerFunctor R G n`: sends `V` to `V.exteriorPower n`. -/
@[simp, grind =]
theorem exteriorPowerFunctor_obj (V : FDRep R G) (n : ℕ) :
    (exteriorPowerFunctor R G n).obj V = V.exteriorPower n := (rfl)

/-- Morphism action of `FDRep.exteriorPowerFunctor R G n`: sends `φ` to
`FDRep.exteriorPowerHom φ n`. -/
@[simp, grind =]
theorem exteriorPowerFunctor_map {V W : FDRep R G} (φ : V ⟶ W) (n : ℕ) :
    (exteriorPowerFunctor R G n).map φ = exteriorPowerHom φ n := (rfl)

/-- The first exterior power functor $\Lambda_R^1$ on `FDRep R G` is additive. -/
instance instAdditiveExteriorPowerFunctorOne : (exteriorPowerFunctor R G 1).Additive where
  map_add {X Y} f g := fdrep_hom_ext_linearMap <| by
    apply (LinearMap.cancel_left (_root_.exteriorPower.oneEquiv R Y).injective).mp
    change (_root_.exteriorPower.oneEquiv R Y).toLinearMap ∘ₗ
        _root_.exteriorPower.map 1 (f.hom.hom.hom + g.hom.hom.hom) =
      (_root_.exteriorPower.oneEquiv R Y).toLinearMap ∘ₗ
        (_root_.exteriorPower.map 1 f.hom.hom.hom + _root_.exteriorPower.map 1 g.hom.hom.hom)
    rw [LinearMap.comp_add,
      _root_.exteriorPower.oneEquiv_naturality (f.hom.hom.hom + g.hom.hom.hom),
      _root_.exteriorPower.oneEquiv_naturality f.hom.hom.hom,
      _root_.exteriorPower.oneEquiv_naturality g.hom.hom.hom, LinearMap.add_comp]

/-- The first exterior power functor $\Lambda_R^1$ on `FDRep R G` is $R$-linear. -/
instance instLinearExteriorPowerFunctorOne : Functor.Linear R (exteriorPowerFunctor R G 1) where
  map_smul {X Y} f r := fdrep_hom_ext_linearMap <| by
    apply (LinearMap.cancel_left (_root_.exteriorPower.oneEquiv R Y).injective).mp
    change (_root_.exteriorPower.oneEquiv R Y).toLinearMap ∘ₗ
        _root_.exteriorPower.map 1 (r • f.hom.hom.hom) =
      (_root_.exteriorPower.oneEquiv R Y).toLinearMap ∘ₗ
        (r • _root_.exteriorPower.map 1 f.hom.hom.hom)
    rw [LinearMap.comp_smul,
      _root_.exteriorPower.oneEquiv_naturality (r • f.hom.hom.hom),
      _root_.exteriorPower.oneEquiv_naturality f.hom.hom.hom, LinearMap.smul_comp]

/-- Restricting along a monoid homomorphism $\varphi : H \to G$ commutes strictly on objects with
`FDRep.exteriorPower`. -/
theorem actionRes_obj_exteriorPower (φ : H →* G) (V : FDRep R G) (n : ℕ) :
    (Action.res (FGModuleCat.{u} R) φ).obj (V.exteriorPower n) =
      FDRep.exteriorPower ((Action.res (FGModuleCat.{u} R) φ).obj V) n := by
  have hρ : FDRep.ρ ((Action.res (FGModuleCat.{u} R) φ).obj (V.exteriorPower n)) =
      FDRep.ρ (FDRep.exteriorPower ((Action.res (FGModuleCat.{u} R) φ).obj V) n) := by
    ext g x
    change (V.exteriorPower n).ρ (φ g) x =
      (exteriorPower ((Action.res (FGModuleCat.{u} R) φ).obj V) n).ρ g x
    rw [exteriorPower_ρ_apply, exteriorPower_ρ_apply]
    rfl
  rw [← FDRep.of_ρ_eq_self ((Action.res (FGModuleCat.{u} R) φ).obj (V.exteriorPower n)),
    ← FDRep.of_ρ_eq_self (FDRep.exteriorPower ((Action.res (FGModuleCat.{u} R) φ).obj V) n)]
  exact congrArg FDRep.of hρ

private noncomputable def actionResExteriorPowerIdIso (φ : H →* G) (V : FDRep R G) (n : ℕ) :
    (Action.res (FGModuleCat.{u} R) φ).obj (V.exteriorPower n) ≅
      FDRep.exteriorPower ((Action.res (FGModuleCat.{u} R) φ).obj V) n where
  hom := mkFDRepHom LinearMap.id fun g (x : ⋀[R]^n V) ↦ by
    change (V.exteriorPower n).ρ (φ g) x =
      (exteriorPower ((Action.res (FGModuleCat.{u} R) φ).obj V) n).ρ g x
    rw [exteriorPower_ρ_apply, exteriorPower_ρ_apply]
    rfl
  inv := mkFDRepHom LinearMap.id fun g (x : ⋀[R]^n V) ↦ by
    change (exteriorPower ((Action.res (FGModuleCat.{u} R) φ).obj V) n).ρ g x =
      (V.exteriorPower n).ρ (φ g) x
    rw [exteriorPower_ρ_apply, exteriorPower_ρ_apply]
    rfl
  hom_inv_id := fdrep_hom_ext_linearMap rfl
  inv_hom_id := fdrep_hom_ext_linearMap rfl

/-- Natural isomorphism $\mathrm{Res}_\varphi \circ \Lambda_R^n \simeq \Lambda_R^n \circ
\mathrm{Res}_\varphi$ commuting restriction along $\varphi : H \to G$ with the $n$-th exterior
power endofunctor on `FDRep`. -/
noncomputable def exteriorPowerActionResNatIso (φ : H →* G) (n : ℕ) :
    exteriorPowerFunctor R G n ⋙ Action.res (FGModuleCat.{u} R) φ ≅
      Action.res (FGModuleCat.{u} R) φ ⋙ exteriorPowerFunctor R H n :=
  NatIso.ofComponents (fun V ↦ actionResExteriorPowerIdIso φ V n) fun _ ↦
    fdrep_hom_ext fun _ ↦ rfl

/-- The underlying $R$-linear map of the forward component of
`FDRep.exteriorPowerActionResNatIso` is the identity. -/
@[simp, grind =]
theorem exteriorPowerActionResNatIso_hom_app_hom (φ : H →* G) (n : ℕ) (V : FDRep R G) :
    ((exteriorPowerActionResNatIso (R := R) φ n).hom.app V).hom.hom.hom =
      LinearMap.id := (rfl)

/-- The underlying $R$-linear map of the inverse component of
`FDRep.exteriorPowerActionResNatIso` is the identity. -/
@[simp, grind =]
theorem exteriorPowerActionResNatIso_inv_app_hom (φ : H →* G) (n : ℕ) (V : FDRep R G) :
    ((exteriorPowerActionResNatIso (R := R) φ n).inv.app V).hom.hom.hom =
      LinearMap.id := (rfl)

end ExteriorFunctor

section Biproducts

variable {R : Type u} {G : Type v} [CommRing R] [Monoid G]

/-- `FDRep R G` has binary biproducts over any commutative ring $R$ and monoid $G$. -/
noncomputable instance instHasBinaryBiproducts : HasBinaryBiproducts (FDRep R G) :=
  HasBinaryBiproducts.of_hasBinaryCoproducts

end Biproducts

section CommRingGroup

variable {R : Type u} {G : Type v} {H : Type v'} [CommRing R] [Group G] [Group H]

/-- An object $V \in \mathrm{FDRep}_R(G)$ is unimodular (of special linear type) if its
underlying representation `V.ρ` is unimodular, equivalently $\det_V = 1$. -/
abbrev IsUnimodular (V : FDRep R G) : Prop :=
  Representation.IsUnimodular V.ρ

/-- `FDRep.IsUnimodular V` holds if and only if `V.detChar = 1`. -/
theorem isUnimodular_iff (V : FDRep R G) : V.IsUnimodular ↔ V.detChar = 1 :=
  Representation.isUnimodular_iff V.ρ

/-- Every element $g \in G$ acts with determinant $1$ on a unimodular object of `FDRep R G`. -/
theorem IsUnimodular.det_ρ_apply_eq_one (V : FDRep R G) [V.IsUnimodular] (g : G) :
    LinearMap.det (V.ρ g) = 1 :=
  Representation.IsUnimodular.det_apply_eq_one V.ρ g

/-- Unimodularity in `FDRep R G` is invariant under isomorphism. -/
theorem isUnimodular_congr {V W : FDRep R G} (e : V ≅ W) : V.IsUnimodular ↔ W.IsUnimodular := by
  rw [isUnimodular_iff, isUnimodular_iff, detChar_eq_of_iso e]

/-- Transfer of `FDRep.IsUnimodular` along an isomorphism. -/
theorem IsUnimodular.of_iso {V W : FDRep R G} [hV : V.IsUnimodular] (e : V ≅ W) :
    W.IsUnimodular :=
  (isUnimodular_congr e).mp hV

/-- The determinant character of the monoidal unit $\mathbf{1} \in \mathrm{FDRep}_R(G)$ is $1$. -/
@[simp, grind =]
theorem detChar_tensorUnit : (𝟙_ (FDRep R G)).detChar = 1 := by
  ext g
  rw [coe_detChar_apply, FDRep.tensorUnit_ρ, LinearMap.det_id, MonoidHom.one_apply, Units.val_one]

/-- The monoidal unit $\mathbf{1} \in \mathrm{FDRep}_R(G)$ is unimodular. -/
instance instIsUnimodularTensorUnit : (𝟙_ (FDRep R G)).IsUnimodular :=
  ⟨detChar_tensorUnit⟩

/-- The determinant character of `V.detFDRep` coincides with `V.detChar`. -/
@[simp]
theorem detChar_detFDRep (V : FDRep R G) : V.detFDRep.detChar = V.detChar := by
  rw [detFDRep_def, detChar_ofLinearCharacter]

/-- The bundled one-dimensional representation `FDRep.ofLinearCharacter χ` is unimodular if and
only if $\chi = 1$. -/
@[grind =]
theorem isUnimodular_ofLinearCharacter_iff (χ : G →* Rˣ) :
    (FDRep.ofLinearCharacter χ).IsUnimodular ↔ χ = 1 := by
  rw [isUnimodular_iff, detChar_ofLinearCharacter]

/-- Restriction preserves unimodularity in `FDRep`. -/
instance instIsUnimodularActionRes (φ : H →* G) (V : FDRep R G) [hV : V.IsUnimodular] :
    IsUnimodular ((Action.res (FGModuleCat.{u} R) φ).obj V) := by
  rw [isUnimodular_iff, detChar_actionRes, (isUnimodular_iff V).mp hV]
  ext; rfl

private noncomputable def prodIsoBiprod (X Y : FDRep R G) :
    FDRep.of (Representation.prod X.ρ Y.ρ) ≅ X ⊞ Y :=
  let P : FDRep R G := FDRep.of (Representation.prod X.ρ Y.ρ)
  let fst : P ⟶ X := mkFDRepHom (LinearMap.fst R X Y) fun _ _ ↦ rfl
  let snd : P ⟶ Y := mkFDRepHom (LinearMap.snd R X Y) fun _ _ ↦ rfl
  let inl : X ⟶ P := mkFDRepHom (LinearMap.inl R X Y) fun _ _ ↦ by simp [P]
  let inr : Y ⟶ P := mkFDRepHom (LinearMap.inr R X Y) fun _ _ ↦ by simp [P]
  let b : BinaryBicone X Y :=
    { pt := P, fst := fst, snd := snd, inl := inl, inr := inr
      inl_fst := fdrep_hom_ext fun _ ↦ rfl, inl_snd := fdrep_hom_ext fun _ ↦ rfl
      inr_fst := fdrep_hom_ext fun _ ↦ rfl, inr_snd := fdrep_hom_ext fun _ ↦ rfl }
  biprod.uniqueUpToIso X Y <| isBinaryBilimitOfTotal b <| fdrep_hom_ext fun z ↦ by
    change (inl.hom.hom.hom (fst.hom.hom.hom z)) + (inr.hom.hom.hom (snd.hom.hom.hom z)) = z
    ext <;> [exact add_zero z.1; exact zero_add z.2]

/-- On binary biproducts of objects in `FDRep R G` whose underlying $R$-modules are free, the
determinant character is multiplicative: $\det_{V \oplus W} = \det_V \cdot \det_W$. -/
@[simp, grind =]
theorem detChar_biprod (V W : FDRep R G) [Module.Free R V] [Module.Free R W] :
    (V ⊞ W).detChar = V.detChar * W.detChar := by
  rw [← detChar_eq_of_iso (prodIsoBiprod V W), detChar_of, Representation.detChar_prod,
    ← detChar_def, ← detChar_def]

/-! ### Top Exterior Power Determinant Isomorphism over Commutative Rings -/

/-- Canonical $R$-linear equivalence identifying the carrier of `V.detFDRep` with $R$. -/
noncomputable def detFDRepLinearEquiv (V : FDRep R G) : (V.detFDRep : Type u) ≃ₗ[R] R :=
  FDRep.isoToLinearEquiv
    (eqToIso ((detFDRep_def V).trans (FDRep.ofLinearCharacter_def V.detChar)))

private noncomputable def exteriorPowerTopIsoAux {d : ℕ} (V : FDRep R G)
    (b : Module.Basis (Fin d) R V) :
    V.exteriorPower d ≅ FDRep.of (Representation.ofLinearCharacter V.detChar) :=
  Action.mkIso (M := V.exteriorPower d)
    (N := FDRep.of (Representation.ofLinearCharacter V.detChar))
    b.exteriorPowerTopEquiv.toFGModuleCatIso fun g ↦ by
      apply InducedCategory.hom_ext
      apply ModuleCat.hom_ext
      ext (x : ⋀[R]^d V)
      change b.exteriorPowerTopEquiv ((V.exteriorPower d).ρ g x) =
        Representation.ofLinearCharacter V.detChar g (b.exteriorPowerTopEquiv x)
      have hm := LinearMap.congr_fun (b.map_exteriorPower_top_eq_det_smul (V.ρ g)) x
      have hρ : (V.exteriorPower d).ρ g x = _root_.exteriorPower.map d (V.ρ g) x := by
        rw [exteriorPower_ρ_apply]; rfl
      rw [hρ, hm, LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul,
        Representation.ofLinearCharacter_apply, coe_detChar_apply]

/-- Top exterior power isomorphism $\omega_b : \Lambda_R^d V \xrightarrow{\sim} R(\det_V)$ in
`FDRep R G` induced by an ordered $R$-basis $b = (b_1, \dots, b_d)$ of $V$. -/
noncomputable def exteriorPowerTopIsoOfBasis {d : ℕ} (V : FDRep R G)
    (b : Module.Basis (Fin d) R V) : V.exteriorPower d ≅ V.detFDRep :=
  exteriorPowerTopIsoAux V b ≪≫
    eqToIso ((detFDRep_def V).trans (FDRep.ofLinearCharacter_def V.detChar)).symm

private lemma trans_eqToIso_symm_eqToIso {X Y Z : FDRep R G} (e : X ≅ Y) (h : Z = Y) :
    (e ≪≫ eqToIso h.symm) ≪≫ eqToIso h = e := by
  cases h; simp

/-- Under `FDRep.detFDRepLinearEquiv`, `FDRep.exteriorPowerTopIsoOfBasis V b` sends any $d$-fold
wedge $v_1 \wedge \dots \wedge v_d$ to its determinant relative to $b$. -/
@[simp, grind =]
theorem detFDRepLinearEquiv_exteriorPowerTopIsoOfBasis_ιMulti {d : ℕ} (V : FDRep R G)
    (b : Module.Basis (Fin d) R V) (v : Fin d → V) :
    detFDRepLinearEquiv V
        (FDRep.isoToLinearEquiv (exteriorPowerTopIsoOfBasis V b)
          (_root_.exteriorPower.ιMulti R d v)) = b.det v := by
  have h1 := trans_eqToIso_symm_eqToIso (exteriorPowerTopIsoAux V b)
    ((detFDRep_def V).trans (FDRep.ofLinearCharacter_def V.detChar))
  have h2 := congrArg (fun i ↦ i.hom.hom.hom (_root_.exteriorPower.ιMulti R d v)) h1
  exact h2.trans (b.exteriorPowerTopEquiv_apply_ιMulti v)

/-- Under `FDRep.detFDRepLinearEquiv`, `FDRep.exteriorPowerTopIsoOfBasis V b` sends the basis wedge
$b_1 \wedge \dots \wedge b_d$ to $1 \in R$. -/
@[grind =]
theorem detFDRepLinearEquiv_exteriorPowerTopIsoOfBasis_basis {d : ℕ} (V : FDRep R G)
    (b : Module.Basis (Fin d) R V) :
    detFDRepLinearEquiv V
        (FDRep.isoToLinearEquiv (exteriorPowerTopIsoOfBasis V b)
          (_root_.exteriorPower.ιMulti R d ⇑b)) = 1 := by
  rw [detFDRepLinearEquiv_exteriorPowerTopIsoOfBasis_ιMulti, Module.Basis.det_self]

end CommRingGroup

/-! ### Short Exact Sequences, Tensor/Dual/Internal-Hom Laws, and Witnesses over Fields -/

section FieldGroup

variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- Over a field $k$, the determinant character is unconditionally multiplicative on binary
biproducts in `FDRep k G`. -/
theorem detChar_biprod_field (V W : FDRep k G) :
    (V ⊞ W).detChar = V.detChar * W.detChar :=
  detChar_biprod V W

/-- For any short exact sequence $0 \to X_1 \to X_2 \to X_3 \to 0$ in `FDRep k G` over a field $k$,
the determinant character satisfies $\det_{X_2} = \det_{X_1} \cdot \det_{X_3}$. -/
theorem detChar_eq_mul_of_shortExact {S : ShortComplex (FDRep k G)} (hS : S.ShortExact) :
    S.X₂.detChar = S.X₁.detChar * S.X₃.detChar := by
  let F : FDRep k G ⥤ ModuleCat k :=
    Action.forget (FGModuleCat k) G ⋙ forget₂ (FGModuleCat k) (ModuleCat k)
  have hSM : (S.map F).ShortExact := hS.map_of_exact F
  let i : Representation.IntertwiningMap S.X₁.ρ S.X₂.ρ :=
    { toLinearMap := S.f.hom.hom.hom
      isIntertwining' := fun g ↦ FDRep.hom_hom_hom_comm S.f g }
  let π : Representation.IntertwiningMap S.X₂.ρ S.X₃.ρ :=
    { toLinearMap := S.g.hom.hom.hom
      isIntertwining' := fun g ↦ FDRep.hom_hom_hom_comm S.g g }
  exact Representation.detChar_eq_mul_of_exact i π
    hSM.moduleCat_injective_f hSM.moduleCat_surjective_g
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSM.exact)

/-- Tensor-product determinant power law in `FDRep k G`:
$\det_{V \otimes W} = \det_V^{\dim_k W} \cdot \det_W^{\dim_k V}$. -/
@[simp, grind =]
theorem detChar_tensor (V W : FDRep k G) :
    (V ⊗ W).detChar = V.detChar ^ Module.finrank k W * W.detChar ^ Module.finrank k V := by
  have hρ : (V ⊗ W).ρ = Representation.tprod V.ρ W.ρ := by
    ext g x
    exact LinearMap.congr_fun (FDRep.tensor_ρ V W g) x
  rw [detChar_def, hρ, Representation.detChar_tprod, ← detChar_def, ← detChar_def]

/-- Determinant character of the categorical right dual $V^{\vee}$ in `FDRep k G`:
$\det_{V^{\vee}} = \det_V^{-1}$. -/
@[simp, grind =]
theorem detChar_rightDual (V : FDRep k G) :
    (Vᘁ).detChar = V.detChar⁻¹ := by
  rw [detChar_eq_of_iso (FDRep.rightDualIsoOfDual V), detChar_of, Representation.detChar_dual,
    detChar_def]

/-- Unbundled determinant character of `Representation.linHom` on finite-dimensional vector spaces
over a field $k$. -/
@[simp, grind =]
theorem _root_.Representation.detChar_linHom {M N : Type*} [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] [AddCommGroup N] [Module k N] [FiniteDimensional k N]
    (ρ : Representation k G M) (σ : Representation k G N) :
    (Representation.linHom ρ σ).detChar =
      (ρ.detChar ^ Module.finrank k N)⁻¹ * σ.detChar ^ Module.finrank k M := by
  rw [← Representation.detChar_eq_of_equiv (Representation.Equiv.dualTensorHom ρ σ),
    Representation.detChar_tprod, Representation.detChar_dual, Subspace.dual_finrank_eq, inv_pow]

/-- Determinant character of the conjugation representation `Representation.linHom V.ρ W.ρ` in
`FDRep k G`: $\det_{\mathrm{Hom}_k(V, W)} = \det_V^{-\dim_k W} \cdot \det_W^{\dim_k V}$. -/
@[grind =]
theorem detChar_linHom (V W : FDRep k G) :
    (FDRep.of (Representation.linHom V.ρ W.ρ)).detChar =
      (V.detChar ^ Module.finrank k W)⁻¹ * W.detChar ^ Module.finrank k V := by
  rw [detChar_of, Representation.detChar_linHom, ← detChar_def, ← detChar_def]

/-- Determinant character of the categorical internal $\mathrm{Hom}$ `V ⟶[FDRep k G] W`:
$\det_{[V, W]} = \det_V^{-\dim_k W} \cdot \det_W^{\dim_k V}$. -/
@[simp, grind =]
theorem detChar_ihom (V W : FDRep k G) :
    (V ⟶[FDRep k G] W).detChar =
      (V.detChar ^ Module.finrank k W)⁻¹ * W.detChar ^ Module.finrank k V := by
  let _ : ExactPairing (Vᘁ) V := BraidedCategory.exactPairing_swap V (Vᘁ)
  have hiso : (V ⟶[FDRep k G] W) ≅ Vᘁ ⊗ W := (TauCeti.ihomIsoTensorLeft (Vᘁ) V).app W
  have hfin : Module.finrank k (Vᘁ : FDRep k G) = Module.finrank k V := by
    rw [(FDRep.isoToLinearEquiv (FDRep.rightDualIsoOfDual V)).finrank_eq]
    exact Subspace.dual_finrank_eq
  rw [detChar_eq_of_iso hiso, detChar_tensor, detChar_rightDual, hfin]
  ext g; simp [inv_pow]

/-- Over a field $k$, every object $V \in \mathrm{FDRep}_k(G)$ has top exterior power
$\Lambda_k^{\dim_k V} V$ isomorphic in `FDRep k G` to its determinant representation
$k(\det_V)$. -/
theorem nonempty_exteriorPower_finrank_iso_detFDRep (V : FDRep k G) :
    Nonempty (V.exteriorPower (Module.finrank k V) ≅ V.detFDRep) :=
  ⟨exteriorPowerTopIsoOfBasis V (Module.finBasis k V)⟩

/-! ### Unimodular Permanence and Nontrivial Separation Witnesses -/

/-- Two-out-of-three unimodularity in short exact sequences in `FDRep k G`:
if $0 \to X_1 \to X_2 \to X_3 \to 0$ is short exact, any two unimodular terms force the third. -/
theorem isUnimodular_shortExact_iff {S : ShortComplex (FDRep k G)} (hS : S.ShortExact) :
    (S.X₁.IsUnimodular → (S.X₂.IsUnimodular ↔ S.X₃.IsUnimodular)) ∧
      (S.X₃.IsUnimodular → (S.X₂.IsUnimodular ↔ S.X₁.IsUnimodular)) := by
  have hmul := detChar_eq_mul_of_shortExact hS
  refine ⟨fun h₁ ↦ ?_, fun h₃ ↦ ?_⟩
  · rw [isUnimodular_iff] at h₁
    rw [isUnimodular_iff, isUnimodular_iff, hmul, h₁, _root_.one_mul S.X₃.detChar]
  · rw [isUnimodular_iff] at h₃
    rw [isUnimodular_iff, isUnimodular_iff, hmul, h₃, _root_.mul_one S.X₁.detChar]

/-- Binary biproducts of unimodular objects in `FDRep k G` are unimodular. -/
instance instIsUnimodularBiprod (V W : FDRep k G) [hV : V.IsUnimodular] [hW : W.IsUnimodular] :
    (V ⊞ W).IsUnimodular := by
  rw [isUnimodular_iff, detChar_biprod, (isUnimodular_iff V).mp hV, (isUnimodular_iff W).mp hW]
  ext; simp

/-- The categorical right dual of a unimodular object in `FDRep k G` is unimodular. -/
instance instIsUnimodularRightDual (V : FDRep k G) [hV : V.IsUnimodular] :
    (Vᘁ).IsUnimodular := by
  rw [isUnimodular_iff, detChar_rightDual, (isUnimodular_iff V).mp hV]
  ext; simp

/-- Tensor products of unimodular objects in `FDRep k G` are unimodular. -/
instance instIsUnimodularTensor (V W : FDRep k G) [hV : V.IsUnimodular] [hW : W.IsUnimodular] :
    (V ⊗ W).IsUnimodular := by
  rw [isUnimodular_iff, detChar_tensor, (isUnimodular_iff V).mp hV, (isUnimodular_iff W).mp hW]
  ext; simp

/-- Internal $\mathrm{Hom}$ between unimodular objects in `FDRep k G` is unimodular. -/
instance instIsUnimodularIhom (V W : FDRep k G) [hV : V.IsUnimodular] [hW : W.IsUnimodular] :
    (V ⟶[FDRep k G] W).IsUnimodular := by
  rw [isUnimodular_iff, detChar_ihom, (isUnimodular_iff V).mp hV, (isUnimodular_iff W).mp hW]
  ext; simp

/-- Over $\mathbb{Q}$, the sign representation of
$C_2 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ is not unimodular. -/
theorem not_isUnimodular_zmod_two_sign :
    ¬ (FDRep.ofLinearCharacter TauCeti.repRingZModTwoSignChar).IsUnimodular := by
  rw [isUnimodular_ofLinearCharacter_iff]
  exact TauCeti.repRingZModTwoSignChar_ne_one

/-- Nontrivial positive witness: the monoidal unit of $\mathrm{FDRep}_{\mathbb{Q}}(C_2)$ has
nontrivial carrier and group and is unimodular. -/
theorem exists_nontrivial_isUnimodular :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      ∃ V : FDRep ℚ (Multiplicative (ZMod 2)), Nontrivial V ∧ V.IsUnimodular := by
  refine ⟨inferInstance, 𝟙_ (FDRep ℚ (Multiplicative (ZMod 2))), ?_, inferInstance⟩
  change Nontrivial ℚ
  infer_instance

/-- Nontrivial negative witness: the rational sign representation of
$C_2 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ has nontrivial carrier and group and is not
unimodular. -/
theorem exists_nontrivial_not_isUnimodular :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      ∃ V : FDRep ℚ (Multiplicative (ZMod 2)), Nontrivial V ∧ ¬ V.IsUnimodular := by
  refine ⟨inferInstance, FDRep.ofLinearCharacter TauCeti.repRingZModTwoSignChar, ?_,
    not_isUnimodular_zmod_two_sign⟩
  exact (FDRep.isoToLinearEquiv (eqToIso
    (FDRep.ofLinearCharacter_def TauCeti.repRingZModTwoSignChar))).nontrivial

end FieldGroup

end FDRep

/-! ### Grothendieck-Group Determinant Homomorphisms -/

namespace TauCeti

universe u v

section GrothendieckDet

variable {k : Type u} {G : Type v} [Field k] [Group G]

variable (k G) in
private noncomputable def splitDetInvariant :
    SplitK0.AdditiveInvariant (FDRep k G) (Additive (G →* kˣ)) where
  obj V := Additive.ofMul V.detChar
  map_iso _ _ e := congrArg Additive.ofMul (FDRep.detChar_eq_of_iso e)
  map_biprod V W := by rw [FDRep.detChar_biprod, ofMul_mul]

variable (k G) in
/-- Determinant group homomorphism $R_k(G) \to+ \mathrm{Additive}(G \to* k^\times)$ out of the
split representation ring, sending $[V] \mapsto \det_V$. -/
noncomputable def repRingDet : repRing k G →+ Additive (G →* kˣ) :=
  SplitK0.lift (splitDetInvariant k G)

/-- Evaluation of `TauCeti.repRingDet` on a split generator class `[V]`. -/
@[simp, grind =]
theorem repRingDet_of (V : FDRep k G) :
    repRingDet k G (SplitK0.of V) = Additive.ofMul V.detChar :=
  SplitK0.lift_of (splitDetInvariant k G) V

/-- Multiplicative evaluation of `TauCeti.repRingDet` on a generator class $[V]$. -/
@[grind =]
theorem toMul_repRingDet_of (V : FDRep k G) :
    Additive.toMul (repRingDet k G (SplitK0.of V)) = V.detChar := by
  rw [repRingDet_of, toMul_ofMul]

/-- `TauCeti.repRingDet` is the unique additive homomorphism out of `repRing k G` sending every
generator $[V]$ to $\det_V$. -/
theorem repRingDet_unique (f : repRing k G →+ Additive (G →* kˣ))
    (hf : ∀ V : FDRep k G, f (SplitK0.of V) = Additive.ofMul V.detChar) :
    f = repRingDet k G :=
  SplitK0.lift_unique (splitDetInvariant k G) f hf

variable (k G) in
private noncomputable def exactDetInvariant :
    ExactK0.AdditiveInvariant (ExactStructure.abelian (FDRep k G)) (Additive (G →* kˣ)) where
  obj V := Additive.ofMul V.detChar
  map_conflation {S} hS := by
    rw [FDRep.detChar_eq_mul_of_shortExact ((ExactStructure.abelian_conflation S).mp hS),
      ofMul_mul]

variable (k G) in
/-- Determinant group homomorphism $G_0(\mathrm{FDRep}_k(G)) \to+ \mathrm{Additive}(G \to*
k^\times)$ out of the exact Grothendieck group of `FDRep k G`, sending $[V] \mapsto \det_V$. -/
noncomputable def exactK0FDRepDet :
    ExactK0.{max u v} (ExactStructure.abelian (FDRep k G)) →+ Additive (G →* kˣ) :=
  ExactK0.lift (exactDetInvariant k G)

/-- Evaluation of `TauCeti.exactK0FDRepDet` on an exact Grothendieck generator class `[V]`. -/
@[simp, grind =]
theorem exactK0FDRepDet_of (V : FDRep k G) :
    exactK0FDRepDet k G (ExactK0.of V) = Additive.ofMul V.detChar :=
  ExactK0.lift_of (exactDetInvariant k G) V

/-- Multiplicative evaluation of `TauCeti.exactK0FDRepDet` on an exact class $[V]$. -/
@[grind =]
theorem toMul_exactK0FDRepDet_of (V : FDRep k G) :
    Additive.toMul (exactK0FDRepDet k G (ExactK0.of V)) = V.detChar := by
  rw [exactK0FDRepDet_of, toMul_ofMul]

/-- `TauCeti.exactK0FDRepDet` is the unique additive homomorphism out of the exact Grothendieck
group sending every object class $[V]$ to $\det_V$. -/
theorem exactK0FDRepDet_unique
    (f : ExactK0.{max u v} (ExactStructure.abelian (FDRep k G)) →+ Additive (G →* kˣ))
    (hf : ∀ V : FDRep k G, f (ExactK0.of V) = Additive.ofMul V.detChar) :
    f = exactK0FDRepDet k G :=
  ExactK0.lift_unique (exactDetInvariant k G) f hf

/-- Compatibility of the split and exact Grothendieck-group determinant homomorphisms along
`ExactK0.fromSplit`. -/
@[simp]
theorem exactK0FDRepDet_comp_fromSplit :
    (exactK0FDRepDet k G).comp (ExactK0.fromSplit (ExactStructure.abelian (FDRep k G))) =
      repRingDet k G :=
  repRingDet_unique _ fun V ↦ by simp

/-- Pointwise compatibility of `TauCeti.exactK0FDRepDet` and `TauCeti.repRingDet` along
`ExactK0.fromSplit`. -/
@[simp]
theorem exactK0FDRepDet_fromSplit (x : repRing k G) :
    exactK0FDRepDet k G (ExactK0.fromSplit (ExactStructure.abelian (FDRep k G)) x) =
      repRingDet k G x :=
  DFunLike.congr_fun exactK0FDRepDet_comp_fromSplit x

end GrothendieckDet

end TauCeti
