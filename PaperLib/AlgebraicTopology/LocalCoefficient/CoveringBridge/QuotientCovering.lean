module

public import PaperLib.AlgebraicTopology.LocalCoefficient.MonodromyEquivalence
public import TauCeti.AlgebraicTopology.LocalCoefficient.QuotientCovering.Exact

import TauCeti.AlgebraicTopology.LocalCoefficient.QuotientCovering.Trivialization
import TauCeti.RepresentationTheory.Rep.ChangeOfGroup

/-!
# Quotient-Covering Monodromy Comparison and Associated Local Systems

This module compares quotient-covering monodromy with basepoint monodromy of associated
coinvariant local coefficient systems:

- **Quotient-covering monodromy homomorphism and group isomorphism**
  (`IsQuotientCoveringMap.monodromyGroupHom`, `IsQuotientCoveringMap.monodromyGroupMulEquiv`):
  for a quotient covering `p : E → B` with group `G` and chosen sheet `e ∈ p⁻¹(x)`, composing
  Mathlib's `fundamentalGroupToMulOpposite` with `(MulEquiv.inv' G).symm` produces a group
  homomorphism `π₁(B, x) →* G` uniquely characterized by `(μ γ)⁻¹ • e = γ_* e`, satisfying
  basepoint-sheet conjugation, surjective when `E` is path-connected, and a group isomorphism
  when `E` is simply connected.
- **Associated local system monodromy comparison and categorical equivalence**
  (`IsQuotientCoveringMap.associatedLocalSystem_map_comp_fiberIso`,
  `IsQuotientCoveringMap.associatedLocalSystemMonodromyIso`,
  `IsQuotientCoveringMap.associatedLocalSystemCompOfRepIso`,
  `IsQuotientCoveringMap.associatedLocalSystemIsoOfRepresentation`,
  `IsQuotientCoveringMap.associatedLocalSystemEquivalence`,
  `IsQuotientCoveringMap.isEquivalence_associatedLocalSystemFunctor`): for a commutative ring `k`
  and `A : Rep k G`, the sheet-coordinate isomorphism `associatedLocalSystemFiberIso` intertwines
  basepoint monodromy of `associatedLocalSystem k A` with `Rep.res (monodromyGroupHom e) A`,
  assembling into a natural isomorphism
  `associatedLocalSystemFunctor k ⋙ monodromyFunctor k B x ≅ Rep.resFunctor (monodromyGroupHom e)`,
  reconstructing `associatedLocalSystem k A` via `ofRepresentation` when `B` is path-connected,
  and promoting `associatedLocalSystemFunctor k` to an equivalence of categories
  `Rep k G ≌ LocalCoefficientSystem k B` when `B` is path-connected and `E` is simply connected.

## Main declarations

- `IsQuotientCoveringMap.monodromyGroupHom`, `IsQuotientCoveringMap.monodromyGroupMulEquiv`
- `IsQuotientCoveringMap.associatedLocalSystem_map_comp_fiberIso`,
  `IsQuotientCoveringMap.associatedLocalSystemMonodromyIso`,
  `IsQuotientCoveringMap.associatedLocalSystemCompOfRepIso`,
  `IsQuotientCoveringMap.associatedLocalSystemIsoOfRepresentation`,
  `IsQuotientCoveringMap.associatedLocalSystemEquivalence`,
  `IsQuotientCoveringMap.isEquivalence_associatedLocalSystemFunctor`
-/

public section

noncomputable section

open CategoryTheory TauCeti

universe u

namespace IsQuotientCoveringMap

/-! ### Quotient-covering monodromy homomorphism and group isomorphism -/

section MonodromyGroupHom

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
  {G : Type*} [Group G] [MulAction G E] (hG : IsQuotientCoveringMap p G)

/-- **Quotient-covering monodromy homomorphism** at a chosen sheet `e ∈ p ⁻¹' {x}`: sends each
loop class `γ : FundamentalGroup B x` to
`(hG.fiberEquivGroup e (hG.isCoveringMap.monodromy γ.asHom e))⁻¹`, obtained by composing
`hG.fundamentalGroupToMulOpposite e` with `(MulEquiv.inv' G).symm`. -/
def monodromyGroupHom {x : B} (e : p ⁻¹' {x}) : FundamentalGroup B x →* G :=
  (MulEquiv.inv' G).symm.toMonoidHom.comp (hG.fundamentalGroupToMulOpposite e)

/-- Factorization of `monodromyGroupHom` through `fundamentalGroupToMulOpposite` and group
inversion `(MulEquiv.inv' G).symm`. -/
theorem monodromyGroupHom_def {x : B} (e : p ⁻¹' {x}) :
    hG.monodromyGroupHom e =
      (MulEquiv.inv' G).symm.toMonoidHom.comp (hG.fundamentalGroupToMulOpposite e) := by
  rfl

/-- Evaluating `monodromyGroupHom` at `γ` returns the inverse of the torsor coordinate of
`γ_* e` relative to `e`. -/
@[simp, grind =]
theorem monodromyGroupHom_apply {x : B} (e : p ⁻¹' {x}) (γ : FundamentalGroup B x) :
    hG.monodromyGroupHom e γ =
      (hG.fiberEquivGroup e (hG.isCoveringMap.monodromy γ.asHom e))⁻¹ := by
  rfl

/-- Characterization of `monodromyGroupHom`: `hG.monodromyGroupHom e γ = g` if and only if
covering monodromy along `γ` sends `e` to `g⁻¹ • e` in `E`. -/
theorem monodromyGroupHom_apply_eq_iff {x : B} (e : p ⁻¹' {x}) (γ : FundamentalGroup B x)
    (g : G) :
    hG.monodromyGroupHom e γ = g ↔
      g⁻¹ • (e : E) = hG.isCoveringMap.monodromy γ.asHom e := by
  rw [monodromyGroupHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_eq, hG.fundamentalGroupToMulOpposite_apply_eq_iff]
  rfl

/-- Fibre-subtype characterization of `monodromyGroupHom`: `hG.monodromyGroupHom e γ = g` if and
only if `g⁻¹ • e = hG.isCoveringMap.monodromy γ.asHom e` in `p ⁻¹' {x}`. -/
theorem monodromyGroupHom_apply_eq_iff_fiber {x : B} (e : p ⁻¹' {x}) (γ : FundamentalGroup B x)
    (g : G) :
    let _ := hG.mulActionFiber x
    hG.monodromyGroupHom e γ = g ↔ g⁻¹ • e = hG.isCoveringMap.monodromy γ.asHom e := by
  dsimp only
  let _ := hG.mulActionFiber x
  rw [hG.monodromyGroupHom_apply_eq_iff, ← hG.coe_mulActionFiber_smul, Subtype.ext_iff]

/-- Uniqueness characterization of `monodromyGroupHom` among group homomorphisms
`FundamentalGroup B x →* G`. -/
theorem eq_monodromyGroupHom_iff {x : B} (e : p ⁻¹' {x}) (φ : FundamentalGroup B x →* G) :
    φ = hG.monodromyGroupHom e ↔
      ∀ γ : FundamentalGroup B x, (φ γ)⁻¹ • (e : E) = hG.isCoveringMap.monodromy γ.asHom e := by
  rw [DFunLike.ext_iff]
  refine forall_congr' fun γ ↦ ?_
  rw [eq_comm, hG.monodromyGroupHom_apply_eq_iff]

/-- Covering monodromy along `γ` translates the chosen sheet `e` by `(hG.monodromyGroupHom e γ)⁻¹`
in the total space `E`. -/
theorem inv_monodromyGroupHom_smul {x : B} (e : p ⁻¹' {x}) (γ : FundamentalGroup B x) :
    (hG.monodromyGroupHom e γ)⁻¹ • (e : E) = hG.isCoveringMap.monodromy γ.asHom e :=
  (hG.monodromyGroupHom_apply_eq_iff e γ _).mp rfl

/-- Covering monodromy along `γ` translates the chosen sheet `e` by `(hG.monodromyGroupHom e γ)⁻¹`
in the fibre `p ⁻¹' {x}`. -/
theorem inv_monodromyGroupHom_smul_fiber {x : B} (e : p ⁻¹' {x}) (γ : FundamentalGroup B x) :
    let _ := hG.mulActionFiber x
    (hG.monodromyGroupHom e γ)⁻¹ • e = hG.isCoveringMap.monodromy γ.asHom e :=
  Subtype.ext (hG.inv_monodromyGroupHom_smul e γ)

/-- A loop class lies in the kernel of `monodromyGroupHom e` if and only if covering monodromy
fixes the sheet `e`. -/
theorem monodromyGroupHom_eq_one_iff {x : B} (e : p ⁻¹' {x}) (γ : FundamentalGroup B x) :
    hG.monodromyGroupHom e γ = 1 ↔ hG.isCoveringMap.monodromy γ.asHom e = e := by
  rw [hG.monodromyGroupHom_apply_eq_iff, inv_one, one_smul, eq_comm, Subtype.ext_iff]

/-- **Sheet-change conjugation law**: translating the chosen sheet `e` by `g : G` conjugates
`monodromyGroupHom` by `g`. -/
theorem monodromyGroupHom_smul {x : B} (e : p ⁻¹' {x}) (g : G) (γ : FundamentalGroup B x) :
    let _ := hG.mulActionFiber x
    hG.monodromyGroupHom (g • e) γ = g * hG.monodromyGroupHom e γ * g⁻¹ := by
  dsimp only
  let _ := hG.mulActionFiber x
  have hperm : g • e = hG.toPermFiber x g e := rfl
  rw [hperm, monodromyGroupHom_def, MonoidHom.comp_apply,
    hG.fundamentalGroupToMulOpposite_toPermFiber]
  change (g * (hG.fundamentalGroupToMulOpposite e γ).unop * g⁻¹)⁻¹ =
    g * ((hG.fundamentalGroupToMulOpposite e γ).unop)⁻¹ * g⁻¹
  group

/-- When `G` is commutative, `monodromyGroupHom` is independent of the chosen sheet over `x`. -/
theorem monodromyGroupHom_eq [IsMulCommutative G] {x : B} (e e' : p ⁻¹' {x}) :
    hG.monodromyGroupHom e = hG.monodromyGroupHom e' := by
  ext γ
  rw [monodromyGroupHom_def, monodromyGroupHom_def, MonoidHom.comp_apply, MonoidHom.comp_apply,
    hG.fundamentalGroupToMulOpposite_eq e e']

/-- When the total space `E` is path-connected, `monodromyGroupHom e` is surjective. -/
theorem monodromyGroupHom_surjective [PathConnectedSpace E] {x : B} (e : p ⁻¹' {x}) :
    Function.Surjective (hG.monodromyGroupHom e) :=
  (MulEquiv.inv' G).symm.surjective.comp (hG.fundamentalGroupToMulOpposite_surjective e)

/-- When the total space `E` is simply connected, `monodromyGroupHom e` is injective. -/
theorem monodromyGroupHom_injective [SimplyConnectedSpace E] {x : B} (e : p ⁻¹' {x}) :
    Function.Injective (hG.monodromyGroupHom e) :=
  (MulEquiv.inv' G).symm.injective.comp (hG.fundamentalGroupToMulOpposite_injective e)

/-- **Quotient-covering monodromy isomorphism**: when `E` is simply connected, `monodromyGroupHom e`
promotes to a group isomorphism `FundamentalGroup B x ≃* G`. -/
def monodromyGroupMulEquiv [SimplyConnectedSpace E] {x : B} (e : p ⁻¹' {x}) :
    FundamentalGroup B x ≃* G :=
  (hG.fundamentalGroupEquiv e).trans (MulEquiv.inv' G).symm

/-- Factorization of `monodromyGroupMulEquiv` through `fundamentalGroupEquiv` and group
inversion `(MulEquiv.inv' G).symm`. -/
theorem monodromyGroupMulEquiv_def [SimplyConnectedSpace E] {x : B} (e : p ⁻¹' {x}) :
    hG.monodromyGroupMulEquiv e = (hG.fundamentalGroupEquiv e).trans (MulEquiv.inv' G).symm := by
  rfl

/-- The underlying monoid homomorphism of `monodromyGroupMulEquiv` is `monodromyGroupHom`. -/
@[simp, grind =]
theorem monodromyGroupMulEquiv_toMonoidHom [SimplyConnectedSpace E] {x : B} (e : p ⁻¹' {x}) :
    (hG.monodromyGroupMulEquiv e : FundamentalGroup B x →* G) = hG.monodromyGroupHom e := by
  rfl

/-- Evaluating `monodromyGroupMulEquiv` agrees with `monodromyGroupHom`. -/
@[simp, grind =]
theorem monodromyGroupMulEquiv_apply [SimplyConnectedSpace E] {x : B} (e : p ⁻¹' {x})
    (γ : FundamentalGroup B x) :
    hG.monodromyGroupMulEquiv e γ =
      (hG.fiberEquivGroup e (hG.isCoveringMap.monodromy γ.asHom e))⁻¹ := by
  rfl

/-- Characterization of `monodromyGroupMulEquiv` on a simply connected quotient cover. -/
theorem monodromyGroupMulEquiv_apply_eq_iff [SimplyConnectedSpace E] {x : B} (e : p ⁻¹' {x})
    (γ : FundamentalGroup B x) (g : G) :
    hG.monodromyGroupMulEquiv e γ = g ↔
      g⁻¹ • (e : E) = hG.isCoveringMap.monodromy γ.asHom e :=
  hG.monodromyGroupHom_apply_eq_iff e γ g

/-- Covering monodromy along `(hG.monodromyGroupMulEquiv e).symm g` translates `e` to `g⁻¹ • e`. -/
@[simp, grind =]
theorem inv_monodromyGroupMulEquiv_symm_smul [SimplyConnectedSpace E] {x : B} (e : p ⁻¹' {x})
    (g : G) :
    (hG.isCoveringMap.monodromy ((hG.monodromyGroupMulEquiv e).symm g).asHom e : E) =
      g⁻¹ • (e : E) :=
  ((hG.monodromyGroupMulEquiv_apply_eq_iff e _ g).mp (MulEquiv.apply_symm_apply _ g)).symm

end MonodromyGroupHom

/-! ### Associated local system monodromy comparison and categorical equivalence -/

section AssociatedLocalSystem

variable {E B : TopCat.{u}} {p : E ⟶ B} {G : Type u} [Group G] [MulAction G E]
  (hG : IsQuotientCoveringMap p G) (k : Type u) [CommRing k]

/-- **Sheet-coordinate monodromy intertwining**: at a basepoint `x : B` with chosen sheet
`e : p ⁻¹' {x}`, `associatedLocalSystemFiberIso` intertwines loop transport in
`hG.associatedLocalSystem k A` with the action of `hG.monodromyGroupHom e γ` on `A`. -/
@[reassoc]
theorem associatedLocalSystem_map_comp_fiberIso (A : Rep.{u} k G) {x : B} (e : p ⁻¹' {x})
    (γ : FundamentalGroup B x) :
    (hG.associatedLocalSystem k A).map γ.asHom ≫
        (hG.associatedLocalSystemFiberIso k A (x := FundamentalGroupoid.mk x) e).hom =
      (hG.associatedLocalSystemFiberIso k A (x := FundamentalGroupoid.mk x) e).hom ≫
        ModuleCat.ofHom (A.ρ (hG.monodromyGroupHom e γ)) := by
  apply (cancel_epi (hG.associatedLocalSystemFiberIso k A (x := FundamentalGroupoid.mk x) e).inv).1
  rw [← Category.assoc, hG.associatedLocalSystemFiberIso_inv_map,
    hG.associatedLocalSystemFiberIso_inv_comp_hom, Iso.inv_hom_id_assoc]
  rfl

/-- Inverse sheet-coordinate intertwining for loop transport in `hG.associatedLocalSystem k A`. -/
@[reassoc]
theorem associatedLocalSystemFiberIso_inv_comp_map (A : Rep.{u} k G) {x : B} (e : p ⁻¹' {x})
    (γ : FundamentalGroup B x) :
    ModuleCat.ofHom (A.ρ (hG.monodromyGroupHom e γ)) ≫
        (hG.associatedLocalSystemFiberIso k A (x := FundamentalGroupoid.mk x) e).inv =
      (hG.associatedLocalSystemFiberIso k A (x := FundamentalGroupoid.mk x) e).inv ≫
        (hG.associatedLocalSystem k A).map γ.asHom := by
  apply (cancel_mono (hG.associatedLocalSystemFiberIso k A (x := FundamentalGroupoid.mk x) e).hom).1
  rw [Category.assoc, Category.assoc, hG.associatedLocalSystem_map_comp_fiberIso,
    Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]

/-- **Natural monodromy isomorphism for associated local systems**: composing
`hG.associatedLocalSystemFunctor k` with `LocalCoefficientSystem.monodromyFunctor k B x` is
naturally isomorphic to restriction `Rep.resFunctor (hG.monodromyGroupHom e)` along the
quotient-covering monodromy homomorphism at `e : p ⁻¹' {x}`. -/
def associatedLocalSystemMonodromyIso {x : B} (e : p ⁻¹' {x}) :
    hG.associatedLocalSystemFunctor k ⋙ LocalCoefficientSystem.monodromyFunctor k B x ≅
      Rep.resFunctor (hG.monodromyGroupHom e) :=
  NatIso.ofComponents
    (fun A ↦ Rep.mkIso <| Representation.Equiv.mk
      (hG.associatedLocalSystemFiberIso k A (x := FundamentalGroupoid.mk x) e).toLinearEquiv
      fun γ ↦ by
        ext v
        exact congrArg (fun f : _ ⟶ ModuleCat.of k A ↦ f.hom v)
          (hG.associatedLocalSystem_map_comp_fiberIso k A e γ))
    fun {A A'} f ↦ Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      ModuleCat.hom_ext_iff.mp <|
        hG.associatedLocalSystemFiberIso_hom_naturality k f (x := FundamentalGroupoid.mk x) e

/-- Forward component of `associatedLocalSystemMonodromyIso` at `A` acts by
`associatedLocalSystemFiberIso`. -/
@[simp, grind =]
theorem associatedLocalSystemMonodromyIso_hom_app_toLinearMap {x : B} (e : p ⁻¹' {x})
    (A : Rep.{u} k G) :
    (((hG.associatedLocalSystemMonodromyIso k e).hom.app A).hom).toLinearMap =
      (hG.associatedLocalSystemFiberIso k A (x := FundamentalGroupoid.mk x) e).hom.hom := by
  rfl

/-- Inverse component of `associatedLocalSystemMonodromyIso` at `A` acts by the inverse of
`associatedLocalSystemFiberIso`. -/
@[simp, grind =]
theorem associatedLocalSystemMonodromyIso_inv_app_toLinearMap {x : B} (e : p ⁻¹' {x})
    (A : Rep.{u} k G) :
    (((hG.associatedLocalSystemMonodromyIso k e).inv.app A).hom).toLinearMap =
      (hG.associatedLocalSystemFiberIso k A (x := FundamentalGroupoid.mk x) e).inv.hom := by
  rfl

section PathConnectedBase

variable [PathConnectedSpace B]

/-- **Functorial reconstruction of associated local systems on a path-connected base**:
`hG.associatedLocalSystemFunctor k` is naturally isomorphic to restricting along
`hG.monodromyGroupHom e` followed by `LocalCoefficientSystem.ofRepFunctor k B x`. -/
def associatedLocalSystemCompOfRepIso {x : B} (e : p ⁻¹' {x}) :
    hG.associatedLocalSystemFunctor k ≅
      Rep.resFunctor (hG.monodromyGroupHom e) ⋙ LocalCoefficientSystem.ofRepFunctor k B x :=
  (hG.associatedLocalSystemFunctor k).rightUnitor.symm ≪≫
    Functor.isoWhiskerLeft (hG.associatedLocalSystemFunctor k)
      (LocalCoefficientSystem.monodromyCompOfRepIso k B x) ≪≫
    (Functor.associator (hG.associatedLocalSystemFunctor k)
      (LocalCoefficientSystem.monodromyFunctor k B x)
      (LocalCoefficientSystem.ofRepFunctor k B x)).symm ≪≫
    Functor.isoWhiskerRight (hG.associatedLocalSystemMonodromyIso k e)
      (LocalCoefficientSystem.ofRepFunctor k B x)

/-- **Component isomorphism for associated local systems on a path-connected base**: for each
`A : Rep k G`, `hG.associatedLocalSystem k A` is isomorphic in `LocalCoefficientSystem k B` to
`LocalCoefficientSystem.ofRepresentation x (A.ρ.comp (hG.monodromyGroupHom e))`. -/
def associatedLocalSystemIsoOfRepresentation {x : B} (e : p ⁻¹' {x}) (A : Rep.{u} k G) :
    hG.associatedLocalSystem k A ≅
      LocalCoefficientSystem.ofRepresentation x (A.ρ.comp (hG.monodromyGroupHom e)) :=
  (hG.associatedLocalSystemCompOfRepIso k e).app A

/-- Definitional unfolding identifying `associatedLocalSystemIsoOfRepresentation` with the
component of `associatedLocalSystemCompOfRepIso` at `A`. -/
theorem associatedLocalSystemIsoOfRepresentation_def {x : B} (e : p ⁻¹' {x}) (A : Rep.{u} k G) :
    hG.associatedLocalSystemIsoOfRepresentation k e A =
      (hG.associatedLocalSystemCompOfRepIso k e).app A := by
  rfl

/-- At the basepoint `x`, the forward map of `associatedLocalSystemIsoOfRepresentation` is
`(associatedLocalSystemFiberIso k A e).hom`. -/
@[simp, grind =]
theorem associatedLocalSystemIsoOfRepresentation_hom_app_mk {x : B} (e : p ⁻¹' {x})
    (A : Rep.{u} k G) :
    (hG.associatedLocalSystemIsoOfRepresentation k e A).hom.app (FundamentalGroupoid.mk x) =
      (hG.associatedLocalSystemFiberIso k A (x := FundamentalGroupoid.mk x) e).hom := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
  simp only [associatedLocalSystemIsoOfRepresentation, associatedLocalSystemCompOfRepIso,
    Iso.app_hom, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, LocalCoefficientSystem.monodromyCompOfRepIso_hom_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
  exact congrArg ((hG.associatedLocalSystemFiberIso k A (x := FundamentalGroupoid.mk x) e).hom.hom)
    (LocalCoefficientSystem.ofRepresentationMonodromyIso_inv_app_mk_apply x
      (hG.associatedLocalSystem k A) v)

/-- At the basepoint `x`, the inverse map of `associatedLocalSystemIsoOfRepresentation` is
`(associatedLocalSystemFiberIso k A e).inv`. -/
@[simp, grind =]
theorem associatedLocalSystemIsoOfRepresentation_inv_app_mk {x : B} (e : p ⁻¹' {x})
    (A : Rep.{u} k G) :
    (hG.associatedLocalSystemIsoOfRepresentation k e A).inv.app (FundamentalGroupoid.mk x) =
      (hG.associatedLocalSystemFiberIso k A (x := FundamentalGroupoid.mk x) e).inv := by
  refine (cancel_mono
    ((hG.associatedLocalSystemIsoOfRepresentation k e A).hom.app (FundamentalGroupoid.mk x))).1 ?_
  rw [Iso.inv_hom_id_app]
  refine ModuleCat.hom_ext (LinearMap.ext fun (a : A) ↦ ?_)
  rw [associatedLocalSystemIsoOfRepresentation_hom_app_mk]
  exact congrArg (fun f : ModuleCat.of k A ⟶ ModuleCat.of k A ↦ f.hom a)
    (hG.associatedLocalSystemFiberIso k A (x := FundamentalGroupoid.mk x) e).inv_hom_id.symm

section SimplyConnectedCover

variable [SimplyConnectedSpace E]

/-- **Categorical equivalence for simply connected quotient coverings**: when `B` is
path-connected and `E` is simply connected, `hG.associatedLocalSystemFunctor k` and basepoint
monodromy restricted along `(hG.monodromyGroupMulEquiv e).symm` form an equivalence of categories
`Rep k G ≌ LocalCoefficientSystem k B`. -/
def associatedLocalSystemEquivalence {x : B} (e : p ⁻¹' {x}) :
    Rep.{u} k G ≌ LocalCoefficientSystem.{u, u, u} k B :=
  let eqv := (MulEquiv.resFunctorEquiv (k := k) (hG.monodromyGroupMulEquiv e)).trans
    (LocalCoefficientSystem.monodromyEquivalence.{u, u, u} k B x).symm
  have hfun : eqv.functor =
      Rep.resFunctor (hG.monodromyGroupHom e) ⋙ LocalCoefficientSystem.ofRepFunctor k B x := by
    change (MulEquiv.resFunctorEquiv (k := k) (hG.monodromyGroupMulEquiv e)).functor ⋙
        (LocalCoefficientSystem.monodromyEquivalence.{u, u, u} k B x).inverse = _
    rw [MulEquiv.resFunctorEquiv_functor, LocalCoefficientSystem.monodromyEquivalence_inverse,
      MulEquiv.toMonoidHom_eq_coe, hG.monodromyGroupMulEquiv_toMonoidHom]
  eqv.changeFunctor (eqToIso hfun ≪≫ (hG.associatedLocalSystemCompOfRepIso k e).symm)

/-- Forward functor of `associatedLocalSystemEquivalence` is `associatedLocalSystemFunctor`. -/
@[simp, grind =]
theorem associatedLocalSystemEquivalence_functor {x : B} (e : p ⁻¹' {x}) :
    (hG.associatedLocalSystemEquivalence k e).functor = hG.associatedLocalSystemFunctor k := by
  rfl

/-- Quasi-inverse of `associatedLocalSystemEquivalence` is basepoint monodromy restricted along
`(monodromyGroupMulEquiv e).symm`. -/
@[simp, grind =]
theorem associatedLocalSystemEquivalence_inverse {x : B} (e : p ⁻¹' {x}) :
    (hG.associatedLocalSystemEquivalence k e).inverse =
      LocalCoefficientSystem.monodromyFunctor k B x ⋙
        Rep.resFunctor (hG.monodromyGroupMulEquiv e).symm.toMonoidHom := by
  change (LocalCoefficientSystem.monodromyEquivalence.{u, u, u} k B x).functor ⋙
      (MulEquiv.resFunctorEquiv (k := k) (hG.monodromyGroupMulEquiv e)).inverse = _
  rw [LocalCoefficientSystem.monodromyEquivalence_functor, MulEquiv.resFunctorEquiv_inverse]

/-- When `B` is path-connected and `E` is simply connected, `hG.associatedLocalSystemFunctor k`
is an equivalence of categories. -/
instance isEquivalence_associatedLocalSystemFunctor :
    (hG.associatedLocalSystemFunctor k).IsEquivalence := by
  obtain ⟨x⟩ := PathConnectedSpace.nonempty (X := B)
  obtain ⟨e, he⟩ := hG.surjective x
  rw [← hG.associatedLocalSystemEquivalence_functor k (⟨e, he⟩ : p ⁻¹' {x})]
  exact (hG.associatedLocalSystemEquivalence k ⟨e, he⟩).isEquivalence_functor

end SimplyConnectedCover

end PathConnectedBase

end AssociatedLocalSystem

end IsQuotientCoveringMap
