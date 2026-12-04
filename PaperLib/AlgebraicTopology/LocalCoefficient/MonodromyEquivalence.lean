module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.AlgebraicTopology.LocalCoefficient.Representation

import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Topology.PathComponent

/-!
# Categorical Monodromy Equivalence, Path-Independence, and Simply Connected Trivialization

For a ring `R` and a topological space `X`, `TauCeti` models local coefficient systems of left
`R`-modules as functors `LocalCoefficientSystem R X = FundamentalGroupoid X ⥤ ModuleCat R`,
providing constant systems (`constantFunctor`), contravariant pullback (`pullback`), homotopy
transport isomorphisms (`pullbackHomotopyIso`), basepoint monodromy (`monodromyRepresentation`,
`monodromyFunctor`), and on path-connected spaces the object-level reconstruction
`ofRepresentation` and basepoint comparison `ofRepresentationMonodromyIso`.

This module upgrades those constructions to categorical equivalences and characterizes
path-independence and global constancy of local coefficient systems:

- **Representation reconstruction and monodromy equivalence** (`ofRepFunctor`,
  `ofRepCompMonodromyIso`, `monodromyCompOfRepIso`, `monodromyEquivalence`): on a path-connected
  space `(X, x)`, reconstructing a local system from a `π₁(X, x)`-representation defines an
  additive functor `Rep R (FundamentalGroup X x) ⥤ LocalCoefficientSystem R X` quasi-inverse to
  `monodromyFunctor R X x`, yielding an additive equivalence of abelian categories preserving all
  small limits, small colimits, and short exact sequences (`shortExact_monodromyFunctor`,
  `shortExact_ofRepFunctor`), compatibly with constant systems and trivial representations
  (`constantCompMonodromyIso`, `trivialCompOfRepIso`).
- **Homotopy equivalence invariance** (`homotopyEquivEquivalence`): any homotopy equivalence
  `e : X ≃ₕ Y` of arbitrary topological spaces induces an equivalence of categories
  `LocalCoefficientSystem R Y ≌ LocalCoefficientSystem R X` via `pullback e.toFun` and
  `pullback e.invFun`.
- **Path-independence and global constancy** (`IsPathIndependent`, `IsConstant`,
  `isPathIndependent_iff_forall_monodromy_isTrivial`, `isConstant_tfae`): path-independence of
  parallel transport on an arbitrary space is equivalent to triviality of monodromy at every point,
  and both path-independence and global constancy are closed under isomorphism, pullback, and
  pointwise tensor product; on a path-connected space `(X, x)`, global constancy, isomorphism to
  `(constantFunctor X).obj (L.obj (FundamentalGroupoid.mk x))`, path-independence, and triviality
  of monodromy at `x` are all equivalent.
- **Simply connected trivialization and equivalence** (`simplyConnectedTrivializationIso`,
  `simplyConnectedEquivalence`): on a simply connected space `(X, x)`, every local system `L`
  admits a canonical natural trivialization `L ≅ (constantFunctor X).obj (L.obj (.mk x))` via the
  unique fundamental groupoid morphisms, promoting `constantFunctor X` and `fiberFunctor R X x` to
  an equivalence `ModuleCat R ≌ LocalCoefficientSystem R X`.
- **Disconnected sharpness counterexample and nontrivial witnesses** (`twoPointSplitSystem`,
  `isPathIndependent_twoPointSplitSystem`, `not_isConstant_twoPointSplitSystem`,
  `exists_pathConnected_not_isPathIndependent_int`): on the discrete two-point space
  `TopCat.of Bool`, assigning `R` to `true` and `0` to `false` produces a path-independent local
  system that is not globally constant whenever `Nontrivial R`, while over `ℤ` the circle carries a
  path-connected local system that is not path-independent.

## Main declarations

- `ofRepFunctor`, `ofRepCompMonodromyIso`, `monodromyCompOfRepIso`, `monodromyEquivalence`,
  `shortExact_monodromyFunctor`, `shortExact_ofRepFunctor`, `constantCompMonodromyIso`,
  `trivialCompOfRepIso` (in `TauCeti.LocalCoefficientSystem`)
- `homotopyEquivEquivalence`, `isEquivalence_pullback_of_homotopyEquiv`
- `IsPathIndependent`, `IsConstant`, `isPathIndependent_iff_forall_monodromy_isTrivial`,
  `isConstant_tfae`, `isConstant_iff_isPathIndependent`, `isConstant_ofRepresentation_iff`,
  `isConstant_iff_isTrivial_monodromyRepresentation`,
  `isPathIndependent_iff_isTrivial_monodromyRepresentation`
- `simplyConnectedTrivializationIso`, `isConstant_of_simplyConnectedSpace`,
  `isPathIndependent_of_simplyConnectedSpace`, `simplyConnectedEquivalence`
- `twoPointSplitSystem`, `isPathIndependent_twoPointSplitSystem`,
  `not_isConstant_twoPointSplitSystem`, `exists_isPathIndependent_and_not_isConstant_int`,
  `exists_pathConnected_not_isPathIndependent_int`
-/

public section

noncomputable section

open CategoryTheory

universe u v w v₁ v₂ t₁ t₂

namespace TauCeti.LocalCoefficientSystem

/-! ### Representation reconstruction functor and categorical monodromy equivalence -/

section MonodromyAdditive

/-- Evaluation of monodromy at a basepoint is an additive functor on arbitrary spaces. -/
instance instAdditiveMonodromyFunctor (R : Type u) [Ring R] (X : TopCat.{v}) (x : X) :
    (monodromyFunctor.{u, v, w} R X x).Additive where
  map_add {_ _} η θ := by
    ext a
    rfl

/-- Compatibility of `constantFunctor` with `monodromyFunctor`: on an arbitrary space `X` with
point `x`, the monodromy of the constant system with fibre `M` is naturally isomorphic to the
trivial `π₁(X, x)`-representation on `M`. -/
def constantCompMonodromyIso (R : Type u) [Ring R] (X : TopCat.{v}) (x : X) :
    constantFunctor.{u, v, w} (R := R) X ⋙ monodromyFunctor.{u, v, w} R X x ≅
      Rep.trivialFunctor.{w} R (FundamentalGroup X x) :=
  NatIso.ofComponents
    (fun M ↦
      { hom := ConcreteCategory.ofHom
          { toLinearMap := LinearMap.id
            isIntertwining' := fun g ↦ by
              ext a
              rfl }
        inv := ConcreteCategory.ofHom
          { toLinearMap := LinearMap.id
            isIntertwining' := fun g ↦ by
              ext a
              rfl }
        hom_inv_id := by ext a; rfl
        inv_hom_id := by ext a; rfl })
    (fun f ↦ by ext a; rfl)

/-- The underlying `R`-linear map of the forward component of `constantCompMonodromyIso` at `M` is
the identity. -/
@[simp, grind =]
theorem constantCompMonodromyIso_hom_app_hom_toLinearMap (R : Type u) [Ring R] (X : TopCat.{v})
    (x : X) (M : ModuleCat.{w} R) :
    (((constantCompMonodromyIso.{u, v, w} R X x).hom.app M).hom).toLinearMap = LinearMap.id := by
  rfl

/-- The underlying `R`-linear map of the inverse component of `constantCompMonodromyIso` at `M` is
the identity. -/
@[simp, grind =]
theorem constantCompMonodromyIso_inv_app_hom_toLinearMap (R : Type u) [Ring R] (X : TopCat.{v})
    (x : X) (M : ModuleCat.{w} R) :
    (((constantCompMonodromyIso.{u, v, w} R X x).inv.app M).hom).toLinearMap = LinearMap.id := by
  rfl

/-- Forward elementwise action of `constantCompMonodromyIso` at `M` is the identity. -/
@[grind =]
theorem constantCompMonodromyIso_hom_app_apply (R : Type u) [Ring R] (X : TopCat.{v}) (x : X)
    (M : ModuleCat.{w} R) (m : M) :
    ((constantCompMonodromyIso.{u, v, w} R X x).hom.app M).hom m = m := by
  rfl

/-- Inverse elementwise action of `constantCompMonodromyIso` at `M` is the identity. -/
@[grind =]
theorem constantCompMonodromyIso_inv_app_apply (R : Type u) [Ring R] (X : TopCat.{v}) (x : X)
    (M : ModuleCat.{w} R) (m : M) :
    ((constantCompMonodromyIso.{u, v, w} R X x).inv.app M).hom m = m := by
  rfl

end MonodromyAdditive

section OfRepresentationMonodromyIso

variable {R : Type u} [Ring R] {X : TopCat.{v}} [PathConnectedSpace X]

/-- At the basepoint `x`, the forward map of `ofRepresentationMonodromyIso x L` acts as the
identity on elements. -/
@[simp]
theorem ofRepresentationMonodromyIso_hom_app_mk_apply (x : X)
    (L : LocalCoefficientSystem.{u, v, w} R X) (v : L.obj (FundamentalGroupoid.mk x)) :
    (ofRepresentationMonodromyIso x L).hom.app (FundamentalGroupoid.mk x) v = v :=
  congrArg (fun f : _ ⟶ L.obj (FundamentalGroupoid.mk x) ↦ f v)
    (congrArg Iso.hom (ofRepresentationMonodromyIso_app_mk x L))

/-- At the basepoint `x`, the inverse map of `ofRepresentationMonodromyIso x L` acts as the
identity on elements. -/
@[simp]
theorem ofRepresentationMonodromyIso_inv_app_mk_apply (x : X)
    (L : LocalCoefficientSystem.{u, v, w} R X) (v : L.obj (FundamentalGroupoid.mk x)) :
    (ofRepresentationMonodromyIso x L).inv.app (FundamentalGroupoid.mk x) v = v :=
  congrArg (fun f : L.obj (FundamentalGroupoid.mk x) ⟶ _ ↦ f v)
    (congrArg Iso.inv (ofRepresentationMonodromyIso_app_mk x L))

end OfRepresentationMonodromyIso

section MonodromyEquivalence

variable (R : Type u) [Ring R] (X : TopCat.{v}) [PathConnectedSpace X] (x : X)

/-- **Representation reconstruction functor**: on a path-connected space `X` with basepoint `x`,
sends each representation `A : Rep R (FundamentalGroup X x)` to `ofRepresentation x A.ρ` and each
intertwining morphism `f : A ⟶ B` to the constant family of linear maps `f.hom.toLinearMap`. -/
@[expose] def ofRepFunctor :
    Rep.{w} R (FundamentalGroup X x) ⥤ LocalCoefficientSystem.{u, v, w} R X where
  obj A := ofRepresentation x A.ρ
  map {A B} f :=
    { app := fun _ ↦ ModuleCat.ofHom f.hom.toLinearMap
      naturality := fun {y z} p ↦
        ModuleCat.hom_ext <| LinearMap.ext fun (v : A.V) ↦ by
          change f.hom ((ofRepresentation x A.ρ).map p v) =
            (ofRepresentation x B.ρ).map p (f.hom v)
          rw [ofRepresentation_map_apply, ofRepresentation_map_apply]
          exact Rep.hom_comm_apply f _ v }
  map_id A := by
    ext y : 2
    exact ModuleCat.hom_ext (LinearMap.ext fun (v : A.V) ↦ rfl)
  map_comp {A _ _} f g := by
    ext y : 2
    exact ModuleCat.hom_ext (LinearMap.ext fun (v : A.V) ↦ rfl)

/-- Object evaluation of `ofRepFunctor R X x` at `A` equals `ofRepresentation x A.ρ`. -/
@[simp, grind =]
theorem ofRepFunctor_obj (A : Rep.{w} R (FundamentalGroup X x)) :
    (ofRepFunctor.{u, v, w} R X x).obj A = ofRepresentation x A.ρ :=
  (rfl)

/-- Each component of `(ofRepFunctor R X x).map f` is `ModuleCat.ofHom f.hom.toLinearMap`. -/
@[simp, grind =]
theorem ofRepFunctor_map_app {A B : Rep.{w} R (FundamentalGroup X x)} (f : A ⟶ B)
    (y : FundamentalGroupoid X) :
    ((ofRepFunctor.{u, v, w} R X x).map f).app y = ModuleCat.ofHom f.hom.toLinearMap :=
  (rfl)

/-- The representation reconstruction functor `ofRepFunctor R X x` is additive. -/
instance instAdditiveOfRepFunctor : (ofRepFunctor.{u, v, w} R X x).Additive where
  map_add {A _} f g := by
    ext y : 2
    exact ModuleCat.hom_ext (LinearMap.ext fun (v : A.V) ↦ rfl)

/-- Counit natural isomorphism `ofRepFunctor R X x ⋙ monodromyFunctor R X x ≅ 𝟭 _` for the
monodromy equivalence on a path-connected space `(X, x)`. At each representation `A`, both
directions act by `LinearMap.id` on `A.V`. -/
def ofRepCompMonodromyIso :
    ofRepFunctor.{u, v, w} R X x ⋙ monodromyFunctor.{u, v, w} R X x ≅
      𝟭 (Rep.{w} R (FundamentalGroup X x)) :=
  NatIso.ofComponents
    (fun A ↦
      { hom := ConcreteCategory.ofHom
          { toLinearMap := (LinearMap.id : A.V →ₗ[R] A.V)
            isIntertwining' := fun g ↦ LinearMap.ext fun (v : A.V) ↦
              congrArg (fun ρ : Representation R (FundamentalGroup X x) A.V ↦ ρ g v)
                (monodromyRepresentation_ofRepresentation x A.ρ) }
        inv := ConcreteCategory.ofHom
          { toLinearMap := (LinearMap.id : A.V →ₗ[R] A.V)
            isIntertwining' := fun g ↦ LinearMap.ext fun (v : A.V) ↦
              (congrArg (fun ρ : Representation R (FundamentalGroup X x) A.V ↦ ρ g v)
                (monodromyRepresentation_ofRepresentation x A.ρ)).symm }
        hom_inv_id := by ext v; rfl
        inv_hom_id := by ext v; rfl })
    (fun f ↦ by ext v; rfl)

/-- The underlying `R`-linear map of the forward component of `ofRepCompMonodromyIso` at `A` is the
identity. -/
@[simp, grind =]
theorem ofRepCompMonodromyIso_hom_app_hom_toLinearMap (A : Rep.{w} R (FundamentalGroup X x)) :
    (((ofRepCompMonodromyIso.{u, v, w} R X x).hom.app A).hom).toLinearMap = LinearMap.id := by
  rfl

/-- The underlying `R`-linear map of the inverse component of `ofRepCompMonodromyIso` at `A` is the
identity. -/
@[simp, grind =]
theorem ofRepCompMonodromyIso_inv_app_hom_toLinearMap (A : Rep.{w} R (FundamentalGroup X x)) :
    (((ofRepCompMonodromyIso.{u, v, w} R X x).inv.app A).hom).toLinearMap = LinearMap.id := by
  rfl

/-- Forward elementwise action of `ofRepCompMonodromyIso` at `A` is the identity. -/
@[grind =]
theorem ofRepCompMonodromyIso_hom_app_apply (A : Rep.{w} R (FundamentalGroup X x)) (a : A.V) :
    ((ofRepCompMonodromyIso.{u, v, w} R X x).hom.app A).hom a = a := by
  rfl

/-- Inverse elementwise action of `ofRepCompMonodromyIso` at `A` is the identity. -/
@[grind =]
theorem ofRepCompMonodromyIso_inv_app_apply (A : Rep.{w} R (FundamentalGroup X x)) (a : A.V) :
    ((ofRepCompMonodromyIso.{u, v, w} R X x).inv.app A).hom a = a := by
  rfl

/-- Unit natural isomorphism `𝟭 _ ≅ monodromyFunctor R X x ⋙ ofRepFunctor R X x` for the
monodromy equivalence on a path-connected space `(X, x)`, with component at `L` given by
`(ofRepresentationMonodromyIso x L).symm`. -/
def monodromyCompOfRepIso :
    𝟭 (LocalCoefficientSystem.{u, v, w} R X) ≅
      monodromyFunctor.{u, v, w} R X x ⋙ ofRepFunctor.{u, v, w} R X x :=
  NatIso.ofComponents
    (fun L ↦ (ofRepresentationMonodromyIso x L).symm)
    (fun {L K} η ↦
      Groupoid.natTrans_ext (FundamentalGroupoid.nonempty_hom (FundamentalGroupoid.mk x)) <|
        ModuleCat.hom_ext <| LinearMap.ext fun v ↦ by
          change (ofRepresentationMonodromyIso x K).inv.app (FundamentalGroupoid.mk x)
              (η.app (FundamentalGroupoid.mk x) v) =
            η.app (FundamentalGroupoid.mk x)
              ((ofRepresentationMonodromyIso x L).inv.app (FundamentalGroupoid.mk x) v)
          rw [ofRepresentationMonodromyIso_inv_app_mk_apply,
            ofRepresentationMonodromyIso_inv_app_mk_apply])

/-- Component of `monodromyCompOfRepIso` at a local system `L`. -/
theorem monodromyCompOfRepIso_app (L : LocalCoefficientSystem.{u, v, w} R X) :
    (monodromyCompOfRepIso R X x).app L = (ofRepresentationMonodromyIso x L).symm := by
  rfl

/-- Forward component of `monodromyCompOfRepIso R X x` at `L` is
`(ofRepresentationMonodromyIso x L).inv`. -/
@[simp, grind =]
theorem monodromyCompOfRepIso_hom_app (L : LocalCoefficientSystem.{u, v, w} R X) :
    (monodromyCompOfRepIso R X x).hom.app L = (ofRepresentationMonodromyIso x L).inv := by
  rfl

/-- Inverse component of `monodromyCompOfRepIso R X x` at `L` is
`(ofRepresentationMonodromyIso x L).hom`. -/
@[simp, grind =]
theorem monodromyCompOfRepIso_inv_app (L : LocalCoefficientSystem.{u, v, w} R X) :
    (monodromyCompOfRepIso R X x).inv.app L = (ofRepresentationMonodromyIso x L).hom := by
  rfl

/-- **Categorical monodromy equivalence**: on a path-connected space `X` with basepoint `x`,
`monodromyFunctor R X x` and `ofRepFunctor R X x` form an equivalence of categories between
`LocalCoefficientSystem R X` and `Rep R (FundamentalGroup X x)`. -/
def monodromyEquivalence :
    LocalCoefficientSystem.{u, v, w} R X ≌ Rep.{w} R (FundamentalGroup X x) where
  functor := monodromyFunctor R X x
  inverse := ofRepFunctor R X x
  unitIso := monodromyCompOfRepIso R X x
  counitIso := ofRepCompMonodromyIso R X x
  functor_unitIso_comp L := by
    ext a
    change (ofRepresentationMonodromyIso x L).inv.app (FundamentalGroupoid.mk x) a = a
    exact ofRepresentationMonodromyIso_inv_app_mk_apply x L a

/-- The forward functor of `monodromyEquivalence R X x` is `monodromyFunctor R X x`. -/
@[simp, grind =]
theorem monodromyEquivalence_functor :
    (monodromyEquivalence.{u, v, w} R X x).functor = monodromyFunctor.{u, v, w} R X x := by
  rfl

/-- The quasi-inverse functor of `monodromyEquivalence R X x` is `ofRepFunctor R X x`. -/
@[simp, grind =]
theorem monodromyEquivalence_inverse :
    (monodromyEquivalence.{u, v, w} R X x).inverse = ofRepFunctor.{u, v, w} R X x := by
  rfl

/-- On a path-connected space, `monodromyFunctor R X x` is an equivalence of categories. -/
instance instIsEquivalenceMonodromyFunctor :
    (monodromyFunctor.{u, v, w} R X x).IsEquivalence :=
  (monodromyEquivalence R X x).isEquivalence_functor

/-- On a path-connected space, `ofRepFunctor R X x` is an equivalence of categories. -/
instance instIsEquivalenceOfRepFunctor :
    (ofRepFunctor.{u, v, w} R X x).IsEquivalence :=
  (monodromyEquivalence R X x).isEquivalence_inverse

/-- On a path-connected space, `monodromyFunctor R X x` preserves limits of arbitrary size. -/
theorem preservesLimitsOfSize_monodromyFunctor :
    Limits.PreservesLimitsOfSize.{t₁, t₂} (monodromyFunctor.{u, v, w} R X x) :=
  inferInstance

/-- On a path-connected space, `monodromyFunctor R X x` preserves colimits of arbitrary size. -/
theorem preservesColimitsOfSize_monodromyFunctor :
    Limits.PreservesColimitsOfSize.{t₁, t₂} (monodromyFunctor.{u, v, w} R X x) :=
  inferInstance

/-- On a path-connected space, `ofRepFunctor R X x` preserves limits of arbitrary size. -/
theorem preservesLimitsOfSize_ofRepFunctor :
    Limits.PreservesLimitsOfSize.{t₁, t₂} (ofRepFunctor.{u, v, w} R X x) :=
  inferInstance

/-- On a path-connected space, `ofRepFunctor R X x` preserves colimits of arbitrary size. -/
theorem preservesColimitsOfSize_ofRepFunctor :
    Limits.PreservesColimitsOfSize.{t₁, t₂} (ofRepFunctor.{u, v, w} R X x) :=
  inferInstance

/-- Compatibility of `Rep.trivialFunctor` with `ofRepFunctor`: reconstructing a local system from
the trivial `π₁(X, x)`-representation on `M` is naturally isomorphic to the constant local system
`(constantFunctor X).obj M`. -/
def trivialCompOfRepIso :
    Rep.trivialFunctor.{w} R (FundamentalGroup X x) ⋙ ofRepFunctor.{u, v, w} R X x ≅
      constantFunctor.{u, v, w} (R := R) X :=
  NatIso.ofComponents
    (fun M ↦ NatIso.ofComponents
      (fun _ ↦
        { hom := ModuleCat.ofHom (LinearMap.id : M →ₗ[R] M)
          inv := ModuleCat.ofHom (LinearMap.id : M →ₗ[R] M)
          hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun m ↦ rfl)
          inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun m ↦ rfl) })
      (fun {y z} p ↦ ModuleCat.hom_ext <| LinearMap.ext fun (m : M) ↦ by
        change (ofRepresentation x (Representation.trivial R (FundamentalGroup X x) M)).map p m =
          (((constantFunctor (R := R) X).obj M).map p) m
        rw [ofRepresentation_map_apply, constantFunctor_obj_map]
        rfl))
    (fun {M _} f ↦ by
      ext y : 2
      exact ModuleCat.hom_ext (LinearMap.ext fun (m : M) ↦ rfl))

/-- At `M` and `y`, the forward component of `trivialCompOfRepIso R X x` is the identity on `M`. -/
@[simp, grind =]
theorem trivialCompOfRepIso_hom_app_app (M : ModuleCat.{w} R) (y : FundamentalGroupoid X) :
    ((trivialCompOfRepIso.{u, v, w} R X x).hom.app M).app y =
      ModuleCat.ofHom (LinearMap.id : M →ₗ[R] M) := by
  rfl

/-- At `M` and `y`, the inverse component of `trivialCompOfRepIso R X x` is the identity on `M`. -/
@[simp, grind =]
theorem trivialCompOfRepIso_inv_app_app (M : ModuleCat.{w} R) (y : FundamentalGroupoid X) :
    ((trivialCompOfRepIso.{u, v, w} R X x).inv.app M).app y =
      ModuleCat.ofHom (LinearMap.id : M →ₗ[R] M) := by
  rfl

end MonodromyEquivalence

section ShortExact

variable {R : Type u} [Ring R] {X : TopCat.{v}} [PathConnectedSpace X] (x : X)

/-- On a path-connected space, `monodromyFunctor R X x` preserves short exact sequences of local
coefficient systems. -/
theorem shortExact_monodromyFunctor
    {S : ShortComplex (LocalCoefficientSystem.{u, v, w} R X)} (hS : S.ShortExact) :
    (S.map (monodromyFunctor R X x)).ShortExact :=
  hS.map_of_exact (monodromyFunctor R X x)

/-- On a path-connected space, `ofRepFunctor R X x` preserves short exact sequences of
`π₁(X, x)`-representations. -/
theorem shortExact_ofRepFunctor
    {S : ShortComplex (Rep.{w} R (FundamentalGroup X x))} (hS : S.ShortExact) :
    (S.map (ofRepFunctor R X x)).ShortExact :=
  hS.map_of_exact (ofRepFunctor R X x)

/-- On a path-connected space, `monodromyFunctor R X x` preserves and reflects short exactness. -/
@[simp]
theorem shortExact_map_monodromyFunctor_iff
    (S : ShortComplex (LocalCoefficientSystem.{u, v, w} R X)) :
    (S.map (monodromyFunctor R X x)).ShortExact ↔ S.ShortExact :=
  ⟨fun hS ↦ ShortComplex.shortExact_of_iso
      (S.mapNatIso (monodromyCompOfRepIso R X x).symm) (shortExact_ofRepFunctor x hS),
    shortExact_monodromyFunctor x⟩

/-- On a path-connected space, `ofRepFunctor R X x` preserves and reflects short exactness. -/
@[simp]
theorem shortExact_map_ofRepFunctor_iff
    (S : ShortComplex (Rep.{w} R (FundamentalGroup X x))) :
    (S.map (ofRepFunctor R X x)).ShortExact ↔ S.ShortExact :=
  ⟨fun hS ↦ ShortComplex.shortExact_of_iso
      (S.mapNatIso (ofRepCompMonodromyIso R X x)) (shortExact_monodromyFunctor x hS),
    shortExact_ofRepFunctor x⟩

end ShortExact

/-! ### Equivalence of local coefficient systems along homotopy equivalences of spaces -/

section HomotopyEquiv

/-- **Homotopy equivalence invariance of local coefficient systems**: a homotopy equivalence
`e : X ≃ₕ Y` of topological spaces induces an equivalence of categories
`LocalCoefficientSystem R Y ≌ LocalCoefficientSystem R X` with functor `pullback e.toFun` and
inverse `pullback e.invFun`. -/
def homotopyEquivEquivalence (R : Type u) [Ring R] {X : TopCat.{v₁}} {Y : TopCat.{v₂}}
    (e : ContinuousMap.HomotopyEquiv X Y) :
    LocalCoefficientSystem.{u, v₂, w} R Y ≌ LocalCoefficientSystem.{u, v₁, w} R X :=
  CategoryTheory.Equivalence.mk
    (pullback (R := R) (X := X) (Y := Y) e.toFun)
    (pullback (R := R) (X := Y) (Y := X) e.invFun)
    ((pullbackIdIso (R := R) Y).symm ≪≫
      (pullbackHomotopyIso (R := R) (X := Y) (Y := Y) e.right_inv.some).symm ≪≫
      pullbackCompIso (R := R) (X := Y) (Y := X) (Z := Y) e.invFun e.toFun)
    ((pullbackCompIso (R := R) (X := X) (Y := Y) (Z := X) e.toFun e.invFun).symm ≪≫
      pullbackHomotopyIso (R := R) (X := X) (Y := X) e.left_inv.some ≪≫
      pullbackIdIso (R := R) X)

/-- The forward functor of `homotopyEquivEquivalence R e` is `pullback e.toFun`. -/
@[simp, grind =]
theorem homotopyEquivEquivalence_functor (R : Type u) [Ring R] {X : TopCat.{v₁}} {Y : TopCat.{v₂}}
    (e : ContinuousMap.HomotopyEquiv X Y) :
    (homotopyEquivEquivalence.{u, w} R e).functor =
      pullback (R := R) (X := X) (Y := Y) e.toFun := by
  rfl

/-- The quasi-inverse functor of `homotopyEquivEquivalence R e` is `pullback e.invFun`. -/
@[simp, grind =]
theorem homotopyEquivEquivalence_inverse (R : Type u) [Ring R] {X : TopCat.{v₁}} {Y : TopCat.{v₂}}
    (e : ContinuousMap.HomotopyEquiv X Y) :
    (homotopyEquivEquivalence.{u, w} R e).inverse =
      pullback (R := R) (X := Y) (Y := X) e.invFun := by
  rfl

/-- Pullback along a homotopy equivalence is an equivalence of categories. -/
theorem isEquivalence_pullback_of_homotopyEquiv (R : Type u) [Ring R] {X : TopCat.{v₁}}
    {Y : TopCat.{v₂}} (e : ContinuousMap.HomotopyEquiv X Y) :
    (pullback.{u, w} (R := R) (X := X) (Y := Y) e.toFun).IsEquivalence :=
  (homotopyEquivEquivalence R e).isEquivalence_functor

end HomotopyEquiv

/-! ### Path-independence and global constancy on arbitrary spaces -/

section PathIndependentAndConstant

variable {R : Type u} [Ring R] {X : TopCat.{v}}

/-- A local coefficient system `L` on `X` is **path-independent** if parallel transport between any
two points `x, y : X` depends only on the endpoints and not on the path homotopy class `p : x ⟶ y`.
-/
def IsPathIndependent (L : LocalCoefficientSystem.{u, v, w} R X) : Prop :=
  ∀ ⦃x y : X⦄ (p q : Path.Homotopic.Quotient x y), transport L p = transport L q

/-- Defining equivalence for `IsPathIndependent`: parallel transport depends only on endpoints. -/
@[grind =]
theorem isPathIndependent_iff (L : LocalCoefficientSystem.{u, v, w} R X) :
    IsPathIndependent L ↔
      ∀ ⦃x y : X⦄ (p q : Path.Homotopic.Quotient x y), transport L p = transport L q := by
  rfl

/-- Reformulation of `IsPathIndependent` directly in terms of functorial action on morphisms of
`FundamentalGroupoid X`. -/
theorem isPathIndependent_iff_map_eq (L : LocalCoefficientSystem.{u, v, w} R X) :
    IsPathIndependent L ↔ ∀ ⦃x y : FundamentalGroupoid X⦄ (p q : x ⟶ y), L.map p = L.map q := by
  rw [isPathIndependent_iff]
  constructor
  · intro h x y p q
    ext a
    simpa only [transport_apply] using LinearEquiv.congr_fun (h p q) a
  · intro h x y p q
    ext a
    simpa only [transport_apply] using
      ModuleCat.hom_ext_iff.mp (h (x := .mk x) (y := .mk y) p q) |> fun hm ↦
        DFunLike.congr_fun hm a

/-- A local coefficient system `L` on `X` is **globally constant** if it is isomorphic in
`LocalCoefficientSystem R X` to `(constantFunctor X).obj M` for some `R`-module `M`. -/
def IsConstant (L : LocalCoefficientSystem.{u, v, w} R X) : Prop :=
  ∃ M : ModuleCat.{w} R, Nonempty (L ≅ (constantFunctor (R := R) X).obj M)

/-- Defining equivalence for `IsConstant`: existence of an isomorphism to a constant system. -/
@[grind =]
theorem isConstant_iff (L : LocalCoefficientSystem.{u, v, w} R X) :
    IsConstant L ↔ ∃ M : ModuleCat.{w} R, Nonempty (L ≅ (constantFunctor (R := R) X).obj M) := by
  rfl

/-- **Pointwise monodromy characterization of path-independence**: on an arbitrary space `X`, a
local coefficient system `L` is path-independent if and only if its monodromy representation at
every point `x : X` is trivial. -/
theorem isPathIndependent_iff_forall_monodromy_isTrivial
    (L : LocalCoefficientSystem.{u, v, w} R X) :
    IsPathIndependent L ↔ ∀ x : X, (monodromyRepresentation L x).IsTrivial := by
  rw [isPathIndependent_iff_map_eq]
  constructor
  · intro h x
    refine ⟨fun g ↦ ?_⟩
    ext a
    rw [monodromyRepresentation_apply, LinearMap.id_apply, h g.asHom (𝟙 (FundamentalGroupoid.mk x)),
      L.map_id_apply]
  · rintro h ⟨x⟩ ⟨y⟩ p q
    have hloop : L.map (p ≫ inv q) = 𝟙 (L.obj (FundamentalGroupoid.mk x)) := by
      ext a
      exact DFunLike.congr_fun ((h x).out (FundamentalGroup.fromArrow (x := x) (p ≫ inv q))) a
    rw [← Category.comp_id (L.map p), ← L.map_id (FundamentalGroupoid.mk y),
      ← IsIso.inv_hom_id q, L.map_comp (inv q) q, ← Category.assoc,
      ← L.map_comp p (inv q), hloop, Category.id_comp]

/-- Every constant local system `(constantFunctor X).obj M` is globally constant. -/
theorem isConstant_constantFunctor (X : TopCat.{v}) (M : ModuleCat.{w} R) :
    IsConstant ((constantFunctor (R := R) X).obj M) :=
  ⟨M, ⟨Iso.refl _⟩⟩

/-- Every constant local system `(constantFunctor X).obj M` is path-independent. -/
theorem isPathIndependent_constantFunctor (X : TopCat.{v}) (M : ModuleCat.{w} R) :
    IsPathIndependent ((constantFunctor (R := R) X).obj M) := by
  rw [isPathIndependent_iff_map_eq]
  intro x y p q
  rw [constantFunctor_obj_map, constantFunctor_obj_map]

/-- Path-independence transfers along isomorphisms of local coefficient systems. -/
theorem IsPathIndependent.of_iso {L K : LocalCoefficientSystem.{u, v, w} R X} (e : L ≅ K)
    (h : IsPathIndependent L) : IsPathIndependent K := by
  rw [isPathIndependent_iff_map_eq] at h ⊢
  intro x y p q
  rw [← cancel_epi (e.hom.app x), ← e.hom.naturality p, ← e.hom.naturality q, h p q]

/-- Isomorphic local coefficient systems have equivalent path-independence. -/
theorem isPathIndependent_congr {L K : LocalCoefficientSystem.{u, v, w} R X} (e : L ≅ K) :
    IsPathIndependent L ↔ IsPathIndependent K :=
  ⟨IsPathIndependent.of_iso e, IsPathIndependent.of_iso e.symm⟩

/-- Global constancy transfers along isomorphisms of local coefficient systems. -/
theorem IsConstant.of_iso {L K : LocalCoefficientSystem.{u, v, w} R X} (e : L ≅ K)
    (h : IsConstant L) : IsConstant K := by
  rcases h with ⟨M, ⟨i⟩⟩
  exact ⟨M, ⟨e.symm ≪≫ i⟩⟩

/-- Isomorphic local coefficient systems have equivalent global constancy. -/
theorem isConstant_congr {L K : LocalCoefficientSystem.{u, v, w} R X} (e : L ≅ K) :
    IsConstant L ↔ IsConstant K :=
  ⟨IsConstant.of_iso e, IsConstant.of_iso e.symm⟩

/-- Every globally constant local coefficient system on an arbitrary space is path-independent. -/
theorem IsConstant.isPathIndependent {L : LocalCoefficientSystem.{u, v, w} R X}
    (h : IsConstant L) : IsPathIndependent L := by
  rcases h with ⟨M, ⟨e⟩⟩
  exact (isPathIndependent_constantFunctor X M).of_iso e.symm

/-- Path-independence is preserved under pullback along any continuous map. -/
theorem IsPathIndependent.pullback {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    {L : LocalCoefficientSystem.{u, v₂, w} R Y} (h : IsPathIndependent L) :
    IsPathIndependent ((pullback (R := R) f).obj L) := by
  intro x y p q
  rw [pullback_transport, pullback_transport]
  exact h (p.map f) (q.map f)

/-- Global constancy is preserved under pullback along any continuous map. -/
theorem IsConstant.pullback {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    {L : LocalCoefficientSystem.{u, v₂, w} R Y} (h : IsConstant L) :
    IsConstant ((pullback (R := R) f).obj L) := by
  rcases h with ⟨M, ⟨e⟩⟩
  exact ⟨M, ⟨(LocalCoefficientSystem.pullback (R := R) f).mapIso e ≪≫ pullbackConstantIso f M⟩⟩

end PathIndependentAndConstant

section TensorClosure

open MonoidalCategory

variable {S : Type w} [CommRing S] {X : TopCat.{v}}

/-- The pointwise tensor product of two constant local systems is naturally isomorphic to the
constant local system of the tensor product module. -/
def constantFunctorTensorIso (X : TopCat.{v}) (M N : ModuleCat.{w} S) :
    (constantFunctor (R := S) X).obj M ⊗ (constantFunctor (R := S) X).obj N ≅
      (constantFunctor (R := S) X).obj (M ⊗ N) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl (M ⊗ N)) (fun {_ _} p ↦ by
    change (((constantFunctor (R := S) X).obj M).map p ⊗ₘ
        ((constantFunctor (R := S) X).obj N).map p) ≫ 𝟙 (M ⊗ N) =
      𝟙 (M ⊗ N) ≫ ((constantFunctor (R := S) X).obj (M ⊗ N)).map p
    simp)

/-- At `x`, the forward component of `constantFunctorTensorIso X M N` is the identity on
`M ⊗ N`. -/
@[simp, grind =]
theorem constantFunctorTensorIso_hom_app (X : TopCat.{v}) (M N : ModuleCat.{w} S)
    (x : FundamentalGroupoid X) :
    (constantFunctorTensorIso X M N).hom.app x = 𝟙 (M ⊗ N) := by
  rfl

/-- At `x`, the inverse component of `constantFunctorTensorIso X M N` is the identity on
`M ⊗ N`. -/
@[simp, grind =]
theorem constantFunctorTensorIso_inv_app (X : TopCat.{v}) (M N : ModuleCat.{w} S)
    (x : FundamentalGroupoid X) :
    (constantFunctorTensorIso X M N).inv.app x = 𝟙 (M ⊗ N) := by
  rfl

/-- Path-independence is closed under pointwise tensor product over a commutative ring. -/
theorem IsPathIndependent.tensor {L K : LocalCoefficientSystem.{w, v, w} S X}
    (hL : IsPathIndependent L) (hK : IsPathIndependent K) :
    IsPathIndependent (L ⊗ K) := by
  rw [isPathIndependent_iff_map_eq] at hL hK ⊢
  intro x y p q
  change L.map p ⊗ₘ K.map p = L.map q ⊗ₘ K.map q
  rw [hL p q, hK p q]

/-- Global constancy is closed under pointwise tensor product over a commutative ring. -/
theorem IsConstant.tensor {L K : LocalCoefficientSystem.{w, v, w} S X}
    (hL : IsConstant L) (hK : IsConstant K) :
    IsConstant (L ⊗ K) := by
  rcases hL with ⟨M, ⟨eL⟩⟩
  rcases hK with ⟨N, ⟨eK⟩⟩
  exact ⟨M ⊗ N, ⟨tensorIso eL eK ≪≫ constantFunctorTensorIso X M N⟩⟩

end TensorClosure

/-! ### Four-way constancy equivalence on path-connected spaces -/

section PathConnectedConstancy

variable {R : Type u} [Ring R] {X : TopCat.{v}} [PathConnectedSpace X]

/-- **Four-way constancy equivalence on path-connected spaces**: for a local system `L` on a
path-connected space `X` with basepoint `x`, the following are equivalent:
1. `L` is globally constant (`IsConstant L`);
2. `L` is isomorphic to `(constantFunctor X).obj (L.obj (FundamentalGroupoid.mk x))`;
3. `L` is path-independent (`IsPathIndependent L`);
4. the monodromy representation `monodromyRepresentation L x` is trivial. -/
theorem isConstant_tfae (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) :
    List.TFAE
      [IsConstant L,
        Nonempty (L ≅ (constantFunctor (R := R) X).obj (L.obj (FundamentalGroupoid.mk x))),
        IsPathIndependent L,
        (monodromyRepresentation L x).IsTrivial] := by
  tfae_have 2 → 1
  | ⟨e⟩ => ⟨L.obj (FundamentalGroupoid.mk x), ⟨e⟩⟩
  tfae_have 1 → 3 := IsConstant.isPathIndependent
  tfae_have 3 → 4 := fun h ↦ (isPathIndependent_iff_forall_monodromy_isTrivial L).mp h x
  tfae_have 4 → 2 := fun h ↦ by
    let eRep : (monodromyFunctor R X x).obj L ≅
        (Rep.trivialFunctor R (FundamentalGroup X x)).obj (L.obj (FundamentalGroupoid.mk x)) :=
      { hom := ConcreteCategory.ofHom
          { toLinearMap := (LinearMap.id :
              L.obj (FundamentalGroupoid.mk x) →ₗ[R] L.obj (FundamentalGroupoid.mk x))
            isIntertwining' := fun g ↦ LinearMap.ext fun v ↦
              DFunLike.congr_fun (h.out g) v }
        inv := ConcreteCategory.ofHom
          { toLinearMap := (LinearMap.id :
              L.obj (FundamentalGroupoid.mk x) →ₗ[R] L.obj (FundamentalGroupoid.mk x))
            isIntertwining' := fun g ↦ LinearMap.ext fun v ↦
              (DFunLike.congr_fun (h.out g) v).symm }
        hom_inv_id := by ext v; rfl
        inv_hom_id := by ext v; rfl }
    exact ⟨(monodromyCompOfRepIso R X x).app L ≪≫ (ofRepFunctor R X x).mapIso eRep ≪≫
      (trivialCompOfRepIso R X x).app (L.obj (FundamentalGroupoid.mk x))⟩
  tfae_finish

/-- On a path-connected space, global constancy is equivalent to path-independence. -/
theorem isConstant_iff_isPathIndependent (L : LocalCoefficientSystem.{u, v, w} R X) :
    IsConstant L ↔ IsPathIndependent L := by
  obtain ⟨x⟩ := PathConnectedSpace.nonempty (X := X)
  exact (isConstant_tfae L x).out 1 3

/-- On a path-connected space, global constancy is equivalent to triviality of monodromy at `x`. -/
theorem isConstant_iff_isTrivial_monodromyRepresentation
    (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) :
    IsConstant L ↔ (monodromyRepresentation L x).IsTrivial :=
  (isConstant_tfae L x).out 1 4

/-- On a path-connected space, path-independence is equivalent to triviality of monodromy at a
single basepoint `x`. -/
theorem isPathIndependent_iff_isTrivial_monodromyRepresentation
    (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) :
    IsPathIndependent L ↔ (monodromyRepresentation L x).IsTrivial :=
  (isConstant_tfae L x).out 3 4

/-- The local system reconstructed from a `π₁(X, x)`-representation `ρ` is globally constant if
and only if `ρ` is trivial. -/
theorem isConstant_ofRepresentation_iff {V : Type w} [AddCommGroup V] [Module R V] (x : X)
    (ρ : Representation R (FundamentalGroup X x) V) :
    IsConstant (ofRepresentation x ρ) ↔ ρ.IsTrivial := by
  rw [isConstant_iff_isTrivial_monodromyRepresentation _ x,
    monodromyRepresentation_ofRepresentation]
  exact Iff.rfl

/-- The local system reconstructed from a `π₁(X, x)`-representation `ρ` is path-independent if
and only if `ρ` is trivial. -/
theorem isPathIndependent_ofRepresentation_iff {V : Type w} [AddCommGroup V] [Module R V] (x : X)
    (ρ : Representation R (FundamentalGroup X x) V) :
    IsPathIndependent (ofRepresentation x ρ) ↔ ρ.IsTrivial := by
  rw [isPathIndependent_iff_isTrivial_monodromyRepresentation _ x,
    monodromyRepresentation_ofRepresentation]
  exact Iff.rfl

end PathConnectedConstancy

/-! ### Canonical trivialization and equivalence on simply connected spaces -/

section SimplyConnectedTrivialization

variable {R : Type u} [Ring R] {X : TopCat.{v}} [SimplyConnectedSpace X]

/-- **Canonical trivialization on a simply connected space**: for any local coefficient system `L`
on a simply connected space `X` and basepoint `x : X`, parallel transport along the unique morphism
`default : y ⟶ FundamentalGroupoid.mk x` defines a natural isomorphism
`L ≅ (constantFunctor X).obj (L.obj (FundamentalGroupoid.mk x))`. -/
def simplyConnectedTrivializationIso (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) :
    L ≅ (constantFunctor (R := R) X).obj (L.obj (FundamentalGroupoid.mk x)) where
  hom :=
    { app := fun y ↦ L.map (default : y ⟶ FundamentalGroupoid.mk x)
      naturality := fun {y z} p ↦ by
        rw [constantFunctor_obj_map]
        change L.map p ≫ L.map (default : z ⟶ FundamentalGroupoid.mk x) =
          L.map (default : y ⟶ FundamentalGroupoid.mk x) ≫ 𝟙 _
        rw [Category.comp_id, ← L.map_comp]
        exact congrArg L.map (Subsingleton.elim _ _) }
  inv :=
    { app := fun y ↦ L.map (default : FundamentalGroupoid.mk x ⟶ y)
      naturality := fun {y z} p ↦ by
        rw [constantFunctor_obj_map]
        change 𝟙 _ ≫ L.map (default : FundamentalGroupoid.mk x ⟶ z) =
          L.map (default : FundamentalGroupoid.mk x ⟶ y) ≫ L.map p
        rw [Category.id_comp, ← L.map_comp]
        exact congrArg L.map (Subsingleton.elim _ _) }
  hom_inv_id := by
    ext y a
    simp
  inv_hom_id := by
    ext y a
    simp

/-- At `y`, the forward component of `simplyConnectedTrivializationIso L x` is transport along the
unique morphism `y ⟶ FundamentalGroupoid.mk x`. -/
@[simp, grind =]
theorem simplyConnectedTrivializationIso_hom_app
    (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) (y : FundamentalGroupoid X) :
    (simplyConnectedTrivializationIso L x).hom.app y =
      L.map (default : y ⟶ FundamentalGroupoid.mk x) := by
  rfl

/-- At `y`, the inverse component of `simplyConnectedTrivializationIso L x` is transport along the
unique morphism `FundamentalGroupoid.mk x ⟶ y`. -/
@[simp, grind =]
theorem simplyConnectedTrivializationIso_inv_app
    (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) (y : FundamentalGroupoid X) :
    (simplyConnectedTrivializationIso L x).inv.app y =
      L.map (default : FundamentalGroupoid.mk x ⟶ y) := by
  rfl

/-- At the basepoint `x`, `simplyConnectedTrivializationIso L x` is the identity isomorphism. -/
@[simp]
theorem simplyConnectedTrivializationIso_app_mk
    (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) :
    (simplyConnectedTrivializationIso L x).app (FundamentalGroupoid.mk x) = Iso.refl _ := by
  ext a
  simp

/-- Naturality of `(simplyConnectedTrivializationIso L x).hom` in the local system `L`. -/
theorem simplyConnectedTrivializationIso_hom_naturality
    {L K : LocalCoefficientSystem.{u, v, w} R X} (η : L ⟶ K) (x : X) :
    (simplyConnectedTrivializationIso L x).hom ≫
        (constantFunctor (R := R) X).map (η.app (FundamentalGroupoid.mk x)) =
      η ≫ (simplyConnectedTrivializationIso K x).hom := by
  ext y a
  simp

/-- Naturality of `(simplyConnectedTrivializationIso L x).inv` in the local system `L`. -/
theorem simplyConnectedTrivializationIso_inv_naturality
    {L K : LocalCoefficientSystem.{u, v, w} R X} (η : L ⟶ K) (x : X) :
    (constantFunctor (R := R) X).map (η.app (FundamentalGroupoid.mk x)) ≫
        (simplyConnectedTrivializationIso K x).inv =
      (simplyConnectedTrivializationIso L x).inv ≫ η := by
  ext y a
  simp

/-- Every local coefficient system on a simply connected space is globally constant. -/
theorem isConstant_of_simplyConnectedSpace (L : LocalCoefficientSystem.{u, v, w} R X) :
    IsConstant L := by
  obtain ⟨x⟩ := PathConnectedSpace.nonempty (X := X)
  exact ⟨L.obj (FundamentalGroupoid.mk x), ⟨simplyConnectedTrivializationIso L x⟩⟩

/-- Every local coefficient system on a simply connected space is path-independent. -/
theorem isPathIndependent_of_simplyConnectedSpace (L : LocalCoefficientSystem.{u, v, w} R X) :
    IsPathIndependent L :=
  (isConstant_of_simplyConnectedSpace L).isPathIndependent

end SimplyConnectedTrivialization

section SimplyConnectedEquivalence

variable (R : Type u) [Ring R] (X : TopCat.{v}) [SimplyConnectedSpace X]

/-- **Simply connected equivalence**: on a simply connected space `X` with basepoint `x`,
`constantFunctor X` and `fiberFunctor R X x` form an equivalence of categories between
`ModuleCat R` and `LocalCoefficientSystem R X`. -/
def simplyConnectedEquivalence (x : X) :
    ModuleCat.{w} R ≌ LocalCoefficientSystem.{u, v, w} R X where
  functor := constantFunctor (R := R) X
  inverse := fiberFunctor R X x
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents
    (fun L ↦ (simplyConnectedTrivializationIso L x).symm)
    (fun η ↦ simplyConnectedTrivializationIso_inv_naturality η x)
  functor_unitIso_comp M := by
    ext y : 2
    refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
    change (((simplyConnectedTrivializationIso ((constantFunctor (R := R) X).obj M) x).inv).app y)
        m = m
    rw [simplyConnectedTrivializationIso_inv_app, constantFunctor_obj_map]
    rfl

/-- The forward functor of `simplyConnectedEquivalence R X x` is `constantFunctor X`. -/
@[simp, grind =]
theorem simplyConnectedEquivalence_functor (x : X) :
    (simplyConnectedEquivalence.{u, v, w} R X x).functor =
      constantFunctor.{u, v, w} (R := R) X := by
  rfl

/-- The quasi-inverse functor of `simplyConnectedEquivalence R X x` is `fiberFunctor R X x`. -/
@[simp, grind =]
theorem simplyConnectedEquivalence_inverse (x : X) :
    (simplyConnectedEquivalence.{u, v, w} R X x).inverse = fiberFunctor.{u, v, w} R X x := by
  rfl

/-- On a simply connected space, `constantFunctor X` is an equivalence of categories. -/
instance instIsEquivalenceConstantFunctor :
    (constantFunctor.{u, v, w} (R := R) X).IsEquivalence := by
  obtain ⟨x⟩ := PathConnectedSpace.nonempty (X := X)
  exact (simplyConnectedEquivalence R X x).isEquivalence_functor

/-- On a simply connected space, `fiberFunctor R X x` is an equivalence of categories. -/
instance instIsEquivalenceFiberFunctor (x : X) :
    (fiberFunctor.{u, v, w} R X x).IsEquivalence :=
  (simplyConnectedEquivalence R X x).isEquivalence_inverse

end SimplyConnectedEquivalence

/-! ### Disconnected split counterexample and nontriviality witnesses -/

section DisconnectedCounterexample

/-- In a totally disconnected space, any two points joined by a morphism in the fundamental
groupoid are equal. -/
private theorem eq_of_hom_of_totallyDisconnectedSpace {Y : TopCat.{v}}
    [TotallyDisconnectedSpace Y] {x y : FundamentalGroupoid Y} (p : x ⟶ y) : x = y := by
  ext
  exact Joined.eq_of_totallyDisconnectedSpace ⟨p.out⟩

/-- Every local coefficient system on a totally disconnected space is path-independent, since
every continuous path in a totally disconnected space is constant. -/
theorem isPathIndependent_of_totallyDisconnectedSpace {R : Type u} [Ring R] {Y : TopCat.{v}}
    [TotallyDisconnectedSpace Y] (L : LocalCoefficientSystem.{u, v, w} R Y) :
    IsPathIndependent L := by
  intro x y p q
  have hx : x = y := Joined.eq_of_totallyDisconnectedSpace ⟨p.out⟩
  subst hx
  have hpq : p = q := by
    refine Quotient.inductionOn₂ p q fun γ₁ γ₂ ↦ congrArg Quotient.mk'' ?_
    have hconst : ∀ (γ : Path x x) t, γ t = x := fun γ t ↦
      ((isPreconnected_range γ.continuous).subsingleton ⟨t, rfl⟩ ⟨0, rfl⟩).trans γ.source
    ext t
    exact (hconst γ₁ t).trans (hconst γ₂ t).symm
  rw [hpq]

/-- **Disconnected split local system** on `TopCat.of Bool`: assigns the regular module `R` to
`true` and the zero module `ULift.{u} PUnit` to `false`, with identity transport along constant
paths. Separates `IsPathIndependent` from `IsConstant` whenever `Nontrivial R`. -/
def twoPointSplitSystem (R : Type u) [Ring R] :
    LocalCoefficientSystem.{u, 0, u} R (TopCat.of Bool) where
  obj y := cond y.as (ModuleCat.of R R) (ModuleCat.of R (ULift.{u} PUnit))
  map p :=
    eqToHom (congrArg
      (fun z : FundamentalGroupoid (TopCat.of Bool) ↦
        cond z.as (ModuleCat.of R R) (ModuleCat.of R (ULift.{u} PUnit)))
      (eq_of_hom_of_totallyDisconnectedSpace (Y := TopCat.of Bool) p))
  map_id _ := by simp
  map_comp _ _ := by simp

/-- The fibre of `twoPointSplitSystem R` over `true` is `ModuleCat.of R R`. -/
@[simp, grind =]
theorem twoPointSplitSystem_obj_true (R : Type u) [Ring R] :
    (twoPointSplitSystem R).obj (FundamentalGroupoid.mk true) = ModuleCat.of R R := by
  rfl

/-- The fibre of `twoPointSplitSystem R` over `false` is `ModuleCat.of R (ULift.{u} PUnit)`. -/
@[simp, grind =]
theorem twoPointSplitSystem_obj_false (R : Type u) [Ring R] :
    (twoPointSplitSystem R).obj (FundamentalGroupoid.mk false) =
      ModuleCat.of R (ULift.{u} PUnit) := by
  rfl

/-- `twoPointSplitSystem R` is path-independent for every ring `R`. -/
theorem isPathIndependent_twoPointSplitSystem (R : Type u) [Ring R] :
    IsPathIndependent (twoPointSplitSystem R) :=
  isPathIndependent_of_totallyDisconnectedSpace (twoPointSplitSystem R)

/-- Over any nontrivial ring `R`, `twoPointSplitSystem R` is **not** globally constant, showing
that path-connectedness cannot be omitted from `isConstant_iff_isPathIndependent`. -/
theorem not_isConstant_twoPointSplitSystem (R : Type u) [Ring R] [Nontrivial R] :
    ¬ IsConstant (twoPointSplitSystem R) := by
  rintro ⟨M, ⟨e⟩⟩
  let eTrue : ModuleCat.of R R ≅ M :=
    (eqToIso (twoPointSplitSystem_obj_true R)).symm ≪≫
      e.app (FundamentalGroupoid.mk true) ≪≫
      eqToIso (constantFunctor_obj_obj (TopCat.of Bool) M (FundamentalGroupoid.mk true))
  let eFalse : ModuleCat.of R (ULift.{u} PUnit) ≅ M :=
    (eqToIso (twoPointSplitSystem_obj_false R)).symm ≪≫
      e.app (FundamentalGroupoid.mk false) ≪≫
      eqToIso (constantFunctor_obj_obj (TopCat.of Bool) M (FundamentalGroupoid.mk false))
  have hSub : Subsingleton R :=
    (eTrue.toLinearEquiv.trans eFalse.toLinearEquiv.symm).toEquiv.subsingleton
  exact false_of_nontrivial_of_subsingleton R

/-- Concrete `[Nontrivial]` specialization to `ℤ`: `twoPointSplitSystem ℤ` is not globally
constant. -/
theorem not_isConstant_twoPointSplitSystem_int :
    ¬ IsConstant (twoPointSplitSystem ℤ) :=
  not_isConstant_twoPointSplitSystem ℤ

/-- Concrete `[Nontrivial]` witness over `ℤ` separating `IsPathIndependent` from `IsConstant` on
`TopCat.of Bool`. -/
theorem exists_isPathIndependent_and_not_isConstant_int :
    ∃ L : LocalCoefficientSystem.{0, 0, 0} ℤ (TopCat.of Bool),
      IsPathIndependent L ∧ ¬ IsConstant L :=
  ⟨twoPointSplitSystem ℤ, isPathIndependent_twoPointSplitSystem ℤ,
    not_isConstant_twoPointSplitSystem ℤ⟩

/-- On a path-connected space `(X, x)` with nontrivial fundamental group over a nontrivial ring
`R`, the left regular local system `ofRepresentation x (Representation.ofMulAction R G G)` is not
path-independent. -/
theorem not_isPathIndependent_ofRepresentation_ofMulAction {R : Type u} [Ring R] [Nontrivial R]
    {X : TopCat.{v}} [PathConnectedSpace X] (x : X) [Nontrivial (FundamentalGroup X x)] :
    ¬ IsPathIndependent
      (ofRepresentation x
        (Representation.ofMulAction R (FundamentalGroup X x) (FundamentalGroup X x))) := by
  rw [isPathIndependent_ofRepresentation_iff]
  intro hTriv
  obtain ⟨g, hg⟩ := exists_ne (1 : FundamentalGroup X x)
  have hEq := DFunLike.congr_fun
    (hTriv.out g) (MonoidAlgebra.single (1 : FundamentalGroup X x) (1 : R))
  simp only [Representation.ofMulAction_single, smul_eq_mul, mul_one, LinearMap.id_apply] at hEq
  exact hg (MonoidAlgebra.single_left_injective (one_ne_zero (α := R)) hEq)

/-- Concrete `[Nontrivial]` witness over `ℤ` on a path-connected space (`TopCat.of Circle`)
exhibiting a local coefficient system that is neither path-independent nor globally constant. -/
theorem exists_pathConnected_not_isPathIndependent_int :
    ∃ (X : TopCat.{0}) (L : LocalCoefficientSystem.{0, 0, 0} ℤ X),
      PathConnectedSpace X ∧ ¬ IsPathIndependent L := by
  let X : TopCat.{0} := TopCat.of Circle
  have hNontriv : Nontrivial (FundamentalGroup X (1 : Circle)) :=
    (Circle.fundamentalGroupMulEquiv (1 : Circle)).toEquiv.nontrivial
  exact ⟨X, ofRepresentation (X := X) (1 : Circle)
    (Representation.ofMulAction ℤ (FundamentalGroup X (1 : Circle))
      (FundamentalGroup X (1 : Circle))),
    inferInstance, not_isPathIndependent_ofRepresentation_ofMulAction (X := X) (1 : Circle)⟩

end DisconnectedCounterexample

end TauCeti.LocalCoefficientSystem
