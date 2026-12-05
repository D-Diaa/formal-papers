module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import PaperLib.GroupTheory.GroupAction.HomGroup.Subgroup

import Mathlib.GroupTheory.Coset.Card

/-!
# Hom-Group Actions, Twisted Symmetric Hom-Groups, Orbits, and Stabilizers

This module develops the action theory of Hom-groups `(G, *, 1, α)` on Hom-sets `(X, β)`
equipped with a twisting bijection `β : Equiv.Perm X`, under standard Lean axioms:

- **Hom-sets and canonical instances** (`PaperLib.HomSet`, `PaperLib.setTwist`,
  `PaperLib.PUnit.instHomSet`, `PaperLib.Prod.instHomSet`, `PaperLib.HomGroup.toHomSet`):
  types equipped with a distinguished permutation `setTwist : Equiv.Perm X`, including the
  canonical induced structure on any `PaperLib.HomGroup G`.
- **Twisted symmetric Hom-groups** (`PaperLib.TwistedPerm`,
  `PaperLib.TwistedPerm.instHomGroup`, `PaperLib.TwistedPerm.conjPerm`,
  `PaperLib.TwistedPerm.homGroupEquivYauTwist`): for any permutation `β : Equiv.Perm X`, the
  deformed product `σ₁ * σ₂ = β * σ₁ * β⁻¹ * σ₂ * β⁻¹`, unit `1 = β`, twisting map
  `α_β(σ) = β * σ * β⁻¹`, and inverse `σ⁻¹ = β * σ⁻¹ * β` form a `PaperLib.HomGroup`
  isomorphic to the Yau twist of `Equiv.Perm X` by conjugation by `β`.
- **Hom-group actions, untwisting, and weak Hom-group homomorphisms** (`PaperLib.HomMulAction`,
  `PaperLib.UntwistAction`, `PaperLib.HomMulAction.ofUntwistMulAction`,
  `PaperLib.HomMulAction.toPerm`, `PaperLib.HomMulAction.toTwistedPerm`,
  `PaperLib.HomMulAction.ofWeakHomGroupHom`,
  `PaperLib.HomMulAction.isWeakHomGroupHom_toTwistedPerm_iff`,
  `PaperLib.HomMulAction.equivWeakHomGroupHom`, `PaperLib.HomSubgroup.toHomMulAction`):
  actions satisfying `1 • x = β x` and `(g₁ * g₂) • x = α g₁ • β⁻¹ (α g₂ • x)`, their
  round-trip correspondence with ordinary `MulAction (PaperLib.Untwist G) X`, their relation to
  weak Hom-group homomorphisms into `PaperLib.TwistedPerm setTwist`, and the regular left
  action of any `PaperLib.HomSubgroup G`.
- **Orbits, stabilizers, and the finite Orbit–Stabilizer theorem**
  (`PaperLib.HomMulAction.orbit`, `PaperLib.HomMulAction.stabilizer`,
  `PaperLib.HomMulAction.stabilizerHomSubgroup`,
  `PaperLib.HomMulAction.stabilizerHomSubgroupOfFinite`,
  `PaperLib.HomMulAction.exists_stabilizerHomSubgroup_of_homTwist_eq_refl`,
  `PaperLib.HomMulAction.orbitRel`, `PaperLib.HomMulAction.orbitEquivQuotient`,
  `PaperLib.HomMulAction.card_stabilizer_mul_card_orbit`): orbit equivalence, subgroup and
  Hom-subgroup structure of stabilizers, coset-orbit bijection
  `(Untwist G ⧸ stabilizer G x) ≃ orbit G x`, and
  `Fintype.card G = Fintype.card (stabilizer G x) * Fintype.card (orbit G x)` for finite
  `G` and `X`.

## Main definitions

- `PaperLib.HomSet`, `PaperLib.setTwist`, `PaperLib.PUnit.instHomSet`,
  `PaperLib.Prod.instHomSet`, `PaperLib.HomGroup.toHomSet`.
- `PaperLib.TwistedPerm`, `PaperLib.TwistedPerm.equiv`, `PaperLib.TwistedPerm.instHomGroup`,
  `PaperLib.TwistedPerm.conjPerm`, `PaperLib.TwistedPerm.homGroupEquivYauTwist`.
- `PaperLib.HomMulAction`, `PaperLib.UntwistAction`, `PaperLib.UntwistAction.smul`,
  `PaperLib.HomMulAction.ofUntwistMulAction`, `PaperLib.HomMulAction.toPerm`,
  `PaperLib.HomMulAction.toTwistedPerm`, `PaperLib.HomMulAction.ofWeakHomGroupHom`,
  `PaperLib.HomMulAction.equivWeakHomGroupHom`, `PaperLib.HomSubgroup.toHomMulAction`.
- `PaperLib.HomMulAction.orbit`, `PaperLib.HomMulAction.stabilizer`,
  `PaperLib.HomMulAction.stabilizerHomSubgroup`,
  `PaperLib.HomMulAction.stabilizerHomSubgroupOfFinite`,
  `PaperLib.HomMulAction.orbitRel`, `PaperLib.HomMulAction.orbitEquivQuotient`.

## Main results

- `PaperLib.HomMulAction.ofUntwistMulAction_untwistAction`,
  `PaperLib.HomMulAction.untwistAction_ofUntwistMulAction`,
  `PaperLib.HomMulAction.isWeakHomGroupHom_toTwistedPerm_iff`.
- `PaperLib.HomMulAction.mem_orbit_self`, `PaperLib.HomMulAction.orbit_eq_untwistOrbit`,
  `PaperLib.HomMulAction.stabilizer_eq_comap_untwistStabilizer`,
  `PaperLib.HomMulAction.exists_stabilizerHomSubgroup_of_homTwist_eq_refl`,
  `PaperLib.HomMulAction.orbitRel_iff`.
- `PaperLib.HomMulAction.natCard_stabilizer_mul_natCard_orbit`,
  `PaperLib.HomMulAction.card_stabilizer_mul_card_orbit`.

## References

- M. Hassanzadeh (2019), *Lagrange's theorem for Hom-groups*, Rocky Mountain J. Math. **49** (3),
  773–787, doi:10.1216/rmj-2019-49-3-773.
- M. Hassanzadeh (2019), *Hom-groups, representations and homological algebra*, Colloq. Math.
  **158** (1), 21–38, doi:10.4064/cm7560-8-2018.
- L. Chen, T. Feng, Y. Ma, and R. Saha (2023), *On Hom-groups and Hom-group actions*, Acta Math.
  Sin. (Engl. Ser.), doi:10.1007/s10114-023-2133-7.
- D. J. S. Robinson (1996), *A Course in the Theory of Groups*, Grad. Texts in Math. **80**,
  Springer, doi:10.1007/978-1-4419-8594-1.
- S. Lang (2002), *Algebra*, Grad. Texts in Math. **211**, Springer,
  doi:10.1007/978-1-4613-0041-0.
-/

public section

namespace PaperLib

open scoped PaperLib.HomGroup

universe u v

/-! ### 1. Hom-Sets and Canonical Instances -/

/-- A *Hom-set* is a type `X` equipped with a distinguished twisting bijection
`setTwist : Equiv.Perm X`. -/
class HomSet (X : Type*) where
  /-- The twisting bijection $\beta : X \simeq X$ of a Hom-set. -/
  setTwist : Equiv.Perm X

export HomSet (setTwist)

/-- The trivial type `PUnit` carries a unique `HomSet` structure. -/
instance PUnit.instHomSet : HomSet PUnit.{u + 1} where
  setTwist := Equiv.refl PUnit

namespace Prod

section HomSet

variable {X : Type u} {Y : Type v} [HomSet X] [HomSet Y]

/-- Coordinatewise `HomSet` structure on `X × Y`. -/
instance instHomSet : HomSet (X × Y) where
  setTwist := Equiv.prodCongr setTwist setTwist

@[simp, grind =]
lemma fst_setTwist (p : X × Y) : (setTwist p).1 = setTwist p.1 := rfl

@[simp, grind =]
lemma snd_setTwist (p : X × Y) : (setTwist p).2 = setTwist p.2 := rfl

@[simp, grind =]
lemma mk_setTwist (x : X) (y : Y) : setTwist (x, y) = (setTwist x, setTwist y) := rfl

@[simp, grind =]
lemma fst_setTwist_symm (p : X × Y) : (setTwist.symm p).1 = setTwist.symm p.1 := rfl

@[simp, grind =]
lemma snd_setTwist_symm (p : X × Y) : (setTwist.symm p).2 = setTwist.symm p.2 := rfl

@[simp, grind =]
lemma mk_setTwist_symm (x : X) (y : Y) :
    setTwist.symm (x, y) = (setTwist.symm x, setTwist.symm y) := rfl

end HomSet

end Prod

/-- Any `HomGroup G` carries a canonical `HomSet G` structure whose twisting bijection is the
underlying equivalence of `homTwist`. -/
@[expose, instance_reducible]
def HomGroup.toHomSet (G : Type*) [HomGroup G] : HomSet G where
  setTwist := (homTwist : G ≃* G).toEquiv

@[simp, grind =]
theorem HomGroup.toHomSet_setTwist (G : Type*) [HomGroup G] (g : G) :
    @setTwist G (HomGroup.toHomSet G) g = homTwist g := rfl

@[simp, grind =]
theorem HomGroup.toHomSet_setTwist_symm (G : Type*) [HomGroup G] (g : G) :
    (@setTwist G (HomGroup.toHomSet G)).symm g = homTwist.symm g := rfl

/-! ### 2. Twisted Symmetric Hom-Group `TwistedPerm` -/

/-- Wrapper around `Equiv.Perm X` equipping permutations of `X` with the `HomGroup` structure
twisted by a fixed permutation `β : Equiv.Perm X`. -/
@[ext]
structure TwistedPerm {X : Type*} (β : Equiv.Perm X) where
  /-- Underlying permutation in `Equiv.Perm X`. -/
  toPerm : Equiv.Perm X

namespace TwistedPerm

section Carrier

variable {X : Type*} {β : Equiv.Perm X}

/-- Canonical carrier equivalence `Equiv.Perm X ≃ TwistedPerm β`. -/
@[expose] def equiv : Equiv.Perm X ≃ TwistedPerm β where
  toFun := mk
  invFun := toPerm
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma toPerm_mk (σ : Equiv.Perm X) : (mk (β := β) σ).toPerm = σ := rfl

@[simp] lemma mk_toPerm (σ : TwistedPerm β) : mk (β := β) σ.toPerm = σ := rfl

@[simp, grind =] lemma equiv_apply (σ : Equiv.Perm X) : equiv (β := β) σ = mk σ := rfl

@[simp, grind =]
lemma equiv_symm_apply (σ : TwistedPerm β) : (equiv (β := β)).symm σ = σ.toPerm := rfl

/-- `Finite` instance on `TwistedPerm β` inherited from `Equiv.Perm X`. -/
instance instFinite [Finite (Equiv.Perm X)] : Finite (TwistedPerm β) :=
  Finite.of_equiv (Equiv.Perm X) (equiv (β := β))

/-- `Fintype` instance on `TwistedPerm β` inherited from `Equiv.Perm X`. -/
instance instFintype [Fintype (Equiv.Perm X)] : Fintype (TwistedPerm β) :=
  Fintype.ofEquiv (Equiv.Perm X) (equiv (β := β))

/-- `Inhabited` instance on `TwistedPerm β` with default `⟨β⟩`. -/
instance instInhabited : Inhabited (TwistedPerm β) := ⟨⟨β⟩⟩

/-- `Nonempty` instance on `TwistedPerm β`. -/
instance instNonempty : Nonempty (TwistedPerm β) := ⟨⟨β⟩⟩

/-- `DecidableEq` instance on `TwistedPerm β` inherited from `Equiv.Perm X`. -/
instance instDecidableEq [DecidableEq (Equiv.Perm X)] : DecidableEq (TwistedPerm β) :=
  fun σ₁ σ₂ ↦ decidable_of_iff (σ₁.toPerm = σ₂.toPerm) TwistedPerm.ext_iff.symm

/-- Hom-unit `1 = ⟨β⟩` in `TwistedPerm β`. -/
instance instOne : One (TwistedPerm β) where
  one := ⟨β⟩

/-- Twisted multiplication `σ₁ * σ₂ = ⟨β * σ₁.toPerm * β⁻¹ * σ₂.toPerm * β⁻¹⟩` in
`TwistedPerm β`. -/
instance instMul : Mul (TwistedPerm β) where
  mul σ₁ σ₂ := ⟨β * σ₁.toPerm * β⁻¹ * σ₂.toPerm * β⁻¹⟩

/-- Hom-inverse `σ⁻¹ = ⟨β * σ.toPerm⁻¹ * β⟩` in `TwistedPerm β`. -/
instance instInv : Inv (TwistedPerm β) where
  inv σ := ⟨β * σ.toPerm⁻¹ * β⟩

@[simp, grind =]
lemma toPerm_one : (1 : TwistedPerm β).toPerm = β := rfl

@[simp, grind =]
lemma toPerm_mul (σ₁ σ₂ : TwistedPerm β) :
    (σ₁ * σ₂).toPerm = β * σ₁.toPerm * β⁻¹ * σ₂.toPerm * β⁻¹ := rfl

@[simp, grind =]
lemma toPerm_inv (σ : TwistedPerm β) : (σ⁻¹).toPerm = β * σ.toPerm⁻¹ * β := rfl

/-- `HomSemigroup` instance on `TwistedPerm β` with `homTwist σ = ⟨β * σ.toPerm * β⁻¹⟩`. -/
instance instHomSemigroup : HomSemigroup (TwistedPerm β) where
  toMul := instMul
  homTwist :=
    { toFun := fun σ ↦ ⟨β * σ.toPerm * β⁻¹⟩
      invFun := fun σ ↦ ⟨β⁻¹ * σ.toPerm * β⟩
      left_inv := fun σ ↦ TwistedPerm.ext <| by
        simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      right_inv := fun σ ↦ TwistedPerm.ext <| by
        simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
      map_mul' := fun σ₁ σ₂ ↦ TwistedPerm.ext <| by
        simp only [toPerm_mul, mul_assoc, inv_mul_cancel_left] }
  hom_mul_assoc' σ₁ σ₂ σ₃ := TwistedPerm.ext <| by
    simp only [toPerm_mul, MulEquiv.coe_mk, Equiv.coe_fn_mk, mul_assoc, inv_mul_cancel_left]

@[simp, grind =]
lemma toPerm_homTwist (σ : TwistedPerm β) :
    (homTwist σ).toPerm = β * σ.toPerm * β⁻¹ := rfl

@[simp, grind =]
lemma toPerm_homTwist_symm (σ : TwistedPerm β) :
    (homTwist.symm σ).toPerm = β⁻¹ * σ.toPerm * β := rfl

/-- `HomMonoid` instance on `TwistedPerm β`. -/
instance instHomMonoid : HomMonoid (TwistedPerm β) where
  toOne := instOne
  hom_mul_one' σ := TwistedPerm.ext <| by
    change (σ * (1 : TwistedPerm β)).toPerm = (homTwist σ).toPerm
    simp only [toPerm_mul, toPerm_one, toPerm_homTwist, mul_assoc, inv_mul_cancel_left]
  hom_one_mul' σ := TwistedPerm.ext <| by
    change ((1 : TwistedPerm β) * σ).toPerm = (homTwist σ).toPerm
    simp only [toPerm_mul, toPerm_one, toPerm_homTwist, mul_assoc, mul_inv_cancel_left]

/-- `HomGroup` instance on `TwistedPerm β`. -/
instance instHomGroup : HomGroup (TwistedPerm β) where
  toInv := instInv
  hom_mul_inv' σ := TwistedPerm.ext <| by
    change (σ * σ⁻¹).toPerm = (1 : TwistedPerm β).toPerm
    simp only [toPerm_mul, toPerm_inv, toPerm_one, mul_assoc, mul_inv_cancel, mul_one,
      inv_mul_cancel_left]
  hom_inv_mul' σ := TwistedPerm.ext <| by
    change (σ⁻¹ * σ).toPerm = (1 : TwistedPerm β).toPerm
    simp only [toPerm_mul, toPerm_inv, toPerm_one, mul_assoc, inv_mul_cancel_left,
      mul_inv_cancel, mul_one]

end Carrier

/-- Conjugation automorphism `τ ↦ β * τ * β⁻¹` on `Equiv.Perm X`. -/
@[expose] def conjPerm {X : Type*} (β : Equiv.Perm X) : Equiv.Perm X ≃* Equiv.Perm X where
  toFun τ := β * τ * β⁻¹
  invFun τ := β⁻¹ * τ * β
  left_inv τ := by simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  right_inv τ := by simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  map_mul' τ₁ τ₂ := by simp only [mul_assoc, inv_mul_cancel_left]

@[simp, grind =]
lemma conjPerm_apply {X : Type*} (β τ : Equiv.Perm X) :
    conjPerm β τ = β * τ * β⁻¹ := rfl

@[simp, grind =]
lemma conjPerm_symm_apply {X : Type*} (β τ : Equiv.Perm X) :
    (conjPerm β).symm τ = β⁻¹ * τ * β := rfl

/-- Canonical Hom-group isomorphism between `TwistedPerm β` and `YauTwist (conjPerm β)` sending
`σ` to `YauTwist.ofTwist (σ.toPerm * β⁻¹)`. -/
@[expose] def homGroupEquivYauTwist {X : Type*} (β : Equiv.Perm X) :
    HomGroupEquiv (TwistedPerm β) (YauTwist (conjPerm β)) where
  toFun σ := YauTwist.ofTwist (σ.toPerm * β⁻¹)
  invFun x := ⟨x.toTwist * β⟩
  left_inv σ := TwistedPerm.ext <| by simp only [mul_assoc, inv_mul_cancel, mul_one]
  right_inv x := YauTwist.ext <| by simp only [mul_assoc, mul_inv_cancel, mul_one]
  map_mul' σ₁ σ₂ := YauTwist.ext <| by
    simp only [toPerm_mul, YauTwist.toTwist_mul, conjPerm_apply, mul_assoc]
  map_homTwist' σ := YauTwist.ext <| by
    simp only [toPerm_homTwist, YauTwist.toTwist_homTwist, conjPerm_apply, mul_assoc]

@[simp, grind =]
lemma homGroupEquivYauTwist_apply {X : Type*} (β : Equiv.Perm X) (σ : TwistedPerm β) :
    homGroupEquivYauTwist β σ = YauTwist.ofTwist (σ.toPerm * β⁻¹) := rfl

@[simp, grind =]
lemma homGroupEquivYauTwist_symm_apply {X : Type*} (β : Equiv.Perm X)
    (x : YauTwist (conjPerm β)) :
    (homGroupEquivYauTwist β).symm x = ⟨x.toTwist * β⟩ := rfl

end TwistedPerm

/-! ### 3. Hom-Group Actions, Untwisting Correspondence, and Weak Homomorphisms -/

/-- A *left Hom-group action* of a `HomGroup G` on a `HomSet X` is a scalar action `• : G → X → X`
satisfying `(1 : G) • x = setTwist x` and
`(g₁ * g₂) • x = homTwist g₁ • setTwist.symm (homTwist g₂ • x)`. -/
class HomMulAction (G : Type*) (X : Type*) [HomGroup G] [HomSet X] where
  /-- The scalar multiplication `• : G → X → X` of the Hom-group action. -/
  toSMul : SMul G X
  /-- Unit action law `(1 : G) • x = setTwist x`. -/
  one_smul' : ∀ x : X, @HSMul.hSMul G X X (@instHSMul G X toSMul) 1 x = setTwist x
  /-- Twisted multiplicative action law
  `(g₁ * g₂) • x = homTwist g₁ • setTwist.symm (homTwist g₂ • x)`. -/
  mul_smul' : ∀ (g₁ g₂ : G) (x : X),
    @HSMul.hSMul G X X (@instHSMul G X toSMul) (g₁ * g₂) x =
      @HSMul.hSMul G X X (@instHSMul G X toSMul) (homTwist g₁)
        ((setTwist (X := X)).symm
          (@HSMul.hSMul G X X (@instHSMul G X toSMul) (homTwist g₂) x))

/-- Scoped `SMul G X` instance induced by a `HomMulAction G X`. -/
@[expose, instance_reducible]
def HomMulAction.instSMul {G : Type*} {X : Type*} [HomGroup G] [HomSet X]
    [h : HomMulAction G X] : SMul G X :=
  h.toSMul

scoped[PaperLib.HomGroup] attribute [instance 100] HomMulAction.instSMul

/-- The trivial `PUnit` action of `PUnit` on `PUnit`. -/
instance PUnit.instHomMulAction : HomMulAction PUnit.{u + 1} PUnit.{v + 1} where
  toSMul := ⟨fun _ _ ↦ PUnit.unit⟩
  one_smul' _ := rfl
  mul_smul' _ _ _ := rfl

namespace HomMulAction

section Basic

variable {G : Type*} {X : Type*} [HomGroup G] [HomSet X] [HomMulAction G X]

@[simp, grind =]
theorem one_smul (x : X) : (1 : G) • x = setTwist x :=
  HomMulAction.one_smul' x

theorem mul_smul (g₁ g₂ : G) (x : X) :
    (g₁ * g₂) • x = homTwist g₁ • (setTwist (X := X)).symm (homTwist g₂ • x) :=
  HomMulAction.mul_smul' g₁ g₂ x

end Basic

end HomMulAction

/-- Ordinary left `MulAction (Untwist G) X` induced by a `HomMulAction G X` via
`g •ᵤ x = setTwist.symm (g.toUntwist • x)`. -/
@[expose, instance_reducible]
def UntwistAction (G : Type*) (X : Type*) [HomGroup G] [HomSet X] [HomMulAction G X] :
    MulAction (Untwist G) X where
  smul g x := (setTwist (X := X)).symm (g.toUntwist • x)
  one_smul x := by
    change (setTwist (X := X)).symm ((1 : G) • x) = x
    rw [HomMulAction.one_smul, Equiv.symm_apply_apply]
  mul_smul g₁ g₂ x := by
    change (setTwist (X := X)).symm ((g₁ * g₂).toUntwist • x) =
      (setTwist (X := X)).symm (g₁.toUntwist • (setTwist (X := X)).symm (g₂.toUntwist • x))
    congr 1
    have hmul : (g₁ * g₂).toUntwist =
        homTwist.symm g₁.toUntwist * homTwist.symm g₂.toUntwist :=
      Untwist.toUntwist_mul g₁ g₂
    rw [hmul, HomMulAction.mul_smul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

/-- Scalar multiplication of `Untwist G` on `X` induced by `HomMulAction G X`. -/
@[expose, instance_reducible]
def UntwistAction.smul {G : Type*} {X : Type*} [HomGroup G] [HomSet X] [HomMulAction G X]
    (g : Untwist G) (x : X) : X :=
  (setTwist (X := X)).symm (g.toUntwist • x)

/-- Scoped notation for the untwisted scalar multiplication of `Untwist G` on `X`. -/
scoped[PaperLib.HomGroup] infixr:73 " •ᵤ " => UntwistAction.smul

namespace HomMulAction

section UntwistCorrespondence

@[simp, grind =]
theorem untwistAction_smul {G : Type*} {X : Type*} [HomGroup G] [HomSet X] [HomMulAction G X]
    (g : Untwist G) (x : X) :
    @HSMul.hSMul (Untwist G) X X (@instHSMul (Untwist G) X (UntwistAction G X).toSMul) g x =
      (setTwist (X := X)).symm (g.toUntwist • x) :=
  rfl

/-- Construct a `HomMulAction G X` from an ordinary `MulAction (Untwist G) X` via
`g • x = setTwist (Untwist.ofUntwist g • x)`. -/
@[expose, instance_reducible]
def ofUntwistMulAction (G : Type*) (X : Type*) [HomGroup G] [HomSet X]
    [MulAction (Untwist G) X] : HomMulAction G X where
  toSMul := { smul := fun g x ↦ setTwist (Untwist.ofUntwist g • x) }
  one_smul' x := by
    change setTwist ((1 : Untwist G) • x) = setTwist x
    rw [MulAction.one_smul]
  mul_smul' g₁ g₂ x := by
    change setTwist (Untwist.ofUntwist (g₁ * g₂) • x) =
      setTwist (Untwist.ofUntwist (homTwist g₁) •
        (setTwist (X := X)).symm (setTwist (Untwist.ofUntwist (homTwist g₂) • x)))
    rw [Equiv.symm_apply_apply, ← SemigroupAction.mul_smul]
    congr 2
    exact Untwist.ext <| by
      simp only [Untwist.toUntwist_mul, MulEquiv.symm_apply_apply]

@[simp, grind =]
theorem ofUntwistMulAction_smul {G : Type*} {X : Type*} [HomGroup G] [HomSet X]
    [MulAction (Untwist G) X] (g : G) (x : X) :
    @HSMul.hSMul G X X (@instHSMul G X (ofUntwistMulAction G X).toSMul) g x =
      setTwist (Untwist.ofUntwist g • x) :=
  rfl

/-- Translating `HomMulAction G X` to `MulAction (Untwist G) X` and back recovers the original
action. -/
theorem ofUntwistMulAction_untwistAction (G : Type*) (X : Type*) [HomGroup G] [HomSet X]
    [inst : HomMulAction G X] :
    @ofUntwistMulAction G X _ _ (UntwistAction G X) = inst := by
  have hsmul : (@ofUntwistMulAction G X _ _ (UntwistAction G X)).toSMul = inst.toSMul := by
    ext g x
    change setTwist ((setTwist (X := X)).symm (g • x)) = g • x
    exact Equiv.apply_symm_apply (setTwist (X := X)) (g • x)
  cases inst
  rename_i toSMul _ _
  cases toSMul
  injection hsmul with hsmul'
  simp only [ofUntwistMulAction, ← hsmul']

/-- Translating `MulAction (Untwist G) X` to `HomMulAction G X` and back recovers the original
ordinary action. -/
theorem untwistAction_ofUntwistMulAction (G : Type*) (X : Type*) [HomGroup G] [HomSet X]
    [inst : MulAction (Untwist G) X] :
    @UntwistAction G X _ _ (@ofUntwistMulAction G X _ _ inst) = inst := by
  cases inst
  rename_i toSemigroupAction _
  cases toSemigroupAction
  rename_i toSMul mul_smul one_smul
  have hsmul : { smul := fun (g : Untwist G) (x : X) ↦
      (setTwist (X := X)).symm (setTwist (g • x)) } = toSMul := by
    ext g x
    exact Equiv.symm_apply_apply (setTwist (X := X)) (g • x)
  simp only [UntwistAction, ← hsmul]

end UntwistCorrespondence

section WeakHomEquiv

/-- Action of `g : G` on `X` as a permutation `Equiv.Perm X`. -/
@[expose] def toPerm (G : Type*) {X : Type*} [HomGroup G] [HomSet X] [HomMulAction G X] (g : G) :
    Equiv.Perm X where
  toFun x := g • x
  invFun x := @SMul.smul (Untwist G) X (UntwistAction G X).toSMul
    (Untwist.ofUntwist g)⁻¹ ((setTwist (X := X)).symm x)
  left_inv x := by
    change @SMul.smul (Untwist G) X (UntwistAction G X).toSMul (Untwist.ofUntwist g)⁻¹
      (@SMul.smul (Untwist G) X (UntwistAction G X).toSMul (Untwist.ofUntwist g) x) = x
    exact @inv_smul_smul (Untwist G) X _ (UntwistAction G X) (Untwist.ofUntwist g) x
  right_inv x :=
    ((Equiv.symm_apply_eq (setTwist (X := X))).mp
      (@smul_inv_smul (Untwist G) X _ (UntwistAction G X) (Untwist.ofUntwist g)
        ((setTwist (X := X)).symm x))).trans
      (Equiv.apply_symm_apply (setTwist (X := X)) x)

@[simp, grind =]
theorem toPerm_apply {G : Type*} {X : Type*} [HomGroup G] [HomSet X] [HomMulAction G X]
    (g : G) (x : X) :
    toPerm G g x = g • x := rfl

/-- Action map `G → TwistedPerm (setTwist (X := X))` induced by `HomMulAction G X`. -/
@[expose] def toTwistedPerm (G : Type*) {X : Type*} [HomGroup G] [HomSet X] [HomMulAction G X]
    (g : G) : TwistedPerm (setTwist (X := X)) :=
  ⟨toPerm G g⟩

@[simp, grind =]
theorem toPerm_toTwistedPerm {G : Type*} {X : Type*} [HomGroup G] [HomSet X] [HomMulAction G X]
    (g : G) :
    (toTwistedPerm G (X := X) g).toPerm = toPerm G g := rfl

@[simp, grind =]
theorem toTwistedPerm_one (G : Type*) (X : Type*) [HomGroup G] [HomSet X] [HomMulAction G X] :
    toTwistedPerm G (X := X) (1 : G) = 1 :=
  TwistedPerm.ext <| Equiv.ext fun x ↦ one_smul x

/-- A unital weak Hom-group homomorphism `f : G → TwistedPerm setTwist` (`IsWeakHomGroupHom f`
with `f 1 = 1`) induces a `HomMulAction G X` via `g • x = (f g).toPerm x`. -/
@[expose, instance_reducible]
def ofWeakHomGroupHom {G : Type*} {X : Type*} [HomGroup G] [HomSet X]
    {f : G → TwistedPerm (setTwist (X := X))}
    (hf : IsWeakHomGroupHom f) (hf1 : f 1 = 1) : HomMulAction G X where
  toSMul := { smul := fun g x ↦ (f g).toPerm x }
  one_smul' x := by
    change (f 1).toPerm x = setTwist x
    rw [hf1, TwistedPerm.toPerm_one]
  mul_smul' g₁ g₂ x := by
    have htw : ∀ g : G, f (homTwist g) = homTwist (f g) :=
      (hf.map_homTwist_iff_map_one).mpr hf1
    change (f (g₁ * g₂)).toPerm x =
      (f (homTwist g₁)).toPerm ((setTwist (X := X)).symm ((f (homTwist g₂)).toPerm x))
    rw [hf g₁ g₂, htw g₁, htw g₂]
    simp only [TwistedPerm.toPerm_mul, TwistedPerm.toPerm_homTwist, Equiv.Perm.coe_mul,
      Function.comp_apply, Equiv.symm_apply_apply]

/-- For a `HomMulAction G X`, the induced map `toTwistedPerm G : G → TwistedPerm setTwist` is a
weak Hom-group homomorphism if and only if the action commutes with `homTwist` and `setTwist`. -/
theorem isWeakHomGroupHom_toTwistedPerm_iff (G : Type*) (X : Type*) [HomGroup G] [HomSet X]
    [HomMulAction G X] :
    IsWeakHomGroupHom (toTwistedPerm G (X := X)) ↔
      ∀ (g : G) (x : X), homTwist g • setTwist x = setTwist (g • x) := by
  constructor
  · intro hweak g x
    have htw : toTwistedPerm G (homTwist g) = homTwist (toTwistedPerm G g) :=
      (hweak.map_homTwist_iff_map_one).mpr (toTwistedPerm_one G X) g
    have happ := DFunLike.congr_fun (congrArg TwistedPerm.toPerm htw) (setTwist x)
    simpa only [toPerm_toTwistedPerm, toPerm_apply, TwistedPerm.toPerm_homTwist,
      Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply] using happ
  · intro heq g₁ g₂
    have htw : ∀ g : G, toTwistedPerm G (homTwist g) = homTwist (toTwistedPerm G g) := fun g ↦
      TwistedPerm.ext <| Equiv.ext fun y ↦ by
        have hy := heq g ((setTwist (X := X)).symm y)
        change homTwist g • y =
          (setTwist (X := X)) (g • (setTwist (X := X)).symm y)
        simpa only [Equiv.apply_symm_apply] using hy
    apply TwistedPerm.ext
    ext x
    have h1 := DFunLike.congr_fun (congrArg TwistedPerm.toPerm (htw g₁))
      ((setTwist (X := X)).symm (homTwist g₂ • x))
    have h2 := DFunLike.congr_fun (congrArg TwistedPerm.toPerm (htw g₂)) x
    simp only [toPerm_toTwistedPerm, toPerm_apply, TwistedPerm.toPerm_homTwist,
      Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def] at h1 h2
    rw [h2, Equiv.symm_apply_apply] at h1
    simp only [toPerm_toTwistedPerm, toPerm_apply, TwistedPerm.toPerm_mul, mul_smul,
      Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def]
    rw [h2, Equiv.symm_apply_apply]
    exact h1

/-- Bijection between unital weak Hom-group homomorphisms `G → TwistedPerm setTwist` and
`(homTwist, setTwist)`-equivariant Hom-group actions of `G` on `X`. -/
@[expose] noncomputable def equivWeakHomGroupHom (G : Type*) (X : Type*) [HomGroup G] [HomSet X] :
    {f : G → TwistedPerm (setTwist (X := X)) // IsWeakHomGroupHom f ∧ f 1 = 1} ≃
      {act : HomMulAction G X //
        ∀ (g : G) (x : X),
          @SMul.smul G X act.toSMul (homTwist g) (setTwist x) =
            setTwist (@SMul.smul G X act.toSMul g x)} where
  toFun f :=
    ⟨ofWeakHomGroupHom f.2.1 f.2.2, fun g x ↦ by
      have htw : f.1 (homTwist g) = homTwist (f.1 g) :=
        (f.2.1.map_homTwist_iff_map_one).mpr f.2.2 g
      change (f.1 (homTwist g)).toPerm (setTwist x) = setTwist ((f.1 g).toPerm x)
      rw [htw]
      simp only [TwistedPerm.toPerm_homTwist, Equiv.Perm.coe_mul, Function.comp_apply,
        Equiv.Perm.inv_def, Equiv.symm_apply_apply]⟩
  invFun act :=
    ⟨@toTwistedPerm G X _ _ act.1,
      (@isWeakHomGroupHom_toTwistedPerm_iff G X _ _ act.1).mpr act.2,
      @toTwistedPerm_one G X _ _ act.1⟩
  left_inv f := Subtype.ext <| funext fun g ↦ TwistedPerm.ext <| Equiv.ext fun _ ↦ rfl
  right_inv act := Subtype.ext <| by
    rcases act with ⟨a, ha⟩
    cases a
    rename_i toSMul _ _
    cases toSMul
    rfl

end WeakHomEquiv

end HomMulAction

/-- Regular left `HomMulAction H G` of any `H : HomSubgroup G` on `G` (equipped with
`HomGroup.toHomSet G`) given by `h • g = h.1 * g`. -/
@[expose, instance_reducible]
def HomSubgroup.toHomMulAction {G : Type*} [HomGroup G] (H : HomSubgroup G) :
    @HomMulAction H G _ (HomGroup.toHomSet G) :=
  @HomMulAction.mk H G _ (HomGroup.toHomSet G) { smul := fun h g ↦ h.1 * g }
    (fun g ↦ hom_one_mul g)
    (fun h₁ h₂ g ↦ by
      change (h₁.1 * h₂.1) * g = homTwist h₁.1 * homTwist.symm (homTwist h₂.1 * g)
      rw [HomSemigroup.homTwist_symm_mul, MulEquiv.symm_apply_apply, hom_mul_assoc,
        MulEquiv.apply_symm_apply])

/-! ### 4. Orbits, Stabilizers, and the Finite Orbit–Stabilizer Theorem -/

namespace HomMulAction

section OrbitStabilizer

/-- The *Hom-orbit* of `x : X` under a `HomMulAction G X`, defined as
`{y : X | ∃ g : G, y = setTwist.symm (homTwist g • x)}`. -/
@[expose] def orbit (G : Type*) {X : Type*} [HomGroup G] [HomSet X] [HomMulAction G X]
    (x : X) : Set X :=
  {y | ∃ g : G, y = (setTwist (X := X)).symm (homTwist g • x)}

@[simp, grind =]
theorem mem_orbit {G : Type*} {X : Type*} [HomGroup G] [HomSet X] [HomMulAction G X] {x y : X} :
    y ∈ orbit G x ↔ ∃ g : G, y = (setTwist (X := X)).symm (homTwist g • x) :=
  Iff.rfl

/-- Every element `x : X` lies in its own Hom-orbit `orbit G x`. -/
theorem mem_orbit_self (G : Type*) {X : Type*} [HomGroup G] [HomSet X] [HomMulAction G X]
    (x : X) : x ∈ orbit G x :=
  ⟨1, by rw [homTwist_one, one_smul, Equiv.symm_apply_apply]⟩

/-- The Hom-orbit of `x` coincides as a subset of `X` with the ordinary orbit of `x` under
`UntwistAction G X`. -/
theorem orbit_eq_untwistOrbit (G : Type*) {X : Type*} [HomGroup G] [HomSet X]
    [HomMulAction G X] (x : X) :
    orbit G x = @MulAction.orbit (Untwist G) X (UntwistAction G X).toSMul x := by
  ext y
  rw [mem_orbit, @MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨Untwist.ofUntwist (homTwist g), rfl⟩
  · rintro ⟨u, rfl⟩
    refine ⟨homTwist.symm u.toUntwist, ?_⟩
    change (setTwist (X := X)).symm (u.toUntwist • x) =
      (setTwist (X := X)).symm (homTwist (homTwist.symm u.toUntwist) • x)
    rw [MulEquiv.apply_symm_apply]

/-- The *Hom-stabilizer* of `x : X` as a subgroup of `Untwist G`, with carrier
`{g : Untwist G | homTwist g.toUntwist • x = setTwist x}`. -/
@[expose] def stabilizer (G : Type*) {X : Type*} [HomGroup G] [HomSet X] [HomMulAction G X]
    (x : X) : Subgroup (Untwist G) where
  carrier := {g : Untwist G | homTwist g.toUntwist • x = setTwist x}
  one_mem' := by
    change homTwist (1 : G) • x = setTwist x
    rw [homTwist_one (G := G), one_smul]
  mul_mem' {a b} ha hb := by
    change homTwist (a * b).toUntwist • x = setTwist x
    have hmul : homTwist (a * b).toUntwist = a.toUntwist * b.toUntwist := by
      rw [Untwist.toUntwist_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    rw [hmul, mul_smul, hb, Equiv.symm_apply_apply, ha]
  inv_mem' {a} ha := by
    change homTwist a.toUntwist • x = setTwist x at ha
    change homTwist (a⁻¹).toUntwist • x = setTwist x
    have hprod : homTwist (a * a⁻¹).toUntwist • x = setTwist x := by
      rw [mul_inv_cancel]
      change homTwist (1 : G) • x = setTwist x
      rw [homTwist_one (G := G), one_smul]
    have hmul : homTwist (a * a⁻¹).toUntwist = a.toUntwist * (a⁻¹).toUntwist := by
      rw [Untwist.toUntwist_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    rw [hmul, mul_smul] at hprod
    have h1 : toPerm G (homTwist a.toUntwist)
        ((setTwist (X := X)).symm (homTwist (a⁻¹).toUntwist • x)) =
        toPerm G (homTwist a.toUntwist) x := by
      simp only [toPerm_apply]
      exact hprod.trans ha.symm
    have h2 := (toPerm G (homTwist a.toUntwist)).injective h1
    exact (Equiv.symm_apply_eq (setTwist (X := X))).mp h2

@[simp, grind =]
theorem mem_stabilizer {G : Type*} {X : Type*} [HomGroup G] [HomSet X] [HomMulAction G X]
    {x : X} {g : Untwist G} :
    g ∈ stabilizer G x ↔ homTwist g.toUntwist • x = setTwist x :=
  Iff.rfl

/-- `stabilizer G x` is the preimage of the ordinary `UntwistAction` stabilizer under
`Untwist.aut G`. -/
theorem stabilizer_eq_comap_untwistStabilizer (G : Type*) {X : Type*} [HomGroup G] [HomSet X]
    [HomMulAction G X] (x : X) :
    stabilizer G x =
      (@MulAction.stabilizer (Untwist G) X _ (UntwistAction G X) x).comap
        (Untwist.aut G).toMonoidHom := by
  ext u
  rw [mem_stabilizer, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
    @MulAction.mem_stabilizer_iff, untwistAction_smul, Untwist.toUntwist_aut,
    Equiv.symm_apply_eq]

/-- When `{g : G | homTwist g • x = setTwist x}` is invariant under `homTwist` and
`homTwist.symm`, it forms a `HomSubgroup G` whose untwisted subgroup is `stabilizer G x`. -/
@[expose] def stabilizerHomSubgroup (G : Type*) {X : Type*} [HomGroup G] [HomSet X]
    [HomMulAction G X] (x : X)
    (h : ∀ g : G, homTwist g • x = setTwist x ↔ homTwist (homTwist g) • x = setTwist x) :
    HomSubgroup G where
  carrier := {g : G | homTwist g • x = setTwist x}
  one_mem' := (stabilizer G x).one_mem
  mul_mem' {a b} ha hb := by
    change homTwist (a * b) • x = setTwist x
    rw [map_mul, mul_smul, (h b).mp hb, Equiv.symm_apply_apply, (h a).mp ha]
  inv_mem' {a} ha := (stabilizer G x).inv_mem (x := Untwist.ofUntwist a) ha
  homTwist_mem' {a} ha := (h a).mp ha
  homTwist_symm_mem' {a} ha := by
    change homTwist a • x = setTwist x at ha
    change homTwist (homTwist.symm a) • x = setTwist x
    apply (h (homTwist.symm a)).mpr
    simpa only [MulEquiv.apply_symm_apply] using ha

@[grind =]
theorem mem_stabilizerHomSubgroup {G : Type*} {X : Type*} [HomGroup G] [HomSet X]
    [HomMulAction G X] {x : X}
    {h : ∀ g : G, homTwist g • x = setTwist x ↔ homTwist (homTwist g) • x = setTwist x}
    {g : G} :
    g ∈ stabilizerHomSubgroup G x h ↔ homTwist g • x = setTwist x :=
  Iff.rfl

@[simp, grind =]
theorem untwistSubgroup_stabilizerHomSubgroup {G : Type*} {X : Type*} [HomGroup G] [HomSet X]
    [HomMulAction G X] (x : X)
    (h : ∀ g : G, homTwist g • x = setTwist x ↔ homTwist (homTwist g) • x = setTwist x) :
    (stabilizerHomSubgroup G x h).untwistSubgroup = stabilizer G x :=
  rfl

/-- For a finite `HomGroup G`, forward `homTwist`-invariance of `{g : G | homTwist g • x =
setTwist x}` automatically implies backward invariance, yielding `stabilizerHomSubgroup`. -/
@[expose] def stabilizerHomSubgroupOfFinite (G : Type*) {X : Type*} [HomGroup G] [HomSet X]
    [HomMulAction G X] [Finite G] (x : X)
    (h : ∀ g : G, homTwist g • x = setTwist x → homTwist (homTwist g) • x = setTwist x) :
    HomSubgroup G :=
  stabilizerHomSubgroup G x fun g ↦ by
    refine ⟨h g, fun htw ↦ ?_⟩
    let fwd : stabilizer G x → stabilizer G x :=
      fun u ↦ ⟨Untwist.aut G u.1, h u.1.toUntwist u.2⟩
    have hinj : Function.Injective fwd := fun u v huv ↦
      Subtype.ext ((Untwist.aut G).injective (congrArg Subtype.val huv))
    obtain ⟨u, hu⟩ := Finite.surjective_of_injective hinj ⟨Untwist.ofUntwist (homTwist g), htw⟩
    have hu_eq : homTwist u.1.toUntwist = homTwist g :=
      congrArg (fun w : stabilizer G x ↦ w.1.toUntwist) hu
    have hgu : u.1.toUntwist = g := homTwist.injective hu_eq
    exact hgu ▸ u.2

/-- When `homTwist = MulEquiv.refl G`, the Hom-stabilizer always exists as a `HomSubgroup G`. -/
theorem exists_stabilizerHomSubgroup_of_homTwist_eq_refl (G : Type*) {X : Type*} [HomGroup G]
    [HomSet X] [HomMulAction G X] (h : homTwist (G := G) = MulEquiv.refl G) (x : X) :
    ∃ K : HomSubgroup G, K.untwistSubgroup = stabilizer G x :=
  ⟨stabilizerHomSubgroup G x fun g ↦ by simp only [h, MulEquiv.refl_apply], rfl⟩

/-- The orbit equivalence relation on `X` induced by a `HomMulAction G X`. -/
@[expose] def orbitRel (G : Type*) (X : Type*) [HomGroup G] [HomSet X] [HomMulAction G X] :
    Setoid X :=
  @MulAction.orbitRel (Untwist G) X _ (UntwistAction G X)

/-- Characterization of the orbit equivalence relation `(orbitRel G X).r x y`. -/
theorem orbitRel_iff {G : Type*} {X : Type*} [HomGroup G] [HomSet X] [HomMulAction G X]
    {x y : X} :
    (orbitRel G X).r x y ↔ ∃ g : G, (setTwist (X := X)).symm (homTwist g • y) = x := by
  change x ∈ @MulAction.orbit (Untwist G) X (UntwistAction G X).toSMul y ↔ _
  rw [← orbit_eq_untwistOrbit, mem_orbit]
  exact exists_congr fun _ ↦ eq_comm

/-- Canonical bijection between left cosets `Untwist G ⧸ stabilizer G x` and `orbit G x`. -/
@[expose] noncomputable def orbitEquivQuotient (G : Type*) {X : Type*} [HomGroup G] [HomSet X]
    [HomMulAction G X] (x : X) :
    (Untwist G ⧸ stabilizer G x) ≃ orbit G x :=
  (Quotient.congr (Untwist.aut G).toEquiv fun a b ↦ by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    change a⁻¹ * b ∈ stabilizer G x ↔
      (Untwist.aut G a)⁻¹ * Untwist.aut G b ∈
        @MulAction.stabilizer (Untwist G) X _ (UntwistAction G X) x
    rw [stabilizer_eq_comap_untwistStabilizer, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
      map_mul, map_inv]).trans
    ((@MulAction.orbitEquivQuotientStabilizer (Untwist G) X _ (UntwistAction G X) x).symm.trans
      { toFun := fun y ↦ ⟨y.1, (orbit_eq_untwistOrbit G x).symm ▸ y.2⟩
        invFun := fun y ↦ ⟨y.1, orbit_eq_untwistOrbit G x ▸ y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })

@[simp, grind =]
theorem orbitEquivQuotient_mk {G : Type*} {X : Type*} [HomGroup G] [HomSet X] [HomMulAction G X]
    (x : X) (u : Untwist G) :
    orbitEquivQuotient G x (QuotientGroup.mk u) =
      ⟨(setTwist (X := X)).symm (homTwist u.toUntwist • x),
        ⟨u.toUntwist, rfl⟩⟩ :=
  Subtype.ext rfl

section Card

/-- **Orbit–Stabilizer Cardinality Identity for Hom-Group Actions**:
`Nat.card G = Nat.card (stabilizer G x) * Nat.card (orbit G x)`. -/
theorem natCard_stabilizer_mul_natCard_orbit (G : Type*) {X : Type*} [HomGroup G] [HomSet X]
    [HomMulAction G X] (x : X) :
    Nat.card G = Nat.card (stabilizer G x) * Nat.card (orbit G x) := by
  calc
    Nat.card G = Nat.card (Untwist G) := Nat.card_congr Untwist.equiv
    _ = Nat.card (Untwist G ⧸ stabilizer G x) * Nat.card (stabilizer G x) :=
        Subgroup.card_eq_card_quotient_mul_card_subgroup (stabilizer G x)
    _ = Nat.card (orbit G x) * Nat.card (stabilizer G x) := by
        rw [Nat.card_congr (orbitEquivQuotient G x)]
    _ = Nat.card (stabilizer G x) * Nat.card (orbit G x) := mul_comm _ _

/-- **Finite Orbit–Stabilizer Theorem for Hom-Group Actions**: for a finite `HomGroup G` acting
on a finite `HomSet X`,
`Fintype.card G = Fintype.card (stabilizer G x) * Fintype.card (orbit G x)`. -/
theorem card_stabilizer_mul_card_orbit (G : Type*) {X : Type*} [HomGroup G] [HomSet X]
    [HomMulAction G X] [Fintype G] (x : X) [Fintype (stabilizer G x)] [Fintype (orbit G x)] :
    Fintype.card G = Fintype.card (stabilizer G x) * Fintype.card (orbit G x) := by
  simpa only [Nat.card_eq_fintype_card] using natCard_stabilizer_mul_natCard_orbit G x

end Card

end OrbitStabilizer

end HomMulAction

end PaperLib
