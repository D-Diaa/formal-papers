module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.LinearAlgebra.Basis.Semilinear
public import TauCeti.RepresentationTheory.Pi.Basic

import TauCeti.LinearAlgebra.Trace.Semilinear

/-!
# Semilinear Representations of Monoids and Groups

Let `G` be a monoid acting by semiring endomorphisms on a semiring `A` over a base semiring `k`.
An `A`-semilinear representation of `G` on a `(k, A)`-bimodule `V` is a `k`-linear representation
`ρ : Representation k G V` satisfying the twisted scalar law `ρ g (a • v) = (g • a) • ρ g v` for
all `g : G`, `a : A`, and `v : V`. When `G` is a group, each `g : G` acts on `V` as a bundled
semilinear equivalence over `(MulSemiringAction.toRingEquiv G A g).toRingHom`, transporting
`A`-bases to `A`-bases and twisting `A`-linear endomorphism traces by `g`.

This module develops the core mixin predicate `Representation.IsSemilinear`, canonical
constructions (tautological semiring action representations, semilinear base change, scalar
extension, pullbacks, binary and indexed products), the complete lattice of `G`-stable
`A`-submodules with subrepresentations and quotients, and `A`-linear intertwining maps together
with kernel and range stability.

## Main declarations

* `Representation.IsSemilinear`: `Prop`-valued typeclass asserting `ρ g (a • v) = (g • a) • ρ g v`.
* `Representation.semilinearMap`: bundled `MulSemiringAction.toRingHom G A g`-semilinear
  endomorphism.
* `Representation.semilinearEquiv`: bundled semilinear automorphism for `[Group G]`.
* `Representation.basisMapSemilinear`: image of an `A`-basis under `ρ.semilinearEquiv A g`.
* `Representation.trace_eq_smul_trace_of_isSemilinear`: `tr(T') = g • tr(T)` when
  `T' (ρ g v) = ρ g (T v)`.
* `Representation.ofMulSemiringAction`: `k`-linear, `A`-semilinear representation of `G` on `A`.
* `Representation.semilinearBaseChange`: diagonal `A`-semilinear representation on `A ⊗[k] W`.
* `Representation.scalarExtension`: semilinear scalar extension `A ⊗[k] W` of a trivial `G`-module.
* `Representation.monoidInvariants`: `k`-submodule of `G`-fixed vectors over `[Semiring k]` and
  `[Monoid G]`, bridging `Representation.invariants`, `FixedPoints.subsemiring`, and
  `FixedPoints.subalgebra`.
* `Representation.isSemilinearIntertwining_baseChange`: `A`-linear functoriality of
  `semilinearBaseChange` via `LinearMap.baseChange`.
* `Representation.pi`: pointwise representation on an indexed product `∀ i, V i`.
* `Representation.IsSemilinearSubmodule`: `G`-stability predicate on `Submodule A V`.
* `Representation.semilinearSubrep`, `Representation.semilinearQuotient`,
  `Representation.eq_semilinearQuotient_of_mk`: restricted and unique quotient semilinear
  representations.
* `Representation.IsSemilinearIntertwining`, `Representation.semilinearIntertwiningSubmodule`,
  `Representation.semilinearEndSubsemiring`, `Representation.semilinearEndSubring`:
  `A`-linear `G`-equivariant maps, their `k`-submodule, and the intertwining endomorphism
  subsemiring and subring.
-/

public section

open scoped TensorProduct

namespace RingEquiv

/-- The forward and inverse ring homomorphisms `e.toRingHom` and `e.symm.toRingHom` of a ring
equivalence `e : R ≃+* S` form a `RingHomInvPair`. -/
instance instRingHomInvPairToRingHom {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) :
    RingHomInvPair e.toRingHom e.symm.toRingHom :=
  ⟨e.symm_toRingHom_comp_toRingHom, e.toRingHom_comp_symm_toRingHom⟩

/-- Symmetric `RingHomInvPair` for `e.symm.toRingHom` and `e.toRingHom` at `implicit`
transparency. -/
instance instRingHomInvPairSymmToRingHom {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) :
    RingHomInvPair e.symm.toRingHom e.toRingHom :=
  ⟨e.toRingHom_comp_symm_toRingHom, e.symm_toRingHom_comp_toRingHom⟩

end RingEquiv

namespace MulSemiringAction

section CompTypeclasses

variable {G A : Type*} [Monoid G] [Semiring A] [MulSemiringAction G A]

/-- The ring homomorphism attached to `(1 : G)` is the identity ring homomorphism on `A`. -/
instance instRingHomIdToRingHomOne : RingHomId (MulSemiringAction.toRingHom G A 1) where
  eq_id := by ext a; simp

/-- Composition of `MulSemiringAction.toRingHom` for `g` and `h` yields the ring homomorphism
for `g * h`. -/
instance instRingHomCompTripleToRingHom (g h : G) :
    RingHomCompTriple (MulSemiringAction.toRingHom G A h)
      (MulSemiringAction.toRingHom G A g)
      (MulSemiringAction.toRingHom G A (g * h)) where
  comp_eq := by ext a; simp [mul_smul]

end CompTypeclasses

end MulSemiringAction

namespace Representation

/-! ### 1. Semilinear representations, bundled semilinear maps, dimension, and trace -/

section IsSemilinearMonoid

variable {k G V : Type*} [Semiring k] [Monoid G] [AddCommMonoid V] [Module k V]

/-- Mixin predicate asserting that a `k`-linear representation `ρ` of a monoid `G` on `V` acts
`A`-semilinearly with respect to a multiplicative semiring action of `G` on `A`, meaning
`ρ g (a • v) = (g • a) • ρ g v` for all `g : G`, `a : A`, and `v : V`. -/
class IsSemilinear (A : Type*) [Semiring A] [MulSemiringAction G A] [Module A V]
    (ρ : Representation k G V) : Prop where
  /-- Monoid elements act semilinearly with respect to the scalar action of `G` on `A`. -/
  apply_smul (g : G) (a : A) (v : V) : ρ g (a • v) = (g • a) • ρ g v

variable (A : Type*) [Semiring A] [MulSemiringAction G A] [Module A V]

/-- Pointwise characterization of `Representation.IsSemilinear`. -/
@[simp, grind =]
theorem isSemilinear_iff (ρ : Representation k G V) :
    ρ.IsSemilinear A ↔ ∀ (g : G) (a : A) (v : V), ρ g (a • v) = (g • a) • ρ g v :=
  ⟨fun h ↦ h.apply_smul, fun h ↦ ⟨h⟩⟩

/-- Explicit scalar-twist identity `ρ g (a • v) = (g • a) • ρ g v` for an `A`-semilinear
representation `ρ`. -/
theorem apply_smul_of_isSemilinear (ρ : Representation k G V) [ρ.IsSemilinear A]
    (g : G) (a : A) (v : V) : ρ g (a • v) = (g • a) • ρ g v :=
  IsSemilinear.apply_smul g a v

/-- Bundled `MulSemiringAction.toRingHom G A g`-semilinear endomorphism of `V` given by the action
of `g : G` in an `A`-semilinear representation `ρ`. -/
def semilinearMap (ρ : Representation k G V) [ρ.IsSemilinear A] (g : G) :
    V →ₛₗ[MulSemiringAction.toRingHom G A g] V where
  toFun := ρ g
  map_add' := map_add (ρ g)
  map_smul' a v := IsSemilinear.apply_smul g a v

/-- Definitional expansion of `Representation.semilinearMap`. -/
theorem semilinearMap_def (ρ : Representation k G V) [ρ.IsSemilinear A] (g : G) :
    ρ.semilinearMap A g =
      { toFun := ρ g
        map_add' := map_add (ρ g)
        map_smul' := fun a v ↦ IsSemilinear.apply_smul g a v } :=
  (rfl)

/-- Evaluation formula for `Representation.semilinearMap`. -/
@[simp, grind =]
theorem semilinearMap_apply (ρ : Representation k G V) [ρ.IsSemilinear A] (g : G) (v : V) :
    ρ.semilinearMap A g v = ρ g v :=
  (rfl)

/-- Underlying function of `Representation.semilinearMap ρ A g`. -/
@[simp]
theorem coe_semilinearMap (ρ : Representation k G V) [ρ.IsSemilinear A] (g : G) :
    ⇑(ρ.semilinearMap A g) = ρ g :=
  (rfl)

/-- At the identity `1 : G`, `ρ.semilinearMap A 1` has underlying additive endomorphism `id`. -/
theorem semilinearMap_one (ρ : Representation k G V) [ρ.IsSemilinear A] :
    (ρ.semilinearMap A (1 : G)).toAddMonoidHom = AddMonoidHom.id V := by
  ext v
  simp

/-- Pointwise identity law `ρ.semilinearMap A 1 v = v`. -/
theorem semilinearMap_one_apply (ρ : Representation k G V) [ρ.IsSemilinear A] (v : V) :
    ρ.semilinearMap A (1 : G) v = v := by
  simp

/-- Semilinear endomorphisms compose with monoid multiplication:
`ρ.semilinearMap A (g * h) = (ρ.semilinearMap A g).comp (ρ.semilinearMap A h)`. -/
theorem semilinearMap_mul (ρ : Representation k G V) [ρ.IsSemilinear A] (g h : G) :
    ρ.semilinearMap A (g * h) = (ρ.semilinearMap A g).comp (ρ.semilinearMap A h) := by
  ext v
  simp

end IsSemilinearMonoid

section IsSemilinearGroup

variable {k G V : Type*} [Semiring k] [Group G] [AddCommMonoid V] [Module k V]
variable (A : Type*) [Semiring A] [MulSemiringAction G A] [Module A V]

/-- Bundled semilinear equivalence of `V` over `(MulSemiringAction.toRingEquiv G A g).toRingHom`
induced by `g : G` for a group representation `ρ` satisfying `ρ.IsSemilinear A`. -/
def semilinearEquiv (ρ : Representation k G V) [ρ.IsSemilinear A] (g : G) :
    V ≃ₛₗ[(MulSemiringAction.toRingEquiv G A g).toRingHom] V where
  toFun := ρ g
  invFun := ρ g⁻¹
  left_inv := ρ.inv_self_apply g
  right_inv := ρ.self_inv_apply g
  map_add' := map_add (ρ g)
  map_smul' a v := IsSemilinear.apply_smul g a v

/-- Definitional expansion of `Representation.semilinearEquiv`. -/
theorem semilinearEquiv_def (ρ : Representation k G V) [ρ.IsSemilinear A] (g : G) :
    ρ.semilinearEquiv A g =
      { toFun := ρ g
        invFun := ρ g⁻¹
        left_inv := ρ.inv_self_apply g
        right_inv := ρ.self_inv_apply g
        map_add' := map_add (ρ g)
        map_smul' := fun a v ↦ IsSemilinear.apply_smul g a v } :=
  (rfl)

/-- Evaluation formula for `Representation.semilinearEquiv`. -/
@[simp, grind =]
theorem semilinearEquiv_apply (ρ : Representation k G V) [ρ.IsSemilinear A] (g : G) (v : V) :
    ρ.semilinearEquiv A g v = ρ g v :=
  (rfl)

/-- Inverse evaluation formula for `Representation.semilinearEquiv`. -/
@[simp, grind =]
theorem semilinearEquiv_symm_apply (ρ : Representation k G V) [ρ.IsSemilinear A] (g : G) (v : V) :
    (ρ.semilinearEquiv A g).symm v = ρ g⁻¹ v :=
  (rfl)

/-- At `1 : G`, `ρ.semilinearEquiv A 1` has underlying equivalence `Equiv.refl V`. -/
theorem semilinearEquiv_one (ρ : Representation k G V) [ρ.IsSemilinear A] :
    (ρ.semilinearEquiv A (1 : G)).toEquiv = _root_.Equiv.refl V := by
  ext v
  change ρ 1 v = v
  simp

/-- Under group multiplication, `ρ.semilinearEquiv A (g * h)` composes the underlying equivalences
of `h` and `g`. -/
theorem semilinearEquiv_mul (ρ : Representation k G V) [ρ.IsSemilinear A] (g h : G) :
    (ρ.semilinearEquiv A (g * h)).toEquiv =
      (ρ.semilinearEquiv A h).toEquiv.trans (ρ.semilinearEquiv A g).toEquiv := by
  ext v
  change ρ (g * h) v = ρ g (ρ h v)
  simp

/-- Image of an `A`-basis `b` of `V` under the semilinear automorphism `ρ.semilinearEquiv A g`. -/
noncomputable def basisMapSemilinear {ι : Type*} (ρ : Representation k G V) [ρ.IsSemilinear A]
    (b : Module.Basis ι A V) (g : G) : Module.Basis ι A V :=
  b.mapₛₗ (ρ.semilinearEquiv A g)

/-- Definitional expansion of `Representation.basisMapSemilinear`. -/
theorem basisMapSemilinear_def {ι : Type*} (ρ : Representation k G V) [ρ.IsSemilinear A]
    (b : Module.Basis ι A V) (g : G) :
    ρ.basisMapSemilinear A b g = b.mapₛₗ (ρ.semilinearEquiv A g) :=
  (rfl)

/-- Basis-vector evaluation formula for `Representation.basisMapSemilinear`. -/
@[simp, grind =]
theorem basisMapSemilinear_apply {ι : Type*} (ρ : Representation k G V) [ρ.IsSemilinear A]
    (b : Module.Basis ι A V) (g : G) (i : ι) :
    ρ.basisMapSemilinear A b g i = ρ g (b i) := by
  rw [basisMapSemilinear_def, Module.Basis.mapₛₗ_apply, semilinearEquiv_apply]

end IsSemilinearGroup

section Trace

variable {k G A V : Type*} [Semiring k] [CommRing A] [Group G] [MulSemiringAction G A]
  [AddCommGroup V] [Module k V] [Module A V] [Module.Free A V] [Module.Finite A V]

/-- If `A`-linear endomorphisms `T` and `T'` of a finite free `A`-module `V` carrying an
`A`-semilinear `G`-representation `ρ` satisfy `T' (ρ g v) = ρ g (T v)` for all `v : V`, then
`tr(T') = g • tr(T)`. -/
theorem trace_eq_smul_trace_of_isSemilinear (ρ : Representation k G V) [ρ.IsSemilinear A]
    (g : G) {T T' : V →ₗ[A] V} (h : ∀ v : V, T' (ρ g v) = ρ g (T v)) :
    LinearMap.trace A V T' = g • LinearMap.trace A V T :=
  LinearEquiv.trace_eq_map_trace (ρ.semilinearEquiv A g) h

end Trace

/-! ### 2. Canonical constructions and closure properties -/

section OfMulSemiringAction

variable (k G A : Type*) [CommSemiring k] [Semiring A] [Algebra k A]
  [Monoid G] [MulSemiringAction G A] [SMulCommClass G k A]

/-- The canonical `k`-linear representation of `G` on `A` induced by a `k`-compatible
`MulSemiringAction G A`, sending `g` to `(MulSemiringAction.toAlgHom k A g).toLinearMap`. -/
def ofMulSemiringAction : Representation k G A where
  toFun g := (MulSemiringAction.toAlgHom k A g).toLinearMap
  map_one' := by ext a; exact one_smul G a
  map_mul' g h := by ext a; exact mul_smul g h a

/-- Definitional expansion of `Representation.ofMulSemiringAction`. -/
theorem ofMulSemiringAction_def (g : G) :
    ofMulSemiringAction k G A g = (MulSemiringAction.toAlgHom k A g).toLinearMap :=
  (rfl)

/-- Evaluation formula for `Representation.ofMulSemiringAction`. -/
@[simp, grind =]
theorem ofMulSemiringAction_apply (g : G) (a : A) :
    ofMulSemiringAction k G A g a = g • a :=
  (rfl)

/-- `ofMulSemiringAction k G A` is `A`-semilinear with respect to left multiplication of `A` on
itself. -/
instance instIsSemilinearOfMulSemiringAction : (ofMulSemiringAction k G A).IsSemilinear A where
  apply_smul g a b := by simp [smul_eq_mul]

end OfMulSemiringAction

section MonoidInvariants

variable {k G V : Type*} [Semiring k] [Monoid G] [AddCommMonoid V] [Module k V]

/-- The `k`-submodule of `G`-fixed vectors `{v : V | ∀ g : G, ρ g v = v}` of a `k`-linear monoid
representation `ρ : Representation k G V`, defined at natural `[Semiring k] [Monoid G]
[AddCommMonoid V]` generality. -/
def monoidInvariants (ρ : Representation k G V) : Submodule k V where
  carrier := Set.ofPred fun v ↦ ∀ g : G, ρ g v = v
  zero_mem' g := map_zero (ρ g)
  add_mem' hv hw g := by rw [map_add, hv g, hw g]
  smul_mem' r v hv g := by rw [map_smul, hv g]

/-- Underlying set characterization of `Representation.monoidInvariants`. -/
theorem monoidInvariants_def (ρ : Representation k G V) :
    (ρ.monoidInvariants : Set V) = Set.ofPred fun v ↦ ∀ g : G, ρ g v = v :=
  (rfl)

/-- Membership characterization for `Representation.monoidInvariants`. -/
@[simp, grind =]
theorem mem_monoidInvariants (ρ : Representation k G V) (v : V) :
    v ∈ ρ.monoidInvariants ↔ ∀ g : G, ρ g v = v :=
  Iff.rfl

end MonoidInvariants

section MonoidInvariantsEqGroup

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- Over `[CommRing k] [Group G] [AddCommGroup V]`, `ρ.monoidInvariants` agrees with Mathlib's
`ρ.invariants`. -/
@[simp]
theorem monoidInvariants_eq_invariants (ρ : Representation k G V) :
    ρ.monoidInvariants = ρ.invariants :=
  (rfl)

end MonoidInvariantsEqGroup

section OfMulSemiringActionInvariants

variable (k G A : Type*) [CommSemiring k] [Semiring A] [Algebra k A]
  [Monoid G] [MulSemiringAction G A] [SMulCommClass G k A]

variable {k G A} in
/-- Membership characterization for `(ofMulSemiringAction k G A).monoidInvariants`. -/
theorem mem_monoidInvariants_ofMulSemiringAction_iff (a : A) :
    a ∈ (ofMulSemiringAction k G A).monoidInvariants ↔ ∀ g : G, g • a = a :=
  Iff.rfl

/-- As a `k`-submodule of `A`, `(ofMulSemiringAction k G A).monoidInvariants` coincides with the
fixed `k`-subalgebra `FixedPoints.subalgebra k A G`. -/
theorem monoidInvariants_ofMulSemiringAction_eq_toSubmodule :
    (ofMulSemiringAction k G A).monoidInvariants =
      Subalgebra.toSubmodule (FixedPoints.subalgebra k A G) :=
  (rfl)

/-- As a subset of `A`, `(ofMulSemiringAction k G A).monoidInvariants` coincides with the fixed
subsemiring `FixedPoints.subsemiring A G` (`MulAction.fixedPoints G A`). -/
theorem coe_monoidInvariants_ofMulSemiringAction :
    ((ofMulSemiringAction k G A).monoidInvariants : Set A) =
      (FixedPoints.subsemiring A G : Set A) :=
  (rfl)

end OfMulSemiringActionInvariants

section OfMulSemiringActionGroupInvariants

variable {k G A : Type*} [CommRing k] [Ring A] [Algebra k A]
  [Group G] [MulSemiringAction G A] [SMulCommClass G k A]

/-- Membership characterization for `(ofMulSemiringAction k G A).invariants`. -/
theorem mem_invariants_ofMulSemiringAction_iff (a : A) :
    a ∈ (ofMulSemiringAction k G A).invariants ↔ ∀ g : G, g • a = a :=
  Iff.rfl

/-- Over rings and groups, `(ofMulSemiringAction k G A).invariants` coincides with
`Subalgebra.toSubmodule (FixedPoints.subalgebra k A G)`. -/
theorem invariants_ofMulSemiringAction_eq_toSubmodule :
    (ofMulSemiringAction k G A).invariants =
      Subalgebra.toSubmodule (FixedPoints.subalgebra k A G) :=
  (rfl)

end OfMulSemiringActionGroupInvariants

section BaseChange

variable {k G W : Type*} (A : Type*) [CommSemiring k] [Semiring A] [Algebra k A]
  [Monoid G] [MulSemiringAction G A] [SMulCommClass G k A] [AddCommMonoid W] [Module k W]

/-- Semilinear base change of a `k`-linear representation `σ : Representation k G W` to `A ⊗[k] W`,
with `G` acting diagonally via `g • a ⊗ₜ σ g w`. -/
noncomputable def semilinearBaseChange (σ : Representation k G W) :
    Representation k G (A ⊗[k] W) where
  toFun g := TensorProduct.map (MulSemiringAction.toAlgHom k A g).toLinearMap (σ g)
  map_one' := TensorProduct.ext' fun a w ↦ by simp
  map_mul' g h := TensorProduct.ext' fun a w ↦ by simp [mul_smul]

/-- Definitional expansion of `Representation.semilinearBaseChange`. -/
theorem semilinearBaseChange_def (σ : Representation k G W) (g : G) :
    σ.semilinearBaseChange A g =
      TensorProduct.map (MulSemiringAction.toAlgHom k A g).toLinearMap (σ g) :=
  (rfl)

/-- Action of `Representation.semilinearBaseChange` on a pure tensor `a ⊗ₜ[k] w`. -/
@[simp, grind =]
theorem semilinearBaseChange_tmul (σ : Representation k G W) (g : G) (a : A) (w : W) :
    σ.semilinearBaseChange A g (a ⊗ₜ[k] w) = (g • a) ⊗ₜ[k] σ g w :=
  (rfl)

/-- `σ.semilinearBaseChange A` is `A`-semilinear with respect to the left `A`-module structure on
`A ⊗[k] W`. -/
instance instIsSemilinearSemilinearBaseChange (σ : Representation k G W) :
    (σ.semilinearBaseChange A).IsSemilinear A where
  apply_smul g a x := by
    induction x using TensorProduct.inductionOn with
    | tmul b w => simp [TensorProduct.smul_tmul', smul_eq_mul]
    | add x y hx hy => simp [smul_add, hx, hy]

end BaseChange

section ScalarExtension

variable (k G A W : Type*) [CommSemiring k] [Semiring A] [Algebra k A]
  [Monoid G] [MulSemiringAction G A] [SMulCommClass G k A] [AddCommMonoid W] [Module k W]

/-- Semilinear scalar extension of a `k`-module `W` to `A ⊗[k] W`, where `G` acts solely on the
left tensor factor `A` via `g ↦ (a ⊗ₜ w ↦ (g • a) ⊗ₜ w)`. -/
noncomputable def scalarExtension : Representation k G (A ⊗[k] W) :=
  semilinearBaseChange A (Representation.trivial k G W)

/-- Definitional expansion of `Representation.scalarExtension`. -/
theorem scalarExtension_def :
    scalarExtension k G A W = semilinearBaseChange A (Representation.trivial k G W) :=
  (rfl)

variable {k G A W} in
/-- Action of `Representation.scalarExtension` on a pure tensor `a ⊗ₜ[k] w`. -/
@[simp, grind =]
theorem scalarExtension_tmul (g : G) (a : A) (w : W) :
    scalarExtension k G A W g (a ⊗ₜ[k] w) = (g • a) ⊗ₜ[k] w := by
  rw [scalarExtension_def, semilinearBaseChange_tmul, trivial_apply]

/-- `scalarExtension k G A W` is `A`-semilinear on `A ⊗[k] W`. -/
instance instIsSemilinearScalarExtension : (scalarExtension k G A W).IsSemilinear A where
  apply_smul g a x := by
    rw [scalarExtension_def]
    exact IsSemilinear.apply_smul g a x

end ScalarExtension

section Closure

variable {k G H A : Type*} [Semiring k] [Semiring A] [Monoid G] [Monoid H]
  [MulSemiringAction G A]

/-- Pullback of `IsSemilinear` along a monoid homomorphism `φ : H →* G` compatible with a
`MulSemiringAction H A`. -/
theorem IsSemilinear.comp {V : Type*} [AddCommMonoid V] [Module k V] [Module A V]
    [MulSemiringAction H A] (ρ : Representation k G V) [ρ.IsSemilinear A] (φ : H →* G)
    (hφ : ∀ (h : H) (a : A), h • a = φ h • a) :
    IsSemilinear A (ρ.comp φ : Representation k H V) where
  apply_smul h a v := by simp [hφ h a, IsSemilinear.apply_smul]

/-- Restricting an `A`-semilinear representation of `G` to a submonoid `S : Submonoid G`
preserves `A`-semilinearity. -/
instance instIsSemilinearCompSubmonoid {V : Type*} [AddCommMonoid V] [Module k V] [Module A V]
    (ρ : Representation k G V) [ρ.IsSemilinear A] (S : Submonoid G) :
    IsSemilinear A (ρ.comp S.subtype : Representation k S V) :=
  IsSemilinear.comp ρ S.subtype fun _ _ ↦ rfl

/-- The binary product `ρ₁.prod ρ₂` of two `A`-semilinear representations is `A`-semilinear. -/
instance instIsSemilinearProd {V₁ V₂ : Type*} [AddCommMonoid V₁] [Module k V₁] [Module A V₁]
    [AddCommMonoid V₂] [Module k V₂] [Module A V₂]
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] :
    IsSemilinear A (ρ₁.prod ρ₂) where
  apply_smul g a x := Prod.ext (IsSemilinear.apply_smul g a x.1) (IsSemilinear.apply_smul g a x.2)

/-- An indexed product `Representation.pi ρ` of `A`-semilinear representations is `A`-semilinear. -/
instance instIsSemilinearPi {ι : Type*} {V : ι → Type*} [(i : ι) → AddCommMonoid (V i)]
    [(i : ι) → Module k (V i)] [(i : ι) → Module A (V i)]
    (ρ : (i : ι) → Representation k G (V i)) [∀ i, (ρ i).IsSemilinear A] :
    (pi ρ).IsSemilinear A where
  apply_smul g a f := funext fun i ↦ by
    simp only [pi_apply, Pi.smul_apply, IsSemilinear.apply_smul]

end Closure

section ClosureGroup

variable {k G A V : Type*} [Semiring k] [Semiring A] [Group G] [MulSemiringAction G A]
  [AddCommMonoid V] [Module k V] [Module A V]

/-- Restricting an `A`-semilinear group representation of `G` to a subgroup `S : Subgroup G`
preserves `A`-semilinearity. -/
instance instIsSemilinearCompSubgroup (ρ : Representation k G V) [IsSemilinear A ρ]
    (S : Subgroup G) : IsSemilinear A (ρ.comp S.subtype : Representation k S V) :=
  IsSemilinear.comp ρ S.subtype fun _ _ ↦ rfl

end ClosureGroup

/-! ### 3. `G`-stable `A`-submodules, subrepresentations, quotients, and intertwiners -/

section Submodules

variable {k G A V : Type*} [Semiring k] [Semiring A] [Monoid G]
  [AddCommMonoid V] [Module k V] [Module A V]

/-- Predicate asserting that an `A`-submodule `U : Submodule A V` is stable under the action of
`ρ : Representation k G V`. -/
def IsSemilinearSubmodule (ρ : Representation k G V) (U : Submodule A V) : Prop :=
  ∀ (g : G), ∀ v ∈ U, ρ g v ∈ U

/-- Definitional expansion of `Representation.isSemilinearSubmodule`. -/
theorem isSemilinearSubmodule_def (ρ : Representation k G V) (U : Submodule A V) :
    ρ.IsSemilinearSubmodule U = ∀ (g : G), ∀ v ∈ U, ρ g v ∈ U :=
  (rfl)

/-- Membership characterization of `Representation.IsSemilinearSubmodule`. -/
@[simp, grind =]
theorem isSemilinearSubmodule_iff (ρ : Representation k G V) (U : Submodule A V) :
    ρ.IsSemilinearSubmodule U ↔ ∀ (g : G), ∀ v ∈ U, ρ g v ∈ U :=
  Iff.rfl

/-- The bottom submodule `⊥` is `G`-stable for any representation `ρ`. -/
theorem isSemilinearSubmodule_bot (ρ : Representation k G V) :
    ρ.IsSemilinearSubmodule (⊥ : Submodule A V) := by
  intro g v hv
  rw [Submodule.mem_bot] at hv ⊢
  simp [hv]

/-- The top submodule `⊤` is `G`-stable for any representation `ρ`. -/
theorem isSemilinearSubmodule_top (ρ : Representation k G V) :
    ρ.IsSemilinearSubmodule (⊤ : Submodule A V) :=
  fun _ _ _ ↦ Submodule.mem_top

/-- Binary supremum of `G`-stable `A`-submodules is `G`-stable. -/
theorem IsSemilinearSubmodule.sup {ρ : Representation k G V} {U₁ U₂ : Submodule A V}
    (h₁ : ρ.IsSemilinearSubmodule U₁) (h₂ : ρ.IsSemilinearSubmodule U₂) :
    ρ.IsSemilinearSubmodule (U₁ ⊔ U₂) := by
  intro g v hv
  rcases Submodule.mem_sup.mp hv with ⟨x, hx, y, hy, rfl⟩
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨ρ g x, h₁ g x hx, ρ g y, h₂ g y hy, rfl⟩

/-- Binary infimum of `G`-stable `A`-submodules is `G`-stable. -/
theorem IsSemilinearSubmodule.inf {ρ : Representation k G V} {U₁ U₂ : Submodule A V}
    (h₁ : ρ.IsSemilinearSubmodule U₁) (h₂ : ρ.IsSemilinearSubmodule U₂) :
    ρ.IsSemilinearSubmodule (U₁ ⊓ U₂) :=
  fun g v hv ↦ ⟨h₁ g v hv.1, h₂ g v hv.2⟩

/-- Indexed supremum of `G`-stable `A`-submodules is `G`-stable. -/
theorem isSemilinearSubmodule_iSup {ι : Sort*} {ρ : Representation k G V}
    {U : ι → Submodule A V} (hU : ∀ i, ρ.IsSemilinearSubmodule (U i)) :
    ρ.IsSemilinearSubmodule (⨆ i, U i) := by
  intro g v hv
  refine Submodule.iSup_induction U (motive := fun x ↦ ρ g x ∈ ⨆ i, U i) hv ?_ ?_ ?_
  · exact fun i x hx ↦ Submodule.mem_iSup_of_mem i (hU i g x hx)
  · simp
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy

/-- Supremum of a set of `G`-stable `A`-submodules is `G`-stable. -/
theorem isSemilinearSubmodule_sSup {ρ : Representation k G V} {S : Set (Submodule A V)}
    (hS : ∀ U ∈ S, ρ.IsSemilinearSubmodule U) :
    ρ.IsSemilinearSubmodule (sSup S) := by
  rw [sSup_eq_iSup]
  exact isSemilinearSubmodule_iSup fun U ↦ isSemilinearSubmodule_iSup fun hU ↦ hS U hU

/-- Indexed infimum of `G`-stable `A`-submodules is `G`-stable. -/
theorem isSemilinearSubmodule_iInf {ι : Sort*} {ρ : Representation k G V}
    {U : ι → Submodule A V} (hU : ∀ i, ρ.IsSemilinearSubmodule (U i)) :
    ρ.IsSemilinearSubmodule (⨅ i, U i) := by
  intro g v hv
  rw [Submodule.mem_iInf] at hv ⊢
  exact fun i ↦ hU i g v (hv i)

/-- Infimum of a set of `G`-stable `A`-submodules is `G`-stable. -/
theorem isSemilinearSubmodule_sInf {ρ : Representation k G V} {S : Set (Submodule A V)}
    (hS : ∀ U ∈ S, ρ.IsSemilinearSubmodule U) :
    ρ.IsSemilinearSubmodule (sInf S) := by
  intro g v hv
  rw [Submodule.mem_sInf] at hv ⊢
  exact fun U hU ↦ hS U hU g v (hv U hU)

/-- For an `A`-semilinear representation `ρ`, the `A`-span of any `G`-invariant subset `s : Set V`
is a `G`-stable `A`-submodule. -/
theorem isSemilinearSubmodule_span [MulSemiringAction G A] (ρ : Representation k G V)
    [ρ.IsSemilinear A] {s : Set V} (hs : ∀ g : G, ∀ v ∈ s, ρ g v ∈ Submodule.span A s) :
    ρ.IsSemilinearSubmodule (Submodule.span A s) := by
  intro g v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact hs g x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [IsSemilinear.apply_smul]
    exact Submodule.smul_mem _ (g • a) hx

/-- Restriction of `ρ : Representation k G V` to a `G`-stable `A`-submodule `U`. -/
def semilinearSubrep [SMul k A] [IsScalarTower k A V] (ρ : Representation k G V)
    {U : Submodule A V} (hU : ρ.IsSemilinearSubmodule U) :
    Representation k G U where
  toFun g :=
    { toFun := fun v ↦ ⟨ρ g v.1, hU g v.1 v.2⟩
      map_add' := fun v w ↦ Subtype.ext (map_add (ρ g) v.1 w.1)
      map_smul' := fun r v ↦ Subtype.ext (map_smul (ρ g) r v.1) }
  map_one' := by ext v; simp
  map_mul' g h := by ext v; simp

/-- Definitional expansion of `Representation.semilinearSubrep`. -/
theorem semilinearSubrep_def [SMul k A] [IsScalarTower k A V] (ρ : Representation k G V)
    {U : Submodule A V} (hU : ρ.IsSemilinearSubmodule U) (g : G) (v : U) :
    ρ.semilinearSubrep hU g v = ⟨ρ g v.1, isSemilinearSubmodule_iff _ _ |>.mp hU g v.1 v.2⟩ :=
  (rfl)

/-- Coercion formula for `Representation.semilinearSubrep`. -/
@[simp, grind =]
theorem coe_semilinearSubrep_apply [SMul k A] [IsScalarTower k A V] (ρ : Representation k G V)
    {U : Submodule A V} (hU : ρ.IsSemilinearSubmodule U) (g : G) (v : U) :
    (ρ.semilinearSubrep hU g v : V) = ρ g v.1 :=
  (rfl)

/-- The subrepresentation on a `G`-stable `A`-submodule inherits `A`-semilinearity. -/
instance instIsSemilinearSemilinearSubrep [MulSemiringAction G A] [SMul k A] [IsScalarTower k A V]
    (ρ : Representation k G V) [ρ.IsSemilinear A] {U : Submodule A V}
    (hU : ρ.IsSemilinearSubmodule U) :
    (ρ.semilinearSubrep hU).IsSemilinear A where
  apply_smul g a v := Subtype.ext (IsSemilinear.apply_smul g a v.1)

end Submodules

section SpanMonoidInvariants

variable {k G A V : Type*} [Semiring k] [Semiring A] [Monoid G] [MulSemiringAction G A]
  [AddCommMonoid V] [Module k V] [Module A V]

/-- Over arbitrary semirings and monoids, the `A`-submodule spanned by `ρ.monoidInvariants` is
`G`-stable whenever `ρ` is `A`-semilinear. -/
theorem isSemilinearSubmodule_span_monoidInvariants (ρ : Representation k G V)
    [ρ.IsSemilinear A] :
    ρ.IsSemilinearSubmodule (Submodule.span A (ρ.monoidInvariants : Set V)) :=
  isSemilinearSubmodule_span ρ fun g v hv ↦ by
    rw [SetLike.mem_coe, mem_monoidInvariants] at hv
    rw [hv g]
    exact Submodule.subset_span hv

end SpanMonoidInvariants

section SpanInvariants

variable {k G A V : Type*} [CommRing k] [Semiring A] [Group G] [MulSemiringAction G A]
  [AddCommGroup V] [Module k V] [Module A V]

/-- The `A`-submodule spanned by `ρ.invariants` is `G`-stable whenever `ρ` is `A`-semilinear. -/
theorem isSemilinearSubmodule_span_invariants (ρ : Representation k G V) [ρ.IsSemilinear A] :
    ρ.IsSemilinearSubmodule (Submodule.span A (ρ.invariants : Set V)) :=
  isSemilinearSubmodule_span_monoidInvariants ρ

end SpanInvariants

section Quotient

variable {k G A V : Type*} [Ring k] [Ring A] [Monoid G] [AddCommGroup V]
  [Module k V] [Module A V] [SMul k A] [IsScalarTower k A V]

/-- Quotient representation of `G` on `V ⧸ U` induced by a `G`-stable `A`-submodule `U`. -/
def semilinearQuotient (ρ : Representation k G V) {U : Submodule A V}
    (hU : ρ.IsSemilinearSubmodule U) :
    Representation k G (V ⧸ U) where
  toFun g :=
    (Submodule.Quotient.restrictScalarsEquiv k U).toLinearMap ∘ₗ
      Submodule.mapQ (U.restrictScalars k) (U.restrictScalars k) (ρ g)
        (fun _ hv ↦ (isSemilinearSubmodule_iff _ _).mp hU g _ hv) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv k U).symm.toLinearMap
  map_one' := by
    ext x
    induction x using Submodule.Quotient.induction_on with
    | _ v => simp
  map_mul' g h := by
    ext x
    induction x using Submodule.Quotient.induction_on with
    | _ v =>
      change Submodule.Quotient.mk (ρ (g * h) v) = Submodule.Quotient.mk (ρ g (ρ h v))
      rw [map_mul, mul_apply_eq_comp]

/-- Definitional expansion of `Representation.semilinearQuotient`. -/
theorem semilinearQuotient_def (ρ : Representation k G V) {U : Submodule A V}
    (hU : ρ.IsSemilinearSubmodule U) (g : G) :
    ρ.semilinearQuotient hU g =
      (Submodule.Quotient.restrictScalarsEquiv k U).toLinearMap ∘ₗ
        Submodule.mapQ (U.restrictScalars k) (U.restrictScalars k) (ρ g)
          (fun _ hv ↦ (isSemilinearSubmodule_iff _ _).mp hU g _ hv) ∘ₗ
        (Submodule.Quotient.restrictScalarsEquiv k U).symm.toLinearMap :=
  (rfl)

/-- Action of `Representation.semilinearQuotient` on a quotient class `Submodule.Quotient.mk v`. -/
@[simp, grind =]
theorem semilinearQuotient_mk (ρ : Representation k G V) {U : Submodule A V}
    (hU : ρ.IsSemilinearSubmodule U) (g : G) (v : V) :
    ρ.semilinearQuotient hU g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ g v) :=
  (rfl)

/-- Uniqueness of the quotient representation on `V ⧸ U`: any `k`-linear representation `σ` of `G`
on `V ⧸ U` satisfying `σ g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ g v)` for all
`g : G` and `v : V` equals `ρ.semilinearQuotient hU`. -/
theorem eq_semilinearQuotient_of_mk {ρ : Representation k G V} {U : Submodule A V}
    (hU : ρ.IsSemilinearSubmodule U) {σ : Representation k G (V ⧸ U)}
    (hσ : ∀ (g : G) (v : V), σ g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ g v)) :
    σ = ρ.semilinearQuotient hU := by
  ext g x
  induction x using Submodule.Quotient.induction_on with
  | _ v => rw [hσ g v, semilinearQuotient_mk]

/-- The quotient representation on `V ⧸ U` inherits `A`-semilinearity from `ρ`. -/
instance instIsSemilinearSemilinearQuotient [MulSemiringAction G A] (ρ : Representation k G V)
    [ρ.IsSemilinear A] {U : Submodule A V} (hU : ρ.IsSemilinearSubmodule U) :
    (ρ.semilinearQuotient hU).IsSemilinear A where
  apply_smul g a x := by
    induction x using Submodule.Quotient.induction_on with
    | _ v =>
      rw [← Submodule.Quotient.mk_smul, semilinearQuotient_mk, IsSemilinear.apply_smul,
        Submodule.Quotient.mk_smul, semilinearQuotient_mk]

end Quotient

section Intertwining

variable {k G A V₁ V₂ V₃ : Type*} [Semiring k] [Semiring A] [Monoid G]
  [AddCommMonoid V₁] [Module k V₁] [Module A V₁]
  [AddCommMonoid V₂] [Module k V₂] [Module A V₂]
  [AddCommMonoid V₃] [Module k V₃] [Module A V₃]

/-- Predicate asserting that an `A`-linear map `f : V₁ →ₗ[A] V₂` intertwines `G`-representations
`ρ₁` and `ρ₂`, i.e. `f (ρ₁ g v) = ρ₂ g (f v)` for all `g : G` and `v : V₁`. -/
def IsSemilinearIntertwining (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (f : V₁ →ₗ[A] V₂) : Prop :=
  ∀ (g : G) (v : V₁), f (ρ₁ g v) = ρ₂ g (f v)

/-- Definitional expansion of `Representation.IsSemilinearIntertwining`. -/
theorem isSemilinearIntertwining_def (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (f : V₁ →ₗ[A] V₂) :
    IsSemilinearIntertwining ρ₁ ρ₂ f = ∀ (g : G) (v : V₁), f (ρ₁ g v) = ρ₂ g (f v) :=
  (rfl)

/-- Pointwise characterization of `Representation.IsSemilinearIntertwining`. -/
@[simp, grind =]
theorem isSemilinearIntertwining_iff (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (f : V₁ →ₗ[A] V₂) :
    IsSemilinearIntertwining ρ₁ ρ₂ f ↔ ∀ (g : G) (v : V₁), f (ρ₁ g v) = ρ₂ g (f v) :=
  Iff.rfl

/-- The zero `A`-linear map is a `G`-intertwiner between any two representations. -/
theorem isSemilinearIntertwining_zero (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) :
    IsSemilinearIntertwining ρ₁ ρ₂ (0 : V₁ →ₗ[A] V₂) :=
  fun _ _ ↦ by simp

/-- Sum of `A`-linear `G`-intertwiners is an `A`-linear `G`-intertwiner. -/
theorem IsSemilinearIntertwining.add {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    {f₁ f₂ : V₁ →ₗ[A] V₂} (h₁ : IsSemilinearIntertwining ρ₁ ρ₂ f₁)
    (h₂ : IsSemilinearIntertwining ρ₁ ρ₂ f₂) :
    IsSemilinearIntertwining ρ₁ ρ₂ (f₁ + f₂) :=
  fun g v ↦ by simp [h₁ g v, h₂ g v]

/-- Scalar multiple over `k` of an `A`-linear `G`-intertwiner is an `A`-linear `G`-intertwiner. -/
theorem IsSemilinearIntertwining.smul {R : Type*} [Monoid R] [DistribMulAction R V₂]
    [SMulCommClass A R V₂] {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (r : R) (hr : ∀ (g : G) (w : V₂), ρ₂ g (r • w) = r • ρ₂ g w)
    {f : V₁ →ₗ[A] V₂} (hf : IsSemilinearIntertwining ρ₁ ρ₂ f) :
    IsSemilinearIntertwining ρ₁ ρ₂ (r • f) :=
  fun g v ↦ by simp [hf g v, hr g (f v)]

/-- The identity `A`-linear map on `V₁` is a `G`-intertwiner from `ρ₁` to itself. -/
theorem isSemilinearIntertwining_id (ρ₁ : Representation k G V₁) :
    IsSemilinearIntertwining ρ₁ ρ₁ (LinearMap.id : V₁ →ₗ[A] V₁) :=
  fun _ _ ↦ rfl

/-- Composition of `A`-linear `G`-intertwiners is an `A`-linear `G`-intertwiner. -/
theorem IsSemilinearIntertwining.comp {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    {ρ₃ : Representation k G V₃} {f₂ : V₂ →ₗ[A] V₃} {f₁ : V₁ →ₗ[A] V₂}
    (h₂ : IsSemilinearIntertwining ρ₂ ρ₃ f₂) (h₁ : IsSemilinearIntertwining ρ₁ ρ₂ f₁) :
    IsSemilinearIntertwining ρ₁ ρ₃ (f₂.comp f₁) :=
  fun g v ↦ by simp [h₁ g v, h₂ g (f₁ v)]

/-- The submodule inclusion `U.subtype : U →ₗ[A] V` intertwines `ρ.semilinearSubrep hU` and `ρ`. -/
theorem isSemilinearIntertwining_subtype [SMul k A] [IsScalarTower k A V₁]
    (ρ₁ : Representation k G V₁) {U : Submodule A V₁} (hU : ρ₁.IsSemilinearSubmodule U) :
    IsSemilinearIntertwining (ρ₁.semilinearSubrep hU) ρ₁ U.subtype :=
  fun _ _ ↦ rfl

/-- Kernel of an `A`-linear `G`-intertwiner is a `G`-stable `A`-submodule. -/
theorem IsSemilinearIntertwining.ker {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    {f : V₁ →ₗ[A] V₂} (hf : IsSemilinearIntertwining ρ₁ ρ₂ f) :
    ρ₁.IsSemilinearSubmodule (LinearMap.ker f) := by
  intro g v hv
  rw [LinearMap.mem_ker] at hv ⊢
  rw [hf g v, hv, map_zero]

/-- Range of an `A`-linear `G`-intertwiner is a `G`-stable `A`-submodule. -/
theorem IsSemilinearIntertwining.range {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    {f : V₁ →ₗ[A] V₂} (hf : IsSemilinearIntertwining ρ₁ ρ₂ f) :
    ρ₂.IsSemilinearSubmodule (LinearMap.range f) := by
  rintro g _ ⟨v, rfl⟩
  exact ⟨ρ₁ g v, hf g v⟩

end Intertwining

section IntertwiningGroup

variable {k G A V₁ V₂ : Type*} [Semiring k] [Ring A] [Monoid G]
  [AddCommMonoid V₁] [Module k V₁] [Module A V₁]
  [AddCommGroup V₂] [Module k V₂] [Module A V₂]

/-- Negation of an `A`-linear `G`-intertwiner is an `A`-linear `G`-intertwiner. -/
theorem IsSemilinearIntertwining.neg {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    {f : V₁ →ₗ[A] V₂} (hf : IsSemilinearIntertwining ρ₁ ρ₂ f) :
    IsSemilinearIntertwining ρ₁ ρ₂ (-f) :=
  fun g v ↦ by simp [hf g v]

/-- Difference of `A`-linear `G`-intertwiners is an `A`-linear `G`-intertwiner. -/
theorem IsSemilinearIntertwining.sub {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    {f₁ f₂ : V₁ →ₗ[A] V₂} (h₁ : IsSemilinearIntertwining ρ₁ ρ₂ f₁)
    (h₂ : IsSemilinearIntertwining ρ₁ ρ₂ f₂) :
    IsSemilinearIntertwining ρ₁ ρ₂ (f₁ - f₂) :=
  fun g v ↦ by simp [h₁ g v, h₂ g v]

end IntertwiningGroup

section IntertwiningQuotient

variable {k G A V₂ : Type*} [Ring k] [Ring A] [Monoid G]
  [AddCommGroup V₂] [Module k V₂] [Module A V₂] [SMul k A] [IsScalarTower k A V₂]

/-- Quotient projection `U.mkQ : V₂ →ₗ[A] V₂ ⧸ U` intertwines `ρ₂` and
`ρ₂.semilinearQuotient hU`. -/
theorem isSemilinearIntertwining_mkQ (ρ₂ : Representation k G V₂) {U : Submodule A V₂}
    (hU : ρ₂.IsSemilinearSubmodule U) :
    IsSemilinearIntertwining ρ₂ (ρ₂.semilinearQuotient hU) U.mkQ :=
  fun _ _ ↦ rfl

/-- Exact intertwining characterization of `ρ₂.semilinearQuotient hU`: `U.mkQ` intertwines `ρ₂`
and `σ` if and only if `σ = ρ₂.semilinearQuotient hU`. -/
theorem isSemilinearIntertwining_mkQ_iff (ρ₂ : Representation k G V₂) {U : Submodule A V₂}
    (hU : ρ₂.IsSemilinearSubmodule U) (σ : Representation k G (V₂ ⧸ U)) :
    IsSemilinearIntertwining ρ₂ σ U.mkQ ↔ σ = ρ₂.semilinearQuotient hU :=
  ⟨fun h ↦ eq_semilinearQuotient_of_mk hU fun g v ↦ (h g v).symm,
    fun h ↦ h ▸ isSemilinearIntertwining_mkQ ρ₂ hU⟩

end IntertwiningQuotient

section IntertwiningSubmodule

variable (k A : Type*) {G V₁ V₂ : Type*} [CommSemiring k] [Semiring A] [Monoid G]
  [AddCommMonoid V₁] [Module k V₁] [Module A V₁]
  [AddCommMonoid V₂] [Module k V₂] [Module A V₂] [SMulCommClass A k V₂]

/-- The `k`-submodule of `V₁ →ₗ[A] V₂` consisting of `A`-linear `G`-intertwining maps between
`ρ₁` and `ρ₂`. -/
def semilinearIntertwiningSubmodule (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) :
    Submodule k (V₁ →ₗ[A] V₂) where
  carrier := Set.ofPred (IsSemilinearIntertwining ρ₁ ρ₂)
  zero_mem' := isSemilinearIntertwining_zero ρ₁ ρ₂
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' r _ hf := hf.smul r (fun g w ↦ map_smul (ρ₂ g) r w)

/-- Underlying set characterization of `Representation.semilinearIntertwiningSubmodule`. -/
theorem semilinearIntertwiningSubmodule_def (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) :
    (semilinearIntertwiningSubmodule k A ρ₁ ρ₂ : Set (V₁ →ₗ[A] V₂)) =
      Set.ofPred (IsSemilinearIntertwining ρ₁ ρ₂) :=
  (rfl)

variable {k A} in
/-- Membership characterization for `Representation.semilinearIntertwiningSubmodule`. -/
@[simp, grind =]
theorem mem_semilinearIntertwiningSubmodule_iff
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂} {f : V₁ →ₗ[A] V₂} :
    f ∈ semilinearIntertwiningSubmodule k A ρ₁ ρ₂ ↔ IsSemilinearIntertwining ρ₁ ρ₂ f :=
  Iff.rfl

end IntertwiningSubmodule

section IntertwiningEndSubsemiring

variable (A : Type*) {k G V : Type*} [Semiring k] [Semiring A] [Monoid G]
  [AddCommMonoid V] [Module k V] [Module A V]

/-- The subsemiring `End_{A, G}(V)` of `Module.End A V` consisting of `A`-linear `G`-intertwining
endomorphisms of `ρ : Representation k G V`. -/
def semilinearEndSubsemiring (ρ : Representation k G V) : Subsemiring (Module.End A V) where
  carrier := Set.ofPred (IsSemilinearIntertwining ρ ρ)
  zero_mem' := isSemilinearIntertwining_zero ρ ρ
  add_mem' h₁ h₂ := h₁.add h₂
  one_mem' := isSemilinearIntertwining_id ρ
  mul_mem' h₂ h₁ := h₂.comp h₁

/-- Underlying set characterization of `Representation.semilinearEndSubsemiring`. -/
theorem semilinearEndSubsemiring_def (ρ : Representation k G V) :
    (ρ.semilinearEndSubsemiring A : Set (Module.End A V)) =
      Set.ofPred (IsSemilinearIntertwining ρ ρ) :=
  (rfl)

variable {A} in
/-- Membership characterization for `Representation.semilinearEndSubsemiring`. -/
@[simp, grind =]
theorem mem_semilinearEndSubsemiring_iff {ρ : Representation k G V} {f : Module.End A V} :
    f ∈ ρ.semilinearEndSubsemiring A ↔ IsSemilinearIntertwining ρ ρ f :=
  Iff.rfl

end IntertwiningEndSubsemiring

section IntertwiningEndSubring

variable (A : Type*) {k G V : Type*} [Semiring k] [Ring A] [Monoid G]
  [AddCommGroup V] [Module k V] [Module A V]

/-- The subring `End_{A, G}(V)` of `Module.End A V` consisting of `A`-linear `G`-intertwining
endomorphisms of `ρ : Representation k G V` over a ring `A`. -/
def semilinearEndSubring (ρ : Representation k G V) : Subring (Module.End A V) where
  __ := ρ.semilinearEndSubsemiring A
  neg_mem' hf := hf.neg

/-- Underlying set characterization of `Representation.semilinearEndSubring`. -/
theorem semilinearEndSubring_def (ρ : Representation k G V) :
    (ρ.semilinearEndSubring A : Set (Module.End A V)) =
      Set.ofPred (IsSemilinearIntertwining ρ ρ) :=
  (rfl)

/-- Underlying subsemiring of `Representation.semilinearEndSubring`. -/
@[simp]
theorem semilinearEndSubring_toSubsemiring (ρ : Representation k G V) :
    (ρ.semilinearEndSubring A).toSubsemiring = ρ.semilinearEndSubsemiring A :=
  (rfl)

variable {A} in
/-- Membership characterization for `Representation.semilinearEndSubring`. -/
@[simp, grind =]
theorem mem_semilinearEndSubring_iff {ρ : Representation k G V} {f : Module.End A V} :
    f ∈ ρ.semilinearEndSubring A ↔ IsSemilinearIntertwining ρ ρ f :=
  Iff.rfl

end IntertwiningEndSubring

section BaseChangeFunctoriality

variable {k G W₁ W₂ : Type*} (A : Type*) [CommSemiring k] [Semiring A] [Algebra k A]
  [Monoid G] [MulSemiringAction G A] [SMulCommClass G k A]
  [AddCommMonoid W₁] [Module k W₁] [AddCommMonoid W₂] [Module k W₂]

/-- If `f : W₁ →ₗ[k] W₂` intertwines `k`-linear `G`-representations `σ₁` and `σ₂`, then
`f.baseChange A : A ⊗[k] W₁ →ₗ[A] A ⊗[k] W₂` is an `A`-linear `G`-intertwiner between
`σ₁.semilinearBaseChange A` and `σ₂.semilinearBaseChange A`. -/
theorem isSemilinearIntertwining_baseChange (σ₁ : Representation k G W₁)
    (σ₂ : Representation k G W₂) {f : W₁ →ₗ[k] W₂}
    (hf : ∀ (g : G) (w : W₁), f (σ₁ g w) = σ₂ g (f w)) :
    IsSemilinearIntertwining (σ₁.semilinearBaseChange A) (σ₂.semilinearBaseChange A)
      (f.baseChange A) := by
  intro g x
  induction x using TensorProduct.inductionOn with
  | tmul a w => simp [hf g w]
  | add x y hx hy => simp [hx, hy]

end BaseChangeFunctoriality

end Representation
