module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Antipode
public import TauCeti.Algebra.Lie.UniversalEnveloping.CentralQuotient
public import TauCeti.Algebra.Lie.UniversalEnveloping.Module
public import PaperLib.Algebra.Lie.EnvelopingNoetherian

import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.Lie.Heisenberg.Basic

/-!
# Central Quotients, Relative PBW Retractions, and Contragredient Modules

This module develops interoperability results between the antipode of a universal enveloping
algebra, central-character quotients, Sierra--Walton relative PBW retractions, and contragredient
Lie modules under standard Lean axioms:

1. **Antipode involution, functoriality, and center**: linear and algebraic involutivity of
   `UniversalEnvelopingAlgebra.antipode`, naturality under Lie algebra homomorphisms and
   equivalences, and restriction to an `R`-algebra involution on the center
   `Subalgebra.center R (UniversalEnvelopingAlgebra R L)`.
2. **Central-character antipode descent**: descent of the enveloping antipode to an `R`-algebra
   isomorphism `centralQuotientAntipodeEquiv` from `CentralQuotient R z c` to
   `(CentralQuotient R z (-c))ᵐᵒᵖ`, flipping the central character `c ↦ -c`, together with
   generator evaluation, functoriality, and congruence equivalence `ringCon_antipode_iff`.
3. **Two-sided Noetherian heredity for central quotients**: transfer of left and right
   Noetherianity from `UniversalEnvelopingAlgebra R L` to `CentralQuotient R z c`, the
   anti-isomorphic equivalence between right Noetherianity at `c` and left Noetherianity at `-c`,
   and descent to free-complement Lie subalgebras and finite-dimensional Lie algebras.
4. **Compatibility of `lieSubmoduleOrderIso` with `idealMapInclOrderEmbedding`**: for a Lie
   subalgebra `B` with free `R`-module complement `A`, the Lie-submodule induction map
   `P ↦ lieSpan (map B.incl '' P)` corresponds under `lieSubmoduleOrderIso` to left-ideal
   extension `idealMapInclOrderEmbedding B hA`, yielding an order embedding of Lie submodules and
   contraction `mem_lieSpan_image_iff`.
5. **Relative PBW retraction and antipode compatibility**: compatibility of `relativePBWRetraction`
   with `antipode` on `U(B)`, identification of `relativePBWRetraction` with
   `UniversalEnvelopingAlgebra.map R (semidirectProj I B hI)` when the complement `I` is a Lie
   ideal (establishing multiplicativity, basis independence, and full commutation with `antipode`),
   and a 3-dimensional Heisenberg sharpness counterexample when the complement is not a Lie ideal.
6. **Contragredient Lie modules via the antipode**: the identity
   `representation R L (Module.Dual R M) u = (representation R L M (antipode R u)).dualMap`,
   descent to central-character quotients with `c ↦ -c`, dual Lie-module homomorphism
   equivariance, and concrete non-vacuity witnesses.
-/

public section

namespace Algebra.EnvelopingAntipodeInterop

open TauCeti.UniversalEnvelopingAlgebra

universe u v w w₁ w₂

/-! ### 1. Antipode Involution, Functoriality & Center -/

section AntipodeInvolutionAndCenter

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} {L : Type v} {M : Type w}
  [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]

/-- Composing the enveloping antipode with itself gives the identity linear map. -/
@[simp]
theorem antipode_involutive_simp :
    (UniversalEnvelopingAlgebra.antipode (L := L) R).comp
        (UniversalEnvelopingAlgebra.antipode R) =
      LinearMap.id := by
  ext a
  simp

/-- The enveloping antipode is an involution on `UniversalEnvelopingAlgebra R L`. -/
theorem antipode_involutive :
    Function.Involutive (UniversalEnvelopingAlgebra.antipode (L := L) R) :=
  fun a ↦ UniversalEnvelopingAlgebra.antipode_antipode R a

/-- Applying `antipodeOp` after `antipode` yields `MulOpposite.op`. -/
@[simp]
theorem antipodeOp_antipode (a : UniversalEnvelopingAlgebra R L) :
    UniversalEnvelopingAlgebra.antipodeOp R (UniversalEnvelopingAlgebra.antipode R a) =
      MulOpposite.op a := by
  apply MulOpposite.unop_injective
  rw [← UniversalEnvelopingAlgebra.antipode_apply, UniversalEnvelopingAlgebra.antipode_antipode,
    MulOpposite.unop_op]

/-- The enveloping antipode promoted to an involutive `R`-linear equivalence. -/
noncomputable def antipodeLinearEquiv :
    UniversalEnvelopingAlgebra R L ≃ₗ[R] UniversalEnvelopingAlgebra R L :=
  { UniversalEnvelopingAlgebra.antipode (L := L) R with
    invFun := UniversalEnvelopingAlgebra.antipode R
    left_inv := antipode_involutive
    right_inv := antipode_involutive }

/-- Definitional characterization of `antipodeLinearEquiv`. -/
theorem antipodeLinearEquiv_def :
    (antipodeLinearEquiv (R := R) (L := L)).toLinearMap =
      UniversalEnvelopingAlgebra.antipode R := by
  unfold antipodeLinearEquiv
  rfl

/-- Evaluation of `antipodeLinearEquiv` is the enveloping antipode. -/
@[simp]
theorem antipodeLinearEquiv_apply (a : UniversalEnvelopingAlgebra R L) :
    antipodeLinearEquiv a = UniversalEnvelopingAlgebra.antipode R a := by
  unfold antipodeLinearEquiv
  rfl

/-- `antipodeLinearEquiv` is self-inverse. -/
@[simp]
theorem antipodeLinearEquiv_symm :
    (antipodeLinearEquiv (R := R) (L := L)).symm = antipodeLinearEquiv := by
  unfold antipodeLinearEquiv
  rfl

/-- Naturality of `antipodeOp` with respect to Lie algebra homomorphisms. -/
@[simp]
theorem antipodeOp_map (f : L →ₗ⁅R⁆ M) (u : UniversalEnvelopingAlgebra R L) :
    UniversalEnvelopingAlgebra.antipodeOp R (TauCeti.UniversalEnvelopingAlgebra.map R f u) =
      MulOpposite.op
        (TauCeti.UniversalEnvelopingAlgebra.map R f
          (UniversalEnvelopingAlgebra.antipode R u)) := by
  have hcomp :
      (UniversalEnvelopingAlgebra.antipodeOp R).comp
          (TauCeti.UniversalEnvelopingAlgebra.map R f) =
        (TauCeti.UniversalEnvelopingAlgebra.map R f).op.comp
          (UniversalEnvelopingAlgebra.antipodeOp R) := by
    apply UniversalEnvelopingAlgebra.hom_ext R
    apply LieHom.ext
    intro x
    simp only [AlgHom.coe_toLieHom, LieHom.comp_apply, AlgHom.comp_apply,
      TauCeti.UniversalEnvelopingAlgebra.map_ι, UniversalEnvelopingAlgebra.antipodeOp_ι]
    rw [← TauCeti.UniversalEnvelopingAlgebra.map_ι R f x]
    change MulOpposite.op (-TauCeti.UniversalEnvelopingAlgebra.map R f
        (UniversalEnvelopingAlgebra.ι R x)) =
      MulOpposite.op (TauCeti.UniversalEnvelopingAlgebra.map R f
        (-UniversalEnvelopingAlgebra.ι R x))
    rw [map_neg]
  have hu := AlgHom.congr_fun hcomp u
  rw [AlgHom.comp_apply, AlgHom.comp_apply] at hu
  rw [hu]
  change MulOpposite.op (TauCeti.UniversalEnvelopingAlgebra.map R f
      (UniversalEnvelopingAlgebra.antipodeOp R u).unop) = _
  rw [UniversalEnvelopingAlgebra.antipode_apply]

/-- Naturality of the enveloping antipode with respect to Lie algebra homomorphisms. -/
@[simp]
theorem antipode_map (f : L →ₗ⁅R⁆ M) (u : UniversalEnvelopingAlgebra R L) :
    UniversalEnvelopingAlgebra.antipode R (TauCeti.UniversalEnvelopingAlgebra.map R f u) =
      TauCeti.UniversalEnvelopingAlgebra.map R f (UniversalEnvelopingAlgebra.antipode R u) := by
  rw [UniversalEnvelopingAlgebra.antipode_apply, antipodeOp_map, MulOpposite.unop_op]

/-- Naturality of the enveloping antipode with respect to Lie algebra equivalences. -/
@[simp]
theorem antipode_mapEquiv (e : L ≃ₗ⁅R⁆ M) (u : UniversalEnvelopingAlgebra R L) :
    UniversalEnvelopingAlgebra.antipode R (TauCeti.UniversalEnvelopingAlgebra.mapEquiv R e u) =
      TauCeti.UniversalEnvelopingAlgebra.mapEquiv R e
        (UniversalEnvelopingAlgebra.antipode R u) := by
  rw [← AlgEquiv.toAlgHom_apply, ← AlgEquiv.toAlgHom_apply,
    TauCeti.UniversalEnvelopingAlgebra.mapEquiv_toAlgHom]
  exact antipode_map e.toLieHom u

private theorem antipode_mem_center {u : UniversalEnvelopingAlgebra R L}
    (hu : u ∈ Subalgebra.center R (UniversalEnvelopingAlgebra R L)) :
    UniversalEnvelopingAlgebra.antipode R u ∈
      Subalgebra.center R (UniversalEnvelopingAlgebra R L) := by
  rw [Subalgebra.mem_center_iff]
  intro b
  calc
    b * UniversalEnvelopingAlgebra.antipode R u
      = UniversalEnvelopingAlgebra.antipode R (UniversalEnvelopingAlgebra.antipode R b) *
          UniversalEnvelopingAlgebra.antipode R u := by
        rw [UniversalEnvelopingAlgebra.antipode_antipode]
    _ = UniversalEnvelopingAlgebra.antipode R (u * UniversalEnvelopingAlgebra.antipode R b) := by
        rw [← UniversalEnvelopingAlgebra.antipode_mul_antidistrib]
    _ = UniversalEnvelopingAlgebra.antipode R (UniversalEnvelopingAlgebra.antipode R b * u) := by
        rw [Subalgebra.mem_center_iff.mp hu (UniversalEnvelopingAlgebra.antipode R b)]
    _ = UniversalEnvelopingAlgebra.antipode R u *
          UniversalEnvelopingAlgebra.antipode R (UniversalEnvelopingAlgebra.antipode R b) := by
        rw [UniversalEnvelopingAlgebra.antipode_mul_antidistrib]
    _ = UniversalEnvelopingAlgebra.antipode R u * b := by
        rw [UniversalEnvelopingAlgebra.antipode_antipode]

/-- An element of `UniversalEnvelopingAlgebra R L` lies in the center if and only if its
antipode lies in the center. -/
theorem antipode_mem_center_iff {u : UniversalEnvelopingAlgebra R L} :
    UniversalEnvelopingAlgebra.antipode R u ∈
        Subalgebra.center R (UniversalEnvelopingAlgebra R L) ↔
      u ∈ Subalgebra.center R (UniversalEnvelopingAlgebra R L) :=
  ⟨fun hu ↦ by simpa using antipode_mem_center hu, antipode_mem_center⟩

/-- Restriction of the enveloping antipode to an involutive `R`-algebra automorphism of the
center `Subalgebra.center R (UniversalEnvelopingAlgebra R L)`. -/
noncomputable def antipodeCenterAlgEquiv :
    Subalgebra.center R (UniversalEnvelopingAlgebra R L) ≃ₐ[R]
      Subalgebra.center R (UniversalEnvelopingAlgebra R L) where
  toFun x := ⟨UniversalEnvelopingAlgebra.antipode R x.1, antipode_mem_center x.2⟩
  invFun x := ⟨UniversalEnvelopingAlgebra.antipode R x.1, antipode_mem_center x.2⟩
  left_inv x := Subtype.ext (UniversalEnvelopingAlgebra.antipode_antipode R x.1)
  right_inv x := Subtype.ext (UniversalEnvelopingAlgebra.antipode_antipode R x.1)
  map_mul' x y := by
    ext
    simp only [Subalgebra.coe_mul, UniversalEnvelopingAlgebra.antipode_mul_antidistrib]
    exact (Subalgebra.mem_center_iff.mp (antipode_mem_center y.2)
      (UniversalEnvelopingAlgebra.antipode R x.1)).symm
  map_add' x y := by ext; simp
  commutes' r := by ext; simp

/-- Definitional characterization of `antipodeCenterAlgEquiv`. -/
theorem antipodeCenterAlgEquiv_def
    (x : Subalgebra.center R (UniversalEnvelopingAlgebra R L)) :
    (antipodeCenterAlgEquiv x : UniversalEnvelopingAlgebra R L) =
      UniversalEnvelopingAlgebra.antipode R x := by
  unfold antipodeCenterAlgEquiv
  rfl

/-- Evaluation of `antipodeCenterAlgEquiv` on a central element. -/
@[simp]
theorem antipodeCenterAlgEquiv_apply
    (x : Subalgebra.center R (UniversalEnvelopingAlgebra R L)) :
    antipodeCenterAlgEquiv x =
      ⟨UniversalEnvelopingAlgebra.antipode R x.1, antipode_mem_center_iff.mpr x.2⟩ := by
  unfold antipodeCenterAlgEquiv
  rfl

/-- `antipodeCenterAlgEquiv` is self-inverse. -/
@[simp]
theorem antipodeCenterAlgEquiv_symm :
    (antipodeCenterAlgEquiv (R := R) (L := L)).symm = antipodeCenterAlgEquiv := by
  unfold antipodeCenterAlgEquiv
  rfl

/-- `antipodeCenterAlgEquiv` is an involution on the center. -/
theorem antipodeCenterAlgEquiv_involutive :
    Function.Involutive (antipodeCenterAlgEquiv (R := R) (L := L)) := fun x ↦ by
  rw [antipodeCenterAlgEquiv_apply, antipodeCenterAlgEquiv_apply]
  exact Subtype.ext (UniversalEnvelopingAlgebra.antipode_antipode R x.1)

end AntipodeInvolutionAndCenter

/-! ### 2. Central-Character Antipode Descent (`CentralQuotient`) -/

section CentralQuotientAntipode

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

attribute [local instance 100] LieRing.ofAssociativeRing

private noncomputable def centralQuotientOpNegι (z : L) (c : R) :
    L →ₗ⁅R⁆ (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z (-c))ᵐᵒᵖ where
  toLinearMap :=
    { toFun := fun x ↦
        MulOpposite.op (-TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.ι z (-c) x)
      map_add' := fun x y ↦ by simp [add_comm]
      map_smul' := fun r x ↦ by simp }
  map_lie' {x y} := MulOpposite.unop_injective <| by
    simp [LieRing.of_associative_ring_bracket]

private theorem centralQuotientOpNegι_self (z : L) (c : R) :
    centralQuotientOpNegι z c z =
      algebraMap R (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z (-c))ᵐᵒᵖ c := by
  simp [centralQuotientOpNegι]

/-- The opposite-valued antipode homomorphism descending from `CentralQuotient R z c` to
`(CentralQuotient R z (-c))ᵐᵒᵖ`. -/
noncomputable def centralQuotientAntipodeOp (z : L) (c : R) :
    TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z c →ₐ[R]
      (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z (-c))ᵐᵒᵖ :=
  TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.lift
    (centralQuotientOpNegι z c) (centralQuotientOpNegι_self z c)

/-- The descended antipode map `CentralQuotient R z c →ₗ[R] CentralQuotient R z (-c)`. -/
noncomputable def centralQuotientAntipode (z : L) (c : R) :
    TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z c →ₗ[R]
      TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z (-c) :=
  (MulOpposite.opLinearEquiv R).symm.toLinearMap.comp
    (centralQuotientAntipodeOp z c).toLinearMap

/-- Pointwise relation between `centralQuotientAntipode` and `centralQuotientAntipodeOp`. -/
theorem centralQuotientAntipode_apply (z : L) (c : R)
    (a : TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z c) :
    centralQuotientAntipode z c a = (centralQuotientAntipodeOp z c a).unop := by
  unfold centralQuotientAntipode
  rfl

/-- Compatibility of `centralQuotientAntipodeOp` with the quotient map `CentralQuotient.mk`. -/
@[simp]
theorem centralQuotientAntipodeOp_mk (z : L) (c : R) (u : UniversalEnvelopingAlgebra R L) :
    centralQuotientAntipodeOp z c
        (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk z c u) =
      MulOpposite.op
        (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk z (-c)
          (UniversalEnvelopingAlgebra.antipode R u)) := by
  have hcomp :
      (centralQuotientAntipodeOp z c).comp
          (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk z c) =
        (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk z (-c)).op.comp
          (UniversalEnvelopingAlgebra.antipodeOp R) := by
    apply UniversalEnvelopingAlgebra.hom_ext R
    apply LieHom.ext
    intro x
    simp [centralQuotientAntipodeOp, centralQuotientOpNegι,
      TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.ι_apply]
  have hu := AlgHom.congr_fun hcomp u
  simpa [UniversalEnvelopingAlgebra.antipode_apply] using hu

/-- **Descent of the enveloping antipode to central quotients**: the descended antipode maps
`mk z c u` to `mk z (-c) (antipode R u)`. -/
theorem centralQuotient_antipode_descent (z : L) (c : R)
    (u : UniversalEnvelopingAlgebra R L) :
    centralQuotientAntipode z c
        (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk z c u) =
      TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk z (-c)
        (UniversalEnvelopingAlgebra.antipode R u) := by
  rw [centralQuotientAntipode_apply, centralQuotientAntipodeOp_mk, MulOpposite.unop_op]

/-- Action of `centralQuotientAntipodeOp` on canonical Lie generators. -/
@[simp]
theorem centralQuotientAntipodeOp_ι (z : L) (c : R) (x : L) :
    centralQuotientAntipodeOp z c
        (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.ι z c x) =
      MulOpposite.op
        (-TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.ι z (-c) x) := by
  rw [centralQuotientAntipodeOp,
    TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.lift_ι]
  rfl

/-- Action of `centralQuotientAntipode` on canonical Lie generators. -/
@[simp]
theorem centralQuotientAntipode_ι (z : L) (c : R) (x : L) :
    centralQuotientAntipode z c
        (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.ι z c x) =
      -TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.ι z (-c) x := by
  rw [centralQuotientAntipode_apply, centralQuotientAntipodeOp_ι, MulOpposite.unop_op]

/-- `centralQuotientAntipode` preserves the multiplicative identity. -/
@[simp]
theorem centralQuotientAntipode_one (z : L) (c : R) :
    centralQuotientAntipode z c 1 = 1 := by
  rw [centralQuotientAntipode_apply, map_one, MulOpposite.unop_one]

/-- `centralQuotientAntipode` fixes scalars. -/
@[simp]
theorem centralQuotientAntipode_algebraMap (z : L) (c r : R) :
    centralQuotientAntipode z c (algebraMap R _ r) = algebraMap R _ r := by
  rw [centralQuotientAntipode_apply, (centralQuotientAntipodeOp z c).commutes,
    MulOpposite.algebraMap_apply, MulOpposite.unop_op]

/-- `centralQuotientAntipode` is anti-multiplicative. -/
@[simp]
theorem centralQuotientAntipode_mul (z : L) (c : R)
    (a b : TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z c) :
    centralQuotientAntipode z c (a * b) =
      centralQuotientAntipode z c b * centralQuotientAntipode z c a := by
  rw [centralQuotientAntipode_apply, map_mul, MulOpposite.unop_mul,
    centralQuotientAntipode_apply, centralQuotientAntipode_apply]

private noncomputable def centralQuotientAntipodeInvOp (z : L) (c : R) :
    TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z (-c) →ₐ[R]
      (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z c)ᵐᵒᵖ :=
  TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.lift
    { toLinearMap :=
        { toFun := fun x ↦
            MulOpposite.op (-TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.ι z c x)
          map_add' := fun x y ↦ by simp [add_comm]
          map_smul' := fun r x ↦ by simp }
      map_lie' := fun {x y} ↦ MulOpposite.unop_injective <| by
        simp [LieRing.of_associative_ring_bracket] }
    (by simp)

/-- The canonical `R`-algebra equivalence between `CentralQuotient R z c` and the opposite
algebra `(CentralQuotient R z (-c))ᵐᵒᵖ`. -/
noncomputable def centralQuotientAntipodeEquiv (z : L) (c : R) :
    TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z c ≃ₐ[R]
      (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z (-c))ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom
    (centralQuotientAntipodeOp z c)
    (AlgHom.opComm (centralQuotientAntipodeInvOp z c))
    (AlgHom.ext fun a ↦ MulOpposite.unop_injective <| by
      have h :
          (AlgHom.opComm (centralQuotientAntipodeOp z c)).comp
              (centralQuotientAntipodeInvOp z c) =
            AlgHom.id R _ :=
        TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.algHom_ext fun x ↦ by
          simp [centralQuotientAntipodeInvOp]
      have ha := AlgHom.congr_fun h a.unop
      simpa [AlgHom.comp_apply, AlgHom.opComm_apply_apply] using ha)
    (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.algHom_ext fun x ↦ by
      simp [centralQuotientAntipodeInvOp])

/-- Evaluation of `centralQuotientAntipodeEquiv` agrees with `centralQuotientAntipodeOp`. -/
@[simp]
theorem centralQuotientAntipodeEquiv_apply (z : L) (c : R)
    (a : TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z c) :
    centralQuotientAntipodeEquiv z c a = centralQuotientAntipodeOp z c a := by
  unfold centralQuotientAntipodeEquiv
  rfl

/-- Evaluation of `(centralQuotientAntipodeEquiv z c).symm` on an opposite quotient class. -/
@[simp]
theorem centralQuotientAntipodeEquiv_symm_op_mk (z : L) (c : R)
    (u : UniversalEnvelopingAlgebra R L) :
    (centralQuotientAntipodeEquiv z c).symm
        (MulOpposite.op (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk z (-c) u)) =
      TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk z c
        (UniversalEnvelopingAlgebra.antipode R u) := by
  apply (centralQuotientAntipodeEquiv z c).injective
  rw [AlgEquiv.apply_symm_apply, centralQuotientAntipodeEquiv_apply,
    centralQuotientAntipodeOp_mk, UniversalEnvelopingAlgebra.antipode_antipode]

/-- The descended antipode endomorphism on `CentralQuotient R z 0`. -/
noncomputable def centralQuotientAntipodeZero (z : L) :
    TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z (0 : R) →ₗ[R]
      TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z (0 : R) :=
  (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.lift
    (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.ι z (0 : R))
    (by simp)).toLinearMap.comp (centralQuotientAntipode z (0 : R))

/-- The canonical `R`-algebra equivalence `CentralQuotient R z 0 ≃ₐ[R] (CentralQuotient R z 0)ᵐᵒᵖ`
for central value `0`. -/
noncomputable def centralQuotientAntipodeEquivZero (z : L) :
    TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z (0 : R) ≃ₐ[R]
      (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z (0 : R))ᵐᵒᵖ :=
  let φ :
      TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z (0 : R) →ₐ[R]
        (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z (0 : R))ᵐᵒᵖ :=
    TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.lift
      { toLinearMap :=
          { toFun := fun x ↦
              MulOpposite.op (-TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.ι z (0 : R) x)
            map_add' := fun x y ↦ by simp [add_comm]
            map_smul' := fun r x ↦ by simp }
        map_lie' := fun {x y} ↦ MulOpposite.unop_injective <| by
          simp [LieRing.of_associative_ring_bracket] }
      (by simp)
  AlgEquiv.ofAlgHom φ (AlgHom.opComm φ)
    (AlgHom.ext fun a ↦ MulOpposite.unop_injective <| by
      have h : (AlgHom.opComm φ).comp φ = AlgHom.id R _ :=
        TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.algHom_ext fun x ↦ by simp [φ]
      simpa using AlgHom.congr_fun h a.unop)
    (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.algHom_ext fun x ↦ by simp [φ])

/-- Action of `centralQuotientAntipodeZero` on quotient classes. -/
@[simp]
theorem centralQuotientAntipodeZero_mk (z : L) (u : UniversalEnvelopingAlgebra R L) :
    centralQuotientAntipodeZero z
        (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk z (0 : R) u) =
      TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk z (0 : R)
        (UniversalEnvelopingAlgebra.antipode R u) := by
  rw [centralQuotientAntipodeZero, LinearMap.comp_apply, centralQuotient_antipode_descent]
  have hcomp :
      (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.lift
          (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.ι z (0 : R)) (by simp)).comp
        (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk z (-(0 : R))) =
      TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk z (0 : R) := by
    apply UniversalEnvelopingAlgebra.hom_ext R
    apply LieHom.ext
    intro x
    simp [TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.ι_apply]
  exact AlgHom.congr_fun hcomp (UniversalEnvelopingAlgebra.antipode R u)

/-- `centralQuotientAntipodeZero` is an involution on `CentralQuotient R z 0`. -/
theorem centralQuotientAntipodeZero_involutive (z : L) :
    Function.Involutive (centralQuotientAntipodeZero (R := R) z) := by
  intro a
  obtain ⟨u, rfl⟩ :=
    TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk_surjective z (0 : R) a
  simp

/-- Functoriality of `centralQuotientAntipodeOp` with respect to `CentralQuotient.map`. -/
theorem centralQuotientAntipodeOp_map {L' : Type w} [LieRing L'] [LieAlgebra R L']
    {z : L} {z' : L'} (f : L →ₗ⁅R⁆ L') (hf : f z = z') (c : R)
    (a : TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z c) :
    centralQuotientAntipodeOp z' c
        (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.map f hf a) =
      (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.map f hf).op
        (centralQuotientAntipodeOp z c a) := by
  have hcomp :
      (centralQuotientAntipodeOp z' c).comp
          (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.map f hf) =
        (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.map f hf).op.comp
          (centralQuotientAntipodeOp z c) :=
    TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.algHom_ext fun x ↦ by simp
  exact AlgHom.congr_fun hcomp a

/-- Functoriality of `centralQuotientAntipode` with respect to `CentralQuotient.map`. -/
theorem centralQuotientAntipode_map {L' : Type w} [LieRing L'] [LieAlgebra R L']
    {z : L} {z' : L'} (f : L →ₗ⁅R⁆ L') (hf : f z = z') (c : R)
    (a : TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z c) :
    centralQuotientAntipode z' c
        (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.map f hf a) =
      TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.map f hf
        (centralQuotientAntipode z c a) := by
  rw [centralQuotientAntipode_apply, centralQuotientAntipodeOp_map,
    ← MulOpposite.op_unop (centralQuotientAntipodeOp z c a)]
  rfl

/-- Two elements of `UniversalEnvelopingAlgebra R L` have equal images in `CentralQuotient R z c`
if and only if their antipodes have equal images in `CentralQuotient R z (-c)`. -/
theorem mk_antipode_eq_iff (z : L) (c : R) {u v : UniversalEnvelopingAlgebra R L} :
    TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk z (-c)
        (UniversalEnvelopingAlgebra.antipode R u) =
      TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk z (-c)
        (UniversalEnvelopingAlgebra.antipode R v) ↔
      TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk z c u =
        TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk z c v := by
  constructor
  · intro h
    have h' := congrArg (fun x ↦ (centralQuotientAntipodeEquiv z c).symm (MulOpposite.op x)) h
    simpa using h'
  · intro h
    have h' := congrArg (centralQuotientAntipode z c) h
    simpa [centralQuotient_antipode_descent] using h'

/-- Two elements of `UniversalEnvelopingAlgebra R L` lie in the kernel ring congruence of
`CentralQuotient.mk z c` if and only if their antipodes lie in the kernel ring congruence of
`CentralQuotient.mk z (-c)`. -/
theorem ker_mk_antipode_iff (z : L) (c : R) {u v : UniversalEnvelopingAlgebra R L} :
    RingCon.ker (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk z (-c)).toRingHom
        (UniversalEnvelopingAlgebra.antipode R u)
        (UniversalEnvelopingAlgebra.antipode R v) ↔
      RingCon.ker (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk z c).toRingHom u v :=
  mk_antipode_eq_iff z c

end CentralQuotientAntipode

/-! ### 3. Two-Sided Noetherian Heredity for Central Quotients -/

section CentralQuotientNoetherian

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Left Noetherianity of `UniversalEnvelopingAlgebra R L` descends to every central quotient
`CentralQuotient R z c`. -/
theorem centralQuotient_isNoetherian_of_base
    [IsNoetherianRing (UniversalEnvelopingAlgebra R L)] (z : L) (c : R) :
    IsNoetherianRing (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z c) :=
  isNoetherianRing_of_surjective
    (UniversalEnvelopingAlgebra R L)
    (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z c)
    (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk z c).toRingHom
    (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk_surjective z c)

/-- Right Noetherianity of `CentralQuotient R z c` is equivalent to left Noetherianity of
`CentralQuotient R z (-c)` via the anti-isomorphism `centralQuotientAntipodeEquiv`. -/
theorem centralQuotient_isRightNoetherian_iff_neg_isNoetherian (z : L) (c : R) :
    IsRightNoetherianRing (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z c) ↔
      IsNoetherianRing (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z (-c)) := by
  rw [isRightNoetherianRing_iff_isNoetherianRing_mulOpposite]
  let e :
      (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z c)ᵐᵒᵖ ≃+*
        TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z (-c) :=
    (centralQuotientAntipodeEquiv z c).toRingEquiv.op.trans
      (RingEquiv.opOp (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z (-c))).symm
  exact ⟨fun _ ↦ isNoetherianRing_of_ringEquiv _ e,
    fun _ ↦ isNoetherianRing_of_ringEquiv _ e.symm⟩

/-- Right Noetherianity of `UniversalEnvelopingAlgebra R L` (equivalently left Noetherianity)
descends to every central quotient `CentralQuotient R z c`. -/
theorem centralQuotient_isRightNoetherian_of_base
    [IsNoetherianRing (UniversalEnvelopingAlgebra R L)] (z : L) (c : R) :
    IsRightNoetherianRing (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z c) :=
  (centralQuotient_isRightNoetherian_iff_neg_isNoetherian z c).mpr
    (centralQuotient_isNoetherian_of_base z (-c))

/-- Two-sided Noetherianity of `CentralQuotient R z c` when `UniversalEnvelopingAlgebra R L` is
Noetherian. -/
theorem centralQuotient_isTwoSidedNoetherian_of_base
    [IsNoetherianRing (UniversalEnvelopingAlgebra R L)] (z : L) (c : R) :
    IsNoetherianRing (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z c) ∧
      IsRightNoetherianRing (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z c) :=
  ⟨centralQuotient_isNoetherian_of_base z c, centralQuotient_isRightNoetherian_of_base z c⟩

/-- At central value `0`, right Noetherianity and left Noetherianity of `CentralQuotient R z 0`
are equivalent. -/
theorem centralQuotient_isRightNoetherian_zero_iff (z : L) :
    IsRightNoetherianRing (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z 0) ↔
      IsNoetherianRing (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z 0) := by
  have h := centralQuotient_isRightNoetherian_iff_neg_isNoetherian (R := R) z 0
  rwa [neg_zero] at h

/-- Combined Sierra--Walton subalgebra descent and central-quotient heredity: if `B` is a free
Lie subalgebra of `L` with free `R`-module complement `A`, and `UniversalEnvelopingAlgebra R L`
is Noetherian, then `CentralQuotient R z c` is left Noetherian for every `z : B` and `c : R`. -/
theorem centralQuotient_isNoetherian_of_free_compl
    (B : LieSubalgebra R L) {A : Submodule R L} (hA : IsCompl A (B : Submodule R L))
    [Module.Free R A] [Module.Free R B]
    [IsNoetherianRing (UniversalEnvelopingAlgebra R L)] (z : B) (c : R) :
    IsNoetherianRing (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z c) := by
  have : IsNoetherianRing (UniversalEnvelopingAlgebra R B) :=
    UniversalEnvelopingAlgebra.isNoetherianRing_of_free_compl B hA
  exact centralQuotient_isNoetherian_of_base z c

/-- Right Noetherianity of `CentralQuotient R z c` for a free Lie subalgebra `B` with free
complement `A` when `UniversalEnvelopingAlgebra R L` is Noetherian. -/
theorem centralQuotient_isRightNoetherian_of_free_compl
    (B : LieSubalgebra R L) {A : Submodule R L} (hA : IsCompl A (B : Submodule R L))
    [Module.Free R A] [Module.Free R B]
    [IsNoetherianRing (UniversalEnvelopingAlgebra R L)] (z : B) (c : R) :
    IsRightNoetherianRing (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z c) := by
  have : IsNoetherianRing (UniversalEnvelopingAlgebra R B) :=
    UniversalEnvelopingAlgebra.isNoetherianRing_of_free_compl B hA
  exact centralQuotient_isRightNoetherian_of_base z c

end CentralQuotientNoetherian

section CentralQuotientNoetherianField

/-- Over a field `K`, every central quotient of a finite-dimensional Lie algebra is left
Noetherian. -/
theorem centralQuotient_isNoetherian_of_finiteDimensional
    {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] (z : L) (c : K) :
    IsNoetherianRing (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient K z c) := by
  have : IsNoetherianRing (UniversalEnvelopingAlgebra K L) :=
    (UniversalEnvelopingAlgebra.isNoetherianRing_and_isRightNoetherianRing_of_finiteDimensional
      (K := K) (L := L)).1
  exact centralQuotient_isNoetherian_of_base z c

/-- Over a field `K`, every central quotient of a finite-dimensional Lie algebra is both left and
right Noetherian. -/
theorem centralQuotient_isTwoSidedNoetherian_of_finiteDimensional
    {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] (z : L) (c : K) :
    IsNoetherianRing (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient K z c) ∧
      IsRightNoetherianRing (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient K z c) := by
  have : IsNoetherianRing (UniversalEnvelopingAlgebra K L) :=
    (UniversalEnvelopingAlgebra.isNoetherianRing_and_isRightNoetherianRing_of_finiteDimensional
      (K := K) (L := L)).1
  exact centralQuotient_isTwoSidedNoetherian_of_base z c

end CentralQuotientNoetherianField

/-! ### 4. `lieSubmoduleOrderIso` Compatibility with `idealMapInclOrderEmbedding` -/

section SubmoduleIdealBridge

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- **Compatibility of the enveloping-algebra submodule dictionary with ideal extension**: for a
Lie subalgebra `B` with free `R`-module complement `A`, the Lie submodule of
`UniversalEnvelopingAlgebra R L` generated by the image of a Lie submodule `P` of
`UniversalEnvelopingAlgebra R B` corresponds under `lieSubmoduleOrderIso` to the extended left
ideal `idealMapInclOrderEmbedding B hA (lieSubmoduleOrderIso hB P)`. -/
theorem lieSubmoduleOrderIso_compat_idealIncl
    (B : LieSubalgebra R L) {A : Submodule R L} (hA : IsCompl A (B : Submodule R L))
    [Module.Free R A] [Module.Free R B]
    [LieRingModule B (UniversalEnvelopingAlgebra R B)]
    (hB : ∀ (x : B) (u : UniversalEnvelopingAlgebra R B),
      UniversalEnvelopingAlgebra.ι R x • u = ⁅x, u⁆)
    [LieRingModule L (UniversalEnvelopingAlgebra R L)]
    (hL : ∀ (x : L) (u : UniversalEnvelopingAlgebra R L),
      UniversalEnvelopingAlgebra.ι R x • u = ⁅x, u⁆)
    (P : LieSubmodule R B (UniversalEnvelopingAlgebra R B)) :
    TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso hL
        (LieSubmodule.lieSpan R L
          ((TauCeti.UniversalEnvelopingAlgebra.map R B.incl) ''
            (P : Set (UniversalEnvelopingAlgebra R B)))) =
      UniversalEnvelopingAlgebra.idealMapInclOrderEmbedding B hA
        (TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso hB P) := by
  rw [TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso_lieSpan hL,
    UniversalEnvelopingAlgebra.idealMapInclOrderEmbedding_apply]
  change Submodule.span (UniversalEnvelopingAlgebra R L)
      ((TauCeti.UniversalEnvelopingAlgebra.map R B.incl) ''
        (P : Set (UniversalEnvelopingAlgebra R B))) =
    Ideal.span ((TauCeti.UniversalEnvelopingAlgebra.map R B.incl).toRingHom ''
      ((TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso hB P :
        Ideal (UniversalEnvelopingAlgebra R B)) : Set (UniversalEnvelopingAlgebra R B)))
  rw [TauCeti.UniversalEnvelopingAlgebra.coe_lieSubmoduleOrderIso hB P]
  rfl

/-- Order embedding of Lie submodules of `UniversalEnvelopingAlgebra R B` into Lie submodules of
`UniversalEnvelopingAlgebra R L` induced by `LieSubmodule.lieSpan R L ∘ image (map R B.incl)`. -/
noncomputable def lieSubmoduleInclOrderEmbedding
    (B : LieSubalgebra R L) {A : Submodule R L} (hA : IsCompl A (B : Submodule R L))
    [Module.Free R A] [Module.Free R B]
    [LieRingModule B (UniversalEnvelopingAlgebra R B)]
    (hB : ∀ (x : B) (u : UniversalEnvelopingAlgebra R B),
      UniversalEnvelopingAlgebra.ι R x • u = ⁅x, u⁆)
    [LieRingModule L (UniversalEnvelopingAlgebra R L)]
    (hL : ∀ (x : L) (u : UniversalEnvelopingAlgebra R L),
      UniversalEnvelopingAlgebra.ι R x • u = ⁅x, u⁆) :
    LieSubmodule R B (UniversalEnvelopingAlgebra R B) ↪o
      LieSubmodule R L (UniversalEnvelopingAlgebra R L) :=
  let F :
      LieSubmodule R B (UniversalEnvelopingAlgebra R B) →
        LieSubmodule R L (UniversalEnvelopingAlgebra R L) :=
    fun P ↦ LieSubmodule.lieSpan R L
      ((TauCeti.UniversalEnvelopingAlgebra.map R B.incl) ''
        (P : Set (UniversalEnvelopingAlgebra R B)))
  have hF_le : ∀ {P Q}, F P ≤ F Q ↔ P ≤ Q := fun {P Q} ↦ by
    rw [← (TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso hL).le_iff_le,
      lieSubmoduleOrderIso_compat_idealIncl B hA hB hL P,
      lieSubmoduleOrderIso_compat_idealIncl B hA hB hL Q,
      (UniversalEnvelopingAlgebra.idealMapInclOrderEmbedding B hA).le_iff_le,
      (TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso hB).le_iff_le]
  { toFun := F
    inj' := fun P Q hPQ ↦ le_antisymm (hF_le.mp hPQ.le) (hF_le.mp hPQ.ge)
    map_rel_iff' := hF_le }

/-- Evaluation of `lieSubmoduleInclOrderEmbedding`. -/
@[simp]
theorem lieSubmoduleInclOrderEmbedding_apply
    (B : LieSubalgebra R L) {A : Submodule R L} (hA : IsCompl A (B : Submodule R L))
    [Module.Free R A] [Module.Free R B]
    [LieRingModule B (UniversalEnvelopingAlgebra R B)]
    (hB : ∀ (x : B) (u : UniversalEnvelopingAlgebra R B),
      UniversalEnvelopingAlgebra.ι R x • u = ⁅x, u⁆)
    [LieRingModule L (UniversalEnvelopingAlgebra R L)]
    (hL : ∀ (x : L) (u : UniversalEnvelopingAlgebra R L),
      UniversalEnvelopingAlgebra.ι R x • u = ⁅x, u⁆)
    (P : LieSubmodule R B (UniversalEnvelopingAlgebra R B)) :
    lieSubmoduleInclOrderEmbedding B hA hB hL P =
      LieSubmodule.lieSpan R L
        ((TauCeti.UniversalEnvelopingAlgebra.map R B.incl) ''
          (P : Set (UniversalEnvelopingAlgebra R B))) := by
  unfold lieSubmoduleInclOrderEmbedding
  rfl

/-- Contraction of induced Lie submodules along `UniversalEnvelopingAlgebra.map R B.incl`. -/
theorem mem_lieSpan_image_iff
    (B : LieSubalgebra R L) {A : Submodule R L} (hA : IsCompl A (B : Submodule R L))
    [Module.Free R A] [Module.Free R B]
    [LieRingModule B (UniversalEnvelopingAlgebra R B)]
    (hB : ∀ (x : B) (u : UniversalEnvelopingAlgebra R B),
      UniversalEnvelopingAlgebra.ι R x • u = ⁅x, u⁆)
    [LieRingModule L (UniversalEnvelopingAlgebra R L)]
    (hL : ∀ (x : L) (u : UniversalEnvelopingAlgebra R L),
      UniversalEnvelopingAlgebra.ι R x • u = ⁅x, u⁆)
    (P : LieSubmodule R B (UniversalEnvelopingAlgebra R B))
    (u : UniversalEnvelopingAlgebra R B) :
    TauCeti.UniversalEnvelopingAlgebra.map R B.incl u ∈
        LieSubmodule.lieSpan R L
          ((TauCeti.UniversalEnvelopingAlgebra.map R B.incl) ''
            (P : Set (UniversalEnvelopingAlgebra R B))) ↔
      u ∈ P := by
  rw [← TauCeti.UniversalEnvelopingAlgebra.mem_lieSubmoduleOrderIso hL,
    lieSubmoduleOrderIso_compat_idealIncl B hA hB hL P,
    UniversalEnvelopingAlgebra.idealMapInclOrderEmbedding_apply]
  change (TauCeti.UniversalEnvelopingAlgebra.map R B.incl).toRingHom u ∈
      Ideal.map (TauCeti.UniversalEnvelopingAlgebra.map R B.incl).toRingHom
        (TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso hB P) ↔
    u ∈ P
  rw [← Ideal.mem_comap, UniversalEnvelopingAlgebra.comap_map_incl_eq_self B hA,
    TauCeti.UniversalEnvelopingAlgebra.mem_lieSubmoduleOrderIso hB]

/-- Canonical instantiation of `lieSubmoduleInclOrderEmbedding` using
`TauCeti.UniversalEnvelopingAlgebra.asLieRingModule`. -/
noncomputable def canonicalLieSubmoduleInclOrderEmbedding
    (B : LieSubalgebra R L) {A : Submodule R L} (hA : IsCompl A (B : Submodule R L))
    [Module.Free R A] [Module.Free R B] :
    let _ := TauCeti.UniversalEnvelopingAlgebra.asLieRingModule R B (UniversalEnvelopingAlgebra R B)
    let _ := TauCeti.UniversalEnvelopingAlgebra.asLieRingModule R L (UniversalEnvelopingAlgebra R L)
    LieSubmodule R B (UniversalEnvelopingAlgebra R B) ↪o
      LieSubmodule R L (UniversalEnvelopingAlgebra R L) :=
  let _ := TauCeti.UniversalEnvelopingAlgebra.asLieRingModule R B (UniversalEnvelopingAlgebra R B)
  let _ := TauCeti.UniversalEnvelopingAlgebra.asLieRingModule R L (UniversalEnvelopingAlgebra R L)
  lieSubmoduleInclOrderEmbedding B hA
    (fun x u ↦ (TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket R B _ x u).symm)
    (fun x u ↦ (TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket R L _ x u).symm)

end SubmoduleIdealBridge

/-! ### 5. Relative PBW Retraction and Antipode Compatibility -/

section RelativePBWRetractionAntipode

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- On elements coming from `UniversalEnvelopingAlgebra R B`, every relative PBW retraction
commutes with the enveloping antipode. -/
theorem relativePBWRetraction_antipode_map
    (B : LieSubalgebra R L) {A : Submodule R L} (hA : IsCompl A (B : Submodule R L))
    {ιA : Type w₁} {ιB : Type w₂} (bA : Module.Basis ιA R A) (bB : Module.Basis ιB R B)
    [LinearOrder ιA] [LinearOrder ιB] (u : UniversalEnvelopingAlgebra R B) :
    UniversalEnvelopingAlgebra.relativePBWRetraction B hA bA bB
        (UniversalEnvelopingAlgebra.antipode R
          (TauCeti.UniversalEnvelopingAlgebra.map R B.incl u)) =
      UniversalEnvelopingAlgebra.antipode R u := by
  rw [antipode_map, UniversalEnvelopingAlgebra.relativePBWRetraction_map]

/-- Canonical Lie algebra projection `L →ₗ⁅R⁆ B` along a complementary Lie ideal `I`
(`L = I ⋊ B`), built from `Submodule.projectionOnto`. -/
noncomputable def semidirectProj
    (I : LieIdeal R L) (B : LieSubalgebra R L)
    (hI : IsCompl (I : Submodule R L) (B : Submodule R L)) :
    L →ₗ⁅R⁆ B :=
  let π : L →ₗ[R] B :=
    Submodule.projectionOnto (B : Submodule R L) (I : Submodule R L) hI.symm
  { π with
    map_lie' := fun {x y} ↦ by
      have hdecomp (z : L) : z - (π z : L) ∈ I := by
        have hz : z ∈ (I : Submodule R L) ⊔ (B : Submodule R L) :=
          hI.sup_eq_top ▸ Submodule.mem_top
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
        have hπ : π (a + b) = ⟨b, hb⟩ := by
          rw [map_add, Submodule.projectionOnto_apply_right hI.symm ⟨a, ha⟩,
            Submodule.projectionOnto_apply_left hI.symm ⟨b, hb⟩, zero_add]
        simpa [hπ] using ha
      have h1 : ⁅x - (π x : L), y⁆ ∈ I := by
        rw [← lie_skew]
        exact I.neg_mem (I.lie_mem (hdecomp x))
      have h2 : ⁅(π x : L), y - (π y : L)⁆ ∈ I := I.lie_mem (hdecomp y)
      have hdiff : ⁅x, y⁆ - (⁅π x, π y⁆ : L) ∈ I := by
        have hid : ⁅x, y⁆ - (⁅π x, π y⁆ : L) =
            ⁅x - (π x : L), y⁆ + ⁅(π x : L), y - (π y : L)⁆ := by
          simp only [lie_sub, sub_lie]
          abel
        rw [hid]
        exact I.add_mem h1 h2
      have hπdiff := Submodule.projectionOnto_apply_right hI.symm ⟨_, hdiff⟩
      change π (⁅x, y⁆ - (⁅π x, π y⁆ : B)) = 0 at hπdiff
      rw [map_sub, Submodule.projectionOnto_apply_left hI.symm ⁅π x, π y⁆,
        sub_eq_zero] at hπdiff
      exact hπdiff }

/-- Definitional characterization of `semidirectProj`. -/
theorem semidirectProj_def
    (I : LieIdeal R L) (B : LieSubalgebra R L)
    (hI : IsCompl (I : Submodule R L) (B : Submodule R L)) :
    (semidirectProj I B hI : L →ₗ[R] B) =
      Submodule.projectionOnto (B : Submodule R L) (I : Submodule R L) hI.symm := by
  unfold semidirectProj
  rfl

/-- `semidirectProj` vanishes on the complementary Lie ideal `I`. -/
@[simp]
theorem semidirectProj_apply_of_mem_left
    (I : LieIdeal R L) (B : LieSubalgebra R L)
    (hI : IsCompl (I : Submodule R L) (B : Submodule R L))
    {x : L} (hx : x ∈ I) :
    semidirectProj I B hI x = 0 :=
  Submodule.projectionOnto_apply_right hI.symm ⟨x, hx⟩

/-- `semidirectProj` restricts to the identity on the Lie subalgebra `B`. -/
@[simp]
theorem semidirectProj_apply_of_mem_right
    (I : LieIdeal R L) (B : LieSubalgebra R L)
    (hI : IsCompl (I : Submodule R L) (B : Submodule R L))
    (b : B) :
    semidirectProj I B hI b = b :=
  Submodule.projectionOnto_apply_left hI.symm b

/-- `semidirectProj` is a Lie algebra retraction onto `B`. -/
@[simp]
theorem semidirectProj_comp_incl
    (I : LieIdeal R L) (B : LieSubalgebra R L)
    (hI : IsCompl (I : Submodule R L) (B : Submodule R L)) :
    (semidirectProj I B hI).comp B.incl = LieHom.id :=
  LieHom.ext fun b ↦ semidirectProj_apply_of_mem_right I B hI b

/-- When the complement `I` is a Lie ideal (`L = I ⋊ B`), `relativePBWRetraction` agrees with
the enveloping-algebra homomorphism induced by `semidirectProj I B hI`; in particular it is
multiplicative and independent of the choice of ordered bases. -/
theorem relativePBWRetraction_eq_map_semidirectProj
    (I : LieIdeal R L) (B : LieSubalgebra R L)
    (hI : IsCompl (I : Submodule R L) (B : Submodule R L))
    {ιI : Type w₁} {ιB : Type w₂}
    (bI : Module.Basis ιI R (I : Submodule R L))
    (bB : Module.Basis ιB R B)
    [LinearOrder ιI] [LinearOrder ιB] :
    UniversalEnvelopingAlgebra.relativePBWRetraction B hI bI bB =
      (TauCeti.UniversalEnvelopingAlgebra.map R (semidirectProj I B hI)).toLinearMap := by
  apply (B.relativePBWBasis hI bI bB).ext
  rintro ⟨α, β⟩
  rw [UniversalEnvelopingAlgebra.relativePBWRetraction_relativePBWBasis,
    AlgHom.toLinearMap_apply, B.relativePBWBasis_apply hI bI bB α β, map_mul,
    ← AlgHom.comp_apply, ← TauCeti.UniversalEnvelopingAlgebra.map_comp,
    semidirectProj_comp_incl, TauCeti.UniversalEnvelopingAlgebra.map_id, AlgHom.id_apply,
    TauCeti.UniversalEnvelopingAlgebra.map_pbwMonomial]
  have hzero : (fun i : ιI ↦ semidirectProj I B hI (bI i : L)) = fun _ ↦ 0 :=
    funext fun i ↦ semidirectProj_apply_of_mem_left I B hI (bI i).2
  rw [hzero]
  by_cases hα : α = 0
  · subst hα
    simp [TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_nil]
  · have hne : (α.toMultiset.sort (· ≤ ·)) ≠ [] := by
      intro hnil
      have hcard := congrArg List.length hnil
      rw [Multiset.length_sort, List.length_nil] at hcard
      exact hα (Finsupp.ext fun i ↦ by
        rw [Finsupp.coe_zero, Pi.zero_apply, ← Finsupp.count_toMultiset,
          Multiset.card_eq_zero.mp hcard]; rfl)
    obtain ⟨i₀, l, hl⟩ := List.exists_cons_of_ne_nil hne
    rw [hl, TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_cons, map_zero, zero_mul, zero_mul]
    simp [hα]

/-- When `I` is a complementary Lie ideal, `relativePBWRetraction` is multiplicative on all of
`UniversalEnvelopingAlgebra R L`. -/
theorem relativePBWRetraction_semidirect_mul
    (I : LieIdeal R L) (B : LieSubalgebra R L)
    (hI : IsCompl (I : Submodule R L) (B : Submodule R L))
    {ιI : Type w₁} {ιB : Type w₂}
    (bI : Module.Basis ιI R (I : Submodule R L))
    (bB : Module.Basis ιB R B)
    [LinearOrder ιI] [LinearOrder ιB] (x y : UniversalEnvelopingAlgebra R L) :
    UniversalEnvelopingAlgebra.relativePBWRetraction B hI bI bB (x * y) =
      UniversalEnvelopingAlgebra.relativePBWRetraction B hI bI bB x *
        UniversalEnvelopingAlgebra.relativePBWRetraction B hI bI bB y := by
  rw [relativePBWRetraction_eq_map_semidirectProj]
  simp

/-- **Antipode commutation for semidirect relative PBW retractions**: when `I` is a Lie ideal
complementing `B`, `relativePBWRetraction` commutes with `UniversalEnvelopingAlgebra.antipode` on
every element of `UniversalEnvelopingAlgebra R L`. -/
theorem relativePBWRetraction_antipode_comm
    (I : LieIdeal R L) (B : LieSubalgebra R L)
    (hI : IsCompl (I : Submodule R L) (B : Submodule R L))
    {ιI : Type w₁} {ιB : Type w₂}
    (bI : Module.Basis ιI R (I : Submodule R L))
    (bB : Module.Basis ιB R B)
    [LinearOrder ιI] [LinearOrder ιB] (y : UniversalEnvelopingAlgebra R L) :
    UniversalEnvelopingAlgebra.relativePBWRetraction B hI bI bB
        (UniversalEnvelopingAlgebra.antipode R y) =
      UniversalEnvelopingAlgebra.antipode R
        (UniversalEnvelopingAlgebra.relativePBWRetraction B hI bI bB y) := by
  rw [relativePBWRetraction_eq_map_semidirectProj]
  simp

private def heisenbergCenterSubalgebra : LieSubalgebra ℚ (TauCeti.heisenberg ℚ) where
  carrier := ℚ ∙ TauCeti.heisenbergZ ℚ
  zero_mem' := Submodule.zero_mem _
  add_mem' hx hy := Submodule.add_mem _ hx hy
  smul_mem' c x hx := Submodule.smul_mem _ c hx
  lie_mem' {x y} hx hy := by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
    simp

/-- **Sharpness counterexample**: on the 3-dimensional Heisenberg Lie algebra over `ℚ` with
central subalgebra `B = span{Z}` and non-ideal complement `A = span{X, Y}`, the relative PBW
retraction fails to commute with the antipode on `ι X * ι Y`. -/
theorem exists_relativePBWRetraction_antipode_ne :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℚ L)
      (B : LieSubalgebra ℚ L) (A : Submodule ℚ L) (hA : IsCompl A (B : Submodule ℚ L))
      (bA : Module.Basis (Fin 2) ℚ A) (bB : Module.Basis (Fin 1) ℚ B) (x y : L),
      Module.finrank ℚ L = 3 ∧
      (¬ ∀ (l : L) (a : A), ⁅l, (a : L)⁆ ∈ A) ∧
      UniversalEnvelopingAlgebra.relativePBWRetraction B hA bA bB
          (UniversalEnvelopingAlgebra.antipode ℚ
            (UniversalEnvelopingAlgebra.ι ℚ x * UniversalEnvelopingAlgebra.ι ℚ y)) ≠
        UniversalEnvelopingAlgebra.antipode ℚ
          (UniversalEnvelopingAlgebra.relativePBWRetraction B hA bA bB
            (UniversalEnvelopingAlgebra.ι ℚ x * UniversalEnvelopingAlgebra.ι ℚ y)) := by
  let L := TauCeti.heisenberg ℚ
  let X := TauCeti.heisenbergX ℚ
  let Y := TauCeti.heisenbergY ℚ
  let Z := TauCeti.heisenbergZ ℚ
  let B : LieSubalgebra ℚ L := heisenbergCenterSubalgebra
  let A : Submodule ℚ L := Submodule.span ℚ {X, Y}
  have hX_mem : X ∈ A := Submodule.subset_span (by simp)
  have hY_mem : Y ∈ A := Submodule.subset_span (by simp)
  have hZ_mem : Z ∈ (B : Submodule ℚ L) := Submodule.mem_span_singleton_self Z
  have hZ_not_mem_A : Z ∉ A := by
    intro hZA
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hZA
    have hcoord := congrArg (fun v ↦ TauCeti.heisenbergEquivFun ℚ v 2) hab
    simp [X, Y, Z, TauCeti.heisenbergEquivFun_apply, TauCeti.coe_heisenbergX,
      TauCeti.coe_heisenbergY, TauCeti.coe_heisenbergZ] at hcoord
  have hA : IsCompl A (B : Submodule ℚ L) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨eq_bot_iff.2 fun v hv ↦ ?_, Submodule.eq_top_iff'.2 fun v ↦ ?_⟩
    · obtain ⟨hvA, hvB⟩ := Submodule.mem_inf.1 hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hvB
      by_cases hc : c = 0
      · simp [hc]
      · exact False.elim (hZ_not_mem_A (by simpa [hc] using A.smul_mem c⁻¹ hvA))
    · rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ v]
      exact Submodule.add_mem_sup (A.add_mem (A.smul_mem _ hX_mem) (A.smul_mem _ hY_mem))
        ((B : Submodule ℚ L).smul_mem _ hZ_mem)
  let eA : (Fin 2 → ℚ) ≃ₗ[ℚ] A :=
    { toFun := fun f ↦ f 0 • ⟨X, hX_mem⟩ + f 1 • ⟨Y, hY_mem⟩
      invFun := fun v ↦
        ![TauCeti.heisenbergEquivFun ℚ (v : L) 0, TauCeti.heisenbergEquivFun ℚ (v : L) 1]
      left_inv := fun f ↦ by
        ext i; fin_cases i <;>
          simp [X, Y, TauCeti.heisenbergEquivFun_apply, TauCeti.coe_heisenbergX,
            TauCeti.coe_heisenbergY]
      right_inv := fun v ↦ by
        obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 v.2
        ext1
        have h0 : TauCeti.heisenbergEquivFun ℚ (v : L) 0 = a := by
          rw [← hab]; simp [X, Y, TauCeti.heisenbergEquivFun_apply, TauCeti.coe_heisenbergX,
            TauCeti.coe_heisenbergY]
        have h1 : TauCeti.heisenbergEquivFun ℚ (v : L) 1 = b := by
          rw [← hab]; simp [X, Y, TauCeti.heisenbergEquivFun_apply, TauCeti.coe_heisenbergX,
            TauCeti.coe_heisenbergY]
        simpa [h0, h1, add_comm] using hab
      map_add' := fun f g ↦ by simp [add_smul]; abel
      map_smul' := fun r f ↦ by simp [smul_add, smul_smul] }
  let bA : Module.Basis (Fin 2) ℚ A := (Pi.basisFun ℚ (Fin 2)).map eA
  let eB : (Fin 1 → ℚ) ≃ₗ[ℚ] B :=
    { toFun := fun f ↦ f 0 • ⟨Z, hZ_mem⟩
      invFun := fun v _ ↦ TauCeti.heisenbergEquivFun ℚ (v : L) 2
      left_inv := fun f ↦ by
        ext i; fin_cases i
        simp [Z, TauCeti.heisenbergEquivFun_apply, TauCeti.coe_heisenbergZ]
      right_inv := fun v ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.2
        ext1
        have h2 : TauCeti.heisenbergEquivFun ℚ (v : L) 2 = c := by
          rw [← hc]; simp [TauCeti.heisenbergEquivFun_apply, TauCeti.coe_heisenbergZ]
        simpa [h2] using hc
      map_add' := fun f g ↦ by simp [add_smul]
      map_smul' := fun r f ↦ by simp [smul_smul] }
  let bB : Module.Basis (Fin 1) ℚ B := (Pi.basisFun ℚ (Fin 1)).map eB
  refine ⟨L, inferInstance, inferInstance, B, A, hA, bA, bB, X, Y,
    TauCeti.finrank_heisenberg ℚ, ?_, ?_⟩
  · intro hid
    have hmem : ⁅X, Y⁆ ∈ A := hid X ⟨Y, hY_mem⟩
    rw [TauCeti.lie_heisenbergX_heisenbergY] at hmem
    exact hZ_not_mem_A hmem
  · have hbA0 : (bA 0 : L) = X := by simp [bA, eA, Pi.basisFun_apply]
    have hbA1 : (bA 1 : L) = Y := by simp [bA, eA, Pi.basisFun_apply]
    have hbB0 : (bB 0 : L) = Z := by simp [bB, eB, Pi.basisFun_apply]
    let α₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    have hα₁_ne : α₁ ≠ 0 := fun h0 ↦ by
      have hval := DFunLike.congr_fun h0 0; simp [α₁] at hval
    have hsort : α₁.toMultiset.sort (· ≤ ·) = [0, 1] := by
      have hms : α₁.toMultiset = ({0, 1} : Multiset (Fin 2)) := by
        simp [α₁, Finsupp.toMultiset_add, Finsupp.toMultiset_single]
      rw [hms]
      have hperm : (({0, 1} : Multiset (Fin 2)).sort (· ≤ ·)).Perm [0, 1] :=
        Multiset.coe_eq_coe.mp (Multiset.sort_eq ({0, 1} : Multiset (Fin 2)) (· ≤ ·))
      have hsorted := Multiset.pairwise_sort ({0, 1} : Multiset (Fin 2)) (· ≤ ·)
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hsorted (by simp)
    have hbasisXY :
        B.relativePBWBasis hA bA bB (α₁, 0) =
          UniversalEnvelopingAlgebra.ι ℚ X * UniversalEnvelopingAlgebra.ι ℚ Y := by
      rw [B.relativePBWBasis_apply hA bA bB α₁ 0, hsort,
        TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_cons,
        TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_cons,
        TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_nil, hbA0, hbA1,
        Module.Basis.pbwBasis_zero, map_one, mul_one, mul_one]
    have hretXY :
        UniversalEnvelopingAlgebra.relativePBWRetraction B hA bA bB
          (UniversalEnvelopingAlgebra.ι ℚ X * UniversalEnvelopingAlgebra.ι ℚ Y) = 0 := by
      rw [← hbasisXY, UniversalEnvelopingAlgebra.relativePBWRetraction_relativePBWBasis,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hα₁_ne h))]
    let β₁ : Fin 1 →₀ ℕ := Finsupp.single 0 1
    have hbasisZ :
        B.relativePBWBasis hA bA bB (0, β₁) = UniversalEnvelopingAlgebra.ι ℚ Z := by
      rw [B.relativePBWBasis_apply hA bA bB 0 β₁]
      simp only [Finsupp.toMultiset_zero, Multiset.sort_zero,
        TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_nil, one_mul, β₁,
        Module.Basis.pbwBasis_single, pow_one,
        TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl, hbB0]
    have hantipodeXY :
        UniversalEnvelopingAlgebra.antipode ℚ
            (UniversalEnvelopingAlgebra.ι ℚ X * UniversalEnvelopingAlgebra.ι ℚ Y) =
          B.relativePBWBasis hA bA bB (α₁, 0) - B.relativePBWBasis hA bA bB (0, β₁) := by
      rw [UniversalEnvelopingAlgebra.antipode_mul_antidistrib,
        UniversalEnvelopingAlgebra.antipode_ι, UniversalEnvelopingAlgebra.antipode_ι,
        neg_mul_neg, hbasisXY, hbasisZ]
      have hbr :
          UniversalEnvelopingAlgebra.ι ℚ X * UniversalEnvelopingAlgebra.ι ℚ Y -
            UniversalEnvelopingAlgebra.ι ℚ Y * UniversalEnvelopingAlgebra.ι ℚ X =
            UniversalEnvelopingAlgebra.ι ℚ Z := by
        change _ = UniversalEnvelopingAlgebra.ι ℚ (TauCeti.heisenbergZ ℚ)
        rw [← TauCeti.lie_heisenbergX_heisenbergY (R := ℚ)]
        exact TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_eq_map_ι_lie
          (RingHom.id _) X Y
      rw [← hbr]
      abel
    rw [hretXY, map_zero, hantipodeXY, map_sub,
      UniversalEnvelopingAlgebra.relativePBWRetraction_relativePBWBasis,
      UniversalEnvelopingAlgebra.relativePBWRetraction_relativePBWBasis,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hα₁_ne h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), zero_sub]
    exact neg_ne_zero.mpr (bB.pbwBasis.ne_zero β₁)

end RelativePBWRetractionAntipode

/-! ### 6. Contragredient Lie Module via the Antipode -/

section ContragredientLieModule

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- **Contragredient Lie module representation via the antipode**: on `Module.Dual R M`, the
action of `u : UniversalEnvelopingAlgebra R L` is the dual linear map of the action of
`UniversalEnvelopingAlgebra.antipode R u` on `M`. -/
theorem contragredientLieModule_via_antipode
    {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (u : UniversalEnvelopingAlgebra R L) :
    TauCeti.UniversalEnvelopingAlgebra.representation R L (Module.Dual R M) u =
      (TauCeti.UniversalEnvelopingAlgebra.representation R L M
        (UniversalEnvelopingAlgebra.antipode R u)).dualMap := by
  let ψ : UniversalEnvelopingAlgebra R L →ₐ[R] Module.End R (Module.Dual R M) :=
    { toFun := fun v ↦
        (TauCeti.UniversalEnvelopingAlgebra.representation R L M
          (UniversalEnvelopingAlgebra.antipode R v)).dualMap
      map_one' := by ext f m; simp
      map_mul' := fun a b ↦ by ext f m; simp
      map_zero' := by ext f m; simp
      map_add' := fun a b ↦ by ext f m; simp
      commutes' := fun r ↦ by ext f m; simp }
  change TauCeti.UniversalEnvelopingAlgebra.representation R L (Module.Dual R M) u = ψ u
  have heq : TauCeti.UniversalEnvelopingAlgebra.representation R L (Module.Dual R M) = ψ := by
    apply UniversalEnvelopingAlgebra.hom_ext R
    apply LieHom.ext
    intro x
    ext f m
    simp [ψ]
  exact AlgHom.congr_fun heq u

/-- Pointwise evaluation of `contragredientLieModule_via_antipode`. -/
theorem contragredientLieModule_via_antipode_apply
    {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (u : UniversalEnvelopingAlgebra R L) (f : Module.Dual R M) (m : M) :
    TauCeti.UniversalEnvelopingAlgebra.representation R L (Module.Dual R M) u f m =
      f (TauCeti.UniversalEnvelopingAlgebra.representation R L M
        (UniversalEnvelopingAlgebra.antipode R u) m) := by
  rw [contragredientLieModule_via_antipode, LinearMap.dualMap_apply]

/-- `asModule` version of `contragredientLieModule_via_antipode`: under the enveloping-algebra
module structures `asModule`, `(u • f) m = f (antipode R u • m)`. -/
theorem asModule_dual_smul_apply
    {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (u : UniversalEnvelopingAlgebra R L) (f : Module.Dual R M) (m : M) :
    let _ := TauCeti.UniversalEnvelopingAlgebra.asModule R L (Module.Dual R M)
    let _ := TauCeti.UniversalEnvelopingAlgebra.asModule R L M
    (u • f) m = f (UniversalEnvelopingAlgebra.antipode R u • m) := by
  intro _ _
  rw [TauCeti.UniversalEnvelopingAlgebra.asModule_smul_def,
    TauCeti.UniversalEnvelopingAlgebra.asModule_smul_def]
  exact contragredientLieModule_via_antipode_apply u f m

/-- If `z : L` acts on `M` by the scalar `c : R`, then `z` acts on the contragredient module
`Module.Dual R M` by `-c`. -/
theorem contragredient_central_action
    {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    {z : L} {c : R} (hz : ∀ m : M, ⁅z, m⁆ = c • m) (f : Module.Dual R M) :
    ⁅z, f⁆ = (-c) • f := by
  ext m
  simp [hz]

/-- Lifted representation of `CentralQuotient R z c` on a Lie module `M` where `z` acts by `c`. -/
noncomputable def centralQuotientRepresentation
    {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (z : L) (c : R) (hz : ∀ m : M, ⁅z, m⁆ = c • m) :
    TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z c →ₐ[R] Module.End R M :=
  TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.lift
    (LieModule.toEnd R L M) (by ext m; simp [hz])

/-- On quotient classes `CentralQuotient.mk z c u`, `centralQuotientRepresentation` recovers
`TauCeti.UniversalEnvelopingAlgebra.representation R L M u`. -/
@[simp]
theorem centralQuotientRepresentation_mk
    {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (z : L) (c : R) (hz : ∀ m : M, ⁅z, m⁆ = c • m)
    (u : UniversalEnvelopingAlgebra R L) :
    centralQuotientRepresentation z c hz
        (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk z c u) =
      TauCeti.UniversalEnvelopingAlgebra.representation R L M u := by
  unfold centralQuotientRepresentation
  rw [TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.lift_mk,
    ← TauCeti.UniversalEnvelopingAlgebra.representation_def]

/-- **Central-character sign flip on contragredient representations**: the lifted representation
of `CentralQuotient R z (-c)` on `Module.Dual R M` agrees with the dual of the
`CentralQuotient R z c` representation on `M` composed with the descended antipode. -/
theorem centralQuotient_contragredient_representation
    {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (z : L) (c : R) (hz : ∀ m : M, ⁅z, m⁆ = c • m)
    (a : TauCeti.UniversalEnvelopingAlgebra.CentralQuotient R z (-c)) :
    centralQuotientRepresentation z (-c) (contragredient_central_action hz) a =
      (centralQuotientRepresentation z c hz
        (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.lift
          (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.ι z c)
          (by simp)
          (centralQuotientAntipode z (-c) a))).dualMap := by
  obtain ⟨u, rfl⟩ :=
    TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk_surjective z (-c) a
  rw [centralQuotientRepresentation_mk, centralQuotient_antipode_descent]
  have hcomp :
      (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.lift
          (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.ι z c) (by simp)).comp
        (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk z (- -c)) =
      TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.mk z c := by
    apply UniversalEnvelopingAlgebra.hom_ext R
    apply LieHom.ext
    intro x
    simp [TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.ι_apply]
  have hca := AlgHom.congr_fun hcomp (UniversalEnvelopingAlgebra.antipode R u)
  dsimp only [AlgHom.comp_apply] at hca
  rw [hca, centralQuotientRepresentation_mk]
  exact contragredientLieModule_via_antipode u

/-- Dual of a Lie module homomorphism `M →ₗ⁅R,L⁆ N` as a Lie module homomorphism
`Module.Dual R N →ₗ⁅R,L⁆ Module.Dual R M`. -/
def dualLieModuleHom
    {M : Type w} {N : Type w₁} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
    (f : M →ₗ⁅R,L⁆ N) :
    Module.Dual R N →ₗ⁅R,L⁆ Module.Dual R M where
  toLinearMap := f.toLinearMap.dualMap
  map_lie' {x g} := by ext m; simp [f.map_lie]

/-- Evaluation of `dualLieModuleHom`. -/
@[simp]
theorem dualLieModuleHom_apply
    {M : Type w} {N : Type w₁} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
    (f : M →ₗ⁅R,L⁆ N) (g : Module.Dual R N) :
    dualLieModuleHom f g = g ∘ₗ f.toLinearMap := by
  unfold dualLieModuleHom
  rfl

/-- `dualLieModuleHom` intertwines the contragredient enveloping-algebra representations. -/
theorem dualLieModuleHom_representation
    {M : Type w} {N : Type w₁} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
    (f : M →ₗ⁅R,L⁆ N) (u : UniversalEnvelopingAlgebra R L) (g : Module.Dual R N) :
    dualLieModuleHom f
        (TauCeti.UniversalEnvelopingAlgebra.representation R L (Module.Dual R N) u g) =
      TauCeti.UniversalEnvelopingAlgebra.representation R L (Module.Dual R M) u
        (dualLieModuleHom f g) :=
  TauCeti.UniversalEnvelopingAlgebra.map_representation
    R L (Module.Dual R N) (Module.Dual R M) (dualLieModuleHom f) u g

/-- Non-vacuity witness: on `LieAlgebra.AbelianLie (Fin 2 → ℚ)`, every central quotient
`CentralQuotient ℚ z c` is both left and right Noetherian. -/
theorem witness_abelian_centralQuotient_noetherian
    (z : LieAlgebra.AbelianLie (Fin 2 → ℚ)) (c : ℚ) :
    IsNoetherianRing (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient ℚ z c) ∧
      IsRightNoetherianRing (TauCeti.UniversalEnvelopingAlgebra.CentralQuotient ℚ z c) := by
  have : FiniteDimensional ℚ (LieAlgebra.AbelianLie (Fin 2 → ℚ)) :=
    Module.Finite.equiv (LieAlgebra.AbelianLie.linearEquiv ℚ (Fin 2 → ℚ))
  exact centralQuotient_isTwoSidedNoetherian_of_finiteDimensional z c

/-- Non-vacuity witness: on `LieAlgebra.AbelianLie (Fin 2 → ℚ)` decomposed into coordinate
ideals `I ⊕ B`, the relative PBW retraction commutes with the antipode on a nontrivial
element. -/
theorem witness_abelian_semidirect_retraction_antipode :
    ∃ (I : LieIdeal ℚ (LieAlgebra.AbelianLie (Fin 2 → ℚ)))
      (B : LieSubalgebra ℚ (LieAlgebra.AbelianLie (Fin 2 → ℚ)))
      (hI : IsCompl (I : Submodule ℚ (LieAlgebra.AbelianLie (Fin 2 → ℚ)))
        (B : Submodule ℚ (LieAlgebra.AbelianLie (Fin 2 → ℚ))))
      (bI : Module.Basis (Fin 1) ℚ (I : Submodule ℚ (LieAlgebra.AbelianLie (Fin 2 → ℚ))))
      (bB : Module.Basis (Fin 1) ℚ B)
      (y : UniversalEnvelopingAlgebra ℚ (LieAlgebra.AbelianLie (Fin 2 → ℚ))),
      UniversalEnvelopingAlgebra.relativePBWRetraction B hI bI bB y ≠ 0 ∧
      UniversalEnvelopingAlgebra.relativePBWRetraction B hI bI bB
          (UniversalEnvelopingAlgebra.antipode ℚ y) =
        UniversalEnvelopingAlgebra.antipode ℚ
          (UniversalEnvelopingAlgebra.relativePBWRetraction B hI bI bB y) := by
  let L := LieAlgebra.AbelianLie (Fin 2 → ℚ)
  let e := LieAlgebra.AbelianLie.linearEquiv ℚ (Fin 2 → ℚ)
  let v₀ : L := e ![1, 0]
  let v₁ : L := e ![0, 1]
  let I : LieIdeal ℚ L :=
    { carrier := ℚ ∙ v₀, zero_mem' := Submodule.zero_mem _, add_mem' := Submodule.add_mem _,
      smul_mem' := fun c _ hx ↦ Submodule.smul_mem _ c hx,
      lie_mem := fun _ ↦ by rw [trivial_lie_zero]; exact Submodule.zero_mem _ }
  let B : LieSubalgebra ℚ L :=
    { carrier := ℚ ∙ v₁, zero_mem' := Submodule.zero_mem _, add_mem' := Submodule.add_mem _,
      smul_mem' := fun c _ hx ↦ Submodule.smul_mem _ c hx,
      lie_mem' := fun _ _ ↦ by rw [trivial_lie_zero]; exact Submodule.zero_mem _ }
  have hv₀ : v₀ ∈ (I : Submodule ℚ L) := Submodule.mem_span_singleton_self v₀
  have hv₁ : v₁ ∈ (B : Submodule ℚ L) := Submodule.mem_span_singleton_self v₁
  have hI : IsCompl (I : Submodule ℚ L) (B : Submodule ℚ L) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨eq_bot_iff.2 fun w hw ↦ ?_, Submodule.eq_top_iff'.2 fun w ↦ ?_⟩
    · obtain ⟨hwI, hwB⟩ := Submodule.mem_inf.1 hw
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hwI
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hwB
      have h0 := congrArg (fun x ↦ e.symm x 0) hb
      simp [v₀, v₁] at h0; simp [h0]
    · have hw : w = (e.symm w 0) • v₀ + (e.symm w 1) • v₁ :=
        e.symm.injective (by ext i; fin_cases i <;> simp [v₀, v₁])
      rw [hw]
      exact Submodule.add_mem_sup
        ((I : Submodule ℚ L).smul_mem _ hv₀) ((B : Submodule ℚ L).smul_mem _ hv₁)
  let eI : (Fin 1 → ℚ) ≃ₗ[ℚ] (I : Submodule ℚ L) :=
    { toFun := fun f ↦ ⟨f 0 • v₀, (I : Submodule ℚ L).smul_mem _ hv₀⟩
      invFun := fun w _ ↦ e.symm (w : L) 0
      left_inv := fun f ↦ by ext i; fin_cases i; simp [v₀]
      right_inv := fun w ↦ by
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 w.2; ext1
        have h0 : e.symm (w : L) 0 = a := by rw [← ha]; simp [v₀]
        simpa [h0] using ha
      map_add' := fun _ _ ↦ Subtype.ext (add_smul _ _ v₀)
      map_smul' := fun _ _ ↦ Subtype.ext (smul_smul _ _ v₀).symm }
  let eB : (Fin 1 → ℚ) ≃ₗ[ℚ] B :=
    { toFun := fun f ↦ f 0 • ⟨v₁, hv₁⟩, invFun := fun w _ ↦ e.symm (w : L) 1
      left_inv := fun f ↦ by ext i; fin_cases i; simp [v₁]
      right_inv := fun w ↦ by
        obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 w.2; ext1
        have h1 : e.symm (w : L) 1 = b := by rw [← hb]; simp [v₁]
        simpa [h1] using hb
      map_add' := fun _ _ ↦ by simp [add_smul], map_smul' := fun _ _ ↦ by simp [smul_smul] }
  let bI : Module.Basis (Fin 1) ℚ (I : Submodule ℚ L) := (Pi.basisFun ℚ (Fin 1)).map eI
  let bB : Module.Basis (Fin 1) ℚ B := (Pi.basisFun ℚ (Fin 1)).map eB
  refine ⟨I, B, hI, bI, bB, UniversalEnvelopingAlgebra.ι ℚ v₁, ?_,
    relativePBWRetraction_antipode_comm I B hI bI bB _⟩
  have hbB0 : (bB 0 : L) = v₁ := by simp [bB, eB, Pi.basisFun_apply]
  let β₁ : Fin 1 →₀ ℕ := Finsupp.single 0 1
  have hbasis : B.relativePBWBasis hI bI bB (0, β₁) = UniversalEnvelopingAlgebra.ι ℚ v₁ := by
    rw [B.relativePBWBasis_apply hI bI bB 0 β₁]
    simp only [Finsupp.toMultiset_zero, Multiset.sort_zero,
      TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_nil, one_mul, β₁,
      Module.Basis.pbwBasis_single, pow_one,
      TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl, hbB0]
  rw [← hbasis, UniversalEnvelopingAlgebra.relativePBWRetraction_relativePBWBasis,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
  exact bB.pbwBasis.ne_zero β₁

/-- Non-vacuity witness: a nontrivial 1-dimensional Lie module over `ℚ` with central eigenvalue
`c = 1` whose contragredient dual has eigenvalue `-c = -1 ≠ 1`. -/
theorem witness_contragredient_sign_flip :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℚ L)
      (M : Type) (_ : AddCommGroup M) (_ : Module ℚ M)
      (_ : LieRingModule L M) (_ : LieModule ℚ L M)
      (z : L) (f : Module.Dual ℚ M),
      z ≠ 0 ∧ f ≠ 0 ∧
      (∀ m : M, ⁅z, m⁆ = (1 : ℚ) • m) ∧
      ⁅z, f⁆ = (-1 : ℚ) • f ∧
      ⁅z, f⁆ ≠ f := by
  let e := LieAlgebra.AbelianLie.linearEquiv ℚ ℚ
  let instLRM : LieRingModule (LieAlgebra.AbelianLie ℚ) ℚ :=
    { bracket := fun x m ↦ e.symm x * m
      add_lie := fun _ _ _ ↦ by simp [add_mul]
      lie_add := fun _ _ _ ↦ by simp [mul_add]
      leibniz_lie := fun x y m ↦ by
        change e.symm x * (e.symm y * m) = e.symm ⁅x, y⁆ * m + e.symm y * (e.symm x * m)
        rw [trivial_lie_zero, map_zero, zero_mul, zero_add, mul_left_comm] }
  let instLM : LieModule ℚ (LieAlgebra.AbelianLie ℚ) ℚ :=
    { smul_lie := fun r x m ↦ by
        change e.symm (r • x) * m = r • (e.symm x * m); simp [mul_assoc]
      lie_smul := fun r x m ↦ by
        change e.symm x * (r • m) = r • (e.symm x * m); simp [mul_left_comm] }
  let z : LieAlgebra.AbelianLie ℚ := e 1
  let f : Module.Dual ℚ ℚ := LinearMap.id
  have hz : ∀ m : ℚ, ⁅z, m⁆ = (1 : ℚ) • m := fun m ↦ by
    change e.symm z * m = (1 : ℚ) • m; simp [z]
  have hf : ⁅z, f⁆ = (-1 : ℚ) • f := contragredient_central_action hz f
  refine ⟨LieAlgebra.AbelianLie ℚ, inferInstance, inferInstance, ℚ, inferInstance,
    inferInstance, instLRM, instLM, z, f, ?_, ?_, hz, hf, ?_⟩
  · intro hz0; have h1 := congrArg e.symm hz0; simp [z] at h1
  · intro hf0; have h1 := LinearMap.congr_fun hf0 1; simp [f] at h1
  · intro hff; have h1 := LinearMap.congr_fun (hf.symm.trans hff) 1; simp [f] at h1; norm_num at h1

end ContragredientLieModule

end Algebra.EnvelopingAntipodeInterop

end
