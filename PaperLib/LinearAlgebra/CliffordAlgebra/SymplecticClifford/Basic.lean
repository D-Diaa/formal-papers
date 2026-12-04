module

public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Symplectic Clifford Algebras: Presentation, Ideal Quotient, Universal Property, and Collapses

Over a commutative ring `R`, an `R`-module `V`, and an `R`-bilinear form
`ω : LinearMap.BilinForm R V`, this module constructs the *symplectic Clifford algebra*
(also called the *Weyl algebra of a bilinear space*) `PaperLib.SymplecticClifford ω` as the
quotient of `TensorAlgebra R V` by the canonical commutator relation `[ι v, ι u] = -ω v u`:

1. **Quotient construction and defining relations**: `PaperLib.SymplecticClifford.Rel ω`,
   `PaperLib.SymplecticClifford ω`, canonical `Ring`/`Algebra` instances, quotient surjection
   `PaperLib.SymplecticClifford.mkAlgHom ω`, generator map `PaperLib.SymplecticClifford.ι ω`,
   commutator identities (`PaperLib.SymplecticClifford.ι_mul_ι_sub_ι_mul_ι`,
   `PaperLib.SymplecticClifford.ι_mul_ι_eq`, `PaperLib.SymplecticClifford.lie_ι_ι`, and
   alternating specializations), and scalar consistency relations
   (`PaperLib.SymplecticClifford.algebraMap_self_eq_zero`,
   `PaperLib.SymplecticClifford.algebraMap_add_symm_eq_zero`).
2. **Universal property, extensionality, and generation**: `PaperLib.SymplecticClifford.lift`,
   `PaperLib.SymplecticClifford.lift_ι`, `PaperLib.SymplecticClifford.ι_comp_lift`,
   `PaperLib.SymplecticClifford.algHom_ext`, `PaperLib.SymplecticClifford.algEquiv_ext`,
   `PaperLib.SymplecticClifford.induction_on`, and
   `PaperLib.SymplecticClifford.adjoin_range_ι_eq_top`.
3. **Two-sided ideal presentation**:
   `PaperLib.SymplecticClifford.ideal ω : TwoSidedIdeal (TensorAlgebra R V)`, exact identification
   of the defining congruence (`PaperLib.SymplecticClifford.ringCon_rel_iff_sub_mem_ideal`),
   `PaperLib.SymplecticClifford.ker_mkAlgHom_eq_ideal`, and the canonical $R$-algebra isomorphism
   `PaperLib.SymplecticClifford.equivTwoSidedQuotient` onto
   `(PaperLib.SymplecticClifford.ideal ω).ringCon.Quotient`.
4. **Functoriality**: `PaperLib.SymplecticClifford.map` for form-preserving `R`-linear maps and
   `PaperLib.SymplecticClifford.equiv` for isometric `R`-linear equivalences.
5. **Zero-form collapse and integral nontriviality witnesses**:
   `PaperLib.SymplecticClifford.instCommRingZero`,
   `PaperLib.SymplecticClifford.zeroEquivSymmetricAlgebra` identifying
   `PaperLib.SymplecticClifford 0` with `SymmetricAlgebra R V`, scalar injectivity and
   nontriviality at `ω = 0`, linear independence of powers of `ι 0 1` over `ℤ`, and
   nontriviality/noncommutativity of the standard symplectic form
   `PaperLib.SymplecticClifford.stdSymplecticTwoInt` on `ℤ × ℤ` via differential operators on
   `ℤ[X]`.

## Main declarations

- `PaperLib.SymplecticClifford.Rel`, `PaperLib.SymplecticClifford`,
  `PaperLib.SymplecticClifford.mkAlgHom`, `PaperLib.SymplecticClifford.ι`,
  `PaperLib.SymplecticClifford.ι_mul_ι_sub_ι_mul_ι`, `PaperLib.SymplecticClifford.ι_mul_ι_eq`,
  `PaperLib.SymplecticClifford.lie_ι_ι`.
- `PaperLib.SymplecticClifford.lift`, `PaperLib.SymplecticClifford.lift_ι`,
  `PaperLib.SymplecticClifford.ι_comp_lift`, `PaperLib.SymplecticClifford.algHom_ext`,
  `PaperLib.SymplecticClifford.induction_on`, `PaperLib.SymplecticClifford.adjoin_range_ι_eq_top`.
- `PaperLib.SymplecticClifford.ideal`, `PaperLib.SymplecticClifford.ringCon_rel_iff_sub_mem_ideal`,
  `PaperLib.SymplecticClifford.ker_mkAlgHom_eq_ideal`,
  `PaperLib.SymplecticClifford.equivTwoSidedQuotient`.
- `PaperLib.SymplecticClifford.map`, `PaperLib.SymplecticClifford.equiv`.
- `PaperLib.SymplecticClifford.zeroEquivSymmetricAlgebra`,
  `PaperLib.SymplecticClifford.zeroAlgebraMap_injective`,
  `PaperLib.SymplecticClifford.zero_int_ι_one_pow_linearIndependent`,
  `PaperLib.SymplecticClifford.stdSymplecticTwoInt`,
  `PaperLib.SymplecticClifford.nontrivial_stdSymplecticTwoInt`,
  `PaperLib.SymplecticClifford.ι_stdSymplecticTwoInt_noncomm`,
  `PaperLib.SymplecticClifford.isEmpty_algHom_commRing_stdSymplecticTwoInt`.

## References

- Nicolas Bourbaki, *Algèbre. Chapitre IX*, Springer, 2007, ISBN `978-3-540-35338-6`.
- Albert Crumeyrolle, *Orthogonal and Symplectic Clifford Algebras*, Kluwer Academic Publishers,
  Dordrecht, 1990, <https://doi.org/10.1007/978-94-015-7877-6>.
-/

public section

namespace PaperLib

namespace SymplecticClifford

/-- Generating binary relation on `TensorAlgebra R V` for the symplectic Clifford algebra of a
bilinear form `ω : LinearMap.BilinForm R V`, equating `[ι v, ι u]` with `-ω v u`. -/
inductive Rel {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
    (ω : LinearMap.BilinForm R V) : TensorAlgebra R V → TensorAlgebra R V → Prop
  /-- Elementary commutator relation $[v, u] = -\omega(v, u) \cdot 1$ for $u, v \in V$. -/
  | of (u v : V) :
      Rel ω
        (TensorAlgebra.ι R v * TensorAlgebra.ι R u - TensorAlgebra.ι R u * TensorAlgebra.ι R v)
        (-(algebraMap R (TensorAlgebra R V) (ω v u)))

end SymplecticClifford

/-- The symplectic Clifford algebra $\mathrm{Cl}_s(V, \omega)$ of an `R`-module `V` equipped
with an `R`-bilinear form `ω : LinearMap.BilinForm R V` over a commutative ring `R`, defined as
the quotient of `TensorAlgebra R V` by the commutator relation `SymplecticClifford.Rel ω`. -/
@[expose]
def SymplecticClifford {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
    (ω : LinearMap.BilinForm R V) : Type _ :=
  RingQuot (SymplecticClifford.Rel ω)

namespace SymplecticClifford

section Instances

/-- Ring structure on `SymplecticClifford ω` over `[CommRing R]`, inherited from `RingQuot`. -/
instance instRing {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (ω : LinearMap.BilinForm R V) : Ring (SymplecticClifford ω) :=
  inferInstanceAs (Ring (RingQuot (Rel ω)))

/-- Default `0` inhabitant on `SymplecticClifford ω`. -/
instance instInhabited {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (ω : LinearMap.BilinForm R V) : Inhabited (SymplecticClifford ω) :=
  inferInstanceAs (Inhabited (RingQuot (Rel ω)))

/-- Scalar action on `SymplecticClifford ω` along a scalar tower `S → R`, delegated to `RingQuot`
to prevent `ℕ`- and `ℤ`-scalar diamonds. -/
instance (priority := 900) instSMul {S R V : Type*} [CommSemiring S] [CommRing R] [Algebra S R]
    [AddCommGroup V] [Module S V] [Module R V] [IsScalarTower S R V]
    (ω : LinearMap.BilinForm R V) : SMul S (SymplecticClifford ω) :=
  inferInstanceAs (SMul S (RingQuot (Rel ω)))

/-- `S`-algebra structure on `SymplecticClifford ω` for `[Algebra S R]` and
`[IsScalarTower S R V]`. -/
instance (priority := 900) instAlgebraTower {S R V : Type*} [CommSemiring S] [CommRing R]
    [Algebra S R] [AddCommGroup V] [Module S V] [Module R V] [IsScalarTower S R V]
    (ω : LinearMap.BilinForm R V) : Algebra S (SymplecticClifford ω) :=
  inferInstanceAs (Algebra S (RingQuot (Rel ω)))

/-- Canonical `R`-algebra structure on `SymplecticClifford ω` over `[CommRing R]`. -/
instance instAlgebra {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (ω : LinearMap.BilinForm R V) : Algebra R (SymplecticClifford ω) :=
  inferInstance

/-- Scalar tower compatibility on `SymplecticClifford ω`, delegated to `RingQuot`. -/
instance instIsScalarTower {S T R V : Type*} [CommSemiring S] [CommSemiring T] [CommRing R]
    [SMul S T] [Algebra S R] [Algebra T R] [IsScalarTower S T R] [AddCommGroup V]
    [Module S V] [Module T V] [Module R V] [IsScalarTower S R V] [IsScalarTower T R V]
    (ω : LinearMap.BilinForm R V) : IsScalarTower S T (SymplecticClifford ω) :=
  inferInstanceAs (IsScalarTower S T (RingQuot (Rel ω)))

/-- Commuting scalar actions on `SymplecticClifford ω`, delegated to `RingQuot`. -/
instance instSMulCommClass {S T R V : Type*} [CommSemiring S] [CommSemiring T] [CommRing R]
    [Algebra S R] [Algebra T R] [AddCommGroup V] [Module S V] [Module T V] [Module R V]
    [IsScalarTower S R V] [IsScalarTower T R V]
    (ω : LinearMap.BilinForm R V) : SMulCommClass S T (SymplecticClifford ω) :=
  inferInstanceAs (SMulCommClass S T (RingQuot (Rel ω)))

end Instances

section Generators

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Canonical quotient `R`-algebra homomorphism `TensorAlgebra R V →ₐ[R] SymplecticClifford ω`. -/
def mkAlgHom (ω : LinearMap.BilinForm R V) : TensorAlgebra R V →ₐ[R] SymplecticClifford ω :=
  RingQuot.mkAlgHom R (Rel ω)

/-- Definitional equality unfolding `SymplecticClifford.mkAlgHom ω`. -/
theorem mkAlgHom_def (ω : LinearMap.BilinForm R V) :
    mkAlgHom ω = RingQuot.mkAlgHom R (Rel ω) := by
  unfold mkAlgHom; rfl

/-- `SymplecticClifford.mkAlgHom ω` is surjective. -/
theorem mkAlgHom_surjective (ω : LinearMap.BilinForm R V) :
    Function.Surjective (mkAlgHom ω) :=
  RingQuot.mkAlgHom_surjective R (Rel ω)

/-- Canonical `R`-linear generator map `V →ₗ[R] SymplecticClifford ω` factoring
`TensorAlgebra.ι R` through `RingQuot.mkAlgHom R (Rel ω)`. -/
def ι (ω : LinearMap.BilinForm R V) : V →ₗ[R] SymplecticClifford ω :=
  (RingQuot.mkAlgHom R (Rel ω)).toLinearMap.comp (TensorAlgebra.ι R)

/-- Definitional equality unfolding `SymplecticClifford.ι ω`. -/
theorem ι_def (ω : LinearMap.BilinForm R V) :
    ι ω = (RingQuot.mkAlgHom R (Rel ω)).toLinearMap.comp (TensorAlgebra.ι R) := by
  unfold ι; rfl

/-- Expressing `ι ω v` as `mkAlgHom ω (TensorAlgebra.ι R v)`. -/
@[simp, grind =]
theorem mkAlgHom_ι (ω : LinearMap.BilinForm R V) (v : V) :
    mkAlgHom ω (TensorAlgebra.ι R v) = ι ω v := by
  unfold mkAlgHom ι; rfl

variable {ω : LinearMap.BilinForm R V}

/-- Defining commutation relation in `SymplecticClifford ω`:
`ι ω v * ι ω u - ι ω u * ι ω v = -(algebraMap R (SymplecticClifford ω) (ω v u))`. -/
theorem ι_mul_ι_sub_ι_mul_ι (v u : V) :
    ι ω v * ι ω u - ι ω u * ι ω v = -(algebraMap R (SymplecticClifford ω) (ω v u)) := by
  have h :
      mkAlgHom ω
          (TensorAlgebra.ι R v * TensorAlgebra.ι R u -
            TensorAlgebra.ι R u * TensorAlgebra.ι R v) =
        mkAlgHom ω (-(algebraMap R (TensorAlgebra R V) (ω v u))) :=
    RingQuot.mkAlgHom_rel R (Rel.of (ω := ω) u v)
  rw [map_sub, map_mul, map_mul, map_neg, AlgHom.commutes] at h
  exact h

/-- Reordering identity `ι ω v * ι ω u = ι ω u * ι ω v - algebraMap R _ (ω v u)` in
`SymplecticClifford ω`. -/
theorem ι_mul_ι_eq (v u : V) :
    ι ω v * ι ω u = ι ω u * ι ω v - algebraMap R (SymplecticClifford ω) (ω v u) := by
  rw [sub_eq_add_neg, add_comm, ← ι_mul_ι_sub_ι_mul_ι (ω := ω) v u, sub_add_cancel]

/-- When `ω` is alternating (`ω.IsAlt`), the commutator `ι ω v * ι ω u - ι ω u * ι ω v`
equals `algebraMap R (SymplecticClifford ω) (ω u v)`. -/
theorem ι_mul_ι_sub_ι_mul_ι_of_isAlt (hω : ω.IsAlt) (v u : V) :
    ι ω v * ι ω u - ι ω u * ι ω v = algebraMap R (SymplecticClifford ω) (ω u v) := by
  rw [ι_mul_ι_sub_ι_mul_ι, ← map_neg, hω.neg_eq v u]

/-- In `SymplecticClifford ω`, the diagonal value `ω v v` maps to `0` under `algebraMap`. -/
theorem algebraMap_self_eq_zero (v : V) :
    algebraMap R (SymplecticClifford ω) (ω v v) = 0 := by
  have h := ι_mul_ι_sub_ι_mul_ι (ω := ω) v v
  rw [sub_self, zero_eq_neg] at h
  exact h

/-- In `SymplecticClifford ω`, the symmetrization `ω u v + ω v u` maps to `0` under
`algebraMap`. -/
theorem algebraMap_add_symm_eq_zero (u v : V) :
    algebraMap R (SymplecticClifford ω) (ω u v + ω v u) = 0 := by
  have h1 := ι_mul_ι_sub_ι_mul_ι (ω := ω) u v
  have h2 := ι_mul_ι_sub_ι_mul_ι (ω := ω) v u
  have hsum :
      (ι ω u * ι ω v - ι ω v * ι ω u) + (ι ω v * ι ω u - ι ω u * ι ω v) = 0 := by abel
  rw [h1, h2, ← neg_add, neg_eq_zero, ← map_add] at hsum
  exact hsum

/-- Any `R`-algebra homomorphism out of `SymplecticClifford ω` satisfies the defining
commutation identity on `g ∘ ι ω`. -/
@[simp]
theorem comp_ι_mul_comp_ι_sub {A : Type*} [Ring A] [Algebra R A]
    (g : SymplecticClifford ω →ₐ[R] A) (v u : V) :
    g (ι ω v) * g (ι ω u) - g (ι ω u) * g (ι ω v) = -(algebraMap R A (ω v u)) := by
  rw [← map_mul g, ← map_mul g, ← map_sub g, ι_mul_ι_sub_ι_mul_ι, map_neg g, g.commutes]

section LieBracket

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Under the associative commutator Lie ring structure (`LieRing.ofAssociativeRing`),
`⁅ι ω v, ι ω u⁆ = -(algebraMap R (SymplecticClifford ω) (ω v u))`. -/
theorem lie_ι_ι (v u : V) :
    ⁅ι ω v, ι ω u⁆ = -(algebraMap R (SymplecticClifford ω) (ω v u)) := by
  rw [LieRing.of_associative_ring_bracket, ι_mul_ι_sub_ι_mul_ι]

/-- Under `LieRing.ofAssociativeRing`, when `ω.IsAlt`, `⁅ι ω v, ι ω u⁆` equals
`algebraMap R (SymplecticClifford ω) (ω u v)`. -/
theorem lie_ι_ι_of_isAlt (hω : ω.IsAlt) (v u : V) :
    ⁅ι ω v, ι ω u⁆ = algebraMap R (SymplecticClifford ω) (ω u v) := by
  rw [LieRing.of_associative_ring_bracket, ι_mul_ι_sub_ι_mul_ι_of_isAlt hω v u]

end LieBracket

end Generators

section UniversalProperty

variable {R V A : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Ring A] [Algebra R A]
variable (ω : LinearMap.BilinForm R V)

/-- Compatibility of `TensorAlgebra.lift R f` with `SymplecticClifford.Rel ω` whenever
`f : V →ₗ[R] A` satisfies `[f v, f u] = -(algebraMap R A (ω v u))`. -/
theorem lift_tensorAlgebra_rel
    {f : V →ₗ[R] A} (hf : ∀ u v : V, f v * f u - f u * f v = -(algebraMap R A (ω v u)))
    {x y : TensorAlgebra R V} (hrel : Rel ω x y) :
    TensorAlgebra.lift R f x = TensorAlgebra.lift R f y := by
  rcases hrel with ⟨u, v⟩
  simp only [map_sub, map_mul, map_neg, TensorAlgebra.lift_ι_apply, AlgHom.commutes]
  exact hf u v

/-- Universal property of `SymplecticClifford ω`: `R`-algebra homomorphisms out of
`SymplecticClifford ω` into any associative unital `R`-algebra `A` (`[Ring A] [Algebra R A]`)
correspond bijectively to `R`-linear maps `f : V →ₗ[R] A` satisfying
`f v * f u - f u * f v = -(algebraMap R A (ω v u))` for all `u, v : V`. -/
def lift :
    {f : V →ₗ[R] A // ∀ u v : V, f v * f u - f u * f v = -(algebraMap R A (ω v u))} ≃
      (SymplecticClifford ω →ₐ[R] A) where
  toFun p :=
    RingQuot.liftAlgHom R
      ⟨TensorAlgebra.lift R p.1, fun _ _ hrel ↦ lift_tensorAlgebra_rel ω p.2 hrel⟩
  invFun F := ⟨F.toLinearMap.comp (ι ω), fun u v ↦ comp_ι_mul_comp_ι_sub F v u⟩
  left_inv p := by
    ext v
    exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := R) (s := Rel ω)
      (TensorAlgebra.lift R p.1) (fun _ _ hrel ↦ lift_tensorAlgebra_rel ω p.2 hrel)
      (TensorAlgebra.ι R v)).trans (TensorAlgebra.lift_ι_apply p.1 v)
  right_inv F := by
    let F' : RingQuot (Rel ω) →ₐ[R] A := F
    change RingQuot.liftAlgHom R
      ⟨TensorAlgebra.lift R (F.toLinearMap.comp (ι ω)), _⟩ = F'
    apply RingQuot.ringQuot_ext' R
    apply TensorAlgebra.hom_ext
    ext v
    exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := R) (s := Rel ω)
      (TensorAlgebra.lift R (F.toLinearMap.comp (ι ω))) _
      (TensorAlgebra.ι R v)).trans (TensorAlgebra.lift_ι_apply _ v)

/-- Definitional formula for `SymplecticClifford.lift ω` in terms of `RingQuot.liftAlgHom` and
`TensorAlgebra.lift`. -/
theorem lift_def
    (p : {f : V →ₗ[R] A // ∀ u v : V, f v * f u - f u * f v = -(algebraMap R A (ω v u))}) :
    lift ω p =
      RingQuot.liftAlgHom R
        ⟨TensorAlgebra.lift R p.1, fun _ _ hrel ↦ lift_tensorAlgebra_rel ω p.2 hrel⟩ := by
  unfold lift; rfl

/-- Evaluating `SymplecticClifford.lift ω p` on `ι ω v` returns `p.1 v`. -/
@[simp, grind =]
theorem lift_ι
    (p : {f : V →ₗ[R] A // ∀ u v : V, f v * f u - f u * f v = -(algebraMap R A (ω v u))})
    (v : V) : lift ω p (ι ω v) = p.1 v :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (S := R) (s := Rel ω)
    (TensorAlgebra.lift R p.1) (fun _ _ hrel ↦ lift_tensorAlgebra_rel ω p.2 hrel)
    (TensorAlgebra.ι R v)).trans (TensorAlgebra.lift_ι_apply p.1 v)

/-- Precomposing `SymplecticClifford.lift ω p` with `ι ω` recovers `p.1`. -/
@[simp, grind =]
theorem ι_comp_lift
    (p : {f : V →ₗ[R] A // ∀ u v : V, f v * f u - f u * f v = -(algebraMap R A (ω v u))}) :
    (lift ω p).toLinearMap.comp (ι ω) = p.1 :=
  LinearMap.ext (lift_ι ω p)

/-- Applying `(SymplecticClifford.lift ω).symm` to an algebra homomorphism `F` extracts
`F.toLinearMap.comp (ι ω)`. -/
@[simp, grind =]
theorem lift_symm_apply (F : SymplecticClifford ω →ₐ[R] A) :
    ((lift ω).symm F : V →ₗ[R] A) = F.toLinearMap.comp (ι ω) := by
  unfold lift; rfl

variable {ω}

/-- Uniqueness characterization of `SymplecticClifford.lift ω`. -/
theorem lift_unique
    (p : {f : V →ₗ[R] A // ∀ u v : V, f v * f u - f u * f v = -(algebraMap R A (ω v u))})
    (g : SymplecticClifford ω →ₐ[R] A) :
    g.toLinearMap.comp (ι ω) = p.1 ↔ g = lift ω p := by
  refine Iff.trans ?_ ((lift ω : _ ≃ (SymplecticClifford ω →ₐ[R] A)).symm_apply_eq)
  rw [Subtype.ext_iff, lift_symm_apply]

/-- Lifting `g.toLinearMap.comp (ι ω)` recovers `g`. -/
@[simp]
theorem lift_comp_ι (g : SymplecticClifford ω →ₐ[R] A) :
    lift ω ⟨g.toLinearMap.comp (ι ω), fun u v ↦ comp_ι_mul_comp_ι_sub g v u⟩ = g :=
  (lift ω).apply_symm_apply g

/-- Two `R`-algebra homomorphisms out of `SymplecticClifford ω` coincide if they agree after
precomposition with `ι ω`. -/
@[ext (iff := false) 1100]
theorem algHom_ext {f g : SymplecticClifford ω →ₐ[R] A}
    (h : f.toLinearMap.comp (ι ω) = g.toLinearMap.comp (ι ω)) : f = g := by
  apply (lift ω).symm.injective
  ext1
  exact h

/-- Pointwise iff characterization of `SymplecticClifford.algHom_ext`. -/
theorem algHom_ext_iff {f g : SymplecticClifford ω →ₐ[R] A} :
    f = g ↔ ∀ v : V, f (ι ω v) = g (ι ω v) :=
  ⟨fun h v ↦ congrArg (· (ι ω v)) h, fun h ↦ algHom_ext (LinearMap.ext h)⟩

/-- Two `R`-algebra equivalences out of `SymplecticClifford ω` coincide if they agree after
precomposition with `ι ω`. -/
@[ext (iff := false) 1100]
theorem algEquiv_ext {f g : SymplecticClifford ω ≃ₐ[R] A}
    (h : f.toAlgHom.toLinearMap.comp (ι ω) = g.toAlgHom.toLinearMap.comp (ι ω)) : f = g :=
  AlgEquiv.coe_toAlgHom_injective (algHom_ext h)

/-- Pointwise iff characterization of `SymplecticClifford.algEquiv_ext`. -/
theorem algEquiv_ext_iff {f g : SymplecticClifford ω ≃ₐ[R] A} :
    f = g ↔ ∀ v : V, f (ι ω v) = g (ι ω v) :=
  ⟨fun h v ↦ congrArg (· (ι ω v)) h, fun h ↦ algEquiv_ext (LinearMap.ext h)⟩

/-- Structural induction on `SymplecticClifford ω`: any predicate holding on scalars from `R`
and generators `ι ω v`, and closed under addition and multiplication, holds everywhere on
`SymplecticClifford ω`. -/
@[elab_as_elim]
theorem induction_on {motive : SymplecticClifford ω → Prop} (x : SymplecticClifford ω)
    (halg : ∀ r : R, motive (algebraMap R (SymplecticClifford ω) r))
    (hι : ∀ v : V, motive (ι ω v))
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (hmul : ∀ a b, motive a → motive b → motive (a * b)) : motive x := by
  obtain ⟨u, rfl⟩ := mkAlgHom_surjective ω x
  induction u using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact halg r
  | ι v => exact hι v
  | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb

variable (ω) in
/-- The range of `ι ω` generates `SymplecticClifford ω` as an `R`-algebra. -/
@[simp]
theorem adjoin_range_ι_eq_top : Algebra.adjoin R (Set.range (ι ω)) = ⊤ := by
  refine top_unique fun x hx ↦ ?_
  clear hx
  induction x using induction_on with
  | halg r => exact algebraMap_mem _ r
  | hι v => exact Algebra.subset_adjoin (Set.mem_range_self v)
  | hadd _ _ ha hb => exact add_mem ha hb
  | hmul _ _ ha hb => exact mul_mem ha hb

/-- The range of `SymplecticClifford.lift ω p` equals the `R`-subalgebra generated by
`Set.range p.1`. -/
@[simp]
theorem range_lift
    (p : {f : V →ₗ[R] A // ∀ u v : V, f v * f u - f u * f v = -(algebraMap R A (ω v u))}) :
    (lift ω p).range = Algebra.adjoin R (Set.range p.1) := by
  simp_rw [← Algebra.map_top, ← adjoin_range_ι_eq_top ω, AlgHom.map_adjoin, ← Set.range_comp,
    Function.comp_def, lift_ι]

end UniversalProperty

section IdealQuotient

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The defining two-sided ideal of `TensorAlgebra R V` for `SymplecticClifford ω`, spanned by
all elements `ι R v * ι R u - ι R u * ι R v + algebraMap R (TensorAlgebra R V) (ω v u)`. -/
def ideal (ω : LinearMap.BilinForm R V) : TwoSidedIdeal (TensorAlgebra R V) :=
  TwoSidedIdeal.span
    {x | ∃ u v : V,
      x = TensorAlgebra.ι R v * TensorAlgebra.ι R u - TensorAlgebra.ι R u * TensorAlgebra.ι R v +
        algebraMap R (TensorAlgebra R V) (ω v u)}

/-- Definitional equality for `SymplecticClifford.ideal`. -/
theorem ideal_def (ω : LinearMap.BilinForm R V) :
    ideal ω =
      TwoSidedIdeal.span
        {x | ∃ u v : V,
          x = TensorAlgebra.ι R v * TensorAlgebra.ι R u -
            TensorAlgebra.ι R u * TensorAlgebra.ι R v +
            algebraMap R (TensorAlgebra R V) (ω v u)} := by
  unfold ideal; rfl

variable {ω : LinearMap.BilinForm R V}

/-- Every defining generator lies in `SymplecticClifford.ideal ω`. -/
@[simp]
theorem gen_mem_ideal (u v : V) :
    TensorAlgebra.ι R v * TensorAlgebra.ι R u - TensorAlgebra.ι R u * TensorAlgebra.ι R v +
      algebraMap R (TensorAlgebra R V) (ω v u) ∈ ideal ω :=
  TwoSidedIdeal.subset_span ⟨u, v, rfl⟩

/-- Two elements of `TensorAlgebra R V` are equivalent under `RingQuot.ringCon (Rel ω)` if and
only if their difference lies in `SymplecticClifford.ideal ω`. -/
theorem ringCon_rel_iff_sub_mem_ideal {x y : TensorAlgebra R V} :
    RingQuot.ringCon (Rel ω) x y ↔ x - y ∈ ideal ω := by
  rw [← TwoSidedIdeal.rel_iff, ideal_def]
  constructor
  · intro h
    change Relation.EqvGen (RingQuot.Rel (Rel ω)) x y at h
    rw [RingQuot.eqvGen_rel_eq] at h
    refine RingCon.ringConGen_le.mpr (fun a b hab ↦ ?_) h
    rcases hab with ⟨u, v⟩
    rw [TwoSidedIdeal.rel_iff, sub_neg_eq_add]
    exact TwoSidedIdeal.subset_span ⟨u, v, rfl⟩
  · intro h
    refine RingCon.ringConGen_le.mpr (fun a b hab ↦ ?_) h
    rcases hab with ⟨u, v, hab⟩
    have hrel :
        RingQuot.ringCon (Rel ω)
          (TensorAlgebra.ι R v * TensorAlgebra.ι R u -
            TensorAlgebra.ι R u * TensorAlgebra.ι R v)
          (-(algebraMap R (TensorAlgebra R V) (ω v u))) :=
      Relation.EqvGen.rel _ _ (RingQuot.Rel.of (Rel.of u v))
    have hzero : RingQuot.ringCon (Rel ω) (a - b) 0 := by
      rw [hab, ← neg_add_cancel (algebraMap R (TensorAlgebra R V) (ω v u))]
      exact (RingQuot.ringCon (Rel ω)).add hrel ((RingQuot.ringCon (Rel ω)).refl _)
    simpa only [sub_add_cancel, zero_add] using
      (RingQuot.ringCon (Rel ω)).add hzero ((RingQuot.ringCon (Rel ω)).refl b)

/-- Equality of ring congruences `RingQuot.ringCon (Rel ω) = (SymplecticClifford.ideal ω).ringCon`.
-/
theorem ringCon_eq_ideal_ringCon :
    RingQuot.ringCon (Rel ω) = (ideal ω).ringCon :=
  RingCon.ext fun x y ↦ ringCon_rel_iff_sub_mem_ideal.trans (TwoSidedIdeal.rel_iff _ x y).symm

/-- Two elements of `TensorAlgebra R V` have equal images under `SymplecticClifford.mkAlgHom ω` if
and only if they are related by `RingQuot.ringCon (Rel ω)`. -/
theorem mkAlgHom_eq_iff {x y : TensorAlgebra R V} :
    mkAlgHom ω x = mkAlgHom ω y ↔ RingQuot.ringCon (Rel ω) x y := by
  constructor
  · intro h
    let c := RingQuot.ringCon (Rel ω)
    let φ : SymplecticClifford ω →ₐ[R] c.Quotient :=
      RingQuot.liftAlgHom R ⟨RingCon.mkₐ R c, fun a b hab ↦
        Quotient.sound (Relation.EqvGen.rel _ _ (RingQuot.Rel.of hab))⟩
    have hφ : ∀ z : TensorAlgebra R V, φ (mkAlgHom ω z) = c.mkₐ R z :=
      RingQuot.liftAlgHom_mkAlgHom_apply (S := R) (RingCon.mkₐ R c) _
    have hq : c.mkₐ R x = c.mkₐ R y := by rw [← hφ x, ← hφ y, h]
    exact Quotient.exact hq
  · intro h
    change Relation.EqvGen (RingQuot.Rel (Rel ω)) x y at h
    induction h with
    | rel _ _ hrel =>
      induction hrel with
      | of h0 => exact RingQuot.mkAlgHom_rel R h0
      | add_left _ ih => rw [map_add, map_add, ih]
      | mul_left _ ih => rw [map_mul, map_mul, ih]
      | mul_right _ ih => rw [map_mul, map_mul, ih]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The two-sided ideal kernel of `SymplecticClifford.mkAlgHom ω` equals
`SymplecticClifford.ideal ω`. -/
theorem ker_mkAlgHom_eq_ideal : TwoSidedIdeal.ker (mkAlgHom ω) = ideal ω := by
  ext x
  rw [TwoSidedIdeal.mem_ker, ← map_zero (mkAlgHom ω), mkAlgHom_eq_iff,
    ringCon_rel_iff_sub_mem_ideal, sub_zero]

/-- Compatibility of `RingCon.mkₐ R (ideal ω).ringCon ∘ₗ TensorAlgebra.ι R` with the defining
commutator relation of `SymplecticClifford ω`. -/
theorem mkₐ_ideal_comm (ω : LinearMap.BilinForm R V) (u v : V) :
    ((RingCon.mkₐ R (ideal ω).ringCon).toLinearMap.comp (TensorAlgebra.ι R)) v *
        ((RingCon.mkₐ R (ideal ω).ringCon).toLinearMap.comp (TensorAlgebra.ι R)) u -
      ((RingCon.mkₐ R (ideal ω).ringCon).toLinearMap.comp (TensorAlgebra.ι R)) u *
        ((RingCon.mkₐ R (ideal ω).ringCon).toLinearMap.comp (TensorAlgebra.ι R)) v =
      -(algebraMap R (ideal ω).ringCon.Quotient (ω v u)) := by
  let q := RingCon.mkₐ R (ideal ω).ringCon
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, ← map_mul q, ← map_mul q, ← map_sub q, ← q.commutes, ← map_neg q,
    RingCon.mkₐ_apply, RingCon.mkₐ_apply]
  refine Quotient.sound ((TwoSidedIdeal.rel_iff (ideal ω) _ _).mpr ?_)
  rw [sub_neg_eq_add]
  exact gen_mem_ideal u v

variable (ω) in
/-- Canonical `R`-algebra isomorphism identifying `SymplecticClifford ω` with the two-sided
ideal quotient `(SymplecticClifford.ideal ω).ringCon.Quotient`. -/
def equivTwoSidedQuotient :
    SymplecticClifford ω ≃ₐ[R] (ideal ω).ringCon.Quotient :=
  AlgEquiv.ofAlgHom
    (lift ω ⟨(RingCon.mkₐ R (ideal ω).ringCon).toLinearMap.comp (TensorAlgebra.ι R),
      mkₐ_ideal_comm ω⟩)
    (RingCon.liftₐ (ideal ω).ringCon (mkAlgHom ω) fun x y hxy ↦
      mkAlgHom_eq_iff.mpr
        (ringCon_rel_iff_sub_mem_ideal.mpr ((TwoSidedIdeal.rel_iff _ x y).mp hxy)))
    (by
      apply RingCon.Quotient.hom_extₐ
      apply TensorAlgebra.hom_ext
      ext v
      simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_id, LinearMap.id_apply]
      exact lift_ι ω _ v)
    (algHom_ext_iff.mpr fun v ↦ by
      rw [AlgHom.comp_apply, lift_ι, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        AlgHom.id_apply]
      rfl)

/-- Definitional formula for `(SymplecticClifford.equivTwoSidedQuotient ω).toAlgHom`. -/
theorem equivTwoSidedQuotient_def :
    (equivTwoSidedQuotient ω).toAlgHom =
      lift ω ⟨(RingCon.mkₐ R (ideal ω).ringCon).toLinearMap.comp (TensorAlgebra.ι R),
        mkₐ_ideal_comm ω⟩ :=
  algHom_ext_iff.mpr fun v ↦ by
    change equivTwoSidedQuotient ω (ι ω v) = _
    simp only [equivTwoSidedQuotient, AlgEquiv.ofAlgHom_apply, lift_ι, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply]

/-- `SymplecticClifford.equivTwoSidedQuotient ω` sends quotient representatives in
`SymplecticClifford ω` to cosets modulo `SymplecticClifford.ideal ω`. -/
@[simp, grind =]
theorem equivTwoSidedQuotient_mk (x : TensorAlgebra R V) :
    equivTwoSidedQuotient ω (mkAlgHom ω x) =
      RingCon.mkₐ R (ideal ω).ringCon x := by
  have hcomp :
      (equivTwoSidedQuotient ω).toAlgHom.comp (mkAlgHom ω) =
        RingCon.mkₐ R (ideal ω).ringCon := by
    apply TensorAlgebra.hom_ext
    ext v
    simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      mkAlgHom_ι, equivTwoSidedQuotient_def, lift_ι]
  exact AlgHom.congr_fun hcomp x

/-- `SymplecticClifford.equivTwoSidedQuotient ω` sends `ι ω v` to the coset of
`TensorAlgebra.ι R v`. -/
@[simp, grind =]
theorem equivTwoSidedQuotient_ι (v : V) :
    equivTwoSidedQuotient ω (ι ω v) = RingCon.mkₐ R (ideal ω).ringCon (TensorAlgebra.ι R v) :=
  equivTwoSidedQuotient_mk (TensorAlgebra.ι R v)

/-- The inverse of `SymplecticClifford.equivTwoSidedQuotient ω` sends cosets modulo
`SymplecticClifford.ideal ω` to `SymplecticClifford.mkAlgHom ω`. -/
@[simp, grind =]
theorem equivTwoSidedQuotient_symm_mk (x : TensorAlgebra R V) :
    (equivTwoSidedQuotient ω).symm (x : (ideal ω).ringCon.Quotient) =
      mkAlgHom ω x := by
  apply (equivTwoSidedQuotient ω).injective
  simp [equivTwoSidedQuotient_mk]

/-- The inverse of `SymplecticClifford.equivTwoSidedQuotient ω` sends the coset of
`TensorAlgebra.ι R v` to `ι ω v`. -/
@[grind =]
theorem equivTwoSidedQuotient_symm_ι (v : V) :
    (equivTwoSidedQuotient ω).symm (RingCon.mkₐ R (ideal ω).ringCon (TensorAlgebra.ι R v)) =
      ι ω v := by
  rw [RingCon.mkₐ_apply]
  exact equivTwoSidedQuotient_symm_mk (TensorAlgebra.ι R v)

end IdealQuotient

section Functoriality

variable {R V₁ V₂ V₃ : Type*} [CommRing R]
variable [AddCommGroup V₁] [Module R V₁]
variable [AddCommGroup V₂] [Module R V₂]
variable [AddCommGroup V₃] [Module R V₃]

/-- Functorial `R`-algebra homomorphism `SymplecticClifford ω₁ →ₐ[R] SymplecticClifford ω₂`
induced by a form-preserving `R`-linear map `f : V₁ →ₗ[R] V₂`. -/
def map {ω₁ : LinearMap.BilinForm R V₁} {ω₂ : LinearMap.BilinForm R V₂}
    (f : V₁ →ₗ[R] V₂) (hf : ∀ u v : V₁, ω₂ (f v) (f u) = ω₁ v u) :
    SymplecticClifford ω₁ →ₐ[R] SymplecticClifford ω₂ :=
  lift ω₁ ⟨(ι ω₂).comp f, fun u v ↦ by
    simp only [LinearMap.comp_apply, ι_mul_ι_sub_ι_mul_ι, hf u v]⟩

/-- Definitional formula for `SymplecticClifford.map`. -/
theorem map_def {ω₁ : LinearMap.BilinForm R V₁} {ω₂ : LinearMap.BilinForm R V₂}
    (f : V₁ →ₗ[R] V₂) (hf : ∀ u v : V₁, ω₂ (f v) (f u) = ω₁ v u) :
    map f hf =
      lift ω₁ ⟨(ι ω₂).comp f, fun u v ↦ by
        simp only [LinearMap.comp_apply, ι_mul_ι_sub_ι_mul_ι, hf u v]⟩ := by
  unfold map; rfl

/-- `SymplecticClifford.map f hf` maps `ι ω₁ v` to `ι ω₂ (f v)`. -/
@[simp, grind =]
theorem map_ι {ω₁ : LinearMap.BilinForm R V₁} {ω₂ : LinearMap.BilinForm R V₂}
    (f : V₁ →ₗ[R] V₂) (hf : ∀ u v : V₁, ω₂ (f v) (f u) = ω₁ v u) (v : V₁) :
    map f hf (ι ω₁ v) = ι ω₂ (f v) := lift_ι ω₁ _ v

/-- Precomposing `SymplecticClifford.map f hf` with `ι ω₁` yields `(ι ω₂).comp f`. -/
@[simp]
theorem map_comp_ι {ω₁ : LinearMap.BilinForm R V₁} {ω₂ : LinearMap.BilinForm R V₂}
    (f : V₁ →ₗ[R] V₂) (hf : ∀ u v : V₁, ω₂ (f v) (f u) = ω₁ v u) :
    (map f hf).toLinearMap.comp (ι ω₁) = (ι ω₂).comp f := ι_comp_lift ω₁ _

/-- `SymplecticClifford.map` sends the identity linear map to `AlgHom.id`. -/
@[simp]
theorem map_id (ω : LinearMap.BilinForm R V₁)
    (hf : ∀ u v : V₁, ω (LinearMap.id v) (LinearMap.id u) = ω v u) :
    map (ω₁ := ω) (ω₂ := ω) LinearMap.id hf = AlgHom.id R (SymplecticClifford ω) :=
  algHom_ext_iff.mpr fun v ↦ by simp

/-- `SymplecticClifford.map` preserves composition of form-preserving linear maps. -/
@[simp]
theorem map_comp {ω₁ : LinearMap.BilinForm R V₁} {ω₂ : LinearMap.BilinForm R V₂}
    {ω₃ : LinearMap.BilinForm R V₃}
    (g : V₂ →ₗ[R] V₃) (hg : ∀ u v : V₂, ω₃ (g v) (g u) = ω₂ v u)
    (f : V₁ →ₗ[R] V₂) (hf : ∀ u v : V₁, ω₂ (f v) (f u) = ω₁ v u) :
    (map g hg).comp (map f hf) =
      map (g.comp f) (fun u v ↦ (hg (f u) (f v)).trans (hf u v)) :=
  algHom_ext_iff.mpr fun v ↦ by simp

/-- If a form-preserving linear map `f : V₁ →ₗ[R] V₂` is surjective, then `SymplecticClifford.map`
is surjective. -/
theorem map_surjective {ω₁ : LinearMap.BilinForm R V₁} {ω₂ : LinearMap.BilinForm R V₂}
    (f : V₁ →ₗ[R] V₂) (hf : ∀ u v : V₁, ω₂ (f v) (f u) = ω₁ v u)
    (hsurj : Function.Surjective f) : Function.Surjective (map f hf) := by
  intro y
  induction y using induction_on with
  | halg r => exact ⟨algebraMap R _ r, AlgHom.commutes _ r⟩
  | hι w => obtain ⟨v, rfl⟩ := hsurj w; exact ⟨ι ω₁ v, map_ι f hf v⟩
  | hadd _ _ hx hy => obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, map_add _ a b⟩
  | hmul _ _ hx hy => obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, map_mul _ a b⟩

/-- The inverse of an isometric linear equivalence preserves bilinear forms in reverse. -/
theorem symm_preserves_form {ω₁ : LinearMap.BilinForm R V₁} {ω₂ : LinearMap.BilinForm R V₂}
    (e : V₁ ≃ₗ[R] V₂) (he : ∀ u v : V₁, ω₂ (e v) (e u) = ω₁ v u) :
    ∀ u v : V₂, ω₁ (e.symm v) (e.symm u) = ω₂ v u := fun u v ↦ by
  have h := (he (e.symm u) (e.symm v)).symm
  simpa only [LinearEquiv.apply_symm_apply] using h

/-- Functorial `R`-algebra isomorphism `SymplecticClifford ω₁ ≃ₐ[R] SymplecticClifford ω₂`
induced by an isometric `R`-linear equivalence `e : V₁ ≃ₗ[R] V₂`. -/
def equiv {ω₁ : LinearMap.BilinForm R V₁} {ω₂ : LinearMap.BilinForm R V₂}
    (e : V₁ ≃ₗ[R] V₂) (he : ∀ u v : V₁, ω₂ (e v) (e u) = ω₁ v u) :
    SymplecticClifford ω₁ ≃ₐ[R] SymplecticClifford ω₂ :=
  AlgEquiv.ofAlgHom (map e.toLinearMap he) (map e.symm.toLinearMap (symm_preserves_form e he))
    (algHom_ext_iff.mpr fun v ↦ by simp) (algHom_ext_iff.mpr fun v ↦ by simp)

/-- Definitional formula for `(SymplecticClifford.equiv e he).toAlgHom`. -/
theorem equiv_def {ω₁ : LinearMap.BilinForm R V₁} {ω₂ : LinearMap.BilinForm R V₂}
    (e : V₁ ≃ₗ[R] V₂) (he : ∀ u v : V₁, ω₂ (e v) (e u) = ω₁ v u) :
    (equiv e he).toAlgHom = map e.toLinearMap he := by
  unfold equiv; rfl

/-- Coercing `SymplecticClifford.equiv e he` to `AlgHom` recovers `SymplecticClifford.map`. -/
@[simp]
theorem equiv_toAlgHom {ω₁ : LinearMap.BilinForm R V₁} {ω₂ : LinearMap.BilinForm R V₂}
    (e : V₁ ≃ₗ[R] V₂) (he : ∀ u v : V₁, ω₂ (e v) (e u) = ω₁ v u) :
    (equiv e he : SymplecticClifford ω₁ →ₐ[R] SymplecticClifford ω₂) =
      map e.toLinearMap he := by
  unfold equiv; rfl

/-- `SymplecticClifford.equiv e he` sends `ι ω₁ v` to `ι ω₂ (e v)`. -/
@[simp, grind =]
theorem equiv_ι {ω₁ : LinearMap.BilinForm R V₁} {ω₂ : LinearMap.BilinForm R V₂}
    (e : V₁ ≃ₗ[R] V₂) (he : ∀ u v : V₁, ω₂ (e v) (e u) = ω₁ v u) (v : V₁) :
    equiv e he (ι ω₁ v) = ι ω₂ (e v) := map_ι e.toLinearMap he v

/-- `(SymplecticClifford.equiv e he).symm` sends `ι ω₂ v` to `ι ω₁ (e.symm v)`. -/
@[simp, grind =]
theorem equiv_symm_ι {ω₁ : LinearMap.BilinForm R V₁} {ω₂ : LinearMap.BilinForm R V₂}
    (e : V₁ ≃ₗ[R] V₂) (he : ∀ u v : V₁, ω₂ (e v) (e u) = ω₁ v u) (v : V₂) :
    (equiv e he).symm (ι ω₂ v) = ι ω₁ (e.symm v) :=
  map_ι e.symm.toLinearMap (symm_preserves_form e he) v

/-- `SymplecticClifford.equiv` sends `LinearEquiv.refl` to `AlgEquiv.refl`. -/
@[simp]
theorem equiv_refl (ω : LinearMap.BilinForm R V₁)
    (he : ∀ u v : V₁, ω (LinearEquiv.refl R V₁ v) (LinearEquiv.refl R V₁ u) = ω v u) :
    equiv (ω₁ := ω) (ω₂ := ω) (LinearEquiv.refl R V₁) he = AlgEquiv.refl :=
  algEquiv_ext_iff.mpr fun v ↦ by simp

/-- `SymplecticClifford.equiv` respects composition (`AlgEquiv.trans`). -/
@[simp]
theorem equiv_trans {ω₁ : LinearMap.BilinForm R V₁} {ω₂ : LinearMap.BilinForm R V₂}
    {ω₃ : LinearMap.BilinForm R V₃}
    (e₁₂ : V₁ ≃ₗ[R] V₂) (he₁₂ : ∀ u v : V₁, ω₂ (e₁₂ v) (e₁₂ u) = ω₁ v u)
    (e₂₃ : V₂ ≃ₗ[R] V₃) (he₂₃ : ∀ u v : V₂, ω₃ (e₂₃ v) (e₂₃ u) = ω₂ v u) :
    (equiv e₁₂ he₁₂).trans (equiv e₂₃ he₂₃) =
      equiv (e₁₂.trans e₂₃) (fun u v ↦ by rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
        he₂₃ (e₁₂ u) (e₁₂ v), he₁₂ u v]) :=
  algEquiv_ext_iff.mpr fun v ↦ by
    rw [AlgEquiv.trans_apply, equiv_ι, equiv_ι, equiv_ι, LinearEquiv.trans_apply]

/-- Symmetry of `SymplecticClifford.equiv` inverts the underlying isometric linear equivalence. -/
theorem equiv_symm {ω₁ : LinearMap.BilinForm R V₁} {ω₂ : LinearMap.BilinForm R V₂}
    (e : V₁ ≃ₗ[R] V₂) (he : ∀ u v : V₁, ω₂ (e v) (e u) = ω₁ v u) :
    (equiv e he).symm = equiv e.symm (symm_preserves_form e he) := by
  unfold equiv; rfl

end Functoriality

section ZeroForm

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private theorem ι_zero_comm (v : V) (b : SymplecticClifford (0 : LinearMap.BilinForm R V)) :
    ι (0 : LinearMap.BilinForm R V) v * b = b * ι (0 : LinearMap.BilinForm R V) v := by
  induction b using induction_on with
  | halg r => exact (Algebra.commutes r _).symm
  | hι u =>
    have h := ι_mul_ι_sub_ι_mul_ι (ω := (0 : LinearMap.BilinForm R V)) v u
    simp only [LinearMap.BilinForm.zero_apply, map_zero, neg_zero, sub_eq_zero] at h
    exact h
  | hadd x y hx hy => rw [mul_add, add_mul, hx, hy]
  | hmul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]

/-- Multiplication in `SymplecticClifford (0 : LinearMap.BilinForm R V)` is commutative. -/
theorem zero_mul_comm (a b : SymplecticClifford (0 : LinearMap.BilinForm R V)) :
    a * b = b * a := by
  induction a using induction_on with
  | halg r => exact Algebra.commutes r b
  | hι v => exact ι_zero_comm v b
  | hadd x y hx hy => rw [add_mul, mul_add, hx, hy]
  | hmul x y hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

/-- For the zero bilinear form `0 : LinearMap.BilinForm R V`, `SymplecticClifford 0` is a
commutative ring. -/
instance instCommRingZero : CommRing (SymplecticClifford (0 : LinearMap.BilinForm R V)) :=
  { (inferInstance : Ring (SymplecticClifford (0 : LinearMap.BilinForm R V))) with
    mul_comm := zero_mul_comm }

variable (R V) in
/-- Canonical `R`-algebra isomorphism identifying `SymplecticClifford (0 : LinearMap.BilinForm R V)`
with the symmetric algebra `SymmetricAlgebra R V`. -/
def zeroEquivSymmetricAlgebra :
    SymplecticClifford (0 : LinearMap.BilinForm R V) ≃ₐ[R] SymmetricAlgebra R V :=
  AlgEquiv.ofAlgHom
    (lift (0 : LinearMap.BilinForm R V)
      ⟨SymmetricAlgebra.ι R V, fun u v ↦ by
        simp only [LinearMap.BilinForm.zero_apply, map_zero, neg_zero, mul_comm, sub_self]⟩)
    (SymmetricAlgebra.lift (ι (0 : LinearMap.BilinForm R V)))
    (SymmetricAlgebra.algHom_ext <| LinearMap.ext fun v ↦ by
      change lift (0 : LinearMap.BilinForm R V) _
          (SymmetricAlgebra.lift (ι (0 : LinearMap.BilinForm R V)) (SymmetricAlgebra.ι R V v)) =
        SymmetricAlgebra.ι R V v
      rw [SymmetricAlgebra.lift_ι_apply, lift_ι])
    (algHom_ext_iff.mpr fun v ↦ by
      simp only [AlgHom.comp_apply, SymmetricAlgebra.lift_ι_apply, lift_ι, AlgHom.id_apply])

variable (R V) in
/-- Definitional formula for `(SymplecticClifford.zeroEquivSymmetricAlgebra R V).toAlgHom`. -/
theorem zeroEquivSymmetricAlgebra_def :
    (zeroEquivSymmetricAlgebra R V).toAlgHom =
      lift (0 : LinearMap.BilinForm R V)
        ⟨SymmetricAlgebra.ι R V, fun u v ↦ by
          simp only [LinearMap.BilinForm.zero_apply, map_zero, neg_zero, mul_comm, sub_self]⟩ :=
  by unfold zeroEquivSymmetricAlgebra; rfl

/-- `SymplecticClifford.zeroEquivSymmetricAlgebra R V` maps `ι 0 v` to
`SymmetricAlgebra.ι R V v`. -/
@[simp, grind =]
theorem zeroEquivSymmetricAlgebra_ι (v : V) :
    zeroEquivSymmetricAlgebra R V (ι (0 : LinearMap.BilinForm R V) v) =
      SymmetricAlgebra.ι R V v := by
  simp [zeroEquivSymmetricAlgebra]

/-- `(SymplecticClifford.zeroEquivSymmetricAlgebra R V).symm` maps `SymmetricAlgebra.ι R V v` to
`ι 0 v`. -/
@[simp, grind =]
theorem zeroEquivSymmetricAlgebra_symm_ι (v : V) :
    (zeroEquivSymmetricAlgebra R V).symm (SymmetricAlgebra.ι R V v) =
      ι (0 : LinearMap.BilinForm R V) v := by
  simp [zeroEquivSymmetricAlgebra]

variable (R V) in
/-- Augmentation retraction `SymplecticClifford 0 →ₐ[R] R` obtained by composing
`zeroEquivSymmetricAlgebra R V` with `SymmetricAlgebra.algebraMapInv`. -/
def zeroAlgebraMapInv : SymplecticClifford (0 : LinearMap.BilinForm R V) →ₐ[R] R :=
  SymmetricAlgebra.algebraMapInv.comp (zeroEquivSymmetricAlgebra R V).toAlgHom

variable (R V) in
/-- `SymplecticClifford.zeroAlgebraMapInv R V` is left inverse to `algebraMap R _`. -/
theorem zeroAlgebraMap_leftInverse :
    Function.LeftInverse (zeroAlgebraMapInv R V)
      (algebraMap R (SymplecticClifford (0 : LinearMap.BilinForm R V))) := fun r ↦ by
  simp [zeroAlgebraMapInv, AlgHom.commutes]

variable (R V) in
/-- For the zero form, `algebraMap R (SymplecticClifford (0 : LinearMap.BilinForm R V))` is
injective. -/
theorem zeroAlgebraMap_injective :
    Function.Injective (algebraMap R (SymplecticClifford (0 : LinearMap.BilinForm R V))) :=
  (zeroAlgebraMap_leftInverse R V).injective

/-- Over a nontrivial commutative ring `R`, `SymplecticClifford (0 : LinearMap.BilinForm R V)` is
nontrivial. -/
instance instNontrivialZero [Nontrivial R] :
    Nontrivial (SymplecticClifford (0 : LinearMap.BilinForm R V)) :=
  (zeroEquivSymmetricAlgebra R V).symm.injective.nontrivial

end ZeroForm

section Witnesses

private noncomputable def zeroIntToPolynomial :
    SymplecticClifford (0 : LinearMap.BilinForm ℤ ℤ) →ₐ[ℤ] Polynomial ℤ :=
  (SymmetricAlgebra.lift ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight Polynomial.X)).comp
    (zeroEquivSymmetricAlgebra ℤ ℤ).toAlgHom

private theorem zeroIntToPolynomial_ι_one_pow (n : ℕ) :
    zeroIntToPolynomial (ι (0 : LinearMap.BilinForm ℤ ℤ) 1 ^ n) = Polynomial.X ^ n := by
  simp [zeroIntToPolynomial]

/-- On `R = ℤ` and `V = ℤ` with the zero bilinear form, the powers
`(ι (0 : LinearMap.BilinForm ℤ ℤ) 1) ^ n` ($n \in \mathbb{N}$) are `ℤ`-linearly independent. -/
theorem zero_int_ι_one_pow_linearIndependent :
    LinearIndependent ℤ (fun n : ℕ ↦ ι (0 : LinearMap.BilinForm ℤ ℤ) 1 ^ n) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have hpoly := congrArg zeroIntToPolynomial hc
  rw [map_sum, map_zero] at hpoly
  have hcoeff := congrArg (Polynomial.lcoeff ℤ i) hpoly
  rw [map_sum, map_zero] at hcoeff
  have hterm : ∀ j ∈ s,
      (Polynomial.lcoeff ℤ i) (zeroIntToPolynomial (c j • ι (0 : LinearMap.BilinForm ℤ ℤ) 1 ^ j)) =
        if j = i then c j else 0 := fun j _ ↦ by
    simp only [Polynomial.lcoeff_apply, map_smul, zeroIntToPolynomial_ι_one_pow,
      Polynomial.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with hij hji hji
    · rfl
    · exact (hji hij.symm).elim
    · exact (hij hji.symm).elim
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoeff
  simpa [hi] using hcoeff

/-- On `R = ℤ` and `V = ℤ` with the zero bilinear form, `n ↦ ι 0 1 ^ n` is injective. -/
theorem zero_int_ι_one_pow_injective :
    Function.Injective (fun n : ℕ ↦ ι (0 : LinearMap.BilinForm ℤ ℤ) 1 ^ n) :=
  fun _ _ h ↦ zero_int_ι_one_pow_linearIndependent.injective h

/-- On `R = ℤ` and `V = ℤ`, the defining two-sided ideal of the zero form is proper. -/
theorem ideal_zero_int_ne_top : ideal (0 : LinearMap.BilinForm ℤ ℤ) ≠ ⊤ := by
  intro htop
  have h1 : (1 : TensorAlgebra ℤ ℤ) ∈ ideal (0 : LinearMap.BilinForm ℤ ℤ) :=
    htop.symm ▸ TwoSidedIdeal.mem_top _
  rw [← ker_mkAlgHom_eq_ideal, TwoSidedIdeal.mem_ker, map_one] at h1
  exact one_ne_zero h1

/-- The standard symplectic bilinear form on `ℤ × ℤ`, defined by
`ω₀ (x₁, y₁) (x₂, y₂) = x₁ * y₂ - y₁ * x₂`. -/
def stdSymplecticTwoInt : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ) -
    (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.snd ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ)

/-- Pointwise evaluation formula for `SymplecticClifford.stdSymplecticTwoInt`. -/
@[simp, grind =]
theorem stdSymplecticTwoInt_apply (u v : ℤ × ℤ) :
    stdSymplecticTwoInt u v = u.1 * v.2 - u.2 * v.1 := by
  unfold stdSymplecticTwoInt; rfl

private noncomputable def polyXEnd : Module.End ℤ (Polynomial ℤ) where
  toFun p := Polynomial.X * p
  map_add' a b := mul_add _ a b
  map_smul' r a := by rw [RingHom.id_apply, zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]

private noncomputable def polyDiffRepMap : (ℤ × ℤ) →ₗ[ℤ] Module.End ℤ (Polynomial ℤ) :=
  (LinearMap.fst ℤ ℤ ℤ).smulRight polyXEnd +
    (LinearMap.snd ℤ ℤ ℤ).smulRight Polynomial.derivative

private lemma polyDiffRepMap_comm (u v : ℤ × ℤ) :
    polyDiffRepMap v * polyDiffRepMap u - polyDiffRepMap u * polyDiffRepMap v =
      -(algebraMap ℤ (Module.End ℤ (Polynomial ℤ)) (stdSymplecticTwoInt v u)) := by
  have hDX : Polynomial.derivative * polyXEnd - polyXEnd * Polynomial.derivative = 1 := by
    apply LinearMap.ext
    intro p
    rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, one_apply_eq_self]
    change Polynomial.derivative (Polynomial.X * p) - Polynomial.X * Polynomial.derivative p = p
    rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, add_sub_cancel_right]
  have hv : polyDiffRepMap v = v.1 • polyXEnd + v.2 • Polynomial.derivative := rfl
  have hu : polyDiffRepMap u = u.1 • polyXEnd + u.2 • Polynomial.derivative := rfl
  have hrel : polyDiffRepMap v * polyDiffRepMap u - polyDiffRepMap u * polyDiffRepMap v =
      (v.2 * u.1 - v.1 * u.2) • (Polynomial.derivative * polyXEnd -
        polyXEnd * Polynomial.derivative) := by
    rw [hv, hu, add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, ← sub_eq_zero]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, sub_smul, smul_sub,
      mul_comm u.1 v.1, mul_comm u.2 v.2, mul_comm u.1 v.2, mul_comm u.2 v.1]
    abel
  rw [hrel, hDX, Algebra.algebraMap_eq_smul_one, stdSymplecticTwoInt_apply, ← neg_smul, neg_sub]

private noncomputable def polyDiffRep :
    SymplecticClifford stdSymplecticTwoInt →ₐ[ℤ] Module.End ℤ (Polynomial ℤ) :=
  lift stdSymplecticTwoInt ⟨polyDiffRepMap, polyDiffRepMap_comm⟩

/-- The symplectic Clifford algebra `SymplecticClifford stdSymplecticTwoInt` of the standard
symplectic form on `ℤ × ℤ` is nontrivial. -/
theorem nontrivial_stdSymplecticTwoInt :
    Nontrivial (SymplecticClifford stdSymplecticTwoInt) := by
  refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
  have h1 : (polyDiffRep (1 : SymplecticClifford stdSymplecticTwoInt)) (1 : Polynomial ℤ) =
      (polyDiffRep 0) (1 : Polynomial ℤ) := by rw [← h01]
  simp only [map_one, map_zero, one_apply_eq_self, LinearMap.zero_apply] at h1
  exact one_ne_zero h1

/-- In `SymplecticClifford stdSymplecticTwoInt`, the canonical generators `ι _ (0, 1)` and
`ι _ (1, 0)` do not commute. -/
theorem ι_stdSymplecticTwoInt_noncomm :
    ι stdSymplecticTwoInt (0, 1) * ι stdSymplecticTwoInt (1, 0) ≠
      ι stdSymplecticTwoInt (1, 0) * ι stdSymplecticTwoInt (0, 1) := by
  have h := ι_mul_ι_sub_ι_mul_ι (ω := stdSymplecticTwoInt) (0, 1) (1, 0)
  simp only [stdSymplecticTwoInt_apply, zero_mul, one_mul, zero_sub, map_neg, map_one,
    neg_neg] at h
  intro hcomm
  rw [hcomm, sub_self] at h
  have hnt : Nontrivial (SymplecticClifford stdSymplecticTwoInt) := nontrivial_stdSymplecticTwoInt
  exact zero_ne_one h

/-- The defining two-sided ideal `ideal stdSymplecticTwoInt` is proper in `TensorAlgebra ℤ (ℤ × ℤ)`.
-/
theorem ideal_stdSymplecticTwoInt_ne_top : ideal stdSymplecticTwoInt ≠ ⊤ := by
  intro htop
  have h1 : (1 : TensorAlgebra ℤ (ℤ × ℤ)) ∈ ideal stdSymplecticTwoInt :=
    htop.symm ▸ TwoSidedIdeal.mem_top _
  rw [← ker_mkAlgHom_eq_ideal, TwoSidedIdeal.mem_ker, map_one] at h1
  have hnt : Nontrivial (SymplecticClifford stdSymplecticTwoInt) := nontrivial_stdSymplecticTwoInt
  exact one_ne_zero h1

/-- There is no `ℤ`-algebra homomorphism from `SymplecticClifford stdSymplecticTwoInt` into any
nontrivial commutative ring. -/
theorem isEmpty_algHom_commRing_stdSymplecticTwoInt (C : Type*) [CommRing C] [Nontrivial C] :
    IsEmpty (SymplecticClifford stdSymplecticTwoInt →ₐ[ℤ] C) := by
  refine ⟨fun F ↦ ?_⟩
  have h := comp_ι_mul_comp_ι_sub F (0, 1) (1, 0)
  simp only [stdSymplecticTwoInt_apply, zero_mul, one_mul, zero_sub, map_neg, map_one,
    neg_neg] at h
  rw [mul_comm, sub_self] at h
  exact zero_ne_one h

end Witnesses

end SymplecticClifford

end PaperLib
