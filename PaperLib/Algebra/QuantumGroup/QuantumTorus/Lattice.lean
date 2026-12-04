/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Algebra.CrossedProduct.Simple
public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic

import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic.Ring

/-!
# Lattice Quantum Tori, Outer Actions, and Simplicity

For a commutative semiring `K`, an additive abelian group `L` equipped with a `ℤ`-bilinear form
`Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ`, and a rational-power parameter `q : Multiplicative ℚ →* Kˣ`, the
lattice factor set `latticeFactorSet q Ω` sends `(x, y)` to `q (Ω(x, y) / 2)`. The associated
twisted group algebra `LatticeQuantumTorus q Ω = TauCeti.twistedMonoidAlgebra K (Multiplicative L)
(latticeFactorSet q Ω)` has monomial basis `{monomial q Ω x}_{x ∈ L}` satisfying
`monomial q Ω x * monomial q Ω y = q(Ω(x, y)/2) • monomial q Ω (x + y)`.

## Main declarations

* `QuantumTorus.latticeFactorSet`, `QuantumTorus.instIsFactorSetLatticeFactorSet`,
  `QuantumTorus.LatticeQuantumTorus`, `QuantumTorus.instRingLatticeQuantumTorus`: normalized
  symmetric `2`-cocycle, lattice quantum torus, and ring instance over a commutative ring.
* `QuantumTorus.monomial`, `QuantumTorus.monomialBasis`, `QuantumTorus.monomial_injective`:
  monomial basis elements, free `K`-basis on `L`, and injectivity over nontrivial rings.
* `QuantumTorus.bilin_self_eq_zero_of_skew`, `QuantumTorus.monomial_mul_monomial_neg`,
  `QuantumTorus.monomialUnit`, `QuantumTorus.monomial_conj_monomial`: monomial units and
  adjoint conjugation formula for skew-symmetric `Ω`.
* `QuantumTorus.latticeAutAlgEquiv`, `QuantumTorus.latticeAutGroupHom`: functorial `K`-algebra
  automorphisms induced by `Ω`-preserving `ℤ`-linear automorphisms and group actions.
* `QuantumTorus.isSimpleRing_latticeQuantumTorus`: ring simplicity when `K` is a field, `q` is
  injective, and `Ω` is skew-symmetric and nondegenerate.
* `QuantumTorus.hasZeroIntertwiners_latticeAutGroupHom`,
  `QuantumTorus.isSimpleRing_crossedAlgebra_latticeQuantumTorus`: zero-intertwiner property over
  `ℤ`-torsion-free lattices for faithful `Ω`-preserving actions and simplicity of the resulting
  skew group algebra.
* `Real.expQuantumParam`, `Complex.expRealQuantumParam`, `QuantumTorus.stdSymplecticForm`,
  `QuantumTorus.unitsIntPairAut`, `QuantumTorus.isSimpleRing_real_stdSymplectic`,
  `QuantumTorus.isSimpleRing_complex_stdSymplectic`,
  `QuantumTorus.isSimpleRing_crossedAlgebra_real_stdSymplectic`,
  `QuantumTorus.not_isSimpleRing_latticeQuantumTorus_one`: concrete real/complex exponential
  parameters, standard symplectic form on `ℤ × ℤ`, positive simplicity witnesses, and classical
  non-simplicity witness at `q = 1`.
-/

@[expose] public section

namespace QuantumTorus

/-! ### 1. Factor set, lattice quantum torus, and monomial basis -/

section LatticeBasic

variable {K L : Type*} [CommSemiring K] [AddCommGroup L]

/-- The symmetric normalized multiplicative `2`-cocycle on `Multiplicative L` attached to a
rational-power parameter `q : Multiplicative ℚ →* Kˣ` and a `ℤ`-bilinear form `Ω`, given by
`(x, y) ↦ q (Ω x.toAdd y.toAdd / 2)`. -/
def latticeFactorSet (q : Multiplicative ℚ →* Kˣ) (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ)
    (x y : Multiplicative L) : Kˣ :=
  q (Multiplicative.ofAdd ((Ω x.toAdd y.toAdd : ℚ) / 2))

/-- Definitional unfolding of `QuantumTorus.latticeFactorSet`. -/
theorem latticeFactorSet_def (q : Multiplicative ℚ →* Kˣ) (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) :
    latticeFactorSet q Ω =
      fun x y ↦ q (Multiplicative.ofAdd ((Ω x.toAdd y.toAdd : ℚ) / 2)) := rfl

/-- Evaluation formula for `QuantumTorus.latticeFactorSet`. -/
@[simp, grind =] theorem latticeFactorSet_apply (q : Multiplicative ℚ →* Kˣ)
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (x y : Multiplicative L) :
    latticeFactorSet q Ω x y = q (Multiplicative.ofAdd ((Ω x.toAdd y.toAdd : ℚ) / 2)) := rfl

/-- `latticeFactorSet q Ω` is a normalized multiplicative `2`-cocycle (`TauCeti.IsFactorSet`). -/
instance instIsFactorSetLatticeFactorSet (q : Multiplicative ℚ →* Kˣ)
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) : TauCeti.IsFactorSet (latticeFactorSet q Ω) where
  cocycle g h j := by
    simp only [latticeFactorSet_apply, ← map_mul, ← ofAdd_add]
    congr 2
    simp only [toAdd_mul, map_add, LinearMap.add_apply]
    push_cast
    ring
  one_left g := by
    simp only [latticeFactorSet_apply, toAdd_one, map_zero, LinearMap.zero_apply, Int.cast_zero,
      zero_div, ofAdd_zero, map_one]

/-- The lattice quantum torus `K_{α_{q,Ω}}[L]` attached to `q : Multiplicative ℚ →* Kˣ` and a
`ℤ`-bilinear form `Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ`. -/
abbrev LatticeQuantumTorus (q : Multiplicative ℚ →* Kˣ) (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) : Type _ :=
  TauCeti.twistedMonoidAlgebra K (Multiplicative L) (latticeFactorSet q Ω)

/-- The canonical basis monomial `m_x` (`x : L`) in `LatticeQuantumTorus q Ω`. -/
noncomputable def monomial (q : Multiplicative ℚ →* Kˣ) (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (x : L) :
    LatticeQuantumTorus q Ω :=
  TauCeti.TwistedMonoidAlgebra.of (Multiplicative.ofAdd x)

/-- Definitional unfolding of `QuantumTorus.monomial`. -/
theorem monomial_def (q : Multiplicative ℚ →* Kˣ) (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (x : L) :
    monomial q Ω x =
      (TauCeti.TwistedMonoidAlgebra.of (Multiplicative.ofAdd x) : LatticeQuantumTorus q Ω) := rfl

/-- The monomial at `0 : L` is the multiplicative identity `1`. -/
@[simp, grind =] theorem monomial_zero (q : Multiplicative ℚ →* Kˣ) (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) :
    monomial q Ω 0 = 1 := by
  rw [monomial_def, ofAdd_zero, TauCeti.TwistedMonoidAlgebra.of_one]

/-- Twisted multiplication law for monomials in `LatticeQuantumTorus q Ω`. -/
@[simp, grind =] theorem monomial_mul_monomial (q : Multiplicative ℚ →* Kˣ)
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (x y : L) :
    monomial q Ω x * monomial q Ω y =
      (q (Multiplicative.ofAdd ((Ω x y : ℚ) / 2)) : K) • monomial q Ω (x + y) := by
  rw [monomial_def, monomial_def, monomial_def, TauCeti.TwistedMonoidAlgebra.of_mul_of,
    ← ofAdd_add, latticeFactorSet_apply, toAdd_ofAdd, toAdd_ofAdd]

/-- The free `K`-module basis `{monomial q Ω x}_{x ∈ L}` of `LatticeQuantumTorus q Ω`. -/
noncomputable def monomialBasis (q : Multiplicative ℚ →* Kˣ) (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) :
    Module.Basis L K (LatticeQuantumTorus q Ω) :=
  (TauCeti.TwistedMonoidAlgebra.basis K (Multiplicative L) (latticeFactorSet q Ω)).reindex
    Multiplicative.toAdd

/-- Definitional unfolding of `QuantumTorus.monomialBasis`. -/
theorem monomialBasis_def (q : Multiplicative ℚ →* Kˣ) (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) :
    monomialBasis q Ω =
      (TauCeti.TwistedMonoidAlgebra.basis K (Multiplicative L) (latticeFactorSet q Ω)).reindex
        Multiplicative.toAdd := rfl

/-- Evaluating `monomialBasis q Ω` at `x : L` yields `monomial q Ω x`. -/
@[simp, grind =] theorem monomialBasis_apply (q : Multiplicative ℚ →* Kˣ)
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (x : L) :
    monomialBasis q Ω x = monomial q Ω x := by
  rw [monomialBasis_def, Module.Basis.reindex_apply]
  change TauCeti.TwistedMonoidAlgebra.basis K (Multiplicative L) (latticeFactorSet q Ω)
      (Multiplicative.ofAdd x) = monomial q Ω x
  rw [TauCeti.TwistedMonoidAlgebra.basis_apply, monomial_def]

/-- Coordinate representation of `monomial q Ω x` in `monomialBasis q Ω`. -/
@[simp, grind =] theorem monomialBasis_repr_monomial (q : Multiplicative ℚ →* Kˣ)
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (x : L) :
    (monomialBasis q Ω).repr (monomial q Ω x) = Finsupp.single x 1 := by
  rw [← monomialBasis_apply, Module.Basis.repr_self]

/-- Over a nontrivial base semiring `K`, `monomial q Ω` is injective on `L`. -/
theorem monomial_injective (q : Multiplicative ℚ →* Kˣ) (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) [Nontrivial K] :
    Function.Injective (monomial q Ω) := by
  intro x y hxy
  have hrepr := congrArg (monomialBasis q Ω).repr hxy
  simp only [monomialBasis_repr_monomial] at hrepr
  exact Finsupp.single_left_injective one_ne_zero hrepr

/-- `LatticeQuantumTorus q Ω` is nontrivial whenever `K` is nontrivial. -/
instance instNontrivialLatticeQuantumTorus (q : Multiplicative ℚ →* Kˣ)
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) [Nontrivial K] :
    Nontrivial (LatticeQuantumTorus q Ω) :=
  ⟨⟨monomial q Ω 0, 0, fun h ↦ by
    have hr : (1 : K) = 0 := by
      simpa only [monomialBasis_repr_monomial, map_zero, Finsupp.coe_zero, Pi.zero_apply,
        Finsupp.single_eq_same] using congrArg (fun a ↦ (monomialBasis q Ω).repr a 0) h
    exact one_ne_zero hr⟩⟩

private theorem repr_monomial_mul (q : Multiplicative ℚ →* Kˣ) (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ)
    (y : L) (u : LatticeQuantumTorus q Ω) (z : L) :
    (monomialBasis q Ω).repr (monomial q Ω y * u) z =
      (q (Multiplicative.ofAdd ((Ω y (z - y) : ℚ) / 2)) : K) *
        (monomialBasis q Ω).repr u (z - y) := by
  rw [← (monomialBasis q Ω).repr.symm_apply_apply u]
  induction (monomialBasis q Ω).repr u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, mul_add, map_add, Finsupp.add_apply, hf, hg, map_add, Finsupp.add_apply, mul_add]
  | single x c =>
    simp only [Module.Basis.repr_symm_apply, Finsupp.linearCombination_single, monomialBasis_apply,
      mul_smul_comm, monomial_mul_monomial, smul_smul, map_smul, monomialBasis_repr_monomial,
      Finsupp.smul_apply, smul_eq_mul]
    by_cases hxz : y + x = z
    · subst hxz
      simp [add_sub_cancel_left, mul_comm]
    · have h2 : x ≠ z - y := fun h ↦ hxz (by rw [h, add_sub_cancel])
      simp [hxz, h2]

private theorem repr_mul_monomial (q : Multiplicative ℚ →* Kˣ) (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ)
    (u : LatticeQuantumTorus q Ω) (y z : L) :
    (monomialBasis q Ω).repr (u * monomial q Ω y) z =
      (q (Multiplicative.ofAdd ((Ω (z - y) y : ℚ) / 2)) : K) *
        (monomialBasis q Ω).repr u (z - y) := by
  rw [← (monomialBasis q Ω).repr.symm_apply_apply u]
  induction (monomialBasis q Ω).repr u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, add_mul, map_add, Finsupp.add_apply, hf, hg, map_add, Finsupp.add_apply, mul_add]
  | single x c =>
    simp only [Module.Basis.repr_symm_apply, Finsupp.linearCombination_single, monomialBasis_apply,
      smul_mul_assoc, monomial_mul_monomial, smul_smul, map_smul, monomialBasis_repr_monomial,
      Finsupp.smul_apply, smul_eq_mul]
    by_cases hxz : x + y = z
    · subst hxz
      simp [add_sub_cancel_right, mul_comm]
    · have h2 : x ≠ z - y := fun h ↦ hxz (by rw [h, sub_add_cancel])
      simp [hxz, h2]

end LatticeBasic

section LatticeRing

variable {K L : Type*} [CommRing K] [AddCommGroup L]

/-- Ring structure on `LatticeQuantumTorus q Ω` when the base ring `K` is a commutative ring. -/
noncomputable instance instRingLatticeQuantumTorus (q : Multiplicative ℚ →* Kˣ)
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) :
    Ring (LatticeQuantumTorus q Ω) :=
  Algebra.semiringToRing K

end LatticeRing

/-! ### 2. Skew-symmetric forms, monomial units, and conjugation -/

section SkewMonomialUnits

variable {K L : Type*} [CommSemiring K] [AddCommGroup L]

/-- Any skew-symmetric `ℤ`-bilinear form `Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ` vanishes on the diagonal. -/
theorem bilin_self_eq_zero_of_skew {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ}
    (hΩ : ∀ x y : L, Ω x y = -Ω y x) (x : L) : Ω x x = 0 := by
  have h := hΩ x x
  omega

/-- When `Ω` is skew-symmetric, `monomial q Ω x * monomial q Ω (-x) = 1`. -/
theorem monomial_mul_monomial_neg (q : Multiplicative ℚ →* Kˣ)
    {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ} (hΩ : ∀ x y : L, Ω x y = -Ω y x) (x : L) :
    monomial q Ω x * monomial q Ω (-x) = 1 := by
  rw [monomial_mul_monomial, map_neg, bilin_self_eq_zero_of_skew hΩ x, neg_zero, Int.cast_zero,
    zero_div, ofAdd_zero, map_one, Units.val_one, one_smul, add_neg_cancel, monomial_zero]

/-- When `Ω` is skew-symmetric, `monomial q Ω (-x) * monomial q Ω x = 1`. -/
theorem monomial_neg_mul_monomial (q : Multiplicative ℚ →* Kˣ)
    {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ} (hΩ : ∀ x y : L, Ω x y = -Ω y x) (x : L) :
    monomial q Ω (-x) * monomial q Ω x = 1 := by
  rw [monomial_mul_monomial, LinearMap.map_neg, LinearMap.neg_apply,
    bilin_self_eq_zero_of_skew hΩ x, neg_zero, Int.cast_zero, zero_div, ofAdd_zero, map_one,
    Units.val_one, one_smul, neg_add_cancel, monomial_zero]

/-- For skew-symmetric `Ω`, each basis monomial `monomial q Ω x` as a unit of
`LatticeQuantumTorus q Ω` with inverse `monomial q Ω (-x)`. -/
noncomputable def monomialUnit (q : Multiplicative ℚ →* Kˣ) {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ}
    (hΩ : ∀ x y : L, Ω x y = -Ω y x) (x : L) : (LatticeQuantumTorus q Ω)ˣ where
  val := monomial q Ω x
  inv := monomial q Ω (-x)
  val_inv := monomial_mul_monomial_neg q hΩ x
  inv_val := monomial_neg_mul_monomial q hΩ x

/-- Definitional unfolding of `QuantumTorus.monomialUnit`. -/
theorem monomialUnit_def (q : Multiplicative ℚ →* Kˣ) {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ}
    (hΩ : ∀ x y : L, Ω x y = -Ω y x) (x : L) :
    monomialUnit q hΩ x =
      ⟨monomial q Ω x, monomial q Ω (-x), monomial_mul_monomial_neg q hΩ x,
        monomial_neg_mul_monomial q hΩ x⟩ := rfl

/-- The underlying element of `monomialUnit q hΩ x` is `monomial q Ω x`. -/
@[simp, grind =] theorem val_monomialUnit (q : Multiplicative ℚ →* Kˣ) {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ}
    (hΩ : ∀ x y : L, Ω x y = -Ω y x) (x : L) :
    (monomialUnit q hΩ x : LatticeQuantumTorus q Ω) = monomial q Ω x := rfl

/-- The inverse of `monomialUnit q hΩ x` is `monomial q Ω (-x)`. -/
@[simp, grind =] theorem val_inv_monomialUnit (q : Multiplicative ℚ →* Kˣ) {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ}
    (hΩ : ∀ x y : L, Ω x y = -Ω y x) (x : L) :
    (↑(monomialUnit q hΩ x)⁻¹ : LatticeQuantumTorus q Ω) = monomial q Ω (-x) := rfl

/-- Adjoint conjugation of `monomial q Ω x` by `monomial q Ω y` for skew-symmetric `Ω`. -/
theorem monomial_conj_monomial (q : Multiplicative ℚ →* Kˣ) {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ}
    (hΩ : ∀ x y : L, Ω x y = -Ω y x) (y x : L) :
    monomial q Ω y * monomial q Ω x * monomial q Ω (-y) =
      (q (Multiplicative.ofAdd (Ω y x : ℚ)) : K) • monomial q Ω x := by
  rw [monomial_mul_monomial, smul_mul_assoc, monomial_mul_monomial, smul_smul]
  have hsum : y + x + -y = x := by rw [add_right_comm, add_neg_cancel, zero_add]
  have hΩ1 : Ω (y + x) (-y) = Ω y x := by
    rw [map_add, LinearMap.add_apply, map_neg, map_neg, bilin_self_eq_zero_of_skew hΩ y,
      neg_zero, zero_add, hΩ x y, neg_neg]
  rw [hsum, hΩ1, ← Units.val_mul, ← map_mul, ← ofAdd_add, add_halves]

end SkewMonomialUnits

/-! ### 3. Functorial automorphisms induced by form-preserving lattice automorphisms -/

section LatticeAutomorphisms

variable {K L : Type*} [CommSemiring K] [AddCommGroup L]

/-- The `K`-algebra automorphism of `LatticeQuantumTorus q Ω` induced by an `Ω`-preserving
`ℤ`-linear automorphism `f : L ≃ₗ[ℤ] L`. -/
noncomputable def latticeAutAlgEquiv (q : Multiplicative ℚ →* Kˣ) (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ)
    (f : L ≃ₗ[ℤ] L) (hf : ∀ x y, Ω (f x) (f y) = Ω x y) :
    LatticeQuantumTorus q Ω ≃ₐ[K] LatticeQuantumTorus q Ω :=
  let toHom : LatticeQuantumTorus q Ω →ₐ[K] LatticeQuantumTorus q Ω :=
    TauCeti.TwistedMonoidAlgebra.lift (fun g ↦ monomial q Ω (f g.toAdd))
      (by rw [toAdd_one, map_zero, monomial_zero])
      (fun g h ↦ by rw [toAdd_mul, map_add, monomial_mul_monomial, hf, latticeFactorSet_apply])
  let invHom : LatticeQuantumTorus q Ω →ₐ[K] LatticeQuantumTorus q Ω :=
    TauCeti.TwistedMonoidAlgebra.lift (fun g ↦ monomial q Ω (f.symm g.toAdd))
      (by rw [toAdd_one, map_zero, monomial_zero])
      (fun g h ↦ by
        have hfsymm : ∀ x y, Ω (f.symm x) (f.symm y) = Ω x y := fun x y ↦ by
          simpa only [LinearEquiv.apply_symm_apply] using (hf (f.symm x) (f.symm y)).symm
        rw [toAdd_mul, map_add, monomial_mul_monomial, hfsymm, latticeFactorSet_apply])
  AlgEquiv.ofAlgHom toHom invHom
    (TauCeti.TwistedMonoidAlgebra.algHom_ext fun g ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, invHom, toHom,
        TauCeti.TwistedMonoidAlgebra.lift_of]
      rw [monomial_def, TauCeti.TwistedMonoidAlgebra.lift_of, toAdd_ofAdd,
        LinearEquiv.apply_symm_apply, monomial_def, ofAdd_toAdd])
    (TauCeti.TwistedMonoidAlgebra.algHom_ext fun g ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, invHom, toHom,
        TauCeti.TwistedMonoidAlgebra.lift_of]
      rw [monomial_def, TauCeti.TwistedMonoidAlgebra.lift_of, toAdd_ofAdd,
        LinearEquiv.symm_apply_apply, monomial_def, ofAdd_toAdd])

/-- `latticeAutAlgEquiv` sends `monomial q Ω x` to `monomial q Ω (f x)`. -/
@[simp, grind =] theorem latticeAutAlgEquiv_monomial (q : Multiplicative ℚ →* Kˣ)
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (f : L ≃ₗ[ℤ] L) (hf : ∀ x y, Ω (f x) (f y) = Ω x y) (x : L) :
    latticeAutAlgEquiv q Ω f hf (monomial q Ω x) = monomial q Ω (f x) := by
  rw [monomial_def]
  exact TauCeti.TwistedMonoidAlgebra.lift_of _ _ _ (Multiplicative.ofAdd x)

/-- `(latticeAutAlgEquiv q Ω f hf).symm` sends `monomial q Ω x` to `monomial q Ω (f.symm x)`. -/
@[simp, grind =] theorem latticeAutAlgEquiv_symm_monomial (q : Multiplicative ℚ →* Kˣ)
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (f : L ≃ₗ[ℤ] L) (hf : ∀ x y, Ω (f x) (f y) = Ω x y) (x : L) :
    (latticeAutAlgEquiv q Ω f hf).symm (monomial q Ω x) = monomial q Ω (f.symm x) := by
  rw [monomial_def]
  exact TauCeti.TwistedMonoidAlgebra.lift_of _ _ _ (Multiplicative.ofAdd x)

/-- Functorial identity law for `QuantumTorus.latticeAutAlgEquiv`. -/
@[simp] theorem latticeAutAlgEquiv_refl (q : Multiplicative ℚ →* Kˣ) (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) :
    latticeAutAlgEquiv q Ω (LinearEquiv.refl ℤ L) (fun _ _ ↦ rfl) = AlgEquiv.refl := by
  refine AlgEquiv.coe_toAlgHom_injective (TauCeti.TwistedMonoidAlgebra.algHom_ext fun g ↦ ?_)
  change latticeAutAlgEquiv q Ω (LinearEquiv.refl ℤ L) (fun _ _ ↦ rfl)
      (TauCeti.TwistedMonoidAlgebra.of g) = TauCeti.TwistedMonoidAlgebra.of g
  rw [show (TauCeti.TwistedMonoidAlgebra.of g : LatticeQuantumTorus q Ω) =
    monomial q Ω g.toAdd by rw [monomial_def, ofAdd_toAdd]]
  rw [latticeAutAlgEquiv_monomial (hf := fun _ _ ↦ rfl), LinearEquiv.refl_apply]

/-- Functorial composition law for `QuantumTorus.latticeAutAlgEquiv`. -/
@[simp] theorem latticeAutAlgEquiv_mul (q : Multiplicative ℚ →* Kˣ) (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ)
    (f₁ f₂ : L ≃ₗ[ℤ] L) (hf₁ : ∀ x y, Ω (f₁ x) (f₁ y) = Ω x y)
    (hf₂ : ∀ x y, Ω (f₂ x) (f₂ y) = Ω x y) :
    latticeAutAlgEquiv q Ω (f₁ * f₂) (fun _ _ ↦ (hf₁ _ _).trans (hf₂ _ _)) =
      latticeAutAlgEquiv q Ω f₁ hf₁ * latticeAutAlgEquiv q Ω f₂ hf₂ := by
  refine AlgEquiv.coe_toAlgHom_injective (TauCeti.TwistedMonoidAlgebra.algHom_ext fun g ↦ ?_)
  have h12 := latticeAutAlgEquiv_monomial q Ω (f₁ * f₂)
    (fun _ _ ↦ (hf₁ _ _).trans (hf₂ _ _)) g.toAdd
  have hg : (TauCeti.TwistedMonoidAlgebra.of g : LatticeQuantumTorus q Ω) =
      monomial q Ω g.toAdd := by
    rw [monomial_def, ofAdd_toAdd]
  change latticeAutAlgEquiv q Ω (f₁ * f₂) _ (TauCeti.TwistedMonoidAlgebra.of g) =
    (latticeAutAlgEquiv q Ω f₁ hf₁ * latticeAutAlgEquiv q Ω f₂ hf₂)
      (TauCeti.TwistedMonoidAlgebra.of g)
  rw [hg, h12, AlgEquiv.mul_apply, latticeAutAlgEquiv_monomial, latticeAutAlgEquiv_monomial,
    mul_apply_eq_comp]

/-- A monoid homomorphism `ρ : W →* (L ≃ₗ[ℤ] L)` preserving `Ω` induces a monoid homomorphism
`W →* (LatticeQuantumTorus q Ω ≃ₐ[K] LatticeQuantumTorus q Ω)`. -/
noncomputable def latticeAutGroupHom {W : Type*} [Monoid W] (q : Multiplicative ℚ →* Kˣ)
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (ρ : W →* (L ≃ₗ[ℤ] L))
    (hρ : ∀ w x y, Ω (ρ w x) (ρ w y) = Ω x y) :
    W →* (LatticeQuantumTorus q Ω ≃ₐ[K] LatticeQuantumTorus q Ω) where
  toFun w := latticeAutAlgEquiv q Ω (ρ w) (hρ w)
  map_one' := by
    refine AlgEquiv.coe_toAlgHom_injective (TauCeti.TwistedMonoidAlgebra.algHom_ext fun g ↦ ?_)
    change latticeAutAlgEquiv q Ω (ρ 1) (hρ 1) (TauCeti.TwistedMonoidAlgebra.of g) =
      TauCeti.TwistedMonoidAlgebra.of g
    rw [show (TauCeti.TwistedMonoidAlgebra.of g : LatticeQuantumTorus q Ω) =
      monomial q Ω g.toAdd by rw [monomial_def, ofAdd_toAdd]]
    simp only [latticeAutAlgEquiv_monomial, map_one]
    rfl
  map_mul' w₁ w₂ := by
    refine AlgEquiv.coe_toAlgHom_injective (TauCeti.TwistedMonoidAlgebra.algHom_ext fun g ↦ ?_)
    change latticeAutAlgEquiv q Ω (ρ (w₁ * w₂)) (hρ (w₁ * w₂))
        (TauCeti.TwistedMonoidAlgebra.of g) =
      (latticeAutAlgEquiv q Ω (ρ w₁) (hρ w₁) * latticeAutAlgEquiv q Ω (ρ w₂) (hρ w₂))
        (TauCeti.TwistedMonoidAlgebra.of g)
    rw [show (TauCeti.TwistedMonoidAlgebra.of g : LatticeQuantumTorus q Ω) =
      monomial q Ω g.toAdd by rw [monomial_def, ofAdd_toAdd]]
    simp only [latticeAutAlgEquiv_monomial, AlgEquiv.mul_apply, map_mul, mul_apply_eq_comp]

/-- Definitional unfolding of `QuantumTorus.latticeAutGroupHom`. -/
theorem latticeAutGroupHom_def {W : Type*} [Monoid W] (q : Multiplicative ℚ →* Kˣ)
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (ρ : W →* (L ≃ₗ[ℤ] L))
    (hρ : ∀ w x y, Ω (ρ w x) (ρ w y) = Ω x y) (w : W) :
    latticeAutGroupHom q Ω ρ hρ w = latticeAutAlgEquiv q Ω (ρ w) (hρ w) := rfl

/-- Action of `latticeAutGroupHom q Ω ρ hρ w` on basis monomials `monomial q Ω x`. -/
@[simp, grind =] theorem latticeAutGroupHom_apply_monomial {W : Type*} [Monoid W]
    (q : Multiplicative ℚ →* Kˣ) (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (ρ : W →* (L ≃ₗ[ℤ] L))
    (hρ : ∀ w x y, Ω (ρ w x) (ρ w y) = Ω x y) (w : W) (x : L) :
    latticeAutGroupHom q Ω ρ hρ w (monomial q Ω x) = monomial q Ω (ρ w x) := by
  rw [latticeAutGroupHom_def, latticeAutAlgEquiv_monomial]

end LatticeAutomorphisms

/-! ### 4. Simplicity of lattice quantum tori -/

section Simplicity

variable {K L : Type*} [Field K] [AddCommGroup L]

private theorem repr_monomial_conj_mul (q : Multiplicative ℚ →* Kˣ) {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ}
    (hΩ : ∀ a b : L, Ω a b = -Ω b a) (y : L) (u : LatticeQuantumTorus q Ω) (x : L) :
    (monomialBasis q Ω).repr (monomial q Ω y * u * monomial q Ω (-y)) x =
      (q (Multiplicative.ofAdd (Ω y x : ℚ)) : K) * (monomialBasis q Ω).repr u x := by
  rw [← (monomialBasis q Ω).repr.symm_apply_apply u]
  induction (monomialBasis q Ω).repr u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, mul_add, add_mul, map_add, Finsupp.add_apply, hf, hg, map_add, Finsupp.add_apply,
      mul_add]
  | single z c =>
    simp only [Module.Basis.repr_symm_apply, Finsupp.linearCombination_single, monomialBasis_apply,
      mul_smul_comm, smul_mul_assoc, monomial_conj_monomial q hΩ, smul_smul, map_smul,
      monomialBasis_repr_monomial, Finsupp.smul_apply, smul_eq_mul]
    by_cases hzx : z = x
    · subst hzx
      simp [mul_comm]
    · simp [hzx]

private theorem one_mem_ideal_aux {q : Multiplicative ℚ →* Kˣ} {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ}
    (hq : Function.Injective q) (hΩ_skew : ∀ x y : L, Ω x y = -Ω y x)
    (hΩ_nd : ∀ x : L, x ≠ 0 → ∃ y : L, Ω y x ≠ 0) (I : TwoSidedIdeal (LatticeQuantumTorus q Ω)) :
    ∀ (n : ℕ) (u : LatticeQuantumTorus q Ω), u ∈ I → u ≠ 0 →
      ((monomialBasis q Ω).repr u).support.card = n → (1 : LatticeQuantumTorus q Ω) ∈ I := by
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  classical
  intro u huI hu0 hcard
  obtain ⟨x₀, hx₀⟩ := Finsupp.support_nonempty_iff.mpr fun h0 ↦
    hu0 ((monomialBasis q Ω).repr.injective (h0.trans (map_zero _).symm))
  let u' : LatticeQuantumTorus q Ω := u * monomial q Ω (-x₀)
  have hu'I : u' ∈ I := I.mul_mem_right _ _ huI
  have hsupp_u' : ∀ z : L,
      z ∈ ((monomialBasis q Ω).repr u').support ↔
        z + x₀ ∈ ((monomialBasis q Ω).repr u).support := fun z ↦ by
    simp only [u', Finsupp.mem_support_iff, repr_mul_monomial, sub_neg_eq_add, ne_eq,
      Units.mul_right_eq_zero]
  have h0u' : (0 : L) ∈ ((monomialBasis q Ω).repr u').support := by
    rwa [hsupp_u', zero_add]
  have hcard_u' : ((monomialBasis q Ω).repr u').support.card = n := by
    have hmap : ((monomialBasis q Ω).repr u').support =
        ((monomialBasis q Ω).repr u).support.image (· - x₀) := by
      ext z
      simp only [hsupp_u', Finset.mem_image]
      exact ⟨fun hz ↦ ⟨z + x₀, hz, add_sub_cancel_right z x₀⟩,
        fun ⟨p, hp, hpz⟩ ↦ hpz ▸ by simpa [sub_add_cancel] using hp⟩
    rw [hmap, Finset.card_image_of_injective _ (fun _ _ h ↦ sub_left_inj.mp h), hcard]
  by_cases hex : ∃ x₁ ∈ ((monomialBasis q Ω).repr u').support, x₁ ≠ 0
  · obtain ⟨x₁, hx₁_mem, hx₁_ne⟩ := hex
    obtain ⟨y, hy⟩ := hΩ_nd x₁ hx₁_ne
    let v : LatticeQuantumTorus q Ω := monomial q Ω y * u' * monomial q Ω (-y) + (-1 : K) • u'
    have hvI : v ∈ I := by
      refine I.add_mem (I.mul_mem_right _ _ (I.mul_mem_left _ _ hu'I)) ?_
      rw [neg_one_smul]
      exact I.neg_mem hu'I
    have hv_coord : ∀ x : L, (monomialBasis q Ω).repr v x =
        ((q (Multiplicative.ofAdd (Ω y x : ℚ)) : K) - 1) *
          (monomialBasis q Ω).repr u' x := fun x ↦ by
      dsimp only [v]
      rw [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        repr_monomial_conj_mul q hΩ_skew]
      ring
    have hv_supp : ((monomialBasis q Ω).repr v).support ⊆
        ((monomialBasis q Ω).repr u').support.erase 0 := by
      intro x hx
      rw [Finsupp.mem_support_iff, hv_coord] at hx
      refine Finset.mem_erase.mpr
        ⟨fun hx0 ↦ hx ?_, Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hx)⟩
      subst hx0
      simp
    by_cases hv0 : v = 0
    · have hvx₁ := hv_coord x₁
      rw [hv0, map_zero, Finsupp.zero_apply, eq_comm, mul_eq_zero] at hvx₁
      rcases hvx₁ with hq1 | hu'x₁
      · have hq1' : (q (Multiplicative.ofAdd (Ω y x₁ : ℚ)) : K) = (1 : Kˣ) := sub_eq_zero.mp hq1
        have hq_unit : q (Multiplicative.ofAdd (Ω y x₁ : ℚ)) = q 1 :=
          (Units.ext hq1').trans (map_one q).symm
        have hrat := Multiplicative.ofAdd.injective (hq hq_unit)
        have hzero : Ω y x₁ = 0 := by exact_mod_cast hrat
        exact absurd hzero hy
      · exact absurd hu'x₁ (Finsupp.mem_support_iff.mp hx₁_mem)
    · have hv_lt : ((monomialBasis q Ω).repr v).support.card < n :=
        (Finset.card_le_card hv_supp).trans_lt (hcard_u' ▸ Finset.card_erase_lt_of_mem h0u')
      exact ih _ hv_lt v hvI hv0 rfl
  · push Not at hex
    have hsupp_eq : ((monomialBasis q Ω).repr u').support = {0} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨h0u', fun x hx ↦ hex x hx⟩
    let c : K := (monomialBasis q Ω).repr u' 0
    have hc0 : c ≠ 0 := Finsupp.mem_support_iff.mp h0u'
    have hu'_eq : u' = c • (1 : LatticeQuantumTorus q Ω) := by
      apply (monomialBasis q Ω).repr.injective
      ext x
      rw [← monomial_zero q Ω, map_smul, monomialBasis_repr_monomial, Finsupp.smul_single,
        smul_eq_mul, mul_one]
      by_cases hx : x = 0
      · subst hx; simp [c]
      · have hnot : x ∉ ((monomialBasis q Ω).repr u').support := by
          rw [hsupp_eq, Finset.mem_singleton]; exact hx
        rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_eq_of_ne hx]
    have h1 : c⁻¹ • u' = (1 : LatticeQuantumTorus q Ω) := by
      rw [hu'_eq, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [← h1, Algebra.smul_def]
    exact I.mul_mem_left _ _ hu'I

/-- Over a field `K`, if `q : Multiplicative ℚ →* Kˣ` is injective and `Ω` is skew-symmetric
and nondegenerate, then `LatticeQuantumTorus q Ω` is a simple ring. -/
theorem isSimpleRing_latticeQuantumTorus (q : Multiplicative ℚ →* Kˣ) (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ)
    (hq : Function.Injective q) (hΩ_skew : ∀ x y : L, Ω x y = -Ω y x)
    (hΩ_nd : ∀ x : L, x ≠ 0 → ∃ y : L, Ω y x ≠ 0) :
    IsSimpleRing (LatticeQuantumTorus q Ω) := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ or_iff_not_imp_left.mpr fun hI ↦ ?_
  obtain ⟨u, huI, hu0 : u ≠ 0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hI)
  exact I.one_mem_iff.mp (one_mem_ideal_aux hq hΩ_skew hΩ_nd I _ u huI hu0 rfl)

end Simplicity

/-! ### 5. Zero intertwiners and simplicity of crossed products -/

section CrossedProductSimplicity

/-- For a `ℤ`-torsion-free abelian group `L` and a faithful `Ω`-preserving action
`ρ : W →* (L ≃ₗ[ℤ] L)`, the induced skew action `latticeAutGroupHom q Ω ρ hρ` satisfies
`HasZeroIntertwiners`. -/
theorem hasZeroIntertwiners_latticeAutGroupHom {K L W : Type*} [CommSemiring K] [AddCommGroup L]
    [Module.IsTorsionFree ℤ L] [Monoid W] (q : Multiplicative ℚ →* Kˣ) (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ)
    (ρ : W →* (L ≃ₗ[ℤ] L)) (hρ : ∀ w x y, Ω (ρ w x) (ρ w y) = Ω x y)
    (h_faith : ∀ w : W, w ≠ 1 → ∃ y : L, ρ w y ≠ y) :
    PaperLib.CrossedSystem.HasZeroIntertwiners
      (PaperLib.CrossedSystem.ofAlgAutHom (latticeAutGroupHom q Ω ρ hρ)) := by
  classical
  rw [PaperLib.CrossedSystem.hasZeroIntertwiners_def]
  intro w hw u hu
  by_contra hu0
  obtain ⟨y, hy⟩ := h_faith w hw
  have hmul := hu (monomial q Ω y)
  rw [PaperLib.CrossedSystem.ofAlgAutHom_action, latticeAutGroupHom_apply_monomial] at hmul
  let S : Finset L := ((monomialBasis q Ω).repr u).support
  have hS_ne : S.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦
    hu0 ((monomialBasis q Ω).repr.injective (h0.trans (map_zero _).symm))
  have hL_supp : ((monomialBasis q Ω).repr (monomial q Ω y * u)).support =
      S.image (y + ·) := by
    ext z
    simp only [S, Finsupp.mem_support_iff, repr_monomial_mul, ne_eq, Units.mul_right_eq_zero,
      Finset.mem_image]
    exact ⟨fun hz ↦ ⟨z - y, hz, add_sub_cancel y z⟩,
      fun ⟨x, hx, hxz⟩ ↦ hxz ▸ by simpa [add_sub_cancel_left] using hx⟩
  have hR_supp : ((monomialBasis q Ω).repr (u * monomial q Ω (ρ w y))).support =
      S.image (ρ w y + ·) := by
    ext z
    simp only [S, Finsupp.mem_support_iff, repr_mul_monomial, ne_eq, Units.mul_right_eq_zero,
      Finset.mem_image]
    exact ⟨fun hz ↦ ⟨z - ρ w y, hz, add_sub_cancel (ρ w y) z⟩,
      fun ⟨x, hx, hxz⟩ ↦ hxz ▸ by simpa [add_sub_cancel_left] using hx⟩
  have hEq : S.image (y + ·) = S.image (ρ w y + ·) := by
    rw [← hL_supp, ← hR_supp, hmul]
  have hsum := congrArg (fun T : Finset L ↦ ∑ z ∈ T, z) hEq
  rw [Finset.sum_image (fun a _ b _ hab ↦ add_left_cancel hab),
    Finset.sum_image (fun a _ b _ hab ↦ add_left_cancel hab),
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const] at hsum
  have hcard_smul : S.card • y = S.card • ρ w y := add_right_cancel hsum
  have hdiff : (S.card : ℤ) • (y - ρ w y) = 0 := by
    rw [smul_sub, natCast_zsmul, natCast_zsmul, hcard_smul, sub_self]
  rcases smul_eq_zero.mp hdiff with hcard0 | hsub0
  · have hpos : 0 < S.card := Finset.Nonempty.card_pos hS_ne
    omega
  · exact hy (sub_eq_zero.mp hsub0).symm

/-- If `K` is a field, `q` is injective, `Ω` is skew-symmetric and nondegenerate, `L` is
`ℤ`-torsion-free, and `W` acts faithfully on `L` by `Ω`-preserving automorphisms, then the skew
group algebra `LatticeQuantumTorus q Ω ⋊ W` is a simple ring. -/
theorem isSimpleRing_crossedAlgebra_latticeQuantumTorus {K L W : Type*} [Field K]
    [AddCommGroup L] [Module.IsTorsionFree ℤ L] [Group W] (q : Multiplicative ℚ →* Kˣ)
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (hq : Function.Injective q)
    (hΩ_skew : ∀ x y : L, Ω x y = -Ω y x) (hΩ_nd : ∀ x : L, x ≠ 0 → ∃ y : L, Ω y x ≠ 0)
    (ρ : W →* (L ≃ₗ[ℤ] L)) (hρ : ∀ w x y, Ω (ρ w x) (ρ w y) = Ω x y)
    (h_faith : ∀ w : W, w ≠ 1 → ∃ y : L, ρ w y ≠ y) :
    IsSimpleRing
      (TauCeti.CrossedSystem.Algebra
        (PaperLib.CrossedSystem.ofAlgAutHom (latticeAutGroupHom q Ω ρ hρ))) := by
  have hSimple : IsSimpleRing (LatticeQuantumTorus q Ω) :=
    isSimpleRing_latticeQuantumTorus q Ω hq hΩ_skew hΩ_nd
  have hZero :
      PaperLib.CrossedSystem.HasZeroIntertwiners
        (PaperLib.CrossedSystem.ofAlgAutHom (latticeAutGroupHom q Ω ρ hρ)) :=
    hasZeroIntertwiners_latticeAutGroupHom q Ω ρ hρ h_faith
  exact PaperLib.CrossedSystem.Algebra.isSimpleRing_of_isOuterAction hZero.isOuterAction

end CrossedProductSimplicity

end QuantumTorus

/-! ### 6. Concrete exponential parameters, positive witnesses, and classical sharpness -/

namespace Real

/-- The exponential rational-power parameter `r ↦ exp(r) ∈ ℝˣ`. -/
noncomputable def expQuantumParam : Multiplicative ℚ →* ℝˣ where
  toFun r := Units.mk0 (Real.exp (r.toAdd : ℝ)) (Real.exp_ne_zero _)
  map_one' := by ext; simp
  map_mul' r s := by ext; simp [Real.exp_add]

/-- Definitional unfolding of `Real.expQuantumParam`. -/
theorem expQuantumParam_def :
    expQuantumParam =
      { toFun := fun r ↦ Units.mk0 (Real.exp (r.toAdd : ℝ)) (Real.exp_ne_zero _)
        map_one' := by ext; simp
        map_mul' := fun r s ↦ by ext; simp [Real.exp_add] } := rfl

/-- Evaluating `Real.expQuantumParam r` yields `Real.exp (r.toAdd : ℝ)` in `ℝ`. -/
@[simp, grind =] theorem expQuantumParam_apply (r : Multiplicative ℚ) :
    (expQuantumParam r : ℝ) = Real.exp (r.toAdd : ℝ) := rfl

/-- `Real.expQuantumParam : Multiplicative ℚ →* ℝˣ` is injective. -/
theorem expQuantumParam_injective : Function.Injective expQuantumParam := by
  intro r s hrs
  have hval : Real.exp (r.toAdd : ℝ) = Real.exp (s.toAdd : ℝ) := congrArg Units.val hrs
  exact Multiplicative.toAdd.injective (Rat.cast_injective (Real.exp_injective hval))

end Real

namespace Complex

/-- The real-exponential rational-power parameter `r ↦ exp(r) ∈ ℂˣ`. -/
noncomputable def expRealQuantumParam : Multiplicative ℚ →* ℂˣ where
  toFun r := Units.mk0 (Complex.exp ((r.toAdd : ℝ) : ℂ)) (Complex.exp_ne_zero _)
  map_one' := by ext; simp
  map_mul' r s := by ext; simp [Complex.exp_add]

/-- Definitional unfolding of `Complex.expRealQuantumParam`. -/
theorem expRealQuantumParam_def :
    expRealQuantumParam =
      { toFun := fun r ↦ Units.mk0 (Complex.exp ((r.toAdd : ℝ) : ℂ)) (Complex.exp_ne_zero _)
        map_one' := by ext; simp
        map_mul' := fun r s ↦ by ext; simp [Complex.exp_add] } := rfl

/-- Evaluating `Complex.expRealQuantumParam r` yields `Complex.exp ((r.toAdd : ℝ) : ℂ)` in `ℂ`. -/
@[simp, grind =] theorem expRealQuantumParam_apply (r : Multiplicative ℚ) :
    (expRealQuantumParam r : ℂ) = Complex.exp ((r.toAdd : ℝ) : ℂ) := rfl

/-- `Complex.expRealQuantumParam : Multiplicative ℚ →* ℂˣ` is injective. -/
theorem expRealQuantumParam_injective : Function.Injective expRealQuantumParam := by
  intro r s hrs
  have hval : Complex.exp ((r.toAdd : ℝ) : ℂ) = Complex.exp ((s.toAdd : ℝ) : ℂ) :=
    congrArg Units.val hrs
  rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.ofReal_inj] at hval
  exact Multiplicative.toAdd.injective (Rat.cast_injective (Real.exp_injective hval))

end Complex

namespace QuantumTorus

section Witnesses

/-- The standard symplectic `ℤ`-bilinear form `((a₁, b₁), (a₂, b₂)) ↦ a₁ * b₂ - b₁ * a₂` on
`ℤ × ℤ`. -/
def stdSymplecticForm : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ where
  toFun p :=
    { toFun := fun q ↦ p.1 * q.2 - p.2 * q.1
      map_add' := fun q₁ q₂ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' := fun c q ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' p₁ p₂ := LinearMap.ext fun q ↦ by
    simp only [Prod.fst_add, Prod.snd_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    ring
  map_smul' c p := LinearMap.ext fun q ↦ by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, RingHom.id_apply]
    ring

/-- Definitional unfolding of `QuantumTorus.stdSymplecticForm`. -/
theorem stdSymplecticForm_def (p q : ℤ × ℤ) :
    stdSymplecticForm p q = p.1 * q.2 - p.2 * q.1 := rfl

/-- Evaluating `stdSymplecticForm` on `(a₁, b₁)` and `(a₂, b₂)`. -/
@[simp, grind =] theorem stdSymplecticForm_apply (p q : ℤ × ℤ) :
    stdSymplecticForm p q = p.1 * q.2 - p.2 * q.1 := rfl

/-- `stdSymplecticForm` is skew-symmetric. -/
theorem stdSymplecticForm_skew (p q : ℤ × ℤ) :
    stdSymplecticForm p q = -stdSymplecticForm q p := by
  simp only [stdSymplecticForm_apply]; ring

/-- `stdSymplecticForm` is nondegenerate on `ℤ × ℤ`. -/
theorem stdSymplecticForm_nondegenerate (p : ℤ × ℤ) (hp : p ≠ 0) :
    ∃ q : ℤ × ℤ, stdSymplecticForm q p ≠ 0 := by
  by_cases ha : p.1 = 0
  · refine ⟨(1, 0), ?_⟩
    simp only [stdSymplecticForm_apply, one_mul, zero_mul, sub_zero]
    intro hb
    exact hp (Prod.ext ha hb)
  · refine ⟨(0, 1), ?_⟩
    simp only [stdSymplecticForm_apply, zero_mul, one_mul, zero_sub, neg_ne_zero]
    exact ha

/-- Concrete simplicity witness over `ℝ` with `Real.expQuantumParam` and `stdSymplecticForm`. -/
theorem isSimpleRing_real_stdSymplectic :
    IsSimpleRing (LatticeQuantumTorus Real.expQuantumParam stdSymplecticForm) :=
  isSimpleRing_latticeQuantumTorus Real.expQuantumParam stdSymplecticForm
    Real.expQuantumParam_injective stdSymplecticForm_skew stdSymplecticForm_nondegenerate

/-- Concrete simplicity witness over `ℂ` with `Complex.expRealQuantumParam` and
`stdSymplecticForm`. -/
theorem isSimpleRing_complex_stdSymplectic :
    IsSimpleRing (LatticeQuantumTorus Complex.expRealQuantumParam stdSymplecticForm) :=
  isSimpleRing_latticeQuantumTorus Complex.expRealQuantumParam stdSymplecticForm
    Complex.expRealQuantumParam_injective stdSymplecticForm_skew stdSymplecticForm_nondegenerate

/-- The natural scalar action of `ℤˣ = {±1}` on `ℤ × ℤ` by `ℤ`-linear automorphisms. -/
def unitsIntPairAut : ℤˣ →* ((ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ)) where
  toFun u :=
    { toFun := fun p ↦ (u : ℤ) • p
      invFun := fun p ↦ (u : ℤ) • p
      left_inv := fun p ↦ by
        dsimp only
        rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
      right_inv := fun p ↦ by
        dsimp only
        rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
      map_add' := fun _ _ ↦ smul_add _ _ _
      map_smul' := fun c p ↦ (smul_comm c (u : ℤ) p).symm }
  map_one' := LinearEquiv.ext fun p ↦ by simp
  map_mul' u₁ u₂ := LinearEquiv.ext fun p ↦ by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, mul_apply_eq_comp, Units.val_mul, mul_smul]
    rfl

/-- Evaluating `unitsIntPairAut u` on `p : ℤ × ℤ` gives `(u : ℤ) • p`. -/
@[simp, grind =] theorem unitsIntPairAut_apply (u : ℤˣ) (p : ℤ × ℤ) :
    unitsIntPairAut u p = (u : ℤ) • p := rfl

/-- `unitsIntPairAut` preserves `stdSymplecticForm`. -/
theorem unitsIntPairAut_preserves (u : ℤˣ) (p q : ℤ × ℤ) :
    stdSymplecticForm (unitsIntPairAut u p) (unitsIntPairAut u q) = stdSymplecticForm p q := by
  simp only [unitsIntPairAut_apply, stdSymplecticForm_apply, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  have hsq : (u : ℤ) * (u : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  calc
    ((u : ℤ) * p.1) * ((u : ℤ) * q.2) - ((u : ℤ) * p.2) * ((u : ℤ) * q.1)
      = ((u : ℤ) * (u : ℤ)) * (p.1 * q.2 - p.2 * q.1) := by ring
    _ = p.1 * q.2 - p.2 * q.1 := by rw [hsq, one_mul]

/-- Concrete crossed-product simplicity witness for `ℤˣ = {±1}` acting by negation on `ℤ × ℤ`
over `LatticeQuantumTorus Real.expQuantumParam stdSymplecticForm`. -/
theorem isSimpleRing_crossedAlgebra_real_stdSymplectic :
    IsSimpleRing
      (TauCeti.CrossedSystem.Algebra
        (PaperLib.CrossedSystem.ofAlgAutHom
          (latticeAutGroupHom Real.expQuantumParam stdSymplecticForm unitsIntPairAut
            unitsIntPairAut_preserves))) :=
  isSimpleRing_crossedAlgebra_latticeQuantumTorus Real.expQuantumParam stdSymplecticForm
    Real.expQuantumParam_injective stdSymplecticForm_skew stdSymplecticForm_nondegenerate
    unitsIntPairAut unitsIntPairAut_preserves fun u hu ↦ by
      refine ⟨((1 : ℤ), (0 : ℤ)), fun h ↦ hu ?_⟩
      rw [unitsIntPairAut_apply] at h
      have h1 := congrArg Prod.fst h
      simp only [Prod.smul_fst, smul_eq_mul, mul_one] at h1
      exact Units.ext h1

/-- Sharpness at `q = 1`: even though `stdSymplecticForm` is skew-symmetric and nondegenerate,
`LatticeQuantumTorus (1 : Multiplicative ℚ →* ℚˣ) stdSymplecticForm` is not a simple ring,
witnessed by the augmentation homomorphism to `ℚ`. -/
theorem not_isSimpleRing_latticeQuantumTorus_one :
    ¬ IsSimpleRing (LatticeQuantumTorus (1 : Multiplicative ℚ →* ℚˣ) stdSymplecticForm) := by
  intro hSimple
  let aug :
      LatticeQuantumTorus (1 : Multiplicative ℚ →* ℚˣ) stdSymplecticForm →ₐ[ℚ] ℚ :=
    TauCeti.TwistedMonoidAlgebra.lift (fun _ ↦ (1 : ℚ)) rfl (fun _ _ ↦ by simp)
  have hinj : Function.Injective aug.toRingHom := RingHom.injective aug.toRingHom
  have h10 : aug.toRingHom (monomial (1 : Multiplicative ℚ →* ℚˣ) stdSymplecticForm (1, 0)) =
      aug.toRingHom (monomial (1 : Multiplicative ℚ →* ℚˣ) stdSymplecticForm (0, 0)) := by
    change aug (monomial _ _ (1, 0)) = aug (monomial _ _ (0, 0))
    simp only [aug, monomial_def, TauCeti.TwistedMonoidAlgebra.lift_of]
  have hmon := monomial_injective (1 : Multiplicative ℚ →* ℚˣ) stdSymplecticForm (hinj h10)
  have hfst := congrArg Prod.fst hmon
  simp at hfst

end Witnesses

end QuantumTorus
