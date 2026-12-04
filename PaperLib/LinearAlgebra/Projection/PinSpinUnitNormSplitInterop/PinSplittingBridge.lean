/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Pin.Action
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.UnitNorm

import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.Pin.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Basic

/-!
# Clifford Pin/Spin Reflections and Integral Lattice Unit-Norm Orthogonal Splittings

This module builds a bridge between two families of orthogonal decompositions:

1. **Clifford Pin and Spin reflections**: For a quadratic form `Q : QuadraticForm R M` over a
   commutative ring `R` in which `2` is invertible, any vector `v : M` with `Q v = -1` defines a
   Pin group generator `pinReflectionGen Q hv` acting on `M` as the orthogonal reflection
   `pinReflection Q hv`. Averaging the identity with this involution produces complementary
   orthogonal idempotents `pinLineProj Q hv` (onto `R ∙ v`) and `pinHyperplaneProj Q hv` (onto
   the polar orthogonal hyperplane `LinearMap.ker (QuadraticMap.polarBilin Q v)`), satisfying the
   Pythagorean identity and matching Mathlib's `Submodule.projection`. Products of two such
   generators give elements `spinReflectionPair Q hv hw` of `spinGroup Q`, whose
   orthogonal action factors as the composition of the two Pin reflections and exhibits the
   spinorial sign `-1` on orthogonal pairs.
2. **Integral lattice unit-norm orthogonal splittings**: For an integral lattice
   `L : TauCeti.IntegralLattice V` and a lattice vector `x : L` with unit norm
   `IsUnit (L.integralForm x x)`, the splitting isometry `L.unitNormSplittingIsometry x hx`
   induces complementary rational projections `unitNormLineProj L x hx` and
   `unitNormOrthProj L x hx` that are idempotent, preserve the integral carrier `L.carrier`,
   satisfy the bilinear Pythagorean law, and factor the lattice determinant, discriminant, rank,
   and nondegeneracy. Rescaling `L.form.toQuadraticMap` by `-(L.integralForm x x : ℚ)` produces
   `unitNormQuadratic L x` with norm `-1` on `x`, identifying the Pin line/hyperplane projections
   with the unit-norm splitting projections and lifting the Clifford Pin reflection to an
   involutive lattice isometry `unitNormPinReflectionIsometry L x hx`.

All proofs use standard Lean axioms.

## Main definitions

* `PaperLib.LinearAlgebra.PinLatticeDiscrInterop.pinReflectionGen`: the Pin group generator
  `ι Q v` for a vector `v` with `Q v = -1`.
* `PaperLib.LinearAlgebra.PinLatticeDiscrInterop.pinReflection`: the linear involution on `M`
  induced by `pinReflectionGen`.
* `PaperLib.LinearAlgebra.PinLatticeDiscrInterop.pinLineProj`,
  `PaperLib.LinearAlgebra.PinLatticeDiscrInterop.pinHyperplaneProj`: complementary orthogonal
  projections associated to a Pin reflection.
* `PaperLib.LinearAlgebra.PinLatticeDiscrInterop.spinReflectionPair`: the Spin group element
  `ι Q v * ι Q w` for two vectors of norm `-1`.
* `PaperLib.LinearAlgebra.PinLatticeDiscrInterop.unitNormLineProj`,
  `PaperLib.LinearAlgebra.PinLatticeDiscrInterop.unitNormOrthProj`: orthogonal projections induced
  by `TauCeti.IntegralLattice.unitNormSplittingIsometry`.
* `PaperLib.LinearAlgebra.PinLatticeDiscrInterop.unitNormQuadratic`: the sign-adjusted rational
  quadratic form making a unit-norm lattice vector have quadratic value `-1`.
* `PaperLib.LinearAlgebra.PinLatticeDiscrInterop.unitNormPinReflectionIsometry`: the involutive
  lattice automorphism lifting the Clifford Pin reflection along a unit-norm vector.

## Main results

* `PaperLib.LinearAlgebra.PinLatticeDiscrInterop.pinToOrthogonal_spinReflection_pair_simp`: the
  Pin orthogonal action on `spinToPin Q (spinReflectionPair Q hv hw)` factors as the product of the
  two Pin reflections.
* `PaperLib.LinearAlgebra.PinLatticeDiscrInterop.unitNormSplitting_orthogonalProjection_idemp`: the
  line projection induced by a unit-norm splitting is idempotent.
* `PaperLib.LinearAlgebra.PinLatticeDiscrInterop.unitNormSplitting_determinant_factor_simp`: the
  determinant of `L` factors as `L.integralForm x x` times the determinant of the orthogonal
  complement of `ℤ ∙ x`.
* `PaperLib.LinearAlgebra.PinLatticeDiscrInterop.pinLineProj_unitNormQuadratic_eq` and
  `PaperLib.LinearAlgebra.PinLatticeDiscrInterop.pinHyperplaneProj_unitNormQuadratic_eq`: exact
  identification of the Clifford Pin projections with the lattice unit-norm splitting projections.

## References

* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics **67**,
  Amer. Math. Soc., 2005, doi:10.1090/gsm/067.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999, doi:10.1007/978-1-4757-6568-7.
-/

public section

universe u v

namespace PaperLib.LinearAlgebra.PinLatticeDiscrInterop

open QuadraticMap CliffordAlgebra

/-! ### Section 1: Clifford Pin reflection generators and involutions -/

section PinReflections

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M)

/-- The Pin group element represented by a vector `v` of quadratic norm `-1`. -/
def pinReflectionGen {v : M} (hv : Q v = -1) : _root_.pinGroup Q :=
  ⟨CliffordAlgebra.ι Q v, CliffordAlgebra.ι_mem_pinGroup hv⟩

/-- The underlying Clifford algebra element of `pinReflectionGen` is `ι Q v`. -/
@[simp]
theorem coe_pinReflectionGen {v : M} (hv : Q v = -1) :
    (pinReflectionGen Q hv : CliffordAlgebra Q) = CliffordAlgebra.ι Q v := by
  rfl

/-- The image of `pinReflectionGen` in the Lipschitz group has underlying element `ι Q v`. -/
theorem coe_pinToLipschitz_pinReflectionGen {v : M} (hv : Q v = -1) :
    ((CliffordAlgebra.pinToLipschitz Q (pinReflectionGen Q hv) : (CliffordAlgebra Q)ˣ) :
      CliffordAlgebra Q) = CliffordAlgebra.ι Q v :=
  CliffordAlgebra.coe_pinToLipschitz_apply Q (pinReflectionGen Q hv)

/-- The Clifford conjugate `star` of a Pin reflection generator negates the vector. -/
theorem star_coe_pinReflectionGen {v : M} (hv : Q v = -1) :
    star (pinReflectionGen Q hv : CliffordAlgebra Q) = -CliffordAlgebra.ι Q v := by
  rw [coe_pinReflectionGen]
  simp [CliffordAlgebra.star_def, CliffordAlgebra.involute_ι, CliffordAlgebra.reverse_ι]

/-- The inverse of `pinReflectionGen` in the Lipschitz group has underlying element `-ι Q v`. -/
theorem coe_inv_pinToLipschitz_pinReflectionGen {v : M} (hv : Q v = -1) :
    (((CliffordAlgebra.pinToLipschitz Q (pinReflectionGen Q hv) : (CliffordAlgebra Q)ˣ)⁻¹ :
      (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = -CliffordAlgebra.ι Q v := by
  rw [TauCeti.CliffordAlgebra.coe_inv_pinToLipschitz, star_coe_pinReflectionGen]

/-- The product of a Pin reflection generator with itself in the Clifford algebra is `-1`. -/
theorem coe_pinReflectionGen_mul_self {v : M} (hv : Q v = -1) :
    (pinReflectionGen Q hv : CliffordAlgebra Q) * (pinReflectionGen Q hv : CliffordAlgebra Q) =
      -1 := by
  rw [coe_pinReflectionGen, CliffordAlgebra.ι_sq_scalar, hv, map_neg, map_one]

/-- The square of a Pin reflection generator in the Clifford algebra is `-1`. -/
theorem pinReflectionGen_sq {v : M} (hv : Q v = -1) :
    (pinReflectionGen Q hv : CliffordAlgebra Q) ^ 2 = -1 := by
  rw [pow_two, coe_pinReflectionGen_mul_self]

/-- The Clifford norm `star x * x` of a Pin reflection generator is `1`. -/
theorem star_mul_coe_pinReflectionGen {v : M} (hv : Q v = -1) :
    star (pinReflectionGen Q hv : CliffordAlgebra Q) *
      (pinReflectionGen Q hv : CliffordAlgebra Q) = 1 := by
  rw [star_coe_pinReflectionGen, coe_pinReflectionGen, neg_mul,
    CliffordAlgebra.ι_sq_scalar, hv, map_neg, map_one, neg_neg]

/-- Negating the generating vector negates the underlying Clifford algebra element of
`pinReflectionGen`. -/
theorem pinReflectionGen_neg {v : M} (hv : Q v = -1) (hnv : Q (-v) = -1) :
    (pinReflectionGen Q hnv : CliffordAlgebra Q) =
      -(pinReflectionGen Q hv : CliffordAlgebra Q) := by
  rw [coe_pinReflectionGen, coe_pinReflectionGen, map_neg]

private theorem polar_self_of_eq_neg_one {v : M} (hv : Q v = -1) :
    QuadraticMap.polar Q v v = -2 := by
  rw [QuadraticMap.polar_self, hv]
  ring

variable [Invertible (2 : R)]

/-- The linear automorphism of `M` induced by the Pin reflection generator `pinReflectionGen`. -/
def pinReflection {v : M} (hv : Q v = -1) : M ≃ₗ[R] M :=
  ((CliffordAlgebra.pinToOrthogonal Q (pinReflectionGen Q hv) :
    TauCeti.QuadraticMap.orthogonalGroup Q) : M ≃ₗ[R] M)

/-- Definitional expansion of `pinReflection Q hv`. -/
theorem pinReflection_def {v : M} (hv : Q v = -1) :
    pinReflection Q hv =
      ((CliffordAlgebra.pinToOrthogonal Q (pinReflectionGen Q hv) :
        TauCeti.QuadraticMap.orthogonalGroup Q) : M ≃ₗ[R] M) := by
  rfl

/-- Explicit formula for the Pin reflection along a vector of quadratic norm `-1`. -/
theorem pinReflection_apply {v : M} (hv : Q v = -1) (m : M) :
    pinReflection Q hv m = m + QuadraticMap.polar Q v m • v :=
  CliffordAlgebra.pinToOrthogonal_ι_apply hv m

/-- The Pin reflection along `v` negates `v`. -/
@[simp]
theorem pinReflection_self {v : M} (hv : Q v = -1) :
    pinReflection Q hv v = -v := by
  rw [pinReflection_apply, polar_self_of_eq_neg_one Q hv]
  have h : (-2 : R) • v = -(v + v) := by
    rw [neg_smul, two_smul]
  rw [h]
  abel

/-- Vectors polar-orthogonal to `v` are fixed by the Pin reflection along `v`. -/
theorem pinReflection_of_polar_eq_zero {v : M} (hv : Q v = -1) {m : M}
    (hm : QuadraticMap.polar Q v m = 0) :
    pinReflection Q hv m = m := by
  rw [pinReflection_apply, hm, zero_smul, add_zero]

/-- Applying the Pin reflection along `v` negates the polar pairing with `v`. -/
theorem polar_self_pinReflection {v : M} (hv : Q v = -1) (m : M) :
    QuadraticMap.polar Q v (pinReflection Q hv m) = -QuadraticMap.polar Q v m := by
  rw [pinReflection_apply, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
    polar_self_of_eq_neg_one Q hv]
  ring

/-- The Pin reflection is an involution on `M`. -/
theorem pinReflection_involutive {v : M} (hv : Q v = -1) :
    Function.Involutive (pinReflection Q hv) := by
  intro m
  rw [pinReflection_apply, polar_self_pinReflection Q hv, pinReflection_apply]
  rw [neg_smul, add_neg_cancel_right]

/-- Applying `pinReflection Q hv` twice yields the original vector. -/
@[simp]
theorem pinReflection_pinReflection {v : M} (hv : Q v = -1) (m : M) :
    pinReflection Q hv (pinReflection Q hv m) = m :=
  pinReflection_involutive Q hv m

/-- The composition of `pinReflection Q hv` with itself as a linear map is the identity. -/
theorem pinReflection_comp_self {v : M} (hv : Q v = -1) :
    (pinReflection Q hv).toLinearMap ∘ₗ (pinReflection Q hv).toLinearMap = LinearMap.id := by
  ext m
  exact pinReflection_pinReflection Q hv m

/-- The inverse of `pinReflection Q hv` is itself. -/
@[simp]
theorem pinReflection_symm {v : M} (hv : Q v = -1) :
    (pinReflection Q hv).symm = pinReflection Q hv := by
  ext m
  apply (pinReflection Q hv).injective
  simp

/-- In the orthogonal group `O(Q)`, the image of `pinReflectionGen Q hv` squares to `1`. -/
@[simp]
theorem pinToOrthogonal_pinReflectionGen_mul_self {v : M} (hv : Q v = -1) :
    CliffordAlgebra.pinToOrthogonal Q (pinReflectionGen Q hv) *
      CliffordAlgebra.pinToOrthogonal Q (pinReflectionGen Q hv) = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro m
  exact pinReflection_pinReflection Q hv m

/-- The Pin reflection preserves the quadratic form `Q`. -/
@[simp]
theorem pinReflection_map_app {v : M} (hv : Q v = -1) (m : M) :
    Q (pinReflection Q hv m) = Q m :=
  (TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp
    (CliffordAlgebra.pinToOrthogonal Q (pinReflectionGen Q hv)).2) m

/-- The Pin reflection preserves the polar bilinear form of `Q`. -/
theorem polar_pinReflection_left {v : M} (hv : Q v = -1) (m n : M) :
    QuadraticMap.polar Q (pinReflection Q hv m) (pinReflection Q hv n) =
      QuadraticMap.polar Q m n := by
  simp only [QuadraticMap.polar, ← map_add, pinReflection_map_app]

/-- Negating the norm-`-1` vector `v` leaves the Pin reflection unchanged. -/
theorem pinReflection_neg {v : M} (hv : Q v = -1) (hnv : Q (-v) = -1) :
    pinReflection Q hnv = pinReflection Q hv := by
  ext m
  rw [pinReflection_apply, pinReflection_apply, ← QuadraticMap.polarBilin_apply_apply, map_neg,
    LinearMap.neg_apply, QuadraticMap.polarBilin_apply_apply, smul_neg, neg_smul, neg_neg]

end PinReflections

/-! ### Section 2: Orthogonal projections induced by Clifford Pin reflections -/

section PinProjections

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]

/-- The orthogonal projection onto the line `R ∙ v` induced by the Pin reflection along `v`. -/
def pinLineProj {v : M} (hv : Q v = -1) : M →ₗ[R] M :=
  ⅟(2 : R) • (LinearMap.id - (pinReflection Q hv).toLinearMap)

/-- Definitional expansion of `pinLineProj Q hv`. -/
theorem pinLineProj_def {v : M} (hv : Q v = -1) :
    pinLineProj Q hv = ⅟(2 : R) • (LinearMap.id - (pinReflection Q hv).toLinearMap) := by
  rfl

/-- The orthogonal projection onto the polar hyperplane `ker (polarBilin Q v)` induced by the
Pin reflection along `v`. -/
def pinHyperplaneProj {v : M} (hv : Q v = -1) : M →ₗ[R] M :=
  ⅟(2 : R) • (LinearMap.id + (pinReflection Q hv).toLinearMap)

/-- Definitional expansion of `pinHyperplaneProj Q hv`. -/
theorem pinHyperplaneProj_def {v : M} (hv : Q v = -1) :
    pinHyperplaneProj Q hv = ⅟(2 : R) • (LinearMap.id + (pinReflection Q hv).toLinearMap) := by
  rfl

/-- Explicit formula for `pinLineProj Q hv`. -/
theorem pinLineProj_apply {v : M} (hv : Q v = -1) (m : M) :
    pinLineProj Q hv m = -(⅟(2 : R) * QuadraticMap.polar Q v m) • v := by
  simp only [pinLineProj, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe, pinReflection_apply]
  rw [sub_add_cancel_left, smul_neg, smul_smul, neg_smul]

/-- Explicit formula for `pinHyperplaneProj Q hv`. -/
theorem pinHyperplaneProj_apply {v : M} (hv : Q v = -1) (m : M) :
    pinHyperplaneProj Q hv m = m + (⅟(2 : R) * QuadraticMap.polar Q v m) • v := by
  simp only [pinHyperplaneProj, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe, pinReflection_apply]
  have hadd :
      m + (m + QuadraticMap.polar Q v m • v) = (2 : R) • m + QuadraticMap.polar Q v m • v := by
    rw [two_smul, add_assoc]
  rw [hadd, smul_add, smul_smul, invOf_mul_self, one_smul, smul_smul]

/-- The line projection fixes its generating vector `v`. -/
@[simp]
theorem pinLineProj_self {v : M} (hv : Q v = -1) :
    pinLineProj Q hv v = v := by
  rw [pinLineProj_apply, polar_self_of_eq_neg_one Q hv, mul_neg, neg_neg, invOf_mul_self, one_smul]

/-- The hyperplane projection annihilates the generating vector `v`. -/
@[simp]
theorem pinHyperplaneProj_self {v : M} (hv : Q v = -1) :
    pinHyperplaneProj Q hv v = 0 := by
  rw [pinHyperplaneProj_apply, polar_self_of_eq_neg_one Q hv, mul_neg, invOf_mul_self,
    neg_smul, one_smul, add_neg_cancel]

/-- The line projection vanishes on vectors polar-orthogonal to `v`. -/
theorem pinLineProj_of_polar_eq_zero {v : M} (hv : Q v = -1) {m : M}
    (hm : QuadraticMap.polar Q v m = 0) :
    pinLineProj Q hv m = 0 := by
  rw [pinLineProj_apply, hm, mul_zero, neg_zero, zero_smul]

/-- The hyperplane projection fixes vectors polar-orthogonal to `v`. -/
theorem pinHyperplaneProj_of_polar_eq_zero {v : M} (hv : Q v = -1) {m : M}
    (hm : QuadraticMap.polar Q v m = 0) :
    pinHyperplaneProj Q hv m = m := by
  rw [pinHyperplaneProj_apply, hm, mul_zero, zero_smul, add_zero]

/-- The line and hyperplane projections sum pointwise to the identity. -/
theorem pinLineProj_add_pinHyperplaneProj_apply {v : M} (hv : Q v = -1) (m : M) :
    pinLineProj Q hv m + pinHyperplaneProj Q hv m = m := by
  rw [pinLineProj_apply, pinHyperplaneProj_apply, neg_smul]
  abel

/-- The line and hyperplane projections sum to `LinearMap.id`. -/
theorem pinLineProj_add_pinHyperplaneProj {v : M} (hv : Q v = -1) :
    pinLineProj Q hv + pinHyperplaneProj Q hv = LinearMap.id := by
  ext m
  exact pinLineProj_add_pinHyperplaneProj_apply Q hv m

/-- The difference of the hyperplane and line projections recovers the Pin reflection. -/
theorem pinHyperplaneProj_sub_pinLineProj {v : M} (hv : Q v = -1) :
    pinHyperplaneProj Q hv - pinLineProj Q hv = (pinReflection Q hv).toLinearMap := by
  ext m
  rw [LinearMap.sub_apply, pinHyperplaneProj_apply, pinLineProj_apply, LinearEquiv.coe_coe,
    pinReflection_apply, neg_smul, sub_neg_eq_add, add_assoc, ← add_smul]
  congr 2
  have h : ⅟(2 : R) * QuadraticMap.polar Q v m + ⅟(2 : R) * QuadraticMap.polar Q v m =
      (2 * ⅟(2 : R)) * QuadraticMap.polar Q v m := by ring
  rw [h, mul_invOf_self, one_mul]

/-- The line projection is idempotent pointwise. -/
@[simp]
theorem pinLineProj_pinLineProj {v : M} (hv : Q v = -1) (m : M) :
    pinLineProj Q hv (pinLineProj Q hv m) = pinLineProj Q hv m := by
  rw [pinLineProj_apply Q hv m, map_smul, pinLineProj_self]

/-- The line projection is an idempotent linear endomorphism. -/
@[simp]
theorem pinLineProj_comp_self {v : M} (hv : Q v = -1) :
    pinLineProj Q hv ∘ₗ pinLineProj Q hv = pinLineProj Q hv := by
  ext m
  exact pinLineProj_pinLineProj Q hv m

/-- `pinLineProj Q hv` is an idempotent element in `Module.End R M`. -/
theorem isIdempotentElem_pinLineProj {v : M} (hv : Q v = -1) :
    IsIdempotentElem (pinLineProj Q hv) :=
  pinLineProj_comp_self Q hv

/-- The polar pairing of `v` with the hyperplane projection of any vector vanishes. -/
@[simp]
theorem polar_pinHyperplaneProj_right {v : M} (hv : Q v = -1) (m : M) :
    QuadraticMap.polar Q v (pinHyperplaneProj Q hv m) = 0 := by
  rw [pinHyperplaneProj_apply, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
    polar_self_of_eq_neg_one Q hv, smul_eq_mul]
  have h : ⅟(2 : R) * QuadraticMap.polar Q v m * -2 =
      -(2 * ⅟(2 : R)) * QuadraticMap.polar Q v m := by ring
  rw [h, mul_invOf_self]
  ring

/-- The hyperplane projection is idempotent pointwise. -/
@[simp]
theorem pinHyperplaneProj_pinHyperplaneProj {v : M} (hv : Q v = -1) (m : M) :
    pinHyperplaneProj Q hv (pinHyperplaneProj Q hv m) = pinHyperplaneProj Q hv m :=
  pinHyperplaneProj_of_polar_eq_zero Q hv (polar_pinHyperplaneProj_right Q hv m)

/-- The hyperplane projection is an idempotent linear endomorphism. -/
@[simp]
theorem pinHyperplaneProj_comp_self {v : M} (hv : Q v = -1) :
    pinHyperplaneProj Q hv ∘ₗ pinHyperplaneProj Q hv = pinHyperplaneProj Q hv := by
  ext m
  exact pinHyperplaneProj_pinHyperplaneProj Q hv m

/-- `pinHyperplaneProj Q hv` is an idempotent element in `Module.End R M`. -/
theorem isIdempotentElem_pinHyperplaneProj {v : M} (hv : Q v = -1) :
    IsIdempotentElem (pinHyperplaneProj Q hv) :=
  pinHyperplaneProj_comp_self Q hv

/-- The line and hyperplane projections are mutually orthogonal (`line ∘ hyperplane = 0`). -/
@[simp]
theorem pinLineProj_comp_pinHyperplaneProj {v : M} (hv : Q v = -1) :
    pinLineProj Q hv ∘ₗ pinHyperplaneProj Q hv = 0 := by
  ext m
  exact pinLineProj_of_polar_eq_zero Q hv (polar_pinHyperplaneProj_right Q hv m)

/-- The hyperplane and line projections are mutually orthogonal (`hyperplane ∘ line = 0`). -/
@[simp]
theorem pinHyperplaneProj_comp_pinLineProj {v : M} (hv : Q v = -1) :
    pinHyperplaneProj Q hv ∘ₗ pinLineProj Q hv = 0 := by
  ext m
  rw [LinearMap.comp_apply, LinearMap.zero_apply, pinLineProj_apply, map_smul,
    pinHyperplaneProj_self, smul_zero]

/-- Any image of `pinLineProj` is polar-orthogonal to any image of `pinHyperplaneProj`. -/
theorem polar_pinLineProj_pinHyperplaneProj {v : M} (hv : Q v = -1) (m n : M) :
    QuadraticMap.polar Q (pinLineProj Q hv m) (pinHyperplaneProj Q hv n) = 0 := by
  rw [pinLineProj_apply, QuadraticMap.polar_smul_left, polar_pinHyperplaneProj_right, smul_zero]

/-- Pythagorean decomposition of `Q` along the Pin line and hyperplane projections. -/
theorem map_eq_add_pinLineProj_pinHyperplaneProj {v : M} (hv : Q v = -1) (m : M) :
    Q m = Q (pinLineProj Q hv m) + Q (pinHyperplaneProj Q hv m) := by
  conv_lhs => rw [← pinLineProj_add_pinHyperplaneProj_apply Q hv m]
  rw [QuadraticMap.map_add Q, polar_pinLineProj_pinHyperplaneProj, add_zero]

/-- The range of `pinLineProj Q hv` is the line `R ∙ v`. -/
theorem range_pinLineProj {v : M} (hv : Q v = -1) :
    LinearMap.range (pinLineProj Q hv) = R ∙ v := by
  apply le_antisymm
  · rintro _ ⟨m, rfl⟩
    rw [pinLineProj_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨v, pinLineProj_self Q hv⟩

/-- The kernel of `pinLineProj Q hv` is the polar orthogonal hyperplane of `v`. -/
theorem ker_pinLineProj {v : M} (hv : Q v = -1) :
    LinearMap.ker (pinLineProj Q hv) = LinearMap.ker (QuadraticMap.polarBilin Q v) := by
  ext m
  simp only [LinearMap.mem_ker, QuadraticMap.polarBilin_apply_apply]
  constructor
  · intro hm
    have h0 := congrArg (QuadraticMap.polar Q v) hm
    rw [QuadraticMap.polar_zero_right, pinLineProj_apply, QuadraticMap.polar_smul_right,
      polar_self_of_eq_neg_one Q hv, smul_eq_mul] at h0
    have h1 : -(⅟(2 : R) * QuadraticMap.polar Q v m) * -2 =
        (2 * ⅟(2 : R)) * QuadraticMap.polar Q v m := by ring
    rw [h1, mul_invOf_self, one_mul] at h0
    exact h0
  · exact pinLineProj_of_polar_eq_zero Q hv

/-- The range of `pinHyperplaneProj Q hv` is the polar orthogonal hyperplane of `v`. -/
theorem range_pinHyperplaneProj {v : M} (hv : Q v = -1) :
    LinearMap.range (pinHyperplaneProj Q hv) = LinearMap.ker (QuadraticMap.polarBilin Q v) := by
  apply le_antisymm
  · rintro _ ⟨m, rfl⟩
    simp only [LinearMap.mem_ker, QuadraticMap.polarBilin_apply_apply]
    exact polar_pinHyperplaneProj_right Q hv m
  · intro m hm
    simp only [LinearMap.mem_ker, QuadraticMap.polarBilin_apply_apply] at hm
    exact ⟨m, pinHyperplaneProj_of_polar_eq_zero Q hv hm⟩

/-- The kernel of `pinHyperplaneProj Q hv` is the line `R ∙ v`. -/
theorem ker_pinHyperplaneProj {v : M} (hv : Q v = -1) :
    LinearMap.ker (pinHyperplaneProj Q hv) = R ∙ v := by
  ext m
  simp only [LinearMap.mem_ker]
  constructor
  · intro hm
    have hsum := pinLineProj_add_pinHyperplaneProj_apply Q hv m
    rw [hm, add_zero] at hsum
    rw [← hsum]
    exact range_pinLineProj Q hv ▸ LinearMap.mem_range_self (pinLineProj Q hv) m
  · intro hm
    rcases Submodule.mem_span_singleton.mp hm with ⟨c, rfl⟩
    rw [map_smul, pinHyperplaneProj_self, smul_zero]

/-- The line `R ∙ v` and the polar hyperplane `ker (polarBilin Q v)` are complementary
submodules. -/
theorem isCompl_span_ker_polarBilin {v : M} (hv : Q v = -1) :
    IsCompl (R ∙ v) (LinearMap.ker (QuadraticMap.polarBilin Q v)) := by
  rw [← range_pinLineProj Q hv, ← ker_pinLineProj Q hv]
  exact LinearMap.IsIdempotentElem.isCompl (isIdempotentElem_pinLineProj Q hv)

/-- The Pin line projection agrees with Mathlib's `Submodule.projection` for the orthogonal
splitting `R ∙ v ⊕ ker (polarBilin Q v)`. -/
theorem pinLineProj_eq_submodule_projection {v : M} (hv : Q v = -1) :
    pinLineProj Q hv =
      (R ∙ v).projection (LinearMap.ker (QuadraticMap.polarBilin Q v))
        (isCompl_span_ker_polarBilin Q hv) := by
  apply LinearMap.IsIdempotentElem.ext_iff (isIdempotentElem_pinLineProj Q hv)
    (Submodule.isIdempotentElem_projection _) |>.mpr
  exact ⟨(range_pinLineProj Q hv).trans (Submodule.range_projection _).symm,
    (ker_pinLineProj Q hv).trans (Submodule.ker_projection _).symm⟩

/-- The Pin hyperplane projection agrees with Mathlib's `Submodule.projection` onto
`ker (polarBilin Q v)` along `R ∙ v`. -/
theorem pinHyperplaneProj_eq_submodule_projection {v : M} (hv : Q v = -1) :
    pinHyperplaneProj Q hv =
      (LinearMap.ker (QuadraticMap.polarBilin Q v)).projection (R ∙ v)
        (isCompl_span_ker_polarBilin Q hv).symm := by
  apply LinearMap.IsIdempotentElem.ext_iff (isIdempotentElem_pinHyperplaneProj Q hv)
    (Submodule.isIdempotentElem_projection _) |>.mpr
  exact ⟨(range_pinHyperplaneProj Q hv).trans (Submodule.range_projection _).symm,
    (ker_pinHyperplaneProj Q hv).trans (Submodule.ker_projection _).symm⟩

/-- Negating the norm-`-1` generator `v` leaves the Pin line projection unchanged. -/
theorem pinLineProj_neg {v : M} (hv : Q v = -1) (hnv : Q (-v) = -1) :
    pinLineProj Q hnv = pinLineProj Q hv := by
  ext m
  rw [pinLineProj_apply, pinLineProj_apply, ← QuadraticMap.polarBilin_apply_apply, map_neg,
    LinearMap.neg_apply, QuadraticMap.polarBilin_apply_apply, mul_neg, neg_neg, smul_neg,
    neg_smul]

/-- Negating the norm-`-1` generator `v` leaves the Pin hyperplane projection unchanged. -/
theorem pinHyperplaneProj_neg {v : M} (hv : Q v = -1) (hnv : Q (-v) = -1) :
    pinHyperplaneProj Q hnv = pinHyperplaneProj Q hv := by
  ext m
  rw [pinHyperplaneProj_apply, pinHyperplaneProj_apply, ← QuadraticMap.polarBilin_apply_apply,
    map_neg, LinearMap.neg_apply, QuadraticMap.polarBilin_apply_apply, mul_neg, smul_neg,
    neg_smul, neg_neg]

end PinProjections

/-! ### Section 3: Spin reflection pairs -/

section SpinReflectionPairs

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M)

/-- The Spin group element `ι Q v * ι Q w` built from two vectors of quadratic norm `-1`. -/
def spinReflectionPair {v w : M} (hv : Q v = -1) (hw : Q w = -1) :
    _root_.spinGroup Q :=
  ⟨CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q w,
    CliffordAlgebra.ι_mul_ι_mem_spinGroup_of_norm_mul_norm_eq_one v w (by rw [hv, hw]; ring)⟩

/-- The underlying Clifford algebra element of `spinReflectionPair` is `ι Q v * ι Q w`. -/
@[simp]
theorem coe_spinReflectionPair {v w : M} (hv : Q v = -1) (hw : Q w = -1) :
    (spinReflectionPair Q hv hw : CliffordAlgebra Q) =
      CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q w := by
  rfl

/-- Passing `spinReflectionPair` from `Spin(Q)` into `Pin(Q)` gives the product of the two Pin
reflection generators. -/
@[simp]
theorem spinToPin_spinReflectionPair {v w : M} (hv : Q v = -1) (hw : Q w = -1) :
    CliffordAlgebra.spinToPin Q (spinReflectionPair Q hv hw) =
      pinReflectionGen Q hv * pinReflectionGen Q hw := by
  apply Subtype.ext
  rw [CliffordAlgebra.coe_spinToPin_apply, coe_spinReflectionPair, MulMemClass.coe_mul,
    coe_pinReflectionGen, coe_pinReflectionGen]

/-- The diagonal reflection pair `spinReflectionPair Q hv hv` has underlying Clifford
element `-1`. -/
theorem coe_spinReflectionPair_self {v : M} (hv : Q v = -1) :
    (spinReflectionPair Q hv hv : CliffordAlgebra Q) = -1 := by
  rw [coe_spinReflectionPair, CliffordAlgebra.ι_sq_scalar, hv, map_neg, map_one]

/-- In the Clifford algebra, an orthogonal Spin reflection pair exhibits the spinorial sign:
its square is `-1` even though its image in `O(Q)` squares to `1`. -/
theorem coe_spinReflectionPair_sq_of_polar_eq_zero {v w : M} (hv : Q v = -1) (hw : Q w = -1)
    (hvw : QuadraticMap.polar Q v w = 0) :
    (spinReflectionPair Q hv hw : CliffordAlgebra Q) ^ 2 = -1 := by
  have hanti : CliffordAlgebra.ι Q w * CliffordAlgebra.ι Q v =
      -(CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q w) := by
    have hsum := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) v w
    rw [hvw, map_zero] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  rw [pow_two, coe_spinReflectionPair]
  calc
    CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q w *
        (CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q w)
      = CliffordAlgebra.ι Q v * (CliffordAlgebra.ι Q w * CliffordAlgebra.ι Q v) *
          CliffordAlgebra.ι Q w := by simp only [mul_assoc]
    _ = -(CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q v) *
          (CliffordAlgebra.ι Q w * CliffordAlgebra.ι Q w) := by
        rw [hanti, mul_neg, neg_mul, neg_mul]
        simp only [mul_assoc]
    _ = -1 := by
        rw [CliffordAlgebra.ι_sq_scalar, CliffordAlgebra.ι_sq_scalar, hv, hw]
        simp

variable [Invertible (2 : R)]

/-- The Pin orthogonal action of a Spin reflection pair factors as the product of the two
corresponding Pin reflections in `O(Q)`. -/
theorem pinToOrthogonal_spinReflection_pair_simp {v w : M} (hv : Q v = -1) (hw : Q w = -1) :
    CliffordAlgebra.pinToOrthogonal Q
        (CliffordAlgebra.spinToPin Q (spinReflectionPair Q hv hw)) =
      CliffordAlgebra.pinToOrthogonal Q (pinReflectionGen Q hv) *
        CliffordAlgebra.pinToOrthogonal Q (pinReflectionGen Q hw) := by
  rw [spinToPin_spinReflectionPair, map_mul]

/-- The Spin orthogonal action of `spinReflectionPair Q hv hw` equals the product of the two Pin
reflections in `O(Q)`. -/
@[simp]
theorem spinToOrthogonal_spinReflectionPair {v w : M} (hv : Q v = -1) (hw : Q w = -1) :
    CliffordAlgebra.spinToOrthogonal Q (spinReflectionPair Q hv hw) =
      CliffordAlgebra.pinToOrthogonal Q (pinReflectionGen Q hv) *
        CliffordAlgebra.pinToOrthogonal Q (pinReflectionGen Q hw) := by
  rw [← CliffordAlgebra.pinToOrthogonal_spinToPin, pinToOrthogonal_spinReflection_pair_simp]

/-- The diagonal Spin reflection pair acts trivially in `O(Q)`. -/
theorem spinToOrthogonal_spinReflectionPair_self {v : M} (hv : Q v = -1) :
    CliffordAlgebra.spinToOrthogonal Q (spinReflectionPair Q hv hv) = 1 := by
  rw [spinToOrthogonal_spinReflectionPair, pinToOrthogonal_pinReflectionGen_mul_self]

/-- Pointwise action of a Spin reflection pair as the composition of two Pin reflections. -/
theorem spinToOrthogonal_spinReflectionPair_apply {v w : M} (hv : Q v = -1) (hw : Q w = -1)
    (m : M) :
    ((CliffordAlgebra.spinToOrthogonal Q (spinReflectionPair Q hv hw) :
      TauCeti.QuadraticMap.orthogonalGroup Q) : M ≃ₗ[R] M) m =
      pinReflection Q hv (pinReflection Q hw m) := by
  rw [spinToOrthogonal_spinReflectionPair]
  rfl

/-- Explicit expansion of the action of a Spin reflection pair on a vector `m`. -/
theorem spinToOrthogonal_spinReflectionPair_apply_expanded {v w : M}
    (hv : Q v = -1) (hw : Q w = -1) (m : M) :
    ((CliffordAlgebra.spinToOrthogonal Q (spinReflectionPair Q hv hw) :
      TauCeti.QuadraticMap.orthogonalGroup Q) : M ≃ₗ[R] M) m =
      m + QuadraticMap.polar Q w m • w +
        (QuadraticMap.polar Q v m + QuadraticMap.polar Q w m * QuadraticMap.polar Q v w) • v := by
  rw [spinToOrthogonal_spinReflectionPair_apply, pinReflection_apply, pinReflection_apply,
    QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, smul_eq_mul]

/-- Pin reflections along polar-orthogonal norm-`-1` vectors commute. -/
theorem pinReflection_comm_of_polar_eq_zero {v w : M} (hv : Q v = -1) (hw : Q w = -1)
    (hvw : QuadraticMap.polar Q v w = 0) (m : M) :
    pinReflection Q hv (pinReflection Q hw m) = pinReflection Q hw (pinReflection Q hv m) := by
  have hwv : QuadraticMap.polar Q w v = 0 := by
    rw [QuadraticMap.polar_comm, hvw]
  rw [pinReflection_apply, pinReflection_apply, QuadraticMap.polar_add_right,
    QuadraticMap.polar_smul_right, hvw, smul_zero, add_zero]
  rw [pinReflection_apply, pinReflection_apply, QuadraticMap.polar_add_right,
    QuadraticMap.polar_smul_right, hwv, smul_zero, add_zero]
  abel

/-- Line projections along polar-orthogonal norm-`-1` vectors annihilate each other. -/
theorem pinLineProj_comp_pinLineProj_eq_zero {v w : M} (hv : Q v = -1) (hw : Q w = -1)
    (hvw : QuadraticMap.polar Q v w = 0) :
    pinLineProj Q hv ∘ₗ pinLineProj Q hw = 0 := by
  ext m
  rw [LinearMap.comp_apply, LinearMap.zero_apply, pinLineProj_apply Q hw m, map_smul,
    pinLineProj_of_polar_eq_zero Q hv hvw, smul_zero]

/-- For an orthogonal pair of norm-`-1` vectors, the image of `spinReflectionPair` in `O(Q)` is
an involution. -/
theorem spinToOrthogonal_spinReflectionPair_mul_self_of_polar_eq_zero {v w : M}
    (hv : Q v = -1) (hw : Q w = -1) (hvw : QuadraticMap.polar Q v w = 0) :
    CliffordAlgebra.spinToOrthogonal Q (spinReflectionPair Q hv hw) *
      CliffordAlgebra.spinToOrthogonal Q (spinReflectionPair Q hv hw) = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro m
  rw [Subgroup.coe_mul, Subgroup.coe_one, mul_apply_eq_comp,
    spinToOrthogonal_spinReflectionPair_apply, spinToOrthogonal_spinReflectionPair_apply,
    ← pinReflection_comm_of_polar_eq_zero Q hv hw hvw (pinReflection Q hw m),
    pinReflection_pinReflection, pinReflection_pinReflection]
  rfl

end SpinReflectionPairs

/-! ### Section 4: Integral lattice unit-norm splitting projections and Clifford Pin bridge -/

section UnitNormSplitting

open scoped TensorProduct

variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable (L : TauCeti.IntegralLattice V) (x : L)

private theorem isUnit_integralForm_mul_self (hx : IsUnit (L.integralForm x x)) :
    L.integralForm x x * L.integralForm x x = 1 := by
  rcases Int.isUnit_iff.mp hx with h | h <;> simp [h]

private theorem isUnit_integralForm_cast_mul_self (hx : IsUnit (L.integralForm x x)) :
    (L.integralForm x x : ℚ) * (L.integralForm x x : ℚ) = 1 := by
  exact_mod_cast isUnit_integralForm_mul_self L x hx

private theorem div_integralForm_eq_mul (hx : IsUnit (L.integralForm x x)) (a : ℚ) :
    a / (L.integralForm x x : ℚ) = (L.integralForm x x : ℚ) * a := by
  have hu : (L.integralForm x x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hx.ne_zero
  rw [div_eq_iff hu]
  calc
    a = 1 * a := (one_mul a).symm
    _ = ((L.integralForm x x : ℚ) * (L.integralForm x x : ℚ)) * a := by
        rw [isUnit_integralForm_cast_mul_self L x hx]
    _ = (L.integralForm x x : ℚ) * a * (L.integralForm x x : ℚ) := by ring

/-- The rational projection onto the line `ℚ ∙ (x : V)` induced by `unitNormSplittingIsometry`. -/
noncomputable def unitNormLineProj (hx : IsUnit (L.integralForm x x)) : V →ₗ[ℚ] V :=
  (L.unitNormSplittingIsometry x hx).toLinearEquiv.toLinearMap ∘ₗ
    (LinearMap.inl ℚ _ _ ∘ₗ LinearMap.fst ℚ _ _ ∘ₗ
      (L.unitNormSplittingIsometry x hx).toLinearEquiv.symm.toLinearMap)

/-- Definitional expansion of `unitNormLineProj L x hx`. -/
theorem unitNormLineProj_def (hx : IsUnit (L.integralForm x x)) :
    unitNormLineProj L x hx =
      (L.unitNormSplittingIsometry x hx).toLinearEquiv.toLinearMap ∘ₗ
        (LinearMap.inl ℚ _ _ ∘ₗ LinearMap.fst ℚ _ _ ∘ₗ
          (L.unitNormSplittingIsometry x hx).toLinearEquiv.symm.toLinearMap) := by
  rfl

/-- The rational projection onto the orthogonal complement of `x` induced by
`unitNormSplittingIsometry`. -/
noncomputable def unitNormOrthProj (hx : IsUnit (L.integralForm x x)) : V →ₗ[ℚ] V :=
  (L.unitNormSplittingIsometry x hx).toLinearEquiv.toLinearMap ∘ₗ
    (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.snd ℚ _ _ ∘ₗ
      (L.unitNormSplittingIsometry x hx).toLinearEquiv.symm.toLinearMap)

/-- Definitional expansion of `unitNormOrthProj L x hx`. -/
theorem unitNormOrthProj_def (hx : IsUnit (L.integralForm x x)) :
    unitNormOrthProj L x hx =
      (L.unitNormSplittingIsometry x hx).toLinearEquiv.toLinearMap ∘ₗ
        (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.snd ℚ _ _ ∘ₗ
          (L.unitNormSplittingIsometry x hx).toLinearEquiv.symm.toLinearMap) := by
  rfl

private theorem unitNormSplittingIsometry_apply_fst_zero (hx : IsUnit (L.integralForm x x))
    (q : ℚ) :
    L.unitNormSplittingIsometry x hx (q, 0) = q • (x : V) := by
  have h := L.unitNormSplittingIsometry_apply_tmul x hx q 0 0
  simpa using h

/-- Explicit formula for `unitNormLineProj L x hx` on any ambient vector `y : V`. -/
theorem unitNormLineProj_apply (hx : IsUnit (L.integralForm x x)) (y : V) :
    unitNormLineProj L x hx y = (L.form (x : V) y / (L.integralForm x x : ℚ)) • (x : V) := by
  simp only [unitNormLineProj, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.fst_apply, LinearMap.inl_apply,
    TauCeti.IntegralLattice.Isometry.coe_toLinearEquiv,
    ← TauCeti.IntegralLattice.Isometry.coe_symm]
  rw [unitNormSplittingIsometry_apply_fst_zero, L.unitNormSplittingIsometry_symm_apply_fst]

/-- The line and orthogonal-complement projections sum pointwise to the identity. -/
theorem unitNormLineProj_add_unitNormOrthProj_apply (hx : IsUnit (L.integralForm x x)) (y : V) :
    unitNormLineProj L x hx y + unitNormOrthProj L x hx y = y := by
  simp only [unitNormLineProj, unitNormOrthProj, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    TauCeti.IntegralLattice.Isometry.coe_toLinearEquiv,
    ← TauCeti.IntegralLattice.Isometry.coe_symm]
  rw [← map_add]
  have hprod :
      (((L.unitNormSplittingIsometry x hx).symm y).1,
        (0 : ℚ ⊗[ℤ] L.integralForm.orthogonal (ℤ ∙ x))) +
        ((0 : ℚ), ((L.unitNormSplittingIsometry x hx).symm y).2) =
        (L.unitNormSplittingIsometry x hx).symm y := by
    ext <;> simp
  rw [hprod, TauCeti.IntegralLattice.Isometry.apply_symm_apply]

/-- The line and orthogonal-complement projections sum to `LinearMap.id`. -/
theorem unitNormLineProj_add_unitNormOrthProj (hx : IsUnit (L.integralForm x x)) :
    unitNormLineProj L x hx + unitNormOrthProj L x hx = LinearMap.id := by
  ext y
  exact unitNormLineProj_add_unitNormOrthProj_apply L x hx y

/-- Explicit formula for `unitNormOrthProj L x hx` on any ambient vector `y : V`. -/
theorem unitNormOrthProj_apply (hx : IsUnit (L.integralForm x x)) (y : V) :
    unitNormOrthProj L x hx y = y - (L.form (x : V) y / (L.integralForm x x : ℚ)) • (x : V) := by
  have h := unitNormLineProj_add_unitNormOrthProj_apply L x hx y
  rw [unitNormLineProj_apply] at h
  exact eq_sub_of_add_eq' h

/-- `unitNormLineProj L x hx` fixes the unit-norm vector `x`. -/
@[simp]
theorem unitNormLineProj_self (hx : IsUnit (L.integralForm x x)) :
    unitNormLineProj L x hx (x : V) = (x : V) := by
  rw [unitNormLineProj_apply, ← L.integralForm_cast x x,
    div_self (Int.cast_ne_zero.mpr hx.ne_zero), one_smul]

/-- `unitNormOrthProj L x hx` annihilates the unit-norm vector `x`. -/
@[simp]
theorem unitNormOrthProj_self (hx : IsUnit (L.integralForm x x)) :
    unitNormOrthProj L x hx (x : V) = 0 := by
  rw [unitNormOrthProj_apply, ← L.integralForm_cast x x,
    div_self (Int.cast_ne_zero.mpr hx.ne_zero), one_smul, sub_self]

/-- `unitNormLineProj L x hx` vanishes on vectors orthogonal to `x`. -/
theorem unitNormLineProj_of_form_eq_zero (hx : IsUnit (L.integralForm x x)) {y : V}
    (hy : L.form (x : V) y = 0) :
    unitNormLineProj L x hx y = 0 := by
  rw [unitNormLineProj_apply, hy, zero_div, zero_smul]

/-- `unitNormOrthProj L x hx` fixes vectors orthogonal to `x`. -/
theorem unitNormOrthProj_of_form_eq_zero (hx : IsUnit (L.integralForm x x)) {y : V}
    (hy : L.form (x : V) y = 0) :
    unitNormOrthProj L x hx y = y := by
  rw [unitNormOrthProj_apply, hy, zero_div, zero_smul, sub_zero]

/-- `unitNormLineProj L x hx` is idempotent pointwise. -/
@[simp]
theorem unitNormLineProj_unitNormLineProj (hx : IsUnit (L.integralForm x x)) (y : V) :
    unitNormLineProj L x hx (unitNormLineProj L x hx y) = unitNormLineProj L x hx y := by
  rw [unitNormLineProj_apply L x hx y, map_smul, unitNormLineProj_self]

/-- The line projection induced by a unit-norm splitting is an idempotent linear endomorphism. -/
@[simp]
theorem unitNormSplitting_orthogonalProjection_idemp (hx : IsUnit (L.integralForm x x)) :
    unitNormLineProj L x hx ∘ₗ unitNormLineProj L x hx = unitNormLineProj L x hx := by
  ext y
  exact unitNormLineProj_unitNormLineProj L x hx y

/-- The pairing of `x` with `unitNormOrthProj L x hx y` vanishes. -/
@[simp]
theorem form_self_unitNormOrthProj (hx : IsUnit (L.integralForm x x)) (y : V) :
    L.form (x : V) (unitNormOrthProj L x hx y) = 0 := by
  rw [unitNormOrthProj_apply, map_sub, map_smul, smul_eq_mul, ← L.integralForm_cast x x,
    div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hx.ne_zero), sub_self]

/-- `unitNormOrthProj L x hx` is idempotent pointwise. -/
@[simp]
theorem unitNormOrthProj_unitNormOrthProj (hx : IsUnit (L.integralForm x x)) (y : V) :
    unitNormOrthProj L x hx (unitNormOrthProj L x hx y) = unitNormOrthProj L x hx y :=
  unitNormOrthProj_of_form_eq_zero L x hx (form_self_unitNormOrthProj L x hx y)

/-- `unitNormOrthProj L x hx` is an idempotent linear endomorphism. -/
@[simp]
theorem unitNormOrthProj_idemp (hx : IsUnit (L.integralForm x x)) :
    unitNormOrthProj L x hx ∘ₗ unitNormOrthProj L x hx = unitNormOrthProj L x hx := by
  ext y
  exact unitNormOrthProj_unitNormOrthProj L x hx y

/-- The line and orthogonal-complement projections annihilate each other (`line ∘ orth = 0`). -/
@[simp]
theorem unitNormLineProj_comp_unitNormOrthProj (hx : IsUnit (L.integralForm x x)) :
    unitNormLineProj L x hx ∘ₗ unitNormOrthProj L x hx = 0 := by
  ext y
  exact unitNormLineProj_of_form_eq_zero L x hx (form_self_unitNormOrthProj L x hx y)

/-- The orthogonal-complement and line projections annihilate each other (`orth ∘ line = 0`). -/
@[simp]
theorem unitNormOrthProj_comp_unitNormLineProj (hx : IsUnit (L.integralForm x x)) :
    unitNormOrthProj L x hx ∘ₗ unitNormLineProj L x hx = 0 := by
  ext y
  rw [LinearMap.comp_apply, LinearMap.zero_apply, unitNormLineProj_apply, map_smul,
    unitNormOrthProj_self, smul_zero]

/-- `unitNormLineProj L x hx` preserves the integral carrier `L.carrier`. -/
theorem unitNormLineProj_mem_carrier (hx : IsUnit (L.integralForm x x)) {y : V}
    (hy : y ∈ L.carrier) :
    unitNormLineProj L x hx y ∈ L.carrier := by
  rw [unitNormLineProj_apply, div_integralForm_eq_mul L x hx]
  have hcast : L.form (x : V) y = (L.integralForm x ⟨y, hy⟩ : ℚ) :=
    (L.integralForm_cast x ⟨y, hy⟩).symm
  rw [hcast, ← Int.cast_mul, Int.cast_smul_eq_zsmul ℚ]
  exact L.carrier.smul_mem _ x.2

/-- `unitNormOrthProj L x hx` preserves the integral carrier `L.carrier`. -/
theorem unitNormOrthProj_mem_carrier (hx : IsUnit (L.integralForm x x)) {y : V}
    (hy : y ∈ L.carrier) :
    unitNormOrthProj L x hx y ∈ L.carrier := by
  have h := unitNormLineProj_add_unitNormOrthProj_apply L x hx y
  have heq : unitNormOrthProj L x hx y = y - unitNormLineProj L x hx y :=
    eq_sub_of_add_eq' h
  rw [heq]
  exact L.carrier.sub_mem hy (unitNormLineProj_mem_carrier L x hx hy)

/-- Any image of `unitNormLineProj` is orthogonal to any image of `unitNormOrthProj` under
`L.form`. -/
theorem form_unitNormLineProj_unitNormOrthProj (hx : IsUnit (L.integralForm x x)) (y z : V) :
    L.form (unitNormLineProj L x hx y) (unitNormOrthProj L x hx z) = 0 := by
  rw [unitNormLineProj_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    form_self_unitNormOrthProj, mul_zero]

/-- Pythagorean decomposition of `L.form y y` along the unit-norm splitting projections. -/
theorem form_self_eq_add_unitNormProj (hx : IsUnit (L.integralForm x x)) (y : V) :
    L.form y y =
      L.form (unitNormLineProj L x hx y) (unitNormLineProj L x hx y) +
        L.form (unitNormOrthProj L x hx y) (unitNormOrthProj L x hx y) := by
  set a := unitNormLineProj L x hx y
  set b := unitNormOrthProj L x hx y
  have hy : y = a + b := (unitNormLineProj_add_unitNormOrthProj_apply L x hx y).symm
  have hab : L.form a b = 0 := form_unitNormLineProj_unitNormOrthProj L x hx y y
  have hba : L.form b a = 0 := by
    have hsym : L.form b a = L.form a b :=
      (LinearMap.flip_apply L.form b a).symm.trans
        (DFunLike.congr_fun (DFunLike.congr_fun L.form_flip a) b)
    rw [hsym, hab]
  conv_lhs => rw [hy]
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hab, hba, add_zero, zero_add]

/-- The sign-adjusted rational quadratic form `-(L.integralForm x x : ℚ) • L.form.toQuadraticMap`
assigning quadratic value `-1` to any unit-norm vector `x`. -/
noncomputable def unitNormQuadratic : QuadraticForm ℚ V :=
  (-(L.integralForm x x : ℚ)) • L.form.toQuadraticMap

/-- Definitional expansion of `unitNormQuadratic L x`. -/
theorem unitNormQuadratic_def :
    unitNormQuadratic L x = (-(L.integralForm x x : ℚ)) • L.form.toQuadraticMap := by
  rfl

/-- Evaluation of `unitNormQuadratic L x` on a vector `y : V`. -/
theorem unitNormQuadratic_apply (y : V) :
    unitNormQuadratic L x y = -(L.integralForm x x : ℚ) * L.form y y := by
  rfl

/-- For a unit-norm lattice vector `x`, `unitNormQuadratic L x (x : V) = -1`. -/
theorem unitNormQuadratic_self (hx : IsUnit (L.integralForm x x)) :
    unitNormQuadratic L x (x : V) = -1 := by
  rw [unitNormQuadratic_apply, ← L.integralForm_cast x x, neg_mul,
    isUnit_integralForm_cast_mul_self L x hx]

/-- The polar bilinear form of `unitNormQuadratic L x` is `-2 * L.integralForm x x` times
`L.form`. -/
theorem polar_unitNormQuadratic (y z : V) :
    QuadraticMap.polar (unitNormQuadratic L x) y z =
      -(2 * (L.integralForm x x : ℚ)) * L.form y z := by
  have hsym : L.form z y = L.form y z :=
    (LinearMap.flip_apply L.form z y).symm.trans
      (DFunLike.congr_fun (DFunLike.congr_fun L.form_flip y) z)
  simp only [QuadraticMap.polar, unitNormQuadratic_apply, map_add, LinearMap.add_apply, hsym]
  ring

/-- Exact bridge: the Clifford Pin line projection of `unitNormQuadratic L x` along `x` equals
`unitNormLineProj L x hx`. -/
theorem pinLineProj_unitNormQuadratic_eq (hx : IsUnit (L.integralForm x x)) :
    pinLineProj (unitNormQuadratic L x) (unitNormQuadratic_self L x hx) =
      unitNormLineProj L x hx := by
  ext y
  rw [pinLineProj_apply, unitNormLineProj_apply, polar_unitNormQuadratic,
    div_integralForm_eq_mul L x hx]
  congr 1
  have h2 : ⅟(2 : ℚ) * 2 = 1 := invOf_mul_self (2 : ℚ)
  calc
    -(⅟(2 : ℚ) * (-(2 * (L.integralForm x x : ℚ)) * L.form (x : V) y))
      = (⅟(2 : ℚ) * 2) * ((L.integralForm x x : ℚ) * L.form (x : V) y) := by ring
    _ = (L.integralForm x x : ℚ) * L.form (x : V) y := by rw [h2, one_mul]

/-- Exact bridge: the Clifford Pin hyperplane projection of `unitNormQuadratic L x` along `x`
equals `unitNormOrthProj L x hx`. -/
theorem pinHyperplaneProj_unitNormQuadratic_eq (hx : IsUnit (L.integralForm x x)) :
    pinHyperplaneProj (unitNormQuadratic L x) (unitNormQuadratic_self L x hx) =
      unitNormOrthProj L x hx := by
  ext y
  have hpin := pinLineProj_add_pinHyperplaneProj_apply
    (unitNormQuadratic L x) (unitNormQuadratic_self L x hx) y
  have hlat := unitNormLineProj_add_unitNormOrthProj_apply L x hx y
  rw [pinLineProj_unitNormQuadratic_eq L x hx] at hpin
  exact add_left_cancel (hpin.trans hlat.symm)

/-- Pointwise formula expressing the Clifford Pin reflection along `x` in terms of
`unitNormLineProj L x hx`. -/
theorem pinReflection_unitNormQuadratic_apply (hx : IsUnit (L.integralForm x x)) (y : V) :
    pinReflection (unitNormQuadratic L x) (unitNormQuadratic_self L x hx) y =
      y - (2 : ℚ) • unitNormLineProj L x hx y := by
  have hsub := congrArg (fun f : V →ₗ[ℚ] V ↦ f y)
    (pinHyperplaneProj_sub_pinLineProj (unitNormQuadratic L x) (unitNormQuadratic_self L x hx))
  rw [pinHyperplaneProj_unitNormQuadratic_eq L x hx,
    pinLineProj_unitNormQuadratic_eq L x hx] at hsub
  simp only [LinearMap.sub_apply, LinearEquiv.coe_coe] at hsub
  rw [← hsub, unitNormOrthProj_apply, ← unitNormLineProj_apply L x hx y, two_smul,
    sub_add_eq_sub_sub]

/-- The Clifford Pin reflection along a unit-norm vector preserves `L.form`. -/
theorem form_pinReflection_unitNormQuadratic (hx : IsUnit (L.integralForm x x)) (y z : V) :
    L.form (pinReflection (unitNormQuadratic L x) (unitNormQuadratic_self L x hx) y)
      (pinReflection (unitNormQuadratic L x) (unitNormQuadratic_self L x hx) z) =
      L.form y z := by
  have hp := polar_pinReflection_left (unitNormQuadratic L x) (unitNormQuadratic_self L x hx) y z
  rw [polar_unitNormQuadratic, polar_unitNormQuadratic] at hp
  have hc : -(2 * (L.integralForm x x : ℚ)) ≠ 0 := by
    have hu : (L.integralForm x x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hx.ne_zero
    exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero hu)
  exact mul_left_cancel₀ hc hp

/-- The Clifford Pin reflection along a unit-norm vector preserves `L.carrier`. -/
theorem pinReflection_unitNormQuadratic_mem_carrier (hx : IsUnit (L.integralForm x x))
    {y : V} (hy : y ∈ L.carrier) :
    pinReflection (unitNormQuadratic L x) (unitNormQuadratic_self L x hx) y ∈ L.carrier := by
  rw [pinReflection_unitNormQuadratic_apply L x hx]
  have h2 : (2 : ℚ) • unitNormLineProj L x hx y = (2 : ℤ) • unitNormLineProj L x hx y := by
    rw [← Int.cast_smul_eq_zsmul ℚ]
    norm_num
  rw [h2]
  exact L.carrier.sub_mem hy (L.carrier.smul_mem (2 : ℤ) (unitNormLineProj_mem_carrier L x hx hy))

/-- The Clifford Pin reflection along a unit-norm vector `x` lifts to an involutive
automorphism of the integral lattice `L`. -/
noncomputable def unitNormPinReflectionIsometry (hx : IsUnit (L.integralForm x x)) :
    TauCeti.IntegralLattice.Isometry L L where
  toLinearEquiv := pinReflection (unitNormQuadratic L x) (unitNormQuadratic_self L x hx)
  map_app' y z := form_pinReflection_unitNormQuadratic L x hx y z
  map_carrier := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact pinReflection_unitNormQuadratic_mem_carrier L x hx hy
    · intro y hy
      refine ⟨pinReflection (unitNormQuadratic L x) (unitNormQuadratic_self L x hx) y,
        pinReflection_unitNormQuadratic_mem_carrier L x hx hy, ?_⟩
      exact pinReflection_pinReflection (unitNormQuadratic L x) (unitNormQuadratic_self L x hx) y

/-- The lifted lattice isometry agrees pointwise with the Clifford Pin reflection. -/
@[simp]
theorem unitNormPinReflectionIsometry_apply (hx : IsUnit (L.integralForm x x)) (y : V) :
    unitNormPinReflectionIsometry L x hx y =
      pinReflection (unitNormQuadratic L x) (unitNormQuadratic_self L x hx) y := by
  rw [← TauCeti.IntegralLattice.Isometry.coe_toLinearEquiv]
  rfl

/-- The lifted Pin reflection isometry is self-inverse. -/
@[simp]
theorem unitNormPinReflectionIsometry_symm (hx : IsUnit (L.integralForm x x)) :
    (unitNormPinReflectionIsometry L x hx).symm = unitNormPinReflectionIsometry L x hx := by
  apply TauCeti.IntegralLattice.Isometry.ext
  intro y
  apply EquivLike.injective (unitNormPinReflectionIsometry L x hx)
  rw [TauCeti.IntegralLattice.Isometry.apply_symm_apply, unitNormPinReflectionIsometry_apply,
    unitNormPinReflectionIsometry_apply, pinReflection_pinReflection]

/-- Composing the lifted Pin reflection isometry with itself yields `Isometry.refl L`. -/
@[simp]
theorem unitNormPinReflectionIsometry_trans_self (hx : IsUnit (L.integralForm x x)) :
    (unitNormPinReflectionIsometry L x hx).trans (unitNormPinReflectionIsometry L x hx) =
      TauCeti.IntegralLattice.Isometry.refl L := by
  apply TauCeti.IntegralLattice.Isometry.ext
  intro y
  rw [TauCeti.IntegralLattice.Isometry.trans_apply, TauCeti.IntegralLattice.Isometry.refl_apply,
    unitNormPinReflectionIsometry_apply, unitNormPinReflectionIsometry_apply,
    pinReflection_pinReflection]

/-- Under `unitNormSplittingIsometry`, the lifted Pin reflection acts by `(q, t) ↦ (-q, t)`. -/
theorem unitNormPinReflectionIsometry_splitting_apply (hx : IsUnit (L.integralForm x x))
    (q : ℚ) (t : ℚ ⊗[ℤ] L.integralForm.orthogonal (ℤ ∙ x)) :
    unitNormPinReflectionIsometry L x hx (L.unitNormSplittingIsometry x hx (q, t)) =
      L.unitNormSplittingIsometry x hx (-q, t) := by
  have h1 : unitNormLineProj L x hx (L.unitNormSplittingIsometry x hx (q, t)) =
      L.unitNormSplittingIsometry x hx (q, 0) := by
    simp only [unitNormLineProj, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.fst_apply, LinearMap.inl_apply,
      TauCeti.IntegralLattice.Isometry.coe_toLinearEquiv,
      ← TauCeti.IntegralLattice.Isometry.coe_symm,
      TauCeti.IntegralLattice.Isometry.symm_apply_apply]
  rw [unitNormPinReflectionIsometry_apply, pinReflection_unitNormQuadratic_apply L x hx, h1]
  have h2 : (2 : ℚ) • L.unitNormSplittingIsometry x hx (q, 0) =
      L.unitNormSplittingIsometry x hx ((2 : ℚ) • (q, 0)) := (map_smul _ _ _).symm
  rw [h2, ← map_sub]
  congr 1
  ext
  · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    ring
  · simp

/-- Determinant factorization for a unit-norm splitting of an integral lattice. -/
theorem unitNormSplitting_determinant_factor_simp (hx : IsUnit (L.integralForm x x)) :
    L.determinant =
      L.integralForm x x *
        (TauCeti.IntegralLattice.ofIntegralForm
          (L.integralForm.restrict (L.integralForm.orthogonal (ℤ ∙ x)))
          (L.isSymm_integralForm.restrict (L.integralForm.orthogonal (ℤ ∙ x)))).determinant :=
  L.determinant_eq_integralForm_mul_determinant_orthogonal x hx.ne_zero (fun _ ↦ hx.dvd)

/-- Splitting off a unit-norm vector preserves the discriminant of an integral lattice. -/
theorem unitNormSplitting_discriminant_eq (hx : IsUnit (L.integralForm x x)) :
    L.discriminant =
      (TauCeti.IntegralLattice.ofIntegralForm
        (L.integralForm.restrict (L.integralForm.orthogonal (ℤ ∙ x)))
        (L.isSymm_integralForm.restrict (L.integralForm.orthogonal (ℤ ∙ x)))).discriminant := by
  have h1 : (L.integralForm x x).natAbs = 1 := by
    rcases Int.isUnit_iff.mp hx with h | h <;> simp [h]
  rw [TauCeti.IntegralLattice.discriminant_def, TauCeti.IntegralLattice.discriminant_def,
    unitNormSplitting_determinant_factor_simp L x hx, Int.natAbs_mul, h1, one_mul]

/-- The determinant of the cyclic sublattice `ℤ ∙ x` equals `L.integralForm x x`. -/
theorem unitNormSplitting_spanSingleton_determinant (hx : IsUnit (L.integralForm x x)) :
    (TauCeti.IntegralLattice.ofIntegralForm
      (L.integralForm.restrict (ℤ ∙ x))
      (L.isSymm_integralForm.restrict (ℤ ∙ x))).determinant = L.integralForm x x := by
  have hne : x ≠ 0 := by
    intro h
    simp [h] at hx
  rw [← (L.spanSingletonIsometry x hne).determinant_eq,
    TauCeti.IntegralLattice.determinant_ofGramMatrix, Matrix.det_unique, Matrix.of_apply]

/-- Splitting off a unit-norm vector reduces the lattice rank by one. -/
theorem unitNormSplitting_finrank_eq (hx : IsUnit (L.integralForm x x)) :
    Module.finrank ℤ L =
      1 + Module.finrank ℤ
        (TauCeti.IntegralLattice.ofIntegralForm
          (L.integralForm.restrict (L.integralForm.orthogonal (ℤ ∙ x)))
          (L.isSymm_integralForm.restrict (L.integralForm.orthogonal (ℤ ∙ x)))) := by
  rw [← (L.unitNormSplittingIsometry x hx).finrank_carrier_eq,
    TauCeti.IntegralLattice.finrank_orthogonalSum, TauCeti.IntegralLattice.finrank_carrier,
    Module.finrank_self]

/-- An integral lattice with a unit-norm vector is nondegenerate if and only if the orthogonal
complement of that vector is nondegenerate. -/
theorem unitNormSplitting_nondegenerate_iff (hx : IsUnit (L.integralForm x x)) :
    L.form.Nondegenerate ↔
      (TauCeti.IntegralLattice.ofIntegralForm
        (L.integralForm.restrict (L.integralForm.orthogonal (ℤ ∙ x)))
        (L.isSymm_integralForm.restrict
          (L.integralForm.orthogonal (ℤ ∙ x)))).form.Nondegenerate := by
  rw [← TauCeti.IntegralLattice.determinant_ne_zero_iff,
    ← TauCeti.IntegralLattice.determinant_ne_zero_iff,
    unitNormSplitting_determinant_factor_simp L x hx,
    mul_ne_zero_iff, and_iff_right hx.ne_zero]

private theorem ker_polarBilin_unitNormQuadratic (hx : IsUnit (L.integralForm x x)) :
    LinearMap.ker (QuadraticMap.polarBilin (unitNormQuadratic L x) (x : V)) =
      LinearMap.ker (L.form (x : V)) := by
  ext y
  simp only [LinearMap.mem_ker, QuadraticMap.polarBilin_apply_apply, polar_unitNormQuadratic]
  have hc : -(2 * (L.integralForm x x : ℚ)) ≠ 0 := by
    have hu : (L.integralForm x x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hx.ne_zero
    exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero hu)
  exact mul_eq_zero_iff_left hc

/-- The range of `unitNormLineProj L x hx` is the rational line `ℚ ∙ (x : V)`. -/
theorem range_unitNormLineProj (hx : IsUnit (L.integralForm x x)) :
    LinearMap.range (unitNormLineProj L x hx) = ℚ ∙ (x : V) := by
  rw [← pinLineProj_unitNormQuadratic_eq L x hx,
    range_pinLineProj (unitNormQuadratic L x) (unitNormQuadratic_self L x hx)]

/-- The kernel of `unitNormLineProj L x hx` is the orthogonal hyperplane `ker (L.form (x : V))`. -/
theorem ker_unitNormLineProj (hx : IsUnit (L.integralForm x x)) :
    LinearMap.ker (unitNormLineProj L x hx) = LinearMap.ker (L.form (x : V)) := by
  rw [← pinLineProj_unitNormQuadratic_eq L x hx,
    ker_pinLineProj (unitNormQuadratic L x) (unitNormQuadratic_self L x hx),
    ker_polarBilin_unitNormQuadratic L x hx]

/-- The range of `unitNormOrthProj L x hx` is the orthogonal hyperplane
`ker (L.form (x : V))`. -/
theorem range_unitNormOrthProj (hx : IsUnit (L.integralForm x x)) :
    LinearMap.range (unitNormOrthProj L x hx) = LinearMap.ker (L.form (x : V)) := by
  rw [← pinHyperplaneProj_unitNormQuadratic_eq L x hx,
    range_pinHyperplaneProj (unitNormQuadratic L x) (unitNormQuadratic_self L x hx),
    ker_polarBilin_unitNormQuadratic L x hx]

/-- The kernel of `unitNormOrthProj L x hx` is the rational line `ℚ ∙ (x : V)`. -/
theorem ker_unitNormOrthProj (hx : IsUnit (L.integralForm x x)) :
    LinearMap.ker (unitNormOrthProj L x hx) = ℚ ∙ (x : V) := by
  rw [← pinHyperplaneProj_unitNormQuadratic_eq L x hx,
    ker_pinHyperplaneProj (unitNormQuadratic L x) (unitNormQuadratic_self L x hx)]

/-- The rational line `ℚ ∙ (x : V)` and `ker (L.form (x : V))` are complementary subspaces. -/
theorem isCompl_unitNormLine_ker_form (hx : IsUnit (L.integralForm x x)) :
    IsCompl (ℚ ∙ (x : V)) (LinearMap.ker (L.form (x : V))) := by
  rw [← range_unitNormLineProj L x hx, ← ker_unitNormLineProj L x hx]
  exact LinearMap.IsIdempotentElem.isCompl
    (unitNormSplitting_orthogonalProjection_idemp L x hx)

/-- Any lattice vector `y` with the same unit norm as `x` has value `-1` under
`unitNormQuadratic L x`. -/
theorem unitNormQuadratic_eq_neg_one_of_integralForm_eq (hx : IsUnit (L.integralForm x x))
    {y : L} (hy : L.integralForm y y = L.integralForm x x) :
    unitNormQuadratic L x (y : V) = -1 := by
  rw [unitNormQuadratic_apply, ← L.integralForm_cast y y, hy, neg_mul,
    isUnit_integralForm_cast_mul_self L x hx]

/-- Orthogonal lattice vectors are polar-orthogonal under `unitNormQuadratic L x`. -/
theorem polar_unitNormQuadratic_eq_zero_of_integralForm_eq_zero {y : L}
    (hxy : L.integralForm x y = 0) :
    QuadraticMap.polar (unitNormQuadratic L x) (x : V) (y : V) = 0 := by
  rw [polar_unitNormQuadratic, ← L.integralForm_cast x y, hxy, Int.cast_zero, mul_zero]

/-- In the Clifford algebra of `unitNormQuadratic L x`, an orthogonal pair of same-sign unit-norm
vectors produces a Spin reflection pair squaring to `-1`. -/
theorem spinReflectionPair_unitNormQuadratic_sq (hx : IsUnit (L.integralForm x x))
    {y : L} (hy : L.integralForm y y = L.integralForm x x) (hxy : L.integralForm x y = 0) :
    (spinReflectionPair (unitNormQuadratic L x) (unitNormQuadratic_self L x hx)
      (unitNormQuadratic_eq_neg_one_of_integralForm_eq L x hx hy) :
      CliffordAlgebra (unitNormQuadratic L x)) ^ 2 = -1 :=
  coe_spinReflectionPair_sq_of_polar_eq_zero _ _ _
    (polar_unitNormQuadratic_eq_zero_of_integralForm_eq_zero L x hxy)

/-- Lifted Pin reflection isometries along orthogonal unit-norm lattice vectors commute
pointwise. -/
theorem unitNormPinReflectionIsometry_comm_of_integralForm_eq_zero
    (hx : IsUnit (L.integralForm x x)) {y : L} (hy : IsUnit (L.integralForm y y))
    (hxy : L.integralForm x y = 0) (z : V) :
    unitNormPinReflectionIsometry L x hx (unitNormPinReflectionIsometry L y hy z) =
      unitNormPinReflectionIsometry L y hy (unitNormPinReflectionIsometry L x hx z) := by
  have hfx : L.form (x : V) (y : V) = 0 := by
    rw [← L.integralForm_cast x y, hxy, Int.cast_zero]
  have hfy : L.form (y : V) (x : V) = 0 :=
    (L.isSymm.eq (y : V) (x : V)).trans hfx
  have hxy_proj : unitNormLineProj L x hx (unitNormLineProj L y hy z) = 0 := by
    rw [unitNormLineProj_apply L y hy z, map_smul, unitNormLineProj_apply L x hx (y : V),
      hfx, zero_div, zero_smul, smul_zero]
  have hyx_proj : unitNormLineProj L y hy (unitNormLineProj L x hx z) = 0 := by
    rw [unitNormLineProj_apply L x hx z, map_smul, unitNormLineProj_apply L y hy (x : V),
      hfy, zero_div, zero_smul, smul_zero]
  rw [unitNormPinReflectionIsometry_apply, unitNormPinReflectionIsometry_apply,
    unitNormPinReflectionIsometry_apply, unitNormPinReflectionIsometry_apply,
    pinReflection_unitNormQuadratic_apply L x hx, pinReflection_unitNormQuadratic_apply L y hy,
    pinReflection_unitNormQuadratic_apply L x hx, pinReflection_unitNormQuadratic_apply L y hy,
    map_sub, map_smul, hxy_proj, smul_zero, sub_zero,
    map_sub, map_smul, hyx_proj, smul_zero, sub_zero]
  abel

/-- Lifted Pin reflection isometries along orthogonal unit-norm lattice vectors commute in the
lattice automorphism group. -/
theorem unitNormPinReflectionIsometry_trans_comm_of_integralForm_eq_zero
    (hx : IsUnit (L.integralForm x x)) {y : L} (hy : IsUnit (L.integralForm y y))
    (hxy : L.integralForm x y = 0) :
    (unitNormPinReflectionIsometry L x hx).trans (unitNormPinReflectionIsometry L y hy) =
      (unitNormPinReflectionIsometry L y hy).trans (unitNormPinReflectionIsometry L x hx) := by
  apply TauCeti.IntegralLattice.Isometry.ext
  intro z
  rw [TauCeti.IntegralLattice.Isometry.trans_apply, TauCeti.IntegralLattice.Isometry.trans_apply]
  exact (unitNormPinReflectionIsometry_comm_of_integralForm_eq_zero L x hx hy hxy z).symm

end UnitNormSplitting

/-! ### Section 5: Concrete rank-two non-degenerate witness -/

section ConcreteWitness

/-- The standard `2 × 2` identity Gram matrix over `ℤ`. -/
private def unitNormWitnessGram : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(1 : ℤ), 0; 0, 1]

private theorem unitNormWitnessGram_isSymm : unitNormWitnessGram.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The standard rank-2 unimodular Euclidean integral lattice on `Fin 2 → ℚ`. -/
private noncomputable def unitNormWitnessLattice : TauCeti.IntegralLattice (Fin 2 → ℚ) :=
  TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 2))
    unitNormWitnessGram unitNormWitnessGram_isSymm

/-- The first standard basis vector of `unitNormWitnessLattice`. -/
private noncomputable def unitNormWitnessVec₀ : unitNormWitnessLattice :=
  TauCeti.IntegralLattice.ofGramMatrix.basis (Pi.basisFun ℚ (Fin 2))
    unitNormWitnessGram unitNormWitnessGram_isSymm 0

/-- The second standard basis vector of `unitNormWitnessLattice`. -/
private noncomputable def unitNormWitnessVec₁ : unitNormWitnessLattice :=
  TauCeti.IntegralLattice.ofGramMatrix.basis (Pi.basisFun ℚ (Fin 2))
    unitNormWitnessGram unitNormWitnessGram_isSymm 1

/-- The first standard basis vector has integral norm `1`, hence unit norm. -/
private theorem isUnit_unitNormWitnessVec₀ :
    IsUnit (unitNormWitnessLattice.integralForm unitNormWitnessVec₀ unitNormWitnessVec₀) := by
  have h : unitNormWitnessLattice.integralForm unitNormWitnessVec₀ unitNormWitnessVec₀ = 1 :=
    TauCeti.IntegralLattice.integralForm_ofGramMatrix_apply (Pi.basisFun ℚ (Fin 2))
      unitNormWitnessGram unitNormWitnessGram_isSymm 0 0
  rw [h]
  exact isUnit_one

/-- Under `unitNormQuadratic` for `unitNormWitnessVec₀`, the second basis vector also has
quadratic value `-1`. -/
private theorem unitNormQuadratic_witnessVec₁ :
    unitNormQuadratic unitNormWitnessLattice unitNormWitnessVec₀
      (unitNormWitnessVec₁ : Fin 2 → ℚ) = -1 := by
  have h0 : unitNormWitnessLattice.integralForm unitNormWitnessVec₀ unitNormWitnessVec₀ = 1 :=
    TauCeti.IntegralLattice.integralForm_ofGramMatrix_apply (Pi.basisFun ℚ (Fin 2))
      unitNormWitnessGram unitNormWitnessGram_isSymm 0 0
  have h1 : unitNormWitnessLattice.integralForm unitNormWitnessVec₁ unitNormWitnessVec₁ = 1 :=
    TauCeti.IntegralLattice.integralForm_ofGramMatrix_apply (Pi.basisFun ℚ (Fin 2))
      unitNormWitnessGram unitNormWitnessGram_isSymm 1 1
  rw [unitNormQuadratic_apply, ← unitNormWitnessLattice.integralForm_cast
    unitNormWitnessVec₁ unitNormWitnessVec₁, h0, h1]
  norm_num

/-- The two standard basis vectors are polar-orthogonal under `unitNormQuadratic`. -/
private theorem polar_unitNormQuadratic_witness_zero :
    QuadraticMap.polar (unitNormQuadratic unitNormWitnessLattice unitNormWitnessVec₀)
      (unitNormWitnessVec₀ : Fin 2 → ℚ) (unitNormWitnessVec₁ : Fin 2 → ℚ) = 0 := by
  have h01 : unitNormWitnessLattice.integralForm unitNormWitnessVec₀ unitNormWitnessVec₁ = 0 :=
    TauCeti.IntegralLattice.integralForm_ofGramMatrix_apply (Pi.basisFun ℚ (Fin 2))
      unitNormWitnessGram unitNormWitnessGram_isSymm 0 1
  rw [polar_unitNormQuadratic, ← unitNormWitnessLattice.integralForm_cast
    unitNormWitnessVec₀ unitNormWitnessVec₁, h01]
  norm_num

/-- Concrete non-degenerate witness exercising the unit-norm projection idempotence, determinant
factorization, Pin reflection splitting, and orthogonal Spin reflection pair on the rank-2
unimodular lattice `unitNormWitnessLattice`. -/
private theorem unitNormWitness_nondegenerate_suite :
    unitNormWitnessLattice.determinant = 1 ∧
      (TauCeti.IntegralLattice.ofIntegralForm
        (unitNormWitnessLattice.integralForm.restrict
          (unitNormWitnessLattice.integralForm.orthogonal (ℤ ∙ unitNormWitnessVec₀)))
        (unitNormWitnessLattice.isSymm_integralForm.restrict
          (unitNormWitnessLattice.integralForm.orthogonal (ℤ ∙ unitNormWitnessVec₀)))).determinant =
        1 ∧
      unitNormLineProj unitNormWitnessLattice unitNormWitnessVec₀ isUnit_unitNormWitnessVec₀
        ((unitNormWitnessVec₀ : Fin 2 → ℚ) + (unitNormWitnessVec₁ : Fin 2 → ℚ)) =
        (unitNormWitnessVec₀ : Fin 2 → ℚ) ∧
      unitNormOrthProj unitNormWitnessLattice unitNormWitnessVec₀ isUnit_unitNormWitnessVec₀
        ((unitNormWitnessVec₀ : Fin 2 → ℚ) + (unitNormWitnessVec₁ : Fin 2 → ℚ)) =
        (unitNormWitnessVec₁ : Fin 2 → ℚ) ∧
      (spinReflectionPair (unitNormQuadratic unitNormWitnessLattice unitNormWitnessVec₀)
        (unitNormQuadratic_self unitNormWitnessLattice unitNormWitnessVec₀
          isUnit_unitNormWitnessVec₀)
        unitNormQuadratic_witnessVec₁ :
        CliffordAlgebra
          (unitNormQuadratic unitNormWitnessLattice unitNormWitnessVec₀)) ^ 2 = -1 := by
  have hdet : unitNormWitnessLattice.determinant = 1 := by
    rw [unitNormWitnessLattice, TauCeti.IntegralLattice.determinant_ofGramMatrix,
      Matrix.det_fin_two]
    rfl
  have h00 : unitNormWitnessLattice.integralForm unitNormWitnessVec₀ unitNormWitnessVec₀ = 1 :=
    TauCeti.IntegralLattice.integralForm_ofGramMatrix_apply (Pi.basisFun ℚ (Fin 2))
      unitNormWitnessGram unitNormWitnessGram_isSymm 0 0
  have h01' : unitNormWitnessLattice.integralForm unitNormWitnessVec₀ unitNormWitnessVec₁ = 0 :=
    TauCeti.IntegralLattice.integralForm_ofGramMatrix_apply (Pi.basisFun ℚ (Fin 2))
      unitNormWitnessGram unitNormWitnessGram_isSymm 0 1
  have h01 : unitNormWitnessLattice.form (unitNormWitnessVec₀ : Fin 2 → ℚ)
      (unitNormWitnessVec₁ : Fin 2 → ℚ) = 0 := by
    rw [← unitNormWitnessLattice.integralForm_cast unitNormWitnessVec₀ unitNormWitnessVec₁, h01']
    rfl
  have horthDet :
      (TauCeti.IntegralLattice.ofIntegralForm
        (unitNormWitnessLattice.integralForm.restrict
          (unitNormWitnessLattice.integralForm.orthogonal (ℤ ∙ unitNormWitnessVec₀)))
        (unitNormWitnessLattice.isSymm_integralForm.restrict
          (unitNormWitnessLattice.integralForm.orthogonal (ℤ ∙ unitNormWitnessVec₀)))).determinant =
        1 := by
    have hfac := unitNormSplitting_determinant_factor_simp unitNormWitnessLattice
      unitNormWitnessVec₀ isUnit_unitNormWitnessVec₀
    rw [hdet, h00, one_mul] at hfac
    exact hfac.symm
  refine ⟨hdet, horthDet, ?_, ?_, ?_⟩
  · rw [map_add, unitNormLineProj_self, unitNormLineProj_of_form_eq_zero _ _ _ h01, add_zero]
  · rw [map_add, unitNormOrthProj_self, unitNormOrthProj_of_form_eq_zero _ _ _ h01, zero_add]
  · exact coe_spinReflectionPair_sq_of_polar_eq_zero
      (unitNormQuadratic unitNormWitnessLattice unitNormWitnessVec₀)
      (unitNormQuadratic_self unitNormWitnessLattice unitNormWitnessVec₀
        isUnit_unitNormWitnessVec₀)
      unitNormQuadratic_witnessVec₁
      polar_unitNormQuadratic_witness_zero

end ConcreteWitness

end PaperLib.LinearAlgebra.PinLatticeDiscrInterop
