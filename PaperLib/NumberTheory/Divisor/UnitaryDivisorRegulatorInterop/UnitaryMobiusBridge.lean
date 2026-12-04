/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ArithmeticFunction.UnitaryDivisors

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import TauCeti.Algebra.CharP.Two
import TauCeti.Algebra.Group.Subgroup.ZPowers

/-!
# Unitary Divisor Poset, Unitary Möbius Convolution Algebra, and `2^{ω(n)}` 2-Torsion Bridges

Building on `PaperLib.NumberTheory.ArithmeticFunction.UnitaryDivisors`, this module
develops the algebraic, inversion, order-theoretic, and elementary abelian 2-group structures
associated with unitary divisors ($d \parallel n$, meaning $d \mid n$ and $\gcd(d, n / d) = 1$)
under standard Lean axioms:

1. **Commutative multiplicative unitary-convolution algebra, twist distributivity & exact
   inverses**:
   * `unitaryMultiplicativeSubmonoid`: the submonoid of multiplicative arithmetic functions inside
     `ArithmeticFunction.UnitaryAlgebra R` (`[CommSemiring R]`).
   * `unitaryConvolution_commAssoc_monoid`: commutative associative unital monoid structure of
     unitary convolution `⊛` on `ArithmeticFunction R` and on `unitaryMultiplicativeSubmonoid R`
     (with explicit non-instance `unitaryConvolutionMonoid`).
   * `unitaryPointwiseMul` and `unitaryPointwiseMul_unitaryMul_of_isMultiplicative`: pointwise
     product and **multiplicative twist distributivity**
     $h \odot (f \circledast g) = (h \odot f) \circledast (h \odot g)$ for any multiplicative $h$,
     inducing the ring homomorphism `unitaryPointwiseMulRingHom` on `UnitaryAlgebra R`.
   * `unitaryInv`: $n \mapsto \mu^*(n) f(n)$ (`[CommRing R]`), with exact inverse laws
     $f \circledast f^{*-1} = 1$, $f^{*-1} \circledast f = 1$, involution $(f^{*-1})^{*-1} = f$,
     and group structure `unitaryMultiplicativeCommGroup`.
   * `unitaryAlgebra_isUnit_iff_isUnit_apply_one`: general unit criterion in `UnitaryAlgebra R`
     ($f$ is a unit iff $f(1)$ is a unit in $R$), proved constructively by `unitaryRecInvFun`.

2. **Unitary Möbius inversion, multiplicativity inheritance & unitary totient / divisor
   identities**:
   * `unitaryMobius_inversion_iff` and `unitaryMobius_inversion_symm_iff`: pointwise unitary
     Möbius inversion over `[CommRing R]`.
   * `unitaryMul_zeta_isMultiplicative_iff`: multiplicativity inheritance under $\cdot \circledast
     \zeta$.
   * Convolution and prime-power identities for $\varphi^*$, $\tau^*$, $\sigma_k^*$, and $\lambda$
     (`ArithmeticFunction.liouville`), Euler-product formulas, comparisons $\varphi \le \varphi^*$
     and $\sigma_k^* \le \sigma_k$, and exact prime-power splitting laws.

3. **Boolean-lattice order isomorphism & `2^{ω(n)}` elementary abelian 2-group structure**:
   * `unitaryDivisors_card_eq_two_pow_primeFactors`: $\#\mathcal{D}^*(n) = 2^{\omega(n)}$,
     $\#\mathcal{A}^*(n) = 2^{\omega(n)}$, and binomial sum `unitaryDivisors_sum_choose_card`.
   * Divisibility ↔ subset inclusion (`unitaryDivisors_dvd_iff_primeFactors_subset`), relation and
     order isomorphisms (`unitaryDivisorsDvdRelIso`, `UnitaryDivisorPoset`,
     `unitaryDivisorsOrderIso`), complement duality, and $\gcd$/$\mathrm{lcm}$ correspondence.
   * `unitarySymmDiff`: symmetric-difference product $ab / \gcd(a, b)^2$, prime-factor
     correspondence with `symmDiff`, exponent-$2$ / Klein-four structure, and explicit isomorphism
     with $(\mathcal{P}(n) \to \mathbb{Z}/2\mathbb{Z})$ (`unitaryDivisorsEquivZModTwo`,
     `unitaryExactDivisorMulEquivZModTwo`, `unitaryZModTwo_card`).

4. **Concrete non-vacuity witnesses**:
   Explicit evaluations, symmetric differences, and Klein-four witnesses at $n = 12, 30, 36$.
-/

public section

open Finset PaperLib
open scoped ArithmeticFunction.Unitary ArithmeticFunction.zeta ArithmeticFunction.Moebius
  ArithmeticFunction.sigma ArithmeticFunction.omega symmDiff

namespace PaperLib.NumberTheory.DirichletLogLatticeRepInterop

/-! ## Section 1: Multiplicative submonoid, twist distributivity & exact inverses -/

section UnitaryAlgebraStructure

/-- Submonoid of multiplicative arithmetic functions in `ArithmeticFunction.UnitaryAlgebra R`. -/
def unitaryMultiplicativeSubmonoid (R : Type*) [CommSemiring R] :
    Submonoid (ArithmeticFunction.UnitaryAlgebra R) where
  carrier := {f | f.toArithmeticFunction.IsMultiplicative}
  one_mem' := ArithmeticFunction.isMultiplicative_one
  mul_mem' hf hg := ArithmeticFunction.IsMultiplicative.unitaryMul hf hg

/-- Definitional carrier characterization of `unitaryMultiplicativeSubmonoid`. -/
theorem unitaryMultiplicativeSubmonoid_def (R : Type*) [CommSemiring R] :
    (unitaryMultiplicativeSubmonoid R : Set (ArithmeticFunction.UnitaryAlgebra R)) =
      {f | f.toArithmeticFunction.IsMultiplicative} := by rfl

/-- Membership in `unitaryMultiplicativeSubmonoid R` iff `IsMultiplicative`. -/
@[simp, grind =]
theorem unitaryMultiplicativeSubmonoid_mem_iff {R : Type*} [CommSemiring R]
    {f : ArithmeticFunction.UnitaryAlgebra R} :
    f ∈ unitaryMultiplicativeSubmonoid R ↔ f.toArithmeticFunction.IsMultiplicative := by rfl

/-- Membership criterion in `unitaryMultiplicativeSubmonoid R` for wrapped functions. -/
theorem unitaryMultiplicativeSubmonoid_of_mem_iff {R : Type*} [CommSemiring R]
    {f : ArithmeticFunction R} :
    ArithmeticFunction.UnitaryAlgebra.of f ∈ unitaryMultiplicativeSubmonoid R ↔
      f.IsMultiplicative := by rfl

/-- Explicit commutative monoid structure on `ArithmeticFunction R` induced by unitary convolution
`⊛` (declared as a `@[instance_reducible] def`, not a global instance). -/
@[instance_reducible]
def unitaryConvolutionMonoid (R : Type*) [CommSemiring R] : CommMonoid (ArithmeticFunction R) where
  mul := ArithmeticFunction.unitaryMul
  mul_assoc := ArithmeticFunction.unitaryMul_assoc
  one := 1
  one_mul := ArithmeticFunction.one_unitaryMul
  mul_one := ArithmeticFunction.unitaryMul_one
  mul_comm := ArithmeticFunction.unitaryMul_comm
  npow k f := ArithmeticFunction.unitaryPow f k
  npow_zero _ := ArithmeticFunction.unitaryPow_zero _
  npow_succ _ _ := ArithmeticFunction.unitaryPow_succ _ _

/-- Multiplication in `unitaryConvolutionMonoid R` is `ArithmeticFunction.unitaryMul`. -/
@[simp]
theorem unitaryConvolutionMonoid_mul (R : Type*) [CommSemiring R]
    (f g : ArithmeticFunction R) :
    (unitaryConvolutionMonoid R).mul f g = f ⊛ g := by rfl

/-- Identity element in `unitaryConvolutionMonoid R` is `(1 : ArithmeticFunction R)`. -/
@[simp]
theorem unitaryConvolutionMonoid_one (R : Type*) [CommSemiring R] :
    (unitaryConvolutionMonoid R).one = (1 : ArithmeticFunction R) := by rfl

/-- **Commutative Associative Unital Monoid Law for Unitary Convolution.**
Over any commutative semiring `R`, unitary convolution `⊛` defines a commutative, associative,
two-sided unital monoid operation on `ArithmeticFunction R`, and restricts to a commutative
monoid on `unitaryMultiplicativeSubmonoid R`. -/
theorem unitaryConvolution_commAssoc_monoid (R : Type*) [CommSemiring R] :
    ((∀ f g : ArithmeticFunction R, f ⊛ g = g ⊛ f) ∧
      (∀ f g h : ArithmeticFunction R, (f ⊛ g) ⊛ h = f ⊛ (g ⊛ h)) ∧
      (∀ f : ArithmeticFunction R, (1 : ArithmeticFunction R) ⊛ f = f) ∧
      (∀ f : ArithmeticFunction R, f ⊛ (1 : ArithmeticFunction R) = f)) ∧
    ((∀ x y : unitaryMultiplicativeSubmonoid R, x * y = y * x) ∧
      (∀ x y z : unitaryMultiplicativeSubmonoid R, x * y * z = x * (y * z)) ∧
      (∀ x : unitaryMultiplicativeSubmonoid R, 1 * x = x) ∧
      (∀ x : unitaryMultiplicativeSubmonoid R, x * 1 = x)) :=
  ⟨⟨ArithmeticFunction.unitaryMul_comm, ArithmeticFunction.unitaryMul_assoc,
      ArithmeticFunction.one_unitaryMul, ArithmeticFunction.unitaryMul_one⟩,
    ⟨mul_comm, mul_assoc, one_mul, mul_one⟩⟩

end UnitaryAlgebraStructure

section PointwiseTwistAndInverse

/-- Pointwise multiplication of two arithmetic functions `ℕ → R`. -/
def unitaryPointwiseMul {R : Type*} [MulZeroClass R]
    (f g : ArithmeticFunction R) : ArithmeticFunction R :=
  f.pmul g

/-- Definitional equality relating `unitaryPointwiseMul` to `ArithmeticFunction.pmul`. -/
theorem unitaryPointwiseMul_def {R : Type*} [MulZeroClass R]
    (f g : ArithmeticFunction R) :
    unitaryPointwiseMul f g = ArithmeticFunction.pmul f g := by rfl

/-- Pointwise evaluation of `unitaryPointwiseMul`. -/
@[simp, grind =]
theorem unitaryPointwiseMul_apply {R : Type*} [MulZeroClass R]
    (f g : ArithmeticFunction R) (n : ℕ) :
    unitaryPointwiseMul f g n = f n * g n := by rfl

/-- Commutativity of `unitaryPointwiseMul`. -/
theorem unitaryPointwiseMul_comm {R : Type*} [CommMonoidWithZero R]
    (f g : ArithmeticFunction R) :
    unitaryPointwiseMul f g = unitaryPointwiseMul g f := by
  rw [unitaryPointwiseMul_def, unitaryPointwiseMul_def]
  exact ArithmeticFunction.pmul_comm f g

/-- Associativity of `unitaryPointwiseMul`. -/
theorem unitaryPointwiseMul_assoc {R : Type*} [SemigroupWithZero R]
    (f g h : ArithmeticFunction R) :
    unitaryPointwiseMul (unitaryPointwiseMul f g) h =
      unitaryPointwiseMul f (unitaryPointwiseMul g h) := by
  simp only [unitaryPointwiseMul_def]
  exact ArithmeticFunction.pmul_assoc f g h

/-- Pointwise product with `ζ` on the right is the identity. -/
@[simp]
theorem unitaryPointwiseMul_zeta_right {R : Type*} [NonAssocSemiring R]
    (f : ArithmeticFunction R) :
    unitaryPointwiseMul f (ζ : ArithmeticFunction R) = f := by
  rw [unitaryPointwiseMul_def]
  exact ArithmeticFunction.pmul_zeta f

/-- Pointwise product with `ζ` on the left is the identity. -/
@[simp]
theorem unitaryPointwiseMul_zeta_left {R : Type*} [NonAssocSemiring R]
    (f : ArithmeticFunction R) :
    unitaryPointwiseMul (ζ : ArithmeticFunction R) f = f := by
  rw [unitaryPointwiseMul_def]
  exact ArithmeticFunction.zeta_pmul f

/-- Pointwise multiplication by `1` on the right collapses to `1` whenever `f 1 = 1`. -/
@[simp]
theorem unitaryPointwiseMul_one_right {R : Type*} [NonAssocSemiring R]
    {f : ArithmeticFunction R} (hf : f 1 = 1) :
    unitaryPointwiseMul f (1 : ArithmeticFunction R) = 1 := by
  ext n; rcases eq_or_ne n 1 with rfl | hn <;> simp [*]

/-- Pointwise multiplication by `1` on the left collapses to `1` whenever `f 1 = 1`. -/
@[simp]
theorem unitaryPointwiseMul_one_left {R : Type*} [NonAssocSemiring R]
    {f : ArithmeticFunction R} (hf : f 1 = 1) :
    unitaryPointwiseMul (1 : ArithmeticFunction R) f = 1 := by
  ext n; rcases eq_or_ne n 1 with rfl | hn <;> simp [*]

/-- Pointwise multiplication distributes over addition on the left. -/
theorem unitaryPointwiseMul_add {R : Type*} [NonUnitalNonAssocSemiring R]
    (h f g : ArithmeticFunction R) :
    unitaryPointwiseMul h (f + g) = unitaryPointwiseMul h f + unitaryPointwiseMul h g := by
  ext n; simp [mul_add]

/-- Pointwise multiplication by `0` vanishes. -/
@[simp]
theorem unitaryPointwiseMul_zero {R : Type*} [MulZeroClass R]
    (h : ArithmeticFunction R) : unitaryPointwiseMul h 0 = 0 := by ext n; simp

/-- Pointwise product of two multiplicative functions is multiplicative. -/
theorem unitaryPointwiseMul_isMultiplicative {R : Type*} [CommMonoidWithZero R]
    {f g : ArithmeticFunction R} (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) :
    (unitaryPointwiseMul f g).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [hf.map_one, hg.map_one], fun {m n} _ _ hcop ↦ ?_⟩
  simp only [unitaryPointwiseMul_apply, hf.map_mul_of_coprime hcop, hg.map_mul_of_coprime hcop]
  rw [mul_mul_mul_comm]

/-- **Multiplicative Twist Distributivity.**
Twisting a unitary convolution `f ⊛ g` pointwise by any multiplicative function `h` distributes
over `⊛`: $h \odot (f \circledast g) = (h \odot f) \circledast (h \odot g)$. -/
theorem unitaryPointwiseMul_unitaryMul_of_isMultiplicative {R : Type*} [CommSemiring R]
    {h : ArithmeticFunction R} (hh : h.IsMultiplicative) (f g : ArithmeticFunction R) :
    unitaryPointwiseMul h (f ⊛ g) =
      unitaryPointwiseMul h f ⊛ unitaryPointwiseMul h g := by
  ext n
  simp only [unitaryPointwiseMul_apply, ArithmeticFunction.unitaryMul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hprod, hcop, _⟩ := Nat.mem_unitaryDivisorsAntidiagonal.mp hp
  rw [← hprod, hh.map_mul_of_coprime hcop]
  ring

/-- Pointwise twisting by a multiplicative arithmetic function `h` induces a ring homomorphism on
`ArithmeticFunction.UnitaryAlgebra R`. -/
def unitaryPointwiseMulRingHom {R : Type*} [CommSemiring R]
    (h : ArithmeticFunction R) (hh : h.IsMultiplicative) :
    ArithmeticFunction.UnitaryAlgebra R →+* ArithmeticFunction.UnitaryAlgebra R where
  toFun x := ArithmeticFunction.UnitaryAlgebra.of (unitaryPointwiseMul h x.toArithmeticFunction)
  map_one' := ArithmeticFunction.UnitaryAlgebra.ext (unitaryPointwiseMul_one_right hh.map_one)
  map_mul' _ _ := ArithmeticFunction.UnitaryAlgebra.ext
    (unitaryPointwiseMul_unitaryMul_of_isMultiplicative hh _ _)
  map_zero' := ArithmeticFunction.UnitaryAlgebra.ext (unitaryPointwiseMul_zero h)
  map_add' _ _ := ArithmeticFunction.UnitaryAlgebra.ext (unitaryPointwiseMul_add h _ _)

/-- Underlying arithmetic function of `unitaryPointwiseMulRingHom h hh x`. -/
@[simp, grind =]
theorem unitaryPointwiseMulRingHom_apply {R : Type*} [CommSemiring R]
    (h : ArithmeticFunction R) (hh : h.IsMultiplicative)
    (x : ArithmeticFunction.UnitaryAlgebra R) :
    (unitaryPointwiseMulRingHom h hh x).toArithmeticFunction =
      unitaryPointwiseMul h x.toArithmeticFunction := by rfl

/-- Exact unitary-convolution inverse formula for multiplicative arithmetic functions over a
commutative ring `R`: `unitaryInv f n = (unitaryMoebius n : R) * f n`. -/
def unitaryInv {R : Type*} [CommRing R] (f : ArithmeticFunction R) : ArithmeticFunction R :=
  ⟨fun n ↦ (ArithmeticFunction.unitaryMoebius n : R) * f n, by simp⟩

/-- Definitional equality for `unitaryInv`. -/
theorem unitaryInv_def {R : Type*} [CommRing R] (f : ArithmeticFunction R) :
    unitaryInv f = ⟨fun n ↦ (ArithmeticFunction.unitaryMoebius n : R) * f n, by simp⟩ := by rfl

/-- Pointwise evaluation of `unitaryInv f`. -/
@[simp, grind =]
theorem unitaryInv_apply {R : Type*} [CommRing R] (f : ArithmeticFunction R) (n : ℕ) :
    unitaryInv f n = (ArithmeticFunction.unitaryMoebius n : R) * f n := by rfl

/-- `unitaryInv f` expressed as pointwise product with `(unitaryMoebius : ArithmeticFunction R)`.
-/
theorem unitaryInv_eq_unitaryPointwiseMul {R : Type*} [CommRing R]
    (f : ArithmeticFunction R) :
    unitaryInv f =
      unitaryPointwiseMul (ArithmeticFunction.unitaryMoebius : ArithmeticFunction R) f := by
  ext n; simp

private theorem isMultiplicative_unitaryMoebius_coe {R : Type*} [Ring R] :
    (ArithmeticFunction.unitaryMoebius : ArithmeticFunction R).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp, fun {m n} _ _ hcop ↦ ?_⟩
  simp only [ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.isMultiplicative_unitaryMoebius.map_mul_of_coprime hcop, Int.cast_mul]

/-- The unitary inverse `unitaryInv f` of a multiplicative function `f` is multiplicative. -/
theorem unitaryInv_isMultiplicative {R : Type*} [CommRing R] {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative) : (unitaryInv f).IsMultiplicative := by
  rw [unitaryInv_eq_unitaryPointwiseMul]
  exact unitaryPointwiseMul_isMultiplicative isMultiplicative_unitaryMoebius_coe hf

/-- Right exact inverse identity: for multiplicative `f`, `f ⊛ unitaryInv f = 1`. -/
theorem unitaryMul_unitaryInv {R : Type*} [CommRing R] {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative) : f ⊛ unitaryInv f = 1 := by
  have h1 : unitaryPointwiseMul f (ζ : ArithmeticFunction R) = f :=
    unitaryPointwiseMul_zeta_right f
  have h2 : unitaryPointwiseMul f
      (ArithmeticFunction.unitaryMoebius : ArithmeticFunction R) = unitaryInv f := by
    rw [unitaryPointwiseMul_comm, unitaryInv_eq_unitaryPointwiseMul]
  calc
    f ⊛ unitaryInv f
        = unitaryPointwiseMul f (ζ : ArithmeticFunction R) ⊛
            unitaryPointwiseMul f (ArithmeticFunction.unitaryMoebius : ArithmeticFunction R) := by
          rw [h1, h2]
    _ = unitaryPointwiseMul f ((ζ : ArithmeticFunction R) ⊛
          (ArithmeticFunction.unitaryMoebius : ArithmeticFunction R)) :=
        (unitaryPointwiseMul_unitaryMul_of_isMultiplicative hf _ _).symm
    _ = unitaryPointwiseMul f 1 := by
        rw [ArithmeticFunction.coe_zeta_unitaryMul_coe_unitaryMoebius]
    _ = 1 := unitaryPointwiseMul_one_right hf.map_one

/-- Left exact inverse identity: for multiplicative `f`, `unitaryInv f ⊛ f = 1`. -/
theorem unitaryInv_unitaryMul {R : Type*} [CommRing R] {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative) : unitaryInv f ⊛ f = 1 := by
  rw [ArithmeticFunction.unitaryMul_comm, unitaryMul_unitaryInv hf]

/-- `unitaryInv` is an involution on all arithmetic functions over a commutative ring `R`. -/
@[simp]
theorem unitaryInv_unitaryInv {R : Type*} [CommRing R] (f : ArithmeticFunction R) :
    unitaryInv (unitaryInv f) = f := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hneg : ((-1 : ℤ) ^ ω n) * ((-1 : ℤ) ^ ω n) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    simp only [unitaryInv_apply, ← mul_assoc, ← Int.cast_mul,
      ArithmeticFunction.unitaryMoebius_apply_of_ne_zero hn, hneg, Int.cast_one, one_mul]

/-- Every multiplicative function defines a unit in `ArithmeticFunction.UnitaryAlgebra R`. -/
theorem unitaryInv_isUnit {R : Type*} [CommRing R] {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative) : IsUnit (ArithmeticFunction.UnitaryAlgebra.of f) := by
  refine ⟨⟨ArithmeticFunction.UnitaryAlgebra.of f,
    ArithmeticFunction.UnitaryAlgebra.of (unitaryInv f), ?_, ?_⟩, rfl⟩
  · exact ArithmeticFunction.UnitaryAlgebra.ext (unitaryMul_unitaryInv hf)
  · exact ArithmeticFunction.UnitaryAlgebra.ext (unitaryInv_unitaryMul hf)

/-- Every element of `unitaryMultiplicativeSubmonoid R` (`[CommRing R]`) is a unit. -/
theorem unitaryMultiplicativeSubmonoid_isUnit {R : Type*} [CommRing R]
    (x : unitaryMultiplicativeSubmonoid R) : IsUnit x := by
  have hx : x.1.toArithmeticFunction.IsMultiplicative := x.2
  refine ⟨⟨x, ⟨ArithmeticFunction.UnitaryAlgebra.of (unitaryInv x.1.toArithmeticFunction),
    unitaryInv_isMultiplicative hx⟩, ?_, ?_⟩, rfl⟩
  · ext n; exact DFunLike.congr_fun (unitaryMul_unitaryInv hx) n
  · ext n; exact DFunLike.congr_fun (unitaryInv_unitaryMul hx) n

/-- Non-instance `CommGroup` structure on `unitaryMultiplicativeSubmonoid R` (`[CommRing R]`)
with inverse `unitaryInv`. -/
@[instance_reducible]
def unitaryMultiplicativeCommGroup (R : Type*) [CommRing R] :
    CommGroup (unitaryMultiplicativeSubmonoid R) where
  inv x := ⟨ArithmeticFunction.UnitaryAlgebra.of (unitaryInv x.1.toArithmeticFunction),
    unitaryInv_isMultiplicative x.2⟩
  inv_mul_cancel x := by ext n; exact DFunLike.congr_fun (unitaryInv_unitaryMul x.2) n

/-- Pointwise inverse formula in `unitaryMultiplicativeCommGroup R`. -/
@[simp]
theorem unitaryMultiplicativeCommGroup_inv_apply {R : Type*} [CommRing R]
    (x : unitaryMultiplicativeSubmonoid R) (n : ℕ) :
    ((unitaryMultiplicativeCommGroup R).inv x).1.toArithmeticFunction n =
      unitaryInv x.1.toArithmeticFunction n := by rfl

end PointwiseTwistAndInverse

section GeneralUnitCriterion

/-- Recursive unitary inverse function constructed by strong recursion on `n`. -/
def unitaryRecInvFun {R : Type*} [Ring R] (f : ℕ → R) (hf : Invertible (f 1)) (n : ℕ) : R :=
  if _hn0 : n = 0 then 0
  else if n = 1 then ⅟(f 1)
  else -⅟(f 1) * ∑ d : n.unitaryDivisors.erase n,
    have : (d : ℕ) < n := by
      have hd_mem := Finset.mem_of_mem_erase d.2
      have hd_ne := Finset.ne_of_mem_erase d.2
      have hd_le := (Nat.mem_unitaryDivisors_iff_isUnitaryDivisor.mp hd_mem).le
      exact lt_of_le_of_ne hd_le hd_ne
    f (n / d) * unitaryRecInvFun f hf d

/-- Value of `unitaryRecInvFun` at `0`. -/
@[simp]
theorem unitaryRecInvFun_zero {R : Type*} [Ring R] (f : ℕ → R) (hf : Invertible (f 1)) :
    unitaryRecInvFun f hf 0 = 0 := by
  rw [unitaryRecInvFun, dite_eq_left rfl]

/-- Value of `unitaryRecInvFun` at `1`. -/
@[simp]
theorem unitaryRecInvFun_one {R : Type*} [Ring R] (f : ℕ → R) (hf : Invertible (f 1)) :
    unitaryRecInvFun f hf 1 = ⅟(f 1) := by
  rw [unitaryRecInvFun, dite_eq_right one_ne_zero, ite_eq_left rfl]

/-- Unfolded recursion for `unitaryRecInvFun` at `n ≥ 2`. -/
theorem unitaryRecInvFun_apply_ne {R : Type*} [Ring R] (f : ℕ → R) (hf : Invertible (f 1))
    {n : ℕ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) :
    unitaryRecInvFun f hf n =
      -⅟(f 1) * ∑ d ∈ n.unitaryDivisors.erase n, f (n / d) * unitaryRecInvFun f hf d := by
  rw [unitaryRecInvFun, dite_eq_right hn0, ite_eq_right hn1]
  congr 1
  rw [← Finset.attach_eq_univ, Finset.sum_attach (n.unitaryDivisors.erase n)
    (fun d ↦ f (n / d) * unitaryRecInvFun f hf d)]

/-- Arithmetic function bundling `unitaryRecInvFun f hf`. -/
def unitaryRecInv {R : Type*} [Ring R] (f : ArithmeticFunction R) (hf : Invertible (f 1)) :
    ArithmeticFunction R :=
  ⟨unitaryRecInvFun f hf, unitaryRecInvFun_zero f hf⟩

/-- Pointwise evaluation of `unitaryRecInv`. -/
@[simp, grind =]
theorem unitaryRecInv_apply {R : Type*} [Ring R] (f : ArithmeticFunction R)
    (hf : Invertible (f 1)) (n : ℕ) :
    unitaryRecInv f hf n = unitaryRecInvFun f hf n := by rfl

/-- Right inverse property for `unitaryRecInv` under unitary convolution. -/
theorem unitaryMul_unitaryRecInv {R : Type*} [CommRing R] (f : ArithmeticFunction R)
    (hf : Invertible (f 1)) : f ⊛ unitaryRecInv f hf = 1 := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · rw [ArithmeticFunction.unitaryMul_eq_sum_unitaryDivisors',
      ← Finset.add_sum_erase _ _ (Nat.self_mem_unitaryDivisors hn0),
      Nat.div_self (Nat.pos_of_ne_zero hn0), unitaryRecInv_apply,
      unitaryRecInvFun_apply_ne f hf hn0 hn1]
    simp only [unitaryRecInv_apply, ArithmeticFunction.one_apply_ne hn1]
    rw [neg_mul, mul_neg, ← mul_assoc, mul_invOf_self, one_mul, neg_add_cancel]

/-- Left inverse property for `unitaryRecInv` under unitary convolution. -/
theorem unitaryRecInv_unitaryMul {R : Type*} [CommRing R] (f : ArithmeticFunction R)
    (hf : Invertible (f 1)) : unitaryRecInv f hf ⊛ f = 1 := by
  rw [ArithmeticFunction.unitaryMul_comm, unitaryMul_unitaryRecInv f hf]

/-- **General Unit Criterion in `UnitaryAlgebra R`.**
An element `ArithmeticFunction.UnitaryAlgebra.of f` (`[CommRing R]`) is a unit under unitary
convolution if and only if `f 1` is a unit in `R`. -/
theorem unitaryAlgebra_isUnit_iff_isUnit_apply_one {R : Type*} [CommRing R]
    (f : ArithmeticFunction R) :
    IsUnit (ArithmeticFunction.UnitaryAlgebra.of f) ↔ IsUnit (f 1) := by
  constructor
  · rintro ⟨u, hu⟩
    have hmul : u.val.toArithmeticFunction ⊛ u⁻¹.val.toArithmeticFunction = 1 := by
      rw [← ArithmeticFunction.UnitaryAlgebra.toArithmeticFunction_mul, Units.mul_inv]; rfl
    have h1 := DFunLike.congr_fun hmul 1
    rw [ArithmeticFunction.unitaryMul_apply_one, ArithmeticFunction.one_one, hu] at h1
    have hmul' : u⁻¹.val.toArithmeticFunction ⊛ u.val.toArithmeticFunction = 1 := by
      rw [← ArithmeticFunction.UnitaryAlgebra.toArithmeticFunction_mul, Units.inv_mul]; rfl
    have h1' := DFunLike.congr_fun hmul' 1
    rw [ArithmeticFunction.unitaryMul_apply_one, ArithmeticFunction.one_one, hu] at h1'
    exact ⟨⟨f 1, u⁻¹.val.toArithmeticFunction 1, h1, h1'⟩, rfl⟩
  · rintro ⟨u, hu⟩
    let hinv : Invertible (f 1) := ⟨u.inv, by simp [← hu], by simp [← hu]⟩
    refine ⟨⟨ArithmeticFunction.UnitaryAlgebra.of f,
      ArithmeticFunction.UnitaryAlgebra.of (unitaryRecInv f hinv), ?_, ?_⟩, rfl⟩
    · exact ArithmeticFunction.UnitaryAlgebra.ext (unitaryMul_unitaryRecInv f hinv)
    · exact ArithmeticFunction.UnitaryAlgebra.ext (unitaryRecInv_unitaryMul f hinv)

end GeneralUnitCriterion

/-! ## Section 2: Unitary Möbius inversion, multiplicativity inheritance & totient identities -/

section UnitaryMobiusAndTotient

/-- **Unitary Möbius Inversion Formula (Pointwise Divisor-Sum Form).**
Over any commutative ring `R`, $g(n) = \sum_{d \parallel n} f(d)$ for all $n \neq 0$ iff
$f(n) = \sum_{d \parallel n} \mu^*(n / d)\, g(d)$ for all $n \neq 0$. -/
theorem unitaryMobius_inversion_iff {R : Type*} [CommRing R] (f g : ℕ → R) :
    (∀ n ≠ 0, g n = ∑ d ∈ n.unitaryDivisors, f d) ↔
      (∀ n ≠ 0, f n =
        ∑ d ∈ n.unitaryDivisors, (ArithmeticFunction.unitaryMoebius (n / d) : R) * g d) := by
  have h1 : (∀ n ≠ 0, g n = ∑ d ∈ n.unitaryDivisors, f d) ↔
      (∀ n ≠ 0, ∑ d ∈ n.unitaryDivisors, f d = g n) :=
    forall₂_congr fun _ _ ↦ eq_comm
  have h2 : (∀ n ≠ 0, ∑ p ∈ n.unitaryDivisorsAntidiagonal,
      (ArithmeticFunction.unitaryMoebius p.1 : R) * g p.2 = f n) ↔
      (∀ n ≠ 0, f n = ∑ d ∈ n.unitaryDivisors,
        (ArithmeticFunction.unitaryMoebius (n / d) : R) * g d) := by
    refine forall₂_congr fun n _ ↦ ?_
    rw [Nat.sum_unitaryDivisorsAntidiagonal' (fun x y ↦
      (ArithmeticFunction.unitaryMoebius x : R) * g y), eq_comm]
  exact h1.trans ((ArithmeticFunction.sum_unitaryDivisors_eq_iff (f := f) (g := g)).trans h2)

/-- Symmetric unitary Möbius inversion formula with `unitaryMoebius d * g (n / d)`. -/
theorem unitaryMobius_inversion_symm_iff {R : Type*} [CommRing R] (f g : ℕ → R) :
    (∀ n ≠ 0, g n = ∑ d ∈ n.unitaryDivisors, f d) ↔
      (∀ n ≠ 0, f n =
        ∑ d ∈ n.unitaryDivisors, (ArithmeticFunction.unitaryMoebius d : R) * g (n / d)) := by
  rw [unitaryMobius_inversion_iff]
  refine forall₂_congr fun n _ ↦ ?_
  rw [← Nat.sum_unitaryDivisorsAntidiagonal' (fun x y ↦
      (ArithmeticFunction.unitaryMoebius x : R) * g y),
    Nat.sum_unitaryDivisorsAntidiagonal (fun x y ↦
      (ArithmeticFunction.unitaryMoebius x : R) * g y)]

/-- `ArithmeticFunction` convolution equivalence for right unitary Möbius inversion. -/
theorem unitaryMobius_inversion_arithmeticFunction_iff {R : Type*} [Ring R]
    (f g : ArithmeticFunction R) :
    g = f ⊛ (ζ : ArithmeticFunction R) ↔
      f = g ⊛ (ArithmeticFunction.unitaryMoebius : ArithmeticFunction R) :=
  ArithmeticFunction.eq_unitaryMul_zeta_iff_eq_unitaryMul_unitaryMoebius

/-- `ArithmeticFunction` convolution equivalence for left unitary Möbius inversion. -/
theorem unitaryMobius_inversion_left_arithmeticFunction_iff {R : Type*} [Ring R]
    (f g : ArithmeticFunction R) :
    g = (ζ : ArithmeticFunction R) ⊛ f ↔
      f = (ArithmeticFunction.unitaryMoebius : ArithmeticFunction R) ⊛ g := by
  constructor
  · rintro rfl
    rw [← ArithmeticFunction.unitaryMul_assoc,
      ArithmeticFunction.coe_unitaryMoebius_unitaryMul_coe_zeta,
      ArithmeticFunction.one_unitaryMul]
  · rintro rfl
    rw [← ArithmeticFunction.unitaryMul_assoc,
      ArithmeticFunction.coe_zeta_unitaryMul_coe_unitaryMoebius,
      ArithmeticFunction.one_unitaryMul]

/-- **Multiplicativity Inheritance under Unitary Möbius Transform.**
If $g = f \circledast \zeta$ over a commutative ring $R$, then $f$ is multiplicative iff $g$ is. -/
theorem unitaryMul_zeta_isMultiplicative_iff {R : Type*} [CommRing R]
    {f g : ArithmeticFunction R} (h : g = f ⊛ (ζ : ArithmeticFunction R)) :
    f.IsMultiplicative ↔ g.IsMultiplicative := by
  constructor
  · intro hf; rw [h]; exact hf.unitaryMul ArithmeticFunction.isMultiplicative_zeta.natCast
  · intro hg
    rw [(unitaryMobius_inversion_arithmeticFunction_iff f g).mp h]
    exact hg.unitaryMul isMultiplicative_unitaryMoebius_coe

/-- Unitary convolution identity $\varphi^* \circledast \tau^* = \sigma_1^*$. -/
theorem unitaryTotient_unitaryMul_divisorCount :
    ArithmeticFunction.unitaryTotient ⊛ ArithmeticFunction.unitaryDivisorCount =
      ArithmeticFunction.unitarySigma 1 := by
  calc
    ArithmeticFunction.unitaryTotient ⊛ ArithmeticFunction.unitaryDivisorCount
        = ArithmeticFunction.unitaryTotient ⊛ ((ζ : ArithmeticFunction ℕ) ⊛ ζ) := by
          rw [ArithmeticFunction.unitaryDivisorCount_def]
    _ = (ArithmeticFunction.unitaryTotient ⊛ ζ) ⊛ ζ :=
        (ArithmeticFunction.unitaryMul_assoc _ _ _).symm
    _ = ArithmeticFunction.id ⊛ ζ := by rw [ArithmeticFunction.unitaryTotient_unitaryMul_zeta]
    _ = ArithmeticFunction.pow 1 ⊛ ζ := by rw [ArithmeticFunction.pow_one_eq_id]
    _ = ArithmeticFunction.unitarySigma 1 := (ArithmeticFunction.unitarySigma_def 1).symm

/-- Pointwise identity $\sum_{d \parallel n} \varphi^*(d)\,\tau^*(n / d) = \sigma_1^*(n)$. -/
theorem unitarySum_totient_mul_divisorCount (n : ℕ) :
    ∑ d ∈ n.unitaryDivisors,
      ArithmeticFunction.unitaryTotient d * ArithmeticFunction.unitaryDivisorCount (n / d) =
      ArithmeticFunction.unitarySigma 1 n := by
  rw [← ArithmeticFunction.unitaryMul_eq_sum_unitaryDivisors,
    unitaryTotient_unitaryMul_divisorCount]

/-- Unitary Möbius inversion of $\sigma_k^*$: $\sigma_k^* \circledast \mu^* = \mathrm{pow}_k$. -/
theorem unitarySigma_unitaryMul_moebius {R : Type*} [Ring R] (k : ℕ) :
    (ArithmeticFunction.unitarySigma k : ArithmeticFunction R) ⊛
        (ArithmeticFunction.unitaryMoebius : ArithmeticFunction R) =
      (ArithmeticFunction.pow k : ArithmeticFunction R) := by
  symm
  refine (unitaryMobius_inversion_arithmeticFunction_iff
    (ArithmeticFunction.pow k : ArithmeticFunction R)
    (ArithmeticFunction.unitarySigma k : ArithmeticFunction R)).mp ?_
  rw [← ArithmeticFunction.natCoe_unitaryMul, ← ArithmeticFunction.unitarySigma_def k]

/-- Unitary Möbius inversion of $\tau^*$: $\tau^* \circledast \mu^* = \zeta$. -/
theorem unitaryDivisorCount_unitaryMul_moebius {R : Type*} [Ring R] :
    (ArithmeticFunction.unitaryDivisorCount : ArithmeticFunction R) ⊛
        (ArithmeticFunction.unitaryMoebius : ArithmeticFunction R) =
      (ζ : ArithmeticFunction R) := by
  rw [ArithmeticFunction.unitaryDivisorCount_def, ArithmeticFunction.natCoe_unitaryMul,
    ArithmeticFunction.unitaryMul_assoc,
    ArithmeticFunction.coe_zeta_unitaryMul_coe_unitaryMoebius,
    ArithmeticFunction.unitaryMul_one]

/-- Unitary Möbius-weighted divisor sum of the identity:
$\sum_{d \parallel n} \mu^*(d)\, d = \mu^*(n)\,\varphi^*(n)$ (for all $n$, in particular
$n \neq 0$). -/
theorem unitarySum_moebius_mul_id (n : ℕ) :
    ∑ d ∈ n.unitaryDivisors, (ArithmeticFunction.unitaryMoebius d : ℤ) * (d : ℤ) =
      ArithmeticFunction.unitaryMoebius n * (ArithmeticFunction.unitaryTotient n : ℤ) := by
  have htot : (ArithmeticFunction.unitaryTotient : ArithmeticFunction ℤ) ⊛
      (ζ : ArithmeticFunction ℤ) = (ArithmeticFunction.id : ArithmeticFunction ℤ) := by
    rw [← ArithmeticFunction.natCoe_unitaryMul, ArithmeticFunction.unitaryTotient_unitaryMul_zeta]
  have htwist : unitaryPointwiseMul ArithmeticFunction.unitaryMoebius
        (ArithmeticFunction.id : ArithmeticFunction ℤ) =
      unitaryPointwiseMul ArithmeticFunction.unitaryMoebius
        (ArithmeticFunction.unitaryTotient : ArithmeticFunction ℤ) ⊛
        unitaryPointwiseMul ArithmeticFunction.unitaryMoebius (ζ : ArithmeticFunction ℤ) := by
    rw [← unitaryPointwiseMul_unitaryMul_of_isMultiplicative
      ArithmeticFunction.isMultiplicative_unitaryMoebius, htot]
  have hconv : unitaryPointwiseMul ArithmeticFunction.unitaryMoebius
        (ArithmeticFunction.id : ArithmeticFunction ℤ) ⊛ (ζ : ArithmeticFunction ℤ) =
      unitaryPointwiseMul ArithmeticFunction.unitaryMoebius
        (ArithmeticFunction.unitaryTotient : ArithmeticFunction ℤ) := by
    calc
      unitaryPointwiseMul ArithmeticFunction.unitaryMoebius
          (ArithmeticFunction.id : ArithmeticFunction ℤ) ⊛ (ζ : ArithmeticFunction ℤ)
          = (unitaryPointwiseMul ArithmeticFunction.unitaryMoebius
              (ArithmeticFunction.unitaryTotient : ArithmeticFunction ℤ) ⊛
              ArithmeticFunction.unitaryMoebius) ⊛ (ζ : ArithmeticFunction ℤ) := by
              rw [htwist, unitaryPointwiseMul_zeta_right]
      _ = unitaryPointwiseMul ArithmeticFunction.unitaryMoebius
            (ArithmeticFunction.unitaryTotient : ArithmeticFunction ℤ) ⊛
            (ArithmeticFunction.unitaryMoebius ⊛ (ζ : ArithmeticFunction ℤ)) :=
          ArithmeticFunction.unitaryMul_assoc _ _ _
      _ = unitaryPointwiseMul ArithmeticFunction.unitaryMoebius
            (ArithmeticFunction.unitaryTotient : ArithmeticFunction ℤ) := by
          rw [ArithmeticFunction.unitaryMoebius_unitaryMul_zeta, ArithmeticFunction.unitaryMul_one]
  have hn_eval := DFunLike.congr_fun hconv n
  rw [ArithmeticFunction.unitaryMul_coe_zeta_apply] at hn_eval
  simpa [unitaryPointwiseMul_apply] using hn_eval

/-- On squarefree products `m * n`, `unitaryMoebius (m * n)` splits as the product of
`(-1) ^ Ω(m)` and `(-1) ^ Ω(n)` via Liouville's completely multiplicative function. -/
theorem unitaryMoebius_squarefree_cardFactors_mul {m n : ℕ} (hmn : Squarefree (m * n)) :
    ArithmeticFunction.unitaryMoebius (m * n) =
      (-1 : ℤ) ^ ArithmeticFunction.cardFactors m *
        (-1 : ℤ) ^ ArithmeticFunction.cardFactors n := by
  have hm0 : m ≠ 0 := left_ne_zero_of_mul hmn.ne_zero
  have hn0 : n ≠ 0 := right_ne_zero_of_mul hmn.ne_zero
  rw [ArithmeticFunction.unitaryMoebius_apply_of_ne_zero hmn.ne_zero,
    (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hmn.ne_zero).mpr hmn,
    ← ArithmeticFunction.liouville_apply hmn.ne_zero, ArithmeticFunction.liouville_apply_mul,
    ArithmeticFunction.liouville_apply hm0, ArithmeticFunction.liouville_apply hn0]

/-- Explicit Euler-product formula over `n.primeFactors` for `unitarySigma k`. -/
theorem unitarySigma_eq_prod_primeFactors {k n : ℕ} (hn : n ≠ 0) :
    ArithmeticFunction.unitarySigma k n =
      ∏ p ∈ n.primeFactors, (p ^ (k * n.factorization p) + 1) := by
  rw [ArithmeticFunction.isMultiplicative_unitarySigma.multiplicative_factorization _ hn,
    Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  exact ArithmeticFunction.unitarySigma_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)
    (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))

/-- On squarefree natural numbers, `unitarySigma k` coincides with classical `sigma k`. -/
theorem unitarySigma_eq_sigma_of_squarefree {k n : ℕ} (hn : Squarefree n) :
    ArithmeticFunction.unitarySigma k n = σ k n := by
  rw [ArithmeticFunction.unitarySigma_apply, ArithmeticFunction.sigma_apply,
    Nat.unitaryDivisors_eq_divisors_of_squarefree hn]

/-- At any prime power $p^r$ ($r \neq 0$), $\sigma_1^*(p^r) = \varphi^*(p^r) + 2$. -/
theorem unitarySigma_one_prime_pow_eq_unitaryTotient_add_two {p r : ℕ} (hp : p.Prime)
    (hr : r ≠ 0) :
    ArithmeticFunction.unitarySigma 1 (p ^ r) = ArithmeticFunction.unitaryTotient (p ^ r) + 2 := by
  rw [ArithmeticFunction.unitarySigma_apply_prime_pow hp hr,
    ArithmeticFunction.unitaryTotient_apply_prime_pow hp hr, one_mul]
  have h1 : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
  omega

/-- Euler's totient is bounded above by the unitary totient: $\varphi(n) \le \varphi^*(n)$. -/
theorem unitaryTotient_totient_le (n : ℕ) : n.totient ≤ ArithmeticFunction.unitaryTotient n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · let totFn : ArithmeticFunction ℕ := ⟨Nat.totient, Nat.totient_zero⟩
    have hmul_tot : totFn.IsMultiplicative := by
      rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
      exact ⟨Nat.totient_one, fun {a b} _ _ hcop ↦ Nat.totient_mul hcop⟩
    change totFn n ≤ ArithmeticFunction.unitaryTotient n
    rw [hmul_tot.multiplicative_factorization _ hn,
      ArithmeticFunction.unitaryTotient_eq_prod_primeFactors hn,
      Finsupp.prod, Nat.support_factorization]
    gcongr with p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hk_ne : n.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
    have hk_pos : 0 < n.factorization p := Nat.pos_of_ne_zero hk_ne
    change (p ^ n.factorization p).totient ≤ p ^ n.factorization p - 1
    rw [Nat.totient_prime_pow hp_prime hk_pos, Nat.mul_sub_left_distrib, mul_one,
      ← pow_succ, Nat.sub_add_cancel hk_pos]
    exact Nat.sub_le_sub_left (Nat.one_le_pow _ p hp_prime.pos) _

/-- The unitary divisor power sum is bounded above by the ordinary divisor power sum. -/
theorem unitarySigma_le_sigma (k n : ℕ) :
    ArithmeticFunction.unitarySigma k n ≤ σ k n := by
  rw [ArithmeticFunction.unitarySigma_apply, ArithmeticFunction.sigma_apply]
  exact Finset.sum_le_sum_of_subset (Nat.unitaryDivisors_subset_divisors n)

/-- Splitting off a full prime-power unitary divisor $p^{v_p(n)}$ from any multiplicative
arithmetic function at any $n : \mathbb{N}$. -/
theorem unitaryMultiplicative_split_primePow {R : Type*} [CommMonoidWithZero R]
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) (p n : ℕ) :
    f n = f (p ^ n.factorization p) * f (n / p ^ n.factorization p) := by
  have hex : TauCeti.Nat.IsExactDivisor (p ^ n.factorization p) n :=
    TauCeti.Nat.isExactDivisor_primePow
  conv_lhs => rw [← Nat.mul_div_cancel' hex.dvd]
  exact hf.map_mul_of_coprime hex.coprime

/-- Prime-power unitary splitting for `unitaryTotient`. -/
theorem unitaryTotient_split_primePow (p n : ℕ) :
    ArithmeticFunction.unitaryTotient n =
      ArithmeticFunction.unitaryTotient (p ^ n.factorization p) *
        ArithmeticFunction.unitaryTotient (n / p ^ n.factorization p) :=
  unitaryMultiplicative_split_primePow ArithmeticFunction.isMultiplicative_unitaryTotient p n

/-- Prime-power unitary splitting for `unitarySigma k`. -/
theorem unitarySigma_split_primePow (k p n : ℕ) :
    ArithmeticFunction.unitarySigma k n =
      ArithmeticFunction.unitarySigma k (p ^ n.factorization p) *
        ArithmeticFunction.unitarySigma k (n / p ^ n.factorization p) :=
  unitaryMultiplicative_split_primePow ArithmeticFunction.isMultiplicative_unitarySigma p n

end UnitaryMobiusAndTotient

/-! ## Section 3: Boolean-lattice order isomorphism & `2^{ω(n)}` 2-torsion group structure -/

section BooleanLatticeAndTwoGroup

/-- **Unitary Divisor Cardinality Formula.**
For every $n \neq 0$, `#n.unitaryDivisors = 2 ^ n.primeFactors.card`. -/
theorem unitaryDivisors_card_eq_two_pow_primeFactors {n : ℕ} (hn : n ≠ 0) :
    n.unitaryDivisors.card = 2 ^ n.primeFactors.card := by
  rw [Nat.card_unitaryDivisors hn, ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]

/-- Unitary antidiagonal cardinality formula: `#n.unitaryDivisorsAntidiagonal = 2 ^ ω(n)`. -/
theorem unitaryDivisorsAntidiagonal_card_eq_two_pow_primeFactors {n : ℕ} (hn : n ≠ 0) :
    n.unitaryDivisorsAntidiagonal.card = 2 ^ n.primeFactors.card := by
  rw [Nat.card_unitaryDivisorsAntidiagonal, unitaryDivisors_card_eq_two_pow_primeFactors hn]

/-- Unitary divisors of `n ≠ 0` with `k` distinct prime factors have count `(ω n).choose k`. -/
theorem unitaryDivisors_filter_card_primeFactors {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    #{d ∈ n.unitaryDivisors | d.primeFactors.card = k} = n.primeFactors.card.choose k := by
  rw [← Finset.card_powersetCard k n.primeFactors]
  refine Finset.card_bij (fun d _ ↦ d.primeFactors) ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_filter] at hd; rw [Finset.mem_powersetCard]
    exact ⟨Nat.primeFactors_mono (Nat.mem_unitaryDivisors.mp hd.1).1 hn, hd.2⟩
  · intro a ha b hb hab
    rw [Finset.mem_filter] at ha hb
    have ea := (Nat.mem_unitaryDivisors_iff_isExactDivisor hn).mp ha.1
    have eb := (Nat.mem_unitaryDivisors_iff_isExactDivisor hn).mp hb.1
    rw [← ea.prodPrimePow_primeFactors, ← eb.prodPrimePow_primeFactors, hab]
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    let d := (Nat.unitaryDivisorsEquivPowerset hn).symm ⟨S, Finset.mem_powerset.mpr hS.1⟩
    have hpf : (d : ℕ).primeFactors = S :=
      congrArg Subtype.val ((Nat.unitaryDivisorsEquivPowerset hn).apply_symm_apply _)
    exact ⟨d.1, Finset.mem_filter.mpr ⟨d.2, hpf.symm ▸ hS.2⟩, hpf⟩

/-- Binomial-coefficient decomposition of `#n.unitaryDivisors` for $n \neq 0$. -/
theorem unitaryDivisors_sum_choose_card {n : ℕ} (hn : n ≠ 0) :
    ∑ k ∈ Finset.range (n.primeFactors.card + 1), n.primeFactors.card.choose k =
      n.unitaryDivisors.card := by
  rw [Nat.sum_range_choose, unitaryDivisors_card_eq_two_pow_primeFactors hn]

/-- Vandermonde central-binomial identity for pairs of `k`-prime-factor unitary divisors. -/
theorem unitaryDivisors_sum_sq_choose_card {n : ℕ} (hn : n ≠ 0) :
    ∑ k ∈ Finset.range (n.primeFactors.card + 1),
      (#{d ∈ n.unitaryDivisors | d.primeFactors.card = k}) ^ 2 =
      (2 * n.primeFactors.card).choose n.primeFactors.card := by
  simp_rw [unitaryDivisors_filter_card_primeFactors hn]
  exact Nat.sum_range_choose_sq n.primeFactors.card

/-- Divisibility among unitary divisors of $n \neq 0$ coincides with inclusion of prime factors. -/
theorem unitaryDivisors_dvd_iff_primeFactors_subset {n : ℕ} (hn : n ≠ 0)
    (a b : n.unitaryDivisors) :
    (a : ℕ) ∣ (b : ℕ) ↔ (a : ℕ).primeFactors ⊆ (b : ℕ).primeFactors := by
  have ha := (Nat.mem_unitaryDivisors_iff_isExactDivisor hn).mp a.2
  have hb := (Nat.mem_unitaryDivisors_iff_isExactDivisor hn).mp b.2
  exact ha.dvd_iff_primeFactors_subset hb

/-- On `n.unitaryDivisors`, ordinary divisibility coincides with unitary divisibility. -/
theorem unitaryDivisors_isUnitaryDivisor_iff_dvd {n a b : ℕ}
    (ha : a ∈ n.unitaryDivisors) (hb : b ∈ n.unitaryDivisors) :
    Nat.IsUnitaryDivisor a b ↔ a ∣ b := by
  refine ⟨Nat.IsUnitaryDivisor.dvd, fun hab ↦ ?_⟩
  obtain ⟨hdn, hcop_an, _⟩ := Nat.mem_unitaryDivisors.mp ha
  have hbn : b ∣ n := (Nat.mem_unitaryDivisors.mp hb).1
  have ha0 : a ≠ 0 := (Nat.mem_unitaryDivisors_iff_isUnitaryDivisor.mp ha).ne_zero_left
  have hb0 : b ≠ 0 := (Nat.mem_unitaryDivisors_iff_isUnitaryDivisor.mp hb).ne_zero_left
  have hdiv : b / a ∣ n / a := by
    refine (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero ha0)).mp ?_
    rwa [Nat.mul_div_cancel' hab, Nat.mul_div_cancel' hdn]
  exact ⟨hab, hb0, hcop_an.coprime_dvd_right hdiv⟩

/-- Explicit relation isomorphism identifying divisibility on `n.unitaryDivisors` with subset
inclusion on `n.primeFactors.powerset` via `Nat.unitaryDivisorsEquivPowerset hn`. -/
def unitaryDivisorsDvdRelIso {n : ℕ} (hn : n ≠ 0) :
    (fun a b : n.unitaryDivisors ↦ (a : ℕ) ∣ (b : ℕ)) ≃r
      (fun S T : n.primeFactors.powerset ↦ (S : Finset ℕ) ⊆ (T : Finset ℕ)) where
  toEquiv := Nat.unitaryDivisorsEquivPowerset hn
  map_rel_iff' {a b} := (unitaryDivisors_dvd_iff_primeFactors_subset hn a b).symm

/-- Pointwise action of `unitaryDivisorsDvdRelIso`. -/
@[simp, grind =]
theorem unitaryDivisorsDvdRelIso_apply {n : ℕ} (hn : n ≠ 0) (d : n.unitaryDivisors) :
    unitaryDivisorsDvdRelIso hn d = Nat.unitaryDivisorsEquivPowerset hn d := by rfl

/-- Inverse action of `unitaryDivisorsDvdRelIso`. -/
@[simp, grind =]
theorem unitaryDivisorsDvdRelIso_symm_apply {n : ℕ} (hn : n ≠ 0)
    (S : n.primeFactors.powerset) :
    (unitaryDivisorsDvdRelIso hn).symm S = (Nat.unitaryDivisorsEquivPowerset hn).symm S := by rfl

/-- Wrapper type around `n.unitaryDivisors` equipped with the divisibility partial order `a ∣ b`.
-/
structure UnitaryDivisorPoset (n : ℕ) where
  /-- Underlying unitary divisor in `ℕ`. -/
  val : ℕ
  /-- Proof that `val ∈ n.unitaryDivisors`. -/
  mem : val ∈ n.unitaryDivisors

/-- Extensionality for `UnitaryDivisorPoset n`. -/
@[ext]
theorem UnitaryDivisorPoset.ext {n : ℕ} {a b : UnitaryDivisorPoset n} (h : a.val = b.val) :
    a = b := by
  cases a; cases b; simp_all

/-- Divisibility partial order on `UnitaryDivisorPoset n`. -/
instance instPartialOrderUnitaryDivisorPoset (n : ℕ) : PartialOrder (UnitaryDivisorPoset n) where
  le a b := a.val ∣ b.val
  lt a b := a.val ∣ b.val ∧ ¬ b.val ∣ a.val
  le_refl _ := dvd_rfl
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ hab hba := UnitaryDivisorPoset.ext (Nat.dvd_antisymm hab hba)
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- Order characterization on `UnitaryDivisorPoset n`. -/
@[simp, grind =]
theorem unitaryDivisorPoset_le_iff {n : ℕ} (a b : UnitaryDivisorPoset n) :
    a ≤ b ↔ a.val ∣ b.val := by rfl

/-- Explicit `OrderIso` identifying `UnitaryDivisorPoset n` (ordered by divisibility) with the
Boolean lattice `n.primeFactors.powerset` (ordered by `⊆`). -/
def unitaryDivisorsOrderIso {n : ℕ} (hn : n ≠ 0) :
    UnitaryDivisorPoset n ≃o n.primeFactors.powerset where
  toFun d := Nat.unitaryDivisorsEquivPowerset hn ⟨d.val, d.mem⟩
  invFun S := let d := (Nat.unitaryDivisorsEquivPowerset hn).symm S; ⟨d.1, d.2⟩
  left_inv d := by
    apply UnitaryDivisorPoset.ext
    exact congrArg Subtype.val
      ((Nat.unitaryDivisorsEquivPowerset hn).symm_apply_apply ⟨d.val, d.mem⟩)
  right_inv S := (Nat.unitaryDivisorsEquivPowerset hn).apply_symm_apply S
  map_rel_iff' {a b} := by
    change ((Nat.unitaryDivisorsEquivPowerset hn ⟨a.val, a.mem⟩ : Finset ℕ) ⊆
      (Nat.unitaryDivisorsEquivPowerset hn ⟨b.val, b.mem⟩ : Finset ℕ)) ↔ a.val ∣ b.val
    exact (unitaryDivisors_dvd_iff_primeFactors_subset hn ⟨a.val, a.mem⟩ ⟨b.val, b.mem⟩).symm

/-- Pointwise evaluation of `unitaryDivisorsOrderIso`. -/
@[simp, grind =]
theorem unitaryDivisorsOrderIso_apply {n : ℕ} (hn : n ≠ 0) (d : UnitaryDivisorPoset n) :
    (unitaryDivisorsOrderIso hn d : Finset ℕ) = d.val.primeFactors := by rfl

/-- Inverse evaluation of `unitaryDivisorsOrderIso`. -/
@[simp, grind =]
theorem unitaryDivisorsOrderIso_symm_apply {n : ℕ} (hn : n ≠ 0)
    (S : n.primeFactors.powerset) :
    ((unitaryDivisorsOrderIso hn).symm S).val =
      ((Nat.unitaryDivisorsEquivPowerset hn).symm S : ℕ) := by rfl

/-- Complementary unitary divisor map `d ↦ n / d` on `n.unitaryDivisors`. -/
def unitaryDivisorCompl (n : ℕ) (d : n.unitaryDivisors) : n.unitaryDivisors :=
  ⟨n / d, Nat.div_mem_unitaryDivisors d.2⟩

/-- Coercion to `ℕ` of `unitaryDivisorCompl`. -/
@[simp, grind =]
theorem unitaryDivisorCompl_coe (n : ℕ) (d : n.unitaryDivisors) :
    (unitaryDivisorCompl n d : ℕ) = n / (d : ℕ) := by rfl

/-- Complement map `unitaryDivisorCompl n` is an involution on `n.unitaryDivisors`. -/
@[simp]
theorem unitaryDivisorCompl_involutive (n : ℕ) (d : n.unitaryDivisors) :
    unitaryDivisorCompl n (unitaryDivisorCompl n d) = d := by
  ext
  obtain ⟨hd, _, hn⟩ := Nat.mem_unitaryDivisors.mp d.2
  exact Nat.div_div_self hd hn

/-- Prime factors of `n / d` equal `n.primeFactors \ d.primeFactors`. -/
theorem unitaryDivisors_primeFactors_div {n d : ℕ} (hd : d ∈ n.unitaryDivisors) :
    (n / d).primeFactors = n.primeFactors \ d.primeFactors := by
  obtain ⟨hdn, hcop, hn⟩ := Nat.mem_unitaryDivisors.mp hd
  have hd0 : d ≠ 0 := (Nat.mem_unitaryDivisors_iff_isUnitaryDivisor.mp hd).ne_zero_left
  have hq0 : n / d ≠ 0 := (Nat.div_ne_zero_iff_of_dvd hdn).mpr ⟨hn, hd0⟩
  have hmul : (n / d) * d = n := Nat.div_mul_cancel hdn
  have hunion : (n / d).primeFactors ∪ d.primeFactors = n.primeFactors := by
    rw [← Nat.primeFactors_mul hq0 hd0, hmul]
  have hdisj : Disjoint (n / d).primeFactors d.primeFactors :=
    (Nat.disjoint_primeFactors hq0 hd0).mpr hcop.symm
  rw [← hunion, Finset.union_sdiff_cancel_right hdisj]

/-- Complement duality under `Nat.unitaryDivisorsEquivPowerset`: `d ↦ n / d` corresponds to
`S ↦ n.primeFactors \ S`. -/
theorem unitaryDivisorsEquivPowerset_compl {n : ℕ} (hn : n ≠ 0) (d : n.unitaryDivisors) :
    (Nat.unitaryDivisorsEquivPowerset hn (unitaryDivisorCompl n d) : Finset ℕ) =
      n.primeFactors \ (Nat.unitaryDivisorsEquivPowerset hn d : Finset ℕ) := by
  simp [unitaryDivisors_primeFactors_div d.2]

/-- Inverse complement duality under `(Nat.unitaryDivisorsEquivPowerset hn).symm`. -/
theorem unitaryDivisorsEquivPowerset_symm_sdiff {n : ℕ} (hn : n ≠ 0)
    (S : n.primeFactors.powerset) :
    ((Nat.unitaryDivisorsEquivPowerset hn).symm
      ⟨n.primeFactors \ (S : Finset ℕ), Finset.mem_powerset.mpr Finset.sdiff_subset⟩ : ℕ) =
      n / ((Nat.unitaryDivisorsEquivPowerset hn).symm S : ℕ) := by
  set d := (Nat.unitaryDivisorsEquivPowerset hn).symm S
  have hS : (Nat.unitaryDivisorsEquivPowerset hn d : Finset ℕ) = S :=
    congrArg Subtype.val ((Nat.unitaryDivisorsEquivPowerset hn).apply_symm_apply S)
  have hcompl := unitaryDivisorsEquivPowerset_compl hn d
  rw [hS] at hcompl
  have hsub : Nat.unitaryDivisorsEquivPowerset hn (unitaryDivisorCompl n d) =
      ⟨n.primeFactors \ (S : Finset ℕ), Finset.mem_powerset.mpr Finset.sdiff_subset⟩ :=
    Subtype.ext hcompl
  have hback := congrArg (Nat.unitaryDivisorsEquivPowerset hn).symm hsub
  rw [(Nat.unitaryDivisorsEquivPowerset hn).symm_apply_apply] at hback
  exact congrArg Subtype.val hback.symm

/-- `Nat.unitaryDivisorsEquivAntidiagonal n` intertwines `d ↦ n / d` with `Prod.swap`. -/
theorem unitaryDivisorsEquivAntidiagonal_div_eq_swap {n : ℕ} (d : n.unitaryDivisors) :
    (Nat.unitaryDivisorsEquivAntidiagonal n (unitaryDivisorCompl n d) : ℕ × ℕ) =
      (Nat.unitaryDivisorsEquivAntidiagonal n d : ℕ × ℕ).swap := by
  obtain ⟨hd, _, hn⟩ := Nat.mem_unitaryDivisors.mp d.2
  simp [Nat.div_div_self hd hn]

/-- Closure of `n.unitaryDivisors` under `Nat.gcd`. -/
theorem unitaryDivisors_gcd_mem {n a b : ℕ}
    (ha : a ∈ n.unitaryDivisors) (hb : b ∈ n.unitaryDivisors) :
    Nat.gcd a b ∈ n.unitaryDivisors := by
  have hn : n ≠ 0 := (Nat.mem_unitaryDivisors.mp ha).2.2
  rw [Nat.mem_unitaryDivisors_iff_isExactDivisor hn] at ha hb ⊢
  exact ha.gcd hb

/-- Closure of `n.unitaryDivisors` under `Nat.lcm`. -/
theorem unitaryDivisors_lcm_mem {n a b : ℕ}
    (ha : a ∈ n.unitaryDivisors) (hb : b ∈ n.unitaryDivisors) :
    Nat.lcm a b ∈ n.unitaryDivisors := by
  have hn : n ≠ 0 := (Nat.mem_unitaryDivisors.mp ha).2.2
  rw [Nat.mem_unitaryDivisors_iff_isExactDivisor hn] at ha hb ⊢
  exact ha.lcm hb

/-- Prime-factor correspondence for `Nat.gcd` of unitary divisors. -/
theorem unitaryDivisors_primeFactors_gcd {n a b : ℕ}
    (ha : a ∈ n.unitaryDivisors) (hb : b ∈ n.unitaryDivisors) :
    (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
  have ha0 : a ≠ 0 := (Nat.mem_unitaryDivisors_iff_isUnitaryDivisor.mp ha).ne_zero_left
  have hb0 : b ≠ 0 := (Nat.mem_unitaryDivisors_iff_isUnitaryDivisor.mp hb).ne_zero_left
  have hg0 : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha0
  ext p
  simp only [Nat.mem_primeFactors, hg0, ha0, hb0, Finset.mem_inter, ne_eq, not_false_eq_true,
    and_true, Nat.dvd_gcd_iff]
  tauto

/-- Prime-factor correspondence for `Nat.lcm` of unitary divisors. -/
theorem unitaryDivisors_primeFactors_lcm {n a b : ℕ}
    (ha : a ∈ n.unitaryDivisors) (hb : b ∈ n.unitaryDivisors) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  have ha0 : a ≠ 0 := (Nat.mem_unitaryDivisors_iff_isUnitaryDivisor.mp ha).ne_zero_left
  have hb0 : b ≠ 0 := (Nat.mem_unitaryDivisors_iff_isUnitaryDivisor.mp hb).ne_zero_left
  have hl0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
  ext p
  simp only [Nat.mem_primeFactors, hl0, ha0, hb0, Finset.mem_union, ne_eq, not_false_eq_true,
    and_true]
  constructor
  · rintro ⟨hp, hpl⟩
    rcases hp.dvd_mul.mp (hpl.trans (Nat.lcm_dvd_mul a b)) with hpa | hpb
    · exact Or.inl ⟨hp, hpa⟩
    · exact Or.inr ⟨hp, hpb⟩
  · rintro (⟨hp, hpa⟩ | ⟨hp, hpb⟩)
    · exact ⟨hp, hpa.trans (Nat.dvd_lcm_left a b)⟩
    · exact ⟨hp, hpb.trans (Nat.dvd_lcm_right a b)⟩

/-- `Nat.unitaryDivisorsEquivPowerset` sends `Nat.gcd` to `∩`. -/
theorem unitaryDivisorsEquivPowerset_gcd {n : ℕ} (hn : n ≠ 0) (a b : n.unitaryDivisors) :
    (Nat.unitaryDivisorsEquivPowerset hn
      ⟨Nat.gcd a b, unitaryDivisors_gcd_mem a.2 b.2⟩ : Finset ℕ) =
      (Nat.unitaryDivisorsEquivPowerset hn a : Finset ℕ) ∩
        (Nat.unitaryDivisorsEquivPowerset hn b : Finset ℕ) := by
  simp [unitaryDivisors_primeFactors_gcd a.2 b.2]

/-- `Nat.unitaryDivisorsEquivPowerset` sends `Nat.lcm` to `∪`. -/
theorem unitaryDivisorsEquivPowerset_lcm {n : ℕ} (hn : n ≠ 0) (a b : n.unitaryDivisors) :
    (Nat.unitaryDivisorsEquivPowerset hn
      ⟨Nat.lcm a b, unitaryDivisors_lcm_mem a.2 b.2⟩ : Finset ℕ) =
      (Nat.unitaryDivisorsEquivPowerset hn a : Finset ℕ) ∪
        (Nat.unitaryDivisorsEquivPowerset hn b : Finset ℕ) := by
  simp [unitaryDivisors_primeFactors_lcm a.2 b.2]

/-- Unitary symmetric-difference product: `a * b / (Nat.gcd a b) ^ 2`. -/
def unitarySymmDiff (a b : ℕ) : ℕ :=
  (a * b) / (Nat.gcd a b) ^ 2

/-- Definitional equality for `unitarySymmDiff`. -/
theorem unitarySymmDiff_def (a b : ℕ) :
    unitarySymmDiff a b = (a * b) / (Nat.gcd a b) ^ 2 := by rfl

/-- Closure of `n.unitaryDivisors` under `unitarySymmDiff`. -/
theorem unitarySymmDiff_mem {n a b : ℕ}
    (ha : a ∈ n.unitaryDivisors) (hb : b ∈ n.unitaryDivisors) :
    unitarySymmDiff a b ∈ n.unitaryDivisors := by
  have hn : n ≠ 0 := (Nat.mem_unitaryDivisors.mp ha).2.2
  rw [Nat.mem_unitaryDivisors_iff_isExactDivisor hn] at ha hb ⊢
  exact ha.mul_div_gcd_sq hb

/-- Prime-factor correspondence for `unitarySymmDiff` on `n.unitaryDivisors`:
`(unitarySymmDiff a b).primeFactors = a.primeFactors ∆ b.primeFactors`. -/
theorem unitarySymmDiff_primeFactors {n a b : ℕ}
    (ha : a ∈ n.unitaryDivisors) (hb : b ∈ n.unitaryDivisors) :
    (unitarySymmDiff a b).primeFactors = a.primeFactors ∆ b.primeFactors := by
  have hn : n ≠ 0 := (Nat.mem_unitaryDivisors.mp ha).2.2
  let qa : TauCeti.Nat.ExactDivisor n := ⟨a, (Nat.mem_unitaryDivisors_iff_isExactDivisor hn).mp ha⟩
  let qb : TauCeti.Nat.ExactDivisor n := ⟨b, (Nat.mem_unitaryDivisors_iff_isExactDivisor hn).mp hb⟩
  exact TauCeti.Nat.ExactDivisor.primeFactors_mul qa qb

/-- Commutativity of `unitarySymmDiff`. -/
theorem unitarySymmDiff_comm (a b : ℕ) : unitarySymmDiff a b = unitarySymmDiff b a := by
  rw [unitarySymmDiff_def, unitarySymmDiff_def, mul_comm a b, Nat.gcd_comm a b]

/-- Associativity of `unitarySymmDiff` on `n.unitaryDivisors`. -/
theorem unitarySymmDiff_assoc {n a b c : ℕ}
    (ha : a ∈ n.unitaryDivisors) (hb : b ∈ n.unitaryDivisors) (hc : c ∈ n.unitaryDivisors) :
    unitarySymmDiff (unitarySymmDiff a b) c = unitarySymmDiff a (unitarySymmDiff b c) := by
  have hn : n ≠ 0 := (Nat.mem_unitaryDivisors.mp ha).2.2
  let qa : TauCeti.Nat.ExactDivisor n := ⟨a, (Nat.mem_unitaryDivisors_iff_isExactDivisor hn).mp ha⟩
  let qb : TauCeti.Nat.ExactDivisor n := ⟨b, (Nat.mem_unitaryDivisors_iff_isExactDivisor hn).mp hb⟩
  let qc : TauCeti.Nat.ExactDivisor n := ⟨c, (Nat.mem_unitaryDivisors_iff_isExactDivisor hn).mp hc⟩
  exact congrArg TauCeti.Nat.ExactDivisor.val (mul_assoc qa qb qc)

/-- Right identity `1` for `unitarySymmDiff`. -/
@[simp]
theorem unitarySymmDiff_one_right (a : ℕ) : unitarySymmDiff a 1 = a := by
  simp [unitarySymmDiff_def]

/-- Left identity `1` for `unitarySymmDiff`. -/
@[simp]
theorem unitarySymmDiff_one_left (a : ℕ) : unitarySymmDiff 1 a = a := by
  simp [unitarySymmDiff_def]

/-- Every nonzero natural number is self-inverse under `unitarySymmDiff`. -/
theorem unitarySymmDiff_self {a : ℕ} (ha : a ≠ 0) : unitarySymmDiff a a = 1 := by
  rw [unitarySymmDiff_def, Nat.gcd_self, sq, Nat.div_self (mul_pos (Nat.pos_of_ne_zero ha)
    (Nat.pos_of_ne_zero ha))]

/-- Every unitary divisor of `n` is self-inverse under `unitarySymmDiff`. -/
theorem unitarySymmDiff_self_mem {n a : ℕ} (ha : a ∈ n.unitaryDivisors) :
    unitarySymmDiff a a = 1 :=
  unitarySymmDiff_self (Nat.mem_unitaryDivisors_iff_isUnitaryDivisor.mp ha).ne_zero_left

/-- On `n.unitaryDivisors`, `unitarySymmDiff n d` equals the complementary divisor `n / d`. -/
theorem unitarySymmDiff_self_div_eq {n d : ℕ} (hd : d ∈ n.unitaryDivisors) :
    unitarySymmDiff n d = n / d := by
  obtain ⟨hdn, _, _⟩ := Nat.mem_unitaryDivisors.mp hd
  have hd0 : d ≠ 0 := (Nat.mem_unitaryDivisors_iff_isUnitaryDivisor.mp hd).ne_zero_left
  rw [unitarySymmDiff_def, Nat.gcd_eq_right hdn, sq,
    Nat.mul_div_mul_right _ _ (Nat.pos_of_ne_zero hd0)]

private noncomputable def zmodTwoSupportFinset {n : ℕ} (v : n.primeFactors → ZMod 2) :
    n.primeFactors.powerset :=
  ⟨n.primeFactors.attach.filter (fun p ↦ v p = 1) |>.map ⟨Subtype.val, Subtype.val_injective⟩,
    Finset.mem_powerset.mpr fun _ hq ↦ by rcases Finset.mem_map.mp hq with ⟨p, _, rfl⟩; exact p.2⟩

private theorem mem_zmodTwoSupportFinset {n : ℕ} (v : n.primeFactors → ZMod 2)
    (p : n.primeFactors) :
    (p : ℕ) ∈ (zmodTwoSupportFinset v : Finset ℕ) ↔ v p = 1 := by
  simp only [zmodTwoSupportFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_attach,
    true_and, Function.Embedding.coeFn_mk, Subtype.coe_inj, exists_eq_right]

/-- Explicit bijection between `n.unitaryDivisors` ($n \neq 0$) and `(n.primeFactors → ZMod 2)`
sending $d$ to the indicator vector of $\mathcal{P}(d)$ modulo $2$. -/
noncomputable def unitaryDivisorsEquivZModTwo {n : ℕ} (hn : n ≠ 0) :
    n.unitaryDivisors ≃ (n.primeFactors → ZMod 2) where
  toFun d p := if (p : ℕ) ∈ (d : ℕ).primeFactors then 1 else 0
  invFun v := (Nat.unitaryDivisorsEquivPowerset hn).symm (zmodTwoSupportFinset v)
  left_inv d := by
    dsimp only
    have hsub : Nat.unitaryDivisorsEquivPowerset hn d =
        zmodTwoSupportFinset (fun p ↦ if (p : ℕ) ∈ (d : ℕ).primeFactors then 1 else 0) := by
      ext q
      simp only [Nat.unitaryDivisorsEquivPowerset_apply]
      constructor
      · intro hq
        have hqn : q ∈ n.primeFactors :=
          Nat.primeFactors_mono (Nat.mem_unitaryDivisors.mp d.2).1 hn hq
        rw [show q = ((⟨q, hqn⟩ : n.primeFactors) : ℕ) from rfl, mem_zmodTwoSupportFinset]
        simp [hq]
      · intro hq
        have hqn : q ∈ n.primeFactors := Finset.mem_powerset.mp (zmodTwoSupportFinset _).2 hq
        rw [show q = ((⟨q, hqn⟩ : n.primeFactors) : ℕ) from rfl,
          mem_zmodTwoSupportFinset] at hq
        by_contra hnot
        simp [hnot] at hq
    rw [← hsub, (Nat.unitaryDivisorsEquivPowerset hn).symm_apply_apply]
  right_inv v := by
    ext p
    dsimp only
    have hp_mem :
        (p : ℕ) ∈ (((Nat.unitaryDivisorsEquivPowerset hn).symm
          (zmodTwoSupportFinset v) : n.unitaryDivisors) : ℕ).primeFactors ↔ v p = 1 := by
      have happly := congrArg Subtype.val
        ((Nat.unitaryDivisorsEquivPowerset hn).apply_symm_apply (zmodTwoSupportFinset v))
      rw [Nat.unitaryDivisorsEquivPowerset_apply] at happly
      rw [happly, mem_zmodTwoSupportFinset]
    by_cases hv : v p = 1
    · rw [ite_eq_left (hp_mem.mpr hv), hv]
    · rw [ite_eq_right (fun h ↦ hv (hp_mem.mp h))]
      have hv0 : v p = 0 := by
        have hlt : (v p).val < 2 := ZMod.val_lt (v p)
        have hcast : ((v p).val : ZMod 2) = v p := ZMod.natCast_zmod_val (v p)
        rcases (by omega : (v p).val = 0 ∨ (v p).val = 1) with h0 | h1
        · rw [← hcast, h0]; rfl
        · exfalso; apply hv; rw [← hcast, h1]; rfl
      exact hv0.symm

/-- Pointwise formula for `unitaryDivisorsEquivZModTwo`. -/
@[simp, grind =]
theorem unitaryDivisorsEquivZModTwo_apply {n : ℕ} (hn : n ≠ 0)
    (d : n.unitaryDivisors) (p : n.primeFactors) :
    unitaryDivisorsEquivZModTwo hn d p =
      if (p : ℕ) ∈ (d : ℕ).primeFactors then 1 else 0 := by rfl

/-- `unitaryDivisorsEquivZModTwo` maps `1` to `0 : n.primeFactors → ZMod 2`. -/
@[simp]
theorem unitaryDivisorsEquivZModTwo_one {n : ℕ} (hn : n ≠ 0) :
    unitaryDivisorsEquivZModTwo hn ⟨1, Nat.one_mem_unitaryDivisors hn⟩ = 0 := by
  ext p; simp

/-- `unitaryDivisorsEquivZModTwo` maps `n` to the all-ones vector `fun _ ↦ 1`. -/
@[simp]
theorem unitaryDivisorsEquivZModTwo_self {n : ℕ} (hn : n ≠ 0) :
    unitaryDivisorsEquivZModTwo hn ⟨n, Nat.self_mem_unitaryDivisors hn⟩ = fun _ ↦ 1 := by
  ext p; simp [p.2]

/-- `unitaryDivisorsEquivZModTwo` sends `unitarySymmDiff` to pointwise addition in
`(n.primeFactors → ZMod 2)`. -/
theorem unitaryDivisorsEquivZModTwo_map_symmDiff {n : ℕ} (hn : n ≠ 0)
    (a b : n.unitaryDivisors) :
    unitaryDivisorsEquivZModTwo hn ⟨unitarySymmDiff a b, unitarySymmDiff_mem a.2 b.2⟩ =
      unitaryDivisorsEquivZModTwo hn a + unitaryDivisorsEquivZModTwo hn b := by
  ext p
  simp only [unitaryDivisorsEquivZModTwo_apply, Pi.add_apply,
    unitarySymmDiff_primeFactors a.2 b.2, Finset.mem_symmDiff]
  have h11 : (0 : ZMod 2) = 1 + 1 := by decide
  by_cases ha : (p : ℕ) ∈ (a : ℕ).primeFactors <;>
    by_cases hb : (p : ℕ) ∈ (b : ℕ).primeFactors <;> simp [ha, hb, h11]

/-- Every `ZMod 2` indicator vector `unitaryDivisorsEquivZModTwo hn d` is 2-torsion. -/
theorem unitaryDivisorsEquivZModTwo_add_self {n : ℕ} (hn : n ≠ 0) (d : n.unitaryDivisors) :
    unitaryDivisorsEquivZModTwo hn d + unitaryDivisorsEquivZModTwo hn d = 0 :=
  TauCeti.add_self_eq_zero_of_charTwo (ZMod 2) (unitaryDivisorsEquivZModTwo hn d)

/-- Explicit multiplicative group isomorphism between `TauCeti.Nat.ExactDivisor n` ($n \neq 0$)
and `Multiplicative (n.primeFactors → ZMod 2)`. -/
noncomputable def unitaryExactDivisorMulEquivZModTwo {n : ℕ} (hn : n ≠ 0) :
    TauCeti.Nat.ExactDivisor n ≃* Multiplicative (n.primeFactors → ZMod 2) where
  toFun q := Multiplicative.ofAdd
    (unitaryDivisorsEquivZModTwo hn
      ⟨q.val, (Nat.mem_unitaryDivisors_iff_isExactDivisor hn).mpr q.2⟩)
  invFun v :=
    let d := (unitaryDivisorsEquivZModTwo hn).symm (Multiplicative.toAdd v)
    ⟨d.1, (Nat.mem_unitaryDivisors_iff_isExactDivisor hn).mp d.2⟩
  left_inv q := by apply TauCeti.Nat.ExactDivisor.ext; simp
  right_inv v := by
    apply Multiplicative.toAdd.injective
    exact (unitaryDivisorsEquivZModTwo hn).apply_symm_apply (Multiplicative.toAdd v)
  map_mul' q r := by
    apply Multiplicative.toAdd.injective
    have hmul := unitaryDivisorsEquivZModTwo_map_symmDiff hn
      ⟨q.val, (Nat.mem_unitaryDivisors_iff_isExactDivisor hn).mpr q.2⟩
      ⟨r.val, (Nat.mem_unitaryDivisors_iff_isExactDivisor hn).mpr r.2⟩
    simpa [unitarySymmDiff_def] using hmul

/-- Pointwise characterization of `unitaryExactDivisorMulEquivZModTwo`. -/
@[simp, grind =]
theorem unitaryExactDivisorMulEquivZModTwo_apply {n : ℕ} (hn : n ≠ 0)
    (q : TauCeti.Nat.ExactDivisor n) (p : n.primeFactors) :
    Multiplicative.toAdd (unitaryExactDivisorMulEquivZModTwo hn q) p =
      if (p : ℕ) ∈ q.val.primeFactors then 1 else 0 := by rfl

/-- Cardinality of `(n.primeFactors → ZMod 2)` equals `2 ^ n.primeFactors.card`. -/
theorem unitaryZModTwo_card (n : ℕ) :
    Fintype.card (n.primeFactors → ZMod 2) = 2 ^ n.primeFactors.card := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_coe]

/-- Cardinality of `TauCeti.Nat.ExactDivisor n` ($n \neq 0$) equals `2 ^ n.primeFactors.card`. -/
theorem unitaryExactDivisor_card_eq_two_pow {n : ℕ} (hn : n ≠ 0) :
    Nat.card (TauCeti.Nat.ExactDivisor n) = 2 ^ n.primeFactors.card := by
  rw [Nat.card_congr (unitaryExactDivisorMulEquivZModTwo hn).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, unitaryZModTwo_card]

private theorem exactDivisor_exponent_dvd_two (n : ℕ) :
    Monoid.exponent (TauCeti.Nat.ExactDivisor n) ∣ 2 := by
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
  intro q
  rw [sq, TauCeti.Nat.ExactDivisor.ext_iff, TauCeti.Nat.ExactDivisor.val_mul,
    TauCeti.Nat.ExactDivisor.val_one]
  exact unitarySymmDiff_self q.2.ne_zero

private theorem exactDivisor_exponent_eq_two {n : ℕ} (hn : 1 < n) :
    Monoid.exponent (TauCeti.Nat.ExactDivisor n) = 2 := by
  have hn0 : n ≠ 0 := by omega
  rcases (Nat.dvd_prime Nat.prime_two).mp (exactDivisor_exponent_dvd_two n) with h1 | h2
  · exfalso
    have hpow := (Monoid.exponent_dvd_iff_forall_pow_eq_one
      (G := TauCeti.Nat.ExactDivisor n)).mp (by rw [h1])
    have hself := hpow ⟨n, TauCeti.Nat.isExactDivisor_self hn0⟩
    rw [pow_one, TauCeti.Nat.ExactDivisor.ext_iff, TauCeti.Nat.ExactDivisor.val_one] at hself
    dsimp only at hself
    omega
  · exact h2

/-- Every exact divisor $q \in \mathrm{ExactDivisor}\,n$ satisfies $q^2 = 1$ (2-torsion law). -/
theorem unitaryExactDivisor_pow_two_eq_one {n : ℕ} (q : TauCeti.Nat.ExactDivisor n) :
    q ^ 2 = 1 :=
  Monoid.exponent_dvd_iff_forall_pow_eq_one.mp (exactDivisor_exponent_dvd_two n) q

/-- For $n > 1$, a unitary divisor $q \in \mathrm{ExactDivisor}\,n$ has group order $2$ iff
$q \neq 1$. -/
theorem unitaryExactDivisor_orderOf_eq_two_iff {n : ℕ} (hn : 1 < n)
    (q : TauCeti.Nat.ExactDivisor n) : orderOf q = 2 ↔ q ≠ 1 :=
  orderOf_eq_two_iff (exactDivisor_exponent_eq_two hn)

/-- Direct computation of `orderOf q = 2` for any nontrivial exact divisor `q ≠ 1`. -/
theorem unitaryExactDivisor_orderOf_eq_two {n : ℕ} (q : TauCeti.Nat.ExactDivisor n)
    (hq : q ≠ 1) : orderOf q = 2 := by
  rw [orderOf_eq_iff (by decide : 0 < 2)]
  refine ⟨unitaryExactDivisor_pow_two_eq_one q, fun m hm hpos ↦ ?_⟩
  have hm1 : m = 1 := by omega
  rwa [hm1, pow_one]

/-- The cyclic subgroup generated by any nontrivial `q ≠ 1` in `TauCeti.Nat.ExactDivisor n` is
`{1, q}`. -/
theorem unitaryExactDivisor_mem_zpowers_iff {n : ℕ} (q x : TauCeti.Nat.ExactDivisor n)
    (hq : q ≠ 1) : x ∈ Subgroup.zpowers q ↔ x = 1 ∨ x = q :=
  Subgroup.mem_zpowers_iff_of_orderOf_eq_two (unitaryExactDivisor_orderOf_eq_two q hq)

private theorem exactDivisor_isKleinFour_of_card_two {n : ℕ} (hn : n ≠ 0)
    (hcard : n.primeFactors.card = 2) : IsKleinFour (TauCeti.Nat.ExactDivisor n) where
  card_four := by rw [unitaryExactDivisor_card_eq_two_pow hn, hcard]; rfl
  exponent_two := by
    refine exactDivisor_exponent_eq_two ?_
    by_contra hle
    have h01 : n = 1 := by omega
    subst h01; simp at hcard

/-- When `n ≠ 0` has `ω(n) = 2`, `TauCeti.Nat.ExactDivisor n` is a non-cyclic Klein four-group. -/
theorem unitaryExactDivisor_not_isCyclic_of_card_two {n : ℕ} (hn : n ≠ 0)
    (hcard : n.primeFactors.card = 2) : ¬ IsCyclic (TauCeti.Nat.ExactDivisor n) := by
  have : IsKleinFour (TauCeti.Nat.ExactDivisor n) := exactDivisor_isKleinFour_of_card_two hn hcard
  exact IsKleinFour.not_isCyclic

end BooleanLatticeAndTwoGroup

/-! ## Section 4: Concrete non-vacuity witnesses (`n = 12`, `n = 30`, `n = 36`) -/

section ConcreteWitnesses

private theorem card_primeFactors_two_three_pow {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (2 ^ a * 3 ^ b).primeFactors.card = 2 := by
  have hp : (2 ^ a * 3 ^ b).primeFactors = {2, 3} := by
    rw [Nat.primeFactors_mul (pow_ne_zero a (by decide)) (pow_ne_zero b (by decide)),
      Nat.primeFactors_pow 2 ha, Nat.primeFactors_pow 3 hb,
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    decide
  rw [hp]; decide

/-- Witness at $n = 12 = 2^2 \cdot 3$: `12.unitaryDivisors = {1, 3, 4, 12}` and
`#12.unitaryDivisors = 4 = 2^2`. -/
private theorem unitaryDivisors_twelve_witness :
    (12 : ℕ).unitaryDivisors = {1, 3, 4, 12} ∧
      (12 : ℕ).unitaryDivisors.card = 4 ∧
      (2 : ℕ) ∉ (12 : ℕ).unitaryDivisors ∧
      ArithmeticFunction.unitaryDivisorCount 12 = 4 ∧
      ArithmeticFunction.unitarySigma 1 12 = 20 ∧
      ArithmeticFunction.unitaryMoebius 12 = 1 := by
  have hset : (12 : ℕ).unitaryDivisors = {1, 3, 4, 12} := by rw [Nat.unitaryDivisors_def]; decide
  refine ⟨hset, by rw [hset]; decide, by rw [hset]; decide,
    by rw [ArithmeticFunction.unitaryDivisorCount_apply, hset]; decide,
    by rw [ArithmeticFunction.unitarySigma_apply, hset]; decide, ?_⟩
  rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 from rfl,
    ArithmeticFunction.isMultiplicative_unitaryMoebius.map_mul_of_coprime (by decide),
    ArithmeticFunction.unitaryMoebius_apply_prime_pow Nat.prime_two (by decide),
    ArithmeticFunction.unitaryMoebius_apply_prime_pow Nat.prime_three (by decide)]
  norm_num

/-- Witness at $n = 12$: $(\varphi^* \circledast \tau^*)(12) = 20 = \sigma_1^*(12)$, and
`unitarySymmDiff 4 3 = 12`, `unitarySymmDiff 4 12 = 3`. -/
private theorem unitarySymmDiff_and_convolution_twelve_witness :
    (ArithmeticFunction.unitaryTotient ⊛ ArithmeticFunction.unitaryDivisorCount) 12 = 20 ∧
      unitarySymmDiff 4 3 = 12 ∧ unitarySymmDiff 4 12 = 3 := by
  refine ⟨?_, by rw [unitarySymmDiff_def]; decide, by rw [unitarySymmDiff_def]; decide⟩
  rw [unitaryTotient_unitaryMul_divisorCount, ArithmeticFunction.unitarySigma_apply,
    Nat.unitaryDivisors_def]
  decide

/-- Witness at squarefree $n = 30 = 2 \cdot 3 \cdot 5$: `#30.unitaryDivisors = 8`,
$\varphi^*(30) = 8$, $\sigma_1^*(30) = 72$, `unitarySymmDiff 6 10 = 15`,
`unitarySymmDiff 6 15 = 10`. -/
private theorem unitaryDivisors_thirty_witness :
    (30 : ℕ).unitaryDivisors.card = 8 ∧
      ArithmeticFunction.unitaryTotient 30 = 8 ∧
      ArithmeticFunction.unitarySigma 1 30 = 72 ∧
      unitarySymmDiff 6 10 = 15 ∧ unitarySymmDiff 6 15 = 10 := by
  have hsq : Squarefree (30 : ℕ) := by
    simpa only [show (30 : ℕ) = 2 * 3 * 5 from rfl] using
      ((Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
          ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩ |>
        fun h ↦ (Nat.squarefree_mul (by decide : Nat.Coprime 6 5)).mpr
          ⟨h, Nat.prime_five.squarefree⟩)
  refine ⟨by rw [Nat.unitaryDivisors_eq_divisors_of_squarefree hsq]; decide,
    by rw [ArithmeticFunction.unitaryTotient_eq_totient_of_squarefree hsq]; decide,
    by rw [unitarySigma_eq_sigma_of_squarefree hsq, ArithmeticFunction.sigma_apply]; decide,
    by rw [unitarySymmDiff_def]; decide, by rw [unitarySymmDiff_def]; decide⟩

/-- Witness at $n = 36 = 2^2 \cdot 3^2$: `36.unitaryDivisors = {1, 4, 9, 36}`,
`unitarySymmDiff 4 9 = 36`, `unitarySymmDiff 4 36 = 9`, `unitarySymmDiff 4 4 = 1`. -/
private theorem unitaryDivisors_thirtySix_witness :
    (36 : ℕ).unitaryDivisors = {1, 4, 9, 36} ∧
      (36 : ℕ).unitaryDivisors.card = 4 ∧
      ArithmeticFunction.unitaryTotient 36 = 24 ∧
      ArithmeticFunction.unitarySigma 1 36 = 50 ∧
      unitarySymmDiff 4 9 = 36 ∧ unitarySymmDiff 4 36 = 9 ∧ unitarySymmDiff 4 4 = 1 := by
  have hset : (36 : ℕ).unitaryDivisors = {1, 4, 9, 36} := by rw [Nat.unitaryDivisors_def]; decide
  refine ⟨hset, by rw [hset]; decide, ?_,
    by rw [ArithmeticFunction.unitarySigma_apply, hset]; decide,
    by rw [unitarySymmDiff_def]; decide, by rw [unitarySymmDiff_def]; decide,
    by rw [unitarySymmDiff_def]; decide⟩
  rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 from by norm_num,
    ArithmeticFunction.isMultiplicative_unitaryTotient.map_mul_of_coprime (by decide),
    ArithmeticFunction.unitaryTotient_apply_prime_pow Nat.prime_two (by decide),
    ArithmeticFunction.unitaryTotient_apply_prime_pow Nat.prime_three (by decide)]
  norm_num

/-- `TauCeti.Nat.ExactDivisor 12` and `TauCeti.Nat.ExactDivisor 36` are non-cyclic Klein
four-groups. -/
theorem unitaryExactDivisor_twelve_thirtySix_not_isCyclic :
    ¬ IsCyclic (TauCeti.Nat.ExactDivisor 12) ∧ ¬ IsCyclic (TauCeti.Nat.ExactDivisor 36) :=
  ⟨unitaryExactDivisor_not_isCyclic_of_card_two (by decide)
      (by simpa using card_primeFactors_two_three_pow (a := 2) (b := 1) (by decide) (by decide)),
    unitaryExactDivisor_not_isCyclic_of_card_two (by decide)
      (by simpa using card_primeFactors_two_three_pow (a := 2) (b := 2) (by decide) (by decide))⟩

/-- Algebraic non-vacuity witness: `unitaryInv` of `unitaryTotient` over `ℤ` evaluates to `6`
at `12`, and `ζ` is a unit in `ArithmeticFunction.UnitaryAlgebra ℤ`. -/
private theorem unitaryInv_and_unit_witness :
    unitaryInv (ArithmeticFunction.unitaryTotient : ArithmeticFunction ℤ) 12 = 6 ∧
      IsUnit (ArithmeticFunction.UnitaryAlgebra.of (ζ : ArithmeticFunction ℤ)) := by
  refine ⟨?_, unitaryInv_isUnit ArithmeticFunction.isMultiplicative_zeta.natCast⟩
  rw [unitaryInv_apply, ArithmeticFunction.natCoe_apply, ArithmeticFunction.unitaryTotient_twelve,
    show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 from rfl,
    ArithmeticFunction.isMultiplicative_unitaryMoebius.map_mul_of_coprime (by decide),
    ArithmeticFunction.unitaryMoebius_apply_prime_pow Nat.prime_two (by decide),
    ArithmeticFunction.unitaryMoebius_apply_prime_pow Nat.prime_three (by decide)]
  norm_num

end ConcreteWitnesses

end PaperLib.NumberTheory.DirichletLogLatticeRepInterop
