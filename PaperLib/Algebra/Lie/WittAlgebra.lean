module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Algebra.Polynomial.Laurent.Derivative

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.AdjoinRoot

/-!
# Witt Algebras of Polynomial and Laurent Polynomial Derivations

This module develops the algebraic structure of the two-sided Witt algebra
`Derivation k k[T;T⁻¹] k[T;T⁻¹]` and the one-sided Witt algebra
`Derivation k k[X] k[X]` over a commutative ring or field `k`:

1. **Two-sided Witt generators**:
   the standard generators `LaurentPolynomial.wittGen k n = T (n + 1) • derivative' k` on
   `k[T;T⁻¹]` and their commutation relation
   `⁅wittGen k n, wittGen k m⁆ = (m - n) • wittGen k (n + m)`.
2. **One-sided Witt algebra and polynomial vector fields**:
   the `k`-linear equivalence `Polynomial.vecFieldEquiv : k[X] ≃ₗ[k] Derivation k k[X] k[X]`
   sending `f ↦ f • derivative'`, the Lie bracket formula
   `⁅vecField f, vecField g⁆ = vecField (f * derivative g - derivative f * g)`, and the injective
   Lie algebra embedding `Polynomial.toLaurentWitt` into `Derivation k k[T;T⁻¹] k[T;T⁻¹]`.
3. **Standard and shifted Witt generators**:
   the monomial basis `Polynomial.wittGenBasis` (`e_n = X^{n+1} ∂` for `n ≥ -1`), the shifted
   generators `Polynomial.wittGenAt` (`e_n(x) = (X - C x)^{n+1} ∂`), and the translation Lie
   automorphism `Polynomial.wittShiftLieEquiv`.
4. **Polynomial ideal Lie subalgebras and codimension**:
   the subalgebras `Polynomial.wittSubalgebra f = {v | f ∣ v X}`, the filtration subalgebras
   `Polynomial.wittGe k n` and positive Witt algebra `Polynomial.posWitt k`, and over a field `k`
   the quotient dimension formula `finrank = f.natDegree` and infinite-dimensionality of
   `wittSubalgebra f` for `f ≠ 0`.
5. **Standard `ℤ`-grading, Witt degree, and enveloping-algebra conjecture**:
   the weight-space decomposition `Polynomial.instDecompositionWittWeightSpace`, homogeneous
   subalgebra characterization, top-degree valuation `Polynomial.wittDegree` with bracket degree
   additivity in characteristic zero, and the Sierra--Walton enveloping-algebra conjecture
   `Polynomial.WittSubalgebraNoetherianConjecture` under standard Lean axioms.

## Main declarations

* `LaurentPolynomial.wittGen`, `LaurentPolynomial.wittGen_lie`: standard generators of the
  two-sided Witt algebra and their Lie bracket.
* `Polynomial.vecField`, `Polynomial.vecFieldEquiv`, `Polynomial.vecField_lie`: polynomial vector
  fields on `k[X]` and their Lie bracket.
* `Polynomial.toLaurentWitt`, `Polynomial.toLaurentWitt_injective`: injective Lie algebra
  homomorphism from the one-sided Witt algebra to the two-sided Witt algebra.
* `Polynomial.wittGen`, `Polynomial.wittGenBasis`, `Polynomial.wittGenAt`,
  `Polynomial.wittShiftLieEquiv`: standard and shifted Witt generators and shift Lie automorphism.
* `Polynomial.wittSubalgebra`, `Polynomial.wittGe`, `Polynomial.posWitt`,
  `Polynomial.finrank_quotient_wittSubalgebra`, `Polynomial.not_finiteDimensional_wittSubalgebra`:
  ideal-divisibility Lie subalgebras of `Derivation k k[X] k[X]` and their dimension properties.
* `Polynomial.wittWeightSpace`, `Polynomial.instDecompositionWittWeightSpace`,
  `Polynomial.isHomogeneous_wittWeightSpace_iff`, `Polynomial.wittDegree`,
  `Polynomial.wittDegree_lie`: standard `ℤ`-grading and Witt degree.
* `Polynomial.WittSubalgebraNoetherianConjecture`: conjecture of Sierra and Walton characterizing
  Noetherianity of universal enveloping algebras of Lie subalgebras of `Derivation k k[X] k[X]`.
-/

public section

open scoped DirectSum Polynomial LaurentPolynomial

universe u

namespace LaurentPolynomial

section CommRing

variable (k : Type u) [CommRing k]

private lemma smul_derivative'_lie (p q : k[T;T⁻¹]) :
    ⁅p • LaurentPolynomial.derivative' k, q • LaurentPolynomial.derivative' k⁆ =
      (p * derivative q - derivative p * q) • LaurentPolynomial.derivative' k := by
  ext f
  simp only [Derivation.commutator_apply, smul_apply, smul_eq_mul,
    derivative'_apply, derivative_mul]
  ring_nf

/-- The `n`-th Witt generator `e_n = T^{n+1} d/dT` in the two-sided Witt algebra
`Derivation k k[T;T⁻¹] k[T;T⁻¹]`. -/
noncomputable def wittGen (n : ℤ) : Derivation k k[T;T⁻¹] k[T;T⁻¹] :=
  (T (n + 1) : k[T;T⁻¹]) • LaurentPolynomial.derivative' k

theorem wittGen_def (n : ℤ) :
    wittGen k n = (T (n + 1) : k[T;T⁻¹]) • LaurentPolynomial.derivative' k := by
  rfl

@[grind =]
theorem wittGen_apply (n : ℤ) (f : k[T;T⁻¹]) :
    wittGen k n f = T (n + 1) * derivative f := by
  simp [wittGen]

@[simp, grind =]
theorem wittGen_apply_T (n m : ℤ) :
    wittGen k n (T m) = (m : k[T;T⁻¹]) * T (n + m) := by
  rw [wittGen_apply, derivative_T]
  calc
    T (n + 1) * ((m : k[T;T⁻¹]) * T (m - 1))
      = (m : k[T;T⁻¹]) * (T (n + 1) * T (m - 1)) := by ring
    _ = (m : k[T;T⁻¹]) * T ((n + 1) + (m - 1)) := by rw [← T_add]
    _ = (m : k[T;T⁻¹]) * T (n + m) := by congr 2; omega

/-- The Witt commutation relation `⁅e_n, e_m⁆ = (m - n) • e_{n+m}` on `k[T;T⁻¹]`. -/
@[simp, grind =]
theorem wittGen_lie (n m : ℤ) :
    ⁅wittGen k n, wittGen k m⁆ = (m - n : ℤ) • wittGen k (n + m) := by
  rw [wittGen_def, wittGen_def, wittGen_def, smul_derivative'_lie]
  apply Derivation.ext
  intro f
  simp only [smul_apply, smul_eq_mul, derivative'_apply, derivative_T, zsmul_eq_mul]
  have h1 : (T (n + 1) : k[T;T⁻¹]) * T ((m + 1) - 1) = T (n + m + 1) := by
    rw [← T_add]; congr 1; omega
  have h2 : (T ((n + 1) - 1) : k[T;T⁻¹]) * T (m + 1) = T (n + m + 1) := by
    rw [← T_add]; congr 1; omega
  calc
    (T (n + 1) * (((m + 1 : ℤ) : k[T;T⁻¹]) * T ((m + 1) - 1)) -
        (((n + 1 : ℤ) : k[T;T⁻¹]) * T ((n + 1) - 1)) * T (m + 1)) * derivative f
      = (((m + 1 : ℤ) : k[T;T⁻¹]) * (T (n + 1) * T ((m + 1) - 1)) -
          ((n + 1 : ℤ) : k[T;T⁻¹]) * (T ((n + 1) - 1) * T (m + 1))) * derivative f := by ring
    _ = (((m + 1 : ℤ) : k[T;T⁻¹]) * T (n + m + 1) -
          ((n + 1 : ℤ) : k[T;T⁻¹]) * T (n + m + 1)) * derivative f := by rw [h1, h2]
    _ = ((m - n : ℤ) : k[T;T⁻¹]) * (T (n + m + 1) * derivative f) := by push_cast; ring

end CommRing

end LaurentPolynomial

namespace Polynomial

section VecField

variable {k : Type u} [CommRing k]

/-- The polynomial derivation `f • d/dX` in the one-sided Witt algebra
`Derivation k k[X] k[X]`. -/
noncomputable def vecField (f : k[X]) : Derivation k k[X] k[X] :=
  f • Polynomial.derivative'

theorem vecField_def (f : k[X]) : vecField f = f • Polynomial.derivative' := by
  rfl

@[simp, grind =]
theorem vecField_apply (f g : k[X]) : vecField f g = f * derivative g := by
  rfl

@[grind =]
theorem vecField_X (f : k[X]) : vecField f X = f := by
  simp [vecField_apply]

@[simp]
theorem vecField_zero : vecField (0 : k[X]) = 0 := by
  ext g
  simp

theorem vecField_add (f g : k[X]) : vecField (f + g) = vecField f + vecField g :=
  add_smul f g Polynomial.derivative'

theorem vecField_sub (f g : k[X]) : vecField (f - g) = vecField f - vecField g :=
  sub_smul f g Polynomial.derivative'

theorem vecField_neg (f : k[X]) : vecField (-f) = -vecField f :=
  neg_smul f Polynomial.derivative'

theorem vecField_smul (c : k) (f : k[X]) : vecField (c • f) = c • vecField f :=
  smul_assoc c f Polynomial.derivative'

@[simp, grind =]
theorem vecField_apply_X (v : Derivation k k[X] k[X]) : vecField (v X) = v :=
  Polynomial.derivation_ext (by simp)

end VecField

section VecFieldEquiv

/-- The canonical `k`-linear isomorphism `k[X] ≃ₗ[k] Derivation k k[X] k[X]` sending
`f` to `f • d/dX` and a derivation `v` to `v X`. -/
noncomputable def vecFieldEquiv (k : Type u) [CommRing k] :
    k[X] ≃ₗ[k] Derivation k k[X] k[X] where
  toFun := vecField
  map_add' := vecField_add
  map_smul' := vecField_smul
  invFun v := v X
  left_inv := vecField_X
  right_inv := vecField_apply_X

@[simp, grind =]
theorem vecFieldEquiv_apply (k : Type u) [CommRing k] (f : k[X]) :
    vecFieldEquiv k f = vecField f := by
  rfl

@[simp, grind =]
theorem vecFieldEquiv_symm_apply (k : Type u) [CommRing k] (v : Derivation k k[X] k[X]) :
    (vecFieldEquiv k).symm v = v X := by
  rfl

/-- Constructing a polynomial vector field from its coefficient polynomial is injective. -/
theorem vecField_injective {k : Type u} [CommRing k] :
    Function.Injective (vecField (k := k)) :=
  (vecFieldEquiv k).injective

@[simp]
theorem vecField_eq_zero_iff {k : Type u} [CommRing k] {f : k[X]} :
    vecField f = 0 ↔ f = 0 :=
  (vecFieldEquiv k).map_eq_zero_iff

/-- The Lie bracket of polynomial vector fields satisfies
`⁅f ∂, g ∂⁆ = (f g' - f' g) ∂`. -/
@[simp, grind =]
theorem vecField_lie {k : Type u} [CommRing k] (f g : k[X]) :
    ⁅vecField f, vecField g⁆ = vecField (f * derivative g - derivative f * g) := by
  apply Polynomial.derivation_ext
  rw [Derivation.commutator_apply, vecField_X, vecField_X, vecField_X,
    vecField_apply, vecField_apply]
  ring

/-- The canonical Lie algebra embedding of the one-sided Witt algebra
`Derivation k k[X] k[X]` into the two-sided Witt algebra `Derivation k k[T;T⁻¹] k[T;T⁻¹]`. -/
noncomputable def toLaurentWitt (k : Type u) [CommRing k] :
    Derivation k k[X] k[X] →ₗ⁅k⁆ Derivation k k[T;T⁻¹] k[T;T⁻¹] where
  toFun v := (toLaurent (v X) : k[T;T⁻¹]) • LaurentPolynomial.derivative' k
  map_add' u v := by
    change (toLaurent (u X + v X) : k[T;T⁻¹]) • LaurentPolynomial.derivative' k = _
    rw [map_add, add_smul]
  map_smul' c v := by
    change (toLaurent (c • v X) : k[T;T⁻¹]) • LaurentPolynomial.derivative' k = _
    rw [Polynomial.smul_eq_C_mul, toLaurent_C_mul_eq, ← LaurentPolynomial.smul_eq_C_mul,
      smul_assoc]
    rfl
  map_lie' {u v} := by
    have hu : u = vecField (u X) := (vecField_apply_X u).symm
    have hv : v = vecField (v X) := (vecField_apply_X v).symm
    have huv : ⁅u, v⁆ X = u X * derivative (v X) - derivative (u X) * v X := by
      conv_lhs => rw [hu, hv, vecField_lie, vecField_X]
    change (toLaurent (⁅u, v⁆ X) : k[T;T⁻¹]) • LaurentPolynomial.derivative' k =
      ⁅(toLaurent (u X) : k[T;T⁻¹]) • LaurentPolynomial.derivative' k,
        (toLaurent (v X) : k[T;T⁻¹]) • LaurentPolynomial.derivative' k⁆
    ext h
    simp only [huv, map_sub, map_mul, ← LaurentPolynomial.derivative_toLaurent,
      Derivation.commutator_apply, smul_apply, smul_eq_mul,
      LaurentPolynomial.derivative'_apply, LaurentPolynomial.derivative_mul]
    ring_nf

@[simp, grind =]
theorem toLaurentWitt_apply (k : Type u) [CommRing k]
    (v : Derivation k k[X] k[X]) (g : k[T;T⁻¹]) :
    toLaurentWitt k v g = toLaurent (v X) * LaurentPolynomial.derivative g := by
  simp [toLaurentWitt]

@[simp, grind =]
theorem toLaurentWitt_vecField (k : Type u) [CommRing k] (f : k[X]) :
    toLaurentWitt k (vecField f) =
      (toLaurent f : k[T;T⁻¹]) • LaurentPolynomial.derivative' k := by
  ext g
  simp [toLaurentWitt_apply]

/-- The Lie algebra homomorphism `toLaurentWitt k` is injective. -/
theorem toLaurentWitt_injective (k : Type u) [CommRing k] :
    Function.Injective (toLaurentWitt k) := by
  intro u v huv
  apply Polynomial.derivation_ext
  apply Polynomial.toLaurent_injective
  have h1 := DFunLike.congr_fun huv (LaurentPolynomial.T 1)
  simpa [toLaurentWitt_apply, LaurentPolynomial.derivative_T] using h1

end VecFieldEquiv

section WittGenerators

/-- The `n`-th standard generator `e_n = X^{n+1} d/dX` (for `n ≥ -1`, and `0` for `n < -1`)
of the one-sided Witt algebra `Derivation k k[X] k[X]`. -/
noncomputable def wittGen (k : Type u) [CommRing k] (n : ℤ) : Derivation k k[X] k[X] :=
  if -1 ≤ n then vecField (X ^ (n + 1).toNat) else 0

theorem wittGen_def (k : Type u) [CommRing k] (n : ℤ) :
    wittGen k n = if -1 ≤ n then vecField (X ^ (n + 1).toNat) else 0 := by
  rfl

theorem wittGen_of_ge_neg_one {k : Type u} [CommRing k] {n : ℤ} (hn : -1 ≤ n) :
    wittGen k n = vecField (X ^ (n + 1).toNat) :=
  ite_eq_left_iff.mpr fun h => absurd hn h

theorem wittGen_of_lt_neg_one {k : Type u} [CommRing k] {n : ℤ} (hn : n < -1) :
    wittGen k n = 0 :=
  ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hn)

@[simp, grind =]
theorem wittGen_natCast (k : Type u) [CommRing k] (m : ℕ) :
    wittGen k (m : ℤ) = vecField (X ^ (m + 1)) := by
  rw [wittGen_of_ge_neg_one (by omega)]
  congr 2

@[simp, grind =]
theorem wittGen_zero (k : Type u) [CommRing k] :
    wittGen k 0 = vecField X := by
  simpa using wittGen_natCast k 0

@[simp, grind =]
theorem wittGen_neg_one (k : Type u) [CommRing k] :
    wittGen k (-1) = vecField 1 := by
  rw [wittGen_of_ge_neg_one (le_refl _)]
  simp

/-- Under `toLaurentWitt`, the one-sided generator `wittGen k n` (`n ≥ -1`) maps to
`LaurentPolynomial.wittGen k n`. -/
theorem toLaurentWitt_wittGen {k : Type u} [CommRing k] {n : ℤ} (hn : -1 ≤ n) :
    toLaurentWitt k (wittGen k n) = LaurentPolynomial.wittGen k n := by
  rw [wittGen_of_ge_neg_one hn, toLaurentWitt_vecField, LaurentPolynomial.wittGen_def]
  rw [toLaurent_X_pow]
  have hnat : ((n + 1).toNat : ℤ) = n + 1 := Int.toNat_of_nonneg (by omega)
  rw [hnat]

/-- Commutation relation `⁅e_n, e_m⁆ = (m - n) • e_{n+m}` in the one-sided Witt algebra
for `n, m ≥ -1`. -/
theorem wittGen_lie {k : Type u} [CommRing k] {n m : ℤ} (hn : -1 ≤ n) (hm : -1 ≤ m) :
    ⁅wittGen k n, wittGen k m⁆ = (m - n : ℤ) • wittGen k (n + m) := by
  by_cases hnm : -1 ≤ n + m
  · apply toLaurentWitt_injective k
    rw [LieHom.map_lie, map_zsmul, toLaurentWitt_wittGen hn, toLaurentWitt_wittGen hm,
      toLaurentWitt_wittGen hnm, LaurentPolynomial.wittGen_lie]
  · have hn1 : n = -1 := by omega
    have hm1 : m = -1 := by omega
    subst hn1 hm1
    simp [wittGen_of_lt_neg_one]

private def wittIndexEquiv : {n : ℤ // -1 ≤ n} ≃ ℕ where
  toFun i := (i.1 + 1).toNat
  invFun m := ⟨(m : ℤ) - 1, by omega⟩
  left_inv i := by
    ext
    dsimp only
    have h : 0 ≤ i.1 + 1 := by omega
    omega
  right_inv m := by
    dsimp only
    omega

/-- The standard `k`-module basis `{e_n | n ≥ -1}` of the one-sided Witt algebra
`Derivation k k[X] k[X]`. -/
noncomputable def wittGenBasis (k : Type u) [CommRing k] :
    Module.Basis {n : ℤ // -1 ≤ n} k (Derivation k k[X] k[X]) :=
  ((Polynomial.basisMonomials k).reindex wittIndexEquiv.symm).map (vecFieldEquiv k)

@[simp, grind =]
theorem wittGenBasis_apply (k : Type u) [CommRing k] (i : {n : ℤ // -1 ≤ n}) :
    wittGenBasis k i = wittGen k i.1 := by
  simp [wittGenBasis, wittIndexEquiv, Polynomial.coe_basisMonomials,
    Polynomial.monomial_one_right_eq_X_pow, wittGen_of_ge_neg_one i.2]

private lemma basisMonomials_repr_apply {k : Type u} [CommRing k] (g : k[X]) (m : ℕ) :
    (Polynomial.basisMonomials k).repr g m = g.coeff m := by
  let φ : k[X] →ₗ[k] k := (Finsupp.lapply m).comp (Polynomial.basisMonomials k).repr.toLinearMap
  let ψ : k[X] →ₗ[k] k := Polynomial.lcoeff k m
  change φ g = ψ g
  revert g
  rw [← LinearMap.ext_iff]
  apply (Polynomial.basisMonomials k).ext
  intro r
  simp only [φ, ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
    Polynomial.lcoeff_apply]
  rw [Module.Basis.repr_self, Polynomial.coe_basisMonomials, Polynomial.coeff_monomial,
    Finsupp.single_apply]

@[simp, grind =]
theorem wittGenBasis_repr_apply (k : Type u) [CommRing k]
    (v : Derivation k k[X] k[X]) (i : {n : ℤ // -1 ≤ n}) :
    (wittGenBasis k).repr v i = (v X).coeff (i.1 + 1).toNat := by
  simp [wittGenBasis, wittIndexEquiv, basisMonomials_repr_apply]

/-- The shifted Witt generator `e_n(x) = (X - C x)^{n+1} d/dX` centered at `x ∈ k`
(for `n ≥ -1`, and `0` for `n < -1`). -/
noncomputable def wittGenAt (k : Type u) [CommRing k] (x : k) (n : ℤ) :
    Derivation k k[X] k[X] :=
  if -1 ≤ n then vecField ((X - C x) ^ (n + 1).toNat) else 0

theorem wittGenAt_def (k : Type u) [CommRing k] (x : k) (n : ℤ) :
    wittGenAt k x n = if -1 ≤ n then vecField ((X - C x) ^ (n + 1).toNat) else 0 := by
  rfl

theorem wittGenAt_of_ge_neg_one {k : Type u} [CommRing k] {x : k} {n : ℤ} (hn : -1 ≤ n) :
    wittGenAt k x n = vecField ((X - C x) ^ (n + 1).toNat) :=
  ite_eq_left_iff.mpr fun h => absurd hn h

@[simp, grind =]
theorem wittGenAt_zero (k : Type u) [CommRing k] (n : ℤ) :
    wittGenAt k 0 n = wittGen k n := by
  simp [wittGenAt, wittGen]

private lemma comp_X_sub_C_comp_X_add_C {k : Type u} [CommRing k] (x : k) (f : k[X]) :
    (f.comp (X - C x)).comp (X + C x) = f := by
  rw [Polynomial.comp_assoc]
  have h : (X - C x).comp (X + C x) = (X : k[X]) := by
    simp [sub_comp]
  rw [h, Polynomial.comp_X]

private lemma comp_X_add_C_comp_X_sub_C {k : Type u} [CommRing k] (x : k) (f : k[X]) :
    (f.comp (X + C x)).comp (X - C x) = f := by
  rw [Polynomial.comp_assoc]
  have h : (X + C x).comp (X - C x) = (X : k[X]) := by
    simp [add_comp]
  rw [h, Polynomial.comp_X]

/-- The Lie algebra automorphism of `Derivation k k[X] k[X]` induced by the affine shift
`X ↦ X - C x`, sending `f(X) ∂` to `f(X - x) ∂`. -/
noncomputable def wittShiftLieEquiv (k : Type u) [CommRing k] (x : k) :
    Derivation k k[X] k[X] ≃ₗ⁅k⁆ Derivation k k[X] k[X] where
  toFun v := vecField ((v X).comp (X - C x))
  invFun v := vecField ((v X).comp (X + C x))
  left_inv v := by
    simp [comp_X_sub_C_comp_X_add_C]
  right_inv v := by
    simp [comp_X_add_C_comp_X_sub_C]
  map_add' u v := by
    change vecField ((u X + v X).comp (X - C x)) = _
    rw [Polynomial.add_comp, vecField_add]
  map_smul' c v := by
    change vecField ((c • v X).comp (X - C x)) = _
    rw [Polynomial.smul_comp, vecField_smul]
    rfl
  map_lie' {u v} := by
    have hu : u = vecField (u X) := (vecField_apply_X u).symm
    have hv : v = vecField (v X) := (vecField_apply_X v).symm
    have huv : ⁅u, v⁆ X = u X * derivative (v X) - derivative (u X) * v X := by
      conv_lhs => rw [hu, hv, vecField_lie, vecField_X]
    have hder : ∀ f : k[X], derivative (f.comp (X - C x)) = (derivative f).comp (X - C x) := by
      intro f
      rw [Polynomial.derivative_comp]
      simp
    simp only [huv, vecField_lie, Polynomial.sub_comp, Polynomial.mul_comp, hder]

@[simp, grind =]
theorem wittShiftLieEquiv_apply (k : Type u) [CommRing k] (x : k)
    (v : Derivation k k[X] k[X]) :
    wittShiftLieEquiv k x v = vecField ((v X).comp (X - C x)) := by
  rfl

@[simp, grind =]
theorem wittShiftLieEquiv_symm_apply (k : Type u) [CommRing k] (x : k)
    (v : Derivation k k[X] k[X]) :
    (wittShiftLieEquiv k x).symm v = vecField ((v X).comp (X + C x)) := by
  rfl

/-- The shift Lie automorphism sends the standard generator `wittGen k n` to the shifted
generator `wittGenAt k x n`. -/
@[grind =]
theorem wittShiftLieEquiv_wittGen (k : Type u) [CommRing k] (x : k) (n : ℤ) :
    wittShiftLieEquiv k x (wittGen k n) = wittGenAt k x n := by
  by_cases hn : -1 ≤ n
  · rw [wittGen_of_ge_neg_one hn, wittGenAt_of_ge_neg_one hn, wittShiftLieEquiv_apply,
      vecField_X, Polynomial.X_pow_comp]
  · have hlt : n < -1 := not_le.mp hn
    rw [wittGen_of_lt_neg_one hlt, map_zero, wittGenAt_def,
      ite_eq_right_iff.mpr fun h => absurd h hn]

/-- Commutation relation `⁅e_n(x), e_m(x)⁆ = (m - n) • e_{n+m}(x)` for the shifted Witt
generators (`n, m ≥ -1`). -/
theorem wittGenAt_lie {k : Type u} [CommRing k] {x : k} {n m : ℤ}
    (hn : -1 ≤ n) (hm : -1 ≤ m) :
    ⁅wittGenAt k x n, wittGenAt k x m⁆ = (m - n : ℤ) • wittGenAt k x (n + m) := by
  rw [← wittShiftLieEquiv_wittGen k x n, ← wittShiftLieEquiv_wittGen k x m,
    ← wittShiftLieEquiv_wittGen k x (n + m), ← LieEquiv.map_lie, wittGen_lie hn hm, map_zsmul]

end WittGenerators

section WittSubalgebra

/-- The Lie subalgebra `W_{≥ -1}(f) = k[X] f ∂ = {v | f ∣ v X}` of polynomial vector fields
vanishing along the principal ideal `(f)`. -/
def wittSubalgebra {k : Type u} [CommRing k] (f : k[X]) :
    LieSubalgebra k (Derivation k k[X] k[X]) where
  carrier := {v | f ∣ v X}
  zero_mem' := by simp
  add_mem' {u v} hu hv := dvd_add hu hv
  smul_mem' c {v} hv := by
    change f ∣ c • v X
    rw [Polynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right hv (C c)
  lie_mem' {u v} hu hv := by
    have hlie : ⁅u, v⁆ X = u X * derivative (v X) - derivative (u X) * v X := by
      conv_lhs => rw [← vecField_apply_X u, ← vecField_apply_X v, vecField_lie, vecField_X]
    change f ∣ ⁅u, v⁆ X
    rw [hlie]
    exact dvd_sub (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_right hv _)

@[simp, grind =]
theorem mem_wittSubalgebra_iff {k : Type u} [CommRing k] {f : k[X]}
    {v : Derivation k k[X] k[X]} :
    v ∈ wittSubalgebra f ↔ f ∣ v X :=
  Iff.rfl

@[grind =]
theorem vecField_mem_wittSubalgebra_iff {k : Type u} [CommRing k] {f g : k[X]} :
    vecField g ∈ wittSubalgebra f ↔ f ∣ g := by
  simp

@[simp]
theorem wittSubalgebra_one {k : Type u} [CommRing k] :
    wittSubalgebra (1 : k[X]) = ⊤ := by
  ext v
  simp

@[simp]
theorem wittSubalgebra_zero {k : Type u} [CommRing k] :
    wittSubalgebra (0 : k[X]) = ⊥ := by
  ext v
  simp only [mem_wittSubalgebra_iff, zero_dvd_iff, LieSubalgebra.mem_bot]
  exact ⟨fun h => Polynomial.derivation_ext (by simp [h]), fun h => by simp [h]⟩

/-- Divisibility reverses inclusion on polynomial Witt subalgebras: if `f ∣ g`, then
`wittSubalgebra g ≤ wittSubalgebra f`. -/
theorem wittSubalgebra_dvd_antitone {k : Type u} [CommRing k] {f g : k[X]} (h : f ∣ g) :
    wittSubalgebra g ≤ wittSubalgebra f :=
  fun _ hv => dvd_trans h hv

private noncomputable def quotientWittSubalgebraEquiv {k : Type u} [CommRing k] (f : k[X]) :
    (Derivation k k[X] k[X] ⧸ (wittSubalgebra f).toSubmodule) ≃ₗ[k] AdjoinRoot f := by
  let φ : Derivation k k[X] k[X] →ₗ[k] AdjoinRoot f :=
    (AdjoinRoot.mkₐ f).toLinearMap.comp (vecFieldEquiv k).symm.toLinearMap
  have hker : (wittSubalgebra f).toSubmodule = LinearMap.ker φ := by
    ext v
    simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearEquiv.coe_coe, vecFieldEquiv_symm_apply, LieSubalgebra.mem_toSubmodule,
      mem_wittSubalgebra_iff]
    have hmk : AdjoinRoot.mkₐ f (v X) = AdjoinRoot.mk f (v X) :=
      DFunLike.congr_fun (AdjoinRoot.mkₐ_toRingHom (f := f)) (v X)
    rw [hmk, AdjoinRoot.mk_eq_zero]
  have hsurj : Function.Surjective φ :=
    AdjoinRoot.mk_surjective.comp (vecFieldEquiv k).symm.surjective
  exact (Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective hsurj)

/-- Over a field `k`, the quotient of `Derivation k k[X] k[X]` by `wittSubalgebra f`
(`f ≠ 0`) has dimension `f.natDegree`. -/
theorem finrank_quotient_wittSubalgebra {k : Type u} [Field k] {f : k[X]} (hf : f ≠ 0) :
    Module.finrank k (Derivation k k[X] k[X] ⧸ (wittSubalgebra f).toSubmodule) = f.natDegree := by
  rw [(quotientWittSubalgebraEquiv f).finrank_eq,
    Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux hf), Fintype.card_fin]

/-- Over a field `k`, `wittSubalgebra f` has finite codimension in `Derivation k k[X] k[X]`
whenever `f ≠ 0`. -/
theorem finiteDimensional_quotient_wittSubalgebra {k : Type u} [Field k] {f : k[X]}
    (hf : f ≠ 0) :
    FiniteDimensional k (Derivation k k[X] k[X] ⧸ (wittSubalgebra f).toSubmodule) := by
  have _ : FiniteDimensional k (AdjoinRoot f) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasisAux hf)
  exact Module.Finite.equiv (quotientWittSubalgebraEquiv f).symm

private noncomputable def wittSubalgebraLinearMap {k : Type u} [CommRing k] (f : k[X]) :
    k[X] →ₗ[k] wittSubalgebra f where
  toFun g := ⟨vecField (f * g), vecField_mem_wittSubalgebra_iff.mpr (dvd_mul_right f g)⟩
  map_add' g₁ g₂ := by
    ext1
    change vecField (f * (g₁ + g₂)) = vecField (f * g₁) + vecField (f * g₂)
    rw [mul_add, vecField_add]
  map_smul' c g := by
    ext1
    change vecField (f * (c • g)) = c • vecField (f * g)
    rw [mul_smul_comm, vecField_smul]

private noncomputable def wittSubalgebraLinearEquiv {k : Type u} [Field k] {f : k[X]}
    (hf : f ≠ 0) : k[X] ≃ₗ[k] wittSubalgebra f :=
  LinearEquiv.ofBijective (wittSubalgebraLinearMap f)
    ⟨fun g₁ g₂ h => mul_left_cancel₀ hf (vecField_injective (congrArg Subtype.val h)),
      fun ⟨v, hv⟩ => by
        rcases hv with ⟨g, hg⟩
        exact ⟨g, Subtype.ext (by simp [wittSubalgebraLinearMap, ← hg])⟩⟩

/-- Over a field `k`, `wittSubalgebra f` is infinite-dimensional for every nonzero polynomial
`f ≠ 0`. -/
theorem not_finiteDimensional_wittSubalgebra {k : Type u} [Field k] {f : k[X]} (hf : f ≠ 0) :
    ¬ FiniteDimensional k (wittSubalgebra f) := by
  intro hfin
  have hpoly : FiniteDimensional k k[X] :=
    Module.Finite.equiv (wittSubalgebraLinearEquiv hf).symm
  exact Polynomial.not_finite hpoly

/-- Over a field `k`, the one-sided Witt algebra `Derivation k k[X] k[X]` is
infinite-dimensional. -/
theorem not_finiteDimensional_oneSidedWitt (k : Type u) [Field k] :
    ¬ FiniteDimensional k (Derivation k k[X] k[X]) := by
  intro hfin
  exact not_finiteDimensional_wittSubalgebra (k := k) one_ne_zero inferInstance

/-- The standard filtration subalgebra `W_{≥ n} = W_{≥ -1}(X^{n+1})` spanned by
`{e_m | m ≥ n}`. -/
noncomputable def wittGe (k : Type u) [CommRing k] (n : ℕ) :
    LieSubalgebra k (Derivation k k[X] k[X]) :=
  wittSubalgebra (X ^ (n + 1))

theorem wittGe_def (k : Type u) [CommRing k] (n : ℕ) :
    wittGe k n = wittSubalgebra (X ^ (n + 1)) := by
  rfl

@[simp, grind =]
theorem mem_wittGe_iff {k : Type u} [CommRing k] {n : ℕ} {v : Derivation k k[X] k[X]} :
    v ∈ wittGe k n ↔ X ^ (n + 1) ∣ v X :=
  Iff.rfl

/-- Every Witt generator `e_m` with `(n : ℤ) ≤ m` belongs to `wittGe k n`. -/
theorem wittGen_mem_wittGe {k : Type u} [CommRing k] {n : ℕ} {m : ℤ} (hm : (n : ℤ) ≤ m) :
    wittGen k m ∈ wittGe k n := by
  rw [mem_wittGe_iff, wittGen_of_ge_neg_one (by omega), vecField_X]
  exact pow_dvd_pow X (by omega)

/-- The positive Witt algebra `W_+ = W_{≥ 1} = X^2 k[X] ∂`. -/
noncomputable def posWitt (k : Type u) [CommRing k] :
    LieSubalgebra k (Derivation k k[X] k[X]) :=
  wittGe k 1

theorem posWitt_def (k : Type u) [CommRing k] : posWitt k = wittGe k 1 := by
  rfl

@[simp, grind =]
theorem mem_posWitt_iff {k : Type u} [CommRing k] {v : Derivation k k[X] k[X]} :
    v ∈ posWitt k ↔ X ^ 2 ∣ v X :=
  Iff.rfl

theorem wittGen_mem_posWitt {k : Type u} [CommRing k] {m : ℤ} (hm : 1 ≤ m) :
    wittGen k m ∈ posWitt k :=
  wittGen_mem_wittGe (n := 1) hm

end WittSubalgebra

section GradingAndDegree

/-- The `n`-th weight space of the standard `ℤ`-grading on `Derivation k k[X] k[X]`, equal to
`k · e_n` for `n ≥ -1` and `⊥` for `n < -1`. -/
noncomputable def wittWeightSpace (k : Type u) [CommRing k] (n : ℤ) :
    Submodule k (Derivation k k[X] k[X]) :=
  if -1 ≤ n then Submodule.span k {wittGen k n} else ⊥

theorem wittWeightSpace_def (k : Type u) [CommRing k] (n : ℤ) :
    wittWeightSpace k n = if -1 ≤ n then Submodule.span k {wittGen k n} else ⊥ := by
  rfl

theorem wittWeightSpace_of_ge_neg_one {k : Type u} [CommRing k] {n : ℤ} (hn : -1 ≤ n) :
    wittWeightSpace k n = Submodule.span k {wittGen k n} :=
  ite_eq_left_iff.mpr fun h => absurd hn h

theorem wittWeightSpace_of_lt_neg_one {k : Type u} [CommRing k] {n : ℤ} (hn : n < -1) :
    wittWeightSpace k n = ⊥ :=
  ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hn)

theorem wittGen_mem_wittWeightSpace {k : Type u} [CommRing k] (n : ℤ) :
    wittGen k n ∈ wittWeightSpace k n := by
  by_cases hn : -1 ≤ n
  · rw [wittWeightSpace_of_ge_neg_one hn]
    exact Submodule.mem_span_singleton_self (wittGen k n)
  · rw [wittWeightSpace_of_lt_neg_one (not_le.mp hn), wittGen_of_lt_neg_one (not_le.mp hn)]
    exact Submodule.zero_mem ⊥

/-- Internal `ℤ`-graded module decomposition of `Derivation k k[X] k[X]` into its 1-dimensional
weight spaces `wittWeightSpace k n` (`n ≥ -1`). -/
noncomputable instance instDecompositionWittWeightSpace (k : Type u) [CommRing k] :
    DirectSum.Decomposition (wittWeightSpace k) :=
  DirectSum.Decomposition.ofLinearMap (wittWeightSpace k)
    ((wittGenBasis k).constr k fun i =>
      DirectSum.lof k ℤ (fun m => ↥(wittWeightSpace k m)) i.1
        ⟨wittGen k i.1, wittGen_mem_wittWeightSpace i.1⟩)
    (by
      apply (wittGenBasis k).ext
      intro i
      rw [LinearMap.comp_apply, Module.Basis.constr_basis, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply, wittGenBasis_apply])
    (by
      apply DirectSum.linearMap_ext
      intro n
      apply LinearMap.ext
      rintro ⟨v, hv⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.coeLinearMap_lof]
      have hv' : v ∈ wittWeightSpace k n := hv
      by_cases hn : -1 ≤ n
      · rw [wittWeightSpace_of_ge_neg_one hn, Submodule.mem_span_singleton] at hv'
        rcases hv' with ⟨c, rfl⟩
        have hval : (⟨c • wittGen k n, hv⟩ : wittWeightSpace k n) =
            c • ⟨wittGen k n, wittGen_mem_wittWeightSpace n⟩ := rfl
        rw [hval, map_smul, map_smul]
        congr 1
        have hgen : wittGen k n = wittGenBasis k ⟨n, hn⟩ := (wittGenBasis_apply k ⟨n, hn⟩).symm
        conv_lhs => rw [hgen, Module.Basis.constr_basis]
      · rw [wittWeightSpace_of_lt_neg_one (not_le.mp hn), Submodule.mem_bot] at hv'
        subst hv'
        have hz : (⟨(0 : Derivation k k[X] k[X]), hv⟩ : wittWeightSpace k n) = 0 := rfl
        rw [hz, map_zero, map_zero])

@[simp]
theorem coe_decompose_wittWeightSpace (k : Type u) [CommRing k]
    (v : Derivation k k[X] k[X]) (n : ℤ) :
    (DirectSum.decompose (wittWeightSpace k) v n : Derivation k k[X] k[X]) =
      if -1 ≤ n then (v X).coeff (n + 1).toNat • wittGen k n else 0 := by
  let dmap : Derivation k k[X] k[X] →ₗ[k] ⨁ m : ℤ, wittWeightSpace k m :=
    (wittGenBasis k).constr k fun i =>
      DirectSum.lof k ℤ (fun m => ↥(wittWeightSpace k m)) i.1
        ⟨wittGen k i.1, wittGen_mem_wittWeightSpace i.1⟩
  have hlin : ∀ u : Derivation k k[X] k[X],
      DirectSum.decompose (wittWeightSpace k) u = dmap u :=
    fun _ => rfl
  rw [hlin]
  let φ : Derivation k k[X] k[X] →ₗ[k] Derivation k k[X] k[X] :=
    { toFun := fun u => (dmap u n : Derivation k k[X] k[X])
      map_add' := fun u₁ u₂ => by simp
      map_smul' := fun c u => by simp [DirectSum.smul_apply] }
  let ψ : Derivation k k[X] k[X] →ₗ[k] Derivation k k[X] k[X] :=
    { toFun := fun u => if -1 ≤ n then (u X).coeff (n + 1).toNat • wittGen k n else 0
      map_add' := fun u₁ u₂ => by
        by_cases hn : -1 ≤ n
        · simp [hn, add_smul]
        · simp [hn]
      map_smul' := fun c u => by
        by_cases hn : -1 ≤ n
        · simp [hn, mul_smul]
        · simp [hn] }
  change φ v = ψ v
  revert v
  rw [← LinearMap.ext_iff]
  apply (wittGenBasis k).ext
  intro i
  simp only [φ, ψ, dmap, LinearMap.coe_mk, AddHom.coe_mk, Module.Basis.constr_basis]
  by_cases hn : -1 ≤ n
  · rw [ite_eq_left_iff.mpr fun h => absurd hn h]
    by_cases hin : i.1 = n
    · subst hin
      simp [DirectSum.lof_eq_of, DirectSum.of_eq_same, wittGen_of_ge_neg_one i.2]
    · have hne_nat : (i.1 + 1).toNat ≠ (n + 1).toNat := by
        have hi2 := i.2
        omega
      simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i.1 n _ (Ne.symm hin),
        wittGen_of_ge_neg_one i.2, Polynomial.coeff_X_pow, hne_nat.symm]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hn]
    have hin : i.1 ≠ n := by
      have hi2 := i.2
      omega
    simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i.1 n _ (Ne.symm hin)]

/-- Over a field `k`, a Lie subalgebra `g` of `Derivation k k[X] k[X]` is homogeneous for the
standard `ℤ`-grading if and only if it contains `wittGen k n` whenever some `v ∈ g` has nonzero
`X^{n+1}`-coefficient. -/
theorem isHomogeneous_wittWeightSpace_iff {k : Type u} [Field k]
    (g : LieSubalgebra k (Derivation k k[X] k[X])) :
    DirectSum.SetLike.IsHomogeneous (wittWeightSpace k) g.toSubmodule ↔
      ∀ n : ℤ, -1 ≤ n → ∀ v ∈ g, (v X).coeff (n + 1).toNat ≠ 0 → wittGen k n ∈ g := by
  constructor
  · intro hhom n hn v hv hcoeff
    have hmem : (DirectSum.decompose (wittWeightSpace k) v n : Derivation k k[X] k[X]) ∈
        g.toSubmodule := hhom n hv
    rw [coe_decompose_wittWeightSpace, ite_eq_left_iff.mpr fun h => absurd hn h,
      LieSubalgebra.mem_toSubmodule] at hmem
    simpa [hcoeff] using g.smul_mem ((v X).coeff (n + 1).toNat)⁻¹ hmem
  · intro h n v hv
    rw [LieSubalgebra.mem_toSubmodule] at hv ⊢
    rw [coe_decompose_wittWeightSpace]
    by_cases hn : -1 ≤ n
    · rw [ite_eq_left_iff.mpr fun h' => absurd hn h']
      by_cases hc : (v X).coeff (n + 1).toNat = 0
      · simp [hc]
      · exact g.smul_mem _ (h n hn v hv hc)
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' hn]
      exact g.zero_mem

/-- The Witt degree `deg(v) ∈ WithBot ℤ` of a derivation `v ∈ Derivation k k[X] k[X]`, equal
to `⊥` for `v = 0` and `(v X).natDegree - 1` for `v ≠ 0`. -/
noncomputable def wittDegree {k : Type u} [CommRing k]
    (v : Derivation k k[X] k[X]) : WithBot ℤ := by
  classical
  exact if v = 0 then ⊥ else ((((v X).natDegree : ℤ) - 1 : ℤ) : WithBot ℤ)

theorem wittDegree_def {k : Type u} [CommRing k] (v : Derivation k k[X] k[X]) :
    wittDegree v =
      @ite (WithBot ℤ) (v = 0) (Classical.propDecidable _) ⊥
        ((((v X).natDegree : ℤ) - 1 : ℤ) : WithBot ℤ) := by
  rfl

@[simp, grind =]
theorem wittDegree_zero {k : Type u} [CommRing k] :
    wittDegree (0 : Derivation k k[X] k[X]) = ⊥ := by
  simp [wittDegree]

theorem wittDegree_of_ne_zero {k : Type u} [CommRing k] {v : Derivation k k[X] k[X]}
    (hv : v ≠ 0) :
    wittDegree v = ((((v X).natDegree : ℤ) - 1 : ℤ) : WithBot ℤ) := by
  classical
  exact ite_eq_right_iff.mpr fun h => absurd h hv

theorem wittDegree_vecField_of_ne_zero {k : Type u} [CommRing k] {f : k[X]} (hf : f ≠ 0) :
    wittDegree (vecField f) = (((f.natDegree : ℤ) - 1 : ℤ) : WithBot ℤ) := by
  rw [wittDegree_of_ne_zero (by simpa using hf), vecField_X]

@[simp]
theorem wittDegree_eq_bot_iff {k : Type u} [CommRing k] {v : Derivation k k[X] k[X]} :
    wittDegree v = ⊥ ↔ v = 0 := by
  classical
  by_cases hv : v = 0
  · simp [hv]
  · simp [wittDegree_of_ne_zero hv, hv]

/-- The Witt generator `wittGen k n` (`n ≥ -1`) over a nontrivial commutative ring has Witt
degree `n`. -/
@[simp]
theorem wittDegree_wittGen {k : Type u} [CommRing k] [Nontrivial k] {n : ℤ} (hn : -1 ≤ n) :
    wittDegree (wittGen k n) = n := by
  rw [wittGen_of_ge_neg_one hn,
    wittDegree_vecField_of_ne_zero (Polynomial.monic_X_pow (n + 1).toNat).ne_zero,
    Polynomial.natDegree_X_pow]
  congr 1
  omega

private lemma coeff_mul_derivative_top {k : Type u} [CommRing k] (f g : k[X])
    (hpos : 1 ≤ f.natDegree + g.natDegree) :
    (f * derivative g).coeff (f.natDegree + g.natDegree - 1) =
      f.leadingCoeff * g.leadingCoeff * (g.natDegree : k) := by
  rw [Polynomial.coeff_mul]
  by_cases hq : g.natDegree = 0
  · rw [hq, Nat.cast_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Polynomial.coeff_derivative]
    have hx2 : g.natDegree < x.2 + 1 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hx2, zero_mul, mul_zero]
  · have hmem : (f.natDegree, g.natDegree - 1) ∈
        Finset.antidiagonal (f.natDegree + g.natDegree - 1) := by
      rw [Finset.mem_antidiagonal]
      omega
    rw [Finset.sum_eq_single (f.natDegree, g.natDegree - 1)]
    · rw [Polynomial.coeff_derivative]
      have hq1 : g.natDegree - 1 + 1 = g.natDegree := by omega
      have hcast : ((g.natDegree - 1 : ℕ) : k) + 1 = (g.natDegree : k) := by
        simpa [Nat.cast_add] using congrArg (Nat.cast (R := k)) hq1
      rw [hq1, hcast, Polynomial.leadingCoeff, Polynomial.leadingCoeff]
      ring
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx1 : f.natDegree < x.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hx1, zero_mul]
      · have hx2 : g.natDegree < x.2 + 1 := by
          have : x.1 ≠ f.natDegree := fun h => hne (Prod.ext h (by omega))
          omega
        rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt hx2,
          zero_mul, mul_zero]
    · intro habs
      exact absurd hmem habs

/-- Over a field of characteristic zero, the Lie bracket of two nonzero polynomial derivations
of distinct Witt degrees is nonzero and has Witt degree `wittDegree a + wittDegree b`. -/
theorem wittDegree_lie {k : Type u} [Field k] [CharZero k]
    {a b : Derivation k k[X] k[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : wittDegree a ≠ wittDegree b) :
    ⁅a, b⁆ ≠ 0 ∧ wittDegree ⁅a, b⁆ = wittDegree a + wittDegree b := by
  have hf : a X ≠ 0 := fun h => ha (Polynomial.derivation_ext (by simpa using h))
  have hg : b X ≠ 0 := fun h => hb (Polynomial.derivation_ext (by simpa using h))
  have hpq : (a X).natDegree ≠ (b X).natDegree := by
    intro heq
    apply hne
    rw [wittDegree_of_ne_zero ha, wittDegree_of_ne_zero hb, heq]
  have hpos : 1 ≤ (a X).natDegree + (b X).natDegree := by omega
  let h := a X * derivative (b X) - derivative (a X) * b X
  have habX : ⁅a, b⁆ X = h := by
    conv_lhs => rw [← vecField_apply_X a, ← vecField_apply_X b, vecField_lie, vecField_X]
  have hcoeff : h.coeff ((a X).natDegree + (b X).natDegree - 1) =
      (a X).leadingCoeff * (b X).leadingCoeff *
        (((b X).natDegree : k) - ((a X).natDegree : k)) := by
    simp only [h, Polynomial.coeff_sub]
    have h1 := coeff_mul_derivative_top (a X) (b X) hpos
    have h2 : (derivative (a X) * b X).coeff ((a X).natDegree + (b X).natDegree - 1) =
        (a X).leadingCoeff * (b X).leadingCoeff * ((a X).natDegree : k) := by
      rw [mul_comm (derivative (a X)) (b X), Nat.add_comm (a X).natDegree (b X).natDegree,
        coeff_mul_derivative_top (b X) (a X) (by omega)]
      ring
    rw [h1, h2]
    ring
  have htop_ne : h.coeff ((a X).natDegree + (b X).natDegree - 1) ≠ 0 := by
    rw [hcoeff]
    refine mul_ne_zero (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf)
      (Polynomial.leadingCoeff_ne_zero.mpr hg)) (sub_ne_zero.mpr ?_)
    exact_mod_cast hpq.symm
  have hh_ne : h ≠ 0 := fun h0 => htop_ne (by simp [h0])
  have hab_ne : ⁅a, b⁆ ≠ 0 := fun h0 => hh_ne (by simpa [habX] using congrArg (· X) h0)
  have hdeg_le : h.natDegree ≤ (a X).natDegree + (b X).natDegree - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have hfg : (a X * derivative (b X)).coeff N = 0 := by
      rw [Polynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx1 : (a X).natDegree < x.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hx1, zero_mul]
      · have hx2 : (b X).natDegree < x.2 + 1 := by omega
        rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt hx2,
          zero_mul, mul_zero]
    have hgf : (derivative (a X) * b X).coeff N = 0 := by
      rw [mul_comm, Polynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx1 : (b X).natDegree < x.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hx1, zero_mul]
      · have hx2 : (a X).natDegree < x.2 + 1 := by omega
        rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt hx2,
          zero_mul, mul_zero]
    simp [h, hfg, hgf]
  have hdeg_eq : h.natDegree = (a X).natDegree + (b X).natDegree - 1 :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero htop_ne)
  refine ⟨hab_ne, ?_⟩
  rw [wittDegree_of_ne_zero hab_ne, wittDegree_of_ne_zero ha, wittDegree_of_ne_zero hb,
    habX, hdeg_eq, ← WithBot.coe_add]
  congr 1
  omega

/-- Conjecture of Sierra and Walton (S. Sierra and C. Walton, "The universal enveloping algebra
of the Witt algebra is not noetherian", *Advances in Mathematics* **262** (2014), 239--260,
Conjecture 0.1): for every infinite-dimensional Lie subalgebra `g` of the one-sided Witt algebra
`Derivation k k[X] k[X]` over a field `k`, the universal enveloping algebra
`UniversalEnvelopingAlgebra k g` is not Noetherian. -/
def WittSubalgebraNoetherianConjecture (k : Type u) [Field k] : Prop :=
  ∀ g : LieSubalgebra k (Derivation k k[X] k[X]),
    ¬ FiniteDimensional k g → ¬ IsNoetherianRing (UniversalEnvelopingAlgebra k g)

theorem wittSubalgebraNoetherianConjecture_def (k : Type u) [Field k] :
    WittSubalgebraNoetherianConjecture k =
      ∀ g : LieSubalgebra k (Derivation k k[X] k[X]),
        ¬ FiniteDimensional k g → ¬ IsNoetherianRing (UniversalEnvelopingAlgebra k g) := by
  rfl

@[simp, grind =]
theorem wittSubalgebraNoetherianConjecture_iff (k : Type u) [Field k] :
    WittSubalgebraNoetherianConjecture k ↔
      ∀ g : LieSubalgebra k (Derivation k k[X] k[X]),
        ¬ FiniteDimensional k g → ¬ IsNoetherianRing (UniversalEnvelopingAlgebra k g) :=
  Iff.rfl

end GradingAndDegree

end Polynomial
