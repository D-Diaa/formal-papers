module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.Algebraic.Defs
public import TauCeti.NumberTheory.HilbertSymbol.NormSubgroup

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.QuadraticAlgebra
import TauCeti.FieldTheory.RealClosure.Basic
import TauCeti.NumberTheory.HilbertSymbol.ExtensionNorm
import TauCeti.NumberTheory.HilbertSymbol.IsAlgClosed

/-!
# Extension Functoriality, Odd-Degree Descent, Semireal Obstructions, and Real Closed Fields

This module develops the functoriality and real-algebraic theory of the norm-equation Hilbert
symbol `TauCeti.hilbertSymbol` and its quadratic norm subgroup `TauCeti.quadraticNormSubgroup`:

1. **Extension functoriality and obstruction descent**: pushing `quadraticNormSubgroup` forward
   along any ring homomorphism `f : R →+* S` lands inside the target norm subgroup, so
   `(a, b)_K = 1` pushes forward along any field map `f : K →+* L` and `(f(a), f(b))_L = -1`
   descends to `(a, b)_K = -1`.
2. **Springer's odd-degree extension theorem**: for a finite field extension `L / K` of odd degree
   with `2` invertible in `K`, the Hilbert symbol is invariant under scalar extension to `L`, the
   preimage of `quadraticNormSubgroup` is `quadraticNormSubgroup`, and the degree-two extension
   `ℂ / ℝ` witnesses sharpness of the odd-degree hypothesis.
3. **Semireal and ordered field obstructions**: characterization of `(-1, -1)_K = 1` by sums of two
   squares, evaluation `(-1, -1)_K = -1` and the Hamilton quaternion division property over any
   semireal field, and negativity obstruction `(a, b)_K = -1` for `a < 0`, `b < 0` in any linearly
   ordered field.
4. **Classification over real closed fields**: square-class dichotomy of index `2`, order-free
   square-class criteria for `(a, b)_K = ±1`, bimultiplicativity, norm-subgroup and norm-index
   classification, ordered closed formula, Sylvester--Hasse pairwise product sign
   `(-1) ^ q.choose 2`, and compatibility with Artin--Schreier ordered algebraic real closures.

## Main declarations

- `TauCeti.quadraticNormSubgroup_map_le`: functoriality of `quadraticNormSubgroup` along ring maps.
- `TauCeti.hilbertSymbol_units_map_eq_one_of_eq_one`,
  `TauCeti.hilbertSymbol_eq_neg_one_of_units_map`: covariance of `+1` and descent of `-1` along
  field homomorphisms.
- `TauCeti.hilbertSymbol_units_map_algebraMap_of_odd_finrank`: Springer's odd-degree invariance of
  the Hilbert symbol.
- `TauCeti.quadraticNormSubgroup_comap_algebraMap_of_odd_finrank`: preimage of the quadratic norm
  subgroup under an odd-degree finite field extension.
- `TauCeti.finrank_real_complex_even_hilbertSymbol_ne`: sharpness of odd degree on `ℂ / ℝ`.
- `TauCeti.hilbertSymbol_neg_one_neg_one_eq_one_iff`,
  `TauCeti.hilbertSymbol_neg_one_neg_one_eq_neg_one_iff`: sum-of-two-squares criterion for
  `(-1, -1)_K`.
- `TauCeti.hilbertSymbol_neg_one_neg_one_of_isSemireal`,
  `TauCeti.neg_one_notMem_quadraticNormSubgroup_neg_one_of_isSemireal`,
  `TauCeti.isUnit_quaternion_neg_one_neg_one_of_isSemireal`: semireal obstructions and division
  property of Hamilton quaternions `ℍ[K,-1,-1]`.
- `TauCeti.hilbertSymbol_eq_neg_one_of_neg`: negative pairs have Hilbert symbol `-1` in any
  linearly ordered field.
- `TauCeti.not_isSquare_neg_one_of_isSemireal`,
  `TauCeti.not_isSquare_iff_isSquare_neg_of_isRealClosed`,
  `TauCeti.square_index_eq_two_of_isRealClosed`: square-class dichotomy over real closed fields.
- `TauCeti.hilbertSymbol_eq_neg_one_iff_of_isRealClosed`,
  `TauCeti.hilbertSymbol_eq_neg_one_iff_isSquare_neg_of_isRealClosed`,
  `TauCeti.hilbertSymbol_eq_one_iff_of_isRealClosed`: order-free square-class classification of
  the Hilbert symbol over real closed fields.
- `TauCeti.hilbertSymbol_mul_left_of_isRealClosed`,
  `TauCeti.hilbertSymbol_mul_right_of_isRealClosed`,
  `TauCeti.quadraticNormSubgroup_eq_top_of_isSquare_real_closed`,
  `TauCeti.quadraticNormSubgroup_eq_square_of_not_isSquare`,
  `TauCeti.quadraticNormSubgroup_index_eq_two_of_isRealClosed`,
  `TauCeti.hilbertSymbol_neg_one_left_eq_neg_one_of_not_isSquare`,
  `TauCeti.exists_hilbertSymbol_eq_neg_one_of_isRealClosed`: bimultiplicativity, norm subgroup,
  norm index `2`, and nondegeneracy over real closed fields.
- `TauCeti.isSquare_units_iff_pos_of_isRealClosed`,
  `TauCeti.not_isSquare_units_iff_neg_of_isRealClosed`,
  `TauCeti.hilbertSymbol_of_isRealClosed`,
  `TauCeti.hilbertSymbol_eq_neg_one_iff_neg_of_isRealClosed`,
  `TauCeti.hilbertSymbol_eq_one_iff_pos_of_isRealClosed`,
  `TauCeti.prod_hilbertSymbol_of_isRealClosed`: ordered closed formula and Sylvester--Hasse
  pairwise product sign over ordered real closed fields.
- `TauCeti.exists_realClosure_hilbertSymbol_eq_neg_one`: Artin--Schreier ordered algebraic real
  closure preserving negative Hilbert symbols.
-/

public section

open Finset
open scoped Quaternion

namespace TauCeti

universe u

/-! ### Extension Functoriality and Obstruction Descent -/

section ExtensionFunctoriality

/-- Pushing the quadratic norm subgroup forward along a homomorphism of commutative rings
`f : R →+* S` lands inside the quadratic norm subgroup of `f a`. -/
theorem quadraticNormSubgroup_map_le {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : R) :
    (quadraticNormSubgroup a).map (Units.map f.toMonoidHom) ≤ quadraticNormSubgroup (f a) := by
  rintro y ⟨b, hb, rfl⟩
  obtain ⟨z, hz⟩ := (mem_quadraticNormSubgroup_iff_exists_norm_eq a b).mp hb
  refine (mem_quadraticNormSubgroup_iff_exists_norm_eq (f a) _).mpr ⟨⟨f z.re, f z.im⟩, ?_⟩
  simp only [QuadraticAlgebra.norm_def, zero_mul, add_zero, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  rw [← map_mul, ← map_mul, ← map_mul, ← map_sub]
  simpa only [QuadraticAlgebra.norm_def, zero_mul, add_zero] using congrArg f hz

/-- If `(a, b)_K = 1`, then `(f(a), f(b))_L = 1` along any homomorphism of fields `f : K →+* L`. -/
theorem hilbertSymbol_units_map_eq_one_of_eq_one {K L : Type*} [Field K] [Field L]
    (f : K →+* L) {a b : Kˣ} (h : hilbertSymbol a b = 1) :
    hilbertSymbol (Units.map f.toMonoidHom a) (Units.map f.toMonoidHom b) = 1 := by
  rw [hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup] at h ⊢
  exact quadraticNormSubgroup_map_le f (a : K) (Subgroup.mem_map_of_mem _ h)

/-- Contrapositively, a nontrivial Hilbert-symbol obstruction `(f(a), f(b))_L = -1` along a
homomorphism of fields `f : K →+* L` descends to `(a, b)_K = -1` over `K`. -/
theorem hilbertSymbol_eq_neg_one_of_units_map {K L : Type*} [Field K] [Field L]
    (f : K →+* L) {a b : Kˣ}
    (h : hilbertSymbol (Units.map f.toMonoidHom a) (Units.map f.toMonoidHom b) = -1) :
    hilbertSymbol a b = -1 := by
  refine Int.units_ne_iff_eq_neg.mp fun h1 ↦ ?_
  have hL := hilbertSymbol_units_map_eq_one_of_eq_one f h1
  rw [h] at hL
  exact absurd hL (by decide)

end ExtensionFunctoriality

/-! ### Springer's Odd-Degree Extension Theorem -/

section OddDegree

variable {K L : Type*} [Field K] [Invertible (2 : K)] [Field L] [Algebra K L]
  [FiniteDimensional K L]

/-- **Springer's odd-degree extension theorem for the Hilbert symbol**: for a finite field
extension `L / K` of odd degree with `2` invertible in `K`, extending scalars from `K` to `L`
preserves the Hilbert symbol. -/
theorem hilbertSymbol_units_map_algebraMap_of_odd_finrank
    (hodd : Odd (Module.finrank K L)) (a b : Kˣ) :
    hilbertSymbol (Units.map (algebraMap K L).toMonoidHom a)
      (Units.map (algebraMap K L).toMonoidHom b) = hilbertSymbol a b := by
  by_cases hab : hilbertSymbol a b = 1
  · rw [hab, hilbertSymbol_units_map_eq_one_of_eq_one (algebraMap K L) hab]
  · rw [Int.units_ne_iff_eq_neg.mp hab]
    refine Int.units_ne_iff_eq_neg.mp fun hL ↦ hab ?_
    have haM : IsSquare (algebraMap K (QuadraticAlgebra L (algebraMap K L a) 0) a) := by
      refine ⟨QuadraticAlgebra.omega, ?_⟩
      simpa only [map_zero, zero_mul, add_zero,
        IsScalarTower.algebraMap_apply K L (QuadraticAlgebra L (algebraMap K L a) 0)] using
        (QuadraticAlgebra.omega_mul_omega_eq_algebraMap
          (a := algebraMap K L a) (b := (0 : L))).symm
    obtain ⟨Z, hZ⟩ := (hilbertSymbol_eq_one_iff_exists_unit_norm_eq _ _).mp hL
    have hnorm : Algebra.normUnits K Z = b ^ Module.finrank K L := by
      ext
      rw [Algebra.coe_normUnits, ← Algebra.norm_norm (S := L),
        Algebra.norm_quadraticAlgebra_apply, hZ, Units.coe_map, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_ofClass, Algebra.norm_algebraMap_of_basis (Module.Free.chooseBasis K L),
        Module.finrank_eq_card_chooseBasisIndex, Units.val_pow_eq_pow_val]
    have hsym : hilbertSymbol a (b ^ Module.finrank K L) = 1 := by
      rw [← hnorm]
      exact hilbertSymbol_normUnits_eq_one haM Z
    obtain ⟨k, hk⟩ := hodd
    have hpow : b ^ Module.finrank K L = b * (b ^ k) ^ 2 := by
      rw [hk, pow_add, pow_one, mul_comm (b ^ (2 * k)), pow_mul']
    rwa [hpow, hilbertSymbol_mul_sq_right] at hsym

/-- Over a finite field extension `L / K` of odd degree with `2` invertible in `K`, the preimage of
`quadraticNormSubgroup (algebraMap K L a)` in `Kˣ` is `quadraticNormSubgroup a`. -/
theorem quadraticNormSubgroup_comap_algebraMap_of_odd_finrank
    (hodd : Odd (Module.finrank K L)) (a : Kˣ) :
    (quadraticNormSubgroup (algebraMap K L a)).comap (Units.map (algebraMap K L).toMonoidHom) =
      quadraticNormSubgroup (a : K) := by
  ext b
  rw [Subgroup.mem_comap,
    show algebraMap K L a = ((Units.map (algebraMap K L).toMonoidHom a : Lˣ) : L) from rfl,
    ← hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup,
    ← hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup,
    hilbertSymbol_units_map_algebraMap_of_odd_finrank hodd a b]

end OddDegree

/-! ### Semireal and Ordered Field Obstructions -/

section SemirealAndOrdered

/-- Over any field `K`, `(-1, -1)_K = 1` if and only if `-1` is a sum of two squares in `K`. -/
theorem hilbertSymbol_neg_one_neg_one_eq_one_iff {K : Type*} [Field K] :
    hilbertSymbol (-1 : Kˣ) (-1 : Kˣ) = 1 ↔ ∃ x y : K, x ^ 2 + y ^ 2 = -1 := by
  rw [hilbertSymbol_eq_one_iff]
  simp only [Units.val_neg, Units.val_one, neg_mul, one_mul, sub_neg_eq_add, eq_comm]

/-- Over any field `K`, `(-1, -1)_K = -1` if and only if `-1` is not a sum of two squares in `K`. -/
theorem hilbertSymbol_neg_one_neg_one_eq_neg_one_iff {K : Type*} [Field K] :
    hilbertSymbol (-1 : Kˣ) (-1 : Kˣ) = -1 ↔ ¬ ∃ x y : K, x ^ 2 + y ^ 2 = -1 := by
  rw [← Int.units_ne_iff_eq_neg, Ne, hilbertSymbol_neg_one_neg_one_eq_one_iff]

/-- Over any semireal field `K`, the Hilbert symbol `(-1, -1)_K` equals `-1`. -/
@[simp]
theorem hilbertSymbol_neg_one_neg_one_of_isSemireal {K : Type*} [Field K] [IsSemireal K] :
    hilbertSymbol (-1 : Kˣ) (-1 : Kˣ) = -1 := by
  rw [hilbertSymbol_neg_one_neg_one_eq_neg_one_iff]
  rintro ⟨x, y, hxy⟩
  have hsum : IsSumSq (x ^ 2 + y ^ 2) := by
    simpa only [sq] using (IsSumSq.mul_self x).add (IsSumSq.mul_self y)
  rw [hxy] at hsum
  exact IsSemireal.not_isSumSq_neg_one K hsum

/-- Over any semireal field `K`, `-1` is not a norm from `K[√-1]`. -/
theorem neg_one_notMem_quadraticNormSubgroup_neg_one_of_isSemireal
    {K : Type*} [Field K] [IsSemireal K] :
    (-1 : Kˣ) ∉ quadraticNormSubgroup (-1 : K) := by
  rw [show (-1 : K) = ((-1 : Kˣ) : K) by simp,
    ← hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup,
    hilbertSymbol_neg_one_neg_one_of_isSemireal]
  decide

/-- Over any semireal field `K`, every nonzero element of the Hamilton quaternion algebra
`ℍ[K,-1,-1]` is a unit. -/
theorem isUnit_quaternion_neg_one_neg_one_of_isSemireal
    {K : Type*} [Field K] [IsSemireal K] {x : ℍ[K,(-1 : K),(-1 : K)]} (hx : x ≠ 0) :
    IsUnit x := by
  let inv2 : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  exact (hilbertSymbol_eq_neg_one_iff_forall_isUnit (-1 : Kˣ) (-1 : Kˣ)).mp
    hilbertSymbol_neg_one_neg_one_of_isSemireal x hx

/-- Over any linearly ordered field `K`, two strictly negative units have Hilbert symbol `-1`. -/
theorem hilbertSymbol_eq_neg_one_of_neg {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b : Kˣ} (ha : (a : K) < 0) (hb : (b : K) < 0) :
    hilbertSymbol a b = -1 := by
  rw [hilbertSymbol_eq_neg_one_iff]
  rintro ⟨x, y, h⟩
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hay2 : (a : K) * y ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg y)
  have hsub : 0 ≤ x ^ 2 - (a : K) * y ^ 2 := sub_nonneg.mpr (hay2.trans hx2)
  exact (h ▸ hb).not_ge hsub

/-- Sharpness of the odd-degree hypothesis in Springer's theorem: `ℂ / ℝ` has even degree `2`,
`(-1, -1)_ℝ = -1`, and `(-1, -1)_ℂ = 1`. -/
theorem finrank_real_complex_even_hilbertSymbol_ne :
    Module.finrank ℝ ℂ = 2 ∧ Even (Module.finrank ℝ ℂ) ∧
      hilbertSymbol (-1 : ℝˣ) (-1 : ℝˣ) = -1 ∧
      hilbertSymbol (Units.map (algebraMap ℝ ℂ).toMonoidHom (-1 : ℝˣ))
        (Units.map (algebraMap ℝ ℂ).toMonoidHom (-1 : ℝˣ)) = 1 :=
  ⟨Complex.finrank_real_complex,
    Complex.finrank_real_complex ▸ even_two,
    hilbertSymbol_neg_one_neg_one_of_isSemireal,
    hilbertSymbol_eq_one_of_isAlgClosed _ _⟩

/-- In a semireal commutative ring, `-1` is not a square in the unit group. -/
theorem not_isSquare_neg_one_of_isSemireal {K : Type*} [CommRing K] [IsSemireal K] :
    ¬ IsSquare (-1 : Kˣ) := by
  rintro ⟨c, hc⟩
  have hc' : (-1 : K) = (c : K) * (c : K) := by
    simpa only [Units.val_neg, Units.val_one, Units.val_mul] using congrArg Units.val hc
  exact IsSemireal.not_isSumSq_neg_one K (hc' ▸ IsSumSq.mul_self (c : K))

/-- Over any field in which `2` is invertible, the quadratic norm subgroup of a square unit is the
entire unit group. -/
theorem quadraticNormSubgroup_eq_top_of_isSquare_real_closed
    {K : Type*} [Field K] [Invertible (2 : K)] {a : Kˣ} (ha : IsSquare a) :
    quadraticNormSubgroup (a : K) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro b
  exact (hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup a b).mp
    (hilbertSymbol_eq_one_of_isSquare_left ha b)

end SemirealAndOrdered

/-! ### Classification of the Hilbert Symbol over Real Closed Fields -/

section RealClosed

variable {K : Type*} [Field K] [IsRealClosed K]

/-- Over a real closed field, a unit is a nonsquare if and only if its negation is a square. -/
theorem not_isSquare_iff_isSquare_neg_of_isRealClosed (u : Kˣ) :
    ¬ IsSquare u ↔ IsSquare (-u) := by
  constructor
  · intro hu
    have huK : ¬ IsSquare (u : K) := by rwa [Units.isSquare_coe_iff]
    exact Units.isSquare_coe_iff.mp (IsRealClosed.isSquare_neg_of_not_isSquare huK)
  · rintro ⟨s, hs⟩ ⟨r, hr⟩
    refine not_isSquare_neg_one_of_isSemireal (K := K) ⟨s * r⁻¹, ?_⟩
    calc
      (-1 : Kˣ) = (-u) * u⁻¹ := by simp
      _ = (s * s) * (r * r)⁻¹ := by rw [hs, hr]
      _ = (s * r⁻¹) * (s * r⁻¹) := by rw [mul_inv_rev, mul_mul_mul_comm]

/-- Over a real closed field, the subgroup of squares has index `2` in `Kˣ`. -/
theorem square_index_eq_two_of_isRealClosed :
    (Subgroup.square Kˣ).index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨-1, fun b ↦ ?_⟩
  simp only [Subgroup.mem_square, mul_neg, mul_one,
    ← not_isSquare_iff_isSquare_neg_of_isRealClosed]
  exact xor_not_left.mpr Iff.rfl

/-- **Order-free negative Hilbert-symbol criterion over a real closed field**: `(a, b)_K = -1` if
and only if both `a` and `b` are nonsquares in `Kˣ`. -/
theorem hilbertSymbol_eq_neg_one_iff_of_isRealClosed (a b : Kˣ) :
    hilbertSymbol a b = -1 ↔ ¬ IsSquare a ∧ ¬ IsSquare b := by
  let inv2 : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  constructor
  · intro h
    refine ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩
    · have h1 := hilbertSymbol_eq_one_of_isSquare_left ha b
      rw [h] at h1
      exact absurd h1 (by decide)
    · have h1 := hilbertSymbol_eq_one_of_isSquare_right a hb
      rw [h] at h1
      exact absurd h1 (by decide)
  · rintro ⟨ha, hb⟩
    have ha' : IsSquare (a * (-1)) := by
      simpa only [mul_neg, mul_one] using
        (not_isSquare_iff_isSquare_neg_of_isRealClosed a).mp ha
    have hb' : IsSquare (b * (-1)) := by
      simpa only [mul_neg, mul_one] using
        (not_isSquare_iff_isSquare_neg_of_isRealClosed b).mp hb
    rw [hilbertSymbol_congr_sq a (-1) b (-1) ha' hb',
      hilbertSymbol_neg_one_neg_one_of_isSemireal]

/-- Over a real closed field, `(a, b)_K = -1` if and only if both `-a` and `-b` are squares. -/
theorem hilbertSymbol_eq_neg_one_iff_isSquare_neg_of_isRealClosed (a b : Kˣ) :
    hilbertSymbol a b = -1 ↔ IsSquare (-a) ∧ IsSquare (-b) := by
  rw [hilbertSymbol_eq_neg_one_iff_of_isRealClosed,
    not_isSquare_iff_isSquare_neg_of_isRealClosed,
    not_isSquare_iff_isSquare_neg_of_isRealClosed]

/-- **Order-free positive Hilbert-symbol criterion over a real closed field**: `(a, b)_K = 1` if
and only if at least one of `a` or `b` is a square in `Kˣ`. -/
theorem hilbertSymbol_eq_one_iff_of_isRealClosed (a b : Kˣ) :
    hilbertSymbol a b = 1 ↔ IsSquare a ∨ IsSquare b := by
  rw [← not_iff_not, ← ne_eq, Int.units_ne_iff_eq_neg,
    hilbertSymbol_eq_neg_one_iff_of_isRealClosed, not_or]

/-- Over a real closed field, the Hilbert symbol is multiplicative in its second argument. -/
theorem hilbertSymbol_mul_right_of_isRealClosed (a b b' : Kˣ) :
    hilbertSymbol a (b * b') = hilbertSymbol a b * hilbertSymbol a b' :=
  (hilbertSymbol_mul_iff_quadraticNormSubgroup_index_dvd_two a).mpr
    (square_index_eq_two_of_isRealClosed (K := K) ▸
      quadraticNormSubgroup_index_dvd_square_index (a : K))
    b b'

/-- Over a real closed field, the Hilbert symbol is multiplicative in its first argument. -/
theorem hilbertSymbol_mul_left_of_isRealClosed (a a' b : Kˣ) :
    hilbertSymbol (a * a') b = hilbertSymbol a b * hilbertSymbol a' b := by
  let inv2 : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  calc
    hilbertSymbol (a * a') b = hilbertSymbol b (a * a') := hilbertSymbol_comm _ _
    _ = hilbertSymbol b a * hilbertSymbol b a' := hilbertSymbol_mul_right_of_isRealClosed b a a'
    _ = hilbertSymbol a b * hilbertSymbol a' b := by
      rw [hilbertSymbol_comm b a, hilbertSymbol_comm b a']

/-- Over a real closed field, the quadratic norm subgroup of any nonsquare unit `a` is the subgroup
of squares `(Kˣ)²`. -/
theorem quadraticNormSubgroup_eq_square_of_not_isSquare {a : Kˣ} (ha : ¬ IsSquare a) :
    quadraticNormSubgroup (a : K) = Subgroup.square Kˣ := by
  ext b
  rw [← hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup,
    hilbertSymbol_eq_one_iff_of_isRealClosed, Subgroup.mem_square, or_iff_right ha]

/-- Over a real closed field, the quadratic norm subgroup of any nonsquare unit `a` has index `2`
in `Kˣ`. -/
theorem quadraticNormSubgroup_index_eq_two_of_isRealClosed {a : Kˣ} (ha : ¬ IsSquare a) :
    (quadraticNormSubgroup (a : K)).index = 2 := by
  rw [quadraticNormSubgroup_eq_square_of_not_isSquare ha, square_index_eq_two_of_isRealClosed]

/-- Over a real closed field, `(-1, b)_K = -1` for every nonsquare unit `b`. -/
theorem hilbertSymbol_neg_one_left_eq_neg_one_of_not_isSquare {b : Kˣ} (hb : ¬ IsSquare b) :
    hilbertSymbol (-1 : Kˣ) b = -1 :=
  (hilbertSymbol_eq_neg_one_iff_of_isRealClosed (-1) b).mpr
    ⟨not_isSquare_neg_one_of_isSemireal, hb⟩

/-- Nondegeneracy of the Hilbert symbol over a real closed field: every nonsquare unit `b` admits a
unit `a` with `(a, b)_K = -1`. -/
theorem exists_hilbertSymbol_eq_neg_one_of_isRealClosed {b : Kˣ} (hb : ¬ IsSquare b) :
    ∃ a : Kˣ, hilbertSymbol a b = -1 :=
  ⟨-1, hilbertSymbol_neg_one_left_eq_neg_one_of_not_isSquare hb⟩

end RealClosed

/-! ### Ordered Closed Formula, Sylvester--Hasse Sign, and Artin--Schreier Compatibility -/

section OrderedRealClosed

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- Over an ordered real closed field, a unit is a square if and only if it is strictly positive. -/
theorem isSquare_units_iff_pos_of_isRealClosed (u : Kˣ) :
    IsSquare u ↔ 0 < (u : K) := by
  rw [← Units.isSquare_coe_iff, ← IsRealClosed.nonneg_iff_isSquare, lt_iff_le_and_ne]
  exact ⟨fun h ↦ ⟨h, u.ne_zero.symm⟩, And.left⟩

/-- Over an ordered real closed field, a unit is a nonsquare if and only if it is strictly
negative. -/
theorem not_isSquare_units_iff_neg_of_isRealClosed (u : Kˣ) :
    ¬ IsSquare u ↔ (u : K) < 0 := by
  rw [isSquare_units_iff_pos_of_isRealClosed, not_lt, le_iff_lt_or_eq,
    or_iff_left u.ne_zero]

/-- Over an ordered real closed field, `(a, b)_K = -1` if and only if both `a < 0` and `b < 0`. -/
theorem hilbertSymbol_eq_neg_one_iff_neg_of_isRealClosed (a b : Kˣ) :
    hilbertSymbol a b = -1 ↔ (a : K) < 0 ∧ (b : K) < 0 := by
  rw [hilbertSymbol_eq_neg_one_iff_of_isRealClosed,
    not_isSquare_units_iff_neg_of_isRealClosed,
    not_isSquare_units_iff_neg_of_isRealClosed]

/-- Over an ordered real closed field, `(a, b)_K = 1` if and only if `0 < a` or `0 < b`. -/
theorem hilbertSymbol_eq_one_iff_pos_of_isRealClosed (a b : Kˣ) :
    hilbertSymbol a b = 1 ↔ 0 < (a : K) ∨ 0 < (b : K) := by
  rw [hilbertSymbol_eq_one_iff_of_isRealClosed,
    isSquare_units_iff_pos_of_isRealClosed,
    isSquare_units_iff_pos_of_isRealClosed]

/-- Closed formula for the Hilbert symbol over an ordered real closed field: `(a, b)_K = -1` when
`a < 0` and `b < 0`, and `1` otherwise. -/
theorem hilbertSymbol_of_isRealClosed (a b : Kˣ) :
    hilbertSymbol a b = if (a : K) < 0 ∧ (b : K) < 0 then -1 else 1 := by
  split_ifs with h
  · exact (hilbertSymbol_eq_neg_one_iff_neg_of_isRealClosed a b).mpr h
  · rcases Int.units_eq_one_or (hilbertSymbol a b) with h1 | hneg
    · exact h1
    · exact absurd ((hilbertSymbol_eq_neg_one_iff_neg_of_isRealClosed a b).mp hneg) h

/-- **Sylvester--Hasse pairwise product sign over an ordered real closed field**: for any finite
linearly ordered index type `ι` and family `a : ι → Kˣ`, the product of `(a i, a j)_K` over pairs
`i < j` equals `(-1) ^ q.choose 2`, where `q` is the number of strictly negative entries. -/
theorem prod_hilbertSymbol_of_isRealClosed {ι : Type*} [Fintype ι] [LinearOrder ι]
    (a : ι → Kˣ) :
    ∏ ij ∈ univ.filter (fun ij : ι × ι ↦ ij.1 < ij.2), hilbertSymbol (a ij.1) (a ij.2) =
      (-1) ^ (#{i | (a i : K) < 0}).choose 2 := by
  classical
  simp_rw [hilbertSymbol_of_isRealClosed]
  rw [prod_ite, prod_const_one, mul_one, prod_const, filter_filter,
    ← card_product_filter_lt]
  congr 2
  ext ij
  simp only [mem_filter, mem_univ, mem_product, true_and]
  tauto

end OrderedRealClosed

section RealClosureCompatibility

/-- **Artin--Schreier real-closure compatibility for the Hilbert symbol**: every linearly ordered
field `F` embeds via a strictly monotone algebraic ring homomorphism `f : F →+* K` into an ordered
real closed field `K` in the same universe, along which every negative pair `a, b < 0` in `Fˣ`
satisfies `(f(a), f(b))_K = -1` and `(a, b)_F = -1`. -/
theorem exists_realClosure_hilbertSymbol_eq_neg_one
    (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ∃ (K : Type u) (field : Field K) (order : LinearOrder K),
      let : Field K := field
      let : LinearOrder K := order
      IsStrictOrderedRing K ∧ IsRealClosed K ∧
        ∃ f : F →+* K, StrictMono f ∧
          (let : Algebra F K := f.toAlgebra
           Algebra.IsAlgebraic F K) ∧
          ∀ ⦃a b : Fˣ⦄, (a : F) < 0 → (b : F) < 0 →
            hilbertSymbol (Units.map f.toMonoidHom a) (Units.map f.toMonoidHom b) = -1 ∧
              hilbertSymbol a b = -1 := by
  obtain ⟨K, field, order, hso, hrc, f, hmono, halg⟩ :=
    TauCeti.RealClosure.exists_realClosure F
  refine ⟨K, field, order, hso, hrc, f, hmono, halg, fun {a b} ha hb ↦ ?_⟩
  have hfa : ((Units.map f.toMonoidHom a : Kˣ) : K) < 0 := by
    simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_zero] using
      hmono ha
  have hfb : ((Units.map f.toMonoidHom b : Kˣ) : K) < 0 := by
    simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_zero] using
      hmono hb
  have hK : hilbertSymbol (Units.map f.toMonoidHom a) (Units.map f.toMonoidHom b) = -1 :=
    hilbertSymbol_eq_neg_one_of_neg hfa hfb
  exact ⟨hK, hilbertSymbol_eq_neg_one_of_units_map f hK⟩

end RealClosureCompatibility

end TauCeti
