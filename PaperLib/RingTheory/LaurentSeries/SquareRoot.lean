/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Polynomial.QuadCubicClosed
public import PaperLib.RingTheory.LaurentSeries.Units
public import PaperLib.RingTheory.PowerSeries.Sqrt

/-!
# Square Roots in Formal Laurent Series

Over a commutative ring or field, this module develops unit power-series-part factorizations and the
complete square-root criterion for formal Laurent series `R⸨X⸩` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Quadratically closed fields away from characteristic `2`
   (`PaperLib.IsQuadClosedField.iff_forall_isSquare`)**: over a field `K` with `[NeZero (2 : K)]`,
   `IsQuadClosedField K` holds if and only if every element of `K` is a square. Over `ZMod 2`, every
   element is a square while `¬ IsQuadClosedField (ZMod 2)`
   (`PaperLib.IsQuadClosedField.exists_forall_isSquare_not_isQuadClosedField`).
2. **Unit power-series part factorization (`PaperLib.LaurentSeries.powerSeriesPartUnit`)**: for any
   nonzero `f : K⸨X⸩` over a field `K`, `f.powerSeriesPart` has nonzero constant term
   `f.coeff f.order`, yielding a bundled unit `powerSeriesPartUnit hf : K⟦X⟧ˣ` and factorizations
   `f = (single f.order 1 : K⸨X⸩) * (powerSeriesPartUnit hf : K⟦X⟧)` and
   `u = singleUnit K (u : K⸨X⸩).order * Units.map ... (powerSeriesPartUnit u.ne_zero)`.
3. **Square-root criterion in `K⸨X⸩` (`PaperLib.LaurentSeries.isSquare_iff_even_order`)**: over a
   field `K` with `2 ≠ 0` in which every scalar is a square (in particular whenever
   `IsQuadClosedField K`), a Laurent series `f : K⸨X⸩` is a square if and only if `Even f.order`
   (equivalently `f = 0 ∨ Even f.order`, since `(0 : K⸨X⸩).order = 0` is even). Necessity
   `Even f.order` holds for nonzero squares over any integral domain
   (`PaperLib.LaurentSeries.even_order_of_isSquare_ne_zero`).
4. **Explicit `(X - 1)^{1/2}` helper (`PaperLib.LaurentSeries.sqrtXSubOne`)**: over any commutative
   ring `R` with `Invertible (2 : R)` and any `i : R`, `sqrtXSubOne i := C i * posSqrt (1 - X)`
   has constant coefficient `i`; whenever `i ^ 2 = -1`, it is a unit in `R⟦X⟧` squaring to `X - 1`
   (`single 1 1 - 1` in `R⸨X⸩`).

## Main definitions

* `PaperLib.LaurentSeries.powerSeriesPartUnit`: bundled unit `f.powerSeriesPart : K⟦X⟧ˣ` for a
  nonzero Laurent series `f : K⸨X⸩` over a field `K`.
* `PaperLib.LaurentSeries.sqrtXSubOne`: explicit power series `C i * posSqrt (1 - X)` squaring to
  `X - 1` whenever `i ^ 2 = -1`.

## Main results

* `PaperLib.IsQuadClosedField.iff_forall_isSquare`,
  `PaperLib.IsQuadClosedField.forall_isSquare_zmod_two`,
  `PaperLib.IsQuadClosedField.exists_forall_isSquare_not_isQuadClosedField`: square characterization
  of `IsQuadClosedField` for `2 ≠ 0` and its characteristic-`2` separation witness.
* `PaperLib.LaurentSeries.val_powerSeriesPartUnit`,
  `PaperLib.LaurentSeries.constantCoeff_powerSeriesPartUnit`,
  `PaperLib.LaurentSeries.eq_single_order_mul_powerSeriesPartUnit`,
  `PaperLib.LaurentSeries.eq_singleUnit_mul_powerSeriesPartUnit`: unit power-series part API and
  factorization.
* `PaperLib.LaurentSeries.isSquare_of_constantCoeff_eq_one`,
  `PaperLib.LaurentSeries.even_order_of_isSquare_ne_zero`,
  `PaperLib.LaurentSeries.isSquare_iff_even_order_of_ne_zero`,
  `PaperLib.LaurentSeries.isSquare_iff_eq_zero_or_even_order`,
  `PaperLib.LaurentSeries.isSquare_iff_even_order`,
  `PaperLib.LaurentSeries.exists_sq_eq_of_even_order`,
  `PaperLib.LaurentSeries.isSquare_iff_even_order_of_isQuadClosedField`,
  `PaperLib.LaurentSeries.isSquare_coe_unit_iff_even_order`,
  `PaperLib.LaurentSeries.isSquare_unit_iff_even_order`,
  `PaperLib.LaurentSeries.exists_sq_eq_of_even_order_of_isQuadClosedField`: square-root criteria
  in `K⸨X⸩` and `K⸨X⸩ˣ`.
* `PaperLib.LaurentSeries.sqrtXSubOne_def`, `PaperLib.LaurentSeries.constantCoeff_sqrtXSubOne`,
  `PaperLib.LaurentSeries.isUnit_sqrtXSubOne`, `PaperLib.LaurentSeries.sqrtXSubOne_sq_powerSeries`,
  `PaperLib.LaurentSeries.sqrtXSubOne_sq`: explicit unit power series square root of `X - 1`.
* `PaperLib.LaurentSeries.not_isSquare_single_one`,
  `PaperLib.LaurentSeries.not_isSquare_one_add_single_one_of_two_eq_zero`,
  `PaperLib.LaurentSeries.not_isSquare_one_add_single_one_zmod_two`,
  `PaperLib.LaurentSeries.not_isSquare_one_add_single_one_algClosure_zmod_two`,
  `PaperLib.LaurentSeries.isSquare_single_two_rat`, `PaperLib.LaurentSeries.isSquare_one_add_X_rat`,
  `PaperLib.LaurentSeries.exists_sqrtXSubOne_algebraicClosure_rat`: concrete witnesses and sharpness
  counterexamples.

## References

* Nicolas Bourbaki, *Algebra II: Chapters 4–7*, Elements of Mathematics, Springer-Verlag, Berlin,
  1990. ISBN: `3-540-19375-8`.
* J. W. S. Cassels, *Local Fields*, London Mathematical Society Student Texts, Vol. 3, Cambridge
  University Press, 1986. DOI: `10.1017/cbo9781139171885`.
* Serge Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics, Vol. 211, Springer-Verlag, New
  York, 2002. DOI: `10.1007/978-1-4613-0041-0`, ISBN: `978-0-387-95385-4`.
* Ira M. Gessel, "A factorization for formal Laurent series and lattice path enumeration",
  *Journal of Combinatorial Theory, Series A* 28 (1980), no. 3, 321–337.
  DOI: `10.1016/0097-3165(80)90074-6`.

## Tags

formal Laurent series, formal power series, square root, quadratically closed field
-/

public section

namespace PaperLib.IsQuadClosedField

/-- Over a field `K` with `2 ≠ 0`, `IsQuadClosedField K` holds if and only if every element of `K`
is a square. -/
theorem iff_forall_isSquare {K : Type*} [Field K] [NeZero (2 : K)] :
    IsQuadClosedField K ↔ ∀ x : K, IsSquare x := by
  refine ⟨fun hq x ↦ (isSquare_iff_exists_sq x).mpr ?_, fun h a b c ha ↦ ?_⟩
  · obtain ⟨s, hs⟩ := hq.exists_sq_eq x
    exact ⟨s, hs.symm⟩
  · obtain ⟨s, hs⟩ := (isSquare_iff_exists_sq (b ^ 2 - 4 * a * c)).mp (h (b ^ 2 - 4 * a * c))
    have h2a : 2 * a ≠ 0 := mul_ne_zero (NeZero.ne 2) ha
    refine ⟨(-b + s) / (2 * a), ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 h2a)
    calc (2 * a) ^ 2 * (a * ((-b + s) / (2 * a)) ^ 2 + b * ((-b + s) / (2 * a)) + c)
        = a * ((2 * a) * ((-b + s) / (2 * a))) ^ 2 +
            b * (2 * a) * ((2 * a) * ((-b + s) / (2 * a))) + (2 * a) ^ 2 * c := by ring
      _ = a * (-b + s) ^ 2 + b * (2 * a) * (-b + s) + (2 * a) ^ 2 * c := by
          rw [mul_div_cancel₀ _ h2a]
      _ = a * (s ^ 2 - (b ^ 2 - 4 * a * c)) := by ring
      _ = (2 * a) ^ 2 * 0 := by rw [← hs, sub_self, mul_zero, mul_zero]

/-- Every element of `ZMod 2` is a square (`0 = 0 * 0`, `1 = 1 * 1`). -/
theorem forall_isSquare_zmod_two : ∀ x : ZMod 2, IsSquare x := by
  intro x
  fin_cases x
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- Sharpness witness: `[NeZero (2 : K)]` cannot be dropped from
`PaperLib.IsQuadClosedField.iff_forall_isSquare`, since every element of `ZMod 2` is a square while
`¬ IsQuadClosedField (ZMod 2)`. -/
theorem exists_forall_isSquare_not_isQuadClosedField :
    ∃ (F : Type) (_ : Field F), (∀ x : F, IsSquare x) ∧ ¬ IsQuadClosedField F :=
  ⟨ZMod 2, inferInstance, forall_isSquare_zmod_two, not_isQuadClosedField_zmod_two⟩

end PaperLib.IsQuadClosedField

open HahnSeries LaurentSeries
open scoped LaurentSeries PowerSeries

namespace PaperLib.LaurentSeries

section UnitPowerSeriesPart

/-- For a nonzero formal Laurent series `f : K⸨X⸩` over a field `K`, `f.powerSeriesPart` has
nonzero constant coefficient `f.coeff f.order` and is therefore a unit in `K⟦X⟧`, bundled as
`(PowerSeries K)ˣ`. -/
@[expose]
noncomputable def powerSeriesPartUnit {K : Type*} [Field K] {f : K⸨X⸩} (hf : f ≠ 0) : K⟦X⟧ˣ :=
  Units.mkOfMulEqOne f.powerSeriesPart f.powerSeriesPart⁻¹ <|
    PowerSeries.mul_inv_cancel f.powerSeriesPart <| by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeriesPart_coeff, Nat.cast_zero,
        add_zero]
      exact coeff_order_eq_zero.not.mpr hf

/-- The underlying power series of `PaperLib.LaurentSeries.powerSeriesPartUnit hf` is
`f.powerSeriesPart`. -/
@[simp, grind =]
theorem val_powerSeriesPartUnit {K : Type*} [Field K] {f : K⸨X⸩} (hf : f ≠ 0) :
    (powerSeriesPartUnit hf : K⟦X⟧) = f.powerSeriesPart := rfl

/-- The constant coefficient of `PaperLib.LaurentSeries.powerSeriesPartUnit hf` is the leading
coefficient `f.coeff f.order`. -/
theorem constantCoeff_powerSeriesPartUnit {K : Type*} [Field K] {f : K⸨X⸩} (hf : f ≠ 0) :
    PowerSeries.constantCoeff (powerSeriesPartUnit hf : K⟦X⟧) = f.coeff f.order := by
  rw [val_powerSeriesPartUnit, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    powerSeriesPart_coeff, Nat.cast_zero, add_zero]

/-- Factorization of a nonzero Laurent series `f : K⸨X⸩` as `single f.order 1` times its unit
power-series part. -/
theorem eq_single_order_mul_powerSeriesPartUnit {K : Type*} [Field K] {f : K⸨X⸩} (hf : f ≠ 0) :
    f = (single f.order (1 : K) : K⸨X⸩) * (powerSeriesPartUnit hf : K⟦X⟧) := by
  rw [val_powerSeriesPartUnit, single_order_mul_powerSeriesPart]

/-- Factorization of a Laurent unit `u : K⸨X⸩ˣ` as `singleUnit K (u : K⸨X⸩).order` times the
unit embedding of `powerSeriesPartUnit u.ne_zero`. -/
theorem eq_singleUnit_mul_powerSeriesPartUnit {K : Type*} [Field K] (u : K⸨X⸩ˣ) :
    u = singleUnit K (u : K⸨X⸩).order *
      Units.map (HahnSeries.ofPowerSeries ℤ K : K⟦X⟧ →* K⸨X⸩) (powerSeriesPartUnit u.ne_zero) := by
  ext1
  rw [Units.val_mul, val_singleUnit, Units.coe_map, MonoidHom.coe_ofClass, val_powerSeriesPartUnit,
    single_order_mul_powerSeriesPart]

end UnitPowerSeriesPart

section SquareRoot

/-- Over a commutative ring `R` in which `2` is invertible, every formal power series `f : R⟦X⟧`
with constant coefficient `1` embeds as a square in `R⸨X⸩`, witnessed by
`PowerSeries.posSqrt f`. -/
theorem isSquare_of_constantCoeff_eq_one {R : Type*} [CommRing R] [Invertible (2 : R)]
    {f : R⟦X⟧} (hf : PowerSeries.constantCoeff f = 1) :
    IsSquare (f : R⸨X⸩) :=
  ⟨(PowerSeries.posSqrt f : R⸨X⸩), by
    rw [← PowerSeries.coe_mul, PowerSeries.posSqrt_mul_self hf]⟩

/-- Over an integral domain `R`, every nonzero square in `R⸨X⸩` has even integer order. -/
theorem even_order_of_isSquare_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {f : R⸨X⸩} (hf : f ≠ 0) (hsq : IsSquare f) :
    Even f.order := by
  obtain ⟨g, rfl⟩ := hsq
  have hg : g ≠ 0 := left_ne_zero_of_mul hf
  rw [HahnSeries.order_mul hg hg]
  exact ⟨g.order, rfl⟩

/-- Over a field `K` with `2 ≠ 0` in which every element is a square, a nonzero Laurent series
`f : K⸨X⸩` is a square if and only if `f.order` is even. -/
theorem isSquare_iff_even_order_of_ne_zero {K : Type*} [Field K] [NeZero (2 : K)]
    (hK : ∀ x : K, IsSquare x) {f : K⸨X⸩} (hf : f ≠ 0) :
    IsSquare f ↔ Even f.order := by
  refine ⟨even_order_of_isSquare_ne_zero hf, fun ⟨k, hk⟩ ↦ ?_⟩
  let _ := invertibleOfNonzero (NeZero.ne (2 : K))
  set c : K := f.coeff f.order
  have hc : c ≠ 0 := coeff_order_eq_zero.not.mpr hf
  let p : K⟦X⟧ := (powerSeriesPartUnit hf : K⟦X⟧)
  let u : K⟦X⟧ := PowerSeries.C c⁻¹ * p
  have hu : PowerSeries.constantCoeff u = 1 := by
    simp only [u, p, map_mul, PowerSeries.constantCoeff_C, constantCoeff_powerSeriesPartUnit hf]
    exact inv_mul_cancel₀ hc
  have hsingle : IsSquare (single f.order (1 : K)) :=
    ⟨single k 1, by rw [single_mul_single, one_mul, hk]⟩
  have hconst : IsSquare ((PowerSeries.C c : K⟦X⟧) : K⸨X⸩) := by
    obtain ⟨s, hs⟩ := hK c
    exact ⟨(PowerSeries.C s : K⸨X⸩), by rw [← PowerSeries.coe_mul, ← map_mul, ← hs]⟩
  have huSq : IsSquare (u : K⸨X⸩) := isSquare_of_constantCoeff_eq_one hu
  have hfac :
      f = (single f.order (1 : K) : K⸨X⸩) * ((PowerSeries.C c : K⟦X⟧) : K⸨X⸩) * (u : K⸨X⸩) := by
    have hpu : PowerSeries.C c * u = p := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    rw [mul_assoc, ← PowerSeries.coe_mul, hpu]
    exact eq_single_order_mul_powerSeriesPartUnit hf
  rw [hfac]
  exact (hsingle.mul hconst).mul huSq

/-- Over a field `K` with `2 ≠ 0` in which every element is a square, a Laurent series `f : K⸨X⸩`
is a square if and only if `f = 0` or `f.order` is even. -/
theorem isSquare_iff_eq_zero_or_even_order {K : Type*} [Field K] [NeZero (2 : K)]
    (hK : ∀ x : K, IsSquare x) (f : K⸨X⸩) :
    IsSquare f ↔ f = 0 ∨ Even f.order := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · simp [hf, isSquare_iff_even_order_of_ne_zero hK hf]

/-- Over a field `K` with `2 ≠ 0` in which every element is a square, a Laurent series `f : K⸨X⸩`
is a square if and only if `f.order` is even (noting that `(0 : K⸨X⸩).order = 0` is even). -/
theorem isSquare_iff_even_order {K : Type*} [Field K] [NeZero (2 : K)]
    (hK : ∀ x : K, IsSquare x) (f : K⸨X⸩) :
    IsSquare f ↔ Even f.order := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [HahnSeries.order_zero]
  · exact isSquare_iff_even_order_of_ne_zero hK hf

/-- Over a field `K` with `2 ≠ 0` in which every element is a square, every Laurent series
`f : K⸨X⸩` of even order has a square root `g` with `g ^ 2 = f`. -/
theorem exists_sq_eq_of_even_order {K : Type*} [Field K] [NeZero (2 : K)]
    (hK : ∀ x : K, IsSquare x) {f : K⸨X⸩} (hf : Even f.order) :
    ∃ g : K⸨X⸩, g ^ 2 = f := by
  obtain ⟨g, hg⟩ := (isSquare_iff_exists_sq f).mp ((isSquare_iff_even_order hK f).mpr hf)
  exact ⟨g, hg.symm⟩

/-- Over a quadratically closed field `K` with `2 ≠ 0`, a Laurent series `f : K⸨X⸩` is a square if
and only if `f.order` is even. -/
theorem isSquare_iff_even_order_of_isQuadClosedField {K : Type*} [Field K] [NeZero (2 : K)]
    (hq : IsQuadClosedField K) (f : K⸨X⸩) :
    IsSquare f ↔ Even f.order :=
  isSquare_iff_even_order (PaperLib.IsQuadClosedField.iff_forall_isSquare.mp hq) f

/-- Over a quadratically closed field `K` with `2 ≠ 0`, a Laurent unit `u : K⸨X⸩ˣ` is a square in
`K⸨X⸩` if and only if `(u : K⸨X⸩).order` is even. -/
theorem isSquare_coe_unit_iff_even_order {K : Type*} [Field K] [NeZero (2 : K)]
    (hq : IsQuadClosedField K) (u : K⸨X⸩ˣ) :
    IsSquare (u : K⸨X⸩) ↔ Even (u : K⸨X⸩).order :=
  isSquare_iff_even_order_of_isQuadClosedField hq (u : K⸨X⸩)

/-- Over a quadratically closed field `K` with `2 ≠ 0`, a Laurent unit `u : K⸨X⸩ˣ` is a square in
`K⸨X⸩ˣ` if and only if `(u : K⸨X⸩).order` is even. -/
theorem isSquare_unit_iff_even_order {K : Type*} [Field K] [NeZero (2 : K)]
    (hq : IsQuadClosedField K) (u : K⸨X⸩ˣ) :
    IsSquare u ↔ Even (u : K⸨X⸩).order := by
  rw [← Units.isSquare_coe_iff]
  exact isSquare_coe_unit_iff_even_order hq u

/-- Over a quadratically closed field `K` with `2 ≠ 0`, every Laurent series `f : K⸨X⸩` of even
order has a square root `g` with `g ^ 2 = f`. -/
theorem exists_sq_eq_of_even_order_of_isQuadClosedField {K : Type*} [Field K] [NeZero (2 : K)]
    (hq : IsQuadClosedField K) {f : K⸨X⸩} (hf : Even f.order) :
    ∃ g : K⸨X⸩, g ^ 2 = f :=
  exists_sq_eq_of_even_order (PaperLib.IsQuadClosedField.iff_forall_isSquare.mp hq) hf

end SquareRoot

section SqrtXSubOne

/-- Over a commutative ring `R` in which `2` is invertible and `i : R`,
`PaperLib.LaurentSeries.sqrtXSubOne i` is the explicit formal power series
`PowerSeries.C i * PowerSeries.posSqrt (1 - PowerSeries.X)`. Whenever `i ^ 2 = -1`, it is a unit
in `R⟦X⟧` squaring to `PowerSeries.X - 1` (and hence `single 1 1 - 1` in `R⸨X⸩`). -/
@[expose]
noncomputable def sqrtXSubOne {R : Type*} [CommRing R] [Invertible (2 : R)] (i : R) : R⟦X⟧ :=
  PowerSeries.C i * PowerSeries.posSqrt (1 - PowerSeries.X)

/-- Definitional unfolding of `PaperLib.LaurentSeries.sqrtXSubOne`. -/
theorem sqrtXSubOne_def {R : Type*} [CommRing R] [Invertible (2 : R)] (i : R) :
    sqrtXSubOne i = PowerSeries.C i * PowerSeries.posSqrt (1 - PowerSeries.X) := rfl

/-- The constant coefficient of `PaperLib.LaurentSeries.sqrtXSubOne i` is `i`. -/
@[simp, grind =]
theorem constantCoeff_sqrtXSubOne {R : Type*} [CommRing R] [Invertible (2 : R)] (i : R) :
    PowerSeries.constantCoeff (sqrtXSubOne i) = i := by
  simp [sqrtXSubOne_def]

/-- Whenever `i ^ 2 = -1`, `PaperLib.LaurentSeries.sqrtXSubOne i` is a unit in `R⟦X⟧`. -/
theorem isUnit_sqrtXSubOne {R : Type*} [CommRing R] [Invertible (2 : R)]
    {i : R} (hi : i ^ 2 = -1) :
    IsUnit (sqrtXSubOne i) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_sqrtXSubOne]
  exact IsUnit.of_mul_eq_one (-i) (by linear_combination -hi)

/-- In `R⟦X⟧`, whenever `i ^ 2 = -1`, `PaperLib.LaurentSeries.sqrtXSubOne i` squares to
`PowerSeries.X - 1`. -/
@[simp, grind =]
theorem sqrtXSubOne_sq_powerSeries {R : Type*} [CommRing R] [Invertible (2 : R)]
    {i : R} (hi : i ^ 2 = -1) :
    sqrtXSubOne i ^ 2 = PowerSeries.X - 1 := by
  have hconst : PowerSeries.constantCoeff (1 - PowerSeries.X : R⟦X⟧) = 1 := by simp
  rw [sqrtXSubOne_def, mul_pow, ← map_pow, hi, PowerSeries.posSqrt_sq hconst, map_neg, map_one]
  ring

/-- In `R⸨X⸩`, whenever `i ^ 2 = -1`, `PaperLib.LaurentSeries.sqrtXSubOne i` squares to
`single 1 1 - 1`. -/
@[simp, grind =]
theorem sqrtXSubOne_sq {R : Type*} [CommRing R] [Invertible (2 : R)]
    {i : R} (hi : i ^ 2 = -1) :
    ((sqrtXSubOne i : R⟦X⟧) : R⸨X⸩) ^ 2 = single 1 1 - 1 := by
  rw [← PowerSeries.coe_pow, sqrtXSubOne_sq_powerSeries hi, PowerSeries.coe_sub, PowerSeries.coe_X,
    PowerSeries.coe_one]

end SqrtXSubOne

section Witnesses

-- Witness documenting Mathlib's totalized order convention `(0 : ℚ⸨X⸩).order = 0`.
example : (0 : ℚ⸨X⸩).order = 0 := HahnSeries.order_zero

/-- Over any integral domain `K`, the uniformizer `X = single 1 1` is not a square in `K⸨X⸩`. -/
theorem not_isSquare_single_one {K : Type*} [CommRing K] [IsDomain K] :
    ¬ IsSquare (single (1 : ℤ) (1 : K)) := by
  intro hsq
  have heven : Even (single (1 : ℤ) (1 : K)).order :=
    even_order_of_isSquare_ne_zero (single_ne_zero one_ne_zero) hsq
  rw [HahnSeries.order_single one_ne_zero] at heven
  exact Int.not_even_one heven

/-- In characteristic `2`, `1 + X = 1 + single 1 1` has even order `0` yet is not a square in
`R⸨X⸩`. -/
theorem not_isSquare_one_add_single_one_of_two_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    (h2 : (2 : R) = 0) :
    ¬ IsSquare (1 + single (1 : ℤ) (1 : R)) := by
  rintro ⟨g, hg⟩
  have hne : (1 + single (1 : ℤ) (1 : R)) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun f : R⸨X⸩ ↦ f.coeff 1) h0
    simp at hc
  have hg_ne : g ≠ 0 := left_ne_zero_of_mul (hg ▸ hne)
  have hord_rhs : (1 + single (1 : ℤ) (1 : R)).order = 0 := by
    apply le_antisymm
    · exact HahnSeries.order_le_of_coeff_ne_zero (by simp [coeff_add])
    · exact (HahnSeries.le_order_iff_forall hne).mpr fun j hj ↦ by
        rw [coeff_add, coeff_one, ite_eq_right hj.ne, coeff_single_of_ne (by omega), add_zero]
  have hg_ord : g.order = 0 := by
    have hm : g.order + g.order = 0 := by
      rw [← HahnSeries.order_mul hg_ne hg_ne, ← hg, hord_rhs]
    omega
  have hg_neg (m : ℤ) (hm : m < 0) : g.coeff m = 0 :=
    coeff_eq_zero_of_lt_order (hg_ord ▸ hm)
  let gp : R⟦X⟧ := PowerSeries.mk fun n ↦ g.coeff n
  have hgp : (gp : R⸨X⸩) = g := by
    ext n
    rw [PowerSeries.coeff_coe]
    split_ifs with hn
    · exact (hg_neg n hn).symm
    · rw [PowerSeries.coeff_mk, Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hn)]
  have hcoe : (1 + single (1 : ℤ) (1 : R)) = ((gp * gp : R⟦X⟧) : R⸨X⸩) := by
    rw [PowerSeries.coe_mul, hgp, hg]
  have hc1 := congrArg (fun f : R⸨X⸩ ↦ f.coeff 1) hcoe
  rw [coeff_add, coeff_one, ite_eq_right one_ne_zero, coeff_single_same, zero_add,
    show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, coeff_coe_powerSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hc1
  have hzero : gp.coeff 0 * gp.coeff 1 + gp.coeff 1 * gp.coeff 0 = 0 := by
    calc gp.coeff 0 * gp.coeff 1 + gp.coeff 1 * gp.coeff 0
        = 2 * (gp.coeff 0 * gp.coeff 1) := by ring
      _ = 0 := by rw [h2, zero_mul]
  exact one_ne_zero (hc1.trans hzero)

/-- Over `ZMod 2`, `1 + single 1 1` has even order `0` and every scalar is a square, yet it is not
a square in `(ZMod 2)⸨X⸩` (showing `[NeZero (2 : K)]` cannot be dropped). -/
theorem not_isSquare_one_add_single_one_zmod_two :
    ¬ IsSquare (1 + single (1 : ℤ) (1 : ZMod 2)) :=
  not_isSquare_one_add_single_one_of_two_eq_zero (by decide)

/-- Over `AlgebraicClosure (ZMod 2)`, `IsQuadClosedField` holds yet `1 + single 1 1` is not a
square (showing `[NeZero (2 : K)]` cannot be dropped even under `IsQuadClosedField`). -/
theorem not_isSquare_one_add_single_one_algClosure_zmod_two :
    IsQuadClosedField (AlgebraicClosure (ZMod 2)) ∧
      ¬ IsSquare (1 + single (1 : ℤ) (1 : AlgebraicClosure (ZMod 2))) :=
  ⟨IsAlgClosed.isQuadClosedField (AlgebraicClosure (ZMod 2)),
    not_isSquare_one_add_single_one_of_two_eq_zero (CharP.cast_eq_zero_iff _ 2 2 |>.mpr dvd_rfl)⟩

/-- Positive rational witness: `single 2 1 = X ^ 2` is a square in `ℚ⸨X⸩`. -/
theorem isSquare_single_two_rat : IsSquare (single (2 : ℤ) (1 : ℚ)) :=
  ⟨single 1 1, by rw [single_mul_single, one_mul]; rfl⟩

/-- Positive rational witness: `1 + X` is a square in `ℚ⸨X⸩` via
`PaperLib.LaurentSeries.isSquare_of_constantCoeff_eq_one`. -/
theorem isSquare_one_add_X_rat : IsSquare ((1 + PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) :=
  isSquare_of_constantCoeff_eq_one (by simp)

/-- Positive witness for `PaperLib.LaurentSeries.sqrtXSubOne` over `AlgebraicClosure ℚ`: there
exists a unit power series `s : (AlgebraicClosure ℚ)⟦X⟧` squaring to `X - 1` (and hence
`single 1 1 - 1` in `(AlgebraicClosure ℚ)⸨X⸩`). -/
theorem exists_sqrtXSubOne_algebraicClosure_rat :
    ∃ s : (AlgebraicClosure ℚ)⟦X⟧, IsUnit s ∧ s ^ 2 = PowerSeries.X - 1 ∧
      (s : (AlgebraicClosure ℚ)⸨X⸩) ^ 2 = single 1 1 - 1 := by
  let _ : Invertible (2 : AlgebraicClosure ℚ) := invertibleOfNonzero (two_ne_zero)
  obtain ⟨i, hi⟩ := isQuadCubicClosedField_algebraicClosure_rat.isQuadClosedField.exists_sq_eq
    (-1 : AlgebraicClosure ℚ)
  exact ⟨sqrtXSubOne i, isUnit_sqrtXSubOne hi, sqrtXSubOne_sq_powerSeries hi, sqrtXSubOne_sq hi⟩

end Witnesses

end PaperLib.LaurentSeries
