module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.LowGenusEquations

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Low-Genus Rooted Orientable Map Generating Series: Genera `0` and `1`

This module solves the genus-`0` and genus-`1` Tutte functional equations from
`PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.LowGenusEquations` in the rational
parametrization `x(t) = t (1 - 3 t)`, establishing:

1. **Step 0 (Parametrization & radical reductions)**: `substEval tutteX` is injective on `ℚ⟦X⟧`,
   sends `mapRadical` to `1 - 6 t`, and converts `planarMapSeries`, `toroidalMapSeries`, and
   `genusTwoMapSeries` into cleared polynomial-denominator identities in `t`.
2. **Step 1 (Quadratic method for `g = 0`, 1-marked)**: proves Tutte's planar generating-series
   theorem `PaperLib.RootedMap.rootedOrientableMapSeries_zero_eq_planarMapSeries` and the closed
   form `tutteL y = (1 - (1 - t) y) * tutteSigma y` for all `y : A⟦X⟧`.
3. **Step 2 (Planar 2-marked series `M_0^{(2)}`)**: proves the pole-free unit-denominator formula
   `tutteSigma y₀ * tutteSigma y₁ * (tutteN y₀ y₁ + tutteSigma y₀ * tutteSigma y₁) *
     mapSeries2 0 tutteX y₀ y₁ = 2 * t * (1 - 2 t) * y₀ * y₁` and its diagonal specialization
   `tutteQ y ^ 2 * mapSeries2 0 tutteX y y = t * (1 - 2 t) * y ^ 2`.
4. **Step 3 (Toroidal 1-marked series `G_1` and `M_1^{(1)}`)**: proves the Arquès–Bender–Canfield
   toroidal generating-series theorem
   `PaperLib.RootedMap.rootedOrientableMapSeries_one_eq_toroidalMapSeries` and the closed formula
   `mapSeries1_one_eq` for `M_1^{(1)}(x(t); y)` used to solve genus `2`.

## References

* W. T. Tutte, "A Census of Planar Maps," *Canad. J. Math.* **15** (1963), 249–271,
  DOI: `10.4153/cjm-1963-029-x`.
* D. Arquès, "Relations fonctionnelles et dénombrement des cartes pointées sur le tore,"
  *J. Combin. Theory Ser. B* **43** (1987), no. 3, 253–274, DOI: `10.1016/0095-8956(87)90002-5`.
* E. A. Bender and E. R. Canfield, "The number of rooted maps on an orientable surface,"
  *J. Combin. Theory Ser. B* **53** (1991), no. 2, 293–299.
-/

public section

namespace PaperLib.RootedMap

open Finset
open scoped PowerSeries

/-! ### 1. Step 0: Rational Parametrization `x(t) = t (1 - 3 t)` and Radical Reductions -/

section Parametrization

/-- Invertibility of `2` in any commutative `ℚ`-algebra `A`. -/
@[instance_reducible]
noncomputable def algebraℚInvertibleTwo (A : Type*) [CommRing A] [Algebra ℚ A] :
    Invertible (2 : A) where
  invOf := algebraMap ℚ A (1 / 2)
  invOf_mul_self := by
    rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul]
    norm_num
  mul_invOf_self := by
    rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul]
    norm_num

variable {A : Type*} [CommRing A]

/-- Linear factor `1 - t` in `A⟦X⟧`. -/
noncomputable abbrev tutteF1 : A⟦X⟧ := 1 - PowerSeries.X

/-- Linear factor `1 - 2 t` in `A⟦X⟧`. -/
noncomputable abbrev tutteF2 : A⟦X⟧ := 1 - 2 * PowerSeries.X

/-- Linear factor `1 - 3 t` in `A⟦X⟧`. -/
noncomputable abbrev tutteF3 : A⟦X⟧ := 1 - 3 * PowerSeries.X

/-- Rationalized map radical `1 - 6 t = √(1 - 12 x(t))` in `A⟦X⟧`. -/
noncomputable abbrev tutteR : A⟦X⟧ := 1 - 6 * PowerSeries.X

/-- Rational edge-variable substitution `x(t) = t (1 - 3 t)` in `A⟦X⟧`. -/
noncomputable abbrev tutteX : A⟦X⟧ := PowerSeries.X * (1 - 3 * PowerSeries.X)

/-- Double-root locus `y*(t) = (1 - t)⁻¹` in `A⟦X⟧`. -/
@[expose] noncomputable def tutteYStar : A⟦X⟧ :=
  PowerSeries.invOfUnit (1 - PowerSeries.X) 1

/-- Quadratic discriminant factor `Q(t; y) = 1 - 2 t y - t (4 - 9 t) y^2` in `A⟦X⟧`. -/
noncomputable abbrev tutteQ (y : A⟦X⟧) : A⟦X⟧ :=
  1 - 2 * PowerSeries.X * y - PowerSeries.X * (4 - 9 * PowerSeries.X) * y ^ 2

/-- Formal square root `σ(t; y) = √Q(t; y)` with constant coefficient `1` in `A⟦X⟧`. -/
@[expose] noncomputable def tutteSigma [Algebra ℚ A] (y : A⟦X⟧) : A⟦X⟧ :=
  @PowerSeries.posSqrt A _ (algebraℚInvertibleTwo A) (tutteQ y)

/-- Bilinear kernel `N(t; y₀, y₁) = 1 - t (y₀ + y₁) - t (4 - 9 t) y₀ y₁` in `A⟦X⟧`. -/
noncomputable abbrev tutteN (y₀ y₁ : A⟦X⟧) : A⟦X⟧ :=
  1 - PowerSeries.X * (y₀ + y₁) - PowerSeries.X * (4 - 9 * PowerSeries.X) * y₀ * y₁

/-- Tutte quadratic-method linear combination `2 x y^2 (y - 1) M_0^{(1)}(y) + (x y^2 - y + 1)`. -/
noncomputable abbrev tutteL [Algebra ℚ A] (y : A⟦X⟧) : A⟦X⟧ :=
  2 * tutteX * y ^ 2 * (y - 1) * mapSeries1 0 tutteX y + (tutteX * y ^ 2 - y + 1)

/-- Tutte quadratic-method discriminant polynomial `Δ(y)`. -/
noncomputable abbrev tutteDelta [Algebra ℚ A] (y : A⟦X⟧) : A⟦X⟧ :=
  (tutteX * y ^ 2 - y + 1) ^ 2 -
    4 * tutteX * y ^ 2 * (y - 1) * (y - 1 - tutteX * y * mapSeries1 0 tutteX 1)

/-- Toroidal 1-marked numerator polynomial `P₁₁(t; y)`. -/
noncomputable abbrev tutteP11 (y : A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.X +
    PowerSeries.X * (1 - 5 * PowerSeries.X) * y +
    PowerSeries.X * (1 - 14 * PowerSeries.X + 27 * PowerSeries.X ^ 2) * y ^ 2 +
    (1 - 15 * PowerSeries.X + 73 * PowerSeries.X ^ 2 - 135 * PowerSeries.X ^ 3 +
      81 * PowerSeries.X ^ 4) * y ^ 3

lemma tutteF1_def : (tutteF1 : A⟦X⟧) = 1 - PowerSeries.X := rfl

lemma tutteF2_def : (tutteF2 : A⟦X⟧) = 1 - 2 * PowerSeries.X := rfl

lemma tutteF3_def : (tutteF3 : A⟦X⟧) = 1 - 3 * PowerSeries.X := rfl

lemma tutteR_def : (tutteR : A⟦X⟧) = 1 - 6 * PowerSeries.X := rfl

lemma tutteX_def : (tutteX : A⟦X⟧) = PowerSeries.X * (1 - 3 * PowerSeries.X) := rfl

lemma tutteQ_def (y : A⟦X⟧) :
    tutteQ y = 1 - 2 * PowerSeries.X * y - PowerSeries.X * (4 - 9 * PowerSeries.X) * y ^ 2 := rfl

lemma tutteN_def (y₀ y₁ : A⟦X⟧) :
    tutteN y₀ y₁ =
      1 - PowerSeries.X * (y₀ + y₁) - PowerSeries.X * (4 - 9 * PowerSeries.X) * y₀ * y₁ := rfl

lemma tutteP11_def (y : A⟦X⟧) :
    tutteP11 y =
      PowerSeries.X +
        PowerSeries.X * (1 - 5 * PowerSeries.X) * y +
        PowerSeries.X * (1 - 14 * PowerSeries.X + 27 * PowerSeries.X ^ 2) * y ^ 2 +
        (1 - 15 * PowerSeries.X + 73 * PowerSeries.X ^ 2 - 135 * PowerSeries.X ^ 3 +
          81 * PowerSeries.X ^ 4) * y ^ 3 := rfl

theorem constantCoeff_tutteX : PowerSeries.constantCoeff (tutteX (A := A)) = 0 := by
  simp [tutteX]

theorem coeff_one_tutteX : PowerSeries.coeff 1 (tutteX (A := A)) = 1 := by
  have h : (tutteX (A := A)) = PowerSeries.X - 3 * PowerSeries.X ^ 2 := by ring
  rw [h, map_sub, PowerSeries.coeff_X, ite_eq_left_iff.mpr (by intro hne; exact absurd rfl hne),
    PowerSeries.coeff_ofNat_mul, show PowerSeries.X ^ 2 = PowerSeries.X * PowerSeries.X by ring,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_X, mul_zero, sub_zero]

theorem constantCoeff_tutteF1 : PowerSeries.constantCoeff (tutteF1 (A := A)) = 1 := by
  simp [tutteF1]

theorem constantCoeff_tutteF2 : PowerSeries.constantCoeff (tutteF2 (A := A)) = 1 := by
  simp [tutteF2]

theorem constantCoeff_tutteF3 : PowerSeries.constantCoeff (tutteF3 (A := A)) = 1 := by
  simp [tutteF3]

theorem constantCoeff_tutteR : PowerSeries.constantCoeff (tutteR (A := A)) = 1 := by
  simp [tutteR]

theorem tutteF1_mul_tutteYStar : (tutteF1 (A := A)) * tutteYStar = 1 :=
  PowerSeries.mul_invOfUnit (1 - PowerSeries.X) 1 (by simp)

theorem tutteYStar_mul_tutteF1 : (tutteYStar (A := A)) * tutteF1 = 1 := by
  rw [mul_comm, tutteF1_mul_tutteYStar]

@[simp] theorem constantCoeff_tutteYStar : PowerSeries.constantCoeff (tutteYStar (A := A)) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (tutteF1_mul_tutteYStar (A := A))
  simpa [constantCoeff_tutteF1] using h

theorem constantCoeff_tutteQ (y : A⟦X⟧) : PowerSeries.constantCoeff (tutteQ y) = 1 := by
  simp [tutteQ]

theorem tutteSigma_sq [Algebra ℚ A] (y : A⟦X⟧) : tutteSigma y ^ 2 = tutteQ y :=
  @PowerSeries.posSqrt_sq A _ (algebraℚInvertibleTwo A) (tutteQ y) (constantCoeff_tutteQ y)

@[simp] theorem constantCoeff_tutteSigma [Algebra ℚ A] (y : A⟦X⟧) :
    PowerSeries.constantCoeff (tutteSigma y) = 1 :=
  @PowerSeries.constantCoeff_posSqrt A _ (algebraℚInvertibleTwo A) (tutteQ y)

theorem isUnit_tutteSigma [Algebra ℚ A] (y : A⟦X⟧) : IsUnit (tutteSigma y) :=
  @PowerSeries.isUnit_posSqrt A _ (algebraℚInvertibleTwo A) (tutteQ y)

@[simp] theorem tutteSigma_one [Algebra ℚ A] : tutteSigma (1 : A⟦X⟧) = tutteF3 := by
  refine (@PowerSeries.eq_posSqrt_of_sq_eq A _ (algebraℚInvertibleTwo A) (tutteQ 1) tutteF3
    (by simp [tutteF3]) (by ring)).symm

theorem tutteN_sq_sub (y₀ y₁ : A⟦X⟧) :
    tutteN y₀ y₁ ^ 2 - tutteQ y₀ * tutteQ y₁ =
      4 * PowerSeries.X * tutteF2 * (y₀ - y₁) ^ 2 := by
  ring

theorem tutteF1_sq_mul_tutteQ_ystar :
    tutteF1 ^ 2 * tutteQ (tutteYStar (A := A)) = tutteF2 * tutteR := by
  have hy := tutteF1_mul_tutteYStar (A := A)
  calc
    tutteF1 ^ 2 * tutteQ (tutteYStar (A := A))
      = tutteF1 ^ 2 - 2 * PowerSeries.X * tutteF1 * (tutteF1 * tutteYStar) -
          PowerSeries.X * (4 - 9 * PowerSeries.X) * (tutteF1 * tutteYStar) ^ 2 := by ring
    _ = tutteF1 ^ 2 - 2 * PowerSeries.X * tutteF1 * 1 -
          PowerSeries.X * (4 - 9 * PowerSeries.X) * 1 ^ 2 := by rw [hy]
    _ = tutteF2 * tutteR := by ring

theorem evalPoly_tutteX {R : Type*} [CommRing R] (e : R →+* A⟦X⟧) (y : A⟦X⟧) :
    evalPoly e y (tutteX (A := Polynomial R)) = tutteX := by
  simp [tutteX, map_mul, map_sub, map_one, map_ofNat, evalPoly_X]

theorem evalPoly_tutteF1 {R : Type*} [CommRing R] (e : R →+* A⟦X⟧) (y : A⟦X⟧) :
    evalPoly e y (tutteF1 (A := Polynomial R)) = tutteF1 := by
  simp [tutteF1, map_sub, map_one, evalPoly_X]

theorem evalPoly_tutteF2 {R : Type*} [CommRing R] (e : R →+* A⟦X⟧) (y : A⟦X⟧) :
    evalPoly e y (tutteF2 (A := Polynomial R)) = tutteF2 := by
  simp [tutteF2, map_sub, map_one, map_mul, map_ofNat, evalPoly_X]

theorem evalPoly_tutteF3 {R : Type*} [CommRing R] (e : R →+* A⟦X⟧) (y : A⟦X⟧) :
    evalPoly e y (tutteF3 (A := Polynomial R)) = tutteF3 := by
  simp [tutteF3, map_sub, map_one, map_mul, map_ofNat, evalPoly_X]

theorem evalPoly_tutteR {R : Type*} [CommRing R] (e : R →+* A⟦X⟧) (y : A⟦X⟧) :
    evalPoly e y (tutteR (A := Polynomial R)) = tutteR := by
  simp [tutteR, map_sub, map_one, map_mul, map_ofNat, evalPoly_X]

theorem evalPoly_tutteQ {R : Type*} [CommRing R] (e : R →+* A⟦X⟧) (y : A⟦X⟧)
    (u : (Polynomial R)⟦X⟧) :
    evalPoly e y (tutteQ u) = tutteQ (evalPoly e y u) := by
  simp [tutteQ, map_sub, map_mul, map_pow, map_one, map_ofNat, evalPoly_X]

theorem evalPoly_tutteSigma [Algebra ℚ A] {R : Type*} [CommRing R] [Algebra ℚ R]
    (e : R →+* A⟦X⟧) (y : A⟦X⟧) (u : (Polynomial R)⟦X⟧) :
    evalPoly e y (tutteSigma u) = tutteSigma (evalPoly e y u) := by
  rw [tutteSigma, tutteSigma,
    @evalPoly_posSqrt A _ R _ (algebraℚInvertibleTwo (Polynomial R)) (algebraℚInvertibleTwo A)
      e y (tutteQ u) (constantCoeff_tutteQ u),
    evalPoly_tutteQ]

theorem evalPoly_tutteN {R : Type*} [CommRing R] (e : R →+* A⟦X⟧) (y : A⟦X⟧)
    (u v : (Polynomial R)⟦X⟧) :
    evalPoly e y (tutteN u v) = tutteN (evalPoly e y u) (evalPoly e y v) := by
  simp [tutteN, map_sub, map_add, map_mul, map_one, map_ofNat, evalPoly_X]

theorem evalPoly_tutteP11 {R : Type*} [CommRing R] (e : R →+* A⟦X⟧) (y : A⟦X⟧)
    (u : (Polynomial R)⟦X⟧) :
    evalPoly e y (tutteP11 u) = tutteP11 (evalPoly e y u) := by
  simp [tutteP11, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, evalPoly_X]

theorem substEval_tutteX_injective :
    Function.Injective (substEval (tutteX (A := ℚ)) constantCoeff_tutteX) :=
  substEval_injective constantCoeff_tutteX (by rw [coeff_one_tutteX]; exact isUnit_one)

theorem substEval_tutteX_mapRadical :
    substEval (tutteX (A := ℚ)) constantCoeff_tutteX mapRadical = tutteR := by
  have hsq : (substEval (tutteX (A := ℚ)) constantCoeff_tutteX mapRadical) ^ 2 = tutteR ^ 2 := by
    rw [← map_pow, mapRadical_sq, map_sub, map_one, map_mul, map_ofNat, substEval_X]
    ring
  have hfac : (substEval (tutteX (A := ℚ)) constantCoeff_tutteX mapRadical - tutteR) *
      (substEval (tutteX (A := ℚ)) constantCoeff_tutteX mapRadical + tutteR) = 0 := by
    linear_combination hsq
  have hne : substEval (tutteX (A := ℚ)) constantCoeff_tutteX mapRadical + tutteR ≠ 0 := by
    intro h0
    have hc := congrArg PowerSeries.constantCoeff h0
    rw [map_add, constantCoeff_substEval, constantCoeff_mapRadical, constantCoeff_tutteR,
      map_zero] at hc
    norm_num at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)

/-- Reduction of `rootedOrientableMapSeries 0 = planarMapSeries` to the `t`-parametrized identity
`(1 - 3 t)^2 G_0(x(t)) = 1 - 4 t`. -/
theorem eq_planarMapSeries_of_tutteF3_sq_mul
    (h : tutteF3 ^ 2 * mapSeries1 0 (tutteX (A := ℚ)) 1 = 1 - 4 * PowerSeries.X) :
    rootedOrientableMapSeries 0 = planarMapSeries := by
  apply substEval_tutteX_injective
  have hp := congrArg (substEval (tutteX (A := ℚ)) constantCoeff_tutteX)
    planarMapDenom_mul_planarMapSeries
  simp only [map_mul, map_add, map_pow, map_one, map_ofNat, substEval_tutteX_mapRadical] at hp
  have hden : 3 * (tutteR + 1 : ℚ⟦X⟧) ^ 2 = 12 * tutteF3 ^ 2 := by ring
  have hrhs : 4 * (2 * tutteR + 1 : ℚ⟦X⟧) = 12 * (1 - 4 * PowerSeries.X) := by ring
  rw [hden, hrhs] at hp
  have hlhs : (12 : ℚ⟦X⟧) * tutteF3 ^ 2 * substEval (tutteX (A := ℚ)) constantCoeff_tutteX
      (rootedOrientableMapSeries 0) = 12 * (1 - 4 * PowerSeries.X) := by
    rw [← mapSeries1_one_eq_substEval 0 constantCoeff_tutteX]
    calc
      (12 : ℚ⟦X⟧) * tutteF3 ^ 2 * mapSeries1 0 tutteX 1
        = 12 * (tutteF3 ^ 2 * mapSeries1 0 tutteX 1) := by ring
      _ = 12 * (1 - 4 * PowerSeries.X) := by rw [h]
  have hunit : IsUnit (12 * tutteF3 ^ 2 : ℚ⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by
      simp only [map_mul, map_ofNat, map_pow, constantCoeff_tutteF3]
      norm_num)
  exact hunit.mul_left_cancel (hlhs.trans hp.symm)

/-- Reduction of `rootedOrientableMapSeries 1 = toroidalMapSeries` to the `t`-parametrized
identity `(1 - 2 t) (1 - 6 t)^2 G_1(x(t)) = t^2`. -/
theorem eq_toroidalMapSeries_of_tutteF2_mul_sq_mul
    (h : tutteF2 * tutteR ^ 2 * mapSeries1 1 (tutteX (A := ℚ)) 1 = PowerSeries.X ^ 2) :
    rootedOrientableMapSeries 1 = toroidalMapSeries := by
  apply substEval_tutteX_injective
  have hp := congrArg (substEval (tutteX (A := ℚ)) constantCoeff_tutteX)
    toroidalMapDenom_mul_toroidalMapSeries
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat,
    substEval_tutteX_mapRadical] at hp
  have hden : 12 * tutteR ^ 2 * (tutteR + 2 : ℚ⟦X⟧) = 36 * (tutteF2 * tutteR ^ 2) := by ring
  have hrhs : (tutteR - 1 : ℚ⟦X⟧) ^ 2 = 36 * PowerSeries.X ^ 2 := by ring
  rw [hden, hrhs] at hp
  have hlhs : (36 : ℚ⟦X⟧) * (tutteF2 * tutteR ^ 2) *
      substEval (tutteX (A := ℚ)) constantCoeff_tutteX (rootedOrientableMapSeries 1) =
      36 * PowerSeries.X ^ 2 := by
    rw [← mapSeries1_one_eq_substEval 1 constantCoeff_tutteX]
    calc
      (36 : ℚ⟦X⟧) * (tutteF2 * tutteR ^ 2) * mapSeries1 1 tutteX 1
        = 36 * (tutteF2 * tutteR ^ 2 * mapSeries1 1 tutteX 1) := by ring
      _ = 36 * PowerSeries.X ^ 2 := by rw [h]
  have hunit : IsUnit (36 * (tutteF2 * tutteR ^ 2) : ℚ⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by
      simp only [map_mul, map_ofNat, map_pow, constantCoeff_tutteF2, constantCoeff_tutteR]
      norm_num)
  exact hunit.mul_left_cancel (hlhs.trans hp.symm)

/-- Reduction of `rootedOrientableMapSeries 2 = genusTwoMapSeries` to the `t`-parametrized
identity `(1 - 6 t)^7 (1 - 2 t)^4 G_2(x(t)) = t^4 (1 - 3 t)^2 (21 - 210 t + 885 t^2 - 1908 t^3 +
1764 t^4)`. -/
theorem eq_genusTwoMapSeries_of_tutteR_pow_mul
    (h : tutteR ^ 7 * tutteF2 ^ 4 * mapSeries1 2 (tutteX (A := ℚ)) 1 =
      PowerSeries.X ^ 4 * tutteF3 ^ 2 *
        (21 - 210 * PowerSeries.X + 885 * PowerSeries.X ^ 2 -
          1908 * PowerSeries.X ^ 3 + 1764 * PowerSeries.X ^ 4)) :
    rootedOrientableMapSeries 2 = genusTwoMapSeries := by
  apply substEval_tutteX_injective
  have hp := congrArg (substEval (tutteX (A := ℚ)) constantCoeff_tutteX)
    genusTwoMapDenom_mul_genusTwoMapSeries
  have haeval : Polynomial.aeval mapRadical genusTwoNumeratorPoly =
      49 * mapRadical ^ 4 + 122 * mapRadical ^ 3 + 225 * mapRadical ^ 2 +
        248 * mapRadical + 112 := by
    rw [genusTwoNumeratorPoly_def]
    simp [map_add, map_mul, map_pow, map_ofNat]
  rw [haeval] at hp
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat,
    substEval_tutteX_mapRadical] at hp
  have hden : 2304 * tutteR ^ 7 * (tutteR + 2 : ℚ⟦X⟧) ^ 4 =
      186624 * (tutteR ^ 7 * tutteF2 ^ 4) := by ring
  have hrhs : (tutteR - 1 : ℚ⟦X⟧) ^ 4 * (tutteR + 1) ^ 2 *
      (49 * tutteR ^ 4 + 122 * tutteR ^ 3 + 225 * tutteR ^ 2 + 248 * tutteR + 112) =
      186624 * (PowerSeries.X ^ 4 * tutteF3 ^ 2 *
        (21 - 210 * PowerSeries.X + 885 * PowerSeries.X ^ 2 -
          1908 * PowerSeries.X ^ 3 + 1764 * PowerSeries.X ^ 4)) := by ring
  rw [hden, hrhs] at hp
  have hlhs : (186624 : ℚ⟦X⟧) * (tutteR ^ 7 * tutteF2 ^ 4) *
      substEval (tutteX (A := ℚ)) constantCoeff_tutteX (rootedOrientableMapSeries 2) =
      186624 * (PowerSeries.X ^ 4 * tutteF3 ^ 2 *
        (21 - 210 * PowerSeries.X + 885 * PowerSeries.X ^ 2 -
          1908 * PowerSeries.X ^ 3 + 1764 * PowerSeries.X ^ 4)) := by
    rw [← mapSeries1_one_eq_substEval 2 constantCoeff_tutteX]
    calc
      (186624 : ℚ⟦X⟧) * (tutteR ^ 7 * tutteF2 ^ 4) * mapSeries1 2 tutteX 1
        = 186624 * (tutteR ^ 7 * tutteF2 ^ 4 * mapSeries1 2 tutteX 1) := by ring
      _ = _ := by rw [h]
  have hunit : IsUnit (186624 * (tutteR ^ 7 * tutteF2 ^ 4) : ℚ⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by
      simp only [map_mul, map_ofNat, map_pow, constantCoeff_tutteF2, constantCoeff_tutteR]
      norm_num)
  exact hunit.mul_left_cancel (hlhs.trans hp.symm)

end Parametrization

/-! ### 2. Step 1: Quadratic Method for Genus `0` (`G_0` and `M_0^{(1)}`) -/

section Step1Planar

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Completing the square in `tutte_eq_0_1` gives `tutteL y ^ 2 = tutteDelta y`. -/
theorem tutteL_sq (y : A⟦X⟧) : tutteL y ^ 2 = tutteDelta y := by
  have h := tutte_eq_0_1 (A := A) constantCoeff_tutteX y
  calc
    tutteL y ^ 2
      = tutteDelta y + 4 * tutteX * y ^ 2 * (y - 1) *
          (tutteX * y ^ 2 * (y - 1) * mapSeries1 0 tutteX y ^ 2 +
            (tutteX * y ^ 2 - y + 1) * mapSeries1 0 tutteX y +
            (y - 1 - tutteX * y * mapSeries1 0 tutteX 1)) := by ring
    _ = tutteDelta y := by rw [h, mul_zero, add_zero]

private lemma coeff_pow_eq_of_coeff_eq {u v : ℚ⟦X⟧} {m : ℕ}
    (h : ∀ k ≤ m, PowerSeries.coeff k u = PowerSeries.coeff k v) :
    ∀ d : ℕ, ∀ k ≤ m, PowerSeries.coeff k (u ^ d) = PowerSeries.coeff k (v ^ d)
  | 0, k, _ => by simp
  | d + 1, k, hk => by
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hp
    rw [coeff_pow_eq_of_coeff_eq h d p.1 (by omega), h p.2 (by omega)]

private lemma coeff_mapSeries1_eq_of_coeff_eq {u v : ℚ⟦X⟧} {m : ℕ}
    (h : ∀ k ≤ m, PowerSeries.coeff k u = PowerSeries.coeff k v) (k : ℕ) (hk : k ≤ m) :
    PowerSeries.coeff k (mapSeries1 0 tutteX u) = PowerSeries.coeff k (mapSeries1 0 tutteX v) := by
  rw [mapSeries1_def, mapSeries1_def, coeff_evalAtX, coeff_evalAtX]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hsum := Finset.mem_antidiagonal.mp hp
  congr 1
  simp only [poly1_def, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_pow_eq_of_coeff_eq h d p.1 (by omega)]

private noncomputable def step1RHS (u : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  1 + tutteX * (u ^ 2 * (1 + 2 * (u - 1) * mapSeries1 0 tutteX u))

private lemma coeff_step1RHS_eq_of_coeff_lt {u v : ℚ⟦X⟧} {N : ℕ}
    (h : ∀ k < N, PowerSeries.coeff k u = PowerSeries.coeff k v) :
    PowerSeries.coeff N (step1RHS u) = PowerSeries.coeff N (step1RHS v) := by
  rw [step1RHS, step1RHS, map_add, map_add]
  congr 1
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hsum := Finset.mem_antidiagonal.mp hp
  rcases eq_or_ne p.1 0 with h0 | hpos
  · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_tutteX, zero_mul, zero_mul]
  · congr 1
    have hlt : p.2 < N := by omega
    have hle : ∀ k ≤ p.2, PowerSeries.coeff k u = PowerSeries.coeff k v := fun k hk ↦
      h k (by omega)
    have hmul : ∀ {a₁ a₂ b₁ b₂ : ℚ⟦X⟧},
        (∀ k ≤ p.2, PowerSeries.coeff k a₁ = PowerSeries.coeff k a₂) →
        (∀ k ≤ p.2, PowerSeries.coeff k b₁ = PowerSeries.coeff k b₂) →
        ∀ k ≤ p.2, PowerSeries.coeff k (a₁ * b₁) = PowerSeries.coeff k (a₂ * b₂) := by
      intro a₁ a₂ b₁ b₂ ha hb k hk
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqs := Finset.mem_antidiagonal.mp hq
      rw [ha q.1 (by omega), hb q.2 (by omega)]
    have hsq := coeff_pow_eq_of_coeff_eq hle 2
    have hsub : ∀ k ≤ p.2, PowerSeries.coeff k (u - 1) = PowerSeries.coeff k (v - 1) :=
      fun k hk ↦ by rw [map_sub, map_sub, hle k hk]
    have h2 : ∀ k ≤ p.2, PowerSeries.coeff k (2 * (u - 1)) = PowerSeries.coeff k (2 * (v - 1)) :=
      fun k hk ↦ by rw [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul, hsub k hk]
    have hm := coeff_mapSeries1_eq_of_coeff_eq hle
    have hadd : ∀ k ≤ p.2,
        PowerSeries.coeff k (1 + 2 * (u - 1) * mapSeries1 0 tutteX u) =
        PowerSeries.coeff k (1 + 2 * (v - 1) * mapSeries1 0 tutteX v) := fun k hk ↦ by
      rw [map_add, map_add, hmul h2 hm k hk]
    exact hmul hsq hadd p.2 le_rfl

private noncomputable def doubleRootCoeff : ℕ → ℚ :=
  Nat.strongRec fun N ih ↦
    PowerSeries.coeff N (step1RHS (PowerSeries.mk fun k ↦ if h : k < N then ih k h else 0))

private noncomputable def doubleRootSeries : ℚ⟦X⟧ :=
  PowerSeries.mk doubleRootCoeff

private lemma doubleRootSeries_eq : doubleRootSeries = step1RHS doubleRootSeries := by
  ext N
  rw [doubleRootSeries, PowerSeries.coeff_mk]
  unfold doubleRootCoeff
  rw [Nat.strongRec_eq]
  refine coeff_step1RHS_eq_of_coeff_lt fun k hk ↦ ?_
  rw [PowerSeries.coeff_mk, dite_eq_left_iff.mpr (fun h ↦ absurd hk h), PowerSeries.coeff_mk]

private lemma constantCoeff_doubleRootSeries :
    PowerSeries.constantCoeff doubleRootSeries = 1 := by
  rw [doubleRootSeries_eq, step1RHS, map_add, map_one, map_mul, constantCoeff_tutteX, zero_mul,
    add_zero]

private lemma coeff_one_doubleRootSeries :
    PowerSeries.coeff 1 doubleRootSeries = 1 := by
  have had0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
  rw [doubleRootSeries_eq, step1RHS, map_add, PowerSeries.coeff_one,
    ite_eq_right_iff.mpr (by omega), zero_add, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, had0, Finset.sum_singleton]
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_X,
    zero_add, coeff_one_tutteX, one_mul, map_mul, map_pow, map_add, map_sub, map_one, map_ofNat,
    constantCoeff_doubleRootSeries]
  ring

private lemma tutteL_doubleRootSeries : tutteL doubleRootSeries = 0 := by
  have h := doubleRootSeries_eq
  rw [step1RHS] at h
  calc
    tutteL doubleRootSeries
      = (1 + tutteX * (doubleRootSeries ^ 2 *
          (1 + 2 * (doubleRootSeries - 1) * mapSeries1 0 tutteX doubleRootSeries))) -
        doubleRootSeries := by ring
    _ = 0 := by rw [← h, sub_self]

/-- Derivative of `tutteDelta y` with respect to `y`. -/
private noncomputable abbrev tutteDeltaDeriv (y : A⟦X⟧) : A⟦X⟧ :=
  2 * (tutteX * y ^ 2 - y + 1) * (2 * tutteX * y - 1) -
    4 * tutteX *
      ((3 * y ^ 2 - 2 * y) * (y - 1 - tutteX * y * mapSeries1 0 tutteX 1) +
        y ^ 2 * (y - 1) * (1 - tutteX * mapSeries1 0 tutteX 1))

private lemma deriv_mul_poly {R : Type*} [CommRing R] (a b : Polynomial R) :
    Polynomial.derivative.toAddMonoidHom (a * b) =
      a * Polynomial.derivative.toAddMonoidHom b +
        Polynomial.derivative.toAddMonoidHom a * b := by
  change Polynomial.derivative (a * b) = a * Polynomial.derivative b + Polynomial.derivative a * b
  rw [Polynomial.derivative_mul]
  ring

private lemma coeffDeriv_ofNat_poly {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    coeffDeriv (Polynomial.derivative.toAddMonoidHom (R := R))
      (OfNat.ofNat n : (Polynomial R)⟦X⟧) = 0 := by
  rw [show (OfNat.ofNat n : (Polynomial R)⟦X⟧) = PowerSeries.C (OfNat.ofNat n) by
    rw [map_ofNat], coeffDeriv_C]
  change PowerSeries.C (Polynomial.derivative (OfNat.ofNat n : Polynomial R)) = 0
  simp

private lemma coeffDeriv_tutteX_poly {R : Type*} [CommRing R] :
    coeffDeriv (Polynomial.derivative.toAddMonoidHom (R := R))
      (tutteX (A := Polynomial R)) = 0 := by
  let d : Polynomial R →+ Polynomial R := Polynomial.derivative.toAddMonoidHom
  have hd : ∀ a b, d (a * b) = a * d b + d a * b := deriv_mul_poly
  rw [tutteX, coeffDeriv_mul d hd, coeffDeriv_X d hd, zero_mul, add_zero, coeffDeriv_sub,
    coeffDeriv_one d hd, coeffDeriv_mul d hd, coeffDeriv_X d hd, coeffDeriv_ofNat_poly 3]
  ring

private lemma doubleRootSeries_eq_tutteYStar : doubleRootSeries = tutteYStar := by
  let d : Polynomial ℚ →+ Polynomial ℚ := Polynomial.derivative.toAddMonoidHom
  have hd : ∀ a b : Polynomial ℚ, d (a * b) = a * d b + d a * b := deriv_mul_poly
  let Yp : (Polynomial ℚ)⟦X⟧ := PowerSeries.C Polynomial.X
  have hdY : coeffDeriv d Yp = 1 := by
    rw [coeffDeriv_C]
    change PowerSeries.C (Polynomial.derivative (Polynomial.X : Polynomial ℚ)) = 1
    simp
  have hd_tutteX : coeffDeriv d (tutteX (A := Polynomial ℚ)) = 0 := coeffDeriv_tutteX_poly
  have hd_G0 : coeffDeriv d (mapSeries1 0 (tutteX (A := Polynomial ℚ)) 1) = 0 := by
    rw [mapSeries1_def, coeffDeriv_evalAtX d hd hd_tutteX]
    have hz : ∀ n, coeffDeriv d (poly1 (A := Polynomial ℚ) 0 n 1) = 0 := fun n ↦ by
      rw [poly1_def, coeffDeriv_sum]
      refine Finset.sum_eq_zero fun d₀ _ ↦ ?_
      rw [one_pow, mul_one, coeffDeriv_C]
      change PowerSeries.C (Polynomial.derivative (Polynomial.C _)) = 0
      simp
    simp only [hz, evalAtX_zero]
  have hsq_p : tutteL Yp ^ 2 = tutteDelta Yp := tutteL_sq Yp
  have hderiv_p : 2 * tutteL Yp * coeffDeriv d (tutteL Yp) = tutteDeltaDeriv Yp := by
    have h1 := congrArg (coeffDeriv d) hsq_p
    rw [coeffDeriv_pow d hd (tutteL Yp) 2] at h1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h1
    rw [h1]
    have hstep1 : coeffDeriv d (tutteX * Yp ^ 2 - Yp + 1) = 2 * tutteX * Yp - 1 := by
      rw [coeffDeriv_add, coeffDeriv_sub, coeffDeriv_one d hd, coeffDeriv_mul d hd, hd_tutteX,
        zero_mul, add_zero, coeffDeriv_pow d hd Yp 2, hdY]
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    have hstep2 : coeffDeriv d ((tutteX * Yp ^ 2 - Yp + 1) ^ 2) =
        2 * (tutteX * Yp ^ 2 - Yp + 1) * (2 * tutteX * Yp - 1) := by
      rw [coeffDeriv_pow d hd _ 2, hstep1]
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    have hstep3 : coeffDeriv d (4 * tutteX * Yp ^ 2 * (Yp - 1) *
        (Yp - 1 - tutteX * Yp * mapSeries1 0 tutteX 1)) =
        4 * tutteX * ((3 * Yp ^ 2 - 2 * Yp) * (Yp - 1 - tutteX * Yp * mapSeries1 0 tutteX 1) +
          Yp ^ 2 * (Yp - 1) * (1 - tutteX * mapSeries1 0 tutteX 1)) := by
      rw [coeffDeriv_mul d hd, coeffDeriv_mul d hd, coeffDeriv_mul d hd, coeffDeriv_mul d hd,
        coeffDeriv_ofNat_poly 4, hd_tutteX, coeffDeriv_pow d hd Yp 2, coeffDeriv_sub,
        coeffDeriv_sub, coeffDeriv_one d hd, coeffDeriv_mul d hd,
        coeffDeriv_mul d hd, hd_tutteX, hd_G0, hdY]
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    rw [tutteDelta, coeffDeriv_sub, hstep2, hstep3]
  -- Evaluate both `tutteL_sq` and `hderiv_p` at `Y = doubleRootSeries`.
  have he : ∀ q : ℚ, PowerSeries.C (algebraMap ℚ ℚ q) = qC q := fun _ ↦ rfl
  have hev_G0 : evalPoly (PowerSeries.C (R := ℚ)) doubleRootSeries
      (mapSeries1 0 (tutteX (A := Polynomial ℚ)) 1) =
      mapSeries1 0 (tutteX (A := ℚ)) 1 := by
    rw [evalPoly_mapSeries1 _ he _ constantCoeff_tutteX, evalPoly_tutteX, map_one]
  have hev_L : evalPoly (PowerSeries.C (R := ℚ)) doubleRootSeries (tutteL Yp) =
      tutteL doubleRootSeries := by
    dsimp only [Yp]
    simp only [tutteL, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, evalPoly_X,
      evalPoly_C_X, evalPoly_mapSeries1 _ he _ constantCoeff_tutteX]
  have hD0 : tutteDelta doubleRootSeries = 0 := by
    rw [← tutteL_sq doubleRootSeries, tutteL_doubleRootSeries]; ring
  have hD1 : tutteDeltaDeriv doubleRootSeries = 0 := by
    have h2 := congrArg (evalPoly (PowerSeries.C (R := ℚ)) doubleRootSeries) hderiv_p
    rw [map_mul, map_mul, map_ofNat, hev_L, tutteL_doubleRootSeries, mul_zero, zero_mul] at h2
    have hrhs : evalPoly (PowerSeries.C (R := ℚ)) doubleRootSeries (tutteDeltaDeriv Yp) =
        tutteDeltaDeriv doubleRootSeries := by
      dsimp only [Yp]
      simp only [tutteDeltaDeriv, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
        evalPoly_X, evalPoly_C_X, hev_G0]
    rw [hrhs] at h2
    exact h2.symm
  -- Eliminate `G_0` and factor the resulting quartic.
  have helim : (tutteX * doubleRootSeries ^ 2 + (2 * doubleRootSeries - 3) *
      (doubleRootSeries - 1)) * (tutteX * doubleRootSeries ^ 2 + (doubleRootSeries - 1)) = 0 := by
    have h0 : (4 * doubleRootSeries - 3) * tutteDelta doubleRootSeries -
        doubleRootSeries * (doubleRootSeries - 1) * tutteDeltaDeriv doubleRootSeries = 0 := by
      rw [hD0, hD1]; ring
    calc
      (tutteX * doubleRootSeries ^ 2 + (2 * doubleRootSeries - 3) * (doubleRootSeries - 1)) *
          (tutteX * doubleRootSeries ^ 2 + (doubleRootSeries - 1))
        = (4 * doubleRootSeries - 3) * tutteDelta doubleRootSeries -
            doubleRootSeries * (doubleRootSeries - 1) * tutteDeltaDeriv doubleRootSeries := by ring
      _ = 0 := h0
  have hfac2_ne : tutteX * doubleRootSeries ^ 2 + (doubleRootSeries - 1) ≠ 0 := by
    intro h0
    have had0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
    have hc := congrArg (PowerSeries.coeff 1) h0
    rw [map_add, map_sub, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), sub_zero,
      coeff_one_doubleRootSeries, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      had0, Finset.sum_singleton] at hc
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_tutteX, zero_mul,
      zero_add, coeff_one_tutteX, one_mul, map_pow, constantCoeff_doubleRootSeries, map_zero] at hc
    norm_num at hc
  have hquadY : tutteX * doubleRootSeries ^ 2 +
      (2 * doubleRootSeries - 3) * (doubleRootSeries - 1) = 0 :=
    (mul_eq_zero.mp helim).resolve_right hfac2_ne
  have hquadS : tutteX * (tutteYStar (A := ℚ)) ^ 2 +
      (2 * tutteYStar - 3) * (tutteYStar - 1) = 0 := by
    have hunit : IsUnit (tutteF1 ^ 2 : ℚ⟦X⟧) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [constantCoeff_tutteF1])
    refine hunit.mul_left_cancel ?_
    rw [mul_zero]
    have hy := tutteF1_mul_tutteYStar (A := ℚ)
    calc
      (tutteF1 ^ 2 : ℚ⟦X⟧) * (tutteX * tutteYStar ^ 2 + (2 * tutteYStar - 3) * (tutteYStar - 1))
        = tutteX * (tutteF1 * tutteYStar) ^ 2 +
            (2 * (tutteF1 * tutteYStar) - 3 * tutteF1) * (tutteF1 * tutteYStar - tutteF1) := by ring
      _ = tutteX * 1 ^ 2 + (2 * 1 - 3 * tutteF1) * (1 - tutteF1) := by rw [hy]
      _ = 0 := by ring
  have hdiff : (doubleRootSeries - tutteYStar) *
      (tutteX * (doubleRootSeries + tutteYStar) + 2 * (doubleRootSeries + tutteYStar) - 5) = 0 := by
    calc
      _ = (tutteX * doubleRootSeries ^ 2 + (2 * doubleRootSeries - 3) * (doubleRootSeries - 1)) -
          (tutteX * tutteYStar ^ 2 + (2 * tutteYStar - 3) * (tutteYStar - 1)) := by ring
      _ = 0 := by rw [hquadY, hquadS, sub_self]
  have hne : tutteX * (doubleRootSeries + tutteYStar) +
      2 * (doubleRootSeries + tutteYStar) - 5 ≠ 0 := by
    intro h0
    have hc := congrArg PowerSeries.constantCoeff h0
    simp only [map_sub, map_add, map_mul, map_ofNat,
      constantCoeff_doubleRootSeries, constantCoeff_tutteYStar, map_zero] at hc
    norm_num at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne)

/-- Cleared `t`-parametrized planar map series identity `(1 - 3 t)^2 G_0(x(t)) = 1 - 4 t`. -/
theorem tutteF3_sq_mul_mapSeries1_zero_one :
    tutteF3 ^ 2 * mapSeries1 0 (tutteX (A := A)) 1 = 1 - 4 * PowerSeries.X := by
  have hQ : tutteF3 ^ 2 * mapSeries1 0 (tutteX (A := ℚ)) 1 = 1 - 4 * PowerSeries.X := by
    have hD0 : tutteDelta (tutteYStar (A := ℚ)) = 0 := by
      rw [← doubleRootSeries_eq_tutteYStar, ← tutteL_sq, tutteL_doubleRootSeries]; ring
    have h4 : 4 * PowerSeries.X ^ 3 *
        (tutteF3 ^ 2 * mapSeries1 0 (tutteX (A := ℚ)) 1 - (1 - 4 * PowerSeries.X)) = 0 := by
      have hy := tutteF1_mul_tutteYStar (A := ℚ)
      calc
        4 * PowerSeries.X ^ 3 *
            (tutteF3 ^ 2 * mapSeries1 0 (tutteX (A := ℚ)) 1 - (1 - 4 * PowerSeries.X))
          = (tutteX * 1 ^ 2 - tutteF1 * 1 + tutteF1 ^ 2) ^ 2 -
              4 * tutteX * 1 ^ 2 * (1 - tutteF1) *
                (1 - tutteF1 - tutteX * 1 * mapSeries1 0 tutteX 1) := by ring
        _ = (tutteX * (tutteF1 * tutteYStar) ^ 2 - tutteF1 * (tutteF1 * tutteYStar) +
              tutteF1 ^ 2) ^ 2 -
            4 * tutteX * (tutteF1 * tutteYStar) ^ 2 * (tutteF1 * tutteYStar - tutteF1) *
              (tutteF1 * tutteYStar - tutteF1 -
                tutteX * (tutteF1 * tutteYStar) * mapSeries1 0 tutteX 1) := by rw [hy]
        _ = tutteF1 ^ 4 * tutteDelta (tutteYStar (A := ℚ)) := by ring
        _ = 0 := by rw [hD0, mul_zero]
    have hX3 : (4 * PowerSeries.X ^ 3 : ℚ⟦X⟧) ≠ 0 := by
      intro h0
      have hc := congrArg (PowerSeries.coeff 3) h0
      rw [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_X_pow_self, mul_one, map_zero] at hc
      norm_num at hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left hX3)
  have hm := congrArg (PowerSeries.map (algebraMap ℚ A)) hQ
  have hmap_ms : PowerSeries.map (algebraMap ℚ A) (mapSeries1 0 (tutteX (A := ℚ)) 1) =
      mapSeries1 0 (tutteX (A := A)) 1 := by
    ext N
    rw [PowerSeries.coeff_map, mapSeries1_def, mapSeries1_def, coeff_evalAtX, coeff_evalAtX,
      map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hp : PowerSeries.map (algebraMap ℚ A) (poly1 0 n 1 * tutteX ^ n) =
        poly1 0 n 1 * tutteX ^ n := by
      simp [poly1_def, tutteX, map_sum, map_mul, map_pow, map_sub, map_one, map_ofNat]
    rw [← PowerSeries.coeff_map, hp]
  simpa [tutteF3, map_sub, map_mul, map_pow, map_one, map_ofNat, hmap_ms] using hm

/-- **Tutte's planar generating-series theorem (standard axioms)**:
`rootedOrientableMapSeries 0 = planarMapSeries`. -/
theorem rootedOrientableMapSeries_zero_eq_planarMapSeries :
    rootedOrientableMapSeries 0 = planarMapSeries :=
  eq_planarMapSeries_of_tutteF3_sq_mul tutteF3_sq_mul_mapSeries1_zero_one

/-- Exact closed form of the Tutte linear factor `tutteL y = (1 - (1 - t) y) * tutteSigma y`
for all `y : A⟦X⟧`. -/
theorem tutteL_eq (y : A⟦X⟧) : tutteL y = (1 - tutteF1 * y) * tutteSigma y := by
  have hpoly : tutteL (PowerSeries.C (Polynomial.X : Polynomial ℚ)) =
      (1 - tutteF1 * PowerSeries.C Polynomial.X) *
        tutteSigma (PowerSeries.C (Polynomial.X : Polynomial ℚ)) := by
    let Yp : (Polynomial ℚ)⟦X⟧ := PowerSeries.C Polynomial.X
    have hG0 := tutteF3_sq_mul_mapSeries1_zero_one (A := Polynomial ℚ)
    have hsq : tutteF3 ^ 2 * (tutteL Yp ^ 2 - ((1 - tutteF1 * Yp) * tutteSigma Yp) ^ 2) = 0 := by
      rw [tutteL_sq Yp, mul_pow, tutteSigma_sq Yp]
      calc
        tutteF3 ^ 2 * (tutteDelta Yp - (1 - tutteF1 * Yp) ^ 2 * tutteQ Yp)
          = tutteF3 ^ 2 * (tutteX * Yp ^ 2 - Yp + 1) ^ 2 -
              4 * tutteX * Yp ^ 2 * (Yp - 1) *
                (tutteF3 ^ 2 * (Yp - 1) - tutteX * Yp * (tutteF3 ^ 2 * mapSeries1 0 tutteX 1)) -
              tutteF3 ^ 2 * (1 - tutteF1 * Yp) ^ 2 * tutteQ Yp := by ring
        _ = tutteF3 ^ 2 * (tutteX * Yp ^ 2 - Yp + 1) ^ 2 -
              4 * tutteX * Yp ^ 2 * (Yp - 1) *
                (tutteF3 ^ 2 * (Yp - 1) - tutteX * Yp * (1 - 4 * PowerSeries.X)) -
              tutteF3 ^ 2 * (1 - tutteF1 * Yp) ^ 2 * tutteQ Yp := by rw [hG0]
        _ = 0 := by ring
    have hf3_ne : (tutteF3 ^ 2 : (Polynomial ℚ)⟦X⟧) ≠ 0 := by
      intro h0
      have hc := congrArg PowerSeries.constantCoeff h0
      simp only [map_pow, constantCoeff_tutteF3, one_pow, map_zero] at hc
      exact one_ne_zero hc
    have hdiff : (tutteL Yp - (1 - tutteF1 * Yp) * tutteSigma Yp) *
        (tutteL Yp + (1 - tutteF1 * Yp) * tutteSigma Yp) = 0 := by
      linear_combination (mul_eq_zero.mp hsq).resolve_left hf3_ne
    have hsum_ne : tutteL Yp + (1 - tutteF1 * Yp) * tutteSigma Yp ≠ 0 := by
      intro h0
      have hc := congrArg PowerSeries.constantCoeff h0
      dsimp only [Yp] at hc
      simp only [tutteL, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
        PowerSeries.constantCoeff_X, constantCoeff_tutteSigma,
        PowerSeries.constantCoeff_C, map_zero] at hc
      have hc0 := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hc
      simp at hc0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsum_ne)
  have hev := congrArg (evalPoly (PowerSeries.C.comp (algebraMap ℚ A)) y) hpoly
  have he : ∀ q : ℚ, (PowerSeries.C.comp (algebraMap ℚ A)) (algebraMap ℚ ℚ q) = qC q :=
    fun _ ↦ rfl
  simpa only [tutteL, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, evalPoly_X,
    evalPoly_tutteSigma, evalPoly_C_X,
    evalPoly_mapSeries1 _ he y constantCoeff_tutteX] using hev

end Step1Planar

/-! ### 3. Step 2: Planar 2-Marked Generating Series `M_0^{(2)}` -/

section Step2PlanarTwoMarked

/-- Unit `2` in any commutative `ℚ`-algebra `A`. -/
noncomputable def twoUnit (A : Type*) [CommRing A] [Algebra ℚ A] : Aˣ where
  val := 2
  inv := algebraMap ℚ A (1 / 2)
  val_inv := by rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul]; norm_num
  inv_val := by rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul]; norm_num

variable {A : Type*} [CommRing A] [Algebra ℚ A]

@[simp] theorem val_twoUnit : ((twoUnit A : Aˣ) : A) = 2 := by rfl

/-- Pole-free candidate for the planar 2-marked series `M_0^{(2)}(x(t); y₀, y₁)`. -/
@[expose] noncomputable def m02Cand (y₀ y₁ : A⟦X⟧) : A⟦X⟧ :=
  2 * PowerSeries.X * tutteF2 * y₀ * y₁ *
    PowerSeries.invOfUnit
      (tutteSigma y₀ * tutteSigma y₁ * (tutteN y₀ y₁ + tutteSigma y₀ * tutteSigma y₁))
      (twoUnit A)

theorem constantCoeff_m02Denom (y₀ y₁ : A⟦X⟧) :
    PowerSeries.constantCoeff
      (tutteSigma y₀ * tutteSigma y₁ * (tutteN y₀ y₁ + tutteSigma y₀ * tutteSigma y₁)) = 2 := by
  simp only [tutteN, map_add, map_sub, map_mul, map_one, map_ofNat, constantCoeff_tutteSigma,
    PowerSeries.constantCoeff_X, zero_mul, sub_zero, mul_one]
  norm_num

theorem m02Denom_mul_m02Cand (y₀ y₁ : A⟦X⟧) :
    tutteSigma y₀ * tutteSigma y₁ * (tutteN y₀ y₁ + tutteSigma y₀ * tutteSigma y₁) *
      m02Cand y₀ y₁ = 2 * PowerSeries.X * tutteF2 * y₀ * y₁ := by
  rw [m02Cand, mul_comm (tutteSigma y₀ * tutteSigma y₁ * _), mul_assoc,
    mul_comm (PowerSeries.invOfUnit _ _),
    PowerSeries.mul_invOfUnit _ (twoUnit A) (by rw [constantCoeff_m02Denom, val_twoUnit]), mul_one]

theorem evalPoly_m02Cand {R : Type*} [CommRing R] [Algebra ℚ R] (e : R →+* A⟦X⟧) (y : A⟦X⟧)
    (u v : (Polynomial R)⟦X⟧) :
    evalPoly e y (m02Cand u v) = m02Cand (evalPoly e y u) (evalPoly e y v) := by
  have h := congrArg (evalPoly e y) (m02Denom_mul_m02Cand u v)
  simp only [map_mul, map_add, map_sub, map_one, map_ofNat, evalPoly_X, evalPoly_tutteSigma] at h
  have hunit : IsUnit (tutteSigma (evalPoly e y u) * tutteSigma (evalPoly e y v) *
      (tutteN (evalPoly e y u) (evalPoly e y v) +
        tutteSigma (evalPoly e y u) * tutteSigma (evalPoly e y v))) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [constantCoeff_m02Denom, ← val_twoUnit (A := A)]
      exact (twoUnit A).isUnit)
  exact hunit.mul_left_cancel (h.trans (m02Denom_mul_m02Cand _ _).symm)

omit [Algebra ℚ A] in
theorem evalPoly_eval_map_C (y₀ y₁ : A⟦X⟧) :
    evalPoly (PowerSeries.C (R := A)) y₁ (PowerSeries.map Polynomial.C y₀) = y₀ := by
  have hy0 : PowerSeries.map Polynomial.C y₀ =
      evalAtX PowerSeries.X
        (fun n ↦ PowerSeries.C (Polynomial.C (PowerSeries.coeff n y₀))) := by
    ext N
    rw [coeff_evalAtX, Finset.sum_eq_single N]
    · simp [PowerSeries.coeff_map]
    · intro n _ hne
      simp [hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) h
  rw [hy0, evalPoly_evalAtX _ _ PowerSeries.constantCoeff_X, evalPoly_X]
  ext N
  rw [coeff_evalAtX, Finset.sum_eq_single N]
  · simp [evalPoly_C_C]
  · intro n _ hne
    simp [evalPoly_C_C, hne.symm]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) h

theorem rational_m02Cand (y₀ y₁ : A⟦X⟧) :
    2 * (y₀ - y₁) ^ 2 * tutteSigma y₀ * tutteSigma y₁ * m02Cand y₀ y₁ =
      y₀ * y₁ * (tutteN y₀ y₁ - tutteSigma y₀ * tutteSigma y₁) := by
  have hgen : ∀ (u v : (Polynomial (Polynomial ℚ))⟦X⟧),
      2 * (u - v) ^ 2 * tutteSigma u * tutteSigma v * m02Cand u v =
        u * v * (tutteN u v - tutteSigma u * tutteSigma v) := by
    intro u v
    have h1 := m02Denom_mul_m02Cand u v
    have hN : (tutteN u v - tutteSigma u * tutteSigma v) *
        (tutteN u v + tutteSigma u * tutteSigma v) =
        4 * PowerSeries.X * tutteF2 * (u - v) ^ 2 := by
      calc
        _ = tutteN u v ^ 2 - tutteSigma u ^ 2 * tutteSigma v ^ 2 := by ring
        _ = tutteN u v ^ 2 - tutteQ u * tutteQ v := by rw [tutteSigma_sq, tutteSigma_sq]
        _ = 4 * PowerSeries.X * tutteF2 * (u - v) ^ 2 := tutteN_sq_sub u v
    have hmul : 2 * PowerSeries.X * tutteF2 *
        (2 * (u - v) ^ 2 * tutteSigma u * tutteSigma v * m02Cand u v -
          u * v * (tutteN u v - tutteSigma u * tutteSigma v)) = 0 := by
      calc
        _ = (4 * PowerSeries.X * tutteF2 * (u - v) ^ 2) *
              (tutteSigma u * tutteSigma v * m02Cand u v) -
            (2 * PowerSeries.X * tutteF2 * u * v) *
              (tutteN u v - tutteSigma u * tutteSigma v) := by ring
        _ = (tutteN u v - tutteSigma u * tutteSigma v) *
              (tutteSigma u * tutteSigma v * (tutteN u v + tutteSigma u * tutteSigma v) *
                m02Cand u v - 2 * PowerSeries.X * tutteF2 * u * v) := by rw [← hN]; ring
        _ = 0 := by rw [h1, sub_self, mul_zero]
    have hne : (2 * PowerSeries.X * tutteF2 : (Polynomial (Polynomial ℚ))⟦X⟧) ≠ 0 := by
      intro h0
      have hc := congrArg (PowerSeries.coeff 1) h0
      rw [mul_assoc, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_tutteF2, mul_one,
        map_zero] at hc
      norm_num at hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
  let Y₀ : (Polynomial (Polynomial ℚ))⟦X⟧ := PowerSeries.C Polynomial.X
  let Y₁ : (Polynomial (Polynomial ℚ))⟦X⟧ := PowerSeries.C (Polynomial.C Polynomial.X)
  let e1 : Polynomial ℚ →+* (Polynomial A)⟦X⟧ :=
    PowerSeries.C.comp (Polynomial.mapRingHom (algebraMap ℚ A))
  have hs1 := congrArg (evalPoly (PowerSeries.C (R := A)) y₁)
    (congrArg (evalPoly e1 (PowerSeries.map Polynomial.C y₀)) (hgen Y₀ Y₁))
  have hY0 : evalPoly (PowerSeries.C (R := A)) y₁
      (evalPoly e1 (PowerSeries.map Polynomial.C y₀) Y₀) = y₀ := by
    dsimp only [Y₀]
    rw [evalPoly_C_X, evalPoly_eval_map_C]
  have hY1 : evalPoly (PowerSeries.C (R := A)) y₁
      (evalPoly e1 (PowerSeries.map Polynomial.C y₀) Y₁) = y₁ := by
    dsimp only [Y₁]
    rw [evalPoly_C_C]
    change evalPoly PowerSeries.C y₁ (PowerSeries.C (Polynomial.map (algebraMap ℚ A) Polynomial.X))
      = y₁
    rw [Polynomial.map_X, evalPoly_C_X]
  simpa only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, evalPoly_X,
    evalPoly_tutteSigma, evalPoly_m02Cand, hY0, hY1] using hs1

/-- Cleared-denominator formula for the Euler operator `eulerSeries (fun n m ↦ qC (c1 0 n m))`
on `M_0^{(1)}(x(t); y)`. -/
private theorem eulerSeries_zero_eq (y : A⟦X⟧) :
    2 * tutteX * y ^ 2 * (y - 1) ^ 2 * tutteSigma y *
      eulerSeries (fun n m ↦ qC (c1 0 n m)) tutteX y =
    y * (y - 1) * ((-tutteF1 * tutteQ y +
        (1 - tutteF1 * y) * (-PowerSeries.X - PowerSeries.X * (4 - 9 * PowerSeries.X) * y)) -
        (2 * tutteX * y - 1) * tutteSigma y) -
      (3 * y - 2) * tutteSigma y *
        ((1 - tutteF1 * y) * tutteSigma y - (tutteX * y ^ 2 - y + 1)) := by
  have hpoly : 2 * tutteX * (PowerSeries.C (Polynomial.X : Polynomial ℚ)) ^ 2 *
      (PowerSeries.C Polynomial.X - 1) ^ 2 * tutteSigma (PowerSeries.C Polynomial.X) *
      eulerSeries (fun n m ↦ qC (c1 0 n m)) tutteX (PowerSeries.C Polynomial.X) =
    PowerSeries.C Polynomial.X * (PowerSeries.C Polynomial.X - 1) *
      ((-tutteF1 * tutteQ (PowerSeries.C Polynomial.X) +
        (1 - tutteF1 * PowerSeries.C Polynomial.X) *
          (-PowerSeries.X - PowerSeries.X * (4 - 9 * PowerSeries.X) *
            PowerSeries.C Polynomial.X)) -
        (2 * tutteX * PowerSeries.C Polynomial.X - 1) * tutteSigma (PowerSeries.C Polynomial.X)) -
      (3 * PowerSeries.C Polynomial.X - 2) * tutteSigma (PowerSeries.C Polynomial.X) *
        ((1 - tutteF1 * PowerSeries.C Polynomial.X) * tutteSigma (PowerSeries.C Polynomial.X) -
          (tutteX * PowerSeries.C Polynomial.X ^ 2 - PowerSeries.C Polynomial.X + 1)) := by
    let Yp : (Polynomial ℚ)⟦X⟧ := PowerSeries.C Polynomial.X
    let d : Polynomial ℚ →+ Polynomial ℚ := Polynomial.derivative.toAddMonoidHom
    have hd : ∀ a b : Polynomial ℚ, d (a * b) = a * d b + d a * b := deriv_mul_poly
    have hdY : coeffDeriv d Yp = 1 := by
      rw [coeffDeriv_C]
      change PowerSeries.C (Polynomial.derivative (Polynomial.X : Polynomial ℚ)) = 1; simp
    have hd_qC : ∀ q : ℚ, coeffDeriv d (qC q : (Polynomial ℚ)⟦X⟧) = 0 := fun q ↦ by
      rw [coeffDeriv_C]
      change PowerSeries.C (Polynomial.derivative (Polynomial.C q)) = 0; simp
    have hd_X : coeffDeriv d (PowerSeries.X : (Polynomial ℚ)⟦X⟧) = 0 := coeffDeriv_X d hd
    have hd_f1 : coeffDeriv d (tutteF1 (A := Polynomial ℚ)) = 0 := by
      rw [tutteF1, coeffDeriv_sub, coeffDeriv_one d hd, hd_X, sub_self]
    have hd_tx : coeffDeriv d (tutteX (A := Polynomial ℚ)) = 0 := coeffDeriv_tutteX_poly
    have hd_sig : 2 * tutteSigma Yp * coeffDeriv d (tutteSigma Yp) =
        -2 * PowerSeries.X - 2 * PowerSeries.X * (4 - 9 * PowerSeries.X) * Yp := by
      have h := congrArg (coeffDeriv d) (tutteSigma_sq Yp)
      rw [coeffDeriv_pow d hd _ 2] at h
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
      rw [h, tutteQ, coeffDeriv_sub, coeffDeriv_sub, coeffDeriv_one d hd,
        coeffDeriv_mul d hd, coeffDeriv_mul d hd, coeffDeriv_mul d hd, coeffDeriv_mul d hd,
        coeffDeriv_sub, coeffDeriv_mul d hd, coeffDeriv_pow d hd Yp 2,
        coeffDeriv_ofNat_poly 2, coeffDeriv_ofNat_poly 4, coeffDeriv_ofNat_poly 9, hd_X, hdY]
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    have hd_L := congrArg (coeffDeriv d) (tutteL_eq Yp)
    have hL_lhs : coeffDeriv d (tutteL Yp) =
        2 * tutteX * (3 * Yp ^ 2 - 2 * Yp) * mapSeries1 0 tutteX Yp +
          2 * tutteX * Yp ^ 2 * (Yp - 1) * coeffDeriv d (mapSeries1 0 tutteX Yp) +
          (2 * tutteX * Yp - 1) := by
      rw [tutteL, coeffDeriv_add, coeffDeriv_mul d hd, coeffDeriv_mul d hd, coeffDeriv_mul d hd,
        coeffDeriv_mul d hd, coeffDeriv_ofNat_poly 2, hd_tx, coeffDeriv_pow d hd Yp 2,
        coeffDeriv_sub, coeffDeriv_one d hd, coeffDeriv_add, coeffDeriv_sub, coeffDeriv_mul d hd,
        hd_tx, coeffDeriv_pow d hd Yp 2, coeffDeriv_one d hd, hdY]
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    have hL_rhs : coeffDeriv d ((1 - tutteF1 * Yp) * tutteSigma Yp) =
        (1 - tutteF1 * Yp) * coeffDeriv d (tutteSigma Yp) - tutteF1 * tutteSigma Yp := by
      rw [coeffDeriv_mul d hd, coeffDeriv_sub, coeffDeriv_one d hd, coeffDeriv_mul d hd, hd_f1,
        hdY]
      ring
    rw [hL_lhs, hL_rhs] at hd_L
    have heul : eulerSeries (fun n m ↦ qC (c1 0 n m)) tutteX Yp =
        Yp * coeffDeriv d (mapSeries1 0 tutteX Yp) :=
      eulerSeries_eq_mul_coeffDeriv d hd (fun n m ↦ qC (c1 0 n m)) (fun n m ↦ hd_qC _)
        constantCoeff_tutteX hd_tx hdY
    have hM01 := tutteL_eq Yp
    have h2 : (2 : (Polynomial ℚ)⟦X⟧) *
        (2 * tutteX * Yp ^ 2 * (Yp - 1) ^ 2 * tutteSigma Yp *
            (Yp * coeffDeriv d (mapSeries1 0 tutteX Yp)) -
          (Yp * (Yp - 1) * ((-tutteF1 * tutteQ Yp +
              (1 - tutteF1 * Yp) *
                (-PowerSeries.X - PowerSeries.X * (4 - 9 * PowerSeries.X) * Yp)) -
              (2 * tutteX * Yp - 1) * tutteSigma Yp) -
            (3 * Yp - 2) * tutteSigma Yp *
              ((1 - tutteF1 * Yp) * tutteSigma Yp - (tutteX * Yp ^ 2 - Yp + 1)))) = 0 := by
      have hs2 := tutteSigma_sq Yp
      linear_combination
        2 * Yp * (Yp - 1) * tutteSigma Yp * hd_L
        + Yp * (Yp - 1) * (1 - tutteF1 * Yp) * hd_sig
        - 2 * (3 * Yp - 2) * tutteSigma Yp * hM01
        - 2 * Yp * (Yp - 1) * tutteF1 * hs2
    have h2ne : (2 : (Polynomial ℚ)⟦X⟧) ≠ 0 := by
      intro h0
      have hc := congrArg PowerSeries.constantCoeff h0
      simp only [map_ofNat, map_zero] at hc
      exact two_ne_zero hc
    rw [heul]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h2ne)
  have hev := congrArg (evalPoly (PowerSeries.C.comp (algebraMap ℚ A)) y) hpoly
  have he : ∀ q : ℚ, (PowerSeries.C.comp (algebraMap ℚ A)) (algebraMap ℚ ℚ q) = qC q :=
    fun _ ↦ rfl
  have hev_eul : evalPoly (PowerSeries.C.comp (algebraMap ℚ A)) y
      (eulerSeries (fun n m ↦ qC (c1 0 n m)) tutteX (PowerSeries.C Polynomial.X)) =
      eulerSeries (fun n m ↦ qC (c1 0 n m)) tutteX y := by
    rw [eulerSeries_def, eulerSeries_def, evalPoly_evalAtX _ y constantCoeff_tutteX,
      evalPoly_tutteX]
    refine evalAtX_congr _ fun n ↦ ?_
    simp only [map_sum, map_mul, map_pow, map_natCast, evalPoly_qC _ he y, evalPoly_C_X]
  simpa only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, evalPoly_X,
    evalPoly_tutteSigma, evalPoly_C_X, hev_eul] using hev

/-- Exact pole-free closed formula for `mapSeries2 0 tutteX y₀ y₁ = m02Cand y₀ y₁` for all
`y₀, y₁ : A⟦X⟧`. -/
theorem mapSeries2_zero_eq_m02Cand (y₀ y₁ : A⟦X⟧) :
    mapSeries2 0 tutteX y₀ y₁ = m02Cand y₀ y₁ := by
  have hgen : ∀ (u v : (Polynomial (Polynomial ℚ))⟦X⟧),
      u = PowerSeries.C Polynomial.X →
      v = PowerSeries.C (Polynomial.C Polynomial.X) →
      mapSeries2 0 tutteX u v = m02Cand u v := by
    intro u v hu hv
    -- Show `m02Cand` satisfies the same cleared-denominator functional equation as `mapSeries2 0`.
    have hreal : (u - v) ^ 2 * (1 - tutteF1 * u) * tutteSigma u * mapSeries2 0 tutteX u v =
        tutteX * u * (u - v) ^ 2 * mapSeries2 0 tutteX 1 v -
          tutteX * (u - 1) * u * v *
            (u ^ 2 * mapSeries1 0 tutteX u -
              (2 * u - v) * v * mapSeries1 0 tutteX v -
              (u - v) * v * eulerSeries (fun n m ↦ qC (c1 0 n m)) tutteX v) := by
      have h02 := tutte_eq_0_2 (A := Polynomial (Polynomial ℚ)) constantCoeff_tutteX u v
      have hL := tutteL_eq u
      have hsp := sq_sub_mul_splitSeries (fun n m ↦ qC (c1 0 n m))
        (x := tutteX (A := Polynomial (Polynomial ℚ))) constantCoeff_tutteX u v
      change (u - v) ^ 2 * splitSeries (fun n m ↦ qC (c1 0 n m)) tutteX u v =
        u * v * (u ^ 2 * mapSeries1 0 tutteX u - (2 * u - v) * v * mapSeries1 0 tutteX v -
          (u - v) * v * eulerSeries (fun n m ↦ qC (c1 0 n m)) tutteX v) at hsp
      linear_combination
        (u - v) ^ 2 * h02
        - (u - v) ^ 2 * mapSeries2 0 tutteX u v * hL
        - tutteX * (u - 1) * hsp
    have hcand : 2 * tutteF3 * (v - 1) ^ 2 * tutteSigma u * tutteSigma v *
        ((u - v) ^ 2 * (1 - tutteF1 * u) * tutteSigma u * m02Cand u v) =
        2 * tutteF3 * (v - 1) ^ 2 * tutteSigma u * tutteSigma v *
          (tutteX * u * (u - v) ^ 2 * m02Cand 1 v -
            tutteX * (u - 1) * u * v *
              (u ^ 2 * mapSeries1 0 tutteX u -
                (2 * u - v) * v * mapSeries1 0 tutteX v -
                (u - v) * v * eulerSeries (fun n m ↦ qC (c1 0 n m)) tutteX v)) := by
      have hrat := rational_m02Cand u v
      have hrat1 := rational_m02Cand (1 : (Polynomial (Polynomial ℚ))⟦X⟧) v
      rw [tutteSigma_one] at hrat1
      have hM0 := tutteL_eq u
      have hM1 := tutteL_eq v
      have hE1 := eulerSeries_zero_eq v
      have hs0 := tutteSigma_sq u
      have hs1 := tutteSigma_sq v
      set s0 := tutteSigma u
      set s1 := tutteSigma v
      have hlhs : 2 * tutteF3 * (v - 1) ^ 2 * s0 * s1 *
          ((u - v) ^ 2 * (1 - tutteF1 * u) * s0 * m02Cand u v) =
          tutteF3 * (v - 1) ^ 2 * (1 - tutteF1 * u) * s0 *
            (u * v * (tutteN u v - s0 * s1)) := by
        linear_combination tutteF3 * (v - 1) ^ 2 * (1 - tutteF1 * u) * s0 * hrat
      have hrhs1 : 2 * tutteF3 * (v - 1) ^ 2 * s0 * s1 *
          (tutteX * u * (u - v) ^ 2 * m02Cand 1 v) =
          tutteX * u * (u - v) ^ 2 * s0 * (1 * v * (tutteN 1 v - tutteF3 * s1)) := by
        linear_combination tutteX * u * (u - v) ^ 2 * s0 * hrat1
      have hrhs2 : 2 * tutteF3 * (v - 1) ^ 2 * s0 * s1 *
          (tutteX * (u - 1) * u * v *
            (u ^ 2 * mapSeries1 0 tutteX u - (2 * u - v) * v * mapSeries1 0 tutteX v -
              (u - v) * v * eulerSeries (fun n m ↦ qC (c1 0 n m)) tutteX v)) =
          tutteF3 * s0 * (
            (v - 1) ^ 2 * u * v * s1 * ((1 - tutteF1 * u) * s0 - (tutteX * u ^ 2 - u + 1)) -
            (u - 1) * u * (2 * u - v) * (v - 1) * s1 *
              ((1 - tutteF1 * v) * s1 - (tutteX * v ^ 2 - v + 1)) -
            (u - 1) * u * (u - v) *
              (v * (v - 1) * ((-tutteF1 * tutteQ v +
                  (1 - tutteF1 * v) *
                    (-PowerSeries.X - PowerSeries.X * (4 - 9 * PowerSeries.X) * v)) -
                  (2 * tutteX * v - 1) * s1) -
                (3 * v - 2) * s1 *
                  ((1 - tutteF1 * v) * s1 - (tutteX * v ^ 2 - v + 1)))) := by
        linear_combination
          tutteF3 * (v - 1) ^ 2 * u * v * s0 * s1 * hM0
          - tutteF3 * (u - 1) * u * (2 * u - v) * (v - 1) * s0 * s1 * hM1
          - tutteF3 * (u - 1) * u * (u - v) * s0 * hE1
      rw [hlhs, mul_sub (2 * tutteF3 * (v - 1) ^ 2 * s0 * s1), hrhs1, hrhs2]
      have hpoly_zero :
          tutteF3 * (v - 1) ^ 2 * (1 - tutteF1 * u) * s0 * (u * v * (tutteN u v - s0 * s1)) -
          (tutteX * u * (u - v) ^ 2 * s0 * (1 * v * (tutteN 1 v - tutteF3 * s1)) -
            tutteF3 * s0 * (
              (v - 1) ^ 2 * u * v * s1 * ((1 - tutteF1 * u) * s0 - (tutteX * u ^ 2 - u + 1)) -
              (u - 1) * u * (2 * u - v) * (v - 1) * s1 *
                ((1 - tutteF1 * v) * s1 - (tutteX * v ^ 2 - v + 1)) -
              (u - 1) * u * (u - v) *
                (v * (v - 1) * ((-tutteF1 * tutteQ v +
                    (1 - tutteF1 * v) *
                      (-PowerSeries.X - PowerSeries.X * (4 - 9 * PowerSeries.X) * v)) -
                    (2 * tutteX * v - 1) * s1) -
                  (3 * v - 2) * s1 *
                    ((1 - tutteF1 * v) * s1 - (tutteX * v ^ 2 - v + 1))))) = 0 := by
        linear_combination
          (tutteF3 * u * (u - 1) * (u - v) * (1 - tutteF1 * v) * (3 * v - 2)
            - tutteF3 * u * (u - 1) * (2 * u - v) * (v - 1) * (1 - tutteF1 * v)) * s0 * hs1
      exact sub_eq_zero.mp hpoly_zero
    have hpre_ne : (2 * tutteF3 * (v - 1) ^ 2 * tutteSigma u * tutteSigma v :
        (Polynomial (Polynomial ℚ))⟦X⟧) ≠ 0 := by
      intro h0
      have hc := congrArg PowerSeries.constantCoeff h0
      simp only [hv, map_mul, map_pow, map_sub, map_one, map_ofNat, PowerSeries.constantCoeff_X,
        constantCoeff_tutteSigma, PowerSeries.constantCoeff_C, map_zero] at hc
      have hc0 := congrArg (fun p : Polynomial (Polynomial ℚ) ↦
        Polynomial.eval 0 (Polynomial.eval 0 p)) hc
      simp at hc0
    have hcand' : (u - v) ^ 2 * (1 - tutteF1 * u) * tutteSigma u * m02Cand u v =
        tutteX * u * (u - v) ^ 2 * m02Cand 1 v -
          tutteX * (u - 1) * u * v *
            (u ^ 2 * mapSeries1 0 tutteX u -
              (2 * u - v) * v * mapSeries1 0 tutteX v -
              (u - v) * v * eulerSeries (fun n m ↦ qC (c1 0 n m)) tutteX v) :=
      mul_left_cancel₀ hpre_ne hcand
    have hsub : (u - v) ^ 2 *
        ((1 - tutteF1 * u) * tutteSigma u * (mapSeries2 0 tutteX u v - m02Cand u v) -
          tutteX * u * (mapSeries2 0 tutteX 1 v - m02Cand 1 v)) = 0 := by
      linear_combination hreal - hcand'
    have huv_ne : (u - v) ^ 2 ≠ 0 := by
      intro h0
      have hc := congrArg PowerSeries.constantCoeff h0
      simp only [hu, hv, map_pow, map_sub, PowerSeries.constantCoeff_C, map_zero] at hc
      have h1 : (Polynomial.X - Polynomial.C Polynomial.X : Polynomial (Polynomial ℚ)) = 0 := by
        rw [sq] at hc; exact mul_self_eq_zero.mp hc
      have h2 := congrArg (fun p : Polynomial (Polynomial ℚ) ↦ p.coeff 1) h1
      simp at h2
    have hlin : (1 - tutteF1 * u) * tutteSigma u * (mapSeries2 0 tutteX u v - m02Cand u v) =
        tutteX * u * (mapSeries2 0 tutteX 1 v - m02Cand 1 v) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left huv_ne)
    -- Evaluate at `u = tutteYStar` to kill LHS and prove `mapSeries2 0 tutteX 1 v = m02Cand 1 v`.
    have heS : ∀ q : ℚ, PowerSeries.C (algebraMap ℚ (Polynomial ℚ) q) = qC q := fun _ ↦ rfl
    have hlinS := congrArg
      (evalPoly (PowerSeries.C (R := Polynomial ℚ)) (tutteYStar (A := Polynomial ℚ))) hlin
    have hev_u : evalPoly (PowerSeries.C (R := Polynomial ℚ)) (tutteYStar (A := Polynomial ℚ)) u =
        tutteYStar := by rw [hu]; exact evalPoly_C_X _ _
    have hev_v : evalPoly (PowerSeries.C (R := Polynomial ℚ)) (tutteYStar (A := Polynomial ℚ)) v =
        PowerSeries.C Polynomial.X := by rw [hv]; exact evalPoly_C_C _ _ _
    have h0S : (0 : (Polynomial ℚ)⟦X⟧) =
        tutteX * tutteYStar *
          (mapSeries2 0 tutteX 1 (PowerSeries.C Polynomial.X) -
            m02Cand 1 (PowerSeries.C Polynomial.X)) := by
      simpa only [map_mul, map_sub, map_one, map_ofNat, evalPoly_X, evalPoly_tutteSigma,
        evalPoly_m02Cand, evalPoly_mapSeries2 _ heS _ constantCoeff_tutteX,
        hev_u, hev_v, tutteF1_mul_tutteYStar, sub_self, zero_mul] using hlinS
    have htx_ne : (tutteX * tutteYStar : (Polynomial ℚ)⟦X⟧) ≠ 0 := by
      intro h0
      have had0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
      have hc := congrArg (PowerSeries.coeff 1) h0
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, had0,
        Finset.sum_singleton] at hc
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_tutteX, zero_mul,
        zero_add, coeff_one_tutteX, one_mul, constantCoeff_tutteYStar, map_zero] at hc
      exact one_ne_zero hc
    have hbdry_p : mapSeries2 0 tutteX 1 (PowerSeries.C (Polynomial.X : Polynomial ℚ)) =
        m02Cand 1 (PowerSeries.C Polynomial.X) :=
      sub_eq_zero.mp ((mul_eq_zero.mp h0S.symm).resolve_left htx_ne)
    have hbdry : mapSeries2 0 tutteX 1 v = m02Cand 1 v := by
      have hlift := congrArg
        (evalPoly (PowerSeries.C.comp (Polynomial.C.comp (algebraMap ℚ (Polynomial ℚ)))) v) hbdry_p
      have heL : ∀ q : ℚ,
          (PowerSeries.C.comp (Polynomial.C.comp (algebraMap ℚ (Polynomial ℚ))))
            (algebraMap ℚ ℚ q) = qC q := fun _ ↦ rfl
      simpa only [map_one, evalPoly_tutteX, evalPoly_m02Cand, evalPoly_C_X,
        evalPoly_mapSeries2 _ heL _ constantCoeff_tutteX] using hlift
    rw [hbdry, sub_self, mul_zero] at hlin
    have hLne : (1 - tutteF1 * u) * tutteSigma u ≠ 0 := by
      intro h0
      have hc := congrArg PowerSeries.constantCoeff h0
      simp only [hu, map_mul, map_sub, map_one, PowerSeries.constantCoeff_X,
        constantCoeff_tutteSigma, PowerSeries.constantCoeff_C, sub_zero, one_mul, mul_one,
        map_zero] at hc
      have h2 := congrArg (fun p : Polynomial (Polynomial ℚ) ↦ p.coeff 0) hc
      simp at h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hLne)
  let Y₀ : (Polynomial (Polynomial ℚ))⟦X⟧ := PowerSeries.C Polynomial.X
  let Y₁ : (Polynomial (Polynomial ℚ))⟦X⟧ := PowerSeries.C (Polynomial.C Polynomial.X)
  let e1 : Polynomial ℚ →+* (Polynomial A)⟦X⟧ :=
    PowerSeries.C.comp (Polynomial.mapRingHom (algebraMap ℚ A))
  have he1 : ∀ q : ℚ, e1 (algebraMap ℚ (Polynomial ℚ) q) = qC q := fun q ↦ by
    change PowerSeries.C (Polynomial.map (algebraMap ℚ A) (Polynomial.C q)) =
      PowerSeries.C (Polynomial.C (algebraMap ℚ A q))
    rw [Polynomial.map_C]
  have he2 : ∀ q : ℚ, PowerSeries.C (algebraMap ℚ A q) = qC q := fun _ ↦ rfl
  have hY0 : evalPoly (PowerSeries.C (R := A)) y₁
      (evalPoly e1 (PowerSeries.map Polynomial.C y₀) Y₀) = y₀ := by
    dsimp only [Y₀]
    rw [evalPoly_C_X, evalPoly_eval_map_C]
  have hY1 : evalPoly (PowerSeries.C (R := A)) y₁
      (evalPoly e1 (PowerSeries.map Polynomial.C y₀) Y₁) = y₁ := by
    dsimp only [Y₁]
    rw [evalPoly_C_C]
    change evalPoly PowerSeries.C y₁ (PowerSeries.C (Polynomial.map (algebraMap ℚ A) Polynomial.X))
      = y₁
    rw [Polynomial.map_X, evalPoly_C_X]
  have htr := congrArg (evalPoly (PowerSeries.C (R := A)) y₁)
    (congrArg (evalPoly e1 (PowerSeries.map Polynomial.C y₀)) (hgen Y₀ Y₁ rfl rfl))
  rw [evalPoly_mapSeries2 _ he1 _ constantCoeff_tutteX, evalPoly_tutteX, evalPoly_m02Cand,
    evalPoly_mapSeries2 _ he2 _ constantCoeff_tutteX, evalPoly_tutteX, evalPoly_m02Cand,
    hY0, hY1] at htr
  exact htr

/-- Cleared-denominator pole-free formula for `mapSeries2 0 tutteX y₀ y₁`. -/
theorem mapSeries2_zero_eq (y₀ y₁ : A⟦X⟧) :
    tutteSigma y₀ * tutteSigma y₁ * (tutteN y₀ y₁ + tutteSigma y₀ * tutteSigma y₁) *
      mapSeries2 0 tutteX y₀ y₁ = 2 * PowerSeries.X * tutteF2 * y₀ * y₁ := by
  rw [mapSeries2_zero_eq_m02Cand, m02Denom_mul_m02Cand]

/-- Rationalized formula for `mapSeries2 0 tutteX y₀ y₁`. -/
theorem mapSeries2_zero_rational (y₀ y₁ : A⟦X⟧) :
    2 * (y₀ - y₁) ^ 2 * tutteSigma y₀ * tutteSigma y₁ * mapSeries2 0 tutteX y₀ y₁ =
      y₀ * y₁ * (tutteN y₀ y₁ - tutteSigma y₀ * tutteSigma y₁) := by
  rw [mapSeries2_zero_eq_m02Cand, rational_m02Cand]

/-- Diagonal specialization `Q(y)^2 * M_0^{(2)}(x(t); y, y) = t (1 - 2 t) y^2`. -/
theorem mapSeries2_zero_diag (y : A⟦X⟧) :
    tutteQ y ^ 2 * mapSeries2 0 tutteX y y = PowerSeries.X * tutteF2 * y ^ 2 := by
  have h := mapSeries2_zero_eq y y
  have hN : tutteN y y = tutteQ y := by ring
  have hs := tutteSigma_sq y
  have h2 : (2 : A⟦X⟧) * (tutteQ y ^ 2 * mapSeries2 0 tutteX y y) =
      (2 : A⟦X⟧) * (PowerSeries.X * tutteF2 * y ^ 2) := by
    calc
      2 * (tutteQ y ^ 2 * mapSeries2 0 tutteX y y)
        = tutteQ y * (tutteQ y + tutteQ y) * mapSeries2 0 tutteX y y := by ring
      _ = tutteSigma y ^ 2 * (tutteN y y + tutteSigma y ^ 2) * mapSeries2 0 tutteX y y := by
          rw [hN, hs]
      _ = tutteSigma y * tutteSigma y * (tutteN y y + tutteSigma y * tutteSigma y) *
            mapSeries2 0 tutteX y y := by ring
      _ = 2 * PowerSeries.X * tutteF2 * y * y := h
      _ = 2 * (PowerSeries.X * tutteF2 * y ^ 2) := by ring
  have h2u : IsUnit (2 : A⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [map_ofNat, ← val_twoUnit (A := A)]
      exact (twoUnit A).isUnit)
  exact h2u.mul_left_cancel h2

end Step2PlanarTwoMarked

/-! ### 4. Step 3: Toroidal 1-Marked Generating Series (`G_1` and `M_1^{(1)}`) -/

section Step3Toroidal

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Cleared `t`-parametrized toroidal generating-series identity
`(1 - 2 t) (1 - 6 t)^2 G_1(x(t)) = t^2`. -/
theorem tutteF2_mul_tutteR_sq_mul_mapSeries1_one_one :
    tutteF2 * tutteR ^ 2 * mapSeries1 1 (tutteX (A := A)) 1 = PowerSeries.X ^ 2 := by
  have h11 := tutte_eq_1_1 (A := A) constantCoeff_tutteX (tutteYStar (A := A))
  change tutteL tutteYStar * mapSeries1 1 tutteX tutteYStar = _ at h11
  rw [tutteL_eq, tutteF1_mul_tutteYStar, sub_self, zero_mul, zero_mul] at h11
  have hdiag := mapSeries2_zero_diag (tutteYStar (A := A))
  have hQ := tutteF1_sq_mul_tutteQ_ystar (A := A)
  have hy := tutteF1_mul_tutteYStar (A := A)
  have hmul : tutteX * tutteF2 *
      (tutteF2 * tutteR ^ 2 * mapSeries1 1 (tutteX (A := A)) 1 - PowerSeries.X ^ 2) = 0 := by
    calc
      tutteX * tutteF2 *
          (tutteF2 * tutteR ^ 2 * mapSeries1 1 (tutteX (A := A)) 1 - PowerSeries.X ^ 2)
        = tutteX * 1 * (tutteF2 * tutteR) ^ 2 * mapSeries1 1 tutteX 1 -
          tutteX * 1 ^ 2 * (1 - tutteF1) * (PowerSeries.X * tutteF2 * 1 ^ 2) := by ring
      _ = tutteX * (tutteF1 * tutteYStar) * (tutteF1 ^ 2 * tutteQ tutteYStar) ^ 2 *
            mapSeries1 1 tutteX 1 -
          tutteX * (tutteF1 * tutteYStar) ^ 2 * (tutteF1 * tutteYStar - tutteF1) *
            (PowerSeries.X * tutteF2 * (tutteF1 * tutteYStar) ^ 2) := by rw [hy, hQ]
      _ = tutteF1 ^ 5 * tutteQ tutteYStar ^ 2 *
            (tutteX * tutteYStar * mapSeries1 1 tutteX 1) -
          tutteF1 ^ 5 * tutteX * tutteYStar ^ 2 * (tutteYStar - 1) *
            (PowerSeries.X * tutteF2 * tutteYStar ^ 2) := by ring
      _ = tutteF1 ^ 5 * tutteQ tutteYStar ^ 2 *
            (tutteX * tutteYStar * mapSeries1 1 tutteX 1 -
              tutteX * tutteYStar ^ 2 * (tutteYStar - 1) *
                mapSeries2 0 tutteX tutteYStar tutteYStar) := by
          rw [← hdiag]; ring
      _ = 0 := by rw [← h11, mul_zero]
  have hunit : IsUnit (tutteF3 * tutteF2 : A⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by
      simp only [map_mul, constantCoeff_tutteF3, constantCoeff_tutteF2, one_mul]
      exact isUnit_one)
  have hX : PowerSeries.X *
      (tutteF2 * tutteR ^ 2 * mapSeries1 1 (tutteX (A := A)) 1 - PowerSeries.X ^ 2) = 0 := by
    apply hunit.mul_left_cancel
    rw [mul_zero]
    calc
      tutteF3 * tutteF2 *
          (PowerSeries.X * (tutteF2 * tutteR ^ 2 * mapSeries1 1 tutteX 1 - PowerSeries.X ^ 2))
        = tutteX * tutteF2 *
            (tutteF2 * tutteR ^ 2 * mapSeries1 1 tutteX 1 - PowerSeries.X ^ 2) := by ring
      _ = 0 := hmul
  ext N
  have hc := congrArg (PowerSeries.coeff (N + 1)) hX
  rw [PowerSeries.coeff_succ_X_mul, map_zero, map_sub] at hc
  exact sub_eq_zero.mp hc

/-- **Arquès–Bender–Canfield toroidal generating-series theorem (standard axioms)**:
`rootedOrientableMapSeries 1 = toroidalMapSeries`. -/
theorem rootedOrientableMapSeries_one_eq_toroidalMapSeries :
    rootedOrientableMapSeries 1 = toroidalMapSeries :=
  eq_toroidalMapSeries_of_tutteF2_mul_sq_mul tutteF2_mul_tutteR_sq_mul_mapSeries1_one_one

/-- Exact cleared-denominator formula for the toroidal 1-marked series `M_1^{(1)}(x(t); y)`
for all `y : A⟦X⟧`. -/
theorem mapSeries1_one_eq (y : A⟦X⟧) :
    tutteF2 * tutteR ^ 2 * tutteQ y ^ 2 * tutteSigma y * mapSeries1 1 tutteX y =
      tutteX * y * PowerSeries.X * tutteP11 y := by
  have hpoly : tutteF2 * tutteR ^ 2 * tutteQ (PowerSeries.C (Polynomial.X : Polynomial ℚ)) ^ 2 *
      tutteSigma (PowerSeries.C Polynomial.X) *
      mapSeries1 1 tutteX (PowerSeries.C Polynomial.X) =
      tutteX * PowerSeries.C Polynomial.X * PowerSeries.X *
        tutteP11 (PowerSeries.C Polynomial.X) := by
    let Yp : (Polynomial ℚ)⟦X⟧ := PowerSeries.C Polynomial.X
    have h11 := tutte_eq_1_1 (A := Polynomial ℚ) constantCoeff_tutteX Yp
    change tutteL Yp * mapSeries1 1 tutteX Yp = _ at h11
    rw [tutteL_eq Yp] at h11
    have hG1 := tutteF2_mul_tutteR_sq_mul_mapSeries1_one_one (A := Polynomial ℚ)
    have hdiag := mapSeries2_zero_diag Yp
    have hfac : (1 - tutteF1 * Yp) *
        (tutteF2 * tutteR ^ 2 * tutteQ Yp ^ 2 * tutteSigma Yp * mapSeries1 1 tutteX Yp -
          tutteX * Yp * PowerSeries.X * tutteP11 Yp) = 0 := by
      calc
        (1 - tutteF1 * Yp) *
            (tutteF2 * tutteR ^ 2 * tutteQ Yp ^ 2 * tutteSigma Yp * mapSeries1 1 tutteX Yp -
              tutteX * Yp * PowerSeries.X * tutteP11 Yp)
          = tutteF2 * tutteR ^ 2 * tutteQ Yp ^ 2 *
              ((1 - tutteF1 * Yp) * tutteSigma Yp * mapSeries1 1 tutteX Yp) -
            (1 - tutteF1 * Yp) * (tutteX * Yp * PowerSeries.X * tutteP11 Yp) := by ring
        _ = tutteF2 * tutteR ^ 2 * tutteQ Yp ^ 2 *
              (tutteX * Yp * mapSeries1 1 tutteX 1 -
                tutteX * Yp ^ 2 * (Yp - 1) * mapSeries2 0 tutteX Yp Yp) -
            (1 - tutteF1 * Yp) * (tutteX * Yp * PowerSeries.X * tutteP11 Yp) := by rw [h11]
        _ = tutteX * Yp * tutteQ Yp ^ 2 * (tutteF2 * tutteR ^ 2 * mapSeries1 1 tutteX 1) -
            tutteX * Yp ^ 2 * (Yp - 1) * tutteF2 * tutteR ^ 2 *
              (tutteQ Yp ^ 2 * mapSeries2 0 tutteX Yp Yp) -
            (1 - tutteF1 * Yp) * (tutteX * Yp * PowerSeries.X * tutteP11 Yp) := by ring
        _ = tutteX * Yp * tutteQ Yp ^ 2 * PowerSeries.X ^ 2 -
            tutteX * Yp ^ 2 * (Yp - 1) * tutteF2 * tutteR ^ 2 *
              (PowerSeries.X * tutteF2 * Yp ^ 2) -
            (1 - tutteF1 * Yp) * (tutteX * Yp * PowerSeries.X * tutteP11 Yp) := by
          rw [hG1, hdiag]
        _ = 0 := by ring
    have hne : (1 - tutteF1 * Yp : (Polynomial ℚ)⟦X⟧) ≠ 0 := by
      intro h0
      have hc := congrArg PowerSeries.constantCoeff h0
      dsimp only [Yp] at hc
      simp only [map_sub, map_one, map_mul, PowerSeries.constantCoeff_X, sub_zero, one_mul,
        PowerSeries.constantCoeff_C, map_zero] at hc
      have h1 := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hc
      simp at h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)
  have hev := congrArg (evalPoly (PowerSeries.C.comp (algebraMap ℚ A)) y) hpoly
  have he : ∀ q : ℚ, (PowerSeries.C.comp (algebraMap ℚ A)) (algebraMap ℚ ℚ q) = qC q :=
    fun _ ↦ rfl
  simpa only [map_mul, map_pow, map_add, map_sub, map_one, map_ofNat, evalPoly_X,
    evalPoly_tutteSigma, evalPoly_C_X,
    evalPoly_mapSeries1 _ he y constantCoeff_tutteX] using hev

end Step3Toroidal

end PaperLib.RootedMap
