module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.LowGenusSeries01

import Mathlib.Algebra.Polynomial.Derivative

/-!
# Low-Genus Rooted Orientable Map Generating Series: Planar Three-Marked Series

This module solves the planar 3-marked Tutte equation from
`PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.LowGenusEquations` (Step 4):

1. Computes the Euler derivative of the planar 2-marked series `M_0^{(2)}`.
2. Proves that all square roots cancel in the source term of `tutte_eq_0_3`.
3. Establishes the exact symmetric closed form
   `tutteR * (tutteSigma y₀ * tutteSigma y₁ * tutteSigma y₂) ^ 3 *
     mapSeries3 0 tutteX y₀ y₁ y₂ = 2 * t^2 * (1 - 3 t) * y₀ * y₁ * y₂ * tutteP03 y₀ y₁ y₂`.

## References

* E. R. Canfield, "Calculating the number of rooted maps on a surface," *Congressus Numerantium*
  **76** (1990), 21–34.
* E. A. Bender and E. R. Canfield, "The number of rooted maps on an orientable surface,"
  *Journal of Combinatorial Theory, Series B* **53** (1991), no. 2, 293–299.
-/

public section

namespace PaperLib.RootedMap

open Finset
open scoped PowerSeries

/-! ### 1. Step 4: Planar 3-Marked Generating Series `M_0^{(3)}` -/

section Step4PlanarThreeMarked

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Symmetric cubic numerator polynomial `P_{0,3}(t; y₀, y₁, y₂)` for `M_0^{(3)}`. -/
noncomputable abbrev tutteP03 (y₀ y₁ y₂ : A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.X +
    (1 - 7 * PowerSeries.X + 9 * PowerSeries.X ^ 2) * (y₀ + y₁ + y₂) -
    PowerSeries.X * (2 - 18 * PowerSeries.X + 27 * PowerSeries.X ^ 2) *
      (y₀ * y₁ + y₀ * y₂ + y₁ * y₂) +
    PowerSeries.X * (4 - 33 * PowerSeries.X + 63 * PowerSeries.X ^ 2 - 27 * PowerSeries.X ^ 3) *
      (y₀ * y₁ * y₂)

omit [Algebra ℚ A] in
lemma tutteP03_def (y₀ y₁ y₂ : A⟦X⟧) :
    tutteP03 y₀ y₁ y₂ =
      PowerSeries.X +
        (1 - 7 * PowerSeries.X + 9 * PowerSeries.X ^ 2) * (y₀ + y₁ + y₂) -
        PowerSeries.X * (2 - 18 * PowerSeries.X + 27 * PowerSeries.X ^ 2) *
          (y₀ * y₁ + y₀ * y₂ + y₁ * y₂) +
        PowerSeries.X *
          (4 - 33 * PowerSeries.X + 63 * PowerSeries.X ^ 2 - 27 * PowerSeries.X ^ 3) *
          (y₀ * y₁ * y₂) := rfl

private lemma deriv_mul_poly' {R : Type*} [CommRing R] (a b : Polynomial R) :
    Polynomial.derivative.toAddMonoidHom (a * b) =
      a * Polynomial.derivative.toAddMonoidHom b +
        Polynomial.derivative.toAddMonoidHom a * b := by
  change Polynomial.derivative (a * b) = a * Polynomial.derivative b + Polynomial.derivative a * b
  rw [Polynomial.derivative_mul]
  ring

private lemma coeffDeriv_ofNat_poly' {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    coeffDeriv (Polynomial.derivative.toAddMonoidHom (R := R))
      (OfNat.ofNat n : (Polynomial R)⟦X⟧) = 0 := by
  rw [show (OfNat.ofNat n : (Polynomial R)⟦X⟧) = PowerSeries.C (OfNat.ofNat n) by
    rw [map_ofNat], coeffDeriv_C]
  change PowerSeries.C (Polynomial.derivative (OfNat.ofNat n : Polynomial R)) = 0
  simp

private lemma coeffDeriv_C_C_poly {R : Type*} [CommRing R] (r : R) :
    coeffDeriv (Polynomial.derivative.toAddMonoidHom (R := R))
      (PowerSeries.C (Polynomial.C r) : (Polynomial R)⟦X⟧) = 0 := by
  rw [coeffDeriv_C]
  change PowerSeries.C (Polynomial.derivative (Polynomial.C r)) = 0
  simp

omit [Algebra ℚ A] in
theorem evalPoly_eulerSeries {R : Type*} [CommRing R] (e : R →+* A⟦X⟧) (y : A⟦X⟧)
    (c : ℕ → ℕ → (Polynomial R)⟦X⟧) {xR : (Polynomial R)⟦X⟧}
    (hxR : PowerSeries.constantCoeff xR = 0) (y₀ : (Polynomial R)⟦X⟧) :
    evalPoly e y (eulerSeries c xR y₀) =
      eulerSeries (fun n m ↦ evalPoly e y (c n m)) (evalPoly e y xR) (evalPoly e y y₀) := by
  simp_rw [eulerSeries_def]
  rw [evalPoly_evalAtX e y hxR]
  refine evalAtX_congr _ fun n ↦ ?_
  simp only [map_sum, map_mul, map_pow, map_natCast]

private lemma mapSeries2_zero_eq_inner (y₀ y₁ : A⟦X⟧) :
    evalAtX (tutteX (A := A))
      (fun n ↦ ∑ m ∈ Finset.range (2 * n + 1),
        (∑ d₂ ∈ Finset.range (2 * n + 1), qC (c2 0 n m d₂) * y₁ ^ d₂) * y₀ ^ m) =
      mapSeries2 0 tutteX y₀ y₁ := by
  rw [mapSeries2_def]
  refine evalAtX_congr tutteX fun n ↦ ?_
  rw [poly2_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d₂ _ ↦ by ring

private lemma mapSeries2_zero_symm (y₀ y₁ : A⟦X⟧) :
    mapSeries2 0 (tutteX (A := A)) y₀ y₁ = mapSeries2 0 tutteX y₁ y₀ := by
  have h0 := mapSeries2_zero_eq y₀ y₁
  have h1 := mapSeries2_zero_eq y₁ y₀
  have hN : tutteN y₁ y₀ = tutteN y₀ y₁ := by ring
  have hmul : tutteSigma y₀ * tutteSigma y₁ *
      (tutteN y₀ y₁ + tutteSigma y₀ * tutteSigma y₁) * mapSeries2 0 tutteX y₀ y₁ =
      tutteSigma y₀ * tutteSigma y₁ * (tutteN y₀ y₁ + tutteSigma y₀ * tutteSigma y₁) *
      mapSeries2 0 tutteX y₁ y₀ := by
    rw [h0]
    calc
      2 * PowerSeries.X * tutteF2 * y₀ * y₁ =
        2 * PowerSeries.X * tutteF2 * y₁ * y₀ := by ring
      _ = tutteSigma y₁ * tutteSigma y₀ *
        (tutteN y₁ y₀ + tutteSigma y₁ * tutteSigma y₀) *
            mapSeries2 0 tutteX y₁ y₀ := h1.symm
      _ = _ := by rw [hN]; ring
  have hunit : IsUnit (tutteSigma y₀ * tutteSigma y₁ *
      (tutteN y₀ y₁ + tutteSigma y₀ * tutteSigma y₁)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [constantCoeff_m02Denom, ← val_twoUnit (A := A)]
      exact (twoUnit A).isUnit)
  exact hunit.mul_left_cancel hmul

/-- Cleared-denominator formula for the Euler derivative of `M_0^{(2)}(x(t); y₁, y₂)` with
respect to its first face variable `y₁`. -/
theorem eulerSeries_m02_eq (y₁ y₂ : A⟦X⟧) :
    2 * (y₁ - y₂) ^ 3 * tutteSigma y₁ ^ 3 * tutteSigma y₂ *
      eulerSeries (fun n m ↦ ∑ d₂ ∈ Finset.range (2 * n + 1),
        qC (c2 0 n m d₂) * y₂ ^ d₂) tutteX y₁ =
    y₁ * y₂ * (4 * PowerSeries.X * tutteF2 * y₁ * (y₁ - y₂) ^ 2 -
      (y₁ + y₂) * tutteQ y₁ * (tutteN y₁ y₂ - tutteSigma y₁ * tutteSigma y₂)) := by
  let R := Polynomial ℚ
  let d : Polynomial R →+ Polynomial R := Polynomial.derivative.toAddMonoidHom
  have hd : ∀ a b : Polynomial R, d (a * b) = a * d b + d a * b := deriv_mul_poly'
  let u : (Polynomial R)⟦X⟧ := PowerSeries.C Polynomial.X
  let v : (Polynomial R)⟦X⟧ := PowerSeries.C (Polynomial.C Polynomial.X)
  have hgen : 2 * (u - v) ^ 3 * tutteSigma u ^ 3 * tutteSigma v *
      eulerSeries (fun n m ↦ ∑ d₂ ∈ Finset.range (2 * n + 1),
        qC (c2 0 n m d₂) * v ^ d₂) tutteX u =
      u * v * (4 * PowerSeries.X * tutteF2 * u * (u - v) ^ 2 -
        (u + v) * tutteQ u * (tutteN u v - tutteSigma u * tutteSigma v)) := by
    have hdu : coeffDeriv d u = 1 := by
      rw [coeffDeriv_C]
      change PowerSeries.C (Polynomial.derivative (Polynomial.X : Polynomial R)) = 1
      simp
    have hdv : coeffDeriv d v = 0 := coeffDeriv_C_C_poly _
    have hdx : coeffDeriv d (PowerSeries.X : (Polynomial R)⟦X⟧) = 0 := coeffDeriv_X d hd
    have hdtutteX : coeffDeriv d (tutteX (A := Polynomial R)) = 0 := by
      rw [tutteX_def, coeffDeriv_mul d hd, hdx, zero_mul, add_zero, coeffDeriv_sub,
        coeffDeriv_one d hd, coeffDeriv_mul d hd, hdx, coeffDeriv_ofNat_poly' 3]
      ring
    have hdqC : ∀ q : ℚ, coeffDeriv d (qC q : (Polynomial R)⟦X⟧) = 0 := fun q ↦ by
      exact coeffDeriv_C_C_poly (Polynomial.C q)
    have hdc : ∀ n m, coeffDeriv d (∑ d₂ ∈ Finset.range (2 * n + 1),
        (qC (c2 0 n m d₂) : (Polynomial R)⟦X⟧) * v ^ d₂) = 0 := fun n m ↦ by
      rw [coeffDeriv_sum]
      refine Finset.sum_eq_zero fun d₂ _ ↦ ?_
      rw [coeffDeriv_mul d hd, hdqC, coeffDeriv_pow d hd, hdv]
      ring
    have heul : eulerSeries (fun n m ↦ ∑ d₂ ∈ Finset.range (2 * n + 1),
        (qC (c2 0 n m d₂) : (Polynomial R)⟦X⟧) * v ^ d₂) tutteX u =
        u * coeffDeriv d (mapSeries2 0 tutteX u v) := by
      rw [eulerSeries_eq_mul_coeffDeriv d hd _ hdc constantCoeff_tutteX hdtutteX hdu,
        mapSeries2_zero_eq_inner]
    have hdQu : coeffDeriv d (tutteQ u) = 2 * (-PowerSeries.X -
        PowerSeries.X * (4 - 9 * PowerSeries.X) * u) := by
      rw [tutteQ_def, coeffDeriv_sub, coeffDeriv_sub, coeffDeriv_one d hd, coeffDeriv_mul d hd,
        coeffDeriv_mul d hd, coeffDeriv_ofNat_poly' 2, hdx, hdu, coeffDeriv_mul d hd,
        coeffDeriv_mul d hd, hdx, coeffDeriv_sub, coeffDeriv_ofNat_poly' 4, coeffDeriv_mul d hd,
        coeffDeriv_ofNat_poly' 9, hdx, coeffDeriv_pow d hd u 2, hdu]
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    have hdQv : coeffDeriv d (tutteQ v) = 0 := by
      rw [tutteQ_def, coeffDeriv_sub, coeffDeriv_sub, coeffDeriv_one d hd, coeffDeriv_mul d hd,
        coeffDeriv_mul d hd, coeffDeriv_ofNat_poly' 2, hdx, hdv, coeffDeriv_mul d hd,
        coeffDeriv_mul d hd, hdx, coeffDeriv_sub, coeffDeriv_ofNat_poly' 4, coeffDeriv_mul d hd,
        coeffDeriv_ofNat_poly' 9, hdx, coeffDeriv_pow d hd v 2, hdv]
      ring
    have hdsu : tutteSigma u * coeffDeriv d (tutteSigma u) =
        -PowerSeries.X - PowerSeries.X * (4 - 9 * PowerSeries.X) * u := by
      have h1 := congrArg (coeffDeriv d) (tutteSigma_sq u)
      rw [coeffDeriv_pow d hd (tutteSigma u) 2, hdQu] at h1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h1
      have h2u : IsUnit (2 : (Polynomial R)⟦X⟧) :=
        PowerSeries.isUnit_iff_constantCoeff.mpr (by
          rw [map_ofNat, ← val_twoUnit (A := Polynomial R)]
          exact (twoUnit (Polynomial R)).isUnit)
      exact h2u.mul_left_cancel (by linear_combination h1)
    have hdsv : coeffDeriv d (tutteSigma v) = 0 := by
      have h1 := congrArg (coeffDeriv d) (tutteSigma_sq v)
      rw [coeffDeriv_pow d hd (tutteSigma v) 2, hdQv] at h1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h1
      have hunit : IsUnit (2 * tutteSigma v) :=
        PowerSeries.isUnit_iff_constantCoeff.mpr (by
          rw [map_mul, map_ofNat, constantCoeff_tutteSigma, mul_one,
            ← val_twoUnit (A := Polynomial R)]
          exact (twoUnit (Polynomial R)).isUnit)
      exact hunit.mul_left_cancel (by rw [mul_zero]; exact h1)
    have hdN : coeffDeriv d (tutteN u v) =
        -PowerSeries.X - PowerSeries.X * (4 - 9 * PowerSeries.X) * v := by
      rw [tutteN_def, coeffDeriv_sub, coeffDeriv_sub, coeffDeriv_one d hd, coeffDeriv_mul d hd, hdx,
        coeffDeriv_add, hdu, hdv, coeffDeriv_mul d hd, coeffDeriv_mul d hd, coeffDeriv_mul d hd,
        hdx, coeffDeriv_sub, coeffDeriv_ofNat_poly' 4, coeffDeriv_mul d hd,
        coeffDeriv_ofNat_poly' 9, hdx, hdu, hdv]
      ring
    have hrat := mapSeries2_zero_rational u v
    have hdiff := congrArg (coeffDeriv d) hrat
    rw [coeffDeriv_mul d hd, coeffDeriv_mul d hd, coeffDeriv_mul d hd, coeffDeriv_mul d hd,
      coeffDeriv_ofNat_poly' 2, coeffDeriv_pow d hd (u - v) 2, coeffDeriv_sub, hdu, hdv, hdsv,
      coeffDeriv_mul d hd, coeffDeriv_mul d hd, hdu, hdv, coeffDeriv_sub, hdN, coeffDeriv_mul d hd,
      hdsv] at hdiff
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hdiff
    have hs1sq : tutteSigma u ^ 2 = tutteQ u := tutteSigma_sq u
    rw [heul]
    set s1 := tutteSigma u
    set s2 := tutteSigma v
    set M := mapSeries2 0 tutteX u v
    set dM := coeffDeriv d M
    set ds1 := coeffDeriv d s1
    linear_combination
      u * (u - v) * s1 ^ 2 * hdiff
      - u * (u - v) * (2 * (u - v) ^ 2 * s2 * M + u * v * s2) * s1 * hdsu
      - u * (2 * s1 ^ 2 + (u - v) * (-PowerSeries.X - PowerSeries.X * (4 - 9 * PowerSeries.X) * u))
          * hrat
      - (u * v * (u + v) * (tutteN u v - s1 * s2) -
          u ^ 2 * v * (u - v) * (-PowerSeries.X - PowerSeries.X * (4 - 9 * PowerSeries.X) * v))
          * hs1sq
  let e1 : R →+* (Polynomial A)⟦X⟧ :=
    PowerSeries.C.comp (Polynomial.mapRingHom (algebraMap ℚ A))
  have he1 : ∀ q : ℚ, e1 (Polynomial.C q) = qC q := fun q ↦ by
    change PowerSeries.C (Polynomial.map (algebraMap ℚ A) (Polynomial.C q)) =
      PowerSeries.C (Polynomial.C (algebraMap ℚ A q))
    rw [Polynomial.map_C]
  have he2 : ∀ q : ℚ, PowerSeries.C (algebraMap ℚ A q) = qC q := fun _ ↦ rfl
  have h1 := congrArg (evalPoly (PowerSeries.C (R := A)) y₂)
    (congrArg (evalPoly e1 (PowerSeries.map Polynomial.C y₁)) hgen)
  have hu : evalPoly (PowerSeries.C (R := A)) y₂
      (evalPoly e1 (PowerSeries.map Polynomial.C y₁) u) = y₁ := by
    dsimp only [u]; rw [evalPoly_C_X, evalPoly_eval_map_C]
  have hv : evalPoly (PowerSeries.C (R := A)) y₂
      (evalPoly e1 (PowerSeries.map Polynomial.C y₁) v) = y₂ := by
    dsimp only [v]; rw [evalPoly_C_C]
    change evalPoly PowerSeries.C y₂
      (PowerSeries.C (Polynomial.map (algebraMap ℚ A) Polynomial.X))
      = y₂
    rw [Polynomial.map_X, evalPoly_C_X]
  have hqC1 : ∀ q : ℚ, evalPoly e1 (PowerSeries.map Polynomial.C y₁) (qC q) = qC q :=
    fun q ↦ by
    change evalPoly e1 _ (PowerSeries.C (Polynomial.C (Polynomial.C q))) = _
    rw [evalPoly_C_C, he1]
  have hqC2 : ∀ q : ℚ, evalPoly (PowerSeries.C (R := A)) y₂ (qC q) = qC q := fun q ↦ by
    change evalPoly PowerSeries.C _ (PowerSeries.C (Polynomial.C (algebraMap ℚ A q))) = _
    rw [evalPoly_C_C, he2]
  simpa only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, map_sum,
    evalPoly_X, evalPoly_tutteSigma, evalPoly_eulerSeries _ _ _ constantCoeff_tutteX,
    hqC1, hqC2, hu, hv] using h1

private lemma source03_rad_cancel {R : Type*} [CommRing R] (a b c : R) :
    -a ^ 3 * (b - c) ^ 3 +
      b ^ 2 * (2 * a - b) * (a - c) ^ 2 * (b - c) -
      b ^ 2 * (a - b) * (a - c) ^ 2 * (b + c) +
      c ^ 2 * (2 * a - c) * (a - b) ^ 2 * (b - c) +
      c ^ 2 * (a - c) * (a - b) ^ 2 * (b + c) = 0 := by
  ring

private lemma source03_poly_id {R : Type*} [CommRing R] (t a b c : R) :
    let f2 := 1 - 2 * t
    let qa := 1 - 2 * t * a - t * (4 - 9 * t) * a ^ 2
    let qb := 1 - 2 * t * b - t * (4 - 9 * t) * b ^ 2
    let qc := 1 - 2 * t * c - t * (4 - 9 * t) * c ^ 2
    let nab := 1 - t * (a + b) - t * (4 - 9 * t) * a * b
    let nac := 1 - t * (a + c) - t * (4 - 9 * t) * a * c
    let nbc := 1 - t * (b + c) - t * (4 - 9 * t) * b * c
    a ^ 3 * (b - c) ^ 3 * qb * qc * nab * nac -
      b ^ 2 * (2 * a - b) * (a - c) ^ 2 * (b - c) * qa * qb * qc * nbc -
      b ^ 2 * (a - b) * (a - c) ^ 2 * qa * qc *
        (4 * t * f2 * b * (b - c) ^ 2 - (b + c) * qb * nbc) -
      c ^ 2 * (2 * a - c) * (a - b) ^ 2 * (b - c) * qa * qb * qc * nbc +
      c ^ 2 * (a - c) * (a - b) ^ 2 * qa * qb *
        (4 * t * f2 * c * (c - b) ^ 2 - (c + b) * qc * nbc) =
    4 * (a - b) ^ 2 * (a - c) ^ 2 * (b - c) ^ 3 * t * f2 *
      ((a + b + c) - 2 * t * (a * b + a * c + b * c) + t * (4 - 5 * t) * (a * b * c)) := by
  dsimp only
  ring

private lemma source03_term1 {B : Type} [CommRing B] [Algebra ℚ B] (a b c : B⟦X⟧) :
    4 * (a - b) ^ 2 * (a - c) ^ 2 * (b - c) ^ 3 *
      (tutteQ a * tutteQ b * tutteQ c * tutteSigma b * tutteSigma c *
        (2 * a ^ 2 * mapSeries2 0 tutteX a b * mapSeries2 0 tutteX a c)) =
      2 * (b - c) ^ 3 * a ^ 4 * b * c * tutteQ b * tutteQ c *
        (tutteN a b - tutteSigma a * tutteSigma b) *
        (tutteN a c - tutteSigma a * tutteSigma c) := by
  have hM01 := mapSeries2_zero_rational a b
  have hM02 := mapSeries2_zero_rational a c
  have hs0 := tutteSigma_sq a
  set s0 := tutteSigma a
  set s1 := tutteSigma b
  set s2 := tutteSigma c
  set qb := tutteQ b
  set qc := tutteQ c
  set nab := tutteN a b
  set nac := tutteN a c
  calc
    _ = 2 * (b - c) ^ 3 * a ^ 2 * qb * qc *
          (2 * (a - b) ^ 2 * s0 * s1 * mapSeries2 0 tutteX a b) *
          (2 * (a - c) ^ 2 * s0 * s2 * mapSeries2 0 tutteX a c) := by
        rw [← hs0]; ring
    _ = 2 * (b - c) ^ 3 * a ^ 2 * qb * qc *
          (a * b * (nab - s0 * s1)) * (a * c * (nac - s0 * s2)) := by rw [hM01, hM02]
    _ = _ := by ring

private lemma source03_term2 {B : Type} [CommRing B] [Algebra ℚ B] (a b c : B⟦X⟧) :
    4 * (a - b) ^ 2 * (a - c) ^ 2 * (b - c) ^ 3 *
      (tutteQ a * tutteQ b * tutteQ c * tutteSigma b * tutteSigma c *
        splitSeries (fun n m ↦ ∑ d₂ ∈ Finset.range (2 * n + 1), qC (c2 0 n m d₂) * c ^ d₂)
          tutteX a b) =
      2 * a ^ 4 * b * c * (b - c) ^ 3 * tutteQ b * tutteQ c * tutteSigma a * tutteSigma b *
        (tutteN a c - tutteSigma a * tutteSigma c) -
      2 * a * b ^ 3 * c * (2 * a - b) * (a - c) ^ 2 * (b - c) *
        tutteQ a * tutteQ b * tutteQ c * (tutteN b c - tutteSigma b * tutteSigma c) -
      2 * a * b ^ 3 * c * (a - b) * (a - c) ^ 2 * tutteQ a * tutteQ c *
        (4 * PowerSeries.X * tutteF2 * b * (b - c) ^ 2 -
          (b + c) * tutteQ b * (tutteN b c - tutteSigma b * tutteSigma c)) := by
  have hM02 := mapSeries2_zero_rational a c
  have hM12 := mapSeries2_zero_rational b c
  have hE12 := eulerSeries_m02_eq b c
  have hsp1 := sq_sub_mul_splitSeries
    (fun n m ↦ ∑ d₂ ∈ Finset.range (2 * n + 1), (qC (c2 0 n m d₂) : B⟦X⟧) * c ^ d₂)
    constantCoeff_tutteX a b
  have hsum1 : ∀ y : B⟦X⟧,
      evalAtX tutteX (fun n ↦ ∑ m ∈ Finset.range (2 * n + 1),
        (∑ d₂ ∈ Finset.range (2 * n + 1), (qC (c2 0 n m d₂) : B⟦X⟧) * c ^ d₂) * y ^ m) =
      mapSeries2 0 tutteX y c := fun y ↦ by
    rw [mapSeries2_def]
    refine evalAtX_congr tutteX fun n ↦ ?_
    rw [poly2_def]
    refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun d₂ _ ↦ by ring
  rw [hsum1 a, hsum1 b] at hsp1
  have hs0 := tutteSigma_sq a
  have hs1 := tutteSigma_sq b
  set s0 := tutteSigma a
  set s1 := tutteSigma b
  set s2 := tutteSigma c
  set qa := tutteQ a
  set qb := tutteQ b
  set qc := tutteQ c
  set nac := tutteN a c
  set nbc := tutteN b c
  calc
    _ = 4 * (a - c) ^ 2 * (b - c) ^ 3 * qa * qb * qc * s1 * s2 *
          ((a - b) ^ 2 * splitSeries
            (fun n m ↦ ∑ d₂ ∈ Finset.range (2 * n + 1), qC (c2 0 n m d₂) * c ^ d₂)
            tutteX a b) := by ring
    _ = 2 * a ^ 3 * b * (b - c) ^ 3 * qb * qc * s0 * s1 *
          (2 * (a - c) ^ 2 * s0 * s2 * mapSeries2 0 tutteX a c) -
        2 * a * b ^ 2 * (2 * a - b) * (a - c) ^ 2 * (b - c) * qa * qb * qc *
          (2 * (b - c) ^ 2 * s1 * s2 * mapSeries2 0 tutteX b c) -
        2 * a * b ^ 2 * (a - b) * (a - c) ^ 2 * qa * qc *
          (2 * (b - c) ^ 3 * s1 ^ 3 * s2 *
            eulerSeries
              (fun n m ↦ ∑ d₂ ∈ Finset.range (2 * n + 1), qC (c2 0 n m d₂) * c ^ d₂)
              tutteX b) := by
        rw [hsp1, ← hs0, ← hs1]; ring
    _ = _ := by rw [hM02, hM12, hE12]; ring

private lemma source03_term3 {B : Type} [CommRing B] [Algebra ℚ B] (a b c : B⟦X⟧) :
    4 * (a - b) ^ 2 * (a - c) ^ 2 * (b - c) ^ 3 *
      (tutteQ a * tutteQ b * tutteQ c * tutteSigma b * tutteSigma c *
        splitSeries (fun n m ↦ ∑ d₁ ∈ Finset.range (2 * n + 1), qC (c2 0 n m d₁) * b ^ d₁)
          tutteX a c) =
      2 * a ^ 4 * b * c * (b - c) ^ 3 * tutteQ b * tutteQ c * tutteSigma a * tutteSigma c *
        (tutteN a b - tutteSigma a * tutteSigma b) -
      2 * a * b * c ^ 3 * (2 * a - c) * (a - b) ^ 2 * (b - c) *
        tutteQ a * tutteQ b * tutteQ c * (tutteN b c - tutteSigma c * tutteSigma b) +
      2 * a * b * c ^ 3 * (a - c) * (a - b) ^ 2 * tutteQ a * tutteQ b *
        (4 * PowerSeries.X * tutteF2 * c * (c - b) ^ 2 -
          (c + b) * tutteQ c * (tutteN b c - tutteSigma c * tutteSigma b)) := by
  have h := source03_term2 a c b
  have hncb : tutteN c b = tutteN b c := by rw [tutteN_def, tutteN_def]; ring
  rw [hncb] at h
  linear_combination -h

private lemma source03_eq_cleared {B : Type} [CommRing B] [Algebra ℚ B] (a b c : B⟦X⟧) :
    4 * (a - b) ^ 2 * (a - c) ^ 2 * (b - c) ^ 3 *
      (tutteQ a * tutteQ b * tutteQ c * tutteSigma b * tutteSigma c *
        (2 * a ^ 2 * mapSeries2 0 tutteX a b * mapSeries2 0 tutteX a c +
          splitSeries (fun n m ↦ ∑ d₂ ∈ Finset.range (2 * n + 1),
            qC (c2 0 n m d₂) * c ^ d₂) tutteX a b +
          splitSeries (fun n m ↦ ∑ d₁ ∈ Finset.range (2 * n + 1),
            qC (c2 0 n m d₁) * b ^ d₁) tutteX a c)) =
    4 * (a - b) ^ 2 * (a - c) ^ 2 * (b - c) ^ 3 *
      (2 * PowerSeries.X * tutteF2 * (a * b * c) *
        ((a + b + c) - 2 * PowerSeries.X * (a * b + a * c + b * c) +
          PowerSeries.X * (4 - 5 * PowerSeries.X) * (a * b * c))) := by
  rw [mul_add, mul_add, mul_add, mul_add,
    source03_term1 a b c, source03_term2 a b c, source03_term3 a b c]
  have hs0 := tutteSigma_sq a
  have hrc := source03_rad_cancel a b c
  set s0 := tutteSigma a
  set s1 := tutteSigma b
  set s2 := tutteSigma c
  set qa := tutteQ a
  set qb := tutteQ b
  set qc := tutteQ c
  set nab := tutteN a b
  set nac := tutteN a c
  set nbc := tutteN b c
  have hpi : a ^ 3 * (b - c) ^ 3 * qb * qc * nab * nac -
      b ^ 2 * (2 * a - b) * (a - c) ^ 2 * (b - c) * qa * qb * qc * nbc -
      b ^ 2 * (a - b) * (a - c) ^ 2 * qa * qc *
        (4 * PowerSeries.X * tutteF2 * b * (b - c) ^ 2 - (b + c) * qb * nbc) -
      c ^ 2 * (2 * a - c) * (a - b) ^ 2 * (b - c) * qa * qb * qc * nbc +
      c ^ 2 * (a - c) * (a - b) ^ 2 * qa * qb *
        (4 * PowerSeries.X * tutteF2 * c * (c - b) ^ 2 - (c + b) * qc * nbc) =
    4 * (a - b) ^ 2 * (a - c) ^ 2 * (b - c) ^ 3 * PowerSeries.X * tutteF2 *
      ((a + b + c) - 2 * PowerSeries.X * (a * b + a * c + b * c) +
        PowerSeries.X * (4 - 5 * PowerSeries.X) * (a * b * c)) :=
    source03_poly_id PowerSeries.X a b c
  linear_combination
    -2 * a ^ 4 * b * c * (b - c) ^ 3 * qb * qc * s1 * s2 * hs0
    + 2 * a * b * c * qa * qb * qc * s1 * s2 * hrc
    + 2 * a * b * c * hpi

private lemma source03_eq_generic :
    let R1 := Polynomial ℚ
    let R2 := Polynomial R1
    let R3 := Polynomial R2
    let u : R3⟦X⟧ := PowerSeries.C Polynomial.X
    let v : R3⟦X⟧ := PowerSeries.C (Polynomial.C Polynomial.X)
    let w : R3⟦X⟧ := PowerSeries.C (Polynomial.C (Polynomial.C Polynomial.X))
    tutteQ u * tutteQ v * tutteQ w * tutteSigma v * tutteSigma w *
      (2 * u ^ 2 * mapSeries2 0 tutteX u v * mapSeries2 0 tutteX u w +
        splitSeries (fun n m ↦ ∑ d₂ ∈ Finset.range (2 * n + 1),
          qC (c2 0 n m d₂) * w ^ d₂) tutteX u v +
        splitSeries (fun n m ↦ ∑ d₁ ∈ Finset.range (2 * n + 1),
          qC (c2 0 n m d₁) * v ^ d₁) tutteX u w) =
    2 * PowerSeries.X * tutteF2 * (u * v * w) *
      ((u + v + w) - 2 * PowerSeries.X * (u * v + u * w + v * w) +
        PowerSeries.X * (4 - 5 * PowerSeries.X) * (u * v * w)) := by
  intro R1 R2 R3 u v w
  have hfac_ne : (4 * (u - v) ^ 2 * (u - w) ^ 2 * (v - w) ^ 3 : R3⟦X⟧) ≠ 0 := by
    intro h0
    have hc := congrArg PowerSeries.constantCoeff h0
    simp only [u, v, w, map_mul, map_pow, map_sub, map_ofNat, PowerSeries.constantCoeff_C,
      map_zero] at hc
    have h1 := congrArg (Polynomial.evalRingHom (0 : R2)) hc
    simp only [map_mul, map_pow, map_sub, map_ofNat, map_zero,
      Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C] at h1
    have h2 := congrArg (Polynomial.evalRingHom (1 : R1)) h1
    simp only [map_mul, map_pow, map_sub, map_ofNat, map_zero,
      Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C] at h2
    have h3 := congrArg (Polynomial.evalRingHom (2 : ℚ)) h2
    simp only [map_mul, map_pow, map_sub, map_ofNat, map_zero,
      Polynomial.coe_evalRingHom, Polynomial.eval_X] at h3
    norm_num at h3
  exact mul_left_cancel₀ hfac_ne (source03_eq_cleared u v w)

/-- Complete radical cancellation in the source term of the planar 3-marked Tutte equation
`tutte_eq_0_3`. -/
theorem source03_eq (y₀ y₁ y₂ : A⟦X⟧) :
    tutteQ y₀ * tutteQ y₁ * tutteQ y₂ * tutteSigma y₁ * tutteSigma y₂ *
      (2 * y₀ ^ 2 * mapSeries2 0 tutteX y₀ y₁ * mapSeries2 0 tutteX y₀ y₂ +
        splitSeries (fun n m ↦ ∑ d₂ ∈ Finset.range (2 * n + 1),
          qC (c2 0 n m d₂) * y₂ ^ d₂) tutteX y₀ y₁ +
        splitSeries (fun n m ↦ ∑ d₁ ∈ Finset.range (2 * n + 1),
          qC (c2 0 n m d₁) * y₁ ^ d₁) tutteX y₀ y₂) =
    2 * PowerSeries.X * tutteF2 * (y₀ * y₁ * y₂) *
      ((y₀ + y₁ + y₂) - 2 * PowerSeries.X * (y₀ * y₁ + y₀ * y₂ + y₁ * y₂) +
        PowerSeries.X * (4 - 5 * PowerSeries.X) * (y₀ * y₁ * y₂)) := by
  let e1 : Polynomial (Polynomial ℚ) →+* (Polynomial (Polynomial A))⟦X⟧ :=
    PowerSeries.C.comp (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap ℚ A)))
  let e2 : Polynomial A →+* (Polynomial A)⟦X⟧ := PowerSeries.C
  let e3 : A →+* A⟦X⟧ := PowerSeries.C
  let y0p : (Polynomial (Polynomial A))⟦X⟧ :=
    PowerSeries.map (Polynomial.C.comp Polynomial.C) y₀
  let y1p : (Polynomial A)⟦X⟧ := PowerSeries.map Polynomial.C y₁
  have he1_id : ∀ q : ℚ, e1 (algebraMap ℚ (Polynomial (Polynomial ℚ)) q) = qC q := fun q ↦ by
    change PowerSeries.C (Polynomial.map (Polynomial.mapRingHom (algebraMap ℚ A))
      (Polynomial.C (Polynomial.C q))) = _
    rw [Polynomial.map_C]
    change PowerSeries.C (Polynomial.C (Polynomial.map (algebraMap ℚ A) (Polynomial.C q))) = _
    rw [Polynomial.map_C]
    rfl
  have he2_id : ∀ q : ℚ, e2 (algebraMap ℚ (Polynomial A) q) = qC q := fun _ ↦ rfl
  have he3_id : ∀ q : ℚ, e3 (algebraMap ℚ A q) = qC q := fun _ ↦ rfl
  have hqC1 : ∀ q : ℚ, evalPoly e1 y0p (qC q) = qC q := fun q ↦ by
    rw [qC_def, Polynomial.algebraMap_apply, evalPoly_C_C, he1_id]
  have hqC2 : ∀ q : ℚ, evalPoly e2 y1p (qC q) = qC q := fun q ↦ by
    rw [qC_def, Polynomial.algebraMap_apply, evalPoly_C_C, he2_id]
  have hqC3 : ∀ q : ℚ, evalPoly e3 y₂ (qC q) = qC q := fun q ↦ by
    rw [qC_def, Polynomial.algebraMap_apply, evalPoly_C_C, he3_id]
  have hu1 : evalPoly e1 y0p
      (PowerSeries.C (Polynomial.X : Polynomial (Polynomial (Polynomial ℚ)))) = y0p :=
    evalPoly_C_X _ _
  have hv1 : evalPoly e1 y0p
      (PowerSeries.C (Polynomial.C (Polynomial.X : Polynomial (Polynomial ℚ)))) =
      PowerSeries.C Polynomial.X := by
    rw [evalPoly_C_C]
    simp [e1]
  have hw1 : evalPoly e1 y0p
      (PowerSeries.C (Polynomial.C (Polynomial.C (Polynomial.X : Polynomial ℚ)))) =
      PowerSeries.C (Polynomial.C Polynomial.X) := by
    rw [evalPoly_C_C]
    simp [e1]
  have hu2 : evalPoly e2 y1p y0p = PowerSeries.map Polynomial.C y₀ := by
    have hmap : y0p = PowerSeries.map Polynomial.C (PowerSeries.map Polynomial.C y₀) := by
      refine PowerSeries.ext fun N ↦ ?_
      simp [y0p, PowerSeries.coeff_map]
    rw [hmap]
    exact evalPoly_eval_map_C (PowerSeries.map Polynomial.C y₀) y1p
  have hv2 : evalPoly e2 y1p (PowerSeries.C (Polynomial.X : Polynomial (Polynomial A))) = y1p :=
    evalPoly_C_X _ _
  have hw2 : evalPoly e2 y1p (PowerSeries.C (Polynomial.C (Polynomial.X : Polynomial A))) =
      PowerSeries.C Polynomial.X :=
    evalPoly_C_C _ _ _
  have hu3 : evalPoly e3 y₂ (PowerSeries.map Polynomial.C y₀) = y₀ := evalPoly_eval_map_C y₀ y₂
  have hv3 : evalPoly e3 y₂ y1p = y₁ := evalPoly_eval_map_C y₁ y₂
  have hw3 : evalPoly e3 y₂ (PowerSeries.C Polynomial.X) = y₂ := evalPoly_C_X _ _
  have h1 := congrArg (evalPoly e1 y0p) source03_eq_generic
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, map_sum,
    evalPoly_X, evalPoly_tutteSigma, evalPoly_mapSeries2 _ he1_id _ constantCoeff_tutteX,
    evalPoly_splitSeries _ _ _ constantCoeff_tutteX, hqC1, hu1, hv1, hw1] at h1
  have h2 := congrArg (evalPoly e2 y1p) h1
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, map_sum,
    evalPoly_X, evalPoly_tutteSigma, evalPoly_mapSeries2 _ he2_id _ constantCoeff_tutteX,
    evalPoly_splitSeries _ _ _ constantCoeff_tutteX, hqC2, hu2, hv2, hw2] at h2
  have h3 := congrArg (evalPoly e3 y₂) h2
  simpa only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, map_sum,
    evalPoly_X, evalPoly_tutteSigma, evalPoly_mapSeries2 _ he3_id _ constantCoeff_tutteX,
    evalPoly_splitSeries _ _ _ constantCoeff_tutteX, hqC3, hu3, hv3, hw3] using h3

/-- Exact cleared-denominator formula for the planar 3-marked generating series
`M_0^{(3)}(x(t); y₀, y₁, y₂)` for all `y₀, y₁, y₂ : A⟦X⟧`. -/
theorem mapSeries3_zero_eq (y₀ y₁ y₂ : A⟦X⟧) :
    tutteR * tutteSigma y₀ ^ 3 * tutteSigma y₁ ^ 3 * tutteSigma y₂ ^ 3 *
      mapSeries3 0 tutteX y₀ y₁ y₂ =
    2 * PowerSeries.X ^ 2 * tutteF3 * (y₀ * y₁ * y₂) * tutteP03 y₀ y₁ y₂ := by
  -- Step 4a: determine `M_0^{(3)}(x(t); 1, y₁, y₂)` by setting `y₀ = y*` in `tutte_eq_0_3`.
  have hbdry : ∀ (b c : (Polynomial A)⟦X⟧),
      tutteR * tutteSigma b ^ 3 * tutteSigma c ^ 3 * mapSeries3 0 tutteX 1 b c =
        2 * PowerSeries.X ^ 2 * b * c *
          (1 + tutteF3 * (b + c) + PowerSeries.X * (2 - 3 * PowerSeries.X) * b * c) := by
    intro b c
    have h03 := tutte_eq_0_3 (A := Polynomial A) constantCoeff_tutteX tutteYStar b c
    change tutteL tutteYStar * mapSeries3 0 tutteX tutteYStar b c = _ at h03
    rw [tutteL_eq, tutteF1_mul_tutteYStar, sub_self, zero_mul, zero_mul] at h03
    have hsrc := source03_eq (tutteYStar (A := Polynomial A)) b c
    have hy := tutteF1_mul_tutteYStar (A := Polynomial A)
    have hQ := tutteF1_sq_mul_tutteQ_ystar (A := Polynomial A)
    have hs1 := tutteSigma_sq b
    have hs2 := tutteSigma_sq c
    set B12 : (Polynomial A)⟦X⟧ :=
      1 + tutteF3 * (b + c) + PowerSeries.X * (2 - 3 * PowerSeries.X) * b * c
    have hmul : tutteX * tutteF1 * tutteF2 *
        (tutteR * tutteSigma b ^ 3 * tutteSigma c ^ 3 * mapSeries3 0 tutteX 1 b c -
          2 * PowerSeries.X ^ 2 * b * c * B12) = 0 := by
      have htermB : tutteF1 ^ 3 * ((tutteYStar - 1) *
          (2 * PowerSeries.X * tutteF2 * (tutteYStar * b * c) *
            ((tutteYStar + b + c) -
              2 * PowerSeries.X * (tutteYStar * b + tutteYStar * c + b * c) +
              PowerSeries.X * (4 - 5 * PowerSeries.X) * (tutteYStar * b * c)))) =
          tutteF2 * (2 * PowerSeries.X ^ 2 * b * c * B12) := by
        calc
          _ = (tutteF1 * tutteYStar - tutteF1) * (2 * PowerSeries.X * tutteF2 * b * c) *
                (tutteF1 * tutteYStar) *
                (tutteF1 * tutteYStar + tutteF1 * (b + c) -
                  2 * PowerSeries.X * ((tutteF1 * tutteYStar) * (b + c) + tutteF1 * b * c) +
                  PowerSeries.X * (4 - 5 * PowerSeries.X) * (tutteF1 * tutteYStar) * b * c) := by
                ring
          _ = (1 - tutteF1) * (2 * PowerSeries.X * tutteF2 * b * c) * 1 *
                (1 + tutteF1 * (b + c) -
                  2 * PowerSeries.X * (1 * (b + c) + tutteF1 * b * c) +
                  PowerSeries.X * (4 - 5 * PowerSeries.X) * 1 * b * c) := by rw [hy]
          _ = tutteF2 * (2 * PowerSeries.X ^ 2 * b * c * B12) := by
              dsimp only [B12]; ring
      have hsub : tutteX * tutteF1 * tutteF2 *
          (tutteR * tutteSigma b ^ 3 * tutteSigma c ^ 3 * mapSeries3 0 tutteX 1 b c -
            2 * PowerSeries.X ^ 2 * b * c * B12) =
          tutteF1 ^ 4 * tutteQ tutteYStar * tutteQ b * tutteQ c *
            tutteSigma b * tutteSigma c *
            (tutteX * tutteYStar * mapSeries3 0 tutteX 1 b c -
              tutteX * (tutteYStar - 1) *
                (2 * tutteYStar ^ 2 * mapSeries2 0 tutteX tutteYStar b *
                    mapSeries2 0 tutteX tutteYStar c +
                  splitSeries (fun n m ↦ ∑ d₂ ∈ Finset.range (2 * n + 1),
                    qC (c2 0 n m d₂) * c ^ d₂) tutteX tutteYStar b +
                  splitSeries (fun n m ↦ ∑ d₁ ∈ Finset.range (2 * n + 1),
                    qC (c2 0 n m d₁) * b ^ d₁) tutteX tutteYStar c)) := by
        linear_combination
          tutteX * tutteF1 * htermB
          + tutteX * tutteF1 ^ 4 * (tutteYStar - 1) * hsrc
          - tutteX * tutteF1 * tutteSigma b ^ 3 * tutteSigma c ^ 3 *
              mapSeries3 0 tutteX 1 b c * (tutteF1 ^ 2 * tutteQ tutteYStar * hy + hQ)
          + tutteX * tutteF1 ^ 4 * tutteYStar * tutteQ tutteYStar *
              tutteSigma b * tutteSigma c * mapSeries3 0 tutteX 1 b c *
              (tutteSigma c ^ 2 * hs1 + tutteQ b * hs2)
      rw [hsub, ← h03, mul_zero]
    have hunit : IsUnit (tutteF3 * tutteF1 * tutteF2 : (Polynomial A)⟦X⟧) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by
        simp only [map_mul, constantCoeff_tutteF3, constantCoeff_tutteF1, constantCoeff_tutteF2,
          one_mul]
        exact isUnit_one)
    have hX : PowerSeries.X *
        (tutteR * tutteSigma b ^ 3 * tutteSigma c ^ 3 * mapSeries3 0 tutteX 1 b c -
          2 * PowerSeries.X ^ 2 * b * c * B12) = 0 := by
      apply hunit.mul_left_cancel
      rw [mul_zero]
      calc
        tutteF3 * tutteF1 * tutteF2 * (PowerSeries.X * _)
          = tutteX * tutteF1 * tutteF2 * _ := by ring
        _ = 0 := hmul
    refine PowerSeries.ext fun N ↦ ?_
    have hc := congrArg (PowerSeries.coeff (N + 1)) hX
    rw [PowerSeries.coeff_succ_X_mul, map_zero, map_sub] at hc
    exact sub_eq_zero.mp hc
  -- Step 4b: substitute `hbdry` and `source03_eq` into `tutte_eq_0_3` over `(Polynomial A)⟦X⟧`.
  let Yp : (Polynomial A)⟦X⟧ := PowerSeries.C Polynomial.X
  let y1p : (Polynomial A)⟦X⟧ := PowerSeries.map Polynomial.C y₁
  let y2p : (Polynomial A)⟦X⟧ := PowerSeries.map Polynomial.C y₂
  have hpoly : tutteR * tutteSigma Yp ^ 3 * tutteSigma y1p ^ 3 * tutteSigma y2p ^ 3 *
      mapSeries3 0 tutteX Yp y1p y2p =
      2 * PowerSeries.X ^ 2 * tutteF3 * (Yp * y1p * y2p) * tutteP03 Yp y1p y2p := by
    have h03 := tutte_eq_0_3 (A := Polynomial A) constantCoeff_tutteX Yp y1p y2p
    change tutteL Yp * mapSeries3 0 tutteX Yp y1p y2p = _ at h03
    rw [tutteL_eq Yp] at h03
    have hsrc := source03_eq Yp y1p y2p
    have hb := hbdry y1p y2p
    have hs0 := tutteSigma_sq Yp
    have hs1 := tutteSigma_sq y1p
    have hs2 := tutteSigma_sq y2p
    have hfac : (1 - tutteF1 * Yp) *
        (tutteR * tutteSigma Yp ^ 3 * tutteSigma y1p ^ 3 * tutteSigma y2p ^ 3 *
            mapSeries3 0 tutteX Yp y1p y2p -
          2 * PowerSeries.X ^ 2 * tutteF3 * (Yp * y1p * y2p) * tutteP03 Yp y1p y2p) = 0 := by
      calc
        _ = tutteR * tutteQ Yp * tutteQ y1p * tutteQ y2p * tutteSigma y1p * tutteSigma y2p *
              ((1 - tutteF1 * Yp) * tutteSigma Yp * mapSeries3 0 tutteX Yp y1p y2p) -
            (1 - tutteF1 * Yp) *
              (2 * PowerSeries.X ^ 2 * tutteF3 * (Yp * y1p * y2p) * tutteP03 Yp y1p y2p) := by
            rw [← hs0, ← hs1, ← hs2]; ring
        _ = tutteX * Yp * tutteQ Yp *
              (tutteR * tutteSigma y1p ^ 3 * tutteSigma y2p ^ 3 * mapSeries3 0 tutteX 1 y1p y2p) -
            tutteX * (Yp - 1) * tutteR *
              (tutteQ Yp * tutteQ y1p * tutteQ y2p * tutteSigma y1p * tutteSigma y2p *
                (2 * Yp ^ 2 * mapSeries2 0 tutteX Yp y1p * mapSeries2 0 tutteX Yp y2p +
                  splitSeries (fun n m ↦ ∑ d₂ ∈ Finset.range (2 * n + 1),
                    qC (c2 0 n m d₂) * y2p ^ d₂) tutteX Yp y1p +
                  splitSeries (fun n m ↦ ∑ d₁ ∈ Finset.range (2 * n + 1),
                    qC (c2 0 n m d₁) * y1p ^ d₁) tutteX Yp y2p)) -
            (1 - tutteF1 * Yp) *
              (2 * PowerSeries.X ^ 2 * tutteF3 * (Yp * y1p * y2p) * tutteP03 Yp y1p y2p) := by
            rw [h03, ← hs1, ← hs2]; ring
        _ = 0 := by rw [hb, hsrc]; ring
    have hcancel : ∀ g : (Polynomial A)⟦X⟧, (1 - tutteF1 * Yp) * g = 0 → g = 0 := by
      intro g hg
      have hconst : PowerSeries.constantCoeff (1 - tutteF1 * Yp) = 1 - Polynomial.X := by
        simp [Yp, tutteF1_def]
      have hpoly_nzd : ∀ p : Polynomial A, (1 - Polynomial.X) * p = 0 → p = 0 := by
        intro p hp
        ext k
        change p.coeff k = 0
        induction k with
        | zero =>
          have h0 := congrArg (fun q : Polynomial A ↦ q.coeff 0) hp
          simpa [sub_mul] using h0
        | succ k ih =>
          have hk := congrArg (fun q : Polynomial A ↦ q.coeff (k + 1)) hp
          rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, ih, sub_zero,
            Polynomial.coeff_zero] at hk
          exact hk
      refine PowerSeries.ext fun N ↦ ?_
      rw [map_zero]
      induction N using Nat.strongRecOn with
      | ind N ih =>
        have hN := congrArg (PowerSeries.coeff N) hg
        rw [PowerSeries.coeff_mul, map_zero, Finset.sum_eq_single (0, N)] at hN
        · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hconst] at hN
          exact hpoly_nzd _ hN
        · intro p hp hne
          have hpN : p.1 + p.2 = N := Finset.mem_antidiagonal.mp hp
          have hlt : p.2 < N := by
            rcases eq_or_ne p.1 0 with h0 | h0
            · exact absurd (Prod.ext h0 (by omega)) hne
            · omega
          rw [ih p.2 hlt, mul_zero]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add N)) h
    exact sub_eq_zero.mp (hcancel _ hfac)
  have he : ∀ q : ℚ, PowerSeries.C (algebraMap ℚ A q) = qC q := fun _ ↦ rfl
  have hev := congrArg (evalPoly (PowerSeries.C (R := A)) y₀) hpoly
  have hy1 : evalPoly (PowerSeries.C (R := A)) y₀ y1p = y₁ := evalPoly_eval_map_C y₁ y₀
  have hy2 : evalPoly (PowerSeries.C (R := A)) y₀ y2p = y₂ := evalPoly_eval_map_C y₂ y₀
  have hy0 : evalPoly (PowerSeries.C (R := A)) y₀ Yp = y₀ := evalPoly_C_X _ _
  simpa only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, evalPoly_X,
    evalPoly_tutteSigma, evalPoly_mapSeries3 _ he _ constantCoeff_tutteX, hy0, hy1, hy2] using hev

end Step4PlanarThreeMarked

end PaperLib.RootedMap
