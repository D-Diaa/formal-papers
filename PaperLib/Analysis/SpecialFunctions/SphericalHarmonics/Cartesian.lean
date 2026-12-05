module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SurfaceMeasure
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Cartesian Spherical Harmonics and Three-Dimensional Solid Tesseral Harmonics

Constructs the global Cartesian polynomial extension `SphericalHarmonic.cartesianHarmonicPoly` of
complex spherical harmonics on $\mathbb{R}^3$, the $L^2(\mathbb{S}^2)$-orthonormal real Cartesian
tesseral harmonics `SphericalHarmonic.tesseralHarmonic3D`, and their degree-$\ell$ homogeneous solid
extensions `SphericalHarmonic.solidTesseralHarmonic3D`.

Proves global $C^\infty$ smoothness of `tesseralHarmonic3D`, exact agreement with
`realTesseralHarmonic` on $\mathbb{S}^2$, full $L^2(\mathbb{S}^2)$ Kronecker-delta orthonormality
against `volume.toSphere`, degree-$\ell$ positive homogeneity and punctured $C^\infty$ regularity of
`solidTesseralHarmonic3D`, Euler's radial identity $\langle \nabla H, x \rangle = \ell H$, and
punctured three-dimensional harmonicity $\Delta H(x) = 0$ (`HarmonicAt`) for every $x \ne 0$ via the
$k$-fold differentiated Legendre Sturm–Liouville equation.

## Main declarations

* `SphericalHarmonic.cartesianHarmonicPoly`, `SphericalHarmonic.cartesianHarmonicPoly_sphereParam`,
  `SphericalHarmonic.contDiff_cartesianHarmonicPoly`.
* `SphericalHarmonic.tesseralHarmonic3D`, `SphericalHarmonic.tesseralHarmonic3D_zero_zero`,
  `SphericalHarmonic.contDiff_tesseralHarmonic3D`,
  `SphericalHarmonic.tesseralHarmonic3D_sphereParam`,
  `SphericalHarmonic.integral_tesseralHarmonic3D_mul_toSphere`.
* `SphericalHarmonic.solidTesseralHarmonic3D`,
  `SphericalHarmonic.solidTesseralHarmonic3D_smul_nonneg`,
  `SphericalHarmonic.contDiffAt_solidTesseralHarmonic3D`,
  `SphericalHarmonic.inner_gradient_solidTesseralHarmonic3D_self`,
  `SphericalHarmonic.laplacian_solidTesseralHarmonic3D_eq_zero`,
  `SphericalHarmonic.harmonicAt_solidTesseralHarmonic3D`.
-/

@[expose] public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Metric PaperLib.SphericalHarmonic
open scoped ContDiff Gradient Real RealInnerProductSpace Topology

namespace SphericalHarmonic

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

-- ## Cartesian harmonic polynomials

/-- Global complex Cartesian harmonic polynomial on $\mathbb{R}^3$ matching the Condon–Shortley
spherical harmonic $Y_\ell^m$ on the unit sphere $\mathbb{S}^2$, and vanishing for $|m| > \ell$. -/
def cartesianHarmonicPoly (ℓ : ℕ) (m : ℤ) (x : E3) : ℂ :=
  if |m| ≤ (ℓ : ℤ) then
    let pv := ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre ℓ)).eval (x 2)
    if 0 ≤ m then
      (((-1 : ℝ) ^ m.natAbs * normFactor ℓ m * pv : ℝ) : ℂ) *
        ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ m.natAbs
    else
      ((normFactor ℓ (m.natAbs : ℤ) * pv : ℝ) : ℂ) *
        ((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ m.natAbs
  else 0

/-- Definitional equality for `SphericalHarmonic.cartesianHarmonicPoly`. -/
lemma cartesianHarmonicPoly_def (ℓ : ℕ) (m : ℤ) :
    cartesianHarmonicPoly ℓ m = fun x : E3 ↦
      if |m| ≤ (ℓ : ℤ) then
        let pv := ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre ℓ)).eval (x 2)
        if 0 ≤ m then
          (((-1 : ℝ) ^ m.natAbs * normFactor ℓ m * pv : ℝ) : ℂ) *
            ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ m.natAbs
        else
          ((normFactor ℓ (m.natAbs : ℤ) * pv : ℝ) : ℂ) *
            ((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ m.natAbs
      else 0 := rfl

/-- Pointwise evaluation formula for `SphericalHarmonic.cartesianHarmonicPoly`. -/
lemma cartesianHarmonicPoly_apply (ℓ : ℕ) (m : ℤ) (x : E3) :
    cartesianHarmonicPoly ℓ m x =
      if |m| ≤ (ℓ : ℤ) then
        let pv := ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre ℓ)).eval (x 2)
        if 0 ≤ m then
          (((-1 : ℝ) ^ m.natAbs * normFactor ℓ m * pv : ℝ) : ℂ) *
            ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ m.natAbs
        else
          ((normFactor ℓ (m.natAbs : ℤ) * pv : ℝ) : ℂ) *
            ((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ m.natAbs
      else 0 := rfl

/-- Vanishing of `SphericalHarmonic.cartesianHarmonicPoly` for `m < -(ℓ : ℤ)`. -/
@[simp, grind =]
theorem cartesianHarmonicPoly_eq_zero_of_lt {ℓ : ℕ} {m : ℤ} (hm : m < -(ℓ : ℤ)) (x : E3) :
    cartesianHarmonicPoly ℓ m x = 0 := by
  simp only [cartesianHarmonicPoly_apply, show ¬|m| ≤ (ℓ : ℤ) by rw [abs_le]; omega, ↓reduceIte]

/-- Vanishing of `SphericalHarmonic.cartesianHarmonicPoly` for `(ℓ : ℤ) < m`. -/
@[simp, grind =]
theorem cartesianHarmonicPoly_eq_zero_of_gt {ℓ : ℕ} {m : ℤ} (hm : (ℓ : ℤ) < m) (x : E3) :
    cartesianHarmonicPoly ℓ m x = 0 := by
  simp only [cartesianHarmonicPoly_apply, show ¬|m| ≤ (ℓ : ℤ) by rw [abs_le]; omega, ↓reduceIte]

/-- Unconditional formula for `SphericalHarmonic.cartesianHarmonicPoly` at nonnegative order `k`. -/
theorem cartesianHarmonicPoly_natCast (ℓ k : ℕ) (x : E3) :
    cartesianHarmonicPoly ℓ (k : ℤ) x =
      (((-1 : ℝ) ^ k * normFactor ℓ (k : ℤ) *
        ((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).eval (x 2) : ℝ) : ℂ) *
        ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ k := by
  rw [cartesianHarmonicPoly_apply]
  split_ifs with hk h0
  · simp [Int.natAbs_natCast]
  · exact absurd (Int.natCast_nonneg k) h0
  · rw [normFactor_eq_zero_of_gt (by simp only [abs_of_nonneg (Int.natCast_nonneg k)] at hk; omega)]
    simp

/-- Order-$0$ evaluation of `SphericalHarmonic.cartesianHarmonicPoly`. -/
@[simp, grind =]
theorem cartesianHarmonicPoly_zero_right (ℓ : ℕ) (x : E3) :
    cartesianHarmonicPoly ℓ 0 x =
      ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) *
        (Polynomial.legendre ℓ).eval (x 2) : ℝ) : ℂ) := by
  simpa [normFactor_zero_right] using cartesianHarmonicPoly_natCast ℓ 0 x

/-- Conjugation symmetry of `SphericalHarmonic.cartesianHarmonicPoly` under `m ↦ -m`. -/
theorem cartesianHarmonicPoly_neg (ℓ : ℕ) (m : ℤ) (x : E3) :
    cartesianHarmonicPoly ℓ (-m) x = (-1 : ℂ) ^ m * star (cartesianHarmonicPoly ℓ m x) := by
  have hpos (k : ℕ) : cartesianHarmonicPoly ℓ (-((k + 1 : ℕ) : ℤ)) x =
      (-1 : ℂ) ^ ((k + 1 : ℕ) : ℤ) * star (cartesianHarmonicPoly ℓ ((k + 1 : ℕ) : ℤ) x) := by
    by_cases hm : |((k + 1 : ℕ) : ℤ)| ≤ (ℓ : ℤ)
    · have hm' : |-((k + 1 : ℕ) : ℤ)| ≤ (ℓ : ℤ) := by rwa [abs_neg]
      simp only [cartesianHarmonicPoly_apply, hm, hm', Int.natCast_nonneg,
        show ¬(0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) by omega, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast,
        star_mul', star_pow, Complex.star_def, Complex.conj_ofReal, map_add, map_mul,
        Complex.conj_I, neg_mul, zpow_natCast, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_neg, Complex.ofReal_one, map_neg, map_one]
      have hsq : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
      linear_combination (normFactor ℓ ((k + 1 : ℕ) : ℤ) : ℂ) *
        ((((Polynomial.derivative^[k + 1]) (Polynomial.legendre ℓ)).eval (x 2) : ℝ) : ℂ) *
        ((x 0 : ℂ) + -(Complex.I * (x 1 : ℂ))) ^ (k + 1) * hsq.symm
    · have hm' : ¬|-((k + 1 : ℕ) : ℤ)| ≤ (ℓ : ℤ) := by rwa [abs_neg]
      rw [cartesianHarmonicPoly_apply, cartesianHarmonicPoly_apply, ite_eq_right hm',
        ite_eq_right hm]
      simp
  rcases lt_trichotomy m 0 with hlt | rfl | hgt
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m).toNat - 1, by omega⟩
    have h := congr_arg (fun z : ℂ ↦ (-1 : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) * star z) (hpos k)
    have hsq : (-1 : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) * (-1 : ℂ) ^ ((k + 1 : ℕ) : ℤ) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_add_cancel, zpow_zero]
    simp only [star_mul', star_star, star_zpow₀, star_neg, star_one, ← mul_assoc, hsq, one_mul] at h
    simpa only [neg_neg] using h.symm
  · simp [cartesianHarmonicPoly_zero_right]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = ((k + 1 : ℕ) : ℤ) := ⟨m.toNat - 1, by omega⟩
    exact hpos k

private lemma contDiff_poly_eval (p : Polynomial ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ p.eval t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
    simpa [Polynomial.eval_monomial] using
      (contDiff_const.mul (contDiff_id.pow n) : ContDiff ℝ ∞ fun t : ℝ ↦ a * t ^ n)

private lemma contDiff_coord (i : Fin 3) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun y : E3 ↦ y i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- Global $C^\infty$ smoothness of `SphericalHarmonic.cartesianHarmonicPoly` on $\mathbb{R}^3$. -/
theorem contDiff_cartesianHarmonicPoly (ℓ : ℕ) (m : ℤ) :
    ContDiff ℝ ∞ (cartesianHarmonicPoly ℓ m) := by
  have hx (i : Fin 3) : ContDiff ℝ ∞ (fun x : E3 ↦ (x i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_coord i ∞)
  have hp (k : ℕ) : ContDiff ℝ ∞ (fun x : E3 ↦
      ((((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).eval (x 2) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_poly_eval _).comp (contDiff_coord 2 ∞))
  by_cases hm : |m| ≤ (ℓ : ℤ)
  · rcases le_or_gt 0 m with hm0 | hm0
    · rw [show cartesianHarmonicPoly ℓ m = fun x : E3 ↦
          ((((-1 : ℝ) ^ m.natAbs * normFactor ℓ m : ℝ) : ℂ)) *
            ((((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre ℓ)).eval (x 2) : ℝ) : ℂ) *
            ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ m.natAbs by
          ext x; simp only [cartesianHarmonicPoly_apply, hm, hm0, ↓reduceIte, Complex.ofReal_mul]]
      exact (contDiff_const.mul (hp m.natAbs)).mul (((hx 0).add (contDiff_const.mul (hx 1))).pow _)
    · rw [show cartesianHarmonicPoly ℓ m = fun x : E3 ↦
          ((normFactor ℓ (m.natAbs : ℤ) : ℂ)) *
            ((((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre ℓ)).eval (x 2) : ℝ) : ℂ) *
            ((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ m.natAbs by
          ext x; simp only [cartesianHarmonicPoly_apply, hm, not_le.mpr hm0, ↓reduceIte,
            Complex.ofReal_mul]]
      exact (contDiff_const.mul (hp m.natAbs)).mul (((hx 0).sub (contDiff_const.mul (hx 1))).pow _)
  · rw [show cartesianHarmonicPoly ℓ m = fun _ : E3 ↦ (0 : ℂ) by
        ext x; simp [cartesianHarmonicPoly_apply, hm]]
    exact contDiff_const

/-- Exact agreement of `cartesianHarmonicPoly` on `sphereParam` with `sphericalHarmonic`. -/
theorem cartesianHarmonicPoly_sphereParam (ℓ : ℕ) (m : ℤ) (θ : ℝ) {ψ : ℝ}
    (hψ : ψ ∈ Set.Icc 0 π) :
    cartesianHarmonicPoly ℓ m (sphereParam θ (π / 2 - ψ)) = sphericalHarmonic ℓ m θ ψ := by
  have hnat (k : ℕ) :
      cartesianHarmonicPoly ℓ (k : ℤ) (sphereParam θ (π / 2 - ψ)) =
        sphericalHarmonic ℓ (k : ℤ) θ ψ := by
    have h0 : sphereParam θ (π / 2 - ψ) 0 = Real.sin ψ * Real.cos θ := by
      simp [Real.cos_pi_div_two_sub]
    have h1 : sphereParam θ (π / 2 - ψ) 1 = Real.sin ψ * Real.sin θ := by
      simp [Real.cos_pi_div_two_sub]
    have h2 : sphereParam θ (π / 2 - ψ) 2 = Real.cos ψ := by
      simp [Real.sin_pi_div_two_sub]
    have hexp : (((Real.sin ψ * Real.cos θ : ℝ) : ℂ) +
          Complex.I * ((Real.sin ψ * Real.sin θ : ℝ) : ℂ)) ^ k =
        ((Real.sin ψ ^ k : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
      rw [show ((Real.sin ψ * Real.cos θ : ℝ) : ℂ) +
            Complex.I * ((Real.sin ψ * Real.sin θ : ℝ) : ℂ) =
          (Real.sin ψ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) by
            rw [Complex.exp_mul_I]; push_cast; ring,
        mul_pow, ← Complex.exp_nat_mul]
      push_cast; congr 2; ring
    rw [cartesianHarmonicPoly_natCast, h0, h1, h2, hexp, sphericalHarmonic_def,
      Real.assocLegendre_cos ℓ (k : ℤ) hψ]
    simp only [Nat.cast_nonneg, ↓reduceIte, Int.natAbs_natCast, Int.cast_natCast]
    push_cast; ring
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    exact hnat k
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m).toNat - 1, by omega⟩
    rw [cartesianHarmonicPoly_neg, hnat (k + 1)]
    have hconj := congr_arg star (star_sphericalHarmonic_neg ℓ ((k + 1 : ℕ) : ℤ) θ ψ)
    simp only [star_star, star_mul', star_zpow₀, star_neg, star_one] at hconj
    rw [hconj]

-- ## Real Cartesian tesseral harmonics

/-- Real Cartesian tesseral harmonic on $\mathbb{R}^3$ agreeing with `realTesseralHarmonic ℓ m`
on the unit sphere $\mathbb{S}^2$ and smooth everywhere on $\mathbb{R}^3$. -/
def tesseralHarmonic3D (ℓ : ℕ) (m : ℤ) (x : E3) : ℝ :=
  if m < 0 then Real.sqrt 2 * (-1 : ℝ) ^ m * (cartesianHarmonicPoly ℓ (-m) x).im
  else if m = 0 then (cartesianHarmonicPoly ℓ 0 x).re
  else Real.sqrt 2 * (-1 : ℝ) ^ m * (cartesianHarmonicPoly ℓ m x).re

/-- Definitional equality for `SphericalHarmonic.tesseralHarmonic3D`. -/
lemma tesseralHarmonic3D_def (ℓ : ℕ) (m : ℤ) :
    tesseralHarmonic3D ℓ m = fun x : E3 ↦
      if m < 0 then Real.sqrt 2 * (-1 : ℝ) ^ m * (cartesianHarmonicPoly ℓ (-m) x).im
      else if m = 0 then (cartesianHarmonicPoly ℓ 0 x).re
      else Real.sqrt 2 * (-1 : ℝ) ^ m * (cartesianHarmonicPoly ℓ m x).re := rfl

/-- Pointwise evaluation formula for `SphericalHarmonic.tesseralHarmonic3D`. -/
lemma tesseralHarmonic3D_apply (ℓ : ℕ) (m : ℤ) (x : E3) :
    tesseralHarmonic3D ℓ m x =
      if m < 0 then Real.sqrt 2 * (-1 : ℝ) ^ m * (cartesianHarmonicPoly ℓ (-m) x).im
      else if m = 0 then (cartesianHarmonicPoly ℓ 0 x).re
      else Real.sqrt 2 * (-1 : ℝ) ^ m * (cartesianHarmonicPoly ℓ m x).re := rfl

/-- Evaluation of `SphericalHarmonic.tesseralHarmonic3D` for negative azimuthal order `m < 0`. -/
theorem tesseralHarmonic3D_of_neg (ℓ : ℕ) {m : ℤ} (hm : m < 0) (x : E3) :
    tesseralHarmonic3D ℓ m x =
      Real.sqrt 2 * (-1 : ℝ) ^ m * (cartesianHarmonicPoly ℓ (-m) x).im := by
  simp [tesseralHarmonic3D_apply, hm]

/-- Evaluation of `SphericalHarmonic.tesseralHarmonic3D` for positive azimuthal order `0 < m`. -/
theorem tesseralHarmonic3D_of_pos (ℓ : ℕ) {m : ℤ} (hm : 0 < m) (x : E3) :
    tesseralHarmonic3D ℓ m x =
      Real.sqrt 2 * (-1 : ℝ) ^ m * (cartesianHarmonicPoly ℓ m x).re := by
  simp [tesseralHarmonic3D_apply, not_lt.mpr hm.le, hm.ne']

/-- Zonal ($m = 0$) evaluation of `SphericalHarmonic.tesseralHarmonic3D`. -/
@[simp, grind =]
theorem tesseralHarmonic3D_zero_right (ℓ : ℕ) (x : E3) :
    tesseralHarmonic3D ℓ 0 x =
      Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) * (Polynomial.legendre ℓ).eval (x 2) := by
  simp [tesseralHarmonic3D_apply, cartesianHarmonicPoly_zero_right]

/-- Vanishing of `SphericalHarmonic.tesseralHarmonic3D` for `m < -(ℓ : ℤ)`. -/
@[simp, grind =]
theorem tesseralHarmonic3D_eq_zero_of_lt {ℓ : ℕ} {m : ℤ} (hm : m < -(ℓ : ℤ)) (x : E3) :
    tesseralHarmonic3D ℓ m x = 0 := by
  rw [tesseralHarmonic3D_of_neg ℓ (by omega), cartesianHarmonicPoly_eq_zero_of_gt (by omega)]
  simp

/-- Vanishing of `SphericalHarmonic.tesseralHarmonic3D` for `(ℓ : ℤ) < m`. -/
@[simp, grind =]
theorem tesseralHarmonic3D_eq_zero_of_gt {ℓ : ℕ} {m : ℤ} (hm : (ℓ : ℤ) < m) (x : E3) :
    tesseralHarmonic3D ℓ m x = 0 := by
  rw [tesseralHarmonic3D_of_pos ℓ (by omega), cartesianHarmonicPoly_eq_zero_of_gt hm]
  simp

/-- Monopole evaluation: `tesseralHarmonic3D 0 0 x = 1 / Real.sqrt (4 * π)` everywhere on
$\mathbb{R}^3$. -/
@[grind =]
theorem tesseralHarmonic3D_zero_zero (x : E3) :
    tesseralHarmonic3D 0 0 x = 1 / Real.sqrt (4 * π) := by
  rw [tesseralHarmonic3D_zero_right, Nat.cast_zero, Polynomial.legendre_zero, Polynomial.eval_one]
  simp

/-- Degree-$0$ real tesseral harmonics are constant functions on $\mathbb{R}^3$. -/
theorem tesseralHarmonic3D_zero_left_eq_const (m : ℤ) (x : E3) :
    tesseralHarmonic3D 0 m x = tesseralHarmonic3D 0 m 0 := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [tesseralHarmonic3D_eq_zero_of_lt (by omega), tesseralHarmonic3D_eq_zero_of_lt (by omega)]
  · rw [tesseralHarmonic3D_zero_zero, tesseralHarmonic3D_zero_zero]
  · rw [tesseralHarmonic3D_eq_zero_of_gt (by omega), tesseralHarmonic3D_eq_zero_of_gt (by omega)]

/-- Global $C^\infty$ smoothness of `SphericalHarmonic.tesseralHarmonic3D` on all of
$\mathbb{R}^3$. -/
theorem contDiff_tesseralHarmonic3D (ℓ : ℕ) (m : ℤ) : ContDiff ℝ ∞ (tesseralHarmonic3D ℓ m) := by
  rw [tesseralHarmonic3D_def]
  split_ifs
  · exact contDiff_const.mul (Complex.imCLM.contDiff.comp (contDiff_cartesianHarmonicPoly ℓ (-m)))
  · exact Complex.reCLM.contDiff.comp (contDiff_cartesianHarmonicPoly ℓ 0)
  · exact contDiff_const.mul (Complex.reCLM.contDiff.comp (contDiff_cartesianHarmonicPoly ℓ m))

/-- Exact agreement on $\mathbb{S}^2$: for all $\theta \in \mathbb{R}$ and $\psi \in [0, \pi]$,
`tesseralHarmonic3D ℓ m (sphereParam θ (π / 2 - ψ)) = realTesseralHarmonic ℓ m θ ψ`. -/
theorem tesseralHarmonic3D_sphereParam (ℓ : ℕ) (m : ℤ) (θ : ℝ) {ψ : ℝ}
    (hψ : ψ ∈ Set.Icc 0 π) :
    tesseralHarmonic3D ℓ m (sphereParam θ (π / 2 - ψ)) = realTesseralHarmonic ℓ m θ ψ := by
  rw [tesseralHarmonic3D_apply]
  split_ifs with hm h0
  · rw [realTesseralHarmonic_of_neg ℓ hm, cartesianHarmonicPoly_sphereParam ℓ (-m) θ hψ,
      sphericalHarmonicIm_def]
  · subst h0
    rw [realTesseralHarmonic_zero_right, cartesianHarmonicPoly_sphereParam ℓ 0 θ hψ,
      sphericalHarmonicRe_def]
  · rw [realTesseralHarmonic_of_pos ℓ (lt_of_le_of_ne (not_lt.mp hm) (Ne.symm h0)),
      cartesianHarmonicPoly_sphereParam ℓ m θ hψ, sphericalHarmonicRe_def]

/-- Full $L^2(\mathbb{S}^2)$ Kronecker-delta orthonormality of `tesseralHarmonic3D` against
Mathlib's canonical unit-sphere surface measure `volume.toSphere`. -/
theorem integral_tesseralHarmonic3D_mul_toSphere {ℓ₁ ℓ₂ : ℕ} {m₁ m₂ : ℤ}
    (hm₁ : |m₁| ≤ (ℓ₁ : ℤ)) (hm₂ : |m₂| ≤ (ℓ₂ : ℤ)) :
    ∫ x : S2, tesseralHarmonic3D ℓ₁ m₁ (x : E3) * tesseralHarmonic3D ℓ₂ m₂ (x : E3)
        ∂(volume : Measure E3).toSphere =
      if (ℓ₁, m₁) = (ℓ₂, m₂) then 1 else 0 := by
  rw [integral_toSphere_fin_three_mul_eq_sphericalInnerReal
    (contDiff_tesseralHarmonic3D ℓ₁ m₁).continuous
    (contDiff_tesseralHarmonic3D ℓ₂ m₂).continuous]
  have hinner :
      sphericalInnerReal (fun θ ψ ↦ tesseralHarmonic3D ℓ₁ m₁ (sphereParam θ (π / 2 - ψ)))
          (fun θ ψ ↦ tesseralHarmonic3D ℓ₂ m₂ (sphereParam θ (π / 2 - ψ))) =
        sphericalInnerReal (realTesseralHarmonic ℓ₁ m₁) (realTesseralHarmonic ℓ₂ m₂) := by
    rw [sphericalInnerReal_def, sphericalInnerReal_def]
    refine intervalIntegral.integral_congr fun ψ hψ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hψ
    congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [tesseralHarmonic3D_sphereParam ℓ₁ m₁ θ hψ, tesseralHarmonic3D_sphereParam ℓ₂ m₂ θ hψ]
  rw [hinner, sphericalInnerReal_realTesseralHarmonic hm₁ hm₂]

-- ## Solid tesseral harmonics and harmonicity away from the origin

/-- Degree-$\ell$ homogeneous solid tesseral harmonic on $\mathbb{R}^3$, extending
`tesseralHarmonic3D ℓ m` radially by $\|x\|^\ell Y_{\ell, m}(x / \|x\|)$ for $x \ne 0$. -/
def solidTesseralHarmonic3D (ℓ : ℕ) (m : ℤ) (x : E3) : ℝ :=
  if x = 0 then (if ℓ = 0 then tesseralHarmonic3D 0 m 0 else 0)
  else ‖x‖ ^ ℓ * tesseralHarmonic3D ℓ m (‖x‖⁻¹ • x)

/-- Definitional equality for `SphericalHarmonic.solidTesseralHarmonic3D`. -/
lemma solidTesseralHarmonic3D_def (ℓ : ℕ) (m : ℤ) :
    solidTesseralHarmonic3D ℓ m = fun x : E3 ↦
      if x = 0 then (if ℓ = 0 then tesseralHarmonic3D 0 m 0 else 0)
      else ‖x‖ ^ ℓ * tesseralHarmonic3D ℓ m (‖x‖⁻¹ • x) := rfl

/-- Pointwise evaluation formula for `SphericalHarmonic.solidTesseralHarmonic3D`. -/
lemma solidTesseralHarmonic3D_apply (ℓ : ℕ) (m : ℤ) (x : E3) :
    solidTesseralHarmonic3D ℓ m x =
      if x = 0 then (if ℓ = 0 then tesseralHarmonic3D 0 m 0 else 0)
      else ‖x‖ ^ ℓ * tesseralHarmonic3D ℓ m (‖x‖⁻¹ • x) := rfl

/-- Origin evaluation of `SphericalHarmonic.solidTesseralHarmonic3D`. -/
@[simp, grind =]
theorem solidTesseralHarmonic3D_zero (ℓ : ℕ) (m : ℤ) :
    solidTesseralHarmonic3D ℓ m 0 = if ℓ = 0 then tesseralHarmonic3D 0 m 0 else 0 := by
  simp [solidTesseralHarmonic3D_apply]

/-- Punctured-space evaluation of `SphericalHarmonic.solidTesseralHarmonic3D` for `x ≠ 0`. -/
theorem solidTesseralHarmonic3D_of_ne_zero (ℓ : ℕ) (m : ℤ) {x : E3} (hx : x ≠ 0) :
    solidTesseralHarmonic3D ℓ m x = ‖x‖ ^ ℓ * tesseralHarmonic3D ℓ m (‖x‖⁻¹ • x) := by
  simp [solidTesseralHarmonic3D_apply, hx]

/-- Agreement of `solidTesseralHarmonic3D` with `tesseralHarmonic3D` on the unit sphere. -/
theorem solidTesseralHarmonic3D_of_norm_eq_one (ℓ : ℕ) (m : ℤ) {x : E3} (hx : ‖x‖ = 1) :
    solidTesseralHarmonic3D ℓ m x = tesseralHarmonic3D ℓ m x := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  rw [solidTesseralHarmonic3D_of_ne_zero ℓ m hx0, hx, one_pow, one_mul, inv_one, one_smul]

/-- Vanishing of `SphericalHarmonic.solidTesseralHarmonic3D` for `m < -(ℓ : ℤ)`. -/
@[simp, grind =]
theorem solidTesseralHarmonic3D_eq_zero_of_lt {ℓ : ℕ} {m : ℤ} (hm : m < -(ℓ : ℤ)) (x : E3) :
    solidTesseralHarmonic3D ℓ m x = 0 := by
  rw [solidTesseralHarmonic3D_apply]
  split_ifs with hx hℓ
  · subst hℓ; exact tesseralHarmonic3D_eq_zero_of_lt hm 0
  · rfl
  · rw [tesseralHarmonic3D_eq_zero_of_lt hm, mul_zero]

/-- Vanishing of `SphericalHarmonic.solidTesseralHarmonic3D` for `(ℓ : ℤ) < m`. -/
@[simp, grind =]
theorem solidTesseralHarmonic3D_eq_zero_of_gt {ℓ : ℕ} {m : ℤ} (hm : (ℓ : ℤ) < m) (x : E3) :
    solidTesseralHarmonic3D ℓ m x = 0 := by
  rw [solidTesseralHarmonic3D_apply]
  split_ifs with hx hℓ
  · subst hℓ; exact tesseralHarmonic3D_eq_zero_of_gt hm 0
  · rfl
  · rw [tesseralHarmonic3D_eq_zero_of_gt hm, mul_zero]

/-- Positive homogeneity of degree $\ell$ for `SphericalHarmonic.solidTesseralHarmonic3D`. -/
theorem solidTesseralHarmonic3D_smul_nonneg (ℓ : ℕ) (m : ℤ) {c : ℝ} (hc : 0 ≤ c) (x : E3) :
    solidTesseralHarmonic3D ℓ m (c • x) = c ^ ℓ * solidTesseralHarmonic3D ℓ m x := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · rw [zero_smul, solidTesseralHarmonic3D_zero]
    rcases eq_or_ne ℓ 0 with rfl | hℓ
    · simp only [↓reduceIte, pow_zero, one_mul]
      by_cases hx : x = 0
      · subst hx; simp
      · rw [solidTesseralHarmonic3D_of_ne_zero 0 m hx, pow_zero, one_mul]
        exact (tesseralHarmonic3D_zero_left_eq_const m _).symm
    · simp [hℓ]
  · by_cases hx : x = 0
    · subst hx; rw [smul_zero, solidTesseralHarmonic3D_zero]
      rcases eq_or_ne ℓ 0 with rfl | hℓ <;> simp [*]
    · have hcx : c • x ≠ 0 := smul_ne_zero hcpos.ne' hx
      rw [solidTesseralHarmonic3D_of_ne_zero ℓ m hcx, solidTesseralHarmonic3D_of_ne_zero ℓ m hx,
        norm_smul, Real.norm_of_nonneg hc, mul_pow, smul_smul, mul_inv,
        show c⁻¹ * ‖x‖⁻¹ * c = ‖x‖⁻¹ by field_simp [hcpos.ne']]
      ring

/-- Smoothness ($C^\infty$) of `SphericalHarmonic.solidTesseralHarmonic3D` at every `x ≠ 0`. -/
theorem contDiffAt_solidTesseralHarmonic3D (ℓ : ℕ) (m : ℤ) {x : E3} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (solidTesseralHarmonic3D ℓ m) x := by
  have hnorm : ContDiffAt ℝ ∞ (fun y : E3 ↦ ‖y‖) x := contDiffAt_norm ℝ hx
  have hunit : ContDiffAt ℝ ∞ (fun y : E3 ↦ ‖y‖⁻¹ • y) x :=
    (hnorm.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  have hmain : ContDiffAt ℝ ∞ (fun y : E3 ↦ ‖y‖ ^ ℓ * tesseralHarmonic3D ℓ m (‖y‖⁻¹ • y)) x :=
    (hnorm.pow ℓ).mul ((contDiff_tesseralHarmonic3D ℓ m).contDiffAt.comp x hunit)
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
  exact solidTesseralHarmonic3D_of_ne_zero ℓ m hy

/-- Smoothness ($C^\infty$) of `SphericalHarmonic.solidTesseralHarmonic3D` on `{0}ᶜ`. -/
theorem contDiffOn_solidTesseralHarmonic3D (ℓ : ℕ) (m : ℤ) :
    ContDiffOn ℝ ∞ (solidTesseralHarmonic3D ℓ m) {0}ᶜ := fun _ hx ↦
  (contDiffAt_solidTesseralHarmonic3D ℓ m hx).contDiffWithinAt

/-- Euler's radial derivative identity for `SphericalHarmonic.solidTesseralHarmonic3D`:
$\langle \nabla H_{\ell, m}(x), x \rangle = \ell H_{\ell, m}(x)$ for every $x \ne 0$. -/
theorem inner_gradient_solidTesseralHarmonic3D_self (ℓ : ℕ) (m : ℤ) {x : E3} (hx : x ≠ 0) :
    ⟪∇ (solidTesseralHarmonic3D ℓ m) x, x⟫_ℝ = (ℓ : ℝ) * solidTesseralHarmonic3D ℓ m x := by
  have hdiff : DifferentiableAt ℝ (solidTesseralHarmonic3D ℓ m) x :=
    (contDiffAt_solidTesseralHarmonic3D ℓ m hx).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun t : ℝ ↦ solidTesseralHarmonic3D ℓ m (t • x))
      ((1 : ℝ →L[ℝ] ℝ).smulRight ⟪∇ (solidTesseralHarmonic3D ℓ m) x, x⟫_ℝ) 1 := by
    let rayCLM : ℝ →L[ℝ] E3 := (1 : ℝ →L[ℝ] ℝ).smulRight x
    have hfd : HasFDerivAt (solidTesseralHarmonic3D ℓ m)
        (toDual ℝ E3 (∇ (solidTesseralHarmonic3D ℓ m) x)) (rayCLM 1) := by
      simpa [rayCLM] using hdiff.hasGradientAt.hasFDerivAt
    have hcomp : HasFDerivAt (solidTesseralHarmonic3D ℓ m ∘ ⇑rayCLM) _ 1 :=
      hfd.comp (1 : ℝ) rayCLM.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    apply ContinuousLinearMap.ext_ring
    simp [rayCLM]
  have h2 : HasFDerivAt (fun t : ℝ ↦ t ^ ℓ * solidTesseralHarmonic3D ℓ m x)
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((ℓ : ℝ) * solidTesseralHarmonic3D ℓ m x)) 1 := by
    have hd := ((hasDerivAt_pow ℓ (1 : ℝ)).mul_const (solidTesseralHarmonic3D ℓ m x)).hasFDerivAt
    refine hd.congr_fderiv ?_
    apply ContinuousLinearMap.ext_ring
    simp
  have hev : (fun t : ℝ ↦ solidTesseralHarmonic3D ℓ m (t • x)) =ᶠ[𝓝 (1 : ℝ)]
      fun t : ℝ ↦ t ^ ℓ * solidTesseralHarmonic3D ℓ m x := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    exact solidTesseralHarmonic3D_smul_nonneg ℓ m ht.le x
  have hu := (h1.congr_of_eventuallyEq hev.symm).unique h2
  simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hu

-- ## Punctured harmonicity via the k-fold differentiated Legendre ODE

private def solidBasisComplex (ℓ k : ℕ) (y : E3) : ℂ :=
  ((‖y‖ ^ ((ℓ - k : ℕ) : ℝ) *
    ((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).eval (y 2 * ‖y‖⁻¹) : ℝ) : ℂ) *
    ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) ^ k

private def horizCLM : E3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 0) +
    Complex.I • (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 1))

private lemma horizCLM_apply (y : E3) :
    horizCLM y = (y 0 : ℂ) + Complex.I * (y 1 : ℂ) := by
  simp [horizCLM, smul_eq_mul]

private lemma horizCLM_single_two : horizCLM (EuclideanSpace.single 2 (1 : ℝ)) = 0 := by
  simp [horizCLM_apply]

private lemma laplacian_horizCLM_pow (k : ℕ) (x : E3) :
    Δ (fun y : E3 ↦ (horizCLM y) ^ k) x = 0 := by
  have hfd (y : E3) : HasFDerivAt (fun z : E3 ↦ (horizCLM z) ^ k)
      ((ContinuousLinearMap.mul ℝ ℂ ((k : ℂ) * (horizCLM y) ^ (k - 1))).comp horizCLM) y := by
    have hp := ((hasDerivAt_pow k (horizCLM y)).hasFDerivAt.restrictScalars ℝ).comp y
      horizCLM.hasFDerivAt
    refine hp.congr_fderiv ?_
    ext v
    simp [mul_comm]
  rcases k with _ | _ | k
  · simp
  · have hconst : fderiv ℝ (fun z : E3 ↦ (horizCLM z) ^ 1) = fun _ ↦ horizCLM := by
      ext y v; rw [(hfd y).fderiv]; simp
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ E3)) x]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [iteratedFDeriv_two_apply, hconst]
    simp
  · let b := EuclideanSpace.basisFun (Fin 3) ℝ
    have hfdiff : DifferentiableAt ℝ (fderiv ℝ fun z : E3 ↦ (horizCLM z) ^ (k + 2)) x := by
      have hcd : ContDiff ℝ ∞ (fun z : E3 ↦ (horizCLM z) ^ (k + 2)) :=
        horizCLM.contDiff.pow (k + 2)
      exact (hcd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hfdiff]
    have hterm (i : Fin 3) :
        fderiv ℝ (fun y : E3 ↦ fderiv ℝ (fun z : E3 ↦ (horizCLM z) ^ (k + 2)) y (b i)) x (b i) =
          ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * (horizCLM (b i)) ^ 2 *
            (horizCLM x) ^ k := by
      have heq : (fun y : E3 ↦ fderiv ℝ (fun z : E3 ↦ (horizCLM z) ^ (k + 2)) y (b i)) =
          fun y ↦ (((k + 2 : ℕ) : ℂ) * horizCLM (b i)) * (horizCLM y) ^ (k + 1) := by
        ext y; rw [(hfd y).fderiv]; simp; ring
      rw [heq]
      have hpow : HasFDerivAt (fun y : E3 ↦ (horizCLM y) ^ (k + 1))
          ((ContinuousLinearMap.mul ℝ ℂ (((k + 1 : ℕ) : ℂ) * (horizCLM x) ^ k)).comp
            horizCLM) x := by
        have hp := ((hasDerivAt_pow (k + 1) (horizCLM x)).hasFDerivAt.restrictScalars ℝ).comp x
          horizCLM.hasFDerivAt
        refine hp.congr_fderiv ?_
        ext v; simp [mul_comm]
      have hmul := hpow.const_mul (((k + 2 : ℕ) : ℂ) * horizCLM (b i))
      rw [hmul.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mul_apply', smul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
      ring
    simp_rw [hterm, Fin.sum_univ_three]
    have hb0 : horizCLM (b 0) = 1 := by simp [b, horizCLM_apply]
    have hb1 : horizCLM (b 1) = Complex.I := by simp [b, horizCLM_apply]
    have hb2 : horizCLM (b 2) = 0 := by simp [b, horizCLM_apply]
    rw [hb0, hb1, hb2]
    linear_combination (((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * (horizCLM x) ^ k) *
      Complex.I_sq

private lemma fderiv_horizCLM_pow_apply (k : ℕ) (x v : E3) :
    fderiv ℝ (fun y : E3 ↦ (horizCLM y) ^ k) x v =
      (k : ℂ) * (horizCLM x) ^ (k - 1) * horizCLM v := by
  have hp := ((hasDerivAt_pow k (horizCLM x)).hasFDerivAt.restrictScalars ℝ).comp x
    horizCLM.hasFDerivAt
  rw [show (fun y : E3 ↦ (horizCLM y) ^ k) = (fun z : ℂ ↦ z ^ k) ∘ horizCLM from rfl, hp.fderiv]
  simp [mul_comm]

private lemma hasGradientAt_coord (i : Fin 3) (x : E3) :
    HasGradientAt (fun y : E3 ↦ y i) (EuclideanSpace.single i (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.congr_fderiv ?_
  ext v
  simp only [toDual_apply_apply, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  rfl

private lemma hasGradientAt_inv_norm {x : E3} (hx : x ≠ 0) :
    HasGradientAt (fun y : E3 ↦ ‖y‖⁻¹) (-(‖x‖ ^ (-3 : ℝ)) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := TauCeti.hasFDerivAt_norm_rpow_of_ne (-1) hx
  have heq : (fun y : E3 ↦ ‖y‖ ^ (-1 : ℝ)) = fun y : E3 ↦ ‖y‖⁻¹ := by
    ext y; exact Real.rpow_neg_one ‖y‖
  rw [heq] at h
  refine h.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, toDual_apply_apply,
    real_inner_smul_left]
  norm_num

private lemma laplacian_solidBasisComplex_eq_zero {ℓ k : ℕ} (hk : k ≤ ℓ) {x : E3} (hx : x ≠ 0) :
    Δ (solidBasisComplex ℓ k) x = 0 := by
  let d : ℕ := ℓ - k
  let e₂ : E3 := EuclideanSpace.single 2 (1 : ℝ)
  let p : Polynomial ℝ := (Polynomial.derivative^[k]) (Polynomial.legendre ℓ)
  let dp : Polynomial ℝ := (Polynomial.derivative^[k + 1]) (Polynomial.legendre ℓ)
  let dpp : Polynomial ℝ := (Polynomial.derivative^[k + 2]) (Polynomial.legendre ℓ)
  let f₁ : E3 → ℝ := fun y ↦ ‖y‖ ^ (d : ℝ)
  let u₂ : E3 → ℝ := fun y ↦ y 2 * ‖y‖⁻¹
  let f₂ : E3 → ℝ := fun y ↦ p.eval (u₂ y)
  let f : E3 → ℝ := fun y ↦ f₁ y * f₂ y
  let g : E3 → ℂ := fun y ↦ (horizCLM y) ^ k
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcs_sb : solidBasisComplex ℓ k = fun y ↦ f y • g y := by
    ext y; simp only [solidBasisComplex, f, f₁, f₂, u₂, g, horizCLM_apply, Complex.real_smul, d, p]
  have hcd_norm : ContDiffAt ℝ 2 (fun y : E3 ↦ ‖y‖) x := contDiffAt_norm ℝ hx
  have hcd_f₁ : ContDiffAt ℝ 2 f₁ x :=
    (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
  have hcd_inv : ContDiffAt ℝ 2 (fun y : E3 ↦ ‖y‖⁻¹) x := hcd_norm.inv hxnorm.ne'
  have hcd_y2 : ContDiffAt ℝ 2 (fun y : E3 ↦ y 2) x := (contDiff_coord 2 2).contDiffAt
  have hcd_u₂ : ContDiffAt ℝ 2 u₂ x := hcd_y2.mul hcd_inv
  have hcd_f₂ : ContDiffAt ℝ 2 f₂ x :=
    ((contDiff_poly_eval p).of_le (by simp)).contDiffAt.comp x hcd_u₂
  have hcd_f : ContDiffAt ℝ 2 f x := hcd_f₁.mul hcd_f₂
  have hcd_g : ContDiffAt ℝ 2 g x := ((horizCLM.contDiff (n := 2)).pow k).contDiffAt
  have hgrad_f₁ : HasGradientAt f₁ (((d : ℝ) * ‖x‖ ^ ((d : ℝ) - 2)) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (TauCeti.hasFDerivAt_norm_rpow_of_ne (d : ℝ) hx).congr_fderiv ?_
    ext v
    simp
  have hgrad_u₂ : HasGradientAt u₂ (‖x‖⁻¹ • e₂ - (x 2 * ‖x‖ ^ (-3 : ℝ)) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hmul := (hasGradientAt_coord 2 x).hasFDerivAt.mul (hasGradientAt_inv_norm hx).hasFDerivAt
    refine hmul.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, toDual_apply_apply, smul_eq_mul, inner_sub_left,
      real_inner_smul_left]
    ring
  have he2x : ⟪e₂, x⟫_ℝ = x 2 := by simp [e₂, EuclideanSpace.inner_single_left]
  have hxe2 : ⟪x, e₂⟫_ℝ = x 2 := by simp [e₂, EuclideanSpace.inner_single_right]
  have hinner_x_u₂ : ⟪x, ∇ u₂ x⟫_ℝ = 0 := by
    rw [hgrad_u₂.gradient, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hxe2]
    have hpow : ‖x‖ ^ (-3 : ℝ) * ‖x‖ ^ 2 = ‖x‖⁻¹ := by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hxnorm,
        show (-3 : ℝ) + (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    linear_combination -(x 2) * hpow
  have hnorm_u₂_sq : ‖∇ u₂ x‖ ^ 2 = ‖x‖ ^ (-2 : ℝ) * (1 - u₂ x ^ 2) := by
    rw [hgrad_u₂.gradient, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      show ‖e₂‖ = 1 by simp [e₂, PiLp.norm_single], mul_one,
      real_inner_smul_left, real_inner_smul_right, he2x]
    have hp2 : ‖x‖⁻¹ ^ 2 = ‖x‖ ^ (-2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast (‖x‖ ^ (-1 : ℝ)) 2, ← Real.rpow_mul hxnorm.le]
      norm_num
    have hp3 : ‖x‖ ^ (-3 : ℝ) * ‖x‖ ^ (-3 : ℝ) * ‖x‖ ^ 2 = ‖x‖ ^ (-4 : ℝ) := by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hxnorm, ← Real.rpow_add hxnorm]
      norm_num
    have hp4 : ‖x‖⁻¹ * (x 2 * ‖x‖ ^ (-3 : ℝ)) = x 2 * ‖x‖ ^ (-4 : ℝ) := by
      rw [← Real.rpow_neg_one, mul_comm (‖x‖ ^ (-1 : ℝ)), mul_assoc, ← Real.rpow_add hxnorm]
      norm_num
    have hp24 : ‖x‖ ^ (-2 : ℝ) * (x 2 * ‖x‖⁻¹) ^ 2 = x 2 ^ 2 * ‖x‖ ^ (-4 : ℝ) := by
      rw [mul_pow, hp2, mul_comm (‖x‖ ^ (-2 : ℝ)), mul_assoc, ← Real.rpow_add hxnorm]
      norm_num
    rw [mul_pow, sq_abs, show (x 2 * ‖x‖ ^ (-3 : ℝ)) ^ 2 =
      x 2 ^ 2 * (‖x‖ ^ (-3 : ℝ) * ‖x‖ ^ (-3 : ℝ)) by ring]
    dsimp only [u₂]
    linear_combination hp2 - 2 * x 2 * hp4 + x 2 ^ 2 * hp3 + hp24
  have hΔ_y2 : Δ (fun y : E3 ↦ y 2) x = 0 := by
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ E3)) x]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hconst : fderiv ℝ (fun y : E3 ↦ y 2) = fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) 2 :=
      funext fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) 2).fderiv
    rw [iteratedFDeriv_two_apply, hconst]
    simp
  have hΔ_inv : Δ (fun y : E3 ↦ ‖y‖⁻¹) x = 0 := by
    have h := TauCeti.laplacian_norm_rpow_of_ne (-1 : ℝ) hx
    rw [show (fun y : E3 ↦ ‖y‖ ^ (-1 : ℝ)) = fun y ↦ ‖y‖⁻¹ by ext y; exact Real.rpow_neg_one _] at h
    rw [h, finrank_euclideanSpace_fin]
    norm_num
  have hΔ_u₂ : Δ u₂ x = -2 * u₂ x * ‖x‖ ^ (-2 : ℝ) := by
    rw [show u₂ = fun y : E3 ↦ y 2 * ‖y‖⁻¹ from rfl, hcd_y2.laplacian_fun_mul hcd_inv,
      hΔ_y2, hΔ_inv, (hasGradientAt_coord 2 x).gradient, (hasGradientAt_inv_norm hx).gradient,
      real_inner_smul_right, he2x]
    have hp4 : ‖x‖ ^ (-3 : ℝ) = ‖x‖⁻¹ * ‖x‖ ^ (-2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hxnorm]; norm_num
    dsimp only [u₂]
    linear_combination -2 * x 2 * hp4
  have hp_deriv : deriv (fun t : ℝ ↦ p.eval t) = fun t ↦ dp.eval t := by
    ext t; simp [p, dp, ← Function.iterate_succ_apply' Polynomial.derivative]
  have hdp_deriv : deriv (fun t : ℝ ↦ dp.eval t) = fun t ↦ dpp.eval t := by
    ext t; simp [dp, dpp, ← Function.iterate_succ_apply' Polynomial.derivative]
  have hdp_eq : p.derivative = dp := by
    simp [p, dp, ← Function.iterate_succ_apply' Polynomial.derivative]
  have hp_at : HasDerivAt (fun t : ℝ ↦ p.eval t) (dp.eval (u₂ x)) (u₂ x) :=
    hdp_eq ▸ p.hasDerivAt (u₂ x)
  have hgrad_f₂ : HasGradientAt f₂ (dp.eval (u₂ x) • ∇ u₂ x) x :=
    hp_at.comp_hasGradientAt ((hcd_u₂.differentiableAt (by simp)).hasGradientAt)
  have hΔ_f₂ : Δ f₂ x = ‖x‖ ^ (-2 : ℝ) *
      ((1 - u₂ x ^ 2) * dpp.eval (u₂ x) - 2 * u₂ x * dp.eval (u₂ x)) := by
    have hcomp := ((contDiff_poly_eval p).of_le (by simp)).contDiffAt.laplacian_comp hcd_u₂
    rw [hp_deriv, hdp_deriv, hnorm_u₂_sq, hΔ_u₂] at hcomp
    dsimp only [Function.comp_def] at hcomp
    rw [show f₂ = fun y ↦ p.eval (u₂ y) from rfl, hcomp]
    ring
  have hΔ_f₁ : Δ f₁ x = (d : ℝ) * ((d : ℝ) + 1) * ‖x‖ ^ ((d : ℝ) - 2) := by
    have h := TauCeti.laplacian_norm_rpow_of_ne (d : ℝ) hx
    rw [finrank_euclideanSpace_fin] at h
    linear_combination h
  have hΔ_f : Δ f x = ‖x‖ ^ ((d : ℝ) - 2) *
      ((1 - u₂ x ^ 2) * dpp.eval (u₂ x) - 2 * u₂ x * dp.eval (u₂ x) +
        (d : ℝ) * ((d : ℝ) + 1) * p.eval (u₂ x)) := by
    rw [show f = fun y ↦ f₁ y * f₂ y from rfl, hcd_f₁.laplacian_fun_mul hcd_f₂, hΔ_f₁, hΔ_f₂,
      hgrad_f₁.gradient, hgrad_f₂.gradient, real_inner_smul_left, real_inner_smul_right,
      hinner_x_u₂]
    have hpow : ‖x‖ ^ (d : ℝ) * ‖x‖ ^ (-2 : ℝ) = ‖x‖ ^ ((d : ℝ) - 2) := by
      rw [← Real.rpow_add hxnorm, sub_eq_add_neg]
    dsimp only [f₁, f₂]
    linear_combination ((1 - u₂ x ^ 2) * dpp.eval (u₂ x) - 2 * u₂ x * dp.eval (u₂ x)) * hpow
  have hgrad_f : ∇ f x =
      (f₂ x * (d : ℝ) * ‖x‖ ^ ((d : ℝ) - 2) - dp.eval (u₂ x) * u₂ x * ‖x‖ ^ ((d : ℝ) - 2)) • x +
        (‖x‖ ^ ((d : ℝ) - 1) * dp.eval (u₂ x)) • e₂ := by
    have hf_grad : HasGradientAt f (f₁ x • (dp.eval (u₂ x) • ∇ u₂ x) +
        f₂ x • (((d : ℝ) * ‖x‖ ^ ((d : ℝ) - 2)) • x)) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hmul := hgrad_f₁.hasFDerivAt.mul hgrad_f₂.hasFDerivAt
      refine hmul.congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, toDual_apply_apply, smul_eq_mul, inner_add_left,
        real_inner_smul_left, sub_eq_add_neg]
    rw [hf_grad.gradient, hgrad_u₂.gradient, smul_sub, smul_sub]
    have hpow1 : ‖x‖ ^ (d : ℝ) * ‖x‖⁻¹ = ‖x‖ ^ ((d : ℝ) - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hxnorm, sub_eq_add_neg]
    have hpow2 : ‖x‖ ^ (d : ℝ) * ‖x‖ ^ (-3 : ℝ) = ‖x‖ ^ ((d : ℝ) - 2) * ‖x‖⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hxnorm, ← Real.rpow_add hxnorm]; congr 1; ring
    dsimp only [f₁, f₂, u₂]
    simp only [smul_smul]
    rw [show ‖x‖ ^ (d : ℝ) * (dp.eval (x 2 * ‖x‖⁻¹) * ‖x‖⁻¹) =
        ‖x‖ ^ ((d : ℝ) - 1) * dp.eval (x 2 * ‖x‖⁻¹) by linear_combination dp.eval _ * hpow1,
      show ‖x‖ ^ (d : ℝ) * (dp.eval (x 2 * ‖x‖⁻¹) * (x 2 * ‖x‖ ^ (-3 : ℝ))) =
        dp.eval (x 2 * ‖x‖⁻¹) * (x 2 * ‖x‖⁻¹) * ‖x‖ ^ ((d : ℝ) - 2) by
          linear_combination dp.eval _ * x 2 * hpow2]
    module
  have hDg : (2 : ℝ) • fderiv ℝ g x (∇ f x) =
      (((2 * (k : ℝ) * ((d : ℝ) * p.eval (u₂ x) - u₂ x * dp.eval (u₂ x)) *
        ‖x‖ ^ ((d : ℝ) - 2)) : ℝ)) • g x := by
    dsimp only [g]
    rw [fderiv_horizCLM_pow_apply, hgrad_f, map_add, map_smul, map_smul, horizCLM_single_two,
      smul_zero, add_zero, Complex.real_smul, Complex.real_smul, Complex.real_smul]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have hpow : (horizCLM x) ^ (k - 1) * horizCLM x = (horizCLM x) ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel hkpos]
      dsimp only [f₂]
      have h1 : ((2 : ℝ) : ℂ) * ((k : ℂ) * (horizCLM x) ^ (k - 1) *
            (((p.eval (u₂ x) * (d : ℝ) * ‖x‖ ^ ((d : ℝ) - 2) -
              dp.eval (u₂ x) * u₂ x * ‖x‖ ^ ((d : ℝ) - 2) : ℝ) : ℂ) * horizCLM x)) =
          ((2 : ℝ) : ℂ) * (k : ℂ) *
            (((d : ℝ) * p.eval (u₂ x) - u₂ x * dp.eval (u₂ x)) *
              ‖x‖ ^ ((d : ℝ) - 2) : ℝ) * ((horizCLM x) ^ (k - 1) * horizCLM x) := by
        simp only [Complex.ofReal_sub, Complex.ofReal_mul]; ring
      rw [h1, hpow]
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast,
        show ((2 : ℝ) : ℂ) = 2 by norm_num]
      ring
  rw [hcs_sb, hcd_f.laplacian_fun_smul hcd_g, laplacian_horizCLM_pow, smul_zero, zero_add, hDg,
    hΔ_f, Complex.real_smul, Complex.real_smul, ← add_mul]
  have hcast : (((d : ℝ) * ((d : ℝ) + 1) + 2 * (k : ℝ) * (d : ℝ)) : ℝ) =
      ((ℓ : ℝ) - k) * ((ℓ : ℝ) + k + 1) := by
    have hd_cast : (d : ℝ) = (ℓ : ℝ) - k := Nat.cast_sub hk
    rw [hd_cast]; ring
  have hode := Polynomial.iterate_derivative_legendre_eval_ode ℓ k (u₂ x)
  have hzero : ‖x‖ ^ ((d : ℝ) - 2) *
      ((1 - u₂ x ^ 2) * dpp.eval (u₂ x) - 2 * ((k : ℝ) + 1) * u₂ x * dp.eval (u₂ x) +
        ((ℓ : ℝ) - k) * ((ℓ : ℝ) + k + 1) * p.eval (u₂ x)) = 0 := by
    dsimp only [p, dp, dpp]
    rw [hode, mul_zero]
  have hid :
      (2 * (k : ℝ) * ((d : ℝ) * p.eval (u₂ x) - u₂ x * dp.eval (u₂ x)) * ‖x‖ ^ ((d : ℝ) - 2)) +
        ‖x‖ ^ ((d : ℝ) - 2) * ((1 - u₂ x ^ 2) * dpp.eval (u₂ x) - 2 * u₂ x * dp.eval (u₂ x) +
          (d : ℝ) * ((d : ℝ) + 1) * p.eval (u₂ x)) =
      ‖x‖ ^ ((d : ℝ) - 2) * ((1 - u₂ x ^ 2) * dpp.eval (u₂ x) -
        2 * ((k : ℝ) + 1) * u₂ x * dp.eval (u₂ x) +
        ((ℓ : ℝ) - k) * ((ℓ : ℝ) + k + 1) * p.eval (u₂ x)) := by
    linear_combination ‖x‖ ^ ((d : ℝ) - 2) * p.eval (u₂ x) * hcast
  rw [← Complex.ofReal_add, hid, hzero, Complex.ofReal_zero, zero_mul]

private lemma solidTesseralHarmonic3D_eventuallyEq_solidBasisComplex (ℓ : ℕ) (m : ℤ)
    (hm : |m| ≤ (ℓ : ℤ)) {x : E3} (hx : x ≠ 0) :
    ∃ (c : ℝ) (isIm : Bool),
      solidTesseralHarmonic3D ℓ m =ᶠ[𝓝 x] fun y ↦
        c * (if isIm then (solidBasisComplex ℓ m.natAbs y).im
          else (solidBasisComplex ℓ m.natAbs y).re) := by
  have hk : m.natAbs ≤ ℓ := by have := abs_le.mp hm; omega
  have hsub (y : E3) (hy : y ≠ 0) :
      ((‖y‖ ^ ℓ : ℝ) : ℂ) * cartesianHarmonicPoly ℓ (m.natAbs : ℤ) (‖y‖⁻¹ • y) =
        (((-1 : ℝ) ^ m.natAbs * normFactor ℓ (m.natAbs : ℤ) : ℝ) : ℂ) *
          solidBasisComplex ℓ m.natAbs y := by
    have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    rw [cartesianHarmonicPoly_natCast, solidBasisComplex]
    have h0 : (‖y‖⁻¹ • y) 0 = ‖y‖⁻¹ * y 0 := rfl
    have h1 : (‖y‖⁻¹ • y) 1 = ‖y‖⁻¹ * y 1 := rfl
    have h2 : (‖y‖⁻¹ • y) 2 = y 2 * ‖y‖⁻¹ := by change ‖y‖⁻¹ * y 2 = y 2 * ‖y‖⁻¹; ring
    have hpowC : ((((‖y‖⁻¹ • y) 0 : ℝ) : ℂ) + Complex.I * (((‖y‖⁻¹ • y) 1 : ℝ) : ℂ)) ^ m.natAbs =
        ((‖y‖⁻¹ ^ m.natAbs : ℝ) : ℂ) * ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) ^ m.natAbs := by
      rw [h0, h1, show ((‖y‖⁻¹ * y 0 : ℝ) : ℂ) + Complex.I * ((‖y‖⁻¹ * y 1 : ℝ) : ℂ) =
          (‖y‖⁻¹ : ℂ) * ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) by push_cast; ring, mul_pow]
      push_cast; rfl
    have hpowR : ‖y‖ ^ ℓ * ‖y‖⁻¹ ^ m.natAbs = ‖y‖ ^ ((ℓ - m.natAbs : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, inv_pow, ← pow_sub₀ ‖y‖ hyn hk]
    rw [h2, hpowC]
    set cC : ℂ := (((-1 : ℝ) ^ m.natAbs * normFactor ℓ (m.natAbs : ℤ) : ℝ) : ℂ)
    set pvC : ℂ := ((((Polynomial.derivative^[m.natAbs])
      (Polynomial.legendre ℓ)).eval (y 2 * ‖y‖⁻¹) : ℝ) : ℂ)
    set zC : ℂ := ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) ^ m.natAbs
    rw [show (((-1 : ℝ) ^ m.natAbs * normFactor ℓ (m.natAbs : ℤ) *
        ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre ℓ)).eval (y 2 * ‖y‖⁻¹) : ℝ) : ℂ) =
        cC * pvC by simp only [cC, pvC, Complex.ofReal_mul]]
    calc ((‖y‖ ^ ℓ : ℝ) : ℂ) * ((cC * pvC) * (((‖y‖⁻¹ ^ m.natAbs : ℝ) : ℂ) * zC))
        = cC * (((‖y‖ ^ ℓ * ‖y‖⁻¹ ^ m.natAbs : ℝ) : ℂ) * pvC * zC) := by
            push_cast; ring
      _ = cC * ((‖y‖ ^ ((ℓ - m.natAbs : ℕ) : ℝ) : ℝ) : ℂ) * pvC * zC := by
            rw [hpowR]; ring
      _ = cC * solidBasisComplex ℓ m.natAbs y := by
            simp only [solidBasisComplex, pvC, zC, Complex.ofReal_mul]; ring
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · refine ⟨Real.sqrt 2 * (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m.natAbs * normFactor ℓ (m.natAbs : ℤ)),
      true, ?_⟩
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    rw [solidTesseralHarmonic3D_of_ne_zero ℓ m hy, tesseralHarmonic3D_of_neg ℓ hm_neg]
    have hm_eq : -m = (m.natAbs : ℤ) := by omega
    rw [hm_eq]
    have him := congrArg Complex.im (hsub y hy)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
    simp only [↓reduceIte]
    linear_combination (Real.sqrt 2 * (-1 : ℝ) ^ m) * him
  · refine ⟨(-1 : ℝ) ^ (0 : ℤ).natAbs * normFactor ℓ ((0 : ℤ).natAbs : ℤ), false, ?_⟩
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    rw [solidTesseralHarmonic3D_of_ne_zero ℓ 0 hy, tesseralHarmonic3D_apply]
    simp only [lt_self_iff_false, ↓reduceIte, Int.natAbs_zero, Nat.cast_zero]
    have hre := congrArg Complex.re (hsub y hy)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    exact hre
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = ((k + 1 : ℕ) : ℤ) := ⟨m.natAbs - 1, by omega⟩
    refine ⟨Real.sqrt 2 * (-1 : ℝ) ^ (k + 1) *
        ((-1 : ℝ) ^ (k + 1) * normFactor ℓ ((k + 1 : ℕ) : ℤ)), false, ?_⟩
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    rw [solidTesseralHarmonic3D_of_ne_zero ℓ _ hy, tesseralHarmonic3D_of_pos ℓ hm_pos]
    have hre := congrArg Complex.re (hsub y hy)
    simp only [Int.natAbs_natCast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Bool.false_eq_true, ↓reduceIte, zpow_natCast] at hre ⊢
    linear_combination (Real.sqrt 2 * (-1 : ℝ) ^ (k + 1)) * hre

private lemma contDiffAt_solidBasisComplex (ℓ k : ℕ) {x : E3} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (solidBasisComplex ℓ k) x := by
  have hnorm : ContDiffAt ℝ ∞ (fun y : E3 ↦ ‖y‖) x := contDiffAt_norm ℝ hx
  have hrpow : ContDiffAt ℝ ∞ (fun y : E3 ↦ ‖y‖ ^ ((ℓ - k : ℕ) : ℝ)) x :=
    hnorm.rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
  have hinv : ContDiffAt ℝ ∞ (fun y : E3 ↦ ‖y‖⁻¹) x := hnorm.inv (norm_ne_zero_iff.mpr hx)
  have hy2 : ContDiffAt ℝ ∞ (fun y : E3 ↦ y 2) x := (contDiff_coord 2 ∞).contDiffAt
  have hpoly : ContDiffAt ℝ ∞ (fun y : E3 ↦
      ((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).eval (y 2 * ‖y‖⁻¹)) x :=
    (contDiff_poly_eval _).contDiffAt.comp x (hy2.mul hinv)
  have hreal : ContDiffAt ℝ ∞ (fun y : E3 ↦
      ((‖y‖ ^ ((ℓ - k : ℕ) : ℝ) *
        ((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).eval (y 2 * ‖y‖⁻¹) : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (hrpow.mul hpoly)
  have hg : ContDiffAt ℝ ∞ (fun y : E3 ↦ (horizCLM y) ^ k) x :=
    ((horizCLM.contDiff (n := ∞)).pow k).contDiffAt
  have hmul : ContDiffAt ℝ ∞ (fun y : E3 ↦
      ((‖y‖ ^ ((ℓ - k : ℕ) : ℝ) *
        ((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).eval (y 2 * ‖y‖⁻¹) : ℝ) : ℂ) *
        (horizCLM y) ^ k) x := hreal.mul hg
  have heq : (fun y : E3 ↦
      ((‖y‖ ^ ((ℓ - k : ℕ) : ℝ) *
        ((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).eval (y 2 * ‖y‖⁻¹) : ℝ) : ℂ) *
        (horizCLM y) ^ k) = solidBasisComplex ℓ k := by
    ext y; simp [solidBasisComplex, horizCLM_apply]
  rwa [heq] at hmul

/-- Pointwise harmonicity of `SphericalHarmonic.solidTesseralHarmonic3D` at every `x ≠ 0`
in $\mathbb{R}^3$. -/
theorem harmonicAt_solidTesseralHarmonic3D (ℓ : ℕ) (m : ℤ) {x : E3} (hx : x ≠ 0) :
    HarmonicAt (solidTesseralHarmonic3D ℓ m) x := by
  by_cases hm : |m| ≤ (ℓ : ℤ)
  · obtain ⟨c, isIm, hev⟩ := solidTesseralHarmonic3D_eventuallyEq_solidBasisComplex ℓ m hm hx
    rw [harmonicAt_congr_nhds hev]
    have hsb_harm : HarmonicAt (solidBasisComplex ℓ m.natAbs) x := by
      refine ⟨(contDiffAt_solidBasisComplex ℓ m.natAbs hx).of_le (by simp), ?_⟩
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      exact laplacian_solidBasisComplex_eq_zero (by have := abs_le.mp hm; omega) hy
    have hclm : HarmonicAt (fun y : E3 ↦
        if isIm then (solidBasisComplex ℓ m.natAbs y).im
        else (solidBasisComplex ℓ m.natAbs y).re) x := by
      cases isIm
      · exact hsb_harm.comp_CLM Complex.reCLM
      · exact hsb_harm.comp_CLM Complex.imCLM
    simpa [Pi.smul_def, smul_eq_mul] using hclm.const_smul (c := c)
  · rw [not_le] at hm
    have hzero : solidTesseralHarmonic3D ℓ m = fun _ ↦ 0 := by
      ext y
      rcases lt_or_gt_of_ne (show m ≠ 0 by have := lt_abs.mp hm; omega) with hlt | hgt
      · exact solidTesseralHarmonic3D_eq_zero_of_lt (by rw [abs_of_neg hlt] at hm; omega) y
      · exact solidTesseralHarmonic3D_eq_zero_of_gt (by rw [abs_of_pos hgt] at hm; omega) y
    rw [hzero]
    exact harmonicAt_const 0

/-- Neighborhood harmonicity of `SphericalHarmonic.solidTesseralHarmonic3D` on `{0}ᶜ`. -/
theorem harmonicOnNhd_solidTesseralHarmonic3D (ℓ : ℕ) (m : ℤ) :
    HarmonicOnNhd (solidTesseralHarmonic3D ℓ m) {0}ᶜ := fun _ hx ↦
  harmonicAt_solidTesseralHarmonic3D ℓ m hx

/-- Vanishing of the Euclidean Laplacian $\Delta (\text{solidTesseralHarmonic3D}\,\ell\,m)(x) = 0$
for every `x ≠ 0` in $\mathbb{R}^3$. -/
theorem laplacian_solidTesseralHarmonic3D_eq_zero (ℓ : ℕ) (m : ℤ) {x : E3} (hx : x ≠ 0) :
    Δ (solidTesseralHarmonic3D ℓ m) x = 0 :=
  (harmonicAt_solidTesseralHarmonic3D ℓ m hx).2.eq_of_nhds

-- ## Positive and negative witnesses

/-- Closed-form dipole evaluation: `tesseralHarmonic3D 1 0 x = √(3 / (4π)) * x 2`. -/
theorem tesseralHarmonic3D_one_zero (x : E3) :
    tesseralHarmonic3D 1 0 x = Real.sqrt (3 / (4 * π)) * x 2 := by
  rw [tesseralHarmonic3D_zero_right, Nat.cast_one, Polynomial.legendre_one, Polynomial.eval_X]
  norm_num

/-- Closed-form solid dipole evaluation: `solidTesseralHarmonic3D 1 0 x = √(3 / (4π)) * x 2`
everywhere on $\mathbb{R}^3$. -/
theorem solidTesseralHarmonic3D_one_zero (x : E3) :
    solidTesseralHarmonic3D 1 0 x = Real.sqrt (3 / (4 * π)) * x 2 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [solidTesseralHarmonic3D_of_ne_zero 1 0 hx, pow_one, tesseralHarmonic3D_one_zero]
    change ‖x‖ * (Real.sqrt (3 / (4 * π)) * (‖x‖⁻¹ * x 2)) = Real.sqrt (3 / (4 * π)) * x 2
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    field_simp [hxn]

/-- Positive $L^2(\mathbb{S}^2)$ unit-norm witness for `tesseralHarmonic3D 1 0`. -/
theorem integral_sq_tesseralHarmonic3D_one_zero_toSphere :
    ∫ x : S2, tesseralHarmonic3D 1 0 (x : E3) ^ 2 ∂(volume : Measure E3).toSphere = 1 := by
  simp_rw [sq]
  simpa using integral_tesseralHarmonic3D_mul_toSphere (ℓ₁ := 1) (ℓ₂ := 1) (m₁ := 0) (m₂ := 0)
    (by norm_num) (by norm_num)

/-- Mode-orthogonality witness between distinct modes `(1, 0)` and `(1, 1)` on $\mathbb{S}^2$. -/
theorem integral_tesseralHarmonic3D_one_zero_mul_one_one_toSphere :
    ∫ x : S2, tesseralHarmonic3D 1 0 (x : E3) * tesseralHarmonic3D 1 1 (x : E3)
      ∂(volume : Measure E3).toSphere = 0 := by
  simpa using integral_tesseralHarmonic3D_mul_toSphere (ℓ₁ := 1) (ℓ₂ := 1) (m₁ := 0) (m₂ := 1)
    (by norm_num) (by norm_num)

/-- Negative witness: doubling `tesseralHarmonic3D 1 0` destroys $L^2(\mathbb{S}^2)$ unit
normalization (`∫ (2 Y_{1,0})² = 4 ≠ 1`). -/
theorem integral_sq_two_mul_tesseralHarmonic3D_one_zero_toSphere_ne_one :
    ∫ x : S2, (2 * tesseralHarmonic3D 1 0 (x : E3)) ^ 2 ∂(volume : Measure E3).toSphere ≠ 1 := by
  have hfun : (fun x : S2 ↦ (2 * tesseralHarmonic3D 1 0 (x : E3)) ^ 2) =
      fun x : S2 ↦ (4 : ℝ) * tesseralHarmonic3D 1 0 (x : E3) ^ 2 := by ext x; ring
  rw [hfun, integral_const_mul, integral_sq_tesseralHarmonic3D_one_zero_toSphere]
  norm_num

/-- Negative witness: out-of-range modes (`|m| > ℓ`, here `(0, 1)`) vanish and fail unit
normalization on $\mathbb{S}^2$. -/
theorem integral_sq_tesseralHarmonic3D_zero_one_toSphere_ne_one :
    ∫ x : S2, tesseralHarmonic3D 0 1 (x : E3) ^ 2 ∂(volume : Measure E3).toSphere ≠ 1 := by simp

/-- Negative witness: `tesseralHarmonic3D 2 0` itself (unlike `solidTesseralHarmonic3D 2 0`) is
not harmonic on $\mathbb{R}^3$, having strictly positive constant Laplacian. -/
theorem not_harmonicAt_tesseralHarmonic3D_two_zero (x : E3) :
    ¬ HarmonicAt (tesseralHarmonic3D 2 0) x := by
  have heq : tesseralHarmonic3D 2 0 =
      fun y : E3 ↦ Real.sqrt (5 / (4 * π)) * ((3 * y 2 ^ 2 - 1) / 2) := by
    ext y
    rw [tesseralHarmonic3D_zero_right, Nat.cast_ofNat, Polynomial.legendre_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, show (2 : ℝ) * 2 + 1 = 5 by norm_num]
    ring
  have hΔ : Δ (tesseralHarmonic3D 2 0) x = 3 * Real.sqrt (5 / (4 * π)) := by
    rw [heq]
    let e₂ : E3 := EuclideanSpace.single 2 (1 : ℝ)
    let p : E3 → ℝ := fun y ↦ y 2
    have hp_cd : ContDiffAt ℝ 2 p x := (contDiff_coord 2 2).contDiffAt
    have hΔp : Δ p x = 0 := by
      rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ E3)) x]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hc : fderiv ℝ p = fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) 2 :=
        funext fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) 2).fderiv
      rw [iteratedFDeriv_two_apply, hc]
      simp
    have hgradp : ∇ p x = e₂ := (hasGradientAt_coord 2 x).gradient
    have hΔp2 : Δ (fun y : E3 ↦ p y ^ 2) x = 2 := by
      have h := hp_cd.laplacian_fun_mul hp_cd
      simp_rw [← sq] at h
      rw [h, hΔp, hgradp, real_inner_self_eq_norm_sq,
        show ‖e₂‖ = 1 by simp [e₂, PiLp.norm_single]]
      ring
    have hlin : (fun y : E3 ↦ Real.sqrt (5 / (4 * π)) * ((3 * y 2 ^ 2 - 1) / 2)) =
        (fun y : E3 ↦ (3 / 2 * Real.sqrt (5 / (4 * π))) • p y ^ 2) -
          (fun _ : E3 ↦ Real.sqrt (5 / (4 * π)) / 2) := by
      ext y; simp only [Pi.sub_apply, smul_eq_mul, p]; ring
    have hcd1 : ContDiffAt ℝ 2 (fun y : E3 ↦ p y ^ 2) x := hp_cd.pow 2
    have hcd2 : ContDiffAt ℝ 2 (fun _ : E3 ↦ Real.sqrt (5 / (4 * π)) / 2) x := contDiffAt_const
    have hsub := (hcd1.const_smul (3 / 2 * Real.sqrt (5 / (4 * π)))).laplacian_sub hcd2
    rw [hlin, hsub, laplacian_const, Pi.zero_apply, sub_zero,
      show (fun y : E3 ↦ (3 / 2 * Real.sqrt (5 / (4 * π))) • p y ^ 2) =
        (3 / 2 * Real.sqrt (5 / (4 * π))) • fun y : E3 ↦ p y ^ 2 from rfl,
      laplacian_smul (3 / 2 * Real.sqrt (5 / (4 * π))) hcd1, hΔp2, smul_eq_mul]
    ring
  intro hharm
  have h0 : Δ (tesseralHarmonic3D 2 0) x = 0 := hharm.2.eq_of_nhds
  rw [hΔ] at h0
  have hpos : 0 < 3 * Real.sqrt (5 / (4 * π)) := by have := Real.pi_pos; positivity
  exact hpos.ne' h0

end SphericalHarmonic

end

