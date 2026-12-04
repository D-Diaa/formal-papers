/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Legendre Elliptic Curves, Weierstrass Uniformization, and Cohomological Reduction

Develops the Legendre elliptic curve family $E_\lambda : y^2 = x(x - 1)(x - \lambda)$ over
$\mathbb{C}$, its bridge to `TauCeti.freyCurve`, the hyperelliptic involution and branch-point
fixed locus, square-torus symmetries at $\lambda = -1$, secant factorization, normalized
Weierstrass $\wp$-uniformization with pole and branch-point zero orders, algebraic cohomological
reduction of second-kind differentials, and the implicit cubic defining function.

## Main declarations

- `PaperLib.EllipticIntegral.IsNonDegenerateLegendreParam`,
  `PaperLib.EllipticIntegral.legendreCubic`, `PaperLib.EllipticIntegral.IsAffineLegendrePoint`,
  `PaperLib.EllipticIntegral.IsProjectiveLegendrePoint`:
  affine and one-point projective Legendre curve models with `TauCeti.freyCurve` bridges.
- `PaperLib.EllipticIntegral.legendreInvolution`,
  `PaperLib.EllipticIntegral.legendreInvolutionEquiv`,
  `PaperLib.EllipticIntegral.legendreInvolution_fixed_iff`,
  `PaperLib.EllipticIntegral.legendre_y_sq_sub_y0_sq`,
  `PaperLib.EllipticIntegral.legendre_secant_ratio`: hyperelliptic involution and secant
  identities.
- `PaperLib.EllipticIntegral.legendreModulus`, `PaperLib.EllipticIntegral.legendreCoordX`,
  `PaperLib.EllipticIntegral.legendreCoordY`,
  `PaperLib.EllipticIntegral.isAffineLegendrePoint_weierstrassP`,
  `PaperLib.EllipticIntegral.meromorphicOrderAt_legendreCoordX_lattice`,
  `PaperLib.EllipticIntegral.meromorphicOrderAt_legendreCoordX_halfPeriod`: Weierstrass
  `PeriodPair` uniformization and meromorphic divisor orders.
- `PaperLib.EllipticIntegral.hasDerivAt_legendreCubic`,
  `PaperLib.EllipticIntegral.cohomological_reduction_x_sq`,
  `PaperLib.EllipticIntegral.cohomological_reduction_sub_one_mul_sub_lam`,
  `PaperLib.EllipticIntegral.legendreImplicitFn`,
  `PaperLib.EllipticIntegral.hasDerivAt_legendreImplicitFn_x₀`:
  polynomial cohomological reductions and partial derivatives of the implicit cubic.
-/

public section

open Filter Set
open scoped OnePoint Topology

namespace PaperLib.EllipticIntegral

noncomputable section

/-! ### 1. Legendre elliptic curve, hyperelliptic involution, and secant identities -/

/-- A complex Legendre parameter `lam` is nondegenerate when `lam ≠ 0` and `lam ≠ 1`. -/
def IsNonDegenerateLegendreParam (lam : ℂ) : Prop := lam ≠ 0 ∧ lam ≠ 1

@[grind =] lemma isNonDegenerateLegendreParam_iff (lam : ℂ) :
    IsNonDegenerateLegendreParam lam ↔ lam ≠ 0 ∧ lam ≠ 1 := Iff.rfl

/-- Bridge to Tau Ceti's Frey--Legendre Weierstrass curve `TauCeti.freyCurve 1 (-lam)`. -/
theorem isNonDegenerateLegendreParam_iff_isElliptic_freyCurve (lam : ℂ) :
    IsNonDegenerateLegendreParam lam ↔ (TauCeti.freyCurve 1 (-lam)).IsElliptic := by
  rw [TauCeti.isElliptic_freyCurve_one_neg_iff, isUnit_iff_ne_zero,
    isNonDegenerateLegendreParam_iff]
  simp [sub_eq_zero]

lemma isNonDegenerateLegendreParam_neg_one : IsNonDegenerateLegendreParam (-1) := by
  rw [isNonDegenerateLegendreParam_iff]; norm_num

lemma not_isNonDegenerateLegendreParam_zero : ¬ IsNonDegenerateLegendreParam 0 := by
  simp [isNonDegenerateLegendreParam_iff]

lemma not_isNonDegenerateLegendreParam_one : ¬ IsNonDegenerateLegendreParam 1 := by
  simp [isNonDegenerateLegendreParam_iff]

lemma isNonDegenerateLegendreParam_of_neg {lam : ℝ} (hlam : lam < 0) :
    IsNonDegenerateLegendreParam (lam : ℂ) :=
  ⟨Complex.ofReal_ne_zero.mpr hlam.ne, fun h ↦ by
    have : lam = 1 := Complex.ofReal_injective (by simpa using h)
    linarith⟩

/-- The Legendre cubic polynomial `x * (x - 1) * (x - lam)`. -/
def legendreCubic (lam x : ℂ) : ℂ := x * (x - 1) * (x - lam)

lemma legendreCubic_def (lam x : ℂ) : legendreCubic lam x = x * (x - 1) * (x - lam) := by rfl

@[simp] lemma legendreCubic_zero (lam : ℂ) : legendreCubic lam 0 = 0 := by simp [legendreCubic]

@[simp] lemma legendreCubic_one (lam : ℂ) : legendreCubic lam 1 = 0 := by simp [legendreCubic]

@[simp] lemma legendreCubic_self (lam : ℂ) : legendreCubic lam lam = 0 := by simp [legendreCubic]

lemma legendreCubic_eq_zero_iff (lam x : ℂ) :
    legendreCubic lam x = 0 ↔ x = 0 ∨ x = 1 ∨ x = lam := by
  simp [legendreCubic, sub_eq_zero, or_assoc]

/-- Predicate asserting that `(x, y) ∈ ℂ²` lies on the affine curve `y² = x(x - 1)(x - lam)`. -/
def IsAffineLegendrePoint (lam x y : ℂ) : Prop := y ^ 2 = legendreCubic lam x

@[grind =] lemma isAffineLegendrePoint_iff (lam x y : ℂ) :
    IsAffineLegendrePoint lam x y ↔ y ^ 2 = x * (x - 1) * (x - lam) := Iff.rfl

/-- Bridge to the affine Weierstrass equation of `TauCeti.freyCurve 1 (-lam)`. -/
theorem isAffineLegendrePoint_iff_freyCurve_equation (lam x y : ℂ) :
    IsAffineLegendrePoint lam x y ↔ (TauCeti.freyCurve 1 (-lam)).toAffine.Equation x y := by
  rw [WeierstrassCurve.Affine.equation_iff, isAffineLegendrePoint_iff]
  simp only [TauCeti.freyCurve_a₁, TauCeti.freyCurve_a₂, TauCeti.freyCurve_a₃,
    TauCeti.freyCurve_a₄, TauCeti.freyCurve_a₆]
  constructor <;> intro h <;> linear_combination h

lemma isAffineLegendrePoint_zero_zero (lam : ℂ) : IsAffineLegendrePoint lam 0 0 := by
  simp [isAffineLegendrePoint_iff]

lemma isAffineLegendrePoint_one_zero (lam : ℂ) : IsAffineLegendrePoint lam 1 0 := by
  simp [isAffineLegendrePoint_iff]

lemma isAffineLegendrePoint_lam_zero (lam : ℂ) : IsAffineLegendrePoint lam lam 0 := by
  simp [isAffineLegendrePoint_iff]

lemma not_isAffineLegendrePoint_zero_one (lam : ℂ) : ¬ IsAffineLegendrePoint lam 0 1 := by
  simp [isAffineLegendrePoint_iff]

lemma IsAffineLegendrePoint.neg_y {lam x y : ℂ} (h : IsAffineLegendrePoint lam x y) :
    IsAffineLegendrePoint lam x (-y) := by simpa [isAffineLegendrePoint_iff] using h

lemma isAffineLegendrePoint_neg_y_iff (lam x y : ℂ) :
    IsAffineLegendrePoint lam x (-y) ↔ IsAffineLegendrePoint lam x y := by
  simp [isAffineLegendrePoint_iff]

/-- Conjugation symmetry `(x, y) ↦ (x̄, ȳ)` on `E_lam` for any real parameter `lam : ℝ`. -/
lemma IsAffineLegendrePoint.conj_of_real {lam : ℝ} {x y : ℂ}
    (h : IsAffineLegendrePoint (lam : ℂ) x y) :
    IsAffineLegendrePoint (lam : ℂ) (starRingEnd ℂ x) (starRingEnd ℂ y) := by
  rw [isAffineLegendrePoint_iff] at h ⊢
  have hc := congrArg (starRingEnd ℂ) h
  simp only [map_pow, map_mul, map_sub, map_one, Complex.conj_ofReal] at hc
  exact hc

/-- Conjugation symmetry `(x, y) ↦ (x̄, ȳ)` of the square-torus Legendre curve `lam = -1`. -/
lemma IsAffineLegendrePoint.conj_of_neg_one {x y : ℂ} (h : IsAffineLegendrePoint (-1) x y) :
    IsAffineLegendrePoint (-1) (starRingEnd ℂ x) (starRingEnd ℂ y) := by
  have h' : IsAffineLegendrePoint ((-1 : ℝ) : ℂ) x y := by
    rwa [Complex.ofReal_neg, Complex.ofReal_one]
  have hc := h'.conj_of_real
  rwa [Complex.ofReal_neg, Complex.ofReal_one] at hc

/-- Diagonal antiholomorphic reflection `(x, y) ↦ (-x̄, i ȳ)` on `E_{-1}`. -/
lemma IsAffineLegendrePoint.diag_refl_of_neg_one {x y : ℂ} (h : IsAffineLegendrePoint (-1) x y) :
    IsAffineLegendrePoint (-1) (-starRingEnd ℂ x) (Complex.I * starRingEnd ℂ y) := by
  have hc := h.conj_of_neg_one
  rw [isAffineLegendrePoint_iff] at hc ⊢
  rw [mul_pow, Complex.I_sq]
  linear_combination -hc

/-- Order-four holomorphic automorphism `(x, y) ↦ (-x, i y)` on `E_{-1}`. -/
lemma IsAffineLegendrePoint.rot_of_neg_one {x y : ℂ} (h : IsAffineLegendrePoint (-1) x y) :
    IsAffineLegendrePoint (-1) (-x) (Complex.I * y) := by
  rw [isAffineLegendrePoint_iff] at h ⊢
  rw [mul_pow, Complex.I_sq]
  linear_combination -h

/-- One-point projective model of the Legendre elliptic curve `E_lam` in `OnePoint (ℂ × ℂ)`. -/
def IsProjectiveLegendrePoint (lam : ℂ) : OnePoint (ℂ × ℂ) → Prop
  | ∞ => True
  | OnePoint.some (x, y) => IsAffineLegendrePoint lam x y

@[simp] lemma isProjectiveLegendrePoint_infty (lam : ℂ) : IsProjectiveLegendrePoint lam ∞ := trivial

@[simp] lemma isProjectiveLegendrePoint_coe (lam x y : ℂ) :
    IsProjectiveLegendrePoint lam (((x, y) : ℂ × ℂ) : OnePoint (ℂ × ℂ)) ↔
      IsAffineLegendrePoint lam x y := Iff.rfl

lemma not_isProjectiveLegendrePoint_coe_zero_one (lam : ℂ) :
    ¬ IsProjectiveLegendrePoint lam (((0 : ℂ), (1 : ℂ)) : ℂ × ℂ) :=
  not_isAffineLegendrePoint_zero_one lam

/-- The hyperelliptic involution `(x, y) ↦ (x, -y)`, `∞ ↦ ∞` on `OnePoint (ℂ × ℂ)`. -/
def legendreInvolution : OnePoint (ℂ × ℂ) → OnePoint (ℂ × ℂ)
  | ∞ => ∞
  | OnePoint.some (x, y) => OnePoint.some (x, -y)

@[simp] lemma legendreInvolution_infty : legendreInvolution ∞ = ∞ := by rfl

@[simp] lemma legendreInvolution_coe (x y : ℂ) :
    legendreInvolution (((x, y) : ℂ × ℂ) : OnePoint (ℂ × ℂ)) =
      (((x, -y) : ℂ × ℂ) : OnePoint (ℂ × ℂ)) := by rfl

lemma legendreInvolution_involutive : Function.Involutive legendreInvolution := fun p ↦ by
  cases p with | infty => rfl | coe xy => rcases xy with ⟨x, y⟩; simp

@[simp] lemma legendreInvolution_comp_self (p : OnePoint (ℂ × ℂ)) :
    legendreInvolution (legendreInvolution p) = p := legendreInvolution_involutive p

/-- Bundled equivalence for the hyperelliptic involution on `OnePoint (ℂ × ℂ)`. -/
def legendreInvolutionEquiv : OnePoint (ℂ × ℂ) ≃ OnePoint (ℂ × ℂ) :=
  ⟨legendreInvolution, legendreInvolution, legendreInvolution_involutive,
    legendreInvolution_involutive⟩

@[simp] lemma legendreInvolutionEquiv_apply (p : OnePoint (ℂ × ℂ)) :
    legendreInvolutionEquiv p = legendreInvolution p := by rfl

@[simp] lemma legendreInvolutionEquiv_symm_apply (p : OnePoint (ℂ × ℂ)) :
    legendreInvolutionEquiv.symm p = legendreInvolution p := by rfl

lemma isProjectiveLegendrePoint_legendreInvolution_iff (lam : ℂ) (p : OnePoint (ℂ × ℂ)) :
    IsProjectiveLegendrePoint lam (legendreInvolution p) ↔ IsProjectiveLegendrePoint lam p := by
  cases p with
  | infty => simp
  | coe xy => rcases xy with ⟨x, y⟩; simp [isAffineLegendrePoint_neg_y_iff]

/-- On `E_lam`, the fixed points of the hyperelliptic involution are precisely the four
Weierstrass branch points `∞`, `(0, 0)`, `(1, 0)`, and `(lam, 0)`. -/
theorem legendreInvolution_fixed_iff {lam : ℂ} {p : OnePoint (ℂ × ℂ)}
    (hp : IsProjectiveLegendrePoint lam p) :
    legendreInvolution p = p ↔
      p = ∞ ∨ p = (((0 : ℂ), (0 : ℂ)) : ℂ × ℂ) ∨
        p = (((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) ∨ p = ((lam, (0 : ℂ)) : ℂ × ℂ) := by
  cases p with
  | infty => simp
  | coe xy =>
    rcases xy with ⟨x, y⟩
    simp only [isProjectiveLegendrePoint_coe, isAffineLegendrePoint_iff] at hp
    simp only [legendreInvolution_coe, OnePoint.coe_eq_coe, Prod.mk.injEq, true_and,
      OnePoint.coe_ne_infty, false_or]
    refine ⟨fun hy ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
    have hy0 : y = 0 := by simpa using (show (2 : ℂ) * y = 0 by linear_combination -hy)
    subst hy0
    rcases (legendreCubic_eq_zero_iff lam x).mp (by simpa [legendreCubic] using hp.symm) with
      rfl | rfl | rfl <;> simp

/-- Secant difference-of-squares factorization on `E_lam`. -/
theorem legendre_y_sq_sub_y0_sq {lam x y x₀ y₀ : ℂ}
    (h : IsAffineLegendrePoint lam x y) (h₀ : IsAffineLegendrePoint lam x₀ y₀) :
    y ^ 2 - y₀ ^ 2 = (x - x₀) * (x ^ 2 + x * x₀ + x₀ ^ 2 - (lam + 1) * (x + x₀) + lam) := by
  rw [isAffineLegendrePoint_iff] at h h₀
  linear_combination h - h₀

/-- Secant slope identity `(y - y₀) / (x - x₀)` on `E_lam` away from `(x₀, -y₀)`. -/
theorem legendre_secant_ratio {lam x y x₀ y₀ : ℂ}
    (h : IsAffineLegendrePoint lam x y) (h₀ : IsAffineLegendrePoint lam x₀ y₀)
    (hx : x ≠ x₀) (hy : y + y₀ ≠ 0) :
    (y - y₀) / (x - x₀) = (x ^ 2 + x * x₀ + x₀ ^ 2 - (lam + 1) * (x + x₀) + lam) / (y + y₀) := by
  rw [div_eq_div_iff (sub_ne_zero.mpr hx) hy]
  linear_combination legendre_y_sq_sub_y0_sq h h₀

lemma legendre_secant_ratio_self (lam x₀ y₀ : ℂ) :
    (x₀ ^ 2 + x₀ * x₀ + x₀ ^ 2 - (lam + 1) * (x₀ + x₀) + lam) / (y₀ + y₀) =
      (3 * x₀ ^ 2 - 2 * (lam + 1) * x₀ + lam) / (2 * y₀) := by
  congr 1 <;> ring

lemma legendre_secant_ratio_zero {lam x y : ℂ} (h : IsAffineLegendrePoint lam x y)
    (hx : x ≠ 0) (hy : y ≠ 0) : y / x = (x ^ 2 - (lam + 1) * x + lam) / y := by
  simpa using legendre_secant_ratio h (isAffineLegendrePoint_zero_zero lam) hx (by simpa using hy)

/-! ### 2. Weierstrass uniformization and meromorphic divisor orders -/

/-- Legendre modular parameter `(e₃ - e₁) / (e₂ - e₁)`. -/
def legendreModulus (e₁ e₂ e₃ : ℂ) : ℂ := (e₃ - e₁) / (e₂ - e₁)

/-- Normalized Legendre `x`-coordinate `(f - e₁) / (e₂ - e₁)`. -/
def legendreCoordX (e₁ e₂ f : ℂ) : ℂ := (f - e₁) / (e₂ - e₁)

/-- Normalized Legendre `y`-coordinate `df / c`. -/
def legendreCoordY (c df : ℂ) : ℂ := df / c

lemma legendreModulus_def (e₁ e₂ e₃ : ℂ) :
    legendreModulus e₁ e₂ e₃ = (e₃ - e₁) / (e₂ - e₁) := by rfl

lemma legendreCoordX_def (e₁ e₂ f : ℂ) : legendreCoordX e₁ e₂ f = (f - e₁) / (e₂ - e₁) := by rfl

lemma legendreCoordY_def (c df : ℂ) : legendreCoordY c df = df / c := by rfl

/-- Normalization of `df² = ρ(f - e₁)(f - e₂)(f - e₃)` to `y² = x(x - 1)(x - lam)`. -/
theorem isAffineLegendrePoint_legendreCoord {ρ e₁ e₂ e₃ c f df : ℂ}
    (he : e₂ ≠ e₁) (hc : c ≠ 0) (hc_sq : c ^ 2 = ρ * (e₂ - e₁) ^ 3)
    (heq : df ^ 2 = ρ * (f - e₁) * (f - e₂) * (f - e₃)) :
    IsAffineLegendrePoint (legendreModulus e₁ e₂ e₃)
      (legendreCoordX e₁ e₂ f) (legendreCoordY c df) := by
  have hdiff : e₂ - e₁ ≠ 0 := sub_ne_zero.mpr he
  have hρ : ρ ≠ 0 := fun h0 ↦ hc <| (pow_eq_zero_iff two_ne_zero).mp (by simpa [h0] using hc_sq)
  rw [isAffineLegendrePoint_iff, legendreModulus, legendreCoordX, legendreCoordY,
    show (f - e₁) / (e₂ - e₁) - 1 = (f - e₂) / (e₂ - e₁) by field_simp; ring,
    show (f - e₁) / (e₂ - e₁) - (e₃ - e₁) / (e₂ - e₁) =
      (f - e₃) / (e₂ - e₁) by field_simp; ring, div_pow, heq, hc_sq]
  field_simp [hdiff, hρ]

/-- Bridge to Mathlib's `PeriodPair`: normalized Weierstrass coordinates `(x(u), y(u))` lie on
the affine Legendre curve away from the period lattice. -/
theorem isAffineLegendrePoint_weierstrassP (L : PeriodPair) {e₁ e₂ e₃ c : ℂ}
    (hfac : ∀ z : ℂ, 4 * z ^ 3 - L.g₂ * z - L.g₃ = 4 * (z - e₁) * (z - e₂) * (z - e₃))
    (he : e₂ ≠ e₁) (hc : c ≠ 0) (hc_sq : c ^ 2 = 4 * (e₂ - e₁) ^ 3)
    {u : ℂ} (hu : u ∉ L.lattice) :
    IsAffineLegendrePoint (legendreModulus e₁ e₂ e₃)
      (legendreCoordX e₁ e₂ (L.weierstrassP u)) (legendreCoordY c (L.derivWeierstrassP u)) :=
  isAffineLegendrePoint_legendreCoord he hc hc_sq
    ((L.derivWeierstrassP_sq u hu).trans (hfac (L.weierstrassP u)))

/-- The normalized Weierstrass coordinate `x(u)` has a pole of order `2` at lattice points. -/
theorem meromorphicOrderAt_legendreCoordX_lattice (L : PeriodPair) {e₁ e₂ : ℂ}
    (he : e₂ ≠ e₁) {l₀ : ℂ} (hl₀ : l₀ ∈ L.lattice) :
    meromorphicOrderAt (fun u ↦ legendreCoordX e₁ e₂ (L.weierstrassP u)) l₀ = (-2 : ℤ) := by
  have hrew : (fun u ↦ legendreCoordX e₁ e₂ (L.weierstrassP u)) =
      (fun _ : ℂ ↦ (e₂ - e₁)⁻¹) * (L.weierstrassP + fun _ : ℂ ↦ (-e₁)) := by
    ext u; simp [legendreCoordX, div_eq_inv_mul, sub_eq_add_neg]
  rw [hrew, meromorphicOrderAt_mul (MeromorphicAt.const _ _)
    ((L.meromorphic_weierstrassP l₀).add (MeromorphicAt.const _ _))]
  have hinv : meromorphicOrderAt (fun _ : ℂ ↦ (e₂ - e₁)⁻¹) l₀ = (0 : ℤ) := by
    rw [meromorphicOrderAt_const]; simp [sub_ne_zero.mpr he]
  have hP := L.order_weierstrassP l₀ hl₀
  have hlt : meromorphicOrderAt L.weierstrassP l₀ < meromorphicOrderAt (fun _ ↦ (-e₁ : ℂ)) l₀ := by
    rw [hP, meromorphicOrderAt_const]; split_ifs
    exacts [WithTop.coe_lt_top _, WithTop.coe_lt_coe.mpr (by norm_num)]
  rw [hinv, meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ _) hlt, hP]; rfl

/-- At any non-lattice point `u₀` with `℘(u₀) = e₁`, the normalized coordinate `x(u)` has a zero
of order `2`. -/
theorem meromorphicOrderAt_legendreCoordX_halfPeriod (L : PeriodPair) {e₁ e₂ e₃ : ℂ}
    (hfac : ∀ z : ℂ, 4 * z ^ 3 - L.g₂ * z - L.g₃ = 4 * (z - e₁) * (z - e₂) * (z - e₃))
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) {u₀ : ℂ} (hu₀ : u₀ ∉ L.lattice)
    (he₁ : L.weierstrassP u₀ = e₁) :
    meromorphicOrderAt (fun u ↦ legendreCoordX e₁ e₂ (L.weierstrassP u)) u₀ = (2 : ℤ) := by
  have hdiff : e₂ - e₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have hP_an := L.analyticOnNhd_weierstrassP u₀ hu₀
  have hP'_an := L.analyticOnNhd_derivWeierstrassP u₀ hu₀
  have hP'_zero : L.derivWeierstrassP u₀ = 0 := by
    have hsq := (L.derivWeierstrassP_sq u₀ hu₀).trans (hfac (L.weierstrassP u₀))
    rw [he₁] at hsq; simpa using hsq
  have hP'_not_ev_zero : ¬ (∀ᶠ z in 𝓝 u₀, L.derivWeierstrassP z = 0) := by
    intro hzero
    obtain ⟨r, hr_pos, hsub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (L.isClosed_lattice.isOpen_compl.mem_nhds hu₀) hzero)
    have hconst : ∀ z ∈ Metric.ball u₀ r, L.weierstrassP z = e₁ := fun z hz ↦ by
      have hdo := L.differentiableOn_weierstrassP.mono fun w hw ↦ (hsub hw).1
      exact ((convex_ball u₀ r).is_const_of_fderivWithin_eq_zero hdo (fun w hw ↦ by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
        have hd := (hdo.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
        rw [hd.hasFDerivAt.fderiv, ← hd.deriv, L.deriv_weierstrassP, (hsub hw).2]; simp)
        (Metric.mem_ball_self hr_pos) hz).symm.trans he₁
    have hcnt : (L.lattice : Set ℂ).Countable :=
      Set.countable_coe_iff.mp (L.latticeEquivProd.toEquiv.countable_iff.mpr inferInstance)
    have hconn : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
      (hcnt.isPathConnected_compl_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; exact_mod_cast (by decide : 1 < 2)))
      |>.isConnected.isPreconnected
    have heq_all := L.analyticOnNhd_weierstrassP.eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const hconn hu₀ (Filter.mem_of_superset (Metric.ball_mem_nhds u₀ hr_pos) hconst)
    have hnn := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (L.meromorphic_weierstrassP 0)).mp
      ⟨e₁, tendsto_const_nhds.congr' <| by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with z hz hz'
        exact (heq_all fun hmem ↦ hz' ⟨hmem, hz⟩).symm⟩
    rw [L.order_weierstrassP 0 (zero_mem _)] at hnn
    exact absurd (WithTop.coe_le_coe.mp hnn) (by norm_num)
  have hderiv_eq : ∀ᶠ z in 𝓝[≠] u₀,
      deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
    filter_upwards [hP'_an.eventually_eq_zero_or_eventually_ne_zero.resolve_left hP'_not_ev_zero,
      mem_nhdsWithin_of_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hu₀)] with z hz_ne hz_not
    have hdP : HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
      rw [← L.deriv_weierstrassP]
      exact (L.analyticOnNhd_weierstrassP z hz_not).differentiableAt.hasDerivAt
    have hd_l : HasDerivAt (fun w ↦ L.derivWeierstrassP w ^ 2)
        (2 * L.derivWeierstrassP z * deriv L.derivWeierstrassP z) z := by
      convert (L.analyticOnNhd_derivWeierstrassP z hz_not).differentiableAt.hasDerivAt.pow 2 using 1
      ring
    have hd_r : HasDerivAt (fun w ↦ 4 * L.weierstrassP w ^ 3 - L.g₂ * L.weierstrassP w - L.g₃)
        ((12 * L.weierstrassP z ^ 2 - L.g₂) * L.derivWeierstrassP z) z := by
      convert (((hdP.pow 3).const_mul 4).sub (hdP.const_mul L.g₂)).sub_const L.g₃ using 1; ring
    have h_ev : (fun w ↦ L.derivWeierstrassP w ^ 2) =ᶠ[𝓝 z]
        (fun w ↦ 4 * L.weierstrassP w ^ 3 - L.g₂ * L.weierstrassP w - L.g₃) :=
      Filter.mem_of_superset (L.isClosed_lattice.isOpen_compl.mem_nhds hz_not)
        fun w hw ↦ L.derivWeierstrassP_sq w hw
    have h0 := (mul_eq_zero.mp (show L.derivWeierstrassP z *
      (2 * deriv L.derivWeierstrassP z - (12 * L.weierstrassP z ^ 2 - L.g₂)) = 0 by
        linear_combination (hd_l.congr_of_eventuallyEq h_ev.symm).unique hd_r)).resolve_left hz_ne
    linear_combination h0 / 2
  have hP''_ne : deriv L.derivWeierstrassP u₀ ≠ 0 := by
    have hc : ContinuousAt (fun z ↦ 6 * L.weierstrassP z ^ 2 - L.g₂ / 2) u₀ := by fun_prop
    have hP''_at : deriv L.derivWeierstrassP u₀ = 6 * e₁ ^ 2 - L.g₂ / 2 := tendsto_nhds_unique
      ((hP'_an.deriv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {u₀}ᶜ))).congr'
        hderiv_eq) (by simpa [he₁] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {u₀}ᶜ)))
    rw [hP''_at, show 6 * e₁ ^ 2 - L.g₂ / 2 = 2 * (e₁ - e₂) * (e₁ - e₃) by
      linear_combination (hfac (e₁ + 1) - hfac (e₁ - 1)) / 4]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h12)) (sub_ne_zero.mpr h13)
  let g : ℂ → ℂ := fun u ↦ legendreCoordX e₁ e₂ (L.weierstrassP u)
  have hg_an : AnalyticAt ℂ g u₀ := (hP_an.sub analyticAt_const).div analyticAt_const hdiff
  have hdg : deriv g =ᶠ[𝓝 u₀] fun u ↦ L.derivWeierstrassP u / (e₂ - e₁) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hu₀] with u hu
    have hd := (L.analyticOnNhd_weierstrassP u hu).differentiableAt.hasDerivAt
    rw [L.deriv_weierstrassP] at hd
    exact ((hd.sub_const e₁).div_const (e₂ - e₁)).deriv
  have hord : analyticOrderAt g u₀ = (2 : ℕ) := by
    rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hg_an]
    refine ⟨fun k hk ↦ ?_, by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hdg.deriv_eq,
        (hP'_an.differentiableAt.hasDerivAt.div_const (e₂ - e₁)).deriv]
      exact div_ne_zero hP''_ne hdiff⟩
    interval_cases k
    · simp [g, legendreCoordX, he₁]
    · rw [iteratedDeriv_one, hdg.eq_of_nhds, hP'_zero, zero_div]
  rw [hg_an.meromorphicOrderAt_eq, hord]; rfl

/-! ### 3. Polynomial cohomological reduction and the implicit cubic defining function -/

/-- Derivative of the Legendre cubic `P_lam(x) = x(x - 1)(x - lam)`. -/
lemma hasDerivAt_legendreCubic (lam x : ℂ) :
    HasDerivAt (legendreCubic lam) (3 * x ^ 2 - 2 * (lam + 1) * x + lam) x := by
  have h : legendreCubic lam = fun z ↦ z ^ 3 - (lam + 1) * z ^ 2 + lam * z := by
    ext z; simp [legendreCubic]; ring
  rw [h]
  convert (((hasDerivAt_pow 3 x).sub ((hasDerivAt_pow 2 x).const_mul (lam + 1))).add
    ((hasDerivAt_id' x).const_mul lam)) using 1
  ring

lemma deriv_legendreCubic (lam x : ℂ) :
    deriv (legendreCubic lam) x = 3 * x ^ 2 - 2 * (lam + 1) * x + lam :=
  (hasDerivAt_legendreCubic lam x).deriv

/-- Exact polynomial decomposition of `x²` modulo `P'_lam(x)` for second-kind differentials. -/
theorem cohomological_reduction_x_sq (lam x : ℂ) :
    x ^ 2 = (1 / 3 : ℂ) * deriv (legendreCubic lam) x + (2 * (lam + 1) / 3) * x - lam / 3 := by
  rw [deriv_legendreCubic]; ring

/-- Exact polynomial decomposition of `(x - 1)(x - lam)` modulo `P'_lam(x)`. -/
theorem cohomological_reduction_sub_one_mul_sub_lam (lam x : ℂ) :
    (x - 1) * (x - lam) = (1 / 3 : ℂ) * deriv (legendreCubic lam) x - ((lam + 1) / 3) * x +
      (2 * lam / 3) := by
  rw [deriv_legendreCubic]; ring

/-- Alias for `cohomological_reduction_sub_one_mul_sub_lam`. -/
theorem cohomological_reduction_alpha_zero_one_one (lam x : ℂ) :
    (x - 1) * (x - lam) = (1 / 3 : ℂ) * deriv (legendreCubic lam) x - ((lam + 1) / 3) * x +
      (2 * lam / 3) :=
  cohomological_reduction_sub_one_mul_sub_lam lam x

/-- Implicit curve defining function `f(x₀, y₀, lam) = y₀² - x₀(x₀ - 1)(x₀ - lam)`. -/
def legendreImplicitFn (x₀ y₀ lam : ℂ) : ℂ := y₀ ^ 2 - legendreCubic lam x₀

lemma legendreImplicitFn_def (x₀ y₀ lam : ℂ) :
    legendreImplicitFn x₀ y₀ lam = y₀ ^ 2 - legendreCubic lam x₀ := by rfl

lemma legendreImplicitFn_eq_zero_iff (x₀ y₀ lam : ℂ) :
    legendreImplicitFn x₀ y₀ lam = 0 ↔ IsAffineLegendrePoint lam x₀ y₀ := by
  rw [legendreImplicitFn, sub_eq_zero, isAffineLegendrePoint_iff, legendreCubic_def]

@[simp] lemma legendreImplicitFn_zero_zero (lam : ℂ) : legendreImplicitFn 0 0 lam = 0 := by
  simp [legendreImplicitFn]

lemma legendreImplicitFn_zero_zero_neg_one : legendreImplicitFn 0 0 (-1) = 0 :=
  legendreImplicitFn_zero_zero (-1)

/-- Partial complex derivative of `legendreImplicitFn` with respect to `x₀`. -/
theorem hasDerivAt_legendreImplicitFn_x₀ (x₀ y₀ lam : ℂ) :
    HasDerivAt (fun x ↦ legendreImplicitFn x y₀ lam)
      (-(3 * x₀ ^ 2 - 2 * (lam + 1) * x₀ + lam)) x₀ := by
  dsimp only [legendreImplicitFn]
  convert (hasDerivAt_const x₀ (y₀ ^ 2)).sub (hasDerivAt_legendreCubic lam x₀) using 1
  ring

/-- Partial complex derivative of `legendreImplicitFn` with respect to `y₀`. -/
theorem hasDerivAt_legendreImplicitFn_y₀ (x₀ y₀ lam : ℂ) :
    HasDerivAt (fun y ↦ legendreImplicitFn x₀ y lam) (2 * y₀) y₀ := by
  dsimp only [legendreImplicitFn]
  convert (hasDerivAt_pow 2 y₀).sub_const (legendreCubic lam x₀) using 1
  norm_num

/-- Partial complex derivative of `legendreImplicitFn` with respect to `lam`. -/
theorem hasDerivAt_legendreImplicitFn_lam (x₀ y₀ lam : ℂ) :
    HasDerivAt (fun l ↦ legendreImplicitFn x₀ y₀ l) (x₀ * (x₀ - 1)) lam := by
  have heq : (fun l ↦ legendreImplicitFn x₀ y₀ l) =
      fun l ↦ y₀ ^ 2 - (x₀ * (x₀ - 1)) * (x₀ - l) := by
    ext l; rw [legendreImplicitFn, legendreCubic_def]
  rw [heq]
  have h1 : HasDerivAt (fun l : ℂ ↦ (x₀ * (x₀ - 1)) * (x₀ - l)) (-(x₀ * (x₀ - 1))) lam := by
    convert ((hasDerivAt_const lam x₀).sub (hasDerivAt_id' lam)).const_mul (x₀ * (x₀ - 1)) using 1
    ring
  convert (hasDerivAt_const lam (y₀ ^ 2)).sub h1 using 1
  ring

theorem hasDerivAt_legendreImplicitFn_x₀_at_base :
    HasDerivAt (fun x ↦ legendreImplicitFn x 0 (-1)) 1 0 := by
  simpa using hasDerivAt_legendreImplicitFn_x₀ 0 0 (-1)

theorem hasDerivAt_legendreImplicitFn_y₀_at_base :
    HasDerivAt (fun y ↦ legendreImplicitFn 0 y (-1)) 0 0 := by
  simpa using hasDerivAt_legendreImplicitFn_y₀ 0 0 (-1)

theorem hasDerivAt_legendreImplicitFn_lam_at_base :
    HasDerivAt (fun l ↦ legendreImplicitFn 0 0 l) 0 (-1) := by
  simpa using hasDerivAt_legendreImplicitFn_lam 0 0 (-1)

end

end PaperLib.EllipticIntegral
