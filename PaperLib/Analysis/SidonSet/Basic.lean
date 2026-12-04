module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.Analysis.Fourier.Monomial

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Harmonic-Analytic Sidon Sets, $\Lambda(p)$ Spaces, and Structural Symmetries

This module develops the foundational standard Lean axioms harmonic-analytic framework for Sidon
sets and
$\Lambda(p)$ sets on the integer frequency lattice `d → ℤ` dual to the $d$-dimensional unit torus
`UnitAddTorus d = (ℝ / ℤ)^d` equipped with its normalized Haar probability measure
`UnitAddTorus.haarMeasure d`.

## Main declarations

* `UnitAddTorus.haarMeasure`, `UnitAddTorus.trigPolyMap`, `UnitAddTorus.torusLpNorm`:
  normalized Haar probability measure, trigonometric polynomials $\sum_{\xi \in F} c_\xi e_\xi$,
  Fourier orthogonality, Parseval identity `UnitAddTorus.integral_norm_sq_trigPolyMap`, and
  $L^p(\mathbb{T}^d)$ norms with monotonicity in `p` and Minkowski's triangle inequality.
* `UnitAddTorus.IsSidonSetWith`, `UnitAddTorus.IsSidonSet`, `UnitAddTorus.IsLambdaSetWith`,
  `UnitAddTorus.IsLambdaSet`, `UnitAddTorus.HasSubgaussianLambdaWith`,
  `UnitAddTorus.HasSubgaussianLambda`:
  Sidon sets, $\Lambda(p)$ sets, subgaussian $\Lambda(p)$ growth, monotonicity, finite-set
  admissibility, frequency insertion, invariance under translation, negation, and coordinate
  bijections, and Minkowski finite-union closure for `HasSubgaussianLambda`.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate ENNReal Pointwise
open MeasureTheory

namespace UnitAddTorus

/-! ### 1. Haar measure, trigonometric polynomials, and $L^p$ norms -/

section TorusLp

/-- The normalized Haar probability measure on `UnitAddTorus d = (ℝ / ℤ)^d`. -/
noncomputable def haarMeasure (d : Type*) [Fintype d] : Measure (UnitAddTorus d) :=
  Measure.pi fun _ : d ↦ AddCircle.haarAddCircle

/-- Definitional unfolding of `UnitAddTorus.haarMeasure`. -/
theorem haarMeasure_def (d : Type*) [Fintype d] :
    haarMeasure d = Measure.pi fun _ : d ↦ AddCircle.haarAddCircle := rfl

/-- `UnitAddTorus.haarMeasure d` is a probability measure on `UnitAddTorus d`. -/
instance instIsProbabilityMeasureHaarMeasure (d : Type*) [Fintype d] :
    IsProbabilityMeasure (haarMeasure d) := by rw [haarMeasure_def]; infer_instance

/-- `UnitAddTorus.haarMeasure d` is an additive Haar measure on `UnitAddTorus d`. -/
instance instIsAddHaarMeasureHaarMeasure (d : Type*) [Fintype d] :
    Measure.IsAddHaarMeasure (haarMeasure d) := by rw [haarMeasure_def]; infer_instance

variable {d : Type*} [Fintype d]

/-- Multiplicativity of `UnitAddTorus.mFourier` in the torus variable. -/
theorem mFourier_add_apply (ξ : d → ℤ) (x y : UnitAddTorus d) :
    mFourier ξ (x + y) = mFourier ξ x * mFourier ξ y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

/-- Orthogonality of a single Fourier monomial against the Haar probability measure on
`UnitAddTorus d`. -/
theorem integral_mFourier_eq_ite (ξ : d → ℤ) :
    ∫ x : UnitAddTorus d, mFourier ξ x ∂haarMeasure d = if ξ = 0 then 1 else 0 := by
  classical
  split_ifs with hξ
  · subst hξ; simp [mFourier_zero]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hξ
    rw [haarMeasure_def]; simp_rw [mFourier, ContinuousMap.coe_mk]
    rw [MeasureTheory.integral_fintype_prod_eq_prod (fun j (t : UnitAddCircle) ↦ fourier (ξ j) t)]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fun t ↦ fourier_add_half_inv_index hi₀ one_pos t)

/-- Orthonormality of the Fourier monomials in $L^2(\mathbb{T}^d, \mathrm{haarMeasure})$. -/
theorem integral_conj_mFourier_mul_mFourier (ξ η : d → ℤ) :
    ∫ x : UnitAddTorus d, starRingEnd ℂ (mFourier ξ x) * mFourier η x ∂haarMeasure d =
      if ξ = η then 1 else 0 := by
  have hfun : (fun x : UnitAddTorus d ↦ starRingEnd ℂ (mFourier ξ x) * mFourier η x) =
      fun x ↦ mFourier (η - ξ) x := by
    ext x; rw [← mFourier_neg, sub_eq_add_neg, mFourier_add, mul_comm]
  simp only [hfun, integral_mFourier_eq_ite, sub_eq_zero, eq_comm]

/-- Complex-valued trigonometric polynomial $\sum_{\xi \in F} c_\xi e_\xi$ on `UnitAddTorus d`
with frequency support contained in the finite set `F`. -/
noncomputable def trigPolyMap (F : Finset (d → ℤ))
    (c : (d → ℤ) → ℂ) : C(UnitAddTorus d, ℂ) := ∑ ξ ∈ F, c ξ • mFourier ξ

/-- Definitional unfolding of `UnitAddTorus.trigPolyMap`. -/
theorem trigPolyMap_def (F : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) :
    trigPolyMap F c = ∑ ξ ∈ F, c ξ • mFourier ξ := rfl

/-- Pointwise evaluation of `UnitAddTorus.trigPolyMap`. -/
@[simp, grind =]
theorem trigPolyMap_apply (F : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) (x : UnitAddTorus d) :
    trigPolyMap F c x = ∑ ξ ∈ F, c ξ * mFourier ξ x := by simp [trigPolyMap_def]

/-- The trigonometric polynomial on the empty frequency set vanishes identically. -/
@[simp, grind =]
theorem trigPolyMap_empty (c : (d → ℤ) → ℂ) : trigPolyMap (∅ : Finset (d → ℤ)) c = 0 := by
  simp [trigPolyMap_def]

/-- Evaluation of a single-frequency trigonometric polynomial. -/
@[simp, grind =]
theorem trigPolyMap_singleton (ξ : d → ℤ) (c : (d → ℤ) → ℂ) :
    trigPolyMap {ξ} c = c ξ • mFourier ξ := by simp [trigPolyMap_def]

/-- The trigonometric polynomial with identically zero coefficients vanishes identically. -/
@[simp, grind =]
theorem trigPolyMap_zero (F : Finset (d → ℤ)) : trigPolyMap F (0 : (d → ℤ) → ℂ) = 0 := by
  ext x; simp [trigPolyMap_def]

/-- Linearity of `UnitAddTorus.trigPolyMap` in the coefficient family (addition). -/
theorem trigPolyMap_add (F : Finset (d → ℤ)) (c₁ c₂ : (d → ℤ) → ℂ) :
    trigPolyMap F (c₁ + c₂) = trigPolyMap F c₁ + trigPolyMap F c₂ := by
  ext x; simp [add_mul, Finset.sum_add_distrib]

/-- Linearity of `UnitAddTorus.trigPolyMap` in the coefficient family (subtraction). -/
theorem trigPolyMap_sub (F : Finset (d → ℤ)) (c₁ c₂ : (d → ℤ) → ℂ) :
    trigPolyMap F (c₁ - c₂) = trigPolyMap F c₁ - trigPolyMap F c₂ := by
  ext x; simp [sub_mul, Finset.sum_sub_distrib]

/-- Linearity of `UnitAddTorus.trigPolyMap` in the coefficient family (scalar multiplication). -/
theorem trigPolyMap_smul (F : Finset (d → ℤ)) (a : ℂ) (c : (d → ℤ) → ℂ) :
    trigPolyMap F (a • c) = a • trigPolyMap F c := by
  ext x; simp [Finset.mul_sum, mul_assoc]

/-- Congruence of `UnitAddTorus.trigPolyMap` for coefficient functions agreeing on `F`. -/
theorem trigPolyMap_congr {F : Finset (d → ℤ)} {c₁ c₂ : (d → ℤ) → ℂ}
    (h : ∀ ξ ∈ F, c₁ ξ = c₂ ξ) : trigPolyMap F c₁ = trigPolyMap F c₂ := by
  ext x; simp only [trigPolyMap_apply]; exact Finset.sum_congr rfl fun ξ hξ ↦ by rw [h ξ hξ]

/-- Fourier coefficient extraction for `UnitAddTorus.trigPolyMap`. -/
theorem integral_conj_mFourier_mul_trigPolyMap (F : Finset (d → ℤ)) (c : (d → ℤ) → ℂ)
    (ξ : d → ℤ) :
    ∫ x : UnitAddTorus d, starRingEnd ℂ (mFourier ξ x) * trigPolyMap F c x ∂haarMeasure d =
      if ξ ∈ F then c ξ else 0 := by
  classical
  have hsum : (fun x : UnitAddTorus d ↦ starRingEnd ℂ (mFourier ξ x) * trigPolyMap F c x) =
      fun x ↦ ∑ η ∈ F, c η * (starRingEnd ℂ (mFourier ξ x) * mFourier η x) := by
    ext x; simp [trigPolyMap_apply, Finset.mul_sum, mul_left_comm]
  have hint (η : d → ℤ) (_ : η ∈ F) :
      Integrable (fun x : UnitAddTorus d ↦ c η * (starRingEnd ℂ (mFourier ξ x) * mFourier η x))
        (haarMeasure d) :=
    (continuous_const.mul ((Complex.continuous_conj.comp (mFourier ξ).continuous).mul
      (mFourier η).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hsum, integral_finsetSum F hint]
  simp_rw [integral_const_mul, integral_conj_mFourier_mul_mFourier]; simp

/-- **Parseval's identity** for trigonometric polynomials on `UnitAddTorus d` with respect to
`UnitAddTorus.haarMeasure d`. -/
theorem integral_norm_sq_trigPolyMap (F : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) :
    ∫ x : UnitAddTorus d, ‖trigPolyMap F c x‖ ^ 2 ∂haarMeasure d = ∑ ξ ∈ F, ‖c ξ‖ ^ 2 := by
  classical
  have hre : (fun x : UnitAddTorus d ↦ (‖trigPolyMap F c x‖ ^ 2 : ℝ)) =
      fun x ↦ RCLike.re (starRingEnd ℂ (trigPolyMap F c x) * trigPolyMap F c x) := by
    ext x; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, RCLike.re_to_complex,
      Complex.ofReal_re]
  have hint_prod :
      Integrable (fun x : UnitAddTorus d ↦ starRingEnd ℂ (trigPolyMap F c x) * trigPolyMap F c x)
        (haarMeasure d) :=
    ((Complex.continuous_conj.comp (trigPolyMap F c).continuous).mul
      (trigPolyMap F c).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hre, integral_re hint_prod]
  have hexpand : (fun x : UnitAddTorus d ↦
      starRingEnd ℂ (trigPolyMap F c x) * trigPolyMap F c x) =
      fun x ↦ ∑ ξ ∈ F,
        starRingEnd ℂ (c ξ) * (starRingEnd ℂ (mFourier ξ x) * trigPolyMap F c x) := by
    ext x; simp only [trigPolyMap_apply, map_sum, map_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ξ _ ↦ by ring
  have hint_sum (ξ : d → ℤ) (_ : ξ ∈ F) :
      Integrable (fun x : UnitAddTorus d ↦
        starRingEnd ℂ (c ξ) * (starRingEnd ℂ (mFourier ξ x) * trigPolyMap F c x))
        (haarMeasure d) :=
    (continuous_const.mul ((Complex.continuous_conj.comp (mFourier ξ).continuous).mul
      (trigPolyMap F c).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hexpand, integral_finsetSum F hint_sum]
  simp_rw [integral_const_mul, integral_conj_mFourier_mul_trigPolyMap]
  rw [RCLike.re_to_complex, Complex.re_sum]
  refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
  simp only [hξ, ↓reduceIte, mul_comm (starRingEnd ℂ (c ξ)), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Every Fourier coefficient of a trigonometric polynomial is bounded in modulus by its uniform
norm on `UnitAddTorus d`. -/
theorem norm_coeff_le_norm_trigPolyMap {F : Finset (d → ℤ)} (c : (d → ℤ) → ℂ)
    {ξ : d → ℤ} (hξ : ξ ∈ F) : ‖c ξ‖ ≤ ‖trigPolyMap F c‖ := by
  have hcoeff := integral_conj_mFourier_mul_trigPolyMap F c ξ
  simp only [hξ, ↓reduceIte] at hcoeff
  calc ‖c ξ‖ = ‖∫ x : UnitAddTorus d,
        starRingEnd ℂ (mFourier ξ x) * trigPolyMap F c x ∂haarMeasure d‖ := by rw [hcoeff]
    _ ≤ ∫ x : UnitAddTorus d,
        ‖starRingEnd ℂ (mFourier ξ x) * trigPolyMap F c x‖ ∂haarMeasure d :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _x : UnitAddTorus d, ‖trigPolyMap F c‖ ∂haarMeasure d :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
          (ae_of_all _ fun x ↦ by
            dsimp only; rw [norm_mul, Complex.norm_conj, norm_mFourier_apply, one_mul]
            exact (trigPolyMap F c).norm_coe_le_norm x)
    _ = ‖trigPolyMap F c‖ := by simp

/-- The $L^p(\mathbb{T}^d)$ norm $(\int \|f(x)\|^p \, \mathrm{d}\mu(x))^{1/p}$ with respect to
`UnitAddTorus.haarMeasure d` (representing the genuine $L^p$ norm for `0 < p`). -/
noncomputable def torusLpNorm (p : ℝ) (f : UnitAddTorus d → ℂ) : ℝ :=
  (∫ x : UnitAddTorus d, ‖f x‖ ^ p ∂haarMeasure d) ^ (1 / p)

/-- Definitional unfolding of `UnitAddTorus.torusLpNorm`. -/
theorem torusLpNorm_def (p : ℝ) (f : UnitAddTorus d → ℂ) :
    torusLpNorm p f = (∫ x : UnitAddTorus d, ‖f x‖ ^ p ∂haarMeasure d) ^ (1 / p) := rfl

/-- `UnitAddTorus.torusLpNorm` is always nonnegative. -/
theorem torusLpNorm_nonneg (p : ℝ) (f : UnitAddTorus d → ℂ) : 0 ≤ torusLpNorm p f :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (1 / p)

/-- Raising `torusLpNorm p f` to the $p$-th power recovers $\int \|f\|^p$ whenever `0 < p`. -/
theorem torusLpNorm_rpow {p : ℝ} (hp : 0 < p) (f : UnitAddTorus d → ℂ) :
    (torusLpNorm p f) ^ p = ∫ x : UnitAddTorus d, ‖f x‖ ^ p ∂haarMeasure d := by
  rw [torusLpNorm_def, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The $L^p$ norm of the zero function is zero for `0 < p`. -/
@[simp, grind =]
theorem torusLpNorm_zero {p : ℝ} (hp : 0 < p) : torusLpNorm p (0 : UnitAddTorus d → ℂ) = 0 := by
  simp [torusLpNorm_def, Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- The $L^p$ norm of a constant function equals its modulus for `0 < p`. -/
theorem torusLpNorm_const {p : ℝ} (hp : 0 < p) (a : ℂ) :
    torusLpNorm p (fun _ : UnitAddTorus d ↦ a) = ‖a‖ := by
  rw [torusLpNorm_def, integral_const, probReal_univ, one_smul, ← Real.rpow_mul (norm_nonneg a),
    mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Positive homogeneity of `UnitAddTorus.torusLpNorm` for `0 < p`. -/
theorem torusLpNorm_smul {p : ℝ} (hp : 0 < p) (a : ℂ) (f : UnitAddTorus d → ℂ) :
    torusLpNorm p (fun x ↦ a * f x) = ‖a‖ * torusLpNorm p f := by
  rw [torusLpNorm_def, torusLpNorm_def]
  have hint : ∫ x : UnitAddTorus d, ‖a * f x‖ ^ p ∂haarMeasure d =
      ‖a‖ ^ p * ∫ x : UnitAddTorus d, ‖f x‖ ^ p ∂haarMeasure d := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [norm_mul, Real.mul_rpow (norm_nonneg a) (norm_nonneg (f x))]
  rw [hint, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg a) p)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    ← Real.rpow_mul (norm_nonneg a), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The $L^p$ norm of a continuous function is bounded by its uniform norm for `0 < p`. -/
theorem torusLpNorm_le_norm {p : ℝ} (hp : 0 < p) (f : C(UnitAddTorus d, ℂ)) :
    torusLpNorm p f ≤ ‖f‖ := by
  rw [torusLpNorm_def]
  have hint : ∫ x : UnitAddTorus d, ‖f x‖ ^ p ∂haarMeasure d ≤ ‖f‖ ^ p := by
    calc ∫ x : UnitAddTorus d, ‖f x‖ ^ p ∂haarMeasure d
        ≤ ∫ _x : UnitAddTorus d, ‖f‖ ^ p ∂haarMeasure d := integral_mono_of_nonneg
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (integrable_const _)
            (ae_of_all _ fun x ↦ Real.rpow_le_rpow (norm_nonneg _) (f.norm_coe_le_norm x) hp.le)
      _ = ‖f‖ ^ p := by simp
  exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hint
    (one_div_nonneg.2 hp.le)).trans_eq
    (by rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one])

/-- Identification of `UnitAddTorus.torusLpNorm` with Mathlib's `MeasureTheory.eLpNorm`. -/
theorem torusLpNorm_eq_toReal_eLpNorm {p : ℝ} (hp : 0 < p) {f : UnitAddTorus d → ℂ}
    (hf : AEStronglyMeasurable f (haarMeasure d)) :
    torusLpNorm p f = (eLpNorm f (ENNReal.ofReal p) (haarMeasure d)).toReal := by
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 hp).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le, torusLpNorm_def, one_div]

private lemma continuous_memLp (p : ℝ) (f : C(UnitAddTorus d, ℂ)) :
    MemLp f (ENNReal.ofReal p) (haarMeasure d) :=
  MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖ (ae_of_all _ fun x ↦ f.norm_coe_le_norm x)

/-- Parseval's identity in $L^2(\mathbb{T}^d)$ norm form. -/
theorem torusLpNorm_two_trigPolyMap (F : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) :
    torusLpNorm 2 (trigPolyMap F c) = Real.sqrt (∑ ξ ∈ F, ‖c ξ‖ ^ 2) := by
  rw [torusLpNorm_def, Real.sqrt_eq_rpow, one_div]; congr 1
  simpa only [Real.rpow_two] using integral_norm_sq_trigPolyMap F c

/-- Monotonicity of `torusLpNorm` in the exponent `p ≤ q` on the probability space
`(UnitAddTorus d, haarMeasure d)`. -/
theorem torusLpNorm_mono_exponent {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {f : UnitAddTorus d → ℂ} (hfq : MemLp f (ENNReal.ofReal q) (haarMeasure d)) :
    torusLpNorm p f ≤ torusLpNorm q f := by
  rw [torusLpNorm_eq_toReal_eLpNorm hp hfq.aestronglyMeasurable,
    torusLpNorm_eq_toReal_eLpNorm (hp.trans_le hpq) hfq.aestronglyMeasurable]
  exact ENNReal.toReal_mono hfq.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq))

/-- Monotonicity of `torusLpNorm` in the exponent `p ≤ q` for continuous functions. -/
theorem torusLpNorm_le_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (f : C(UnitAddTorus d, ℂ)) : torusLpNorm p f ≤ torusLpNorm q f :=
  torusLpNorm_mono_exponent hp hpq (continuous_memLp q f)

/-- Minkowski's triangle inequality for `UnitAddTorus.torusLpNorm` when `1 ≤ p`. -/
theorem torusLpNorm_add_le {p : ℝ} (hp : 1 ≤ p) {f g : UnitAddTorus d → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (haarMeasure d))
    (hg : MemLp g (ENNReal.ofReal p) (haarMeasure d)) :
    torusLpNorm p (f + g) ≤ torusLpNorm p f + torusLpNorm p g := by
  have hppos : 0 < p := zero_lt_one.trans_le hp
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  rw [torusLpNorm_eq_toReal_eLpNorm hppos (hf.aestronglyMeasurable.add hg.aestronglyMeasurable),
    torusLpNorm_eq_toReal_eLpNorm hppos hf.aestronglyMeasurable,
    torusLpNorm_eq_toReal_eLpNorm hppos hg.aestronglyMeasurable,
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hp1)

/-- Minkowski's triangle inequality for `UnitAddTorus.torusLpNorm` on continuous functions when
`1 ≤ p`. -/
theorem torusLpNorm_add_le_continuous {p : ℝ} (hp : 1 ≤ p) (f g : C(UnitAddTorus d, ℂ)) :
    torusLpNorm p (f + g) ≤ torusLpNorm p f + torusLpNorm p g :=
  torusLpNorm_add_le hp (continuous_memLp p f) (continuous_memLp p g)

end TorusLp

/-! ### 2. Sidon and subgaussian $\Lambda(p)$ predicates and structural properties -/

section Predicates

/-- A subset `S ⊆ (d → ℤ)` is a Sidon set with constant `C` if for every finite subset `F ⊆ S`
and complex coefficients `c`,
$\sum_{\xi \in F} |c_\xi| \le C \|\sum_{\xi \in F} c_\xi e_\xi\|_\infty$. -/
def IsSidonSetWith {d : Type*} [Fintype d] (S : Set (d → ℤ)) (C : ℝ) : Prop :=
  ∀ (F : Finset (d → ℤ)), (F : Set (d → ℤ)) ⊆ S → ∀ c : (d → ℤ) → ℂ,
    ∑ ξ ∈ F, ‖c ξ‖ ≤ C * ‖trigPolyMap F c‖

/-- Definitional unfolding of `UnitAddTorus.IsSidonSetWith`. -/
theorem isSidonSetWith_def {d : Type*} [Fintype d] (S : Set (d → ℤ)) (C : ℝ) :
    IsSidonSetWith S C = (∀ (F : Finset (d → ℤ)), (F : Set (d → ℤ)) ⊆ S →
      ∀ c : (d → ℤ) → ℂ, ∑ ξ ∈ F, ‖c ξ‖ ≤ C * ‖trigPolyMap F c‖) := rfl

/-- Characterization of `UnitAddTorus.IsSidonSetWith`. -/
@[simp, grind =]
theorem isSidonSetWith_iff {d : Type*} [Fintype d] {S : Set (d → ℤ)} {C : ℝ} :
    IsSidonSetWith S C ↔ ∀ (F : Finset (d → ℤ)), (F : Set (d → ℤ)) ⊆ S →
      ∀ c : (d → ℤ) → ℂ, ∑ ξ ∈ F, ‖c ξ‖ ≤ C * ‖trigPolyMap F c‖ := Iff.rfl

/-- A subset `S ⊆ (d → ℤ)` is a Sidon set if it is Sidon with some nonnegative constant `C`. -/
def IsSidonSet {d : Type*} [Fintype d] (S : Set (d → ℤ)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ IsSidonSetWith S C

/-- Definitional unfolding of `UnitAddTorus.IsSidonSet`. -/
theorem isSidonSet_def {d : Type*} [Fintype d] (S : Set (d → ℤ)) :
    IsSidonSet S = (∃ C : ℝ, 0 ≤ C ∧ IsSidonSetWith S C) := rfl

/-- Characterization of `UnitAddTorus.IsSidonSet`. -/
@[simp, grind =]
theorem isSidonSet_iff {d : Type*} [Fintype d] {S : Set (d → ℤ)} :
    IsSidonSet S ↔ ∃ C : ℝ, 0 ≤ C ∧ IsSidonSetWith S C := Iff.rfl

/-- A subset `S ⊆ (d → ℤ)` is a $\Lambda(p)$ set with constant `C` if every $S$-polynomial $P$
satisfies $\|P\|_{L^p} \le C \|P\|_{L^2}$. -/
def IsLambdaSetWith {d : Type*} [Fintype d] (p : ℝ) (S : Set (d → ℤ)) (C : ℝ) : Prop :=
  ∀ (F : Finset (d → ℤ)), (F : Set (d → ℤ)) ⊆ S → ∀ c : (d → ℤ) → ℂ,
    torusLpNorm p (trigPolyMap F c) ≤ C * torusLpNorm 2 (trigPolyMap F c)

/-- Definitional unfolding of `UnitAddTorus.IsLambdaSetWith`. -/
theorem isLambdaSetWith_def {d : Type*} [Fintype d] (p : ℝ) (S : Set (d → ℤ)) (C : ℝ) :
    IsLambdaSetWith p S C = (∀ (F : Finset (d → ℤ)), (F : Set (d → ℤ)) ⊆ S →
      ∀ c : (d → ℤ) → ℂ,
        torusLpNorm p (trigPolyMap F c) ≤ C * torusLpNorm 2 (trigPolyMap F c)) := rfl

/-- Characterization of `UnitAddTorus.IsLambdaSetWith`. -/
@[simp, grind =]
theorem isLambdaSetWith_iff {d : Type*} [Fintype d] {p : ℝ} {S : Set (d → ℤ)} {C : ℝ} :
    IsLambdaSetWith p S C ↔ ∀ (F : Finset (d → ℤ)), (F : Set (d → ℤ)) ⊆ S →
      ∀ c : (d → ℤ) → ℂ,
        torusLpNorm p (trigPolyMap F c) ≤ C * torusLpNorm 2 (trigPolyMap F c) := Iff.rfl

/-- A subset `S ⊆ (d → ℤ)` is a $\Lambda(p)$ set if it is a $\Lambda(p)$ set with some
nonnegative constant `C`. -/
def IsLambdaSet {d : Type*} [Fintype d] (p : ℝ) (S : Set (d → ℤ)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ IsLambdaSetWith p S C

/-- Definitional unfolding of `UnitAddTorus.IsLambdaSet`. -/
theorem isLambdaSet_def {d : Type*} [Fintype d] (p : ℝ) (S : Set (d → ℤ)) :
    IsLambdaSet p S = (∃ C : ℝ, 0 ≤ C ∧ IsLambdaSetWith p S C) := rfl

/-- Characterization of `UnitAddTorus.IsLambdaSet`. -/
@[simp, grind =]
theorem isLambdaSet_iff {d : Type*} [Fintype d] {p : ℝ} {S : Set (d → ℤ)} :
    IsLambdaSet p S ↔ ∃ C : ℝ, 0 ≤ C ∧ IsLambdaSetWith p S C := Iff.rfl

/-- A subset `S ⊆ (d → ℤ)` satisfies the subgaussian $\Lambda(p)$ bound with constant `C` if
it is a $\Lambda(p)$ set with constant `C * Real.sqrt p` for every `p > 2`. -/
def HasSubgaussianLambdaWith {d : Type*} [Fintype d] (S : Set (d → ℤ)) (C : ℝ) : Prop :=
  ∀ p : ℝ, 2 < p → IsLambdaSetWith p S (C * Real.sqrt p)

/-- Definitional unfolding of `UnitAddTorus.HasSubgaussianLambdaWith`. -/
theorem hasSubgaussianLambdaWith_def {d : Type*} [Fintype d] (S : Set (d → ℤ)) (C : ℝ) :
    HasSubgaussianLambdaWith S C =
      (∀ p : ℝ, 2 < p → IsLambdaSetWith p S (C * Real.sqrt p)) := rfl

/-- Characterization of `UnitAddTorus.HasSubgaussianLambdaWith`. -/
@[simp, grind =]
theorem hasSubgaussianLambdaWith_iff {d : Type*} [Fintype d] {S : Set (d → ℤ)} {C : ℝ} :
    HasSubgaussianLambdaWith S C ↔ ∀ p : ℝ, 2 < p → IsLambdaSetWith p S (C * Real.sqrt p) := Iff.rfl

/-- A subset `S ⊆ (d → ℤ)` has the subgaussian $\Lambda(p)$ property if it satisfies
`HasSubgaussianLambdaWith S C` for some `C ≥ 0`. -/
def HasSubgaussianLambda {d : Type*} [Fintype d] (S : Set (d → ℤ)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ HasSubgaussianLambdaWith S C

/-- Definitional unfolding of `UnitAddTorus.HasSubgaussianLambda`. -/
theorem hasSubgaussianLambda_def {d : Type*} [Fintype d] (S : Set (d → ℤ)) :
    HasSubgaussianLambda S = (∃ C : ℝ, 0 ≤ C ∧ HasSubgaussianLambdaWith S C) := rfl

/-- Characterization of `UnitAddTorus.HasSubgaussianLambda`. -/
@[simp, grind =]
theorem hasSubgaussianLambda_iff {d : Type*} [Fintype d] {S : Set (d → ℤ)} :
    HasSubgaussianLambda S ↔ ∃ C : ℝ, 0 ≤ C ∧ HasSubgaussianLambdaWith S C := Iff.rfl

variable {d : Type*} [Fintype d]

/-- Constant monotonicity for `UnitAddTorus.IsSidonSetWith`. -/
theorem IsSidonSetWith.mono_const {S : Set (d → ℤ)} {C₁ C₂ : ℝ} (h : IsSidonSetWith S C₁)
    (hC : C₁ ≤ C₂) : IsSidonSetWith S C₂ :=
  fun F hF c ↦ (h F hF c).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

/-- Subset monotonicity for `UnitAddTorus.IsSidonSetWith`. -/
theorem IsSidonSetWith.mono_subset {S₁ S₂ : Set (d → ℤ)} {C : ℝ} (h : IsSidonSetWith S₂ C)
    (hsub : S₁ ⊆ S₂) : IsSidonSetWith S₁ C := fun F hF c ↦ h F (hF.trans hsub) c

/-- Subset monotonicity for `UnitAddTorus.IsSidonSet`. -/
theorem IsSidonSet.mono_subset {S₁ S₂ : Set (d → ℤ)} (h : IsSidonSet S₂) (hsub : S₁ ⊆ S₂) :
    IsSidonSet S₁ := let ⟨C, hC0, hC⟩ := h; ⟨C, hC0, hC.mono_subset hsub⟩

/-- The empty subset of `d → ℤ` is a Sidon set. -/
theorem isSidonSet_empty : IsSidonSet (∅ : Set (d → ℤ)) :=
  ⟨0, le_rfl, fun F hF _ ↦ by
    have hFe : F = ∅ := Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 hF); subst hFe; simp⟩

/-- Constant monotonicity for `UnitAddTorus.IsLambdaSetWith`. -/
theorem IsLambdaSetWith.mono_const {p : ℝ} {S : Set (d → ℤ)} {C₁ C₂ : ℝ}
    (h : IsLambdaSetWith p S C₁) (hC : C₁ ≤ C₂) : IsLambdaSetWith p S C₂ :=
  fun F hF c ↦ (h F hF c).trans (mul_le_mul_of_nonneg_right hC (torusLpNorm_nonneg _ _))

/-- Subset monotonicity for `UnitAddTorus.IsLambdaSetWith`. -/
theorem IsLambdaSetWith.mono_subset {p : ℝ} {S₁ S₂ : Set (d → ℤ)} {C : ℝ}
    (h : IsLambdaSetWith p S₂ C) (hsub : S₁ ⊆ S₂) : IsLambdaSetWith p S₁ C :=
  fun F hF c ↦ h F (hF.trans hsub) c

/-- Subset monotonicity for `UnitAddTorus.IsLambdaSet`. -/
theorem IsLambdaSet.mono_subset {p : ℝ} {S₁ S₂ : Set (d → ℤ)}
    (h : IsLambdaSet p S₂) (hsub : S₁ ⊆ S₂) : IsLambdaSet p S₁ :=
  let ⟨C, hC0, hC⟩ := h; ⟨C, hC0, hC.mono_subset hsub⟩

/-- The empty subset of `d → ℤ` is a $\Lambda(p)$ set for every `0 < p`. -/
theorem isLambdaSet_empty {p : ℝ} (hp : 0 < p) : IsLambdaSet p (∅ : Set (d → ℤ)) :=
  ⟨0, le_rfl, fun F hF _ ↦ by
    have hFe : F = ∅ := Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 hF)
    subst hFe; simp [hp]⟩

/-- Constant monotonicity for `UnitAddTorus.HasSubgaussianLambdaWith`. -/
theorem HasSubgaussianLambdaWith.mono_const {S : Set (d → ℤ)} {C₁ C₂ : ℝ}
    (h : HasSubgaussianLambdaWith S C₁) (hC : C₁ ≤ C₂) : HasSubgaussianLambdaWith S C₂ :=
  fun p hp ↦ (h p hp).mono_const (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg p))

/-- Subset monotonicity for `UnitAddTorus.HasSubgaussianLambdaWith`. -/
theorem HasSubgaussianLambdaWith.mono_subset {S₁ S₂ : Set (d → ℤ)} {C : ℝ}
    (h : HasSubgaussianLambdaWith S₂ C) (hsub : S₁ ⊆ S₂) : HasSubgaussianLambdaWith S₁ C :=
  fun p hp ↦ (h p hp).mono_subset hsub

/-- Subset monotonicity for `UnitAddTorus.HasSubgaussianLambda`. -/
theorem HasSubgaussianLambda.mono_subset {S₁ S₂ : Set (d → ℤ)}
    (h : HasSubgaussianLambda S₂) (hsub : S₁ ⊆ S₂) : HasSubgaussianLambda S₁ :=
  let ⟨C, hC0, hC⟩ := h; ⟨C, hC0, hC.mono_subset hsub⟩

/-- Every set with subgaussian $\Lambda(p)$ growth is a $\Lambda(p)$ set for every `2 < p`. -/
theorem HasSubgaussianLambda.isLambdaSet {S : Set (d → ℤ)} (h : HasSubgaussianLambda S)
    {p : ℝ} (hp : 2 < p) : IsLambdaSet p S :=
  let ⟨C, hC0, hC⟩ := h; ⟨C * Real.sqrt p, mul_nonneg hC0 (Real.sqrt_nonneg p), hC p hp⟩

/-- The empty subset of `d → ℤ` has the subgaussian $\Lambda(p)$ property. -/
theorem hasSubgaussianLambda_empty : HasSubgaussianLambda (∅ : Set (d → ℤ)) :=
  ⟨0, le_rfl, fun p hp F hF _ ↦ by
    have hFe : F = ∅ := Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 hF)
    subst hFe; simp [zero_lt_two.trans hp]⟩

/-- Every finite frequency set `S ⊆ (d → ℤ)` is Sidon with constant `S.ncard`. -/
theorem _root_.Set.Finite.isSidonSetWith_ncard {S : Set (d → ℤ)} (hS : S.Finite) :
    IsSidonSetWith S (S.ncard : ℝ) := by
  intro F hF c
  have hcard : F.card ≤ S.ncard := by rw [← Set.ncard_coe_finset F]; exact Set.ncard_le_ncard hF hS
  calc ∑ ξ ∈ F, ‖c ξ‖ ≤ ∑ _ξ ∈ F, ‖trigPolyMap F c‖ :=
        Finset.sum_le_sum fun ξ hξ ↦ norm_coeff_le_norm_trigPolyMap c hξ
    _ = (F.card : ℝ) * ‖trigPolyMap F c‖ := by simp [nsmul_eq_mul]
    _ ≤ (S.ncard : ℝ) * ‖trigPolyMap F c‖ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) (norm_nonneg _)

/-- Every finite subset of `d → ℤ` is a Sidon set. -/
theorem _root_.Set.Finite.isSidonSet {S : Set (d → ℤ)} (hS : S.Finite) : IsSidonSet S :=
  ⟨S.ncard, Nat.cast_nonneg _, hS.isSidonSetWith_ncard⟩

/-- Inserting a single frequency into a Sidon set with constant `C ≥ 0` yields a Sidon set with
constant `2 * C + 1`. -/
theorem IsSidonSetWith.insert {S : Set (d → ℤ)} {C : ℝ} (hC : 0 ≤ C) (hS : IsSidonSetWith S C)
    (ξ₀ : d → ℤ) : IsSidonSetWith (insert ξ₀ S) (2 * C + 1) := by
  classical
  intro F hF c
  have hF' : ((F.erase ξ₀ : Finset (d → ℤ)) : Set (d → ℤ)) ⊆ S := fun ξ hξ ↦ by
    rw [Finset.mem_coe, Finset.mem_erase] at hξ
    exact (Set.mem_insert_iff.1 (hF hξ.2)).resolve_left hξ.1
  by_cases hmem : ξ₀ ∈ F
  · have hdecomp : trigPolyMap F c = trigPolyMap (F.erase ξ₀) c + c ξ₀ • mFourier ξ₀ := by
      ext x; simp only [trigPolyMap_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        smul_eq_mul]
      rw [← Finset.sum_erase_add F (fun ξ ↦ c ξ * mFourier ξ x) hmem, add_comm]
    have hnorm' : ‖trigPolyMap (F.erase ξ₀) c‖ ≤ 2 * ‖trigPolyMap F c‖ := calc
      ‖trigPolyMap (F.erase ξ₀) c‖ = ‖trigPolyMap F c - c ξ₀ • mFourier ξ₀‖ := by
          rw [hdecomp, add_sub_cancel_right]
      _ ≤ ‖trigPolyMap F c‖ + ‖c ξ₀ • mFourier ξ₀‖ := norm_sub_le _ _
      _ = ‖trigPolyMap F c‖ + ‖c ξ₀‖ := by rw [norm_smul, mFourier_norm, mul_one]
      _ ≤ 2 * ‖trigPolyMap F c‖ := by linarith [norm_coeff_le_norm_trigPolyMap c hmem]
    calc ∑ ξ ∈ F, ‖c ξ‖ = ∑ ξ ∈ F.erase ξ₀, ‖c ξ‖ + ‖c ξ₀‖ :=
          (Finset.sum_erase_add F (fun ξ ↦ ‖c ξ‖) hmem).symm
      _ ≤ C * ‖trigPolyMap (F.erase ξ₀) c‖ + ‖trigPolyMap F c‖ :=
          add_le_add (hS (F.erase ξ₀) hF' c) (norm_coeff_le_norm_trigPolyMap c hmem)
      _ ≤ C * (2 * ‖trigPolyMap F c‖) + ‖trigPolyMap F c‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_left hnorm' hC) _
      _ = (2 * C + 1) * ‖trigPolyMap F c‖ := by ring
  · rw [Finset.erase_eq_of_notMem hmem] at hF'
    exact (hS F hF' c).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- Inserting a single frequency preserves the Sidon property. -/
theorem IsSidonSet.insert {S : Set (d → ℤ)} (hS : IsSidonSet S) (ξ₀ : d → ℤ) :
    IsSidonSet (insert ξ₀ S) :=
  let ⟨C, hC0, hC⟩ := hS; ⟨2 * C + 1, by linarith, hC.insert hC0 ξ₀⟩

/-- The union of a Sidon set with any finite set is a Sidon set. -/
theorem IsSidonSet.union_finite {S T : Set (d → ℤ)} (hS : IsSidonSet S) (hT : T.Finite) :
    IsSidonSet (S ∪ T) := by
  induction T, hT using Set.Finite.induction_on with
  | empty => simpa using hS
  | insert _ _ ih => simpa only [Set.union_insert] using ih.insert _

/-! #### Symmetries: translation, negation, and coordinate bijections -/

private lemma finset_subset_image_iff {α β : Type*} [DecidableEq β] (f : α → β)
    {S : Set α} {F : Finset β} :
    (F : Set β) ⊆ f '' S ↔ ∃ F₀ : Finset α, (F₀ : Set α) ⊆ S ∧ F₀.image f = F := by
  classical
  refine ⟨fun hF ↦ ?_, ?_⟩
  · choose g hg using fun y (hy : y ∈ F) ↦ hF hy
    refine ⟨F.attach.image (fun y ↦ g y.1 y.2), ?_, ?_⟩
    · intro a ha; rw [Finset.mem_coe, Finset.mem_image] at ha
      obtain ⟨y, _, rfl⟩ := ha; exact (hg y.1 y.2).1
    · ext y; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨_, ⟨y', hy', h1⟩, h2⟩ ↦ by rw [← h2, ← h1, (hg y' hy').2]; exact hy',
        fun hy ↦ ⟨g y hy, ⟨y, hy, rfl⟩, (hg y hy).2⟩⟩
  · rintro ⟨F₀, hF₀, rfl⟩ y hy; rw [Finset.mem_coe, Finset.mem_image] at hy
    obtain ⟨a, ha, rfl⟩ := hy; exact Set.mem_image_of_mem f (hF₀ ha)

private lemma image_equiv_invariance {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (φ : (d₁ → ℤ) ≃ (d₂ → ℤ)) (w : ℂ → ℂ) (T : UnitAddTorus d₂ ≃ᵐ UnitAddTorus d₁)
    (hw_invol : ∀ z, w (w z) = z) (hw_norm : ∀ z, ‖w z‖ = ‖z‖)
    (hmp : MeasurePreserving T (haarMeasure d₂) (haarMeasure d₁))
    (hpt : ∀ (F : Finset (d₁ → ℤ)) (c : (d₂ → ℤ) → ℂ) (y : UnitAddTorus d₂),
      ‖trigPolyMap (F.image φ) c y‖ = ‖trigPolyMap F (fun ξ ↦ w (c (φ ξ))) (T y)‖)
    (S : Set (d₁ → ℤ)) (C : ℝ) :
    (IsSidonSetWith (φ '' S) C ↔ IsSidonSetWith S C) ∧
      (∀ p : ℝ, IsLambdaSetWith p (φ '' S) C ↔ IsLambdaSetWith p S C) := by
  classical
  have hnorm (F : Finset (d₁ → ℤ)) (c : (d₂ → ℤ) → ℂ) :
      ‖trigPolyMap (F.image φ) c‖ = ‖trigPolyMap F (fun ξ ↦ w (c (φ ξ)))‖ :=
    le_antisymm
      (ContinuousMap.norm_le _ (norm_nonneg _) |>.2 fun y ↦
        (hpt F c y).trans_le ((trigPolyMap F _).norm_coe_le_norm (T y)))
      (ContinuousMap.norm_le _ (norm_nonneg _) |>.2 fun x ↦ by
        obtain ⟨y, rfl⟩ := T.surjective x
        exact (hpt F c y).symm.trans_le ((trigPolyMap (F.image φ) c).norm_coe_le_norm y))
  have hlp (q : ℝ) (F : Finset (d₁ → ℤ)) (c : (d₂ → ℤ) → ℂ) :
      torusLpNorm q (trigPolyMap (F.image φ) c) =
        torusLpNorm q (trigPolyMap F (fun ξ ↦ w (c (φ ξ)))) := by
    simp only [torusLpNorm_def]; congr 1
    simp_rw [hpt F c]
    exact hmp.integral_comp' (fun x ↦ ‖trigPolyMap F (fun ξ ↦ w (c (φ ξ))) x‖ ^ q)
  have hcongr (F : Finset (d₁ → ℤ)) (c : (d₁ → ℤ) → ℂ) :
      trigPolyMap F (fun ξ ↦ w (w (c (φ.symm (φ ξ))))) = trigPolyMap F c :=
    trigPolyMap_congr fun ξ _ ↦ by rw [Equiv.symm_apply_apply, hw_invol]
  refine ⟨⟨fun h F hF c ↦ ?_, fun h F hF c ↦ ?_⟩, fun p ↦ ⟨fun h F hF c ↦ ?_, fun h F hF c ↦ ?_⟩⟩
  · let c' : (d₂ → ℤ) → ℂ := fun η ↦ w (c (φ.symm η))
    have hsum : ∑ η ∈ F.image φ, ‖c' η‖ = ∑ ξ ∈ F, ‖c ξ‖ := by
      rw [Finset.sum_image (fun _ _ _ _ hab ↦ φ.injective hab)]
      exact Finset.sum_congr rfl fun ξ _ ↦ by simp [c', hw_norm]
    have hc' := h (F.image φ) ((finset_subset_image_iff φ).2 ⟨F, hF, rfl⟩) c'
    rw [hsum, hnorm F c'] at hc'
    dsimp only [c'] at hc'
    rwa [hcongr F c] at hc'
  · obtain ⟨F₀, hF₀, rfl⟩ := (finset_subset_image_iff φ).1 hF
    rw [Finset.sum_image (fun _ _ _ _ hab ↦ φ.injective hab), hnorm,
      Finset.sum_congr rfl fun ξ _ ↦ (hw_norm (c (φ ξ))).symm]
    exact h F₀ hF₀ (fun ξ ↦ w (c (φ ξ)))
  · let c' : (d₂ → ℤ) → ℂ := fun η ↦ w (c (φ.symm η))
    have hc' := h (F.image φ) ((finset_subset_image_iff φ).2 ⟨F, hF, rfl⟩) c'
    rw [hlp p F c', hlp 2 F c'] at hc'
    dsimp only [c'] at hc'
    rwa [hcongr F c] at hc'
  · obtain ⟨F₀, hF₀, rfl⟩ := (finset_subset_image_iff φ).1 hF
    rw [hlp p, hlp 2]; exact h F₀ hF₀ (fun ξ ↦ w (c (φ ξ)))

private lemma trigPolyMap_image_add_right (F : Finset (d → ℤ)) (α : d → ℤ)
    (c : (d → ℤ) → ℂ) (x : UnitAddTorus d) :
    trigPolyMap (F.image (· + α)) c x = mFourier α x * trigPolyMap F (fun ξ ↦ c (ξ + α)) x := by
  rw [trigPolyMap_apply, Finset.sum_image (fun _ _ _ _ h ↦ add_left_injective α h),
    trigPolyMap_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ξ _ ↦ by rw [mFourier_add]; ring

private lemma addRight_inv (S : Set (d → ℤ)) (α : d → ℤ) (C : ℝ) :
    (IsSidonSetWith ((· + α) '' S) C ↔ IsSidonSetWith S C) ∧
      (∀ p : ℝ, IsLambdaSetWith p ((· + α) '' S) C ↔ IsLambdaSetWith p S C) :=
  image_equiv_invariance (Equiv.addRight α) id (MeasurableEquiv.refl _) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (MeasurePreserving.id _) (fun F c x ↦ by
      simp only [Equiv.coe_addRight, MeasurableEquiv.refl_apply, id_eq, trigPolyMap_image_add_right,
        norm_mul, norm_mFourier_apply, one_mul]) S C

/-- Translation invariance of `UnitAddTorus.IsSidonSetWith`. -/
theorem isSidonSetWith_image_add_right (S : Set (d → ℤ)) (α : d → ℤ) (C : ℝ) :
    IsSidonSetWith ((· + α) '' S) C ↔ IsSidonSetWith S C := (addRight_inv S α C).1

/-- Translation invariance of `UnitAddTorus.IsSidonSet`. -/
theorem isSidonSet_image_add_right (S : Set (d → ℤ)) (α : d → ℤ) :
    IsSidonSet ((· + α) '' S) ↔ IsSidonSet S := by
  simp only [isSidonSet_iff, isSidonSetWith_image_add_right]

/-- Translation invariance of `UnitAddTorus.IsLambdaSetWith`. -/
theorem isLambdaSetWith_image_add_right (p : ℝ) (S : Set (d → ℤ)) (α : d → ℤ) (C : ℝ) :
    IsLambdaSetWith p ((· + α) '' S) C ↔ IsLambdaSetWith p S C := (addRight_inv S α C).2 p

/-- Translation invariance of `UnitAddTorus.IsLambdaSet`. -/
theorem isLambdaSet_image_add_right (p : ℝ) (S : Set (d → ℤ)) (α : d → ℤ) :
    IsLambdaSet p ((· + α) '' S) ↔ IsLambdaSet p S := by
  simp only [isLambdaSet_iff, isLambdaSetWith_image_add_right]

/-- Translation invariance of `UnitAddTorus.HasSubgaussianLambdaWith`. -/
theorem hasSubgaussianLambdaWith_image_add_right (S : Set (d → ℤ)) (α : d → ℤ) (C : ℝ) :
    HasSubgaussianLambdaWith ((· + α) '' S) C ↔ HasSubgaussianLambdaWith S C := by
  simp only [hasSubgaussianLambdaWith_iff, isLambdaSetWith_image_add_right]

/-- Translation invariance of `UnitAddTorus.HasSubgaussianLambda`. -/
theorem hasSubgaussianLambda_image_add_right (S : Set (d → ℤ)) (α : d → ℤ) :
    HasSubgaussianLambda ((· + α) '' S) ↔ HasSubgaussianLambda S := by
  simp only [hasSubgaussianLambda_iff, hasSubgaussianLambdaWith_image_add_right]

private lemma trigPolyMap_image_neg (F : Finset (d → ℤ)) (c : (d → ℤ) → ℂ)
    (x : UnitAddTorus d) :
    trigPolyMap (F.image Neg.neg) c x =
      starRingEnd ℂ (trigPolyMap F (fun ξ ↦ starRingEnd ℂ (c (-ξ))) x) := by
  rw [trigPolyMap_apply, Finset.sum_image (fun _ _ _ _ h ↦ neg_injective h),
    trigPolyMap_apply, map_sum]
  exact Finset.sum_congr rfl fun ξ _ ↦ by
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, ← mFourier_neg]

private lemma neg_inv (S : Set (d → ℤ)) (C : ℝ) :
    (IsSidonSetWith (-S) C ↔ IsSidonSetWith S C) ∧
      (∀ p : ℝ, IsLambdaSetWith p (-S) C ↔ IsLambdaSetWith p S C) := by
  rw [show -S = (Equiv.neg (d → ℤ)) '' S from by ext ξ; simp]
  exact image_equiv_invariance (Equiv.neg (d → ℤ)) (starRingEnd ℂ) (MeasurableEquiv.refl _)
    (fun _ ↦ by simp) Complex.norm_conj (MeasurePreserving.id _) (fun F c x ↦ by
      simp only [Equiv.neg_apply, MeasurableEquiv.refl_apply, trigPolyMap_image_neg,
        Complex.norm_conj]) S C

/-- Negation invariance of `UnitAddTorus.IsSidonSetWith`. -/
theorem isSidonSetWith_neg (S : Set (d → ℤ)) (C : ℝ) :
    IsSidonSetWith (-S) C ↔ IsSidonSetWith S C := (neg_inv S C).1

/-- Negation invariance of `UnitAddTorus.IsSidonSet`. -/
theorem isSidonSet_neg (S : Set (d → ℤ)) : IsSidonSet (-S) ↔ IsSidonSet S := by
  simp only [isSidonSet_iff, isSidonSetWith_neg]

/-- Negation invariance of `UnitAddTorus.IsLambdaSetWith`. -/
theorem isLambdaSetWith_neg (p : ℝ) (S : Set (d → ℤ)) (C : ℝ) :
    IsLambdaSetWith p (-S) C ↔ IsLambdaSetWith p S C := (neg_inv S C).2 p

/-- Negation invariance of `UnitAddTorus.IsLambdaSet`. -/
theorem isLambdaSet_neg (p : ℝ) (S : Set (d → ℤ)) :
    IsLambdaSet p (-S) ↔ IsLambdaSet p S := by
  simp only [isLambdaSet_iff, isLambdaSetWith_neg]

/-- Negation invariance of `UnitAddTorus.HasSubgaussianLambdaWith`. -/
theorem hasSubgaussianLambdaWith_neg (S : Set (d → ℤ)) (C : ℝ) :
    HasSubgaussianLambdaWith (-S) C ↔ HasSubgaussianLambdaWith S C := by
  simp only [hasSubgaussianLambdaWith_iff, isLambdaSetWith_neg]

/-- Negation invariance of `UnitAddTorus.HasSubgaussianLambda`. -/
theorem hasSubgaussianLambda_neg (S : Set (d → ℤ)) :
    HasSubgaussianLambda (-S) ↔ HasSubgaussianLambda S := by
  simp only [hasSubgaussianLambda_iff, hasSubgaussianLambdaWith_neg]

private lemma comp_equiv_inv {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (e : d₁ ≃ d₂) (S : Set (d₁ → ℤ)) (C : ℝ) :
    (IsSidonSetWith ((fun ξ : d₁ → ℤ ↦ ξ ∘ e.symm) '' S) C ↔ IsSidonSetWith S C) ∧
      (∀ p : ℝ, IsLambdaSetWith p ((fun ξ : d₁ → ℤ ↦ ξ ∘ e.symm) '' S) C ↔
        IsLambdaSetWith p S C) := by
  let φ : (d₁ → ℤ) ≃ (d₂ → ℤ) :=
    ⟨(· ∘ e.symm), (· ∘ e), fun ξ ↦ by ext i; simp, fun η ↦ by ext j; simp⟩
  let T : UnitAddTorus d₂ ≃ᵐ UnitAddTorus d₁ :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ UnitAddCircle) e.symm
  have hmp : MeasurePreserving T (haarMeasure d₂) (haarMeasure d₁) := by
    simpa only [haarMeasure_def, T] using
      measurePreserving_piCongrLeft (fun _ : d₁ ↦ AddCircle.haarAddCircle) e.symm
  have hmF (ξ : d₁ → ℤ) (y : UnitAddTorus d₂) : mFourier (ξ ∘ e.symm) y = mFourier ξ (T y) := by
    have hcoe : (T y : UnitAddTorus d₁) = y ∘ e := by
      ext i; simp [T, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    simp only [mFourier, ContinuousMap.coe_mk, Function.comp_apply, hcoe]
    simpa only [Equiv.apply_symm_apply] using e.symm.prod_comp (fun i ↦ fourier (ξ i) (y (e i)))
  exact image_equiv_invariance φ id T (fun _ ↦ rfl) (fun _ ↦ rfl) hmp (fun F c y ↦ by
    congr 1
    rw [trigPolyMap_apply, Finset.sum_image (fun _ _ _ _ h ↦ φ.injective h), trigPolyMap_apply]
    exact Finset.sum_congr rfl fun ξ _ ↦ by simp only [φ, Equiv.coe_fn_mk, id_eq, hmF]) S C

/-- Coordinate-bijection invariance of `UnitAddTorus.IsSidonSetWith`. -/
theorem isSidonSetWith_image_comp_equiv {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (e : d₁ ≃ d₂) (S : Set (d₁ → ℤ)) (C : ℝ) :
    IsSidonSetWith ((fun ξ : d₁ → ℤ ↦ ξ ∘ e.symm) '' S) C ↔ IsSidonSetWith S C :=
  (comp_equiv_inv e S C).1

/-- Coordinate-bijection invariance of `UnitAddTorus.IsSidonSet`. -/
theorem isSidonSet_image_comp_equiv {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (e : d₁ ≃ d₂) (S : Set (d₁ → ℤ)) :
    IsSidonSet ((fun ξ : d₁ → ℤ ↦ ξ ∘ e.symm) '' S) ↔ IsSidonSet S := by
  simp only [isSidonSet_iff, isSidonSetWith_image_comp_equiv]

/-- Coordinate-bijection invariance of `UnitAddTorus.IsLambdaSetWith`. -/
theorem isLambdaSetWith_image_comp_equiv {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (e : d₁ ≃ d₂) (p : ℝ) (S : Set (d₁ → ℤ)) (C : ℝ) :
    IsLambdaSetWith p ((fun ξ : d₁ → ℤ ↦ ξ ∘ e.symm) '' S) C ↔ IsLambdaSetWith p S C :=
  (comp_equiv_inv e S C).2 p

/-- Coordinate-bijection invariance of `UnitAddTorus.IsLambdaSet`. -/
theorem isLambdaSet_image_comp_equiv {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (e : d₁ ≃ d₂) (p : ℝ) (S : Set (d₁ → ℤ)) :
    IsLambdaSet p ((fun ξ : d₁ → ℤ ↦ ξ ∘ e.symm) '' S) ↔ IsLambdaSet p S := by
  simp only [isLambdaSet_iff, isLambdaSetWith_image_comp_equiv]

/-- Coordinate-bijection invariance of `UnitAddTorus.HasSubgaussianLambdaWith`. -/
theorem hasSubgaussianLambdaWith_image_comp_equiv {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (e : d₁ ≃ d₂) (S : Set (d₁ → ℤ)) (C : ℝ) :
    HasSubgaussianLambdaWith ((fun ξ : d₁ → ℤ ↦ ξ ∘ e.symm) '' S) C ↔
      HasSubgaussianLambdaWith S C := by
  simp only [hasSubgaussianLambdaWith_iff, isLambdaSetWith_image_comp_equiv]

/-- Coordinate-bijection invariance of `UnitAddTorus.HasSubgaussianLambda`. -/
theorem hasSubgaussianLambda_image_comp_equiv {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (e : d₁ ≃ d₂) (S : Set (d₁ → ℤ)) :
    HasSubgaussianLambda ((fun ξ : d₁ → ℤ ↦ ξ ∘ e.symm) '' S) ↔ HasSubgaussianLambda S := by
  simp only [hasSubgaussianLambda_iff, hasSubgaussianLambdaWith_image_comp_equiv]

/-! #### Minkowski finite-union closure for subgaussian $\Lambda(p)$ sets -/

/-- Binary union closure for `UnitAddTorus.HasSubgaussianLambdaWith` via Minkowski's $L^p$
triangle inequality and Parseval monotonicity. -/
theorem HasSubgaussianLambdaWith.union {S₁ S₂ : Set (d → ℤ)} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (h₁ : HasSubgaussianLambdaWith S₁ C₁)
    (hC₂ : 0 ≤ C₂) (h₂ : HasSubgaussianLambdaWith S₂ C₂) :
    HasSubgaussianLambdaWith (S₁ ∪ S₂) (C₁ + C₂) := by
  classical
  intro p hp F hF c
  let F₁ := F.filter (· ∈ S₁); let F₂ := F.filter (fun ξ ↦ ξ ∉ S₁)
  have hF₁ : (F₁ : Set (d → ℤ)) ⊆ S₁ := fun _ h ↦ (Finset.mem_filter.1 h).2
  have hF₂ : (F₂ : Set (d → ℤ)) ⊆ S₂ := fun _ h ↦
    (Set.mem_union _ _ _ |>.1 (hF (Finset.mem_filter.1 h).1)).resolve_left (Finset.mem_filter.1 h).2
  have hsplit : trigPolyMap F c = trigPolyMap F₁ c + trigPolyMap F₂ c := by
    ext x; simp only [trigPolyMap_apply, ContinuousMap.add_apply]
    exact (Finset.sum_filter_add_sum_filter_not F (· ∈ S₁) (fun ξ ↦ c ξ * mFourier ξ x)).symm
  have hl2_le (G : Finset (d → ℤ)) (hG : G ⊆ F) :
      torusLpNorm 2 (trigPolyMap G c) ≤ torusLpNorm 2 (trigPolyMap F c) := by
    rw [torusLpNorm_two_trigPolyMap, torusLpNorm_two_trigPolyMap]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hG fun _ _ _ ↦ sq_nonneg _)
  calc torusLpNorm p (trigPolyMap F c)
        = torusLpNorm p (trigPolyMap F₁ c + trigPolyMap F₂ c) := by rw [hsplit]
    _ ≤ torusLpNorm p (trigPolyMap F₁ c) + torusLpNorm p (trigPolyMap F₂ c) :=
        torusLpNorm_add_le_continuous (by linarith) _ _
    _ ≤ C₁ * Real.sqrt p * torusLpNorm 2 (trigPolyMap F₁ c) +
          C₂ * Real.sqrt p * torusLpNorm 2 (trigPolyMap F₂ c) :=
        add_le_add (h₁ p hp F₁ hF₁ c) (h₂ p hp F₂ hF₂ c)
    _ ≤ C₁ * Real.sqrt p * torusLpNorm 2 (trigPolyMap F c) +
          C₂ * Real.sqrt p * torusLpNorm 2 (trigPolyMap F c) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (hl2_le F₁ (Finset.filter_subset _ _))
            (mul_nonneg hC₁ (Real.sqrt_nonneg p)))
          (mul_le_mul_of_nonneg_left (hl2_le F₂ (Finset.filter_subset _ _))
            (mul_nonneg hC₂ (Real.sqrt_nonneg p)))
    _ = (C₁ + C₂) * Real.sqrt p * torusLpNorm 2 (trigPolyMap F c) := by ring

/-- Binary union closure for `UnitAddTorus.HasSubgaussianLambda`. -/
theorem HasSubgaussianLambda.union {S₁ S₂ : Set (d → ℤ)}
    (h₁ : HasSubgaussianLambda S₁) (h₂ : HasSubgaussianLambda S₂) :
    HasSubgaussianLambda (S₁ ∪ S₂) :=
  let ⟨C₁, hC₁, h₁'⟩ := h₁; let ⟨C₂, hC₂, h₂'⟩ := h₂
  ⟨C₁ + C₂, add_nonneg hC₁ hC₂, h₁'.union hC₁ hC₂ h₂'⟩

/-- Finite indexed union closure for `UnitAddTorus.HasSubgaussianLambda`. -/
theorem HasSubgaussianLambda.biUnion {ι : Type*} {t : Set ι} (ht : t.Finite)
    {S : ι → Set (d → ℤ)} (hS : ∀ i ∈ t, HasSubgaussianLambda (S i)) :
    HasSubgaussianLambda (⋃ i ∈ t, S i) := by
  induction t, ht using Set.Finite.induction_on with
  | empty => simpa using hasSubgaussianLambda_empty
  | @insert i s hi hs ih =>
    simpa only [Set.biUnion_insert] using
      (hS i (Set.mem_insert i s)).union (ih fun j hj ↦ hS j (Set.mem_insert_of_mem i hj))

/-- Finite-type indexed union closure for `UnitAddTorus.HasSubgaussianLambda`. -/
theorem HasSubgaussianLambda.iUnion {ι : Type*} [Finite ι] {S : ι → Set (d → ℤ)}
    (hS : ∀ i, HasSubgaussianLambda (S i)) : HasSubgaussianLambda (Set.iUnion S) := by
  simpa using HasSubgaussianLambda.biUnion Set.finite_univ (fun i _ ↦ hS i)

end Predicates

end UnitAddTorus
