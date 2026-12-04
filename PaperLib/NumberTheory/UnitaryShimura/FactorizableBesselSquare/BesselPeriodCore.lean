module

public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Global Automorphic Bessel Periods, Petersson Norms, and $L^2$ Kernel Foundations

This module establishes the measure-theoretic and Hilbert-space foundations of global automorphic
Bessel / Gross--Prasad restriction periods, Petersson inner products, $L^2$-restriction
Cauchy--Schwarz inequalities, Fubini double-integral kernel representations, scale-invariant
normalized period ratios, and concrete Fourier-character evaluations on `AddCircle (1 : ℝ)` under
standard Lean axioms:

1. **Global Bessel / Gross--Prasad Period and Modulus Square**:
   For a measure space `(X_H, μ_H)`, an ambient type `X_G`, and a diagonal restriction map
   `ι : X_H → X_G`, we define `besselPeriod ι μ_H φ_V φ_W = ∫ x : X_H, φ_V (ι x) * φ_W x ∂μ_H`
   and `besselPeriodSquare ι μ_H φ_V φ_W = ‖besselPeriod ι μ_H φ_V φ_W‖ ^ 2`. We prove
   `ℂ`-bilinearity, complex-conjugation symmetry, right-translation invariance under
   measure-preserving equivalences, `besselPeriod * conj besselPeriod = (besselPeriodSquare : ℂ)`,
   nonnegativity, and strict positivity criteria.
2. **Global Petersson Inner Product and $L^2$-Norm Square**:
   We define `peterssonInner μ f₁ f₂ = ∫ x, conj (f₁ x) * f₂ x ∂μ` and
   `peterssonNormSq μ f = ∫ x, ‖f x‖ ^ 2 ∂μ`, proving conjugate-symmetry, sesquilinearity, and
   `peterssonInner μ f f = (peterssonNormSq μ f : ℂ)`.
3. **Cauchy--Schwarz $L^2$-Restriction Bound and Double-Integral Kernel**:
   Using `Lp ℝ 2 μ_H`, we prove Bochner integrability and the $L^2$-restriction Cauchy--Schwarz
   inequality `besselPeriodSquare ≤ (∫ ‖φ_V ∘ ι‖²) * (∫ ‖φ_W‖²)` for `MemLp · 2 μ_H` forms,
   together with both the iterated and `μ_H.prod μ_H` double-integral kernel formulas for
   `(besselPeriodSquare : ℂ)`.
4. **Scale-Invariant Normalized Petersson-Quotient Bessel Ratio and Concrete `AddCircle (1 : ℝ)`
   Witnesses**:
   We define `normalizedBesselRatio ι μ_H μ_G φ_V φ_W`, establish nonnegativity and invariance
   under nonzero scalar homotheties `(c₁ • φ_V, c₂ • φ_W)`, and evaluate all periods and
   Petersson norms explicitly on continuous character modes `unitAddCircleChar m` on
   `AddCircle (1 : ℝ)` (`besselPeriodSquare = 1 > 0` for `(m, -m)` and `0` for `m₁ + m₂ ≠ 0`).

## Main declarations

* `UnitaryShimura.FactorizableBesselSquare.GlobalPositivity.besselPeriod`,
  `UnitaryShimura.FactorizableBesselSquare.GlobalPositivity.besselPeriodSquare`,
  `UnitaryShimura.FactorizableBesselSquare.GlobalPositivity.peterssonInner`,
  `UnitaryShimura.FactorizableBesselSquare.GlobalPositivity.peterssonNormSq`,
  `UnitaryShimura.FactorizableBesselSquare.GlobalPositivity.normalizedBesselRatio`.
* `GlobalPositivity.besselPeriodSquare_le_mul_integral_norm_sq`,
  `GlobalPositivity.besselPeriodSquare_eq_double_integral`,
  `GlobalPositivity.besselPeriodSquare_eq_prod_integral`,
  `GlobalPositivity.normalizedBesselRatio_smul`.
* `GlobalPositivity.unitAddCircleChar`,
  `GlobalPositivity.besselPeriodSquare_unitAddCircleChar_neg`,
  `GlobalPositivity.besselPeriod_unitAddCircleChar_of_add_ne_zero`.

## References

* A. Ichino and T. Ikeda, *On the periods of automorphic forms on special orthogonal groups and
  the Gross--Prasad conjecture*, Geom. Funct. Anal. **19** (2010), 1378--1425, Sections 1--2.
* R. N. Harris, *The refined Gross--Prasad conjecture for unitary groups*, Int. Math. Res. Not.
  **2014** (2014), 303--389, Conjecture 1.3 and Section 4.
-/

@[expose] public section
noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

/-! ### 1. Global Bessel / Gross--Prasad Automorphic Period and Modulus Square -/

namespace UnitaryShimura.FactorizableBesselSquare.GlobalPositivity

variable {X_H X_G : Type*} [MeasurableSpace X_H]

/-- The global Bessel / Gross--Prasad restriction period integral
`𝒫_Bessel(ι, μ_H, φ_V, φ_W) = ∫ x : X_H, φ_V (ι x) * φ_W x ∂μ_H`
pairing an automorphic form `φ_V : X_G → ℂ` restricted along `ι : X_H → X_G` against an
automorphic form `φ_W : X_H → ℂ` with respect to `μ_H`. -/
def besselPeriod (ι : X_H → X_G) (μ_H : Measure X_H)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) : ℂ :=
  ∫ x : X_H, φ_V (ι x) * φ_W x ∂μ_H

/-- The global Bessel period modulus square
`ℬ_sq(ι, μ_H, φ_V, φ_W) = ‖𝒫_Bessel(ι, μ_H, φ_V, φ_W)‖ ^ 2 ∈ ℝ`. -/
def besselPeriodSquare (ι : X_H → X_G) (μ_H : Measure X_H)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) : ℝ :=
  ‖besselPeriod ι μ_H φ_V φ_W‖ ^ 2

/-- Explicit integral unfolding of `besselPeriod`. -/
theorem besselPeriod_def (ι : X_H → X_G) (μ_H : Measure X_H)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    besselPeriod ι μ_H φ_V φ_W = ∫ x : X_H, φ_V (ι x) * φ_W x ∂μ_H :=
  rfl

/-- Explicit norm-square unfolding of `besselPeriodSquare`. -/
theorem besselPeriodSquare_def (ι : X_H → X_G) (μ_H : Measure X_H)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    besselPeriodSquare ι μ_H φ_V φ_W = ‖besselPeriod ι μ_H φ_V φ_W‖ ^ 2 :=
  rfl

/-- Vanishing of `besselPeriod` when the ambient automorphic form `φ_V` is zero. -/
@[simp]
theorem besselPeriod_zero_left (ι : X_H → X_G) (μ_H : Measure X_H) (φ_W : X_H → ℂ) :
    besselPeriod ι μ_H 0 φ_W = 0 := by
  simp [besselPeriod]

/-- Vanishing of `besselPeriod` when the subgroup automorphic form `φ_W` is zero. -/
@[simp]
theorem besselPeriod_zero_right (ι : X_H → X_G) (μ_H : Measure X_H) (φ_V : X_G → ℂ) :
    besselPeriod ι μ_H φ_V 0 = 0 := by
  simp [besselPeriod]

/-- Vanishing of `besselPeriod` against the zero measure on `X_H`. -/
@[simp]
theorem besselPeriod_measure_zero (ι : X_H → X_G) (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    besselPeriod ι (0 : Measure X_H) φ_V φ_W = 0 := by
  simp [besselPeriod]

/-- Negation in the first automorphic argument of `besselPeriod`. -/
@[simp]
theorem besselPeriod_neg_left (ι : X_H → X_G) (μ_H : Measure X_H)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    besselPeriod ι μ_H (-φ_V) φ_W = -besselPeriod ι μ_H φ_V φ_W := by
  simp only [besselPeriod, Pi.neg_apply, neg_mul]
  exact integral_neg (fun x ↦ φ_V (ι x) * φ_W x)

/-- Negation in the second automorphic argument of `besselPeriod`. -/
@[simp]
theorem besselPeriod_neg_right (ι : X_H → X_G) (μ_H : Measure X_H)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    besselPeriod ι μ_H φ_V (-φ_W) = -besselPeriod ι μ_H φ_V φ_W := by
  simp only [besselPeriod, Pi.neg_apply, mul_neg]
  exact integral_neg (fun x ↦ φ_V (ι x) * φ_W x)

/-- Complex-scalar homogeneity of `besselPeriod` in the first automorphic form `φ_V`. -/
@[simp]
theorem besselPeriod_smul_left (ι : X_H → X_G) (μ_H : Measure X_H)
    (c : ℂ) (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    besselPeriod ι μ_H (c • φ_V) φ_W = c * besselPeriod ι μ_H φ_V φ_W := by
  simp only [besselPeriod, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c (fun x ↦ φ_V (ι x) * φ_W x)

/-- Complex-scalar homogeneity of `besselPeriod` in the second automorphic form `φ_W`. -/
@[simp]
theorem besselPeriod_smul_right (ι : X_H → X_G) (μ_H : Measure X_H)
    (c : ℂ) (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    besselPeriod ι μ_H φ_V (c • φ_W) = c * besselPeriod ι μ_H φ_V φ_W := by
  have hfun : (fun x ↦ φ_V (ι x) * (c * φ_W x)) = fun x ↦ c * (φ_V (ι x) * φ_W x) := by
    ext x
    ring
  simp only [besselPeriod, Pi.smul_apply, smul_eq_mul, hfun]
  exact integral_const_mul c (fun x ↦ φ_V (ι x) * φ_W x)

/-- Pointwise constant-multiple form of `besselPeriod_smul_left`. -/
theorem besselPeriod_const_mul_left (ι : X_H → X_G) (μ_H : Measure X_H)
    (c : ℂ) (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    besselPeriod ι μ_H (fun g ↦ c * φ_V g) φ_W = c * besselPeriod ι μ_H φ_V φ_W :=
  besselPeriod_smul_left ι μ_H c φ_V φ_W

/-- Pointwise constant-multiple form of `besselPeriod_smul_right`. -/
theorem besselPeriod_const_mul_right (ι : X_H → X_G) (μ_H : Measure X_H)
    (c : ℂ) (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    besselPeriod ι μ_H φ_V (fun x ↦ c * φ_W x) = c * besselPeriod ι μ_H φ_V φ_W :=
  besselPeriod_smul_right ι μ_H c φ_V φ_W

/-- Additivity of `besselPeriod` in the ambient automorphic form `φ_V` under integrability of
the restricted products. -/
theorem besselPeriod_add_left {ι : X_H → X_G} {μ_H : Measure X_H}
    {φ_V₁ φ_V₂ : X_G → ℂ} {φ_W : X_H → ℂ}
    (h₁ : Integrable (fun x ↦ φ_V₁ (ι x) * φ_W x) μ_H)
    (h₂ : Integrable (fun x ↦ φ_V₂ (ι x) * φ_W x) μ_H) :
    besselPeriod ι μ_H (φ_V₁ + φ_V₂) φ_W =
      besselPeriod ι μ_H φ_V₁ φ_W + besselPeriod ι μ_H φ_V₂ φ_W := by
  simp only [besselPeriod, Pi.add_apply, add_mul]
  exact integral_add h₁ h₂

/-- Additivity of `besselPeriod` in the subgroup automorphic form `φ_W` under integrability of
the restricted products. -/
theorem besselPeriod_add_right {ι : X_H → X_G} {μ_H : Measure X_H}
    {φ_V : X_G → ℂ} {φ_W₁ φ_W₂ : X_H → ℂ}
    (h₁ : Integrable (fun x ↦ φ_V (ι x) * φ_W₁ x) μ_H)
    (h₂ : Integrable (fun x ↦ φ_V (ι x) * φ_W₂ x) μ_H) :
    besselPeriod ι μ_H φ_V (φ_W₁ + φ_W₂) =
      besselPeriod ι μ_H φ_V φ_W₁ + besselPeriod ι μ_H φ_V φ_W₂ := by
  simp only [besselPeriod, Pi.add_apply, mul_add]
  exact integral_add h₁ h₂

/-- Subtraction linearity of `besselPeriod` in the ambient automorphic form `φ_V`. -/
theorem besselPeriod_sub_left {ι : X_H → X_G} {μ_H : Measure X_H}
    {φ_V₁ φ_V₂ : X_G → ℂ} {φ_W : X_H → ℂ}
    (h₁ : Integrable (fun x ↦ φ_V₁ (ι x) * φ_W x) μ_H)
    (h₂ : Integrable (fun x ↦ φ_V₂ (ι x) * φ_W x) μ_H) :
    besselPeriod ι μ_H (φ_V₁ - φ_V₂) φ_W =
      besselPeriod ι μ_H φ_V₁ φ_W - besselPeriod ι μ_H φ_V₂ φ_W := by
  simp only [besselPeriod, Pi.sub_apply, sub_mul]
  exact integral_sub h₁ h₂

/-- Subtraction linearity of `besselPeriod` in the subgroup automorphic form `φ_W`. -/
theorem besselPeriod_sub_right {ι : X_H → X_G} {μ_H : Measure X_H}
    {φ_V : X_G → ℂ} {φ_W₁ φ_W₂ : X_H → ℂ}
    (h₁ : Integrable (fun x ↦ φ_V (ι x) * φ_W₁ x) μ_H)
    (h₂ : Integrable (fun x ↦ φ_V (ι x) * φ_W₂ x) μ_H) :
    besselPeriod ι μ_H φ_V (φ_W₁ - φ_W₂) =
      besselPeriod ι μ_H φ_V φ_W₁ - besselPeriod ι μ_H φ_V φ_W₂ := by
  simp only [besselPeriod, Pi.sub_apply, mul_sub]
  exact integral_sub h₁ h₂

/-- Almost-everywhere congruence invariance of `besselPeriod` along `μ_H`. -/
theorem besselPeriod_congr_ae {ι : X_H → X_G} {μ_H : Measure X_H}
    {φ_V₁ φ_V₂ : X_G → ℂ} {φ_W₁ φ_W₂ : X_H → ℂ}
    (hV : (fun x ↦ φ_V₁ (ι x)) =ᵐ[μ_H] fun x ↦ φ_V₂ (ι x))
    (hW : φ_W₁ =ᵐ[μ_H] φ_W₂) :
    besselPeriod ι μ_H φ_V₁ φ_W₁ = besselPeriod ι μ_H φ_V₂ φ_W₂ := by
  unfold besselPeriod
  exact integral_congr_ae (hV.mul hW)

/-- Complex-conjugation identity for the global Bessel period:
`𝒫_Bessel(ι, μ_H, conj φ_V, conj φ_W) = conj 𝒫_Bessel(ι, μ_H, φ_V, φ_W)`. -/
theorem besselPeriod_conj (ι : X_H → X_G) (μ_H : Measure X_H)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    besselPeriod ι μ_H (fun g ↦ conj (φ_V g)) (fun x ↦ conj (φ_W x)) =
      conj (besselPeriod ι μ_H φ_V φ_W) := by
  unfold besselPeriod
  have hmul : (fun x ↦ conj (φ_V (ι x)) * conj (φ_W x)) =
      fun x ↦ conj (φ_V (ι x) * φ_W x) := by
    ext x
    exact (map_mul (starRingEnd ℂ) (φ_V (ι x)) (φ_W x)).symm
  rw [hmul]
  exact integral_conj

/-- Invariance of `besselPeriod` under a measure-preserving measurable equivalence `e_H` on `X_H`
intertwined with a map `τ_G : X_G → X_G` along `ι` (modeling right translation by `h ∈ H(𝔸_F)`
on Tamagawa quotients). -/
theorem besselPeriod_comp_measurePreserving {ι : X_H → X_G} {μ_H : Measure X_H}
    (e_H : X_H ≃ᵐ X_H) (τ_G : X_G → X_G)
    (hmp : MeasurePreserving e_H μ_H μ_H)
    (h_inter : ∀ x : X_H, ι (e_H x) = τ_G (ι x))
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    besselPeriod ι μ_H (fun g ↦ φ_V (τ_G g)) (fun x ↦ φ_W (e_H x)) =
      besselPeriod ι μ_H φ_V φ_W := by
  unfold besselPeriod
  have hfun : (fun x : X_H ↦ φ_V (τ_G (ι x)) * φ_W (e_H x)) =
      fun x : X_H ↦ (fun y : X_H ↦ φ_V (ι y) * φ_W y) (e_H x) := by
    ext x
    rw [← h_inter x]
  rw [hfun]
  exact hmp.integral_comp' (fun y : X_H ↦ φ_V (ι y) * φ_W y)

/-- Fundamental complex modulus-square factorization:
`𝒫_Bessel * conj 𝒫_Bessel = (ℬ_sq : ℂ)`. -/
theorem besselPeriod_mul_conj_eq_besselPeriodSquare (ι : X_H → X_G) (μ_H : Measure X_H)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    besselPeriod ι μ_H φ_V φ_W * conj (besselPeriod ι μ_H φ_V φ_W) =
      (besselPeriodSquare ι μ_H φ_V φ_W : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rfl

/-- Commuted complex modulus-square identity `conj 𝒫_Bessel * 𝒫_Bessel = (ℬ_sq : ℂ)`. -/
theorem conj_mul_besselPeriod_eq_besselPeriodSquare (ι : X_H → X_G) (μ_H : Measure X_H)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    conj (besselPeriod ι μ_H φ_V φ_W) * besselPeriod ι μ_H φ_V φ_W =
      (besselPeriodSquare ι μ_H φ_V φ_W : ℂ) := by
  rw [mul_comm]
  exact besselPeriod_mul_conj_eq_besselPeriodSquare ι μ_H φ_V φ_W

/-- Unconditional nonnegativity of the global Bessel period square `0 ≤ ℬ_sq`. -/
theorem besselPeriodSquare_nonneg (ι : X_H → X_G) (μ_H : Measure X_H)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    0 ≤ besselPeriodSquare ι μ_H φ_V φ_W :=
  sq_nonneg ‖besselPeriod ι μ_H φ_V φ_W‖

/-- Vanishing of `besselPeriodSquare` when `φ_V = 0`. -/
@[simp]
theorem besselPeriodSquare_zero_left (ι : X_H → X_G) (μ_H : Measure X_H) (φ_W : X_H → ℂ) :
    besselPeriodSquare ι μ_H 0 φ_W = 0 := by
  simp [besselPeriodSquare]

/-- Vanishing of `besselPeriodSquare` when `φ_W = 0`. -/
@[simp]
theorem besselPeriodSquare_zero_right (ι : X_H → X_G) (μ_H : Measure X_H) (φ_V : X_G → ℂ) :
    besselPeriodSquare ι μ_H φ_V 0 = 0 := by
  simp [besselPeriodSquare]

/-- Vanishing of `besselPeriodSquare` against the zero measure. -/
@[simp]
theorem besselPeriodSquare_measure_zero (ι : X_H → X_G) (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    besselPeriodSquare ι (0 : Measure X_H) φ_V φ_W = 0 := by
  simp [besselPeriodSquare]

/-- Negation invariance of `besselPeriodSquare` in the first automorphic form. -/
@[simp]
theorem besselPeriodSquare_neg_left (ι : X_H → X_G) (μ_H : Measure X_H)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    besselPeriodSquare ι μ_H (-φ_V) φ_W = besselPeriodSquare ι μ_H φ_V φ_W := by
  simp [besselPeriodSquare]

/-- Negation invariance of `besselPeriodSquare` in the second automorphic form. -/
@[simp]
theorem besselPeriodSquare_neg_right (ι : X_H → X_G) (μ_H : Measure X_H)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    besselPeriodSquare ι μ_H φ_V (-φ_W) = besselPeriodSquare ι μ_H φ_V φ_W := by
  simp [besselPeriodSquare]

/-- The global Bessel period square vanishes if and only if the Bessel period vanishes. -/
theorem besselPeriodSquare_eq_zero_iff (ι : X_H → X_G) (μ_H : Measure X_H)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    besselPeriodSquare ι μ_H φ_V φ_W = 0 ↔ besselPeriod ι μ_H φ_V φ_W = 0 := by
  rw [besselPeriodSquare, sq_eq_zero_iff, norm_eq_zero]

/-- Strict positivity criterion: `0 < ℬ_sq ↔ 𝒫_Bessel ≠ 0`. -/
theorem besselPeriodSquare_pos_iff (ι : X_H → X_G) (μ_H : Measure X_H)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    0 < besselPeriodSquare ι μ_H φ_V φ_W ↔ besselPeriod ι μ_H φ_V φ_W ≠ 0 := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hne⟩
    exact (besselPeriodSquare_eq_zero_iff ι μ_H φ_V φ_W).not.mp hne.symm
  · intro hne
    refine ⟨besselPeriodSquare_nonneg ι μ_H φ_V φ_W, ?_⟩
    exact Ne.symm ((besselPeriodSquare_eq_zero_iff ι μ_H φ_V φ_W).not.mpr hne)

/-- Quadratic scaling of `besselPeriodSquare` under scalar multiplication of `φ_V`. -/
@[simp]
theorem besselPeriodSquare_smul_left (ι : X_H → X_G) (μ_H : Measure X_H)
    (c : ℂ) (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    besselPeriodSquare ι μ_H (c • φ_V) φ_W =
      ‖c‖ ^ 2 * besselPeriodSquare ι μ_H φ_V φ_W := by
  rw [besselPeriodSquare, besselPeriod_smul_left, norm_mul, mul_pow]
  rfl

/-- Quadratic scaling of `besselPeriodSquare` under scalar multiplication of `φ_W`. -/
@[simp]
theorem besselPeriodSquare_smul_right (ι : X_H → X_G) (μ_H : Measure X_H)
    (c : ℂ) (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    besselPeriodSquare ι μ_H φ_V (c • φ_W) =
      ‖c‖ ^ 2 * besselPeriodSquare ι μ_H φ_V φ_W := by
  rw [besselPeriodSquare, besselPeriod_smul_right, norm_mul, mul_pow]
  rfl

/-- Invariance of `besselPeriodSquare` under simultaneous complex conjugation of `(φ_V, φ_W)`. -/
@[simp]
theorem besselPeriodSquare_conj (ι : X_H → X_G) (μ_H : Measure X_H)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    besselPeriodSquare ι μ_H (fun g ↦ conj (φ_V g)) (fun x ↦ conj (φ_W x)) =
      besselPeriodSquare ι μ_H φ_V φ_W := by
  rw [besselPeriodSquare, besselPeriod_conj, RCLike.norm_conj]
  rfl

/-- Invariance of `besselPeriodSquare` under intertwined measure-preserving right translations. -/
theorem besselPeriodSquare_comp_measurePreserving {ι : X_H → X_G} {μ_H : Measure X_H}
    (e_H : X_H ≃ᵐ X_H) (τ_G : X_G → X_G)
    (hmp : MeasurePreserving e_H μ_H μ_H)
    (h_inter : ∀ x : X_H, ι (e_H x) = τ_G (ι x))
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    besselPeriodSquare ι μ_H (fun g ↦ φ_V (τ_G g)) (fun x ↦ φ_W (e_H x)) =
      besselPeriodSquare ι μ_H φ_V φ_W := by
  rw [besselPeriodSquare, besselPeriod_comp_measurePreserving e_H τ_G hmp h_inter]
  rfl

end UnitaryShimura.FactorizableBesselSquare.GlobalPositivity

/-! ### 2. Global Petersson Inner Product and $L^2$-Norm Square -/

namespace UnitaryShimura.FactorizableBesselSquare.GlobalPositivity

variable {X : Type*} [MeasurableSpace X]

/-- The global Petersson sesquilinear inner product
`⟨f₁, f₂⟩_{Pet, μ} = ∫ x : X, conj (f₁ x) * f₂ x ∂μ`
(conjugate-linear in `f₁` and `ℂ`-linear in `f₂`, matching Mathlib's `InnerProductSpace ℂ`
convention). -/
def peterssonInner (μ : Measure X) (f₁ f₂ : X → ℂ) : ℂ :=
  ∫ x : X, conj (f₁ x) * f₂ x ∂μ

/-- The global Petersson $L^2$-norm square
`‖f‖_{Pet, μ}^2 = ∫ x : X, ‖f x‖ ^ 2 ∂μ ∈ ℝ`. -/
def peterssonNormSq (μ : Measure X) (f : X → ℂ) : ℝ :=
  ∫ x : X, ‖f x‖ ^ 2 ∂μ

/-- Explicit integral unfolding of `peterssonInner`. -/
theorem peterssonInner_def (μ : Measure X) (f₁ f₂ : X → ℂ) :
    peterssonInner μ f₁ f₂ = ∫ x : X, conj (f₁ x) * f₂ x ∂μ :=
  rfl

/-- Explicit integral unfolding of `peterssonNormSq`. -/
theorem peterssonNormSq_def (μ : Measure X) (f : X → ℂ) :
    peterssonNormSq μ f = ∫ x : X, ‖f x‖ ^ 2 ∂μ :=
  rfl

/-- Vanishing of `peterssonInner` when the left argument is zero. -/
@[simp]
theorem peterssonInner_zero_left (μ : Measure X) (f₂ : X → ℂ) :
    peterssonInner μ 0 f₂ = 0 := by
  simp [peterssonInner]

/-- Vanishing of `peterssonInner` when the right argument is zero. -/
@[simp]
theorem peterssonInner_zero_right (μ : Measure X) (f₁ : X → ℂ) :
    peterssonInner μ f₁ 0 = 0 := by
  simp [peterssonInner]

/-- Vanishing of `peterssonInner` on the zero measure. -/
@[simp]
theorem peterssonInner_measure_zero (f₁ f₂ : X → ℂ) :
    peterssonInner (0 : Measure X) f₁ f₂ = 0 := by
  simp [peterssonInner]

/-- Negation in the left argument of `peterssonInner`. -/
@[simp]
theorem peterssonInner_neg_left (μ : Measure X) (f₁ f₂ : X → ℂ) :
    peterssonInner μ (-f₁) f₂ = -peterssonInner μ f₁ f₂ := by
  simp only [peterssonInner, Pi.neg_apply, map_neg, neg_mul]
  exact integral_neg (fun x ↦ conj (f₁ x) * f₂ x)

/-- Negation in the right argument of `peterssonInner`. -/
@[simp]
theorem peterssonInner_neg_right (μ : Measure X) (f₁ f₂ : X → ℂ) :
    peterssonInner μ f₁ (-f₂) = -peterssonInner μ f₁ f₂ := by
  simp only [peterssonInner, Pi.neg_apply, mul_neg]
  exact integral_neg (fun x ↦ conj (f₁ x) * f₂ x)

/-- Hermitian conjugate-symmetry of `peterssonInner`:
`⟨f₂, f₁⟩_{Pet, μ} = conj ⟨f₁, f₂⟩_{Pet, μ}`. -/
theorem peterssonInner_conj_symm (μ : Measure X) (f₁ f₂ : X → ℂ) :
    peterssonInner μ f₂ f₁ = conj (peterssonInner μ f₁ f₂) := by
  unfold peterssonInner
  have hfun : (fun x ↦ conj (f₂ x) * f₁ x) = fun x ↦ conj (conj (f₁ x) * f₂ x) := by
    ext x
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  rw [hfun]
  exact integral_conj

/-- Conjugate-linearity of `peterssonInner` in its first argument. -/
@[simp]
theorem peterssonInner_smul_left (μ : Measure X) (c : ℂ) (f₁ f₂ : X → ℂ) :
    peterssonInner μ (c • f₁) f₂ = conj c * peterssonInner μ f₁ f₂ := by
  simp only [peterssonInner, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
  exact integral_const_mul (conj c) (fun x ↦ conj (f₁ x) * f₂ x)

/-- Complex-linearity of `peterssonInner` in its second argument. -/
@[simp]
theorem peterssonInner_smul_right (μ : Measure X) (c : ℂ) (f₁ f₂ : X → ℂ) :
    peterssonInner μ f₁ (c • f₂) = c * peterssonInner μ f₁ f₂ := by
  have hfun : (fun x ↦ conj (f₁ x) * (c * f₂ x)) = fun x ↦ c * (conj (f₁ x) * f₂ x) := by
    ext x
    ring
  simp only [peterssonInner, Pi.smul_apply, smul_eq_mul, hfun]
  exact integral_const_mul c (fun x ↦ conj (f₁ x) * f₂ x)

/-- Additivity of `peterssonInner` in its first argument. -/
theorem peterssonInner_add_left {μ : Measure X} {f₁ f₂ g : X → ℂ}
    (h₁ : Integrable (fun x ↦ conj (f₁ x) * g x) μ)
    (h₂ : Integrable (fun x ↦ conj (f₂ x) * g x) μ) :
    peterssonInner μ (f₁ + f₂) g = peterssonInner μ f₁ g + peterssonInner μ f₂ g := by
  simp only [peterssonInner, Pi.add_apply, map_add, add_mul]
  exact integral_add h₁ h₂

/-- Additivity of `peterssonInner` in its second argument. -/
theorem peterssonInner_add_right {μ : Measure X} {f g₁ g₂ : X → ℂ}
    (h₁ : Integrable (fun x ↦ conj (f x) * g₁ x) μ)
    (h₂ : Integrable (fun x ↦ conj (f x) * g₂ x) μ) :
    peterssonInner μ f (g₁ + g₂) = peterssonInner μ f g₁ + peterssonInner μ f g₂ := by
  simp only [peterssonInner, Pi.add_apply, mul_add]
  exact integral_add h₁ h₂

/-- Simultaneous complex conjugation reverses `peterssonInner`:
`⟨conj f₁, conj f₂⟩_{Pet, μ} = ⟨f₂, f₁⟩_{Pet, μ}`. -/
theorem peterssonInner_conj_both (μ : Measure X) (f₁ f₂ : X → ℂ) :
    peterssonInner μ (fun x ↦ conj (f₁ x)) (fun x ↦ conj (f₂ x)) =
      peterssonInner μ f₂ f₁ := by
  unfold peterssonInner
  congr 1
  ext x
  rw [RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

/-- Expressing `peterssonInner` as a diagonal `besselPeriod` along `id`. -/
theorem peterssonInner_eq_besselPeriod_id (μ : Measure X) (f₁ f₂ : X → ℂ) :
    peterssonInner μ f₁ f₂ = besselPeriod id μ (fun x ↦ conj (f₁ x)) f₂ :=
  rfl

/-- Self-pairing identity: `⟨f, f⟩_{Pet, μ} = (‖f‖_{Pet, μ}^2 : ℂ)` unconditionally. -/
theorem peterssonInner_self_eq_peterssonNormSq (μ : Measure X) (f : X → ℂ) :
    peterssonInner μ f f = (peterssonNormSq μ f : ℂ) := by
  unfold peterssonInner peterssonNormSq
  have hfun : (fun x : X ↦ conj (f x) * f x) = fun x : X ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    ext x
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hfun]
  exact integral_ofReal

/-- Imaginary part of `⟨f, f⟩_{Pet, μ}` vanishes identically. -/
@[scoped simp]
theorem peterssonInner_self_im_eq_zero (μ : Measure X) (f : X → ℂ) :
    (peterssonInner μ f f).im = 0 := by
  rw [peterssonInner_self_eq_peterssonNormSq]
  exact Complex.ofReal_im (peterssonNormSq μ f)

/-- Real part of `⟨f, f⟩_{Pet, μ}` recovers `peterssonNormSq μ f`. -/
@[scoped simp]
theorem peterssonInner_self_re_eq_peterssonNormSq (μ : Measure X) (f : X → ℂ) :
    (peterssonInner μ f f).re = peterssonNormSq μ f := by
  rw [peterssonInner_self_eq_peterssonNormSq]
  exact Complex.ofReal_re (peterssonNormSq μ f)

/-- Vanishing of `peterssonNormSq` on the zero function. -/
@[simp]
theorem peterssonNormSq_zero (μ : Measure X) :
    peterssonNormSq μ 0 = 0 := by
  simp [peterssonNormSq]

/-- Vanishing of `peterssonNormSq` on the zero measure. -/
@[simp]
theorem peterssonNormSq_measure_zero (f : X → ℂ) :
    peterssonNormSq (0 : Measure X) f = 0 := by
  simp [peterssonNormSq]

/-- Negation invariance of `peterssonNormSq`. -/
@[simp]
theorem peterssonNormSq_neg (μ : Measure X) (f : X → ℂ) :
    peterssonNormSq μ (-f) = peterssonNormSq μ f := by
  simp [peterssonNormSq]

/-- Unconditional nonnegativity of the Petersson $L^2$-norm square `0 ≤ ‖f‖_{Pet, μ}^2`. -/
theorem peterssonNormSq_nonneg (μ : Measure X) (f : X → ℂ) :
    0 ≤ peterssonNormSq μ f := by
  unfold peterssonNormSq
  exact integral_nonneg (fun x ↦ sq_nonneg ‖f x‖)

/-- Quadratic scaling of `peterssonNormSq` under complex scalar multiplication. -/
@[simp]
theorem peterssonNormSq_smul (μ : Measure X) (c : ℂ) (f : X → ℂ) :
    peterssonNormSq μ (c • f) = ‖c‖ ^ 2 * peterssonNormSq μ f := by
  unfold peterssonNormSq
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  exact integral_const_mul (‖c‖ ^ 2) (fun x ↦ ‖f x‖ ^ 2)

/-- Complex-conjugation invariance of `peterssonNormSq`. -/
@[simp]
theorem peterssonNormSq_conj (μ : Measure X) (f : X → ℂ) :
    peterssonNormSq μ (fun x ↦ conj (f x)) = peterssonNormSq μ f := by
  unfold peterssonNormSq
  simp only [RCLike.norm_conj]

end UnitaryShimura.FactorizableBesselSquare.GlobalPositivity

namespace UnitaryShimura.FactorizableBesselSquare.GlobalPositivity

/-- Expressing `besselPeriod` as a `peterssonInner` pairing on `X_H` against the conjugated
pullback `x ↦ conj (φ_V (ι x))`. -/
theorem besselPeriod_eq_peterssonInner_conj {X_H X_G : Type*} [MeasurableSpace X_H]
    (ι : X_H → X_G) (μ_H : Measure X_H) (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    besselPeriod ι μ_H φ_V φ_W =
      peterssonInner μ_H (fun x ↦ conj (φ_V (ι x))) φ_W := by
  unfold besselPeriod peterssonInner
  congr 1
  ext x
  rw [RingHomCompTriple.comp_apply, RingHom.id_apply]

/-! ### 3. Cauchy--Schwarz $L^2$-Restriction Bound and Fubini Double-Integral Kernel -/

private lemma integrable_norm_mul_of_memLp_two {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ := by
  let u : X →₂[μ] ℝ := hf.norm.toLp (fun x ↦ ‖f x‖)
  let v : X →₂[μ] ℝ := hg.norm.toLp (fun x ↦ ‖g x‖)
  have hu : u =ᵐ[μ] fun x ↦ ‖f x‖ := hf.norm.coeFn_toLp
  have hv : v =ᵐ[μ] fun x ↦ ‖g x‖ := hg.norm.coeFn_toLp
  have huv : Integrable (fun x ↦ inner ℝ (u x) (v x)) μ := L2.integrable_inner u v
  refine huv.congr ?_
  filter_upwards [hu, hv] with x hux hvx
  simp only [RCLike.inner_apply, conj_trivial, hux, hvx, mul_comm]

/-- Square-integrability of the restricted form `x ↦ φ_V (ι x)` and `φ_W` on `(X_H, μ_H)` implies
Bochner integrability of the Bessel period integrand `x ↦ φ_V (ι x) * φ_W x`. -/
theorem integrable_besselIntegrand_of_memLp {X_H X_G : Type*} [MeasurableSpace X_H]
    {ι : X_H → X_G} {μ_H : Measure X_H} {φ_V : X_G → ℂ} {φ_W : X_H → ℂ}
    (hV : MemLp (fun x ↦ φ_V (ι x)) 2 μ_H) (hW : MemLp φ_W 2 μ_H) :
    Integrable (fun x ↦ φ_V (ι x) * φ_W x) μ_H := by
  have hnorm : Integrable (fun x ↦ ‖φ_V (ι x)‖ * ‖φ_W x‖) μ_H :=
    integrable_norm_mul_of_memLp_two hV hW
  refine hnorm.mono' (hV.aestronglyMeasurable.mul hW.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall (fun x ↦ le_of_eq (norm_mul (φ_V (ι x)) (φ_W x)))

/-- Square-integrability of `f₁` and `f₂` on `(X, μ)` implies Bochner integrability of the
Petersson inner-product integrand `x ↦ conj (f₁ x) * f₂ x`. -/
theorem integrable_peterssonIntegrand_of_memLp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f₁ f₂ : X → ℂ} (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ) :
    Integrable (fun x ↦ conj (f₁ x) * f₂ x) μ := by
  have hnorm : Integrable (fun x ↦ ‖f₁ x‖ * ‖f₂ x‖) μ :=
    integrable_norm_mul_of_memLp_two hf₁ hf₂
  have hmeas : AEStronglyMeasurable (fun x ↦ conj (f₁ x)) μ :=
    Complex.continuous_conj.comp_aestronglyMeasurable hf₁.aestronglyMeasurable
  refine hnorm.mono' (hmeas.mul hf₂.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall (fun x ↦ ?_)
  rw [norm_mul, RCLike.norm_conj]

/-- **Cauchy--Schwarz / $L^2$-Restriction Bound for the Global Bessel Period**:
Whenever `x ↦ φ_V (ι x)` and `φ_W` belong to `MemLp · 2 μ_H`, the global Bessel period square
satisfies
`ℬ_sq(ι, μ_H, φ_V, φ_W) ≤ (∫ x, ‖φ_V (ι x)‖ ^ 2 ∂μ_H) * (∫ x, ‖φ_W x‖ ^ 2 ∂μ_H)`. -/
theorem besselPeriodSquare_le_mul_integral_norm_sq {X_H X_G : Type*} [MeasurableSpace X_H]
    {ι : X_H → X_G} {μ_H : Measure X_H} {φ_V : X_G → ℂ} {φ_W : X_H → ℂ}
    (hV : MemLp (fun x ↦ φ_V (ι x)) 2 μ_H) (hW : MemLp φ_W 2 μ_H) :
    besselPeriodSquare ι μ_H φ_V φ_W ≤
      (∫ x : X_H, ‖φ_V (ι x)‖ ^ 2 ∂μ_H) * (∫ x : X_H, ‖φ_W x‖ ^ 2 ∂μ_H) := by
  let u : X_H →₂[μ_H] ℝ := hV.norm.toLp (fun x ↦ ‖φ_V (ι x)‖)
  let v : X_H →₂[μ_H] ℝ := hW.norm.toLp (fun x ↦ ‖φ_W x‖)
  have hu_ae : u =ᵐ[μ_H] fun x ↦ ‖φ_V (ι x)‖ := hV.norm.coeFn_toLp
  have hv_ae : v =ᵐ[μ_H] fun x ↦ ‖φ_W x‖ := hW.norm.coeFn_toLp
  have h_inner_uv : inner ℝ u v = ∫ x : X_H, ‖φ_V (ι x)‖ * ‖φ_W x‖ ∂μ_H := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu_ae, hv_ae] with x hux hvx
    simp only [RCLike.inner_apply, conj_trivial, hux, hvx, mul_comm]
  have h_norm_u : ‖u‖ ^ 2 = ∫ x : X_H, ‖φ_V (ι x)‖ ^ 2 ∂μ_H := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu_ae] with x hux
    simp only [RCLike.inner_apply, conj_trivial, hux, sq]
  have h_norm_v : ‖v‖ ^ 2 = ∫ x : X_H, ‖φ_W x‖ ^ 2 ∂μ_H := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv_ae] with x hvx
    simp only [RCLike.inner_apply, conj_trivial, hvx, sq]
  have h_tri : ‖besselPeriod ι μ_H φ_V φ_W‖ ≤ ‖u‖ * ‖v‖ := by
    calc
      ‖besselPeriod ι μ_H φ_V φ_W‖
          ≤ ∫ x : X_H, ‖φ_V (ι x) * φ_W x‖ ∂μ_H :=
            norm_integral_le_integral_norm (fun x ↦ φ_V (ι x) * φ_W x)
      _ = ∫ x : X_H, ‖φ_V (ι x)‖ * ‖φ_W x‖ ∂μ_H := by
            simp_rw [norm_mul]
      _ = inner ℝ u v := h_inner_uv.symm
      _ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
  have h_sq : ‖besselPeriod ι μ_H φ_V φ_W‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg (besselPeriod ι μ_H φ_V φ_W)) h_tri 2
  calc
    besselPeriodSquare ι μ_H φ_V φ_W = ‖besselPeriod ι μ_H φ_V φ_W‖ ^ 2 := rfl
    _ ≤ (‖u‖ * ‖v‖) ^ 2 := h_sq
    _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := mul_pow ‖u‖ ‖v‖ 2
    _ = (∫ x : X_H, ‖φ_V (ι x)‖ ^ 2 ∂μ_H) * (∫ x : X_H, ‖φ_W x‖ ^ 2 ∂μ_H) := by
          rw [h_norm_u, h_norm_v]

/-- Petersson-norm form of the $L^2$-restriction Cauchy--Schwarz bound:
`ℬ_sq(ι, μ_H, φ_V, φ_W) ≤ ‖φ_V ∘ ι‖_{Pet, μ_H}^2 * ‖φ_W‖_{Pet, μ_H}^2`. -/
theorem besselPeriodSquare_le_mul_peterssonNormSq {X_H X_G : Type*} [MeasurableSpace X_H]
    {ι : X_H → X_G} {μ_H : Measure X_H} {φ_V : X_G → ℂ} {φ_W : X_H → ℂ}
    (hV : MemLp (fun x ↦ φ_V (ι x)) 2 μ_H) (hW : MemLp φ_W 2 μ_H) :
    besselPeriodSquare ι μ_H φ_V φ_W ≤
      peterssonNormSq μ_H (fun x ↦ φ_V (ι x)) * peterssonNormSq μ_H φ_W :=
  besselPeriodSquare_le_mul_integral_norm_sq hV hW

/-- Square-root Cauchy--Schwarz bound for the norm of `besselPeriod`. -/
theorem norm_besselPeriod_le_sqrt_mul_peterssonNormSq {X_H X_G : Type*} [MeasurableSpace X_H]
    {ι : X_H → X_G} {μ_H : Measure X_H} {φ_V : X_G → ℂ} {φ_W : X_H → ℂ}
    (hV : MemLp (fun x ↦ φ_V (ι x)) 2 μ_H) (hW : MemLp φ_W 2 μ_H) :
    ‖besselPeriod ι μ_H φ_V φ_W‖ ≤
      Real.sqrt (peterssonNormSq μ_H (fun x ↦ φ_V (ι x)) * peterssonNormSq μ_H φ_W) := by
  rw [← Real.sqrt_sq (norm_nonneg (besselPeriod ι μ_H φ_V φ_W))]
  exact Real.sqrt_le_sqrt (besselPeriodSquare_le_mul_peterssonNormSq hV hW)

/-- Cauchy--Schwarz inequality for the global Petersson inner product on `(X, μ)`:
`‖⟨f₁, f₂⟩_{Pet, μ}‖ ^ 2 ≤ ‖f₁‖_{Pet, μ}^2 * ‖f₂‖_{Pet, μ}^2`. -/
theorem norm_sq_peterssonInner_le_mul_peterssonNormSq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f₁ f₂ : X → ℂ} (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ) :
    ‖peterssonInner μ f₁ f₂‖ ^ 2 ≤ peterssonNormSq μ f₁ * peterssonNormSq μ f₂ := by
  have hconj : MemLp (fun x ↦ conj (f₁ x)) 2 μ := by
    change eLpNorm (conj f₁) 2 μ < ∞
    rw [eLpNorm_conj]
    exact hf₁
  rw [peterssonInner_eq_besselPeriod_id]
  have hcs := besselPeriodSquare_le_mul_peterssonNormSq
    (ι := id) (φ_V := fun x ↦ conj (f₁ x)) hconj hf₂
  simpa only [besselPeriodSquare, id_eq, peterssonNormSq_conj] using hcs

/-- **Iterated Double-Integral Kernel Representation of the Global Bessel Period Square**:
Unconditionally over any measure space `(X_H, μ_H)`,
`(ℬ_sq(ι, μ_H, φ_V, φ_W) : ℂ) = ∫ x₁, ∫ x₂, φ_V(ι x₁) conj(φ_V(ι x₂)) φ_W(x₁) conj(φ_W(x₂))`. -/
theorem besselPeriodSquare_eq_double_integral {X_H X_G : Type*} [MeasurableSpace X_H]
    (ι : X_H → X_G) (μ_H : Measure X_H) (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    (besselPeriodSquare ι μ_H φ_V φ_W : ℂ) =
      ∫ x₁ : X_H, ∫ x₂ : X_H,
        φ_V (ι x₁) * conj (φ_V (ι x₂)) * (φ_W x₁ * conj (φ_W x₂)) ∂μ_H ∂μ_H := by
  rw [← besselPeriod_mul_conj_eq_besselPeriodSquare]
  unfold besselPeriod
  have h_inner : ∀ x₁ : X_H,
      (∫ x₂ : X_H, φ_V (ι x₁) * conj (φ_V (ι x₂)) * (φ_W x₁ * conj (φ_W x₂)) ∂μ_H) =
        (φ_V (ι x₁) * φ_W x₁) * conj (∫ x₂ : X_H, φ_V (ι x₂) * φ_W x₂ ∂μ_H) := by
    intro x₁
    have h_rearr :
        (fun x₂ : X_H ↦ φ_V (ι x₁) * conj (φ_V (ι x₂)) * (φ_W x₁ * conj (φ_W x₂))) =
          fun x₂ : X_H ↦ (φ_V (ι x₁) * φ_W x₁) * conj (φ_V (ι x₂) * φ_W x₂) := by
      ext x₂
      rw [map_mul]
      ring
    rw [h_rearr, integral_const_mul, integral_conj]
  simp_rw [h_inner]
  rw [integral_mul_const]

/-- **Product-Measure Fubini Double-Integral Kernel Representation**:
On the product measure `μ_H.prod μ_H` for an `SFinite` measure `μ_H`, `(ℬ_sq : ℂ)` equals the
double integral of the rank-one hermitian kernel
`(x₁, x₂) ↦ φ_V(ι x₁) conj(φ_V(ι x₂)) φ_W(x₁) conj(φ_W(x₂))`. -/
theorem besselPeriodSquare_eq_prod_integral {X_H X_G : Type*} [MeasurableSpace X_H]
    (ι : X_H → X_G) (μ_H : Measure X_H) [SFinite μ_H] (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    (besselPeriodSquare ι μ_H φ_V φ_W : ℂ) =
      ∫ p : X_H × X_H,
        φ_V (ι p.1) * conj (φ_V (ι p.2)) * (φ_W p.1 * conj (φ_W p.2)) ∂(μ_H.prod μ_H) := by
  rw [← besselPeriod_mul_conj_eq_besselPeriodSquare]
  unfold besselPeriod
  let F : X_H → ℂ := fun x ↦ φ_V (ι x) * φ_W x
  let G : X_H → ℂ := fun x ↦ conj (φ_V (ι x) * φ_W x)
  have h_rearr :
      (fun p : X_H × X_H ↦
        φ_V (ι p.1) * conj (φ_V (ι p.2)) * (φ_W p.1 * conj (φ_W p.2))) =
      fun p : X_H × X_H ↦ F p.1 * G p.2 := by
    ext p
    dsimp [F, G]
    rw [map_mul]
    ring
  rw [h_rearr]
  rw [integral_prod_mul F G]
  dsimp [F, G]
  rw [integral_conj]

end UnitaryShimura.FactorizableBesselSquare.GlobalPositivity

/-! ### 4. Normalized Petersson-Quotient Bessel Ratio and Scale Invariance -/

namespace UnitaryShimura.FactorizableBesselSquare.GlobalPositivity

variable {X_H X_G : Type*} [MeasurableSpace X_H] [MeasurableSpace X_G]

/-- The scale-invariant global Ichino--Ikeda--Harris Bessel period ratio
`ℬ_sq(ι, μ_H, φ_V, φ_W) / (‖φ_V‖_{Pet, μ_G}^2 * ‖φ_W‖_{Pet, μ_H}^2) ∈ ℝ`. -/
def normalizedBesselRatio (ι : X_H → X_G) (μ_H : Measure X_H) (μ_G : Measure X_G)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) : ℝ :=
  besselPeriodSquare ι μ_H φ_V φ_W / (peterssonNormSq μ_G φ_V * peterssonNormSq μ_H φ_W)

/-- Explicit unfolding of `normalizedBesselRatio`. -/
theorem normalizedBesselRatio_def (ι : X_H → X_G) (μ_H : Measure X_H) (μ_G : Measure X_G)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    normalizedBesselRatio ι μ_H μ_G φ_V φ_W =
      besselPeriodSquare ι μ_H φ_V φ_W / (peterssonNormSq μ_G φ_V * peterssonNormSq μ_H φ_W) :=
  rfl

/-- Vanishing of `normalizedBesselRatio` when `φ_V = 0`. -/
@[simp]
theorem normalizedBesselRatio_zero_left (ι : X_H → X_G) (μ_H : Measure X_H)
    (μ_G : Measure X_G) (φ_W : X_H → ℂ) :
    normalizedBesselRatio ι μ_H μ_G 0 φ_W = 0 := by
  simp [normalizedBesselRatio]

/-- Vanishing of `normalizedBesselRatio` when `φ_W = 0`. -/
@[simp]
theorem normalizedBesselRatio_zero_right (ι : X_H → X_G) (μ_H : Measure X_H)
    (μ_G : Measure X_G) (φ_V : X_G → ℂ) :
    normalizedBesselRatio ι μ_H μ_G φ_V 0 = 0 := by
  simp [normalizedBesselRatio]

/-- Vanishing of `normalizedBesselRatio` when `μ_H = 0`. -/
@[simp]
theorem normalizedBesselRatio_measure_zero_left (ι : X_H → X_G) (μ_G : Measure X_G)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    normalizedBesselRatio ι (0 : Measure X_H) μ_G φ_V φ_W = 0 := by
  simp [normalizedBesselRatio]

/-- Unconditional nonnegativity of `normalizedBesselRatio`. -/
theorem normalizedBesselRatio_nonneg (ι : X_H → X_G) (μ_H : Measure X_H) (μ_G : Measure X_G)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    0 ≤ normalizedBesselRatio ι μ_H μ_G φ_V φ_W := by
  unfold normalizedBesselRatio
  exact div_nonneg (besselPeriodSquare_nonneg ι μ_H φ_V φ_W)
    (mul_nonneg (peterssonNormSq_nonneg μ_G φ_V) (peterssonNormSq_nonneg μ_H φ_W))

/-- Simultaneous complex-conjugation invariance of `normalizedBesselRatio`. -/
@[simp]
theorem normalizedBesselRatio_conj (ι : X_H → X_G) (μ_H : Measure X_H) (μ_G : Measure X_G)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    normalizedBesselRatio ι μ_H μ_G (fun g ↦ conj (φ_V g)) (fun x ↦ conj (φ_W x)) =
      normalizedBesselRatio ι μ_H μ_G φ_V φ_W := by
  simp [normalizedBesselRatio]

/-- Negation invariance of `normalizedBesselRatio` in `φ_V`. -/
@[simp]
theorem normalizedBesselRatio_neg_left (ι : X_H → X_G) (μ_H : Measure X_H) (μ_G : Measure X_G)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    normalizedBesselRatio ι μ_H μ_G (-φ_V) φ_W = normalizedBesselRatio ι μ_H μ_G φ_V φ_W := by
  simp [normalizedBesselRatio]

/-- Negation invariance of `normalizedBesselRatio` in `φ_W`. -/
@[simp]
theorem normalizedBesselRatio_neg_right (ι : X_H → X_G) (μ_H : Measure X_H) (μ_G : Measure X_G)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) :
    normalizedBesselRatio ι μ_H μ_G φ_V (-φ_W) = normalizedBesselRatio ι μ_H μ_G φ_V φ_W := by
  simp [normalizedBesselRatio]

/-- **Scale Invariance of the Normalized Petersson-Quotient Bessel Ratio**:
For any nonzero complex scalars `c₁ ≠ 0` and `c₂ ≠ 0`, replacing `(φ_V, φ_W)` by
`(c₁ • φ_V, c₂ • φ_W)` leaves `normalizedBesselRatio` unchanged. -/
theorem normalizedBesselRatio_smul (ι : X_H → X_G) (μ_H : Measure X_H) (μ_G : Measure X_G)
    (φ_V : X_G → ℂ) (φ_W : X_H → ℂ) {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    normalizedBesselRatio ι μ_H μ_G (c₁ • φ_V) (c₂ • φ_W) =
      normalizedBesselRatio ι μ_H μ_G φ_V φ_W := by
  unfold normalizedBesselRatio
  rw [besselPeriodSquare_smul_left, besselPeriodSquare_smul_right]
  rw [peterssonNormSq_smul, peterssonNormSq_smul]
  have hc₁_sq : ‖c₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc₁)
  have hc₂_sq : ‖c₂‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc₂)
  have hscale_ne : ‖c₁‖ ^ 2 * ‖c₂‖ ^ 2 ≠ 0 := mul_ne_zero hc₁_sq hc₂_sq
  have hnum :
      ‖c₁‖ ^ 2 * (‖c₂‖ ^ 2 * besselPeriodSquare ι μ_H φ_V φ_W) =
        (‖c₁‖ ^ 2 * ‖c₂‖ ^ 2) * besselPeriodSquare ι μ_H φ_V φ_W := by
    ring
  have hden :
      (‖c₁‖ ^ 2 * peterssonNormSq μ_G φ_V) * (‖c₂‖ ^ 2 * peterssonNormSq μ_H φ_W) =
        (‖c₁‖ ^ 2 * ‖c₂‖ ^ 2) * (peterssonNormSq μ_G φ_V * peterssonNormSq μ_H φ_W) := by
    ring
  rw [hnum, hden]
  exact mul_div_mul_left (besselPeriodSquare ι μ_H φ_V φ_W)
    (peterssonNormSq μ_G φ_V * peterssonNormSq μ_H φ_W) hscale_ne

/-- For test forms with positive Petersson norms `0 < ‖φ_V‖_{Pet, μ_G}^2` and
`0 < ‖φ_W‖_{Pet, μ_H}^2`, `normalizedBesselRatio = 0` iff `besselPeriod = 0`. -/
theorem normalizedBesselRatio_eq_zero_iff {ι : X_H → X_G} {μ_H : Measure X_H}
    {μ_G : Measure X_G} {φ_V : X_G → ℂ} {φ_W : X_H → ℂ}
    (hV : 0 < peterssonNormSq μ_G φ_V) (hW : 0 < peterssonNormSq μ_H φ_W) :
    normalizedBesselRatio ι μ_H μ_G φ_V φ_W = 0 ↔ besselPeriod ι μ_H φ_V φ_W = 0 := by
  unfold normalizedBesselRatio
  rw [div_eq_zero_iff]
  have hden : peterssonNormSq μ_G φ_V * peterssonNormSq μ_H φ_W ≠ 0 := (mul_pos hV hW).ne'
  rw [or_iff_left hden]
  exact besselPeriodSquare_eq_zero_iff ι μ_H φ_V φ_W

/-- For test forms with positive Petersson norms `0 < ‖φ_V‖_{Pet, μ_G}^2` and
`0 < ‖φ_W‖_{Pet, μ_H}^2`, `0 < normalizedBesselRatio` iff `besselPeriod ≠ 0`. -/
theorem normalizedBesselRatio_pos_iff {ι : X_H → X_G} {μ_H : Measure X_H}
    {μ_G : Measure X_G} {φ_V : X_G → ℂ} {φ_W : X_H → ℂ}
    (hV : 0 < peterssonNormSq μ_G φ_V) (hW : 0 < peterssonNormSq μ_H φ_W) :
    0 < normalizedBesselRatio ι μ_H μ_G φ_V φ_W ↔ besselPeriod ι μ_H φ_V φ_W ≠ 0 := by
  unfold normalizedBesselRatio
  rw [div_pos_iff_of_pos_right (mul_pos hV hW)]
  exact besselPeriodSquare_pos_iff ι μ_H φ_V φ_W

end UnitaryShimura.FactorizableBesselSquare.GlobalPositivity

namespace UnitaryShimura.FactorizableBesselSquare.GlobalPositivity

/-- When `(X_G, μ_G) = (X_H, μ_H)` and `ι = id`, Cauchy--Schwarz bounds `normalizedBesselRatio`
by `1` for all square-integrable forms `φ_V, φ_W`. -/
theorem normalizedBesselRatio_le_one_of_id {X_H : Type*} [MeasurableSpace X_H]
    {μ_H : Measure X_H} {φ_V φ_W : X_H → ℂ}
    (hV : MemLp φ_V 2 μ_H) (hW : MemLp φ_W 2 μ_H) :
    normalizedBesselRatio id μ_H μ_H φ_V φ_W ≤ 1 := by
  unfold normalizedBesselRatio
  have hcs : besselPeriodSquare id μ_H φ_V φ_W ≤
      peterssonNormSq μ_H φ_V * peterssonNormSq μ_H φ_W :=
    besselPeriodSquare_le_mul_peterssonNormSq hV hW
  have hden_nonneg : 0 ≤ peterssonNormSq μ_H φ_V * peterssonNormSq μ_H φ_W :=
    mul_nonneg (peterssonNormSq_nonneg μ_H φ_V) (peterssonNormSq_nonneg μ_H φ_W)
  rcases hden_nonneg.eq_or_lt with hzero | hpos
  · rw [← hzero, div_zero]
    exact zero_le_one
  · exact (div_le_one hpos).mpr hcs

/-! ### 5. Concrete Character Mode Witnesses on `AddCircle (1 : ℝ)` -/

private lemma volume_unitAddCircle_eq_haar :
    (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-- The `m`-th continuous unitary character mode `x ↦ exp(2π i m x)` on the compact unit additive
circle `AddCircle (1 : ℝ) = ℝ / ℤ`. -/
def unitAddCircleChar (m : ℤ) : AddCircle (1 : ℝ) → ℂ :=
  fun x ↦ @fourier (1 : ℝ) m x

/-- Unfolding `unitAddCircleChar m x` to `@fourier (1 : ℝ) m x`. -/
@[simp]
theorem unitAddCircleChar_apply (m : ℤ) (x : AddCircle (1 : ℝ)) :
    unitAddCircleChar m x = @fourier (1 : ℝ) m x :=
  rfl

/-- Explicit exponential evaluation of `unitAddCircleChar m` on a real representative `t : ℝ`:
`unitAddCircleChar m (t : AddCircle (1 : ℝ)) = exp(2π i m t)`. -/
theorem unitAddCircleChar_coe (m : ℤ) (t : ℝ) :
    unitAddCircleChar m (t : AddCircle (1 : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * m * t) := by
  rw [unitAddCircleChar_apply, fourier_coe_apply, Complex.ofReal_one, div_one]

/-- The `0`-th mode `unitAddCircleChar 0` is identically `1`. -/
theorem unitAddCircleChar_zero (x : AddCircle (1 : ℝ)) :
    unitAddCircleChar 0 x = 1 := by
  simp [unitAddCircleChar]

/-- Character multiplicativity of `unitAddCircleChar`. -/
theorem unitAddCircleChar_add (m₁ m₂ : ℤ) (x : AddCircle (1 : ℝ)) :
    unitAddCircleChar (m₁ + m₂) x = unitAddCircleChar m₁ x * unitAddCircleChar m₂ x := by
  rw [unitAddCircleChar_apply, unitAddCircleChar_apply, unitAddCircleChar_apply]
  exact fourier_add

/-- Inversion / conjugation identity `unitAddCircleChar (-m) x = conj (unitAddCircleChar m x)`. -/
theorem unitAddCircleChar_neg (m : ℤ) (x : AddCircle (1 : ℝ)) :
    unitAddCircleChar (-m) x = conj (unitAddCircleChar m x) := by
  rw [unitAddCircleChar_apply, unitAddCircleChar_apply]
  exact fourier_neg

/-- Continuity of `unitAddCircleChar m` on `AddCircle (1 : ℝ)`. -/
theorem continuous_unitAddCircleChar (m : ℤ) :
    Continuous (unitAddCircleChar m) :=
  (@fourier (1 : ℝ) m).continuous

/-- Unit pointwise modulus `‖unitAddCircleChar m x‖ = 1` on `AddCircle (1 : ℝ)`. -/
theorem norm_unitAddCircleChar (m : ℤ) (x : AddCircle (1 : ℝ)) :
    ‖unitAddCircleChar m x‖ = 1 := by
  rw [unitAddCircleChar_apply, fourier_apply]
  exact Circle.norm_coe _

/-- Square-integrability `MemLp (unitAddCircleChar m) 2 volume` on `AddCircle (1 : ℝ)`. -/
theorem memLp_unitAddCircleChar (m : ℤ) :
    MemLp (unitAddCircleChar m) 2 (volume : Measure (AddCircle (1 : ℝ))) :=
  MemLp.of_bound (continuous_unitAddCircleChar m).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ le_of_eq (norm_unitAddCircleChar m x))

/-- **Concrete Witness 1 (`besselPeriod = 1`)**:
On `(AddCircle (1 : ℝ), volume)`, pairing `φ_V(x) = e^{2π i m x}` against the contragredient mode
`φ_W(x) = e^{-2π i m x}` yields `besselPeriod = 1`. -/
@[simp]
theorem besselPeriod_unitAddCircleChar_neg (m : ℤ) :
    besselPeriod id (volume : Measure (AddCircle (1 : ℝ)))
        (unitAddCircleChar m) (unitAddCircleChar (-m)) = 1 := by
  unfold besselPeriod
  have hprod :
      (fun x : AddCircle (1 : ℝ) ↦ unitAddCircleChar m x * unitAddCircleChar (-m) x) =
        fun _ : AddCircle (1 : ℝ) ↦ (1 : ℂ) := by
    ext x
    rw [← unitAddCircleChar_add, add_neg_cancel, unitAddCircleChar_zero]
  simp only [id_eq, hprod, volume_unitAddCircle_eq_haar]
  rw [integral_const, probReal_univ, one_smul]

/-- **Concrete Witness 1 (`besselPeriodSquare = 1 > 0`)**:
On `(AddCircle (1 : ℝ), volume)`, matched character modes `(m, -m)` satisfy
`besselPeriodSquare = 1`. -/
@[simp]
theorem besselPeriodSquare_unitAddCircleChar_neg (m : ℤ) :
    besselPeriodSquare id (volume : Measure (AddCircle (1 : ℝ)))
        (unitAddCircleChar m) (unitAddCircleChar (-m)) = 1 := by
  rw [besselPeriodSquare, besselPeriod_unitAddCircleChar_neg, norm_one, one_pow]

/-- Strict positivity `0 < besselPeriodSquare` for matched modes `(m, -m)` on
`AddCircle (1 : ℝ)`. -/
theorem besselPeriodSquare_unitAddCircleChar_neg_pos (m : ℤ) :
    0 < besselPeriodSquare id (volume : Measure (AddCircle (1 : ℝ)))
        (unitAddCircleChar m) (unitAddCircleChar (-m)) := by
  rw [besselPeriodSquare_unitAddCircleChar_neg]
  exact zero_lt_one

/-- **Concrete Petersson Norm Evaluation (`peterssonNormSq = 1`)**:
Every character mode `unitAddCircleChar m` on `(AddCircle (1 : ℝ), volume)` has unit Petersson
$L^2$-norm square `‖unitAddCircleChar m‖_{Pet}^2 = 1`. -/
@[simp]
theorem peterssonNormSq_unitAddCircleChar (m : ℤ) :
    peterssonNormSq (volume : Measure (AddCircle (1 : ℝ))) (unitAddCircleChar m) = 1 := by
  unfold peterssonNormSq
  simp only [norm_unitAddCircleChar, one_pow, volume_unitAddCircle_eq_haar]
  rw [integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Second concrete producer for `peterssonNormSq`: scaled character modes
`c • unitAddCircleChar m` evaluate to `‖c‖ ^ 2`. -/
theorem peterssonNormSq_smul_unitAddCircleChar (c : ℂ) (m : ℤ) :
    peterssonNormSq (volume : Measure (AddCircle (1 : ℝ))) (c • unitAddCircleChar m) =
      ‖c‖ ^ 2 := by
  rw [peterssonNormSq_smul, peterssonNormSq_unitAddCircleChar, mul_one]

/-- **Concrete Witness 1 (`normalizedBesselRatio = 1`)**:
Matched character modes `(m, -m)` on `AddCircle (1 : ℝ)` have normalized Bessel ratio `1`. -/
@[simp]
theorem normalizedBesselRatio_unitAddCircleChar_neg (m : ℤ) :
    normalizedBesselRatio id
        (volume : Measure (AddCircle (1 : ℝ)))
        (volume : Measure (AddCircle (1 : ℝ)))
        (unitAddCircleChar m) (unitAddCircleChar (-m)) = 1 := by
  unfold normalizedBesselRatio
  rw [besselPeriodSquare_unitAddCircleChar_neg, peterssonNormSq_unitAddCircleChar,
    peterssonNormSq_unitAddCircleChar, mul_one, div_one]

/-- **Concrete Witness 2 (Mismatched Fourier Modes `m₁ + m₂ ≠ 0`, `besselPeriod = 0`)**:
On `(AddCircle (1 : ℝ), volume)`, any two Fourier modes `m₁, m₂ ∈ ℤ` with `m₁ + m₂ ≠ 0` have
vanishing global Bessel period `besselPeriod = 0`. -/
theorem besselPeriod_unitAddCircleChar_of_add_ne_zero {m₁ m₂ : ℤ} (h : m₁ + m₂ ≠ 0) :
    besselPeriod id (volume : Measure (AddCircle (1 : ℝ)))
        (unitAddCircleChar m₁) (unitAddCircleChar m₂) = 0 := by
  unfold besselPeriod
  have hprod :
      (fun x : AddCircle (1 : ℝ) ↦ unitAddCircleChar m₁ x * unitAddCircleChar m₂ x) =
        fun x : AddCircle (1 : ℝ) ↦ @fourier (1 : ℝ) (m₁ + m₂) x := by
    ext x
    rw [← unitAddCircleChar_add, unitAddCircleChar_apply]
  simp only [id_eq, hprod, volume_unitAddCircle_eq_haar]
  exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
    (fourier_add_half_inv_index h zero_lt_one)

/-- Vanishing of `besselPeriodSquare` for mismatched Fourier modes `m₁ + m₂ ≠ 0`. -/
theorem besselPeriodSquare_unitAddCircleChar_of_add_ne_zero {m₁ m₂ : ℤ} (h : m₁ + m₂ ≠ 0) :
    besselPeriodSquare id (volume : Measure (AddCircle (1 : ℝ)))
        (unitAddCircleChar m₁) (unitAddCircleChar m₂) = 0 := by
  rw [besselPeriodSquare_eq_zero_iff]
  exact besselPeriod_unitAddCircleChar_of_add_ne_zero h

/-- Vanishing of `normalizedBesselRatio` for mismatched Fourier modes `m₁ + m₂ ≠ 0`. -/
theorem normalizedBesselRatio_unitAddCircleChar_of_add_ne_zero {m₁ m₂ : ℤ} (h : m₁ + m₂ ≠ 0) :
    normalizedBesselRatio id
        (volume : Measure (AddCircle (1 : ℝ)))
        (volume : Measure (AddCircle (1 : ℝ)))
        (unitAddCircleChar m₁) (unitAddCircleChar m₂) = 0 := by
  unfold normalizedBesselRatio
  rw [besselPeriodSquare_unitAddCircleChar_of_add_ne_zero h, zero_div]

/-- Complete Kronecker-delta evaluation of `besselPeriod` for all Fourier mode pairs `(m₁, m₂)`
on `AddCircle (1 : ℝ)`. -/
theorem besselPeriod_unitAddCircleChar_eq_ite (m₁ m₂ : ℤ) :
    besselPeriod id (volume : Measure (AddCircle (1 : ℝ)))
        (unitAddCircleChar m₁) (unitAddCircleChar m₂) =
      if m₁ + m₂ = 0 then 1 else 0 := by
  split_ifs with h
  · have hm₂ : m₂ = -m₁ := eq_neg_of_add_eq_zero_right h
    rw [hm₂]
    exact besselPeriod_unitAddCircleChar_neg m₁
  · exact besselPeriod_unitAddCircleChar_of_add_ne_zero h

/-- Complete orthonormality evaluation of `peterssonInner` on `AddCircle (1 : ℝ)` for Fourier
modes `(m₁, m₂)`. -/
theorem peterssonInner_unitAddCircleChar_eq_ite (m₁ m₂ : ℤ) :
    peterssonInner (volume : Measure (AddCircle (1 : ℝ)))
        (unitAddCircleChar m₁) (unitAddCircleChar m₂) =
      if m₁ = m₂ then 1 else 0 := by
  rw [peterssonInner_eq_besselPeriod_id]
  have hconj : (fun x : AddCircle (1 : ℝ) ↦ conj (unitAddCircleChar m₁ x)) =
      unitAddCircleChar (-m₁) := by
    ext x
    exact (unitAddCircleChar_neg m₁ x).symm
  rw [hconj, besselPeriod_unitAddCircleChar_eq_ite]
  have heq : (-m₁ + m₂ = 0) ↔ (m₁ = m₂) := by
    omega
  simp [heq]

end UnitaryShimura.FactorizableBesselSquare.GlobalPositivity
