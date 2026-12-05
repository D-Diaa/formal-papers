module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Local Cubic Hermite Shape Functions on `[a, b]`

Element-local 1D $C^1$ cubic Hermite finite element shape functions on an arbitrary interval
`[a, b]`:

1. **Local cubic Hermite shape functions and derivatives** (`cubicHermiteShape`,
   `cubicHermiteShapeDeriv`, `cubicHermiteShapeSecondDeriv`): value and derivative Kronecker deltas
   at the endpoints `a` and `b`, partition of unity (`H₀ + H₂ = 1`, `H'₀ + H'₂ = 0`,
   `H''₀ + H''₂ = 0`), linear reproduction (`a H₀ + H₁ + b H₂ + H₃ = t`), `C^∞` regularity,
   pointwise `HasDerivAt`, and `@[simp] deriv` identities.
2. **Polynomial reproduction and linear independence**: exact reproduction of real and complex
   polynomials of degree `≤ 3` (`eval_eq_cubicHermiteShape`, `eval_complex_eq_cubicHermiteShape`),
   and linear independence over `ℝ` and `ℂ` (both on `ℝ` for `a ≠ b` and restricted to `[a, b]`
   for `a < b`).
3. **Element `4 × 4` mass, gradient stiffness, and Euler–Bernoulli bending matrices**:
   `elementHermiteMassMatrix`, `elementHermiteStiffnessMatrix`, and `elementHermiteBendingMatrix`,
   with symmetry, Hermitian property, quadratic-form integral identities, positive definiteness of
   the mass matrix (`a < b`), explicit `4 × 4` closed forms, positive semidefiniteness of the
   gradient stiffness and bending matrices (`a < b`), and exact affine kernel characterization
   `v ⬝ᵥ (elementHermiteBendingMatrix a b *ᵥ v) = 0 ↔ v 2 = v 0 + (b - a) * v 1 ∧ v 3 = v 1`.
4. **Non-vacuity and sharpness witnesses** on `[0, 1]`.

## Main declarations (namespace `FiniteElement`)

* Shape & derivatives: `cubicHermiteShape`, `cubicHermiteShapeDeriv`,
  `cubicHermiteShapeSecondDeriv`, `cubicHermiteShape_left`, `cubicHermiteShape_right`,
  `cubicHermiteShapeDeriv_left`, `cubicHermiteShapeDeriv_right`, `cubicHermiteShape_zero_add_two`,
  `cubicHermiteShapeDeriv_zero_add_two`, `cubicHermiteShapeSecondDeriv_zero_add_two`,
  `linear_reproduction_cubicHermiteShape`, `contDiff_cubicHermiteShape`,
  `continuous_cubicHermiteShape`, `hasDerivAt_cubicHermiteShape`, `deriv_cubicHermiteShape`,
  `contDiff_cubicHermiteShapeDeriv`, `continuous_cubicHermiteShapeDeriv`,
  `hasDerivAt_cubicHermiteShapeDeriv`, `deriv_cubicHermiteShapeDeriv`,
  `deriv_deriv_cubicHermiteShape`, `contDiff_cubicHermiteShapeSecondDeriv`,
  `continuous_cubicHermiteShapeSecondDeriv`.
* Reproduction & independence: `eval_eq_cubicHermiteShape`, `eval_complex_eq_cubicHermiteShape`,
  `linearIndependent_cubicHermiteShape`, `linearIndependent_cubicHermiteShape_complex`,
  `linearIndependent_cubicHermiteShape_restrict`,
  `linearIndependent_cubicHermiteShape_complex_restrict`.
* Element matrices: `elementHermiteMassMatrix`, `elementHermiteMassMatrix_isSymm`,
  `elementHermiteMassMatrix_isHermitian`, `dotProduct_elementHermiteMassMatrix_mulVec`,
  `integral_sq_sum_cubicHermiteShape_eq_zero_iff`, `posDef_elementHermiteMassMatrix`,
  `elementHermiteMassMatrix_eq`, `elementHermiteStiffnessMatrix`,
  `elementHermiteStiffnessMatrix_isSymm`, `elementHermiteStiffnessMatrix_isHermitian`,
  `dotProduct_elementHermiteStiffnessMatrix_mulVec`, `elementHermiteStiffnessMatrix_eq`,
  `posSemidef_elementHermiteStiffnessMatrix`, `elementHermiteStiffnessMatrix_mulVec_const`,
  `dotProduct_elementHermiteStiffnessMatrix_mulVec_eq_zero_iff`,
  `elementHermiteBendingMatrix`, `elementHermiteBendingMatrix_isSymm`,
  `elementHermiteBendingMatrix_isHermitian`, `dotProduct_elementHermiteBendingMatrix_mulVec`,
  `elementHermiteBendingMatrix_eq`, `dotProduct_elementHermiteBendingMatrix_mulVec_eq`,
  `posSemidef_elementHermiteBendingMatrix`, `elementHermiteBendingMatrix_mulVec_affine`,
  `dotProduct_elementHermiteBendingMatrix_mulVec_eq_zero_iff`.
* Witnesses: `exists_elementHermite_unitInterval_witness`,
  `not_posDef_elementHermiteMassMatrix_degenerate`, `exists_cubicHermite_not_reproduce_quartic`.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial Set
open scoped BigOperators

namespace FiniteElement

/-! ### Private Algebraic, Integral, and Independence Helpers -/

private lemma eq_cubic_of_natDegree_le_three {R : Type*} [Semiring R] {p : Polynomial R}
    (hp : p.natDegree ≤ 3) :
    p = C (p.coeff 3) * X ^ 3 + C (p.coeff 2) * X ^ 2 +
      C (p.coeff 1) * X + C (p.coeff 0) := by
  ext n
  match n with
  | 0 | 1 | 2 | 3 => simp
  | k + 4 =>
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))]
    simp

/-- FTC for a degree-`≤ 6` polynomial in `u(t) = (t - a) / (b - a)`. -/
private lemma integral_affine_poly6 {a b : ℝ} (hab : a ≠ b)
    (c₆ c₅ c₄ c₃ c₂ c₁ c₀ : ℝ) :
    (∫ t in a..b,
      (c₆ * ((t - a) / (b - a)) ^ 6 + c₅ * ((t - a) / (b - a)) ^ 5 +
        c₄ * ((t - a) / (b - a)) ^ 4 + c₃ * ((t - a) / (b - a)) ^ 3 +
        c₂ * ((t - a) / (b - a)) ^ 2 + c₁ * ((t - a) / (b - a)) + c₀)) =
      (b - a) * (c₆ / 7 + c₅ / 6 + c₄ / 5 + c₃ / 4 + c₂ / 3 + c₁ / 2 + c₀) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  let u : ℝ → ℝ := fun t ↦ (t - a) / (b - a)
  let F : ℝ → ℝ := fun t ↦ (b - a) *
    (c₆ / 7 * u t ^ 7 + c₅ / 6 * u t ^ 6 + c₄ / 5 * u t ^ 5 + c₃ / 4 * u t ^ 4 +
      c₂ / 3 * u t ^ 3 + c₁ / 2 * u t ^ 2 + c₀ * u t)
  have hu : ∀ t, HasDerivAt u (b - a)⁻¹ t := fun t ↦ by
    have h := ((hasDerivAt_id t).sub (hasDerivAt_const t a)).div_const (b - a)
    exact h.congr_deriv (by ring)
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt F
        (c₆ * u t ^ 6 + c₅ * u t ^ 5 + c₄ * u t ^ 4 + c₃ * u t ^ 3 +
          c₂ * u t ^ 2 + c₁ * u t + c₀) t := by
    intro t _
    have hpow : ∀ (k : ℕ) (c : ℝ),
        HasDerivAt (fun x ↦ c / (k + 1 : ℝ) * u x ^ (k + 1)) (c * u t ^ k * (b - a)⁻¹) t := by
      intro k c
      have h1 := ((hu t).pow (k + 1)).const_mul (c / (k + 1 : ℝ))
      refine h1.congr_deriv ?_
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp [hk]
    have hsum := ((((((hpow 6 c₆).add (hpow 5 c₅)).add (hpow 4 c₄)).add (hpow 3 c₃)).add
      (hpow 2 c₂)).add (hpow 1 c₁)).add ((hu t).const_mul c₀)
    have hmul : HasDerivAt F
        ((b - a) * (c₆ * u t ^ 6 * (b - a)⁻¹ + c₅ * u t ^ 5 * (b - a)⁻¹ +
          c₄ * u t ^ 4 * (b - a)⁻¹ + c₃ * u t ^ 3 * (b - a)⁻¹ +
          c₂ * u t ^ 2 * (b - a)⁻¹ + c₁ * u t ^ 1 * (b - a)⁻¹ + c₀ * (b - a)⁻¹)) t := by
      convert hsum.const_mul (b - a) using 2
      simp only [F, Pi.add_apply]; norm_num
    refine hmul.congr_deriv ?_
    simp only [pow_one]
    field_simp [hba]
  have hcont : Continuous fun t ↦
      c₆ * u t ^ 6 + c₅ * u t ^ 5 + c₄ * u t ^ 4 + c₃ * u t ^ 3 +
        c₂ * u t ^ 2 + c₁ * u t + c₀ := by
    have hucont : Continuous u := (continuous_id.sub continuous_const).div_const _
    exact ((((((continuous_const.mul (hucont.pow 6)).add
      (continuous_const.mul (hucont.pow 5))).add
      (continuous_const.mul (hucont.pow 4))).add
      (continuous_const.mul (hucont.pow 3))).add
      (continuous_const.mul (hucont.pow 2))).add
      (continuous_const.mul hucont)).add continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  simp only [F, u, div_self hba, sub_self, zero_div]
  ring

private lemma dotProduct_gramMatrix_mulVec {n : ℕ} {a b : ℝ} {φ : Fin n → ℝ → ℝ}
    (hcont : ∀ i, Continuous (φ i)) (v : Fin n → ℝ) :
    v ⬝ᵥ ((Matrix.of fun i j ↦ ∫ t in a..b, φ i t * φ j t) *ᵥ v) =
      ∫ t in a..b, (∑ i : Fin n, v i * φ i t) ^ 2 := by
  have hint : ∀ i j, IntervalIntegrable (fun t ↦ φ i t * φ j t) MeasureTheory.volume a b :=
    fun i j ↦ ((hcont i).mul (hcont j)).intervalIntegrable a b
  have hsq : (fun t ↦ (∑ i : Fin n, v i * φ i t) ^ 2) =
      fun t ↦ ∑ i : Fin n, ∑ j : Fin n, v i * (v j * (φ i t * φ j t)) := by
    ext t; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq, intervalIntegral.integral_finsetSum]
  · simp_rw [dotProduct, Matrix.mulVec, dotProduct, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    · exact fun j _ ↦ ((hint i j).const_mul (v j)).const_mul (v i)
  · intro i _
    have hc : Continuous fun t ↦ ∑ j : Fin n, v i * (v j * (φ i t * φ j t)) :=
      continuous_finsetSum _ fun j _ ↦
        continuous_const.mul (continuous_const.mul ((hcont i).mul (hcont j)))
    exact hc.intervalIntegrable a b

private lemma integral_sq_eq_zero_iff_of_continuous {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in a..b, (f t) ^ 2) = 0 ↔ ∀ t ∈ Icc a b, f t = 0 := by
  constructor
  · intro hzero t ht
    by_contra hft
    exact (intervalIntegral.integral_pos hab (hf.pow 2).continuousOn
      (fun _ _ ↦ sq_nonneg _) ⟨t, ht, sq_pos_of_ne_zero hft⟩).ne' hzero
  · intro hzero
    refine intervalIntegral.integral_zero_ae ?_
    rw [MeasureTheory.ae_iff]
    have hsub : {x | ¬ (x ∈ Set.uIoc a b → (f x) ^ 2 = 0)} ⊆ ∅ := by
      intro t ht
      simp only [Set.mem_ofPred_eq, not_imp, Set.uIoc_of_le hab.le] at ht
      exact absurd (sq_eq_zero_iff.mpr (hzero t ⟨ht.1.1.le, ht.1.2⟩)) ht.2
    exact MeasureTheory.measure_mono_null hsub MeasureTheory.measure_empty

/-! ### 1. Local Cubic Hermite Shape Functions and Derivatives -/

/-- Local cubic Hermite shape functions on `[a, b]` in normalized coordinate
`ξ = (t - a) / (b - a)`:
`0 ↦ 1 - 3ξ² + 2ξ³` (left value), `1 ↦ (b - a)(ξ - 2ξ² + ξ³)` (left derivative),
`2 ↦ 3ξ² - 2ξ³` (right value), `3 ↦ (b - a)(-ξ² + ξ³)` (right derivative). -/
def cubicHermiteShape (a b : ℝ) (r : Fin 4) (t : ℝ) : ℝ :=
  let ξ := (t - a) / (b - a)
  match r with
  | ⟨0, _⟩ => 1 - 3 * ξ ^ 2 + 2 * ξ ^ 3
  | ⟨1, _⟩ => (b - a) * (ξ - 2 * ξ ^ 2 + ξ ^ 3)
  | ⟨2, _⟩ => 3 * ξ ^ 2 - 2 * ξ ^ 3
  | ⟨3, _⟩ => (b - a) * (-ξ ^ 2 + ξ ^ 3)

/-- Definitional formula for `cubicHermiteShape`. -/
theorem cubicHermiteShape_def (a b : ℝ) (r : Fin 4) (t : ℝ) :
    cubicHermiteShape a b r t =
      let ξ := (t - a) / (b - a)
      match r with
      | ⟨0, _⟩ => 1 - 3 * ξ ^ 2 + 2 * ξ ^ 3
      | ⟨1, _⟩ => (b - a) * (ξ - 2 * ξ ^ 2 + ξ ^ 3)
      | ⟨2, _⟩ => 3 * ξ ^ 2 - 2 * ξ ^ 3
      | ⟨3, _⟩ => (b - a) * (-ξ ^ 2 + ξ ^ 3) := rfl

@[simp, grind =]
theorem cubicHermiteShape_zero (a b t : ℝ) :
    cubicHermiteShape a b 0 t =
      1 - 3 * ((t - a) / (b - a)) ^ 2 + 2 * ((t - a) / (b - a)) ^ 3 := rfl

@[simp, grind =]
theorem cubicHermiteShape_one (a b t : ℝ) :
    cubicHermiteShape a b 1 t =
      (b - a) * ((t - a) / (b - a) - 2 * ((t - a) / (b - a)) ^ 2 +
        ((t - a) / (b - a)) ^ 3) := rfl

@[simp, grind =]
theorem cubicHermiteShape_two (a b t : ℝ) :
    cubicHermiteShape a b 2 t =
      3 * ((t - a) / (b - a)) ^ 2 - 2 * ((t - a) / (b - a)) ^ 3 := rfl

@[simp, grind =]
theorem cubicHermiteShape_three (a b t : ℝ) :
    cubicHermiteShape a b 3 t =
      (b - a) * (-((t - a) / (b - a)) ^ 2 + ((t - a) / (b - a)) ^ 3) := rfl

/-- Explicit first derivative of the local cubic Hermite shape functions. The `(b - a) / (b - a)`
factor in `r = 1, 3` ensures totalized consistency at the degenerate case `a = b`. -/
def cubicHermiteShapeDeriv (a b : ℝ) (r : Fin 4) (t : ℝ) : ℝ :=
  let ξ := (t - a) / (b - a)
  match r with
  | ⟨0, _⟩ => (-6 * ξ + 6 * ξ ^ 2) / (b - a)
  | ⟨1, _⟩ => (b - a) * (1 - 4 * ξ + 3 * ξ ^ 2) / (b - a)
  | ⟨2, _⟩ => (6 * ξ - 6 * ξ ^ 2) / (b - a)
  | ⟨3, _⟩ => (b - a) * (-2 * ξ + 3 * ξ ^ 2) / (b - a)

/-- Definitional formula for `cubicHermiteShapeDeriv`. -/
theorem cubicHermiteShapeDeriv_def (a b : ℝ) (r : Fin 4) (t : ℝ) :
    cubicHermiteShapeDeriv a b r t =
      let ξ := (t - a) / (b - a)
      match r with
      | ⟨0, _⟩ => (-6 * ξ + 6 * ξ ^ 2) / (b - a)
      | ⟨1, _⟩ => (b - a) * (1 - 4 * ξ + 3 * ξ ^ 2) / (b - a)
      | ⟨2, _⟩ => (6 * ξ - 6 * ξ ^ 2) / (b - a)
      | ⟨3, _⟩ => (b - a) * (-2 * ξ + 3 * ξ ^ 2) / (b - a) := rfl

@[simp, grind =]
theorem cubicHermiteShapeDeriv_zero (a b t : ℝ) :
    cubicHermiteShapeDeriv a b 0 t =
      (-6 * ((t - a) / (b - a)) + 6 * ((t - a) / (b - a)) ^ 2) / (b - a) := rfl

@[simp, grind =]
theorem cubicHermiteShapeDeriv_one (a b t : ℝ) :
    cubicHermiteShapeDeriv a b 1 t =
      (b - a) * (1 - 4 * ((t - a) / (b - a)) + 3 * ((t - a) / (b - a)) ^ 2) / (b - a) := rfl

@[simp, grind =]
theorem cubicHermiteShapeDeriv_two (a b t : ℝ) :
    cubicHermiteShapeDeriv a b 2 t =
      (6 * ((t - a) / (b - a)) - 6 * ((t - a) / (b - a)) ^ 2) / (b - a) := rfl

@[simp, grind =]
theorem cubicHermiteShapeDeriv_three (a b t : ℝ) :
    cubicHermiteShapeDeriv a b 3 t =
      (b - a) * (-2 * ((t - a) / (b - a)) + 3 * ((t - a) / (b - a)) ^ 2) / (b - a) := rfl

/-- Simplified formula for `cubicHermiteShapeDeriv a b 1 t` when `a ≠ b`. -/
theorem cubicHermiteShapeDeriv_one_of_ne {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    cubicHermiteShapeDeriv a b 1 t =
      1 - 4 * ((t - a) / (b - a)) + 3 * ((t - a) / (b - a)) ^ 2 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [cubicHermiteShapeDeriv_one, mul_div_cancel_left₀ _ hba]

/-- Simplified formula for `cubicHermiteShapeDeriv a b 3 t` when `a ≠ b`. -/
theorem cubicHermiteShapeDeriv_three_of_ne {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    cubicHermiteShapeDeriv a b 3 t =
      -2 * ((t - a) / (b - a)) + 3 * ((t - a) / (b - a)) ^ 2 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [cubicHermiteShapeDeriv_three, mul_div_cancel_left₀ _ hba]

/-- Explicit affine second derivative of the local cubic Hermite shape functions. -/
def cubicHermiteShapeSecondDeriv (a b : ℝ) (r : Fin 4) (t : ℝ) : ℝ :=
  let ξ := (t - a) / (b - a)
  match r with
  | ⟨0, _⟩ => (-6 + 12 * ξ) / (b - a) ^ 2
  | ⟨1, _⟩ => (-4 + 6 * ξ) / (b - a)
  | ⟨2, _⟩ => (6 - 12 * ξ) / (b - a) ^ 2
  | ⟨3, _⟩ => (-2 + 6 * ξ) / (b - a)

/-- Definitional formula for `cubicHermiteShapeSecondDeriv`. -/
theorem cubicHermiteShapeSecondDeriv_def (a b : ℝ) (r : Fin 4) (t : ℝ) :
    cubicHermiteShapeSecondDeriv a b r t =
      let ξ := (t - a) / (b - a)
      match r with
      | ⟨0, _⟩ => (-6 + 12 * ξ) / (b - a) ^ 2
      | ⟨1, _⟩ => (-4 + 6 * ξ) / (b - a)
      | ⟨2, _⟩ => (6 - 12 * ξ) / (b - a) ^ 2
      | ⟨3, _⟩ => (-2 + 6 * ξ) / (b - a) := rfl

@[simp, grind =]
theorem cubicHermiteShapeSecondDeriv_zero (a b t : ℝ) :
    cubicHermiteShapeSecondDeriv a b 0 t =
      (-6 + 12 * ((t - a) / (b - a))) / (b - a) ^ 2 := rfl

@[simp, grind =]
theorem cubicHermiteShapeSecondDeriv_one (a b t : ℝ) :
    cubicHermiteShapeSecondDeriv a b 1 t =
      (-4 + 6 * ((t - a) / (b - a))) / (b - a) := rfl

@[simp, grind =]
theorem cubicHermiteShapeSecondDeriv_two (a b t : ℝ) :
    cubicHermiteShapeSecondDeriv a b 2 t =
      (6 - 12 * ((t - a) / (b - a))) / (b - a) ^ 2 := rfl

@[simp, grind =]
theorem cubicHermiteShapeSecondDeriv_three (a b t : ℝ) :
    cubicHermiteShapeSecondDeriv a b 3 t =
      (-2 + 6 * ((t - a) / (b - a))) / (b - a) := rfl

/-! #### Nodal Value/Derivative Kronecker Deltas, Partition of Unity, and Regularity -/

theorem cubicHermiteShape_zero_left (a b : ℝ) : cubicHermiteShape a b 0 a = 1 := by
  simp

theorem cubicHermiteShape_one_left (a b : ℝ) : cubicHermiteShape a b 1 a = 0 := by
  simp

theorem cubicHermiteShape_two_left (a b : ℝ) : cubicHermiteShape a b 2 a = 0 := by
  simp

theorem cubicHermiteShape_three_left (a b : ℝ) : cubicHermiteShape a b 3 a = 0 := by
  simp

/-- Value Kronecker delta of `cubicHermiteShape` at the left endpoint `a`. -/
theorem cubicHermiteShape_left (a b : ℝ) (r : Fin 4) :
    cubicHermiteShape a b r a = if r = 0 then 1 else 0 := by
  fin_cases r <;> simp

theorem cubicHermiteShape_zero_right {a b : ℝ} (hab : a ≠ b) :
    cubicHermiteShape a b 0 b = 0 := by
  rw [cubicHermiteShape_zero, div_self (sub_ne_zero.mpr hab.symm)]; norm_num

theorem cubicHermiteShape_one_right (a b : ℝ) : cubicHermiteShape a b 1 b = 0 := by
  by_cases hab : a = b
  · subst hab; simp
  · rw [cubicHermiteShape_one, div_self (sub_ne_zero.mpr (Ne.symm hab))]; norm_num

theorem cubicHermiteShape_two_right {a b : ℝ} (hab : a ≠ b) :
    cubicHermiteShape a b 2 b = 1 := by
  rw [cubicHermiteShape_two, div_self (sub_ne_zero.mpr hab.symm)]; norm_num

theorem cubicHermiteShape_three_right (a b : ℝ) : cubicHermiteShape a b 3 b = 0 := by
  by_cases hab : a = b
  · subst hab; simp
  · rw [cubicHermiteShape_three, div_self (sub_ne_zero.mpr (Ne.symm hab))]; norm_num

/-- Value Kronecker delta of `cubicHermiteShape` at the right endpoint `b` (`a ≠ b`). -/
theorem cubicHermiteShape_right {a b : ℝ} (hab : a ≠ b) (r : Fin 4) :
    cubicHermiteShape a b r b = if r = 2 then 1 else 0 := by
  fin_cases r
  · simpa using cubicHermiteShape_zero_right hab
  · simpa using cubicHermiteShape_one_right a b
  · simpa using cubicHermiteShape_two_right hab
  · simpa using cubicHermiteShape_three_right a b

theorem cubicHermiteShapeDeriv_zero_left (a b : ℝ) :
    cubicHermiteShapeDeriv a b 0 a = 0 := by simp

theorem cubicHermiteShapeDeriv_one_left {a b : ℝ} (hab : a ≠ b) :
    cubicHermiteShapeDeriv a b 1 a = 1 := by
  rw [cubicHermiteShapeDeriv_one_of_ne hab]; simp

theorem cubicHermiteShapeDeriv_two_left (a b : ℝ) :
    cubicHermiteShapeDeriv a b 2 a = 0 := by simp

theorem cubicHermiteShapeDeriv_three_left (a b : ℝ) :
    cubicHermiteShapeDeriv a b 3 a = 0 := by simp

/-- Derivative Kronecker delta of `cubicHermiteShapeDeriv` at the left endpoint `a` (`a ≠ b`). -/
theorem cubicHermiteShapeDeriv_left {a b : ℝ} (hab : a ≠ b) (r : Fin 4) :
    cubicHermiteShapeDeriv a b r a = if r = 1 then 1 else 0 := by
  fin_cases r <;> simp [cubicHermiteShapeDeriv_one_left hab]

theorem cubicHermiteShapeDeriv_zero_right (a b : ℝ) :
    cubicHermiteShapeDeriv a b 0 b = 0 := by
  by_cases hab : a = b
  · subst hab; simp
  · rw [cubicHermiteShapeDeriv_zero, div_self (sub_ne_zero.mpr (Ne.symm hab))]; norm_num

theorem cubicHermiteShapeDeriv_one_right (a b : ℝ) :
    cubicHermiteShapeDeriv a b 1 b = 0 := by
  by_cases hab : a = b
  · subst hab; simp
  · rw [cubicHermiteShapeDeriv_one_of_ne hab, div_self (sub_ne_zero.mpr (Ne.symm hab))]; norm_num

theorem cubicHermiteShapeDeriv_two_right (a b : ℝ) :
    cubicHermiteShapeDeriv a b 2 b = 0 := by
  by_cases hab : a = b
  · subst hab; simp
  · rw [cubicHermiteShapeDeriv_two, div_self (sub_ne_zero.mpr (Ne.symm hab))]; norm_num

theorem cubicHermiteShapeDeriv_three_right {a b : ℝ} (hab : a ≠ b) :
    cubicHermiteShapeDeriv a b 3 b = 1 := by
  rw [cubicHermiteShapeDeriv_three_of_ne hab, div_self (sub_ne_zero.mpr hab.symm)]; norm_num

/-- Derivative Kronecker delta of `cubicHermiteShapeDeriv` at the right endpoint `b` (`a ≠ b`). -/
theorem cubicHermiteShapeDeriv_right {a b : ℝ} (hab : a ≠ b) (r : Fin 4) :
    cubicHermiteShapeDeriv a b r b = if r = 3 then 1 else 0 := by
  fin_cases r
  · simpa using cubicHermiteShapeDeriv_zero_right a b
  · simpa using cubicHermiteShapeDeriv_one_right a b
  · simpa using cubicHermiteShapeDeriv_two_right a b
  · simpa using cubicHermiteShapeDeriv_three_right hab

/-- Partition of unity for the value shape functions: `H₀ + H₂ = 1`. -/
theorem cubicHermiteShape_zero_add_two (a b t : ℝ) :
    cubicHermiteShape a b 0 t + cubicHermiteShape a b 2 t = 1 := by
  rw [cubicHermiteShape_zero, cubicHermiteShape_two]; ring

/-- First derivatives of the value shape functions sum to `0`: `H'₀ + H'₂ = 0`. -/
theorem cubicHermiteShapeDeriv_zero_add_two (a b t : ℝ) :
    cubicHermiteShapeDeriv a b 0 t + cubicHermiteShapeDeriv a b 2 t = 0 := by
  rw [cubicHermiteShapeDeriv_zero, cubicHermiteShapeDeriv_two]; ring

/-- Second derivatives of the value shape functions sum to `0`: `H''₀ + H''₂ = 0`. -/
theorem cubicHermiteShapeSecondDeriv_zero_add_two (a b t : ℝ) :
    cubicHermiteShapeSecondDeriv a b 0 t + cubicHermiteShapeSecondDeriv a b 2 t = 0 := by
  rw [cubicHermiteShapeSecondDeriv_zero, cubicHermiteShapeSecondDeriv_two]; ring

/-- Linear reproduction identity `a H₀ + H₁ + b H₂ + H₃ = t` (`a ≠ b`). -/
theorem linear_reproduction_cubicHermiteShape {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    a * cubicHermiteShape a b 0 t + cubicHermiteShape a b 1 t +
      b * cubicHermiteShape a b 2 t + cubicHermiteShape a b 3 t = t := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [cubicHermiteShape_zero, cubicHermiteShape_one, cubicHermiteShape_two,
    cubicHermiteShape_three]
  field_simp [hba]; ring

/-- Every local cubic Hermite shape function is smooth (`C^∞`). -/
theorem contDiff_cubicHermiteShape (a b : ℝ) (r : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (cubicHermiteShape a b r) := by
  have hξ : ContDiff ℝ (⊤ : ℕ∞) fun t ↦ (t - a) / (b - a) :=
    (contDiff_id.sub contDiff_const).div_const _
  fin_cases r
  · exact (contDiff_const.sub (contDiff_const.mul (hξ.pow 2))).add (contDiff_const.mul (hξ.pow 3))
  · exact contDiff_const.mul ((hξ.sub (contDiff_const.mul (hξ.pow 2))).add (hξ.pow 3))
  · exact (contDiff_const.mul (hξ.pow 2)).sub (contDiff_const.mul (hξ.pow 3))
  · exact contDiff_const.mul ((hξ.pow 2).neg.add (hξ.pow 3))

/-- Every local cubic Hermite shape function is continuous on `ℝ`. -/
theorem continuous_cubicHermiteShape (a b : ℝ) (r : Fin 4) :
    Continuous (cubicHermiteShape a b r) :=
  (contDiff_cubicHermiteShape a b r).continuous

/-- Pointwise differentiability of `cubicHermiteShape` with derivative `cubicHermiteShapeDeriv`. -/
theorem hasDerivAt_cubicHermiteShape (a b : ℝ) (r : Fin 4) (t : ℝ) :
    HasDerivAt (cubicHermiteShape a b r) (cubicHermiteShapeDeriv a b r t) t := by
  let ξ : ℝ → ℝ := fun x ↦ (x - a) / (b - a)
  have hξ : HasDerivAt ξ (b - a)⁻¹ t :=
    (((hasDerivAt_id t).sub (hasDerivAt_const t a)).div_const (b - a)).congr_deriv (by ring)
  have hξ2 : HasDerivAt (fun x ↦ ξ x ^ 2) (2 * ξ t * (b - a)⁻¹) t :=
    (hξ.pow 2).congr_deriv (by simp)
  have hξ3 : HasDerivAt (fun x ↦ ξ x ^ 3) (3 * ξ t ^ 2 * (b - a)⁻¹) t :=
    (hξ.pow 3).congr_deriv (by simp)
  fin_cases r
  · change HasDerivAt (fun x ↦ 1 - 3 * ξ x ^ 2 + 2 * ξ x ^ 3)
      ((-6 * ξ t + 6 * ξ t ^ 2) / (b - a)) t
    exact (((hasDerivAt_const t 1).sub (hξ2.const_mul 3)).add
      (hξ3.const_mul 2)).congr_deriv (by ring)
  · change HasDerivAt (fun x ↦ (b - a) * (ξ x - 2 * ξ x ^ 2 + ξ x ^ 3))
      ((b - a) * (1 - 4 * ξ t + 3 * ξ t ^ 2) / (b - a)) t
    exact (((hξ.sub (hξ2.const_mul 2)).add hξ3).const_mul (b - a)).congr_deriv (by ring)
  · change HasDerivAt (fun x ↦ 3 * ξ x ^ 2 - 2 * ξ x ^ 3)
      ((6 * ξ t - 6 * ξ t ^ 2) / (b - a)) t
    exact ((hξ2.const_mul 3).sub (hξ3.const_mul 2)).congr_deriv (by ring)
  · change HasDerivAt (fun x ↦ (b - a) * (-ξ x ^ 2 + ξ x ^ 3))
      ((b - a) * (-2 * ξ t + 3 * ξ t ^ 2) / (b - a)) t
    exact ((hξ2.neg.add hξ3).const_mul (b - a)).congr_deriv (by ring)

@[simp]
theorem deriv_cubicHermiteShape (a b : ℝ) (r : Fin 4) (t : ℝ) :
    deriv (cubicHermiteShape a b r) t = cubicHermiteShapeDeriv a b r t :=
  (hasDerivAt_cubicHermiteShape a b r t).deriv

/-- Every local cubic Hermite first derivative is smooth (`C^∞`). -/
theorem contDiff_cubicHermiteShapeDeriv (a b : ℝ) (r : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (cubicHermiteShapeDeriv a b r) := by
  have hξ : ContDiff ℝ (⊤ : ℕ∞) fun t ↦ (t - a) / (b - a) :=
    (contDiff_id.sub contDiff_const).div_const _
  fin_cases r
  · exact ((contDiff_const.mul hξ).add (contDiff_const.mul (hξ.pow 2))).div_const _
  · exact (contDiff_const.mul ((contDiff_const.sub (contDiff_const.mul hξ)).add
      (contDiff_const.mul (hξ.pow 2)))).div_const _
  · exact ((contDiff_const.mul hξ).sub (contDiff_const.mul (hξ.pow 2))).div_const _
  · exact (contDiff_const.mul ((contDiff_const.mul hξ).add
      (contDiff_const.mul (hξ.pow 2)))).div_const _

/-- Every local cubic Hermite first derivative is continuous on `ℝ`. -/
theorem continuous_cubicHermiteShapeDeriv (a b : ℝ) (r : Fin 4) :
    Continuous (cubicHermiteShapeDeriv a b r) :=
  (contDiff_cubicHermiteShapeDeriv a b r).continuous

/-- Pointwise differentiability of `cubicHermiteShapeDeriv` with derivative
`cubicHermiteShapeSecondDeriv`. -/
theorem hasDerivAt_cubicHermiteShapeDeriv (a b : ℝ) (r : Fin 4) (t : ℝ) :
    HasDerivAt (cubicHermiteShapeDeriv a b r) (cubicHermiteShapeSecondDeriv a b r t) t := by
  let ξ : ℝ → ℝ := fun x ↦ (x - a) / (b - a)
  have hξ : HasDerivAt ξ (b - a)⁻¹ t :=
    (((hasDerivAt_id t).sub (hasDerivAt_const t a)).div_const (b - a)).congr_deriv (by ring)
  have hξ2 : HasDerivAt (fun x ↦ ξ x ^ 2) (2 * ξ t * (b - a)⁻¹) t :=
    (hξ.pow 2).congr_deriv (by simp)
  fin_cases r
  · change HasDerivAt (fun x ↦ (-6 * ξ x + 6 * ξ x ^ 2) / (b - a))
      ((-6 + 12 * ξ t) / (b - a) ^ 2) t
    refine (((hξ.const_mul (-6)).add (hξ2.const_mul 6)).div_const (b - a)).congr_deriv ?_
    by_cases hba : b - a = 0 <;> [simp [hba]; (field_simp [hba]; ring)]
  · change HasDerivAt (fun x ↦ (b - a) * (1 - 4 * ξ x + 3 * ξ x ^ 2) / (b - a))
      ((-4 + 6 * ξ t) / (b - a)) t
    refine (((((hasDerivAt_const t 1).sub (hξ.const_mul 4)).add
      (hξ2.const_mul 3)).const_mul (b - a)).div_const (b - a)).congr_deriv ?_
    by_cases hba : b - a = 0 <;> [simp [hba]; (field_simp [hba]; ring)]
  · change HasDerivAt (fun x ↦ (6 * ξ x - 6 * ξ x ^ 2) / (b - a))
      ((6 - 12 * ξ t) / (b - a) ^ 2) t
    refine (((hξ.const_mul 6).sub (hξ2.const_mul 6)).div_const (b - a)).congr_deriv ?_
    by_cases hba : b - a = 0 <;> [simp [hba]; (field_simp [hba]; ring)]
  · change HasDerivAt (fun x ↦ (b - a) * (-2 * ξ x + 3 * ξ x ^ 2) / (b - a))
      ((-2 + 6 * ξ t) / (b - a)) t
    refine ((((hξ.const_mul (-2)).add (hξ2.const_mul 3)).const_mul (b - a)).div_const
      (b - a)).congr_deriv ?_
    by_cases hba : b - a = 0 <;> [simp [hba]; (field_simp [hba]; ring)]

@[simp]
theorem deriv_cubicHermiteShapeDeriv (a b : ℝ) (r : Fin 4) (t : ℝ) :
    deriv (cubicHermiteShapeDeriv a b r) t = cubicHermiteShapeSecondDeriv a b r t :=
  (hasDerivAt_cubicHermiteShapeDeriv a b r t).deriv

@[simp]
theorem deriv_deriv_cubicHermiteShape (a b : ℝ) (r : Fin 4) (t : ℝ) :
    deriv (deriv (cubicHermiteShape a b r)) t = cubicHermiteShapeSecondDeriv a b r t := by
  rw [show deriv (cubicHermiteShape a b r) = cubicHermiteShapeDeriv a b r from
    funext (deriv_cubicHermiteShape a b r), deriv_cubicHermiteShapeDeriv]

/-- Every local cubic Hermite second derivative is smooth (`C^∞`). -/
theorem contDiff_cubicHermiteShapeSecondDeriv (a b : ℝ) (r : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (cubicHermiteShapeSecondDeriv a b r) := by
  have hξ : ContDiff ℝ (⊤ : ℕ∞) fun t ↦ (t - a) / (b - a) :=
    (contDiff_id.sub contDiff_const).div_const _
  fin_cases r
  · exact (contDiff_const.add (contDiff_const.mul hξ)).div_const _
  · exact (contDiff_const.add (contDiff_const.mul hξ)).div_const _
  · exact (contDiff_const.sub (contDiff_const.mul hξ)).div_const _
  · exact (contDiff_const.add (contDiff_const.mul hξ)).div_const _

/-- Every local cubic Hermite second derivative is continuous on `ℝ`. -/
theorem continuous_cubicHermiteShapeSecondDeriv (a b : ℝ) (r : Fin 4) :
    Continuous (cubicHermiteShapeSecondDeriv a b r) :=
  (contDiff_cubicHermiteShapeSecondDeriv a b r).continuous

/-! ### 2. Cubic Polynomial Reproduction and Linear Independence -/

private lemma eval_cubic {R : Type*} [CommRing R] (p : Polynomial R)
    (hp : p.natDegree ≤ 3) (x : R) :
    p.eval x = p.coeff 3 * x ^ 3 + p.coeff 2 * x ^ 2 + p.coeff 1 * x + p.coeff 0 := by
  conv_lhs => rw [eq_cubic_of_natDegree_le_three hp]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]

private lemma eval_derivative_cubic {R : Type*} [CommRing R] (p : Polynomial R)
    (hp : p.natDegree ≤ 3) (x : R) :
    p.derivative.eval x = 3 * p.coeff 3 * x ^ 2 + 2 * p.coeff 2 * x + p.coeff 1 := by
  conv_lhs => rw [eq_cubic_of_natDegree_le_three hp]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
    eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_zero,
    zero_mul, zero_add, mul_one, Nat.cast_ofNat]
  ring

/-- Exact reproduction of real polynomials of degree `≤ 3` by the local cubic Hermite shape
functions (`a ≠ b`). -/
theorem eval_eq_cubicHermiteShape {a b : ℝ} (hab : a ≠ b) {p : Polynomial ℝ}
    (hp : p.natDegree ≤ 3) (t : ℝ) :
    p.eval t =
      p.eval a * cubicHermiteShape a b 0 t + p.derivative.eval a * cubicHermiteShape a b 1 t +
        p.eval b * cubicHermiteShape a b 2 t + p.derivative.eval b * cubicHermiteShape a b 3 t := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [eval_cubic p hp t, eval_cubic p hp a, eval_cubic p hp b,
    eval_derivative_cubic p hp a, eval_derivative_cubic p hp b]
  simp only [cubicHermiteShape_zero, cubicHermiteShape_one,
    cubicHermiteShape_two, cubicHermiteShape_three]
  field_simp [hba]; ring

/-- Exact reproduction of complex polynomials of degree `≤ 3` by the complex-lifted local cubic
Hermite shape functions (`a ≠ b`). -/
theorem eval_complex_eq_cubicHermiteShape {a b : ℝ} (hab : a ≠ b) {p : Polynomial ℂ}
    (hp : p.natDegree ≤ 3) (t : ℝ) :
    p.eval (t : ℂ) =
      p.eval (a : ℂ) * (cubicHermiteShape a b 0 t : ℂ) +
        p.derivative.eval (a : ℂ) * (cubicHermiteShape a b 1 t : ℂ) +
        p.eval (b : ℂ) * (cubicHermiteShape a b 2 t : ℂ) +
        p.derivative.eval (b : ℂ) * (cubicHermiteShape a b 3 t : ℂ) := by
  have hba : (b : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hab.symm
  rw [eval_cubic p hp (t : ℂ), eval_cubic p hp (a : ℂ), eval_cubic p hp (b : ℂ),
    eval_derivative_cubic p hp (a : ℂ), eval_derivative_cubic p hp (b : ℂ)]
  simp only [cubicHermiteShape_zero, cubicHermiteShape_one,
    cubicHermiteShape_two, cubicHermiteShape_three, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
  field_simp [hba]; ring

private lemma cubicHermiteShape_vanish_of_eval_points {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    [Algebra ℝ 𝕜] {a b : ℝ} (hab : a ≠ b) (S : Set ℝ)
    (ha : a ∈ S) (h1 : a + (b - a) / 3 ∈ S) (h2 : a + 2 * (b - a) / 3 ∈ S) (hb : b ∈ S)
    (c : Fin 4 → 𝕜)
    (hc : ∀ t ∈ S, ∑ r : Fin 4, c r * algebraMap ℝ 𝕜 (cubicHermiteShape a b r t) = 0) :
    ∀ r, c r = 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hbaK : algebraMap ℝ 𝕜 (b - a) ≠ 0 :=
    fun h ↦ hba ((RingHom.injective (algebraMap ℝ 𝕜)) (h.trans (map_zero _).symm))
  have ha0 := hc a ha
  rw [Fin.sum_univ_four, cubicHermiteShape_zero_left, cubicHermiteShape_one_left,
    cubicHermiteShape_two_left, cubicHermiteShape_three_left] at ha0
  have hc0 : c 0 = 0 := by simpa using ha0
  have hb0 := hc b hb
  rw [Fin.sum_univ_four, cubicHermiteShape_zero_right hab, cubicHermiteShape_one_right,
    cubicHermiteShape_two_right hab, cubicHermiteShape_three_right] at hb0
  have hc2 : c 2 = 0 := by simpa using hb0
  have hξ1 : (a + (b - a) / 3 - a) / (b - a) = 1 / 3 := by field_simp [hba]; ring
  have hξ2 : (a + 2 * (b - a) / 3 - a) / (b - a) = 2 / 3 := by field_simp [hba]; ring
  have he1 := hc _ h1
  rw [Fin.sum_univ_four, hc0, hc2, zero_mul, zero_mul, zero_add, add_zero,
    cubicHermiteShape_one, cubicHermiteShape_three, hξ1] at he1
  have he2 := hc _ h2
  rw [Fin.sum_univ_four, hc0, hc2, zero_mul, zero_mul, zero_add, add_zero,
    cubicHermiteShape_one, cubicHermiteShape_three, hξ2] at he2
  have h41 : ((1 / 3 : ℝ) - 2 * (1 / 3) ^ 2 + (1 / 3) ^ 3) = 4 / 27 := by norm_num
  have h21 : (-(1 / 3 : ℝ) ^ 2 + (1 / 3) ^ 3) = -2 / 27 := by norm_num
  have h22 : ((2 / 3 : ℝ) - 2 * (2 / 3) ^ 2 + (2 / 3) ^ 3) = 2 / 27 := by norm_num
  have h42 : (-(2 / 3 : ℝ) ^ 2 + (2 / 3) ^ 3) = -4 / 27 := by norm_num
  rw [h41, h21] at he1; rw [h22, h42] at he2
  have he1' : algebraMap ℝ 𝕜 (b - a) * (4 * c 1 - 2 * c 3) = 0 := by
    have hs : c 1 * algebraMap ℝ 𝕜 ((b - a) * (4 / 27)) +
        c 3 * algebraMap ℝ 𝕜 ((b - a) * (-2 / 27)) =
        algebraMap ℝ 𝕜 (b - a) * (4 * c 1 - 2 * c 3) / 27 := by
      simp only [map_mul, map_div₀, map_neg, map_ofNat]; ring
    rw [hs, div_eq_zero_iff] at he1
    exact he1.resolve_right (by norm_num)
  have he2' : algebraMap ℝ 𝕜 (b - a) * (2 * c 1 - 4 * c 3) = 0 := by
    have hs : c 1 * algebraMap ℝ 𝕜 ((b - a) * (2 / 27)) +
        c 3 * algebraMap ℝ 𝕜 ((b - a) * (-4 / 27)) =
        algebraMap ℝ 𝕜 (b - a) * (2 * c 1 - 4 * c 3) / 27 := by
      simp only [map_mul, map_div₀, map_neg, map_ofNat]; ring
    rw [hs, div_eq_zero_iff] at he2
    exact he2.resolve_right (by norm_num)
  have eq1 : 4 * c 1 - 2 * c 3 = 0 := (mul_eq_zero.mp he1').resolve_left hbaK
  have eq2 : 2 * c 1 - 4 * c 3 = 0 := (mul_eq_zero.mp he2').resolve_left hbaK
  have h6c1 : (6 : 𝕜) * c 1 = 0 := by linear_combination 2 * eq1 - eq2
  have hc1 : c 1 = 0 := (mul_eq_zero.mp h6c1).resolve_left (by norm_num)
  have hc3 : c 3 = 0 := by
    have h2c3 : (2 : 𝕜) * c 3 = 0 := by linear_combination -eq1 + 4 * hc1
    exact (mul_eq_zero.mp h2c3).resolve_left (by norm_num)
  intro r; fin_cases r <;> assumption

/-- Linear independence of the local cubic Hermite shape functions over `ℝ` (`a ≠ b`). -/
theorem linearIndependent_cubicHermiteShape {a b : ℝ} (hab : a ≠ b) :
    LinearIndependent ℝ (cubicHermiteShape a b) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  exact cubicHermiteShape_vanish_of_eval_points hab univ (mem_univ a) (mem_univ _) (mem_univ _)
    (mem_univ b) c fun t _ ↦ by simpa using congr_fun hc t

/-- Linear independence of the complex-lifted cubic Hermite shape functions over `ℂ` (`a ≠ b`). -/
theorem linearIndependent_cubicHermiteShape_complex {a b : ℝ} (hab : a ≠ b) :
    LinearIndependent ℂ (fun r t ↦ (cubicHermiteShape a b r t : ℂ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  exact cubicHermiteShape_vanish_of_eval_points hab univ (mem_univ a) (mem_univ _) (mem_univ _)
    (mem_univ b) c fun t _ ↦ by simpa [Algebra.algebraMap_eq_smul_one] using congr_fun hc t

/-- Linear independence of the local cubic Hermite shape functions restricted to `[a, b]` over `ℝ`
whenever `a < b`. -/
theorem linearIndependent_cubicHermiteShape_restrict {a b : ℝ} (hab : a < b) :
    LinearIndependent ℝ (fun r (t : Icc a b) ↦ cubicHermiteShape a b r t) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hba : 0 < b - a := sub_pos.mpr hab
  exact cubicHermiteShape_vanish_of_eval_points hab.ne (Icc a b) ⟨le_rfl, hab.le⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨hab.le, le_rfl⟩ c fun t ht ↦ by
      simpa using congr_fun hc ⟨t, ht⟩

/-- Linear independence of the complex-lifted cubic Hermite shape functions restricted to `[a, b]`
over `ℂ` whenever `a < b`. -/
theorem linearIndependent_cubicHermiteShape_complex_restrict {a b : ℝ} (hab : a < b) :
    LinearIndependent ℂ (fun r (t : Icc a b) ↦ (cubicHermiteShape a b r t : ℂ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hba : 0 < b - a := sub_pos.mpr hab
  exact cubicHermiteShape_vanish_of_eval_points hab.ne (Icc a b) ⟨le_rfl, hab.le⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨hab.le, le_rfl⟩ c fun t ht ↦ by
      simpa [Algebra.algebraMap_eq_smul_one] using congr_fun hc ⟨t, ht⟩

/-! ### 3. Element `4 × 4` Mass, Gradient Stiffness, and Bending Matrices -/

/-- Local cubic Hermite element mass matrix `M_{i, j} = ∫_a^b H_i(t) H_j(t) dt`. -/
def elementHermiteMassMatrix (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ ∫ t in a..b, cubicHermiteShape a b i t * cubicHermiteShape a b j t

/-- Definitional formula for `elementHermiteMassMatrix`. -/
theorem elementHermiteMassMatrix_def (a b : ℝ) :
    elementHermiteMassMatrix a b =
      Matrix.of fun i j ↦ ∫ t in a..b, cubicHermiteShape a b i t * cubicHermiteShape a b j t := rfl

@[simp, grind =]
theorem elementHermiteMassMatrix_apply (a b : ℝ) (i j : Fin 4) :
    elementHermiteMassMatrix a b i j =
      ∫ t in a..b, cubicHermiteShape a b i t * cubicHermiteShape a b j t := rfl

/-- Symmetry of the local cubic Hermite element mass matrix. -/
theorem elementHermiteMassMatrix_isSymm (a b : ℝ) : (elementHermiteMassMatrix a b).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, elementHermiteMassMatrix_apply, mul_comm]

/-- Hermitian property of the real symmetric local cubic Hermite element mass matrix. -/
theorem elementHermiteMassMatrix_isHermitian (a b : ℝ) :
    (elementHermiteMassMatrix a b).IsHermitian :=
  elementHermiteMassMatrix_isSymm a b

/-- Quadratic-form integral representation for the local cubic Hermite element mass matrix. -/
theorem dotProduct_elementHermiteMassMatrix_mulVec (a b : ℝ) (v : Fin 4 → ℝ) :
    v ⬝ᵥ (elementHermiteMassMatrix a b *ᵥ v) =
      ∫ t in a..b, (∑ r : Fin 4, v r * cubicHermiteShape a b r t) ^ 2 :=
  dotProduct_gramMatrix_mulVec (continuous_cubicHermiteShape a b) v

/-- Exact `L²` faithfulness of the local cubic Hermite shape functions on `[a, b]` (`a < b`). -/
theorem integral_sq_sum_cubicHermiteShape_eq_zero_iff {a b : ℝ} (hab : a < b) (v : Fin 4 → ℝ) :
    (∫ t in a..b, (∑ r : Fin 4, v r * cubicHermiteShape a b r t) ^ 2) = 0 ↔ v = 0 := by
  have hcont : Continuous fun t ↦ ∑ r : Fin 4, v r * cubicHermiteShape a b r t :=
    continuous_finsetSum _ fun r _ ↦ continuous_const.mul (continuous_cubicHermiteShape a b r)
  rw [integral_sq_eq_zero_iff_of_continuous hab hcont]
  constructor
  · intro hzero
    have hba : 0 < b - a := sub_pos.mpr hab
    exact funext (cubicHermiteShape_vanish_of_eval_points hab.ne (Icc a b) ⟨le_rfl, hab.le⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨hab.le, le_rfl⟩ v fun t ht ↦ by
        simpa using hzero t ht)
  · rintro rfl t _; simp

/-- The local cubic Hermite element mass matrix is positive definite whenever `a < b`. -/
theorem posDef_elementHermiteMassMatrix {a b : ℝ} (hab : a < b) :
    (elementHermiteMassMatrix a b).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨elementHermiteMassMatrix_isHermitian a b, fun v hv ↦ ?_⟩
  rw [star_trivial, dotProduct_elementHermiteMassMatrix_mulVec]
  have hnn : 0 ≤ ∫ t in a..b, (∑ r : Fin 4, v r * cubicHermiteShape a b r t) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  exact lt_of_le_of_ne hnn
    (Ne.symm ((integral_sq_sum_cubicHermiteShape_eq_zero_iff hab v).not.mpr hv))

private lemma int_symm {a b : ℝ} {f g : ℝ → ℝ} {v : ℝ}
    (h : (∫ t in a..b, f t * g t) = v) : (∫ t in a..b, g t * f t) = v := by
  simpa only [mul_comm] using h

private lemma integral_hermite_mass_entry {a b : ℝ} (hab : a ≠ b) (i j : Fin 4)
    (c₆ c₅ c₄ c₃ c₂ c₁ c₀ v : ℝ)
    (hpoly : ∀ t, cubicHermiteShape a b i t * cubicHermiteShape a b j t =
      c₆ * ((t - a) / (b - a)) ^ 6 + c₅ * ((t - a) / (b - a)) ^ 5 +
        c₄ * ((t - a) / (b - a)) ^ 4 + c₃ * ((t - a) / (b - a)) ^ 3 +
        c₂ * ((t - a) / (b - a)) ^ 2 + c₁ * ((t - a) / (b - a)) + c₀)
    (hval : c₆ / 7 + c₅ / 6 + c₄ / 5 + c₃ / 4 + c₂ / 3 + c₁ / 2 + c₀ = v / 420) :
    (∫ t in a..b, cubicHermiteShape a b i t * cubicHermiteShape a b j t) =
      ((b - a) / 420) * v := by
  rw [show (fun t ↦ cubicHermiteShape a b i t * cubicHermiteShape a b j t) = _ from funext hpoly,
    integral_affine_poly6 hab, hval]
  ring

/-- Explicit `4 × 4` closed form for the local cubic Hermite element mass matrix (`a ≠ b`). -/
theorem elementHermiteMassMatrix_eq {a b : ℝ} (hab : a ≠ b) :
    elementHermiteMassMatrix a b =
      let h := b - a
      (h / 420) • Matrix.of fun i j ↦ match i with
        | ⟨0, _⟩ => ![156, 22 * h, 54, -13 * h] j
        | ⟨1, _⟩ => ![22 * h, 4 * h ^ 2, 13 * h, -3 * h ^ 2] j
        | ⟨2, _⟩ => ![54, 13 * h, 156, -22 * h] j
        | ⟨3, _⟩ => ![-13 * h, -3 * h ^ 2, -22 * h, 4 * h ^ 2] j := by
  let h := b - a
  have h01 : (∫ t in a..b, cubicHermiteShape a b 0 t * cubicHermiteShape a b 1 t) =
      (h / 420) * (22 * h) := integral_hermite_mass_entry hab 0 1 (2 * h) (-7 * h) (8 * h)
    (-2 * h) (-2 * h) h 0 (22 * h) (fun t ↦ by simp [h]; ring) (by ring)
  have h02 : (∫ t in a..b, cubicHermiteShape a b 0 t * cubicHermiteShape a b 2 t) =
      (h / 420) * 54 := integral_hermite_mass_entry hab 0 2 (-4) 12 (-9) (-2) 3 0 0 54
    (fun t ↦ by simp; ring) (by norm_num)
  have h03 : (∫ t in a..b, cubicHermiteShape a b 0 t * cubicHermiteShape a b 3 t) =
      (h / 420) * (-13 * h) := integral_hermite_mass_entry hab 0 3 (2 * h) (-5 * h) (3 * h) h
    (-h) 0 0 (-13 * h) (fun t ↦ by simp [h]; ring) (by ring)
  have h12 : (∫ t in a..b, cubicHermiteShape a b 1 t * cubicHermiteShape a b 2 t) =
      (h / 420) * (13 * h) := integral_hermite_mass_entry hab 1 2 (-2 * h) (7 * h) (-8 * h)
    (3 * h) 0 0 0 (13 * h) (fun t ↦ by simp [h]; ring) (by ring)
  have h13 : (∫ t in a..b, cubicHermiteShape a b 1 t * cubicHermiteShape a b 3 t) =
      (h / 420) * (-3 * h ^ 2) := integral_hermite_mass_entry hab 1 3 (h ^ 2) (-3 * h ^ 2)
    (3 * h ^ 2) (-h ^ 2) 0 0 0 (-3 * h ^ 2) (fun t ↦ by simp [h]; ring) (by ring)
  have h23 : (∫ t in a..b, cubicHermiteShape a b 2 t * cubicHermiteShape a b 3 t) =
      (h / 420) * (-22 * h) := integral_hermite_mass_entry hab 2 3 (-2 * h) (5 * h) (-3 * h)
    0 0 0 0 (-22 * h) (fun t ↦ by simp [h]; ring) (by ring)
  ext i j
  rw [elementHermiteMassMatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  fin_cases i <;> fin_cases j
  · exact integral_hermite_mass_entry hab 0 0 4 (-12) 9 4 (-6) 0 1 156
      (fun t ↦ by simp; ring) (by norm_num)
  · exact h01
  · exact h02
  · exact h03
  · exact int_symm h01
  · exact integral_hermite_mass_entry hab 1 1 (h ^ 2) (-4 * h ^ 2) (6 * h ^ 2) (-4 * h ^ 2)
      (h ^ 2) 0 0 (4 * h ^ 2) (fun t ↦ by simp [h]; ring) (by ring)
  · exact h12
  · exact h13
  · exact int_symm h02
  · exact int_symm h12
  · exact integral_hermite_mass_entry hab 2 2 4 (-12) 9 0 0 0 0 156
      (fun t ↦ by simp; ring) (by norm_num)
  · exact h23
  · exact int_symm h03
  · exact int_symm h13
  · exact int_symm h23
  · exact integral_hermite_mass_entry hab 3 3 (h ^ 2) (-2 * h ^ 2) (h ^ 2) 0 0 0 0 (4 * h ^ 2)
      (fun t ↦ by simp [h]; ring) (by ring)

/-- Local cubic Hermite element gradient stiffness matrix
`S_{i, j} = ∫_a^b H'_i(t) H'_j(t) dt`. -/
def elementHermiteStiffnessMatrix (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    ∫ t in a..b, cubicHermiteShapeDeriv a b i t * cubicHermiteShapeDeriv a b j t

/-- Definitional formula for `elementHermiteStiffnessMatrix`. -/
theorem elementHermiteStiffnessMatrix_def (a b : ℝ) :
    elementHermiteStiffnessMatrix a b =
      Matrix.of fun i j ↦
        ∫ t in a..b, cubicHermiteShapeDeriv a b i t * cubicHermiteShapeDeriv a b j t := rfl

@[simp, grind =]
theorem elementHermiteStiffnessMatrix_apply (a b : ℝ) (i j : Fin 4) :
    elementHermiteStiffnessMatrix a b i j =
      ∫ t in a..b, cubicHermiteShapeDeriv a b i t * cubicHermiteShapeDeriv a b j t := rfl

/-- Symmetry of the local cubic Hermite element gradient stiffness matrix. -/
theorem elementHermiteStiffnessMatrix_isSymm (a b : ℝ) :
    (elementHermiteStiffnessMatrix a b).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, elementHermiteStiffnessMatrix_apply, mul_comm]

/-- Hermitian property of the real symmetric local cubic Hermite gradient stiffness matrix. -/
theorem elementHermiteStiffnessMatrix_isHermitian (a b : ℝ) :
    (elementHermiteStiffnessMatrix a b).IsHermitian :=
  elementHermiteStiffnessMatrix_isSymm a b

/-- Quadratic-form integral representation for `elementHermiteStiffnessMatrix`. -/
theorem dotProduct_elementHermiteStiffnessMatrix_mulVec (a b : ℝ) (v : Fin 4 → ℝ) :
    v ⬝ᵥ (elementHermiteStiffnessMatrix a b *ᵥ v) =
      ∫ t in a..b, (∑ r : Fin 4, v r * cubicHermiteShapeDeriv a b r t) ^ 2 :=
  dotProduct_gramMatrix_mulVec (continuous_cubicHermiteShapeDeriv a b) v

private lemma integral_hermite_stiff_entry {a b : ℝ} (hab : a ≠ b) (i j : Fin 4)
    (c₄ c₃ c₂ c₁ c₀ v : ℝ)
    (hpoly : ∀ t, cubicHermiteShapeDeriv a b i t * cubicHermiteShapeDeriv a b j t =
      ((b - a) ^ 2)⁻¹ *
        (0 * ((t - a) / (b - a)) ^ 6 + 0 * ((t - a) / (b - a)) ^ 5 +
          c₄ * ((t - a) / (b - a)) ^ 4 + c₃ * ((t - a) / (b - a)) ^ 3 +
          c₂ * ((t - a) / (b - a)) ^ 2 + c₁ * ((t - a) / (b - a)) + c₀))
    (hval : c₄ / 5 + c₃ / 4 + c₂ / 3 + c₁ / 2 + c₀ = v / 30) :
    (∫ t in a..b, cubicHermiteShapeDeriv a b i t * cubicHermiteShapeDeriv a b j t) =
      (30 * (b - a))⁻¹ * v := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [show (fun t ↦ cubicHermiteShapeDeriv a b i t * cubicHermiteShapeDeriv a b j t) = _ from
      funext hpoly, intervalIntegral.integral_const_mul, integral_affine_poly6 hab]
  have hval' : (0 : ℝ) / 7 + 0 / 6 + c₄ / 5 + c₃ / 4 + c₂ / 3 + c₁ / 2 + c₀ = v / 30 := by
    rw [zero_div, zero_div, zero_add, zero_add]; exact hval
  rw [hval']; field_simp [hba]

/-- Explicit `4 × 4` closed form for the local cubic Hermite gradient stiffness matrix (`a ≠ b`). -/
theorem elementHermiteStiffnessMatrix_eq {a b : ℝ} (hab : a ≠ b) :
    elementHermiteStiffnessMatrix a b =
      let h := b - a
      (30 * h)⁻¹ • Matrix.of fun i j ↦ match i with
        | ⟨0, _⟩ => ![36, 3 * h, -36, 3 * h] j
        | ⟨1, _⟩ => ![3 * h, 4 * h ^ 2, -3 * h, -h ^ 2] j
        | ⟨2, _⟩ => ![-36, -3 * h, 36, -3 * h] j
        | ⟨3, _⟩ => ![3 * h, -h ^ 2, -3 * h, 4 * h ^ 2] j := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  let h := b - a
  have h01 : (∫ t in a..b, cubicHermiteShapeDeriv a b 0 t * cubicHermiteShapeDeriv a b 1 t) =
      (30 * h)⁻¹ * (3 * h) := integral_hermite_stiff_entry hab 0 1 (18 * h) (-42 * h) (30 * h)
    (-6 * h) 0 (3 * h) (fun t ↦ by
      simp only [cubicHermiteShapeDeriv_zero, cubicHermiteShapeDeriv_one_of_ne hab, h]
      field_simp [hba]; ring) (by ring)
  have h02 : (∫ t in a..b, cubicHermiteShapeDeriv a b 0 t * cubicHermiteShapeDeriv a b 2 t) =
      (30 * h)⁻¹ * (-36) := integral_hermite_stiff_entry hab 0 2 (-36) 72 (-36) 0 0 (-36)
    (fun t ↦ by
      simp only [cubicHermiteShapeDeriv_zero, cubicHermiteShapeDeriv_two]
      field_simp [hba]; ring) (by norm_num)
  have h03 : (∫ t in a..b, cubicHermiteShapeDeriv a b 0 t * cubicHermiteShapeDeriv a b 3 t) =
      (30 * h)⁻¹ * (3 * h) := integral_hermite_stiff_entry hab 0 3 (18 * h) (-30 * h) (12 * h)
    0 0 (3 * h) (fun t ↦ by
      simp only [cubicHermiteShapeDeriv_zero, cubicHermiteShapeDeriv_three_of_ne hab, h]
      field_simp [hba]; ring) (by ring)
  have h12 : (∫ t in a..b, cubicHermiteShapeDeriv a b 1 t * cubicHermiteShapeDeriv a b 2 t) =
      (30 * h)⁻¹ * (-3 * h) := integral_hermite_stiff_entry hab 1 2 (-18 * h) (42 * h) (-30 * h)
    (6 * h) 0 (-3 * h) (fun t ↦ by
      simp only [cubicHermiteShapeDeriv_one_of_ne hab, cubicHermiteShapeDeriv_two, h]
      field_simp [hba]; ring) (by ring)
  have h13 : (∫ t in a..b, cubicHermiteShapeDeriv a b 1 t * cubicHermiteShapeDeriv a b 3 t) =
      (30 * h)⁻¹ * (-h ^ 2) := integral_hermite_stiff_entry hab 1 3 (9 * h ^ 2) (-18 * h ^ 2)
    (11 * h ^ 2) (-2 * h ^ 2) 0 (-h ^ 2) (fun t ↦ by
      simp only [cubicHermiteShapeDeriv_one_of_ne hab, cubicHermiteShapeDeriv_three_of_ne hab, h]
      field_simp [hba]; ring) (by ring)
  have h23 : (∫ t in a..b, cubicHermiteShapeDeriv a b 2 t * cubicHermiteShapeDeriv a b 3 t) =
      (30 * h)⁻¹ * (-3 * h) := integral_hermite_stiff_entry hab 2 3 (-18 * h) (30 * h) (-12 * h)
    0 0 (-3 * h) (fun t ↦ by
      simp only [cubicHermiteShapeDeriv_two, cubicHermiteShapeDeriv_three_of_ne hab, h]
      field_simp [hba]; ring) (by ring)
  ext i j
  rw [elementHermiteStiffnessMatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  fin_cases i <;> fin_cases j
  · exact integral_hermite_stiff_entry hab 0 0 36 (-72) 36 0 0 36
      (fun t ↦ by simp only [cubicHermiteShapeDeriv_zero]; field_simp [hba]; ring) (by norm_num)
  · exact h01
  · exact h02
  · exact h03
  · exact int_symm h01
  · exact integral_hermite_stiff_entry hab 1 1 (9 * h ^ 2) (-24 * h ^ 2) (22 * h ^ 2)
      (-8 * h ^ 2) (h ^ 2) (4 * h ^ 2) (fun t ↦ by
        simp only [cubicHermiteShapeDeriv_one_of_ne hab, h]; field_simp [hba]; ring) (by ring)
  · exact h12
  · exact h13
  · exact int_symm h02
  · exact int_symm h12
  · exact integral_hermite_stiff_entry hab 2 2 36 (-72) 36 0 0 36
      (fun t ↦ by simp only [cubicHermiteShapeDeriv_two]; field_simp [hba]; ring) (by norm_num)
  · exact h23
  · exact int_symm h03
  · exact int_symm h13
  · exact int_symm h23
  · exact integral_hermite_stiff_entry hab 3 3 (9 * h ^ 2) (-12 * h ^ 2) (4 * h ^ 2) 0 0
      (4 * h ^ 2) (fun t ↦ by
        simp only [cubicHermiteShapeDeriv_three_of_ne hab, h]; field_simp [hba]; ring) (by ring)

/-- The local cubic Hermite gradient stiffness matrix is positive semidefinite for `a < b`. -/
theorem posSemidef_elementHermiteStiffnessMatrix {a b : ℝ} (hab : a < b) :
    (elementHermiteStiffnessMatrix a b).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨elementHermiteStiffnessMatrix_isHermitian a b, fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_elementHermiteStiffnessMatrix_mulVec]
  exact intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _

/-- The constant-mode vector `![1, 0, 1, 0]` lies in the nullspace of
`elementHermiteStiffnessMatrix a b`. -/
@[simp]
theorem elementHermiteStiffnessMatrix_mulVec_const (a b : ℝ) :
    elementHermiteStiffnessMatrix a b *ᵥ ![1, 0, 1, 0] = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, elementHermiteStiffnessMatrix_apply]
  have hint : ∀ j : Fin 4, IntervalIntegrable
      (fun t ↦ cubicHermiteShapeDeriv a b i t * cubicHermiteShapeDeriv a b j t)
      MeasureTheory.volume a b := fun j ↦
    ((continuous_cubicHermiteShapeDeriv a b i).mul
      (continuous_cubicHermiteShapeDeriv a b j)).intervalIntegrable a b
  rw [mul_one, mul_zero, mul_one, mul_zero, add_zero, add_zero,
    ← intervalIntegral.integral_add (hint 0) (hint 2)]
  have hz : (fun t ↦ cubicHermiteShapeDeriv a b i t * cubicHermiteShapeDeriv a b 0 t +
      cubicHermiteShapeDeriv a b i t * cubicHermiteShapeDeriv a b 2 t) = fun _ ↦ 0 := by
    ext t; rw [← mul_add, cubicHermiteShapeDeriv_zero_add_two, mul_zero]
  rw [hz, intervalIntegral.integral_zero]

/-- Kernel characterization of `elementHermiteStiffnessMatrix a b` (`a < b`): vanishing gradient
energy iff the combination is constant (`v 0 = v 2 ∧ v 1 = 0 ∧ v 3 = 0`). -/
theorem dotProduct_elementHermiteStiffnessMatrix_mulVec_eq_zero_iff {a b : ℝ} (hab : a < b)
    (v : Fin 4 → ℝ) :
    v ⬝ᵥ (elementHermiteStiffnessMatrix a b *ᵥ v) = 0 ↔ v 0 = v 2 ∧ v 1 = 0 ∧ v 3 = 0 := by
  rw [dotProduct_elementHermiteStiffnessMatrix_mulVec]
  have hcont : Continuous fun t ↦ ∑ r : Fin 4, v r * cubicHermiteShapeDeriv a b r t :=
    continuous_finsetSum _ fun r _ ↦
      continuous_const.mul (continuous_cubicHermiteShapeDeriv a b r)
  rw [integral_sq_eq_zero_iff_of_continuous hab hcont]
  constructor
  · intro hzero
    have ha := hzero a ⟨le_rfl, hab.le⟩
    have hb := hzero b ⟨hab.le, le_rfl⟩
    have hm := hzero ((a + b) / 2) ⟨by linarith, by linarith⟩
    rw [Fin.sum_univ_four] at ha hb hm
    simp only [cubicHermiteShapeDeriv_left hab.ne, cubicHermiteShapeDeriv_right hab.ne] at ha hb
    have hv1 : v 1 = 0 := by simpa using ha
    have hv3 : v 3 = 0 := by simpa using hb
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hξ : (((a + b) / 2 - a) / (b - a)) = 1 / 2 := by field_simp [hba]; ring
    rw [hv1, hv3, zero_mul, zero_mul, add_zero, add_zero,
      cubicHermiteShapeDeriv_zero, cubicHermiteShapeDeriv_two, hξ] at hm
    have hsimp : v 0 * ((-6 * (1 / 2 : ℝ) + 6 * (1 / 2) ^ 2) / (b - a)) +
        v 2 * ((6 * (1 / 2) - 6 * (1 / 2) ^ 2) / (b - a)) =
        (-3 / 2) * (v 0 - v 2) / (b - a) := by ring
    rw [hsimp, div_eq_zero_iff, mul_eq_zero] at hm
    have hv02 : v 0 = v 2 := by linarith [(hm.resolve_right hba).resolve_left (by norm_num)]
    exact ⟨hv02, hv1, hv3⟩
  · rintro ⟨h02, h1, h3⟩ t _
    rw [Fin.sum_univ_four, h1, h3, zero_mul, zero_mul, add_zero, add_zero, h02, ← mul_add,
      cubicHermiteShapeDeriv_zero_add_two, mul_zero]

/-- Local Euler–Bernoulli cubic Hermite element bending matrix
`K_{i, j} = ∫_a^b H''_i(t) H''_j(t) dt`. -/
def elementHermiteBendingMatrix (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    ∫ t in a..b, cubicHermiteShapeSecondDeriv a b i t * cubicHermiteShapeSecondDeriv a b j t

/-- Definitional formula for `elementHermiteBendingMatrix`. -/
theorem elementHermiteBendingMatrix_def (a b : ℝ) :
    elementHermiteBendingMatrix a b =
      Matrix.of fun i j ↦ ∫ t in a..b,
        cubicHermiteShapeSecondDeriv a b i t * cubicHermiteShapeSecondDeriv a b j t := rfl

@[simp, grind =]
theorem elementHermiteBendingMatrix_apply (a b : ℝ) (i j : Fin 4) :
    elementHermiteBendingMatrix a b i j = ∫ t in a..b,
      cubicHermiteShapeSecondDeriv a b i t * cubicHermiteShapeSecondDeriv a b j t := rfl

/-- Symmetry of the local cubic Hermite element bending matrix. -/
theorem elementHermiteBendingMatrix_isSymm (a b : ℝ) :
    (elementHermiteBendingMatrix a b).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, elementHermiteBendingMatrix_apply, mul_comm]

/-- Hermitian property of the real symmetric local cubic Hermite element bending matrix. -/
theorem elementHermiteBendingMatrix_isHermitian (a b : ℝ) :
    (elementHermiteBendingMatrix a b).IsHermitian :=
  elementHermiteBendingMatrix_isSymm a b

/-- Quadratic-form integral representation for `elementHermiteBendingMatrix`. -/
theorem dotProduct_elementHermiteBendingMatrix_mulVec (a b : ℝ) (v : Fin 4 → ℝ) :
    v ⬝ᵥ (elementHermiteBendingMatrix a b *ᵥ v) =
      ∫ t in a..b, (∑ r : Fin 4, v r * cubicHermiteShapeSecondDeriv a b r t) ^ 2 :=
  dotProduct_gramMatrix_mulVec (continuous_cubicHermiteShapeSecondDeriv a b) v

private lemma integral_hermite_bend_entry {a b : ℝ} (hab : a ≠ b) (i j : Fin 4)
    (c₂ c₁ c₀ v : ℝ)
    (hpoly : ∀ t, cubicHermiteShapeSecondDeriv a b i t * cubicHermiteShapeSecondDeriv a b j t =
      ((b - a) ^ 4)⁻¹ *
        (0 * ((t - a) / (b - a)) ^ 6 + 0 * ((t - a) / (b - a)) ^ 5 +
          0 * ((t - a) / (b - a)) ^ 4 + 0 * ((t - a) / (b - a)) ^ 3 +
          c₂ * ((t - a) / (b - a)) ^ 2 + c₁ * ((t - a) / (b - a)) + c₀))
    (hval : c₂ / 3 + c₁ / 2 + c₀ = v) :
    (∫ t in a..b, cubicHermiteShapeSecondDeriv a b i t * cubicHermiteShapeSecondDeriv a b j t) =
      ((b - a) ^ 3)⁻¹ * v := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [show (fun t ↦ cubicHermiteShapeSecondDeriv a b i t *
        cubicHermiteShapeSecondDeriv a b j t) = _ from funext hpoly,
    intervalIntegral.integral_const_mul, integral_affine_poly6 hab]
  have hval' : (0 : ℝ) / 7 + 0 / 6 + 0 / 5 + 0 / 4 + c₂ / 3 + c₁ / 2 + c₀ = v := by
    simp only [zero_div, zero_add]; exact hval
  rw [hval']; field_simp [hba]

/-- Explicit `4 × 4` closed form for the Euler–Bernoulli element bending matrix (`a ≠ b`):
`(b - a)⁻³ • [[12, 6h, -12, 6h], [6h, 4h², -6h, 2h²], [-12, -6h, 12, -6h], [6h, 2h², -6h, 4h²]]`.
-/
theorem elementHermiteBendingMatrix_eq {a b : ℝ} (hab : a ≠ b) :
    elementHermiteBendingMatrix a b =
      let h := b - a
      (h ^ 3)⁻¹ • Matrix.of fun i j ↦ match i with
        | ⟨0, _⟩ => ![12, 6 * h, -12, 6 * h] j
        | ⟨1, _⟩ => ![6 * h, 4 * h ^ 2, -6 * h, 2 * h ^ 2] j
        | ⟨2, _⟩ => ![-12, -6 * h, 12, -6 * h] j
        | ⟨3, _⟩ => ![6 * h, 2 * h ^ 2, -6 * h, 4 * h ^ 2] j := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  let h := b - a
  have h01 : (∫ t in a..b, cubicHermiteShapeSecondDeriv a b 0 t *
        cubicHermiteShapeSecondDeriv a b 1 t) = ((b - a) ^ 3)⁻¹ * (6 * h) :=
    integral_hermite_bend_entry hab 0 1 (72 * h) (-84 * h) (24 * h) (6 * h)
      (fun t ↦ by simp [h]; field_simp [hba]; ring) (by ring)
  have h02 : (∫ t in a..b, cubicHermiteShapeSecondDeriv a b 0 t *
        cubicHermiteShapeSecondDeriv a b 2 t) = ((b - a) ^ 3)⁻¹ * (-12) :=
    integral_hermite_bend_entry hab 0 2 (-144) 144 (-36) (-12)
      (fun t ↦ by simp; field_simp [hba]; ring) (by norm_num)
  have h03 : (∫ t in a..b, cubicHermiteShapeSecondDeriv a b 0 t *
        cubicHermiteShapeSecondDeriv a b 3 t) = ((b - a) ^ 3)⁻¹ * (6 * h) :=
    integral_hermite_bend_entry hab 0 3 (72 * h) (-60 * h) (12 * h) (6 * h)
      (fun t ↦ by simp [h]; field_simp [hba]; ring) (by ring)
  have h12 : (∫ t in a..b, cubicHermiteShapeSecondDeriv a b 1 t *
        cubicHermiteShapeSecondDeriv a b 2 t) = ((b - a) ^ 3)⁻¹ * (-6 * h) :=
    integral_hermite_bend_entry hab 1 2 (-72 * h) (84 * h) (-24 * h) (-6 * h)
      (fun t ↦ by simp [h]; field_simp [hba]; ring) (by ring)
  have h13 : (∫ t in a..b, cubicHermiteShapeSecondDeriv a b 1 t *
        cubicHermiteShapeSecondDeriv a b 3 t) = ((b - a) ^ 3)⁻¹ * (2 * h ^ 2) :=
    integral_hermite_bend_entry hab 1 3 (36 * h ^ 2) (-36 * h ^ 2) (8 * h ^ 2) (2 * h ^ 2)
      (fun t ↦ by simp [h]; field_simp [hba]; ring) (by ring)
  have h23 : (∫ t in a..b, cubicHermiteShapeSecondDeriv a b 2 t *
        cubicHermiteShapeSecondDeriv a b 3 t) = ((b - a) ^ 3)⁻¹ * (-6 * h) :=
    integral_hermite_bend_entry hab 2 3 (-72 * h) (60 * h) (-12 * h) (-6 * h)
      (fun t ↦ by simp [h]; field_simp [hba]; ring) (by ring)
  ext i j
  rw [elementHermiteBendingMatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  fin_cases i <;> fin_cases j
  · exact integral_hermite_bend_entry hab 0 0 144 (-144) 36 12
      (fun t ↦ by simp; field_simp [hba]; ring) (by norm_num)
  · exact h01
  · exact h02
  · exact h03
  · exact int_symm h01
  · exact integral_hermite_bend_entry hab 1 1 (36 * h ^ 2) (-48 * h ^ 2) (16 * h ^ 2) (4 * h ^ 2)
      (fun t ↦ by simp [h]; field_simp [hba]; ring) (by ring)
  · exact h12
  · exact h13
  · exact int_symm h02
  · exact int_symm h12
  · exact integral_hermite_bend_entry hab 2 2 144 (-144) 36 12
      (fun t ↦ by simp; field_simp [hba]; ring) (by norm_num)
  · exact h23
  · exact int_symm h03
  · exact int_symm h13
  · exact int_symm h23
  · exact integral_hermite_bend_entry hab 3 3 (36 * h ^ 2) (-24 * h ^ 2) (4 * h ^ 2) (4 * h ^ 2)
      (fun t ↦ by simp [h]; field_simp [hba]; ring) (by ring)

/-- Exact sum-of-squares formula for the local Euler–Bernoulli bending quadratic form (`a ≠ b`):
`vᵀ K v = (b - a)⁻¹ (v₃ - v₁)² + 12 (b - a)⁻³ (v₂ - v₀ - (b - a)/2 · (v₁ + v₃))²`. -/
theorem dotProduct_elementHermiteBendingMatrix_mulVec_eq {a b : ℝ} (hab : a ≠ b)
    (v : Fin 4 → ℝ) :
    v ⬝ᵥ (elementHermiteBendingMatrix a b *ᵥ v) =
      (b - a)⁻¹ * (v 3 - v 1) ^ 2 +
        12 / (b - a) ^ 3 * (v 2 - v 0 - (b - a) / 2 * (v 1 + v 3)) ^ 2 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [elementHermiteBendingMatrix_eq hab]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hba]; ring

/-- The local Euler–Bernoulli cubic Hermite bending matrix is positive semidefinite for `a < b`. -/
theorem posSemidef_elementHermiteBendingMatrix {a b : ℝ} (hab : a < b) :
    (elementHermiteBendingMatrix a b).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨elementHermiteBendingMatrix_isHermitian a b, fun v ↦ ?_⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [star_trivial, dotProduct_elementHermiteBendingMatrix_mulVec_eq hab.ne v]
  positivity

/-- Any affine-mode vector `![c₀, c₁, c₀ + (b - a) * c₁, c₁]` lies in the nullspace of
`elementHermiteBendingMatrix a b` (`a ≠ b`). -/
theorem elementHermiteBendingMatrix_mulVec_affine {a b : ℝ} (hab : a ≠ b) (c₀ c₁ : ℝ) :
    elementHermiteBendingMatrix a b *ᵥ ![c₀, c₁, c₀ + (b - a) * c₁, c₁] = 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [elementHermiteBendingMatrix_eq hab]
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
  fin_cases i <;> · dsimp; ring

/-- Exact affine kernel characterization for `elementHermiteBendingMatrix a b` (`a < b`):
`v ⬝ᵥ (K *ᵥ v) = 0 ↔ v 2 = v 0 + (b - a) * v 1 ∧ v 3 = v 1`. -/
theorem dotProduct_elementHermiteBendingMatrix_mulVec_eq_zero_iff {a b : ℝ} (hab : a < b)
    (v : Fin 4 → ℝ) :
    v ⬝ᵥ (elementHermiteBendingMatrix a b *ᵥ v) = 0 ↔
      v 2 = v 0 + (b - a) * v 1 ∧ v 3 = v 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [dotProduct_elementHermiteBendingMatrix_mulVec_eq hab.ne v]
  constructor
  · intro hzero
    have h1 : (b - a)⁻¹ * (v 3 - v 1) ^ 2 = 0 := by
      have hn1 : 0 ≤ (b - a)⁻¹ * (v 3 - v 1) ^ 2 := by positivity
      have hn2 : 0 ≤ 12 / (b - a) ^ 3 * (v 2 - v 0 - (b - a) / 2 * (v 1 + v 3)) ^ 2 := by
        positivity
      linarith
    have h2 : 12 / (b - a) ^ 3 * (v 2 - v 0 - (b - a) / 2 * (v 1 + v 3)) ^ 2 = 0 := by
      linarith
    have hv31 : v 3 = v 1 := by
      have hs := sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (inv_ne_zero hba.ne'))
      linarith
    have hv20 : v 2 - v 0 - (b - a) / 2 * (v 1 + v 3) = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left (by positivity))
    rw [hv31] at hv20
    exact ⟨by linarith, hv31⟩
  · rintro ⟨h2, h3⟩
    rw [h2, h3]; ring

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `[0, 1]` -/

/-- Non-vacuity and sharpness witness on `[0, 1]`: the cubic Hermite mass matrix is positive
definite, the gradient stiffness and bending matrices are positive semidefinite, and the bending
matrix is strictly singular on the affine mode `![1, 1, 2, 1]`. -/
theorem exists_elementHermite_unitInterval_witness :
    (elementHermiteMassMatrix 0 1).PosDef ∧
      (elementHermiteStiffnessMatrix 0 1).PosSemidef ∧
      ¬ (elementHermiteStiffnessMatrix 0 1).PosDef ∧
      (elementHermiteBendingMatrix 0 1).PosSemidef ∧
      elementHermiteBendingMatrix 0 1 *ᵥ ![1, 1, 2, 1] = 0 ∧
      ¬ (elementHermiteBendingMatrix 0 1).PosDef := by
  refine ⟨posDef_elementHermiteMassMatrix zero_lt_one,
    posSemidef_elementHermiteStiffnessMatrix zero_lt_one, fun hpd ↦ ?_,
    posSemidef_elementHermiteBendingMatrix zero_lt_one, ?_, fun hpd ↦ ?_⟩
  · have hne : (![1, 0, 1, 0] : Fin 4 → ℝ) ≠ 0 := fun h0 ↦ by
      have := congr_fun h0 0; norm_num at this
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hne
    rw [star_trivial, elementHermiteStiffnessMatrix_mulVec_const, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  · have hmul : elementHermiteBendingMatrix 0 1 *ᵥ ![1, 1, 2, 1] = 0 := by
      convert elementHermiteBendingMatrix_mulVec_affine (zero_ne_one' ℝ) 1 1 using 2; norm_num
    exact hmul
  · have hne : (![1, 1, 2, 1] : Fin 4 → ℝ) ≠ 0 := fun h0 ↦ by
      have := congr_fun h0 0; norm_num at this
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hne
    have hmul : elementHermiteBendingMatrix 0 1 *ᵥ ![1, 1, 2, 1] = 0 := by
      convert elementHermiteBendingMatrix_mulVec_affine (zero_ne_one' ℝ) 1 1 using 2; norm_num
    rw [star_trivial, hmul, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos

/-- Sharpness witness for `a < b` in `posDef_elementHermiteMassMatrix`: at `a = b = 0`, the local
Hermite mass matrix is `0` and therefore not positive definite. -/
theorem not_posDef_elementHermiteMassMatrix_degenerate :
    ¬ (elementHermiteMassMatrix 0 0).PosDef := by
  intro hpd
  have hne : (![1, 0, 0, 0] : Fin 4 → ℝ) ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 0; norm_num at this
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hne
  have hm0 : elementHermiteMassMatrix 0 0 = 0 := by ext i j; simp [elementHermiteMassMatrix_apply]
  rw [star_trivial, hm0, Matrix.zero_mulVec, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Degree-sharpness witness for cubic Hermite reproduction: `X ^ 4` (`natDegree = 4`) is not
reproduced at `t = 1 / 2` on `[0, 1]`. -/
theorem exists_cubicHermite_not_reproduce_quartic :
    ∃ p : Polynomial ℝ, p.natDegree = 4 ∧
      p.eval (1 / 2) ≠
        p.eval 0 * cubicHermiteShape 0 1 0 (1 / 2) +
          p.derivative.eval 0 * cubicHermiteShape 0 1 1 (1 / 2) +
          p.eval 1 * cubicHermiteShape 0 1 2 (1 / 2) +
          p.derivative.eval 1 * cubicHermiteShape 0 1 3 (1 / 2) := by
  refine ⟨X ^ 4, natDegree_X_pow 4, ?_⟩
  simp only [derivative_X_pow, eval_pow, eval_X, cubicHermiteShape_zero, cubicHermiteShape_one,
    cubicHermiteShape_two, cubicHermiteShape_three]
  norm_num

end FiniteElement

end
