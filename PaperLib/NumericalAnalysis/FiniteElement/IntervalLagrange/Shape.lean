module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Local `P¹` and `P²` Lagrange Shape Functions on `[a, b]`

Element-local 1D Lagrange finite element shape functions on an arbitrary interval `[a, b]`:

1. **Local `P¹` (2-node affine)** (`linearNodes`, `linearLagrangeShape`,
   `linearLagrangeShapeDeriv`): Kronecker delta at endpoints, partition of unity, `[0, 1]` bounds on
   `[a, b]`, `C^∞` regularity, derivatives summing to `0`, polynomial reproduction (`natDegree ≤ 1`)
   and linear independence over `ℝ` and `ℂ`, exact element integrals, positive-definite
   `elementP1MassMatrix`, and positive-semidefinite `elementP1StiffnessMatrix` (`![1, 1]` kernel).
2. **Local `P²` (3-node quadratic, arbitrary interior node `c`)** (`quadNodes`, `quadLagrangeShape`,
   `quadLagrangeShapeDeriv`, `quadLagrangeShapeSecondDeriv`): Kronecker delta at `(a, c, b)`,
   partition of unity, `C^∞` regularity, first and second derivatives summing to `0`, polynomial
   reproduction (`natDegree ≤ 2`) and linear independence over `ℝ` and `ℂ` (including restricted to
   `[a, b]`), strict `L²` faithfulness for any `a < c < b`, positive-definite `elementP2MassMatrix`,
   and positive-semidefinite `elementP2StiffnessMatrix` (`mulVec ![1, 1, 1] = 0`).
3. **Midpoint `c = (a + b) / 2` closed forms**: bubble `4 (t - a) (b - t) / (b - a)²`, derivatives,
   second derivative `-8 / (b - a)²`, exact `L²` and `H¹` bubble integrals `8 (b - a) / 15` and
   `16 / (3 (b - a))`, cross-integrals with `P¹` shape functions `(b - a) / 3` and `± 2 / 3`, and
   exact `3 × 3` midpoint element mass and stiffness matrices.
4. **Non-vacuity and sharpness witnesses** on `[0, 1]` (`c = 1 / 2` and `c = 1 / 3`).

## Main declarations (namespace `FiniteElement`)

* `P¹`: `linearNodes`, `linearLagrangeShape`, `linearLagrangeShapeDeriv`,
  `linearLagrangeShape_linearNodes`, `sum_linearLagrangeShape`, `linearLagrangeShape_nonneg`,
  `linearLagrangeShape_le_one`, `contDiff_linearLagrangeShape`, `hasDerivAt_linearLagrangeShape`,
  `deriv_linearLagrangeShape`, `sum_linearLagrangeShapeDeriv`, `eval_eq_linearLagrangeShape`,
  `eval_complex_eq_linearLagrangeShape`, `linearIndependent_linearLagrangeShape`,
  `linearIndependent_linearLagrangeShape_complex`, `integral_linearLagrangeShape_mul`,
  `integral_linearLagrangeShapeDeriv_mul`, `elementP1MassMatrix`, `elementP1MassMatrix_eq`,
  `posDef_elementP1MassMatrix`, `elementP1StiffnessMatrix`, `elementP1StiffnessMatrix_eq`,
  `posSemidef_elementP1StiffnessMatrix`, `elementP1StiffnessMatrix_mulVec_one`,
  `elementP1StiffnessMatrix_mulVec_eq_zero_iff`.
* `P²`: `quadNodes`, `quadLagrangeShape`, `quadLagrangeShapeDeriv`, `quadLagrangeShapeSecondDeriv`,
  `quadLagrangeShape_quadNodes`, `sum_quadLagrangeShape`, `contDiff_quadLagrangeShape`,
  `hasDerivAt_quadLagrangeShape`, `deriv_quadLagrangeShape`, `sum_quadLagrangeShapeDeriv`,
  `hasDerivAt_quadLagrangeShapeDeriv`, `deriv_quadLagrangeShapeDeriv`,
  `deriv_deriv_quadLagrangeShape`, `sum_quadLagrangeShapeSecondDeriv`,
  `eval_eq_sum_quadLagrangeShape`, `eval_complex_eq_sum_quadLagrangeShape`,
  `linearIndependent_quadLagrangeShape`, `linearIndependent_quadLagrangeShape_complex`,
  `linearIndependent_quadLagrangeShape_restrict`,
  `linearIndependent_quadLagrangeShape_complex_restrict`,
  `integral_sq_sum_quadLagrangeShape_eq_zero_iff`, `integral_sq_sum_quadLagrangeShape_pos`,
  `elementP2MassMatrix`, `posDef_elementP2MassMatrix`, `elementP2StiffnessMatrix`,
  `posSemidef_elementP2StiffnessMatrix`, `elementP2StiffnessMatrix_mulVec_one`,
  `dotProduct_elementP2StiffnessMatrix_mulVec_eq_zero_iff`.
* Midpoint `c = (a + b) / 2`: `quadLagrangeShape_midpoint_one`,
  `quadLagrangeShapeDeriv_midpoint_one`, `quadLagrangeShapeSecondDeriv_midpoint_one`,
  `quadLagrangeShape_midpoint_one_nonneg`, `quadLagrangeShape_midpoint_one_le_one`,
  `integral_midpoint_bubble`, `integral_midpoint_bubble_sq`, `integral_midpoint_bubbleDeriv_sq`,
  `integral_linearLagrangeShape_mul_midpoint_bubble`,
  `integral_linearLagrangeShape_mul_midpoint_bubbleDeriv_zero`,
  `integral_linearLagrangeShape_mul_midpoint_bubbleDeriv_one`,
  `integral_linearLagrangeShape_mul_midpoint_bubbleDeriv`,
  `elementP2MassMatrix_midpoint_eq`, `elementP2StiffnessMatrix_midpoint_eq`.
* Witnesses: `exists_elementP1_unitInterval_witness`, `not_posDef_elementP1MassMatrix_degenerate`,
  `exists_elementP2_midpoint_witness`, `exists_elementP2_nonmidpoint_witness`,
  `exists_quadLagrangeShape_neg_on_unitInterval`,
  `exists_linearLagrange_not_reproduce_quadratic`, `exists_quadLagrange_not_reproduce_cubic`,
  `not_posDef_elementP2MassMatrix_degenerate`.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial Set
open scoped BigOperators

namespace FiniteElement

/-! ### Private Algebraic and Integral Helpers -/

private lemma eq_quadratic_of_natDegree_le_two {R : Type*} [Semiring R] {p : Polynomial R}
    (hp : p.natDegree ≤ 2) :
    p = C (p.coeff 2) * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
  ext n
  match n with
  | 0 | 1 | 2 => simp
  | k + 3 =>
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))]
    simp

/-- FTC for a degree-`≤ 4` polynomial in `u(t) = (t - a) / (b - a)`. -/
private lemma integral_affine_poly4 {a b : ℝ} (hab : a ≠ b) (c₄ c₃ c₂ c₁ c₀ : ℝ) :
    (∫ t in a..b,
      (c₄ * ((t - a) / (b - a)) ^ 4 + c₃ * ((t - a) / (b - a)) ^ 3 +
        c₂ * ((t - a) / (b - a)) ^ 2 + c₁ * ((t - a) / (b - a)) + c₀)) =
      (b - a) * (c₄ / 5 + c₃ / 4 + c₂ / 3 + c₁ / 2 + c₀) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  let u : ℝ → ℝ := fun t ↦ (t - a) / (b - a)
  let F : ℝ → ℝ := fun t ↦ (b - a) *
    (c₄ / 5 * u t ^ 5 + c₃ / 4 * u t ^ 4 + c₂ / 3 * u t ^ 3 + c₁ / 2 * u t ^ 2 + c₀ * u t)
  have hu : ∀ t, HasDerivAt u (b - a)⁻¹ t := fun t ↦ by
    have h := ((hasDerivAt_id t).sub (hasDerivAt_const t a)).div_const (b - a)
    exact h.congr_deriv (by ring)
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt F (c₄ * u t ^ 4 + c₃ * u t ^ 3 + c₂ * u t ^ 2 + c₁ * u t + c₀) t := by
    intro t _
    have hpow : ∀ (k : ℕ) (c : ℝ),
        HasDerivAt (fun x ↦ c / (k + 1 : ℝ) * u x ^ (k + 1)) (c * u t ^ k * (b - a)⁻¹) t := by
      intro k c
      have h1 := ((hu t).pow (k + 1)).const_mul (c / (k + 1 : ℝ))
      refine h1.congr_deriv ?_
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp [hk]
    have h5 := hpow 4 c₄
    have h4 := hpow 3 c₃
    have h3 := hpow 2 c₂
    have h2 := hpow 1 c₁
    have h1 := (hu t).const_mul c₀
    have hsum := (((h5.add h4).add h3).add h2).add h1
    have hmul : HasDerivAt F
        ((b - a) * (c₄ * u t ^ 4 * (b - a)⁻¹ + c₃ * u t ^ 3 * (b - a)⁻¹ +
          c₂ * u t ^ 2 * (b - a)⁻¹ + c₁ * u t ^ 1 * (b - a)⁻¹ + c₀ * (b - a)⁻¹)) t := by
      convert hsum.const_mul (b - a) using 2
      simp only [F, Pi.add_apply]; norm_num
    refine hmul.congr_deriv ?_
    simp only [pow_one]
    field_simp [hba]
  have hcont : Continuous fun t ↦
      c₄ * u t ^ 4 + c₃ * u t ^ 3 + c₂ * u t ^ 2 + c₁ * u t + c₀ := by
    have hucont : Continuous u := (continuous_id.sub continuous_const).div_const _
    exact ((((continuous_const.mul (hucont.pow 4)).add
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

private lemma linearIndependent_of_kronecker {𝕜 : Type*} [DivisionRing 𝕜] {n : ℕ} {α : Type*}
    {nodes : Fin n → α} {φ : Fin n → α → 𝕜}
    (hδ : ∀ i j, φ i (nodes j) = if i = j then 1 else 0) :
    LinearIndependent 𝕜 φ := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have heval := congr_fun hc (nodes j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  rw [Finset.sum_eq_single j] at heval
  · simpa [hδ j j] using heval
  · intro i _ hij; simp [hδ i j, hij]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-! ### 1. Local `P¹` (2-Node Affine) Lagrange Shape Functions on `[a, b]` -/

/-- The two endpoint interpolation nodes `![a, b]` of a 1D `P¹` finite element on `[a, b]`. -/
def linearNodes (a b : ℝ) : Fin 2 → ℝ := ![a, b]

/-- Definitional formula for `linearNodes`. -/
theorem linearNodes_def (a b : ℝ) : linearNodes a b = ![a, b] := rfl

@[simp, grind =] theorem linearNodes_zero (a b : ℝ) : linearNodes a b 0 = a := rfl

@[simp, grind =] theorem linearNodes_one (a b : ℝ) : linearNodes a b 1 = b := rfl

/-- Local `P¹` (2-node affine) Lagrange shape functions on `[a, b]`:
`0 ↦ (b - t) / (b - a)` and `1 ↦ (t - a) / (b - a)`. -/
def linearLagrangeShape (a b : ℝ) (m : Fin 2) (t : ℝ) : ℝ :=
  match m with
  | ⟨0, _⟩ => (b - t) / (b - a)
  | ⟨1, _⟩ => (t - a) / (b - a)

/-- Definitional formula for `linearLagrangeShape`. -/
theorem linearLagrangeShape_def (a b : ℝ) (m : Fin 2) (t : ℝ) :
    linearLagrangeShape a b m t =
      match m with | ⟨0, _⟩ => (b - t) / (b - a) | ⟨1, _⟩ => (t - a) / (b - a) := rfl

@[simp, grind =]
theorem linearLagrangeShape_zero (a b t : ℝ) :
    linearLagrangeShape a b 0 t = (b - t) / (b - a) := rfl

@[simp, grind =]
theorem linearLagrangeShape_one (a b t : ℝ) :
    linearLagrangeShape a b 1 t = (t - a) / (b - a) := rfl

theorem linearLagrangeShape_zero_left {a b : ℝ} (hab : a ≠ b) :
    linearLagrangeShape a b 0 a = 1 := by
  rw [linearLagrangeShape_zero, div_self (sub_ne_zero.mpr hab.symm)]

theorem linearLagrangeShape_zero_right (a b : ℝ) : linearLagrangeShape a b 0 b = 0 := by
  rw [linearLagrangeShape_zero, sub_self, zero_div]

theorem linearLagrangeShape_one_left (a b : ℝ) : linearLagrangeShape a b 1 a = 0 := by
  rw [linearLagrangeShape_one, sub_self, zero_div]

theorem linearLagrangeShape_one_right {a b : ℝ} (hab : a ≠ b) :
    linearLagrangeShape a b 1 b = 1 := by
  rw [linearLagrangeShape_one, div_self (sub_ne_zero.mpr hab.symm)]

/-- Kronecker delta property of the local `P¹` shape functions at the endpoints `a, b`. -/
theorem linearLagrangeShape_linearNodes {a b : ℝ} (hab : a ≠ b) (m j : Fin 2) :
    linearLagrangeShape a b m (linearNodes a b j) = if m = j then 1 else 0 := by
  fin_cases m <;> fin_cases j <;>
    simp [linearLagrangeShape_zero_left hab, linearLagrangeShape_one_right hab]

/-- Sum form of the `P¹` partition of unity on `[a, b]`. -/
theorem linearLagrangeShape_zero_add_one {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    linearLagrangeShape a b 0 t + linearLagrangeShape a b 1 t = 1 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [linearLagrangeShape_zero, linearLagrangeShape_one]; field_simp [hba]; ring

/-- Partition of unity for the local `P¹` Lagrange shape functions (`a ≠ b`). -/
theorem sum_linearLagrangeShape {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    ∑ m : Fin 2, linearLagrangeShape a b m t = 1 := by
  rw [Fin.sum_univ_two]; exact linearLagrangeShape_zero_add_one hab t

/-- Nonnegativity of `P¹` shape functions on `[a, b]` when `a < b`. -/
theorem linearLagrangeShape_nonneg {a b : ℝ} (hab : a < b) (m : Fin 2) {t : ℝ}
    (ht : t ∈ Icc a b) : 0 ≤ linearLagrangeShape a b m t := by
  have hba : 0 < b - a := sub_pos.mpr hab
  match m with
  | ⟨0, _⟩ => exact div_nonneg (sub_nonneg.mpr ht.2) hba.le
  | ⟨1, _⟩ => exact div_nonneg (sub_nonneg.mpr ht.1) hba.le

/-- Upper bound `≤ 1` for `P¹` shape functions on `[a, b]` when `a < b`. -/
theorem linearLagrangeShape_le_one {a b : ℝ} (hab : a < b) (m : Fin 2) {t : ℝ}
    (ht : t ∈ Icc a b) : linearLagrangeShape a b m t ≤ 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  match m with
  | ⟨0, _⟩ => change (b - t) / (b - a) ≤ 1; rw [div_le_one hba]; linarith [ht.1]
  | ⟨1, _⟩ => change (t - a) / (b - a) ≤ 1; rw [div_le_one hba]; linarith [ht.2]

/-- Every local `P¹` shape function is smooth (`C^∞`). -/
theorem contDiff_linearLagrangeShape (a b : ℝ) (m : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (linearLagrangeShape a b m) := by
  match m with
  | ⟨0, _⟩ => exact (contDiff_const.sub contDiff_id).div_const (b - a)
  | ⟨1, _⟩ => exact (contDiff_id.sub contDiff_const).div_const (b - a)

/-- Every local `P¹` shape function is continuous on `ℝ`. -/
theorem continuous_linearLagrangeShape (a b : ℝ) (m : Fin 2) :
    Continuous (linearLagrangeShape a b m) :=
  (contDiff_linearLagrangeShape a b m).continuous

/-- Constant first derivative of the local `P¹` shape functions:
`0 ↦ -(b - a)⁻¹` and `1 ↦ (b - a)⁻¹`. -/
def linearLagrangeShapeDeriv (a b : ℝ) (m : Fin 2) : ℝ :=
  match m with
  | ⟨0, _⟩ => -(b - a)⁻¹
  | ⟨1, _⟩ => (b - a)⁻¹

/-- Definitional formula for `linearLagrangeShapeDeriv`. -/
theorem linearLagrangeShapeDeriv_def (a b : ℝ) (m : Fin 2) :
    linearLagrangeShapeDeriv a b m =
      match m with | ⟨0, _⟩ => -(b - a)⁻¹ | ⟨1, _⟩ => (b - a)⁻¹ := rfl

@[simp, grind =]
theorem linearLagrangeShapeDeriv_zero (a b : ℝ) :
    linearLagrangeShapeDeriv a b 0 = -(b - a)⁻¹ := rfl

@[simp, grind =]
theorem linearLagrangeShapeDeriv_one (a b : ℝ) :
    linearLagrangeShapeDeriv a b 1 = (b - a)⁻¹ := rfl

/-- Pointwise differentiability of `linearLagrangeShape`. -/
theorem hasDerivAt_linearLagrangeShape (a b : ℝ) (m : Fin 2) (t : ℝ) :
    HasDerivAt (linearLagrangeShape a b m) (linearLagrangeShapeDeriv a b m) t := by
  match m with
  | ⟨0, _⟩ =>
    change HasDerivAt (fun x ↦ (b - x) / (b - a)) (-(b - a)⁻¹) t
    exact (((hasDerivAt_const t b).sub (hasDerivAt_id t)).div_const (b - a)).congr_deriv (by ring)
  | ⟨1, _⟩ =>
    change HasDerivAt (fun x ↦ (x - a) / (b - a)) ((b - a)⁻¹) t
    exact (((hasDerivAt_id t).sub (hasDerivAt_const t a)).div_const (b - a)).congr_deriv (by ring)

@[simp]
theorem deriv_linearLagrangeShape (a b : ℝ) (m : Fin 2) (t : ℝ) :
    deriv (linearLagrangeShape a b m) t = linearLagrangeShapeDeriv a b m :=
  (hasDerivAt_linearLagrangeShape a b m t).deriv

/-- The `P¹` shape-function derivatives sum to `0`. -/
theorem sum_linearLagrangeShapeDeriv (a b : ℝ) :
    ∑ m : Fin 2, linearLagrangeShapeDeriv a b m = 0 := by
  rw [Fin.sum_univ_two, linearLagrangeShapeDeriv_zero, linearLagrangeShapeDeriv_one]; ring

/-! #### `P¹` Polynomial Reproduction and Linear Independence -/

/-- Exact reproduction of real polynomials of degree `≤ 1` by the local `P¹` shape functions. -/
theorem eval_eq_linearLagrangeShape {a b : ℝ} (hab : a ≠ b) {p : Polynomial ℝ}
    (hp : p.natDegree ≤ 1) (t : ℝ) :
    p.eval t =
      p.eval a * linearLagrangeShape a b 0 t + p.eval b * linearLagrangeShape a b 1 t := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hp]
  simp only [eval_add, eval_mul, eval_C, eval_X, linearLagrangeShape_zero,
    linearLagrangeShape_one]
  field_simp [hba]; ring

/-- Sum form of exact `P¹` polynomial reproduction over `ℝ`. -/
theorem eval_eq_sum_linearLagrangeShape {a b : ℝ} (hab : a ≠ b) {p : Polynomial ℝ}
    (hp : p.natDegree ≤ 1) (t : ℝ) :
    p.eval t = ∑ m : Fin 2, p.eval (linearNodes a b m) * linearLagrangeShape a b m t := by
  rw [Fin.sum_univ_two, linearNodes_zero, linearNodes_one]
  exact eval_eq_linearLagrangeShape hab hp t

/-- Exact reproduction of complex polynomials of degree `≤ 1` by the local `P¹` shape functions. -/
theorem eval_complex_eq_linearLagrangeShape {a b : ℝ} (hab : a ≠ b) {p : Polynomial ℂ}
    (hp : p.natDegree ≤ 1) (t : ℝ) :
    p.eval (t : ℂ) =
      p.eval (a : ℂ) * (linearLagrangeShape a b 0 t : ℂ) +
      p.eval (b : ℂ) * (linearLagrangeShape a b 1 t : ℂ) := by
  have hba : (b : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hab.symm
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hp]
  simp only [eval_add, eval_mul, eval_C, eval_X, linearLagrangeShape_zero,
    linearLagrangeShape_one, Complex.ofReal_div, Complex.ofReal_sub]
  field_simp [hba]; ring

/-- Sum form of exact `P¹` polynomial reproduction over `ℂ`. -/
theorem eval_complex_eq_sum_linearLagrangeShape {a b : ℝ} (hab : a ≠ b) {p : Polynomial ℂ}
    (hp : p.natDegree ≤ 1) (t : ℝ) :
    p.eval (t : ℂ) =
      ∑ m : Fin 2, p.eval (linearNodes a b m : ℂ) * (linearLagrangeShape a b m t : ℂ) := by
  rw [Fin.sum_univ_two, linearNodes_zero, linearNodes_one]
  exact eval_complex_eq_linearLagrangeShape hab hp t

/-- Linear independence of the local `P¹` shape functions over `ℝ`. -/
theorem linearIndependent_linearLagrangeShape {a b : ℝ} (hab : a ≠ b) :
    LinearIndependent ℝ (linearLagrangeShape a b) :=
  linearIndependent_of_kronecker (nodes := linearNodes a b) (linearLagrangeShape_linearNodes hab)

/-- Linear independence of the complex-lifted local `P¹` shape functions over `ℂ`. -/
theorem linearIndependent_linearLagrangeShape_complex {a b : ℝ} (hab : a ≠ b) :
    LinearIndependent ℂ (fun m t ↦ (linearLagrangeShape a b m t : ℂ)) :=
  linearIndependent_of_kronecker (nodes := linearNodes a b) fun m j ↦ by
    rw [linearLagrangeShape_linearNodes hab m j]; split_ifs <;> simp

/-- Linear independence of the local `P¹` shape functions restricted to `[a, b]` over `ℝ`. -/
theorem linearIndependent_linearLagrangeShape_restrict {a b : ℝ} (hab : a < b) :
    LinearIndependent ℝ (fun m (t : Icc a b) ↦ linearLagrangeShape a b m t) := by
  let nodes : Fin 2 → Icc a b := fun j ↦ ⟨linearNodes a b j, by fin_cases j <;> simp [hab.le]⟩
  exact linearIndependent_of_kronecker (nodes := nodes) (linearLagrangeShape_linearNodes hab.ne)

/-- Linear independence of the complex-lifted `P¹` shape functions restricted to `[a, b]`
over `ℂ`. -/
theorem linearIndependent_linearLagrangeShape_complex_restrict {a b : ℝ} (hab : a < b) :
    LinearIndependent ℂ (fun m (t : Icc a b) ↦ (linearLagrangeShape a b m t : ℂ)) := by
  let nodes : Fin 2 → Icc a b := fun j ↦ ⟨linearNodes a b j, by fin_cases j <;> simp [hab.le]⟩
  exact linearIndependent_of_kronecker (nodes := nodes) fun m j ↦ by
    rw [linearLagrangeShape_linearNodes hab.ne m j]; split_ifs <;> simp

/-! #### `P¹` Element Integrals, Mass Matrix, and Stiffness Matrix -/

private lemma linearLagrangeShape_affine_zero {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    linearLagrangeShape a b 0 t = 1 - (t - a) / (b - a) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [linearLagrangeShape_zero]; field_simp [hba]; ring

/-- Exact pairwise `L²` inner products of the local `P¹` Lagrange shape functions on `[a, b]`:
`(b - a) / 3` on the diagonal and `(b - a) / 6` off the diagonal (`a ≠ b`). -/
theorem integral_linearLagrangeShape_mul {a b : ℝ} (hab : a ≠ b) (i j : Fin 2) :
    (∫ t in a..b, linearLagrangeShape a b i t * linearLagrangeShape a b j t) =
      if i = j then (b - a) / 3 else (b - a) / 6 := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    have hfun : (fun t ↦ linearLagrangeShape a b 0 t * linearLagrangeShape a b 0 t) =
        fun t ↦ 0 * ((t - a) / (b - a)) ^ 4 + 0 * ((t - a) / (b - a)) ^ 3 +
          1 * ((t - a) / (b - a)) ^ 2 + (-2) * ((t - a) / (b - a)) + 1 := by
      ext t; rw [linearLagrangeShape_affine_zero hab]; ring
    change (∫ t in a..b, linearLagrangeShape a b 0 t * linearLagrangeShape a b 0 t) = (b - a) / 3
    rw [hfun, integral_affine_poly4 hab]; ring
  | ⟨0, _⟩, ⟨1, _⟩ =>
    have hfun : (fun t ↦ linearLagrangeShape a b 0 t * linearLagrangeShape a b 1 t) =
        fun t ↦ 0 * ((t - a) / (b - a)) ^ 4 + 0 * ((t - a) / (b - a)) ^ 3 +
          (-1) * ((t - a) / (b - a)) ^ 2 + 1 * ((t - a) / (b - a)) + 0 := by
      ext t; rw [linearLagrangeShape_affine_zero hab, linearLagrangeShape_one]; ring
    change (∫ t in a..b, linearLagrangeShape a b 0 t * linearLagrangeShape a b 1 t) = (b - a) / 6
    rw [hfun, integral_affine_poly4 hab]; ring
  | ⟨1, _⟩, ⟨0, _⟩ =>
    have hfun : (fun t ↦ linearLagrangeShape a b 1 t * linearLagrangeShape a b 0 t) =
        fun t ↦ 0 * ((t - a) / (b - a)) ^ 4 + 0 * ((t - a) / (b - a)) ^ 3 +
          (-1) * ((t - a) / (b - a)) ^ 2 + 1 * ((t - a) / (b - a)) + 0 := by
      ext t; rw [linearLagrangeShape_affine_zero hab, linearLagrangeShape_one]; ring
    change (∫ t in a..b, linearLagrangeShape a b 1 t * linearLagrangeShape a b 0 t) = (b - a) / 6
    rw [hfun, integral_affine_poly4 hab]; ring
  | ⟨1, _⟩, ⟨1, _⟩ =>
    have hfun : (fun t ↦ linearLagrangeShape a b 1 t * linearLagrangeShape a b 1 t) =
        fun t ↦ 0 * ((t - a) / (b - a)) ^ 4 + 0 * ((t - a) / (b - a)) ^ 3 +
          1 * ((t - a) / (b - a)) ^ 2 + 0 * ((t - a) / (b - a)) + 0 := by
      ext t; rw [linearLagrangeShape_one]; ring
    change (∫ t in a..b, linearLagrangeShape a b 1 t * linearLagrangeShape a b 1 t) = (b - a) / 3
    rw [hfun, integral_affine_poly4 hab]; ring

/-- Exact pairwise derivative `L²` inner products of the local `P¹` shape functions on `[a, b]`:
`1 / (b - a)` on the diagonal and `-1 / (b - a)` off the diagonal (`a ≠ b`). -/
theorem integral_linearLagrangeShapeDeriv_mul {a b : ℝ} (hab : a ≠ b) (i j : Fin 2) :
    (∫ _ in a..b, linearLagrangeShapeDeriv a b i * linearLagrangeShapeDeriv a b j) =
      if i = j then 1 / (b - a) else -1 / (b - a) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [intervalIntegral.integral_const, smul_eq_mul]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    change (b - a) * (linearLagrangeShapeDeriv a b 0 * linearLagrangeShapeDeriv a b 0) =
      1 / (b - a)
    rw [linearLagrangeShapeDeriv_zero]; field_simp [hba]
  | ⟨0, _⟩, ⟨1, _⟩ =>
    change (b - a) * (linearLagrangeShapeDeriv a b 0 * linearLagrangeShapeDeriv a b 1) =
      -1 / (b - a)
    rw [linearLagrangeShapeDeriv_zero, linearLagrangeShapeDeriv_one]; field_simp [hba]
  | ⟨1, _⟩, ⟨0, _⟩ =>
    change (b - a) * (linearLagrangeShapeDeriv a b 1 * linearLagrangeShapeDeriv a b 0) =
      -1 / (b - a)
    rw [linearLagrangeShapeDeriv_zero, linearLagrangeShapeDeriv_one]; field_simp [hba]
  | ⟨1, _⟩, ⟨1, _⟩ =>
    change (b - a) * (linearLagrangeShapeDeriv a b 1 * linearLagrangeShapeDeriv a b 1) =
      1 / (b - a)
    rw [linearLagrangeShapeDeriv_one]; field_simp [hba]

/-- Local `P¹` element mass matrix `M_{i, j} = ∫_a^b φ_i(t) φ_j(t) dt`. -/
def elementP1MassMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ ∫ t in a..b, linearLagrangeShape a b i t * linearLagrangeShape a b j t

/-- Definitional formula for `elementP1MassMatrix`. -/
theorem elementP1MassMatrix_def (a b : ℝ) :
    elementP1MassMatrix a b =
      Matrix.of fun i j ↦
        ∫ t in a..b, linearLagrangeShape a b i t * linearLagrangeShape a b j t := rfl

@[simp, grind =]
theorem elementP1MassMatrix_apply (a b : ℝ) (i j : Fin 2) :
    elementP1MassMatrix a b i j =
      ∫ t in a..b, linearLagrangeShape a b i t * linearLagrangeShape a b j t := rfl

/-- Explicit `2 × 2` closed form for the local `P¹` element mass matrix (`a ≠ b`). -/
theorem elementP1MassMatrix_eq {a b : ℝ} (hab : a ≠ b) :
    elementP1MassMatrix a b =
      Matrix.of ![![(b - a) / 3, (b - a) / 6], ![(b - a) / 6, (b - a) / 3]] := by
  ext i j
  rw [elementP1MassMatrix_apply, integral_linearLagrangeShape_mul hab i j]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl

/-- Symmetry of the local `P¹` element mass matrix. -/
theorem elementP1MassMatrix_isSymm (a b : ℝ) : (elementP1MassMatrix a b).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, elementP1MassMatrix_apply, mul_comm]

/-- Hermitian property of the real symmetric local `P¹` element mass matrix. -/
theorem elementP1MassMatrix_isHermitian (a b : ℝ) : (elementP1MassMatrix a b).IsHermitian :=
  elementP1MassMatrix_isSymm a b

/-- Quadratic-form integral representation for the local `P¹` element mass matrix. -/
theorem dotProduct_elementP1MassMatrix_mulVec (a b : ℝ) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (elementP1MassMatrix a b *ᵥ v) =
      ∫ t in a..b, (∑ m : Fin 2, v m * linearLagrangeShape a b m t) ^ 2 :=
  dotProduct_gramMatrix_mulVec (continuous_linearLagrangeShape a b) v

/-- Sum-of-squares algebraic formula for the `P¹` mass quadratic form (`a ≠ b`). -/
theorem dotProduct_elementP1MassMatrix_mulVec_eq {a b : ℝ} (hab : a ≠ b) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (elementP1MassMatrix a b *ᵥ v) =
      (b - a) / 12 * (3 * (v 0 + v 1) ^ 2 + (v 0 - v 1) ^ 2) := by
  rw [elementP1MassMatrix_eq hab]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The local `P¹` element mass matrix is positive definite whenever `a < b`. -/
theorem posDef_elementP1MassMatrix {a b : ℝ} (hab : a < b) :
    (elementP1MassMatrix a b).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨elementP1MassMatrix_isHermitian a b, fun v hv ↦ ?_⟩
  rw [star_trivial, dotProduct_elementP1MassMatrix_mulVec_eq hab.ne v]
  refine mul_pos (by linarith) ?_
  by_contra hle
  push Not at hle
  have h1 : v 0 + v 1 = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0 - v 1)])
  have h2 : v 0 - v 1 = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0 - v 1)])
  apply hv; ext i
  match i with
  | ⟨0, _⟩ => change v 0 = 0; linarith
  | ⟨1, _⟩ => change v 1 = 0; linarith

/-- Local `P¹` element stiffness matrix `K_{i, j} = ∫_a^b φ'_i(t) φ'_j(t) dt`. -/
def elementP1StiffnessMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    ∫ _ in a..b, linearLagrangeShapeDeriv a b i * linearLagrangeShapeDeriv a b j

/-- Definitional formula for `elementP1StiffnessMatrix`. -/
theorem elementP1StiffnessMatrix_def (a b : ℝ) :
    elementP1StiffnessMatrix a b =
      Matrix.of fun i j ↦
        ∫ _ in a..b, linearLagrangeShapeDeriv a b i * linearLagrangeShapeDeriv a b j := rfl

@[simp, grind =]
theorem elementP1StiffnessMatrix_apply (a b : ℝ) (i j : Fin 2) :
    elementP1StiffnessMatrix a b i j =
      ∫ _ in a..b, linearLagrangeShapeDeriv a b i * linearLagrangeShapeDeriv a b j := rfl

/-- Explicit `2 × 2` closed form for the local `P¹` element stiffness matrix (`a ≠ b`). -/
theorem elementP1StiffnessMatrix_eq {a b : ℝ} (hab : a ≠ b) :
    elementP1StiffnessMatrix a b =
      Matrix.of ![![(b - a)⁻¹, -(b - a)⁻¹], ![-(b - a)⁻¹, (b - a)⁻¹]] := by
  ext i j
  rw [elementP1StiffnessMatrix_apply, integral_linearLagrangeShapeDeriv_mul hab i j]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => simp [div_eq_mul_inv]

/-- Symmetry of the local `P¹` element stiffness matrix. -/
theorem elementP1StiffnessMatrix_isSymm (a b : ℝ) : (elementP1StiffnessMatrix a b).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, elementP1StiffnessMatrix_apply, mul_comm]

/-- Hermitian property of the real symmetric local `P¹` element stiffness matrix. -/
theorem elementP1StiffnessMatrix_isHermitian (a b : ℝ) :
    (elementP1StiffnessMatrix a b).IsHermitian :=
  elementP1StiffnessMatrix_isSymm a b

/-- Exact quadratic-form formula for the local `P¹` element stiffness matrix (`a ≠ b`). -/
theorem dotProduct_elementP1StiffnessMatrix_mulVec {a b : ℝ} (hab : a ≠ b) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (elementP1StiffnessMatrix a b *ᵥ v) = (b - a)⁻¹ * (v 0 - v 1) ^ 2 := by
  rw [elementP1StiffnessMatrix_eq hab]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The local `P¹` element stiffness matrix is positive semidefinite whenever `a < b`. -/
theorem posSemidef_elementP1StiffnessMatrix {a b : ℝ} (hab : a < b) :
    (elementP1StiffnessMatrix a b).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨elementP1StiffnessMatrix_isHermitian a b, fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_elementP1StiffnessMatrix_mulVec hab.ne v]
  exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hab).le) (sq_nonneg _)

/-- The constant vector `![1, 1]` lies in the nullspace of `elementP1StiffnessMatrix a b`. -/
@[simp]
theorem elementP1StiffnessMatrix_mulVec_one (a b : ℝ) :
    elementP1StiffnessMatrix a b *ᵥ ![1, 1] = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.zero_apply, elementP1StiffnessMatrix_apply,
    intervalIntegral.integral_const, smul_eq_mul, linearLagrangeShapeDeriv_zero,
    linearLagrangeShapeDeriv_one]
  match i with
  | ⟨0, _⟩ => ring
  | ⟨1, _⟩ => ring

/-- Kernel characterization for `elementP1StiffnessMatrix a b` (`a < b`):
`K *ᵥ v = 0 ↔ v 0 = v 1`. -/
theorem elementP1StiffnessMatrix_mulVec_eq_zero_iff {a b : ℝ} (hab : a < b) (v : Fin 2 → ℝ) :
    elementP1StiffnessMatrix a b *ᵥ v = 0 ↔ v 0 = v 1 := by
  constructor
  · intro hv
    have hq : v ⬝ᵥ (elementP1StiffnessMatrix a b *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    rw [dotProduct_elementP1StiffnessMatrix_mulVec hab.ne v] at hq
    have hsq := (mul_eq_zero.mp hq).resolve_left (inv_ne_zero (sub_ne_zero.mpr hab.ne'))
    linarith [sq_eq_zero_iff.mp hsq]
  · intro h01
    have hv : v = v 0 • ![1, 1] := by ext i; fin_cases i <;> simp [h01]
    rw [hv, Matrix.mulVec_smul, elementP1StiffnessMatrix_mulVec_one, smul_zero]

/-! ### 2. Local `P²` (3-Node Quadratic) Lagrange Shape Functions with Arbitrary `c` -/

/-- The three interpolation nodes `![a, c, b]` of a 1D `P²` finite element on `[a, b]` with
arbitrary interior node `c`. -/
def quadNodes (a c b : ℝ) : Fin 3 → ℝ := ![a, c, b]

/-- Definitional formula for `quadNodes`. -/
theorem quadNodes_def (a c b : ℝ) : quadNodes a c b = ![a, c, b] := rfl

@[simp, grind =] theorem quadNodes_zero (a c b : ℝ) : quadNodes a c b 0 = a := rfl

@[simp, grind =] theorem quadNodes_one (a c b : ℝ) : quadNodes a c b 1 = c := rfl

@[simp, grind =] theorem quadNodes_two (a c b : ℝ) : quadNodes a c b 2 = b := rfl

/-- Local `P²` (3-node quadratic) Lagrange shape functions on `[a, b]` with interior node `c`. -/
def quadLagrangeShape (a c b : ℝ) (r : Fin 3) (t : ℝ) : ℝ :=
  match r with
  | ⟨0, _⟩ => ((t - c) * (t - b)) / ((a - c) * (a - b))
  | ⟨1, _⟩ => ((t - a) * (t - b)) / ((c - a) * (c - b))
  | ⟨2, _⟩ => ((t - a) * (t - c)) / ((b - a) * (b - c))

/-- Definitional formula for `quadLagrangeShape`. -/
theorem quadLagrangeShape_def (a c b : ℝ) (r : Fin 3) (t : ℝ) :
    quadLagrangeShape a c b r t =
      match r with
      | ⟨0, _⟩ => ((t - c) * (t - b)) / ((a - c) * (a - b))
      | ⟨1, _⟩ => ((t - a) * (t - b)) / ((c - a) * (c - b))
      | ⟨2, _⟩ => ((t - a) * (t - c)) / ((b - a) * (b - c)) := rfl

@[simp, grind =]
theorem quadLagrangeShape_zero (a c b t : ℝ) :
    quadLagrangeShape a c b 0 t = ((t - c) * (t - b)) / ((a - c) * (a - b)) := rfl

@[simp, grind =]
theorem quadLagrangeShape_one (a c b t : ℝ) :
    quadLagrangeShape a c b 1 t = ((t - a) * (t - b)) / ((c - a) * (c - b)) := rfl

@[simp, grind =]
theorem quadLagrangeShape_two (a c b t : ℝ) :
    quadLagrangeShape a c b 2 t = ((t - a) * (t - c)) / ((b - a) * (b - c)) := rfl

/-- Kronecker delta property of the local `P²` shape functions at distinct nodes `a, c, b`. -/
theorem quadLagrangeShape_quadNodes {a c b : ℝ} (hac : a ≠ c) (hcb : c ≠ b) (hab : a ≠ b)
    (r j : Fin 3) :
    quadLagrangeShape a c b r (quadNodes a c b j) = if r = j then 1 else 0 := by
  have h0 : (a - c) * (a - b) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hac) (sub_ne_zero.mpr hab)
  have h1 : (c - a) * (c - b) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hac.symm) (sub_ne_zero.mpr hcb)
  have h2 : (b - a) * (b - c) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hcb.symm)
  fin_cases r <;> fin_cases j <;> simp [h0, h1, h2]

/-- Partition of unity for the local `P²` Lagrange shape functions at three distinct nodes. -/
theorem sum_quadLagrangeShape {a c b : ℝ} (hac : a ≠ c) (hcb : c ≠ b) (hab : a ≠ b) (t : ℝ) :
    ∑ r : Fin 3, quadLagrangeShape a c b r t = 1 := by
  rw [Fin.sum_univ_three, quadLagrangeShape_zero, quadLagrangeShape_one, quadLagrangeShape_two]
  field_simp [sub_ne_zero.mpr hac, sub_ne_zero.mpr hcb, sub_ne_zero.mpr hab,
    sub_ne_zero.mpr hac.symm, sub_ne_zero.mpr hab.symm, sub_ne_zero.mpr hcb.symm]
  ring

/-- Every local `P²` shape function is smooth (`C^∞`). -/
theorem contDiff_quadLagrangeShape (a c b : ℝ) (r : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (quadLagrangeShape a c b r) := by
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
    exact ((contDiff_id.sub contDiff_const).mul (contDiff_id.sub contDiff_const)).div_const _

/-- Every local `P²` shape function is continuous on `ℝ`. -/
theorem continuous_quadLagrangeShape (a c b : ℝ) (r : Fin 3) :
    Continuous (quadLagrangeShape a c b r) :=
  (contDiff_quadLagrangeShape a c b r).continuous

/-- Explicit affine first derivative of the local `P²` Lagrange shape functions. -/
def quadLagrangeShapeDeriv (a c b : ℝ) (r : Fin 3) (t : ℝ) : ℝ :=
  match r with
  | ⟨0, _⟩ => (2 * t - (c + b)) / ((a - c) * (a - b))
  | ⟨1, _⟩ => (2 * t - (a + b)) / ((c - a) * (c - b))
  | ⟨2, _⟩ => (2 * t - (a + c)) / ((b - a) * (b - c))

/-- Definitional formula for `quadLagrangeShapeDeriv`. -/
theorem quadLagrangeShapeDeriv_def (a c b : ℝ) (r : Fin 3) (t : ℝ) :
    quadLagrangeShapeDeriv a c b r t =
      match r with
      | ⟨0, _⟩ => (2 * t - (c + b)) / ((a - c) * (a - b))
      | ⟨1, _⟩ => (2 * t - (a + b)) / ((c - a) * (c - b))
      | ⟨2, _⟩ => (2 * t - (a + c)) / ((b - a) * (b - c)) := rfl

@[simp, grind =]
theorem quadLagrangeShapeDeriv_zero (a c b t : ℝ) :
    quadLagrangeShapeDeriv a c b 0 t = (2 * t - (c + b)) / ((a - c) * (a - b)) := rfl

@[simp, grind =]
theorem quadLagrangeShapeDeriv_one (a c b t : ℝ) :
    quadLagrangeShapeDeriv a c b 1 t = (2 * t - (a + b)) / ((c - a) * (c - b)) := rfl

@[simp, grind =]
theorem quadLagrangeShapeDeriv_two (a c b t : ℝ) :
    quadLagrangeShapeDeriv a c b 2 t = (2 * t - (a + c)) / ((b - a) * (b - c)) := rfl

/-- Pointwise differentiability of `quadLagrangeShape` with derivative `quadLagrangeShapeDeriv`. -/
theorem hasDerivAt_quadLagrangeShape (a c b : ℝ) (r : Fin 3) (t : ℝ) :
    HasDerivAt (quadLagrangeShape a c b r) (quadLagrangeShapeDeriv a c b r t) t := by
  match r with
  | ⟨0, _⟩ =>
    change HasDerivAt (fun x ↦ ((x - c) * (x - b)) / ((a - c) * (a - b)))
      ((2 * t - (c + b)) / ((a - c) * (a - b))) t
    have h := (((hasDerivAt_id t).sub (hasDerivAt_const t c)).mul
      ((hasDerivAt_id t).sub (hasDerivAt_const t b))).div_const ((a - c) * (a - b))
    exact h.congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
  | ⟨1, _⟩ =>
    change HasDerivAt (fun x ↦ ((x - a) * (x - b)) / ((c - a) * (c - b)))
      ((2 * t - (a + b)) / ((c - a) * (c - b))) t
    have h := (((hasDerivAt_id t).sub (hasDerivAt_const t a)).mul
      ((hasDerivAt_id t).sub (hasDerivAt_const t b))).div_const ((c - a) * (c - b))
    exact h.congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
  | ⟨2, _⟩ =>
    change HasDerivAt (fun x ↦ ((x - a) * (x - c)) / ((b - a) * (b - c)))
      ((2 * t - (a + c)) / ((b - a) * (b - c))) t
    have h := (((hasDerivAt_id t).sub (hasDerivAt_const t a)).mul
      ((hasDerivAt_id t).sub (hasDerivAt_const t c))).div_const ((b - a) * (b - c))
    exact h.congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)

@[simp]
theorem deriv_quadLagrangeShape (a c b : ℝ) (r : Fin 3) (t : ℝ) :
    deriv (quadLagrangeShape a c b r) t = quadLagrangeShapeDeriv a c b r t :=
  (hasDerivAt_quadLagrangeShape a c b r t).deriv

/-- Every `P²` shape-function derivative is smooth (`C^∞`). -/
theorem contDiff_quadLagrangeShapeDeriv (a c b : ℝ) (r : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (quadLagrangeShapeDeriv a c b r) := by
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
    exact ((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _

/-- Every `P²` shape-function derivative is continuous on `ℝ`. -/
theorem continuous_quadLagrangeShapeDeriv (a c b : ℝ) (r : Fin 3) :
    Continuous (quadLagrangeShapeDeriv a c b r) :=
  (contDiff_quadLagrangeShapeDeriv a c b r).continuous

/-- The first derivatives of the local `P²` shape functions sum to `0` at every `t`. -/
theorem sum_quadLagrangeShapeDeriv {a c b : ℝ} (hac : a ≠ c) (hcb : c ≠ b) (hab : a ≠ b)
    (t : ℝ) : ∑ r : Fin 3, quadLagrangeShapeDeriv a c b r t = 0 := by
  rw [Fin.sum_univ_three, quadLagrangeShapeDeriv_zero, quadLagrangeShapeDeriv_one,
    quadLagrangeShapeDeriv_two]
  field_simp [sub_ne_zero.mpr hac, sub_ne_zero.mpr hcb, sub_ne_zero.mpr hab,
    sub_ne_zero.mpr hac.symm, sub_ne_zero.mpr hab.symm, sub_ne_zero.mpr hcb.symm]
  ring

/-- Constant second derivative of the local `P²` Lagrange shape functions. -/
def quadLagrangeShapeSecondDeriv (a c b : ℝ) (r : Fin 3) : ℝ :=
  match r with
  | ⟨0, _⟩ => 2 / ((a - c) * (a - b))
  | ⟨1, _⟩ => 2 / ((c - a) * (c - b))
  | ⟨2, _⟩ => 2 / ((b - a) * (b - c))

/-- Definitional formula for `quadLagrangeShapeSecondDeriv`. -/
theorem quadLagrangeShapeSecondDeriv_def (a c b : ℝ) (r : Fin 3) :
    quadLagrangeShapeSecondDeriv a c b r =
      match r with
      | ⟨0, _⟩ => 2 / ((a - c) * (a - b))
      | ⟨1, _⟩ => 2 / ((c - a) * (c - b))
      | ⟨2, _⟩ => 2 / ((b - a) * (b - c)) := rfl

@[simp, grind =]
theorem quadLagrangeShapeSecondDeriv_zero (a c b : ℝ) :
    quadLagrangeShapeSecondDeriv a c b 0 = 2 / ((a - c) * (a - b)) := rfl

@[simp, grind =]
theorem quadLagrangeShapeSecondDeriv_one (a c b : ℝ) :
    quadLagrangeShapeSecondDeriv a c b 1 = 2 / ((c - a) * (c - b)) := rfl

@[simp, grind =]
theorem quadLagrangeShapeSecondDeriv_two (a c b : ℝ) :
    quadLagrangeShapeSecondDeriv a c b 2 = 2 / ((b - a) * (b - c)) := rfl

/-- Pointwise differentiability of `quadLagrangeShapeDeriv`. -/
theorem hasDerivAt_quadLagrangeShapeDeriv (a c b : ℝ) (r : Fin 3) (t : ℝ) :
    HasDerivAt (quadLagrangeShapeDeriv a c b r) (quadLagrangeShapeSecondDeriv a c b r) t := by
  match r with
  | ⟨0, _⟩ =>
    change HasDerivAt (fun x ↦ (2 * x - (c + b)) / ((a - c) * (a - b)))
      (2 / ((a - c) * (a - b))) t
    exact ((((hasDerivAt_id t).const_mul 2).sub (hasDerivAt_const t (c + b))).div_const
      ((a - c) * (a - b))).congr_deriv (by ring)
  | ⟨1, _⟩ =>
    change HasDerivAt (fun x ↦ (2 * x - (a + b)) / ((c - a) * (c - b)))
      (2 / ((c - a) * (c - b))) t
    exact ((((hasDerivAt_id t).const_mul 2).sub (hasDerivAt_const t (a + b))).div_const
      ((c - a) * (c - b))).congr_deriv (by ring)
  | ⟨2, _⟩ =>
    change HasDerivAt (fun x ↦ (2 * x - (a + c)) / ((b - a) * (b - c)))
      (2 / ((b - a) * (b - c))) t
    exact ((((hasDerivAt_id t).const_mul 2).sub (hasDerivAt_const t (a + c))).div_const
      ((b - a) * (b - c))).congr_deriv (by ring)

@[simp]
theorem deriv_quadLagrangeShapeDeriv (a c b : ℝ) (r : Fin 3) (t : ℝ) :
    deriv (quadLagrangeShapeDeriv a c b r) t = quadLagrangeShapeSecondDeriv a c b r :=
  (hasDerivAt_quadLagrangeShapeDeriv a c b r t).deriv

@[simp]
theorem deriv_deriv_quadLagrangeShape (a c b : ℝ) (r : Fin 3) (t : ℝ) :
    deriv (deriv (quadLagrangeShape a c b r)) t = quadLagrangeShapeSecondDeriv a c b r := by
  rw [show deriv (quadLagrangeShape a c b r) = quadLagrangeShapeDeriv a c b r from
    funext (deriv_quadLagrangeShape a c b r), deriv_quadLagrangeShapeDeriv]

/-- The constant second derivatives of the local `P²` shape functions sum to `0`. -/
theorem sum_quadLagrangeShapeSecondDeriv {a c b : ℝ} (hac : a ≠ c) (hcb : c ≠ b) (hab : a ≠ b) :
    ∑ r : Fin 3, quadLagrangeShapeSecondDeriv a c b r = 0 := by
  rw [Fin.sum_univ_three, quadLagrangeShapeSecondDeriv_zero, quadLagrangeShapeSecondDeriv_one,
    quadLagrangeShapeSecondDeriv_two]
  field_simp [sub_ne_zero.mpr hac, sub_ne_zero.mpr hcb, sub_ne_zero.mpr hab,
    sub_ne_zero.mpr hac.symm, sub_ne_zero.mpr hab.symm, sub_ne_zero.mpr hcb.symm]
  ring

/-! #### `P²` Polynomial Reproduction and Linear Independence -/

/-- Exact reproduction of real polynomials of degree `≤ 2` by the local `P²` shape functions
at three distinct nodes `a, c, b`. -/
theorem eval_eq_sum_quadLagrangeShape {a c b : ℝ} (hac : a ≠ c) (hcb : c ≠ b) (hab : a ≠ b)
    {p : Polynomial ℝ} (hp : p.natDegree ≤ 2) (t : ℝ) :
    p.eval t = ∑ r : Fin 3, p.eval (quadNodes a c b r) * quadLagrangeShape a c b r t := by
  rw [eq_quadratic_of_natDegree_le_two hp, Fin.sum_univ_three]
  simp only [quadNodes_zero, quadNodes_one, quadNodes_two, quadLagrangeShape_zero,
    quadLagrangeShape_one, quadLagrangeShape_two, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  field_simp [sub_ne_zero.mpr hac, sub_ne_zero.mpr hcb, sub_ne_zero.mpr hab,
    sub_ne_zero.mpr hac.symm, sub_ne_zero.mpr hab.symm, sub_ne_zero.mpr hcb.symm]
  ring

/-- Exact reproduction of complex polynomials of degree `≤ 2` by the local `P²` shape functions
at three distinct real nodes `a, c, b`. -/
theorem eval_complex_eq_sum_quadLagrangeShape {a c b : ℝ} (hac : a ≠ c) (hcb : c ≠ b)
    (hab : a ≠ b) {p : Polynomial ℂ} (hp : p.natDegree ≤ 2) (t : ℝ) :
    p.eval (t : ℂ) =
      ∑ r : Fin 3, p.eval (quadNodes a c b r : ℂ) * (quadLagrangeShape a c b r t : ℂ) := by
  have hac' : (a : ℂ) - (c : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hac
  have hcb' : (c : ℂ) - (b : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hcb
  have hab' : (a : ℂ) - (b : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hab
  rw [eq_quadratic_of_natDegree_le_two hp, Fin.sum_univ_three]
  simp only [quadNodes_zero, quadNodes_one, quadNodes_two, quadLagrangeShape_zero,
    quadLagrangeShape_one, quadLagrangeShape_two, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  field_simp [hac', hcb', hab', neg_ne_zero.mpr hac', neg_ne_zero.mpr hab',
    neg_ne_zero.mpr hcb', (by exact_mod_cast sub_ne_zero.mpr hac.symm : (c : ℂ) - a ≠ 0),
    (by exact_mod_cast sub_ne_zero.mpr hab.symm : (b : ℂ) - a ≠ 0),
    (by exact_mod_cast sub_ne_zero.mpr hcb.symm : (b : ℂ) - c ≠ 0)]
  ring

/-- Linear independence of the local `P²` shape functions over `ℝ`. -/
theorem linearIndependent_quadLagrangeShape {a c b : ℝ} (hac : a ≠ c) (hcb : c ≠ b)
    (hab : a ≠ b) : LinearIndependent ℝ (quadLagrangeShape a c b) :=
  linearIndependent_of_kronecker (nodes := quadNodes a c b)
    (quadLagrangeShape_quadNodes hac hcb hab)

/-- Linear independence of the complex-lifted local `P²` shape functions over `ℂ`. -/
theorem linearIndependent_quadLagrangeShape_complex {a c b : ℝ} (hac : a ≠ c) (hcb : c ≠ b)
    (hab : a ≠ b) : LinearIndependent ℂ (fun r t ↦ (quadLagrangeShape a c b r t : ℂ)) :=
  linearIndependent_of_kronecker (nodes := quadNodes a c b) fun r j ↦ by
    rw [quadLagrangeShape_quadNodes hac hcb hab r j]; split_ifs <;> simp

/-- Linear independence of the local `P²` shape functions restricted to `[a, b]` over `ℝ`
whenever `a < c < b`. -/
theorem linearIndependent_quadLagrangeShape_restrict {a c b : ℝ} (hac : a < c) (hcb : c < b) :
    LinearIndependent ℝ (fun r (t : Icc a b) ↦ quadLagrangeShape a c b r t) := by
  have hab : a < b := hac.trans hcb
  let nodes : Fin 3 → Icc a b := fun j ↦
    ⟨quadNodes a c b j, by fin_cases j <;> simp [hac.le, hcb.le, hab.le]⟩
  exact linearIndependent_of_kronecker (nodes := nodes)
    (quadLagrangeShape_quadNodes hac.ne hcb.ne hab.ne)

/-- Linear independence of the complex-lifted `P²` shape functions restricted to `[a, b]` over `ℂ`
whenever `a < c < b`. -/
theorem linearIndependent_quadLagrangeShape_complex_restrict {a c b : ℝ}
    (hac : a < c) (hcb : c < b) :
    LinearIndependent ℂ (fun r (t : Icc a b) ↦ (quadLagrangeShape a c b r t : ℂ)) := by
  have hab : a < b := hac.trans hcb
  let nodes : Fin 3 → Icc a b := fun j ↦
    ⟨quadNodes a c b j, by fin_cases j <;> simp [hac.le, hcb.le, hab.le]⟩
  exact linearIndependent_of_kronecker (nodes := nodes) fun r j ↦ by
    rw [quadLagrangeShape_quadNodes hac.ne hcb.ne hab.ne r j]; split_ifs <;> simp

/-! #### General `P²` Element Mass and Stiffness Matrices (`a < c < b`) -/

/-- Exact `L²` faithfulness of the local `P²` shape functions on `[a, b]` for any `a < c < b`:
the squared `L²` integral of a linear combination vanishes iff all coefficients vanish. -/
theorem integral_sq_sum_quadLagrangeShape_eq_zero_iff {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (v : Fin 3 → ℝ) :
    (∫ t in a..b, (∑ r : Fin 3, v r * quadLagrangeShape a c b r t) ^ 2) = 0 ↔ v = 0 := by
  have hab : a < b := hac.trans hcb
  have hcont : Continuous fun t ↦ ∑ r : Fin 3, v r * quadLagrangeShape a c b r t :=
    continuous_finsetSum _ fun r _ ↦ continuous_const.mul (continuous_quadLagrangeShape a c b r)
  rw [integral_sq_eq_zero_iff_of_continuous hab hcont]
  constructor
  · intro hzero; ext j
    have hmem : quadNodes a c b j ∈ Icc a b := by
      fin_cases j <;> simp [hac.le, hcb.le, hab.le]
    have hj := hzero (quadNodes a c b j) hmem
    rw [Finset.sum_eq_single j] at hj
    · simpa [quadLagrangeShape_quadNodes hac.ne hcb.ne hab.ne j j] using hj
    · intro r _ hrj; simp [quadLagrangeShape_quadNodes hac.ne hcb.ne hab.ne r j, hrj]
    · exact fun hj' ↦ absurd (Finset.mem_univ j) hj'
  · rintro rfl t _; simp

/-- Strict positivity of the `P²` `L²` quadratic form for nonzero vectors (`a < c < b`). -/
theorem integral_sq_sum_quadLagrangeShape_pos {a c b : ℝ} (hac : a < c) (hcb : c < b)
    {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    0 < ∫ t in a..b, (∑ r : Fin 3, v r * quadLagrangeShape a c b r t) ^ 2 := by
  have hnn : 0 ≤ ∫ t in a..b, (∑ r : Fin 3, v r * quadLagrangeShape a c b r t) ^ 2 :=
    intervalIntegral.integral_nonneg (hac.trans hcb).le fun _ _ ↦ sq_nonneg _
  exact lt_of_le_of_ne hnn
    (Ne.symm ((integral_sq_sum_quadLagrangeShape_eq_zero_iff hac hcb v).not.mpr hv))

/-- Local `P²` element mass matrix `M_{i, j} = ∫_a^b φ_i(t) φ_j(t) dt` for arbitrary node `c`. -/
def elementP2MassMatrix (a c b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ∫ t in a..b, quadLagrangeShape a c b i t * quadLagrangeShape a c b j t

/-- Definitional formula for `elementP2MassMatrix`. -/
theorem elementP2MassMatrix_def (a c b : ℝ) :
    elementP2MassMatrix a c b =
      Matrix.of fun i j ↦
        ∫ t in a..b, quadLagrangeShape a c b i t * quadLagrangeShape a c b j t := rfl

@[simp, grind =]
theorem elementP2MassMatrix_apply (a c b : ℝ) (i j : Fin 3) :
    elementP2MassMatrix a c b i j =
      ∫ t in a..b, quadLagrangeShape a c b i t * quadLagrangeShape a c b j t := rfl

/-- Symmetry of the local `P²` element mass matrix. -/
theorem elementP2MassMatrix_isSymm (a c b : ℝ) : (elementP2MassMatrix a c b).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, elementP2MassMatrix_apply, mul_comm]

/-- Hermitian property of the real symmetric local `P²` element mass matrix. -/
theorem elementP2MassMatrix_isHermitian (a c b : ℝ) : (elementP2MassMatrix a c b).IsHermitian :=
  elementP2MassMatrix_isSymm a c b

/-- Quadratic-form integral representation for the local `P²` element mass matrix. -/
theorem dotProduct_elementP2MassMatrix_mulVec (a c b : ℝ) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (elementP2MassMatrix a c b *ᵥ v) =
      ∫ t in a..b, (∑ r : Fin 3, v r * quadLagrangeShape a c b r t) ^ 2 :=
  dotProduct_gramMatrix_mulVec (continuous_quadLagrangeShape a c b) v

/-- The local `P²` element mass matrix is positive definite for ANY interior node `a < c < b`. -/
theorem posDef_elementP2MassMatrix {a c b : ℝ} (hac : a < c) (hcb : c < b) :
    (elementP2MassMatrix a c b).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨elementP2MassMatrix_isHermitian a c b, fun v hv ↦ ?_⟩
  rw [star_trivial, dotProduct_elementP2MassMatrix_mulVec]
  exact integral_sq_sum_quadLagrangeShape_pos hac hcb hv

/-- Local `P²` element stiffness matrix `K_{i, j} = ∫_a^b φ'_i(t) φ'_j(t) dt` for arbitrary `c`. -/
def elementP2StiffnessMatrix (a c b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    ∫ t in a..b, quadLagrangeShapeDeriv a c b i t * quadLagrangeShapeDeriv a c b j t

/-- Definitional formula for `elementP2StiffnessMatrix`. -/
theorem elementP2StiffnessMatrix_def (a c b : ℝ) :
    elementP2StiffnessMatrix a c b =
      Matrix.of fun i j ↦
        ∫ t in a..b, quadLagrangeShapeDeriv a c b i t * quadLagrangeShapeDeriv a c b j t := rfl

@[simp, grind =]
theorem elementP2StiffnessMatrix_apply (a c b : ℝ) (i j : Fin 3) :
    elementP2StiffnessMatrix a c b i j =
      ∫ t in a..b, quadLagrangeShapeDeriv a c b i t * quadLagrangeShapeDeriv a c b j t := rfl

/-- Symmetry of the local `P²` element stiffness matrix. -/
theorem elementP2StiffnessMatrix_isSymm (a c b : ℝ) : (elementP2StiffnessMatrix a c b).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, elementP2StiffnessMatrix_apply, mul_comm]

/-- Hermitian property of the real symmetric local `P²` element stiffness matrix. -/
theorem elementP2StiffnessMatrix_isHermitian (a c b : ℝ) :
    (elementP2StiffnessMatrix a c b).IsHermitian :=
  elementP2StiffnessMatrix_isSymm a c b

/-- Quadratic-form integral representation for the local `P²` element stiffness matrix. -/
theorem dotProduct_elementP2StiffnessMatrix_mulVec (a c b : ℝ) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (elementP2StiffnessMatrix a c b *ᵥ v) =
      ∫ t in a..b, (∑ r : Fin 3, v r * quadLagrangeShapeDeriv a c b r t) ^ 2 :=
  dotProduct_gramMatrix_mulVec (continuous_quadLagrangeShapeDeriv a c b) v

/-- The local `P²` element stiffness matrix is positive semidefinite for any `a < c < b`. -/
theorem posSemidef_elementP2StiffnessMatrix {a c b : ℝ} (hac : a < c) (hcb : c < b) :
    (elementP2StiffnessMatrix a c b).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨elementP2StiffnessMatrix_isHermitian a c b, fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_elementP2StiffnessMatrix_mulVec]
  exact intervalIntegral.integral_nonneg (hac.trans hcb).le fun _ _ ↦ sq_nonneg _

/-- The constant vector `![1, 1, 1]` lies in the nullspace of `elementP2StiffnessMatrix a c b`
when `a, c, b` are distinct. -/
theorem elementP2StiffnessMatrix_mulVec_one {a c b : ℝ} (hac : a ≠ c) (hcb : c ≠ b)
    (hab : a ≠ b) : elementP2StiffnessMatrix a c b *ᵥ ![1, 1, 1] = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, elementP2StiffnessMatrix_apply]
  have hint : ∀ j : Fin 3, IntervalIntegrable
      (fun t ↦ quadLagrangeShapeDeriv a c b i t * quadLagrangeShapeDeriv a c b j t)
      MeasureTheory.volume a b := fun j ↦
    ((continuous_quadLagrangeShapeDeriv a c b i).mul
      (continuous_quadLagrangeShapeDeriv a c b j)).intervalIntegrable a b
  have h1 : ∀ j : Fin 3, (![(1 : ℝ), 1, 1] j) = 1 := fun j ↦ by fin_cases j <;> rfl
  simp_rw [h1, mul_one]
  rw [← intervalIntegral.integral_finsetSum fun j _ ↦ hint j]
  have hzero : (fun t ↦ ∑ j : Fin 3,
      quadLagrangeShapeDeriv a c b i t * quadLagrangeShapeDeriv a c b j t) = fun _ ↦ 0 := by
    ext t; rw [← Finset.mul_sum, sum_quadLagrangeShapeDeriv hac hcb hab t, mul_zero]
  rw [hzero, intervalIntegral.integral_zero]

/-- Kernel characterization of the `P²` stiffness energy: `vᵀ K v = 0 ↔ v 0 = v 1 ∧ v 1 = v 2`
for any `a < c < b`. -/
theorem dotProduct_elementP2StiffnessMatrix_mulVec_eq_zero_iff {a c b : ℝ}
    (hac : a < c) (hcb : c < b) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (elementP2StiffnessMatrix a c b *ᵥ v) = 0 ↔ v 0 = v 1 ∧ v 1 = v 2 := by
  have hab : a < b := hac.trans hcb
  rw [dotProduct_elementP2StiffnessMatrix_mulVec]
  have hcont : Continuous fun t ↦ ∑ r : Fin 3, v r * quadLagrangeShapeDeriv a c b r t :=
    continuous_finsetSum _ fun r _ ↦
      continuous_const.mul (continuous_quadLagrangeShapeDeriv a c b r)
  rw [integral_sq_eq_zero_iff_of_continuous hab hcont]
  constructor
  · intro hzero
    let f : ℝ → ℝ := fun t ↦ ∑ r : Fin 3, v r * quadLagrangeShape a c b r t
    have hderiv : ∀ t, HasDerivWithinAt f
        (∑ r : Fin 3, v r * quadLagrangeShapeDeriv a c b r t) (Icc a b) t := fun t ↦ by
      have hs : HasDerivAt (fun x ↦ ∑ r : Fin 3, v r * quadLagrangeShape a c b r x)
          (∑ r : Fin 3, v r * quadLagrangeShapeDeriv a c b r t) t := by
        convert HasDerivAt.sum fun r (_ : r ∈ Finset.univ) ↦
          (hasDerivAt_quadLagrangeShape a c b r t).const_mul (v r)
        simp only [Finset.sum_apply]
      exact hs.hasDerivWithinAt
    have hf0 : ∀ t ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) t := fun t ht ↦ by
      rw [← hzero t ht]; exact hderiv t
    have hconst : ∀ x ∈ Icc a b, f x = f a := fun x hx ↦ by
      have hnorm : ‖f x - f a‖ ≤ 0 * (x - a) :=
        norm_image_sub_le_of_norm_deriv_le_segment' hf0
          (fun t _ ↦ by simp) x hx
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
      exact hnorm
    have hval : ∀ j : Fin 3, f (quadNodes a c b j) = v j := fun j ↦ by
      change ∑ r : Fin 3, v r * quadLagrangeShape a c b r (quadNodes a c b j) = v j
      rw [Finset.sum_eq_single j]
      · simp [quadLagrangeShape_quadNodes hac.ne hcb.ne hab.ne j j]
      · intro r _ hrj; simp [quadLagrangeShape_quadNodes hac.ne hcb.ne hab.ne r j, hrj]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
    have hc : f c = f a := hconst c ⟨hac.le, hcb.le⟩
    have hb : f b = f a := hconst b ⟨hab.le, le_rfl⟩
    exact ⟨by simpa [quadNodes_zero, quadNodes_one] using
        (hval 0).symm.trans (hc.symm.trans (hval 1)),
      by simpa [quadNodes_one, quadNodes_two] using
        (hval 1).symm.trans (hc.trans (hb.symm.trans (hval 2)))⟩
  · rintro ⟨h01, h12⟩ t _
    have hsum : (∑ r : Fin 3, v r * quadLagrangeShapeDeriv a c b r t) =
        v 0 * ∑ r : Fin 3, quadLagrangeShapeDeriv a c b r t := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three, h01, h12]; ring
    rw [hsum, sum_quadLagrangeShapeDeriv hac.ne hcb.ne hab.ne t, mul_zero]

/-! ### 3. Exact Midpoint Closed Forms (`c = (a + b) / 2`) -/

private lemma quadLagrangeShape_midpoint_affine {a b : ℝ} (hab : a ≠ b) (r : Fin 3) (t : ℝ) :
    quadLagrangeShape a ((a + b) / 2) b r t =
      let u := (t - a) / (b - a)
      match r with
      | ⟨0, _⟩ => 2 * u ^ 2 - 3 * u + 1
      | ⟨1, _⟩ => -4 * u ^ 2 + 4 * u
      | ⟨2, _⟩ => 2 * u ^ 2 - u := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  match r with
  | ⟨0, _⟩ =>
    change ((t - (a + b) / 2) * (t - b)) / ((a - (a + b) / 2) * (a - b)) = _
    have hm : 2 * a - (a + b) ≠ 0 := by intro h; apply hab; linarith
    have hden : (a - (a + b) / 2) * (a - b) = (b - a) ^ 2 / 2 := by ring
    rw [hden]; field_simp [hba, hab']; ring
  | ⟨1, _⟩ =>
    change ((t - a) * (t - b)) / (((a + b) / 2 - a) * ((a + b) / 2 - b)) = _
    have hden : ((a + b) / 2 - a) * ((a + b) / 2 - b) = -(b - a) ^ 2 / 4 := by ring
    rw [hden]; field_simp [hba]; ring
  | ⟨2, _⟩ =>
    change ((t - a) * (t - (a + b) / 2)) / ((b - a) * (b - (a + b) / 2)) = _
    have hden : (b - a) * (b - (a + b) / 2) = (b - a) ^ 2 / 2 := by ring
    rw [hden]; field_simp [hba]; ring

private lemma quadLagrangeShapeDeriv_midpoint_affine {a b : ℝ} (hab : a ≠ b) (r : Fin 3)
    (t : ℝ) :
    quadLagrangeShapeDeriv a ((a + b) / 2) b r t =
      (b - a)⁻¹ *
        let u := (t - a) / (b - a)
        match r with
        | ⟨0, _⟩ => 4 * u - 3
        | ⟨1, _⟩ => -8 * u + 4
        | ⟨2, _⟩ => 4 * u - 1 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  match r with
  | ⟨0, _⟩ =>
    change (2 * t - ((a + b) / 2 + b)) / ((a - (a + b) / 2) * (a - b)) = _
    have hden : (a - (a + b) / 2) * (a - b) = (b - a) ^ 2 / 2 := by ring
    rw [hden]; field_simp [hba]; ring
  | ⟨1, _⟩ =>
    change (2 * t - (a + b)) / (((a + b) / 2 - a) * ((a + b) / 2 - b)) = _
    have hden : ((a + b) / 2 - a) * ((a + b) / 2 - b) = -(b - a) ^ 2 / 4 := by ring
    rw [hden]; field_simp [hba]; ring
  | ⟨2, _⟩ =>
    change (2 * t - (a + (a + b) / 2)) / ((b - a) * (b - (a + b) / 2)) = _
    have hden : (b - a) * (b - (a + b) / 2) = (b - a) ^ 2 / 2 := by ring
    rw [hden]; field_simp [hba]; ring

/-- Closed form for the midpoint quadratic bubble `φ₁(t) = 4 (t - a) (b - t) / (b - a)²`
(`a ≠ b`). -/
theorem quadLagrangeShape_midpoint_one {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    quadLagrangeShape a ((a + b) / 2) b 1 t = 4 * (t - a) * (b - t) / (b - a) ^ 2 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [quadLagrangeShape_midpoint_affine hab 1 t]; field_simp [hba]; ring

/-- Closed form for the midpoint bubble derivative `4 (a + b - 2 t) / (b - a)²` (`a ≠ b`). -/
theorem quadLagrangeShapeDeriv_midpoint_one {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    quadLagrangeShapeDeriv a ((a + b) / 2) b 1 t = 4 * (a + b - 2 * t) / (b - a) ^ 2 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [quadLagrangeShapeDeriv_midpoint_affine hab 1 t]; field_simp [hba]; ring

/-- Constant second derivative of the midpoint quadratic bubble: `-8 / (b - a)²` (`a ≠ b`). -/
theorem quadLagrangeShapeSecondDeriv_midpoint_one {a b : ℝ} (hab : a ≠ b) :
    quadLagrangeShapeSecondDeriv a ((a + b) / 2) b 1 = -8 / (b - a) ^ 2 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [quadLagrangeShapeSecondDeriv_one]
  have hden : ((a + b) / 2 - a) * ((a + b) / 2 - b) = -(b - a) ^ 2 / 4 := by ring
  rw [hden]; field_simp [hba]; ring

/-- The midpoint quadratic bubble is nonnegative on `[a, b]` when `a < b`. -/
theorem quadLagrangeShape_midpoint_one_nonneg {a b : ℝ} (hab : a < b) {t : ℝ}
    (ht : t ∈ Icc a b) : 0 ≤ quadLagrangeShape a ((a + b) / 2) b 1 t := by
  rw [quadLagrangeShape_midpoint_one hab.ne]
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.1))
    (sub_nonneg.mpr ht.2)) (sq_nonneg _)

/-- The midpoint quadratic bubble satisfies `φ₁(t) ≤ 1` for all `t ∈ ℝ` (`a ≠ b`). -/
theorem quadLagrangeShape_midpoint_one_le_one {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    quadLagrangeShape a ((a + b) / 2) b 1 t ≤ 1 := by
  have hpos : 0 < (b - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab.symm)
  rw [quadLagrangeShape_midpoint_one hab, div_le_one hpos]
  nlinarith [sq_nonneg (2 * t - a - b)]

/-- Exact integral of the midpoint quadratic bubble: `2 (b - a) / 3` (`a ≠ b`). -/
theorem integral_midpoint_bubble {a b : ℝ} (hab : a ≠ b) :
    (∫ t in a..b, quadLagrangeShape a ((a + b) / 2) b 1 t) = 2 * (b - a) / 3 := by
  have hfun : (fun t ↦ quadLagrangeShape a ((a + b) / 2) b 1 t) =
      fun t ↦ 0 * ((t - a) / (b - a)) ^ 4 + 0 * ((t - a) / (b - a)) ^ 3 +
        (-4) * ((t - a) / (b - a)) ^ 2 + 4 * ((t - a) / (b - a)) + 0 := by
    ext t; rw [quadLagrangeShape_midpoint_affine hab 1 t]; ring
  rw [hfun, integral_affine_poly4 hab]; ring

/-- Exact `L²` norm squared of the midpoint quadratic bubble: `8 (b - a) / 15` (`a ≠ b`). -/
theorem integral_midpoint_bubble_sq {a b : ℝ} (hab : a ≠ b) :
    (∫ t in a..b, (quadLagrangeShape a ((a + b) / 2) b 1 t) ^ 2) = 8 * (b - a) / 15 := by
  have hfun : (fun t ↦ (quadLagrangeShape a ((a + b) / 2) b 1 t) ^ 2) =
      fun t ↦ 16 * ((t - a) / (b - a)) ^ 4 + (-32) * ((t - a) / (b - a)) ^ 3 +
        16 * ((t - a) / (b - a)) ^ 2 + 0 * ((t - a) / (b - a)) + 0 := by
    ext t; rw [quadLagrangeShape_midpoint_affine hab 1 t]; ring
  rw [hfun, integral_affine_poly4 hab]; ring

/-- Exact `H¹` seminorm squared of the midpoint quadratic bubble: `16 / (3 (b - a))` (`a ≠ b`). -/
theorem integral_midpoint_bubbleDeriv_sq {a b : ℝ} (hab : a ≠ b) :
    (∫ t in a..b, (quadLagrangeShapeDeriv a ((a + b) / 2) b 1 t) ^ 2) =
      16 / (3 * (b - a)) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hfun : (fun t ↦ (quadLagrangeShapeDeriv a ((a + b) / 2) b 1 t) ^ 2) =
      fun t ↦ (b - a)⁻¹ ^ 2 *
        (0 * ((t - a) / (b - a)) ^ 4 + 0 * ((t - a) / (b - a)) ^ 3 +
          64 * ((t - a) / (b - a)) ^ 2 + (-64) * ((t - a) / (b - a)) + 16) := by
    ext t; rw [quadLagrangeShapeDeriv_midpoint_affine hab 1 t]; ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_affine_poly4 hab]
  field_simp [hba]; ring

/-- Exact `L²` cross-integral between either `P¹` shape function and the midpoint quadratic bubble:
`∫_a^b L_m(t) φ₁(t) dt = (b - a) / 3` (`a ≠ b`). -/
theorem integral_linearLagrangeShape_mul_midpoint_bubble {a b : ℝ} (hab : a ≠ b) (m : Fin 2) :
    (∫ t in a..b, linearLagrangeShape a b m t * quadLagrangeShape a ((a + b) / 2) b 1 t) =
      (b - a) / 3 := by
  match m with
  | ⟨0, _⟩ =>
    have hfun : (fun t ↦ linearLagrangeShape a b 0 t *
        quadLagrangeShape a ((a + b) / 2) b 1 t) =
      fun t ↦ 0 * ((t - a) / (b - a)) ^ 4 + 4 * ((t - a) / (b - a)) ^ 3 +
        (-8) * ((t - a) / (b - a)) ^ 2 + 4 * ((t - a) / (b - a)) + 0 := by
      ext t; rw [linearLagrangeShape_affine_zero hab, quadLagrangeShape_midpoint_affine hab 1]; ring
    change (∫ t in a..b, linearLagrangeShape a b 0 t *
      quadLagrangeShape a ((a + b) / 2) b 1 t) = (b - a) / 3
    rw [hfun, integral_affine_poly4 hab]; ring
  | ⟨1, _⟩ =>
    have hfun : (fun t ↦ linearLagrangeShape a b 1 t *
        quadLagrangeShape a ((a + b) / 2) b 1 t) =
      fun t ↦ 0 * ((t - a) / (b - a)) ^ 4 + (-4) * ((t - a) / (b - a)) ^ 3 +
        4 * ((t - a) / (b - a)) ^ 2 + 0 * ((t - a) / (b - a)) + 0 := by
      ext t; rw [linearLagrangeShape_one, quadLagrangeShape_midpoint_affine hab 1]; ring
    change (∫ t in a..b, linearLagrangeShape a b 1 t *
      quadLagrangeShape a ((a + b) / 2) b 1 t) = (b - a) / 3
    rw [hfun, integral_affine_poly4 hab]; ring

/-- Exact cross-integral `∫_a^b L₀(t) φ₁'(t) dt = 2 / 3` (`a ≠ b`). -/
theorem integral_linearLagrangeShape_mul_midpoint_bubbleDeriv_zero {a b : ℝ} (hab : a ≠ b) :
    (∫ t in a..b, linearLagrangeShape a b 0 t * quadLagrangeShapeDeriv a ((a + b) / 2) b 1 t) =
      2 / 3 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hfun : (fun t ↦ linearLagrangeShape a b 0 t *
      quadLagrangeShapeDeriv a ((a + b) / 2) b 1 t) =
    fun t ↦ (b - a)⁻¹ *
      (0 * ((t - a) / (b - a)) ^ 4 + 0 * ((t - a) / (b - a)) ^ 3 +
        8 * ((t - a) / (b - a)) ^ 2 + (-12) * ((t - a) / (b - a)) + 4) := by
    ext t
    rw [linearLagrangeShape_affine_zero hab, quadLagrangeShapeDeriv_midpoint_affine hab 1]; ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_affine_poly4 hab]
  field_simp [hba]; ring

/-- Exact cross-integral `∫_a^b L₁(t) φ₁'(t) dt = -2 / 3` (`a ≠ b`). -/
theorem integral_linearLagrangeShape_mul_midpoint_bubbleDeriv_one {a b : ℝ} (hab : a ≠ b) :
    (∫ t in a..b, linearLagrangeShape a b 1 t * quadLagrangeShapeDeriv a ((a + b) / 2) b 1 t) =
      -2 / 3 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hfun : (fun t ↦ linearLagrangeShape a b 1 t *
      quadLagrangeShapeDeriv a ((a + b) / 2) b 1 t) =
    fun t ↦ (b - a)⁻¹ *
      (0 * ((t - a) / (b - a)) ^ 4 + 0 * ((t - a) / (b - a)) ^ 3 +
        (-8) * ((t - a) / (b - a)) ^ 2 + 4 * ((t - a) / (b - a)) + 0) := by
    ext t; rw [linearLagrangeShape_one, quadLagrangeShapeDeriv_midpoint_affine hab 1]; ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_affine_poly4 hab]
  field_simp [hba]; ring

/-- Unified exact cross-integral `∫_a^b L_m(t) φ₁'(t) dt = if m = 0 then 2 / 3 else -2 / 3`. -/
theorem integral_linearLagrangeShape_mul_midpoint_bubbleDeriv {a b : ℝ} (hab : a ≠ b)
    (m : Fin 2) :
    (∫ t in a..b, linearLagrangeShape a b m t * quadLagrangeShapeDeriv a ((a + b) / 2) b 1 t) =
      if m = 0 then 2 / 3 else -2 / 3 := by
  match m with
  | ⟨0, _⟩ => exact integral_linearLagrangeShape_mul_midpoint_bubbleDeriv_zero hab
  | ⟨1, _⟩ => exact integral_linearLagrangeShape_mul_midpoint_bubbleDeriv_one hab

private lemma integral_midpoint_mass_entry {a b : ℝ} (hab : a ≠ b) (i j : Fin 3)
    (c₄ c₃ c₂ c₁ c₀ v : ℝ)
    (hpoly : ∀ t, quadLagrangeShape a ((a + b) / 2) b i t *
        quadLagrangeShape a ((a + b) / 2) b j t =
      c₄ * ((t - a) / (b - a)) ^ 4 + c₃ * ((t - a) / (b - a)) ^ 3 +
        c₂ * ((t - a) / (b - a)) ^ 2 + c₁ * ((t - a) / (b - a)) + c₀)
    (hval : c₄ / 5 + c₃ / 4 + c₂ / 3 + c₁ / 2 + c₀ = v / 30) :
    (∫ t in a..b, quadLagrangeShape a ((a + b) / 2) b i t *
      quadLagrangeShape a ((a + b) / 2) b j t) = (b - a) / 30 * v := by
  rw [show (fun t ↦ quadLagrangeShape a ((a + b) / 2) b i t *
      quadLagrangeShape a ((a + b) / 2) b j t) = _ from funext hpoly,
    integral_affine_poly4 hab, hval]
  ring

private lemma integral_midpoint_stiff_entry {a b : ℝ} (hab : a ≠ b) (i j : Fin 3)
    (c₂ c₁ c₀ v : ℝ)
    (hpoly : ∀ t, quadLagrangeShapeDeriv a ((a + b) / 2) b i t *
        quadLagrangeShapeDeriv a ((a + b) / 2) b j t =
      (b - a)⁻¹ ^ 2 * (0 * ((t - a) / (b - a)) ^ 4 + 0 * ((t - a) / (b - a)) ^ 3 +
        c₂ * ((t - a) / (b - a)) ^ 2 + c₁ * ((t - a) / (b - a)) + c₀))
    (hval : c₂ / 3 + c₁ / 2 + c₀ = v / 3) :
    (∫ t in a..b, quadLagrangeShapeDeriv a ((a + b) / 2) b i t *
      quadLagrangeShapeDeriv a ((a + b) / 2) b j t) = (3 * (b - a))⁻¹ * v := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [show (fun t ↦ quadLagrangeShapeDeriv a ((a + b) / 2) b i t *
      quadLagrangeShapeDeriv a ((a + b) / 2) b j t) = _ from funext hpoly,
    intervalIntegral.integral_const_mul, integral_affine_poly4 hab]
  have hval' : (0 : ℝ) / 5 + 0 / 4 + c₂ / 3 + c₁ / 2 + c₀ = v / 3 := by
    rw [zero_div, zero_div, zero_add, zero_add]; exact hval
  rw [hval']; field_simp [hba]

/-- Explicit `3 × 3` closed form for the midpoint `P²` element mass matrix:
`((b - a) / 30) • ![![4, 2, -1], ![2, 16, 2], ![-1, 2, 4]]` (`a ≠ b`). -/
theorem elementP2MassMatrix_midpoint_eq {a b : ℝ} (hab : a ≠ b) :
    elementP2MassMatrix a ((a + b) / 2) b =
      ((b - a) / 30) • Matrix.of ![![(4 : ℝ), 2, -1], ![2, 16, 2], ![-1, 2, 4]] := by
  ext i j
  rw [elementP2MassMatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    exact integral_midpoint_mass_entry hab 0 0 4 (-12) 13 (-6) 1 4
      (fun t ↦ by rw [quadLagrangeShape_midpoint_affine hab 0]; ring) (by norm_num)
  | ⟨0, _⟩, ⟨1, _⟩ =>
    exact integral_midpoint_mass_entry hab 0 1 (-8) 20 (-16) 4 0 2
      (fun t ↦ by rw [quadLagrangeShape_midpoint_affine hab 0,
        quadLagrangeShape_midpoint_affine hab 1]; ring) (by norm_num)
  | ⟨0, _⟩, ⟨2, _⟩ =>
    exact integral_midpoint_mass_entry hab 0 2 4 (-8) 5 (-1) 0 (-1)
      (fun t ↦ by rw [quadLagrangeShape_midpoint_affine hab 0,
        quadLagrangeShape_midpoint_affine hab 2]; ring) (by norm_num)
  | ⟨1, _⟩, ⟨0, _⟩ =>
    exact integral_midpoint_mass_entry hab 1 0 (-8) 20 (-16) 4 0 2
      (fun t ↦ by rw [quadLagrangeShape_midpoint_affine hab 1,
        quadLagrangeShape_midpoint_affine hab 0]; ring) (by norm_num)
  | ⟨1, _⟩, ⟨1, _⟩ =>
    exact integral_midpoint_mass_entry hab 1 1 16 (-32) 16 0 0 16
      (fun t ↦ by rw [quadLagrangeShape_midpoint_affine hab 1]; ring) (by norm_num)
  | ⟨1, _⟩, ⟨2, _⟩ =>
    exact integral_midpoint_mass_entry hab 1 2 (-8) 12 (-4) 0 0 2
      (fun t ↦ by rw [quadLagrangeShape_midpoint_affine hab 1,
        quadLagrangeShape_midpoint_affine hab 2]; ring) (by norm_num)
  | ⟨2, _⟩, ⟨0, _⟩ =>
    exact integral_midpoint_mass_entry hab 2 0 4 (-8) 5 (-1) 0 (-1)
      (fun t ↦ by rw [quadLagrangeShape_midpoint_affine hab 2,
        quadLagrangeShape_midpoint_affine hab 0]; ring) (by norm_num)
  | ⟨2, _⟩, ⟨1, _⟩ =>
    exact integral_midpoint_mass_entry hab 2 1 (-8) 12 (-4) 0 0 2
      (fun t ↦ by rw [quadLagrangeShape_midpoint_affine hab 2,
        quadLagrangeShape_midpoint_affine hab 1]; ring) (by norm_num)
  | ⟨2, _⟩, ⟨2, _⟩ =>
    exact integral_midpoint_mass_entry hab 2 2 4 (-4) 1 0 0 4
      (fun t ↦ by rw [quadLagrangeShape_midpoint_affine hab 2]; ring) (by norm_num)

/-- Explicit `3 × 3` closed form for the midpoint `P²` element stiffness matrix:
`(3 * (b - a))⁻¹ • ![![7, -8, 1], ![-8, 16, -8], ![1, -8, 7]]` (`a ≠ b`). -/
theorem elementP2StiffnessMatrix_midpoint_eq {a b : ℝ} (hab : a ≠ b) :
    elementP2StiffnessMatrix a ((a + b) / 2) b =
      (3 * (b - a))⁻¹ • Matrix.of ![![(7 : ℝ), -8, 1], ![-8, 16, -8], ![1, -8, 7]] := by
  ext i j
  rw [elementP2StiffnessMatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    exact integral_midpoint_stiff_entry hab 0 0 16 (-24) 9 7
      (fun t ↦ by rw [quadLagrangeShapeDeriv_midpoint_affine hab 0]; ring) (by norm_num)
  | ⟨0, _⟩, ⟨1, _⟩ =>
    exact integral_midpoint_stiff_entry hab 0 1 (-32) 40 (-12) (-8)
      (fun t ↦ by rw [quadLagrangeShapeDeriv_midpoint_affine hab 0,
        quadLagrangeShapeDeriv_midpoint_affine hab 1]; ring) (by norm_num)
  | ⟨0, _⟩, ⟨2, _⟩ =>
    exact integral_midpoint_stiff_entry hab 0 2 16 (-16) 3 1
      (fun t ↦ by rw [quadLagrangeShapeDeriv_midpoint_affine hab 0,
        quadLagrangeShapeDeriv_midpoint_affine hab 2]; ring) (by norm_num)
  | ⟨1, _⟩, ⟨0, _⟩ =>
    exact integral_midpoint_stiff_entry hab 1 0 (-32) 40 (-12) (-8)
      (fun t ↦ by rw [quadLagrangeShapeDeriv_midpoint_affine hab 1,
        quadLagrangeShapeDeriv_midpoint_affine hab 0]; ring) (by norm_num)
  | ⟨1, _⟩, ⟨1, _⟩ =>
    exact integral_midpoint_stiff_entry hab 1 1 64 (-64) 16 16
      (fun t ↦ by rw [quadLagrangeShapeDeriv_midpoint_affine hab 1]; ring) (by norm_num)
  | ⟨1, _⟩, ⟨2, _⟩ =>
    exact integral_midpoint_stiff_entry hab 1 2 (-32) 24 (-4) (-8)
      (fun t ↦ by rw [quadLagrangeShapeDeriv_midpoint_affine hab 1,
        quadLagrangeShapeDeriv_midpoint_affine hab 2]; ring) (by norm_num)
  | ⟨2, _⟩, ⟨0, _⟩ =>
    exact integral_midpoint_stiff_entry hab 2 0 16 (-16) 3 1
      (fun t ↦ by rw [quadLagrangeShapeDeriv_midpoint_affine hab 2,
        quadLagrangeShapeDeriv_midpoint_affine hab 0]; ring) (by norm_num)
  | ⟨2, _⟩, ⟨1, _⟩ =>
    exact integral_midpoint_stiff_entry hab 2 1 (-32) 24 (-4) (-8)
      (fun t ↦ by rw [quadLagrangeShapeDeriv_midpoint_affine hab 2,
        quadLagrangeShapeDeriv_midpoint_affine hab 1]; ring) (by norm_num)
  | ⟨2, _⟩, ⟨2, _⟩ =>
    exact integral_midpoint_stiff_entry hab 2 2 16 (-8) 1 7
      (fun t ↦ by rw [quadLagrangeShapeDeriv_midpoint_affine hab 2]; ring) (by norm_num)

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `[0, 1]` -/

/-- Non-vacuity witness for `P¹` on `[0, 1]`: the mass matrix is positive definite while the
stiffness matrix is positive semidefinite and strictly singular (`![1, 1]` is in its kernel). -/
theorem exists_elementP1_unitInterval_witness :
    (elementP1MassMatrix 0 1).PosDef ∧
      (elementP1StiffnessMatrix 0 1).PosSemidef ∧
      ¬ (elementP1StiffnessMatrix 0 1).PosDef := by
  refine ⟨posDef_elementP1MassMatrix zero_lt_one,
    posSemidef_elementP1StiffnessMatrix zero_lt_one, fun hpd ↦ ?_⟩
  have hne : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 0; norm_num at this
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hne
  rw [elementP1StiffnessMatrix_mulVec_one, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Sharpness witness for `a < b` in `posDef_elementP1MassMatrix`: at `a = b = 0`, the `P¹` mass
matrix is `0` and therefore not positive definite. -/
theorem not_posDef_elementP1MassMatrix_degenerate : ¬ (elementP1MassMatrix 0 0).PosDef := by
  intro hpd
  have hne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 0; norm_num at this
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hne
  have hm0 : elementP1MassMatrix 0 0 = 0 := by ext i j; simp [elementP1MassMatrix_apply]
  rw [hm0, Matrix.zero_mulVec, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Non-vacuity witness for midpoint `P²` on `[0, 1]` (`c = 1 / 2`): positive-definite mass matrix,
positive-semidefinite singular stiffness matrix, and explicit bubble integrals `8 / 15` and
`16 / 3`. -/
theorem exists_elementP2_midpoint_witness :
    (elementP2MassMatrix 0 (1 / 2) 1).PosDef ∧
      (elementP2StiffnessMatrix 0 (1 / 2) 1).PosSemidef ∧
      ¬ (elementP2StiffnessMatrix 0 (1 / 2) 1).PosDef ∧
      (∫ t in (0 : ℝ)..1, (quadLagrangeShape 0 (1 / 2) 1 1 t) ^ 2) = 8 / 15 ∧
      (∫ t in (0 : ℝ)..1, (quadLagrangeShapeDeriv 0 (1 / 2) 1 1 t) ^ 2) = 16 / 3 := by
  have hac : (0 : ℝ) < 1 / 2 := by norm_num
  have hcb : (1 / 2 : ℝ) < 1 := by norm_num
  have hm : ((0 : ℝ) + 1) / 2 = 1 / 2 := by norm_num
  refine ⟨posDef_elementP2MassMatrix hac hcb, posSemidef_elementP2StiffnessMatrix hac hcb,
    fun hpd ↦ ?_, ?_, ?_⟩
  · have hne : (![1, 1, 1] : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ by
      have := congr_fun h0 0; norm_num at this
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hne
    rw [elementP2StiffnessMatrix_mulVec_one hac.ne hcb.ne zero_ne_one, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  · rw [← hm, integral_midpoint_bubble_sq (zero_ne_one' ℝ)]; norm_num
  · rw [← hm, integral_midpoint_bubbleDeriv_sq (zero_ne_one' ℝ)]; norm_num

/-- Non-vacuity and sharpness witness for non-midpoint `P²` on `[0, 1]` (`c = 1 / 3`): mass matrix
is positive definite, stiffness matrix is positive semidefinite and singular, and the interior
bubble reaches `9 / 8 > 1` at `t = 1 / 2`, differing from the midpoint bubble. -/
theorem exists_elementP2_nonmidpoint_witness :
    (elementP2MassMatrix 0 (1 / 3) 1).PosDef ∧
      (elementP2StiffnessMatrix 0 (1 / 3) 1).PosSemidef ∧
      ¬ (elementP2StiffnessMatrix 0 (1 / 3) 1).PosDef ∧
      quadLagrangeShape 0 (1 / 3) 1 1 (1 / 2) = 9 / 8 := by
  have hac : (0 : ℝ) < 1 / 3 := by norm_num
  have hcb : (1 / 3 : ℝ) < 1 := by norm_num
  refine ⟨posDef_elementP2MassMatrix hac hcb, posSemidef_elementP2StiffnessMatrix hac hcb,
    fun hpd ↦ ?_, by rw [quadLagrangeShape_one]; norm_num⟩
  have hne : (![1, 1, 1] : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 0; norm_num at this
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hne
  rw [elementP2StiffnessMatrix_mulVec_one hac.ne hcb.ne zero_ne_one, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Contrast witness showing that unlike `P¹`, `P²` endpoint shape functions take negative values
on `[0, 1]`: `φ₀(3 / 4) = -1 / 8 < 0` at `c = 1 / 2`. -/
theorem exists_quadLagrangeShape_neg_on_unitInterval :
    ∃ t ∈ Icc (0 : ℝ) 1, quadLagrangeShape 0 (1 / 2) 1 0 t < 0 :=
  ⟨3 / 4, by norm_num, by rw [quadLagrangeShape_zero]; norm_num⟩

/-- Degree-sharpness witness for `P¹` reproduction: `X²` (`natDegree = 2`) is not reproduced at
`t = 1 / 2` by `linearLagrangeShape 0 1`. -/
theorem exists_linearLagrange_not_reproduce_quadratic :
    ∃ p : Polynomial ℝ, p.natDegree = 2 ∧
      p.eval (1 / 2) ≠
        p.eval 0 * linearLagrangeShape 0 1 0 (1 / 2) +
          p.eval 1 * linearLagrangeShape 0 1 1 (1 / 2) := by
  refine ⟨X ^ 2, natDegree_X_pow 2, ?_⟩
  simp only [eval_pow, eval_X, linearLagrangeShape_zero, linearLagrangeShape_one]; norm_num

/-- Degree-sharpness witness for `P²` reproduction: `X³` (`natDegree = 3`) is not reproduced at
`t = 1 / 4` by `quadLagrangeShape 0 (1 / 2) 1` nor by `quadLagrangeShape 0 (1 / 3) 1`. -/
theorem exists_quadLagrange_not_reproduce_cubic :
    ∃ p : Polynomial ℝ, p.natDegree = 3 ∧
      (p.eval (1 / 4) ≠
        ∑ r : Fin 3, p.eval (quadNodes 0 (1 / 2) 1 r) *
          quadLagrangeShape 0 (1 / 2) 1 r (1 / 4)) ∧
      (p.eval (1 / 4) ≠
        ∑ r : Fin 3, p.eval (quadNodes 0 (1 / 3) 1 r) *
          quadLagrangeShape 0 (1 / 3) 1 r (1 / 4)) := by
  refine ⟨X ^ 3, natDegree_X_pow 3, ?_, ?_⟩
  · rw [Fin.sum_univ_three]
    simp only [quadNodes_zero, quadNodes_one, quadNodes_two, quadLagrangeShape_zero,
      quadLagrangeShape_one, quadLagrangeShape_two, eval_pow, eval_X]; norm_num
  · rw [Fin.sum_univ_three]
    simp only [quadNodes_zero, quadNodes_one, quadNodes_two, quadLagrangeShape_zero,
      quadLagrangeShape_one, quadLagrangeShape_two, eval_pow, eval_X]; norm_num

/-- Sharpness witness for `a < c < b` in `posDef_elementP2MassMatrix`: when `c = a = 0`,
`elementP2MassMatrix 0 0 1` is not positive definite. -/
theorem not_posDef_elementP2MassMatrix_degenerate : ¬ (elementP2MassMatrix 0 0 1).PosDef := by
  intro hpd
  have hne : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 0; norm_num at this
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hne
  rw [star_trivial, dotProduct_elementP2MassMatrix_mulVec] at hpos
  have hzero : (fun t ↦ (∑ r : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) r *
      quadLagrangeShape 0 0 1 r t) ^ 2) = fun _ ↦ 0 := by
    ext t; rw [Fin.sum_univ_three]; simp [quadLagrangeShape_zero]
  rw [hzero, intervalIntegral.integral_zero] at hpos
  exact lt_irrefl 0 hpos

end FiniteElement

end
