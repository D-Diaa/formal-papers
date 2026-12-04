module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# General Interval, Jacobi, and Shifted Jacobi W-Functions

Develops orthogonal W-functions (square-root-weighted orthonormal polynomials) on general real
intervals, on `[-1, 1]` for Jacobi weights, and on `[0, 1]` for shifted Jacobi weights, together
with their `L²` completeness, interior derivative formulas, even-parameter polynomial regularity,
odd-parameter endpoint singularity, and boundary-defect identities under standard Lean axioms.

1. **General interval W-functions and integration-by-parts boundary laws**:
   - `Polynomial.intervalWFunction` transfers weighted polynomial orthonormality on `a..b` to
     unweighted `L²` orthonormality.
   - `Polynomial.integral_deriv_mul_add_integral_deriv_mul_uIoo` and
     `Polynomial.integral_deriv_mul_add_integral_deriv_mul` express the symmetric sum of inner
     products `(ψ_m', ψ_n) + (ψ_n', ψ_m)` through endpoint boundary values, yielding skew-symmetry
     `Dᵀ = -D` whenever endpoint values vanish.
2. **Jacobi and shifted Jacobi W-functions, orthonormality, and `L²` completeness**:
   - `Polynomial.jacobiWFunction` on `[-1, 1]` and `Polynomial.shiftedJacobiWFunction` on `[0, 1]`,
     related on `[0, 1]` by `shiftedJacobiWFunction α β n r = √2 * jacobiWFunction α β n (2r - 1)`.
   - Unweighted `L²` orthonormality and `L²` vanishing completeness criteria on `(-1, 1)` and
     `(0, 1)` for `-1 < α` and `-1 < β`, explicit interior derivative
     `Polynomial.hasDerivAt_jacobiWFunction_Ioo`, and affine scaling of differentiation inner
     products.
3. **Endpoint regularity, polynomial/analytic even-parameter regime, and `β = 0` boundary laws**:
   - Polynomial representation and global smoothness/real-analyticity for even integer parameters
     `(2k, 2l)`, contrasted with endpoint non-differentiability at `r = 0` for `(α, β) = (1, 1)`.
   - Pairwise derivative-product integrability
     `Polynomial.intervalIntegrable_deriv_jacobiWFunction_mul` and symmetric boundary laws
     `Polynomial.integral_deriv_jacobiWFunction_add` and
     `Polynomial.integral_deriv_shiftedJacobiWFunction_add` for `0 ≤ α, 0 ≤ β`, plus exact
     boundary values, defect formulas at `β = 0` (`0 < α` and `α = 0`), and the concrete
     `(α, β) = (1, 0)` non-skew-symmetry witness.

## Main declarations

* `Polynomial.intervalWFunction`, `Polynomial.intervalWFunction_def`,
  `Polynomial.intervalWFunction_apply`, `Polynomial.integral_intervalWFunction_mul_eq`,
  `Polynomial.integral_intervalWFunction_orthonormal`,
  `Polynomial.integral_deriv_mul_add_integral_deriv_mul_uIoo`,
  `Polynomial.integral_deriv_mul_add_integral_deriv_mul`,
  `Polynomial.transpose_derivMatrix_eq_neg_of_uIoo`,
  `Polynomial.transpose_derivMatrix_eq_neg_of_eq_zero`.
* `Polynomial.jacobiWFunction`, `Polynomial.jacobiWFunction_def`,
  `Polynomial.jacobiWFunction_apply`, `Polynomial.jacobiWFunction_eq_intervalWFunction`,
  `Polynomial.continuousOn_jacobiWFunction`, `Polynomial.jacobiWFunction_neg_one_of_pos`,
  `Polynomial.jacobiWFunction_one_of_pos`, `Polynomial.integral_jacobiWFunction_mul`,
  `Polynomial.ae_eq_zero_of_forall_integral_jacobiWFunction_eq_zero`,
  `Polynomial.hasDerivAt_jacobiWFunction_Ioo`.
* `Polynomial.shiftedJacobiWFunction`, `Polynomial.shiftedJacobiWFunction_def`,
  `Polynomial.shiftedJacobiWFunction_apply`,
  `Polynomial.shiftedJacobiWFunction_eq_mul_jacobiWFunction`,
  `Polynomial.continuousOn_shiftedJacobiWFunction`,
  `Polynomial.shiftedJacobiWFunction_zero_of_pos`,
  `Polynomial.shiftedJacobiWFunction_one_of_pos`,
  `Polynomial.integral_shiftedJacobiWFunction_mul`,
  `Polynomial.ae_eq_zero_of_forall_integral_shiftedJacobiWFunction_eq_zero`,
  `Polynomial.integral_deriv_shiftedJacobiWFunction_mul`.
* `Polynomial.exists_poly_jacobiWFunction_even`,
  `Polynomial.exists_poly_shiftedJacobiWFunction_even`,
  `Polynomial.contDiff_shiftedJacobiWFunction_even`,
  `Polynomial.analyticAt_shiftedJacobiWFunction_even`,
  `Polynomial.not_differentiableWithinAt_shiftedJacobiWFunction_zero`,
  `Polynomial.intervalIntegrable_deriv_jacobiWFunction_mul`,
  `Polynomial.integral_deriv_jacobiWFunction_add`,
  `Polynomial.integral_deriv_shiftedJacobiWFunction_add`,
  `Polynomial.jacobiNormSq_zero_right`,
  `Polynomial.shiftedJacobiWFunction_zero_right_eval_zero`,
  `Polynomial.shiftedJacobiWFunction_zero_zero_eval_one`,
  `Polynomial.integral_deriv_shiftedJacobiWFunction_zero_right_add`,
  `Polynomial.integral_deriv_shiftedJacobiWFunction_zero_zero_add`,
  `Polynomial.integral_deriv_shiftedJacobiWFunction_one_zero_witness`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff Matrix

namespace Polynomial

/-! ### 1. General interval W-functions and boundary skew-symmetry -/

section IntervalWFunction

/-- Square-root-weighted interval W-function `x ↦ √(w x) * p x` associated to a weight `w : ℝ → ℝ`
and a function `p : ℝ → ℝ`. -/
def intervalWFunction (w p : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (w x) * p x

/-- Unapplied definitional expansion of `Polynomial.intervalWFunction`. -/
theorem intervalWFunction_def (w p : ℝ → ℝ) :
    intervalWFunction w p = fun x ↦ Real.sqrt (w x) * p x := by
  rfl

/-- Pointwise evaluation of `Polynomial.intervalWFunction`. -/
@[simp, grind =]
theorem intervalWFunction_apply (w p : ℝ → ℝ) (x : ℝ) :
    intervalWFunction w p x = Real.sqrt (w x) * p x := by
  rfl

/-- Whenever `0 ≤ w x` on `Set.uIcc a b`, the unweighted product of `intervalWFunction w p` and
`intervalWFunction w q` integrates to the `w`-weighted inner product of `p` and `q` on `a..b`. -/
theorem integral_intervalWFunction_mul_eq {a b : ℝ} {w : ℝ → ℝ}
    (hw : ∀ x ∈ uIcc a b, 0 ≤ w x) (p q : ℝ → ℝ) :
    (∫ x in a..b, intervalWFunction w p x * intervalWFunction w q x) =
      ∫ x in a..b, w x * p x * q x := by
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  simp only [intervalWFunction_apply]
  have hwx : Real.sqrt (w x) * Real.sqrt (w x) = w x := Real.mul_self_sqrt (hw x hx)
  linarith [show Real.sqrt (w x) * p x * (Real.sqrt (w x) * q x) =
    (Real.sqrt (w x) * Real.sqrt (w x)) * (p x * q x) by ring,
    congr_arg (· * (p x * q x)) hwx]

/-- Orthonormality transfer from a `w`-orthonormal family `p` on `a..b` (with `0 ≤ w` on
`Set.uIcc a b`) to the unweighted `L²` family `fun m ↦ intervalWFunction w (p m)`. -/
theorem integral_intervalWFunction_orthonormal {ι : Type*} [DecidableEq ι] {a b : ℝ}
    {w : ℝ → ℝ} (hw : ∀ x ∈ uIcc a b, 0 ≤ w x) {p : ι → ℝ → ℝ}
    (horth : ∀ m n, (∫ x in a..b, w x * p m x * p n x) = if m = n then 1 else 0) (m n : ι) :
    (∫ x in a..b, intervalWFunction w (p m) x * intervalWFunction w (p n) x) =
      if m = n then 1 else 0 := by
  rw [integral_intervalWFunction_mul_eq hw, horth]

private lemma ae_uIoc_mem_uIoo (a b : ℝ) :
    ∀ᵐ x ∂(volume.restrict (uIoc a b)), x ∈ uIoo a b := by
  rcases le_total a b with hab | hab
  · rw [uIoc_of_le hab, uIoo_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  · rw [uIoc_of_ge hab, uIoo_of_ge hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo

private lemma mem_uIcc_of_mem_uIoo {a b x : ℝ} (hx : x ∈ uIoo a b) : x ∈ uIcc a b := by
  rcases le_total a b with hab | hab
  · rw [uIoo_of_le hab] at hx; rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hx
  · rw [uIoo_of_ge hab] at hx; rw [uIcc_of_ge hab]; exact Ioo_subset_Icc_self hx

/-- Symmetric integration-by-parts boundary identity on `a..b` requiring continuity on
`Set.uIcc a b`, differentiability only on the open interval `Set.uIoo a b`, and interval
integrability of the products `u' * v` and `v' * u`. -/
theorem integral_deriv_mul_add_integral_deriv_mul_uIoo {a b : ℝ} {u v : ℝ → ℝ}
    (hu : ContinuousOn u (uIcc a b)) (hv : ContinuousOn v (uIcc a b))
    (hu' : ∀ x ∈ uIoo a b, DifferentiableAt ℝ u x)
    (hv' : ∀ x ∈ uIoo a b, DifferentiableAt ℝ v x)
    (huv : IntervalIntegrable (fun x ↦ deriv u x * v x) volume a b)
    (hvu : IntervalIntegrable (fun x ↦ deriv v x * u x) volume a b) :
    (∫ x in a..b, deriv u x * v x) + (∫ x in a..b, deriv v x * u x) =
      u b * v b - u a * v a := by
  have hae : ∀ᵐ x ∂(volume.restrict (uIoc a b)),
      deriv u x * v x + deriv v x * u x = deriv (fun y ↦ u y * v y) x := by
    filter_upwards [ae_uIoc_mem_uIoo a b] with x hx
    have hd : HasDerivAt (fun y ↦ u y * v y) (deriv u x * v x + u x * deriv v x) x :=
      (hu' x hx).hasDerivAt.mul (hv' x hx).hasDerivAt
    rw [hd.deriv]; ring
  have hint_sum := huv.add hvu
  have hint_prod : IntervalIntegrable (deriv (fun y ↦ u y * v y)) volume a b := by
    rw [IntervalIntegrable] at hint_sum ⊢
    refine ⟨hint_sum.1.congr ?_, hint_sum.2.congr ?_⟩
    · exact ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Ioc (min_le_left a b) (le_max_right a b)) hae
    · exact ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Ioc (min_le_right a b) (le_max_left a b)) hae
  rw [← intervalIntegral.integral_add huv hvu, intervalIntegral.integral_congr_ae_restrict hae]
  exact intervalIntegral.integral_deriv_eq_sub_uIoo (hu.mul hv)
    (fun x hx ↦ (hu' x hx).mul (hv' x hx)) hint_prod

/-- Symmetric integration-by-parts boundary identity on `a..b` when `u` and `v` are differentiable
throughout `Set.uIcc a b` with interval-integrable derivatives. -/
theorem integral_deriv_mul_add_integral_deriv_mul {a b : ℝ} {u v : ℝ → ℝ}
    (hu : ∀ x ∈ uIcc a b, DifferentiableAt ℝ u x)
    (hv : ∀ x ∈ uIcc a b, DifferentiableAt ℝ v x)
    (hu' : IntervalIntegrable (deriv u) volume a b)
    (hv' : IntervalIntegrable (deriv v) volume a b) :
    (∫ x in a..b, deriv u x * v x) + (∫ x in a..b, deriv v x * u x) =
      u b * v b - u a * v a := by
  have hu_cont : ContinuousOn u (uIcc a b) := fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v (uIcc a b) := fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt
  exact integral_deriv_mul_add_integral_deriv_mul_uIoo hu_cont hv_cont
    (fun x hx ↦ hu x (mem_uIcc_of_mem_uIoo hx)) (fun x hx ↦ hv x (mem_uIcc_of_mem_uIoo hx))
    (hu'.mul_continuousOn hv_cont) (hv'.mul_continuousOn hu_cont)

/-- Skew-symmetry `Dᵀ = -D` of the `N × N` differentiation matrix
`D_{m, n} = ∫ x in a..b, deriv (ψ m) x * ψ n x` when `ψ m` vanishes at `a` and `b`, is continuous
on `Set.uIcc a b`, differentiable on `Set.uIoo a b`, and has interval-integrable pairwise products
`(ψ m)' * (ψ n)`. -/
theorem transpose_derivMatrix_eq_neg_of_uIoo {a b : ℝ} {N : ℕ} {ψ : Fin N → ℝ → ℝ}
    (hcont : ∀ m, ContinuousOn (ψ m) (uIcc a b))
    (hdiff : ∀ m, ∀ x ∈ uIoo a b, DifferentiableAt ℝ (ψ m) x)
    (hint : ∀ m n, IntervalIntegrable (fun x ↦ deriv (ψ m) x * ψ n x) volume a b)
    (ha : ∀ m, ψ m a = 0) (hb : ∀ m, ψ m b = 0) :
    (Matrix.of fun m n : Fin N ↦ ∫ x in a..b, deriv (ψ m) x * ψ n x)ᵀ =
      -(Matrix.of fun m n : Fin N ↦ ∫ x in a..b, deriv (ψ m) x * ψ n x) := by
  ext m n
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
  have hsum := integral_deriv_mul_add_integral_deriv_mul_uIoo
    (hcont m) (hcont n) (hdiff m) (hdiff n) (hint m n) (hint n m)
  simp only [ha m, hb m, zero_mul, sub_self] at hsum
  linarith

/-- Skew-symmetry `Dᵀ = -D` of the `N × N` differentiation matrix for functions differentiable on
`Set.uIcc a b` with interval-integrable derivatives and vanishing endpoint values. -/
theorem transpose_derivMatrix_eq_neg_of_eq_zero {a b : ℝ} {N : ℕ} {ψ : Fin N → ℝ → ℝ}
    (hdiff : ∀ m, ∀ x ∈ uIcc a b, DifferentiableAt ℝ (ψ m) x)
    (hint : ∀ m, IntervalIntegrable (deriv (ψ m)) volume a b)
    (ha : ∀ m, ψ m a = 0) (hb : ∀ m, ψ m b = 0) :
    (Matrix.of fun m n : Fin N ↦ ∫ x in a..b, deriv (ψ m) x * ψ n x)ᵀ =
      -(Matrix.of fun m n : Fin N ↦ ∫ x in a..b, deriv (ψ m) x * ψ n x) :=
  transpose_derivMatrix_eq_neg_of_uIoo
    (fun m x hx ↦ (hdiff m x hx).continuousAt.continuousWithinAt)
    (fun m x hx ↦ hdiff m x (mem_uIcc_of_mem_uIoo hx))
    (fun m n ↦ (hint m).mul_continuousOn
      (fun x hx ↦ (hdiff n x hx).continuousAt.continuousWithinAt))
    ha hb

end IntervalWFunction

/-! ### 2. Jacobi W-functions on `[-1, 1]` and shifted Jacobi W-functions on `[0, 1]` -/

section JacobiWFunction

private lemma rpow_half_mul_self {t : ℝ} (ht : 0 ≤ t) (γ : ℝ) :
    t ^ (γ / 2) * t ^ (γ / 2) = t ^ γ := by
  rcases ht.eq_or_lt with rfl | hpos
  · by_cases hγ : γ = 0
    · simp [hγ]
    · rw [Real.zero_rpow (div_ne_zero hγ two_ne_zero), Real.zero_rpow hγ, mul_zero]
  · rw [← Real.rpow_add hpos, add_halves]

private lemma sqrt_rpow_eq_rpow_half {t : ℝ} (ht : 0 ≤ t) (γ : ℝ) :
    Real.sqrt (t ^ γ) = t ^ (γ / 2) := by
  rw [← rpow_half_mul_self ht γ, Real.sqrt_mul_self (Real.rpow_nonneg ht _)]

/-- Jacobi W-function `(1 - x) ^ (α / 2) * (1 + x) ^ (β / 2) * p̃_n^{(α, β)}(x)` on `[-1, 1]`. -/
def jacobiWFunction (α β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (1 - x) ^ (α / 2) * (1 + x) ^ (β / 2) * (orthonormalJacobiPoly α β n).eval x

/-- Unapplied definitional expansion of `Polynomial.jacobiWFunction`. -/
theorem jacobiWFunction_def (α β : ℝ) (n : ℕ) :
    jacobiWFunction α β n =
      fun x ↦ (1 - x) ^ (α / 2) * (1 + x) ^ (β / 2) * (orthonormalJacobiPoly α β n).eval x := by
  rfl

/-- Pointwise evaluation of `Polynomial.jacobiWFunction`. -/
@[simp, grind =]
theorem jacobiWFunction_apply (α β : ℝ) (n : ℕ) (x : ℝ) :
    jacobiWFunction α β n x =
      (1 - x) ^ (α / 2) * (1 + x) ^ (β / 2) * (orthonormalJacobiPoly α β n).eval x := by
  rfl

/-- On `[-1, 1]`, `jacobiWFunction α β n` coincides with `intervalWFunction (jacobiWeight α β)`
applied to `(orthonormalJacobiPoly α β n).eval`. -/
theorem jacobiWFunction_eq_intervalWFunction (α β : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    jacobiWFunction α β n x =
      intervalWFunction (jacobiWeight α β) (fun y ↦ (orthonormalJacobiPoly α β n).eval y) x := by
  have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have h2 : 0 ≤ 1 + x := by linarith [hx.1]
  rw [jacobiWFunction_apply, intervalWFunction_apply, jacobiWeight_def,
    Real.sqrt_mul (Real.rpow_nonneg h1 α), sqrt_rpow_eq_rpow_half h1 α,
    sqrt_rpow_eq_rpow_half h2 β]

/-- Continuity of `jacobiWFunction α β n` on `[-1, 1]` whenever `0 ≤ α` and `0 ≤ β`. -/
theorem continuousOn_jacobiWFunction {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ) :
    ContinuousOn (jacobiWFunction α β n) (Icc (-1 : ℝ) 1) := by
  rw [jacobiWFunction_def]
  exact ((((continuous_const.sub continuous_id).rpow_const
    (fun _ ↦ Or.inr (div_nonneg hα zero_le_two))).mul
    ((continuous_const.add continuous_id).rpow_const
      (fun _ ↦ Or.inr (div_nonneg hβ zero_le_two)))).mul
    (orthonormalJacobiPoly α β n).continuous).continuousOn

/-- Vanishing of `jacobiWFunction α β n` at `x = -1` for `0 < β`. -/
theorem jacobiWFunction_neg_one_of_pos {α β : ℝ} (hβ : 0 < β) (n : ℕ) :
    jacobiWFunction α β n (-1) = 0 := by
  simp [Real.zero_rpow (div_pos hβ two_pos).ne']

/-- Vanishing of `jacobiWFunction α β n` at `x = 1` for `0 < α`. -/
theorem jacobiWFunction_one_of_pos {α β : ℝ} (hα : 0 < α) (n : ℕ) :
    jacobiWFunction α β n 1 = 0 := by
  simp [Real.zero_rpow (div_pos hα two_pos).ne']

/-- Unweighted `L²(-1, 1)` orthonormality of `jacobiWFunction α β` for `-1 < α` and `-1 < β`. -/
theorem integral_jacobiWFunction_mul {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m n : ℕ) :
    (∫ x in (-1 : ℝ)..1, jacobiWFunction α β m x * jacobiWFunction α β n x) =
      if m = n then 1 else 0 := by
  have hcongr : (∫ x in (-1 : ℝ)..1, jacobiWFunction α β m x * jacobiWFunction α β n x) =
      ∫ x in (-1 : ℝ)..1,
        intervalWFunction (jacobiWeight α β) (fun y ↦ (orthonormalJacobiPoly α β m).eval y) x *
        intervalWFunction (jacobiWeight α β) (fun y ↦ (orthonormalJacobiPoly α β n).eval y) x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    rw [jacobiWFunction_eq_intervalWFunction α β m hx,
      jacobiWFunction_eq_intervalWFunction α β n hx]
  rw [hcongr]
  exact integral_intervalWFunction_orthonormal
    (fun x hx ↦ jacobiWeight_nonneg α β (by rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx))
    (fun i j ↦ integral_orthonormalJacobiPoly_mul_intervalIntegral hα hβ i j) m n

/-- `L²` completeness of `jacobiWFunction α β` on `(-1, 1)`: any `f ∈ L²(-1, 1)` orthogonal to
all `jacobiWFunction α β n` (`-1 < α`, `-1 < β`) vanishes almost everywhere on `(-1, 1)`. -/
theorem ae_eq_zero_of_forall_integral_jacobiWFunction_eq_zero {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (-1 : ℝ) 1)))
    (hzero : ∀ n : ℕ, ∫ x in (-1 : ℝ)..1, f x * jacobiWFunction α β n x = 0) :
    f =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] 0 := by
  let g : ℝ → ℝ := fun x ↦ f x * (Real.sqrt (jacobiWeight α β x))⁻¹
  have hw_meas : Measurable (jacobiWeight α β) := by
    have hfun : jacobiWeight α β = fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ β := by
      ext x; exact jacobiWeight_def α β x
    rw [hfun]
    exact ((continuous_const.sub continuous_id).measurable.pow_const α).mul
      ((continuous_const.add continuous_id).measurable.pow_const β)
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    hf.aestronglyMeasurable.mul hw_meas.sqrt.inv.aestronglyMeasurable
  have hg_mem : MemLp g 2 (jacobiMeasure α β) := by
    rw [memLp_two_jacobiMeasure_iff α β hg_meas]
    refine IntegrableOn.congr_fun hf.integrable_sq (fun x hx ↦ ?_) measurableSet_Ioo
    have hw_pos : 0 < jacobiWeight α β x := jacobiWeight_pos α β hx
    simp only [g, mul_pow, inv_pow, Real.sq_sqrt hw_pos.le]
    field_simp [hw_pos.ne']
  have hg_orth : ∀ n : ℕ,
      ∫ x in (-1 : ℝ)..1, g x * (jacobiPoly ℝ α β n).eval x * jacobiWeight α β x = 0 := by
    intro n
    have hnorm_pos : 0 < Real.sqrt (jacobiNormSq α β n) :=
      Real.sqrt_pos.mpr (jacobiNormSq_pos hα hβ n)
    have hae : ∀ᵐ x ∂(volume.restrict (uIoc (-1 : ℝ) 1)),
        g x * (jacobiPoly ℝ α β n).eval x * jacobiWeight α β x =
          Real.sqrt (jacobiNormSq α β n) * (f x * jacobiWFunction α β n x) := by
      filter_upwards [ae_uIoc_mem_uIoo (-1 : ℝ) 1] with x hx
      rw [uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have hw_pos : 0 < jacobiWeight α β x := jacobiWeight_pos α β hx
      have hsqrt_pos : 0 < Real.sqrt (jacobiWeight α β x) := Real.sqrt_pos.mpr hw_pos
      rw [jacobiWFunction_eq_intervalWFunction α β n (Ioo_subset_Icc_self hx),
        intervalWFunction_apply, orthonormalJacobiPoly_def, eval_mul, eval_C]
      simp only [g]
      field_simp [hsqrt_pos.ne', hnorm_pos.ne']
      rw [Real.sq_sqrt hw_pos.le]
      ring
    rw [intervalIntegral.integral_congr_ae_restrict hae,
      intervalIntegral.integral_const_mul, hzero n, mul_zero]
  have hg_zero := ae_eq_zero_on_Ioo_of_forall_intervalIntegral_jacobiPoly_mul_eq_zero
    hα hβ hg_mem hg_orth
  filter_upwards [hg_zero, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
  have hsqrt_ne : (Real.sqrt (jacobiWeight α β x))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (jacobiWeight_pos α β hxIoo)).ne'
  exact (mul_eq_zero.mp hx).resolve_right hsqrt_ne

/-- Shifted Jacobi W-function
`2 ^ ((α + β + 1) / 2) * (1 - r) ^ (α / 2) * r ^ (β / 2) * p̃_n^{(α, β)}(2 r - 1)` on `[0, 1]`. -/
def shiftedJacobiWFunction (α β : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  (2 : ℝ) ^ ((α + β + 1) / 2) * (1 - r) ^ (α / 2) * r ^ (β / 2) *
    (orthonormalJacobiPoly α β n).eval (2 * r - 1)

/-- Unapplied definitional expansion of `Polynomial.shiftedJacobiWFunction`. -/
theorem shiftedJacobiWFunction_def (α β : ℝ) (n : ℕ) :
    shiftedJacobiWFunction α β n = fun r ↦
      (2 : ℝ) ^ ((α + β + 1) / 2) * (1 - r) ^ (α / 2) * r ^ (β / 2) *
        (orthonormalJacobiPoly α β n).eval (2 * r - 1) := by
  rfl

/-- Pointwise evaluation of `Polynomial.shiftedJacobiWFunction`. -/
@[simp, grind =]
theorem shiftedJacobiWFunction_apply (α β : ℝ) (n : ℕ) (r : ℝ) :
    shiftedJacobiWFunction α β n r =
      (2 : ℝ) ^ ((α + β + 1) / 2) * (1 - r) ^ (α / 2) * r ^ (β / 2) *
        (orthonormalJacobiPoly α β n).eval (2 * r - 1) := by
  rfl

/-- Affine change-of-variables relation on `[0, 1]`:
`shiftedJacobiWFunction α β n r = √2 * jacobiWFunction α β n (2 * r - 1)`. -/
theorem shiftedJacobiWFunction_eq_mul_jacobiWFunction (α β : ℝ) (n : ℕ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    shiftedJacobiWFunction α β n r = Real.sqrt 2 * jacobiWFunction α β n (2 * r - 1) := by
  rw [shiftedJacobiWFunction_apply, jacobiWFunction_apply,
    show 1 - (2 * r - 1) = 2 * (1 - r) by ring, show 1 + (2 * r - 1) = 2 * r by ring,
    Real.mul_rpow zero_le_two (sub_nonneg.mpr hr.2), Real.mul_rpow zero_le_two hr.1,
    Real.sqrt_eq_rpow]
  have hexp : (2 : ℝ) ^ ((α + β + 1) / 2) =
      (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (α / 2) * (2 : ℝ) ^ (β / 2) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
  rw [hexp]; ring

/-- Continuity of `shiftedJacobiWFunction α β n` on `[0, 1]` whenever `0 ≤ α` and `0 ≤ β`. -/
theorem continuousOn_shiftedJacobiWFunction {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ) :
    ContinuousOn (shiftedJacobiWFunction α β n) (Icc (0 : ℝ) 1) := by
  rw [shiftedJacobiWFunction_def]
  exact ((((continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
    (fun _ ↦ Or.inr (div_nonneg hα zero_le_two)))).mul
    (continuous_id.rpow_const (fun _ ↦ Or.inr (div_nonneg hβ zero_le_two)))).mul
    ((orthonormalJacobiPoly α β n).continuous.comp
      ((continuous_const.mul continuous_id).sub continuous_const)))).continuousOn

/-- Vanishing of `shiftedJacobiWFunction α β n` at `r = 0` for `0 < β`. -/
theorem shiftedJacobiWFunction_zero_of_pos {α β : ℝ} (hβ : 0 < β) (n : ℕ) :
    shiftedJacobiWFunction α β n 0 = 0 := by
  simp [Real.zero_rpow (div_pos hβ two_pos).ne']

/-- Vanishing of `shiftedJacobiWFunction α β n` at `r = 1` for `0 < α`. -/
theorem shiftedJacobiWFunction_one_of_pos {α β : ℝ} (hα : 0 < α) (n : ℕ) :
    shiftedJacobiWFunction α β n 1 = 0 := by
  simp [Real.zero_rpow (div_pos hα two_pos).ne']

/-- Unweighted `L²(0, 1)` orthonormality of `shiftedJacobiWFunction α β` for `-1 < α` and
`-1 < β`. -/
theorem integral_shiftedJacobiWFunction_mul {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m n : ℕ) :
    (∫ r in (0 : ℝ)..1, shiftedJacobiWFunction α β m r * shiftedJacobiWFunction α β n r) =
      if m = n then 1 else 0 := by
  have hcongr :
      (∫ r in (0 : ℝ)..1, shiftedJacobiWFunction α β m r * shiftedJacobiWFunction α β n r) =
        2 * ∫ r in (0 : ℝ)..1,
          (fun x ↦ jacobiWFunction α β m x * jacobiWFunction α β n x) (2 * r - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le zero_le_one] at hr
    rw [shiftedJacobiWFunction_eq_mul_jacobiWFunction α β m hr,
      shiftedJacobiWFunction_eq_mul_jacobiWFunction α β n hr]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    dsimp only
    linarith [show Real.sqrt 2 * jacobiWFunction α β m (2 * r - 1) *
        (Real.sqrt 2 * jacobiWFunction α β n (2 * r - 1)) =
      (Real.sqrt 2 * Real.sqrt 2) *
        (jacobiWFunction α β m (2 * r - 1) * jacobiWFunction α β n (2 * r - 1)) by ring,
      congr_arg (· * (jacobiWFunction α β m (2 * r - 1) * jacobiWFunction α β n (2 * r - 1))) hsq]
  rw [hcongr,
    intervalIntegral.integral_comp_mul_sub
      (fun x ↦ jacobiWFunction α β m x * jacobiWFunction α β n x) two_ne_zero 1,
    smul_eq_mul, show (2 : ℝ) * 0 - 1 = -1 by norm_num, show (2 : ℝ) * 1 - 1 = 1 by norm_num,
    integral_jacobiWFunction_mul hα hβ m n]
  ring

/-- `L²` completeness of `shiftedJacobiWFunction α β` on `(0, 1)`: any `f ∈ L²(0, 1)` orthogonal
to all `shiftedJacobiWFunction α β n` (`-1 < α`, `-1 < β`) vanishes almost everywhere on
`(0, 1)`. -/
theorem ae_eq_zero_of_forall_integral_shiftedJacobiWFunction_eq_zero {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hzero : ∀ n : ℕ, ∫ r in (0 : ℝ)..1, f r * shiftedJacobiWFunction α β n r = 0) :
    f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
  let aff : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) • x
  let invAff : ℝ → ℝ := fun r ↦ (-1 : ℝ) + (2 : ℝ) • r
  have haff_qmp : QuasiMeasurePreserving aff volume volume :=
    Measure.quasiMeasurePreserving_add_smul volume (1 / 2 : ℝ) (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hinv_qmp : QuasiMeasurePreserving invAff volume volume :=
    Measure.quasiMeasurePreserving_add_smul volume (-1 : ℝ) two_ne_zero
  have haff_maps : MapsTo aff (Ioo (-1 : ℝ) 1) (Ioo (0 : ℝ) 1) := fun x hx ↦ by
    simp only [aff, smul_eq_mul, mem_Ioo] at hx ⊢; constructor <;> linarith
  have hinv_maps : MapsTo invAff (Ioo (0 : ℝ) 1) (Ioo (-1 : ℝ) 1) := fun r hr ↦ by
    simp only [invAff, smul_eq_mul, mem_Ioo] at hr ⊢; constructor <;> linarith
  have hF_meas : AEStronglyMeasurable (f ∘ aff) (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving (haff_qmp.restrict haff_maps)
  have hF_sq : IntegrableOn (fun x ↦ (f (aff x)) ^ 2) (Ioo (-1 : ℝ) 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hsq01 : IntervalIntegrable (fun r ↦ f r ^ 2) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hf.integrable_sq
    have hcomp := (hsq01.comp_add_right (1 / 2 : ℝ)).comp_mul_left (c := (1 / 2 : ℝ))
    convert hcomp using 2 with x
    · congr 2; simp only [aff, smul_eq_mul]; ring
    · norm_num
    · norm_num
  have hF_mem : MemLp (f ∘ aff) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    (memLp_two_iff_integrable_sq hF_meas).mpr hF_sq
  have hF_orth : ∀ n : ℕ, ∫ x in (-1 : ℝ)..1, (f ∘ aff) x * jacobiWFunction α β n x = 0 := by
    intro n
    have hsub := intervalIntegral.integral_comp_mul_sub
      (fun x ↦ (f ∘ aff) x * jacobiWFunction α β n x) two_ne_zero 1 (a := (0 : ℝ)) (b := 1)
    rw [smul_eq_mul, show (2 : ℝ) * 0 - 1 = -1 by norm_num,
      show (2 : ℝ) * 1 - 1 = 1 by norm_num] at hsub
    have hcongr : (∫ r in (0 : ℝ)..1, (f ∘ aff) (2 * r - 1) * jacobiWFunction α β n (2 * r - 1)) =
        (Real.sqrt 2)⁻¹ * ∫ r in (0 : ℝ)..1, f r * shiftedJacobiWFunction α β n r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le zero_le_one] at hr
      have haff_inv : aff (2 * r - 1) = r := by simp only [aff, smul_eq_mul]; ring
      rw [Function.comp_apply, haff_inv, shiftedJacobiWFunction_eq_mul_jacobiWFunction α β n hr]
      field_simp [(Real.sqrt_pos.mpr two_pos).ne']
    rw [hzero n, mul_zero] at hcongr
    linarith
  have hF_zero := ae_eq_zero_of_forall_integral_jacobiWFunction_eq_zero hα hβ hF_mem hF_orth
  filter_upwards [(hinv_qmp.restrict hinv_maps).tendsto_ae.eventually hF_zero] with r hr
  have hcomp_id : aff (invAff r) = r := by simp only [aff, invAff, smul_eq_mul]; ring
  simpa [Function.comp_apply, hcomp_id] using hr

/-- Explicit interior derivative of `jacobiWFunction α β n` at every `x ∈ Set.Ioo (-1) 1`. -/
theorem hasDerivAt_jacobiWFunction_Ioo (α β : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (jacobiWFunction α β n)
      ((-(α / 2) * (1 - x) ^ (α / 2 - 1) * (1 + x) ^ (β / 2) +
          (1 - x) ^ (α / 2) * ((β / 2) * (1 + x) ^ (β / 2 - 1))) *
            (orthonormalJacobiPoly α β n).eval x +
        (1 - x) ^ (α / 2) * (1 + x) ^ (β / 2) *
          (orthonormalJacobiPoly α β n).derivative.eval x) x := by
  have h1 : 0 < 1 - x := sub_pos.mpr hx.2
  have h2 : 0 < 1 + x := by linarith [hx.1]
  have hd1 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (α / 2))
      (-(α / 2) * (1 - x) ^ (α / 2 - 1)) x := by
    have h := HasDerivAt.rpow_const (p := α / 2)
      ((hasDerivAt_id x).const_sub (1 : ℝ)) (Or.inl h1.ne')
    simpa [id, neg_mul] using h
  have hd2 : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ (β / 2))
      ((β / 2) * (1 + x) ^ (β / 2 - 1)) x := by
    have h := HasDerivAt.rpow_const (p := β / 2)
      ((hasDerivAt_id x).const_add (1 : ℝ)) (Or.inl h2.ne')
    simpa [id, one_mul] using h
  exact (hd1.mul hd2).mul ((orthonormalJacobiPoly α β n).hasDerivAt x)

/-- Exact scaling relation between differentiation inner products of `shiftedJacobiWFunction` on
`[0, 1]` and `jacobiWFunction` on `[-1, 1]` for arbitrary parameters `α, β : ℝ`. -/
theorem integral_deriv_shiftedJacobiWFunction_mul (α β : ℝ) (m n : ℕ) :
    (∫ r in (0 : ℝ)..1, deriv (shiftedJacobiWFunction α β m) r *
        shiftedJacobiWFunction α β n r) =
      2 * ∫ x in (-1 : ℝ)..1, deriv (jacobiWFunction α β m) x * jacobiWFunction α β n x := by
  have hae : ∀ᵐ r ∂(volume.restrict (uIoc (0 : ℝ) 1)),
      deriv (shiftedJacobiWFunction α β m) r * shiftedJacobiWFunction α β n r =
        4 * ((fun x ↦ deriv (jacobiWFunction α β m) x * jacobiWFunction α β n x) (2 * r - 1)) := by
    filter_upwards [ae_uIoc_mem_uIoo (0 : ℝ) 1] with r hr
    rw [uIoo_of_le zero_le_one] at hr
    have hx : 2 * r - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hev : shiftedJacobiWFunction α β m =ᶠ[nhds r]
        fun s ↦ Real.sqrt 2 * jacobiWFunction α β m (2 * s - 1) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
      exact shiftedJacobiWFunction_eq_mul_jacobiWFunction α β m (Ioo_subset_Icc_self hs)
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 r := by
      simpa using ((hasDerivAt_id r).const_mul (2 : ℝ)).sub_const 1
    have hd_jac := (hasDerivAt_jacobiWFunction_Ioo α β m hx).differentiableAt.hasDerivAt
    have hd_comp : HasDerivAt (fun s ↦ Real.sqrt 2 * jacobiWFunction α β m (2 * s - 1))
        (Real.sqrt 2 * (deriv (jacobiWFunction α β m) (2 * r - 1) * 2)) r := by
      simpa [Function.comp_def] using (hd_jac.comp r hlin).const_mul (Real.sqrt 2)
    rw [(hev.hasDerivAt_iff.mpr hd_comp).deriv,
      shiftedJacobiWFunction_eq_mul_jacobiWFunction α β n (Ioo_subset_Icc_self hr)]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    linarith [show Real.sqrt 2 * (deriv (jacobiWFunction α β m) (2 * r - 1) * 2) *
        (Real.sqrt 2 * jacobiWFunction α β n (2 * r - 1)) =
      2 * (Real.sqrt 2 * Real.sqrt 2) *
        (deriv (jacobiWFunction α β m) (2 * r - 1) * jacobiWFunction α β n (2 * r - 1)) by ring,
      congr_arg (fun t ↦ 2 * t * (deriv (jacobiWFunction α β m) (2 * r - 1) *
        jacobiWFunction α β n (2 * r - 1))) hsq]
  rw [intervalIntegral.integral_congr_ae_restrict hae,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_sub
      (fun x ↦ deriv (jacobiWFunction α β m) x * jacobiWFunction α β n x) two_ne_zero 1,
    smul_eq_mul, show (2 : ℝ) * 0 - 1 = -1 by norm_num, show (2 : ℝ) * 1 - 1 = 1 by norm_num]
  ring

end JacobiWFunction

/-! ### 3. Regularity, even-parameter analyticity, and `β = 0` boundary defect -/

section RegularityAndBoundary

/-- When `α = 2 * k` and `β = 2 * l` are even natural numbers, `jacobiWFunction (2 * k) (2 * l) n`
coincides globally on `ℝ` with evaluation of a polynomial. -/
theorem exists_poly_jacobiWFunction_even (k l n : ℕ) :
    ∃ P : ℝ[X], ∀ x : ℝ, jacobiWFunction (2 * (k : ℝ)) (2 * (l : ℝ)) n x = P.eval x := by
  refine ⟨(1 - X) ^ k * (1 + X) ^ l * orthonormalJacobiPoly (2 * (k : ℝ)) (2 * (l : ℝ)) n,
    fun x ↦ ?_⟩
  simp [jacobiWFunction_apply, show (2 * (k : ℝ)) / 2 = (k : ℝ) by ring,
    show (2 * (l : ℝ)) / 2 = (l : ℝ) by ring, Real.rpow_natCast]

/-- When `α = 2 * k` and `β = 2 * l` are even natural numbers,
`shiftedJacobiWFunction (2 * k) (2 * l) n` coincides globally on `ℝ` with evaluation of a
polynomial (and in particular on `Set.Icc 0 1`). -/
theorem exists_poly_shiftedJacobiWFunction_even (k l n : ℕ) :
    ∃ P : ℝ[X], ∀ r : ℝ,
      shiftedJacobiWFunction (2 * (k : ℝ)) (2 * (l : ℝ)) n r = P.eval r := by
  refine ⟨C ((2 : ℝ) ^ ((2 * (k : ℝ) + 2 * (l : ℝ) + 1) / 2)) * (1 - X) ^ k * X ^ l *
      (orthonormalJacobiPoly (2 * (k : ℝ)) (2 * (l : ℝ)) n).comp (C 2 * X - 1), fun r ↦ ?_⟩
  simp [shiftedJacobiWFunction_apply, show (2 * (k : ℝ)) / 2 = (k : ℝ) by ring,
    show (2 * (l : ℝ)) / 2 = (l : ℝ) by ring, Real.rpow_natCast, eval_comp]

/-- Global `C^∞` smoothness of `shiftedJacobiWFunction (2 * k) (2 * l) n` for even integer
exponents. -/
theorem contDiff_shiftedJacobiWFunction_even (k l n : ℕ) :
    ContDiff ℝ ∞ (shiftedJacobiWFunction (2 * (k : ℝ)) (2 * (l : ℝ)) n) := by
  obtain ⟨P, hP⟩ := exists_poly_shiftedJacobiWFunction_even k l n
  have hfun : shiftedJacobiWFunction (2 * (k : ℝ)) (2 * (l : ℝ)) n = fun r ↦ P.aeval r := by
    ext r; simpa using hP r
  rw [hfun]
  exact P.contDiff_aeval ∞

/-- Real-analyticity of `shiftedJacobiWFunction (2 * k) (2 * l) n` at every point `r : ℝ` for even
integer exponents. -/
theorem analyticAt_shiftedJacobiWFunction_even (k l n : ℕ) (r : ℝ) :
    AnalyticAt ℝ (shiftedJacobiWFunction (2 * (k : ℝ)) (2 * (l : ℝ)) n) r := by
  obtain ⟨P, hP⟩ := exists_poly_shiftedJacobiWFunction_even k l n
  have hfun : shiftedJacobiWFunction (2 * (k : ℝ)) (2 * (l : ℝ)) n = fun s ↦ P.eval s := by
    ext s; exact hP s
  rw [hfun]
  exact AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) P r (mem_univ r)

/-- Endpoint singularity for odd parameters: `shiftedJacobiWFunction 1 1 0` is not differentiable
within `[0, 1]` at `r = 0`. -/
theorem not_differentiableWithinAt_shiftedJacobiWFunction_zero :
    ¬ DifferentiableWithinAt ℝ (shiftedJacobiWFunction 1 1 0) (Icc (0 : ℝ) 1) 0 := by
  intro hd
  set L := derivWithin (shiftedJacobiWFunction 1 1 0) (Icc (0 : ℝ) 1) 0
  have hderiv := hasDerivWithinAt_iff_tendsto.mp hd.hasDerivWithinAt
  let u : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hu_mem : ∀ k : ℕ, u k ∈ Icc (0 : ℝ) 1 := fun k ↦
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhdsWithin 0 (Icc (0 : ℝ) 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall hu_mem⟩
    have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)
    refine hcomp.congr fun k ↦ ?_
    simp only [Function.comp_apply, u]; push_cast; ring
  have hlim := hderiv.comp hu_tendsto
  let c : ℝ := (2 : ℝ) ^ ((3 : ℝ) / 2) * (Real.sqrt (jacobiNormSq 1 1 0))⁻¹
  have hc_pos : 0 < c := mul_pos (Real.rpow_pos_of_pos two_pos _)
    (inv_pos.mpr (Real.sqrt_pos.mpr (jacobiNormSq_pos (by norm_num) (by norm_num) 0)))
  have hf0 : shiftedJacobiWFunction 1 1 0 0 = 0 :=
    shiftedJacobiWFunction_zero_of_pos zero_lt_one 0
  have hbound : ∀ k : ℕ,
      c * Real.sqrt (1 / 2) * Real.sqrt ((k : ℝ) + 2) - |L| ≤
        ‖u k - 0‖⁻¹ *
          ‖shiftedJacobiWFunction 1 1 0 (u k) - shiftedJacobiWFunction 1 1 0 0 -
            (u k - 0) • L‖ := by
    intro k
    have huk_pos : 0 < u k := by positivity
    have h1uk : (1 / 2 : ℝ) ≤ 1 - u k := by
      simp only [u]
      rw [le_sub_comm, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        div_le_div_iff₀ (by positivity) two_pos]
      linarith
    have hfuk : shiftedJacobiWFunction 1 1 0 (u k) =
        c * Real.sqrt (1 - u k) * Real.sqrt (u k) := by
      rw [shiftedJacobiWFunction_apply, orthonormalJacobiPoly_zero, eval_C]
      norm_num [c, Real.sqrt_eq_rpow]; ring
    have hquot : shiftedJacobiWFunction 1 1 0 (u k) / u k =
        c * Real.sqrt (1 - u k) * Real.sqrt ((k : ℝ) + 2) := by
      rw [hfuk]
      have hs : 0 < Real.sqrt ((k : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
      have hsqrt_div : Real.sqrt (u k) / u k = Real.sqrt ((k : ℝ) + 2) := by
        simp only [u, one_div, Real.sqrt_inv]
        field_simp [hs.ne']
        rw [Real.sq_sqrt (by positivity)]
      rw [mul_div_assoc, hsqrt_div]
    have hge : c * Real.sqrt (1 / 2) * Real.sqrt ((k : ℝ) + 2) ≤
        shiftedJacobiWFunction 1 1 0 (u k) / u k := by
      rw [hquot]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1uk) hc_pos.le) (Real.sqrt_nonneg _)
    rw [hf0, sub_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos huk_pos, ← abs_of_pos (inv_pos.mpr huk_pos), ← abs_mul,
      show (u k)⁻¹ * (shiftedJacobiWFunction 1 1 0 (u k) - u k * L) =
        shiftedJacobiWFunction 1 1 0 (u k) / u k - L by field_simp [huk_pos.ne']]
    linarith [abs_sub_abs_le_abs_sub (shiftedJacobiWFunction 1 1 0 (u k) / u k) L,
      le_abs_self (shiftedJacobiWFunction 1 1 0 (u k) / u k)]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 1 zero_lt_one)
  have hc2 : 0 < c * Real.sqrt (1 / 2) := mul_pos hc_pos (Real.sqrt_pos.mpr (by norm_num))
  obtain ⟨K, hK⟩ := exists_nat_gt (((|L| + 1) / (c * Real.sqrt (1 / 2))) ^ 2)
  let M := max N K
  have hlt1 : ‖u M - 0‖⁻¹ *
      ‖shiftedJacobiWFunction 1 1 0 (u M) - shiftedJacobiWFunction 1 1 0 0 - (u M - 0) • L‖ <
      1 := hN M (le_max_left N K)
  have hM_gt : ((|L| + 1) / (c * Real.sqrt (1 / 2))) ^ 2 < (M : ℝ) + 2 := by
    linarith [show (K : ℝ) ≤ (M : ℝ) from Nat.cast_le.mpr (le_max_right N K)]
  have hsqrt_gt : (|L| + 1) / (c * Real.sqrt (1 / 2)) < Real.sqrt ((M : ℝ) + 2) := by
    have hsq_nonneg : 0 ≤ (|L| + 1) / (c * Real.sqrt (1 / 2)) := by positivity
    rw [← Real.sqrt_sq hsq_nonneg]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hM_gt
  have hprod_gt : |L| + 1 < c * Real.sqrt (1 / 2) * Real.sqrt ((M : ℝ) + 2) := by
    rwa [div_lt_iff₀ hc2, mul_comm] at hsqrt_gt
  linarith [hbound M]

/-- Interval integrability on `(-1)..1` of the product `deriv (jacobiWFunction α β m) *
jacobiWFunction α β n` whenever `0 ≤ α` and `0 ≤ β`. -/
theorem intervalIntegrable_deriv_jacobiWFunction_mul {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (m n : ℕ) :
    IntervalIntegrable
      (fun x ↦ deriv (jacobiWFunction α β m) x * jacobiWFunction α β n x) volume (-1) 1 := by
  let pm : ℝ[X] := orthonormalJacobiPoly α β m
  let pn : ℝ[X] := orthonormalJacobiPoly α β n
  have hae : ∀ᵐ x ∂(volume.restrict (uIoc (-1 : ℝ) 1)),
      (-(α / 2) * ((1 - x) ^ (α - 1) * (1 + x) ^ β * (pm.eval x * pn.eval x))) +
      ((β / 2) * ((1 - x) ^ α * (1 + x) ^ (β - 1) * (pm.eval x * pn.eval x))) +
      ((1 - x) ^ α * (1 + x) ^ β * (pm.derivative.eval x * pn.eval x)) =
        deriv (jacobiWFunction α β m) x * jacobiWFunction α β n x := by
    filter_upwards [ae_uIoc_mem_uIoo (-1 : ℝ) 1] with x hx
    rw [uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have h1 : 0 < 1 - x := sub_pos.mpr hx.2
    have h2 : 0 < 1 + x := by linarith [hx.1]
    rw [(hasDerivAt_jacobiWFunction_Ioo α β m hx).deriv, jacobiWFunction_apply]
    have hp1a : (1 - x) ^ (α / 2 - 1) * (1 - x) ^ (α / 2) = (1 - x) ^ (α - 1) := by
      rw [← Real.rpow_add h1]; congr 1; ring
    have hp1b : (1 + x) ^ (β / 2) * (1 + x) ^ (β / 2) = (1 + x) ^ β :=
      rpow_half_mul_self h2.le β
    have hp2a : (1 - x) ^ (α / 2) * (1 - x) ^ (α / 2) = (1 - x) ^ α :=
      rpow_half_mul_self h1.le α
    have hp2b : (1 + x) ^ (β / 2 - 1) * (1 + x) ^ (β / 2) = (1 + x) ^ (β - 1) := by
      rw [← Real.rpow_add h2]; congr 1; ring
    dsimp only [pm, pn]
    rw [← hp1a, ← hp1b, ← hp2a, ← hp2b]
    ring
  have hint1 : IntervalIntegrable
      (fun x ↦ -(α / 2) * ((1 - x) ^ (α - 1) * (1 + x) ^ β * (pm.eval x * pn.eval x)))
      volume (-1) 1 := by
    rcases hα.eq_or_lt with rfl | hα_pos
    · simp
    · exact (intervalIntegrable_jacobiWeight_mul (by linarith) (by linarith)
        (by fun_prop)).const_mul _
  have hint2 : IntervalIntegrable
      (fun x ↦ (β / 2) * ((1 - x) ^ α * (1 + x) ^ (β - 1) * (pm.eval x * pn.eval x)))
      volume (-1) 1 := by
    rcases hβ.eq_or_lt with rfl | hβ_pos
    · simp
    · exact (intervalIntegrable_jacobiWeight_mul (by linarith) (by linarith)
        (by fun_prop)).const_mul _
  have hint3 : IntervalIntegrable
      (fun x ↦ (1 - x) ^ α * (1 + x) ^ β * (pm.derivative.eval x * pn.eval x))
      volume (-1) 1 :=
    intervalIntegrable_jacobiWeight_mul (by linarith) (by linarith) (by fun_prop)
  have hsum := (hint1.add hint2).add hint3
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hsum ⊢
  rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hae
  exact hsum.congr hae

/-- Symmetric differentiation boundary law for `jacobiWFunction α β` on `[-1, 1]` whenever
`0 ≤ α` and `0 ≤ β`. -/
theorem integral_deriv_jacobiWFunction_add {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (m n : ℕ) :
    (∫ x in (-1 : ℝ)..1, deriv (jacobiWFunction α β m) x * jacobiWFunction α β n x) +
      (∫ x in (-1 : ℝ)..1, deriv (jacobiWFunction α β n) x * jacobiWFunction α β m x) =
      jacobiWFunction α β m 1 * jacobiWFunction α β n 1 -
        jacobiWFunction α β m (-1) * jacobiWFunction α β n (-1) :=
  integral_deriv_mul_add_integral_deriv_mul_uIoo
    (by simpa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using
      continuousOn_jacobiWFunction hα hβ m)
    (by simpa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using
      continuousOn_jacobiWFunction hα hβ n)
    (fun x hx ↦ (hasDerivAt_jacobiWFunction_Ioo α β m
      (by rwa [uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx)).differentiableAt)
    (fun x hx ↦ (hasDerivAt_jacobiWFunction_Ioo α β n
      (by rwa [uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx)).differentiableAt)
    (intervalIntegrable_deriv_jacobiWFunction_mul hα hβ m n)
    (intervalIntegrable_deriv_jacobiWFunction_mul hα hβ n m)

/-- Symmetric differentiation boundary law for `shiftedJacobiWFunction α β` on `[0, 1]` whenever
`0 ≤ α` and `0 ≤ β`. -/
theorem integral_deriv_shiftedJacobiWFunction_add {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (m n : ℕ) :
    (∫ r in (0 : ℝ)..1, deriv (shiftedJacobiWFunction α β m) r *
        shiftedJacobiWFunction α β n r) +
      (∫ r in (0 : ℝ)..1, deriv (shiftedJacobiWFunction α β n) r *
        shiftedJacobiWFunction α β m r) =
      shiftedJacobiWFunction α β m 1 * shiftedJacobiWFunction α β n 1 -
        shiftedJacobiWFunction α β m 0 * shiftedJacobiWFunction α β n 0 := by
  rw [integral_deriv_shiftedJacobiWFunction_mul, integral_deriv_shiftedJacobiWFunction_mul,
    ← mul_add, integral_deriv_jacobiWFunction_add hα hβ m n,
    shiftedJacobiWFunction_eq_mul_jacobiWFunction α β m ⟨zero_le_one, le_rfl⟩,
    shiftedJacobiWFunction_eq_mul_jacobiWFunction α β n ⟨zero_le_one, le_rfl⟩,
    shiftedJacobiWFunction_eq_mul_jacobiWFunction α β m ⟨le_rfl, zero_le_one⟩,
    shiftedJacobiWFunction_eq_mul_jacobiWFunction α β n ⟨le_rfl, zero_le_one⟩,
    show (2 : ℝ) * 1 - 1 = 1 by norm_num, show (2 : ℝ) * 0 - 1 = -1 by norm_num]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  linarith [show Real.sqrt 2 * jacobiWFunction α β m 1 * (Real.sqrt 2 * jacobiWFunction α β n 1) -
      Real.sqrt 2 * jacobiWFunction α β m (-1) * (Real.sqrt 2 * jacobiWFunction α β n (-1)) =
    (Real.sqrt 2 * Real.sqrt 2) *
      (jacobiWFunction α β m 1 * jacobiWFunction α β n 1 -
        jacobiWFunction α β m (-1) * jacobiWFunction α β n (-1)) by ring,
    congr_arg (· * (jacobiWFunction α β m 1 * jacobiWFunction α β n 1 -
      jacobiWFunction α β m (-1) * jacobiWFunction α β n (-1))) hsq]

/-- Closed-form squared Jacobi norm at `β = 0` for all `-1 < α` and `n : ℕ`. -/
theorem jacobiNormSq_zero_right {α : ℝ} (hα : -1 < α) (n : ℕ) :
    jacobiNormSq α 0 n = (2 : ℝ) ^ (α + 1) / (α + 2 * (n : ℝ) + 1) := by
  rw [jacobiNormSq_eq hα neg_one_lt_zero n (Or.inr (by linarith))]
  have hgam1 : 0 < Real.Gamma ((n : ℝ) + α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hgam_nat : Real.Gamma ((n : ℝ) + 0 + 1) = (n.factorial : ℝ) := by
    rw [add_zero]; exact Real.Gamma_nat_eq_factorial n
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hgam_nat, show (n : ℝ) + α + 0 + 1 = (n : ℝ) + α + 1 by ring]
  field_simp [hgam1.ne', hfac]; ring_nf

/-- Exact left-endpoint value `shiftedJacobiWFunction α 0 n 0 = (-1)^n * √(α + 2n + 1)` when
`-1 < α` and `β = 0`. -/
theorem shiftedJacobiWFunction_zero_right_eval_zero {α : ℝ} (hα : -1 < α) (n : ℕ) :
    shiftedJacobiWFunction α 0 n 0 = (-1 : ℝ) ^ n * Real.sqrt (α + 2 * (n : ℝ) + 1) := by
  rw [shiftedJacobiWFunction_apply, orthonormalJacobiPoly_def, eval_mul, eval_C]
  have hev : (jacobiPoly ℝ α 0 n).eval (2 * (0 : ℝ) - 1) = (-1 : ℝ) ^ n := by
    norm_num [eval_neg_one_jacobiPoly, Ring.choose_natCast]
  rw [hev, jacobiNormSq_zero_right hα n]
  have h2pos : 0 < (2 : ℝ) ^ ((α + 1) / 2) := Real.rpow_pos_of_pos two_pos _
  have hsqrt : Real.sqrt ((2 : ℝ) ^ (α + 1) / (α + 2 * (n : ℝ) + 1)) =
      (2 : ℝ) ^ ((α + 1) / 2) / Real.sqrt (α + 2 * (n : ℝ) + 1) := by
    rw [Real.sqrt_div (Real.rpow_nonneg zero_le_two _), sqrt_rpow_eq_rpow_half zero_le_two]
  norm_num; rw [hsqrt, inv_div]; field_simp [h2pos.ne']

/-- Exact right-endpoint value `shiftedJacobiWFunction 0 0 n 1 = √(2n + 1)` at
`(α, β) = (0, 0)`. -/
theorem shiftedJacobiWFunction_zero_zero_eval_one (n : ℕ) :
    shiftedJacobiWFunction 0 0 n 1 = Real.sqrt (2 * (n : ℝ) + 1) := by
  rw [shiftedJacobiWFunction_apply, orthonormalJacobiPoly_def, eval_mul, eval_C]
  have hev : (jacobiPoly ℝ 0 0 n).eval (2 * (1 : ℝ) - 1) = 1 := by
    norm_num [eval_one_jacobiPoly, Ring.choose_natCast]
  rw [hev, jacobiNormSq_zero_zero n, Real.sqrt_div zero_le_two, inv_div]
  norm_num [Real.sqrt_eq_rpow]
  field_simp [(Real.rpow_pos_of_pos two_pos (1 / 2 : ℝ)).ne']

/-- Symmetric differentiation boundary defect at `β = 0` for all `0 < α`:
the `r = 1` contribution vanishes while the `r = 0` boundary produces the rank-`1` defect
`-((-1)^(n + m) * √((α + 2n + 1)(α + 2m + 1)))`. -/
theorem integral_deriv_shiftedJacobiWFunction_zero_right_add {α : ℝ} (hα : 0 < α) (n m : ℕ) :
    (∫ r in (0 : ℝ)..1, deriv (shiftedJacobiWFunction α 0 n) r *
        shiftedJacobiWFunction α 0 m r) +
      (∫ r in (0 : ℝ)..1, deriv (shiftedJacobiWFunction α 0 m) r *
        shiftedJacobiWFunction α 0 n r) =
      -((-1 : ℝ) ^ (n + m) *
        Real.sqrt ((α + 2 * (n : ℝ) + 1) * (α + 2 * (m : ℝ) + 1))) := by
  rw [integral_deriv_shiftedJacobiWFunction_add hα.le le_rfl n m,
    shiftedJacobiWFunction_one_of_pos hα n, shiftedJacobiWFunction_one_of_pos hα m,
    shiftedJacobiWFunction_zero_right_eval_zero (by linarith) n,
    shiftedJacobiWFunction_zero_right_eval_zero (by linarith) m,
    mul_zero, zero_sub, Real.sqrt_mul (by linarith), pow_add]
  ring

/-- Symmetric differentiation boundary formula for shifted Legendre W-functions `(α, β) = (0, 0)`
on `[0, 1]`, receiving contributions from both endpoints `r = 0` and `r = 1`. -/
theorem integral_deriv_shiftedJacobiWFunction_zero_zero_add (n m : ℕ) :
    (∫ r in (0 : ℝ)..1, deriv (shiftedJacobiWFunction 0 0 n) r *
        shiftedJacobiWFunction 0 0 m r) +
      (∫ r in (0 : ℝ)..1, deriv (shiftedJacobiWFunction 0 0 m) r *
        shiftedJacobiWFunction 0 0 n r) =
      (1 - (-1 : ℝ) ^ (n + m)) *
        Real.sqrt ((2 * (n : ℝ) + 1) * (2 * (m : ℝ) + 1)) := by
  rw [integral_deriv_shiftedJacobiWFunction_add le_rfl le_rfl n m,
    shiftedJacobiWFunction_zero_zero_eval_one n, shiftedJacobiWFunction_zero_zero_eval_one m,
    shiftedJacobiWFunction_zero_right_eval_zero neg_one_lt_zero n,
    shiftedJacobiWFunction_zero_right_eval_zero neg_one_lt_zero m]
  norm_num; rw [Real.sqrt_mul (by positivity), pow_add]; ring

/-- Concrete boundary-defect witness at `(α, β) = (1, 0)`: the `(0, 0)` diagonal entry of the
differentiation matrix on `[0, 1]` equals `-1 ≠ 0`, refuting skew-symmetry when `β = 0`. -/
theorem integral_deriv_shiftedJacobiWFunction_one_zero_witness :
    (∫ r in (0 : ℝ)..1, deriv (shiftedJacobiWFunction 1 0 0) r *
        shiftedJacobiWFunction 1 0 0 r) = -1 := by
  have h := integral_deriv_shiftedJacobiWFunction_zero_right_add zero_lt_one 0 0
  rw [Nat.cast_zero, show (1 + 2 * (0 : ℝ) + 1) * (1 + 2 * (0 : ℝ) + 1) = 2 ^ 2 by norm_num,
    Real.sqrt_sq zero_le_two, pow_zero, one_mul] at h
  linarith

end RegularityAndBoundary

end Polynomial
