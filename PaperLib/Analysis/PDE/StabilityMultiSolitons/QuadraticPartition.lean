module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quadratic IMS Partitions of Unity and Localization Formulas

Around a well-separated multi-soliton configuration, a naive linear partition of unity introduces
first-order derivative cross-terms that destroy self-adjointness and positivity of the Laplacian.
Quadratic partitions of unity `∑ i, φ i x ^ 2 = 1` (due to Ismagilov, Morgan, Israel, Simon, and
Sigal) force `∑ i, φ i x * D(φ i)(x)(v) = 0`, canceling all first-order derivative cross-terms and
leaving an exact algebraic identity whose sole localization error is purely zero-order and quadratic
in the cutoff derivatives.

This module develops pointwise quadratic IMS partitions of unity, exact pointwise one-dimensional,
directional, and multi-directional Fréchet derivative IMS identities for Hilbert-space-valued
fields, the Bochner-integrated Schrödinger energy IMS localization formula, and the smooth
two-soliton sigmoidal partition on `ℝ` with uniform `1 / (4 * L ^ 2)` gradient localization error:

1. Pointwise quadratic partitions of unity `InnerProductSpace.IsQuadraticPartition`, uniform unit
   bounds `|φ i x| ≤ 1`, norm-preserving scalar-action decomposition
   `∑ i, ‖φ i x • v‖ ^ 2 = ‖v‖ ^ 2`, and the single-element constant partition
   `InnerProductSpace.isQuadraticPartition_const_one_unique`.
2. Differentiated partition orthogonality identities (`IsQuadraticPartition.sum_mul_fderiv_eq_zero`,
   `IsQuadraticPartition.sum_mul_deriv_eq_zero`), exact pointwise Fréchet and one-dimensional IMS
   identities (`IsQuadraticPartition.sum_norm_fderiv_smul_sq`,
   `IsQuadraticPartition.sum_sum_norm_fderiv_smul_sq`,
   `IsQuadraticPartition.sum_norm_deriv_smul_sq`), and the integrated Bochner Schrödinger energy
   IMS identity (`IsQuadraticPartition.integral_schrodinger_ims`).
3. The explicit smooth two-soliton sigmoidal partition `InnerProductSpace.sigmoidalPartition` on
   `Fin 2 → ℝ → ℝ`, its `C^∞` regularity, exact squared-derivative formula, sharp uniform bound
   `≤ 1 / (4 * L ^ 2)` attained at `x = 0`, and basic existence and counterexample results on
   `Fin 2 → ℝ → ℝ`.

## Main declarations

* `InnerProductSpace.IsQuadraticPartition`: pointwise quadratic partition of unity
  `∀ x, ∑ i, φ i x ^ 2 = 1`.
* `InnerProductSpace.IsQuadraticPartition.abs_le_one`,
  `InnerProductSpace.IsQuadraticPartition.sum_norm_smul_sq`,
  `InnerProductSpace.isQuadraticPartition_const_one_unique`: unit pointwise bound, norm-squared
  decomposition of localized vectors, and unique-index constant partition.
* `InnerProductSpace.IsQuadraticPartition.sum_mul_fderiv_eq_zero`,
  `InnerProductSpace.IsQuadraticPartition.sum_mul_deriv_eq_zero`: vanishing of differentiated
  quadratic partition cross-terms `∑ i, φ i x * D(φ i)(x)(v) = 0` and `∑ i, φ i x * (φ i)'(x) = 0`.
* `InnerProductSpace.IsQuadraticPartition.differentiableAt_smul`,
  `InnerProductSpace.IsQuadraticPartition.sum_norm_fderiv_smul_sq`,
  `InnerProductSpace.IsQuadraticPartition.sum_sum_norm_fderiv_smul_sq`,
  `InnerProductSpace.IsQuadraticPartition.sum_norm_deriv_smul_sq`: exact pointwise directional,
  multi-directional, and one-dimensional IMS kinetic localization formulas.
* `InnerProductSpace.IsQuadraticPartition.integral_schrodinger_ims`: Bochner-integrated Schrödinger
  energy IMS localization formula over a measure space `(E, μ)`.
* `InnerProductSpace.sigmoidalPartition`: smooth two-soliton sigmoidal quadratic partition of unity
  `![x ↦ 1 / √(1 + exp (2 * x / L)), x ↦ exp (x / L) / √(1 + exp (2 * x / L))]`.
* `InnerProductSpace.isQuadraticPartition_sigmoidalPartition`,
  `InnerProductSpace.contDiff_sigmoidalPartition`,
  `InnerProductSpace.sum_deriv_sigmoidalPartition_sq_eq`,
  `InnerProductSpace.sum_deriv_sigmoidalPartition_sq_le`,
  `InnerProductSpace.sum_deriv_sigmoidalPartition_sq_zero`: quadratic partition property, `C^∞`
  smoothness, exact squared-derivative identity, uniform `1 / (4 * L ^ 2)` upper bound, and
  sharpness at `x = 0`.
* `InnerProductSpace.not_isQuadraticPartition_const_one`,
  `InnerProductSpace.exists_isQuadraticPartition_fin_two`,
  `InnerProductSpace.exists_not_isQuadraticPartition_fin_two`: basic existence and counterexample
  results for quadratic partitions on `Fin 2 → ℝ → ℝ`.
-/

public section

namespace InnerProductSpace

open scoped InnerProductSpace ContDiff
open MeasureTheory

/-! ### Pointwise quadratic partitions of unity -/

section Defs

variable {ι X : Type*} [Fintype ι]

/-- A finite family of real-valued functions `φ : ι → X → ℝ` is a *quadratic IMS partition of
unity* on `X` if `∑ i, φ i x ^ 2 = 1` at every point `x : X`. -/
def IsQuadraticPartition (φ : ι → X → ℝ) : Prop :=
  ∀ x : X, ∑ i, φ i x ^ 2 = 1

/-- Definitional unfolding of `InnerProductSpace.IsQuadraticPartition`. -/
theorem isQuadraticPartition_def (φ : ι → X → ℝ) :
    IsQuadraticPartition φ = (∀ x : X, ∑ i, φ i x ^ 2 = 1) := by
  rfl

/-- Pointwise sum-of-squares characterization of `InnerProductSpace.IsQuadraticPartition`. -/
theorem isQuadraticPartition_iff {φ : ι → X → ℝ} :
    IsQuadraticPartition φ ↔ ∀ x : X, ∑ i, φ i x ^ 2 = 1 :=
  Iff.rfl

/-- Pointwise quadratic normalization `∑ i, φ i x ^ 2 = 1` of a quadratic IMS partition of unity. -/
theorem IsQuadraticPartition.sum_sq_eq_one {φ : ι → X → ℝ}
    (hφ : IsQuadraticPartition φ) (x : X) :
    ∑ i, φ i x ^ 2 = 1 :=
  hφ x

/-- Every member of a quadratic IMS partition of unity takes values in `[-1, 1]`. -/
theorem IsQuadraticPartition.abs_le_one {φ : ι → X → ℝ}
    (hφ : IsQuadraticPartition φ) (i : ι) (x : X) :
    |φ i x| ≤ 1 := by
  have hle : φ i x ^ 2 ≤ ∑ j, φ j x ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (φ j x)) (Finset.mem_univ i)
  rw [hφ.sum_sq_eq_one x] at hle
  simpa [sq_le_one_iff_abs_le_one] using hle

/-- Scaling a vector `v` in a real seminormed space by the members of a quadratic IMS partition
of unity preserves the squared seminorm: `∑ i, ‖φ i x • v‖ ^ 2 = ‖v‖ ^ 2`. -/
theorem IsQuadraticPartition.sum_norm_smul_sq {H : Type*}
    [SeminormedAddCommGroup H] [NormedSpace ℝ H] {φ : ι → X → ℝ}
    (hφ : IsQuadraticPartition φ) (x : X) (v : H) :
    ∑ i, ‖φ i x • v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hterm : ∀ i, ‖φ i x • v‖ ^ 2 = φ i x ^ 2 * ‖v‖ ^ 2 := fun i ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hterm, ← Finset.sum_mul, hφ.sum_sq_eq_one x, one_mul]

end Defs

/-- On a single-element index type `ι`, the constant function `1` forms a quadratic IMS partition
of unity on any domain `X`. -/
theorem isQuadraticPartition_const_one_unique {ι X : Type*} [Unique ι] :
    IsQuadraticPartition (fun (_ : ι) (_ : X) ↦ (1 : ℝ)) := by
  intro x
  simp

/-! ### Pointwise and integrated IMS localization formulas -/

/-- Each localized piece `y ↦ φ i y • u y` is Fréchet differentiable at `x` whenever `φ i` and
`u` are Fréchet differentiable at `x`. -/
theorem IsQuadraticPartition.differentiableAt_smul {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ι → E → ℝ} {u : E → F} {x : E}
    (hdφ : ∀ i, DifferentiableAt ℝ (φ i) x) (hdu : DifferentiableAt ℝ u x) (i : ι) :
    DifferentiableAt ℝ (fun y ↦ φ i y • u y) x :=
  (hdφ i).fun_smul hdu

section PointwiseIMS

variable {ι E H : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Differentiating `∑ i, φ i x ^ 2 = 1` along any direction `v : E` cancels the first-order
cross-term `∑ i, φ i x * fderiv ℝ (φ i) x v = 0`. -/
theorem IsQuadraticPartition.sum_mul_fderiv_eq_zero {φ : ι → E → ℝ} {x : E}
    (hφ : IsQuadraticPartition φ) (hd : ∀ i, DifferentiableAt ℝ (φ i) x) (v : E) :
    ∑ i, φ i x * fderiv ℝ (φ i) x v = 0 := by
  have hsum : HasFDerivAt (fun y ↦ ∑ i, φ i y ^ 2)
      (∑ i, (2 * φ i x) • fderiv ℝ (φ i) x) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    simpa [two_smul, two_mul] using (hd i).hasFDerivAt.pow 2
  have hconst : HasFDerivAt (fun _ : E ↦ (1 : ℝ)) (0 : E →L[ℝ] ℝ) x := hasFDerivAt_const 1 x
  rw [funext hφ] at hsum
  have hv := DFunLike.congr_fun (hsum.unique hconst) v
  simp only [sum_apply, smul_apply, smul_eq_mul, zero_apply, mul_assoc, ← Finset.mul_sum] at hv
  linarith

/-- One-dimensional differentiated quadratic partition identity: if `φ : ι → ℝ → ℝ` is a
quadratic IMS partition of unity differentiable at `x : ℝ`, then `∑ i, φ i x * deriv (φ i) x = 0`.
-/
theorem IsQuadraticPartition.sum_mul_deriv_eq_zero {φ : ι → ℝ → ℝ} {x : ℝ}
    (hφ : IsQuadraticPartition φ) (hd : ∀ i, DifferentiableAt ℝ (φ i) x) :
    ∑ i, φ i x * deriv (φ i) x = 0 := by
  simpa [fderiv_apply_one_eq_deriv] using hφ.sum_mul_fderiv_eq_zero hd 1

/-- Exact directional pointwise IMS identity: for a quadratic IMS partition of unity `φ` and a map
`u : E → H` into a real inner product space `H`, both Fréchet differentiable at `x : E`, the sum
of squared directional derivative norms of `φ i • u` along `v : E` equals `‖fderiv ℝ u x v‖ ^ 2`
plus the zero-order cutoff gradient localization term
`(∑ i, |fderiv ℝ (φ i) x v| ^ 2) * ‖u x‖ ^ 2`. -/
theorem IsQuadraticPartition.sum_norm_fderiv_smul_sq {φ : ι → E → ℝ} {u : E → H} {x : E}
    (hφ : IsQuadraticPartition φ) (hdφ : ∀ i, DifferentiableAt ℝ (φ i) x)
    (hdu : DifferentiableAt ℝ u x) (v : E) :
    ∑ i, ‖fderiv ℝ (fun y ↦ φ i y • u y) x v‖ ^ 2 =
      ‖fderiv ℝ u x v‖ ^ 2 + (∑ i, |fderiv ℝ (φ i) x v| ^ 2) * ‖u x‖ ^ 2 := by
  have hterm : ∀ i, ‖fderiv ℝ (fun y ↦ φ i y • u y) x v‖ ^ 2 =
      φ i x ^ 2 * ‖fderiv ℝ u x v‖ ^ 2 +
        (φ i x * fderiv ℝ (φ i) x v) * (2 * ⟪fderiv ℝ u x v, u x⟫_ℝ) +
        |fderiv ℝ (φ i) x v| ^ 2 * ‖u x‖ ^ 2 := fun i ↦ by
    rw [fderiv_fun_smul (hdφ i) hdu, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, real_inner_smul_left,
      real_inner_smul_right]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hφ.sum_sq_eq_one x,
    hφ.sum_mul_fderiv_eq_zero hdφ v]
  ring

/-- Multi-directional pointwise IMS identity summed over a finite family of directions `e : B → E`
(such as an orthonormal basis of `E`). -/
theorem IsQuadraticPartition.sum_sum_norm_fderiv_smul_sq {B : Type*} [Fintype B]
    {φ : ι → E → ℝ} {u : E → H} {x : E}
    (hφ : IsQuadraticPartition φ) (hdφ : ∀ i, DifferentiableAt ℝ (φ i) x)
    (hdu : DifferentiableAt ℝ u x) (e : B → E) :
    ∑ i, ∑ b, ‖fderiv ℝ (fun y ↦ φ i y • u y) x (e b)‖ ^ 2 =
      (∑ b, ‖fderiv ℝ u x (e b)‖ ^ 2) +
        (∑ i, ∑ b, |fderiv ℝ (φ i) x (e b)| ^ 2) * ‖u x‖ ^ 2 := by
  rw [Finset.sum_comm]
  simp_rw [hφ.sum_norm_fderiv_smul_sq hdφ hdu, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun b i ↦ |fderiv ℝ (φ i) x (e b)| ^ 2)]

/-- Exact one-dimensional pointwise IMS identity for `u : ℝ → H` and a quadratic IMS partition of
unity `φ : ι → ℝ → ℝ` differentiable at `x : ℝ`. -/
theorem IsQuadraticPartition.sum_norm_deriv_smul_sq {φ : ι → ℝ → ℝ} {u : ℝ → H} {x : ℝ}
    (hφ : IsQuadraticPartition φ) (hdφ : ∀ i, DifferentiableAt ℝ (φ i) x)
    (hdu : DifferentiableAt ℝ u x) :
    ∑ i, ‖deriv (fun y ↦ φ i y • u y) x‖ ^ 2 =
      ‖deriv u x‖ ^ 2 + (∑ i, |deriv (φ i) x| ^ 2) * ‖u x‖ ^ 2 := by
  simpa [fderiv_apply_one_eq_deriv] using hφ.sum_norm_fderiv_smul_sq hdφ hdu 1

end PointwiseIMS

section IntegratedIMS

variable {ι B E H : Type*} [Fintype ι] [Fintype B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Integrated Bochner Schrödinger energy IMS localization formula: integrating the pointwise
multi-directional IMS identity and potential decomposition `∑ i, V x * ‖φ i x • u x‖ ^ 2 =
V x * ‖u x‖ ^ 2` with respect to `μ` expresses the global Schrödinger quadratic energy as the sum
of localized energies minus the cutoff gradient localization integral. -/
theorem IsQuadraticPartition.integral_schrodinger_ims
    {μ : Measure E} {e : B → E} {V : E → ℝ} {φ : ι → E → ℝ} {u : E → H}
    (hφ : IsQuadraticPartition φ)
    (hdφ : ∀ x i, DifferentiableAt ℝ (φ i) x)
    (hdu : ∀ x, DifferentiableAt ℝ u x)
    (hi_loc : ∀ i b, Integrable (fun x ↦ ‖fderiv ℝ (fun y ↦ φ i y • u y) x (e b)‖ ^ 2) μ)
    (hi_grad : ∀ i b, Integrable (fun x ↦ |fderiv ℝ (φ i) x (e b)| ^ 2 * ‖u x‖ ^ 2) μ)
    (hi_pot : ∀ i, Integrable (fun x ↦ V x * ‖φ i x • u x‖ ^ 2) μ) :
    ∫ x, ((∑ b, ‖fderiv ℝ u x (e b)‖ ^ 2) + V x * ‖u x‖ ^ 2) ∂μ =
      (∑ i, ∫ x, ((∑ b, ‖fderiv ℝ (fun y ↦ φ i y • u y) x (e b)‖ ^ 2) +
        V x * ‖φ i x • u x‖ ^ 2) ∂μ) -
      ∫ x, (∑ i, ∑ b, |fderiv ℝ (φ i) x (e b)| ^ 2) * ‖u x‖ ^ 2 ∂μ := by
  have hpt : ∀ x, (∑ b, ‖fderiv ℝ u x (e b)‖ ^ 2) + V x * ‖u x‖ ^ 2 =
      (∑ i, ((∑ b, ‖fderiv ℝ (fun y ↦ φ i y • u y) x (e b)‖ ^ 2) + V x * ‖φ i x • u x‖ ^ 2)) -
      (∑ i, ∑ b, |fderiv ℝ (φ i) x (e b)| ^ 2) * ‖u x‖ ^ 2 := fun x ↦ by
    have hkin := hφ.sum_sum_norm_fderiv_smul_sq (hdφ x) (hdu x) e
    have hpot : ∑ i, V x * ‖φ i x • u x‖ ^ 2 = V x * ‖u x‖ ^ 2 := by
      rw [← Finset.mul_sum, hφ.sum_norm_smul_sq x (u x)]
    rw [Finset.sum_add_distrib, hkin, hpot]
    ring
  have hi_piece : ∀ i, Integrable (fun x ↦
      (∑ b, ‖fderiv ℝ (fun y ↦ φ i y • u y) x (e b)‖ ^ 2) + V x * ‖φ i x • u x‖ ^ 2) μ :=
    fun i ↦ (integrable_finsetSum Finset.univ fun b _ ↦ hi_loc i b).add (hi_pot i)
  have hi_err : Integrable (fun x ↦ (∑ i, ∑ b, |fderiv ℝ (φ i) x (e b)| ^ 2) * ‖u x‖ ^ 2) μ := by
    have herr_eq : (fun x ↦ (∑ i, ∑ b, |fderiv ℝ (φ i) x (e b)| ^ 2) * ‖u x‖ ^ 2) =
        fun x ↦ ∑ i, ∑ b, |fderiv ℝ (φ i) x (e b)| ^ 2 * ‖u x‖ ^ 2 := by
      ext x
      simp_rw [Finset.sum_mul]
    rw [herr_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ hi_grad i b
  simp_rw [hpt]
  rw [integral_sub (integrable_finsetSum Finset.univ fun i _ ↦ hi_piece i) hi_err,
    integral_finsetSum Finset.univ fun i _ ↦ hi_piece i]

end IntegratedIMS

/-! ### Two-soliton sigmoidal IMS partition -/

/-- Canonical smooth two-soliton sigmoidal quadratic IMS partition of unity on `ℝ` at transition
scale `L`: `φ₀(x) = 1 / √(1 + exp (2 * x / L))` and
`φ₁(x) = exp (x / L) / √(1 + exp (2 * x / L))`. -/
noncomputable def sigmoidalPartition (L : ℝ) : Fin 2 → ℝ → ℝ :=
  ![fun x ↦ 1 / Real.sqrt (1 + Real.exp (2 * x / L)),
    fun x ↦ Real.exp (x / L) / Real.sqrt (1 + Real.exp (2 * x / L))]

/-- Definitional unfolding of `InnerProductSpace.sigmoidalPartition`. -/
theorem sigmoidalPartition_def (L : ℝ) :
    sigmoidalPartition L =
      ![fun x ↦ 1 / Real.sqrt (1 + Real.exp (2 * x / L)),
        fun x ↦ Real.exp (x / L) / Real.sqrt (1 + Real.exp (2 * x / L))] := by
  rfl

/-- Pointwise evaluation of the first component of `InnerProductSpace.sigmoidalPartition`. -/
@[simp, grind =]
theorem sigmoidalPartition_zero_apply (L x : ℝ) :
    sigmoidalPartition L 0 x = 1 / Real.sqrt (1 + Real.exp (2 * x / L)) := by
  rfl

/-- Pointwise evaluation of the second component of `InnerProductSpace.sigmoidalPartition`. -/
@[simp, grind =]
theorem sigmoidalPartition_one_apply (L x : ℝ) :
    sigmoidalPartition L 1 x = Real.exp (x / L) / Real.sqrt (1 + Real.exp (2 * x / L)) := by
  rfl

/-- For every scale parameter `L : ℝ`, `sigmoidalPartition L` is a quadratic IMS partition of
unity on `ℝ`. -/
theorem isQuadraticPartition_sigmoidalPartition (L : ℝ) :
    IsQuadraticPartition (sigmoidalPartition L) := by
  intro x
  have hpos : 0 < 1 + Real.exp (2 * x / L) := by positivity
  have hexp : Real.exp (x / L) ^ 2 = Real.exp (2 * x / L) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [Fin.sum_univ_two, sigmoidalPartition_zero_apply, sigmoidalPartition_one_apply,
    div_pow, div_pow, one_pow, hexp, Real.sq_sqrt hpos.le, ← add_div, div_self hpos.ne']

/-- Both components of `sigmoidalPartition L` are `C^∞` smooth on `ℝ` for every `L : ℝ`. -/
theorem contDiff_sigmoidalPartition (L : ℝ) (i : Fin 2) :
    ContDiff ℝ ⊤ (sigmoidalPartition L i) := by
  have hden_pos : ∀ x : ℝ, 1 + Real.exp (2 * x / L) ≠ 0 := fun x ↦ by positivity
  have hsqrt_ne : ∀ x : ℝ, Real.sqrt (1 + Real.exp (2 * x / L)) ≠ 0 := fun x ↦
    (Real.sqrt_pos.2 (by positivity)).ne'
  have hexp2 : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.exp (2 * x / L)) :=
    Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).div_const L)
  have hsqrt : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.sqrt (1 + Real.exp (2 * x / L))) :=
    ContDiff.sqrt (contDiff_const.add hexp2) hden_pos
  fin_cases i
  · exact contDiff_const.div hsqrt hsqrt_ne
  · have hexp1 : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.exp (x / L)) :=
      Real.contDiff_exp.comp (contDiff_id.div_const L)
    exact hexp1.div hsqrt hsqrt_ne

/-- Exact formula for the sum of squared derivatives of `sigmoidalPartition L` for `0 < L`:
`|φ₀'(x)| ^ 2 + |φ₁'(x)| ^ 2 = exp (2 * x / L) / (L ^ 2 * (1 + exp (2 * x / L)) ^ 2)`. -/
theorem sum_deriv_sigmoidalPartition_sq_eq {L : ℝ} (hL : 0 < L) (x : ℝ) :
    |deriv (sigmoidalPartition L 0) x| ^ 2 + |deriv (sigmoidalPartition L 1) x| ^ 2 =
      Real.exp (2 * x / L) / (L ^ 2 * (1 + Real.exp (2 * x / L)) ^ 2) := by
  set s := Real.exp (2 * x / L) with hs_def
  set r := Real.sqrt (1 + s)
  have hs_pos : 0 < s := Real.exp_pos _
  have h1s_pos : 0 < 1 + s := by linarith
  have hr_pos : 0 < r := Real.sqrt_pos.2 h1s_pos
  have hr_sq : r ^ 2 = 1 + s := Real.sq_sqrt h1s_pos.le
  have hr_pow6 : r ^ 6 = (1 + s) ^ 3 := by
    calc
      r ^ 6 = (r ^ 2) ^ 3 := by ring
      _ = (1 + s) ^ 3 := by rw [hr_sq]
  have hexp_sq : Real.exp (x / L) ^ 2 = s := by
    rw [hs_def, sq, ← Real.exp_add]
    ring_nf
  have hd_arg2 : HasDerivAt (fun y : ℝ ↦ 2 * y / L) (2 / L) x := by
    simpa [mul_div_assoc] using ((hasDerivAt_id x).const_mul (2 : ℝ)).div_const L
  have hd_s : HasDerivAt (fun y : ℝ ↦ Real.exp (2 * y / L)) (s * (2 / L)) x :=
    hd_arg2.exp
  have hd_r : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + Real.exp (2 * y / L)))
      ((s * (2 / L)) / (2 * r)) x :=
    HasDerivAt.sqrt (hd_s.const_add 1) h1s_pos.ne'
  have hd0 : HasDerivAt (sigmoidalPartition L 0)
      ((0 * r - 1 * ((s * (2 / L)) / (2 * r))) / r ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).div hd_r hr_pos.ne'
  have hd_arg1 : HasDerivAt (fun y : ℝ ↦ y / L) (1 / L) x := by
    simpa [one_div] using (hasDerivAt_id x).div_const L
  have hd_e1 : HasDerivAt (fun y : ℝ ↦ Real.exp (y / L)) (Real.exp (x / L) * (1 / L)) x :=
    hd_arg1.exp
  have hd1 : HasDerivAt (sigmoidalPartition L 1)
      (((Real.exp (x / L) * (1 / L)) * r -
        Real.exp (x / L) * ((s * (2 / L)) / (2 * r))) / r ^ 2) x :=
    hd_e1.div hd_r hr_pos.ne'
  rw [hd0.deriv, hd1.deriv, sq_abs, sq_abs]
  have hL_ne : L ≠ 0 := hL.ne'
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have h1s_ne : 1 + s ≠ 0 := h1s_pos.ne'
  field_simp
  rw [hexp_sq, hr_pow6, hr_sq]
  ring

/-- Uniform `O(L ^ (-2))` gradient localization bound for the two-soliton sigmoidal partition:
for every `0 < L` and `x : ℝ`, `|φ₀'(x)| ^ 2 + |φ₁'(x)| ^ 2 ≤ 1 / (4 * L ^ 2)`. -/
theorem sum_deriv_sigmoidalPartition_sq_le {L : ℝ} (hL : 0 < L) (x : ℝ) :
    |deriv (sigmoidalPartition L 0) x| ^ 2 + |deriv (sigmoidalPartition L 1) x| ^ 2 ≤
      1 / (4 * L ^ 2) := by
  rw [sum_deriv_sigmoidalPartition_sq_eq hL x]
  set s := Real.exp (2 * x / L)
  have hs : 0 < s := Real.exp_pos _
  have hden1 : 0 < L ^ 2 * (1 + s) ^ 2 := by positivity
  have hden2 : 0 < 4 * L ^ 2 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  nlinarith [sq_nonneg (1 - s), sq_pos_of_pos hL]

/-- Sharpness of the uniform gradient bound `1 / (4 * L ^ 2)` for `sigmoidalPartition L`
(`0 < L`) at the midpoint `x = 0`. -/
theorem sum_deriv_sigmoidalPartition_sq_zero {L : ℝ} (hL : 0 < L) :
    |deriv (sigmoidalPartition L 0) 0| ^ 2 + |deriv (sigmoidalPartition L 1) 0| ^ 2 =
      1 / (4 * L ^ 2) := by
  rw [sum_deriv_sigmoidalPartition_sq_eq hL 0]
  simp only [mul_zero, zero_div, Real.exp_zero]
  ring

/-- On the two-element index set `Fin 2`, the constant pair `(1, 1)` is not a quadratic IMS
partition of unity on `ℝ`. -/
theorem not_isQuadraticPartition_const_one :
    ¬ IsQuadraticPartition (fun (_ : Fin 2) (_ : ℝ) ↦ (1 : ℝ)) := by
  rw [isQuadraticPartition_iff]
  push Not
  refine ⟨0, ?_⟩
  norm_num [Fin.sum_univ_two]

/-- There exists a quadratic IMS partition of unity on `ℝ` indexed by `Fin 2`. -/
theorem exists_isQuadraticPartition_fin_two :
    ∃ φ : Fin 2 → ℝ → ℝ, IsQuadraticPartition φ :=
  ⟨sigmoidalPartition 1, isQuadraticPartition_sigmoidalPartition 1⟩

/-- There exists a family `φ : Fin 2 → ℝ → ℝ` that is not a quadratic IMS partition of unity. -/
theorem exists_not_isQuadraticPartition_fin_two :
    ∃ φ : Fin 2 → ℝ → ℝ, ¬ IsQuadraticPartition φ :=
  ⟨fun _ _ ↦ 1, not_isQuadraticPartition_const_one⟩

end InnerProductSpace
