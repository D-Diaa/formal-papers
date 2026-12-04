module

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Optimization.FirstOrder.StrongSmooth

import Mathlib.Tactic.Positivity

/-!
# Preconditioned Gradient Descent and Variable-Metric Convergence

Theory of symmetric positive-definite (SPD) preconditioned and variable-metric first-order
gradient descent on `EuclideanSpace ℝ ι` under standard Lean axioms, following Boyd and
Vandenberghe (*Convex Optimization*, Cambridge University Press, 2004, §9.5) and Ryu and Boyd
(*A Primer on Monotone Operator Methods*, Appl. Comput. Math., 2016).

## Main declarations

* `Optimization.precondNormSq`, `Optimization.posDef_of_smul_one_le`,
  `Optimization.isUnit_of_smul_one_le`, `Optimization.div_smul_one_le_inv`,
  `Optimization.inv_le_div_smul_one`, `Optimization.norm_sq_toEuclideanLin_inv_le`.
* `Optimization.precondGradStep`, `Optimization.precondGradIter`,
  `Optimization.varPrecondGradIter`, `Optimization.varPrecondGradIter_const`.
* `Optimization.precondGradStep_sub_le_neg_mul_precondNormSq_inv`,
  `Optimization.precondGradStep_descent_le`, `Optimization.precondGradStep_fejer_le`,
  `Optimization.varPrecondGradIter_convex_sub_le`, `Optimization.precondGradIter_convex_sub_le`.
* `Optimization.two_mul_sub_le_norm_grad_sq_of_strongConvexOn`,
  `Optimization.varPrecondGradIter_stronglyConvex_sub_le`,
  `Optimization.tendsto_varPrecondGradIter_of_strongConvexOn`,
  `Optimization.precondGradIter_finTwo_anisotropic_witness`,
  `Optimization.precondGradIter_unscaled_stepsize_diverges_witness`.
-/

public section

open Matrix Set TauCeti
open scoped MatrixOrder RealInnerProductSpace

namespace Optimization

section PrecondNormSq

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_apply_coord (P : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (i : ι) :
    (Matrix.toEuclideanLin P v) i = (P *ᵥ v.ofLp) i := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma inv_diagonal_of_ne_zero {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := ι) (α := ℝ) with i; exact mul_inv_cancel₀ (hd i)

/-- Quadratic form `⟪v, Matrix.toEuclideanLin P v⟫` of `P` on `EuclideanSpace ℝ ι`. -/
noncomputable def precondNormSq (P : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : ℝ :=
  ⟪v, Matrix.toEuclideanLin P v⟫

/-- Definitional unfolding of `Optimization.precondNormSq`. -/
theorem precondNormSq_def (P : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    precondNormSq P v = ⟪v, Matrix.toEuclideanLin P v⟫ := by rfl

/-- Dot-product representation `precondNormSq P v = v.ofLp ⬝ᵥ (P *ᵥ v.ofLp)`. -/
theorem precondNormSq_eq_dotProduct (P : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    precondNormSq P v = v.ofLp ⬝ᵥ (P *ᵥ v.ofLp) := by
  rw [precondNormSq_def, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_coord, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma precondNormSq_eq_sum (P : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    precondNormSq P v = ∑ i : ι, ∑ j : ι, P i j * v i * v j := by
  rw [precondNormSq_eq_dotProduct]; simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

@[simp, grind =] theorem precondNormSq_zero (v : EuclideanSpace ℝ ι) :
    precondNormSq (0 : Matrix ι ι ℝ) v = 0 := by simp [precondNormSq_def]

@[simp, grind =] theorem precondNormSq_one (v : EuclideanSpace ℝ ι) :
    precondNormSq (1 : Matrix ι ι ℝ) v = ‖v‖ ^ 2 := by
  rw [precondNormSq_def, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
    real_inner_self_eq_norm_sq]

@[simp, grind =] theorem precondNormSq_smul (P : Matrix ι ι ℝ) (c : ℝ) (v : EuclideanSpace ℝ ι) :
    precondNormSq P (c • v) = c ^ 2 * precondNormSq P v := by
  rw [precondNormSq_def, map_smul, real_inner_smul_left, real_inner_smul_right,
    ← precondNormSq_def]; ring

private lemma precondNormSq_sub_left (A B : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    precondNormSq (A - B) v = precondNormSq A v - precondNormSq B v := by
  simp only [precondNormSq_eq_sum, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma precondNormSq_smul_left (c : ℝ) (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    precondNormSq (c • A) v = c * precondNormSq A v := by
  simp only [precondNormSq_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_toEuclideanLin_comm {P : Matrix ι ι ℝ} (hP : P.IsSymm)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, Matrix.toEuclideanLin P v⟫ = ⟪v, Matrix.toEuclideanLin P u⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_coord,
    mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hP.apply j i]; ring

/-- Polarization identity for `precondNormSq P (u - v)` when `P` is symmetric. -/
theorem precondNormSq_sub_eq {P : Matrix ι ι ℝ} (hP : P.IsSymm) (u v : EuclideanSpace ℝ ι) :
    precondNormSq P (u - v) =
      precondNormSq P u - 2 * ⟪u, Matrix.toEuclideanLin P v⟫ + precondNormSq P v := by
  rw [precondNormSq_def, precondNormSq_def, precondNormSq_def, map_sub, inner_sub_left,
    inner_sub_right, inner_sub_right, inner_toEuclideanLin_comm hP v u]; ring

/-- Nonnegativity of `precondNormSq P v` when `P` is positive semidefinite. -/
theorem precondNormSq_nonneg_of_posSemidef {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (v : EuclideanSpace ℝ ι) : 0 ≤ precondNormSq P v := by
  rw [precondNormSq_eq_dotProduct]
  simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg v.ofLp

/-- Monotonicity of `precondNormSq` with respect to the Loewner partial order `A ≤ B`. -/
theorem precondNormSq_mono {A B : Matrix ι ι ℝ} (hAB : A ≤ B) (v : EuclideanSpace ℝ ι) :
    precondNormSq A v ≤ precondNormSq B v := by
  have hnn := precondNormSq_nonneg_of_posSemidef (Matrix.le_iff.mp hAB) v
  rw [precondNormSq_sub_left] at hnn; linarith

omit [Fintype ι] in
private lemma smul_one_posDef {μ : ℝ} (hμ : 0 < μ) : (μ • (1 : Matrix ι ι ℝ)).PosDef :=
  Matrix.PosDef.one.smul hμ

private lemma inv_smul_one {μ : ℝ} (hμ : μ ≠ 0) :
    (μ • (1 : Matrix ι ι ℝ))⁻¹ = (1 / μ) • (1 : Matrix ι ι ℝ) := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one]
  rw [smul_smul, mul_one_div_cancel hμ, one_smul]

omit [Fintype ι] in
private lemma le_of_smul_one_le {μ_min μ_max : ℝ} (i₀ : ι)
    (h : μ_min • (1 : Matrix ι ι ℝ) ≤ μ_max • (1 : Matrix ι ι ℝ)) : μ_min ≤ μ_max := by
  simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    sub_nonneg] using (Matrix.le_iff.mp h).diag_nonneg (i := i₀)

omit [Fintype ι] in
/-- If `0 < μ_min` and `μ_min • 1 ≤ P` in the Loewner order, then `P` is positive definite. -/
theorem posDef_of_smul_one_le {P : Matrix ι ι ℝ} {μ_min : ℝ} (hμ : 0 < μ_min)
    (hP : μ_min • (1 : Matrix ι ι ℝ) ≤ P) : P.PosDef := by
  simpa only [add_sub_cancel] using (smul_one_posDef hμ).add_posSemidef (Matrix.le_iff.mp hP)

/-- If `0 < μ_min` and `μ_min • 1 ≤ P` in the Loewner order, then `P` is invertible (`IsUnit`). -/
theorem isUnit_of_smul_one_le {P : Matrix ι ι ℝ} {μ_min : ℝ} (hμ : 0 < μ_min)
    (hP : μ_min • (1 : Matrix ι ι ℝ) ≤ P) : IsUnit P := (posDef_of_smul_one_le hμ hP).isUnit

/-- Lower quadratic form bound: `μ_min • 1 ≤ P` implies `μ_min * ‖v‖ ^ 2 ≤ precondNormSq P v`. -/
theorem mul_norm_sq_le_precondNormSq {P : Matrix ι ι ℝ} {μ_min : ℝ}
    (hP : μ_min • (1 : Matrix ι ι ℝ) ≤ P) (v : EuclideanSpace ℝ ι) :
    μ_min * ‖v‖ ^ 2 ≤ precondNormSq P v := by
  simpa only [precondNormSq_smul_left, precondNormSq_one] using precondNormSq_mono hP v

/-- Upper quadratic form bound: `P ≤ μ_max • 1` implies `precondNormSq P v ≤ μ_max * ‖v‖ ^ 2`. -/
theorem precondNormSq_le_mul_norm_sq {P : Matrix ι ι ℝ} {μ_max : ℝ}
    (hP : P ≤ μ_max • (1 : Matrix ι ι ℝ)) (v : EuclideanSpace ℝ ι) :
    precondNormSq P v ≤ μ_max * ‖v‖ ^ 2 := by
  simpa only [precondNormSq_smul_left, precondNormSq_one] using precondNormSq_mono hP v

/-- Inverse upper Loewner bound: `0 < μ_min` and `μ_min • 1 ≤ P` imply `P⁻¹ ≤ (1 / μ_min) • 1`. -/
theorem inv_le_div_smul_one {P : Matrix ι ι ℝ} {μ_min : ℝ} (hμ : 0 < μ_min)
    (hP : μ_min • (1 : Matrix ι ι ℝ) ≤ P) : P⁻¹ ≤ (1 / μ_min) • (1 : Matrix ι ι ℝ) := by
  have hinv := (smul_one_posDef (ι := ι) hμ).inv_le_inv hP; rwa [inv_smul_one hμ.ne'] at hinv

/-- Inverse lower Loewner bound: `0 < μ_min` and `μ_min • 1 ≤ P ≤ μ_max • 1` imply
`(1 / μ_max) • 1 ≤ P⁻¹`. -/
theorem div_smul_one_le_inv {P : Matrix ι ι ℝ} {μ_min μ_max : ℝ} (hμ_min : 0 < μ_min)
    (hP_lo : μ_min • (1 : Matrix ι ι ℝ) ≤ P) (hP_hi : P ≤ μ_max • (1 : Matrix ι ι ℝ)) :
    (1 / μ_max) • (1 : Matrix ι ι ℝ) ≤ P⁻¹ := by
  by_cases hι : IsEmpty ι
  · exact le_of_eq (Subsingleton.elim _ _)
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
    have hμ_max : 0 < μ_max := hμ_min.trans_le (le_of_smul_one_le i₀ (hP_lo.trans hP_hi))
    have hinv := (posDef_of_smul_one_le hμ_min hP_lo).inv_le_inv hP_hi
    rwa [inv_smul_one hμ_max.ne'] at hinv

/-- Inverse quadratic form upper bound: `precondNormSq P⁻¹ v ≤ (1 / μ_min) * ‖v‖ ^ 2`. -/
theorem precondNormSq_inv_le_div_norm_sq {P : Matrix ι ι ℝ} {μ_min : ℝ} (hμ : 0 < μ_min)
    (hP : μ_min • (1 : Matrix ι ι ℝ) ≤ P) (v : EuclideanSpace ℝ ι) :
    precondNormSq P⁻¹ v ≤ (1 / μ_min) * ‖v‖ ^ 2 :=
  precondNormSq_le_mul_norm_sq (inv_le_div_smul_one hμ hP) v

/-- Inverse quadratic form lower bound: `(1 / μ_max) * ‖v‖ ^ 2 ≤ precondNormSq P⁻¹ v`. -/
theorem div_norm_sq_le_precondNormSq_inv {P : Matrix ι ι ℝ} {μ_min μ_max : ℝ} (hμ_min : 0 < μ_min)
    (hP_lo : μ_min • (1 : Matrix ι ι ℝ) ≤ P) (hP_hi : P ≤ μ_max • (1 : Matrix ι ι ℝ))
    (v : EuclideanSpace ℝ ι) : (1 / μ_max) * ‖v‖ ^ 2 ≤ precondNormSq P⁻¹ v :=
  mul_norm_sq_le_precondNormSq (div_smul_one_le_inv hμ_min hP_lo hP_hi) v

private lemma toEuclideanLin_mul_inv_self {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (v : EuclideanSpace ℝ ι) : Matrix.toEuclideanLin P (Matrix.toEuclideanLin P⁻¹ v) = v := by
  have hmul := Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit)
  ext i; rw [toEuclideanLin_apply_coord]; change (P *ᵥ (Matrix.toEuclideanLin P⁻¹ v).ofLp) i = v i
  have hinner : (Matrix.toEuclideanLin P⁻¹ v).ofLp = P⁻¹ *ᵥ v.ofLp :=
    funext fun j ↦ toEuclideanLin_apply_coord P⁻¹ v j
  rw [hinner, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

/-- Duality identity `precondNormSq P (Matrix.toEuclideanLin P⁻¹ v) = precondNormSq P⁻¹ v` for
positive definite `P`. -/
theorem precondNormSq_toEuclideanLin_inv {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (v : EuclideanSpace ℝ ι) :
    precondNormSq P (Matrix.toEuclideanLin P⁻¹ v) = precondNormSq P⁻¹ v := by
  rw [precondNormSq_def, toEuclideanLin_mul_inv_self hP v, real_inner_comm, ← precondNormSq_def]

/-- Euclidean norm squared of `Matrix.toEuclideanLin P⁻¹ v` bounded by
`(1 / μ_min) * precondNormSq P⁻¹ v` when `0 < μ_min` and `μ_min • 1 ≤ P`. -/
theorem norm_sq_toEuclideanLin_inv_le {P : Matrix ι ι ℝ} {μ_min : ℝ} (hμ : 0 < μ_min)
    (hP : μ_min • (1 : Matrix ι ι ℝ) ≤ P) (v : EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanLin P⁻¹ v‖ ^ 2 ≤ (1 / μ_min) * precondNormSq P⁻¹ v := by
  have hlow := mul_norm_sq_le_precondNormSq hP (Matrix.toEuclideanLin P⁻¹ v)
  rw [precondNormSq_toEuclideanLin_inv (posDef_of_smul_one_le hμ hP) v] at hlow
  have hmul := mul_le_mul_of_nonneg_left hlow (one_div_nonneg.mpr hμ.le)
  rwa [← mul_assoc, one_div_mul_cancel hμ.ne', one_mul] at hmul

/-- Single preconditioned gradient descent step `x - α • Matrix.toEuclideanLin P⁻¹ (grad x)`. -/
noncomputable def precondGradStep (P : Matrix ι ι ℝ)
    (grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α : ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι := x - α • Matrix.toEuclideanLin P⁻¹ (grad x)

/-- Definitional unfolding of `Optimization.precondGradStep`. -/
theorem precondGradStep_def (P : Matrix ι ι ℝ) (grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (α : ℝ) (x : EuclideanSpace ℝ ι) :
    precondGradStep P grad α x = x - α • Matrix.toEuclideanLin P⁻¹ (grad x) := by rfl

@[simp, grind =] theorem precondGradStep_apply (P : Matrix ι ι ℝ)
    (grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    precondGradStep P grad α x i = x i - α * (P⁻¹ *ᵥ (grad x).ofLp) i := by
  rw [precondGradStep_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    toEuclideanLin_apply_coord]

/-- Coordinate evaluation of `Optimization.precondGradStep` on `Matrix.diagonal d`. -/
theorem precondGradStep_diagonal_apply {d : ι → ℝ} (hd : ∀ i, d i ≠ 0)
    (grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    precondGradStep (Matrix.diagonal d) grad α x i = x i - α * grad x i / d i := by
  rw [precondGradStep_apply, inv_diagonal_of_ne_zero hd, Matrix.mulVec_diagonal]; ring

/-- Constant-metric preconditioned gradient descent trajectory after `k` steps from `x₀`. -/
noncomputable def precondGradIter (P : Matrix ι ι ℝ)
    (grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α : ℝ) :
    ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι
  | 0, x₀ => x₀
  | k + 1, x₀ => precondGradStep P grad α (precondGradIter P grad α k x₀)

/-- Definitional iterate characterization of `Optimization.precondGradIter`. -/
theorem precondGradIter_def (P : Matrix ι ι ℝ) (grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (α : ℝ) (k : ℕ) (x₀ : EuclideanSpace ℝ ι) :
    precondGradIter P grad α k x₀ = (precondGradStep P grad α)^[k] x₀ := by
  induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

@[simp, grind =] theorem precondGradIter_zero (P : Matrix ι ι ℝ)
    (grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    precondGradIter P grad α 0 x₀ = x₀ := by rfl

@[simp, grind =] theorem precondGradIter_succ (P : Matrix ι ι ℝ)
    (grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α : ℝ) (k : ℕ) (x₀ : EuclideanSpace ℝ ι) :
    precondGradIter P grad α (k + 1) x₀ =
      precondGradStep P grad α (precondGradIter P grad α k x₀) := by rfl

/-- Variable-metric preconditioned gradient descent trajectory with matrices `P t`. -/
noncomputable def varPrecondGradIter (P : ℕ → Matrix ι ι ℝ)
    (grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α : ℝ) :
    ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι
  | 0, x₀ => x₀
  | k + 1, x₀ => precondGradStep (P k) grad α (varPrecondGradIter P grad α k x₀)

@[simp, grind =] theorem varPrecondGradIter_zero (P : ℕ → Matrix ι ι ℝ)
    (grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    varPrecondGradIter P grad α 0 x₀ = x₀ := by rfl

@[simp, grind =] theorem varPrecondGradIter_succ (P : ℕ → Matrix ι ι ℝ)
    (grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α : ℝ) (k : ℕ) (x₀ : EuclideanSpace ℝ ι) :
    varPrecondGradIter P grad α (k + 1) x₀ =
      precondGradStep (P k) grad α (varPrecondGradIter P grad α k x₀) := by rfl

/-- Constant-metric specialization of `Optimization.varPrecondGradIter`. -/
theorem varPrecondGradIter_const (P : Matrix ι ι ℝ)
    (grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α : ℝ) (k : ℕ) (x₀ : EuclideanSpace ℝ ι) :
    varPrecondGradIter (fun _ ↦ P) grad α k x₀ = precondGradIter P grad α k x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [varPrecondGradIter_succ, precondGradIter_succ, ih]

end PrecondNormSq

section SmoothAndConvexConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f : EuclideanSpace ℝ ι → ℝ} {grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}

private lemma pos_of_pos_le_div {L α μ_min : ℝ} (hL0 : 0 ≤ L) (hα0 : 0 < α)
    (hα_le : α ≤ μ_min / L) : 0 < L := by
  by_contra hLle; rw [le_antisymm (not_lt.mp hLle) hL0, div_zero] at hα_le; linarith

/-- One-step Newton-decrement smooth descent inequality for any `L`-smooth objective `f` under
`0 < μ_min` and `μ_min • 1 ≤ P`. -/
theorem precondGradStep_sub_le_neg_mul_precondNormSq_inv {L μ_min : ℝ} {P : Matrix ι ι ℝ}
    (hsmooth : HasLipschitzGrad L f grad) (hμ_min : 0 < μ_min)
    (hP_lo : μ_min • (1 : Matrix ι ι ℝ) ≤ P) (α : ℝ) (x : EuclideanSpace ℝ ι) :
    f (precondGradStep P grad α x) - f x ≤
      -(α - L * α ^ 2 / (2 * μ_min)) * precondNormSq P⁻¹ (grad x) := by
  set d : EuclideanSpace ℝ ι := Matrix.toEuclideanLin P⁻¹ (grad x)
  have hstep_sub : precondGradStep P grad α x - x = -(α • d) := by rw [precondGradStep_def]; abel
  have hub := hsmooth.apply_le_add_inner_add_div_norm_sq x (precondGradStep P grad α x)
  have hin : ⟪grad x, precondGradStep P grad α x - x⟫ = -α * precondNormSq P⁻¹ (grad x) := by
    rw [hstep_sub, inner_neg_right, real_inner_smul_right, ← precondNormSq_def P⁻¹ (grad x)]; ring
  have hnsq : ‖precondGradStep P grad α x - x‖ ^ 2 ≤
      (α ^ 2 / μ_min) * precondNormSq P⁻¹ (grad x) := by
    rw [hstep_sub, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hmul := mul_le_mul_of_nonneg_left (norm_sq_toEuclideanLin_inv_le hμ_min hP_lo (grad x))
      (sq_nonneg α)
    rwa [← mul_assoc, mul_one_div] at hmul
  have hL_nsq := mul_le_mul_of_nonneg_left hnsq (div_nonneg hsmooth.nonneg zero_le_two)
  have halg : -α * precondNormSq P⁻¹ (grad x) +
      L / 2 * ((α ^ 2 / μ_min) * precondNormSq P⁻¹ (grad x)) =
      -(α - L * α ^ 2 / (2 * μ_min)) * precondNormSq P⁻¹ (grad x) := by
    have hμ0 := hμ_min.ne'; field_simp; ring
  linarith

/-- Optimal-stepsize (`α = μ_min / L`) smooth Newton-decrement bound. -/
theorem precondGradStep_optimal_sub_le_precondNormSq_inv {L μ_min : ℝ} {P : Matrix ι ι ℝ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f grad) (hμ_min : 0 < μ_min)
    (hP_lo : μ_min • (1 : Matrix ι ι ℝ) ≤ P) (x : EuclideanSpace ℝ ι) :
    f (precondGradStep P grad (μ_min / L) x) - f x ≤
      -(μ_min / (2 * L)) * precondNormSq P⁻¹ (grad x) := by
  have hstep := precondGradStep_sub_le_neg_mul_precondNormSq_inv hsmooth hμ_min hP_lo
    (μ_min / L) x
  have hcoeff : μ_min / L - L * (μ_min / L) ^ 2 / (2 * μ_min) = μ_min / (2 * L) := by
    field_simp [hL.ne', hμ_min.ne']; ring
  rwa [hcoeff] at hstep

/-- Sufficient smooth descent for step sizes `0 ≤ α ≤ μ_min / L`:
`f (precondGradStep P grad α x) ≤ f x - (α / 2) * precondNormSq P⁻¹ (grad x)`. -/
theorem precondGradStep_descent_le {L μ_min α : ℝ} {P : Matrix ι ι ℝ}
    (hsmooth : HasLipschitzGrad L f grad) (hμ_min : 0 < μ_min)
    (hP_lo : μ_min • (1 : Matrix ι ι ℝ) ≤ P) (hα_nn : 0 ≤ α) (hα_le : α ≤ μ_min / L)
    (x : EuclideanSpace ℝ ι) :
    f (precondGradStep P grad α x) ≤ f x - (α / 2) * precondNormSq P⁻¹ (grad x) := by
  rcases hα_nn.eq_or_lt with rfl | hα_pos
  · simp [precondGradStep_def]
  · have hPos := posDef_of_smul_one_le hμ_min hP_lo
    have hL_pos := pos_of_pos_le_div hsmooth.nonneg hα_pos hα_le
    have hquad := precondGradStep_sub_le_neg_mul_precondNormSq_inv hsmooth hμ_min hP_lo α x
    have hLα : L * α ≤ μ_min := by
      simpa [mul_div_cancel₀ _ hL_pos.ne'] using mul_le_mul_of_nonneg_left hα_le hL_pos.le
    have hdiv : L * α ^ 2 / (2 * μ_min) ≤ α / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith
    have hinv_nn := precondNormSq_nonneg_of_posSemidef hPos.inv.posSemidef (grad x)
    linarith [mul_le_mul_of_nonneg_right (by linarith : α / 2 ≤ α - L * α ^ 2 / (2 * μ_min))
      hinv_nn]

/-- Euclidean gradient-norm descent under `μ_min • 1 ≤ P ≤ μ_max • 1` and `0 ≤ α ≤ μ_min / L`:
`f (precondGradStep P grad α x) - f x ≤ -(α / (2 * μ_max)) * ‖grad x‖ ^ 2`. -/
theorem precondGradStep_sub_le_neg_div_norm_grad_sq {L μ_min μ_max α : ℝ} {P : Matrix ι ι ℝ}
    (hsmooth : HasLipschitzGrad L f grad) (hμ_min : 0 < μ_min)
    (hP_lo : μ_min • (1 : Matrix ι ι ℝ) ≤ P) (hP_hi : P ≤ μ_max • (1 : Matrix ι ι ℝ))
    (hα_nn : 0 ≤ α) (hα_le : α ≤ μ_min / L) (x : EuclideanSpace ℝ ι) :
    f (precondGradStep P grad α x) - f x ≤ -(α / (2 * μ_max)) * ‖grad x‖ ^ 2 := by
  have hdesc := precondGradStep_descent_le hsmooth hμ_min hP_lo hα_nn hα_le x
  have hmul := mul_le_mul_of_nonneg_left
    (div_norm_sq_le_precondNormSq_inv hμ_min hP_lo hP_hi (grad x)) (div_nonneg hα_nn zero_le_two)
  linarith [show α / 2 * (1 / μ_max * ‖grad x‖ ^ 2) = α / (2 * μ_max) * ‖grad x‖ ^ 2 by ring]

/-- Optimal-stepsize (`α = μ_min / L`) Euclidean gradient-norm descent bound. -/
theorem precondGradStep_optimal_sub_le_neg_div_norm_grad_sq {L μ_min μ_max : ℝ} {P : Matrix ι ι ℝ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f grad) (hμ_min : 0 < μ_min)
    (hP_lo : μ_min • (1 : Matrix ι ι ℝ) ≤ P) (hP_hi : P ≤ μ_max • (1 : Matrix ι ι ℝ))
    (x : EuclideanSpace ℝ ι) :
    f (precondGradStep P grad (μ_min / L) x) - f x ≤
      -(μ_min / (2 * L * μ_max)) * ‖grad x‖ ^ 2 := by
  have h := precondGradStep_sub_le_neg_div_norm_grad_sq hsmooth hμ_min hP_lo hP_hi
    (div_nonneg hμ_min.le hL.le) le_rfl x
  rwa [show (μ_min / L) / (2 * μ_max) = μ_min / (2 * L * μ_max) by ring] at h

/-- One-step Fejér-type metric inequality in `precondNormSq P` for convex `L`-smooth objectives
under `0 ≤ α ≤ μ_min / L`. -/
theorem precondGradStep_fejer_le {L μ_min α : ℝ} {P : Matrix ι ι ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : HasLipschitzGrad L f grad)
    (hμ_min : 0 < μ_min) (hP_lo : μ_min • (1 : Matrix ι ι ℝ) ≤ P)
    (hα_nn : 0 ≤ α) (hα_le : α ≤ μ_min / L) (x xStar : EuclideanSpace ℝ ι) :
    precondNormSq P (precondGradStep P grad α x - xStar) ≤
      precondNormSq P (x - xStar) - 2 * α * (f (precondGradStep P grad α x) - f xStar) := by
  have hPos := posDef_of_smul_one_le hμ_min hP_lo
  have hdesc := precondGradStep_descent_le hsmooth hμ_min hP_lo hα_nn hα_le x
  set d : EuclideanSpace ℝ ι := Matrix.toEuclideanLin P⁻¹ (grad x)
  have hstep_sub : precondGradStep P grad α x - xStar = (x - xStar) - α • d := by
    rw [precondGradStep_def]; abel
  have hP_smul : Matrix.toEuclideanLin P (α • d) = α • grad x := by
    dsimp only [d]; rw [map_smul, toEuclideanLin_mul_inv_self hPos (grad x)]
  have hsmul_inv : precondNormSq P (α • d) = α ^ 2 * precondNormSq P⁻¹ (grad x) := by
    rw [precondNormSq_smul]; dsimp only [d]; rw [precondNormSq_toEuclideanLin_inv hPos (grad x)]
  have hexp : precondNormSq P (precondGradStep P grad α x - xStar) =
      precondNormSq P (x - xStar) - 2 * α * ⟪x - xStar, grad x⟫ +
        α ^ 2 * precondNormSq P⁻¹ (grad x) := by
    rw [hstep_sub, precondNormSq_sub_eq hPos.isHermitian.isSymm (x - xStar) (α • d), hP_smul,
      real_inner_smul_right, hsmul_inv]; ring
  have hconv := hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) xStar
  have hin_symm : ⟪grad x, xStar - x⟫ = -⟪x - xStar, grad x⟫ := by
    rw [real_inner_comm, show xStar - x = -(x - xStar) by abel, inner_neg_left]
  linarith [mul_le_mul_of_nonneg_left (by linarith : f x - f xStar ≤ ⟪x - xStar, grad x⟫)
    (by positivity : 0 ≤ 2 * α), mul_le_mul_of_nonneg_left hdesc (by positivity : 0 ≤ 2 * α)]

private lemma varPrecondGradIter_eval_le_of_le {L μ_min α : ℝ} {P : ℕ → Matrix ι ι ℝ}
    (hsmooth : HasLipschitzGrad L f grad) (hμ_min : 0 < μ_min)
    (hα_nn : 0 ≤ α) (hα_le : α ≤ μ_min / L) (x₀ : EuclideanSpace ℝ ι) :
    ∀ {s k : ℕ}, s ≤ k → (∀ t < k, μ_min • (1 : Matrix ι ι ℝ) ≤ P t) →
      f (varPrecondGradIter P grad α k x₀) ≤ f (varPrecondGradIter P grad α s x₀) := by
  intro s k hsk hP_lo; induction k with
  | zero => obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hsk; exact le_rfl
  | succ m ih =>
    rcases Nat.of_le_succ hsk with hsm | rfl
    · have hm_lo := hP_lo m (Nat.lt_succ_self m)
      have hPos := posDef_of_smul_one_le hμ_min hm_lo
      have hstep := precondGradStep_descent_le hsmooth hμ_min hm_lo hα_nn hα_le
        (varPrecondGradIter P grad α m x₀)
      have hnn := mul_nonneg (div_nonneg hα_nn zero_le_two)
        (precondNormSq_nonneg_of_posSemidef hPos.inv.posSemidef
          (grad (varPrecondGradIter P grad α m x₀)))
      rw [varPrecondGradIter_succ]
      linarith [ih hsm (fun t ht ↦ hP_lo t (Nat.lt_succ_of_lt ht))]
    · exact le_rfl

private lemma varPrecondGradIter_telescope_le {L μ_min α : ℝ} {P : ℕ → Matrix ι ι ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : HasLipschitzGrad L f grad)
    (hμ_min : 0 < μ_min) (hα_nn : 0 ≤ α) (hα_le : α ≤ μ_min / L)
    (x₀ xStar : EuclideanSpace ℝ ι) :
    ∀ m : ℕ, (∀ t ≤ m, μ_min • (1 : Matrix ι ι ℝ) ≤ P t) → (∀ t < m, P (t + 1) ≤ P t) →
      2 * α * ∑ t ∈ Finset.range (m + 1),
          (f (varPrecondGradIter P grad α (t + 1) x₀) - f xStar) ≤
        precondNormSq (P 0) (x₀ - xStar) -
          precondNormSq (P m) (varPrecondGradIter P grad α (m + 1) x₀ - xStar) := by
  intro m; induction m with
  | zero =>
    intro hP_lo _; rw [Finset.sum_range_one, varPrecondGradIter_succ, varPrecondGradIter_zero]
    linarith [precondGradStep_fejer_le hf hsmooth hμ_min (hP_lo 0 le_rfl) hα_nn hα_le x₀ xStar]
  | succ m ih =>
    intro hP_lo hP_mono
    have hih := ih (fun t ht ↦ hP_lo t (Nat.le_succ_of_le ht))
      (fun t ht ↦ hP_mono t (Nat.lt_succ_of_lt ht))
    have hmono := precondNormSq_mono (hP_mono m (Nat.lt_succ_self m))
      (varPrecondGradIter P grad α (m + 1) x₀ - xStar)
    have hfejer := precondGradStep_fejer_le hf hsmooth hμ_min (hP_lo (m + 1) le_rfl)
      hα_nn hα_le (varPrecondGradIter P grad α (m + 1) x₀) xStar
    rw [Finset.sum_range_succ, mul_add, varPrecondGradIter_succ P grad α (m + 1) x₀]; linarith

/-- Variable-metric `O(1/k)` convergence for convex `L`-smooth objectives under
Loewner-nonincreasing SPD preconditioners (`P (t + 1) ≤ P t` and `μ_min • 1 ≤ P t` for `t < k`)
and step size `0 < α ≤ μ_min / L`. -/
theorem varPrecondGradIter_convex_sub_le {L μ_min α : ℝ} {P : ℕ → Matrix ι ι ℝ} {k : ℕ}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : HasLipschitzGrad L f grad) (hμ_min : 0 < μ_min)
    (hP_lo : ∀ t < k, μ_min • (1 : Matrix ι ι ℝ) ≤ P t) (hP_mono : ∀ t < k, P (t + 1) ≤ P t)
    (hα_pos : 0 < α) (hα_le : α ≤ μ_min / L) (x₀ xStar : EuclideanSpace ℝ ι) (hk : 1 ≤ k) :
    f (varPrecondGradIter P grad α k x₀) - f xStar ≤
      precondNormSq (P 0) (x₀ - xStar) / (2 * α * (k : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have htel := varPrecondGradIter_telescope_le hf hsmooth hμ_min hα_pos.le hα_le x₀ xStar m
    (fun t ht ↦ hP_lo t (Nat.lt_succ_of_le ht)) (fun t ht ↦ hP_mono t (Nat.lt_succ_of_lt ht))
  have hPos_m := posDef_of_smul_one_le hμ_min (hP_lo m (Nat.lt_succ_self m))
  have hrem_nn := precondNormSq_nonneg_of_posSemidef hPos_m.posSemidef
    (varPrecondGradIter P grad α (m + 1) x₀ - xStar)
  have hle : ∀ t ∈ Finset.range (m + 1),
      f (varPrecondGradIter P grad α (m + 1) x₀) - f xStar ≤
        f (varPrecondGradIter P grad α (t + 1) x₀) - f xStar := fun t ht ↦
    sub_le_sub_right (varPrecondGradIter_eval_le_of_le hsmooth hμ_min hα_pos.le hα_le x₀
      (Nat.succ_le_of_lt (Finset.mem_range.mp ht)) hP_lo) (f xStar)
  have hterm_le : ((m + 1 : ℕ) : ℝ) *
      (f (varPrecondGradIter P grad α (m + 1) x₀) - f xStar) ≤
      ∑ t ∈ Finset.range (m + 1), (f (varPrecondGradIter P grad α (t + 1) x₀) - f xStar) := by
    have hsum := Finset.sum_le_sum hle
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hscaled := mul_le_mul_of_nonneg_left hterm_le (by positivity : 0 ≤ 2 * α)
  exact (le_div_iff₀ (by positivity : 0 < 2 * α * ((m + 1 : ℕ) : ℝ))).mpr (by linarith)

/-- Euclidean-norm corollary of variable-metric `O(1/k)` convex rate when `P 0 ≤ μ_max • 1`. -/
theorem varPrecondGradIter_convex_sub_le_euc {L μ_min μ_max α : ℝ} {P : ℕ → Matrix ι ι ℝ} {k : ℕ}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : HasLipschitzGrad L f grad) (hμ_min : 0 < μ_min)
    (hP_lo : ∀ t < k, μ_min • (1 : Matrix ι ι ℝ) ≤ P t)
    (hP_hi : P 0 ≤ μ_max • (1 : Matrix ι ι ℝ)) (hP_mono : ∀ t < k, P (t + 1) ≤ P t)
    (hα_pos : 0 < α) (hα_le : α ≤ μ_min / L) (x₀ xStar : EuclideanSpace ℝ ι) (hk : 1 ≤ k) :
    f (varPrecondGradIter P grad α k x₀) - f xStar ≤
      μ_max * ‖x₀ - xStar‖ ^ 2 / (2 * α * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact (varPrecondGradIter_convex_sub_le hf hsmooth hμ_min hP_lo hP_mono hα_pos hα_le
    x₀ xStar hk).trans (div_le_div_of_nonneg_right
      (precondNormSq_le_mul_norm_sq hP_hi (x₀ - xStar)) (by positivity))

/-- Constant-metric `O(1/k)` convergence of convex `L`-smooth preconditioned gradient descent. -/
theorem precondGradIter_convex_sub_le {L μ_min α : ℝ} {P : Matrix ι ι ℝ} {k : ℕ}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : HasLipschitzGrad L f grad) (hμ_min : 0 < μ_min)
    (hP_lo : μ_min • (1 : Matrix ι ι ℝ) ≤ P) (hα_pos : 0 < α) (hα_le : α ≤ μ_min / L)
    (x₀ xStar : EuclideanSpace ℝ ι) (hk : 1 ≤ k) :
    f (precondGradIter P grad α k x₀) - f xStar ≤
      precondNormSq P (x₀ - xStar) / (2 * α * (k : ℝ)) := by
  simpa only [varPrecondGradIter_const] using varPrecondGradIter_convex_sub_le hf hsmooth hμ_min
    (fun _ _ ↦ hP_lo) (fun _ _ ↦ le_rfl) hα_pos hα_le x₀ xStar hk

/-- Constant-metric Euclidean `O(1/k)` convergence of convex `L`-smooth preconditioned GD. -/
theorem precondGradIter_convex_sub_le_euc {L μ_min μ_max α : ℝ} {P : Matrix ι ι ℝ} {k : ℕ}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : HasLipschitzGrad L f grad) (hμ_min : 0 < μ_min)
    (hP_lo : μ_min • (1 : Matrix ι ι ℝ) ≤ P) (hP_hi : P ≤ μ_max • (1 : Matrix ι ι ℝ))
    (hα_pos : 0 < α) (hα_le : α ≤ μ_min / L) (x₀ xStar : EuclideanSpace ℝ ι) (hk : 1 ≤ k) :
    f (precondGradIter P grad α k x₀) - f xStar ≤
      μ_max * ‖x₀ - xStar‖ ^ 2 / (2 * α * (k : ℝ)) := by
  simpa only [varPrecondGradIter_const] using varPrecondGradIter_convex_sub_le_euc hf hsmooth
    hμ_min (fun _ _ ↦ hP_lo) hP_hi (fun _ _ ↦ le_rfl) hα_pos hα_le x₀ xStar hk

omit [DecidableEq ι] in
/-- Polyak–Łojasiewicz gradient-dominance inequality for differentiable `m`-strongly convex
functions (`0 < m`): `2 * m * (f x - f xStar) ≤ ‖grad x‖ ^ 2` for every `x, xStar`. -/
private theorem two_mul_sub_le_norm_grad_sq_of_strongConvexOn {m : ℝ} (hm : 0 < m)
    (hf : StrongConvexOn Set.univ m f) {x : EuclideanSpace ℝ ι}
    (hd : HasFDerivAt f (innerSL ℝ (grad x)) x) (xStar : EuclideanSpace ℝ ι) :
    2 * m * (f x - f xStar) ≤ ‖grad x‖ ^ 2 := by
  have hsc := hf.add_inner_add_half_le_of_hasFDerivAt hd xStar
  rw [show xStar - x = -(x - xStar) by abel, inner_neg_right, norm_neg] at hsc
  nlinarith [hsc, real_inner_le_norm (grad x) (x - xStar), sq_nonneg (‖grad x‖ - m * ‖x - xStar‖)]

/-- One-step geometric contraction `1 - m * α / μ_max` of suboptimality for `m`-strongly convex,
`L`-smooth preconditioned gradient descent under `0 ≤ α ≤ μ_min / L`. -/
theorem precondGradStep_stronglyConvex_sub_le {m L μ_min μ_max α : ℝ} {P : Matrix ι ι ℝ}
    (hm : 0 < m) (hf : StrongConvexOn Set.univ m f) (hsmooth : HasLipschitzGrad L f grad)
    (hμ_min : 0 < μ_min) (hP_lo : μ_min • (1 : Matrix ι ι ℝ) ≤ P)
    (hP_hi : P ≤ μ_max • (1 : Matrix ι ι ℝ)) (hα_nn : 0 ≤ α) (hα_le : α ≤ μ_min / L)
    (x xStar : EuclideanSpace ℝ ι) :
    f (precondGradStep P grad α x) - f xStar ≤ (1 - m * α / μ_max) * (f x - f xStar) := by
  by_cases hι : IsEmpty ι
  · rw [Subsingleton.elim (precondGradStep P grad α x) xStar, Subsingleton.elim x xStar]; simp
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
    have hμ_max : 0 < μ_max := hμ_min.trans_le (le_of_smul_one_le i₀ (hP_lo.trans hP_hi))
    have hstep := precondGradStep_sub_le_neg_div_norm_grad_sq hsmooth hμ_min hP_lo hP_hi
      hα_nn hα_le x
    have hpl := two_mul_sub_le_norm_grad_sq_of_strongConvexOn hm hf (hsmooth.hasFDerivAt x) xStar
    have hmul := mul_le_mul_of_nonneg_left hpl (div_nonneg hα_nn (by positivity : 0 ≤ 2 * μ_max))
    have halg : (α / (2 * μ_max)) * (2 * m * (f x - f xStar)) =
        (m * α / μ_max) * (f x - f xStar) := by field_simp [hμ_max.ne']
    linarith

private lemma rate_bounds_of_nonempty {m L μ_min μ_max α : ℝ} {P₀ : Matrix ι ι ℝ} (i₀ : ι)
    (hf : StrongConvexOn Set.univ m f) (hsmooth : HasLipschitzGrad L f grad) (hμ_min : 0 < μ_min)
    (hP₀_lo : μ_min • (1 : Matrix ι ι ℝ) ≤ P₀) (hP₀_hi : P₀ ≤ μ_max • (1 : Matrix ι ι ℝ))
    (hα_nn : 0 ≤ α) (hα_le : α ≤ μ_min / L) : 0 < μ_max ∧ 0 ≤ 1 - m * α / μ_max := by
  have hdiag := le_of_smul_one_le i₀ (hP₀_lo.trans hP₀_hi)
  have hμ_max : 0 < μ_max := hμ_min.trans_le hdiag
  rcases hα_nn.eq_or_lt with rfl | hα_pos
  · exact ⟨hμ_max, by simp⟩
  · have hL_pos := pos_of_pos_le_div hsmooth.nonneg hα_pos hα_le
    have hnt : Nontrivial (EuclideanSpace ℝ ι) :=
      ⟨⟨WithLp.toLp 2 (Pi.single i₀ 1), 0, fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i₀) h; simp at h0⟩⟩
    have hmL : m ≤ L := hf.le_of_hasLipschitzGrad hsmooth
    have hLα : L * α ≤ μ_min := by
      simpa [mul_div_cancel₀ _ hL_pos.ne'] using mul_le_mul_of_nonneg_left hα_le hL_pos.le
    exact ⟨hμ_max, sub_nonneg.mpr ((div_le_one hμ_max).mpr
      ((mul_le_mul_of_nonneg_right hmL hα_pos.le).trans (hLα.trans hdiag)))⟩

/-- Global linear convergence `(1 - m * α / μ_max) ^ k` of variable-metric preconditioned
gradient descent for `m`-strongly convex, `L`-smooth objectives under arbitrary uniformly bounded
SPD preconditioners `μ_min • 1 ≤ P t ≤ μ_max • 1` (requiring no monotonicity of `P t`). -/
theorem varPrecondGradIter_stronglyConvex_sub_le {m L μ_min μ_max α : ℝ} {P : ℕ → Matrix ι ι ℝ}
    (hm : 0 < m) (hf : StrongConvexOn Set.univ m f) (hsmooth : HasLipschitzGrad L f grad)
    (hμ_min : 0 < μ_min) (hP_lo : ∀ t, μ_min • (1 : Matrix ι ι ℝ) ≤ P t)
    (hP_hi : ∀ t, P t ≤ μ_max • (1 : Matrix ι ι ℝ)) (hα_nn : 0 ≤ α) (hα_le : α ≤ μ_min / L)
    (x₀ xStar : EuclideanSpace ℝ ι) (k : ℕ) :
    f (varPrecondGradIter P grad α k x₀) - f xStar ≤
      (1 - m * α / μ_max) ^ k * (f x₀ - f xStar) := by
  by_cases hι : IsEmpty ι
  · rw [Subsingleton.elim (varPrecondGradIter P grad α k x₀) xStar, Subsingleton.elim x₀ xStar]
    simp
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
    obtain ⟨_, hrate_nn⟩ := rate_bounds_of_nonempty i₀ hf hsmooth hμ_min
      (hP_lo 0) (hP_hi 0) hα_nn hα_le
    induction k with
    | zero => simp
    | succ k ih =>
      rw [varPrecondGradIter_succ, pow_succ', mul_assoc]
      exact (precondGradStep_stronglyConvex_sub_le hm hf hsmooth hμ_min (hP_lo k) (hP_hi k)
        hα_nn hα_le (varPrecondGradIter P grad α k x₀) xStar).trans
        (mul_le_mul_of_nonneg_left ih hrate_nn)

/-- Optimal-stepsize (`α = μ_min / L`) variable-metric linear convergence `(1 - m * μ_min / (L *
μ_max)) ^ k` for `m`-strongly convex, `L`-smooth objectives. -/
theorem varPrecondGradIter_stronglyConvex_optimal_sub_le {m L μ_min μ_max : ℝ}
    {P : ℕ → Matrix ι ι ℝ} (hm : 0 < m) (hf : StrongConvexOn Set.univ m f) (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f grad) (hμ_min : 0 < μ_min)
    (hP_lo : ∀ t, μ_min • (1 : Matrix ι ι ℝ) ≤ P t)
    (hP_hi : ∀ t, P t ≤ μ_max • (1 : Matrix ι ι ℝ)) (x₀ xStar : EuclideanSpace ℝ ι) (k : ℕ) :
    f (varPrecondGradIter P grad (μ_min / L) k x₀) - f xStar ≤
      (1 - m * μ_min / (L * μ_max)) ^ k * (f x₀ - f xStar) := by
  have h := varPrecondGradIter_stronglyConvex_sub_le hm hf hsmooth hμ_min hP_lo hP_hi
    (div_nonneg hμ_min.le hL.le) le_rfl x₀ xStar k
  rwa [show m * (μ_min / L) / μ_max = m * μ_min / (L * μ_max) by ring] at h

/-- Objective values along variable-metric preconditioned gradient descent converge to `f xStar`
when `0 < α ≤ μ_min / L` and `xStar` is a global minimizer. -/
theorem tendsto_eval_varPrecondGradIter_of_strongConvexOn {m L μ_min μ_max α : ℝ}
    {P : ℕ → Matrix ι ι ℝ} (hm : 0 < m) (hf : StrongConvexOn Set.univ m f)
    (hsmooth : HasLipschitzGrad L f grad) (hμ_min : 0 < μ_min)
    (hP_lo : ∀ t, μ_min • (1 : Matrix ι ι ℝ) ≤ P t)
    (hP_hi : ∀ t, P t ≤ μ_max • (1 : Matrix ι ι ℝ)) (hα_pos : 0 < α) (hα_le : α ≤ μ_min / L)
    (x₀ : EuclideanSpace ℝ ι) {xStar : EuclideanSpace ℝ ι} (hmin : IsMinOn f Set.univ xStar) :
    Filter.Tendsto (fun k ↦ f (varPrecondGradIter P grad α k x₀))
      Filter.atTop (nhds (f xStar)) := by
  by_cases hι : IsEmpty ι
  · have hconst : (fun k ↦ f (varPrecondGradIter P grad α k x₀)) = fun _ ↦ f xStar := by
      ext k; rw [Subsingleton.elim (varPrecondGradIter P grad α k x₀) xStar]
    rw [hconst]; exact tendsto_const_nhds
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
    obtain ⟨hμ_max, hrate_nn⟩ := rate_bounds_of_nonempty i₀ hf hsmooth hμ_min
      (hP_lo 0) (hP_hi 0) hα_pos.le hα_le
    have hpow : Filter.Tendsto (fun k : ℕ ↦ (1 - m * α / μ_max) ^ k * (f x₀ - f xStar))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrate_nn
        (sub_lt_self 1 (by positivity))).mul_const (f x₀ - f xStar)
    have hsub := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun _ ↦ sub_nonneg.mpr (hmin (Set.mem_univ _)))
      (fun k ↦ varPrecondGradIter_stronglyConvex_sub_le hm hf hsmooth hμ_min hP_lo hP_hi
        hα_pos.le hα_le x₀ xStar k)
    simpa using hsub.add_const (f xStar)

/-- Iterates of variable-metric preconditioned gradient descent converge in `EuclideanSpace ℝ ι`
to the unique global minimizer `xStar` when `0 < α ≤ μ_min / L`. -/
theorem tendsto_varPrecondGradIter_of_strongConvexOn {m L μ_min μ_max α : ℝ}
    {P : ℕ → Matrix ι ι ℝ} (hm : 0 < m) (hf : StrongConvexOn Set.univ m f)
    (hsmooth : HasLipschitzGrad L f grad) (hμ_min : 0 < μ_min)
    (hP_lo : ∀ t, μ_min • (1 : Matrix ι ι ℝ) ≤ P t)
    (hP_hi : ∀ t, P t ≤ μ_max • (1 : Matrix ι ι ℝ)) (hα_pos : 0 < α) (hα_le : α ≤ μ_min / L)
    (x₀ : EuclideanSpace ℝ ι) {xStar : EuclideanSpace ℝ ι} (hmin : IsMinOn f Set.univ xStar) :
    Filter.Tendsto (fun k ↦ varPrecondGradIter P grad α k x₀) Filter.atTop (nhds xStar) := by
  have heval := tendsto_eval_varPrecondGradIter_of_strongConvexOn hm hf hsmooth hμ_min
    hP_lo hP_hi hα_pos hα_le x₀ hmin
  have hupper : Filter.Tendsto
      (fun k ↦ (2 / m) * (f (varPrecondGradIter P grad α k x₀) - f xStar))
      Filter.atTop (nhds 0) := by simpa using (heval.sub_const (f xStar)).const_mul (2 / m)
  have hsq : Filter.Tendsto (fun k ↦ ‖varPrecondGradIter P grad α k x₀ - xStar‖ ^ 2)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ ↦ sq_nonneg _)
      (fun k ↦ by
        have hmul := mul_le_mul_of_nonneg_left
          (hf.half_mul_norm_sub_sq_le_of_isMin hmin (varPrecondGradIter P grad α k x₀))
          (div_nonneg zero_le_two hm.le)
        have halg : (2 / m) * (m / 2 * ‖varPrecondGradIter P grad α k x₀ - xStar‖ ^ 2) =
            ‖varPrecondGradIter P grad α k x₀ - xStar‖ ^ 2 := by field_simp [hm.ne']
        linarith)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Real.sqrt_zero] at hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _))

/-- Constant-metric linear convergence for `m`-strongly convex, `L`-smooth objectives. -/
theorem precondGradIter_stronglyConvex_sub_le {m L μ_min μ_max α : ℝ} {P : Matrix ι ι ℝ}
    (hm : 0 < m) (hf : StrongConvexOn Set.univ m f) (hsmooth : HasLipschitzGrad L f grad)
    (hμ_min : 0 < μ_min) (hP_lo : μ_min • (1 : Matrix ι ι ℝ) ≤ P)
    (hP_hi : P ≤ μ_max • (1 : Matrix ι ι ℝ)) (hα_nn : 0 ≤ α) (hα_le : α ≤ μ_min / L)
    (x₀ xStar : EuclideanSpace ℝ ι) (k : ℕ) :
    f (precondGradIter P grad α k x₀) - f xStar ≤
      (1 - m * α / μ_max) ^ k * (f x₀ - f xStar) := by
  simpa only [varPrecondGradIter_const] using varPrecondGradIter_stronglyConvex_sub_le hm hf
    hsmooth hμ_min (fun _ ↦ hP_lo) (fun _ ↦ hP_hi) hα_nn hα_le x₀ xStar k

/-- Constant-metric iterate convergence to `xStar` for `m`-strongly convex `f`. -/
theorem tendsto_precondGradIter_of_strongConvexOn {m L μ_min μ_max α : ℝ} {P : Matrix ι ι ℝ}
    (hm : 0 < m) (hf : StrongConvexOn Set.univ m f) (hsmooth : HasLipschitzGrad L f grad)
    (hμ_min : 0 < μ_min) (hP_lo : μ_min • (1 : Matrix ι ι ℝ) ≤ P)
    (hP_hi : P ≤ μ_max • (1 : Matrix ι ι ℝ)) (hα_pos : 0 < α) (hα_le : α ≤ μ_min / L)
    (x₀ : EuclideanSpace ℝ ι) {xStar : EuclideanSpace ℝ ι} (hmin : IsMinOn f Set.univ xStar) :
    Filter.Tendsto (fun k ↦ precondGradIter P grad α k x₀) Filter.atTop (nhds xStar) := by
  simpa only [varPrecondGradIter_const] using tendsto_varPrecondGradIter_of_strongConvexOn hm hf
    hsmooth hμ_min (fun _ ↦ hP_lo) (fun _ ↦ hP_hi) hα_pos hα_le x₀ hmin

end SmoothAndConvexConvergence

section Witnesses

private lemma diagonal_loewner_bounds_finTwo {c d₀ d₁ μ_hi : ℝ}
    (hlo₀ : c ≤ d₀) (hlo₁ : c ≤ d₁) (hhi₀ : d₀ ≤ μ_hi) (hhi₁ : d₁ ≤ μ_hi) :
    c • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ Matrix.diagonal ![d₀, d₁] ∧
      Matrix.diagonal ![d₀, d₁] ≤ μ_hi • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff, show Matrix.diagonal ![d₀, d₁] - c • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![d₀ - c, d₁ - c] by ext i j; fin_cases i <;> fin_cases j <;> simp]
    exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp <;> linarith
  · rw [Matrix.le_iff, show μ_hi • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.diagonal ![d₀, d₁] =
        Matrix.diagonal ![μ_hi - d₀, μ_hi - d₁] by ext i j; fin_cases i <;> fin_cases j <;> simp]
    exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp <;> linarith

/-- Nontrivial `Fin 2` witness: anisotropic quadratic `f x = (1 / 2) * (x 0 ^ 2 + 10 * x 1 ^ 2)`
is `1`-strongly convex and `10`-smooth with SPD preconditioner `P = Matrix.diagonal ![1, 10]`,
satisfying both the `O(1/k)` convex rate and `(99 / 100) ^ k` linear convergence to `0`. -/
theorem precondGradIter_finTwo_anisotropic_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + 10 * x 1 ^ 2)
    let grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 0, 10 * x 1]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 10]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    StrongConvexOn Set.univ 1 f ∧ HasLipschitzGrad 10 f grad ∧
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ P ∧
      P ≤ (10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (∀ k : ℕ, 1 ≤ k → f (precondGradIter P grad (1 / 10) k x₀) - f 0 ≤
        precondNormSq P (x₀ - 0) / (2 * (1 / 10) * (k : ℝ))) ∧
      (∀ k : ℕ, f (precondGradIter P grad (1 / 10) k x₀) - f 0 ≤
        (99 / 100 : ℝ) ^ k * (f x₀ - f 0)) ∧
      Filter.Tendsto (fun k ↦ precondGradIter P grad (1 / 10) k x₀) Filter.atTop (nhds 0) := by
  intro f grad P x₀
  have hg : ∀ x : EuclideanSpace ℝ (Fin 2), grad x 0 = x 0 ∧ grad x 1 = 10 * x 1 :=
    fun x ↦ by simp [grad]
  have hsc : StrongConvexOn Set.univ 1 f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hnorm : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
      simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    dsimp only; rw [hnorm]; simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hnn : 0 ≤ (a * b) * (x 1 - y 1) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : a * (1 / 2 * (x 0 ^ 2 + 10 * x 1 ^ 2)) + b * (1 / 2 * (y 0 ^ 2 + 10 * y 1 ^ 2)) -
        a * b * (1 / 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) -
        1 / 2 * ((a * x 0 + b * y 0) ^ 2 + 10 * (a * x 1 + b * y 1) ^ 2) =
        (9 / 2) * ((a * b) * (x 1 - y 1) ^ 2) := by rw [show b = 1 - a by linarith]; ring
    linarith
  have hconv : ConvexOn ℝ Set.univ f := hsc.convexOn fun r ↦ by positivity
  have hsmooth : HasLipschitzGrad 10 f grad := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc; rw [Metric.eventually_nhds_iff]
      refine ⟨c / 5, div_pos hc (by norm_num), fun h hh ↦ ?_⟩
      rw [dist_zero_right] at hh
      have hdiff : f (x + h) - f x - (innerSL ℝ (grad x)) h =
          (1 / 2 : ℝ) * (h 0 ^ 2 + 10 * h 1 ^ 2) := by
        simp only [f, PiLp.add_apply, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
          RCLike.inner_apply, conj_trivial, (hg x).1, (hg x).2]; ring
      have hnorm_sq : ‖h‖ ^ 2 = h 0 ^ 2 + h 1 ^ 2 := by
        simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      rw [hdiff, Real.norm_of_nonneg (by positivity)]
      nlinarith [norm_nonneg h, sq_nonneg (h 0), sq_nonneg (h 1)]
    · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
      simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs,
        sq_abs, (hg x).1, (hg x).2, (hg y).1, (hg y).2]
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  obtain ⟨hlo, hhi⟩ := diagonal_loewner_bounds_finTwo (c := 1) (d₀ := 1) (d₁ := 10) (μ_hi := 10)
    le_rfl (by norm_num) (by norm_num) le_rfl
  have hmin0 : IsMinOn f Set.univ 0 := fun z _ ↦ by
    change f 0 ≤ f z; simpa [f] using (by positivity : 0 ≤ (1 / 2 : ℝ) * (z 0 ^ 2 + 10 * z 1 ^ 2))
  refine ⟨hsc, hsmooth, hlo, hhi,
    fun k hk ↦ precondGradIter_convex_sub_le hconv hsmooth zero_lt_one hlo
      (by norm_num) (by norm_num) x₀ 0 hk,
    fun k ↦ (precondGradIter_stronglyConvex_sub_le (α := 1 / 10) zero_lt_one hsc hsmooth
      zero_lt_one hlo hhi (by norm_num) (by norm_num) x₀ 0 k).trans_eq (by ring),
    tendsto_precondGradIter_of_strongConvexOn zero_lt_one hsc hsmooth zero_lt_one hlo hhi
      (by norm_num) (by norm_num) x₀ hmin0⟩

/-- Sharpness witness for `α ≤ μ_min / L`: when `μ_min = 1 / 1000 < 1` and `L = 1` on
`f x = (1 / 2) * ‖x‖ ^ 2` with `P = Matrix.diagonal ![1 / 1000, 1]`, unscaled `α = 1 ≤ 1 / L`
violates the unscaled `O(1/k)` bound at `k = 1` and diverges to `+∞`. -/
theorem precondGradIter_unscaled_stepsize_diverges_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 1000, 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    HasLipschitzGrad 1 f id ∧
      (1 / 1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ P ∧
      P ≤ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ‖x₀ - 0‖ ^ 2 / (2 * 1 * (1 : ℝ)) < f (precondGradIter P id 1 1 x₀) - f 0 ∧
      (∀ B : ℝ, ∃ k : ℕ, B < f (precondGradIter P id 1 k x₀)) := by
  intro f P x₀
  have hsmooth : HasLipschitzGrad 1 f id := by
    convert hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 2)) using 1; ext z; ring
  obtain ⟨hlo, hhi⟩ := diagonal_loewner_bounds_finTwo (c := 1 / 1000) (d₀ := 1 / 1000) (d₁ := 1)
    (μ_hi := 1) le_rfl (by norm_num) (by norm_num) le_rfl
  have hd_ne : ∀ i : Fin 2, (![(1 / 1000 : ℝ), 1] i) ≠ 0 := fun i ↦ by fin_cases i <;> norm_num
  have hiter : ∀ k : ℕ, precondGradIter P id 1 k x₀ = WithLp.toLp 2 ![(-999 : ℝ) ^ k, 0] := by
    intro k; induction k with
    | zero => ext i; fin_cases i <;> simp [x₀]
    | succ k ih =>
      ext i; rw [precondGradIter_succ, precondGradStep_diagonal_apply hd_ne, ih]
      fin_cases i <;> simp [pow_succ]; ring
  have hf_eq : ∀ k : ℕ, f (precondGradIter P id 1 k x₀) = (1 / 2 : ℝ) * (999 : ℝ) ^ (2 * k) := by
    intro k; rw [hiter k]
    simp only [f, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    rw [← pow_mul, mul_comm k 2, pow_mul, show (-999 : ℝ) ^ 2 = 999 ^ 2 by norm_num, ← pow_mul]
  refine ⟨hsmooth, hlo, hhi, ?_, fun B ↦ ?_⟩
  · rw [hf_eq 1]; simp [x₀, f, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  · obtain ⟨k, hk⟩ := (Filter.tendsto_atTop_atTop.mp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 999))) (2 * max B 0 + 1)
    refine ⟨k, ?_⟩; rw [hf_eq k]
    linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 999) (by omega : k ≤ 2 * k),
      hk k le_rfl, le_max_left B 0]

end Witnesses

end Optimization
