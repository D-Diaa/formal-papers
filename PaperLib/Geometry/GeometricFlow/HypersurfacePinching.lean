module

public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hypersurface Curvature Tensor Algebra, Symmetric Curvatures, and Space-Form Pinching

This module develops (under standard Lean axioms) algebraic and analytic inequalities for
hypersurface curvature
tensors in space forms of constant sectional curvature $c \in \mathbb{R}$, modeled directly on
real matrices `Matrix (Fin n) (Fin n) ℝ` equipped with `TauCeti`'s Frobenius inner product
(`TauCeti.Analysis.Matrix.Frobenius`, `open scoped Matrix.Norms.Frobenius`) and Euclidean gradient
vectors `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **Traceless part & trace–Frobenius bounds**: `tracelessMatrix`, `_def`, `_zero`,
  `_smul_one`, `trace_tracelessMatrix`, `isSymm_tracelessMatrix`,
  `tracelessSymmMatrix`, `eq_tracelessMatrix_add_trace_smul_one`,
  `frobenius_norm_sq_eq_tracelessMatrix_add`, `frobenius_norm_tracelessMatrix_le`,
  `frobenius_norm_le_tracelessMatrix_add_abs_trace`,
  `trace_sq_le_mul_frobenius_norm_sq`, `abs_trace_le_sqrt_mul_frobenius_norm`,
  `frobenius_norm_sq_mul_le`, `abs_trace_cube_le_frobenius_norm_cube`,
  `neg_trace_cube_le_frobenius_norm_cube`, `abs_trace_cube_tracelessMatrix_le`,
  `neg_trace_cube_tracelessMatrix_le`.
- **Cubic traceless expansion & space-form pinching**: `trace_cube_eq_traceless_add`,
  `spaceForm_traceless_reaction_identity`, `spaceForm_traceless_reaction_eq`,
  `tracelessReaction`, `tracelessReaction_zero_curvature`,
  `tracelessReaction_sub_eq`, `tracelessReaction_mono_curvature`,
  `tracelessPinchingConst`, `tracelessPinchingConst_pos`,
  `tracelessReaction_le_quadratic`, `tracelessReaction_le_neg_of_nonneg_curvature`,
  `hyperbolicSphereMeanCurvature`, `natCast_lt_hyperbolicSphereMeanCurvature`,
  `hyperbolic_reaction_lower_bound`, `hyperbolic_frobenius_norm_sq_lower_bound`,
  `hyperbolicPinchingConst`, `hyperbolicPinchingConst_pos`,
  `tracelessReaction_le_neg_hyperbolic`.
- **Elementary symmetric curvatures & McCoy mixed volumes**: `elemSymmCurv`,
  `elemSymmCurv_const_one`, `two_mul_elemSymmCurv_two`,
  `mccoyMixedVolume`, `mccoyMixedVolume_mul_denom_of_le`.
- **Codazzi $(0,3)$-tensor gradient inequality**: `IsCodazziTensor`,
  `exists_isCodazziTensor_fin_two`, `exists_not_isCodazziTensor_fin_two`,
  `traceGrad`, `tracelessGrad`, `sum_frobenius_norm_sq_tracelessGrad`,
  `three_mul_norm_sq_traceGrad_le`, `norm_sq_traceGrad_le_codazzi`.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace PaperLib.Geometry.GeometricFlow

/-! ### Traceless Part and Trace–Frobenius Bounds -/

section TracelessMatrix

variable {n : ℕ}

/-- The traceless part $\mathring{A} = A - \frac{\mathrm{tr}(A)}{n} I_n$ of an $n \times n$ real
matrix $A$. -/
def tracelessMatrix (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A - (A.trace / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional expansion of `tracelessMatrix`. -/
theorem tracelessMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) :
    tracelessMatrix A = A - (A.trace / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

@[simp, grind =]
theorem tracelessMatrix_zero :
    tracelessMatrix (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [tracelessMatrix]

@[simp, grind =]
theorem tracelessMatrix_smul_one (hn : n ≠ 0) (c : ℝ) :
    tracelessMatrix (c • (1 : Matrix (Fin n) (Fin n) ℝ)) = 0 := by
  simp [tracelessMatrix, mul_div_cancel_right₀ c (Nat.cast_ne_zero.mpr hn)]

/-- The traceless part of any $n \times n$ matrix ($n \neq 0$) has trace zero. -/
@[simp, grind =]
theorem trace_tracelessMatrix (hn : n ≠ 0) (A : Matrix (Fin n) (Fin n) ℝ) :
    (tracelessMatrix A).trace = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp [tracelessMatrix, div_mul_cancel₀ _ hn']

/-- The traceless part of a symmetric real matrix is symmetric. -/
theorem isSymm_tracelessMatrix {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (tracelessMatrix A).IsSymm := by
  rw [tracelessMatrix_def]
  exact hA.sub ((Matrix.isSymm_one).smul _)

/-- Dot-notation alias on `Matrix.IsSymm` for `isSymm_tracelessMatrix`. -/
theorem tracelessSymmMatrix {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (tracelessMatrix A).IsSymm :=
  isSymm_tracelessMatrix hA

/-- Orthogonal decomposition $A = \mathring{A} + \frac{\mathrm{tr}(A)}{n} I_n$. -/
theorem eq_tracelessMatrix_add_trace_smul_one (A : Matrix (Fin n) (Fin n) ℝ) :
    A = tracelessMatrix A + (A.trace / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [tracelessMatrix_def, sub_add_cancel]

private theorem frobenius_norm_sq_eq_sum_sq (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
  have h := Matrix.frobenius_real_inner_eq_sum_mul A A
  rw [real_inner_self_eq_norm_sq] at h
  simpa only [sq] using h

private theorem frobenius_inner_one_right (A : Matrix (Fin n) (Fin n) ℝ) :
    ⟪A, (1 : Matrix (Fin n) (Fin n) ℝ)⟫_ℝ = A.trace := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.diag_apply]
  · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem frobenius_norm_sq_one :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 = (n : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_one_right]; simp

/-- Pythagorean Frobenius norm identity
$\|A\|^2 = \|\mathring{A}\|^2 + \frac{(\mathrm{tr}\,A)^2}{n}$ for $n \neq 0$. -/
theorem frobenius_norm_sq_eq_tracelessMatrix_add (hn : n ≠ 0) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ‖tracelessMatrix A‖ ^ 2 + A.trace ^ 2 / (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have horth :
      ⟪tracelessMatrix A, (A.trace / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)⟫_ℝ = 0 := by
    rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm,
      frobenius_inner_one_right, trace_tracelessMatrix hn, mul_zero]
  conv_lhs => rw [eq_tracelessMatrix_add_trace_smul_one A]
  rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, frobenius_norm_sq_one]
  field_simp [hn']

/-- The Frobenius norm of the traceless part never exceeds that of the matrix:
$\|\mathring{A}\| \le \|A\|$. -/
theorem frobenius_norm_tracelessMatrix_le (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖tracelessMatrix A‖ ≤ ‖A‖ := by
  by_cases hn : n = 0
  · subst hn
    have h0 : tracelessMatrix A = 0 := by ext i; exact Fin.elim0 i
    rw [h0, norm_zero]; exact norm_nonneg A
  · refine le_of_sq_le_sq ?_ (norm_nonneg A)
    rw [frobenius_norm_sq_eq_tracelessMatrix_add hn A]
    linarith [show (0 : ℝ) ≤ A.trace ^ 2 / (n : ℝ) by positivity]

/-- Triangle bound $\|A\| \le \|\mathring{A}\| + \frac{|\mathrm{tr}\,A|}{\sqrt{n}}$. -/
theorem frobenius_norm_le_tracelessMatrix_add_abs_trace (hn : n ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ≤ ‖tracelessMatrix A‖ + |A.trace| / Real.sqrt (n : ℝ) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
  have h1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ = Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg (1 : Matrix (Fin n) (Fin n) ℝ)), frobenius_norm_sq_one]
  calc
    ‖A‖ = ‖tracelessMatrix A + (A.trace / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)‖ := by
      rw [← eq_tracelessMatrix_add_trace_smul_one]
    _ ≤ ‖tracelessMatrix A‖ + ‖(A.trace / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)‖ :=
      norm_add_le _ _
    _ = ‖tracelessMatrix A‖ + |A.trace| / Real.sqrt (n : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hn', h1]
      have hdiv : |A.trace| / (n : ℝ) * Real.sqrt (n : ℝ) = |A.trace| / Real.sqrt (n : ℝ) := by
        rw [eq_div_iff hsqrt_pos.ne', mul_assoc, Real.mul_self_sqrt hn'.le,
          div_mul_cancel₀ _ hn'.ne']
      rw [hdiv]

/-- Cauchy–Schwarz trace bound $(\mathrm{tr}\,A)^2 \le n \|A\|^2$, the Huisken–Sinestrari trace
inequality. -/
theorem trace_sq_le_mul_frobenius_norm_sq (A : Matrix (Fin n) (Fin n) ℝ) :
    A.trace ^ 2 ≤ (n : ℝ) * ‖A‖ ^ 2 := by
  by_cases hn : n = 0
  · subst hn; simp [Matrix.trace]
  · have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h := frobenius_norm_sq_eq_tracelessMatrix_add hn A
    exact (div_le_iff₀ hn').mp (by linarith [sq_nonneg ‖tracelessMatrix A‖])
      |>.trans_eq (mul_comm _ _)

/-- Square-root trace bound $|\mathrm{tr}\,A| \le \sqrt{n} \|A\|$. -/
theorem abs_trace_le_sqrt_mul_frobenius_norm (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.trace| ≤ Real.sqrt (n : ℝ) * ‖A‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact trace_sq_le_mul_frobenius_norm_sq A

/-- Submultiplicativity of the squared Frobenius norm: $\|AB\|^2 \le \|A\|^2 \|B\|^2$. -/
theorem frobenius_norm_sq_mul_le (A B : Matrix (Fin n) (Fin n) ℝ) :
    ‖A * B‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul A B) 2

/-- Cubic trace bound $|\mathrm{tr}(A^3)| \le \|A\|^3$ for any real square matrix $A$. -/
theorem abs_trace_cube_le_frobenius_norm_cube (A : Matrix (Fin n) (Fin n) ℝ) :
    |(A * A * A).trace| ≤ ‖A‖ ^ 3 := by
  have htr : (A * A * A).trace = ⟪Aᵀ, A * A⟫_ℝ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  rw [htr]
  calc
    |⟪Aᵀ, A * A⟫_ℝ| ≤ ‖Aᵀ‖ * ‖A * A‖ := abs_real_inner_le_norm Aᵀ (A * A)
    _ = ‖A‖ * ‖A * A‖ := by rw [Matrix.frobenius_norm_transpose]
    _ ≤ ‖A‖ * (‖A‖ * ‖A‖) :=
      mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul A A) (norm_nonneg A)
    _ = ‖A‖ ^ 3 := by ring

/-- Lower bound $-\mathrm{tr}(A^3) \le \|A\|^3$ for any real square matrix $A$. -/
theorem neg_trace_cube_le_frobenius_norm_cube (A : Matrix (Fin n) (Fin n) ℝ) :
    -(A * A * A).trace ≤ ‖A‖ ^ 3 :=
  (neg_le_abs _).trans (abs_trace_cube_le_frobenius_norm_cube A)

/-- Cubic trace bound for the traceless part:
$|\mathrm{tr}(\mathring{A}^3)| \le \|\mathring{A}\|^3$. -/
theorem abs_trace_cube_tracelessMatrix_le (A : Matrix (Fin n) (Fin n) ℝ) :
    |(tracelessMatrix A * tracelessMatrix A * tracelessMatrix A).trace| ≤
      ‖tracelessMatrix A‖ ^ 3 :=
  abs_trace_cube_le_frobenius_norm_cube (tracelessMatrix A)

/-- Lower bound $-\mathrm{tr}(\mathring{A}^3) \le \|\mathring{A}\|^3$ for the traceless part. -/
theorem neg_trace_cube_tracelessMatrix_le (A : Matrix (Fin n) (Fin n) ℝ) :
    -(tracelessMatrix A * tracelessMatrix A * tracelessMatrix A).trace ≤
      ‖tracelessMatrix A‖ ^ 3 :=
  neg_trace_cube_le_frobenius_norm_cube (tracelessMatrix A)

end TracelessMatrix

/-! ### Cubic Traceless Expansion and Space-Form Reaction Pinching -/

section SpaceFormPinching

variable {n : ℕ}

private theorem trace_mul_self_of_isSymm {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) :
    (B * B).trace = ‖B‖ ^ 2 := by
  have h := Matrix.frobenius_inner_eq_trace_conjTranspose_mul B B
  rw [real_inner_self_eq_norm_sq, Matrix.conjTranspose_eq_transpose_of_trivial, hB.eq] at h
  exact h.symm

/-- Cubic trace expansion for a symmetric matrix $A$ in dimension $n \neq 0$:
$\mathrm{tr}(A^3) = \mathrm{tr}(\mathring{A}^3) + \frac{3}{n}\mathrm{tr}(A)\|\mathring{A}\|^2
+ \frac{(\mathrm{tr}\,A)^3}{n^2}$. -/
theorem trace_cube_eq_traceless_add (hn : n ≠ 0) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (A * A * A).trace =
      (tracelessMatrix A * tracelessMatrix A * tracelessMatrix A).trace +
        (3 / (n : ℝ)) * A.trace * ‖tracelessMatrix A‖ ^ 2 + A.trace ^ 3 / (n : ℝ) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  set B := tracelessMatrix A
  set s := A.trace / (n : ℝ)
  have hcube : A * A * A =
      B * B * B + (3 * s) • (B * B) + (3 * s ^ 2) • B +
        (s ^ 3) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [eq_tracelessMatrix_add_trace_smul_one A]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hBtr : B.trace = 0 := trace_tracelessMatrix hn A
  have hBsq : (B * B).trace = ‖B‖ ^ 2 := trace_mul_self_of_isSymm (isSymm_tracelessMatrix hA)
  rw [hcube]
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    hBtr, hBsq, mul_zero, add_zero, s]
  field_simp [hn']

/-- The traceless reaction polynomial
$R_{c, h_0}(A) = 2\|A\|^2\|\mathring{A}\|^2 - 2h_0\bigl(\mathrm{tr}(\mathring{A}^3)
+ \frac{2}{n}\mathrm{tr}(A)\|\mathring{A}\|^2\bigr) - 2nc\|\mathring{A}\|^2$
appearing in the evolution equation of $|\mathring{A}|^2$ under volume-preserving mean curvature
flow in a space form of constant sectional curvature $c$. -/
def tracelessReaction (c h₀ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  2 * ‖A‖ ^ 2 * ‖tracelessMatrix A‖ ^ 2 -
    2 * h₀ * ((tracelessMatrix A * tracelessMatrix A * tracelessMatrix A).trace +
      (2 / (n : ℝ)) * A.trace * ‖tracelessMatrix A‖ ^ 2) -
    2 * (n : ℝ) * c * ‖tracelessMatrix A‖ ^ 2

/-- Definitional expansion of `tracelessReaction`. -/
theorem tracelessReaction_def (c h₀ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    tracelessReaction c h₀ A =
      2 * ‖A‖ ^ 2 * ‖tracelessMatrix A‖ ^ 2 -
        2 * h₀ * ((tracelessMatrix A * tracelessMatrix A * tracelessMatrix A).trace +
          (2 / (n : ℝ)) * A.trace * ‖tracelessMatrix A‖ ^ 2) -
        2 * (n : ℝ) * c * ‖tracelessMatrix A‖ ^ 2 := by
  rfl

/-- At zero ambient sectional curvature ($c = 0$), the sectional-curvature term in
`tracelessReaction` vanishes. -/
theorem tracelessReaction_zero_curvature (h₀ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    tracelessReaction 0 h₀ A =
      2 * ‖A‖ ^ 2 * ‖tracelessMatrix A‖ ^ 2 -
        2 * h₀ * ((tracelessMatrix A * tracelessMatrix A * tracelessMatrix A).trace +
          (2 / (n : ℝ)) * A.trace * ‖tracelessMatrix A‖ ^ 2) := by
  rw [tracelessReaction_def]; ring

/-- Separates the Euclidean ($c = 0$) reaction term from the ambient sectional curvature
contribution $-2nc\|\mathring{A}\|^2$. -/
theorem tracelessReaction_sub_eq (c h₀ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    tracelessReaction c h₀ A =
      tracelessReaction 0 h₀ A - 2 * (n : ℝ) * c * ‖tracelessMatrix A‖ ^ 2 := by
  rw [tracelessReaction_def, tracelessReaction_zero_curvature]

/-- Antitonicity of `tracelessReaction` in the ambient sectional curvature $c$: larger sectional
curvature $c_1 \le c_2$ yields a smaller reaction term. -/
theorem tracelessReaction_mono_curvature {c₁ c₂ h₀ : ℝ} (hc : c₁ ≤ c₂)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    tracelessReaction c₂ h₀ A ≤ tracelessReaction c₁ h₀ A := by
  rw [tracelessReaction_sub_eq c₂, tracelessReaction_sub_eq c₁]
  have hnn : 0 ≤ 2 * (n : ℝ) * ‖tracelessMatrix A‖ ^ 2 := by positivity
  nlinarith

/-- Exact algebraic space-form reaction identity expressing the reaction part of
$\partial_t |\mathring{A}|^2 - \Delta |\mathring{A}|^2$ in terms of $\mathring{A}$, valid for
every symmetric matrix $A$ in dimension $n \neq 0$ and arbitrary $c, h_0 \in \mathbb{R}$. -/
theorem spaceForm_traceless_reaction_identity (hn : n ≠ 0) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (c h₀ : ℝ) :
    (2 * (‖A‖ ^ 2) ^ 2 - 2 * h₀ * (A * A * A).trace - 2 * c * h₀ * A.trace -
        2 * (n : ℝ) * c * ‖A‖ ^ 2 + 4 * c * A.trace ^ 2) -
      (2 / (n : ℝ)) * A.trace * (‖A‖ ^ 2 + (n : ℝ) * c) * (A.trace - h₀) =
      2 * ‖A‖ ^ 2 * ‖tracelessMatrix A‖ ^ 2 -
        2 * h₀ * ((tracelessMatrix A * tracelessMatrix A * tracelessMatrix A).trace +
          (2 / (n : ℝ)) * A.trace * ‖tracelessMatrix A‖ ^ 2) -
        2 * (n : ℝ) * c * ‖tracelessMatrix A‖ ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [trace_cube_eq_traceless_add hn hA, frobenius_norm_sq_eq_tracelessMatrix_add hn A]
  field_simp [hn']
  ring

/-- Space-form reaction identity packaged directly in terms of `tracelessReaction`. -/
theorem spaceForm_traceless_reaction_eq (hn : n ≠ 0) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (c h₀ : ℝ) :
    (2 * (‖A‖ ^ 2) ^ 2 - 2 * h₀ * (A * A * A).trace - 2 * c * h₀ * A.trace -
        2 * (n : ℝ) * c * ‖A‖ ^ 2 + 4 * c * A.trace ^ 2) -
      (2 / (n : ℝ)) * A.trace * (‖A‖ ^ 2 + (n : ℝ) * c) * (A.trace - h₀) =
      tracelessReaction c h₀ A :=
  spaceForm_traceless_reaction_identity hn hA c h₀

/-- Universal pinching constant $C_n = 2n + 4 + \frac{8}{n}$ for the reaction bound in space forms
of non-negative curvature $c \ge 0$. -/
def tracelessPinchingConst (n : ℕ) : ℝ :=
  2 * (n : ℝ) + 4 + 8 / (n : ℝ)

/-- Definitional expansion of `tracelessPinchingConst`. -/
theorem tracelessPinchingConst_def (n : ℕ) :
    tracelessPinchingConst n = 2 * (n : ℝ) + 4 + 8 / (n : ℝ) := by
  rfl

/-- The pinching constant `tracelessPinchingConst n` is strictly positive for all $n$. -/
theorem tracelessPinchingConst_pos (n : ℕ) : 0 < tracelessPinchingConst n := by
  rw [tracelessPinchingConst_def]
  have h1 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h2 : (0 : ℝ) ≤ 8 / (n : ℝ) := by positivity
  linarith

private lemma young_sq_bound {α x y : ℝ} (hα : 0 < α) :
    2 * x * y ≤ α * x ^ 2 + (1 / α) * y ^ 2 := by
  have hsq : 0 ≤ (α * x - y) ^ 2 / α := by positivity
  have hexp : (α * x - y) ^ 2 / α = α * x ^ 2 + (1 / α) * y ^ 2 - 2 * x * y := by
    field_simp [hα.ne']; ring
  linarith

private lemma error_terms_bound {H h₀ a ε : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ ε)
    (hdiff : (H - h₀) ^ 2 ≤ ε) (hε1 : ε ≤ 1) :
    a ^ 2 ≤ ε ∧ 2 * |h₀ - H| * a ^ 3 ≤ 2 * ε * a ^ 2 := by
  have ha2 : a ^ 2 ≤ ε := (pow_le_pow_left₀ ha0 ha 2).trans (by nlinarith)
  have habs : |h₀ - H| ≤ 1 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_abs]
    have : (h₀ - H) ^ 2 = (H - h₀) ^ 2 := by ring
    linarith
  have hmul : |h₀ - H| * a ≤ 1 * ε := mul_le_mul habs ha ha0 zero_le_one
  refine ⟨ha2, ?_⟩
  have : 2 * |h₀ - H| * a ^ 3 = 2 * (|h₀ - H| * a) * a ^ 2 := by ring
  rw [this]; nlinarith [sq_nonneg a]

/-- Quadratic Young-inequality upper bound on the Euclidean ($c = 0$) traceless reaction term for
$n \neq 0$ and $h_0 \ge 0$. -/
theorem tracelessReaction_le_quadratic (hn : n ≠ 0) {h₀ : ℝ} (hh₀ : 0 ≤ h₀)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    tracelessReaction 0 h₀ A ≤
      -(1 / (n : ℝ)) * A.trace ^ 2 * ‖tracelessMatrix A‖ ^ 2 +
        (2 * (n : ℝ) + 2) * ‖tracelessMatrix A‖ ^ 4 +
        2 * |h₀ - A.trace| * ‖tracelessMatrix A‖ ^ 3 +
        (8 / (n : ℝ)) * (A.trace - h₀) ^ 2 * ‖tracelessMatrix A‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn' : (n : ℝ) ≠ 0 := hn_pos.ne'
  set a := ‖tracelessMatrix A‖
  set H := A.trace
  set T3 := (tracelessMatrix A * tracelessMatrix A * tracelessMatrix A).trace
  have hnorm : ‖A‖ ^ 2 = a ^ 2 + H ^ 2 / (n : ℝ) :=
    frobenius_norm_sq_eq_tracelessMatrix_add hn A
  have h_step1 : tracelessReaction 0 h₀ A ≤
      2 * (a ^ 2 + H ^ 2 / (n : ℝ)) * a ^ 2 + 2 * h₀ * a ^ 3 -
        (4 / (n : ℝ)) * h₀ * H * a ^ 2 := by
    have hdef : tracelessReaction 0 h₀ A =
        2 * (a ^ 2 + H ^ 2 / (n : ℝ)) * a ^ 2 - 2 * h₀ * T3 -
          (4 / (n : ℝ)) * h₀ * H * a ^ 2 := by
      rw [tracelessReaction_def, hnorm]
      change 2 * (a ^ 2 + H ^ 2 / (n : ℝ)) * a ^ 2 -
          2 * h₀ * (T3 + 2 / (n : ℝ) * H * a ^ 2) - 2 * (n : ℝ) * 0 * a ^ 2 = _
      ring
    have hmul := mul_le_mul_of_nonneg_left (neg_trace_cube_tracelessMatrix_le A)
      (show (0 : ℝ) ≤ 2 * h₀ by linarith)
    linarith
  have h_cubic : 2 * h₀ * a ^ 3 ≤ 2 * H * a ^ 3 + 2 * |h₀ - H| * a ^ 3 := by
    have : h₀ ≤ H + |h₀ - H| := by linarith [le_abs_self (h₀ - H)]
    have ha3 : 0 ≤ 2 * a ^ 3 := by positivity
    nlinarith
  have h_young1 : 2 * H * a ^ 3 ≤
      (1 / (2 * (n : ℝ))) * H ^ 2 * a ^ 2 + 2 * (n : ℝ) * a ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_right
      (young_sq_bound (α := 1 / (2 * (n : ℝ))) (x := H) (y := a) (by positivity)) (sq_nonneg a)
    have hrhs : (1 / (2 * (n : ℝ)) * H ^ 2 + 1 / (1 / (2 * (n : ℝ))) * a ^ 2) * a ^ 2 =
        (1 / (2 * (n : ℝ))) * H ^ 2 * a ^ 2 + 2 * (n : ℝ) * a ^ 4 := by field_simp [hn']
    have hlhs : 2 * H * a * a ^ 2 = 2 * H * a ^ 3 := by ring
    linarith
  have h_young2 : (4 / (n : ℝ)) * (H - h₀) * H * a ^ 2 ≤
      (1 / (2 * (n : ℝ))) * H ^ 2 * a ^ 2 + (8 / (n : ℝ)) * (H - h₀) ^ 2 * a ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right
      (young_sq_bound (α := 1 / 2) (x := H) (y := 2 * (H - h₀)) (by positivity))
      (show 0 ≤ a ^ 2 / (n : ℝ) by positivity)
    have hlhs : 2 * H * (2 * (H - h₀)) * (a ^ 2 / (n : ℝ)) =
        (4 / (n : ℝ)) * (H - h₀) * H * a ^ 2 := by field_simp [hn']; ring
    have hrhs : (1 / 2 * H ^ 2 + 1 / (1 / 2 : ℝ) * (2 * (H - h₀)) ^ 2) * (a ^ 2 / (n : ℝ)) =
        (1 / (2 * (n : ℝ))) * H ^ 2 * a ^ 2 + (8 / (n : ℝ)) * (H - h₀) ^ 2 * a ^ 2 := by
      field_simp [hn']; ring
    linarith
  have h_decomp : 2 * (a ^ 2 + H ^ 2 / (n : ℝ)) * a ^ 2 - (4 / (n : ℝ)) * h₀ * H * a ^ 2 =
      2 * a ^ 4 - (2 / (n : ℝ)) * H ^ 2 * a ^ 2 + (4 / (n : ℝ)) * (H - h₀) * H * a ^ 2 := by
    field_simp [hn']; ring
  have h_comb :
      2 * a ^ 4 - (2 / (n : ℝ)) * H ^ 2 * a ^ 2 +
          ((1 / (2 * (n : ℝ))) * H ^ 2 * a ^ 2 + (8 / (n : ℝ)) * (H - h₀) ^ 2 * a ^ 2) +
          ((1 / (2 * (n : ℝ))) * H ^ 2 * a ^ 2 + 2 * (n : ℝ) * a ^ 4) +
          2 * |h₀ - H| * a ^ 3 =
        -(1 / (n : ℝ)) * H ^ 2 * a ^ 2 + (2 * (n : ℝ) + 2) * a ^ 4 +
          2 * |h₀ - H| * a ^ 3 + (8 / (n : ℝ)) * (H - h₀) ^ 2 * a ^ 2 := by
    field_simp [hn']; ring
  linarith

/-- Non-negative curvature ($c \ge 0$) pinching bound on the traceless reaction term:
if $H = \mathrm{tr}(A) \ge \gamma > 0$, $\|\mathring{A}\| \le \varepsilon \le 1$, and
$(H - h_0)^2 \le \varepsilon$, then
$R_{c, h_0}(A) \le -\bigl(\frac{\gamma^2}{n} - C_n \varepsilon\bigr)\|\mathring{A}\|^2$. -/
theorem tracelessReaction_le_neg_of_nonneg_curvature (hn : n ≠ 0) {c h₀ γ ε : ℝ}
    (hc : 0 ≤ c) (hh₀ : 0 ≤ h₀) (hγ : 0 < γ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hH : γ ≤ A.trace)
    (ha : ‖tracelessMatrix A‖ ≤ ε) (hdiff : (A.trace - h₀) ^ 2 ≤ ε) (hε1 : ε ≤ 1) :
    tracelessReaction c h₀ A ≤
      -(γ ^ 2 / (n : ℝ) - tracelessPinchingConst n * ε) * ‖tracelessMatrix A‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  set a := ‖tracelessMatrix A‖
  set H := A.trace
  have h_curv : tracelessReaction c h₀ A ≤ tracelessReaction 0 h₀ A :=
    tracelessReaction_mono_curvature hc A
  have h_quad := tracelessReaction_le_quadratic hn hh₀ A
  have h_neg_term : -(1 / (n : ℝ)) * H ^ 2 * a ^ 2 ≤ -(γ ^ 2 / (n : ℝ)) * a ^ 2 := by
    have : γ ^ 2 / (n : ℝ) ≤ (1 / (n : ℝ)) * H ^ 2 := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hH) hn_pos.le
    nlinarith [sq_nonneg a]
  obtain ⟨h_a2_le, h_t2⟩ := error_terms_bound (norm_nonneg _) ha hdiff hε1
  have h_t1 : (2 * (n : ℝ) + 2) * a ^ 4 ≤ (2 * (n : ℝ) + 2) * ε * a ^ 2 := by
    have : 0 ≤ (2 * (n : ℝ) + 2) * a ^ 2 := by positivity
    nlinarith [show (2 * (n : ℝ) + 2) * a ^ 4 = ((2 * (n : ℝ) + 2) * a ^ 2) * a ^ 2 by ring]
  have h_t3 : (8 / (n : ℝ)) * (H - h₀) ^ 2 * a ^ 2 ≤ (8 / (n : ℝ)) * ε * a ^ 2 := by
    have : 0 ≤ (8 / (n : ℝ)) * a ^ 2 := by positivity
    nlinarith
  rw [tracelessPinchingConst_def]
  linarith

/-- Mean curvature $H(R) = n \coth R = \frac{n \cosh R}{\sinh R}$ of a geodesic sphere of radius
$R$ in hyperbolic space $\mathbb{H}^{n+1}$. -/
def hyperbolicSphereMeanCurvature (n : ℕ) (R : ℝ) : ℝ :=
  (n : ℝ) * Real.cosh R / Real.sinh R

/-- Definitional expansion of `hyperbolicSphereMeanCurvature`. -/
theorem hyperbolicSphereMeanCurvature_def (n : ℕ) (R : ℝ) :
    hyperbolicSphereMeanCurvature n R = (n : ℝ) * Real.cosh R / Real.sinh R := by
  rfl

/-- Every geodesic sphere of positive radius $R > 0$ in $\mathbb{H}^{n+1}$ ($n \neq 0$) has mean
curvature strictly exceeding the horosphere threshold $n$. -/
theorem natCast_lt_hyperbolicSphereMeanCurvature (hn : n ≠ 0) {R : ℝ} (hR : 0 < R) :
    (n : ℝ) < hyperbolicSphereMeanCurvature n R := by
  rw [hyperbolicSphereMeanCurvature_def, lt_div_iff₀ (Real.sinh_pos_iff.mpr hR)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hlt : Real.sinh R < Real.cosh R := by
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-R)]
  nlinarith

/-- Hyperbolic reaction lower bound: if $H = \mathrm{tr}(A) \ge n + \gamma$ with $\gamma > 0$ and
$n \neq 0$, then $\frac{\gamma^2}{n} + 2\gamma \le \frac{H^2}{n} - n$. -/
theorem hyperbolic_reaction_lower_bound (hn : n ≠ 0) {γ : ℝ} (hγ : 0 < γ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hH : γ + (n : ℝ) ≤ A.trace) :
    γ ^ 2 / (n : ℝ) + 2 * γ ≤ A.trace ^ 2 / (n : ℝ) - (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hdiv : (γ + (n : ℝ)) ^ 2 / (n : ℝ) ≤ A.trace ^ 2 / (n : ℝ) :=
    div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
  have hid : (γ + (n : ℝ)) ^ 2 / (n : ℝ) - (n : ℝ) = γ ^ 2 / (n : ℝ) + 2 * γ := by
    field_simp [hn_pos.ne']; ring
  linarith

/-- Hyperbolic Frobenius-norm lower bound: if $H = \mathrm{tr}(A) \ge n + \gamma$ with $\gamma > 0$
and $n \neq 0$, then $\|\mathring{A}\|^2 + \frac{\gamma^2}{n} + 2\gamma \le \|A\|^2 - n$. -/
theorem hyperbolic_frobenius_norm_sq_lower_bound (hn : n ≠ 0) {γ : ℝ} (hγ : 0 < γ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hH : γ + (n : ℝ) ≤ A.trace) :
    ‖tracelessMatrix A‖ ^ 2 + γ ^ 2 / (n : ℝ) + 2 * γ ≤ ‖A‖ ^ 2 - (n : ℝ) := by
  rw [frobenius_norm_sq_eq_tracelessMatrix_add hn A]
  linarith [hyperbolic_reaction_lower_bound hn hγ hH]

/-- Sharp $H_{\max}$-independent hyperbolic pinching constant for dimension $n$ and horosphere gap
$\gamma > 0$, constructed via the Young weight
$\delta = \frac{\gamma^2 + 2n\gamma}{2n(\gamma + n)^2}$. -/
def hyperbolicPinchingConst (n : ℕ) (γ : ℝ) : ℝ :=
  4 + 2 * (n : ℝ) * (γ + (n : ℝ)) ^ 2 / (γ ^ 2 + 2 * (n : ℝ) * γ) +
    8 * (γ + (n : ℝ)) ^ 2 / ((n : ℝ) * (γ ^ 2 + 2 * (n : ℝ) * γ))

/-- Definitional expansion of `hyperbolicPinchingConst`. -/
theorem hyperbolicPinchingConst_def (n : ℕ) (γ : ℝ) :
    hyperbolicPinchingConst n γ =
      4 + 2 * (n : ℝ) * (γ + (n : ℝ)) ^ 2 / (γ ^ 2 + 2 * (n : ℝ) * γ) +
        8 * (γ + (n : ℝ)) ^ 2 / ((n : ℝ) * (γ ^ 2 + 2 * (n : ℝ) * γ)) := by
  rfl

/-- The hyperbolic pinching constant `hyperbolicPinchingConst n γ` is strictly positive for
$\gamma > 0$. -/
theorem hyperbolicPinchingConst_pos (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    0 < hyperbolicPinchingConst n γ := by
  rw [hyperbolicPinchingConst_def]
  have h1 : 0 ≤ 2 * (n : ℝ) * (γ + (n : ℝ)) ^ 2 / (γ ^ 2 + 2 * (n : ℝ) * γ) := by positivity
  have h2 : 0 ≤ 8 * (γ + (n : ℝ)) ^ 2 / ((n : ℝ) * (γ ^ 2 + 2 * (n : ℝ) * γ)) := by positivity
  linarith

private lemma hyperbolic_margin_and_drift {r γ H : ℝ} (hr : 0 < r) (hγ : 0 < γ)
    (hH : γ + r ≤ H) :
    let δ : ℝ := (γ ^ 2 + 2 * r * γ) / (2 * r * (γ + r) ^ 2)
    4 * δ * H ^ 2 ≤ (2 / r) * H ^ 2 - 2 * r ∧ γ ^ 2 / r + 2 * γ ≤ 2 * δ * H ^ 2 := by
  intro δ
  have hgn_pos : 0 < γ + r := by linarith
  have hsq : (γ + r) ^ 2 ≤ H ^ 2 := by nlinarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  constructor
  · have h1 : 2 * r ≤ 2 * r / (γ + r) ^ 2 * H ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * r / (γ + r) ^ 2 by positivity)
      have hsimp : 2 * r / (γ + r) ^ 2 * (γ + r) ^ 2 = 2 * r := by field_simp [hgn_pos.ne']
      linarith
    have h2 : 4 * δ * H ^ 2 = (2 / r) * H ^ 2 - 2 * r / (γ + r) ^ 2 * H ^ 2 := by
      dsimp only [δ]; field_simp [hr.ne', hgn_pos.ne']; ring
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * δ by positivity)
    have h2 : 2 * δ * (γ + r) ^ 2 = γ ^ 2 / r + 2 * γ := by
      dsimp only [δ]; field_simp [hr.ne', hgn_pos.ne']
    linarith

private lemma hyperbolic_scalar_pinching {r h₀ γ ε H a : ℝ} (hr : 0 < r) (hγ : 0 < γ)
    (hH : γ + r ≤ H) (ha0 : 0 ≤ a) (ha : a ≤ ε) (hdiff : (H - h₀) ^ 2 ≤ ε) (hε1 : ε ≤ 1) :
    2 * a ^ 4 + (2 * r - (2 / r) * H ^ 2) * a ^ 2 +
        2 * h₀ * a ^ 3 + (4 / r) * (H - h₀) * H * a ^ 2 ≤
      -((γ ^ 2 / r + 2 * γ) -
          (4 + 2 * r * (γ + r) ^ 2 / (γ ^ 2 + 2 * r * γ) +
            8 * (γ + r) ^ 2 / (r * (γ ^ 2 + 2 * r * γ))) * ε) * a ^ 2 := by
  set δ : ℝ := (γ ^ 2 + 2 * r * γ) / (2 * r * (γ + r) ^ 2)
  have hgn_pos : 0 < γ + r := by linarith
  have hden_pos : 0 < γ ^ 2 + 2 * r * γ := by positivity
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨h_margin, h_drift⟩ := hyperbolic_margin_and_drift hr hγ hH
  have h_cubic : 2 * h₀ * a ^ 3 ≤ 2 * H * a ^ 3 + 2 * |h₀ - H| * a ^ 3 := by
    have : h₀ ≤ H + |h₀ - H| := by linarith [le_abs_self (h₀ - H)]
    have ha3 : 0 ≤ 2 * a ^ 3 := by positivity
    nlinarith
  have h_young1 : 2 * H * a ^ 3 ≤ δ * H ^ 2 * a ^ 2 + (1 / δ) * a ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_right
      (young_sq_bound (α := δ) (x := H) (y := a) hδ_pos) (sq_nonneg a)
    nlinarith
  have h_young2 : (4 / r) * (H - h₀) * H * a ^ 2 ≤
      δ * H ^ 2 * a ^ 2 + (4 / (r ^ 2 * δ)) * (H - h₀) ^ 2 * a ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right
      (young_sq_bound (α := δ) (x := H) (y := (2 / r) * (H - h₀)) hδ_pos) (sq_nonneg a)
    have hlhs : 2 * H * ((2 / r) * (H - h₀)) * a ^ 2 = (4 / r) * (H - h₀) * H * a ^ 2 := by ring
    have hrhs : (δ * H ^ 2 + 1 / δ * ((2 / r) * (H - h₀)) ^ 2) * a ^ 2 =
        δ * H ^ 2 * a ^ 2 + (4 / (r ^ 2 * δ)) * (H - h₀) ^ 2 * a ^ 2 := by
      field_simp [hr.ne', hδ_pos.ne']; ring
    linarith
  obtain ⟨h_a2_le, h_e2⟩ := error_terms_bound ha0 ha hdiff hε1
  have h_e1 : (2 + 1 / δ) * a ^ 4 ≤ (2 + 1 / δ) * ε * a ^ 2 := by
    have : 0 ≤ (2 + 1 / δ) * a ^ 2 := by positivity
    nlinarith [show (2 + 1 / δ) * a ^ 4 = ((2 + 1 / δ) * a ^ 2) * a ^ 2 by ring]
  have h_e3 : (4 / (r ^ 2 * δ)) * (H - h₀) ^ 2 * a ^ 2 ≤ (4 / (r ^ 2 * δ)) * ε * a ^ 2 := by
    have : 0 ≤ (4 / (r ^ 2 * δ)) * a ^ 2 := by positivity
    nlinarith
  have h_const_eq :
      2 + 1 / δ + 2 + 4 / (r ^ 2 * δ) =
        4 + 2 * r * (γ + r) ^ 2 / (γ ^ 2 + 2 * r * γ) +
          8 * (γ + r) ^ 2 / (r * (γ ^ 2 + 2 * r * γ)) := by
    dsimp only [δ]; field_simp [hr.ne', hden_pos.ne', hgn_pos.ne']; ring
  have h_drift_mul : -2 * δ * H ^ 2 * a ^ 2 ≤ -(γ ^ 2 / r + 2 * γ) * a ^ 2 := by
    nlinarith [sq_nonneg a]
  have h_margin_mul : (2 * r - (2 / r) * H ^ 2) * a ^ 2 ≤ -4 * δ * H ^ 2 * a ^ 2 := by
    nlinarith [sq_nonneg a]
  rw [← h_const_eq]
  linarith

/-- Hyperbolic ($c = -1$) pinching bound on the traceless reaction term, completely independent of
any upper bound on $H = \mathrm{tr}(A)$: if $H \ge n + \gamma$ with $\gamma > 0$, $n \neq 0$,
$h_0 \ge 0$, $\|\mathring{A}\| \le \varepsilon \le 1$, and $(H - h_0)^2 \le \varepsilon$, then
$R_{-1, h_0}(A) \le -\bigl(\frac{\gamma^2}{n} + 2\gamma
- C_{\mathrm{hyp}}(n,\gamma)\,\varepsilon\bigr)\|\mathring{A}\|^2$. -/
theorem tracelessReaction_le_neg_hyperbolic (hn : n ≠ 0) {h₀ γ ε : ℝ}
    (hh₀ : 0 ≤ h₀) (hγ : 0 < γ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hH : γ + (n : ℝ) ≤ A.trace)
    (ha : ‖tracelessMatrix A‖ ≤ ε) (hdiff : (A.trace - h₀) ^ 2 ≤ ε) (hε1 : ε ≤ 1) :
    tracelessReaction (-1) h₀ A ≤
      -((γ ^ 2 / (n : ℝ) + 2 * γ) - hyperbolicPinchingConst n γ * ε) *
        ‖tracelessMatrix A‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  set a := ‖tracelessMatrix A‖
  set H := A.trace
  set T3 := (tracelessMatrix A * tracelessMatrix A * tracelessMatrix A).trace
  have h_step1 : tracelessReaction (-1) h₀ A ≤
      2 * a ^ 4 + (2 * (n : ℝ) - (2 / (n : ℝ)) * H ^ 2) * a ^ 2 +
        2 * h₀ * a ^ 3 + (4 / (n : ℝ)) * (H - h₀) * H * a ^ 2 := by
    have hdef : tracelessReaction (-1) h₀ A =
        2 * a ^ 4 + (2 * (n : ℝ) - (2 / (n : ℝ)) * H ^ 2) * a ^ 2 - 2 * h₀ * T3 +
          (4 / (n : ℝ)) * (H - h₀) * H * a ^ 2 := by
      rw [tracelessReaction_def, frobenius_norm_sq_eq_tracelessMatrix_add hn A]
      change 2 * (a ^ 2 + H ^ 2 / (n : ℝ)) * a ^ 2 -
          2 * h₀ * (T3 + 2 / (n : ℝ) * H * a ^ 2) - 2 * (n : ℝ) * (-1) * a ^ 2 = _
      field_simp [hn_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left (neg_trace_cube_tracelessMatrix_le A)
      (show (0 : ℝ) ≤ 2 * h₀ by linarith)
    linarith
  rw [hyperbolicPinchingConst_def]
  exact h_step1.trans (hyperbolic_scalar_pinching hn_pos hγ hH (norm_nonneg _) ha hdiff hε1)

end SpaceFormPinching

/-! ### Elementary Symmetric Curvature Functions and McCoy Mixed Volumes -/

section ElementarySymmetric

variable {n : ℕ}

/-- The $l$-th elementary symmetric curvature function
$E_l(\kappa) = \sum_{|S| = l} \prod_{i \in S} \kappa_i$ of principal curvatures
$\kappa : \mathrm{Fin}\,n \to \mathbb{R}$. -/
def elemSymmCurv (l : ℕ) (κ : Fin n → ℝ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard l, ∏ i ∈ s, κ i

/-- Definitional expansion of `elemSymmCurv`. -/
theorem elemSymmCurv_def (l : ℕ) (κ : Fin n → ℝ) :
    elemSymmCurv l κ =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard l, ∏ i ∈ s, κ i := by
  rfl

@[simp, grind =]
theorem elemSymmCurv_zero (κ : Fin n → ℝ) : elemSymmCurv 0 κ = 1 := by
  simp [elemSymmCurv]

@[simp, grind =]
theorem elemSymmCurv_one (κ : Fin n → ℝ) : elemSymmCurv 1 κ = ∑ i : Fin n, κ i := by
  rw [elemSymmCurv_def, Finset.powersetCard_one, Finset.sum_map]; simp

@[simp, grind =]
theorem elemSymmCurv_eq_zero_of_lt {l : ℕ} (hl : n < l) (κ : Fin n → ℝ) :
    elemSymmCurv l κ = 0 := by
  rw [elemSymmCurv_def, Finset.powersetCard_eq_empty.mpr (by simpa using hl), Finset.sum_empty]

/-- On constant unit principal curvatures $\kappa \equiv 1$, the $l$-th elementary symmetric
curvature function equals the binomial coefficient $\binom{n}{l}$. -/
@[simp, grind =]
theorem elemSymmCurv_const_one {l : ℕ} :
    elemSymmCurv l (fun _ : Fin n ↦ (1 : ℝ)) = (Nat.choose n l : ℝ) := by
  rw [elemSymmCurv_def]
  simp only [Finset.prod_const_one, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Newton's quadratic identity $2 E_2(\kappa) = E_1(\kappa)^2 - \sum_i \kappa_i^2$. -/
theorem two_mul_elemSymmCurv_two (κ : Fin n → ℝ) :
    2 * elemSymmCurv 2 κ = elemSymmCurv 1 κ ^ 2 - ∑ i : Fin n, κ i ^ 2 := by
  rw [elemSymmCurv_one, elemSymmCurv_def]
  have hsq : (∑ i : Fin n, κ i) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, κ i * κ j := by
    rw [sq, Finset.sum_mul_sum]
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, κ i * κ j =
      (∑ i : Fin n, κ i ^ 2) +
        ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, κ p.1 * κ p.2 := by
    have hdiag : (Finset.univ : Finset (Fin n)).offDiag =
        (Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2 := by
      ext ⟨i, j⟩; simp [Finset.mem_offDiag]
    rw [hdiag, ← Finset.sum_product']
    have hpart := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)))
      (p := fun p : Fin n × Fin n ↦ p.1 = p.2)
      (f := fun p : Fin n × Fin n ↦ κ p.1 * κ p.2)
    have hdiag_sum :
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 = p.2),
          κ p.1 * κ p.2 = ∑ i : Fin n, κ i ^ 2 := by
      refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h₁ h₂
        exact Prod.ext heq (h₁.symm.trans (heq.trans h₂))
      · intro i _; exact ⟨(i, i), by simp, rfl⟩
      · intro ⟨i, j⟩ h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h
        simp [h, sq]
    linarith
  have hoff : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, κ p.1 * κ p.2 =
      2 * ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ s, κ i := by
    have hpair :
        ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, κ p.1 * κ p.2 =
          ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
            ∑ p ∈ ((Finset.univ : Finset (Fin n)).offDiag.filter
              fun p ↦ ({p.1, p.2} : Finset _) = s), κ p.1 * κ p.2 := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun p hp ↦ ?_) _
      rw [Finset.mem_offDiag] at hp
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hp.2.2⟩
    rw [hpair, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
    have hfilt :
        (Finset.univ : Finset (Fin n)).offDiag.filter
            (fun p ↦ ({p.1, p.2} : Finset _) = {u, v}) = {(u, v), (v, u)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hxy, heq⟩
        have hx : x ∈ ({u, v} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self x {y}
        have hy : y ∈ ({u, v} : Finset (Fin n)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hxy
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨huv, rfl⟩
        · exact ⟨huv.symm, Finset.pair_comm x y⟩
    rw [hfilt, Finset.sum_pair (by intro h; exact huv (congrArg Prod.fst h)),
      Finset.prod_pair huv]
    ring
  linarith

/-- McCoy's mixed volume functional $V_{n-k}$ indexed by $k \in \mathbb{Z}$:
$V_{n+1} = \mathrm{Vol}(\Omega)$ for $k < 0$, and
$V_{n-k} = \bigl((n+1)\binom{n}{k}\bigr)^{-1} \int_M E_k\,d\mu$ for $0 \le k \le n$ (the geometric
domain; for $k > n$, $\binom{n}{k} = 0$ and the expression totalizes to $0$). -/
def mccoyMixedVolume (n : ℕ) (k : ℤ) (enclosedVol : ℝ) (intEk : ℕ → ℝ) : ℝ :=
  if k < 0 then enclosedVol
  else ((n + 1 : ℝ) * (Nat.choose n k.toNat : ℝ))⁻¹ * intEk k.toNat

/-- Definitional expansion of `mccoyMixedVolume`. -/
theorem mccoyMixedVolume_def (n : ℕ) (k : ℤ) (enclosedVol : ℝ) (intEk : ℕ → ℝ) :
    mccoyMixedVolume n k enclosedVol intEk =
      if k < 0 then enclosedVol
      else ((n + 1 : ℝ) * (Nat.choose n k.toNat : ℝ))⁻¹ * intEk k.toNat := by
  rfl

@[simp, grind =]
theorem mccoyMixedVolume_neg_one (n : ℕ) (enclosedVol : ℝ) (intEk : ℕ → ℝ) :
    mccoyMixedVolume n (-1) enclosedVol intEk = enclosedVol := by
  simp [mccoyMixedVolume]

@[simp, grind =]
theorem mccoyMixedVolume_zero (n : ℕ) (enclosedVol : ℝ) (intEk : ℕ → ℝ) :
    mccoyMixedVolume n 0 enclosedVol intEk = (n + 1 : ℝ)⁻¹ * intEk 0 := by
  simp [mccoyMixedVolume]

@[simp, grind =]
theorem mccoyMixedVolume_of_nonneg (n : ℕ) (k : ℕ) (enclosedVol : ℝ) (intEk : ℕ → ℝ) :
    mccoyMixedVolume n (k : ℤ) enclosedVol intEk =
      ((n + 1 : ℝ) * (Nat.choose n k : ℝ))⁻¹ * intEk k := by
  simp [mccoyMixedVolume]

/-- On the geometric domain $0 \le k \le n$, the normalization factor $(n + 1)\binom{n}{k}$ is
strictly positive and recovers the integrated curvature $\int_M E_k\,d\mu$ from
`mccoyMixedVolume`. -/
theorem mccoyMixedVolume_mul_denom_of_le {n k : ℕ} (hk : k ≤ n) (enclosedVol : ℝ)
    (intEk : ℕ → ℝ) :
    ((n + 1 : ℝ) * (Nat.choose n k : ℝ)) * mccoyMixedVolume n (k : ℤ) enclosedVol intEk =
      intEk k := by
  have hpos : (0 : ℝ) < (n + 1 : ℝ) * (Nat.choose n k : ℝ) := by
    have hc : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
    positivity
  rw [mccoyMixedVolume_of_nonneg, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

end ElementarySymmetric

/-! ### Codazzi $(0,3)$-Tensor Gradient Inequality -/

section CodazziGradient

variable {n : ℕ}

/-- A $(0,3)$-tensor $T : \mathrm{Fin}\,n \to M_n(\mathbb{R})$ (representing $\nabla_k A_{ij}$) is
a **Codazzi tensor** if it is symmetric in all three indices: $T_{kij} = T_{kji}$ and
$T_{kij} = T_{jik}$ for all $i, j, k$. -/
def IsCodazziTensor (T : Fin n → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j k, T k i j = T k j i ∧ T k i j = T j i k

@[grind =]
theorem isCodazziTensor_iff (T : Fin n → Matrix (Fin n) (Fin n) ℝ) :
    IsCodazziTensor T ↔ ∀ i j k, T k i j = T k j i ∧ T k i j = T j i k := Iff.rfl

/-- Symmetry of a Codazzi tensor in its last two indices: $T_{kij} = T_{kji}$. -/
theorem IsCodazziTensor.symm_last {T : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hT : IsCodazziTensor T) (i j k : Fin n) : T k i j = T k j i :=
  (hT i j k).1

/-- Symmetry of a Codazzi tensor in its first and third indices: $T_{kij} = T_{jik}$. -/
theorem IsCodazziTensor.symm_first_third {T : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hT : IsCodazziTensor T) (i j k : Fin n) : T k i j = T j i k :=
  (hT i j k).2

/-- Symmetry of a Codazzi tensor in its first and second indices: $T_{kij} = T_{ikj}$. -/
theorem IsCodazziTensor.symm_first_second {T : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hT : IsCodazziTensor T) (i j k : Fin n) : T k i j = T i k j := by
  rw [hT.symm_last i j k, hT.symm_first_third j i k, hT.symm_last j k i]

/-- Positive non-vacuity witness on `Fin 2`: a nonzero Codazzi tensor exists on $\mathbb{R}^2$. -/
theorem exists_isCodazziTensor_fin_two :
    ∃ T : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ, T ≠ 0 ∧ IsCodazziTensor T := by
  refine ⟨fun _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ), ?_, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩
  intro h
  have h0 := congrFun (congrFun (congrFun h 0) 0) 0
  norm_num at h0

/-- Negative non-tautology witness on `Fin 2`: there exists a symmetric $(0,3)$-tensor on
$\mathbb{R}^2$ that fails the Codazzi symmetry. -/
theorem exists_not_isCodazziTensor_fin_two :
    ∃ T : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ k, (T k).IsSymm) ∧ ¬ IsCodazziTensor T := by
  let T : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    if k = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else 0
  refine ⟨T, fun k ↦ by fin_cases k <;> simp [T], fun hT ↦ ?_⟩
  have h := (hT 1 1 0).2
  norm_num [T] at h

/-- The trace gradient vector $(\nabla H)_k = \mathrm{tr}(T_k)$ in `EuclideanSpace ℝ (Fin n)`. -/
def traceGrad (T : Fin n → Matrix (Fin n) (Fin n) ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k ↦ (T k).trace)

/-- Definitional expansion of `traceGrad`. -/
theorem traceGrad_def (T : Fin n → Matrix (Fin n) (Fin n) ℝ) :
    traceGrad T = WithLp.toLp 2 (fun k ↦ (T k).trace) := by
  rfl

@[simp, grind =]
theorem traceGrad_apply (T : Fin n → Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    traceGrad T k = (T k).trace := by
  rfl

/-- The traceless covariant derivative $(\nabla \mathring{A})_k = \mathring{T}_k$. -/
def tracelessGrad (T : Fin n → Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  tracelessMatrix (T k)

/-- Definitional expansion of `tracelessGrad`. -/
theorem tracelessGrad_def (T : Fin n → Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    tracelessGrad T k = tracelessMatrix (T k) := by
  rfl

private theorem norm_sq_traceGrad (T : Fin n → Matrix (Fin n) (Fin n) ℝ) :
    ‖traceGrad T‖ ^ 2 = ∑ k : Fin n, (T k).trace ^ 2 := by
  rw [traceGrad_def, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Orthogonal decomposition of gradient energy:
$\sum_k \|\nabla_k \mathring{A}\|^2 = \sum_k \|\nabla_k A\|^2 - \frac{1}{n} \|\nabla H\|^2$. -/
theorem sum_frobenius_norm_sq_tracelessGrad (hn : n ≠ 0)
    (T : Fin n → Matrix (Fin n) (Fin n) ℝ) :
    ∑ k : Fin n, ‖tracelessGrad T k‖ ^ 2 =
      (∑ k : Fin n, ‖T k‖ ^ 2) - ‖traceGrad T‖ ^ 2 / (n : ℝ) := by
  have hsum : ∑ k : Fin n, ‖T k‖ ^ 2 =
      (∑ k : Fin n, ‖tracelessGrad T k‖ ^ 2) + ∑ k : Fin n, (T k).trace ^ 2 / (n : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tracelessGrad_def]
    exact frobenius_norm_sq_eq_tracelessMatrix_add hn (T k)
  rw [← Finset.sum_div, ← norm_sq_traceGrad] at hsum
  linarith

private lemma codazzi_pointwise_trace_sq (T : Fin n → Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    (T k).trace ^ 2 ≤
      (((n : ℝ) + 2) / 3) * (T k k k ^ 2 + 3 * ∑ i ∈ Finset.univ.erase k, T k i i ^ 2) := by
  have htr : (T k).trace = T k k k + ∑ i ∈ Finset.univ.erase k, T k i i := by
    rw [Matrix.trace]
    exact (Finset.add_sum_erase Finset.univ (fun i ↦ T k i i) (Finset.mem_univ k)).symm
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (Fin.pos k).ne'
  set x := T k k k
  set y := ∑ i ∈ Finset.univ.erase k, T k i i
  set S := ∑ i ∈ Finset.univ.erase k, T k i i ^ 2
  have hcs : y ^ 2 ≤ ((n : ℝ) - 1) * S := by
    have hcs' := _root_.sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase k) (f := fun i ↦ T k i i)
    have hcast : (((Finset.univ : Finset (Fin n)).erase k).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hn1, Nat.cast_one]
    rwa [hcast] at hcs'
  by_cases hn_eq : n = 1
  · subst hn_eq
    have hemp : (Finset.univ : Finset (Fin 1)).erase k = ∅ := by
      ext i; simp [Subsingleton.elim i k]
    have hy0 : y = 0 := by dsimp only [y]; rw [hemp, Finset.sum_empty]
    have hS0 : S = 0 := by dsimp only [S]; rw [hemp, Finset.sum_empty]
    rw [htr, hy0, hS0]; norm_num
  · have hn2 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hident :
        ((n : ℝ) - 1) * (((n : ℝ) + 2) * (x ^ 2 + 3 * S) - 3 * (x + y) ^ 2) =
          (((n : ℝ) - 1) * x - 3 * y) ^ 2 + 3 * ((n : ℝ) + 2) * (((n : ℝ) - 1) * S - y ^ 2) := by
      ring
    have hge : 0 ≤ ((n : ℝ) - 1) * (((n : ℝ) + 2) * (x ^ 2 + 3 * S) - 3 * (x + y) ^ 2) := by
      rw [hident]
      have hSge : 0 ≤ ((n : ℝ) - 1) * S - y ^ 2 := by linarith
      have hn2pos : 0 ≤ 3 * ((n : ℝ) + 2) := by linarith
      nlinarith [sq_nonneg (((n : ℝ) - 1) * x - 3 * y)]
    have hpos_rhs := nonneg_of_mul_nonneg_right hge (by linarith : (0 : ℝ) < (n : ℝ) - 1)
    rw [htr]; linarith

private lemma codazzi_sum_diag_triple_le {T : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hT : IsCodazziTensor T) :
    ∑ k : Fin n, (T k k k ^ 2 + 3 * ∑ i ∈ Finset.univ.erase k, T k i i ^ 2) ≤
      ∑ k : Fin n, ‖T k‖ ^ 2 := by
  simp_rw [frobenius_norm_sq_eq_sum_sq]
  have h_inner : ∀ k : Fin n,
      T k k k ^ 2 + (∑ i ∈ Finset.univ.erase k, T k i i ^ 2) +
          (∑ j ∈ Finset.univ.erase k, T k k j ^ 2) +
          (∑ i ∈ Finset.univ.erase k, T k i k ^ 2) ≤
        ∑ i : Fin n, ∑ j : Fin n, T k i j ^ 2 := by
    intro k
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ∑ j : Fin n, T k i j ^ 2) (Finset.mem_univ k),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ T k k j ^ 2) (Finset.mem_univ k)]
    have hsum_rows :
        ∑ i ∈ Finset.univ.erase k, (T k i i ^ 2 + T k i k ^ 2) ≤
          ∑ i ∈ Finset.univ.erase k, ∑ j : Fin n, T k i j ^ 2 := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, k} : Finset _))
        (fun j _ _ ↦ sq_nonneg (T k i j))
      rwa [Finset.sum_pair (Finset.ne_of_mem_erase hi)] at hle
    rw [Finset.sum_add_distrib] at hsum_rows
    linarith
  have h_sum_inner :
      (∑ k : Fin n, T k k k ^ 2) +
          (∑ k : Fin n, ∑ i ∈ Finset.univ.erase k, T k i i ^ 2) +
          (∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, T k k j ^ 2) +
          (∑ k : Fin n, ∑ i ∈ Finset.univ.erase k, T k i k ^ 2) ≤
        ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, T k i j ^ 2 := by
    simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum fun k _ ↦ h_inner k
  have h_erase_filter : ∀ k : Fin n,
      (Finset.univ : Finset (Fin n)).filter (fun j ↦ j ≠ k) = Finset.univ.erase k := fun k ↦ by
    ext j; simp
  have h_swap1 :
      ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, T k k j ^ 2 =
        ∑ k : Fin n, ∑ i ∈ Finset.univ.erase k, T k i i ^ 2 := by
    have h1 : ∀ k : Fin n, ∑ j ∈ Finset.univ.erase k, T k k j ^ 2 =
        ∑ j : Fin n, if j ≠ k then T j k k ^ 2 else 0 := fun k ↦ by
      rw [← Finset.sum_filter, h_erase_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hT.symm_first_third k j k]
    have h2 : ∀ k : Fin n, ∑ i ∈ Finset.univ.erase k, T k i i ^ 2 =
        ∑ i : Fin n, if i ≠ k then T k i i ^ 2 else 0 := fun k ↦ by
      rw [← Finset.sum_filter, h_erase_filter]
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : j = k <;> simp [hjk, Ne.symm]
  have h_swap2 :
      ∑ k : Fin n, ∑ i ∈ Finset.univ.erase k, T k i k ^ 2 =
        ∑ k : Fin n, ∑ i ∈ Finset.univ.erase k, T k i i ^ 2 := by
    rw [← h_swap1]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hT.symm_last i k k]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- Huisken's Codazzi gradient inequality $3 \|\nabla H\|^2 \le (n + 2) \|\nabla A\|^2$, valid
for every Codazzi $(0,3)$-tensor $T$ in any dimension $n$. -/
theorem three_mul_norm_sq_traceGrad_le {T : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hT : IsCodazziTensor T) :
    3 * ‖traceGrad T‖ ^ 2 ≤ ((n : ℝ) + 2) * ∑ k : Fin n, ‖T k‖ ^ 2 := by
  have h_sum_tr : ‖traceGrad T‖ ^ 2 ≤
      (((n : ℝ) + 2) / 3) *
        ∑ k : Fin n, (T k k k ^ 2 + 3 * ∑ i ∈ Finset.univ.erase k, T k i i ^ 2) := by
    rw [norm_sq_traceGrad, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ codazzi_pointwise_trace_sq T k
  have h_chain := h_sum_tr.trans
    (mul_le_mul_of_nonneg_left (codazzi_sum_diag_triple_le hT) (by positivity))
  linarith

/-- Optimal Codazzi traceless gradient inequality
$\|\nabla H\|^2 \le \frac{n(n+2)}{2(n-1)} \sum_k \|\nabla_k \mathring{A}\|^2$ for every
Codazzi $(0,3)$-tensor $T$ in dimension $n \ge 2$. -/
theorem norm_sq_traceGrad_le_codazzi (hn : 2 ≤ n) {T : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hT : IsCodazziTensor T) :
    ‖traceGrad T‖ ^ 2 ≤
      ((n : ℝ) * ((n : ℝ) + 2) / (2 * ((n : ℝ) - 1))) *
        ∑ k : Fin n, ‖tracelessGrad T k‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcod := three_mul_norm_sq_traceGrad_le hT
  have horth := sum_frobenius_norm_sq_tracelessGrad (by omega) T
  have hA : ∑ k : Fin n, ‖T k‖ ^ 2 =
      (∑ k : Fin n, ‖tracelessGrad T k‖ ^ 2) + ‖traceGrad T‖ ^ 2 / (n : ℝ) := by linarith
  rw [hA] at hcod
  have hmul : (2 * ((n : ℝ) - 1) / (n : ℝ)) * ‖traceGrad T‖ ^ 2 ≤
      ((n : ℝ) + 2) * ∑ k : Fin n, ‖tracelessGrad T k‖ ^ 2 := by
    have h1 : 3 * ‖traceGrad T‖ ^ 2 - ((n : ℝ) + 2) * (‖traceGrad T‖ ^ 2 / (n : ℝ)) =
        (2 * ((n : ℝ) - 1) / (n : ℝ)) * ‖traceGrad T‖ ^ 2 := by field_simp [hn_pos.ne']; ring
    linarith
  have hdiv := (le_div_iff₀' (show 0 < 2 * ((n : ℝ) - 1) / (n : ℝ) by positivity)).mpr hmul
  have hrhs :
      ((n : ℝ) + 2) * (∑ k : Fin n, ‖tracelessGrad T k‖ ^ 2) /
          (2 * ((n : ℝ) - 1) / (n : ℝ)) =
        ((n : ℝ) * ((n : ℝ) + 2) / (2 * ((n : ℝ) - 1))) *
          ∑ k : Fin n, ‖tracelessGrad T k‖ ^ 2 := by
    field_simp [hn_pos.ne', hnm1_pos.ne']
  linarith

end CodazziGradient

end PaperLib.Geometry.GeometricFlow
