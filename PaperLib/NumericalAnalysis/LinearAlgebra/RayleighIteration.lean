/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.NumericalAnalysis.LinearAlgebra.GapBound

/-!
# Generalized Rayleigh Quotients, Shifted Inverse Iteration, and Rayleigh Quotient Iteration

Generalized Rayleigh quotients of real matrix pencils, minimal-residual optimality and symmetric
quadratic accuracy of `Matrix.rayleighQuotient`, power-iteration dominance-ratio scaling, spectral
shift-and-invert transformations, and Parlett's quantitative local cubic convergence theorem for
real symmetric Rayleigh quotient iteration (RQI).

All definitions and theorems in this module are exposed in `namespace Matrix` (and
`Matrix.IsHermitian`, `Matrix.PosDef`) and are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.pencilRayleighQuotient`: generalized Rayleigh quotient
  `(x ⬝ᵥ A *ᵥ x) / (x ⬝ᵥ B *ᵥ x)` of a real matrix pencil `(A, B)`.
* `Matrix.shiftedInverseMatrix`: shifted inverse matrix `(A - scalar n μ)⁻¹`.
* `Matrix.rqiUnnormalizedStep`: unnormalized Rayleigh quotient iteration step
  `(A.shiftedInverseMatrix (A.rayleighQuotient x.ofLp)).toEuclideanLin x`.
* `Matrix.rqiStep`: unit-normalized Rayleigh quotient iteration step
  `‖A.rqiUnnormalizedStep x‖⁻¹ • A.rqiUnnormalizedStep x`.

## Main results

* **Generalized Rayleigh quotient**: `Matrix.pencilRayleighQuotient_smul`,
  `Matrix.pencilRayleighQuotient_add_smul_left`, `Matrix.pencilRayleighQuotient_sub_smul_left`,
  `Matrix.pencilRayleighQuotient_transpose_mul_mul`, `Matrix.pencilRayleighQuotient_le_iff`,
  `Matrix.le_pencilRayleighQuotient_iff`, `Matrix.pencilRayleighQuotient_eq_of_mulVec_eq`,
  `Matrix.PosDef.pencilRayleighQuotient_eq_of_mulVec_eq`,
  `Matrix.pencilRayleighQuotient_swap_eq_inv_of_mulVec_eq`.
* **Minimal-residual optimality & quadratic accuracy**:
  `Matrix.inner_toEuclideanLin_sub_rayleighQuotient_smul`,
  `Matrix.norm_toEuclideanLin_sub_smul_sq`,
  `Matrix.norm_toEuclideanLin_sub_rayleighQuotient_smul_le`,
  `Matrix.isLeast_norm_toEuclideanLin_sub_smul`, `Matrix.norm_toEuclideanLin_sub_smul_eq_iff`,
  `Matrix.IsHermitian.rayleighQuotient_sub_mul_norm_sq_eq`,
  `Matrix.IsHermitian.abs_rayleighQuotient_sub_le_norm_mul_div_sq`,
  `Matrix.IsHermitian.abs_rayleighQuotient_sub_le_norm_mul_sin_vecAngle_sq`.
* **Power iteration & shift-and-invert**: `Matrix.pow_mulVec_of_mulVec_eq_smul`,
  `Matrix.pow_mulVec_add_smul_of_mulVec_eq`, `Matrix.inv_smul_pow_mulVec_add_smul_of_mulVec_eq`,
  `Matrix.norm_inv_smul_pow_toEuclideanLin_sub_le_of_orthonormal`,
  `Matrix.tan_vecAngle_inv_smul_pow_toEuclideanLin_le_of_orthonormal`,
  `Matrix.sub_scalar_mulVec_eq_sub_smul_iff`, `Matrix.shiftedInverseMatrix_mulVec_of_mulVec_eq`,
  `Matrix.shiftedInverseMatrix_toEuclideanLin_of_toEuclideanLin_eq`,
  `Matrix.abs_sub_lt_iff_abs_inv_sub_lt`, `Matrix.rqiUnnormalizedStep_smul`,
  `Matrix.rqiStep_smul_pos`, `Matrix.norm_rqiStep_of_rqiUnnormalizedStep_ne_zero`,
  `Matrix.vecAngle_rqiStep_eq_of_rqiUnnormalizedStep_ne_zero`.
* **Parlett's symmetric RQI cubic convergence & witnesses**:
  `Matrix.IsHermitian.eigengap_sub_abs_le_abs_sub_of_ne`,
  `Matrix.IsHermitian.isUnit_sub_scalar_of_forall_ne_eigenvalues`,
  `Matrix.IsHermitian.isUnit_sub_scalar_rayleighQuotient`,
  `Matrix.IsHermitian.rqiUnnormalizedStep_ne_zero`, `Matrix.IsHermitian.norm_rqiStep_eq_one`,
  `Matrix.IsHermitian.sin_vecAngle_rqiStep_le`, `Matrix.IsHermitian.sin_vecAngle_rqiStep_le_cubic`,
  `Matrix.IsHermitian.sin_vecAngle_rqiStep_le_cubic_of_sin_sq_lt`,
  `Matrix.IsHermitian.exists_rqiStep_contraction_finTwo`,
  `Matrix.exists_pencilRayleighQuotient_ne_of_dotProduct_eq_zero_finTwo`.

## References

* B. N. Parlett, *The Symmetric Eigenvalue Problem*, Classics in Applied Mathematics, Vol. 20,
  SIAM, Philadelphia, PA, 1998. doi:10.1137/1.9781611971163.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2013. doi:10.56021/9781421407944, ISBN 978-1-4214-0794-4.
* L. N. Trefethen and D. Bau III, *Numerical Linear Algebra*, SIAM, Philadelphia, PA, 1997.
  doi:10.1137/1.9780898719574, ISBN 978-0-89871-361-9.
* Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, rev. ed., Classics in Applied
  Mathematics, Vol. 66, SIAM, Philadelphia, PA, 2011. doi:10.1137/1.9781611970739.

## Tags

Rayleigh quotient, Rayleigh quotient iteration, shifted inverse iteration, power iteration,
symmetric matrix, Parlett cubic convergence, generalized eigenvalue problem
-/

public section

open scoped InnerProductSpace

namespace Matrix

private lemma ne_zero_of_norm_eq_one {E : Type*} [NormedAddCommGroup E] {v : E} (hv : ‖v‖ = 1) :
    v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv; exact zero_ne_one hv

private lemma maxPrincipalAngle_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U₁ U₂ V₁ V₂ : Submodule ℝ E} [U₁.HasOrthogonalProjection] [U₂.HasOrthogonalProjection]
    [V₁.HasOrthogonalProjection] [V₂.HasOrthogonalProjection] (hU : U₁ = U₂) (hV : V₁ = V₂) :
    U₁.maxPrincipalAngle V₁ = U₂.maxPrincipalAngle V₂ := by subst hU; subst hV; rfl

private lemma sin_vecAngle_nonneg_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x u : E) : 0 ≤ Real.sin (Submodule.vecAngle ℝ x u) := by
  rw [Submodule.vecAngle_def, Submodule.sin_maxPrincipalAngle]
  exact Submodule.projectionGap_nonneg _ _

private lemma toEuclideanLin_eq_smul_iff_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (v : EuclideanSpace ℝ n) (μ : ℝ) :
    A.toEuclideanLin v = μ • v ↔ A *ᵥ v.ofLp = μ • v.ofLp :=
  ⟨fun hv ↦ by
    simpa only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul]
      using congrArg WithLp.ofLp hv,
   fun hv ↦ by
    ext k
    simpa only [toEuclideanLin, toLpLin_apply, PiLp.toLp_apply, PiLp.smul_apply, Pi.smul_apply]
      using congrFun hv k⟩

private lemma orthonormal_sub_proj_eq_sum_erase {n : Type*} [Fintype n] [DecidableEq n]
    (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (i : n) (x : EuclideanSpace ℝ n) :
    x - ⟪b i, x⟫_ℝ • b i = ∑ j ∈ Finset.univ.erase i, ⟪b j, x⟫_ℝ • b j := by
  conv_lhs => enter [1]; rw [← b.sum_repr' x]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]

/-! ### 1. Generalized Rayleigh Quotient of Real Matrix Pencils -/

section PencilRayleighQuotient
variable {m n : Type*} [Fintype m] [Fintype n]

/-- The generalized Rayleigh quotient `(x ⬝ᵥ A *ᵥ x) / (x ⬝ᵥ B *ᵥ x)` of a real matrix pair `(A, B)`
at `x : n → ℝ` (equal to `0` whenever `x ⬝ᵥ B *ᵥ x = 0`). -/
@[expose]
noncomputable def pencilRayleighQuotient (A B : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  (x ⬝ᵥ A *ᵥ x) / (x ⬝ᵥ B *ᵥ x)

/-- Unfolding lemma for `Matrix.pencilRayleighQuotient`. -/
theorem pencilRayleighQuotient_def (A B : Matrix n n ℝ) (x : n → ℝ) :
    pencilRayleighQuotient A B x = (x ⬝ᵥ A *ᵥ x) / (x ⬝ᵥ B *ᵥ x) := rfl

/-- The generalized Rayleigh quotient at `0` vanishes. -/
@[simp, grind =] theorem pencilRayleighQuotient_zero (A B : Matrix n n ℝ) :
    pencilRayleighQuotient A B 0 = 0 := by simp [pencilRayleighQuotient_def]

/-- The generalized Rayleigh quotient of `(0, B)` vanishes identically. -/
@[simp, grind =] theorem pencilRayleighQuotient_zero_left (B : Matrix n n ℝ) (x : n → ℝ) :
    pencilRayleighQuotient 0 B x = 0 := by simp [pencilRayleighQuotient_def]

/-- The generalized Rayleigh quotient of `(A, 0)` vanishes identically. -/
@[simp, grind =] theorem pencilRayleighQuotient_zero_right (A : Matrix n n ℝ) (x : n → ℝ) :
    pencilRayleighQuotient A 0 x = 0 := by simp [pencilRayleighQuotient_def]

/-- With identity second matrix `1`, `Matrix.pencilRayleighQuotient` reduces to
`Matrix.rayleighQuotient`. -/
@[simp, grind =] theorem pencilRayleighQuotient_one_right [DecidableEq n] (A : Matrix n n ℝ)
    (x : n → ℝ) : pencilRayleighQuotient A 1 x = rayleighQuotient A x := by
  rw [pencilRayleighQuotient_def, rayleighQuotient_def, one_mulVec]

/-- The generalized Rayleigh quotient is invariant under nonzero scalar multiplication of `x`. -/
theorem pencilRayleighQuotient_smul (A B : Matrix n n ℝ) {c : ℝ} (hc : c ≠ 0) (x : n → ℝ) :
    pencilRayleighQuotient A B (c • x) = pencilRayleighQuotient A B x := by
  rw [pencilRayleighQuotient_def, pencilRayleighQuotient_def, mulVec_smul, smul_dotProduct,
    dotProduct_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc]
  exact mul_div_mul_left _ _ (mul_ne_zero hc hc)

/-- Negating `A` negates `Matrix.pencilRayleighQuotient A B x`. -/
@[simp, grind =] theorem pencilRayleighQuotient_neg_left (A B : Matrix n n ℝ) (x : n → ℝ) :
    pencilRayleighQuotient (-A) B x = -pencilRayleighQuotient A B x := by
  simp only [pencilRayleighQuotient_def, neg_mulVec, dotProduct_neg, neg_div]

/-- Negating `B` negates `Matrix.pencilRayleighQuotient A B x`. -/
@[simp, grind =] theorem pencilRayleighQuotient_neg_right (A B : Matrix n n ℝ) (x : n → ℝ) :
    pencilRayleighQuotient A (-B) x = -pencilRayleighQuotient A B x := by
  simp only [pencilRayleighQuotient_def, neg_mulVec, dotProduct_neg, div_neg]

/-- Shifting `A` by `μ • B` translates `pencilRayleighQuotient A B x` by `μ` when
`x ⬝ᵥ B *ᵥ x ≠ 0`. -/
theorem pencilRayleighQuotient_add_smul_left (A B : Matrix n n ℝ) (μ : ℝ) {x : n → ℝ}
    (hx : x ⬝ᵥ B *ᵥ x ≠ 0) :
    pencilRayleighQuotient (A + μ • B) B x = pencilRayleighQuotient A B x + μ := by
  rw [pencilRayleighQuotient_def, pencilRayleighQuotient_def, add_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, add_div, mul_div_cancel_right₀ μ hx]

/-- Subtracting `μ • B` from `A` subtracts `μ` from `pencilRayleighQuotient A B x` when
`x ⬝ᵥ B *ᵥ x ≠ 0`. -/
theorem pencilRayleighQuotient_sub_smul_left (A B : Matrix n n ℝ) (μ : ℝ) {x : n → ℝ}
    (hx : x ⬝ᵥ B *ᵥ x ≠ 0) :
    pencilRayleighQuotient (A - μ • B) B x = pencilRayleighQuotient A B x - μ := by
  rw [sub_eq_add_neg, ← neg_smul, pencilRayleighQuotient_add_smul_left A B (-μ) hx, sub_eq_add_neg]

/-- Simultaneous congruence pullback of `(A, B)` along `P : Matrix n m ℝ`. -/
theorem pencilRayleighQuotient_transpose_mul_mul (A B : Matrix n n ℝ) (P : Matrix n m ℝ)
    (y : m → ℝ) :
    pencilRayleighQuotient (Pᵀ * A * P) (Pᵀ * B * P) y = pencilRayleighQuotient A B (P *ᵥ y) := by
  have hq : ∀ M : Matrix n n ℝ, y ⬝ᵥ (Pᵀ * M * P) *ᵥ y = (P *ᵥ y) ⬝ᵥ M *ᵥ (P *ᵥ y) := fun M ↦ by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [pencilRayleighQuotient_def, pencilRayleighQuotient_def, hq A, hq B]

/-- Upper-bound equivalence for `Matrix.pencilRayleighQuotient` when `0 < x ⬝ᵥ B *ᵥ x`. -/
theorem pencilRayleighQuotient_le_iff {A B : Matrix n n ℝ} {x : n → ℝ} (hx : 0 < x ⬝ᵥ B *ᵥ x)
    {c : ℝ} : pencilRayleighQuotient A B x ≤ c ↔ x ⬝ᵥ A *ᵥ x ≤ c * (x ⬝ᵥ B *ᵥ x) := by
  rw [pencilRayleighQuotient_def, div_le_iff₀ hx]

/-- Lower-bound equivalence for `Matrix.pencilRayleighQuotient` when `0 < x ⬝ᵥ B *ᵥ x`. -/
theorem le_pencilRayleighQuotient_iff {A B : Matrix n n ℝ} {x : n → ℝ} (hx : 0 < x ⬝ᵥ B *ᵥ x)
    {c : ℝ} : c ≤ pencilRayleighQuotient A B x ↔ c * (x ⬝ᵥ B *ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
  rw [pencilRayleighQuotient_def, le_div_iff₀ hx]

/-- If `A *ᵥ x = μ • (B *ᵥ x)` and `x ⬝ᵥ B *ᵥ x ≠ 0`, then `pencilRayleighQuotient A B x = μ`. -/
theorem pencilRayleighQuotient_eq_of_mulVec_eq {A B : Matrix n n ℝ} {x : n → ℝ} {μ : ℝ}
    (heig : A *ᵥ x = μ • (B *ᵥ x)) (hBx : x ⬝ᵥ B *ᵥ x ≠ 0) :
    pencilRayleighQuotient A B x = μ := by
  rw [pencilRayleighQuotient_def, heig, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ μ hBx]

/-- If `B.PosDef`, `x ≠ 0`, and `A *ᵥ x = μ • (B *ᵥ x)`, then `pencilRayleighQuotient A B x = μ`. -/
theorem PosDef.pencilRayleighQuotient_eq_of_mulVec_eq {A B : Matrix n n ℝ} (hB : B.PosDef)
    {x : n → ℝ} (hx : x ≠ 0) {μ : ℝ} (heig : A *ᵥ x = μ • (B *ᵥ x)) :
    pencilRayleighQuotient A B x = μ := by
  have hpos : 0 < x ⬝ᵥ B *ᵥ x := by simpa only [star_trivial] using hB.dotProduct_mulVec_pos hx
  exact Matrix.pencilRayleighQuotient_eq_of_mulVec_eq heig hpos.ne'

/-- If `A *ᵥ x = μ • (B *ᵥ x)` with `μ ≠ 0` and `x ⬝ᵥ B *ᵥ x ≠ 0`, then swapping `(A, B)` yields
`pencilRayleighQuotient B A x = μ⁻¹`. -/
theorem pencilRayleighQuotient_swap_eq_inv_of_mulVec_eq {A B : Matrix n n ℝ} {x : n → ℝ} {μ : ℝ}
    (heig : A *ᵥ x = μ • (B *ᵥ x)) (hμ : μ ≠ 0) (hBx : x ⬝ᵥ B *ᵥ x ≠ 0) :
    pencilRayleighQuotient B A x = μ⁻¹ := by
  rw [pencilRayleighQuotient_def, heig, dotProduct_smul, smul_eq_mul]; field_simp [hμ, hBx]

end PencilRayleighQuotient

/-! ### 2. Minimal-Residual Optimality and Symmetric Quadratic Accuracy of `rayleighQuotient` -/

section MinimalResidualAndAccuracy
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma inner_toEuclideanLin_eq_rayleighQuotient_mul_norm_sq (A : Matrix n n ℝ)
    {x : EuclideanSpace ℝ n} (hx : x ≠ 0) :
    ⟪x, A.toEuclideanLin x⟫_ℝ = A.rayleighQuotient x.ofLp * ‖x‖ ^ 2 := by
  rw [rayleighQuotient_eq_re_inner_div_sq_norm, RCLike.re_to_real, real_inner_comm,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]

/-- Galerkin orthogonality of the Rayleigh residual `A.toEuclideanLin x - R_A(x) • x`. -/
theorem inner_toEuclideanLin_sub_rayleighQuotient_smul (A : Matrix n n ℝ)
    (x : EuclideanSpace ℝ n) :
    ⟪x, A.toEuclideanLin x - (A.rayleighQuotient x.ofLp) • x⟫_ℝ = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      inner_toEuclideanLin_eq_rayleighQuotient_mul_norm_sq A hx, sub_self]

/-- **Exact Pythagorean residual decomposition for `Matrix.rayleighQuotient`**:
`‖A x - μ x‖ ^ 2 = ‖A x - R_A(x) x‖ ^ 2 + (R_A(x) - μ) ^ 2 * ‖x‖ ^ 2`. -/
theorem norm_toEuclideanLin_sub_smul_sq (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) (μ : ℝ) :
    ‖A.toEuclideanLin x - μ • x‖ ^ 2 =
      ‖A.toEuclideanLin x - (A.rayleighQuotient x.ofLp) • x‖ ^ 2 +
        (A.rayleighQuotient x.ofLp - μ) ^ 2 * ‖x‖ ^ 2 := by
  set r : EuclideanSpace ℝ n := A.toEuclideanLin x - (A.rayleighQuotient x.ofLp) • x
  set d : EuclideanSpace ℝ n := (A.rayleighQuotient x.ofLp - μ) • x
  have hsplit : A.toEuclideanLin x - μ • x = r + d := by dsimp only [r, d]; rw [sub_smul]; abel
  have horth : ⟪r, d⟫_ℝ = 0 := by
    dsimp only [d]
    rw [inner_smul_right, real_inner_comm, inner_toEuclideanLin_sub_rayleighQuotient_smul, mul_zero]
  have hd : ‖d‖ ^ 2 = (A.rayleighQuotient x.ofLp - μ) ^ 2 * ‖x‖ ^ 2 := by
    dsimp only [d]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) r d horth,
    ← sq, ← sq ‖d‖, hd]

/-- `A.rayleighQuotient x.ofLp` minimizes `‖A.toEuclideanLin x - μ • x‖` over all `μ : ℝ`. -/
theorem norm_toEuclideanLin_sub_rayleighQuotient_smul_le (A : Matrix n n ℝ)
    (x : EuclideanSpace ℝ n) (μ : ℝ) :
    ‖A.toEuclideanLin x - (A.rayleighQuotient x.ofLp) • x‖ ≤ ‖A.toEuclideanLin x - μ • x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toEuclideanLin_sub_smul_sq A x μ]
  linarith [mul_nonneg (sq_nonneg (A.rayleighQuotient x.ofLp - μ)) (sq_nonneg ‖x‖)]

/-- Variational `IsLeast` characterization of the Rayleigh residual norm over `μ : ℝ`. -/
theorem isLeast_norm_toEuclideanLin_sub_smul (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    IsLeast (Set.range fun μ : ℝ ↦ ‖A.toEuclideanLin x - μ • x‖)
      ‖A.toEuclideanLin x - (A.rayleighQuotient x.ofLp) • x‖ :=
  ⟨⟨A.rayleighQuotient x.ofLp, rfl⟩, by
    rintro _ ⟨μ, rfl⟩; exact norm_toEuclideanLin_sub_rayleighQuotient_smul_le A x μ⟩

/-- Uniqueness of the Rayleigh residual minimizer when `x ≠ 0`. -/
theorem norm_toEuclideanLin_sub_smul_eq_iff (A : Matrix n n ℝ) {x : EuclideanSpace ℝ n}
    (hx : x ≠ 0) (μ : ℝ) :
    ‖A.toEuclideanLin x - μ • x‖ = ‖A.toEuclideanLin x - (A.rayleighQuotient x.ofLp) • x‖ ↔
      μ = A.rayleighQuotient x.ofLp := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hsq := congrArg (· ^ 2) heq; rw [norm_toEuclideanLin_sub_smul_sq A x μ] at hsq
  have hmul : (A.rayleighQuotient x.ofLp - μ) ^ 2 * ‖x‖ ^ 2 = 0 := by linarith
  linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_right
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)))]

private lemma sin_vecAngle_eq_of_decomp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v w x : E} {c : ℝ} (hv : v ≠ 0) (hx : x ≠ 0) (hx_eq : x = c • v + w) (hvw : ⟪v, w⟫_ℝ = 0) :
    Real.sin (Submodule.vecAngle ℝ x v) = ‖w‖ / ‖x‖ := by
  have hcv : (Submodule.span ℝ {v}).starProjection (c • v) = c • v :=
    Submodule.starProjection_eq_self_iff.mpr
      (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton v)))
  have hw0 : (Submodule.span ℝ {v}).starProjection w = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hvw)
  rw [Submodule.sin_vecAngle_eq ℝ hx hv, hx_eq, map_add, hcv, hw0, add_zero, add_sub_cancel_left,
    ← hx_eq]

/-- **Exact quadratic error identity for symmetric Rayleigh quotients**: for `A.IsHermitian`,
`A.toEuclideanLin v = μ • v`, and `x = c • v + w` (`x ≠ 0`),
`(A.rayleighQuotient x.ofLp - μ) * ‖x‖ ^ 2 = ⟪w, (A.toEuclideanLin - μ • LinearMap.id) w⟫_ℝ`. -/
theorem IsHermitian.rayleighQuotient_sub_mul_norm_sq_eq {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {v w x : EuclideanSpace ℝ n} {μ c : ℝ} (hv : A.toEuclideanLin v = μ • v)
    (hx_eq : x = c • v + w) (hx : x ≠ 0) :
    (A.rayleighQuotient x.ofLp - μ) * ‖x‖ ^ 2 =
      ⟪w, (A.toEuclideanLin - μ • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ n)) w⟫_ℝ := by
  have hsymm : A.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  set L : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n :=
    A.toEuclideanLin - μ • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ n)
  have hLv : L v = 0 := by simp [L, hv]
  have hLx : L x = L w := by rw [hx_eq, map_add, map_smul, hLv, smul_zero, zero_add]
  have hvLw : ⟪v, L w⟫_ℝ = 0 := by
    have hsymmL : ⟪v, L w⟫_ℝ = ⟪L v, w⟫_ℝ := by
      dsimp only [L]
      rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_right, inner_sub_left,
        LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply,
        inner_smul_right, inner_smul_left, RCLike.conj_to_real, hsymm v w]
    rw [hsymmL, hLv, inner_zero_left]
  calc
    (A.rayleighQuotient x.ofLp - μ) * ‖x‖ ^ 2
        = ⟪x, A.toEuclideanLin x⟫_ℝ - μ * ⟪x, x⟫_ℝ := by
            rw [sub_mul, inner_toEuclideanLin_eq_rayleighQuotient_mul_norm_sq A hx,
              real_inner_self_eq_norm_sq]
    _ = ⟪x, L x⟫_ℝ := by
          dsimp only [L]
          rw [LinearMap.sub_apply, inner_sub_right, LinearMap.smul_apply, LinearMap.id_apply,
            inner_smul_right]
    _ = ⟪c • v + w, L w⟫_ℝ := by rw [← hx_eq, hLx]
    _ = ⟪w, L w⟫_ℝ := by rw [inner_add_left, real_inner_smul_left, hvLw, mul_zero, zero_add]

/-- **Quadratic error bound for symmetric Rayleigh quotients**: for `A.IsHermitian`,
`A.toEuclideanLin v = μ • v`, and `x = c • v + w` (`x ≠ 0`),
`|A.rayleighQuotient x.ofLp - μ| ≤ ‖A - μ I‖_{2 → 2} * (‖w‖ / ‖x‖) ^ 2`. -/
theorem IsHermitian.abs_rayleighQuotient_sub_le_norm_mul_div_sq {A : Matrix n n ℝ}
    (hA : A.IsHermitian) {v w x : EuclideanSpace ℝ n} {μ c : ℝ}
    (hv : A.toEuclideanLin v = μ • v) (hx_eq : x = c • v + w) (hx : x ≠ 0) :
    |A.rayleighQuotient x.ofLp - μ| ≤
      ‖A.toEuclideanLin.toContinuousLinearMap -
          μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n)‖ * (‖w‖ / ‖x‖) ^ 2 := by
  set Mop : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    A.toEuclideanLin.toContinuousLinearMap - μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n)
  have hx_pos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  have hid := hA.rayleighQuotient_sub_mul_norm_sq_eq hv hx_eq hx
  have hMw : (A.toEuclideanLin - μ • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ n)) w = Mop w :=
    rfl
  have habs : |A.rayleighQuotient x.ofLp - μ| * ‖x‖ ^ 2 ≤ ‖Mop‖ * ‖w‖ ^ 2 := calc
    |A.rayleighQuotient x.ofLp - μ| * ‖x‖ ^ 2
        = |⟪w, Mop w⟫_ℝ| := by rw [← abs_of_pos hx_pos, ← abs_mul, hid, hMw]
    _ ≤ ‖w‖ * ‖Mop w‖ := abs_real_inner_le_norm w (Mop w)
    _ ≤ ‖w‖ * (‖Mop‖ * ‖w‖) := mul_le_mul_of_nonneg_left (Mop.le_opNorm w) (norm_nonneg w)
    _ = ‖Mop‖ * ‖w‖ ^ 2 := by ring
  rw [div_pow, ← mul_div_assoc]; exact (le_div_iff₀ hx_pos).mpr habs

/-- **Angle-squared quadratic accuracy of symmetric Rayleigh quotients**: for `A.IsHermitian`,
nonzero eigenvector `v` (`A.toEuclideanLin v = μ • v`), and nonzero `x`,
`|A.rayleighQuotient x.ofLp - μ| ≤ ‖A - μ I‖_{2 → 2} * sin² θ(x, v)`. -/
theorem IsHermitian.abs_rayleighQuotient_sub_le_norm_mul_sin_vecAngle_sq {A : Matrix n n ℝ}
    (hA : A.IsHermitian) {v x : EuclideanSpace ℝ n} {μ : ℝ}
    (hv : A.toEuclideanLin v = μ • v) (hv_ne : v ≠ 0) (hx : x ≠ 0) :
    |A.rayleighQuotient x.ofLp - μ| ≤
      ‖A.toEuclideanLin.toContinuousLinearMap -
          μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n)‖ *
        Real.sin (Submodule.vecAngle ℝ x v) ^ 2 := by
  let c : ℝ := ⟪v, x⟫_ℝ / ‖v‖ ^ 2
  let w : EuclideanSpace ℝ n := x - (Submodule.span ℝ {v}).starProjection x
  have hproj : (Submodule.span ℝ {v}).starProjection x = c • v :=
    Submodule.starProjection_singleton ℝ x
  have hx_eq : x = c • v + w := by dsimp only [w]; rw [hproj, add_sub_cancel]
  have hvw : ⟪v, w⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (Submodule.sub_starProjection_mem_orthogonal x)
  rw [sin_vecAngle_eq_of_decomp hv_ne hx hx_eq hvw]
  exact hA.abs_rayleighQuotient_sub_le_norm_mul_div_sq hv hx_eq hx

end MinimalResidualAndAccuracy

/-! ### 3. Power Iteration, Shifted Inverse Iteration, and Symmetric RQI Cubic Convergence -/

section PowerIteration

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix powers preserve eigenvectors and raise eigenvalues to the `k`-th power. -/
theorem pow_mulVec_of_mulVec_eq_smul {R : Type*} [CommSemiring R] {A : Matrix n n R}
    {v : n → R} {lam : R} (hv : A *ᵥ v = lam • v) (k : ℕ) :
    (A ^ k) *ᵥ v = (lam ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hv, smul_smul, pow_succ, mul_comm]

/-- Power iteration on `c₁ • v₁ + c₂ • v₂` scales eigencomponents by `lam₁ ^ k` and `lam₂ ^ k`. -/
theorem pow_mulVec_add_smul_of_mulVec_eq {R : Type*} [CommSemiring R] {A : Matrix n n R}
    {v₁ v₂ : n → R} {lam₁ lam₂ : R} (hv₁ : A *ᵥ v₁ = lam₁ • v₁) (hv₂ : A *ᵥ v₂ = lam₂ • v₂)
    (c₁ c₂ : R) (k : ℕ) :
    (A ^ k) *ᵥ (c₁ • v₁ + c₂ • v₂) = (c₁ * lam₁ ^ k) • v₁ + (c₂ * lam₂ ^ k) • v₂ := by
  rw [mulVec_add, mulVec_smul, mulVec_smul, pow_mulVec_of_mulVec_eq_smul hv₁ k,
    pow_mulVec_of_mulVec_eq_smul hv₂ k, smul_smul, smul_smul]

/-- **Power iteration dominance-ratio scaling**: over a field `K` with `lam₁ ≠ 0`, normalizing `A`
by `lam₁⁻¹` fixes `c₁ • v₁` and scales `c₂ • v₂` by `(lam₂ / lam₁) ^ k`. -/
theorem inv_smul_pow_mulVec_add_smul_of_mulVec_eq {K : Type*} [Field K] {A : Matrix n n K}
    {v₁ v₂ : n → K} {lam₁ lam₂ : K} (hv₁ : A *ᵥ v₁ = lam₁ • v₁) (hv₂ : A *ᵥ v₂ = lam₂ • v₂)
    (hlam₁ : lam₁ ≠ 0) (c₁ c₂ : K) (k : ℕ) :
    ((lam₁⁻¹ • A) ^ k) *ᵥ (c₁ • v₁ + c₂ • v₂) = c₁ • v₁ + (c₂ * (lam₂ / lam₁) ^ k) • v₂ := by
  have h₁ : (lam₁⁻¹ • A) *ᵥ v₁ = (1 : K) • v₁ := by
    rw [smul_mulVec, hv₁, smul_smul, inv_mul_cancel₀ hlam₁]
  have h₂ : (lam₁⁻¹ • A) *ᵥ v₂ = (lam₂ / lam₁) • v₂ := by
    rw [smul_mulVec, hv₂, smul_smul, div_eq_inv_mul]
  simpa only [one_pow, mul_one] using pow_mulVec_add_smul_of_mulVec_eq h₁ h₂ c₁ c₂ k

private lemma pow_toEuclideanLin_basis_apply {A : Matrix n n ℝ}
    {b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)} {lam : n → ℝ}
    (hb : ∀ j, A.toEuclideanLin (b j) = lam j • b j) (j : n) (k : ℕ) :
    (A ^ k).toEuclideanLin (b j) = (lam j ^ k) • b j := by
  have hmv := (toEuclideanLin_eq_smul_iff_mulVec_eq A (b j) (lam j)).mp (hb j)
  exact (toEuclideanLin_eq_smul_iff_mulVec_eq (A ^ k) (b j) (lam j ^ k)).mpr
    (pow_mulVec_of_mulVec_eq_smul hmv k)

private lemma norm_sq_sum_erase_orthonormal (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n))
    (i : n) (coeff : n → ℝ) :
    ‖∑ j ∈ Finset.univ.erase i, coeff j • b j‖ ^ 2 =
      ∑ j ∈ Finset.univ.erase i, |coeff j| ^ 2 := by
  set w : EuclideanSpace ℝ n := ∑ j ∈ Finset.univ.erase i, coeff j • b j
  have hinner : ∀ p : n, ⟪b p, w⟫_ℝ = if p = i then 0 else coeff p := fun p ↦ by
    dsimp only [w]; rw [inner_sum]; simp_rw [inner_smul_right, b.inner_eq_ite]
    split_ifs with hpi
    · subst hpi; refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp [(Finset.mem_erase.mp hj).1.symm]
    · rw [Finset.sum_eq_single p]
      · simp
      · intro j _ hjp; simp [Ne.symm hjp]
      · intro hp_not; exact absurd (Finset.mem_erase.mpr ⟨hpi, Finset.mem_univ p⟩) hp_not
  rw [← b.sum_sq_norm_inner_right w, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hinner i]
  simp only [↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp [hinner j, (Finset.mem_erase.mp hj).1]

private lemma inv_smul_toEuclideanLin_basis_apply {A : Matrix n n ℝ}
    {b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)} {lam : n → ℝ}
    (hb : ∀ j, A.toEuclideanLin (b j) = lam j • b j) (i j : n) :
    ((lam i)⁻¹ • A).toEuclideanLin (b j) = (lam j / lam i) • b j := by
  have hs : ((lam i)⁻¹ • A).toEuclideanLin (b j) = (lam i)⁻¹ • A.toEuclideanLin (b j) := by
    ext idx; simp [toEuclideanLin]
  rw [hs, hb j, smul_smul, div_eq_inv_mul]

/-- **Multi-eigenvector Euclidean norm bound for normalized power iteration** when
`|lam j| ≤ r * |lam i|` for all `j ≠ i`. -/
theorem norm_inv_smul_pow_toEuclideanLin_sub_le_of_orthonormal {A : Matrix n n ℝ}
    (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (lam : n → ℝ)
    (hb : ∀ j, A.toEuclideanLin (b j) = lam j • b j) {i : n} (hlam : lam i ≠ 0) {r : ℝ}
    (hdom : ∀ j ≠ i, |lam j| ≤ r * |lam i|) (x : EuclideanSpace ℝ n) (k : ℕ) :
    ‖(((lam i)⁻¹ • A) ^ k).toEuclideanLin x - ⟪b i, x⟫_ℝ • b i‖ ≤
      r ^ k * ‖x - ⟪b i, x⟫_ℝ • b i‖ := by
  -- Step 1: Expand both differences in the orthonormal eigenbasis `b` away from `i`.
  have hpow_x : (((lam i)⁻¹ • A) ^ k).toEuclideanLin x - ⟪b i, x⟫_ℝ • b i =
      ∑ j ∈ Finset.univ.erase i, ((lam j / lam i) ^ k * ⟪b j, x⟫_ℝ) • b j := by
    conv_lhs => enter [1, 2]; rw [← b.sum_repr' x]
    rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hterm : ∀ j : n, (((lam i)⁻¹ • A) ^ k).toEuclideanLin (⟪b j, x⟫_ℝ • b j) =
        ((lam j / lam i) ^ k * ⟪b j, x⟫_ℝ) • b j := fun j ↦ by
      rw [map_smul, pow_toEuclideanLin_basis_apply (inv_smul_toEuclideanLin_basis_apply hb i) j k,
        smul_smul, mul_comm]
    simp_rw [hterm]; rw [div_self hlam, one_pow, one_mul, add_sub_cancel_left]
  have hx_sub := orthonormal_sub_proj_eq_sum_erase b i x
  -- Step 2: Compare squared norms termwise via Parseval on `Finset.univ.erase i`.
  by_cases hne : (Finset.univ.erase i).Nonempty
  · obtain ⟨j₀, hj₀⟩ := hne
    have hlam_pos : 0 < |lam i| := abs_pos.mpr hlam
    have hr_nn : 0 ≤ r := nonneg_of_mul_nonneg_left
      ((abs_nonneg _).trans (hdom j₀ (Finset.mem_erase.mp hj₀).1)) hlam_pos
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (pow_nonneg hr_nn k) (norm_nonneg _))).mp ?_
    rw [hpow_x, hx_sub, mul_pow, norm_sq_sum_erase_orthonormal, norm_sq_sum_erase_orthonormal,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hratio : |lam j / lam i| ≤ r := by
      rw [abs_div, div_le_iff₀ hlam_pos]; exact hdom j (Finset.mem_erase.mp hj).1
    rw [abs_mul, mul_pow, abs_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) k) (pow_le_pow_left₀ (abs_nonneg _) hratio k) 2)
      (sq_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hpow_x, hx_sub, hne, Finset.sum_empty, Finset.sum_empty, norm_zero, mul_zero]

/-- **Tangent-angle contraction for normalized power iteration** when `⟪b i, x⟫_ℝ ≠ 0`. -/
theorem tan_vecAngle_inv_smul_pow_toEuclideanLin_le_of_orthonormal {A : Matrix n n ℝ}
    (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (lam : n → ℝ)
    (hb : ∀ j, A.toEuclideanLin (b j) = lam j • b j) {i : n} (hlam : lam i ≠ 0) {r : ℝ}
    (hdom : ∀ j ≠ i, |lam j| ≤ r * |lam i|) {x : EuclideanSpace ℝ n} (hx : ⟪b i, x⟫_ℝ ≠ 0)
    (k : ℕ) :
    Real.tan (Submodule.vecAngle ℝ ((((lam i)⁻¹ • A) ^ k).toEuclideanLin x) (b i)) ≤
      r ^ k * Real.tan (Submodule.vecAngle ℝ x (b i)) := by
  set u : EuclideanSpace ℝ n := ⟪b i, x⟫_ℝ • b i
  set y : EuclideanSpace ℝ n := (((lam i)⁻¹ • A) ^ k).toEuclideanLin x
  -- Step 1: Express `tan θ(z, b i) = ‖z - u‖ / ‖u‖` whenever `z - u ⊥ b i`.
  have hu_ne : u ≠ 0 := smul_ne_zero hx (b.orthonormal.ne_zero i)
  have hspan : Submodule.span ℝ {u} = Submodule.span ℝ {b i} :=
    Submodule.span_singleton_smul_eq hx.isUnit _
  have htan_eq : ∀ z : EuclideanSpace ℝ n, ⟪b i, z - u⟫_ℝ = 0 →
      Real.tan (Submodule.vecAngle ℝ z (b i)) = ‖z - u‖ / ‖u‖ := fun z hz ↦ by
    have hzu : ⟪u, z - u⟫_ℝ = 0 := by dsimp only [u]; rw [real_inner_smul_left, hz, mul_zero]
    have hang : Submodule.vecAngle ℝ z (b i) = Submodule.vecAngle ℝ (u + (z - u)) u := by
      rw [Submodule.vecAngle_def, Submodule.vecAngle_def]
      exact maxPrincipalAngle_congr
        (congrArg (fun v ↦ Submodule.span ℝ {v}) (add_sub_cancel u z).symm) hspan.symm
    rw [hang, Submodule.tan_vecAngle_add_of_inner_eq_zero ℝ hu_ne hzu]
  -- Step 2: Check `x - u ⊥ b i` and `y - u ⊥ b i`, then divide the norm bound by `‖u‖`.
  have hx_orth : ⟪b i, x - u⟫_ℝ = 0 := by
    dsimp only [u]; rw [inner_sub_right, inner_smul_right, b.inner_eq_one, mul_one, sub_self]
  have hy_orth : ⟪b i, y - u⟫_ℝ = 0 := by
    have hb_sc := inv_smul_toEuclideanLin_basis_apply hb i
    have hy_sum : y = ∑ j, (((lam i)⁻¹ • A) ^ k).toEuclideanLin (⟪b j, x⟫_ℝ • b j) := by
      dsimp only [y]; conv_lhs => enter [2]; rw [← b.sum_repr' x]
      rw [map_sum]
    have hy_bi : ⟪b i, y⟫_ℝ = ⟪b i, x⟫_ℝ := by
      rw [hy_sum, inner_sum, Finset.sum_eq_single i]
      · rw [map_smul, pow_toEuclideanLin_basis_apply hb_sc i k, div_self hlam, one_pow, one_smul,
          inner_smul_right, b.inner_eq_one, mul_one]
      · intro j _ hji
        rw [map_smul, pow_toEuclideanLin_basis_apply hb_sc j k, smul_smul, inner_smul_right,
          b.inner_eq_zero hji.symm, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    dsimp only [u]; rw [inner_sub_right, hy_bi, inner_smul_right, b.inner_eq_one, mul_one, sub_self]
  rw [htan_eq y hy_orth, htan_eq x hx_orth, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (norm_inv_smul_pow_toEuclideanLin_sub_le_of_orthonormal b lam hb hlam hdom x k)
    (norm_nonneg u)

end PowerIteration

/-! ### Shifted Inverse Matrix and Rayleigh Quotient Iteration Step -/

section ShiftedInverse
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The shifted inverse matrix `(A - scalar n μ)⁻¹` over a commutative ring `R`. -/
@[expose]
noncomputable def shiftedInverseMatrix {R : Type*} [CommRing R] (A : Matrix n n R) (μ : R) :
    Matrix n n R := (A - scalar n μ)⁻¹

/-- Unfolding lemma for `Matrix.shiftedInverseMatrix`. -/
theorem shiftedInverseMatrix_def {R : Type*} [CommRing R] (A : Matrix n n R) (μ : R) :
    A.shiftedInverseMatrix μ = (A - scalar n μ)⁻¹ := rfl

/-- Zero shift recovers the matrix inverse `A⁻¹`. -/
@[simp, grind =] theorem shiftedInverseMatrix_zero {R : Type*} [CommRing R] (A : Matrix n n R) :
    A.shiftedInverseMatrix 0 = A⁻¹ := by rw [shiftedInverseMatrix_def, map_zero, sub_zero]

/-- Shifting `A` by `scalar n μ` preserves eigenvectors while shifting eigenvalues to `lam - μ`. -/
theorem sub_scalar_mulVec_eq_sub_smul_iff {R : Type*} [CommRing R] (A : Matrix n n R) (v : n → R)
    (lam μ : R) : (A - scalar n μ) *ᵥ v = (lam - μ) • v ↔ A *ᵥ v = lam • v := by
  have hsc : scalar n μ *ᵥ v = μ • v := by ext i; simp [scalar_apply, mulVec_diagonal]
  rw [sub_mulVec, hsc, sub_smul, sub_left_inj]

/-- Over a field `K`, if `IsUnit (A - scalar n μ)`, `lam ≠ μ`, and `A *ᵥ v = lam • v`, then
`A.shiftedInverseMatrix μ *ᵥ v = (lam - μ)⁻¹ • v`. -/
theorem shiftedInverseMatrix_mulVec_of_mulVec_eq {K : Type*} [Field K] {A : Matrix n n K}
    {v : n → K} {lam μ : K} (hunit : IsUnit (A - scalar n μ)) (hlam : lam ≠ μ)
    (hv : A *ᵥ v = lam • v) : A.shiftedInverseMatrix μ *ᵥ v = (lam - μ)⁻¹ • v := by
  have hsub := (sub_scalar_mulVec_eq_sub_smul_iff A v lam μ).mpr hv
  have hdet : IsUnit (A - scalar n μ).det := (isUnit_iff_isUnit_det _).mp hunit
  have hinv_v : v = (lam - μ) • (A.shiftedInverseMatrix μ *ᵥ v) := by
    conv_lhs => rw [← one_mulVec v, ← nonsing_inv_mul _ hdet, ← mulVec_mulVec, hsub, mulVec_smul,
      ← shiftedInverseMatrix_def]
  calc A.shiftedInverseMatrix μ *ᵥ v
      = ((lam - μ)⁻¹ * (lam - μ)) • (A.shiftedInverseMatrix μ *ᵥ v) := by
          rw [inv_mul_cancel₀ (sub_ne_zero.mpr hlam), one_smul]
    _ = (lam - μ)⁻¹ • v := by rw [← smul_smul, ← hinv_v]

/-- Euclidean-space eigenpair transformation for `Matrix.shiftedInverseMatrix` over `ℝ`. -/
theorem shiftedInverseMatrix_toEuclideanLin_of_toEuclideanLin_eq {A : Matrix n n ℝ}
    {v : EuclideanSpace ℝ n} {lam μ : ℝ} (hunit : IsUnit (A - scalar n μ)) (hlam : lam ≠ μ)
    (hv : A.toEuclideanLin v = lam • v) :
    (A.shiftedInverseMatrix μ).toEuclideanLin v = (lam - μ)⁻¹ • v :=
  (toEuclideanLin_eq_smul_iff_mulVec_eq (A.shiftedInverseMatrix μ) v (lam - μ)⁻¹).mpr
    (shiftedInverseMatrix_mulVec_of_mulVec_eq hunit hlam
      ((toEuclideanLin_eq_smul_iff_mulVec_eq A v lam).mp hv))

/-- **Shift separation amplification over `ℝ`**: for `lam₁ ≠ μ` and `lam₂ ≠ μ`,
`|lam₁ - μ| < |lam₂ - μ| ↔ |(lam₂ - μ)⁻¹| < |(lam₁ - μ)⁻¹|`. -/
theorem abs_sub_lt_iff_abs_inv_sub_lt {lam₁ lam₂ μ : ℝ} (h₁ : lam₁ ≠ μ) (h₂ : lam₂ ≠ μ) :
    |lam₁ - μ| < |lam₂ - μ| ↔ |(lam₂ - μ)⁻¹| < |(lam₁ - μ)⁻¹| := by
  rw [abs_inv, abs_inv,
    inv_lt_inv₀ (abs_pos.mpr (sub_ne_zero.mpr h₂)) (abs_pos.mpr (sub_ne_zero.mpr h₁))]

end ShiftedInverse

section RQIStep
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- One unnormalized step of Rayleigh quotient iteration on `EuclideanSpace ℝ n`. -/
@[expose]
noncomputable def rqiUnnormalizedStep (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ n := (A.shiftedInverseMatrix (A.rayleighQuotient x.ofLp)).toEuclideanLin x

/-- Unfolding lemma for `Matrix.rqiUnnormalizedStep`. -/
theorem rqiUnnormalizedStep_def (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    A.rqiUnnormalizedStep x =
      (A.shiftedInverseMatrix (A.rayleighQuotient x.ofLp)).toEuclideanLin x := rfl

/-- Applying `Matrix.rqiUnnormalizedStep` to `0` gives `0`. -/
@[simp, grind =] theorem rqiUnnormalizedStep_zero (A : Matrix n n ℝ) :
    A.rqiUnnormalizedStep 0 = 0 := by rw [rqiUnnormalizedStep_def, map_zero]

/-- Nonzero homogeneity of `Matrix.rqiUnnormalizedStep`. -/
theorem rqiUnnormalizedStep_smul (A : Matrix n n ℝ) {c : ℝ} (hc : c ≠ 0)
    (x : EuclideanSpace ℝ n) : A.rqiUnnormalizedStep (c • x) = c • A.rqiUnnormalizedStep x := by
  rw [rqiUnnormalizedStep_def, show (c • x).ofLp = c • x.ofLp from rfl,
    rayleighQuotient_smul A hc x.ofLp, map_smul, rqiUnnormalizedStep_def]

/-- One unit-normalized step of Rayleigh quotient iteration (`0` when `rqiUnnormalizedStep = 0`). -/
@[expose]
noncomputable def rqiStep (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  ‖A.rqiUnnormalizedStep x‖⁻¹ • A.rqiUnnormalizedStep x

/-- Unfolding lemma for `Matrix.rqiStep`. -/
theorem rqiStep_def (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    A.rqiStep x = ‖A.rqiUnnormalizedStep x‖⁻¹ • A.rqiUnnormalizedStep x := rfl

/-- Applying `Matrix.rqiStep` to `0` gives `0`. -/
@[simp, grind =] theorem rqiStep_zero (A : Matrix n n ℝ) : A.rqiStep 0 = 0 := by
  rw [rqiStep_def, rqiUnnormalizedStep_zero, smul_zero]

/-- Positive scalar invariance of `Matrix.rqiStep`. -/
theorem rqiStep_smul_pos (A : Matrix n n ℝ) {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ n) :
    A.rqiStep (c • x) = A.rqiStep x := by
  rw [rqiStep_def, rqiUnnormalizedStep_smul A hc.ne' x, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc, smul_smul]
  have hsc : (c * ‖A.rqiUnnormalizedStep x‖)⁻¹ * c = ‖A.rqiUnnormalizedStep x‖⁻¹ := by
    field_simp [hc.ne']
  rw [hsc, ← rqiStep_def]

/-- Whenever `A.rqiUnnormalizedStep x ≠ 0`, `‖A.rqiStep x‖ = 1`. -/
theorem norm_rqiStep_of_rqiUnnormalizedStep_ne_zero {A : Matrix n n ℝ} {x : EuclideanSpace ℝ n}
    (hy : A.rqiUnnormalizedStep x ≠ 0) : ‖A.rqiStep x‖ = 1 := by
  have hpos : 0 < ‖A.rqiUnnormalizedStep x‖ := norm_pos_iff.mpr hy
  rw [rqiStep_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

/-- Whenever `A.rqiUnnormalizedStep x ≠ 0`, `A.rqiStep x` preserves `Submodule.vecAngle`. -/
theorem vecAngle_rqiStep_eq_of_rqiUnnormalizedStep_ne_zero {A : Matrix n n ℝ}
    {x : EuclideanSpace ℝ n} (hy : A.rqiUnnormalizedStep x ≠ 0) (u : EuclideanSpace ℝ n) :
    Submodule.vecAngle ℝ (A.rqiStep x) u = Submodule.vecAngle ℝ (A.rqiUnnormalizedStep x) u := by
  have hinv_ne : ‖A.rqiUnnormalizedStep x‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hy)
  rw [Submodule.vecAngle_def, Submodule.vecAngle_def, rqiStep_def]
  exact maxPrincipalAngle_congr (Submodule.span_singleton_smul_eq hinv_ne.isUnit _) rfl

end RQIStep

/-! ### Parlett's Quantitative Local Cubic Convergence Theorem for Real Symmetric RQI -/

namespace IsHermitian
private lemma toEuclideanLin_eigenvectorBasis_real {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (j : n) :
    A.toEuclideanLin (hA.eigenvectorBasis j) = hA.eigenvalues j • hA.eigenvectorBasis j :=
  (toEuclideanLin_eq_smul_iff_mulVec_eq A (hA.eigenvectorBasis j) (hA.eigenvalues j)).mpr
    (hA.mulVec_eigenvectorBasis j)

section ParlettRQIUnit
variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

/-- If `μ` differs from every eigenvalue of a real symmetric `A`, then `IsUnit (A - scalar n μ)`. -/
theorem isUnit_sub_scalar_of_forall_ne_eigenvalues (hA : A.IsHermitian) {μ : ℝ}
    (hμ : ∀ j : n, μ ≠ hA.eigenvalues j) : IsUnit (A - scalar n μ) := by
  rw [← mulVec_injective_iff_isUnit]; intro v₁ v₂ hv; set v : n → ℝ := v₁ - v₂
  have hAv : A *ᵥ v = μ • v := (sub_scalar_mulVec_eq_sub_smul_iff A v μ μ).mp
    (by rw [sub_self, zero_smul, mulVec_sub, hv, sub_self])
  set ve : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hAve : A.toEuclideanLin ve = μ • ve :=
    (toEuclideanLin_eq_smul_iff_mulVec_eq A ve μ).mpr hAv
  have hsymm : A.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  have hcoeff : ∀ j : n, ⟪hA.eigenvectorBasis j, ve⟫_ℝ = 0 := fun j ↦ by
    have heq : hA.eigenvalues j * ⟪hA.eigenvectorBasis j, ve⟫_ℝ =
        μ * ⟪hA.eigenvectorBasis j, ve⟫_ℝ := by
      rw [← real_inner_smul_left, ← toEuclideanLin_eigenvectorBasis_real hA j, hsymm _ ve, hAve,
        inner_smul_right]
    exact (mul_eq_zero.mp (by linarith : (hA.eigenvalues j - μ) * _ = 0)).resolve_left
      (sub_ne_zero.mpr (hμ j).symm)
  have hve_zero : ve = 0 := by
    rw [← hA.eigenvectorBasis.sum_repr' ve]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hcoeff j]
  exact sub_eq_zero.mp (congrArg WithLp.ofLp hve_zero)

end ParlettRQIUnit

section ParlettRQI
variable {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial n] {A : Matrix n n ℝ}

/-- Reverse-triangle separation bound: for `j ≠ i`, `|μ - λ_j| ≥ hA.eigengap λ_i i - |μ - λ_i|`. -/
theorem eigengap_sub_abs_le_abs_sub_of_ne (hA : A.IsHermitian) (μ : ℝ) {i j : n} (hj : j ≠ i) :
    hA.eigengap (hA.eigenvalues i) i - |μ - hA.eigenvalues i| ≤ |μ - hA.eigenvalues j| := by
  have htri : |hA.eigenvalues i - hA.eigenvalues j| ≤
      |μ - hA.eigenvalues i| + |μ - hA.eigenvalues j| := by
    rw [show hA.eigenvalues i - hA.eigenvalues j =
        (hA.eigenvalues i - μ) + (μ - hA.eigenvalues j) by ring, abs_sub_comm μ]
    exact abs_add_le _ _
  linarith [hA.eigengap_le (hA.eigenvalues i) i hj]

/-- **Parlett RQI Theorem, Part (a.1) — Shifted matrix nonsingularity** under `μ ≠ λ_i` and
`|μ - λ_i| < hA.eigengap λ_i i`. -/
theorem isUnit_sub_scalar_rayleighQuotient (hA : A.IsHermitian) {x : EuclideanSpace ℝ n} {i : n}
    (hμ_ne : A.rayleighQuotient x.ofLp ≠ hA.eigenvalues i)
    (hμ_lt : |A.rayleighQuotient x.ofLp - hA.eigenvalues i| < hA.eigengap (hA.eigenvalues i) i) :
    IsUnit (A - scalar n (A.rayleighQuotient x.ofLp)) := by
  refine hA.isUnit_sub_scalar_of_forall_ne_eigenvalues fun j ↦ ?_
  by_cases hji : j = i
  · rwa [hji]
  · exact sub_ne_zero.mp (abs_pos.mp
      (by linarith [hA.eigengap_sub_abs_le_abs_sub_of_ne (A.rayleighQuotient x.ofLp) hji]))

private lemma rqiUnnormalizedStep_decomp (hA : A.IsHermitian) {x : EuclideanSpace ℝ n} {i : n}
    (hμ_ne : A.rayleighQuotient x.ofLp ≠ hA.eigenvalues i)
    (hμ_lt : |A.rayleighQuotient x.ofLp - hA.eigenvalues i| < hA.eigengap (hA.eigenvalues i) i) :
    let μ := A.rayleighQuotient x.ofLp
    let b := hA.eigenvectorBasis
    let ci := (hA.eigenvalues i - μ)⁻¹ * ⟪b i, x⟫_ℝ
    let wy := ∑ j ∈ Finset.univ.erase i, ((hA.eigenvalues j - μ)⁻¹ * ⟪b j, x⟫_ℝ) • b j
    A.rqiUnnormalizedStep x = ci • b i + wy ∧ ⟪b i, wy⟫_ℝ = 0 ∧
      ‖A.rqiUnnormalizedStep x‖ ^ 2 = |ci| ^ 2 + ‖wy‖ ^ 2 := by
  dsimp only
  set μ : ℝ := A.rayleighQuotient x.ofLp
  set b := hA.eigenvectorBasis
  set ci : ℝ := (hA.eigenvalues i - μ)⁻¹ * ⟪b i, x⟫_ℝ
  set wy : EuclideanSpace ℝ n :=
    ∑ j ∈ Finset.univ.erase i, ((hA.eigenvalues j - μ)⁻¹ * ⟪b j, x⟫_ℝ) • b j
  have hunit : IsUnit (A - scalar n μ) := hA.isUnit_sub_scalar_rayleighQuotient hμ_ne hμ_lt
  have hne_all : ∀ j : n, hA.eigenvalues j ≠ μ := fun j ↦ by
    by_cases hji : j = i
    · rw [hji]; exact hμ_ne.symm
    · exact (sub_ne_zero.mp (abs_pos.mp
        (by linarith [hA.eigengap_sub_abs_le_abs_sub_of_ne μ hji]))).symm
  have heq : A.rqiUnnormalizedStep x = ci • b i + wy := by
    rw [rqiUnnormalizedStep_def, show A.rayleighQuotient x.ofLp = μ from rfl]
    conv_lhs => enter [2]; rw [← b.sum_repr' x]
    rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hterm : ∀ j : n, (A.shiftedInverseMatrix μ).toEuclideanLin (⟪b j, x⟫_ℝ • b j) =
        ((hA.eigenvalues j - μ)⁻¹ * ⟪b j, x⟫_ℝ) • b j := fun j ↦ by
      rw [map_smul, shiftedInverseMatrix_toEuclideanLin_of_toEuclideanLin_eq hunit (hne_all j)
        (toEuclideanLin_eigenvectorBasis_real hA j), smul_smul, mul_comm]
    simp_rw [hterm]; rfl
  have hbi_wy : ⟪b i, wy⟫_ℝ = 0 := by
    dsimp only [wy]; rw [inner_sum]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [inner_smul_right, b.inner_eq_zero (Finset.mem_erase.mp hj).1.symm, mul_zero]
  have horth : ⟪ci • b i, wy⟫_ℝ = 0 := by rw [real_inner_smul_left, hbi_wy, mul_zero]
  have hpyth : ‖A.rqiUnnormalizedStep x‖ ^ 2 = |ci| ^ 2 + ‖wy‖ ^ 2 := by
    rw [heq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) (ci • b i) wy horth,
      norm_smul, b.norm_eq_one i, mul_one, Real.norm_eq_abs, ← sq, ← sq]
  exact ⟨heq, hbi_wy, hpyth⟩

/-- **Parlett RQI Theorem, Part (a.2) — Nonvanishing unnormalized step** under `μ ≠ λ_i`,
`|μ - λ_i| < hA.eigengap λ_i i`, and `⟪u_i, x⟫_ℝ ≠ 0`. -/
theorem rqiUnnormalizedStep_ne_zero (hA : A.IsHermitian) {x : EuclideanSpace ℝ n} {i : n}
    (hμ_ne : A.rayleighQuotient x.ofLp ≠ hA.eigenvalues i)
    (hμ_lt : |A.rayleighQuotient x.ofLp - hA.eigenvalues i| < hA.eigengap (hA.eigenvalues i) i)
    (hinner : ⟪hA.eigenvectorBasis i, x⟫_ℝ ≠ 0) : A.rqiUnnormalizedStep x ≠ 0 := by
  obtain ⟨_, _, hpyth⟩ := hA.rqiUnnormalizedStep_decomp hμ_ne hμ_lt
  set ci : ℝ := (hA.eigenvalues i - A.rayleighQuotient x.ofLp)⁻¹ * ⟪hA.eigenvectorBasis i, x⟫_ℝ
  set wy : EuclideanSpace ℝ n := ∑ j ∈ Finset.univ.erase i,
    ((hA.eigenvalues j - A.rayleighQuotient x.ofLp)⁻¹ * ⟪hA.eigenvectorBasis j, x⟫_ℝ) •
      hA.eigenvectorBasis j
  have hci_ne : ci ≠ 0 := mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hμ_ne.symm)) hinner
  intro hy0
  rw [hy0, norm_zero, zero_pow two_ne_zero] at hpyth
  have hsq0 : |ci| ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖wy‖]) (sq_nonneg _)
  exact hci_ne (abs_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- **Parlett RQI Theorem, Part (a.3) — Unit norm of `Matrix.rqiStep`**. -/
theorem norm_rqiStep_eq_one (hA : A.IsHermitian) {x : EuclideanSpace ℝ n} {i : n}
    (hμ_ne : A.rayleighQuotient x.ofLp ≠ hA.eigenvalues i)
    (hμ_lt : |A.rayleighQuotient x.ofLp - hA.eigenvalues i| < hA.eigengap (hA.eigenvalues i) i)
    (hinner : ⟪hA.eigenvectorBasis i, x⟫_ℝ ≠ 0) : ‖A.rqiStep x‖ = 1 :=
  norm_rqiStep_of_rqiUnnormalizedStep_ne_zero (hA.rqiUnnormalizedStep_ne_zero hμ_ne hμ_lt hinner)

/-- **Parlett RQI Theorem, Part (b) — One-step shift-and-invert angle bound**:
`sin θ(A.rqiStep x, u_i) ≤ (|μ - λ_i| / (|⟪u_i, x⟫_ℝ| * (δ - |μ - λ_i|))) * sin θ(x, u_i)`. -/
theorem sin_vecAngle_rqiStep_le (hA : A.IsHermitian) {x : EuclideanSpace ℝ n} {i : n}
    (hx : ‖x‖ = 1) (hμ_ne : A.rayleighQuotient x.ofLp ≠ hA.eigenvalues i)
    (hμ_lt : |A.rayleighQuotient x.ofLp - hA.eigenvalues i| < hA.eigengap (hA.eigenvalues i) i)
    (hinner : ⟪hA.eigenvectorBasis i, x⟫_ℝ ≠ 0) :
    Real.sin (Submodule.vecAngle ℝ (A.rqiStep x) (hA.eigenvectorBasis i)) ≤
      (|A.rayleighQuotient x.ofLp - hA.eigenvalues i| /
          (|⟪hA.eigenvectorBasis i, x⟫_ℝ| *
            (hA.eigengap (hA.eigenvalues i) i -
              |A.rayleighQuotient x.ofLp - hA.eigenvalues i|))) *
        Real.sin (Submodule.vecAngle ℝ x (hA.eigenvectorBasis i)) := by
  obtain ⟨hy_eq, hbi_wy, hpyth⟩ := hA.rqiUnnormalizedStep_decomp hμ_ne hμ_lt
  set μ : ℝ := A.rayleighQuotient x.ofLp
  set b := hA.eigenvectorBasis
  set δ : ℝ := hA.eigengap (hA.eigenvalues i) i
  set ci : ℝ := (hA.eigenvalues i - μ)⁻¹ * ⟪b i, x⟫_ℝ
  set wy : EuclideanSpace ℝ n :=
    ∑ j ∈ Finset.univ.erase i, ((hA.eigenvalues j - μ)⁻¹ * ⟪b j, x⟫_ℝ) • b j
  have hy_ne : A.rqiUnnormalizedStep x ≠ 0 := hA.rqiUnnormalizedStep_ne_zero hμ_ne hμ_lt hinner
  have hci_pos : 0 < |ci| :=
    abs_pos.mpr (mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hμ_ne.symm)) hinner)
  have hci_le_norm : |ci| ≤ ‖A.rqiUnnormalizedStep x‖ :=
    (sq_le_sq₀ (abs_nonneg ci) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖wy‖])
  -- Step 1: Bound `sin θ(A.rqiStep x, b i) = ‖wy‖ / ‖y‖` by `‖wy‖ / |ci|`.
  have hsin_le_ci : Real.sin (Submodule.vecAngle ℝ (A.rqiStep x) (b i)) ≤
      (|μ - hA.eigenvalues i| / |⟪b i, x⟫_ℝ|) * ‖wy‖ := by
    have hci_abs : |ci| = |⟪b i, x⟫_ℝ| / |μ - hA.eigenvalues i| := by
      dsimp only [ci]; rw [abs_mul, abs_inv, abs_sub_comm, inv_mul_eq_div]
    rw [vecAngle_rqiStep_eq_of_rqiUnnormalizedStep_ne_zero hy_ne,
      sin_vecAngle_eq_of_decomp (b.orthonormal.ne_zero i) hy_ne hy_eq hbi_wy]
    exact (div_le_div_of_nonneg_left (norm_nonneg wy) hci_pos hci_le_norm).trans_eq
      (by rw [hci_abs, div_div_eq_mul_div, mul_comm, ← div_mul_eq_mul_div])
  -- Step 2: Bound `‖wy‖` via off-target gap separation `|λ_j - μ| ≥ δ - |μ - λ_i|` and Parseval.
  have hgap_pos : 0 < δ - |μ - hA.eigenvalues i| := sub_pos.mpr hμ_lt
  have hx_sin_sq : ∑ j ∈ Finset.univ.erase i, |⟪b j, x⟫_ℝ| ^ 2 =
      Real.sin (Submodule.vecAngle ℝ x (b i)) ^ 2 := by
    have hx_sub : x - (Submodule.span ℝ {b i}).starProjection x =
        ∑ j ∈ Finset.univ.erase i, ⟪b j, x⟫_ℝ • b j := by
      rw [Submodule.starProjection_unit_singleton ℝ (b.norm_eq_one i) x]
      exact orthonormal_sub_proj_eq_sum_erase b i x
    rw [Submodule.sin_vecAngle_eq ℝ (ne_zero_of_norm_eq_one hx) (b.orthonormal.ne_zero i), hx,
      div_one, hx_sub, norm_sq_sum_erase_orthonormal]
  have hwy_le : ‖wy‖ ≤ Real.sin (Submodule.vecAngle ℝ x (b i)) / (δ - |μ - hA.eigenvalues i|) := by
    refine (sq_le_sq₀ (norm_nonneg wy)
      (div_nonneg (sin_vecAngle_nonneg_real x (b i)) hgap_pos.le)).mp ?_
    rw [div_pow, ← hx_sin_sq, norm_sq_sum_erase_orthonormal, div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hsep : δ - |μ - hA.eigenvalues i| ≤ |hA.eigenvalues j - μ| := by
      rw [abs_sub_comm (hA.eigenvalues j) μ]
      exact hA.eigengap_sub_abs_le_abs_sub_of_ne μ (Finset.mem_erase.mp hj).1
    have hinv_sq : (|hA.eigenvalues j - μ|⁻¹) ^ 2 ≤ ((δ - |μ - hA.eigenvalues i|) ^ 2)⁻¹ := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) (inv_anti₀ hgap_pos hsep) 2
    rw [abs_mul, abs_inv, mul_pow]
    exact mul_le_mul_of_nonneg_right hinv_sq (sq_nonneg _)
  exact (hsin_le_ci.trans (mul_le_mul_of_nonneg_left hwy_le
    (div_nonneg (abs_nonneg _) (abs_nonneg _)))).trans_eq
    (by rw [div_mul_div_comm, mul_div_right_comm])

/-- **Parlett's Quantitative Local Cubic Convergence Theorem for Real Symmetric RQI**:
explicit cubic contraction bound in `sin³ θ(x, u_i)`. -/
theorem sin_vecAngle_rqiStep_le_cubic (hA : A.IsHermitian) {x : EuclideanSpace ℝ n} {i : n}
    (hx : ‖x‖ = 1) (hμ_ne : A.rayleighQuotient x.ofLp ≠ hA.eigenvalues i)
    (hμ_lt : |A.rayleighQuotient x.ofLp - hA.eigenvalues i| < hA.eigengap (hA.eigenvalues i) i)
    (hinner : ⟪hA.eigenvectorBasis i, x⟫_ℝ ≠ 0) :
    Real.sin (Submodule.vecAngle ℝ (A.rqiStep x) (hA.eigenvectorBasis i)) ≤
      (‖A.toEuclideanLin.toContinuousLinearMap -
          hA.eigenvalues i • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n)‖ /
        (|⟪hA.eigenvectorBasis i, x⟫_ℝ| * (hA.eigengap (hA.eigenvalues i) i -
          |A.rayleighQuotient x.ofLp - hA.eigenvalues i|))) *
        Real.sin (Submodule.vecAngle ℝ x (hA.eigenvectorBasis i)) ^ 3 := by
  have hquad := hA.abs_rayleighQuotient_sub_le_norm_mul_sin_vecAngle_sq
    (toEuclideanLin_eigenvectorBasis_real hA i) (hA.eigenvectorBasis.orthonormal.ne_zero i)
    (ne_zero_of_norm_eq_one hx)
  have hden_pos := mul_pos (abs_pos.mpr hinner) (sub_pos.mpr hμ_lt)
  exact ((hA.sin_vecAngle_rqiStep_le hx hμ_ne hμ_lt hinner).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hquad hden_pos.le) (sin_vecAngle_nonneg_real x _))).trans_eq
    (by rw [mul_div_right_comm, mul_assoc, ← pow_succ])

/-- **Purely angle-dependent local cubic RQI bound** under `M * sin² θ(x, u_i) < δ`. -/
theorem sin_vecAngle_rqiStep_le_cubic_of_sin_sq_lt (hA : A.IsHermitian)
    {x : EuclideanSpace ℝ n} {i : n} (hx : ‖x‖ = 1)
    (hμ_ne : A.rayleighQuotient x.ofLp ≠ hA.eigenvalues i)
    (hsin_lt : ‖A.toEuclideanLin.toContinuousLinearMap -
        hA.eigenvalues i • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n)‖ *
      Real.sin (Submodule.vecAngle ℝ x (hA.eigenvectorBasis i)) ^ 2 <
        hA.eigengap (hA.eigenvalues i) i)
    (hinner : ⟪hA.eigenvectorBasis i, x⟫_ℝ ≠ 0) :
    Real.sin (Submodule.vecAngle ℝ (A.rqiStep x) (hA.eigenvectorBasis i)) ≤
      (‖A.toEuclideanLin.toContinuousLinearMap -
          hA.eigenvalues i • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n)‖ /
        (|⟪hA.eigenvectorBasis i, x⟫_ℝ| * (hA.eigengap (hA.eigenvalues i) i -
          ‖A.toEuclideanLin.toContinuousLinearMap -
              hA.eigenvalues i • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n)‖ *
            Real.sin (Submodule.vecAngle ℝ x (hA.eigenvectorBasis i)) ^ 2))) *
        Real.sin (Submodule.vecAngle ℝ x (hA.eigenvectorBasis i)) ^ 3 := by
  have hquad := hA.abs_rayleighQuotient_sub_le_norm_mul_sin_vecAngle_sq
    (toEuclideanLin_eigenvectorBasis_real hA i) (hA.eigenvectorBasis.orthonormal.ne_zero i)
    (ne_zero_of_norm_eq_one hx)
  exact (hA.sin_vecAngle_rqiStep_le_cubic hx hμ_ne (hquad.trans_lt hsin_lt) hinner).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (norm_nonneg _)
      (mul_pos (abs_pos.mpr hinner) (sub_pos.mpr hsin_lt))
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)))
      (pow_nonneg (sin_vecAngle_nonneg_real x _) 3))

end ParlettRQI

/-! ### 4. Non-Vacuity and Hypothesis-Sharpness Witnesses on `Fin 2` -/

section Witnesses

private lemma diagonal_one_three_eigenpair :
    ∃ (hA : (Matrix.diagonal (![1, 3] : Fin 2 → ℝ)).IsHermitian) (i j : Fin 2),
      j ≠ i ∧ Finset.univ.erase i = {j} ∧ hA.eigenvalues i = 1 ∧ hA.eigenvalues j = 3 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
  have hA : A.IsHermitian := by ext a b; fin_cases a <;> fin_cases b <;> simp [A, diagonal]
  have htrace : hA.eigenvalues 0 + hA.eigenvalues 1 = 4 := by
    have htr : (hA.eigenvalues 0 : ℝ) + hA.eigenvalues 1 = 1 + 3 := by
      simpa [A, trace, diag, Fin.sum_univ_two, eq_comm] using hA.trace_eq_sum_eigenvalues
    linarith
  let u0 := hA.eigenvectorBasis 0
  have hu0_ne : u0.ofLp ≠ 0 := fun h0 ↦
    ne_zero_of_norm_eq_one (hA.eigenvectorBasis.norm_eq_one 0) ((WithLp.ofLp_injective 2) h0)
  have hmv0 : A *ᵥ u0.ofLp = hA.eigenvalues 0 • u0.ofLp := hA.mulVec_eigenvectorBasis 0
  have heig0 : hA.eigenvalues 0 = 1 ∨ hA.eigenvalues 0 = 3 := by
    by_cases h00 : u0.ofLp 0 = 0
    · have h01 : u0.ofLp 1 ≠ 0 := fun h01 ↦ hu0_ne (by ext k; fin_cases k <;> assumption)
      have hr1 := congrFun hmv0 1
      simp only [A, mulVec_diagonal, cons_val_one, cons_val_fin_one, Pi.smul_apply,
        smul_eq_mul] at hr1
      exact Or.inr (mul_right_cancel₀ h01 hr1.symm)
    · have hr0 := congrFun hmv0 0
      simp only [A, mulVec_diagonal, cons_val_zero, Pi.smul_apply, smul_eq_mul, one_mul] at hr0
      exact Or.inl (by linarith [(mul_eq_zero.mp
        (by linarith : (hA.eigenvalues 0 - 1) * u0.ofLp 0 = 0)).resolve_right h00])
  rcases heig0 with h1 | h3
  · exact ⟨hA, 0, 1, by decide, by decide, h1, by linarith⟩
  · exact ⟨hA, 1, 0, by decide, by decide, by linarith, h3⟩

/-- Concrete `2 × 2` real symmetric RQI contraction witness on `A = Matrix.diagonal ![1, 3]`,
demonstrating `0 < hA.eigengap (hA.eigenvalues i) i`, `IsUnit (A - R_A(x) • 1)`,
`‖A.rqiStep x‖ = 1`, and strict one-step RQI angle reduction. -/
theorem exists_rqiStep_contraction_finTwo :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
    ∃ (hA : A.IsHermitian) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      hA.eigenvalues i = 1 ∧ ‖x‖ = 1 ∧ 0 < hA.eigengap (hA.eigenvalues i) i ∧
      IsUnit (A - (A.rayleighQuotient x.ofLp) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      ‖A.rqiStep x‖ = 1 ∧
      Real.sin (Submodule.vecAngle ℝ x (hA.eigenvectorBasis i)) = 3 / 5 ∧
      0 < Real.sin (Submodule.vecAngle ℝ (A.rqiStep x) (hA.eigenvectorBasis i)) ∧
      Real.sin (Submodule.vecAngle ℝ (A.rqiStep x) (hA.eigenvectorBasis i)) <
        Real.sin (Submodule.vecAngle ℝ x (hA.eigenvectorBasis i)) ∧
      0 < Submodule.vecAngle ℝ (A.rqiStep x) (hA.eigenvectorBasis i) ∧
      Submodule.vecAngle ℝ (A.rqiStep x) (hA.eigenvectorBasis i) <
        Submodule.vecAngle ℝ x (hA.eigenvectorBasis i) := by
  dsimp only
  obtain ⟨hA, i, j, hji, herase, hi1, hj3⟩ := diagonal_one_three_eigenpair
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
  let b := hA.eigenvectorBasis; have hij : i ≠ j := hji.symm
  let x : EuclideanSpace ℝ (Fin 2) := (4 / 5 : ℝ) • b i + (3 / 5 : ℝ) • b j
  -- Step 1: Verify unit norm, gap `δ = 2`, Rayleigh shift `43 / 25`, and `sin θ_x = 3 / 5`.
  have hx_norm : ‖x‖ = 1 := by
    have horth : ⟪(4 / 5 : ℝ) • b i, (3 / 5 : ℝ) • b j⟫_ℝ = 0 := by
      rw [real_inner_smul_left, inner_smul_right, b.inner_eq_zero hij, mul_zero, mul_zero]
    refine (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp ?_
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ horth, norm_smul,
      norm_smul, b.norm_eq_one i, b.norm_eq_one j, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs]; norm_num
  have hgap : hA.eigengap (hA.eigenvalues i) i = 2 := le_antisymm
    ((hA.eigengap_le (hA.eigenvalues i) i hji).trans_eq (by rw [hi1, hj3]; norm_num))
    ((hA.le_eigengap_iff _ _ _).mpr fun k hk ↦ by
      have hkj : k = j := Finset.mem_singleton.mp
        (by rw [← herase]; exact Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
      rw [hkj, hi1, hj3]; norm_num)
  have hinner : ⟪b i, x⟫_ℝ = 4 / 5 := by
    dsimp only [x]; rw [inner_add_right, inner_smul_right, inner_smul_right, b.inner_eq_one,
      b.inner_eq_zero hij]; norm_num
  have hμ : A.rayleighQuotient x.ofLp = 43 / 25 := by
    rw [rayleighQuotient_eq_inner_of_norm_eq_one A hx_norm]
    have hAx : A.toEuclideanLin x = (4 / 5 : ℝ) • b i + (9 / 5 : ℝ) • b j := by
      dsimp only [x, b]; rw [map_add, map_smul, map_smul, toEuclideanLin_eigenvectorBasis_real hA i,
        toEuclideanLin_eigenvectorBasis_real hA j, hi1, hj3, smul_smul, smul_smul]; norm_num
    rw [hAx]; dsimp only [x]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, inner_smul_right,
      inner_smul_right, inner_smul_right, inner_smul_right, b.inner_eq_one,
      b.inner_eq_zero hij, b.inner_eq_zero hji]; norm_num
  have hμ_ne : A.rayleighQuotient x.ofLp ≠ hA.eigenvalues i := by rw [hμ, hi1]; norm_num
  have hμ_lt : |A.rayleighQuotient x.ofLp - hA.eigenvalues i| < hA.eigengap (hA.eigenvalues i) i :=
    by rw [hgap, hμ, hi1]; norm_num
  have hinner_ne : ⟪b i, x⟫_ℝ ≠ 0 := by rw [hinner]; norm_num
  have hsc_eq : scalar (Fin 2) (A.rayleighQuotient x.ofLp) =
      (A.rayleighQuotient x.ofLp) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [scalar_apply]
  have hsin_x : Real.sin (Submodule.vecAngle ℝ x (b i)) = 3 / 5 := by
    have horth_wj : ⟪b i, (3 / 5 : ℝ) • b j⟫_ℝ = 0 := by
      rw [inner_smul_right, b.inner_eq_zero hij, mul_zero]
    rw [sin_vecAngle_eq_of_decomp (b.orthonormal.ne_zero i) (ne_zero_of_norm_eq_one hx_norm)
      rfl horth_wj, hx_norm, div_one, norm_smul, b.norm_eq_one j, mul_one, Real.norm_eq_abs]
    norm_num
  -- Step 2: Apply Parlett's bound (`sin ≤ 27 / 64 < 3 / 5`) and prove strict positivity.
  have hsin_step_le : Real.sin (Submodule.vecAngle ℝ (A.rqiStep x) (b i)) ≤ 27 / 64 := by
    have hbnd := hA.sin_vecAngle_rqiStep_le hx_norm hμ_ne hμ_lt hinner_ne
    change Real.sin (Submodule.vecAngle ℝ (A.rqiStep x) (b i)) ≤
      (|A.rayleighQuotient x.ofLp - hA.eigenvalues i| / (|⟪b i, x⟫_ℝ| *
        (hA.eigengap (hA.eigenvalues i) i - |A.rayleighQuotient x.ofLp - hA.eigenvalues i|))) *
        Real.sin (Submodule.vecAngle ℝ x (b i)) at hbnd
    rw [hgap, hμ, hi1, hinner, hsin_x] at hbnd; exact hbnd.trans (by norm_num)
  have hsin_step_lt : Real.sin (Submodule.vecAngle ℝ (A.rqiStep x) (b i)) <
      Real.sin (Submodule.vecAngle ℝ x (b i)) := by rw [hsin_x]; linarith
  have hsin_step_pos : 0 < Real.sin (Submodule.vecAngle ℝ (A.rqiStep x) (b i)) := by
    have hy_ne : A.rqiUnnormalizedStep x ≠ 0 := hA.rqiUnnormalizedStep_ne_zero hμ_ne hμ_lt hinner_ne
    obtain ⟨hy_eq, hbi_wj, _⟩ := hA.rqiUnnormalizedStep_decomp hμ_ne hμ_lt
    dsimp only at hy_eq hbi_wj; rw [herase, Finset.sum_singleton] at hy_eq hbi_wj
    rw [vecAngle_rqiStep_eq_of_rqiUnnormalizedStep_ne_zero hy_ne,
      sin_vecAngle_eq_of_decomp (b.orthonormal.ne_zero i) hy_ne hy_eq hbi_wj]
    have hinner_j : ⟪b j, x⟫_ℝ = 3 / 5 := by
      dsimp only [x]; rw [inner_add_right, inner_smul_right, inner_smul_right, b.inner_eq_zero hji,
        b.inner_eq_one]; norm_num
    have hwj_ne : ((hA.eigenvalues j - A.rayleighQuotient x.ofLp)⁻¹ * ⟪b j, x⟫_ℝ) • b j ≠ 0 :=
      smul_ne_zero (by rw [hj3, hμ, hinner_j]; norm_num) (b.orthonormal.ne_zero j)
    exact div_pos (norm_pos_iff.mpr hwj_ne) (norm_pos_iff.mpr hy_ne)
  -- Step 3: Lift strict sine bounds on `[0, π / 2]` to strict angle inequalities.
  have hang_pos : 0 < Submodule.vecAngle ℝ (A.rqiStep x) (b i) := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (Submodule.vecAngle_nonneg ℝ _ _),
      Real.sin_zero] at hsin_step_pos; exact lt_irrefl 0 hsin_step_pos
  have hang_lt : Submodule.vecAngle ℝ (A.rqiStep x) (b i) < Submodule.vecAngle ℝ x (b i) := by
    by_contra hge; have hle_ang := not_lt.mp hge
    have hmem : Submodule.vecAngle ℝ (A.rqiStep x) (b i) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Submodule.vecAngle_nonneg ℝ (A.rqiStep x) (b i), Real.pi_pos],
        Submodule.vecAngle_le_pi_div_two ℝ _ _⟩
    rw [Submodule.vecAngle_def, Submodule.maxPrincipalAngle_le_iff _ _ hmem,
      ← Submodule.sin_maxPrincipalAngle, ← Submodule.vecAngle_def] at hle_ang
    exact (not_lt_of_ge hle_ang) hsin_step_lt
  exact ⟨hA, i, x, hi1, hx_norm, by rw [hgap]; norm_num,
    hsc_eq ▸ hA.isUnit_sub_scalar_rayleighQuotient hμ_ne hμ_lt,
    hA.norm_rqiStep_eq_one hμ_ne hμ_lt hinner_ne, hsin_x, hsin_step_pos, hsin_step_lt, hang_pos,
    hang_lt⟩

end Witnesses
end IsHermitian

section PencilRayleighWitness

/-- Sharpness witness on `Fin 2` for `Matrix.pencilRayleighQuotient_eq_of_mulVec_eq` when
`x ⬝ᵥ B *ᵥ x = 0` on a nonzero generalized eigenvector `x ≠ 0` with `B *ᵥ x ≠ 0`. -/
theorem exists_pencilRayleighQuotient_ne_of_dotProduct_eq_zero_finTwo :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      A.IsSymm ∧ B.IsSymm ∧ IsUnit B ∧ x ≠ 0 ∧ B *ᵥ x ≠ 0 ∧ A *ᵥ x = (2 : ℝ) • (B *ᵥ x) ∧
      x ⬝ᵥ B *ᵥ x = 0 ∧ pencilRayleighQuotient A B x ≠ 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, -2]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  let x : Fin 2 → ℝ := ![1, 1]
  have hBunit : IsUnit B := by
    rw [isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hx_ne : x ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 0; simp [x] at h1
  have hBx_ne : B *ᵥ x ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 0; simp [B, x, mulVec_diagonal] at h1
  have heig : A *ᵥ x = (2 : ℝ) • (B *ᵥ x) := by
    ext k; fin_cases k <;> simp [A, B, x, mulVec_diagonal]
  have hdot : x ⬝ᵥ B *ᵥ x = 0 := by simp [B, x, dotProduct, Fin.sum_univ_two, mulVec_diagonal]
  have hgen : pencilRayleighQuotient A B x ≠ 2 := by
    rw [pencilRayleighQuotient_def, hdot, div_zero]; norm_num
  exact ⟨A, B, x, diagonal_transpose ![2, -2], diagonal_transpose ![1, -1], hBunit, hx_ne, hBx_ne,
    heig, hdot, hgen⟩

end PencilRayleighWitness
end Matrix
