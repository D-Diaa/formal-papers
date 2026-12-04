module

public import PaperLib.Analysis.Matrix.UnitarySVD
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Tactic.Ring

/-!
# Szegedy Reflection Walks and Exact Singular Vector Transition

This module develops finite-dimensional Szegedy reflection walks ($W = R_N R_M$ with
$R_M = 2 M M^H - I$), two-dimensional invariant singular subspaces with eigenbasis
$|\lambda^\pm\rangle$ and eigenvalues $e^{\mp i \chi}$ ($\chi = 2\arccos(\sigma/s)$), and the exact
unitary singular vector transition $U \in \mathrm{U}(\alpha)$ mapping $M u_k \mapsto N v_k$.

## Main declarations

- `PaperLib.QuantumInformation.reflectSubspace`, `PaperLib.QuantumInformation.reflectSubspace_def`,
  `PaperLib.QuantumInformation.reflectSubspace_apply`,
  `PaperLib.QuantumInformation.reflectSubspace_isHermitian`,
  `PaperLib.QuantumInformation.reflectSubspace_mul_self`,
  `PaperLib.QuantumInformation.reflectSubspace_mem_unitaryGroup`,
  `PaperLib.QuantumInformation.reflectSubspace_mulVec_isometry`,
  `PaperLib.QuantumInformation.reflectSubspace_mulVec_orthogonal`,
  `PaperLib.QuantumInformation.reflectionWalk`, `PaperLib.QuantumInformation.reflectionWalk_def`,
  `PaperLib.QuantumInformation.reflectionWalk_apply`,
  `PaperLib.QuantumInformation.reflectionWalk_mem_unitaryGroup`.
- `PaperLib.QuantumInformation.reflectionWalk_mulVec_left`,
  `PaperLib.QuantumInformation.reflectionWalk_mulVec_right`,
  `PaperLib.QuantumInformation.singularValue_div_le_one`,
  `PaperLib.QuantumInformation.singularValue_div_mem_Icc`,
  `PaperLib.QuantumInformation.singularWalkBasis1`,
  `PaperLib.QuantumInformation.singularWalkBasis1_def`,
  `PaperLib.QuantumInformation.singularWalkBasis1_apply`,
  `PaperLib.QuantumInformation.singularWalkBasis2`,
  `PaperLib.QuantumInformation.singularWalkBasis2_def`,
  `PaperLib.QuantumInformation.singularWalkBasis2_apply`,
  `PaperLib.QuantumInformation.singularWalkBasis_orthonormal`,
  `PaperLib.QuantumInformation.reflectionWalk_mulVec_basis1`,
  `PaperLib.QuantumInformation.reflectionWalk_mulVec_basis2`,
  `PaperLib.QuantumInformation.reflectionWalk_mulVec_basis_rotation`,
  `PaperLib.QuantumInformation.singularWalkEigenvectorPlus`,
  `PaperLib.QuantumInformation.singularWalkEigenvectorPlus_def`,
  `PaperLib.QuantumInformation.singularWalkEigenvectorPlus_apply`,
  `PaperLib.QuantumInformation.singularWalkEigenvectorMinus`,
  `PaperLib.QuantumInformation.singularWalkEigenvectorMinus_def`,
  `PaperLib.QuantumInformation.singularWalkEigenvectorMinus_apply`,
  `PaperLib.QuantumInformation.singularWalkEigenvectors_orthonormal`,
  `PaperLib.QuantumInformation.reflectionWalk_mulVec_eigenvectorPlus`,
  `PaperLib.QuantumInformation.reflectionWalk_mulVec_eigenvectorMinus`,
  `PaperLib.QuantumInformation.isometry_mulVec_left_eq_eigenvectors`,
  `PaperLib.QuantumInformation.isometry_mulVec_right_eq_eigenvectors`.
- `PaperLib.QuantumInformation.singularSubspace_dot_eq_zero_of_ne`,
  `PaperLib.QuantumInformation.singularSubspace_pairwise_orthogonal`,
  `PaperLib.QuantumInformation.singularVectorTransitionUnitary`,
  `PaperLib.QuantumInformation.singularVectorTransitionUnitary_def`,
  `PaperLib.QuantumInformation.singularVectorTransitionUnitary_mem_unitaryGroup`,
  `PaperLib.QuantumInformation.singularVectorTransitionUnitary_mulVec`,
  `PaperLib.QuantumInformation.singularVectorTransitionUnitary_conj_mulVec`.
-/

public section

open scoped Matrix Kronecker InnerProductSpace

namespace PaperLib.QuantumInformation

section Helpers

private lemma star_mulVec_dotProduct {α ι : Type*} [Fintype α] [Fintype ι]
    (M : Matrix α ι ℂ) (u : ι → ℂ) (y : α → ℂ) :
    star (M *ᵥ u) ⬝ᵥ y = star u ⬝ᵥ (Mᴴ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma isometry_mulVec_dotProduct {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    {M : Matrix α ι ℂ} (hM : Mᴴ * M = 1) (u₁ u₂ : ι → ℂ) :
    star (M *ᵥ u₁) ⬝ᵥ (M *ᵥ u₂) = star u₁ ⬝ᵥ u₂ := by
  rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]

private lemma cross_isometry_mulVec_dotProduct {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A) (u : ι → ℂ) (v : κ → ℂ) :
    star (M *ᵥ u) ⬝ᵥ (N *ᵥ v) = ((s⁻¹ : ℝ) : ℂ) * (star u ⬝ᵥ (A *ᵥ v)) := by
  rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec, hMN, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]

private lemma dotProduct_comm_star {α : Type*} [Fintype α] (x y : α → ℂ) :
    star x ⬝ᵥ y = star (star y ⬝ᵥ x) := by simp [dotProduct, star_sum, mul_comm]

private lemma dotProduct_self_eq_sum_normSq {α : Type*} [Fintype α] (z : α → ℂ) :
    star z ⬝ᵥ z = ((∑ a : α, Complex.normSq (z a) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_comm, Complex.star_def, Complex.mul_conj]

private lemma dotProduct_self_re_nonneg {α : Type*} [Fintype α] (z : α → ℂ) :
    0 ≤ (star z ⬝ᵥ z).re := by
  rw [dotProduct_self_eq_sum_normSq, Complex.ofReal_re]
  exact Finset.sum_nonneg fun a _ ↦ Complex.normSq_nonneg (z a)

private lemma eq_zero_of_dotProduct_self_eq_zero {α : Type*} [Fintype α] {z : α → ℂ}
    (hz : star z ⬝ᵥ z = 0) : z = 0 := by
  rw [dotProduct_self_eq_sum_normSq, Complex.ofReal_eq_zero] at hz
  ext a; exact Complex.normSq_eq_zero.mp (Finset.sum_eq_zero_iff_of_nonneg
    (fun b _ ↦ Complex.normSq_nonneg (z b)) |>.mp hz a (Finset.mem_univ a))

private lemma inner_toLp_eq_star_dotProduct {α : Type*} [Fintype α] (x y : α → ℂ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℂ = star x ⬝ᵥ y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

private lemma norm_sq_toLp_eq_re_dotProduct {α : Type*} [Fintype α] (z : α → ℂ) :
    ‖WithLp.toLp 2 z‖ ^ 2 = (star z ⬝ᵥ z).re := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct_self_eq_sum_normSq, Complex.ofReal_re]
  simp [Complex.normSq_eq_norm_sq]

private lemma norm_sq_toLp_smul {α : Type*} [Fintype α] (c : ℂ) (x : α → ℂ) :
    ‖WithLp.toLp 2 (c • x)‖ ^ 2 = ‖c‖ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [norm_sq_toLp_eq_re_dotProduct, norm_sq_toLp_eq_re_dotProduct, star_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm (star c) c,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]

private lemma norm_sq_toLp_add_of_dotProduct_eq_zero {α : Type*} [Fintype α] {x y : α → ℂ}
    (hxy : star x ⬝ᵥ y = 0) :
    ‖WithLp.toLp 2 (x + y)‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 + ‖WithLp.toLp 2 y‖ ^ 2 := by
  rw [norm_sq_toLp_eq_re_dotProduct, norm_sq_toLp_eq_re_dotProduct, norm_sq_toLp_eq_re_dotProduct]
  have hyx : star y ⬝ᵥ x = 0 := by rw [dotProduct_comm_star, hxy, star_zero]
  have hsum : star (x + y) ⬝ᵥ (x + y) = star x ⬝ᵥ x + star y ⬝ᵥ y := by
    simp only [star_add, add_dotProduct, dotProduct_add, hxy, hyx, add_zero, zero_add]
  rw [hsum, Complex.add_re]

private lemma norm_sq_toLp_sum_of_pairwise_dotProduct_eq_zero {α ι : Type*} [Fintype α]
    (s : Finset ι) (f : ι → (α → ℂ))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → star (f i) ⬝ᵥ f j = 0) :
    ‖WithLp.toLp 2 (∑ i ∈ s, f i)‖ ^ 2 = ∑ i ∈ s, ‖WithLp.toLp 2 (f i)‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have horth : star (f a) ⬝ᵥ (∑ i ∈ s, f i) = 0 := by
      rw [dotProduct_sum]; exact Finset.sum_eq_zero fun i hi ↦
        hpair a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    rw [norm_sq_toLp_add_of_dotProduct_eq_zero horth,
      ih (fun i hi j hj hij ↦ hpair i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij)]

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat,
    one_div]

end Helpers

/-! ### Subspace Reflections and Szegedy Reflection Walk -/

section Reflections

/-- Subspace reflection $R_M = 2 M M^H - I$ across the column range of $M$. -/
@[expose] def reflectSubspace {α ι : Type*} [DecidableEq α] [Fintype ι]
    (M : Matrix α ι ℂ) : Matrix α α ℂ := (2 : ℂ) • (M * Mᴴ) - 1

/-- Definitional expansion of `reflectSubspace`. -/
lemma reflectSubspace_def {α ι : Type*} [DecidableEq α] [Fintype ι]
    (M : Matrix α ι ℂ) : reflectSubspace M = (2 : ℂ) • (M * Mᴴ) - 1 := rfl

/-- Entrywise evaluation of `reflectSubspace`. -/
@[simp, grind =]
lemma reflectSubspace_apply {α ι : Type*} [DecidableEq α] [Fintype ι]
    (M : Matrix α ι ℂ) (i j : α) :
    reflectSubspace M i j = 2 * (M * Mᴴ) i j - if i = j then 1 else 0 := by
  simp [reflectSubspace_def, Matrix.one_apply]

/-- `reflectSubspace M` is Hermitian. -/
theorem reflectSubspace_isHermitian {α ι : Type*} [DecidableEq α] [Fintype ι]
    (M : Matrix α ι ℂ) : (reflectSubspace M).IsHermitian := by
  rw [Matrix.IsHermitian, reflectSubspace_def, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_one]; simp

/-- If $M^H M = I$, then `reflectSubspace M * reflectSubspace M = 1`. -/
theorem reflectSubspace_mul_self {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {M : Matrix α ι ℂ} (hM : Mᴴ * M = 1) :
    reflectSubspace M * reflectSubspace M = 1 := by
  rw [reflectSubspace_def]
  calc ((2 : ℂ) • (M * Mᴴ) - 1) * ((2 : ℂ) • (M * Mᴴ) - 1)
      = (4 : ℂ) • (M * (Mᴴ * M) * Mᴴ) - (4 : ℂ) • (M * Mᴴ) + 1 := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
        ext i j; simp; ring
    _ = 1 := by rw [hM, Matrix.mul_one, sub_self, zero_add]

/-- If $M^H M = I$, then `reflectSubspace M ∈ Matrix.unitaryGroup α ℂ`. -/
theorem reflectSubspace_mem_unitaryGroup {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {M : Matrix α ι ℂ} (hM : Mᴴ * M = 1) :
    reflectSubspace M ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (reflectSubspace_isHermitian M).eq]
  exact reflectSubspace_mul_self hM

/-- For $M^H M = I$, `reflectSubspace M *ᵥ (M *ᵥ x) = M *ᵥ x`. -/
theorem reflectSubspace_mulVec_isometry {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {M : Matrix α ι ℂ} (hM : Mᴴ * M = 1) (x : ι → ℂ) :
    reflectSubspace M *ᵥ (M *ᵥ x) = M *ᵥ x := by
  rw [reflectSubspace_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc M Mᴴ M, hM, Matrix.mul_one, two_smul,
    add_sub_cancel_right]

/-- `reflectSubspace M` negates every vector in $\ker(M^H)$. -/
theorem reflectSubspace_mulVec_orthogonal {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (M : Matrix α ι ℂ) {y : α → ℂ} (hy : Mᴴ *ᵥ y = 0) : reflectSubspace M *ᵥ y = -y := by
  rw [reflectSubspace_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero, smul_zero, zero_sub]

/-- Szegedy reflection walk operator $W = R_N R_M = (2 N N^H - I)(2 M M^H - I)$. -/
@[expose] def reflectionWalk {α ι κ : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype κ]
    (M : Matrix α ι ℂ) (N : Matrix α κ ℂ) : Matrix α α ℂ :=
  reflectSubspace N * reflectSubspace M

/-- Definitional expansion of `reflectionWalk`. -/
lemma reflectionWalk_def {α ι κ : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype κ]
    (M : Matrix α ι ℂ) (N : Matrix α κ ℂ) :
    reflectionWalk M N = reflectSubspace N * reflectSubspace M := rfl

/-- Entrywise evaluation of `reflectionWalk`. -/
@[grind =]
lemma reflectionWalk_apply {α ι κ : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype κ]
    (M : Matrix α ι ℂ) (N : Matrix α κ ℂ) (i j : α) :
    reflectionWalk M N i j = (reflectSubspace N * reflectSubspace M) i j := rfl

/-- If $M^H M = I$ and $N^H N = I$, then `reflectionWalk M N ∈ Matrix.unitaryGroup α ℂ`. -/
theorem reflectionWalk_mem_unitaryGroup {α ι κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) :
    reflectionWalk M N ∈ Matrix.unitaryGroup α ℂ :=
  Submonoid.mul_mem _ (reflectSubspace_mem_unitaryGroup hN) (reflectSubspace_mem_unitaryGroup hM)

end Reflections

/-! ### Two-Dimensional Invariant Singular Subspaces and Gram–Schmidt Eigenbasis -/

section InvariantSubspace

private lemma conjTranspose_isometry_mul_eq {α ι κ : Type*} [Fintype α]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A) : Nᴴ * M = ((s⁻¹ : ℝ) : ℂ) • Aᴴ := by
  calc Nᴴ * M = (Mᴴ * N)ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = (((s⁻¹ : ℝ) : ℂ) • A)ᴴ := by rw [hMN]
    _ = ((s⁻¹ : ℝ) : ℂ) • Aᴴ := by
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]

private lemma mul_conjTranspose_mulVec {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    (N : Matrix α κ ℂ) (M : Matrix α ι ℂ) (u : ι → ℂ) :
    (N * Nᴴ) *ᵥ (M *ᵥ u) = N *ᵥ ((Nᴴ * M) *ᵥ u) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Action of `reflectionWalk M N` on $M u$: $W (M u) = 2(\sigma / s)(N v) - M u$. -/
theorem reflectionWalk_mulVec_left {α ι κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : ι → ℂ} {v : κ → ℂ} {σ : ℝ} (hAu : Aᴴ *ᵥ u = (σ : ℂ) • v) :
    reflectionWalk M N *ᵥ (M *ᵥ u) = ((2 * (σ / s) : ℝ) : ℂ) • (N *ᵥ v) - M *ᵥ u := by
  rw [reflectionWalk_def, ← Matrix.mulVec_mulVec, reflectSubspace_mulVec_isometry hM u,
    reflectSubspace_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    mul_conjTranspose_mulVec, conjTranspose_isometry_mul_eq hMN, Matrix.smul_mulVec, hAu,
    Matrix.mulVec_smul, Matrix.mulVec_smul]
  ext a; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

/-- Action of `reflectionWalk M N` on $N v$:
$W (N v) = (4(\sigma / s)^2 - 1)(N v) - 2(\sigma / s)(M u)$. -/
theorem reflectionWalk_mulVec_right {α ι κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : ι → ℂ} {v : κ → ℂ} {σ : ℝ}
    (hAv : A *ᵥ v = (σ : ℂ) • u) (hAu : Aᴴ *ᵥ u = (σ : ℂ) • v) :
    reflectionWalk M N *ᵥ (N *ᵥ v) =
      ((4 * (σ / s) ^ 2 - 1 : ℝ) : ℂ) • (N *ᵥ v) - ((2 * (σ / s) : ℝ) : ℂ) • (M *ᵥ u) := by
  have hRM : reflectSubspace M *ᵥ (N *ᵥ v) = ((2 * (σ / s) : ℝ) : ℂ) • (M *ᵥ u) - N *ᵥ v := by
    rw [reflectSubspace_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      mul_conjTranspose_mulVec, hMN, Matrix.smul_mulVec, hAv, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
    ext a; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  have hRNM : reflectSubspace N *ᵥ (M *ᵥ u) = ((2 * (σ / s) : ℝ) : ℂ) • (N *ᵥ v) - M *ᵥ u := by
    rw [reflectSubspace_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      mul_conjTranspose_mulVec, conjTranspose_isometry_mul_eq hMN, Matrix.smul_mulVec, hAu,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
    ext a; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [reflectionWalk_def, ← Matrix.mulVec_mulVec, hRM, Matrix.mulVec_sub,
    Matrix.mulVec_smul, hRNM, reflectSubspace_mulVec_isometry hN v]
  ext a; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

private lemma residual_dotProduct_self {α ι κ : Type*} [Fintype α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : ι → ℂ} {v : κ → ℂ} {σ : ℝ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (hAv : A *ᵥ v = (σ : ℂ) • u) :
    let c : ℝ := σ / s
    star (N *ᵥ v - (c : ℂ) • (M *ᵥ u)) ⬝ᵥ (N *ᵥ v - (c : ℂ) • (M *ᵥ u)) =
      ((1 - c ^ 2 : ℝ) : ℂ) := by
  intro c
  have hMM : star (M *ᵥ u) ⬝ᵥ (M *ᵥ u) = 1 := by rw [isometry_mulVec_dotProduct hM, hu]
  have hNN : star (N *ᵥ v) ⬝ᵥ (N *ᵥ v) = 1 := by rw [isometry_mulVec_dotProduct hN, hv]
  have hMNuv : star (M *ᵥ u) ⬝ᵥ (N *ᵥ v) = (c : ℂ) := by
    rw [cross_isometry_mulVec_dotProduct hMN, hAv, dotProduct_smul, smul_eq_mul, hu, mul_one]
    push_cast [c]; ring
  have hNMvu : star (N *ᵥ v) ⬝ᵥ (M *ᵥ u) = (c : ℂ) := by
    rw [dotProduct_comm_star, hMNuv, Complex.star_def, Complex.conj_ofReal]
  simp only [star_sub, star_smul, Complex.star_def, Complex.conj_ofReal,
    sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hNN, hMM, hMNuv, hNMvu]
  push_cast; ring

/-- Cauchy–Schwarz bound for block-encoded contractions: $\sigma / s \le 1$. -/
theorem singularValue_div_le_one {α ι κ : Type*} [Fintype α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : ι → ℂ} {v : κ → ℂ} {σ : ℝ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (hAv : A *ᵥ v = (σ : ℂ) • u) : σ / s ≤ 1 := by
  have hnonneg := dotProduct_self_re_nonneg (N *ᵥ v - ((σ / s : ℝ) : ℂ) • (M *ᵥ u))
  rw [residual_dotProduct_self hM hN hMN hu hv hAv, Complex.ofReal_re] at hnonneg
  nlinarith

/-- Under $0 \le \sigma$ and $0 < s$, $\sigma / s \in [0, 1]$. -/
theorem singularValue_div_mem_Icc {α ι κ : Type*} [Fintype α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : ι → ℂ} {v : κ → ℂ} {σ : ℝ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (hσ : 0 ≤ σ) (hs : 0 < s) (hAv : A *ᵥ v = (σ : ℂ) • u) :
    σ / s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hσ hs.le, singularValue_div_le_one hM hN hMN hu hv hAv⟩

/-- First Gram–Schmidt basis vector $|\varpi^1\rangle = M u$. -/
@[expose] def singularWalkBasis1 {α ι : Type*} [Fintype ι] (M : Matrix α ι ℂ) (u : ι → ℂ) :
    α → ℂ := M *ᵥ u

/-- Definitional expansion of `singularWalkBasis1`. -/
lemma singularWalkBasis1_def {α ι : Type*} [Fintype ι] (M : Matrix α ι ℂ) (u : ι → ℂ) :
    singularWalkBasis1 M u = M *ᵥ u := rfl

/-- Coordinate evaluation of `singularWalkBasis1`. -/
@[grind =]
lemma singularWalkBasis1_apply {α ι : Type*} [Fintype ι]
    (M : Matrix α ι ℂ) (u : ι → ℂ) (a : α) : singularWalkBasis1 M u a = (M *ᵥ u) a := rfl

/-- Second Gram–Schmidt basis vector
$|\varpi^2\rangle = \frac{1}{\sqrt{1 - (\sigma/s)^2}}\bigl(N v - (\sigma/s) M u\bigr)$. -/
@[expose] noncomputable def singularWalkBasis2 {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix α ι ℂ) (N : Matrix α κ ℂ) (u : ι → ℂ) (v : κ → ℂ) (σ s : ℝ) : α → ℂ :=
  ((Real.sqrt (1 - (σ / s) ^ 2))⁻¹ : ℂ) • (N *ᵥ v - ((σ / s : ℝ) : ℂ) • (M *ᵥ u))

/-- Definitional expansion of `singularWalkBasis2`. -/
lemma singularWalkBasis2_def {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix α ι ℂ) (N : Matrix α κ ℂ) (u : ι → ℂ) (v : κ → ℂ) (σ s : ℝ) :
    singularWalkBasis2 M N u v σ s =
      ((Real.sqrt (1 - (σ / s) ^ 2))⁻¹ : ℂ) • (N *ᵥ v - ((σ / s : ℝ) : ℂ) • (M *ᵥ u)) := rfl

/-- Coordinate evaluation of `singularWalkBasis2`. -/
@[grind =]
lemma singularWalkBasis2_apply {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix α ι ℂ) (N : Matrix α κ ℂ) (u : ι → ℂ) (v : κ → ℂ) (σ s : ℝ) (a : α) :
    singularWalkBasis2 M N u v σ s a =
      ((Real.sqrt (1 - (σ / s) ^ 2))⁻¹ : ℂ) *
        ((N *ᵥ v) a - ((σ / s : ℝ) : ℂ) * (M *ᵥ u) a) := rfl

private lemma singularWalkBasis_dots {α ι κ : Type*} [Fintype α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : ι → ℂ} {v : κ → ℂ} {σ : ℝ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (hσ : 0 ≤ σ) (hs : 0 < s) (hlt : σ / s < 1) (hAv : A *ᵥ v = (σ : ℂ) • u) :
    star (singularWalkBasis1 M u) ⬝ᵥ singularWalkBasis1 M u = 1 ∧
      star (singularWalkBasis1 M u) ⬝ᵥ singularWalkBasis2 M N u v σ s = 0 ∧
      star (singularWalkBasis2 M N u v σ s) ⬝ᵥ singularWalkBasis1 M u = 0 ∧
      star (singularWalkBasis2 M N u v σ s) ⬝ᵥ singularWalkBasis2 M N u v σ s = 1 := by
  have h11 : star (singularWalkBasis1 M u) ⬝ᵥ singularWalkBasis1 M u = 1 := by
    rw [singularWalkBasis1_def, isometry_mulVec_dotProduct hM, hu]
  have hMNuv : star (M *ᵥ u) ⬝ᵥ (N *ᵥ v) = ((σ / s : ℝ) : ℂ) := by
    rw [cross_isometry_mulVec_dotProduct hMN, hAv, dotProduct_smul, smul_eq_mul, hu, mul_one]
    push_cast; ring
  have h12 : star (singularWalkBasis1 M u) ⬝ᵥ singularWalkBasis2 M N u v σ s = 0 := by
    rw [singularWalkBasis1_def, singularWalkBasis2_def, dotProduct_smul, dotProduct_sub,
      dotProduct_smul, isometry_mulVec_dotProduct hM, hu, hMNuv]; simp
  have hc0 : 0 ≤ σ / s := div_nonneg hσ hs.le
  have hpos : 0 < 1 - (σ / s) ^ 2 := by nlinarith
  have h22 : star (singularWalkBasis2 M N u v σ s) ⬝ᵥ singularWalkBasis2 M N u v σ s = 1 := by
    rw [singularWalkBasis2_def, star_smul, smul_dotProduct, dotProduct_smul,
      residual_dotProduct_self hM hN hMN hu hv hAv, ← Complex.ofReal_inv, Complex.star_def,
      Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne',
      Complex.ofReal_one]
  exact ⟨h11, h12, by rw [dotProduct_comm_star, h12, star_zero], h22⟩

/-- Orthonormality of `{singularWalkBasis1, singularWalkBasis2}` in `EuclideanSpace ℂ α`. -/
theorem singularWalkBasis_orthonormal {α ι κ : Type*} [Fintype α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : ι → ℂ} {v : κ → ℂ} {σ : ℝ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (hσ : 0 ≤ σ) (hs : 0 < s) (hlt : σ / s < 1) (hAv : A *ᵥ v = (σ : ℂ) • u) :
    Orthonormal ℂ
      ![WithLp.toLp 2 (singularWalkBasis1 M u),
        WithLp.toLp 2 (singularWalkBasis2 M N u v σ s)] := by
  obtain ⟨h11, h12, h21, h22⟩ := singularWalkBasis_dots hM hN hMN hu hv hσ hs hlt hAv
  have hn1 : ‖WithLp.toLp 2 (singularWalkBasis1 M u)‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 (singularWalkBasis1 M u)‖ ^ 2 = 1 := by
      rw [norm_sq_toLp_eq_re_dotProduct, h11, Complex.one_re]
    nlinarith [norm_nonneg (WithLp.toLp 2 (singularWalkBasis1 M u))]
  have hn2 : ‖WithLp.toLp 2 (singularWalkBasis2 M N u v σ s)‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 (singularWalkBasis2 M N u v σ s)‖ ^ 2 = 1 := by
      rw [norm_sq_toLp_eq_re_dotProduct, h22, Complex.one_re]
    nlinarith [norm_nonneg (WithLp.toLp 2 (singularWalkBasis2 M N u v σ s))]
  rw [orthonormal_iff_ite]; intro i j
  fin_cases i <;> fin_cases j
  · simp [hn1]
  · simp [inner_toLp_eq_star_dotProduct, h12]
  · simp [inner_toLp_eq_star_dotProduct, h21]
  · simp [hn2]

private lemma isometry_right_eq_basis_comb {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix α ι ℂ) (N : Matrix α κ ℂ) (u : ι → ℂ) (v : κ → ℂ) {σ s : ℝ}
    (hσ : 0 ≤ σ) (hs : 0 < s) (hlt : σ / s < 1) :
    N *ᵥ v = ((σ / s : ℝ) : ℂ) • singularWalkBasis1 M u +
      (Real.sqrt (1 - (σ / s) ^ 2) : ℂ) • singularWalkBasis2 M N u v σ s := by
  have hc0 : 0 ≤ σ / s := div_nonneg hσ hs.le
  have hpos : 0 < 1 - (σ / s) ^ 2 := by nlinarith
  have hmul : (Real.sqrt (1 - (σ / s) ^ 2) : ℂ) *
      ((Real.sqrt (1 - (σ / s) ^ 2) : ℝ) : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos))
  rw [singularWalkBasis1_def, singularWalkBasis2_def, smul_smul, hmul, one_smul]; abel

private lemma cos_two_arccos_eq {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Real.cos (2 * Real.arccos c) = 2 * c ^ 2 - 1 := by
  rw [Real.cos_two_mul, Real.cos_arccos (by linarith) hc1]

private lemma sin_two_arccos_eq {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Real.sin (2 * Real.arccos c) = 2 * c * Real.sqrt (1 - c ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arccos, Real.cos_arccos (by linarith) hc1]; ring

/-- Action of `reflectionWalk M N` on `singularWalkBasis1`. -/
theorem reflectionWalk_mulVec_basis1 {α ι κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : ι → ℂ} {v : κ → ℂ} {σ : ℝ}
    (hσ : 0 ≤ σ) (hs : 0 < s) (hlt : σ / s < 1) (hAu : Aᴴ *ᵥ u = (σ : ℂ) • v) :
    let χ : ℝ := 2 * Real.arccos (σ / s)
    reflectionWalk M N *ᵥ singularWalkBasis1 M u =
      (Real.cos χ : ℂ) • singularWalkBasis1 M u +
        (Real.sin χ : ℂ) • singularWalkBasis2 M N u v σ s := by
  intro χ; have hc0 : 0 ≤ σ / s := div_nonneg hσ hs.le
  rw [cos_two_arccos_eq hc0 hlt.le, sin_two_arccos_eq hc0 hlt.le,
    singularWalkBasis1_def, reflectionWalk_mulVec_left hM hMN hAu,
    isometry_right_eq_basis_comb M N u v hσ hs hlt, singularWalkBasis1_def]
  ext a; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

/-- Action of `reflectionWalk M N` on `singularWalkBasis2`. -/
theorem reflectionWalk_mulVec_basis2 {α ι κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : ι → ℂ} {v : κ → ℂ} {σ : ℝ}
    (hσ : 0 ≤ σ) (hs : 0 < s) (hlt : σ / s < 1)
    (hAv : A *ᵥ v = (σ : ℂ) • u) (hAu : Aᴴ *ᵥ u = (σ : ℂ) • v) :
    let χ : ℝ := 2 * Real.arccos (σ / s)
    reflectionWalk M N *ᵥ singularWalkBasis2 M N u v σ s =
      -(Real.sin χ : ℂ) • singularWalkBasis1 M u +
        (Real.cos χ : ℂ) • singularWalkBasis2 M N u v σ s := by
  intro χ; have hc0 : 0 ≤ σ / s := div_nonneg hσ hs.le
  have hpos : 0 < 1 - (σ / s) ^ 2 := by nlinarith
  let s₀ : ℂ := (Real.sqrt (1 - (σ / s) ^ 2) : ℂ)
  have hs₀_c : s₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)
  have hs₀_sq : s₀ ^ 2 = 1 - ((σ / s : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]; push_cast; ring
  rw [cos_two_arccos_eq hc0 hlt.le, sin_two_arccos_eq hc0 hlt.le,
    singularWalkBasis2_def, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
    reflectionWalk_mulVec_right hN hMN hAv hAu, reflectionWalk_mulVec_left hM hMN hAu,
    singularWalkBasis1_def]
  ext a; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  have hs₀_eq' : (Real.sqrt (1 - ((σ : ℝ) / (s : ℝ)) ^ 2) : ℂ) = s₀ := rfl
  rw [hs₀_eq']
  have h1 : s₀⁻¹ * ((4 * ((σ : ℂ) / s) ^ 2 - 1) * (N *ᵥ v) a - 2 * ((σ : ℂ) / s) * (M *ᵥ u) a -
        ((σ : ℂ) / s) * (2 * ((σ : ℂ) / s) * (N *ᵥ v) a - (M *ᵥ u) a)) -
      (-(2 * ((σ : ℂ) / s) * s₀) * (M *ᵥ u) a +
        (2 * ((σ : ℂ) / s) ^ 2 - 1) * (s₀⁻¹ * ((N *ᵥ v) a - ((σ : ℂ) / s) * (M *ᵥ u) a))) =
      2 * ((σ : ℂ) / s) * (M *ᵥ u) a * s₀⁻¹ * (s₀ ^ 2 - (1 - ((σ : ℂ) / s) ^ 2)) := by
    field_simp [hs₀_c]; ring
  rw [← sub_eq_zero, h1, hs₀_sq]; push_cast; ring

/-- $2 \times 2$ rotation matrix action of `reflectionWalk M N` in
`{singularWalkBasis1, singularWalkBasis2}`. -/
theorem reflectionWalk_mulVec_basis_rotation {α ι κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : ι → ℂ} {v : κ → ℂ} {σ : ℝ}
    (hσ : 0 ≤ σ) (hs : 0 < s) (hlt : σ / s < 1)
    (hAv : A *ᵥ v = (σ : ℂ) • u) (hAu : Aᴴ *ᵥ u = (σ : ℂ) • v) (j : Fin 2) :
    let χ : ℝ := 2 * Real.arccos (σ / s)
    let B : Fin 2 → (α → ℂ) := ![singularWalkBasis1 M u, singularWalkBasis2 M N u v σ s]
    let R : Matrix (Fin 2) (Fin 2) ℂ :=
      !![(Real.cos χ : ℂ), -(Real.sin χ : ℂ); (Real.sin χ : ℂ), (Real.cos χ : ℂ)]
    reflectionWalk M N *ᵥ B j = ∑ i : Fin 2, R i j • B i := by
  intro χ B R; fin_cases j <;> dsimp [B, R, χ]
  · simp [Fin.sum_univ_two, reflectionWalk_mulVec_basis1 hM hMN hσ hs hlt hAu]
  · simp [Fin.sum_univ_two, reflectionWalk_mulVec_basis2 hM hN hMN hσ hs hlt hAv hAu]

/-- Positive-frequency eigenvector $|\lambda^+\rangle = \frac{1}{\sqrt{2}}(|\varpi^1\rangle +
i |\varpi^2\rangle)$ of `reflectionWalk M N`. -/
@[expose] noncomputable def singularWalkEigenvectorPlus {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix α ι ℂ) (N : Matrix α κ ℂ) (u : ι → ℂ) (v : κ → ℂ) (σ s : ℝ) : α → ℂ :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (singularWalkBasis1 M u + Complex.I • singularWalkBasis2 M N u v σ s)

/-- Definitional expansion of `singularWalkEigenvectorPlus`. -/
lemma singularWalkEigenvectorPlus_def {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix α ι ℂ) (N : Matrix α κ ℂ) (u : ι → ℂ) (v : κ → ℂ) (σ s : ℝ) :
    singularWalkEigenvectorPlus M N u v σ s =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
        (singularWalkBasis1 M u + Complex.I • singularWalkBasis2 M N u v σ s) := rfl

/-- Coordinate evaluation of `singularWalkEigenvectorPlus`. -/
@[grind =]
lemma singularWalkEigenvectorPlus_apply {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix α ι ℂ) (N : Matrix α κ ℂ) (u : ι → ℂ) (v : κ → ℂ) (σ s : ℝ) (a : α) :
    singularWalkEigenvectorPlus M N u v σ s a =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        (singularWalkBasis1 M u a + Complex.I * singularWalkBasis2 M N u v σ s a) := rfl

/-- Negative-frequency eigenvector $|\lambda^-\rangle = \frac{1}{\sqrt{2}}(|\varpi^1\rangle -
i |\varpi^2\rangle)$ of `reflectionWalk M N`. -/
@[expose] noncomputable def singularWalkEigenvectorMinus {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix α ι ℂ) (N : Matrix α κ ℂ) (u : ι → ℂ) (v : κ → ℂ) (σ s : ℝ) : α → ℂ :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (singularWalkBasis1 M u - Complex.I • singularWalkBasis2 M N u v σ s)

/-- Definitional expansion of `singularWalkEigenvectorMinus`. -/
lemma singularWalkEigenvectorMinus_def {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix α ι ℂ) (N : Matrix α κ ℂ) (u : ι → ℂ) (v : κ → ℂ) (σ s : ℝ) :
    singularWalkEigenvectorMinus M N u v σ s =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
        (singularWalkBasis1 M u - Complex.I • singularWalkBasis2 M N u v σ s) := rfl

/-- Coordinate evaluation of `singularWalkEigenvectorMinus`. -/
@[grind =]
lemma singularWalkEigenvectorMinus_apply {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix α ι ℂ) (N : Matrix α κ ℂ) (u : ι → ℂ) (v : κ → ℂ) (σ s : ℝ) (a : α) :
    singularWalkEigenvectorMinus M N u v σ s a =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        (singularWalkBasis1 M u a - Complex.I * singularWalkBasis2 M N u v σ s a) := rfl

private lemma singularWalkEigenvectors_dots {α ι κ : Type*} [Fintype α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : ι → ℂ} {v : κ → ℂ} {σ : ℝ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (hσ : 0 ≤ σ) (hs : 0 < s) (hlt : σ / s < 1) (hAv : A *ᵥ v = (σ : ℂ) • u) :
    let evPlus := singularWalkEigenvectorPlus M N u v σ s
    let evMinus := singularWalkEigenvectorMinus M N u v σ s
    star evPlus ⬝ᵥ evPlus = 1 ∧ star evPlus ⬝ᵥ evMinus = 0 ∧
      star evMinus ⬝ᵥ evPlus = 0 ∧ star evMinus ⬝ᵥ evMinus = 1 := by
  intro evPlus evMinus
  obtain ⟨h11, h12, h21, h22⟩ := singularWalkBasis_dots hM hN hMN hu hv hσ hs hlt hAv
  have hpp : star evPlus ⬝ᵥ evPlus = 1 := by
    simp only [evPlus, singularWalkEigenvectorPlus_def, star_smul, star_add, smul_dotProduct,
      dotProduct_smul, add_dotProduct, dotProduct_add, smul_eq_mul, h11, h12, h21, h22,
      Complex.star_def, Complex.conj_I]
    ring_nf; simp [inv_sqrt_two_mul_self, Complex.I_sq]; norm_num
  have hmm : star evMinus ⬝ᵥ evMinus = 1 := by
    simp only [evMinus, singularWalkEigenvectorMinus_def, star_smul, star_sub, smul_dotProduct,
      dotProduct_smul, sub_dotProduct, dotProduct_sub, smul_eq_mul, h11, h12, h21, h22,
      Complex.star_def, Complex.conj_I]
    ring_nf; simp [inv_sqrt_two_mul_self, Complex.I_sq]; norm_num
  have hpm : star evPlus ⬝ᵥ evMinus = 0 := by
    simp only [evPlus, evMinus, singularWalkEigenvectorPlus_def, singularWalkEigenvectorMinus_def,
      star_smul, star_add, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_sub,
      smul_eq_mul, h11, h12, h21, h22, Complex.star_def, Complex.conj_I]
    ring_nf; simp [Complex.I_sq]
  exact ⟨hpp, hpm, by rw [dotProduct_comm_star, hpm, star_zero], hmm⟩

/-- Orthonormality of `{singularWalkEigenvectorPlus, singularWalkEigenvectorMinus}` in
`EuclideanSpace ℂ α`. -/
theorem singularWalkEigenvectors_orthonormal {α ι κ : Type*} [Fintype α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : ι → ℂ} {v : κ → ℂ} {σ : ℝ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (hσ : 0 ≤ σ) (hs : 0 < s) (hlt : σ / s < 1) (hAv : A *ᵥ v = (σ : ℂ) • u) :
    Orthonormal ℂ
      ![WithLp.toLp 2 (singularWalkEigenvectorPlus M N u v σ s),
        WithLp.toLp 2 (singularWalkEigenvectorMinus M N u v σ s)] := by
  obtain ⟨hpp, hpm, hmp, hmm⟩ := singularWalkEigenvectors_dots hM hN hMN hu hv hσ hs hlt hAv
  have hnP : ‖WithLp.toLp 2 (singularWalkEigenvectorPlus M N u v σ s)‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 (singularWalkEigenvectorPlus M N u v σ s)‖ ^ 2 = 1 := by
      rw [norm_sq_toLp_eq_re_dotProduct, hpp, Complex.one_re]
    nlinarith [norm_nonneg (WithLp.toLp 2 (singularWalkEigenvectorPlus M N u v σ s))]
  have hnM : ‖WithLp.toLp 2 (singularWalkEigenvectorMinus M N u v σ s)‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 (singularWalkEigenvectorMinus M N u v σ s)‖ ^ 2 = 1 := by
      rw [norm_sq_toLp_eq_re_dotProduct, hmm, Complex.one_re]
    nlinarith [norm_nonneg (WithLp.toLp 2 (singularWalkEigenvectorMinus M N u v σ s))]
  rw [orthonormal_iff_ite]; intro i j
  fin_cases i <;> fin_cases j
  · simp [hnP]
  · simp [inner_toLp_eq_star_dotProduct, hpm]
  · simp [inner_toLp_eq_star_dotProduct, hmp]
  · simp [hnM]

/-- Eigenvalue equation $W |\lambda^+\rangle = e^{-i \chi} |\lambda^+\rangle$. -/
theorem reflectionWalk_mulVec_eigenvectorPlus {α ι κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : ι → ℂ} {v : κ → ℂ} {σ : ℝ}
    (hσ : 0 ≤ σ) (hs : 0 < s) (hlt : σ / s < 1)
    (hAv : A *ᵥ v = (σ : ℂ) • u) (hAu : Aᴴ *ᵥ u = (σ : ℂ) • v) :
    let χ : ℝ := 2 * Real.arccos (σ / s)
    reflectionWalk M N *ᵥ singularWalkEigenvectorPlus M N u v σ s =
      Complex.exp (-Complex.I * (χ : ℂ)) • singularWalkEigenvectorPlus M N u v σ s := by
  intro χ
  rw [singularWalkEigenvectorPlus_def, Matrix.mulVec_smul, Matrix.mulVec_add,
    Matrix.mulVec_smul, reflectionWalk_mulVec_basis1 hM hMN hσ hs hlt hAu,
    reflectionWalk_mulVec_basis2 hM hN hMN hσ hs hlt hAv hAu]
  have hexp : Complex.exp (-Complex.I * (χ : ℂ)) =
      (Real.cos χ : ℂ) - (Real.sin χ : ℂ) * Complex.I := by
    rw [show (-Complex.I * (χ : ℂ)) = ((-χ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  rw [hexp]; ext a; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  linear_combination ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
    (singularWalkBasis2 M N u v σ s a) * (Real.sin χ : ℂ) * Complex.I_sq

/-- Eigenvalue equation $W |\lambda^-\rangle = e^{+i \chi} |\lambda^-\rangle$. -/
theorem reflectionWalk_mulVec_eigenvectorMinus {α ι κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : ι → ℂ} {v : κ → ℂ} {σ : ℝ}
    (hσ : 0 ≤ σ) (hs : 0 < s) (hlt : σ / s < 1)
    (hAv : A *ᵥ v = (σ : ℂ) • u) (hAu : Aᴴ *ᵥ u = (σ : ℂ) • v) :
    let χ : ℝ := 2 * Real.arccos (σ / s)
    reflectionWalk M N *ᵥ singularWalkEigenvectorMinus M N u v σ s =
      Complex.exp (Complex.I * (χ : ℂ)) • singularWalkEigenvectorMinus M N u v σ s := by
  intro χ
  rw [singularWalkEigenvectorMinus_def, Matrix.mulVec_smul, Matrix.mulVec_sub,
    Matrix.mulVec_smul, reflectionWalk_mulVec_basis1 hM hMN hσ hs hlt hAu,
    reflectionWalk_mulVec_basis2 hM hN hMN hσ hs hlt hAv hAu]
  have hexp : Complex.exp (Complex.I * (χ : ℂ)) =
      (Real.cos χ : ℂ) + (Real.sin χ : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (χ : ℂ), Complex.exp_mul_I]; simp
  rw [hexp]; ext a; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  linear_combination ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
    (singularWalkBasis2 M N u v σ s a) * (Real.sin χ : ℂ) * Complex.I_sq

/-- Spectral expansion $M u = \frac{1}{\sqrt{2}}(|\lambda^+\rangle + |\lambda^-\rangle)$. -/
theorem isometry_mulVec_left_eq_eigenvectors {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix α ι ℂ) (N : Matrix α κ ℂ) (u : ι → ℂ) (v : κ → ℂ) (σ s : ℝ) :
    M *ᵥ u = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
      (singularWalkEigenvectorPlus M N u v σ s + singularWalkEigenvectorMinus M N u v σ s) := by
  ext a; simp only [Pi.smul_apply, Pi.add_apply, singularWalkEigenvectorPlus_apply,
    singularWalkEigenvectorMinus_apply, singularWalkBasis1_apply, smul_eq_mul]
  linear_combination -(M *ᵥ u) a * (2 : ℂ) * inv_sqrt_two_mul_self

/-- Spectral expansion
$N v = \frac{1}{\sqrt{2}}\bigl(e^{-i \arccos(\sigma/s)} |\lambda^+\rangle +
e^{+i \arccos(\sigma/s)} |\lambda^-\rangle\bigr)$. -/
theorem isometry_mulVec_right_eq_eigenvectors {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix α ι ℂ) (N : Matrix α κ ℂ) (u : ι → ℂ) (v : κ → ℂ) {σ s : ℝ}
    (hσ : 0 ≤ σ) (hs : 0 < s) (hlt : σ / s < 1) :
    N *ᵥ v = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
      (Complex.exp (-Complex.I * (Real.arccos (σ / s) : ℂ)) •
          singularWalkEigenvectorPlus M N u v σ s +
        Complex.exp (Complex.I * (Real.arccos (σ / s) : ℂ)) •
          singularWalkEigenvectorMinus M N u v σ s) := by
  have hc0 : 0 ≤ σ / s := div_nonneg hσ hs.le
  have hexp_plus : Complex.exp (-Complex.I * (Real.arccos (σ / s) : ℂ)) =
      ((σ / s : ℝ) : ℂ) - (Real.sqrt (1 - (σ / s) ^ 2) : ℂ) * Complex.I := by
    rw [show (-Complex.I * (Real.arccos (σ / s) : ℂ)) =
        ((-Real.arccos (σ / s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arccos (by linarith) hlt.le,
      Real.sin_arccos]
    push_cast; ring
  have hexp_minus : Complex.exp (Complex.I * (Real.arccos (σ / s) : ℂ)) =
      ((σ / s : ℝ) : ℂ) + (Real.sqrt (1 - (σ / s) ^ 2) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_arccos (by linarith) hlt.le, Real.sin_arccos]
  rw [hexp_plus, hexp_minus, isometry_right_eq_basis_comb M N u v hσ hs hlt]
  ext a; simp only [Pi.smul_apply, Pi.add_apply, singularWalkEigenvectorPlus_apply,
    singularWalkEigenvectorMinus_apply, singularWalkBasis1_apply, smul_eq_mul]
  calc ((σ / s : ℝ) : ℂ) * (M *ᵥ u) a +
        (Real.sqrt (1 - (σ / s) ^ 2) : ℂ) * singularWalkBasis2 M N u v σ s a
      = (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
          (2 * ((σ / s : ℝ) : ℂ) * (M *ᵥ u) a -
            2 * (Real.sqrt (1 - (σ / s) ^ 2) : ℂ) * singularWalkBasis2 M N u v σ s a *
              Complex.I ^ 2) := by
          rw [inv_sqrt_two_mul_self, Complex.I_sq]; ring
    _ = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
          ((((σ / s : ℝ) : ℂ) - (Real.sqrt (1 - (σ / s) ^ 2) : ℂ) * Complex.I) *
              (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
                ((M *ᵥ u) a + Complex.I * singularWalkBasis2 M N u v σ s a)) +
            (((σ / s : ℝ) : ℂ) + (Real.sqrt (1 - (σ / s) ^ 2) : ℂ) * Complex.I) *
              (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
                ((M *ᵥ u) a - Complex.I * singularWalkBasis2 M N u v σ s a))) := by
          ring

end InvariantSubspace

/-! ### Exact Unitary Singular Vector Transition -/

section SingularVectorTransition

private lemma singular_family_cross_dots {α ι κ : Type*} {r : ℕ} [Fintype α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : Fin r → (ι → ℂ)} {v : Fin r → (κ → ℂ)} {σ : Fin r → ℝ}
    (hu : ∀ k k', star (u k) ⬝ᵥ u k' = if k = k' then 1 else 0)
    (hv : ∀ k k', star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0)
    (hAv : ∀ k, A *ᵥ v k = (σ k : ℂ) • u k) {k k' : Fin r} (hne : k ≠ k') :
    star (M *ᵥ u k) ⬝ᵥ (M *ᵥ u k') = 0 ∧ star (N *ᵥ v k) ⬝ᵥ (N *ᵥ v k') = 0 ∧
      star (M *ᵥ u k) ⬝ᵥ (N *ᵥ v k') = 0 ∧ star (N *ᵥ v k) ⬝ᵥ (M *ᵥ u k') = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isometry_mulVec_dotProduct hM, hu k k']; simp [hne]
  · rw [isometry_mulVec_dotProduct hN, hv k k']; simp [hne]
  · rw [cross_isometry_mulVec_dotProduct hMN, hAv k', dotProduct_smul, smul_eq_mul, hu k k']
    simp [hne]
  · rw [dotProduct_comm_star, cross_isometry_mulVec_dotProduct hMN, hAv k, dotProduct_smul,
      smul_eq_mul, hu k' k]
    simp [hne.symm]

/-- Pairwise dot-product orthogonality of $\mathrm{span}\{M u_k, N v_k\}$ across $k \ne k'$. -/
theorem singularSubspace_dot_eq_zero_of_ne {α ι κ : Type*} {r : ℕ} [Fintype α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : Fin r → (ι → ℂ)} {v : Fin r → (κ → ℂ)} {σ : Fin r → ℝ}
    (hu : ∀ k k', star (u k) ⬝ᵥ u k' = if k = k' then 1 else 0)
    (hv : ∀ k k', star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0)
    (hAv : ∀ k, A *ᵥ v k = (σ k : ℂ) • u k) {k k' : Fin r} (hne : k ≠ k') {x y : α → ℂ}
    (hx : x ∈ Submodule.span ℂ {M *ᵥ u k, N *ᵥ v k})
    (hy : y ∈ Submodule.span ℂ {M *ᵥ u k', N *ᵥ v k'}) : star x ⬝ᵥ y = 0 := by
  obtain ⟨hMM, hNN, hMNkk', hNMkk'⟩ := singular_family_cross_dots hM hN hMN hu hv hAv hne
  induction hx using Submodule.span_induction with
  | mem z hz =>
    rcases hz with rfl | rfl
    · induction hy using Submodule.span_induction with
      | mem w hw => rcases hw with rfl | rfl <;> assumption
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [dotProduct_add, ih₁, ih₂, add_zero]
      | smul _ _ _ ih => rw [dotProduct_smul, ih, smul_zero]
    · induction hy using Submodule.span_induction with
      | mem w hw => rcases hw with rfl | rfl <;> assumption
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [dotProduct_add, ih₁, ih₂, add_zero]
      | smul _ _ _ ih => rw [dotProduct_smul, ih, smul_zero]
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [star_add, add_dotProduct, ih₁, ih₂, add_zero]
  | smul _ _ _ ih => rw [star_smul, smul_dotProduct, ih, smul_zero]

/-- Pairwise Hilbert-space orthogonality of $\mathrm{span}\{M u_k, N v_k\} \subset \ell^2(\alpha)$
across $k \ne k'$. -/
theorem singularSubspace_pairwise_orthogonal {α ι κ : Type*} {r : ℕ} [Fintype α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : Fin r → (ι → ℂ)} {v : Fin r → (κ → ℂ)} {σ : Fin r → ℝ}
    (hu : ∀ k k', star (u k) ⬝ᵥ u k' = if k = k' then 1 else 0)
    (hv : ∀ k k', star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0)
    (hAv : ∀ k, A *ᵥ v k = (σ k : ℂ) • u k) :
    Pairwise fun k k' : Fin r ↦
      ∀ x ∈ Submodule.span ℂ {WithLp.toLp 2 (M *ᵥ u k), WithLp.toLp 2 (N *ᵥ v k)},
      ∀ y ∈ Submodule.span ℂ {WithLp.toLp 2 (M *ᵥ u k'), WithLp.toLp 2 (N *ᵥ v k')},
      ⟪x, y⟫_ℂ = 0 := by
  intro k k' hne x hx y hy
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  let toPi : EuclideanSpace ℂ α →ₗ[ℂ] (α → ℂ) :=
    { toFun := fun z ↦ z.ofLp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hmap : ∀ z : EuclideanSpace ℂ α, ∀ m : Fin r,
      z ∈ Submodule.span ℂ {WithLp.toLp 2 (M *ᵥ u m), WithLp.toLp 2 (N *ᵥ v m)} →
      z.ofLp ∈ Submodule.span ℂ {M *ᵥ u m, N *ᵥ v m} := fun z m hz ↦ by
    have hmem : toPi z ∈ Submodule.map toPi
        (Submodule.span ℂ {WithLp.toLp 2 (M *ᵥ u m), WithLp.toLp 2 (N *ᵥ v m)}) :=
      Submodule.mem_map_of_mem hz
    rw [Submodule.map_span, Set.image_insert_eq, Set.image_singleton] at hmem; exact hmem
  exact singularSubspace_dot_eq_zero_of_ne hM hN hMN hu hv hAv hne (hmap x k hx) (hmap y k' hy)

private lemma eigenvector_mem_singularSubspace {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix α ι ℂ) (N : Matrix α κ ℂ) (u : ι → ℂ) (v : κ → ℂ) (σ s : ℝ) (b : Bool) :
    (if b then singularWalkEigenvectorPlus M N u v σ s
      else singularWalkEigenvectorMinus M N u v σ s) ∈ Submodule.span ℂ {M *ᵥ u, N *ᵥ v} := by
  have hMmem : M *ᵥ u ∈ Submodule.span ℂ {M *ᵥ u, N *ᵥ v} :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hNmem : N *ᵥ v ∈ Submodule.span ℂ {M *ᵥ u, N *ᵥ v} :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h2mem : singularWalkBasis2 M N u v σ s ∈ Submodule.span ℂ {M *ᵥ u, N *ᵥ v} := by
    rw [singularWalkBasis2_def]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hNmem (Submodule.smul_mem _ _ hMmem))
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, singularWalkEigenvectorMinus_def]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hMmem (Submodule.smul_mem _ _ h2mem))
  · simp only [↓reduceIte, singularWalkEigenvectorPlus_def]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hMmem (Submodule.smul_mem _ _ h2mem))

/-- Active reflection-walk eigenvector family indexed by `(k, ±)`. -/
@[expose] noncomputable def activeEigenvectorFamily {α ι κ : Type*} {r : ℕ}
    [Fintype ι] [Fintype κ] (M : Matrix α ι ℂ) (N : Matrix α κ ℂ)
    (u : Fin r → (ι → ℂ)) (v : Fin r → (κ → ℂ)) (σ : Fin r → ℝ) (s : ℝ) :
    (Fin r × Bool) → (α → ℂ) :=
  fun j ↦ if σ j.1 / s < 1 then
    (if j.2 then singularWalkEigenvectorPlus M N (u j.1) (v j.1) (σ j.1) s
      else singularWalkEigenvectorMinus M N (u j.1) (v j.1) (σ j.1) s)
  else 0

/-- Active phase rotation factor $e^{\mp i \chi_k / 2}$ indexed by `(k, ±)`. -/
@[expose] noncomputable def activePhaseFactor {r : ℕ} (σ : Fin r → ℝ) (s : ℝ) :
    (Fin r × Bool) → ℂ :=
  fun j ↦ if σ j.1 / s < 1 then
    (if j.2 then Complex.exp (-Complex.I * (Real.arccos (σ j.1 / s) : ℂ))
      else Complex.exp (Complex.I * (Real.arccos (σ j.1 / s) : ℂ)))
  else 1

/-- Unitary singular vector transition operator $R_{\mathrm{phase}} \in \mathrm{U}(\alpha)$. -/
@[expose] noncomputable def singularVectorTransitionUnitary {α ι κ : Type*} {r : ℕ}
    [DecidableEq α] [Fintype ι] [Fintype κ]
    (M : Matrix α ι ℂ) (N : Matrix α κ ℂ)
    (u : Fin r → (ι → ℂ)) (v : Fin r → (κ → ℂ)) (σ : Fin r → ℝ) (s : ℝ) : Matrix α α ℂ :=
  1 + ∑ j : Fin r × Bool,
    (activePhaseFactor σ s j - 1) •
      Matrix.vecMulVec (activeEigenvectorFamily M N u v σ s j)
        (star (activeEigenvectorFamily M N u v σ s j))

/-- Definitional expansion of `singularVectorTransitionUnitary`. -/
lemma singularVectorTransitionUnitary_def {α ι κ : Type*} {r : ℕ}
    [DecidableEq α] [Fintype ι] [Fintype κ]
    (M : Matrix α ι ℂ) (N : Matrix α κ ℂ)
    (u : Fin r → (ι → ℂ)) (v : Fin r → (κ → ℂ)) (σ : Fin r → ℝ) (s : ℝ) :
    singularVectorTransitionUnitary M N u v σ s =
      1 + ∑ j : Fin r × Bool,
        (activePhaseFactor σ s j - 1) •
          Matrix.vecMulVec (activeEigenvectorFamily M N u v σ s j)
            (star (activeEigenvectorFamily M N u v σ s j)) := rfl

private lemma activeEigenvectorFamily_orth {α ι κ : Type*} {r : ℕ} [Fintype α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : Fin r → (ι → ℂ)} {v : Fin r → (κ → ℂ)} {σ : Fin r → ℝ}
    (hu : ∀ k k', star (u k) ⬝ᵥ u k' = if k = k' then 1 else 0)
    (hv : ∀ k k', star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0)
    (hσ : ∀ k, 0 ≤ σ k) (hs : 0 < s) (hAv : ∀ k, A *ᵥ v k = (σ k : ℂ) • u k)
    (j₁ j₂ : Fin r × Bool) (hne : j₁ ≠ j₂) :
    star (activeEigenvectorFamily M N u v σ s j₁) ⬝ᵥ
      activeEigenvectorFamily M N u v σ s j₂ = 0 := by
  rcases j₁ with ⟨k₁, b₁⟩; rcases j₂ with ⟨k₂, b₂⟩
  by_cases h1 : σ k₁ / s < 1
  · by_cases h2 : σ k₂ / s < 1
    · by_cases hk : k₁ = k₂
      · subst hk
        have hb : b₁ ≠ b₂ := fun h ↦ hne (by subst h; rfl)
        obtain ⟨_, hpm, hmp, _⟩ := singularWalkEigenvectors_dots hM hN hMN
          (by simpa using hu k₁ k₁) (by simpa using hv k₁ k₁) (hσ k₁) hs h1 (hAv k₁)
        cases b₁ <;> cases b₂ <;> simp_all [activeEigenvectorFamily]
      · simp only [activeEigenvectorFamily, h1, h2, ↓reduceIte]
        exact singularSubspace_dot_eq_zero_of_ne hM hN hMN hu hv hAv hk
          (eigenvector_mem_singularSubspace M N (u k₁) (v k₁) (σ k₁) s b₁)
          (eigenvector_mem_singularSubspace M N (u k₂) (v k₂) (σ k₂) s b₂)
    · simp [activeEigenvectorFamily, h2]
  · simp [activeEigenvectorFamily, h1]

private lemma rankOne_unitary_update_mem_unitaryGroup {α J : Type*}
    [Fintype α] [DecidableEq α] [Fintype J] (w : J → (α → ℂ)) (μ : J → ℂ)
    (hw_orth : ∀ j₁ j₂, j₁ ≠ j₂ → star (w j₁) ⬝ᵥ w j₂ = 0)
    (hw_norm : ∀ j, (μ j - 1) • (star (w j) ⬝ᵥ w j) = μ j - 1)
    (hμ : ∀ j, μ j * star (μ j) = 1) :
    (1 + ∑ j : J, (μ j - 1) • Matrix.vecMulVec (w j) (star (w j))) ∈
      Matrix.unitaryGroup α ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  let P : J → Matrix α α ℂ := fun j ↦ Matrix.vecMulVec (w j) (star (w j))
  have hPh : ∀ j, (P j)ᴴ = P j := fun j ↦ by
    ext a b; simp [P, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hP_entry : ∀ j₁ j₂ a b, (P j₁ * P j₂) a b =
      w j₁ a * (star (w j₁) ⬝ᵥ w j₂) * star (w j₂ b) := fun j₁ j₂ a b ↦ by
    simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hP_off : ∀ j₁ j₂, j₁ ≠ j₂ → P j₁ * P j₂ = 0 := fun j₁ j₂ hne ↦ by
    ext a b; simp [hP_entry j₁ j₂ a b, hw_orth j₁ j₂ hne]
  have hP_diag : ∀ j, (μ j - 1) • (P j * P j) = (μ j - 1) • P j := fun j ↦ by
    ext a b; simp only [Matrix.smul_apply, hP_entry j j a b, P, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul]
    have h := hw_norm j; rw [smul_eq_mul] at h
    calc (μ j - 1) * (w j a * (star (w j) ⬝ᵥ w j) * star (w j b))
        = w j a * ((μ j - 1) * (star (w j) ⬝ᵥ w j)) * star (w j b) := by ring
      _ = (μ j - 1) * (w j a * star (w j b)) := by rw [h]; ring
  have hUh : (1 + ∑ j : J, (μ j - 1) • P j)ᴴ = 1 + ∑ j : J, (star (μ j) - 1) • P j := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_sum,
      Matrix.conjTranspose_smul, hPh, star_sub, star_one]
  rw [hUh]
  let S₁ := ∑ j₁ : J, (μ j₁ - 1) • P j₁
  let S₂ := ∑ j₂ : J, (star (μ j₂) - 1) • P j₂
  have hexpand : (1 + S₁) * (1 + S₂) = 1 + (S₁ + (S₂ + S₁ * S₂)) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]; abel
  have hprod : S₁ * S₂ = ∑ j : J, ((μ j - 1) * (star (μ j) - 1)) • P j := by
    simp only [S₁, S₂, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_eq_single j₁]
    · ext a b; simp only [Matrix.smul_apply, smul_eq_mul]
      have h := congrArg (fun M : Matrix α α ℂ ↦ M a b) (hP_diag j₁)
      simp only [Matrix.smul_apply, smul_eq_mul] at h
      linear_combination (star (μ j₁) - 1) * h
    · intro j₂ _ hne; rw [hP_off j₂ j₁ hne, smul_zero]
    · intro hmem; exact absurd (Finset.mem_univ j₁) hmem
  have hcombine : S₁ + (S₂ + ∑ j : J, ((μ j - 1) * (star (μ j) - 1)) • P j) =
      ∑ j : J, ((μ j - 1) + (star (μ j) - 1) + (μ j - 1) * (star (μ j) - 1)) • P j := by
    simp only [S₁, S₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_smul, ← add_smul, add_assoc]
  have hzero : ∀ j : J, (μ j - 1) + (star (μ j) - 1) + (μ j - 1) * (star (μ j) - 1) = 0 :=
    fun j ↦ by
      have h1 : (μ j - 1) + (star (μ j) - 1) + (μ j - 1) * (star (μ j) - 1) =
          μ j * star (μ j) - 1 := by ring
      rw [h1, hμ j, sub_self]
  rw [hexpand, hprod, hcombine]; simp only [hzero, zero_smul, Finset.sum_const_zero, add_zero]

/-- `singularVectorTransitionUnitary M N u v σ s ∈ Matrix.unitaryGroup α ℂ`. -/
theorem singularVectorTransitionUnitary_mem_unitaryGroup {α ι κ : Type*} {r : ℕ}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : Fin r → (ι → ℂ)} {v : Fin r → (κ → ℂ)} {σ : Fin r → ℝ}
    (hu : ∀ k k', star (u k) ⬝ᵥ u k' = if k = k' then 1 else 0)
    (hv : ∀ k k', star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0)
    (hσ : ∀ k, 0 ≤ σ k) (hs : 0 < s) (hAv : ∀ k, A *ᵥ v k = (σ k : ℂ) • u k) :
    singularVectorTransitionUnitary M N u v σ s ∈ Matrix.unitaryGroup α ℂ := by
  rw [singularVectorTransitionUnitary_def]
  refine rankOne_unitary_update_mem_unitaryGroup
    (activeEigenvectorFamily M N u v σ s) (activePhaseFactor σ s)
    (activeEigenvectorFamily_orth hM hN hMN hu hv hσ hs hAv) (fun j ↦ ?_) (fun j ↦ ?_)
  · rcases j with ⟨k, b⟩
    by_cases hk : σ k / s < 1
    · obtain ⟨hpp, _, _, hmm⟩ := singularWalkEigenvectors_dots hM hN hMN
        (by simpa using hu k k) (by simpa using hv k k) (hσ k) hs hk (hAv k)
      cases b <;> simp [activeEigenvectorFamily, hk, hpp, hmm]
    · simp [activePhaseFactor, hk]
  · rcases j with ⟨k, b⟩
    by_cases hk : σ k / s < 1
    · cases b <;>
        simp [activePhaseFactor, hk, ← Complex.exp_conj, Complex.conj_ofReal, ← Complex.exp_add]
    · simp [activePhaseFactor, hk]

private lemma vecMulVec_mulVec_eq {α : Type*} [Fintype α] (w₁ w₂ x : α → ℂ) :
    Matrix.vecMulVec w₁ w₂ *ᵥ x = (w₂ ⬝ᵥ x) • w₁ := by
  ext a; simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Exact singular vector transition: `singularVectorTransitionUnitary M N u v σ s *ᵥ (M *ᵥ u k) =
N *ᵥ v k` for every $k \in \mathrm{Fin}\,r$. -/
theorem singularVectorTransitionUnitary_mulVec {α ι κ : Type*} {r : ℕ}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : Fin r → (ι → ℂ)} {v : Fin r → (κ → ℂ)} {σ : Fin r → ℝ}
    (hu : ∀ k k', star (u k) ⬝ᵥ u k' = if k = k' then 1 else 0)
    (hv : ∀ k k', star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0)
    (hσ : ∀ k, 0 ≤ σ k) (hs : 0 < s) (hAv : ∀ k, A *ᵥ v k = (σ k : ℂ) • u k) (k : Fin r) :
    singularVectorTransitionUnitary M N u v σ s *ᵥ (M *ᵥ u k) = N *ᵥ v k := by
  rw [singularVectorTransitionUnitary_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec, vecMulVec_mulVec_eq, smul_smul]
  have hother : ∀ k' : Fin r, k' ≠ k → ∀ b : Bool,
      star (activeEigenvectorFamily M N u v σ s (k', b)) ⬝ᵥ (M *ᵥ u k) = 0 := fun k' hne b ↦ by
    by_cases hk' : σ k' / s < 1
    · simp only [activeEigenvectorFamily, hk', ↓reduceIte]
      exact singularSubspace_dot_eq_zero_of_ne hM hN hMN hu hv hAv hne
        (eigenvector_mem_singularSubspace M N (u k') (v k') (σ k') s b)
        (Submodule.subset_span (Set.mem_insert _ _))
    · simp [activeEigenvectorFamily, hk']
  have hsum : (∑ j : Fin r × Bool,
      ((activePhaseFactor σ s j - 1) *
        (star (activeEigenvectorFamily M N u v σ s j) ⬝ᵥ (M *ᵥ u k))) •
        activeEigenvectorFamily M N u v σ s j) =
      ∑ b : Bool,
        ((activePhaseFactor σ s (k, b) - 1) *
          (star (activeEigenvectorFamily M N u v σ s (k, b)) ⬝ᵥ (M *ᵥ u k))) •
          activeEigenvectorFamily M N u v σ s (k, b) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun b _ ↦ by rw [hother k' hk' b, mul_zero, zero_smul]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  rw [hsum, Fintype.sum_bool]
  have huk : star (u k) ⬝ᵥ u k = 1 := by simpa using hu k k
  have hvk : star (v k) ⬝ᵥ v k = 1 := by simpa using hv k k
  by_cases hk : σ k / s < 1
  · obtain ⟨hpp, hpm, hmp, hmm⟩ :=
      singularWalkEigenvectors_dots hM hN hMN huk hvk (hσ k) hs hk (hAv k)
    have hMu := isometry_mulVec_left_eq_eigenvectors M N (u k) (v k) (σ k) s
    have hdotP : star (singularWalkEigenvectorPlus M N (u k) (v k) (σ k) s) ⬝ᵥ (M *ᵥ u k) =
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
      rw [hMu, dotProduct_smul, dotProduct_add, hpp, hpm, add_zero, smul_eq_mul, mul_one]
    have hdotM : star (singularWalkEigenvectorMinus M N (u k) (v k) (σ k) s) ⬝ᵥ (M *ᵥ u k) =
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
      rw [hMu, dotProduct_smul, dotProduct_add, hmp, hmm, zero_add, smul_eq_mul, mul_one]
    have hfalse : (false = true) = False := by decide
    simp only [activeEigenvectorFamily, activePhaseFactor, hk, hfalse, ↓reduceIte, hdotP, hdotM]
    rw [isometry_mulVec_right_eq_eigenvectors M N (u k) (v k) (hσ k) hs hk]
    nth_rw 1 [hMu]; ext a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · have hle : σ k / s ≤ 1 := singularValue_div_le_one hM hN hMN huk hvk (hAv k)
    have heq1 : σ k / s = 1 := le_antisymm hle (not_lt.mp hk)
    simp only [activePhaseFactor, hk, ↓reduceIte, sub_self, zero_mul, zero_smul, add_zero]
    have hres0 : star (N *ᵥ v k - M *ᵥ u k) ⬝ᵥ (N *ᵥ v k - M *ᵥ u k) = 0 := by
      simpa [heq1] using residual_dotProduct_self hM hN hMN huk hvk (hAv k)
    exact (sub_eq_zero.mp (eq_zero_of_dotProduct_self_eq_zero hres0)).symm

/-- Conjugated action $(N^H U M) \sum_k \beta_k u_k = \sum_k \beta_k v_k$. -/
theorem singularVectorTransitionUnitary_conj_mulVec {α ι κ : Type*} {r : ℕ}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : Fin r → (ι → ℂ)} {v : Fin r → (κ → ℂ)} {σ : Fin r → ℝ}
    (hu : ∀ k k', star (u k) ⬝ᵥ u k' = if k = k' then 1 else 0)
    (hv : ∀ k k', star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0)
    (hσ : ∀ k, 0 ≤ σ k) (hs : 0 < s) (hAv : ∀ k, A *ᵥ v k = (σ k : ℂ) • u k)
    (β : Fin r → ℂ) :
    (Nᴴ * singularVectorTransitionUnitary M N u v σ s * M) *ᵥ (∑ k, β k • u k) =
      ∑ k, β k • v k := by
  rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mulVec_smul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    singularVectorTransitionUnitary_mulVec hM hN hMN hu hv hσ hs hAv k,
    Matrix.mulVec_mulVec, hN, Matrix.one_mulVec]

end SingularVectorTransition


/-! ### Non-Vacuity and Concrete `Fin 2` / `Fin 4` Witnesses -/

section Witnesses

private lemma fin_two_hadamard_isometry_mul :
    let N : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    Nᴴ * N = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Complex.conj_ofReal]
  linear_combination 2 * inv_sqrt_two_mul_self

-- Concrete `Fin 2` reflection witness: `reflectSubspace M` on
-- $M = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 \\ 1 \end{pmatrix}$ is the Pauli-$X$ matrix.
example :
    let M : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    Mᴴ * M = 1 ∧ reflectSubspace M ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      reflectSubspace M = !![(0 : ℂ), 1; 1, 0] ∧
      reflectSubspace M *ᵥ ![1, 1] = ![1, 1] ∧ reflectSubspace M *ᵥ ![1, -1] = -![1, -1] := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  have hM : Mᴴ * M = 1 := fin_two_hadamard_isometry_mul
  have hmat : reflectSubspace M = !![(0 : ℂ), 1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, reflectSubspace_apply, Matrix.mul_apply, Complex.conj_ofReal] <;>
      linear_combination 2 * inv_sqrt_two_mul_self
  have hfix : reflectSubspace M *ᵥ ![1, 1] = ![1, 1] := by
    rw [hmat]; ext i; fin_cases i <;> simp [Matrix.mulVec]
  have hneg : reflectSubspace M *ᵥ ![1, -1] = -![1, -1] := by
    apply reflectSubspace_mulVec_orthogonal M
    ext i; fin_cases i; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.conj_ofReal]
  exact ⟨hM, reflectSubspace_mem_unitaryGroup hM, hmat, hfix, hneg⟩

-- Concrete `Fin 2` Szegedy reflection-walk rotation witness with $\sigma / s = 1/\sqrt{2}$.
example :
    let M : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]
    let N : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    let u : Fin 1 → (Fin 1 → ℂ) := fun _ _ ↦ 1
    let v : Fin 1 → (Fin 1 → ℂ) := fun _ _ ↦ 1
    let σ : Fin 1 → ℝ := fun _ ↦ (Real.sqrt 2 : ℝ)⁻¹
    Mᴴ * M = 1 ∧ Nᴴ * N = 1 ∧ Mᴴ * N = ((1⁻¹ : ℝ) : ℂ) • A ∧
      reflectionWalk M N = !![(0 : ℂ), -1; 1, 0] ∧
      singularVectorTransitionUnitary M N u v σ 1 ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      singularVectorTransitionUnitary M N u v σ 1 *ᵥ (M *ᵥ u 0) = N *ᵥ v 0 := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]
  let N : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  let u : Fin 1 → (Fin 1 → ℂ) := fun _ _ ↦ 1
  let v : Fin 1 → (Fin 1 → ℂ) := fun _ _ ↦ 1
  let σ : Fin 1 → ℝ := fun _ ↦ (Real.sqrt 2 : ℝ)⁻¹
  have hM : Mᴴ * M = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  have hN : Nᴴ * N = 1 := fin_two_hadamard_isometry_mul
  have hMN : Mᴴ * N = ((1⁻¹ : ℝ) : ℂ) • A := by
    ext i j; fin_cases i; fin_cases j; simp [M, N, A, Matrix.mul_apply, Fin.sum_univ_two]
  have hW : reflectionWalk M N = !![(0 : ℂ), -1; 1, 0] := by
    have hsq : (((Real.sqrt 2 : ℝ) : ℂ) ^ 2)⁻¹ * 2 = (1 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [M, N, reflectionWalk_apply, reflectSubspace_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Complex.conj_ofReal]; ring_nf; simp [hsq])
  have hu : ∀ k k' : Fin 1, star (u k) ⬝ᵥ u k' = if k = k' then 1 else 0 := fun k k' ↦ by
    fin_cases k; fin_cases k'; simp [u, dotProduct]
  have hv : ∀ k k' : Fin 1, star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0 := fun k k' ↦ by
    fin_cases k; fin_cases k'; simp [v, dotProduct]
  have hσ : ∀ k : Fin 1, 0 ≤ σ k := fun _ ↦ by positivity
  have hAv : ∀ k : Fin 1, A *ᵥ v k = (σ k : ℂ) • u k := fun k ↦ by
    fin_cases k; ext i; fin_cases i; simp [A, u, v, σ, Matrix.mulVec, dotProduct]
  exact ⟨hM, hN, hMN, hW,
    singularVectorTransitionUnitary_mem_unitaryGroup hM hN hMN hu hv hσ one_pos hAv,
    singularVectorTransitionUnitary_mulVec hM hN hMN hu hv hσ one_pos hAv 0⟩

-- Concrete `Fin 4` two-singular-value witness simultaneously exercising $\sigma_0 / s = 1$
-- and $\sigma_1 = 0$.
example :
    let M : Matrix (Fin 4) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if (j = 0 ∧ i = 0) ∨ (j = 1 ∧ i = 2) then 1 else 0
    let N : Matrix (Fin 4) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if (j = 0 ∧ i = 0) ∨ (j = 1 ∧ i = 3) then 1 else 0
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    let u : Fin 2 → (Fin 2 → ℂ) := fun k ↦ Pi.single k 1
    let v : Fin 2 → (Fin 2 → ℂ) := fun k ↦ Pi.single k 1
    let σ : Fin 2 → ℝ := ![1, 0]
    Mᴴ * M = 1 ∧ Nᴴ * N = 1 ∧ Mᴴ * N = ((1⁻¹ : ℝ) : ℂ) • A ∧
      reflectionWalk M N ∈ Matrix.unitaryGroup (Fin 4) ℂ ∧
      singularVectorTransitionUnitary M N u v σ 1 ∈ Matrix.unitaryGroup (Fin 4) ℂ ∧
      (∀ k : Fin 2, singularVectorTransitionUnitary M N u v σ 1 *ᵥ (M *ᵥ u k) = N *ᵥ v k) ∧
      (∀ β : Fin 2 → ℂ,
        (Nᴴ * singularVectorTransitionUnitary M N u v σ 1 * M) *ᵥ (∑ k, β k • u k) =
          ∑ k, β k • v k) := by
  dsimp only
  let M : Matrix (Fin 4) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if (j = 0 ∧ i = 0) ∨ (j = 1 ∧ i = 2) then 1 else 0
  let N : Matrix (Fin 4) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if (j = 0 ∧ i = 0) ∨ (j = 1 ∧ i = 3) then 1 else 0
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  let u : Fin 2 → (Fin 2 → ℂ) := fun k ↦ Pi.single k 1
  let v : Fin 2 → (Fin 2 → ℂ) := fun k ↦ Pi.single k 1
  let σ : Fin 2 → ℝ := ![1, 0]
  have hM : Mᴴ * M = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply]
  have hN : Nᴴ * N = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply]
  have hMN : Mᴴ * N = ((1⁻¹ : ℝ) : ℂ) • A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, N, A, Matrix.mul_apply]
  have hu : ∀ k k' : Fin 2, star (u k) ⬝ᵥ u k' = if k = k' then 1 else 0 := fun k k' ↦ by
    fin_cases k <;> fin_cases k' <;> simp [u, dotProduct]
  have hv : ∀ k k' : Fin 2, star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0 := fun k k' ↦ by
    fin_cases k <;> fin_cases k' <;> simp [v, dotProduct]
  have hσ : ∀ k : Fin 2, 0 ≤ σ k := fun k ↦ by fin_cases k <;> norm_num [σ]
  have hAv : ∀ k : Fin 2, A *ᵥ v k = (σ k : ℂ) • u k := fun k ↦ by
    fin_cases k <;> ext i <;> fin_cases i <;> simp [A, u, v, σ, Matrix.mulVec]
  exact ⟨hM, hN, hMN, reflectionWalk_mem_unitaryGroup hM hN,
    singularVectorTransitionUnitary_mem_unitaryGroup hM hN hMN hu hv hσ one_pos hAv,
    singularVectorTransitionUnitary_mulVec hM hN hMN hu hv hσ one_pos hAv,
    singularVectorTransitionUnitary_conj_mulVec hM hN hMN hu hv hσ one_pos hAv⟩


end Witnesses

end PaperLib.QuantumInformation
