module

public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSubspaceCorrection.PreconditionedCG

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Hestenes–Stiefel Energy Decomposition for Conjugate Gradients and SPD Loewner Inversion

For a Hermitian positive definite matrix $A \in M_{I \times I}(\mathbb{K})$ over `[RCLike 𝕜]`,
the Conjugate Gradient (CG) and Preconditioned Conjugate Gradient (PCG) methods satisfy the
Hestenes–Stiefel Pythagorean energy decomposition (Hestenes & Stiefel 1952; Golub & Meurant;
Strakoš & Tichý): each step increment $x_{m+1} - x_m$ is $A$-orthogonal to the updated error
$A^{-1} b - x_{m+1}$, so $\|A^{-1} b - x_0\|_A^2$ telescopes into the cumulative squared step
norms plus $\|A^{-1} b - x_i\|_A^2$. For $x_0 = 0$, the cumulative step-norm sum equals
$\mathrm{Re}\langle b, x_i \rangle = \|x_i\|_A^2$ and monotonically underestimates
$\mathrm{Re}\langle b, A^{-1} b \rangle = \|A^{-1} b\|_A^2$. We also prove Loewner-order
quadratic-form inversion for Hermitian positive definite operators via operator square roots.

## Main declarations

- `Matrix.cgEnergyStepSum`, `Matrix.pcgEnergyStepSum`,
  `Matrix.pcgEnergyStepSum_eq_cgEnergyStepSum_pcgPrecondMatrix`.
- `Matrix.inner_mul_cgIterate_step_sub_eq_zero`, `Matrix.energyNorm_cgIterate_sub_sq_eq_add`,
  `Matrix.energyNorm_cgIterate_telescoping`, `Matrix.energyNorm_inv_eq_cgEnergyStepSum_add`,
  `Matrix.cgEnergyStepSum_le_energyNorm_sq`, `Matrix.re_inner_inv_eq_energyNorm_sq`,
  `Matrix.re_inner_cgIterate_zero_eq_energyNorm_sq`,
  `Matrix.re_inner_cgIterate_zero_eq_cgEnergyStepSum`,
  `Matrix.cgEnergyStepSum_eq_energyNorm_sq_of_card_le`.
- `Matrix.energyNorm_pcgIterate_telescoping`, `Matrix.energyNorm_inv_eq_pcgEnergyStepSum_add`,
  `Matrix.pcgEnergyStepSum_le_energyNorm_sq`, `Matrix.pcgIterate_eq_of_card_le`,
  `Matrix.re_inner_pcgIterate_zero_eq_energyNorm_sq`,
  `Matrix.re_inner_pcgIterate_zero_eq_pcgEnergyStepSum`,
  `Matrix.pcgEnergyStepSum_eq_energyNorm_sq_of_card_le`.
- `Matrix.PosDef.inner_inv_le_of_inner_le`, `Matrix.PosDef.inner_inv_bounds_of_inner_bounds`,
  `Matrix.PosDef.dotProduct_inv_mulVec_le`, `Matrix.PosDef.dotProduct_inv_mulVec_bounds`.
- `Matrix.exists_cgIterate_strict_underestimate_fin_two`.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder ComplexOrder

namespace Matrix

section PrivateHelpers
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma real_inner_toEuclideanLin_eq_dotProduct (M : Matrix I I ℝ)
    (v : EuclideanSpace ℝ I) : ⟪v, M.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ M *ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [toEuclideanLin, dotProduct_comm]

private lemma toEuclideanLin_mul_apply (M N : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]

private lemma inv_toEuclideanLin_apply {M : Matrix I I 𝕜} (hM : IsUnit M)
    (v : EuclideanSpace 𝕜 I) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v ∧
      M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  exact ⟨by rw [← toEuclideanLin_mul_apply, nonsing_inv_mul M hdet]; simp [toEuclideanLin],
    by rw [← toEuclideanLin_mul_apply, mul_nonsing_inv M hdet]; simp [toEuclideanLin]⟩

private lemma isUnit_sqrt_of_posDef {A : Matrix I I 𝕜} (hA : A.PosDef) :
    IsUnit (CFC.sqrt A) := by
  have hdet : (CFC.sqrt A).det ≠ 0 := by
    rw [hA.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hA.posSemidef.det_nonneg]
    exact RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (RCLike.pos_iff.mp hA.det_pos).1).ne'
  exact (CFC.sqrt A).isUnit_iff_isUnit_det.mpr hdet.isUnit

private lemma inner_hermitian_left {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    (u v : EuclideanSpace 𝕜 I) : ⟪A.toEuclideanLin u, v⟫_𝕜 = ⟪u, A.toEuclideanLin v⟫_𝕜 := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]

private lemma inner_sqrt_sqrt_eq {A : Matrix I I 𝕜} (hA : A.PosSemidef)
    (u v : EuclideanSpace 𝕜 I) :
    ⟪(CFC.sqrt A).toEuclideanLin u, (CFC.sqrt A).toEuclideanLin v⟫_𝕜 =
      ⟪u, A.toEuclideanLin v⟫_𝕜 := by
  have hS : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  rw [inner_hermitian_left hS, ← toEuclideanLin_mul_apply, CFC.sqrt_mul_sqrt_self A hA.nonneg]

private lemma energyNorm_eq_norm_sqrt {A : Matrix I I 𝕜} (hA : A.PosSemidef)
    (v : EuclideanSpace 𝕜 I) : A.energyNorm v = ‖(CFC.sqrt A).toEuclideanLin v‖ := by
  have hinner := inner_sqrt_sqrt_eq hA v v; rw [inner_self_eq_norm_sq_to_K] at hinner
  have hre : ‖(CFC.sqrt A).toEuclideanLin v‖ ^ 2 = RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 := by
    simpa using congr_arg RCLike.re hinner
  rw [energyNorm_def, ← hre, Real.sqrt_sq (norm_nonneg _)]

private lemma energyNorm_sq_eq_re_inner {A : Matrix I I 𝕜} (hA : A.PosSemidef)
    (v : EuclideanSpace 𝕜 I) : A.energyNorm v ^ 2 = RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 := by
  have hinner := inner_sqrt_sqrt_eq hA v v; rw [inner_self_eq_norm_sq_to_K] at hinner
  rw [energyNorm_eq_norm_sqrt hA]; simpa using congr_arg RCLike.re hinner

private lemma energyNorm_add_sq_of_inner_mul_eq_zero {A : Matrix I I 𝕜} (hA : A.PosSemidef)
    {u v : EuclideanSpace 𝕜 I} (horth : ⟪A.toEuclideanLin u, v⟫_𝕜 = 0) :
    A.energyNorm (v + u) ^ 2 = A.energyNorm v ^ 2 + A.energyNorm u ^ 2 := by
  have hS_orth : ⟪(CFC.sqrt A).toEuclideanLin v, (CFC.sqrt A).toEuclideanLin u⟫_𝕜 = 0 := by
    rw [inner_sqrt_sqrt_eq hA v u, ← inner_conj_symm, horth, map_zero]
  rw [energyNorm_eq_norm_sqrt hA, energyNorm_eq_norm_sqrt hA, energyNorm_eq_norm_sqrt hA,
    map_add]
  simp only [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hS_orth]

private lemma pcgPrecondMatrix_inv_sqrt_apply {A K : Matrix I I 𝕜}
    (hA : A.PosDef) (hK : K.PosDef) (b : EuclideanSpace 𝕜 I) :
    (A.pcgPrecondMatrix K)⁻¹.toEuclideanLin ((CFC.sqrt K).toEuclideanLin b) =
      (CFC.sqrt K)⁻¹.toEuclideanLin (A⁻¹.toEuclideanLin b) := by
  have hS : IsUnit (CFC.sqrt K) := isUnit_sqrt_of_posDef hK
  have hmul : (A.pcgPrecondMatrix K).toEuclideanLin
      ((CFC.sqrt K)⁻¹.toEuclideanLin (A⁻¹.toEuclideanLin b)) =
      (CFC.sqrt K).toEuclideanLin b := by
    rw [pcgPrecondMatrix_def, Matrix.mul_assoc, toEuclideanLin_mul_apply,
      toEuclideanLin_mul_apply, (inv_toEuclideanLin_apply hS _).2,
      (inv_toEuclideanLin_apply hA.isUnit _).2]
  rw [← hmul, (inv_toEuclideanLin_apply (posDef_pcgPrecondMatrix hA hK).isUnit _).1]
end PrivateHelpers

/-! ### Cumulative CG and PCG Step-Norm Sums -/

section StepSums
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- Cumulative sum $\sum_{m=0}^{i-1} \|x_{m+1} - x_m\|_A^2$ along CG iterates. -/
noncomputable def cgEnergyStepSum (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (i : ℕ) : ℝ :=
  ∑ m ∈ Finset.range i, A.energyNorm (A.cgIterate b x₀ (m + 1) - A.cgIterate b x₀ m) ^ 2

/-- Definitional expansion of `Matrix.cgEnergyStepSum`. -/
theorem cgEnergyStepSum_def (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (i : ℕ) :
    A.cgEnergyStepSum b x₀ i = ∑ m ∈ Finset.range i,
      A.energyNorm (A.cgIterate b x₀ (m + 1) - A.cgIterate b x₀ m) ^ 2 := by rfl

/-- At `i = 0`, the cumulative CG step-norm sum is `0`. -/
@[simp, grind =] theorem cgEnergyStepSum_zero (A : Matrix I I 𝕜)
    (b x₀ : EuclideanSpace 𝕜 I) : A.cgEnergyStepSum b x₀ 0 = 0 := by simp [cgEnergyStepSum_def]

/-- One-step recurrence for `Matrix.cgEnergyStepSum`. -/
theorem cgEnergyStepSum_succ (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (i : ℕ) :
    A.cgEnergyStepSum b x₀ (i + 1) = A.cgEnergyStepSum b x₀ i +
      A.energyNorm (A.cgIterate b x₀ (i + 1) - A.cgIterate b x₀ i) ^ 2 := by
  simp [cgEnergyStepSum_def, Finset.sum_range_succ]

/-- The cumulative CG step-norm sum is nonnegative. -/
theorem cgEnergyStepSum_nonneg (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (i : ℕ) :
    0 ≤ A.cgEnergyStepSum b x₀ i := by
  rw [cgEnergyStepSum_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Monotonicity of `Matrix.cgEnergyStepSum` in the iteration index. -/
theorem cgEnergyStepSum_mono (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) :
    Monotone (A.cgEnergyStepSum b x₀) := fun _ _ hij ↦ by
  rw [cgEnergyStepSum_def, cgEnergyStepSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) fun _ _ _ ↦ sq_nonneg _

/-- Cumulative sum $\sum_{m=0}^{i-1} \|x_{m+1} - x_m\|_A^2$ along PCG iterates. -/
noncomputable def pcgEnergyStepSum (A K : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I)
    (i : ℕ) : ℝ :=
  ∑ m ∈ Finset.range i, A.energyNorm (A.pcgIterate K b x₀ (m + 1) - A.pcgIterate K b x₀ m) ^ 2

/-- Definitional expansion of `Matrix.pcgEnergyStepSum`. -/
theorem pcgEnergyStepSum_def (A K : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (i : ℕ) :
    A.pcgEnergyStepSum K b x₀ i = ∑ m ∈ Finset.range i,
      A.energyNorm (A.pcgIterate K b x₀ (m + 1) - A.pcgIterate K b x₀ m) ^ 2 := by rfl

/-- At `i = 0`, the cumulative PCG step-norm sum is `0`. -/
@[simp, grind =] theorem pcgEnergyStepSum_zero (A K : Matrix I I 𝕜)
    (b x₀ : EuclideanSpace 𝕜 I) : A.pcgEnergyStepSum K b x₀ 0 = 0 := by
  simp [pcgEnergyStepSum_def]

/-- One-step recurrence for `Matrix.pcgEnergyStepSum`. -/
theorem pcgEnergyStepSum_succ (A K : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (i : ℕ) :
    A.pcgEnergyStepSum K b x₀ (i + 1) = A.pcgEnergyStepSum K b x₀ i +
      A.energyNorm (A.pcgIterate K b x₀ (i + 1) - A.pcgIterate K b x₀ i) ^ 2 := by
  simp [pcgEnergyStepSum_def, Finset.sum_range_succ]

/-- With `K = 1`, `Matrix.pcgEnergyStepSum` reduces to `Matrix.cgEnergyStepSum`. -/
@[simp, grind =] theorem pcgEnergyStepSum_one (A : Matrix I I 𝕜)
    (b x₀ : EuclideanSpace 𝕜 I) (i : ℕ) :
    A.pcgEnergyStepSum 1 b x₀ i = A.cgEnergyStepSum b x₀ i := by
  simp [pcgEnergyStepSum_def, cgEnergyStepSum_def]

/-- The cumulative PCG step-norm sum is nonnegative. -/
theorem pcgEnergyStepSum_nonneg (A K : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (i : ℕ) :
    0 ≤ A.pcgEnergyStepSum K b x₀ i := by
  rw [pcgEnergyStepSum_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Monotonicity of `Matrix.pcgEnergyStepSum` in the iteration index. -/
theorem pcgEnergyStepSum_mono (A K : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) :
    Monotone (A.pcgEnergyStepSum K b x₀) := fun _ _ hij ↦ by
  rw [pcgEnergyStepSum_def, pcgEnergyStepSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) fun _ _ _ ↦ sq_nonneg _

/-- Split-preconditioned reduction of `Matrix.pcgEnergyStepSum` to `Matrix.cgEnergyStepSum`. -/
theorem pcgEnergyStepSum_eq_cgEnergyStepSum_pcgPrecondMatrix (A K : Matrix I I 𝕜)
    (b x₀ : EuclideanSpace 𝕜 I) (i : ℕ) :
    A.pcgEnergyStepSum K b x₀ i =
      (A.pcgPrecondMatrix K).cgEnergyStepSum ((CFC.sqrt K).toEuclideanLin b)
        ((CFC.sqrt K)⁻¹.toEuclideanLin x₀) i := by
  rw [pcgEnergyStepSum_def, cgEnergyStepSum_def]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pcgIterate_def, pcgIterate_def, ← map_sub, energyNorm_pcgPrecondMatrix_eq]
end StepSums

/-! ### Local $A$-Orthogonality and Hestenes–Stiefel Telescoping Decomposition -/

section EnergyDecomposition
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- Local $A$-orthogonality between $A^{-1} b - x_{m+1}$ and $x_{m+1} - x_m$. -/
theorem inner_mul_cgIterate_step_sub_eq_zero {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b x₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    ⟪A.toEuclideanLin (A⁻¹.toEuclideanLin b - A.cgIterate b x₀ (m + 1)),
      A.cgIterate b x₀ (m + 1) - A.cgIterate b x₀ m⟫_𝕜 = 0 := by
  have hmem₁ := cgIterate_sub_mem_krylovSubspace hA b x₀ (m + 1)
  have hmem₀ := Module.End.krylovSubspace_mono A.toEuclideanLin (b - A.toEuclideanLin x₀)
    (Nat.le_succ m) (cgIterate_sub_mem_krylovSubspace hA b x₀ m)
  rw [map_sub, (inv_toEuclideanLin_apply hA.isUnit b).2]
  exact cgIterate_orthog hA b x₀ (m + 1)
    (by simpa only [sub_sub_sub_cancel_right] using Submodule.sub_mem _ hmem₁ hmem₀)

/-- One-step Pythagorean $A$-energy identity for Conjugate Gradients. -/
theorem energyNorm_cgIterate_sub_sq_eq_add {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b x₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    A.energyNorm (A⁻¹.toEuclideanLin b - A.cgIterate b x₀ m) ^ 2 =
      A.energyNorm (A.cgIterate b x₀ (m + 1) - A.cgIterate b x₀ m) ^ 2 +
        A.energyNorm (A⁻¹.toEuclideanLin b - A.cgIterate b x₀ (m + 1)) ^ 2 := by
  rw [show A⁻¹.toEuclideanLin b - A.cgIterate b x₀ m =
    (A.cgIterate b x₀ (m + 1) - A.cgIterate b x₀ m) +
      (A⁻¹.toEuclideanLin b - A.cgIterate b x₀ (m + 1)) by abel]
  exact energyNorm_add_sq_of_inner_mul_eq_zero hA.posSemidef
    (inner_mul_cgIterate_step_sub_eq_zero hA b x₀ m)

/-- **Hestenes–Stiefel telescoping $A$-energy decomposition for Conjugate Gradients**. -/
theorem energyNorm_cgIterate_telescoping {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b x₀ : EuclideanSpace 𝕜 I) (i : ℕ) :
    A.energyNorm (A⁻¹.toEuclideanLin b - x₀) ^ 2 = A.cgEnergyStepSum b x₀ i +
      A.energyNorm (A⁻¹.toEuclideanLin b - A.cgIterate b x₀ i) ^ 2 := by
  induction i with
  | zero => simp [cgEnergyStepSum_zero, cgIterate_zero]
  | succ i ih =>
    rw [ih, energyNorm_cgIterate_sub_sq_eq_add hA b x₀ i, cgEnergyStepSum_succ]; ring

/-- Zero-initial-guess Hestenes–Stiefel $A$-energy decomposition for Conjugate Gradients. -/
theorem energyNorm_inv_eq_cgEnergyStepSum_add {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b : EuclideanSpace 𝕜 I) (i : ℕ) :
    A.energyNorm (A⁻¹.toEuclideanLin b) ^ 2 = A.cgEnergyStepSum b 0 i +
      A.energyNorm (A⁻¹.toEuclideanLin b - A.cgIterate b 0 i) ^ 2 := by
  have h := energyNorm_cgIterate_telescoping hA b 0 i; rwa [sub_zero] at h

/-- For zero initial guess, `A.cgEnergyStepSum b 0 i` never exceeds $\|A^{-1} b\|_A^2$. -/
theorem cgEnergyStepSum_le_energyNorm_sq {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b : EuclideanSpace 𝕜 I) (i : ℕ) :
    A.cgEnergyStepSum b 0 i ≤ A.energyNorm (A⁻¹.toEuclideanLin b) ^ 2 := by
  rw [energyNorm_inv_eq_cgEnergyStepSum_add hA b i]
  linarith [sq_nonneg (A.energyNorm (A⁻¹.toEuclideanLin b - A.cgIterate b 0 i))]

/-- Quadratic-form identity $\mathrm{Re}\langle b, A^{-1} b \rangle = \|A^{-1} b\|_A^2$. -/
theorem re_inner_inv_eq_energyNorm_sq {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b : EuclideanSpace 𝕜 I) :
    RCLike.re ⟪b, A⁻¹.toEuclideanLin b⟫_𝕜 = A.energyNorm (A⁻¹.toEuclideanLin b) ^ 2 := by
  rw [energyNorm_sq_eq_re_inner hA.posSemidef, (inv_toEuclideanLin_apply hA.isUnit b).2,
    inner_re_symm]

/-- For $x_0 = 0$, $\mathrm{Re}\langle b, x_i\rangle = \|x_i\|_A^2$ along CG iterates. -/
theorem re_inner_cgIterate_zero_eq_energyNorm_sq {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b : EuclideanSpace 𝕜 I) (i : ℕ) :
    RCLike.re ⟪b, A.cgIterate b 0 i⟫_𝕜 = A.energyNorm (A.cgIterate b 0 i) ^ 2 := by
  have hxᵢ_mem : A.cgIterate b 0 i ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin 0) i := by
    simpa only [sub_zero] using cgIterate_sub_mem_krylovSubspace hA b 0 i
  have horth := cgIterate_orthog hA b 0 i hxᵢ_mem; rw [inner_sub_left] at horth
  rw [energyNorm_sq_eq_re_inner hA.posSemidef, ← inner_hermitian_left hA.isHermitian,
    sub_eq_zero.mp horth]

/-- For $x_0 = 0$, $\mathrm{Re}\langle b, x_i \rangle$ equals `A.cgEnergyStepSum b 0 i`. -/
theorem re_inner_cgIterate_zero_eq_cgEnergyStepSum {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b : EuclideanSpace 𝕜 I) (i : ℕ) :
    RCLike.re ⟪b, A.cgIterate b 0 i⟫_𝕜 = A.cgEnergyStepSum b 0 i := by
  let x_star := A⁻¹.toEuclideanLin b; let xᵢ := A.cgIterate b 0 i
  have hxᵢ_mem : xᵢ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin 0) i :=
    by simpa only [sub_zero] using cgIterate_sub_mem_krylovSubspace hA b 0 i
  have horth : ⟪A.toEuclideanLin (x_star - xᵢ), xᵢ⟫_𝕜 = 0 := by
    rw [map_sub, (inv_toEuclideanLin_apply hA.isUnit b).2]
    exact cgIterate_orthog hA b 0 i hxᵢ_mem
  have hpyth : A.energyNorm x_star ^ 2 =
      A.energyNorm xᵢ ^ 2 + A.energyNorm (x_star - xᵢ) ^ 2 := by
    conv_lhs => rw [show x_star = xᵢ + (x_star - xᵢ) by abel]
    exact energyNorm_add_sq_of_inner_mul_eq_zero hA.posSemidef horth
  have htel := energyNorm_inv_eq_cgEnergyStepSum_add hA b i
  rw [re_inner_cgIterate_zero_eq_energyNorm_sq hA b i]; linarith

/-- For $i \ge |I|$, `A.cgEnergyStepSum b 0 i = A.energyNorm (A⁻¹.toEuclideanLin b) ^ 2`. -/
theorem cgEnergyStepSum_eq_energyNorm_sq_of_card_le {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b : EuclideanSpace 𝕜 I) {i : ℕ} (hi : Fintype.card I ≤ i) :
    A.cgEnergyStepSum b 0 i = A.energyNorm (A⁻¹.toEuclideanLin b) ^ 2 := by
  rw [energyNorm_inv_eq_cgEnergyStepSum_add hA b i, cgIterate_eq_of_card_le hA b 0 hi,
    sub_self, energyNorm_zero_right, zero_pow two_ne_zero, add_zero]

/-- **Hestenes–Stiefel telescoping $A$-energy decomposition for PCG**. -/
theorem energyNorm_pcgIterate_telescoping {A K : Matrix I I 𝕜}
    (hA : A.PosDef) (hK : K.PosDef) (b x₀ : EuclideanSpace 𝕜 I) (i : ℕ) :
    A.energyNorm (A⁻¹.toEuclideanLin b - x₀) ^ 2 = A.pcgEnergyStepSum K b x₀ i +
      A.energyNorm (A⁻¹.toEuclideanLin b - A.pcgIterate K b x₀ i) ^ 2 := by
  let S := CFC.sqrt K; let Ahat := A.pcgPrecondMatrix K
  have hS : IsUnit S := isUnit_sqrt_of_posDef hK
  have htel := energyNorm_cgIterate_telescoping (posDef_pcgPrecondMatrix hA hK)
    (S.toEuclideanLin b) (S⁻¹.toEuclideanLin x₀) i
  have hinv := pcgPrecondMatrix_inv_sqrt_apply hA hK b
  have hlhs : Ahat.energyNorm
      (Ahat⁻¹.toEuclideanLin (S.toEuclideanLin b) - S⁻¹.toEuclideanLin x₀) =
      A.energyNorm (A⁻¹.toEuclideanLin b - x₀) := by
    rw [hinv, ← map_sub, energyNorm_pcgPrecondMatrix_eq, (inv_toEuclideanLin_apply hS _).2]
  have hrhs : Ahat.energyNorm (Ahat⁻¹.toEuclideanLin (S.toEuclideanLin b) -
      Ahat.cgIterate (S.toEuclideanLin b) (S⁻¹.toEuclideanLin x₀) i) =
      A.energyNorm (A⁻¹.toEuclideanLin b - A.pcgIterate K b x₀ i) := by
    rw [hinv, energyNorm_pcgPrecondMatrix_eq, map_sub, (inv_toEuclideanLin_apply hS _).2,
      ← pcgIterate_def]
  rwa [hlhs, hrhs, ← pcgEnergyStepSum_eq_cgEnergyStepSum_pcgPrecondMatrix] at htel

/-- Zero-initial-guess Hestenes–Stiefel $A$-energy decomposition for PCG. -/
theorem energyNorm_inv_eq_pcgEnergyStepSum_add {A K : Matrix I I 𝕜}
    (hA : A.PosDef) (hK : K.PosDef) (b : EuclideanSpace 𝕜 I) (i : ℕ) :
    A.energyNorm (A⁻¹.toEuclideanLin b) ^ 2 = A.pcgEnergyStepSum K b 0 i +
      A.energyNorm (A⁻¹.toEuclideanLin b - A.pcgIterate K b 0 i) ^ 2 := by
  have h := energyNorm_pcgIterate_telescoping hA hK b 0 i; rwa [sub_zero] at h

/-- For zero initial guess, `A.pcgEnergyStepSum K b 0 i` never exceeds $\|A^{-1} b\|_A^2$. -/
theorem pcgEnergyStepSum_le_energyNorm_sq {A K : Matrix I I 𝕜}
    (hA : A.PosDef) (hK : K.PosDef) (b : EuclideanSpace 𝕜 I) (i : ℕ) :
    A.pcgEnergyStepSum K b 0 i ≤ A.energyNorm (A⁻¹.toEuclideanLin b) ^ 2 := by
  rw [energyNorm_inv_eq_pcgEnergyStepSum_add hA hK b i]
  linarith [sq_nonneg (A.energyNorm (A⁻¹.toEuclideanLin b - A.pcgIterate K b 0 i))]

/-- For $x_0 = 0$, $\mathrm{Re}\langle b, x_i \rangle$ equals `A.pcgEnergyStepSum K b 0 i`. -/
theorem re_inner_pcgIterate_zero_eq_pcgEnergyStepSum {A K : Matrix I I 𝕜}
    (hA : A.PosDef) (hK : K.PosDef) (b : EuclideanSpace 𝕜 I) (i : ℕ) :
    RCLike.re ⟪b, A.pcgIterate K b 0 i⟫_𝕜 = A.pcgEnergyStepSum K b 0 i := by
  have hS : (CFC.sqrt K).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian
  rw [pcgIterate_def, map_zero, ← inner_hermitian_left hS b _,
    re_inner_cgIterate_zero_eq_cgEnergyStepSum (posDef_pcgPrecondMatrix hA hK),
    pcgEnergyStepSum_eq_cgEnergyStepSum_pcgPrecondMatrix, map_zero]

/-- For $x_0 = 0$, $\mathrm{Re}\langle b, x_i \rangle = \|x_i\|_A^2$ along PCG iterates. -/
theorem re_inner_pcgIterate_zero_eq_energyNorm_sq {A K : Matrix I I 𝕜}
    (hA : A.PosDef) (hK : K.PosDef) (b : EuclideanSpace 𝕜 I) (i : ℕ) :
    RCLike.re ⟪b, A.pcgIterate K b 0 i⟫_𝕜 = A.energyNorm (A.pcgIterate K b 0 i) ^ 2 := by
  have hS : (CFC.sqrt K).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian
  rw [pcgIterate_def, map_zero, ← inner_hermitian_left hS b _,
    re_inner_cgIterate_zero_eq_energyNorm_sq (posDef_pcgPrecondMatrix hA hK),
    energyNorm_pcgPrecondMatrix_eq]

/-- Exact finite termination of PCG in at most $|I|$ steps ($i \ge |I|$). -/
theorem pcgIterate_eq_of_card_le {A K : Matrix I I 𝕜} (hA : A.PosDef) (hK : K.PosDef)
    (b x₀ : EuclideanSpace 𝕜 I) {i : ℕ} (hi : Fintype.card I ≤ i) :
    A.pcgIterate K b x₀ i = A⁻¹.toEuclideanLin b := by
  rw [pcgIterate_def, cgIterate_eq_of_card_le (posDef_pcgPrecondMatrix hA hK) _ _ hi,
    pcgPrecondMatrix_inv_sqrt_apply hA hK b,
    (inv_toEuclideanLin_apply (isUnit_sqrt_of_posDef hK) _).2]

/-- For $i \ge |I|$, `A.pcgEnergyStepSum K b 0 i = A.energyNorm (A⁻¹.toEuclideanLin b) ^ 2`. -/
theorem pcgEnergyStepSum_eq_energyNorm_sq_of_card_le {A K : Matrix I I 𝕜}
    (hA : A.PosDef) (hK : K.PosDef) (b : EuclideanSpace 𝕜 I) {i : ℕ} (hi : Fintype.card I ≤ i) :
    A.pcgEnergyStepSum K b 0 i = A.energyNorm (A⁻¹.toEuclideanLin b) ^ 2 := by
  rw [energyNorm_inv_eq_pcgEnergyStepSum_add hA hK b i, pcgIterate_eq_of_card_le hA hK b 0 hi,
    sub_self, energyNorm_zero_right, zero_pow two_ne_zero, add_zero]
end EnergyDecomposition

/-! ### Hermitian Positive Definite Loewner-Order Inversion -/

section LoewnerInversion

/-- **One-sided Loewner-order inversion for Hermitian positive definite matrices**. -/
theorem PosDef.inner_inv_le_of_inner_le {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    {A B : Matrix I I 𝕜} (hA : A.PosDef) (hB : B.PosDef) {c : ℝ} (hc : 0 < c)
    (h : ∀ v : EuclideanSpace 𝕜 I,
      RCLike.re ⟪v, B.toEuclideanLin v⟫_𝕜 ≤ c * RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜)
    (w : EuclideanSpace 𝕜 I) :
    RCLike.re ⟪w, A⁻¹.toEuclideanLin w⟫_𝕜 ≤ c * RCLike.re ⟪w, B⁻¹.toEuclideanLin w⟫_𝕜 := by
  let u := A⁻¹.toEuclideanLin w; let z := B⁻¹.toEuclideanLin w; let S := CFC.sqrt B
  have hwu0 : 0 ≤ RCLike.re ⟪w, u⟫_𝕜 :=
    (re_inner_inv_eq_energyNorm_sq hA w).symm ▸ sq_nonneg _
  have hwz0 : 0 ≤ RCLike.re ⟪w, z⟫_𝕜 :=
    (re_inner_inv_eq_energyNorm_sq hB w).symm ▸ sq_nonneg _
  have hwu_eq : ⟪w, u⟫_𝕜 = ⟪S.toEuclideanLin z, S.toEuclideanLin u⟫_𝕜 := by
    rw [← (inv_toEuclideanLin_apply hB.isUnit w).2, inner_hermitian_left hB.isHermitian z u,
      ← inner_sqrt_sqrt_eq hB.posSemidef z u]
  have hcs : RCLike.re ⟪w, u⟫_𝕜 ≤ ‖S.toEuclideanLin z‖ * ‖S.toEuclideanLin u‖ :=
    (RCLike.re_le_norm _).trans (by rw [hwu_eq]; exact norm_inner_le_norm _ _)
  have hSz_sq : ‖S.toEuclideanLin z‖ ^ 2 = RCLike.re ⟪w, z⟫_𝕜 := by
    rw [← energyNorm_eq_norm_sqrt hB.posSemidef z, ← re_inner_inv_eq_energyNorm_sq hB w]
  have hSu_sq : ‖S.toEuclideanLin u‖ ^ 2 ≤ c * RCLike.re ⟪w, u⟫_𝕜 := by
    rw [← energyNorm_eq_norm_sqrt hB.posSemidef u, energyNorm_sq_eq_re_inner hB.posSemidef u]
    exact (h u).trans (by rw [(inv_toEuclideanLin_apply hA.isUnit w).2, inner_re_symm])
  have hsq : (RCLike.re ⟪w, u⟫_𝕜) ^ 2 ≤ (c * RCLike.re ⟪w, z⟫_𝕜) * RCLike.re ⟪w, u⟫_𝕜 :=
    calc (RCLike.re ⟪w, u⟫_𝕜) ^ 2
        ≤ (‖S.toEuclideanLin z‖ * ‖S.toEuclideanLin u‖) ^ 2 := pow_le_pow_left₀ hwu0 hcs 2
      _ = RCLike.re ⟪w, z⟫_𝕜 * ‖S.toEuclideanLin u‖ ^ 2 := by rw [mul_pow, hSz_sq]
      _ ≤ RCLike.re ⟪w, z⟫_𝕜 * (c * RCLike.re ⟪w, u⟫_𝕜) :=
          mul_le_mul_of_nonneg_left hSu_sq hwz0
      _ = (c * RCLike.re ⟪w, z⟫_𝕜) * RCLike.re ⟪w, u⟫_𝕜 := by ring
  rcases hwu0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg hc.le hwz0
  · exact le_of_mul_le_mul_right (by rwa [sq] at hsq) hpos

/-- **Two-sided Loewner-order spectral sandwich inversion**. -/
theorem PosDef.inner_inv_bounds_of_inner_bounds {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [RCLike 𝕜] {A B : Matrix I I 𝕜} (hA : A.PosDef) (hB : B.PosDef) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (h : ∀ v : EuclideanSpace 𝕜 I,
      c₁ * RCLike.re ⟪v, B.toEuclideanLin v⟫_𝕜 ≤ RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 ∧
        RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 ≤ c₂ * RCLike.re ⟪v, B.toEuclideanLin v⟫_𝕜)
    (w : EuclideanSpace 𝕜 I) :
    c₂⁻¹ * RCLike.re ⟪w, B⁻¹.toEuclideanLin w⟫_𝕜 ≤ RCLike.re ⟪w, A⁻¹.toEuclideanLin w⟫_𝕜 ∧
      RCLike.re ⟪w, A⁻¹.toEuclideanLin w⟫_𝕜 ≤ c₁⁻¹ * RCLike.re ⟪w, B⁻¹.toEuclideanLin w⟫_𝕜 := by
  refine ⟨?_, hA.inner_inv_le_of_inner_le hB (inv_pos.mpr hc₁)
    (fun v ↦ (le_inv_mul_iff₀ hc₁).mpr (h v).1) w⟩
  by_cases hI : Nonempty I
  · obtain ⟨i₀⟩ := hI
    let v₀ : EuclideanSpace 𝕜 I := EuclideanSpace.single i₀ 1
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
      simpa [v₀] using congr_fun (congr_arg WithLp.ofLp h0) i₀
    have hv₀_pos : 0 < RCLike.re ⟪v₀, B.toEuclideanLin v₀⟫_𝕜 := by
      rw [← energyNorm_sq_eq_re_inner hB.posSemidef]
      exact sq_pos_of_ne_zero ((energyNorm_eq_zero_iff hB).not.mpr hv₀_ne)
    have hc₂ : 0 < c₂ := hc₁.trans_le
      (le_of_mul_le_mul_right ((h v₀).1.trans (h v₀).2) hv₀_pos)
    exact (inv_mul_le_iff₀ hc₂).mpr (hB.inner_inv_le_of_inner_le hA hc₂ (fun v ↦ (h v).2) w)
  · have : IsEmpty I := not_nonempty_iff.mp hI
    simp [Subsingleton.elim w 0]

/-- Real `dotProduct` one-sided Loewner-order inversion on `I → ℝ`. -/
theorem PosDef.dotProduct_inv_mulVec_le {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℝ} (hA : A.PosDef) (hB : B.PosDef) {c : ℝ} (hc : 0 < c)
    (h : ∀ v : I → ℝ, v ⬝ᵥ B *ᵥ v ≤ c * (v ⬝ᵥ A *ᵥ v)) (w : I → ℝ) :
    w ⬝ᵥ A⁻¹ *ᵥ w ≤ c * (w ⬝ᵥ B⁻¹ *ᵥ w) := by
  have h' := hA.inner_inv_le_of_inner_le hB hc (fun v ↦ by
    rw [RCLike.re_to_real, RCLike.re_to_real, real_inner_toEuclideanLin_eq_dotProduct,
      real_inner_toEuclideanLin_eq_dotProduct]; exact h v.ofLp) (WithLp.toLp 2 w)
  rwa [RCLike.re_to_real, RCLike.re_to_real, real_inner_toEuclideanLin_eq_dotProduct,
    real_inner_toEuclideanLin_eq_dotProduct] at h'

/-- Real `dotProduct` two-sided Loewner-order spectral sandwich inversion on `I → ℝ`. -/
theorem PosDef.dotProduct_inv_mulVec_bounds {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℝ} (hA : A.PosDef) (hB : B.PosDef) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (h : ∀ v : I → ℝ,
      c₁ * (v ⬝ᵥ B *ᵥ v) ≤ v ⬝ᵥ A *ᵥ v ∧ v ⬝ᵥ A *ᵥ v ≤ c₂ * (v ⬝ᵥ B *ᵥ v))
    (w : I → ℝ) :
    c₂⁻¹ * (w ⬝ᵥ B⁻¹ *ᵥ w) ≤ w ⬝ᵥ A⁻¹ *ᵥ w ∧ w ⬝ᵥ A⁻¹ *ᵥ w ≤ c₁⁻¹ * (w ⬝ᵥ B⁻¹ *ᵥ w) := by
  have h' := hA.inner_inv_bounds_of_inner_bounds hB hc₁ (𝕜 := ℝ) (c₂ := c₂) (fun v ↦ by
    rw [RCLike.re_to_real, RCLike.re_to_real, real_inner_toEuclideanLin_eq_dotProduct,
      real_inner_toEuclideanLin_eq_dotProduct]; exact h v.ofLp) (WithLp.toLp 2 w)
  rwa [RCLike.re_to_real, RCLike.re_to_real, real_inner_toEuclideanLin_eq_dotProduct,
    real_inner_toEuclideanLin_eq_dotProduct] at h'
end LoewnerInversion

/-! ### Concrete `Fin 2` Benchmark and Strict-Underestimation Witness -/

section FinTwoWitness

/-- Concrete `Fin 2` benchmark (`A = diagonal ![1, 4]`, `b = ![1, 1]`): `A` is positive
definite and the 1-step Conjugate Gradient iterate from `x₀ = 0` satisfies
`0 < ⟪b, x₁⟫_ℝ < ⟪b, A⁻¹ b⟫_ℝ`. -/
theorem exists_cgIterate_strict_underestimate_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      A.PosDef ∧ 0 < ⟪b, A.cgIterate b 0 1⟫_ℝ ∧
        ⟪b, A.cgIterate b 0 1⟫_ℝ < ⟪b, A⁻¹.toEuclideanLin b⟫_ℝ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  let x₁ : EuclideanSpace ℝ (Fin 2) := A.cgIterate b 0 1
  have hx₁_ne_zero : x₁ ≠ 0 := fun hx0 ↦ by
    have hb_mem :
        b ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin 0) 1 := by
      simpa only [map_zero, sub_zero] using
        (Module.End.mem_krylovSubspace_self (f := A.toEuclideanLin) (v := b) le_rfl)
    have horth := cgIterate_orthog hA b 0 1 hb_mem
    rw [show A.cgIterate b 0 1 = 0 from hx0, map_zero, sub_zero,
      real_inner_self_eq_norm_sq] at horth
    have hb0 : b = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp horth)
    simpa [b] using congr_fun (congr_arg WithLp.ofLp hb0) 0
  have hx₁_ne_star : A⁻¹.toEuclideanLin b - x₁ ≠ 0 := fun hsub ↦ by
    have hx_mem : x₁ ∈ ℝ ∙ b := by
      have hm := cgIterate_sub_mem_krylovSubspace hA b 0 1
      rwa [sub_zero, map_zero, sub_zero, Module.End.krylovSubspace_one] at hm
    rcases Submodule.mem_span_singleton.mp hx_mem with ⟨c, hc⟩
    have hAb : A.toEuclideanLin (c • b) = b := by
      rw [hc, (sub_eq_zero.mp hsub).symm, (inv_toEuclideanLin_apply hA.isUnit b).2]
    have h0 := congr_fun (congr_arg WithLp.ofLp hAb) 0
    have h1 := congr_fun (congr_arg WithLp.ofLp hAb) 1
    simp [A, b, toEuclideanLin, Matrix.mulVec, dotProduct] at h0 h1; linarith
  have hpos_x₁ : 0 < ⟪b, x₁⟫_ℝ := by
    have heq := re_inner_cgIterate_zero_eq_energyNorm_sq hA b 1
    rw [RCLike.re_to_real] at heq; rw [heq]
    exact sq_pos_of_ne_zero ((energyNorm_eq_zero_iff hA).not.mpr hx₁_ne_zero)
  have hlt_star : ⟪b, x₁⟫_ℝ < ⟪b, A⁻¹.toEuclideanLin b⟫_ℝ := by
    have hinv := re_inner_inv_eq_energyNorm_sq hA b
    have hstep := re_inner_cgIterate_zero_eq_cgEnergyStepSum hA b 1
    rw [RCLike.re_to_real] at hinv hstep
    have htel := energyNorm_inv_eq_cgEnergyStepSum_add hA b 1
    have herr_pos : 0 < A.energyNorm (A⁻¹.toEuclideanLin b - x₁) ^ 2 :=
      sq_pos_of_ne_zero ((energyNorm_eq_zero_iff hA).not.mpr hx₁_ne_star)
    linarith
  exact ⟨A, b, hA, hpos_x₁, hlt_star⟩
end FinTwoWitness

end Matrix
