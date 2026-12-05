module

public import PaperLib.Analysis.Matrix.SinkhornScaling.Contraction
public import PaperLib.Combinatorics.SpectralGraph.HypercubeLaplacian
public import PaperLib.Probability.Concentration.HansonWright.Basic
public import Mathlib.Analysis.Convex.Birkhoff
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Orthogonal-Conjugate Diagonal Preconditioners and Reflexive DCT-II Diagonalization

Frobenius and Euclidean operator-norm theory of orthogonal-conjugate diagonal preconditioners
`Cᵀ * diagonal (orthDiagEigenvalues C A) * C` for arbitrary real matrices `A`, the Ng–Chan–Tang
two-dimensional Neumann DCT-II spectral decomposition and double stochasticity of doubly symmetric
reflexive convolution operators, and the unit spectral norm of doubly stochastic matrices on
nonempty finite index sets together with concrete `Fin 2` and `Fin 2 × Fin 2` witnesses.

## Main declarations

- **Off-diagonal part**: `Matrix.offDiagPart_eq_sub_diagonal_diag`, `Matrix.offDiagPart_zero`,
  `Matrix.offDiagPart_diagonal`, `Matrix.diagonal_diag_add_offDiagPart`,
  `Matrix.offDiagPart_eq_zero_iff`, `Matrix.offDiagPart_eq_zero_iff_forall_ne`,
  `Matrix.isSymm_offDiagPart`.
- **Orthogonal-conjugate diagonal preconditioner**: `Matrix.orthDiagEigenvalues`,
  `Matrix.orthDiagEigenvalues_apply`, `Matrix.orthDiagEigenvalues_conj_diagonal`,
  `Matrix.orthDiagApprox`, `Matrix.isSymm_orthDiagApprox`, `Matrix.orthDiagApprox_conj_diagonal`,
  `Matrix.orthDiagApprox_idem`, `Matrix.orthDiagApprox_eq_self_iff`,
  `Matrix.orthDiagApprox_eq_self_iff_isSymm_and_offDiagPart`.
- **Frobenius & spectral norms**: `Matrix.frobenius_norm_mul_mul_transpose`,
  `Matrix.frobenius_norm_transpose_mul_mul`,
  `Matrix.frobenius_norm_orthDiagApprox_sub_eq_offDiagPart`,
  `Matrix.frobenius_norm_sq_orthDiagApprox_sub_eq_offDiagPart`,
  `Matrix.frobenius_norm_sq_conj_diagonal_sub`, `Matrix.frobenius_norm_orthDiagApprox_sub_le`,
  `Matrix.frobenius_norm_conj_diagonal_sub_eq_iff`,
  `Matrix.frobenius_norm_sq_orthDiagApprox_sub_eq_symm_skew`,
  `Matrix.l2_opNorm_transpose_mul_mul`, `Matrix.l2_opNorm_mul_mul_transpose`,
  `Matrix.l2_opNorm_diagonal_eq_sup'`, `Matrix.l2_opNorm_orthDiagApprox_sub`,
  `Matrix.l2_opNorm_orthDiagApprox_sub_eq_sup'`.
- **Neumann DCT-II & Ng–Chan–Tang diagonalization**: `Matrix.dct2Matrix`, `Matrix.dct2Matrix2D`,
  `Matrix.dct2Matrix_mem_unitaryGroup`, `Matrix.dct2Matrix2D_mem_unitaryGroup`,
  `Matrix.dct2Matrix_origin_pos`, `Matrix.dct2Matrix2D_origin_pos`,
  `Matrix.dct2Matrix_eigenvalue_eq_div_origin`, `Matrix.dct2Matrix2D_eigenvalue_eq_div_origin`,
  `Matrix.reflIdx`, `Matrix.reflIdx_coe`, `Matrix.cos_reflIdx`, `Matrix.reflConvMatrix2D`,
  `Matrix.reflConvMatrix2D_mulVec`, `Matrix.reflConvEigenvalues`,
  `Matrix.reflConvMatrix2D_eq_dct2Matrix2D_conj_diagonal`, `Matrix.isSymm_reflConvMatrix2D`,
  `Matrix.orthDiagEigenvalues_dct2Matrix2D_reflConvMatrix2D`,
  `Matrix.orthDiagApprox_dct2Matrix2D_reflConvMatrix2D`,
  `Matrix.reflConvMatrix2D_mem_doublyStochastic`.
- **Doubly stochastic spectral norm & witnesses**:
  `Matrix.l2_opNorm_reflConvMatrix2D_eq_one`,
  `Matrix.exists_orthDiagApprox_eq_self_fin_two`, `Matrix.exists_orthDiagApprox_ne_self_fin_two`,
  `Matrix.exists_reflConvMatrix2D_doublyStochastic_fin_two`,
  `Matrix.exists_reflConvMatrix2D_not_isSymm_fin_two`.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### 1. Complementary Off-Diagonal Part API -/

section OffDiagPart
variable {ι : Type*} [DecidableEq ι]

/-- `A.offDiagPart` equals `A` minus the diagonal matrix of its diagonal entries `A.diag`. -/
theorem offDiagPart_eq_sub_diagonal_diag (A : Matrix ι ι ℝ) :
    A.offDiagPart = A - diagonal A.diag := by ext i j; by_cases hij : i = j <;> simp [hij]

@[simp, grind =] theorem offDiagPart_zero : (0 : Matrix ι ι ℝ).offDiagPart = 0 := by
  ext i j; by_cases hij : i = j <;> simp [hij]

@[simp, grind =] theorem offDiagPart_diagonal (d : ι → ℝ) :
    (diagonal d).offDiagPart = 0 := by ext i j; by_cases hij : i = j <;> simp [hij]

@[simp, grind =] theorem offDiagPart_add (A B : Matrix ι ι ℝ) :
    (A + B).offDiagPart = A.offDiagPart + B.offDiagPart := by
  ext i j; by_cases hij : i = j <;> simp [hij]

@[simp, grind =] theorem offDiagPart_neg (A : Matrix ι ι ℝ) :
    (-A).offDiagPart = -A.offDiagPart := by ext i j; by_cases hij : i = j <;> simp [hij]

@[simp, grind =] theorem offDiagPart_sub (A B : Matrix ι ι ℝ) :
    (A - B).offDiagPart = A.offDiagPart - B.offDiagPart := by
  ext i j; by_cases hij : i = j <;> simp [hij]

@[simp, grind =] theorem offDiagPart_smul (c : ℝ) (A : Matrix ι ι ℝ) :
    (c • A).offDiagPart = c • A.offDiagPart := by ext i j; by_cases hij : i = j <;> simp [hij]

@[simp, grind =] theorem transpose_offDiagPart (A : Matrix ι ι ℝ) :
    A.offDiagPartᵀ = Aᵀ.offDiagPart := by
  ext i j; by_cases hij : i = j; · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Decomposition of any square real matrix into its diagonal part and `A.offDiagPart`. -/
theorem diagonal_diag_add_offDiagPart (A : Matrix ι ι ℝ) : diagonal A.diag + A.offDiagPart = A := by
  rw [offDiagPart_eq_sub_diagonal_diag, add_sub_cancel]

/-- `A.offDiagPart = 0` holds if and only if `A` equals `diagonal A.diag`. -/
theorem offDiagPart_eq_zero_iff {A : Matrix ι ι ℝ} : A.offDiagPart = 0 ↔ A = diagonal A.diag := by
  rw [offDiagPart_eq_sub_diagonal_diag, sub_eq_zero]

/-- Entrywise characterization of `A.offDiagPart = 0`: every off-diagonal entry vanishes. -/
theorem offDiagPart_eq_zero_iff_forall_ne {A : Matrix ι ι ℝ} :
    A.offDiagPart = 0 ↔ ∀ i j, i ≠ j → A i j = 0 := by
  refine ⟨fun h i j hij ↦ by simpa [hij] using congr_fun (congr_fun h i) j, fun h ↦ ?_⟩
  ext i j; by_cases hij : i = j; · subst hij; simp
  · simp [hij, h i j hij]

/-- The off-diagonal part of a symmetric real matrix is symmetric. -/
theorem isSymm_offDiagPart {A : Matrix ι ι ℝ} (hA : A.IsSymm) : A.offDiagPart.IsSymm := by
  rw [IsSymm, transpose_offDiagPart, hA.eq]

end OffDiagPart

/-! ### 2. Orthogonal-Conjugate Diagonal Preconditioner -/

section OrthDiagEigenvalues
variable {ι : Type*} [Fintype ι]

/-- The `C`-conjugate diagonal spectrum `diag ((1 / 2 : ℝ) • (C * (A + Aᵀ) * Cᵀ))` of `A`. -/
noncomputable def orthDiagEigenvalues (C A : Matrix ι ι ℝ) : ι → ℝ :=
  diag ((1 / 2 : ℝ) • (C * (A + Aᵀ) * Cᵀ))

theorem orthDiagEigenvalues_def (C A : Matrix ι ι ℝ) :
    orthDiagEigenvalues C A = diag ((1 / 2 : ℝ) • (C * (A + Aᵀ) * Cᵀ)) := rfl

private lemma mul_transpose_mul_transpose_eq (C A : Matrix ι ι ℝ) :
    C * Aᵀ * Cᵀ = (C * A * Cᵀ)ᵀ := by simp [Matrix.mul_assoc]

@[simp, grind =] theorem orthDiagEigenvalues_apply (C A : Matrix ι ι ℝ) (i : ι) :
    orthDiagEigenvalues C A i = (C * A * Cᵀ) i i := by
  rw [orthDiagEigenvalues_def, diag_apply, Matrix.mul_add, Matrix.add_mul,
    mul_transpose_mul_transpose_eq]; dsimp; ring

/-- `orthDiagEigenvalues C A` agrees as a function with `(C * A * Cᵀ).diag`. -/
theorem orthDiagEigenvalues_eq_diag (C A : Matrix ι ι ℝ) :
    orthDiagEigenvalues C A = (C * A * Cᵀ).diag := funext (orthDiagEigenvalues_apply C A)

@[simp, grind =] theorem orthDiagEigenvalues_zero (C : Matrix ι ι ℝ) :
    orthDiagEigenvalues C 0 = 0 := funext fun i ↦ by simp

@[simp, grind =] theorem orthDiagEigenvalues_transpose (C A : Matrix ι ι ℝ) :
    orthDiagEigenvalues C Aᵀ = orthDiagEigenvalues C A := funext fun i ↦ by
  rw [orthDiagEigenvalues_apply, orthDiagEigenvalues_apply, mul_transpose_mul_transpose_eq,
    transpose_apply]

@[simp, grind =] theorem orthDiagEigenvalues_add (C A B : Matrix ι ι ℝ) :
    orthDiagEigenvalues C (A + B) = orthDiagEigenvalues C A + orthDiagEigenvalues C B :=
  funext fun i ↦ by simp [Matrix.mul_add, Matrix.add_mul]

@[simp, grind =] theorem orthDiagEigenvalues_neg (C A : Matrix ι ι ℝ) :
    orthDiagEigenvalues C (-A) = -orthDiagEigenvalues C A := funext fun i ↦ by simp

@[simp, grind =] theorem orthDiagEigenvalues_sub (C A B : Matrix ι ι ℝ) :
    orthDiagEigenvalues C (A - B) = orthDiagEigenvalues C A - orthDiagEigenvalues C B :=
  funext fun i ↦ by simp [Matrix.mul_sub, Matrix.sub_mul]

@[simp, grind =] theorem orthDiagEigenvalues_smul (C : Matrix ι ι ℝ) (r : ℝ) (A : Matrix ι ι ℝ) :
    orthDiagEigenvalues C (r • A) = r • orthDiagEigenvalues C A := funext fun i ↦ by simp
end OrthDiagEigenvalues

section OrthDiagApprox
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mul_transpose_of_mem_unitaryGroup {C : Matrix ι ι ℝ} (hC : C ∈ unitaryGroup ι ℝ) :
    C * Cᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff.mp hC

private lemma transpose_mul_of_mem_unitaryGroup {C : Matrix ι ι ℝ} (hC : C ∈ unitaryGroup ι ℝ) :
    Cᵀ * C = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff'.mp hC

private lemma transpose_mem_unitaryGroup {C : Matrix ι ι ℝ} (hC : C ∈ unitaryGroup ι ℝ) :
    Cᵀ ∈ unitaryGroup ι ℝ := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.star_mem hC

/-- When `C ∈ unitaryGroup ι ℝ`, `orthDiagEigenvalues C` recovers `d` from `Cᵀ * diagonal d * C`. -/
theorem orthDiagEigenvalues_conj_diagonal {C : Matrix ι ι ℝ} (hC : C ∈ unitaryGroup ι ℝ)
    (d : ι → ℝ) : orthDiagEigenvalues C (Cᵀ * diagonal d * C) = d := by
  have hCCt : C * Cᵀ = 1 := mul_transpose_of_mem_unitaryGroup hC
  ext i
  have hconj : C * (Cᵀ * diagonal d * C) * Cᵀ = diagonal d := by
    calc C * (Cᵀ * diagonal d * C) * Cᵀ
        = (C * Cᵀ) * diagonal d * (C * Cᵀ) := by simp only [Matrix.mul_assoc]
      _ = diagonal d := by rw [hCCt, Matrix.one_mul, Matrix.mul_one]
  rw [orthDiagEigenvalues_apply, hconj, diagonal_apply_eq]

/-- Orthogonal-conjugate diagonal preconditioner `Cᵀ * diagonal (orthDiagEigenvalues C A) * C`. -/
noncomputable def orthDiagApprox (C A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Cᵀ * diagonal (orthDiagEigenvalues C A) * C

theorem orthDiagApprox_def (C A : Matrix ι ι ℝ) :
    orthDiagApprox C A = Cᵀ * diagonal (orthDiagEigenvalues C A) * C := rfl

@[simp, grind =] theorem orthDiagApprox_zero (C : Matrix ι ι ℝ) :
    orthDiagApprox C 0 = 0 := by simp [orthDiagApprox_def]

@[simp, grind =] theorem orthDiagApprox_transpose (C A : Matrix ι ι ℝ) :
    orthDiagApprox C Aᵀ = orthDiagApprox C A := by simp [orthDiagApprox_def]

@[simp, grind =] theorem orthDiagApprox_add (C A B : Matrix ι ι ℝ) :
    orthDiagApprox C (A + B) = orthDiagApprox C A + orthDiagApprox C B := by
  simp only [orthDiagApprox_def, orthDiagEigenvalues_add, Pi.add_def, ← diagonal_add,
    Matrix.mul_add, Matrix.add_mul]

@[simp, grind =] theorem orthDiagApprox_neg (C A : Matrix ι ι ℝ) :
    orthDiagApprox C (-A) = -orthDiagApprox C A := by
  simp only [orthDiagApprox_def, orthDiagEigenvalues_neg, Pi.neg_def, ← diagonal_neg,
    Matrix.mul_neg, Matrix.neg_mul]

@[simp, grind =] theorem orthDiagApprox_sub (C A B : Matrix ι ι ℝ) :
    orthDiagApprox C (A - B) = orthDiagApprox C A - orthDiagApprox C B := by
  simp only [orthDiagApprox_def, orthDiagEigenvalues_sub, Pi.sub_def, ← diagonal_sub,
    Matrix.mul_sub, Matrix.sub_mul]

@[simp, grind =] theorem orthDiagApprox_smul (C : Matrix ι ι ℝ) (r : ℝ) (A : Matrix ι ι ℝ) :
    orthDiagApprox C (r • A) = r • orthDiagApprox C A := by simp [orthDiagApprox_def, diagonal_smul]

@[simp, grind =] theorem transpose_orthDiagApprox (C A : Matrix ι ι ℝ) :
    (orthDiagApprox C A)ᵀ = orthDiagApprox C A := by
  rw [orthDiagApprox_def, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
    Matrix.mul_assoc]

/-- For every `C` and `A`, `orthDiagApprox C A` is symmetric. -/
theorem isSymm_orthDiagApprox (C A : Matrix ι ι ℝ) : (orthDiagApprox C A).IsSymm :=
  transpose_orthDiagApprox C A

/-- Conjugating `orthDiagApprox C A` by `C ∈ unitaryGroup ι ℝ` yields
`diagonal (orthDiagEigenvalues C A)`. -/
theorem mul_orthDiagApprox_mul_transpose {C : Matrix ι ι ℝ} (hC : C ∈ unitaryGroup ι ℝ)
    (A : Matrix ι ι ℝ) : C * orthDiagApprox C A * Cᵀ = diagonal (orthDiagEigenvalues C A) := by
  rw [orthDiagApprox_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_transpose_of_mem_unitaryGroup hC, Matrix.one_mul, Matrix.mul_assoc,
    mul_transpose_of_mem_unitaryGroup hC, Matrix.mul_one]

/-- Every `Cᵀ * diagonal d * C` is fixed by `orthDiagApprox C` when `C ∈ unitaryGroup ι ℝ`. -/
theorem orthDiagApprox_conj_diagonal {C : Matrix ι ι ℝ} (hC : C ∈ unitaryGroup ι ℝ) (d : ι → ℝ) :
    orthDiagApprox C (Cᵀ * diagonal d * C) = Cᵀ * diagonal d * C := by
  rw [orthDiagApprox_def, orthDiagEigenvalues_conj_diagonal hC]

/-- Idempotence of `orthDiagApprox C` when `C ∈ unitaryGroup ι ℝ`. -/
theorem orthDiagApprox_idem {C : Matrix ι ι ℝ} (hC : C ∈ unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    orthDiagApprox C (orthDiagApprox C A) = orthDiagApprox C A :=
  orthDiagApprox_def C A ▸ orthDiagApprox_conj_diagonal hC (orthDiagEigenvalues C A)

/-- For `C ∈ unitaryGroup ι ℝ`, `orthDiagApprox C A = A` iff `offDiagPart (C * A * Cᵀ) = 0`. -/
theorem orthDiagApprox_eq_self_iff {C : Matrix ι ι ℝ} (hC : C ∈ unitaryGroup ι ℝ)
    (A : Matrix ι ι ℝ) : orthDiagApprox C A = A ↔ offDiagPart (C * A * Cᵀ) = 0 := by
  have hCtC : Cᵀ * C = 1 := transpose_mul_of_mem_unitaryGroup hC
  refine ⟨fun h ↦ by rw [← h, mul_orthDiagApprox_mul_transpose hC, offDiagPart_diagonal],
    fun hoff ↦ ?_⟩
  have hdiag : C * A * Cᵀ = diagonal (orthDiagEigenvalues C A) := by
    rw [orthDiagEigenvalues_eq_diag]; exact offDiagPart_eq_zero_iff.mp hoff
  calc orthDiagApprox C A = Cᵀ * (C * A * Cᵀ) * C := by rw [orthDiagApprox_def, hdiag]
    _ = (Cᵀ * C) * A * (Cᵀ * C) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [hCtC, Matrix.one_mul, Matrix.mul_one]

/-- For `C ∈ unitaryGroup ι ℝ`, `orthDiagApprox C A = A` iff `A.IsSymm` and
`offDiagPart ((1 / 2 : ℝ) • (C * (A + Aᵀ) * Cᵀ)) = 0`. -/
theorem orthDiagApprox_eq_self_iff_isSymm_and_offDiagPart {C : Matrix ι ι ℝ}
    (hC : C ∈ unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    orthDiagApprox C A = A ↔
      A.IsSymm ∧ offDiagPart ((1 / 2 : ℝ) • (C * (A + Aᵀ) * Cᵀ)) = 0 := by
  have hsymm_eq (hA : A.IsSymm) : (1 / 2 : ℝ) • (C * (A + Aᵀ) * Cᵀ) = C * A * Cᵀ := by
    rw [hA.eq, ← two_smul ℝ A, Matrix.mul_smul, Matrix.smul_mul, smul_smul]; norm_num
  refine ⟨fun h ↦ ?_, fun ⟨hSymm, hoff⟩ ↦ ?_⟩
  · have hSymm : A.IsSymm := h ▸ isSymm_orthDiagApprox C A
    exact ⟨hSymm, by rw [hsymm_eq hSymm]; exact (orthDiagApprox_eq_self_iff hC A).mp h⟩
  · rw [hsymm_eq hSymm] at hoff; exact (orthDiagApprox_eq_self_iff hC A).mpr hoff

end OrthDiagApprox

/-! ### 3. Frobenius Invariance, Pythagoras, and Symmetric–Skew Decomposition -/

section Frobenius
open scoped Matrix.Norms.Frobenius InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma frobenius_norm_sq_eq_trace_transpose_mul (M : Matrix ι ι ℝ) :
    ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial]

/-- Orthogonal conjugation `M ↦ C * M * Cᵀ` preserves the Frobenius norm. -/
theorem frobenius_norm_mul_mul_transpose {C : Matrix ι ι ℝ} (hC : C ∈ unitaryGroup ι ℝ)
    (M : Matrix ι ι ℝ) : ‖C * M * Cᵀ‖ = ‖M‖ := by
  have hCtC : Cᵀ * C = 1 := transpose_mul_of_mem_unitaryGroup hC
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul]
  have hprod : (C * M * Cᵀ)ᵀ * (C * M * Cᵀ) = C * (Mᵀ * M) * Cᵀ := by
    calc (C * M * Cᵀ)ᵀ * (C * M * Cᵀ)
        = C * Mᵀ * (Cᵀ * C) * M * Cᵀ := by
            simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = C * (Mᵀ * M) * Cᵀ := by rw [hCtC, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hprod, trace_mul_cycle, hCtC, Matrix.one_mul]

/-- Orthogonal conjugation `M ↦ Cᵀ * M * C` preserves the Frobenius norm. -/
theorem frobenius_norm_transpose_mul_mul {C : Matrix ι ι ℝ} (hC : C ∈ unitaryGroup ι ℝ)
    (M : Matrix ι ι ℝ) : ‖Cᵀ * M * C‖ = ‖M‖ := by
  simpa only [transpose_transpose] using
    frobenius_norm_mul_mul_transpose (transpose_mem_unitaryGroup hC) M

/-- `‖orthDiagApprox C A - A‖ = ‖offDiagPart (C * A * Cᵀ)‖` in the Frobenius norm. -/
theorem frobenius_norm_orthDiagApprox_sub_eq_offDiagPart {C : Matrix ι ι ℝ}
    (hC : C ∈ unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    ‖orthDiagApprox C A - A‖ = ‖offDiagPart (C * A * Cᵀ)‖ := by
  rw [← frobenius_norm_mul_mul_transpose hC (orthDiagApprox C A - A)]
  have hconj : C * (orthDiagApprox C A - A) * Cᵀ = -offDiagPart (C * A * Cᵀ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, mul_orthDiagApprox_mul_transpose hC,
      orthDiagEigenvalues_eq_diag, offDiagPart_eq_sub_diagonal_diag, neg_sub]
  rw [hconj, norm_neg]

/-- Squared Frobenius residual `‖orthDiagApprox C A - A‖ ^ 2 = ‖offDiagPart (C * A * Cᵀ)‖ ^ 2`. -/
theorem frobenius_norm_sq_orthDiagApprox_sub_eq_offDiagPart {C : Matrix ι ι ℝ}
    (hC : C ∈ unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    ‖orthDiagApprox C A - A‖ ^ 2 = ‖offDiagPart (C * A * Cᵀ)‖ ^ 2 := by
  rw [frobenius_norm_orthDiagApprox_sub_eq_offDiagPart hC A]

private lemma frobenius_inner_diagonal_offDiagPart_eq_zero (u : ι → ℝ) (M : Matrix ι ι ℝ) :
    ⟪diagonal u, M.offDiagPart⟫_ℝ = 0 := by
  rw [frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hij : i = j; · subst hij; simp
  · simp [hij]

/-- **Generalized Pythagorean theorem in the Frobenius norm**: for `C ∈ unitaryGroup ι ℝ`,
`‖Cᵀ * diagonal d * C - A‖ ^ 2 = ‖diagonal d - diagonal (orthDiagEigenvalues C A)‖ ^ 2 +
‖orthDiagApprox C A - A‖ ^ 2`. -/
theorem frobenius_norm_sq_conj_diagonal_sub {C : Matrix ι ι ℝ} (hC : C ∈ unitaryGroup ι ℝ)
    (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    ‖Cᵀ * diagonal d * C - A‖ ^ 2 =
      ‖diagonal d - diagonal (orthDiagEigenvalues C A)‖ ^ 2 + ‖orthDiagApprox C A - A‖ ^ 2 := by
  have hCCt : C * Cᵀ = 1 := mul_transpose_of_mem_unitaryGroup hC
  rw [← frobenius_norm_mul_mul_transpose hC (Cᵀ * diagonal d * C - A),
    frobenius_norm_sq_orthDiagApprox_sub_eq_offDiagPart hC A]
  have h1 : C * (Cᵀ * diagonal d * C) * Cᵀ = diagonal d := by
    calc C * (Cᵀ * diagonal d * C) * Cᵀ
        = (C * Cᵀ) * diagonal d * (C * Cᵀ) := by simp only [Matrix.mul_assoc]
      _ = diagonal d := by rw [hCCt, Matrix.one_mul, Matrix.mul_one]
  have hconj : C * (Cᵀ * diagonal d * C - A) * Cᵀ =
      (diagonal d - diagonal (orthDiagEigenvalues C A)) + (-offDiagPart (C * A * Cᵀ)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, orthDiagEigenvalues_eq_diag,
      offDiagPart_eq_sub_diagonal_diag]; abel
  have horth : ⟪diagonal d - diagonal (orthDiagEigenvalues C A), -offDiagPart (C * A * Cᵀ)⟫_ℝ =
      0 := by
    rw [diagonal_sub, inner_neg_right, frobenius_inner_diagonal_offDiagPart_eq_zero, neg_zero]
  rw [hconj, norm_add_sq_real, horth, mul_zero, add_zero, norm_neg]

/-- `orthDiagApprox C A` minimizes `‖Cᵀ * diagonal d * C - A‖` over all `d : ι → ℝ`. -/
theorem frobenius_norm_orthDiagApprox_sub_le {C : Matrix ι ι ℝ} (hC : C ∈ unitaryGroup ι ℝ)
    (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    ‖orthDiagApprox C A - A‖ ≤ ‖Cᵀ * diagonal d * C - A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_conj_diagonal_sub hC A d]
  linarith [sq_nonneg ‖diagonal d - diagonal (orthDiagEigenvalues C A)‖]

/-- Uniqueness of the Frobenius best `C`-diagonal preconditioner:
`‖Cᵀ * diagonal d * C - A‖ = ‖orthDiagApprox C A - A‖ ↔ d = orthDiagEigenvalues C A`. -/
theorem frobenius_norm_conj_diagonal_sub_eq_iff {C : Matrix ι ι ℝ} (hC : C ∈ unitaryGroup ι ℝ)
    (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    ‖Cᵀ * diagonal d * C - A‖ = ‖orthDiagApprox C A - A‖ ↔ d = orthDiagEigenvalues C A := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, orthDiagApprox_def]⟩
  have hsq : ‖Cᵀ * diagonal d * C - A‖ ^ 2 = ‖orthDiagApprox C A - A‖ ^ 2 := by rw [h]
  rw [frobenius_norm_sq_conj_diagonal_sub hC A d] at hsq
  exact diagonal_injective (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))))

omit [DecidableEq ι] in
private lemma frobenius_inner_eq_zero_of_isSymm_of_transpose_eq_neg {X Y : Matrix ι ι ℝ}
    (hX : X.IsSymm) (hY : Yᵀ = -Y) : ⟪X, Y⟫_ℝ = 0 := by
  have hsum : ⟪X, Y⟫_ℝ = -⟪X, Y⟫_ℝ := by
    calc ⟪X, Y⟫_ℝ = ∑ i : ι, ∑ j : ι, X i j * Y i j := frobenius_real_inner_eq_sum_mul X Y
      _ = ∑ i : ι, ∑ j : ι, X j i * Y j i := Finset.sum_comm
      _ = ∑ i : ι, ∑ j : ι, X i j * (-Y i j) := Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by
              have hx : X j i = X i j := congr_fun (congr_fun hX.eq i) j
              have hy : Y j i = -Y i j := by
                simpa [transpose_apply] using congr_fun (congr_fun hY i) j
              rw [hx, hy]
      _ = -⟪X, Y⟫_ℝ := by
            simp only [mul_neg, Finset.sum_neg_distrib, ← frobenius_real_inner_eq_sum_mul]
  linarith

/-- **Symmetric and skew-symmetric Frobenius residual decomposition**:
`‖orthDiagApprox C A - A‖ ^ 2` splits into the squared Frobenius norm of the symmetrized
off-diagonal part plus `(1 / 4)` times that of `C * (A - Aᵀ) * Cᵀ`. -/
theorem frobenius_norm_sq_orthDiagApprox_sub_eq_symm_skew {C : Matrix ι ι ℝ}
    (hC : C ∈ unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    ‖orthDiagApprox C A - A‖ ^ 2 =
      ‖offDiagPart ((1 / 2 : ℝ) • (C * (A + Aᵀ) * Cᵀ))‖ ^ 2 +
        (1 / 4 : ℝ) * ‖C * (A - Aᵀ) * Cᵀ‖ ^ 2 := by
  rw [frobenius_norm_sq_orthDiagApprox_sub_eq_offDiagPart hC A]
  set S : Matrix ι ι ℝ := (1 / 2 : ℝ) • (C * (A + Aᵀ) * Cᵀ)
  set K : Matrix ι ι ℝ := (1 / 2 : ℝ) • (C * (A - Aᵀ) * Cᵀ)
  have hSK : C * A * Cᵀ = S + K := by
    simp only [S, K, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
    ext i j; dsimp; ring
  have hS_symm : S.IsSymm := by
    rw [IsSymm]; simp only [S, transpose_smul, transpose_mul, transpose_add, transpose_transpose,
      Matrix.mul_assoc]; rw [add_comm Aᵀ A]
  have hK_skew : Kᵀ = -K := by
    simp only [K, Matrix.mul_sub, Matrix.sub_mul, mul_transpose_mul_transpose_eq]
    ext i j; dsimp; ring
  have hK_diag : K.diag = 0 := by
    ext i
    have hi : K i i = -K i i := by simpa [transpose_apply] using congr_fun (congr_fun hK_skew i) i
    simp only [diag_apply, Pi.zero_apply]; linarith
  have hoff_split : offDiagPart (C * A * Cᵀ) = S.offDiagPart + K := by
    rw [hSK, offDiagPart_add, offDiagPart_eq_sub_diagonal_diag K, hK_diag]; simp
  have horth : ⟪S.offDiagPart, K⟫_ℝ = 0 :=
    frobenius_inner_eq_zero_of_isSymm_of_transpose_eq_neg (isSymm_offDiagPart hS_symm) hK_skew
  have hK_norm : ‖K‖ ^ 2 = (1 / 4 : ℝ) * ‖C * (A - Aᵀ) * Cᵀ‖ ^ 2 := by
    dsimp [K]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow]; ring
  rw [hoff_split, norm_add_sq_real, horth, mul_zero, add_zero, hK_norm]

end Frobenius

/-! ### 4. Euclidean Spectral Norm Invariance and Perturbation Formulas -/

section Spectral
open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma l2_opNorm_le_one_of_mem_unitaryGroup {U : Matrix ι ι ℝ} (hU : U ∈ unitaryGroup ι ℝ) :
    ‖U‖ ≤ 1 := by
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial,
      transpose_mul_of_mem_unitaryGroup hU, ← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  nlinarith [norm_nonneg U]

private lemma l2_opNorm_mul_mul_transpose_le {C : Matrix ι ι ℝ} (hC : C ∈ unitaryGroup ι ℝ)
    (M : Matrix ι ι ℝ) : ‖C * M * Cᵀ‖ ≤ ‖M‖ :=
  ((l2_opNorm_mul (C * M) Cᵀ).trans (mul_le_of_le_one_right (norm_nonneg _)
    (l2_opNorm_le_one_of_mem_unitaryGroup (transpose_mem_unitaryGroup hC)))).trans
    ((l2_opNorm_mul C M).trans
      (mul_le_of_le_one_left (norm_nonneg _) (l2_opNorm_le_one_of_mem_unitaryGroup hC)))

/-- Orthogonal conjugation `M ↦ C * M * Cᵀ` preserves the Euclidean operator norm. -/
theorem l2_opNorm_mul_mul_transpose {C : Matrix ι ι ℝ} (hC : C ∈ unitaryGroup ι ℝ)
    (M : Matrix ι ι ℝ) : ‖C * M * Cᵀ‖ = ‖M‖ := by
  have hCtC : Cᵀ * C = 1 := transpose_mul_of_mem_unitaryGroup hC
  refine le_antisymm (l2_opNorm_mul_mul_transpose_le hC M) ?_
  have hrev := l2_opNorm_mul_mul_transpose_le (transpose_mem_unitaryGroup hC) (C * M * Cᵀ)
  have hid : Cᵀ * (C * M * Cᵀ) * Cᵀᵀ = M := by
    calc Cᵀ * (C * M * Cᵀ) * Cᵀᵀ
        = (Cᵀ * C) * M * (Cᵀ * C) := by simp only [transpose_transpose, Matrix.mul_assoc]
      _ = M := by rw [hCtC, Matrix.one_mul, Matrix.mul_one]
  rwa [hid] at hrev

/-- Orthogonal conjugation `M ↦ Cᵀ * M * C` preserves the Euclidean operator norm. -/
theorem l2_opNorm_transpose_mul_mul {C : Matrix ι ι ℝ} (hC : C ∈ unitaryGroup ι ℝ)
    (M : Matrix ι ι ℝ) : ‖Cᵀ * M * C‖ = ‖M‖ := by
  simpa only [transpose_transpose] using
    l2_opNorm_mul_mul_transpose (transpose_mem_unitaryGroup hC) M

/-- On a nonempty finite type `ι`, `‖diagonal d‖ = sup' univ univ_nonempty (fun i ↦ |d i|)`. -/
theorem l2_opNorm_diagonal_eq_sup' [Nonempty ι] (d : ι → ℝ) :
    ‖diagonal d‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |d i|) := by
  rw [l2_opNorm_diagonal]
  refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm d i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine (pi_norm_le_iff_of_nonneg ((abs_nonneg (d i₀)).trans
    (Finset.le_sup' (fun i ↦ |d i|) (Finset.mem_univ i₀)))).mpr fun i ↦ ?_
  simpa only [Real.norm_eq_abs] using Finset.le_sup' (fun j ↦ |d j|) (Finset.mem_univ i)

/-- Exact spectral-norm perturbation identity for `orthDiagApprox C`. -/
theorem l2_opNorm_orthDiagApprox_sub {C : Matrix ι ι ℝ} (hC : C ∈ unitaryGroup ι ℝ)
    (A₁ A₂ : Matrix ι ι ℝ) :
    ‖orthDiagApprox C A₁ - orthDiagApprox C A₂‖ =
      ‖diagonal (orthDiagEigenvalues C A₁ - orthDiagEigenvalues C A₂)‖ := by
  rw [← orthDiagApprox_sub, orthDiagApprox_def, l2_opNorm_transpose_mul_mul hC,
    orthDiagEigenvalues_sub]

/-- On a nonempty finite type `ι`, `‖orthDiagApprox C A₁ - orthDiagApprox C A₂‖` equals the
maximum absolute difference of their `C`-conjugate diagonal spectra. -/
theorem l2_opNorm_orthDiagApprox_sub_eq_sup' [Nonempty ι] {C : Matrix ι ι ℝ}
    (hC : C ∈ unitaryGroup ι ℝ) (A₁ A₂ : Matrix ι ι ℝ) :
    ‖orthDiagApprox C A₁ - orthDiagApprox C A₂‖ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ |orthDiagEigenvalues C A₁ i - orthDiagEigenvalues C A₂ i|) := by
  rw [l2_opNorm_orthDiagApprox_sub hC, l2_opNorm_diagonal_eq_sup']; rfl

end Spectral

/-! ### 5. 1D & 2D Neumann DCT-II Matrices and Ng–Chan–Tang Diagonalization -/

section DCT2AndReflexiveConv
open scoped InnerProductSpace

/-- The `N × N` 1D Neumann DCT-II orthogonal matrix with rows `SimpleGraph.pathLaplacianBasis N`. -/
noncomputable def dct2Matrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k x ↦ SimpleGraph.pathLaplacianBasis N k x

theorem dct2Matrix_def (N : ℕ) :
    dct2Matrix N = Matrix.of fun k x ↦ SimpleGraph.pathLaplacianBasis N k x := rfl

@[simp, grind =] theorem dct2Matrix_apply (N : ℕ) (k x : Fin N) :
    dct2Matrix N k x = SimpleGraph.pathLaplacianBasis N k x := rfl

/-- Explicit cosine formula for `dct2Matrix N k x`. -/
theorem dct2Matrix_apply_eq_ite (N : ℕ) (k x : Fin N) :
    dct2Matrix N k x = if k.val = 0 then 1 / Real.sqrt (N : ℝ)
      else Real.sqrt (2 / (N : ℝ)) *
        Real.cos (Real.pi * (k : ℝ) * (2 * (x : ℝ) + 1) / (2 * (N : ℝ))) := by
  rw [dct2Matrix_apply, SimpleGraph.pathLaplacianBasis_apply]

/-- The `0`-th row of `dct2Matrix N` is constant equal to `1 / √N`. -/
theorem dct2Matrix_zero_apply {N : ℕ} [NeZero N] (x : Fin N) :
    dct2Matrix N 0 x = 1 / Real.sqrt (N : ℝ) := by
  rw [dct2Matrix_apply, SimpleGraph.pathLaplacianBasis_zero_const]

/-- Row orthonormality of the 1D DCT-II matrix: `dct2Matrix N * (dct2Matrix N)ᵀ = 1`. -/
theorem dct2Matrix_mul_transpose (N : ℕ) : dct2Matrix N * (dct2Matrix N)ᵀ = 1 := by
  ext j k
  have horth := (orthonormal_iff_ite.mp (SimpleGraph.pathLaplacianBasis N).orthonormal) k j
  rw [PiLp.inner_apply] at horth; rw [Matrix.mul_apply, Matrix.one_apply]
  simpa only [dct2Matrix_apply, transpose_apply, RCLike.inner_apply, conj_trivial, eq_comm]
    using horth

/-- The 1D Neumann DCT-II matrix belongs to `unitaryGroup (Fin N) ℝ`. -/
theorem dct2Matrix_mem_unitaryGroup (N : ℕ) : dct2Matrix N ∈ unitaryGroup (Fin N) ℝ :=
  mem_unitaryGroup_iff.mpr (by simpa [star_eq_conjTranspose] using dct2Matrix_mul_transpose N)

/-- Column orthonormality of the 1D DCT-II matrix: `(dct2Matrix N)ᵀ * dct2Matrix N = 1`. -/
theorem dct2Matrix_transpose_mul (N : ℕ) : (dct2Matrix N)ᵀ * dct2Matrix N = 1 :=
  transpose_mul_of_mem_unitaryGroup (dct2Matrix_mem_unitaryGroup N)

/-- The two-dimensional separable Neumann DCT-II matrix on `Fin N × Fin N`. -/
noncomputable def dct2Matrix2D (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  Matrix.of fun l p ↦ dct2Matrix N l.1 p.1 * dct2Matrix N l.2 p.2

theorem dct2Matrix2D_def (N : ℕ) :
    dct2Matrix2D N = Matrix.of fun l p ↦ dct2Matrix N l.1 p.1 * dct2Matrix N l.2 p.2 := rfl

@[simp, grind =] theorem dct2Matrix2D_apply (N : ℕ) (l p : Fin N × Fin N) :
    dct2Matrix2D N l p = dct2Matrix N l.1 p.1 * dct2Matrix N l.2 p.2 := rfl

/-- Bridge between `dct2Matrix2D N` and `SimpleGraph.boxPowerPathLaplacianBasis 2 N`. -/
theorem dct2Matrix2D_apply_eq_boxPowerPathLaplacianBasis (N : ℕ) (l p : Fin N × Fin N) :
    dct2Matrix2D N l p = SimpleGraph.boxPowerPathLaplacianBasis 2 N ![l.1, l.2] ![p.1, p.2] := by
  rw [SimpleGraph.boxPowerPathLaplacianBasis_apply, Fin.prod_univ_two]; rfl

/-- At frequency `(0, 0)`, `dct2Matrix2D N (0, 0) p = (1 / √N) ^ 2`. -/
theorem dct2Matrix2D_zero_apply {N : ℕ} [NeZero N] (p : Fin N × Fin N) :
    dct2Matrix2D N (0, 0) p = (1 / Real.sqrt (N : ℝ)) ^ 2 := by
  rw [dct2Matrix2D_apply_eq_boxPowerPathLaplacianBasis,
    show (![(0 : Fin N), 0] : Fin 2 → Fin N) = 0 by ext i; fin_cases i <;> rfl,
    SimpleGraph.boxPowerPathLaplacianBasis_zero_const]

/-- Row orthonormality of the 2D DCT-II matrix: `dct2Matrix2D N * (dct2Matrix2D N)ᵀ = 1`. -/
theorem dct2Matrix2D_mul_transpose (N : ℕ) : dct2Matrix2D N * (dct2Matrix2D N)ᵀ = 1 := by
  ext l m; rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hfact : (∑ p₁ : Fin N, ∑ p₂ : Fin N,
      dct2Matrix2D N l (p₁, p₂) * (dct2Matrix2D N)ᵀ (p₁, p₂) m) =
      ((dct2Matrix N * (dct2Matrix N)ᵀ) l.1 m.1) * ((dct2Matrix N * (dct2Matrix N)ᵀ) l.2 m.2) := by
    simp only [Matrix.mul_apply]; rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ by
      simp only [dct2Matrix2D_apply, transpose_apply]; ring
  rw [hfact, dct2Matrix_mul_transpose, Matrix.one_apply, Matrix.one_apply]
  simp only [Prod.ext_iff]; split_ifs <;> simp_all

/-- The 2D Neumann DCT-II matrix belongs to `unitaryGroup (Fin N × Fin N) ℝ`. -/
theorem dct2Matrix2D_mem_unitaryGroup (N : ℕ) :
    dct2Matrix2D N ∈ unitaryGroup (Fin N × Fin N) ℝ :=
  mem_unitaryGroup_iff.mpr (by simpa [star_eq_conjTranspose] using dct2Matrix2D_mul_transpose N)

/-- Column orthonormality of the 2D DCT-II matrix: `(dct2Matrix2D N)ᵀ * dct2Matrix2D N = 1`. -/
theorem dct2Matrix2D_transpose_mul (N : ℕ) : (dct2Matrix2D N)ᵀ * dct2Matrix2D N = 1 :=
  transpose_mul_of_mem_unitaryGroup (dct2Matrix2D_mem_unitaryGroup N)

/-- Every entry in the `0`-th column of `dct2Matrix N` (`N ≥ 1`) is strictly positive. -/
theorem dct2Matrix_origin_pos {N : ℕ} [NeZero N] (k : Fin N) : 0 < dct2Matrix N k 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [dct2Matrix_apply_eq_ite]; split_ifs with hk
  · positivity
  · refine mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · have hnn : 0 ≤ Real.pi * (k : ℝ) * (2 * ((0 : Fin N) : ℝ) + 1) / (2 * (N : ℝ)) := by
        positivity
      linarith [Real.pi_pos]
    · simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_add, mul_one]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hk_lt : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr k.isLt; nlinarith [Real.pi_pos]

/-- Every entry in the `(0, 0)`-column of `dct2Matrix2D N` (`N ≥ 1`) is strictly positive. -/
theorem dct2Matrix2D_origin_pos {N : ℕ} [NeZero N] (l : Fin N × Fin N) :
    0 < dct2Matrix2D N l (0, 0) :=
  dct2Matrix2D_apply N l (0, 0) ▸ mul_pos (dct2Matrix_origin_pos l.1) (dct2Matrix_origin_pos l.2)

/-- First-column eigenvalue formula in 1D for `A = (dct2Matrix N)ᵀ * diagonal d * dct2Matrix N`. -/
theorem dct2Matrix_eigenvalue_eq_div_origin {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} {d : Fin N → ℝ}
    (hA : A = (dct2Matrix N)ᵀ * diagonal d * dct2Matrix N) (k : Fin N) :
    d k = ((dct2Matrix N * A) *ᵥ Pi.single 0 1) k / dct2Matrix N k 0 := by
  have hCA : dct2Matrix N * A = diagonal d * dct2Matrix N := by
    rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, dct2Matrix_mul_transpose, Matrix.one_mul]
  rw [show ((dct2Matrix N * A) *ᵥ Pi.single 0 1) k = d k * dct2Matrix N k 0 by
    rw [hCA]; simp [mulVec_single, diagonal_mul],
    mul_div_cancel_right₀ _ (dct2Matrix_origin_pos k).ne']

/-- First-column eigenvalue formula in 2D for `A` diagonalized by `dct2Matrix2D N`. -/
theorem dct2Matrix2D_eigenvalue_eq_div_origin {N : ℕ} [NeZero N]
    {A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ} {d : Fin N × Fin N → ℝ}
    (hA : A = (dct2Matrix2D N)ᵀ * diagonal d * dct2Matrix2D N) (l : Fin N × Fin N) :
    d l = ((dct2Matrix2D N * A) *ᵥ Pi.single (0, 0) 1) l / dct2Matrix2D N l (0, 0) := by
  have hCA : dct2Matrix2D N * A = diagonal d * dct2Matrix2D N := by
    rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, dct2Matrix2D_mul_transpose, Matrix.one_mul]
  rw [show ((dct2Matrix2D N * A) *ᵥ Pi.single (0, 0) 1) l = d l * dct2Matrix2D N l (0, 0) by
    rw [hCA]; simp [mulVec_single, diagonal_mul],
    mul_div_cancel_right₀ _ (dct2Matrix2D_origin_pos l).ne']

/-- Half-sample symmetric (Neumann reflexive) boundary index folding `ℤ` into `Fin N`. -/
def reflIdx (N : ℕ) [NeZero N] (t : ℤ) : Fin N :=
  let r : ℕ := (t % (2 * (N : ℤ))).toNat
  if h : r < N then ⟨r, h⟩ else ⟨2 * N - 1 - r, by
    have hpos : (0 : ℤ) < 2 * (N : ℤ) := by have := NeZero.pos N; omega
    have hr : r < 2 * N := Int.ofNat_lt.mp
      ((Int.toNat_of_nonneg (Int.emod_nonneg t hpos.ne')).trans_lt (Int.emod_lt_of_pos t hpos))
    omega⟩

theorem reflIdx_def (N : ℕ) [NeZero N] (t : ℤ) :
    reflIdx N t = let r : ℕ := (t % (2 * (N : ℤ))).toNat
      if h : r < N then ⟨r, h⟩ else ⟨2 * N - 1 - r, by
        have hpos : (0 : ℤ) < 2 * (N : ℤ) := by have := NeZero.pos N; omega
        have hr : r < 2 * N := Int.ofNat_lt.mp
          ((Int.toNat_of_nonneg (Int.emod_nonneg t hpos.ne')).trans_lt (Int.emod_lt_of_pos t hpos))
        omega⟩ := rfl

/-- Underlying natural-number value of `reflIdx N t`. -/
theorem val_reflIdx (N : ℕ) [NeZero N] (t : ℤ) :
    (reflIdx N t).val = let r : ℕ := (t % (2 * (N : ℤ))).toNat
      if r < N then r else 2 * N - 1 - r := by rw [reflIdx_def]; dsimp; split_ifs <;> rfl

/-- On interior indices `x : Fin N`, `reflIdx N (x : ℤ)` equals `x`. -/
@[simp, grind =] theorem reflIdx_coe (N : ℕ) [NeZero N] (x : Fin N) : reflIdx N (x : ℤ) = x := by
  ext; rw [val_reflIdx]
  simp [Int.emod_eq_of_lt (Int.natCast_nonneg x.val) (by omega : (x : ℤ) < 2 * (N : ℤ)), x.isLt]

/-- Half-sample cosine folding identity for integer frequency `k : ℤ` and shift `t : ℤ`. -/
theorem cos_reflIdx_int (N : ℕ) [NeZero N] (k t : ℤ) :
    Real.cos (Real.pi * (k : ℝ) * (2 * (reflIdx N t : ℝ) + 1) / (2 * (N : ℝ))) =
      Real.cos (Real.pi * (k : ℝ) * (2 * (t : ℝ) + 1) / (2 * (N : ℝ))) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.pos N).ne'
  have h2N_pos : (0 : ℤ) < 2 * (N : ℤ) := by have := NeZero.pos N; omega
  set r : ℕ := (t % (2 * (N : ℤ))).toNat
  set q : ℤ := t / (2 * (N : ℤ))
  have hr_coe : (r : ℤ) = t % (2 * (N : ℤ)) :=
    Int.toNat_of_nonneg (Int.emod_nonneg t h2N_pos.ne')
  have hr_lt2N : r < 2 * N := Int.ofNat_lt.mp (hr_coe.trans_lt (Int.emod_lt_of_pos t h2N_pos))
  have ht_decomp : t = 2 * (N : ℤ) * q + (r : ℤ) := by
    rw [hr_coe]; exact (Int.mul_ediv_add_emod t (2 * (N : ℤ))).symm
  have hcos_t : Real.cos (Real.pi * (k : ℝ) * (2 * (t : ℝ) + 1) / (2 * (N : ℝ))) =
      Real.cos (Real.pi * (k : ℝ) * (2 * (r : ℝ) + 1) / (2 * (N : ℝ))) := by
    have ht_cast : (t : ℝ) = 2 * (N : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast ht_decomp
    have harg : Real.pi * (k : ℝ) * (2 * (t : ℝ) + 1) / (2 * (N : ℝ)) =
        Real.pi * (k : ℝ) * (2 * (r : ℝ) + 1) / (2 * (N : ℝ)) +
          ((k * q : ℤ) : ℝ) * (2 * Real.pi) := by rw [ht_cast]; push_cast; field_simp; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  rw [hcos_t]
  have hval : (reflIdx N t).val = if r < N then r else 2 * N - 1 - r := val_reflIdx N t
  by_cases hrN : r < N
  · have hv : (reflIdx N t).val = r := by simpa [hrN] using hval
    rw [show ((reflIdx N t : ℕ) : ℝ) = (r : ℝ) by exact_mod_cast hv]
  · have hv : (reflIdx N t).val = 2 * N - 1 - r := by simpa [hrN] using hval
    have hsub : ((reflIdx N t).val : ℤ) = 2 * (N : ℤ) - 1 - (r : ℤ) := by omega
    rw [show ((reflIdx N t : ℕ) : ℝ) = 2 * (N : ℝ) - 1 - (r : ℝ) by exact_mod_cast hsub]
    have harg : Real.pi * (k : ℝ) * (2 * (2 * (N : ℝ) - 1 - (r : ℝ)) + 1) / (2 * (N : ℝ)) =
        -(Real.pi * (k : ℝ) * (2 * (r : ℝ) + 1) / (2 * (N : ℝ))) +
          (k : ℝ) * (2 * Real.pi) := by field_simp; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-- Half-sample cosine folding identity for natural-number frequency `k : ℕ` and shift `t : ℤ`. -/
theorem cos_reflIdx (N : ℕ) [NeZero N] (k : ℕ) (t : ℤ) :
    Real.cos (Real.pi * (k : ℝ) * (2 * (reflIdx N t : ℝ) + 1) / (2 * (N : ℝ))) =
      Real.cos (Real.pi * (k : ℝ) * (2 * (t : ℝ) + 1) / (2 * (N : ℝ))) := by
  simpa using cos_reflIdx_int N (k : ℤ) t

/-- Evaluating `dct2Matrix N k` at `reflIdx N t` unfolds directly to the integer cosine argument. -/
theorem dct2Matrix_reflIdx (N : ℕ) [NeZero N] (k : Fin N) (t : ℤ) :
    dct2Matrix N k (reflIdx N t) = if k.val = 0 then 1 / Real.sqrt (N : ℝ)
      else Real.sqrt (2 / (N : ℝ)) *
        Real.cos (Real.pi * (k : ℝ) * (2 * (t : ℝ) + 1) / (2 * (N : ℝ))) := by
  rw [dct2Matrix_apply_eq_ite]; split_ifs with hk; · rfl
  · rw [cos_reflIdx N k.val t]

/-- Symmetric-pair 1D DCT-II eigenfunction identity for `dct2Matrix N`. -/
theorem dct2Matrix_reflIdx_sub_add_reflIdx_add (N : ℕ) [NeZero N] (k x : Fin N) (u : ℤ) :
    dct2Matrix N k (reflIdx N ((x : ℤ) - u)) + dct2Matrix N k (reflIdx N ((x : ℤ) + u)) =
      2 * Real.cos (Real.pi * (k : ℝ) * (u : ℝ) / (N : ℝ)) * dct2Matrix N k x := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.pos N).ne'
  rw [dct2Matrix_reflIdx, dct2Matrix_reflIdx, dct2Matrix_apply_eq_ite]; split_ifs with hk
  · rw [show (k : ℝ) = 0 by exact_mod_cast hk, mul_zero, zero_mul, zero_div, Real.cos_zero]; ring
  · set α : ℝ := Real.pi * (k : ℝ) * (2 * (x : ℝ) + 1) / (2 * (N : ℝ))
    set β : ℝ := Real.pi * (k : ℝ) * (u : ℝ) / (N : ℝ)
    have hsub : Real.pi * (k : ℝ) * (2 * (((x : ℤ) - u : ℤ) : ℝ) + 1) / (2 * (N : ℝ)) = α - β := by
      dsimp [α, β]; push_cast; field_simp; ring
    have hadd : Real.pi * (k : ℝ) * (2 * (((x : ℤ) + u : ℤ) : ℝ) + 1) / (2 * (N : ℝ)) = α + β := by
      dsimp [α, β]; push_cast; field_simp; ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]; dsimp [α, β]; ring

/-- Two-dimensional reflexive (Neumann) convolution matrix on `Fin N × Fin N`. -/
noncomputable def reflConvMatrix2D (N : ℕ) [NeZero N] (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  Matrix.of fun p q ↦ ∑ uv ∈ S,
    if (reflIdx N ((p.1 : ℤ) - uv.1), reflIdx N ((p.2 : ℤ) - uv.2)) = q then w uv else 0

theorem reflConvMatrix2D_def (N : ℕ) [NeZero N] (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    reflConvMatrix2D N S w = Matrix.of fun p q ↦ ∑ uv ∈ S,
      if (reflIdx N ((p.1 : ℤ) - uv.1), reflIdx N ((p.2 : ℤ) - uv.2)) = q then w uv else 0 := rfl

@[simp, grind =] theorem reflConvMatrix2D_apply (N : ℕ) [NeZero N] (S : Finset (ℤ × ℤ))
    (w : ℤ × ℤ → ℝ) (p q : Fin N × Fin N) :
    reflConvMatrix2D N S w p q = ∑ uv ∈ S,
      if (reflIdx N ((p.1 : ℤ) - uv.1), reflIdx N ((p.2 : ℤ) - uv.2)) = q then w uv else 0 := rfl

/-- Action of `reflConvMatrix2D N S w` on `x : Fin N × Fin N → ℝ` at grid point `p`. -/
theorem reflConvMatrix2D_mulVec (N : ℕ) [NeZero N] (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ)
    (x : Fin N × Fin N → ℝ) (p : Fin N × Fin N) :
    (reflConvMatrix2D N S w *ᵥ x) p =
      ∑ uv ∈ S, w uv * x (reflIdx N ((p.1 : ℤ) - uv.1), reflIdx N ((p.2 : ℤ) - uv.2)) := by
  rw [mulVec, dotProduct]
  have hexpand : (∑ q : Fin N × Fin N, reflConvMatrix2D N S w p q * x q) =
      ∑ q : Fin N × Fin N, ∑ uv ∈ S,
        if (reflIdx N ((p.1 : ℤ) - uv.1), reflIdx N ((p.2 : ℤ) - uv.2)) = q then w uv * x q
        else 0 := Finset.sum_congr rfl fun q _ ↦ by
    rw [reflConvMatrix2D_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun uv _ ↦ by split_ifs <;> ring
  rw [hexpand, Finset.sum_comm]; exact Finset.sum_congr rfl fun uv _ ↦ by simp

/-- Cosine eigenvalue symbol of a 2D reflexive convolution stencil `(S, w)` on `Fin N × Fin N`. -/
noncomputable def reflConvEigenvalues (N : ℕ) (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    Fin N × Fin N → ℝ := fun l ↦ ∑ uv ∈ S,
  w uv * Real.cos (Real.pi * (l.1 : ℝ) * (uv.1 : ℝ) / (N : ℝ)) *
    Real.cos (Real.pi * (l.2 : ℝ) * (uv.2 : ℝ) / (N : ℝ))

theorem reflConvEigenvalues_def (N : ℕ) (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    reflConvEigenvalues N S w = fun l ↦ ∑ uv ∈ S,
      w uv * Real.cos (Real.pi * (l.1 : ℝ) * (uv.1 : ℝ) / (N : ℝ)) *
        Real.cos (Real.pi * (l.2 : ℝ) * (uv.2 : ℝ) / (N : ℝ)) := rfl

@[simp, grind =] theorem reflConvEigenvalues_apply (N : ℕ) (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ)
    (l : Fin N × Fin N) : reflConvEigenvalues N S w l = ∑ uv ∈ S,
      w uv * Real.cos (Real.pi * (l.1 : ℝ) * (uv.1 : ℝ) / (N : ℝ)) *
        Real.cos (Real.pi * (l.2 : ℝ) * (uv.2 : ℝ) / (N : ℝ)) := rfl

/-- At zero frequency `(0, 0)`, `reflConvEigenvalues N S w (0, 0) = ∑ uv ∈ S, w uv`. -/
theorem reflConvEigenvalues_zero (N : ℕ) [NeZero N] (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    reflConvEigenvalues N S w (0, 0) = ∑ uv ∈ S, w uv := by simp

/-- For nonnegative weights on `S`, `|reflConvEigenvalues N S w l| ≤ ∑ uv ∈ S, w uv`. -/
theorem abs_reflConvEigenvalues_le (N : ℕ) {S : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ}
    (hw : ∀ uv ∈ S, 0 ≤ w uv) (l : Fin N × Fin N) :
    |reflConvEigenvalues N S w l| ≤ ∑ uv ∈ S, w uv := by
  rw [reflConvEigenvalues_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun uv huv ↦ ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (hw uv huv)]
  set c₁ := |Real.cos (Real.pi * (l.1 : ℝ) * (uv.1 : ℝ) / (N : ℝ))|
  set c₂ := |Real.cos (Real.pi * (l.2 : ℝ) * (uv.2 : ℝ) / (N : ℝ))|
  have hprod : c₁ * c₂ ≤ 1 := by
    nlinarith [Real.abs_cos_le_one (Real.pi * (l.1 : ℝ) * (uv.1 : ℝ) / (N : ℝ)),
      Real.abs_cos_le_one (Real.pi * (l.2 : ℝ) * (uv.2 : ℝ) / (N : ℝ)),
      abs_nonneg (Real.cos (Real.pi * (l.1 : ℝ) * (uv.1 : ℝ) / (N : ℝ))),
      abs_nonneg (Real.cos (Real.pi * (l.2 : ℝ) * (uv.2 : ℝ) / (N : ℝ)))]
  calc w uv * c₁ * c₂ = w uv * (c₁ * c₂) := by ring
    _ ≤ w uv * 1 := mul_le_mul_of_nonneg_left hprod (hw uv huv)
    _ = w uv := mul_one _

private lemma sum_involution_weight_eq {S : Finset (ℤ × ℤ)} {w F : ℤ × ℤ → ℝ}
    (σ : ℤ × ℤ → ℤ × ℤ) (hinv : ∀ x, σ (σ x) = x) (hmem : ∀ x ∈ S, σ x ∈ S)
    (hw : ∀ x ∈ S, w (σ x) = w x) :
    ∑ uv ∈ S, w uv * F uv = ∑ uv ∈ S, w uv * F (σ uv) :=
  Finset.sum_bij (fun uv _ ↦ σ uv) hmem
    (fun _ _ _ _ hab ↦ by simpa only [hinv] using congrArg σ hab)
    (fun b hb ↦ ⟨σ b, hmem b hb, hinv b⟩) (fun uv huv ↦ by rw [hw uv huv, hinv uv])

/-- **Ng–Chan–Tang two-dimensional DCT-II diagonalization theorem**: when `S` and `w` are doubly
symmetric across both axes, `reflConvMatrix2D N S w` is diagonalized by `dct2Matrix2D N` with
diagonal spectrum `reflConvEigenvalues N S w`. -/
theorem reflConvMatrix2D_eq_dct2Matrix2D_conj_diagonal
    (N : ℕ) [NeZero N] {S : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ}
    (hS₁ : ∀ u v, (-u, v) ∈ S ↔ (u, v) ∈ S) (hS₂ : ∀ u v, (u, -v) ∈ S ↔ (u, v) ∈ S)
    (hw₁ : ∀ uv ∈ S, w (-uv.1, uv.2) = w uv) (hw₂ : ∀ uv ∈ S, w (uv.1, -uv.2) = w uv) :
    reflConvMatrix2D N S w =
      (dct2Matrix2D N)ᵀ * diagonal (reflConvEigenvalues N S w) * dct2Matrix2D N := by
  have heig (l p : Fin N × Fin N) : (reflConvMatrix2D N S w *ᵥ fun q ↦ dct2Matrix2D N l q) p =
      reflConvEigenvalues N S w l * dct2Matrix2D N l p := by
    let F : ℤ × ℤ → ℝ := fun uv ↦ dct2Matrix N l.1 (reflIdx N ((p.1 : ℤ) - uv.1)) *
      dct2Matrix N l.2 (reflIdx N ((p.2 : ℤ) - uv.2))
    have hmul : (reflConvMatrix2D N S w *ᵥ fun q ↦ dct2Matrix2D N l q) p =
        ∑ uv ∈ S, w uv * F uv := reflConvMatrix2D_mulVec N S w _ p
    have hflip₁ := sum_involution_weight_eq (F := F) (fun uv ↦ (-uv.1, uv.2))
      (fun ⟨_, _⟩ ↦ by simp) (fun uv huv ↦ (hS₁ uv.1 uv.2).mpr huv) hw₁
    have hflip₂ := sum_involution_weight_eq (F := F) (fun uv ↦ (uv.1, -uv.2))
      (fun ⟨_, _⟩ ↦ by simp) (fun uv huv ↦ (hS₂ uv.1 uv.2).mpr huv) hw₂
    have hflip₁₂ := sum_involution_weight_eq (F := F) (fun uv ↦ (-uv.1, -uv.2))
      (fun ⟨_, _⟩ ↦ by simp) (fun uv huv ↦ (hS₁ uv.1 (-uv.2)).mpr ((hS₂ uv.1 uv.2).mpr huv))
      (fun uv huv ↦ (hw₁ (uv.1, -uv.2) ((hS₂ uv.1 uv.2).mpr huv)).trans (hw₂ uv huv))
    have havg : ∑ uv ∈ S, w uv * F uv = (1 / 4 : ℝ) * ∑ uv ∈ S,
        w uv * (F uv + F (-uv.1, uv.2) + F (uv.1, -uv.2) + F (-uv.1, -uv.2)) := by
      have hsum4 : (∑ uv ∈ S, w uv * F uv) + (∑ uv ∈ S, w uv * F (-uv.1, uv.2)) +
          (∑ uv ∈ S, w uv * F (uv.1, -uv.2)) + (∑ uv ∈ S, w uv * F (-uv.1, -uv.2)) =
          ∑ uv ∈ S, w uv * (F uv + F (-uv.1, uv.2) + F (uv.1, -uv.2) + F (-uv.1, -uv.2)) := by
        simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun uv _ ↦ by ring
      linarith
    rw [hmul, havg, Finset.mul_sum, reflConvEigenvalues_apply, dct2Matrix2D_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    have h1 := dct2Matrix_reflIdx_sub_add_reflIdx_add N l.1 p.1 uv.1
    have h2 := dct2Matrix_reflIdx_sub_add_reflIdx_add N l.2 p.2 uv.2
    have hF_sum : F uv + F (-uv.1, uv.2) + F (uv.1, -uv.2) + F (-uv.1, -uv.2) =
        (dct2Matrix N l.1 (reflIdx N ((p.1 : ℤ) - uv.1)) +
          dct2Matrix N l.1 (reflIdx N ((p.1 : ℤ) + uv.1))) *
        (dct2Matrix N l.2 (reflIdx N ((p.2 : ℤ) - uv.2)) +
          dct2Matrix N l.2 (reflIdx N ((p.2 : ℤ) + uv.2))) := by
      dsimp [F]; simp only [sub_neg_eq_add]; ring
    rw [hF_sum, h1, h2]; ring
  have hmul_transpose : reflConvMatrix2D N S w * (dct2Matrix2D N)ᵀ =
      (dct2Matrix2D N)ᵀ * diagonal (reflConvEigenvalues N S w) := by
    ext p l; rw [show (reflConvMatrix2D N S w * (dct2Matrix2D N)ᵀ) p l =
        (reflConvMatrix2D N S w *ᵥ fun q ↦ dct2Matrix2D N l q) p by
      simp [Matrix.mul_apply, mulVec, dotProduct], heig l p, mul_diagonal, transpose_apply,
      mul_comm]
  rw [← Matrix.mul_one (reflConvMatrix2D N S w), ← dct2Matrix2D_transpose_mul N,
    ← Matrix.mul_assoc, hmul_transpose]

/-- Under double symmetry of `(S, w)`, `reflConvMatrix2D N S w` is symmetric. -/
theorem isSymm_reflConvMatrix2D (N : ℕ) [NeZero N] {S : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ}
    (hS₁ : ∀ u v, (-u, v) ∈ S ↔ (u, v) ∈ S) (hS₂ : ∀ u v, (u, -v) ∈ S ↔ (u, v) ∈ S)
    (hw₁ : ∀ uv ∈ S, w (-uv.1, uv.2) = w uv) (hw₂ : ∀ uv ∈ S, w (uv.1, -uv.2) = w uv) :
    (reflConvMatrix2D N S w).IsSymm := by
  rw [reflConvMatrix2D_eq_dct2Matrix2D_conj_diagonal N hS₁ hS₂ hw₁ hw₂, IsSymm, transpose_mul,
    transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

/-- Under double symmetry of `(S, w)`, `orthDiagEigenvalues (dct2Matrix2D N)` recovers
`reflConvEigenvalues N S w`. -/
theorem orthDiagEigenvalues_dct2Matrix2D_reflConvMatrix2D
    (N : ℕ) [NeZero N] {S : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ}
    (hS₁ : ∀ u v, (-u, v) ∈ S ↔ (u, v) ∈ S) (hS₂ : ∀ u v, (u, -v) ∈ S ↔ (u, v) ∈ S)
    (hw₁ : ∀ uv ∈ S, w (-uv.1, uv.2) = w uv) (hw₂ : ∀ uv ∈ S, w (uv.1, -uv.2) = w uv) :
    orthDiagEigenvalues (dct2Matrix2D N) (reflConvMatrix2D N S w) = reflConvEigenvalues N S w := by
  rw [reflConvMatrix2D_eq_dct2Matrix2D_conj_diagonal N hS₁ hS₂ hw₁ hw₂]
  exact orthDiagEigenvalues_conj_diagonal (dct2Matrix2D_mem_unitaryGroup N) _

/-- Under double symmetry of `(S, w)`, `orthDiagApprox (dct2Matrix2D N)` fixes
`reflConvMatrix2D N S w`. -/
theorem orthDiagApprox_dct2Matrix2D_reflConvMatrix2D
    (N : ℕ) [NeZero N] {S : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ}
    (hS₁ : ∀ u v, (-u, v) ∈ S ↔ (u, v) ∈ S) (hS₂ : ∀ u v, (u, -v) ∈ S ↔ (u, v) ∈ S)
    (hw₁ : ∀ uv ∈ S, w (-uv.1, uv.2) = w uv) (hw₂ : ∀ uv ∈ S, w (uv.1, -uv.2) = w uv) :
    orthDiagApprox (dct2Matrix2D N) (reflConvMatrix2D N S w) = reflConvMatrix2D N S w := by
  rw [reflConvMatrix2D_eq_dct2Matrix2D_conj_diagonal N hS₁ hS₂ hw₁ hw₂]
  exact orthDiagApprox_conj_diagonal (dct2Matrix2D_mem_unitaryGroup N) _

/-- Doubly symmetric reflexive convolution matrices with nonnegative weights summing to `1` are
doubly stochastic. -/
theorem reflConvMatrix2D_mem_doublyStochastic
    (N : ℕ) [NeZero N] {S : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ}
    (hS₁ : ∀ u v, (-u, v) ∈ S ↔ (u, v) ∈ S) (hS₂ : ∀ u v, (u, -v) ∈ S ↔ (u, v) ∈ S)
    (hw₁ : ∀ uv ∈ S, w (-uv.1, uv.2) = w uv) (hw₂ : ∀ uv ∈ S, w (uv.1, -uv.2) = w uv)
    (hw_nonneg : ∀ uv ∈ S, 0 ≤ w uv) (hw_sum : ∑ uv ∈ S, w uv = 1) :
    reflConvMatrix2D N S w ∈ doublyStochastic ℝ (Fin N × Fin N) := by
  have hSymm : (reflConvMatrix2D N S w).IsSymm := isSymm_reflConvMatrix2D N hS₁ hS₂ hw₁ hw₂
  have hrow : reflConvMatrix2D N S w *ᵥ 1 = 1 := by
    ext p; rw [reflConvMatrix2D_mulVec]; simpa using hw_sum
  refine mem_doublyStochastic.mpr ⟨fun p q ↦ ?_, hrow, ?_⟩
  · rw [reflConvMatrix2D_apply]; refine Finset.sum_nonneg fun uv huv ↦ ?_
    split_ifs; · exact hw_nonneg uv huv
    · exact le_rfl
  · rw [← mulVec_transpose, hSymm.eq, hrow]
end DCT2AndReflexiveConv

/-! ### 6. Doubly Stochastic Spectral Norm and Concrete `Fin 2` Witnesses -/

section DoublyStochasticSpectral
open scoped Matrix.Norms.L2Operator

/-- Normalized nonnegative doubly symmetric reflexive convolution matrices on `Fin N × Fin N`
(`N ≥ 1`) have Euclidean operator norm `1`. -/
theorem l2_opNorm_reflConvMatrix2D_eq_one
    (N : ℕ) [NeZero N] {S : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ}
    (hS₁ : ∀ u v, (-u, v) ∈ S ↔ (u, v) ∈ S) (hS₂ : ∀ u v, (u, -v) ∈ S ↔ (u, v) ∈ S)
    (hw₁ : ∀ uv ∈ S, w (-uv.1, uv.2) = w uv) (hw₂ : ∀ uv ∈ S, w (uv.1, -uv.2) = w uv)
    (hw_nonneg : ∀ uv ∈ S, 0 ≤ w uv) (hw_sum : ∑ uv ∈ S, w uv = 1) :
    ‖reflConvMatrix2D N S w‖ = 1 :=
  l2_opNorm_eq_one_of_mem_doublyStochastic
    (reflConvMatrix2D_mem_doublyStochastic N hS₁ hS₂ hw₁ hw₂ hw_nonneg hw_sum)
end DoublyStochasticSpectral

section Witnesses
/-- Concrete `Fin 2` positive witness: `C = dct2Matrix 2` and `A = Cᵀ * diagonal ![1, 3] * C`
satisfy `C ∈ unitaryGroup (Fin 2) ℝ`, `A.offDiagPart ≠ 0`, and `orthDiagApprox C A = A`. -/
theorem exists_orthDiagApprox_eq_self_fin_two :
    ∃ C A : Matrix (Fin 2) (Fin 2) ℝ,
      C ∈ unitaryGroup (Fin 2) ℝ ∧ A.offDiagPart ≠ 0 ∧ orthDiagApprox C A = A := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := dct2Matrix 2
  let A : Matrix (Fin 2) (Fin 2) ℝ := Cᵀ * diagonal ![1, 3] * C
  have hC : C ∈ unitaryGroup (Fin 2) ℝ := dct2Matrix_mem_unitaryGroup 2
  refine ⟨C, A, hC, fun hoff ↦ ?_, orthDiagApprox_conj_diagonal hC ![1, 3]⟩
  have h01_zero : A 0 1 = 0 := (offDiagPart_eq_zero_iff_forall_ne.mp hoff) 0 1 (by decide)
  have hcol01 : C 0 0 * C 0 1 + C 1 0 * C 1 1 = 0 := by
    simpa only [C, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, Matrix.one_apply,
      show ((0 : Fin 2) = 1) ↔ False by decide, ↓reduceIte] using
        congr_fun (congr_fun (dct2Matrix_transpose_mul 2) 0) 1
  have hA01 : A 0 1 = C 0 0 * C 0 1 + 3 * (C 1 0 * C 1 1) := by
    simp only [A, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, diagonal_apply,
      Fin.isValue, ↓reduceIte, show ((0 : Fin 2) = 1) ↔ False by decide,
      show ((1 : Fin 2) = 0) ↔ False by decide, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add]; ring
  have hprod0 : C 0 0 * C 0 1 = 1 / 2 := by
    rw [show C 0 0 = 1 / Real.sqrt 2 from dct2Matrix_zero_apply (N := 2) 0,
      show C 0 1 = 1 / Real.sqrt 2 from dct2Matrix_zero_apply (N := 2) 1]
    field_simp; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- Concrete `Fin 2` negative witness: `C = 1` and `A` with `A 0 1 = 3`, `A 1 0 = 1`,
`A 0 0 = A 1 1 = 0` have both symmetrized off-diagonal and skew-symmetric errors nonzero, so
`orthDiagApprox C A ≠ A`. -/
theorem exists_orthDiagApprox_ne_self_fin_two :
    ∃ C A : Matrix (Fin 2) (Fin 2) ℝ, C ∈ unitaryGroup (Fin 2) ℝ ∧
      offDiagPart ((1 / 2 : ℝ) • (C * (A + Aᵀ) * Cᵀ)) ≠ 0 ∧
      C * (A - Aᵀ) * Cᵀ ≠ 0 ∧ orthDiagApprox C A ≠ A := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 3 else if i = 1 ∧ j = 0 then 1 else 0
  have hne : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨I₂, A, Submonoid.one_mem _, fun hsymm ↦ ?_, fun hskew ↦ ?_, fun heq ↦ ?_⟩
  · have hval := congr_fun (congr_fun hsymm 0) 1; dsimp [I₂] at hval
    rw [transpose_one, Matrix.one_mul, Matrix.mul_one, offDiagPart_apply_of_ne _ hne] at hval
    dsimp [A, Function.swap] at hval; norm_num [hne, hne.symm] at hval
  · have hval := congr_fun (congr_fun hskew 0) 1; dsimp [I₂] at hval
    rw [transpose_one, Matrix.one_mul, Matrix.mul_one] at hval
    dsimp [A, Function.swap] at hval; norm_num [hne, hne.symm] at hval
  · have hSymm :=
      ((orthDiagApprox_eq_self_iff_isSymm_and_offDiagPart (Submonoid.one_mem _) A).mp heq).1
    have hval : Aᵀ 0 1 = A 0 1 := congr_fun (congr_fun hSymm.eq 0) 1
    dsimp [A] at hval; norm_num [hne, hne.symm] at hval

section SpectralWitnesses
open scoped Matrix.Norms.L2Operator
/-- Concrete `Fin 2 × Fin 2` positive witness: the five-point cross blur stencil yields a
non-diagonal doubly stochastic matrix fixed by `orthDiagApprox (dct2Matrix2D 2)` with norm `1`. -/
theorem exists_reflConvMatrix2D_doublyStochastic_fin_two :
    ∃ (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ),
      reflConvMatrix2D 2 S w ∈ doublyStochastic ℝ (Fin 2 × Fin 2) ∧
        (reflConvMatrix2D 2 S w).offDiagPart ≠ 0 ∧
        orthDiagApprox (dct2Matrix2D 2) (reflConvMatrix2D 2 S w) = reflConvMatrix2D 2 S w ∧
        ‖reflConvMatrix2D 2 S w‖ = 1 := by
  let S : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}
  let w : ℤ × ℤ → ℝ := fun uv ↦ if uv = (0, 0) then 1 / 3 else 1 / 6
  have hS₁ (u v : ℤ) : (-u, v) ∈ S ↔ (u, v) ∈ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have hS₂ (u v : ℤ) : (u, -v) ∈ S ↔ (u, v) ∈ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have hw₁ (uv : ℤ × ℤ) (_ : uv ∈ S) : w (-uv.1, uv.2) = w uv := by
    rcases uv with ⟨u, v⟩; simp only [w, Prod.mk.injEq, neg_eq_zero]
  have hw₂ (uv : ℤ × ℤ) (_ : uv ∈ S) : w (uv.1, -uv.2) = w uv := by
    rcases uv with ⟨u, v⟩; simp only [w, Prod.mk.injEq, neg_eq_zero]
  have hw_nn (uv : ℤ × ℤ) (_ : uv ∈ S) : 0 ≤ w uv := by dsimp [w]; split_ifs <;> norm_num
  have hw_sum : ∑ uv ∈ S, w uv = 1 := by simp only [S]; norm_num [w]
  refine ⟨S, w, reflConvMatrix2D_mem_doublyStochastic 2 hS₁ hS₂ hw₁ hw₂ hw_nn hw_sum,
    fun hoff ↦ ?_, orthDiagApprox_dct2Matrix2D_reflConvMatrix2D 2 hS₁ hS₂ hw₁ hw₂,
    l2_opNorm_reflConvMatrix2D_eq_one 2 hS₁ hS₂ hw₁ hw₂ hw_nn hw_sum⟩
  have hzero := (offDiagPart_eq_zero_iff_forall_ne.mp hoff) (0, 0) (1, 0) (by decide)
  rw [reflConvMatrix2D_apply] at hzero
  have hcond : (reflIdx 2 (((0 : Fin 2) : ℤ) - (-1)), reflIdx 2 (((0 : Fin 2) : ℤ) - 0)) =
      ((1 : Fin 2), (0 : Fin 2)) := by decide
  have hhit : (if (reflIdx 2 (((0 : Fin 2) : ℤ) - (-1)), reflIdx 2 (((0 : Fin 2) : ℤ) - 0)) =
      ((1 : Fin 2), (0 : Fin 2)) then w (-1, 0) else 0) = 1 / 6 := by
    simp only [hcond, ↓reduceIte]; norm_num [w]
  have hle := Finset.single_le_sum
    (f := fun uv : ℤ × ℤ ↦ if (reflIdx 2 (((0 : Fin 2) : ℤ) - uv.1),
        reflIdx 2 (((0 : Fin 2) : ℤ) - uv.2)) = ((1 : Fin 2), (0 : Fin 2)) then w uv else 0)
    (fun uv huv ↦ by split_ifs; · exact hw_nn uv huv
                     · exact le_rfl) (by simp [S] : ((-1 : ℤ), (0 : ℤ)) ∈ S)
  rw [hhit] at hle; linarith

/-- Concrete `Fin 2 × Fin 2` negative sharpness witness: `S = {(1, 0)}` with `w = 1` satisfies
`w ≥ 0` and `∑ uv ∈ S, w uv = 1`, yet `reflConvMatrix2D 2 S w` is not symmetric. -/
theorem exists_reflConvMatrix2D_not_isSymm_fin_two :
    ∃ (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ), (∀ uv ∈ S, 0 ≤ w uv) ∧ ∑ uv ∈ S, w uv = 1 ∧
      ¬ (reflConvMatrix2D 2 S w).IsSymm ∧
      orthDiagApprox (dct2Matrix2D 2) (reflConvMatrix2D 2 S w) ≠ reflConvMatrix2D 2 S w := by
  let S : Finset (ℤ × ℤ) := {(1, 0)}
  let w : ℤ × ℤ → ℝ := fun _ ↦ 1
  have hnot_symm : ¬ (reflConvMatrix2D 2 S w).IsSymm := fun hSymm ↦ by
    have hc10 : (reflIdx 2 (((1 : Fin 2) : ℤ) - 1), reflIdx 2 (((0 : Fin 2) : ℤ) - 0)) =
        ((0 : Fin 2), (0 : Fin 2)) := by decide
    have hc01 : (reflIdx 2 (((0 : Fin 2) : ℤ) - 1), reflIdx 2 (((0 : Fin 2) : ℤ) - 0)) ≠
        ((1 : Fin 2), (0 : Fin 2)) := by decide
    have h10 : reflConvMatrix2D 2 S w (1, 0) (0, 0) = 1 := by
      rw [reflConvMatrix2D_apply, Finset.sum_singleton]; simp only [hc10, ↓reduceIte, w]
    have h01 : reflConvMatrix2D 2 S w (0, 0) (1, 0) = 0 := by
      rw [reflConvMatrix2D_apply, Finset.sum_singleton]; simp only [hc01, ↓reduceIte]
    have heq := congr_fun (congr_fun hSymm.eq (0, 0)) (1, 0)
    simp only [transpose_apply] at heq; linarith
  exact ⟨S, w, fun _ _ ↦ zero_le_one, by simp [S, w], hnot_symm,
    fun happrox ↦ hnot_symm (happrox ▸ isSymm_orthDiagApprox _ _)⟩
end SpectralWitnesses
end Witnesses
end Matrix
