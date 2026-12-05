module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GolubKahan

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Inexact Golub–Kahan Bidiagonalization, Hybrid Krylov Projection, and Relaxation Bounds

Algebraic, variational, and spectral perturbation theory for inexact Golub–Kahan decompositions and
projected Krylov solvers over `ℝ`: right/left rank-1 perturbation operators, inexact Golub–Kahan
prefix closure and exact Golub–Kahan bridge, induced inexact Lanczos and right-only inexact Arnoldi
relations, projected inexact LSQR / CGLS / hybrid Tikhonov solvers with shift invariance,
Simoncini–Szyld componentwise and relaxation bounds, and `Fin 2` witnesses.

## Main declarations

* `Matrix.inexactPerturbRight`, `Matrix.inexactPerturbLeft`, `Matrix.transpose_inexactPerturbLeft`,
  `Matrix.inexactPerturbRight_mulVec_col`, `Matrix.add_inexactPerturbRight_mulVec_col`,
  `Matrix.inexactPerturbRight_mulVec_mulVec`, `Matrix.norm_inexactPerturbRight_toEuclideanLin_le`,
  `Matrix.transpose_inexactPerturbLeft_mulVec_col`,
  `Matrix.transpose_add_inexactPerturbLeft_mulVec_col`.
* `Matrix.IsInexactGolubKahan`, `Matrix.IsInexactGolubKahan.prefix`,
  `Matrix.IsGolubKahanBidiag.isInexactGolubKahan`, `Matrix.inexactNormalPerturb`,
  `Matrix.transpose_mul_self_add_inexactNormalPerturb`, `Matrix.topSquare_transpose_mul`,
  `Matrix.IsInexactGolubKahan.isRectUpperHessenberg_transpose_L_mul_M`,
  `Matrix.IsInexactGolubKahan.inexactNormal_mul_firstCols`,
  `Matrix.IsInexactGolubKahan.mul_transpose_L_mul_M_eq`,
  `Matrix.IsInexactGolubKahan.inexactNormalPerturb_mulVec_col`,
  `Matrix.IsInexactGolubKahan.norm_inexactNormalPerturb_mulVec_col_le`,
  `Matrix.inexactArnoldiPerturb`, `Matrix.IsInexactArnoldi`,
  `Matrix.inexactNormalPerturb_zero_eq_inexactArnoldiPerturb`,
  `Matrix.IsInexactGolubKahan.isInexactArnoldi_zero`.
* `Matrix.hybridIlsqrCoeff`, `Matrix.isLeast_tikhonovObjective_hybridIlsqrCoeff`,
  `Matrix.tikhonovObjective_eq_hybridIlsqrCoeff_iff`, `Matrix.augResNorm`,
  `Matrix.IsInexactGolubKahan.norm_ilsqr_residual_eq_U`,
  `Matrix.IsInexactGolubKahan.norm_ilsqr_residual_eq`,
  `Matrix.isLeastSquaresSol_M_iff_normal_mulVec`,
  `Matrix.IsInexactGolubKahan.icgls_gram_compression`,
  `Matrix.IsInexactGolubKahan.icgls_rhs_compression`,
  `Matrix.IsInexactGolubKahan.icgls_petrovGalerkin_iff`,
  `Matrix.IsInexactGolubKahan.hybrid_ilsqr_objective_eq`,
  `Matrix.IsInexactGolubKahan.hybrid_icgls_gram_compression`,
  `Matrix.IsInexactGolubKahan.inexactNormal_shift_mul_firstCols`,
  `Matrix.IsInexactGolubKahan.inexactNormal_diag_shift_mul_firstCols`.
* `Matrix.minSingularValue_mul_abs_le_prefix_residual`,
  `Matrix.sum_opNorm_mul_abs_le_of_prefix_residual`,
  `Matrix.sum_opNorm_mul_abs_le_of_div_prefix_residual`,
  `Matrix.sq_le_minSingularValue_gram_add_sq`, `Matrix.minSingularValue_gram_add_sq_pos`,
  `Matrix.augResNorm_pos_of_beta_ne_zero`,
  `Matrix.sqrt_minSingularValue_gram_mul_abs_le_augResNorm`,
  `Matrix.sum_opNorm_mul_abs_le_and_sq_le_of_augResNorm`.
* `Matrix.exists_isInexactGolubKahan_and_not_fin_two`,
  `Matrix.exists_isInexactArnoldi_and_not_fin_two`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Matrix

/-! ### 1. Right and left rank-1 perturbation operators -/

section PerturbOps
variable {m n k : ℕ}
/-- Right rank-1 perturbation operator `∑ j : Fin k, (E j *ᵥ v_j) v_jᵀ`. -/
def inexactPerturbRight (E : Fin k → Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin m) (Fin n) ℝ := ∑ j : Fin k, vecMulVec (E j *ᵥ V.col j) (V.col j)

/-- Definitional expansion of `Matrix.inexactPerturbRight`. -/
theorem inexactPerturbRight_def (E : Fin k → Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) :
    inexactPerturbRight E V = ∑ j : Fin k, vecMulVec (E j *ᵥ V.col j) (V.col j) := rfl

/-- Entrywise formula for `Matrix.inexactPerturbRight`. -/
@[simp, grind =] theorem inexactPerturbRight_apply (E : Fin k → Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) (r : Fin m) (c : Fin n) :
    inexactPerturbRight E V r c = ∑ j : Fin k, (E j *ᵥ V.col j) r * V c j := by
  simp [inexactPerturbRight, Matrix.sum_apply, vecMulVec_apply]

/-- With zero step perturbations `E = 0`, `Matrix.inexactPerturbRight` vanishes. -/
@[simp, grind =] theorem inexactPerturbRight_zero_left (V : Matrix (Fin n) (Fin k) ℝ) :
    inexactPerturbRight (0 : Fin k → Matrix (Fin m) (Fin n) ℝ) V = 0 := by ext; simp

/-- With a zero basis matrix `V = 0`, `Matrix.inexactPerturbRight` vanishes. -/
@[simp, grind =] theorem inexactPerturbRight_zero_right (E : Fin k → Matrix (Fin m) (Fin n) ℝ) :
    inexactPerturbRight E (0 : Matrix (Fin n) (Fin k) ℝ) = 0 := by ext; simp

/-- Left rank-1 perturbation operator `∑ i : Fin k, u_i ((F i)ᵀ *ᵥ u_i)ᵀ = ∑ i, u_i u_iᵀ (F i)`. -/
def inexactPerturbLeft (F : Fin k → Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin m) (Fin n) ℝ := ∑ i : Fin k, vecMulVec (U.col i) ((F i)ᵀ *ᵥ U.col i)

/-- Definitional expansion of `Matrix.inexactPerturbLeft`. -/
theorem inexactPerturbLeft_def (F : Fin k → Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin k) ℝ) :
    inexactPerturbLeft F U = ∑ i : Fin k, vecMulVec (U.col i) ((F i)ᵀ *ᵥ U.col i) := rfl

/-- Entrywise formula for `Matrix.inexactPerturbLeft`. -/
@[simp, grind =] theorem inexactPerturbLeft_apply (F : Fin k → Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin k) ℝ) (r : Fin m) (c : Fin n) :
    inexactPerturbLeft F U r c = ∑ i : Fin k, U r i * ((F i)ᵀ *ᵥ U.col i) c := by
  simp [inexactPerturbLeft, Matrix.sum_apply, vecMulVec_apply]

/-- With zero adjoint step perturbations `F = 0`, `Matrix.inexactPerturbLeft` vanishes. -/
@[simp, grind =] theorem inexactPerturbLeft_zero_left (U : Matrix (Fin m) (Fin k) ℝ) :
    inexactPerturbLeft (0 : Fin k → Matrix (Fin m) (Fin n) ℝ) U = 0 := by ext; simp

/-- With a zero left basis matrix `U = 0`, `Matrix.inexactPerturbLeft` vanishes. -/
@[simp, grind =] theorem inexactPerturbLeft_zero_right (F : Fin k → Matrix (Fin m) (Fin n) ℝ) :
    inexactPerturbLeft F (0 : Matrix (Fin m) (Fin k) ℝ) = 0 := by ext; simp

/-- Transpose duality: `(inexactPerturbLeft F U)ᵀ = inexactPerturbRight (fun i ↦ (F i)ᵀ) U`. -/
@[simp, grind =] theorem transpose_inexactPerturbLeft (F : Fin k → Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin k) ℝ) :
    (inexactPerturbLeft F U)ᵀ = inexactPerturbRight (fun i ↦ (F i)ᵀ) U := by
  ext r c; simp [inexactPerturbLeft_apply, inexactPerturbRight_apply, mul_comm]

private lemma vecMulVec_mulVec_eq (u : Fin m → ℝ) (v w : Fin n → ℝ) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext r; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

private lemma norm_toLp_col_eq_one {Q : Matrix (Fin m) (Fin k) ℝ} (hQ : Qᵀ * Q = 1) (j : Fin k) :
    ‖WithLp.toLp 2 (Q.col j)‖ = 1 := by
  have hU : Q.IsUnitaryCols :=
    isUnitaryCols_iff.mpr (by simpa [conjTranspose_eq_transpose_of_trivial] using hQ)
  have heq : WithLp.toLp 2 (Q.col j) = Q.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) := by
    apply WithLp.ofLp_injective 2; ext
    simp [toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single]
  rw [heq, hU.norm_toEuclideanLin, PiLp.norm_single, norm_one]

open scoped Matrix.Norms.L2Operator in
private lemma norm_toEuclideanLin_le_opNorm_mul (X : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖X.toEuclideanLin x‖ ≤ ‖X‖ * ‖x‖ := X.l2_opNorm_mulVec x

/-- When `Vᵀ * V = 1`, `inexactPerturbRight E V` acts on column `j` of `V` as `E j *ᵥ V.col j`. -/
theorem inexactPerturbRight_mulVec_col (E : Fin k → Matrix (Fin m) (Fin n) ℝ)
    {V : Matrix (Fin n) (Fin k) ℝ} (hV : Vᵀ * V = 1) (j : Fin k) :
    inexactPerturbRight E V *ᵥ V.col j = E j *ᵥ V.col j := by
  have horth (i : Fin k) : V.col i ⬝ᵥ V.col j = if i = j then 1 else 0 := by
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using Matrix.ext_iff.mpr hV i j
  rw [inexactPerturbRight_def, sum_mulVec]; simp [vecMulVec_mulVec_eq, horth]

/-- When `Vᵀ * V = 1`, `(A + inexactPerturbRight E V) *ᵥ V.col j = (A + E j) *ᵥ V.col j`. -/
theorem add_inexactPerturbRight_mulVec_col (A : Matrix (Fin m) (Fin n) ℝ)
    (E : Fin k → Matrix (Fin m) (Fin n) ℝ) {V : Matrix (Fin n) (Fin k) ℝ} (hV : Vᵀ * V = 1)
    (j : Fin k) : (A + inexactPerturbRight E V) *ᵥ V.col j = (A + E j) *ᵥ V.col j := by
  rw [add_mulVec, inexactPerturbRight_mulVec_col E hV j, add_mulVec]

/-- When `Vᵀ * V = 1`, `inexactPerturbRight E V *ᵥ (V *ᵥ s) = ∑ j, s j • (E j *ᵥ V.col j)`. -/
theorem inexactPerturbRight_mulVec_mulVec (E : Fin k → Matrix (Fin m) (Fin n) ℝ)
    {V : Matrix (Fin n) (Fin k) ℝ} (hV : Vᵀ * V = 1) (s : Fin k → ℝ) :
    inexactPerturbRight E V *ᵥ (V *ᵥ s) = ∑ j : Fin k, s j • (E j *ᵥ V.col j) := by
  have hVs : V *ᵥ s = ∑ j : Fin k, s j • V.col j := by ext r; simp [mulVec, dotProduct, mul_comm]
  rw [hVs, mulVec_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mulVec_smul, inexactPerturbRight_mulVec_col E hV j]

open scoped Matrix.Norms.L2Operator in
/-- Euclidean operator-norm bound `‖(inexactPerturbRight E V) (V s)‖ ≤ ∑ j, ‖E j‖ * |s j|`
under `Vᵀ * V = 1`. -/
theorem norm_inexactPerturbRight_toEuclideanLin_le (E : Fin k → Matrix (Fin m) (Fin n) ℝ)
    {V : Matrix (Fin n) (Fin k) ℝ} (hV : Vᵀ * V = 1) (s : EuclideanSpace ℝ (Fin k)) :
    ‖(inexactPerturbRight E V).toEuclideanLin (V.toEuclideanLin s)‖ ≤
      ∑ j : Fin k, ‖E j‖ * |s j| := by
  have hlin : (inexactPerturbRight E V).toEuclideanLin (V.toEuclideanLin s) =
      ∑ j : Fin k, s j • (E j).toEuclideanLin (WithLp.toLp 2 (V.col j)) := by
    apply WithLp.ofLp_injective 2
    simpa only [toLpLin_apply, WithLp.ofLp_sum, WithLp.ofLp_smul] using
      inexactPerturbRight_mulVec_mulVec E hV s.ofLp
  rw [hlin]; refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact (norm_toEuclideanLin_le_opNorm_mul (E j) _).trans_eq
    (by rw [norm_toLp_col_eq_one hV j, mul_one])

/-- When `Uᵀ * U = 1`, `(inexactPerturbLeft F U)ᵀ *ᵥ U.col i = (F i)ᵀ *ᵥ U.col i`. -/
theorem transpose_inexactPerturbLeft_mulVec_col (F : Fin k → Matrix (Fin m) (Fin n) ℝ)
    {U : Matrix (Fin m) (Fin k) ℝ} (hU : Uᵀ * U = 1) (i : Fin k) :
    (inexactPerturbLeft F U)ᵀ *ᵥ U.col i = (F i)ᵀ *ᵥ U.col i := by
  rw [transpose_inexactPerturbLeft, inexactPerturbRight_mulVec_col _ hU i]

/-- When `Uᵀ * U = 1`, `(A + inexactPerturbLeft F U)ᵀ *ᵥ U.col i = (A + F i)ᵀ *ᵥ U.col i`. -/
theorem transpose_add_inexactPerturbLeft_mulVec_col (A : Matrix (Fin m) (Fin n) ℝ)
    (F : Fin k → Matrix (Fin m) (Fin n) ℝ) {U : Matrix (Fin m) (Fin k) ℝ} (hU : Uᵀ * U = 1)
    (i : Fin k) : (A + inexactPerturbLeft F U)ᵀ *ᵥ U.col i = (A + F i)ᵀ *ᵥ U.col i := by
  rw [transpose_add, transpose_inexactPerturbLeft,
    add_inexactPerturbRight_mulVec_col Aᵀ _ hU i, ← transpose_add]
end PerturbOps

/-! ### 2. Inexact Golub–Kahan decomposition, derived inexact Lanczos, and inexact Arnoldi -/

section InexactGolubKahan
private lemma mul_apply_eq_mulVec_col {m n k : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin k) ℝ) (p : Fin m) (c : Fin k) :
    (X * Y) p c = (X *ᵥ Y.col c) p := by simp [Matrix.mul_apply, mulVec, dotProduct]

private lemma sum_castLE_eq_of_zero_above {a b : ℕ} (hab : a ≤ b) (f : Fin b → ℝ)
    (hz : ∀ l : Fin b, a ≤ (l : ℕ) → f l = 0) :
    ∑ r : Fin a, f (Fin.castLE hab r) = ∑ l : Fin b, f l :=
  Finset.sum_of_injOn (Fin.castLE hab) (fun _ _ _ _ e ↦ Fin.castLE_inj.mp e)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun l _ hl ↦ hz l (by
      by_contra hlt; push Not at hlt; exact hl ⟨⟨l.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩))
    (fun _ _ ↦ rfl)

/-- `k`-step inexact Golub–Kahan decomposition for `(A, r₀)` with step perturbations `(E, F)`,
orthonormal bases `(U, V)`, rectangular upper Hessenberg `M`, and lower triangular `L`. -/
def IsInexactGolubKahan {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r₀ : Fin m → ℝ)
    (E : Fin k → Matrix (Fin m) (Fin n) ℝ) (F : Fin (k + 1) → Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin (k + 1)) ℝ) (V : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (β : ℝ) :
    Prop :=
  Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ β • U.col 0 = r₀ ∧ M.IsRectUpperHessenberg ∧ L.IsLowerTriangular ∧
    (A + inexactPerturbRight E V.firstCols) * V.firstCols = U * M ∧
    (A + inexactPerturbLeft F U)ᵀ * U = V * Lᵀ

/-- Definitional expansion of `Matrix.IsInexactGolubKahan`. -/
theorem isInexactGolubKahan_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r₀ : Fin m → ℝ)
    (E : Fin k → Matrix (Fin m) (Fin n) ℝ) (F : Fin (k + 1) → Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin (k + 1)) ℝ) (V : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (β : ℝ) :
    IsInexactGolubKahan A r₀ E F U V M L β ↔
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ β • U.col 0 = r₀ ∧ M.IsRectUpperHessenberg ∧
        L.IsLowerTriangular ∧ (A + inexactPerturbRight E V.firstCols) * V.firstCols = U * M ∧
        (A + inexactPerturbLeft F U)ᵀ * U = V * Lᵀ := Iff.rfl

/-- Simplification characterization of `Matrix.IsInexactGolubKahan`. -/
@[simp, grind =] theorem isInexactGolubKahan_iff {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {r₀ : Fin m → ℝ}
    {E : Fin k → Matrix (Fin m) (Fin n) ℝ} {F : Fin (k + 1) → Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {β : ℝ} :
    IsInexactGolubKahan A r₀ E F U V M L β ↔
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ β • U.col 0 = r₀ ∧ M.IsRectUpperHessenberg ∧
        L.IsLowerTriangular ∧ (A + inexactPerturbRight E V.firstCols) * V.firstCols = U * M ∧
        (A + inexactPerturbLeft F U)ᵀ * U = V * Lᵀ := Iff.rfl

/-- Exact-to-inexact bridge from `(k + 1)`-step `Matrix.IsGolubKahanBidiag` (`E = 0`, `F = 0`,
`L = lowerBidiag α γ`, `M = (lowerBidiag α γ).firstCols`). -/
theorem IsGolubKahanBidiag.isInexactGolubKahan {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {r₀ : Fin m → ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin (k + 1)) ℝ}
    {α : Fin (k + 1) → ℝ} {β : ℝ} {γ : Fin k → ℝ} {βNext : ℝ} {uNext : Fin m → ℝ}
    (h : IsGolubKahanBidiag A r₀ U V α β γ βNext uNext) :
    IsInexactGolubKahan A r₀ 0 0 U V (lowerBidiag α γ).firstCols (lowerBidiag α γ) β := by
  have hM : (lowerBidiag α γ).firstCols.IsRectUpperHessenberg :=
    isRectUpperHessenberg_iff.mpr fun i j hij ↦ by
      rw [firstCols_apply]; exact lowerBidiag_apply_ne α γ ⟨by simp; omega, by simp; omega⟩
  have hL : (lowerBidiag α γ).IsLowerTriangular := fun i j hij ↦ by
    have hlt : (i : ℕ) < (j : ℕ) := hij; exact lowerBidiag_apply_ne α γ ⟨by omega, by omega⟩
  have hAV : (A + inexactPerturbRight 0 V.firstCols) * V.firstCols =
      U * (lowerBidiag α γ).firstCols := by
    rw [inexactPerturbRight_zero_left, add_zero, mul_firstCols,
      h.mul_V_eq_of_pos (Nat.succ_pos k), mul_firstCols]
    ext p c; rw [firstCols_apply, Matrix.add_apply]
    simp [vecMulVec_apply, Pi.single_eq_of_ne (Fin.ne_of_lt c.isLt : c.castSucc ≠ ⟨k, _⟩)]
  have hAtU : (A + inexactPerturbLeft 0 U)ᵀ * U = V * (lowerBidiag α γ)ᵀ := by
    rw [inexactPerturbLeft_zero_left, add_zero]; exact h.transpose_A_mul_U
  exact ⟨h.transpose_U_mul_self, h.transpose_V_mul_self, h.smul_col_zero (Nat.succ_pos k),
    hM, hL, hAV, hAtU⟩

section NormalAndArnoldiDefs
variable {m n k : ℕ}
/-- Induced normal-equation perturbation operator
`(inexactPerturbLeft F U)ᵀ * A + Aᵀ * inexactPerturbRight E V.firstCols +
  (inexactPerturbLeft F U)ᵀ * inexactPerturbRight E V.firstCols`. -/
def inexactNormalPerturb (A : Matrix (Fin m) (Fin n) ℝ)
    (E : Fin k → Matrix (Fin m) (Fin n) ℝ) (F : Fin (k + 1) → Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin (k + 1)) ℝ) (V : Matrix (Fin n) (Fin (k + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (inexactPerturbLeft F U)ᵀ * A + Aᵀ * inexactPerturbRight E V.firstCols +
    (inexactPerturbLeft F U)ᵀ * inexactPerturbRight E V.firstCols

/-- Definitional expansion of `Matrix.inexactNormalPerturb`. -/
theorem inexactNormalPerturb_def (A : Matrix (Fin m) (Fin n) ℝ)
    (E : Fin k → Matrix (Fin m) (Fin n) ℝ) (F : Fin (k + 1) → Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin (k + 1)) ℝ) (V : Matrix (Fin n) (Fin (k + 1)) ℝ) :
    inexactNormalPerturb A E F U V =
      (inexactPerturbLeft F U)ᵀ * A + Aᵀ * inexactPerturbRight E V.firstCols +
        (inexactPerturbLeft F U)ᵀ * inexactPerturbRight E V.firstCols := rfl

/-- Entrywise formula for `Matrix.inexactNormalPerturb`. -/
@[simp, grind =] theorem inexactNormalPerturb_apply (A : Matrix (Fin m) (Fin n) ℝ)
    (E : Fin k → Matrix (Fin m) (Fin n) ℝ) (F : Fin (k + 1) → Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin (k + 1)) ℝ) (V : Matrix (Fin n) (Fin (k + 1)) ℝ) (r c : Fin n) :
    inexactNormalPerturb A E F U V r c =
      ((inexactPerturbLeft F U)ᵀ * A) r c + (Aᵀ * inexactPerturbRight E V.firstCols) r c +
        ((inexactPerturbLeft F U)ᵀ * inexactPerturbRight E V.firstCols) r c := by
  simp [inexactNormalPerturb]

/-- With `E = 0` and `F = 0`, `Matrix.inexactNormalPerturb` vanishes. -/
@[simp, grind =] theorem inexactNormalPerturb_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin (k + 1)) ℝ) (V : Matrix (Fin n) (Fin (k + 1)) ℝ) :
    inexactNormalPerturb A 0 0 U V = 0 := by simp [inexactNormalPerturb]

/-- Multiplicative factorization `Aᵀ * A + inexactNormalPerturb A E F U V =
(A + inexactPerturbLeft F U)ᵀ * (A + inexactPerturbRight E V.firstCols)`. -/
theorem transpose_mul_self_add_inexactNormalPerturb (A : Matrix (Fin m) (Fin n) ℝ)
    (E : Fin k → Matrix (Fin m) (Fin n) ℝ) (F : Fin (k + 1) → Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin (k + 1)) ℝ) (V : Matrix (Fin n) (Fin (k + 1)) ℝ) :
    Aᵀ * A + inexactNormalPerturb A E F U V =
      (A + inexactPerturbLeft F U)ᵀ * (A + inexactPerturbRight E V.firstCols) := by
  rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, inexactNormalPerturb_def]; abel

/-- Column-coupled inexact Arnoldi normal perturbation
`inexactPerturbRight (fun j ↦ Aᵀ * E j + (F j.succ)ᵀ * A + (F j.succ)ᵀ * E j) V.firstCols`. -/
def inexactArnoldiPerturb (A : Matrix (Fin m) (Fin n) ℝ)
    (E : Fin k → Matrix (Fin m) (Fin n) ℝ) (F : Fin (k + 1) → Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (k + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  inexactPerturbRight (fun j : Fin k ↦ Aᵀ * E j + (F j.succ)ᵀ * A + (F j.succ)ᵀ * E j) V.firstCols

/-- Definitional expansion of `Matrix.inexactArnoldiPerturb`. -/
theorem inexactArnoldiPerturb_def (A : Matrix (Fin m) (Fin n) ℝ)
    (E : Fin k → Matrix (Fin m) (Fin n) ℝ) (F : Fin (k + 1) → Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (k + 1)) ℝ) :
    inexactArnoldiPerturb A E F V =
      inexactPerturbRight (fun j : Fin k ↦ Aᵀ * E j + (F j.succ)ᵀ * A + (F j.succ)ᵀ * E j)
        V.firstCols := rfl

/-- Entrywise formula for `Matrix.inexactArnoldiPerturb`. -/
@[simp, grind =] theorem inexactArnoldiPerturb_apply (A : Matrix (Fin m) (Fin n) ℝ)
    (E : Fin k → Matrix (Fin m) (Fin n) ℝ) (F : Fin (k + 1) → Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (k + 1)) ℝ) (r c : Fin n) :
    inexactArnoldiPerturb A E F V r c =
      ∑ j : Fin k, ((Aᵀ * E j + (F j.succ)ᵀ * A + (F j.succ)ᵀ * E j) *ᵥ V.firstCols.col j) r *
        V c j.castSucc := by simp [inexactArnoldiPerturb]

/-- With `E = 0` and `F = 0`, `Matrix.inexactArnoldiPerturb` vanishes. -/
@[simp, grind =] theorem inexactArnoldiPerturb_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (k + 1)) ℝ) : inexactArnoldiPerturb A 0 0 V = 0 := by ext; simp

/-- `k`-step inexact Arnoldi relation on `Aᵀ * A`: `Vᵀ * V = 1`, `H.IsRectUpperHessenberg`, and
`(Aᵀ * A + inexactArnoldiPerturb A E F V) * V.firstCols = V * H`. -/
def IsInexactArnoldi (A : Matrix (Fin m) (Fin n) ℝ)
    (E : Fin k → Matrix (Fin m) (Fin n) ℝ) (F : Fin (k + 1) → Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (k + 1)) ℝ) (H : Matrix (Fin (k + 1)) (Fin k) ℝ) : Prop :=
  Vᵀ * V = 1 ∧ H.IsRectUpperHessenberg ∧
    (Aᵀ * A + inexactArnoldiPerturb A E F V) * V.firstCols = V * H

/-- Definitional expansion of `Matrix.IsInexactArnoldi`. -/
theorem isInexactArnoldi_def (A : Matrix (Fin m) (Fin n) ℝ)
    (E : Fin k → Matrix (Fin m) (Fin n) ℝ) (F : Fin (k + 1) → Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (k + 1)) ℝ) (H : Matrix (Fin (k + 1)) (Fin k) ℝ) :
    IsInexactArnoldi A E F V H ↔ Vᵀ * V = 1 ∧ H.IsRectUpperHessenberg ∧
      (Aᵀ * A + inexactArnoldiPerturb A E F V) * V.firstCols = V * H := Iff.rfl

/-- Simplification characterization of `Matrix.IsInexactArnoldi`. -/
@[simp, grind =] theorem isInexactArnoldi_iff {A : Matrix (Fin m) (Fin n) ℝ}
    {E : Fin k → Matrix (Fin m) (Fin n) ℝ} {F : Fin (k + 1) → Matrix (Fin m) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin (k + 1)) ℝ} {H : Matrix (Fin (k + 1)) (Fin k) ℝ} :
    IsInexactArnoldi A E F V H ↔ Vᵀ * V = 1 ∧ H.IsRectUpperHessenberg ∧
      (Aᵀ * A + inexactArnoldiPerturb A E F V) * V.firstCols = V * H := Iff.rfl

/-- When `F = 0`, `Matrix.inexactNormalPerturb` coincides with `Matrix.inexactArnoldiPerturb`. -/
theorem inexactNormalPerturb_zero_eq_inexactArnoldiPerturb (A : Matrix (Fin m) (Fin n) ℝ)
    (E : Fin k → Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin (k + 1)) ℝ)
    (V : Matrix (Fin n) (Fin (k + 1)) ℝ) :
    inexactNormalPerturb A E 0 U V = inexactArnoldiPerturb A E 0 V := by
  have hleft : inexactNormalPerturb A E 0 U V = Aᵀ * inexactPerturbRight E V.firstCols := by
    simp [inexactNormalPerturb_def]
  rw [hleft]; ext r c; rw [inexactArnoldiPerturb_apply, Matrix.mul_apply]
  have hlhs : (∑ x : Fin m, Aᵀ r x * inexactPerturbRight E V.firstCols x c) =
      ∑ j : Fin k, ∑ x : Fin m, A x r * ((E j *ᵥ V.firstCols.col j) x * V c j.castSucc) := by
    simp_rw [inexactPerturbRight_apply, firstCols_apply, transpose_apply, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hlhs]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h0 : Aᵀ * E j + ((0 : Fin (k + 1) → Matrix (Fin m) (Fin n) ℝ) j.succ)ᵀ * A +
      ((0 : Fin (k + 1) → Matrix (Fin m) (Fin n) ℝ) j.succ)ᵀ * E j = Aᵀ * E j := by simp
  rw [h0, ← mulVec_mulVec]; simp only [mulVec, dotProduct, transpose_apply]; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by ring
end NormalAndArnoldiDefs
/-- The top `k × k` block of `Lᵀ * M` equals `L.firstColsᵀ * M`. -/
theorem topSquare_transpose_mul {I R : Type*} [Fintype I] [NonUnitalNonAssocSemiring R] {k : ℕ}
    (L : Matrix I (Fin (k + 1)) R) (M : Matrix I (Fin k) R) :
    (Lᵀ * M).topSquare = L.firstColsᵀ * M := by ext; simp [Matrix.mul_apply]

/-! ### 3. Projected inexact LSQR, inexact CGLS, hybrid Tikhonov solvers, and shift invariance -/

/-- Projected hybrid inexact LSQR Tikhonov coefficient vector
`(M.tikhonovMatrix (lam ^ 2)).toEuclideanLin (β • e₀)` at damping parameter `lam`. -/
noncomputable def hybridIlsqrCoeff {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (β lam : ℝ) : EuclideanSpace ℝ (Fin k) :=
  (M.tikhonovMatrix (lam ^ 2)).toEuclideanLin (β • EuclideanSpace.single 0 1)

/-- Definitional expansion of `Matrix.hybridIlsqrCoeff`. -/
theorem hybridIlsqrCoeff_def {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (β lam : ℝ) :
    hybridIlsqrCoeff M β lam =
      (M.tikhonovMatrix (lam ^ 2)).toEuclideanLin (β • EuclideanSpace.single 0 1) := rfl

/-- At `β = 0`, `Matrix.hybridIlsqrCoeff` vanishes. -/
@[simp, grind =] theorem hybridIlsqrCoeff_zero_beta {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (lam : ℝ) : hybridIlsqrCoeff M 0 lam = 0 := by simp [hybridIlsqrCoeff_def]

/-- Coordinate `mulVec` formula for `Matrix.hybridIlsqrCoeff`. -/
theorem hybridIlsqrCoeff_ofLp {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (β lam : ℝ) :
    (hybridIlsqrCoeff M β lam).ofLp =
      ((Mᵀ * M + (lam ^ 2) • 1)⁻¹ * Mᵀ) *ᵥ (β • Pi.single 0 1) := by
  change M.tikhonovMatrix (lam ^ 2) *ᵥ (β • EuclideanSpace.single 0 1).ofLp = _
  rw [tikhonovMatrix_def, conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq,
    WithLp.ofLp_smul, EuclideanSpace.single, PiLp.ofLp_single]

/-- For `lam ≠ 0`, `hybridIlsqrCoeff M β lam` globally minimizes
`M.tikhonovObjective (β • e₀) (lam ^ 2)`. -/
theorem isLeast_tikhonovObjective_hybridIlsqrCoeff {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (β : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    IsLeast (Set.range (M.tikhonovObjective (β • EuclideanSpace.single 0 1) (lam ^ 2)))
      (M.tikhonovObjective (β • EuclideanSpace.single 0 1) (lam ^ 2)
        (hybridIlsqrCoeff M β lam)) :=
  M.isLeast_tikhonovObjective (β • EuclideanSpace.single 0 1) (sq_pos_of_ne_zero hlam)

/-- For `lam ≠ 0`, `hybridIlsqrCoeff M β lam` uniquely minimizes
`M.tikhonovObjective (β • e₀) (lam ^ 2)`. -/
theorem tikhonovObjective_eq_hybridIlsqrCoeff_iff {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (β : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (s : EuclideanSpace ℝ (Fin k)) :
    M.tikhonovObjective (β • EuclideanSpace.single 0 1) (lam ^ 2) s =
      M.tikhonovObjective (β • EuclideanSpace.single 0 1) (lam ^ 2)
        (hybridIlsqrCoeff M β lam) ↔ s = hybridIlsqrCoeff M β lam :=
  M.tikhonovObjective_eq_iff (β • EuclideanSpace.single 0 1) (sq_pos_of_ne_zero hlam) s

/-- Augmented Tikhonov residual norm `√(‖M s - β e₀‖ ^ 2 + lam ^ 2 * ‖s‖ ^ 2)`. -/
noncomputable def augResNorm {m k : ℕ} (M : Matrix (Fin (m + 1)) (Fin k) ℝ) (β lam : ℝ)
    (s : EuclideanSpace ℝ (Fin k)) : ℝ :=
  Real.sqrt (M.tikhonovObjective (β • EuclideanSpace.single 0 1) (lam ^ 2) s)

/-- Definitional expansion of `Matrix.augResNorm`. -/
theorem augResNorm_def {m k : ℕ} (M : Matrix (Fin (m + 1)) (Fin k) ℝ) (β lam : ℝ)
    (s : EuclideanSpace ℝ (Fin k)) :
    augResNorm M β lam s =
      Real.sqrt (M.tikhonovObjective (β • EuclideanSpace.single 0 1) (lam ^ 2) s) := rfl

/-- At `lam = 0`, `Matrix.augResNorm` reduces to `‖M s - β e₀‖`. -/
@[simp, grind =] theorem augResNorm_zero_param {m k : ℕ} (M : Matrix (Fin (m + 1)) (Fin k) ℝ)
    (β : ℝ) (s : EuclideanSpace ℝ (Fin k)) :
    augResNorm M β 0 s = ‖M.toEuclideanLin s - β • EuclideanSpace.single 0 1‖ := by
  rw [augResNorm_def, zero_pow two_ne_zero, tikhonovObjective_zero_param,
    Real.sqrt_sq (norm_nonneg _)]

/-- `Matrix.augResNorm` is unconditionally nonnegative. -/
theorem augResNorm_nonneg {m k : ℕ} (M : Matrix (Fin (m + 1)) (Fin k) ℝ) (β lam : ℝ)
    (s : EuclideanSpace ℝ (Fin k)) : 0 ≤ augResNorm M β lam s := Real.sqrt_nonneg _

/-- Squaring `Matrix.augResNorm` recovers `M.tikhonovObjective (β • e₀) (lam ^ 2) s`. -/
@[simp, grind =] theorem sq_augResNorm_eq_tikhonovObjective {m k : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin k) ℝ) (β lam : ℝ) (s : EuclideanSpace ℝ (Fin k)) :
    augResNorm M β lam s ^ 2 =
      M.tikhonovObjective (β • EuclideanSpace.single 0 1) (lam ^ 2) s := by
  rw [augResNorm_def, Real.sq_sqrt]; rw [tikhonovObjective_def]; positivity

/-- Normal-equation characterization of least-squares solutions for `(M, β • e₀)` over `ℝ`. -/
theorem isLeastSquaresSol_M_iff_normal_mulVec {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (β : ℝ) (s : EuclideanSpace ℝ (Fin k)) :
    M.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) s ↔
      (Mᵀ * M) *ᵥ s.ofLp = Mᵀ *ᵥ (β • Pi.single 0 1) := by
  rw [M.isLeastSquaresSol_iff_normal_mulVec, conjTranspose_eq_transpose_of_trivial,
    WithLp.ofLp_smul, EuclideanSpace.single, PiLp.ofLp_single]

private lemma transpose_firstCols_mul_eq_topSquare {n k : ℕ}
    {V : Matrix (Fin n) (Fin (k + 1)) ℝ} (hV : Vᵀ * V = 1) (H : Matrix (Fin (k + 1)) (Fin k) ℝ) :
    V.firstColsᵀ * V * H = H.topSquare := by
  have hVV (i : Fin k) (l : Fin (k + 1)) :
      (V.firstColsᵀ * V) i l = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) i.castSucc l := by
    simpa [Matrix.mul_apply] using Matrix.ext_iff.mpr hV i.castSucc l
  ext i j; rw [Matrix.mul_apply, topSquare_apply]
  trans ∑ l : Fin (k + 1), (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) i.castSucc l * H l j
  · exact Finset.sum_congr rfl fun l _ ↦ by rw [hVV i l]
  · simp [Matrix.one_apply]

namespace IsInexactGolubKahan
variable {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {r₀ : Fin m → ℝ}
  {E : Fin k → Matrix (Fin m) (Fin n) ℝ} {F : Fin (k + 1) → Matrix (Fin m) (Fin n) ℝ}
  {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin (k + 1)) ℝ}
  {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {β : ℝ}

/-- Left basis columns are orthonormal (`Uᵀ * U = 1`). -/
theorem transpose_U_mul_self (h : IsInexactGolubKahan A r₀ E F U V M L β) : Uᵀ * U = 1 := h.1

/-- Right basis columns are orthonormal (`Vᵀ * V = 1`). -/
theorem transpose_V_mul_self (h : IsInexactGolubKahan A r₀ E F U V M L β) : Vᵀ * V = 1 := h.2.1

/-- Leading `k` right basis columns are orthonormal (`V.firstColsᵀ * V.firstCols = 1`). -/
theorem transpose_firstCols_V_mul_self (h : IsInexactGolubKahan A r₀ E F U V M L β) :
    V.firstColsᵀ * V.firstCols = 1 := ext fun r s ↦ by
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    Matrix.ext_iff.mpr h.transpose_V_mul_self r.castSucc s.castSucc

/-- `U` has unitary columns (`U.IsUnitaryCols`). -/
theorem isUnitaryCols_U (h : IsInexactGolubKahan A r₀ E F U V M L β) : U.IsUnitaryCols :=
  isUnitaryCols_iff.mpr (by simpa [conjTranspose_eq_transpose_of_trivial] using h.1)

/-- `V` has unitary columns (`V.IsUnitaryCols`). -/
theorem isUnitaryCols_V (h : IsInexactGolubKahan A r₀ E F U V M L β) : V.IsUnitaryCols :=
  isUnitaryCols_iff.mpr (by simpa [conjTranspose_eq_transpose_of_trivial] using h.2.1)

/-- `V.firstCols` has unitary columns (`V.firstCols.IsUnitaryCols`). -/
theorem isUnitaryCols_firstCols_V (h : IsInexactGolubKahan A r₀ E F U V M L β) :
    V.firstCols.IsUnitaryCols :=
  isUnitaryCols_iff.mpr
    (by simpa [conjTranspose_eq_transpose_of_trivial] using h.transpose_firstCols_V_mul_self)

/-- Initial residual alignment `β • U.col 0 = r₀`. -/
theorem smul_col_zero (h : IsInexactGolubKahan A r₀ E F U V M L β) : β • U.col 0 = r₀ := h.2.2.1

/-- Forward coupling matrix `M` is rectangular upper Hessenberg. -/
theorem isRectUpperHessenberg_M (h : IsInexactGolubKahan A r₀ E F U V M L β) :
    M.IsRectUpperHessenberg := h.2.2.2.1

/-- Adjoint coupling matrix `L` is lower triangular (`L.BlockTriangular OrderDual.toDual`). -/
theorem isLowerTriangular_L (h : IsInexactGolubKahan A r₀ E F U V M L β) :
    L.IsLowerTriangular := h.2.2.2.2.1

/-- Forward relation `(A + inexactPerturbRight E V.firstCols) * V.firstCols = U * M`. -/
theorem mul_firstCols_V_eq (h : IsInexactGolubKahan A r₀ E F U V M L β) :
    (A + inexactPerturbRight E V.firstCols) * V.firstCols = U * M := h.2.2.2.2.2.1

/-- Adjoint relation `(A + inexactPerturbLeft F U)ᵀ * U = V * Lᵀ`. -/
theorem transpose_mul_U_eq (h : IsInexactGolubKahan A r₀ E F U V M L β) :
    (A + inexactPerturbLeft F U)ᵀ * U = V * Lᵀ := h.2.2.2.2.2.2

/-- Leading-prefix closure across any `j ≤ k` steps. -/
theorem «prefix» {j : ℕ} (h : IsInexactGolubKahan A r₀ E F U V M L β) (hjk : j ≤ k) :
    IsInexactGolubKahan A r₀
      (fun c : Fin j ↦ E (Fin.castLE hjk c))
      (fun r : Fin (j + 1) ↦ F (Fin.castLE (Nat.succ_le_succ hjk) r))
      (U.submatrix id (Fin.castLE (Nat.succ_le_succ hjk)))
      (V.submatrix id (Fin.castLE (Nat.succ_le_succ hjk)))
      (M.submatrix (Fin.castLE (Nat.succ_le_succ hjk)) (Fin.castLE hjk))
      (L.submatrix (Fin.castLE (Nat.succ_le_succ hjk)) (Fin.castLE (Nat.succ_le_succ hjk)))
      β := by
  have hjk1 : j + 1 ≤ k + 1 := Nat.succ_le_succ hjk
  have hM_hess := isRectUpperHessenberg_iff.mp h.isRectUpperHessenberg_M
  set Ej : Fin j → Matrix (Fin m) (Fin n) ℝ := fun c ↦ E (Fin.castLE hjk c)
  set Fj : Fin (j + 1) → Matrix (Fin m) (Fin n) ℝ := fun r ↦ F (Fin.castLE hjk1 r)
  set Uj := U.submatrix id (Fin.castLE hjk1)
  set Vj := V.submatrix id (Fin.castLE hjk1)
  have hUjU : Ujᵀ * Uj = 1 := ext fun r s ↦ by
    simpa [Uj, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using
      Matrix.ext_iff.mpr h.transpose_U_mul_self (Fin.castLE hjk1 r) (Fin.castLE hjk1 s)
  have hVjV : Vjᵀ * Vj = 1 := ext fun r s ↦ by
    simpa [Vj, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using
      Matrix.ext_iff.mpr h.transpose_V_mul_self (Fin.castLE hjk1 r) (Fin.castLE hjk1 s)
  have hVj_first : Vj.firstColsᵀ * Vj.firstCols = 1 := ext fun r s ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      Matrix.ext_iff.mpr hVjV r.castSucc s.castSucc
  refine ⟨hUjU, hVjV, h.smul_col_zero,
    isRectUpperHessenberg_iff.mpr fun r c hrc ↦
      hM_hess (Fin.castLE hjk1 r) (Fin.castLE hjk c) (by simpa using hrc),
    fun r c hrc ↦
      h.isLowerTriangular_L (show Fin.castLE hjk1 r < Fin.castLE hjk1 c by simpa using hrc),
    ext fun p c ↦ ?_, ext fun p c ↦ ?_⟩
  · have hcol_eq : Vj.firstCols.col c = V.firstCols.col (Fin.castLE hjk c) := by ext; simp [Vj]
    rw [mul_apply_eq_mulVec_col, add_inexactPerturbRight_mulVec_col A Ej hVj_first c, hcol_eq,
      show Ej c = E (Fin.castLE hjk c) from rfl,
      ← add_inexactPerturbRight_mulVec_col A E h.transpose_firstCols_V_mul_self (Fin.castLE hjk c),
      ← mul_apply_eq_mulVec_col, Matrix.ext_iff.mpr h.mul_firstCols_V_eq p (Fin.castLE hjk c),
      Matrix.mul_apply, Matrix.mul_apply]
    exact (sum_castLE_eq_of_zero_above hjk1 _ fun l hl ↦ by
      rw [hM_hess l (Fin.castLE hjk c) (by simp; omega), mul_zero]).symm
  · have hcol_eq : Uj.col c = U.col (Fin.castLE hjk1 c) := by ext; simp [Uj]
    rw [mul_apply_eq_mulVec_col, transpose_add_inexactPerturbLeft_mulVec_col A Fj hUjU c, hcol_eq,
      show Fj c = F (Fin.castLE hjk1 c) from rfl,
      ← transpose_add_inexactPerturbLeft_mulVec_col A F h.transpose_U_mul_self (Fin.castLE hjk1 c),
      ← mul_apply_eq_mulVec_col, Matrix.ext_iff.mpr h.transpose_mul_U_eq p (Fin.castLE hjk1 c),
      Matrix.mul_apply, Matrix.mul_apply]
    refine (sum_castLE_eq_of_zero_above hjk1 _ fun l hl ↦ ?_).symm
    have hcl : Fin.castLE hjk1 c < l := Fin.lt_def.mpr (by simp; omega)
    have hL0 : L (Fin.castLE hjk1 c) l = 0 := h.isLowerTriangular_L hcl
    change V p l * L (Fin.castLE hjk1 c) l = 0; rw [hL0, mul_zero]

/-- In any inexact Golub–Kahan decomposition, `Lᵀ * M` is rectangular upper Hessenberg. -/
theorem isRectUpperHessenberg_transpose_L_mul_M
    (h : IsInexactGolubKahan A r₀ E F U V M L β) : (Lᵀ * M).IsRectUpperHessenberg :=
  isRectUpperHessenberg_iff.mpr fun i j hij ↦ by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_; rw [transpose_apply]
    rcases lt_or_ge r i with hri | hir
    · rw [h.isLowerTriangular_L hri, zero_mul]
    · have hr_ge : (i : ℕ) ≤ (r : ℕ) := hir
      rw [isRectUpperHessenberg_iff.mp h.isRectUpperHessenberg_M r j (by omega), mul_zero]

/-- Induced inexact Lanczos relation
`(Aᵀ * A + inexactNormalPerturb A E F U V) * V.firstCols = V * (Lᵀ * M)`. -/
theorem inexactNormal_mul_firstCols (h : IsInexactGolubKahan A r₀ E F U V M L β) :
    (Aᵀ * A + inexactNormalPerturb A E F U V) * V.firstCols = V * (Lᵀ * M) := by
  rw [transpose_mul_self_add_inexactNormalPerturb, Matrix.mul_assoc, h.mul_firstCols_V_eq,
    ← Matrix.mul_assoc, h.transpose_mul_U_eq, Matrix.mul_assoc]

/-- Rank-1 tail splitting of `V * (Lᵀ * M)` into `V.firstCols * (L.firstColsᵀ * M)` plus the
rank-1 continuation term along `V.col (Fin.last k)`. -/
theorem mul_transpose_L_mul_M_eq (h : IsInexactGolubKahan A r₀ E F U V M L β) :
    V * (Lᵀ * M) = V.firstCols * (L.firstColsᵀ * M) +
      (if hk : 0 < k then
        (L (Fin.last k) (Fin.last k) * M (Fin.last k) ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩) •
          vecMulVec (V.col (Fin.last k)) (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1)
      else 0) := by
  have hlast_L (j : Fin k) :
      (Lᵀ * M) (Fin.last k) j = L (Fin.last k) (Fin.last k) * M (Fin.last k) j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last k) (fun r _ hr ↦ ?_)
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem), transpose_apply]
    have hLr : L r (Fin.last k) = 0 := h.isLowerTriangular_L (Fin.lt_last_iff_ne_last.mpr hr)
    simp [hLr]
  ext p j; rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, hlast_L j,
    ← topSquare_transpose_mul, Matrix.mul_apply]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ ↦ by simp) ?_
  split_ifs with hk
  · set idx : Fin k := ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
    by_cases hj : j = idx
    · subst hj; simp [vecMulVec_apply, col_apply]; ring
    · have hj_lt : (j : ℕ) + 1 < k := by
        have hne : (j : ℕ) ≠ k - 1 := fun e ↦ hj (Fin.ext e); omega
      rw [isRectUpperHessenberg_iff.mp h.isRectUpperHessenberg_M (Fin.last k) j
        (by simpa using hj_lt)]
      simp [vecMulVec_apply, Pi.single_eq_of_ne hj]
  · exact Fin.elim0 (show Fin 0 from Nat.eq_zero_of_not_pos hk ▸ j)

/-- Columnwise expansion of `inexactNormalPerturb A E F U V *ᵥ V.firstCols.col j`. -/
theorem inexactNormalPerturb_mulVec_col (h : IsInexactGolubKahan A r₀ E F U V M L β)
    (j : Fin k) :
    inexactNormalPerturb A E F U V *ᵥ V.firstCols.col j =
      Aᵀ *ᵥ (E j *ᵥ V.firstCols.col j) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ (i : ℕ) ≤ (j : ℕ) + 1),
          M i j • ((F i)ᵀ *ᵥ U.col i) := by
  have hfact : inexactNormalPerturb A E F U V =
      Aᵀ * inexactPerturbRight E V.firstCols +
        (inexactPerturbLeft F U)ᵀ * (A + inexactPerturbRight E V.firstCols) := by
    rw [Matrix.mul_add, inexactNormalPerturb_def]; abel
  have hcolM : (A + inexactPerturbRight E V.firstCols) *ᵥ V.firstCols.col j = U *ᵥ M.col j := by
    ext p; simpa [Matrix.mul_apply, mulVec, dotProduct] using
      Matrix.ext_iff.mpr h.mul_firstCols_V_eq p j
  rw [hfact, add_mulVec, ← mulVec_mulVec,
    inexactPerturbRight_mulVec_col E h.transpose_firstCols_V_mul_self j,
    ← mulVec_mulVec, hcolM, transpose_inexactPerturbLeft,
    inexactPerturbRight_mulVec_mulVec _ h.transpose_U_mul_self (M.col j)]
  refine congrArg (Aᵀ *ᵥ (E j *ᵥ V.firstCols.col j) + ·) ?_
  rw [← Finset.sum_filter_of_ne (p := fun i : Fin (k + 1) ↦ (i : ℕ) ≤ (j : ℕ) + 1)]
  · rfl
  · intro i _ hi; by_contra hnot; push Not at hnot
    exact hi (by
      rw [col_apply, isRectUpperHessenberg_iff.mp h.isRectUpperHessenberg_M i j hnot, zero_smul])

open scoped Matrix.Norms.L2Operator in
/-- Euclidean spectral-norm bound on column `j` of the normal-equation perturbation action. -/
theorem norm_inexactNormalPerturb_mulVec_col_le (h : IsInexactGolubKahan A r₀ E F U V M L β)
    (j : Fin k) :
    ‖(inexactNormalPerturb A E F U V).toEuclideanLin (WithLp.toLp 2 (V.firstCols.col j))‖ ≤
      ‖Aᵀ * E j‖ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ (i : ℕ) ≤ (j : ℕ) + 1),
          |M i j| * ‖(F i)ᵀ‖ := by
  set S := Finset.univ.filter (fun i : Fin (k + 1) ↦ (i : ℕ) ≤ (j : ℕ) + 1)
  have hlin :
      (inexactNormalPerturb A E F U V).toEuclideanLin (WithLp.toLp 2 (V.firstCols.col j)) =
        (Aᵀ * E j).toEuclideanLin (WithLp.toLp 2 (V.firstCols.col j)) +
          ∑ i ∈ S, M i j • ((F i)ᵀ).toEuclideanLin (WithLp.toLp 2 (U.col i)) := by
    apply WithLp.ofLp_injective 2; rw [WithLp.ofLp_add, WithLp.ofLp_sum]
    change inexactNormalPerturb A E F U V *ᵥ V.firstCols.col j =
      (Aᵀ * E j) *ᵥ V.firstCols.col j + ∑ x ∈ S, (M x j • ((F x)ᵀ).toEuclideanLin
        (WithLp.toLp 2 (U.col x))).ofLp
    rw [← mulVec_mulVec]; exact h.inexactNormalPerturb_mulVec_col j
  rw [hlin]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_toEuclideanLin_le_opNorm_mul (Aᵀ * E j) _).trans_eq
      (by rw [norm_toLp_col_eq_one h.transpose_firstCols_V_mul_self j, mul_one])
  · refine (norm_sum_le S _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (norm_toEuclideanLin_le_opNorm_mul (F i)ᵀ _).trans_eq
      (by rw [norm_toLp_col_eq_one h.transpose_U_mul_self i, mul_one])

/-- When `F = 0`, `Matrix.IsInexactGolubKahan` induces `IsInexactArnoldi A E 0 V (Lᵀ * M)`. -/
theorem isInexactArnoldi_zero (h : IsInexactGolubKahan A r₀ E 0 U V M L β) :
    IsInexactArnoldi A E 0 V (Lᵀ * M) := by
  refine ⟨h.transpose_V_mul_self, h.isRectUpperHessenberg_transpose_L_mul_M, ?_⟩
  rw [← inexactNormalPerturb_zero_eq_inexactArnoldiPerturb A E U V]
  exact h.inexactNormal_mul_firstCols

private lemma toEuclideanLin_U_smul_single_zero
    (h : IsInexactGolubKahan A r₀ E F U V M L β) :
    U.toEuclideanLin (β • EuclideanSpace.single 0 1) = WithLp.toLp 2 r₀ := by
  apply WithLp.ofLp_injective 2
  simpa [toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single] using h.smul_col_zero

/-- Left-basis residual isometry for projected inexact LSQR: `‖M s - β e₀‖ = ‖U (M s) - r₀‖`. -/
theorem norm_ilsqr_residual_eq_U (h : IsInexactGolubKahan A r₀ E F U V M L β)
    (s : EuclideanSpace ℝ (Fin k)) :
    ‖M.toEuclideanLin s - β • EuclideanSpace.single 0 1‖ =
      ‖U.toEuclideanLin (M.toEuclideanLin s) - WithLp.toLp 2 r₀‖ := by
  rw [← h.isUnitaryCols_U.norm_toEuclideanLin (M.toEuclideanLin s - β • EuclideanSpace.single 0 1),
    map_sub, h.toEuclideanLin_U_smul_single_zero]

/-- Full-space perturbed residual isometry for projected inexact LSQR:
`‖M s - β e₀‖ = ‖(A + inexactPerturbRight E V.firstCols) (V.firstCols s) - r₀‖`. -/
theorem norm_ilsqr_residual_eq (h : IsInexactGolubKahan A r₀ E F U V M L β)
    (s : EuclideanSpace ℝ (Fin k)) :
    ‖M.toEuclideanLin s - β • EuclideanSpace.single 0 1‖ =
      ‖(A + inexactPerturbRight E V.firstCols).toEuclideanLin (V.firstCols.toEuclideanLin s) -
        WithLp.toLp 2 r₀‖ := by
  have hcomp :
      (A + inexactPerturbRight E V.firstCols).toEuclideanLin (V.firstCols.toEuclideanLin s) =
        U.toEuclideanLin (M.toEuclideanLin s) := by
    have hmul : ((A + inexactPerturbRight E V.firstCols) * V.firstCols).toEuclideanLin s =
        (U * M).toEuclideanLin s := by rw [h.mul_firstCols_V_eq]
    simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hmul
  rw [hcomp, h.norm_ilsqr_residual_eq_U s]

/-- Petrov–Galerkin Gram compression for inexact CGLS:
`V.firstColsᵀ * (Aᵀ * A + inexactNormalPerturb A E F U V) * V.firstCols = L.firstColsᵀ * M`. -/
theorem icgls_gram_compression (h : IsInexactGolubKahan A r₀ E F U V M L β) :
    V.firstColsᵀ * (Aᵀ * A + inexactNormalPerturb A E F U V) * V.firstCols =
      L.firstColsᵀ * M := by
  rw [Matrix.mul_assoc, h.inexactNormal_mul_firstCols, ← Matrix.mul_assoc,
    transpose_firstCols_mul_eq_topSquare h.transpose_V_mul_self, topSquare_transpose_mul]

/-- Right-hand-side compression for inexact CGLS (`0 < k`):
`V.firstColsᵀ *ᵥ ((A + inexactPerturbLeft F U)ᵀ *ᵥ r₀) = (L 0 0 * β) • Pi.single ⟨0, hk⟩ 1`. -/
theorem icgls_rhs_compression (h : IsInexactGolubKahan A r₀ E F U V M L β) (hk : 0 < k) :
    V.firstColsᵀ *ᵥ ((A + inexactPerturbLeft F U)ᵀ *ᵥ r₀) =
      (L 0 0 * β) • Pi.single ⟨0, hk⟩ 1 := by
  have hU0 : U.col 0 = U *ᵥ Pi.single (0 : Fin (k + 1)) 1 := (mulVec_single_one U 0).symm
  have hL0 : Lᵀ *ᵥ Pi.single (0 : Fin (k + 1)) 1 = L 0 0 • Pi.single (0 : Fin (k + 1)) 1 := by
    ext r; rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · have hLr : L 0 r = 0 := h.isLowerTriangular_L (Fin.pos_iff_ne_zero.mpr hr0)
      simp [hLr, hr0]
  have hV0 : V *ᵥ Pi.single (0 : Fin (k + 1)) 1 = V.firstCols *ᵥ Pi.single ⟨0, hk⟩ 1 := by
    have h0 : (0 : Fin (k + 1)) = (⟨0, hk⟩ : Fin k).castSucc := rfl
    rw [h0, mulVec_single_one, mulVec_single_one]; ext; simp
  have hAtU_e0 : (A + inexactPerturbLeft F U)ᵀ *ᵥ (U *ᵥ Pi.single 0 1) =
      L 0 0 • (V.firstCols *ᵥ Pi.single ⟨0, hk⟩ 1) := by
    rw [mulVec_mulVec, h.transpose_mul_U_eq, ← mulVec_mulVec, hL0, mulVec_smul, hV0]
  rw [← h.smul_col_zero, hU0, mulVec_smul, mulVec_smul, hAtU_e0, mulVec_smul, mulVec_mulVec,
    h.transpose_firstCols_V_mul_self, one_mulVec, smul_smul, mul_comm]

/-- Petrov–Galerkin residual orthogonality equivalence for inexact CGLS (`0 < k`). -/
theorem icgls_petrovGalerkin_iff (h : IsInexactGolubKahan A r₀ E F U V M L β) (hk : 0 < k)
    (s : Fin k → ℝ) :
    V.firstColsᵀ *ᵥ ((A + inexactPerturbLeft F U)ᵀ *ᵥ r₀ - (V * (Lᵀ * M)) *ᵥ s) = 0 ↔
      (L.firstColsᵀ * M) *ᵥ s = (L 0 0 * β) • Pi.single ⟨0, hk⟩ 1 := by
  have hmul : V.firstColsᵀ *ᵥ ((V * (Lᵀ * M)) *ᵥ s) = (L.firstColsᵀ * M) *ᵥ s := by
    rw [mulVec_mulVec, ← Matrix.mul_assoc,
      transpose_firstCols_mul_eq_topSquare h.transpose_V_mul_self, topSquare_transpose_mul]
  rw [mulVec_sub, h.icgls_rhs_compression hk, hmul, sub_eq_zero, eq_comm]

/-- Exact Tikhonov objective reduction for hybrid inexact LSQR. -/
theorem hybrid_ilsqr_objective_eq (h : IsInexactGolubKahan A r₀ E F U V M L β)
    (lam : ℝ) (s : EuclideanSpace ℝ (Fin k)) :
    M.tikhonovObjective (β • EuclideanSpace.single 0 1) (lam ^ 2) s =
      (A + inexactPerturbRight E V.firstCols).tikhonovObjective (WithLp.toLp 2 r₀) (lam ^ 2)
        (V.firstCols.toEuclideanLin s) := by
  rw [tikhonovObjective_def, tikhonovObjective_def, h.norm_ilsqr_residual_eq s,
    h.isUnitaryCols_firstCols_V.norm_toEuclideanLin s]

/-- Damped Gram compression for hybrid inexact CGLS. -/
theorem hybrid_icgls_gram_compression (h : IsInexactGolubKahan A r₀ E F U V M L β) (lam : ℝ) :
    V.firstColsᵀ * (Aᵀ * A + inexactNormalPerturb A E F U V + lam ^ 2 • 1) * V.firstCols =
      L.firstColsᵀ * M + lam ^ 2 • 1 := by
  rw [Matrix.mul_add, Matrix.add_mul, h.icgls_gram_compression, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, h.transpose_firstCols_V_mul_self]

/-- Scalar Tikhonov shift invariance of the inexact normal-equation Lanczos relation. -/
theorem inexactNormal_shift_mul_firstCols (h : IsInexactGolubKahan A r₀ E F U V M L β)
    (lam : ℝ) :
    (Aᵀ * A + inexactNormalPerturb A E F U V + lam ^ 2 • 1) * V.firstCols =
      V * (Lᵀ * M + lam ^ 2 • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ).firstCols) := by
  have hI : V * (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ).firstCols = V.firstCols := by
    rw [mul_firstCols, Matrix.mul_one]
  rw [Matrix.add_mul, h.inexactNormal_mul_firstCols, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.mul_smul, hI]

/-- Subspace-diagonal plus scalar shift invariance of the inexact normal-equation Lanczos relation
for any diagonal weight vector `d : Fin k → ℝ`. -/
theorem inexactNormal_diag_shift_mul_firstCols (h : IsInexactGolubKahan A r₀ E F U V M L β)
    (d : Fin k → ℝ) (lam : ℝ) :
    (Aᵀ * A + (inexactNormalPerturb A E F U V + V.firstCols * diagonal d * V.firstColsᵀ) +
        lam ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * V.firstCols =
      V * (Lᵀ * M + (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ).firstCols * diagonal d +
        lam ^ 2 • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ).firstCols) := by
  have hI : V * (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ).firstCols = V.firstCols := by
    rw [mul_firstCols, Matrix.mul_one]
  have hdiag : V.firstCols * diagonal d * V.firstColsᵀ * V.firstCols =
      V * ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ).firstCols * diagonal d) := by
    rw [Matrix.mul_assoc (V.firstCols * diagonal d), h.transpose_firstCols_V_mul_self,
      Matrix.mul_one, ← Matrix.mul_assoc, hI]
  have hsmul : (lam ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * V.firstCols =
      V * (lam ^ 2 • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ).firstCols) := by
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hI]
  rw [Matrix.add_mul, ← add_assoc (Aᵀ * A), Matrix.add_mul, h.inexactNormal_mul_firstCols, hdiag,
    hsmul, Matrix.mul_add, Matrix.mul_add]
end IsInexactGolubKahan
end InexactGolubKahan

/-! ### 4. Simoncini–Szyld prefix componentwise and relaxation bounds -/

section SimonciniSzyldBounds
private lemma abs_le_norm_piLpExtendByZero_sub {k : ℕ} (s : EuclideanSpace ℝ (Fin k))
    (j : Fin k) (s_j : EuclideanSpace ℝ (Fin (j : ℕ))) :
    |s j| ≤ ‖LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb j.isLt.le) s_j - s‖ := by
  set s_ext := LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb j.isLt.le) s_j
  have hs_ext_j : s_ext j = 0 := by
    rw [LinearIsometry.piLpExtendByZero_castLEEmb_apply j.isLt.le s_j j]; simp
  rw [show |s j| = ‖(s_ext - s) j‖ by simp [hs_ext_j, Real.norm_eq_abs]]
  exact PiLp.norm_apply_le (s_ext - s) j

private lemma norm_hessenberg_extend_sub_single_eq {k : ℕ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} (hM : M.IsRectUpperHessenberg)
    (β : ℝ) (j : Fin k) (s_j : EuclideanSpace ℝ (Fin (j : ℕ))) :
    let M_j := M.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)
    let s_ext := LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb j.isLt.le) s_j
    ‖M.toEuclideanLin s_ext - β • EuclideanSpace.single 0 1‖ =
      ‖M_j.toEuclideanLin s_j - β • EuclideanSpace.single 0 1‖ := by
  intro M_j s_ext; have hj1 : (j : ℕ) + 1 ≤ k + 1 := Nat.succ_le_succ j.isLt.le
  have hM_hess := isRectUpperHessenberg_iff.mp hM
  suffices hvec : M.toEuclideanLin s_ext - β • EuclideanSpace.single (0 : Fin (k + 1)) 1 =
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hj1)
        (M_j.toEuclideanLin s_j - β • EuclideanSpace.single (0 : Fin ((j : ℕ) + 1)) 1) by
    rw [hvec, (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hj1)).norm_map]
  ext i; rw [LinearIsometry.piLpExtendByZero_castLEEmb_apply hj1]
  have hmul : (M.toEuclideanLin s_ext).ofLp i =
      ∑ c : Fin (j : ℕ), M i (Fin.castLE j.isLt.le c) * s_j.ofLp c := by
    simpa [toLpLin_apply, mulVec, dotProduct, s_ext] using
      LinearIsometry.sum_mul_piLpExtendByZero (p := 2) (Fin.castLEEmb j.isLt.le) s_j (M i)
  split_ifs with hi
  · have hcast : Fin.castLE hj1 ⟨i.1, hi⟩ = i := Fin.ext rfl
    have hmul_j : (M_j.toEuclideanLin s_j).ofLp ⟨i.1, hi⟩ =
        ∑ c : Fin (j : ℕ), M i (Fin.castLE j.isLt.le c) * s_j.ofLp c := by
      simp [M_j, toLpLin_apply, mulVec, dotProduct, hcast]
    have hsingle : (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)).ofLp i =
        (EuclideanSpace.single (0 : Fin ((j : ℕ) + 1)) (1 : ℝ)).ofLp ⟨i.1, hi⟩ := by
      by_cases hi0 : (i : ℕ) = 0
      · have h1 : (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)).ofLp i = 1 := by
          rw [show i = 0 from Fin.ext hi0]; simp [EuclideanSpace.single]
        have h2 : (EuclideanSpace.single (0 : Fin ((j : ℕ) + 1)) (1 : ℝ)).ofLp ⟨i.1, hi⟩ = 1 := by
          rw [show (⟨i.1, hi⟩ : Fin ((j : ℕ) + 1)) = 0 from Fin.ext hi0]
          simp [EuclideanSpace.single]
        rw [h1, h2]
      · simp [EuclideanSpace.single, show i ≠ 0 from fun e ↦ hi0 (congrArg Fin.val e),
          show (⟨i.1, hi⟩ : Fin ((j : ℕ) + 1)) ≠ 0 from fun e ↦ hi0 (congrArg Fin.val e)]
    change (M.toEuclideanLin s_ext).ofLp i -
        β * (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)).ofLp i =
      (M_j.toEuclideanLin s_j).ofLp ⟨i.1, hi⟩ -
        β * (EuclideanSpace.single (0 : Fin ((j : ℕ) + 1)) (1 : ℝ)).ofLp ⟨i.1, hi⟩
    rw [hmul, hmul_j, hsingle]
  · have hi_ge : (j : ℕ) + 1 ≤ (i : ℕ) := Nat.le_of_not_lt hi
    have hi_ne0 : i ≠ 0 := fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega
    have hsum0 : ∑ c : Fin (j : ℕ), M i (Fin.castLE j.isLt.le c) * s_j.ofLp c = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by
        rw [hM_hess i (Fin.castLE j.isLt.le c) (by simp; omega), zero_mul]
    change (M.toEuclideanLin s_ext).ofLp i -
        β * (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)).ofLp i = 0
    rw [hmul, hsum0, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_eq_of_ne hi_ne0,
      mul_zero, sub_zero]

/-- **Simoncini–Szyld unregularized prefix componentwise bound** (sharp factor `1`):
`M.minSingularValue * |s j| ≤ ‖M_j.toEuclideanLin s_j - β • e₀‖`. -/
theorem minSingularValue_mul_abs_le_prefix_residual {k : ℕ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} (hM : M.IsRectUpperHessenberg)
    {β : ℝ} {s : EuclideanSpace ℝ (Fin k)}
    (hs : M.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) s)
    (j : Fin k) (s_j : EuclideanSpace ℝ (Fin (j : ℕ))) :
    let M_j := M.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)
    M.minSingularValue * |s j| ≤ ‖M_j.toEuclideanLin s_j - β • EuclideanSpace.single 0 1‖ := by
  intro M_j; let s_ext := LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb j.isLt.le) s_j
  have hnorm_eq := M.isLeastSquaresSol_iff_normal_eq.mp hs
  have horth : ⟪M.toEuclideanLin (s_ext - s),
      M.toEuclideanLin s - β • EuclideanSpace.single 0 1⟫_ℝ = 0 := by
    have hstat : Mᴴ.toEuclideanLin (M.toEuclideanLin s - β • EuclideanSpace.single 0 1) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply (toLpLin 2 2 Mᴴ) (toLpLin 2 2 M), ← toLpLin_mul_same,
        ← toEuclideanLin, hnorm_eq, sub_self]
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hstat,
      inner_zero_right]
  have hpyth : ‖M.toEuclideanLin (s_ext - s)‖ ≤
      ‖M.toEuclideanLin s_ext - β • EuclideanSpace.single 0 1‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hsplit : M.toEuclideanLin s_ext - β • EuclideanSpace.single 0 1 =
        M.toEuclideanLin (s_ext - s) + (M.toEuclideanLin s - β • EuclideanSpace.single 0 1) := by
      rw [map_sub]; abel
    have hsq_eq : ‖M.toEuclideanLin s_ext - β • EuclideanSpace.single 0 1‖ ^ 2 =
        ‖M.toEuclideanLin (s_ext - s)‖ ^ 2 +
          ‖M.toEuclideanLin s - β • EuclideanSpace.single 0 1‖ ^ 2 := by
      rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]
    rw [hsq_eq]; exact le_add_of_nonneg_right (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left (abs_le_norm_piLpExtendByZero_sub s j s_j)
    M.minSingularValue_nonneg).trans ((M.minSingularValue_mul_norm_le (s_ext - s)).trans
      (hpyth.trans_eq (norm_hessenberg_extend_sub_single_eq hM β j s_j)))

open scoped Matrix.Norms.L2Operator in
/-- **Simoncini–Szyld unregularized relaxation bound (cleared-denominator form)**. -/
theorem sum_opNorm_mul_abs_le_of_prefix_residual {m n k : ℕ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} (hM : M.IsRectUpperHessenberg)
    (hσ : 0 < M.minSingularValue) {β ε : ℝ} {s : EuclideanSpace ℝ (Fin k)}
    (hs : M.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) s)
    (E : Fin k → Matrix (Fin m) (Fin n) ℝ) (s_pre : (j : Fin k) → EuclideanSpace ℝ (Fin (j : ℕ)))
    (hE : ∀ j : Fin k,
      let M_j := M.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)
      ‖E j‖ * ‖M_j.toEuclideanLin (s_pre j) - β • EuclideanSpace.single 0 1‖ ≤
        (M.minSingularValue / (k : ℝ)) * ε) :
    ∑ j : Fin k, ‖E j‖ * |s j| ≤ ε := by
  have hk_pos : (0 : ℝ) < (k : ℝ) :=
    Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr (M.minSingularValue_pos_iff.mp hσ).1)
  have hterm (j : Fin k) : ‖E j‖ * |s j| ≤ ε / (k : ℝ) := by
    have h1 := (mul_le_mul_of_nonneg_left
      (minSingularValue_mul_abs_le_prefix_residual hM hs j (s_pre j))
      (norm_nonneg (E j))).trans (hE j)
    refine le_of_mul_le_mul_left (a := M.minSingularValue) ?_ hσ
    calc M.minSingularValue * (‖E j‖ * |s j|) = ‖E j‖ * (M.minSingularValue * |s j|) := by ring
      _ ≤ (M.minSingularValue / (k : ℝ)) * ε := h1
      _ = M.minSingularValue * (ε / (k : ℝ)) := by ring
  exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp [mul_div_cancel₀ ε hk_pos.ne'])

open scoped Matrix.Norms.L2Operator in
/-- **Simoncini–Szyld unregularized relaxation bound (quotient form)** when all prefix residuals
are nonzero. -/
theorem sum_opNorm_mul_abs_le_of_div_prefix_residual {m n k : ℕ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} (hM : M.IsRectUpperHessenberg)
    (hσ : 0 < M.minSingularValue) {β ε : ℝ} {s : EuclideanSpace ℝ (Fin k)}
    (hs : M.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) s)
    (E : Fin k → Matrix (Fin m) (Fin n) ℝ) (s_pre : (j : Fin k) → EuclideanSpace ℝ (Fin (j : ℕ)))
    (hr : ∀ j : Fin k,
      let M_j := M.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)
      ‖M_j.toEuclideanLin (s_pre j) - β • EuclideanSpace.single 0 1‖ ≠ 0)
    (hE : ∀ j : Fin k,
      let M_j := M.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)
      ‖E j‖ ≤ (M.minSingularValue / (k : ℝ)) *
        (ε / ‖M_j.toEuclideanLin (s_pre j) - β • EuclideanSpace.single 0 1‖)) :
    ∑ j : Fin k, ‖E j‖ * |s j| ≤ ε := by
  refine sum_opNorm_mul_abs_le_of_prefix_residual hM hσ hs E s_pre fun j ↦ ?_
  set rj := ‖(M.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le))
    (Fin.castLE j.isLt.le)).toEuclideanLin (s_pre j) - β • EuclideanSpace.single 0 1‖
  have hrj_pos : 0 < rj := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hr j))
  exact (mul_le_mul_of_nonneg_right (hE j) hrj_pos.le).trans_eq
    (by rw [mul_assoc, div_mul_cancel₀ ε hrj_pos.ne'])

private lemma inner_gram_add_sq_toEuclideanLin {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    ⟪(Mᵀ * M + (lam ^ 2 : ℝ) • 1).toEuclideanLin x, x⟫_ℝ =
      ‖M.toEuclideanLin x‖ ^ 2 + lam ^ 2 * ‖x‖ ^ 2 := by
  rw [real_inner_comm, map_add, LinearMap.add_apply, inner_add_right, map_smul,
    LinearMap.smul_apply, real_inner_smul_right, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
    real_inner_self_eq_norm_sq, ← toEuclideanLin]
  have hq := M.inner_toEuclideanLin_toEuclideanLin 1 x
  simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, toEuclideanLin, toLpLin_one,
    LinearMap.id_apply, real_inner_self_eq_norm_sq] using congrArg (· + lam ^ 2 * ‖x‖ ^ 2) hq.symm

private lemma isPositive_gram_add_sq_toEuclideanLin {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (lam : ℝ) : (Mᵀ * M + (lam ^ 2 : ℝ) • 1).toEuclideanLin.IsPositive := by
  have hsymm : (Mᵀ * M + (lam ^ 2 : ℝ) • 1).IsHermitian := by
    rw [← conjTranspose_eq_transpose_of_trivial (A := M)]
    exact ((posSemidef_conjTranspose_mul_self M).add
      (PosSemidef.one.smul (sq_nonneg lam))).isHermitian
  refine ⟨isSymmetric_toEuclideanLin_iff.mpr hsymm, fun x ↦ ?_⟩
  rw [RCLike.re_to_real, inner_gram_add_sq_toEuclideanLin M lam x]; positivity

private lemma minSingularValue_gram_add_sq_eq_eigenvalue {k : ℕ} (hk : 0 < k)
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (lam : ℝ) :
    let hT := isPositive_gram_add_sq_toEuclideanLin M lam
    let hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := by simp [finrank_euclideanSpace]
    (Mᵀ * M + (lam ^ 2 : ℝ) • 1).minSingularValue =
      hT.isSymmetric.eigenvalues hm ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ := by
  intro hT hm; set T := (Mᵀ * M + (lam ^ 2 : ℝ) • 1).toEuclideanLin
  let e := hT.isSymmetric.eigenvectorBasis hm; let μ := hT.isSymmetric.eigenvalues hm
  have hμ_nn : ∀ i : Fin k, 0 ≤ μ i := hT.nonneg_eigenvalues hm
  have hμ_anti : Antitone (fun i : Fin k ↦ μ i ^ 2) := fun i j hij ↦
    pow_le_pow_left₀ (hμ_nn j) (hT.isSymmetric.eigenvalues_antitone hm hij) 2
  have he (i : Fin k) : (LinearMap.adjoint T ∘ₗ T) (e i) = (μ i ^ 2 : ℝ) • e i := by
    have hTe : T (e i) = μ i • e i := hT.isSymmetric.apply_eigenvectorBasis hm i
    rw [hT.adjoint_eq, LinearMap.comp_apply, hTe, map_smul, hTe, smul_smul, sq]
  have hsq := T.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti he
    ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
  rw [minSingularValue_def, Fintype.card_fin]
  exact (sq_eq_sq₀ (T.singularValues_nonneg _) (hμ_nn _)).mp hsq

/-- Damped Gram lower singular-value bound `lam ^ 2 ≤ (Mᵀ * M + lam ^ 2 • 1).minSingularValue`
when `0 < k`. -/
theorem sq_le_minSingularValue_gram_add_sq {k : ℕ} (hk : 0 < k)
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (lam : ℝ) :
    lam ^ 2 ≤ (Mᵀ * M + (lam ^ 2 : ℝ) • 1).minSingularValue := by
  let hT := isPositive_gram_add_sq_toEuclideanLin M lam
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := by simp [finrank_euclideanSpace]
  let idx : Fin k := ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
  let v := hT.isSymmetric.eigenvectorBasis hm idx
  have hv_norm : ‖v‖ = 1 := (hT.isSymmetric.eigenvectorBasis hm).norm_eq_one idx
  have heig : hT.isSymmetric.eigenvalues hm idx = ‖M.toEuclideanLin v‖ ^ 2 + lam ^ 2 := by
    have h1 := inner_gram_add_sq_toEuclideanLin M lam v
    rw [hT.isSymmetric.apply_eigenvectorBasis hm idx] at h1
    simpa [v, real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm] using h1
  rw [minSingularValue_gram_add_sq_eq_eigenvalue hk M lam, heig]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Strict positivity of `(Mᵀ * M + lam ^ 2 • 1).minSingularValue` when `0 < k` and `lam ≠ 0`. -/
theorem minSingularValue_gram_add_sq_pos {k : ℕ} (hk : 0 < k)
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    0 < (Mᵀ * M + (lam ^ 2 : ℝ) • 1).minSingularValue :=
  (sq_pos_of_ne_zero hlam).trans_le (sq_le_minSingularValue_gram_add_sq hk M lam)

private lemma minSingularValue_gram_add_sq_mul_norm_sq_le {k : ℕ}
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    (Mᵀ * M + (lam ^ 2 : ℝ) • 1).minSingularValue * ‖x‖ ^ 2 ≤
      ‖M.toEuclideanLin x‖ ^ 2 + lam ^ 2 * ‖x‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [minSingularValue_of_isEmpty, zero_mul]; positivity
  · let hT := isPositive_gram_add_sq_toEuclideanLin M lam
    have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := by simp [finrank_euclideanSpace]
    let e := hT.isSymmetric.eigenvectorBasis hm; let idx : Fin k := ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
    have hle := LinearMap.le_re_inner_of_eigenbasis _ e
      (hT.isSymmetric.apply_eigenvectorBasis hm) (s := Set.univ)
      (c := hT.isSymmetric.eigenvalues hm idx)
      (fun i _ ↦ hT.isSymmetric.eigenvalues_antitone hm
        (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt i.isLt))) (x := x) (by simp)
    rw [RCLike.re_to_real, inner_gram_add_sq_toEuclideanLin M lam x] at hle
    rwa [minSingularValue_gram_add_sq_eq_eigenvalue hk M lam]

/-- Strict positivity of `augResNorm M β lam s` whenever `β ≠ 0` and `lam ≠ 0`. -/
theorem augResNorm_pos_of_beta_ne_zero {m k : ℕ} (M : Matrix (Fin (m + 1)) (Fin k) ℝ)
    {β lam : ℝ} (hβ : β ≠ 0) (hlam : lam ≠ 0) (s : EuclideanSpace ℝ (Fin k)) :
    0 < augResNorm M β lam s := by
  rw [augResNorm_def, Real.sqrt_pos, tikhonovObjective_def]; by_contra hnot; push Not at hnot
  have h1 : 0 ≤ ‖M.toEuclideanLin s - β • EuclideanSpace.single 0 1‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ lam ^ 2 * ‖s‖ ^ 2 := by positivity
  have hs0 : s = 0 := by
    rcases mul_eq_zero.mp (le_antisymm (by linarith) h2) with hlam0 | hnorm0
    · exact absurd (sq_eq_zero_iff.mp hlam0) hlam
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hb0 : ‖β • (EuclideanSpace.single (0 : Fin (m + 1)) 1 :
      EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 = 0 := by simpa [hs0] using le_antisymm (by linarith) h1
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs] at hb0
  exact hβ (sq_eq_zero_iff.mp hb0)

/-- **Simoncini–Szyld Tikhonov-regularized prefix componentwise bound**. -/
theorem sqrt_minSingularValue_gram_mul_abs_le_augResNorm {k : ℕ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} (hM : M.IsRectUpperHessenberg)
    (β : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (j : Fin k) (s_j : EuclideanSpace ℝ (Fin (j : ℕ))) :
    let M_j := M.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)
    Real.sqrt (Mᵀ * M + (lam ^ 2 : ℝ) • 1).minSingularValue *
        |(hybridIlsqrCoeff M β lam) j| ≤ augResNorm M_j β lam s_j := by
  intro M_j; set s := hybridIlsqrCoeff M β lam; set G := Mᵀ * M + (lam ^ 2 : ℝ) • 1
  let s_ext := LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb j.isLt.le) s_j
  have habs_sq : |s j| ^ 2 ≤ ‖s_ext - s‖ ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_le_norm_piLpExtendByZero_sub s j s_j) 2
  have hobj_ext : M.tikhonovObjective (β • EuclideanSpace.single 0 1) (lam ^ 2) s_ext =
      augResNorm M_j β lam s_j ^ 2 := by
    rw [sq_augResNorm_eq_tikhonovObjective, tikhonovObjective_def, tikhonovObjective_def,
      norm_hessenberg_extend_sub_single_eq hM β j s_j,
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb j.isLt.le)).norm_map]
  have hobj_s_nn : 0 ≤ M.tikhonovObjective (β • EuclideanSpace.single 0 1) (lam ^ 2) s := by
    rw [tikhonovObjective_def]; positivity
  have hexcess := M.tikhonovObjective_sub_tikhonovMatrix (β • EuclideanSpace.single 0 1)
    (sq_pos_of_ne_zero hlam) s_ext
  dsimp only at hexcess
  refine (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
    (augResNorm_nonneg M_j β lam s_j)).mp ?_
  rw [mul_pow, Real.sq_sqrt G.minSingularValue_nonneg]
  calc G.minSingularValue * |s j| ^ 2
      ≤ G.minSingularValue * ‖s_ext - s‖ ^ 2 :=
          mul_le_mul_of_nonneg_left habs_sq G.minSingularValue_nonneg
    _ ≤ ‖M.toEuclideanLin (s_ext - s)‖ ^ 2 + lam ^ 2 * ‖s_ext - s‖ ^ 2 :=
          minSingularValue_gram_add_sq_mul_norm_sq_le M lam (s_ext - s)
    _ = M.tikhonovObjective (β • EuclideanSpace.single 0 1) (lam ^ 2) s_ext -
          M.tikhonovObjective (β • EuclideanSpace.single 0 1) (lam ^ 2) s := hexcess.symm
    _ ≤ M.tikhonovObjective (β • EuclideanSpace.single 0 1) (lam ^ 2) s_ext := by linarith
    _ = augResNorm M_j β lam s_j ^ 2 := hobj_ext

open scoped Matrix.Norms.L2Operator in
/-- **Simoncini–Szyld Tikhonov linear (`≤ ε`) and quadratic (`≤ ε ^ 2 / k`) relaxation bounds**. -/
theorem sum_opNorm_mul_abs_le_and_sq_le_of_augResNorm {m n k : ℕ} (hk : 0 < k)
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} (hM : M.IsRectUpperHessenberg)
    (β : ℝ) {lam ε : ℝ} (hlam : lam ≠ 0)
    (E : Fin k → Matrix (Fin m) (Fin n) ℝ) (s_pre : (j : Fin k) → EuclideanSpace ℝ (Fin (j : ℕ)))
    (haug : ∀ j : Fin k,
      let M_j := M.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)
      0 < augResNorm M_j β lam (s_pre j))
    (hE : ∀ j : Fin k,
      let M_j := M.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)
      ‖E j‖ ≤ (Real.sqrt (Mᵀ * M + (lam ^ 2 : ℝ) • 1).minSingularValue / (k : ℝ)) *
        (ε / augResNorm M_j β lam (s_pre j))) :
    let s := hybridIlsqrCoeff M β lam
    (∑ j : Fin k, ‖E j‖ * |s j| ≤ ε) ∧
      (∑ j : Fin k, ‖E j‖ ^ 2 * |s j| ^ 2 ≤ ε ^ 2 / (k : ℝ)) := by
  intro s; set σ := Real.sqrt (Mᵀ * M + (lam ^ 2 : ℝ) • 1).minSingularValue
  have hσ : 0 < σ := Real.sqrt_pos.mpr (minSingularValue_gram_add_sq_pos hk M hlam)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hterm (j : Fin k) : ‖E j‖ * |s j| ≤ ε / (k : ℝ) := by
    set ρj := augResNorm
      (M.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le))
      β lam (s_pre j)
    have hρj : 0 < ρj := haug j
    have h1 : ‖E j‖ * (σ * |s j|) ≤ ‖E j‖ * ρj :=
      mul_le_mul_of_nonneg_left
        (sqrt_minSingularValue_gram_mul_abs_le_augResNorm hM β hlam j (s_pre j))
        (norm_nonneg (E j))
    have h2 : ‖E j‖ * ρj ≤ (σ / (k : ℝ)) * ε :=
      (mul_le_mul_of_nonneg_right (hE j) hρj.le).trans_eq
        (by rw [mul_assoc, div_mul_cancel₀ ε hρj.ne'])
    refine le_of_mul_le_mul_left (a := σ) ?_ hσ
    calc σ * (‖E j‖ * |s j|) = ‖E j‖ * (σ * |s j|) := by ring
      _ ≤ (σ / (k : ℝ)) * ε := h1.trans h2
      _ = σ * (ε / (k : ℝ)) := by ring
  refine ⟨(Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
      (by simp [mul_div_cancel₀ ε hk_pos.ne']), ?_⟩
  have hsq (j : Fin k) : ‖E j‖ ^ 2 * |s j| ^ 2 ≤ ε ^ 2 / (k : ℝ) ^ 2 := by
    calc ‖E j‖ ^ 2 * |s j| ^ 2 = (‖E j‖ * |s j|) ^ 2 := (mul_pow _ _ 2).symm
      _ ≤ (ε / (k : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (hterm j) 2
      _ = ε ^ 2 / (k : ℝ) ^ 2 := div_pow _ _ 2
  refine (Finset.sum_le_sum fun j _ ↦ hsq j).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'; field_simp

end SimonciniSzyldBounds

/-! ### 5. Concrete two-dimensional positive and negative witnesses -/

section Witnesses
private def witnessE : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1

private def witnessM : Matrix (Fin 2) (Fin 1) ℝ := of fun i _ ↦ if i = 0 then 2 else 0

private lemma witnessE_ne_zero : witnessE ≠ 0 := fun h0 ↦ by
  have h1 := Matrix.ext_iff.mpr (congrFun h0 0) 0 0; norm_num [witnessE] at h1

private lemma isRectUpperHessenberg_witnessM : witnessM.IsRectUpperHessenberg :=
  isRectUpperHessenberg_iff.mpr fun i j hij ↦ by fin_cases i <;> fin_cases j <;> omega

private lemma mul_firstCols_witnessM :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
        inexactPerturbRight witnessE (1 : Matrix (Fin 2) (Fin 2) ℝ).firstCols) *
      (1 : Matrix (Fin 2) (Fin 2) ℝ).firstCols = (1 : Matrix (Fin 2) (Fin 2) ℝ) * witnessM := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessE, witnessM, Matrix.mul_apply, Matrix.one_apply, mulVec, dotProduct]; norm_num

/-- Concrete `Fin 2 × Fin 2` (`k = 1`) positive (`E ≠ 0`, `F ≠ 0`) and negative witnesses for
`Matrix.IsInexactGolubKahan`. -/
theorem exists_isInexactGolubKahan_and_not_fin_two :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (r₀ : Fin 2 → ℝ)
        (E : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (F : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
        (U V : Matrix (Fin 2) (Fin 2) ℝ) (M : Matrix (Fin 2) (Fin 1) ℝ)
        (L : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ),
      IsInexactGolubKahan A r₀ E F U V M L β ∧ E ≠ 0 ∧ F ≠ 0) ∧
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (r₀ : Fin 2 → ℝ)
        (E : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (F : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
        (U V : Matrix (Fin 2) (Fin 2) ℝ) (M : Matrix (Fin 2) (Fin 1) ℝ)
        (L : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ),
      ¬ IsInexactGolubKahan A r₀ E F U V M L β) := by
  let F : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let L : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  have hL : L.IsLowerTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [L] at hij ⊢
  have hF_ne : F ≠ 0 := fun h0 ↦ by
    have h1 := Matrix.ext_iff.mpr (congrFun h0 0) 0 0; norm_num [F] at h1
  refine ⟨⟨1, ![1, 0], witnessE, F, 1, 1, witnessM, L, 1,
    ⟨by simp, by simp, by ext i; fin_cases i <;> simp, isRectUpperHessenberg_witnessM, hL,
      mul_firstCols_witnessM, ?_⟩, witnessE_ne_zero, hF_ne⟩,
    ⟨1, ![1, 0], witnessE, F, 0, 1, witnessM, L, 1, fun h ↦ ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [F, L, Matrix.mul_apply, Matrix.one_apply, mulVec, dotProduct] <;> norm_num
  · have h0 := Matrix.ext_iff.mpr h.transpose_U_mul_self 0 0; norm_num at h0

/-- Concrete `Fin 2 × Fin 2` (`k = 1`) positive and negative witnesses for
`Matrix.IsInexactArnoldi`. -/
theorem exists_isInexactArnoldi_and_not_fin_two :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (E : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
        (F : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ)
        (H : Matrix (Fin 2) (Fin 1) ℝ), IsInexactArnoldi A E F V H ∧ E ≠ 0) ∧
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (E : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
        (F : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ)
        (H : Matrix (Fin 2) (Fin 1) ℝ), ¬ IsInexactArnoldi A E F V H) := by
  have hGK : IsInexactGolubKahan (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] witnessE 0 1 1
      witnessM 1 1 :=
    ⟨by simp, by simp, by ext i; fin_cases i <;> simp, isRectUpperHessenberg_witnessM,
      blockTriangular_one, mul_firstCols_witnessM, by simp⟩
  refine ⟨⟨1, witnessE, 0, 1, 1ᵀ * witnessM, hGK.isInexactArnoldi_zero, witnessE_ne_zero⟩,
    ⟨1, witnessE, 0, 0, witnessM, fun h ↦ ?_⟩⟩
  have h0 := Matrix.ext_iff.mpr h.1 0 0; norm_num at h0
end Witnesses
end Matrix
