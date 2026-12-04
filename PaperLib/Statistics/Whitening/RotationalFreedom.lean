module

public import PaperLib.Statistics.Whitening.Basic

/-!
# Rotational Freedom in Whitening and Positive-Definite Uniqueness

Polar and correlation-standardized orthogonal parameterizations of all whitening matrices for a
positive-definite covariance matrix $\Sigma$, invariance of the singular-value factor, the
orthogonal linking matrix $A = P^{-1/2} V^{-1/2} \Sigma^{1/2} = P^{1/2} V^{1/2} \Sigma^{-1/2}$, and
symmetry and positive-definiteness uniqueness characterizations of $W$, $\Phi$, and $\Psi$.

## Main declarations

- `Matrix.whitenRotCov`: the polar orthogonal factor $Q_1 = W \Sigma^{1/2}$, inducing an exact
  bijection between whitening matrices $W$ of $\Sigma$ and orthogonal matrices $Q_1 \in O(\iota)$
  via $W = Q_1 \Sigma^{-1/2}$ and $\Phi = Q_1 \Sigma^{1/2}$.
- `Matrix.whitenRotCorr`: the correlation-standardized orthogonal factor
  $Q_2 = W V^{1/2} P^{1/2}$, inducing an exact bijection between whitening matrices $W$ of
  $\Sigma$ and $Q_2 \in O(\iota)$ via $W = Q_2 P^{-1/2} V^{-1/2}$ and $\Psi = Q_2 P^{1/2}$.
- `Matrix.whitenLinkOrth`: the orthogonal linking matrix
  $A = P^{-1/2} V^{-1/2} \Sigma^{1/2} = P^{1/2} V^{1/2} \Sigma^{-1/2}$ satisfying $Q_1 = Q_2 A$ and
  $Q_2 = Q_1 A^T$.
- `Matrix.PosDef.isWhiteningMatrix_and_posDef_iff`,
  `Matrix.PosDef.isWhiteningMatrix_and_posDef_whitenCrossCov_iff`, and
  `Matrix.PosDef.isWhiteningMatrix_and_posDef_whitenCrossCorr_iff`: positive-definite and
  positive-semidefinite uniqueness characterizations.
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace Matrix

/-! ### Polar decomposition of whitening matrices (`Q₁`) -/

/-- The covariance-frame orthogonal factor `Q₁ = W * S^{1/2}` of a whitening matrix `W`. -/
noncomputable def whitenRotCov {ι : Type*} [Fintype ι] (S W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  W * covSqrt S

theorem whitenRotCov_def {ι : Type*} [Fintype ι] (S W : Matrix ι ι ℝ) :
    whitenRotCov S W = W * covSqrt S :=
  rfl

@[simp, grind =]
theorem whitenRotCov_apply {ι : Type*} [Fintype ι] (S W : Matrix ι ι ℝ) (i j : ι) :
    whitenRotCov S W i j = ∑ k, W i k * covSqrt S k j :=
  Matrix.mul_apply

/-- Cross-covariance polar formula `Φ = Q₁ * S^{1/2}`. -/
theorem PosDef.whitenCrossCov_eq_whitenRotCov_mul_sqrt {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (W : Matrix ι ι ℝ) :
    whitenCrossCov S W = whitenRotCov S W * covSqrt S := by
  rw [whitenCrossCov_def, whitenRotCov_def, Matrix.mul_assoc, hS.posSemidef.covSqrt_mul_self]

theorem PosDef.isSymm_whitenCrossCov_iff {ι : Type*} [Fintype ι]
    {S W : Matrix ι ι ℝ} (hS : S.PosDef) :
    (whitenCrossCov S W).IsSymm ↔
      whitenRotCov S W * covSqrt S = covSqrt S * (whitenRotCov S W)ᵀ := by
  rw [hS.whitenCrossCov_eq_whitenRotCov_mul_sqrt W, IsSymm, transpose_mul,
    (isSymm_covSqrt S).eq, eq_comm]

section WithDecidableEq

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Polar factorization `W = whitenRotCov S W * posDefInvSqrt S` for positive-definite `S`. -/
theorem PosDef.eq_whitenRotCov_mul_posDefInvSqrt {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (W : Matrix ι ι ℝ) :
    W = whitenRotCov S W * posDefInvSqrt S := by
  rw [whitenRotCov, Matrix.mul_assoc, hS.covSqrt_mul_posDefInvSqrt, mul_one]

@[simp, grind =]
theorem PosDef.whitenRotCov_mul_posDefInvSqrt_cancel {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (Q₁ : Matrix ι ι ℝ) :
    whitenRotCov S (Q₁ * posDefInvSqrt S) = Q₁ := by
  rw [whitenRotCov, Matrix.mul_assoc, hS.posDefInvSqrt_mul_covSqrt, mul_one]

/-- For any whitening matrix `W` of positive-definite `S`, `whitenRotCov S W` is orthogonal. -/
theorem PosDef.whitenRotCov_mem_orthogonalGroup {S W : Matrix ι ι ℝ} (hS : S.PosDef)
    (hW : IsWhiteningMatrix S W) :
    whitenRotCov S W ∈ orthogonalGroup ι ℝ := by
  rw [mem_orthogonalGroup_iff]
  have hsym : (covSqrt S)ᵀ = covSqrt S := isSymm_covSqrt S
  calc (W * covSqrt S) * (W * covSqrt S)ᵀ
    _ = W * (covSqrt S * covSqrt S) * Wᵀ := by simp [transpose_mul, hsym, Matrix.mul_assoc]
    _ = W * S * Wᵀ := by rw [hS.posSemidef.covSqrt_mul_self]
    _ = 1 := hW

/-- For any orthogonal `Q₁`, `Q₁ * posDefInvSqrt S` is a whitening matrix of `S`. -/
theorem PosDef.isWhiteningMatrix_of_mem_orthogonalGroup_cov {S Q₁ : Matrix ι ι ℝ} (hS : S.PosDef)
    (hQ₁ : Q₁ ∈ orthogonalGroup ι ℝ) :
    IsWhiteningMatrix S (Q₁ * posDefInvSqrt S) := by
  rw [isWhiteningMatrix_iff]
  have hsym : (posDefInvSqrt S)ᵀ = posDefInvSqrt S := hS.isSymm_posDefInvSqrt
  have hinv : posDefInvSqrt S * S * posDefInvSqrt S = 1 := by
    calc posDefInvSqrt S * S * posDefInvSqrt S
      _ = posDefInvSqrt S * (covSqrt S * covSqrt S) * posDefInvSqrt S := by
        conv_lhs => enter [1, 2]; rw [← hS.posSemidef.covSqrt_mul_self]
      _ = (posDefInvSqrt S * covSqrt S) * (covSqrt S * posDefInvSqrt S) := by
        simp [Matrix.mul_assoc]
      _ = 1 := by simp [hS.posDefInvSqrt_mul_covSqrt, hS.covSqrt_mul_posDefInvSqrt]
  have hQ1t : Q₁ * Q₁ᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hQ₁
  calc (Q₁ * posDefInvSqrt S) * S * (Q₁ * posDefInvSqrt S)ᵀ
    _ = Q₁ * (posDefInvSqrt S * S * posDefInvSqrt S) * Q₁ᵀ := by
      simp [transpose_mul, hsym, Matrix.mul_assoc]
    _ = Q₁ * Q₁ᵀ := by rw [hinv, mul_one]
    _ = 1 := hQ1t

/-- Polar parameterization of whitening matrices: `W` whitens positive-definite `S` if and only if
there exists a unique orthogonal matrix `Q₁ ∈ orthogonalGroup ι ℝ` with `W = Q₁ * S^{-1/2}`. -/
theorem PosDef.isWhiteningMatrix_iff_existsUnique_orthogonal_cov {S W : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    IsWhiteningMatrix S W ↔
      ∃! Q₁ : Matrix ι ι ℝ, Q₁ ∈ orthogonalGroup ι ℝ ∧ W = Q₁ * posDefInvSqrt S := by
  constructor
  · intro hW
    refine ⟨whitenRotCov S W,
      ⟨hS.whitenRotCov_mem_orthogonalGroup hW, hS.eq_whitenRotCov_mul_posDefInvSqrt W⟩, ?_⟩
    rintro Q₁ ⟨_, rfl⟩
    exact (hS.whitenRotCov_mul_posDefInvSqrt_cancel Q₁).symm
  · rintro ⟨Q₁, ⟨hQ₁, rfl⟩, _⟩
    exact hS.isWhiteningMatrix_of_mem_orthogonalGroup_cov hQ₁

/-- All whitening matrices of `S` share the exact same right Gram factor `(Wᵀ * W)^{1/2} = S^{-1/2}`
and, given any orthogonal eigendecomposition `S = U * diagonal lam * Uᵀ` with `0 < lam`, admit the
singular-value factorization `W = (Q₁ * U) * diagonal ((√lam)⁻¹) * Uᵀ` with `Q₁ * U` orthogonal. -/
theorem PosDef.svd_whiteningMatrix_of_eigenDecomp {S W U : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hS : S.PosDef) (hW : IsWhiteningMatrix S W) (hU : U ∈ orthogonalGroup ι ℝ)
    (hlam : ∀ i, 0 < lam i) (hdecomp : S = U * Matrix.diagonal lam * Uᵀ) :
    covSqrt (Wᵀ * W) = posDefInvSqrt S ∧
      whitenRotCov S W * U ∈ orthogonalGroup ι ℝ ∧
      W = (whitenRotCov S W * U) * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ := by
  have hWtW : Wᵀ * W = S⁻¹ := (hS.isWhiteningMatrix_iff_transpose_mul_self_eq_inv).mp hW
  have h1 : covSqrt (Wᵀ * W) = posDefInvSqrt S := by
    rw [hWtW, hS.posSemidef.posDefInvSqrt_eq_covSqrt_inv]
  have hQU : whitenRotCov S W * U ∈ orthogonalGroup ι ℝ :=
    Submonoid.mul_mem _ (hS.whitenRotCov_mem_orthogonalGroup hW) hU
  let B : Matrix ι ι ℝ := U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ
  have hBpsd : B.PosSemidef := by
    have hd : (Matrix.diagonal fun i ↦ (Real.sqrt (lam i))⁻¹).PosSemidef :=
      PosSemidef.diagonal fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
    simpa [B, conjTranspose_eq_transpose_of_trivial] using hd.mul_mul_conjTranspose_same U
  have hUtU : Uᵀ * U = 1 := by rwa [mem_orthogonalGroup_iff'] at hU
  have hUU : U * Uᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hU
  have hBsq : B * B = S⁻¹ := by
    have hd2 : Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) = Matrix.diagonal (fun i ↦ (lam i)⁻¹) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hpos : 0 < lam i := hlam i
        simp only [diagonal_mul_diagonal, diagonal_apply_eq]
        rw [← mul_inv, Real.mul_self_sqrt hpos.le]
      · simp [hij]
    have hBB : B * B = U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ := by
      calc (U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ) *
            (U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ)
        _ = U * (Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹)) * Uᵀ := by simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ := by rw [hUtU, mul_one, hd2]
    have hmulS : S * (B * B) = 1 := by
      rw [hBB, hdecomp]
      have hdd : Matrix.diagonal lam * Matrix.diagonal (fun i ↦ (lam i)⁻¹) = 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [(hlam i).ne']
        · simp [hij]
      calc (U * Matrix.diagonal lam * Uᵀ) * (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ)
        _ = U * (Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal (fun i ↦ (lam i)⁻¹)) * Uᵀ := by
          simp [Matrix.mul_assoc]
        _ = 1 := by rw [hUtU, mul_one, hdd, mul_one, hUU]
    exact (inv_eq_right_inv hmulS).symm
  have hBeq : B = posDefInvSqrt S := (hS.eq_posDefInvSqrt_iff hBpsd).mpr hBsq
  refine ⟨h1, hQU, ?_⟩
  calc W
    _ = whitenRotCov S W * posDefInvSqrt S := hS.eq_whitenRotCov_mul_posDefInvSqrt W
    _ = whitenRotCov S W * B := by rw [← hBeq]
    _ = (whitenRotCov S W * U) * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ := by
      simp [B, Matrix.mul_assoc]

/-! ### Correlation-standardized parameterization (`Q₂`) and linking rotation `A` -/

/-- The correlation-frame orthogonal factor `Q₂ = W * V^{1/2} * P^{1/2}` of a whitening matrix. -/
noncomputable def whitenRotCorr (S W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  W * varDiagSqrt S * covSqrt (covToCorr S)

theorem whitenRotCorr_def (S W : Matrix ι ι ℝ) :
    whitenRotCorr S W = W * varDiagSqrt S * covSqrt (covToCorr S) :=
  rfl

/-- Correlation-standardized factorization `W = whitenRotCorr S W * P^{-1/2} * V^{-1/2}`. -/
theorem PosDef.eq_whitenRotCorr_mul_corr_invSqrt {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (W : Matrix ι ι ℝ) :
    W = whitenRotCorr S W * posDefInvSqrt (covToCorr S) * varDiagInvSqrt S := by
  have hP : (covToCorr S).PosDef := hS.posDef_covToCorr
  calc W
    _ = W * (varDiagSqrt S * (covSqrt (covToCorr S) * posDefInvSqrt (covToCorr S)) *
          varDiagInvSqrt S) := by
      rw [hP.covSqrt_mul_posDefInvSqrt, mul_one, hS.varDiagSqrt_mul_varDiagInvSqrt, mul_one]
    _ = whitenRotCorr S W * posDefInvSqrt (covToCorr S) * varDiagInvSqrt S := by
      simp [whitenRotCorr, Matrix.mul_assoc]

@[simp, grind =]
theorem PosDef.whitenRotCorr_cancel {S : Matrix ι ι ℝ} (hS : S.PosDef) (Q₂ : Matrix ι ι ℝ) :
    whitenRotCorr S (Q₂ * posDefInvSqrt (covToCorr S) * varDiagInvSqrt S) = Q₂ := by
  have hP : (covToCorr S).PosDef := hS.posDef_covToCorr
  calc (Q₂ * posDefInvSqrt (covToCorr S) * varDiagInvSqrt S) * varDiagSqrt S *
        covSqrt (covToCorr S)
    _ = Q₂ * posDefInvSqrt (covToCorr S) * (varDiagInvSqrt S * varDiagSqrt S) *
        covSqrt (covToCorr S) := by simp [Matrix.mul_assoc]
    _ = Q₂ := by
      rw [hS.varDiagInvSqrt_mul_varDiagSqrt, mul_one, Matrix.mul_assoc,
        hP.posDefInvSqrt_mul_covSqrt, mul_one]

/-- For any whitening matrix `W` of positive-definite `S`, `whitenRotCorr S W` is orthogonal. -/
theorem PosDef.whitenRotCorr_mem_orthogonalGroup {S W : Matrix ι ι ℝ} (hS : S.PosDef)
    (hW : IsWhiteningMatrix S W) :
    whitenRotCorr S W ∈ orthogonalGroup ι ℝ := by
  rw [mem_orthogonalGroup_iff]
  have hP : (covToCorr S).PosDef := hS.posDef_covToCorr
  have hPsym : (covSqrt (covToCorr S))ᵀ = covSqrt (covToCorr S) := isSymm_covSqrt _
  have hVsym : (varDiagSqrt S)ᵀ = varDiagSqrt S := isSymm_varDiagSqrt S
  calc (W * varDiagSqrt S * covSqrt (covToCorr S)) *
        (W * varDiagSqrt S * covSqrt (covToCorr S))ᵀ
    _ = W * (varDiagSqrt S * (covSqrt (covToCorr S) * covSqrt (covToCorr S)) * varDiagSqrt S) *
        Wᵀ := by simp [transpose_mul, hPsym, hVsym, Matrix.mul_assoc]
    _ = W * S * Wᵀ := by
      rw [hP.posSemidef.covSqrt_mul_self, hS.varDiagSqrt_mul_covToCorr_mul_varDiagSqrt]
    _ = 1 := hW

/-- For any orthogonal `Q₂`, `Q₂ * P^{-1/2} * V^{-1/2}` is a whitening matrix of `S`. -/
theorem PosDef.isWhiteningMatrix_of_mem_orthogonalGroup_corr {S Q₂ : Matrix ι ι ℝ} (hS : S.PosDef)
    (hQ₂ : Q₂ ∈ orthogonalGroup ι ℝ) :
    IsWhiteningMatrix S (Q₂ * posDefInvSqrt (covToCorr S) * varDiagInvSqrt S) := by
  rw [isWhiteningMatrix_iff]
  have hP : (covToCorr S).PosDef := hS.posDef_covToCorr
  have hPsym : (posDefInvSqrt (covToCorr S))ᵀ = posDefInvSqrt (covToCorr S) :=
    hP.isSymm_posDefInvSqrt
  have hVsym : (varDiagInvSqrt S)ᵀ = varDiagInvSqrt S := isSymm_varDiagInvSqrt S
  have hmid : posDefInvSqrt (covToCorr S) * covToCorr S * posDefInvSqrt (covToCorr S) = 1 := by
    calc posDefInvSqrt (covToCorr S) * covToCorr S * posDefInvSqrt (covToCorr S)
      _ = posDefInvSqrt (covToCorr S) *
          (covSqrt (covToCorr S) * covSqrt (covToCorr S)) *
          posDefInvSqrt (covToCorr S) := by
        conv_lhs => enter [1, 2]; rw [← hP.posSemidef.covSqrt_mul_self]
      _ = (posDefInvSqrt (covToCorr S) * covSqrt (covToCorr S)) *
          (covSqrt (covToCorr S) * posDefInvSqrt (covToCorr S)) := by
        simp [Matrix.mul_assoc]
      _ = 1 := by simp [hP.posDefInvSqrt_mul_covSqrt, hP.covSqrt_mul_posDefInvSqrt]
  have hQ2t : Q₂ * Q₂ᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hQ₂
  calc (Q₂ * posDefInvSqrt (covToCorr S) * varDiagInvSqrt S) * S *
        (Q₂ * posDefInvSqrt (covToCorr S) * varDiagInvSqrt S)ᵀ
    _ = Q₂ * (posDefInvSqrt (covToCorr S) * (varDiagInvSqrt S * S * varDiagInvSqrt S) *
        posDefInvSqrt (covToCorr S)) * Q₂ᵀ := by
      simp [transpose_mul, hPsym, hVsym, Matrix.mul_assoc]
    _ = Q₂ * Q₂ᵀ := by rw [← covToCorr_def, hmid, mul_one]
    _ = 1 := hQ2t

/-- Correlation-standardized parameterization of whitening matrices: `W` whitens `S` if and only if
there exists a unique orthogonal matrix `Q₂` with `W = Q₂ * P^{-1/2} * V^{-1/2}`. -/
theorem PosDef.isWhiteningMatrix_iff_existsUnique_orthogonal_corr {S W : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    IsWhiteningMatrix S W ↔
      ∃! Q₂ : Matrix ι ι ℝ, Q₂ ∈ orthogonalGroup ι ℝ ∧
        W = Q₂ * posDefInvSqrt (covToCorr S) * varDiagInvSqrt S := by
  constructor
  · intro hW
    refine ⟨whitenRotCorr S W,
      ⟨hS.whitenRotCorr_mem_orthogonalGroup hW, hS.eq_whitenRotCorr_mul_corr_invSqrt W⟩, ?_⟩
    rintro Q₂ ⟨_, rfl⟩
    exact (hS.whitenRotCorr_cancel Q₂).symm
  · rintro ⟨Q₂, ⟨hQ₂, rfl⟩, _⟩
    exact hS.isWhiteningMatrix_of_mem_orthogonalGroup_corr hQ₂

/-- Cross-correlation formula `Ψ = Q₂ * P^{1/2}`. -/
theorem PosDef.whitenCrossCorr_eq_whitenRotCorr_mul_sqrt_covToCorr {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (W : Matrix ι ι ℝ) :
    whitenCrossCorr S W = whitenRotCorr S W * covSqrt (covToCorr S) := by
  have hP : (covToCorr S).PosDef := hS.posDef_covToCorr
  calc whitenCrossCorr S W
    _ = W * (varDiagSqrt S * covToCorr S * varDiagSqrt S) * varDiagInvSqrt S := by
      rw [whitenCrossCorr_def]
      conv_lhs => enter [1, 2]; rw [← hS.varDiagSqrt_mul_covToCorr_mul_varDiagSqrt]
    _ = W * varDiagSqrt S * (covSqrt (covToCorr S) * covSqrt (covToCorr S)) *
        (varDiagSqrt S * varDiagInvSqrt S) := by
      conv_lhs => enter [1, 2, 1, 2]; rw [← hP.posSemidef.covSqrt_mul_self]
      simp [Matrix.mul_assoc]
    _ = whitenRotCorr S W * covSqrt (covToCorr S) := by
      rw [hS.varDiagSqrt_mul_varDiagInvSqrt, mul_one]; simp [whitenRotCorr, Matrix.mul_assoc]

/-- The orthogonal linking matrix `A = P^{-1/2} * V^{-1/2} * S^{1/2}` between the covariance and
correlation whitening frames. -/
noncomputable def whitenLinkOrth (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  posDefInvSqrt (covToCorr S) * varDiagInvSqrt S * covSqrt S

theorem whitenLinkOrth_def (S : Matrix ι ι ℝ) :
    whitenLinkOrth S = posDefInvSqrt (covToCorr S) * varDiagInvSqrt S * covSqrt S :=
  rfl

/-- For positive-definite `S`, the linking matrix `whitenLinkOrth S` is orthogonal. -/
theorem PosDef.whitenLinkOrth_mem_orthogonalGroup {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    whitenLinkOrth S ∈ orthogonalGroup ι ℝ := by
  have hW : IsWhiteningMatrix S (posDefInvSqrt (covToCorr S) * varDiagInvSqrt S) := by
    simpa using hS.isWhiteningMatrix_of_mem_orthogonalGroup_corr (one_mem (orthogonalGroup ι ℝ))
  exact hS.whitenRotCov_mem_orthogonalGroup hW

/-- Dual representation `A = P^{1/2} * V^{1/2} * S^{-1/2}` of the orthogonal linking matrix `A`. -/
theorem PosDef.whitenLinkOrth_eq_sqrt_covToCorr_mul_varDiagSqrt_mul_posDefInvSqrt
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    whitenLinkOrth S = covSqrt (covToCorr S) * varDiagSqrt S * posDefInvSqrt S := by
  have hA : whitenLinkOrth S * (whitenLinkOrth S)ᵀ = 1 := by
    have hmem := hS.whitenLinkOrth_mem_orthogonalGroup
    rwa [mem_orthogonalGroup_iff] at hmem
  have hP : (covToCorr S).PosDef := hS.posDef_covToCorr
  let R := covSqrt (covToCorr S) * varDiagSqrt S * posDefInvSqrt S
  have hmul : (whitenLinkOrth S)ᵀ * R = 1 := by
    have hPsym : (posDefInvSqrt (covToCorr S))ᵀ = posDefInvSqrt (covToCorr S) :=
      hP.isSymm_posDefInvSqrt
    have hSsym : (covSqrt S)ᵀ = covSqrt S := isSymm_covSqrt S
    have hVsym : (varDiagInvSqrt S)ᵀ = varDiagInvSqrt S := isSymm_varDiagInvSqrt S
    calc (posDefInvSqrt (covToCorr S) * varDiagInvSqrt S * covSqrt S)ᵀ * R
      _ = covSqrt S * varDiagInvSqrt S *
          (posDefInvSqrt (covToCorr S) * covSqrt (covToCorr S)) * varDiagSqrt S *
          posDefInvSqrt S := by
        simp [R, transpose_mul, hSsym, hVsym, hPsym, Matrix.mul_assoc]
      _ = 1 := by
        rw [hP.posDefInvSqrt_mul_covSqrt, mul_one, Matrix.mul_assoc (covSqrt S),
          hS.varDiagInvSqrt_mul_varDiagSqrt, mul_one, hS.covSqrt_mul_posDefInvSqrt]
  calc whitenLinkOrth S
    _ = whitenLinkOrth S * ((whitenLinkOrth S)ᵀ * R) := by rw [hmul, mul_one]
    _ = (whitenLinkOrth S * (whitenLinkOrth S)ᵀ) * R := by simp [Matrix.mul_assoc]
    _ = R := by rw [hA, one_mul]

/-- Rotation-linking identity `Q₁ = Q₂ * A`. -/
theorem PosDef.whitenRotCov_eq_whitenRotCorr_mul_whitenLinkOrth {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (W : Matrix ι ι ℝ) :
    whitenRotCov S W = whitenRotCorr S W * whitenLinkOrth S := by
  calc whitenRotCov S W
    _ = (whitenRotCorr S W * posDefInvSqrt (covToCorr S) * varDiagInvSqrt S) * covSqrt S := by
      rw [← hS.eq_whitenRotCorr_mul_corr_invSqrt W, whitenRotCov]
    _ = whitenRotCorr S W * whitenLinkOrth S := by simp [whitenLinkOrth, Matrix.mul_assoc]

/-- Inverse rotation-linking identity `Q₂ = Q₁ * Aᵀ`. -/
theorem PosDef.whitenRotCorr_eq_whitenRotCov_mul_transpose_whitenLinkOrth {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (W : Matrix ι ι ℝ) :
    whitenRotCorr S W = whitenRotCov S W * (whitenLinkOrth S)ᵀ := by
  have hA : whitenLinkOrth S * (whitenLinkOrth S)ᵀ = 1 := by
    have hmem := hS.whitenLinkOrth_mem_orthogonalGroup
    rwa [mem_orthogonalGroup_iff] at hmem
  rw [hS.whitenRotCov_eq_whitenRotCorr_mul_whitenLinkOrth W, Matrix.mul_assoc, hA, mul_one]

/-! ### Symmetry vs. positive-definiteness characterizations of `W`, `Φ`, and `Ψ` -/

theorem PosDef.isSymm_whitenCrossCorr_iff {S W : Matrix ι ι ℝ} (hS : S.PosDef) :
    (whitenCrossCorr S W).IsSymm ↔
      whitenRotCorr S W * covSqrt (covToCorr S) =
        covSqrt (covToCorr S) * (whitenRotCorr S W)ᵀ := by
  rw [hS.whitenCrossCorr_eq_whitenRotCorr_mul_sqrt_covToCorr W, IsSymm, transpose_mul,
    (isSymm_covSqrt (covToCorr S)).eq, eq_comm]

/-- Positive-semidefinite uniqueness of `W`: among
whitening matrices of positive-definite `S`, `W` is positive definite (equivalently positive
semidefinite) if and only if `W = S^{-1/2}` (`Q₁ = 1`). -/
theorem PosDef.isWhiteningMatrix_and_posSemidef_iff {S W : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsWhiteningMatrix S W ∧ W.PosSemidef ↔ W = posDefInvSqrt S := by
  constructor
  · rintro ⟨hW, hWpsd⟩
    have hWtW : Wᵀ * W = S⁻¹ := (hS.isWhiteningMatrix_iff_transpose_mul_self_eq_inv).mp hW
    have hsym : Wᵀ = W := hWpsd.isHermitian
    rw [hsym] at hWtW
    exact (hS.eq_posDefInvSqrt_iff hWpsd).mpr hWtW
  · rintro rfl
    have hW : IsWhiteningMatrix S (posDefInvSqrt S) := by
      simpa using hS.isWhiteningMatrix_of_mem_orthogonalGroup_cov (one_mem (orthogonalGroup ι ℝ))
    exact ⟨hW, hS.posDef_posDefInvSqrt.posSemidef⟩

/-- Among whitening matrices of a positive-definite covariance matrix `S`, `W` is positive definite
if and only if `W = posDefInvSqrt S`. -/
theorem PosDef.isWhiteningMatrix_and_posDef_iff {S W : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsWhiteningMatrix S W ∧ W.PosDef ↔ W = posDefInvSqrt S := by
  refine ⟨fun ⟨hW, hWpd⟩ ↦ (hS.isWhiteningMatrix_and_posSemidef_iff).mp ⟨hW, hWpd.posSemidef⟩, ?_⟩
  rintro rfl
  exact ⟨(hS.isWhiteningMatrix_and_posSemidef_iff.mpr rfl).1, hS.posDef_posDefInvSqrt⟩

/-- Positive-semidefinite uniqueness of cross-covariance `Φ`: among whitening
matrices of `S`, `Φ = W * S` is positive definite (equivalently positive semidefinite) if and only
if `W = S^{-1/2}` (`Q₁ = 1`). -/
theorem PosDef.isWhiteningMatrix_and_posSemidef_whitenCrossCov_iff {S W : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    IsWhiteningMatrix S W ∧ (whitenCrossCov S W).PosSemidef ↔ W = posDefInvSqrt S := by
  constructor
  · rintro ⟨hW, hΦpsd⟩
    have hΦsym : (whitenCrossCov S W)ᵀ = whitenCrossCov S W := hΦpsd.isHermitian
    have hSsym : Sᵀ = S := hS.isHermitian
    have hWtW : Wᵀ * W = S⁻¹ := (hS.isWhiteningMatrix_iff_transpose_mul_self_eq_inv).mp hW
    have hsq : whitenCrossCov S W * whitenCrossCov S W = S := by
      calc whitenCrossCov S W * whitenCrossCov S W
        _ = (whitenCrossCov S W)ᵀ * whitenCrossCov S W := by
          conv_lhs => enter [1]; rw [← hΦsym]
        _ = S * (Wᵀ * W) * S := by
          simp [whitenCrossCov_def, transpose_mul, hSsym, Matrix.mul_assoc]
        _ = S := by
          rw [hWtW, Matrix.mul_assoc,
            nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne'), mul_one]
    have hΦeq : whitenCrossCov S W = covSqrt S := (hS.posSemidef.eq_covSqrt_iff hΦpsd).mpr hsq
    calc W
      _ = W * (S * S⁻¹) := by
        rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne'), mul_one]
      _ = (W * S) * S⁻¹ := by rw [Matrix.mul_assoc]
      _ = whitenCrossCov S W * (posDefInvSqrt S * posDefInvSqrt S) := by
        rw [← whitenCrossCov_def S W, hS.posDefInvSqrt_mul_self]
      _ = posDefInvSqrt S := by
        rw [hΦeq, ← Matrix.mul_assoc, hS.covSqrt_mul_posDefInvSqrt, one_mul]
  · rintro rfl
    refine ⟨(hS.isWhiteningMatrix_and_posDef_iff.mpr rfl).1, ?_⟩
    have hQ1 : whitenRotCov S (posDefInvSqrt S) = 1 := by
      simpa using hS.whitenRotCov_mul_posDefInvSqrt_cancel 1
    have h : whitenCrossCov S (posDefInvSqrt S) = covSqrt S := by
      rw [hS.whitenCrossCov_eq_whitenRotCov_mul_sqrt, hQ1, one_mul]
    rw [h]
    exact posSemidef_covSqrt S

/-- Among whitening matrices of a positive-definite covariance matrix `S`, the cross-covariance
matrix `whitenCrossCov S W` is positive definite if and only if `W = posDefInvSqrt S`. -/
theorem PosDef.isWhiteningMatrix_and_posDef_whitenCrossCov_iff {S W : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    IsWhiteningMatrix S W ∧ (whitenCrossCov S W).PosDef ↔ W = posDefInvSqrt S := by
  refine ⟨fun ⟨hW, hpd⟩ ↦
    (hS.isWhiteningMatrix_and_posSemidef_whitenCrossCov_iff).mp ⟨hW, hpd.posSemidef⟩, ?_⟩
  rintro rfl
  refine ⟨(hS.isWhiteningMatrix_and_posDef_iff.mpr rfl).1, ?_⟩
  have hQ1 : whitenRotCov S (posDefInvSqrt S) = 1 := by
    simpa using hS.whitenRotCov_mul_posDefInvSqrt_cancel 1
  have h : whitenCrossCov S (posDefInvSqrt S) = covSqrt S := by
    rw [hS.whitenCrossCov_eq_whitenRotCov_mul_sqrt, hQ1, one_mul]
  rw [h]
  exact hS.posDef_covSqrt

/-- Positive-semidefinite uniqueness of cross-correlation `Ψ`: among whitening
matrices of `S`, `Ψ = W * S * V^{-1/2}` is positive definite (equivalently positive semidefinite)
if and only if `W = P^{-1/2} * V^{-1/2}` (`Q₂ = 1`). -/
theorem PosDef.isWhiteningMatrix_and_posSemidef_whitenCrossCorr_iff {S W : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    IsWhiteningMatrix S W ∧ (whitenCrossCorr S W).PosSemidef ↔
      W = posDefInvSqrt (covToCorr S) * varDiagInvSqrt S := by
  have hP : (covToCorr S).PosDef := hS.posDef_covToCorr
  constructor
  · rintro ⟨hW, hΨpsd⟩
    have hΨsym : (whitenCrossCorr S W)ᵀ = whitenCrossCorr S W := hΨpsd.isHermitian
    have hsq : whitenCrossCorr S W * whitenCrossCorr S W = covToCorr S := by
      calc whitenCrossCorr S W * whitenCrossCorr S W
        _ = (whitenCrossCorr S W)ᵀ * whitenCrossCorr S W := by rw [hΨsym]
        _ = covToCorr S := hS.transpose_whitenCrossCorr_mul_self hW
    have hΨeq : whitenCrossCorr S W = covSqrt (covToCorr S) :=
      (hP.posSemidef.eq_covSqrt_iff hΨpsd).mpr hsq
    have hQ₂ : whitenRotCorr S W = 1 := by
      calc whitenRotCorr S W
        _ = (whitenRotCorr S W * covSqrt (covToCorr S)) * posDefInvSqrt (covToCorr S) := by
          rw [Matrix.mul_assoc, hP.covSqrt_mul_posDefInvSqrt, mul_one]
        _ = covSqrt (covToCorr S) * posDefInvSqrt (covToCorr S) := by
          rw [← hS.whitenCrossCorr_eq_whitenRotCorr_mul_sqrt_covToCorr W, hΨeq]
        _ = 1 := hP.covSqrt_mul_posDefInvSqrt
    simpa [hQ₂] using hS.eq_whitenRotCorr_mul_corr_invSqrt W
  · rintro rfl
    have hW : IsWhiteningMatrix S (posDefInvSqrt (covToCorr S) * varDiagInvSqrt S) := by
      simpa using hS.isWhiteningMatrix_of_mem_orthogonalGroup_corr (one_mem (orthogonalGroup ι ℝ))
    refine ⟨hW, ?_⟩
    have hQ2 : whitenRotCorr S (posDefInvSqrt (covToCorr S) * varDiagInvSqrt S) = 1 := by
      simpa using hS.whitenRotCorr_cancel 1
    have h : whitenCrossCorr S (posDefInvSqrt (covToCorr S) * varDiagInvSqrt S) =
        covSqrt (covToCorr S) := by
      rw [hS.whitenCrossCorr_eq_whitenRotCorr_mul_sqrt_covToCorr, hQ2, one_mul]
    rw [h]
    exact posSemidef_covSqrt (covToCorr S)

/-- Among whitening matrices of a positive-definite covariance matrix `S`, the cross-correlation
matrix `whitenCrossCorr S W` is positive definite if and only if
`W = posDefInvSqrt (covToCorr S) * varDiagInvSqrt S`. -/
theorem PosDef.isWhiteningMatrix_and_posDef_whitenCrossCorr_iff {S W : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    IsWhiteningMatrix S W ∧ (whitenCrossCorr S W).PosDef ↔
      W = posDefInvSqrt (covToCorr S) * varDiagInvSqrt S := by
  have hP : (covToCorr S).PosDef := hS.posDef_covToCorr
  refine ⟨fun ⟨hW, hpd⟩ ↦
    (hS.isWhiteningMatrix_and_posSemidef_whitenCrossCorr_iff).mp ⟨hW, hpd.posSemidef⟩, ?_⟩
  rintro rfl
  refine ⟨(hS.isWhiteningMatrix_and_posSemidef_whitenCrossCorr_iff.mpr rfl).1, ?_⟩
  have hQ2 : whitenRotCorr S (posDefInvSqrt (covToCorr S) * varDiagInvSqrt S) = 1 := by
    simpa using hS.whitenRotCorr_cancel 1
  have h : whitenCrossCorr S (posDefInvSqrt (covToCorr S) * varDiagInvSqrt S) =
      covSqrt (covToCorr S) := by
    rw [hS.whitenCrossCorr_eq_whitenRotCorr_mul_sqrt_covToCorr, hQ2, one_mul]
  rw [h]
  exact hP.posDef_covSqrt

end WithDecidableEq


end Matrix
