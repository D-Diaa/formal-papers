module

public import PaperLib.Statistics.Whitening.RotationalFreedom

/-!
# Unique Trace and Least-Squares Optimality of ZCA and ZCA-cor Whitening

Unique cross-covariance trace and least-squares adjustment optimality of ZCA-Mahalanobis whitening
$W^{\mathrm{ZCA}} = \Sigma^{-1/2}$, unique cross-correlation trace and scale-invariant
least-squares adjustment optimality of ZCA-cor whitening $W^{\mathrm{ZCA\text{-}cor}} =
P^{-1/2} V^{-1/2}$, and strict anisotropic separation on `Fin 2`.

## Main declarations

- `Matrix.PosDef.trace_orthogonal_mul_le` and
  `Matrix.PosDef.trace_orthogonal_mul_eq_iff_eq_one`: for any positive-definite real matrix $M$ and
  any orthogonal matrix $Q \in O(\iota)$, $\mathrm{tr}(Q M) \le \mathrm{tr}(M)$ with equality if
  and only if $Q = I$.
- `Matrix.zcaTraceObj`, `Matrix.PosDef.whitenCrossCov_trace_le`,
  `Matrix.PosDef.whitenCrossCov_trace_eq_max_iff`, and `Matrix.PosDef.zcaLeastSquaresObj_ge`:
  among all whitening matrices $W$ of $\Sigma$, $\mathrm{tr}(\Phi)$ is uniquely maximized (and
  $d - 2\,\mathrm{tr}(\Phi) + \mathrm{tr}(V)$ uniquely minimized) at $W = \Sigma^{-1/2}$.
- `Matrix.zcaCorrTraceObj`, `Matrix.PosDef.whitenCrossCorr_trace_le`,
  `Matrix.PosDef.whitenCrossCorr_trace_eq_max_iff`, and `Matrix.PosDef.zcaCorrLeastSquaresObj_ge`:
  among all whitening matrices $W$ of $\Sigma$, $\mathrm{tr}(\Psi)$ is uniquely maximized (and
  $2d - 2\,\mathrm{tr}(\Psi)$ uniquely minimized) at $W = P^{-1/2} V^{-1/2}$.
- `Matrix.exists_nontrivial_zca_and_zcaCorr_strict_opt_witness`: `[Nontrivial]` witness on `Fin 2`
  exhibiting strict separation between the ZCA and ZCA-cor maximizers on anisotropic covariances.
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace Matrix

section OrthogonalTracePillar

private lemma orthogonal_diag_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B ∈ orthogonalGroup ι ℝ) (i : ι) :
    B i i ≤ 1 := by
  have hBBt : B * Bᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hB
  have hrow : ∑ j, (B i j) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, transpose_apply, sq] using congrArg (fun M ↦ M i i) hBBt
  have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, (B i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : (B i i) ^ 2 ≤ 1 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ (B i j) ^ 2) (Finset.mem_univ i)
    linarith
  nlinarith

private lemma orthogonal_eq_one_of_diag_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B ∈ orthogonalGroup ι ℝ) (hdiag : ∀ i, B i i = 1) :
    B = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simpa using hdiag i
  · have hBBt : B * Bᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hB
    have hrow : ∑ k, (B i k) ^ 2 = 1 := by
      simpa [Matrix.mul_apply, transpose_apply, sq] using congrArg (fun M ↦ M i i) hBBt
    have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ (B i k) ^ 2) (Finset.mem_univ i)
    rw [hdiag i, one_pow] at hsplit
    have herase : ∑ k ∈ Finset.univ.erase i, (B i k) ^ 2 = 0 := by linarith
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    have hj_sq : (B i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp herase j hj_mem
    simpa [hij] using sq_eq_zero_iff.mp hj_sq

private lemma spectral_orth_trace_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M Q U : Matrix ι ι ℝ} {mu : ι → ℝ} (hspec : M = U * Matrix.diagonal mu * Uᵀ) :
    (Q * M).trace = ∑ i, (Uᵀ * Q * U) i i * mu i := by
  calc (Q * M).trace
    _ = ((Q * (U * Matrix.diagonal mu)) * Uᵀ).trace := by
      rw [hspec]; simp [Matrix.mul_assoc]
    _ = (Uᵀ * (Q * (U * Matrix.diagonal mu))).trace := Matrix.trace_mul_comm _ Uᵀ
    _ = ((Uᵀ * Q * U) * Matrix.diagonal mu).trace := by simp [Matrix.mul_assoc]
    _ = ∑ i, (Uᵀ * Q * U) i i * mu i := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]

/-- For any positive-definite real matrix `M` and orthogonal matrix `Q`, `(Q * M).trace ≤ M.trace`.
-/
theorem PosDef.trace_orthogonal_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M Q : Matrix ι ι ℝ} (hM : M.PosDef) (hQ : Q ∈ orthogonalGroup ι ℝ) :
    (Q * M).trace ≤ M.trace := by
  let U : Matrix ι ι ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU : U ∈ orthogonalGroup ι ℝ := hM.isHermitian.eigenvectorUnitary.2
  have hUtU : Uᵀ * U = 1 := by rwa [mem_orthogonalGroup_iff'] at hU
  have hUt : Uᵀ ∈ orthogonalGroup ι ℝ := by rwa [mem_orthogonalGroup_iff, transpose_transpose]
  let B : Matrix ι ι ℝ := Uᵀ * Q * U
  have hB : B ∈ orthogonalGroup ι ℝ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hUt hQ) hU
  have hspec : M = U * Matrix.diagonal hM.isHermitian.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.spectral_theorem
  have hQM : (Q * M).trace = ∑ i, B i i * hM.isHermitian.eigenvalues i :=
    spectral_orth_trace_identity hspec
  have h1M : M.trace = ∑ i, hM.isHermitian.eigenvalues i := by
    have h := spectral_orth_trace_identity (Q := 1) hspec
    simpa [one_mul, mul_one, hUtU] using h
  rw [hQM, h1M]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hpos : 0 < hM.isHermitian.eigenvalues i := hM.eigenvalues_pos i
  nlinarith [orthogonal_diag_le_one hB i]

/-- Equality `(Q * M).trace = M.trace` for `M.PosDef` and `Q ∈ orthogonalGroup` holds iff `Q = 1`.
-/
theorem PosDef.trace_orthogonal_mul_eq_iff_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M Q : Matrix ι ι ℝ} (hM : M.PosDef) (hQ : Q ∈ orthogonalGroup ι ℝ) :
    (Q * M).trace = M.trace ↔ Q = 1 := by
  refine ⟨fun heq ↦ ?_, fun h1 ↦ by rw [h1, one_mul]⟩
  let U : Matrix ι ι ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU : U ∈ orthogonalGroup ι ℝ := hM.isHermitian.eigenvectorUnitary.2
  have hUtU : Uᵀ * U = 1 := by rwa [mem_orthogonalGroup_iff'] at hU
  have hUt : Uᵀ ∈ orthogonalGroup ι ℝ := by rwa [mem_orthogonalGroup_iff, transpose_transpose]
  let B : Matrix ι ι ℝ := Uᵀ * Q * U
  have hB : B ∈ orthogonalGroup ι ℝ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hUt hQ) hU
  have hspec : M = U * Matrix.diagonal hM.isHermitian.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.spectral_theorem
  have hQM : (Q * M).trace = ∑ i, B i i * hM.isHermitian.eigenvalues i :=
    spectral_orth_trace_identity hspec
  have h1M : M.trace = ∑ i, hM.isHermitian.eigenvalues i := by
    have h := spectral_orth_trace_identity (Q := 1) hspec
    simpa [one_mul, mul_one, hUtU] using h
  have hdiff : ∑ i, (1 - B i i) * hM.isHermitian.eigenvalues i = 0 := by
    have hsub : ∑ i, (1 - B i i) * hM.isHermitian.eigenvalues i =
        (∑ i, hM.isHermitian.eigenvalues i) - ∑ i, B i i * hM.isHermitian.eigenvalues i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hdiag : ∀ i, B i i = 1 := by
    intro i
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset ι),
        0 ≤ (1 - B j j) * hM.isHermitian.eigenvalues j := fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (orthogonal_diag_le_one hB j)) (hM.eigenvalues_pos j).le
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff i (Finset.mem_univ i)
    have hpos : 0 < hM.isHermitian.eigenvalues i := hM.eigenvalues_pos i
    rcases mul_eq_zero.mp hi0 with h1 | h2
    · linarith
    · exact absurd h2 hpos.ne'
  have hB1 : B = 1 := orthogonal_eq_one_of_diag_eq_one hB hdiag
  have hUUt : U * Uᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hU
  calc Q
    _ = (U * Uᵀ) * Q * (U * Uᵀ) := by rw [hUUt, one_mul, mul_one]
    _ = U * B * Uᵀ := by simp [B, Matrix.mul_assoc]
    _ = 1 := by rw [hB1, mul_one, hUUt]

end OrthogonalTracePillar

section PropositionsOneAndTwo

/-! ### Unique cross-covariance trace optimality of ZCA-Mahalanobis whitening -/

/-- The cross-covariance trace objective `g₁(Q₁) = tr(Q₁ * S^{1/2})`. -/
noncomputable def zcaTraceObj {ι : Type*} [Fintype ι] (S Q₁ : Matrix ι ι ℝ) : ℝ :=
  (Q₁ * covSqrt S).trace

theorem zcaTraceObj_def {ι : Type*} [Fintype ι] (S Q₁ : Matrix ι ι ℝ) :
    zcaTraceObj S Q₁ = (Q₁ * covSqrt S).trace :=
  rfl

@[simp, grind =]
theorem zcaTraceObj_one {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    zcaTraceObj S 1 = (covSqrt S).trace := by
  simp [zcaTraceObj]

/-- Polar identity `zcaTraceObj S (whitenRotCov S W) = (whitenCrossCov S W).trace`. -/
theorem PosDef.zcaTraceObj_whitenRotCov {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (W : Matrix ι ι ℝ) :
    zcaTraceObj S (whitenRotCov S W) = (whitenCrossCov S W).trace := by
  classical
  rw [zcaTraceObj, ← hS.whitenCrossCov_eq_whitenRotCov_mul_sqrt W]

/-- Orthogonal trace bound for the polar ZCA objective: `zcaTraceObj S Q₁ ≤ zcaTraceObj S 1` for
every orthogonal `Q₁`. -/
theorem PosDef.zcaTraceObj_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S Q₁ : Matrix ι ι ℝ} (hS : S.PosDef) (hQ₁ : Q₁ ∈ orthogonalGroup ι ℝ) :
    zcaTraceObj S Q₁ ≤ zcaTraceObj S 1 := by
  rw [zcaTraceObj, zcaTraceObj_one]
  exact hS.posDef_covSqrt.trace_orthogonal_mul_le hQ₁

/-- Equality characterization for the polar ZCA objective: on `orthogonalGroup ι ℝ`,
`zcaTraceObj S Q₁ = zcaTraceObj S 1` holds if and only if `Q₁ = 1`. -/
theorem PosDef.zcaTraceObj_eq_iff_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S Q₁ : Matrix ι ι ℝ} (hS : S.PosDef) (hQ₁ : Q₁ ∈ orthogonalGroup ι ℝ) :
    zcaTraceObj S Q₁ = zcaTraceObj S 1 ↔ Q₁ = 1 := by
  rw [zcaTraceObj, zcaTraceObj_one]
  exact hS.posDef_covSqrt.trace_orthogonal_mul_eq_iff_eq_one hQ₁

/-- Cross-covariance trace upper bound: for every whitening matrix `W` of positive-definite `S`,
`tr(whitenCrossCov S W) ≤ tr(whitenCrossCov S (posDefInvSqrt S)) = tr(covSqrt S)`. -/
theorem PosDef.whitenCrossCov_trace_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S W : Matrix ι ι ℝ} (hS : S.PosDef) (hW : IsWhiteningMatrix S W) :
    (whitenCrossCov S W).trace ≤ (whitenCrossCov S (posDefInvSqrt S)).trace := by
  have hQ₁ : whitenRotCov S W ∈ orthogonalGroup ι ℝ := hS.whitenRotCov_mem_orthogonalGroup hW
  have hzca : whitenCrossCov S (posDefInvSqrt S) = covSqrt S := by
    have hQ1 : whitenRotCov S (posDefInvSqrt S) = 1 := by
      simpa using hS.whitenRotCov_mul_posDefInvSqrt_cancel 1
    rw [hS.whitenCrossCov_eq_whitenRotCov_mul_sqrt, hQ1, one_mul]
  rw [← hS.zcaTraceObj_whitenRotCov W, hzca, ← zcaTraceObj_one]
  exact hS.zcaTraceObj_le hQ₁

/-- Unique cross-covariance trace optimality of ZCA whitening: among whitening matrices `W` of
positive-definite `S`, the
cross-covariance trace `tr(whitenCrossCov S W)` attains its maximum `tr(covSqrt S)` if and only if
`W = posDefInvSqrt S` (`W^{ZCA}`). -/
theorem PosDef.whitenCrossCov_trace_eq_max_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S W : Matrix ι ι ℝ} (hS : S.PosDef) (hW : IsWhiteningMatrix S W) :
    (whitenCrossCov S W).trace = (whitenCrossCov S (posDefInvSqrt S)).trace ↔
      W = posDefInvSqrt S := by
  have hQ₁ : whitenRotCov S W ∈ orthogonalGroup ι ℝ := hS.whitenRotCov_mem_orthogonalGroup hW
  have hzca : whitenCrossCov S (posDefInvSqrt S) = covSqrt S := by
    have hQ1 : whitenRotCov S (posDefInvSqrt S) = 1 := by
      simpa using hS.whitenRotCov_mul_posDefInvSqrt_cancel 1
    rw [hS.whitenCrossCov_eq_whitenRotCov_mul_sqrt, hQ1, one_mul]
  rw [← hS.zcaTraceObj_whitenRotCov W, hzca, ← zcaTraceObj_one, hS.zcaTraceObj_eq_iff_eq_one hQ₁]
  refine ⟨fun h1 ↦ ?_, fun hW1 ↦ ?_⟩
  · simpa [h1] using hS.eq_whitenRotCov_mul_posDefInvSqrt W
  · subst hW1
    simpa using hS.whitenRotCov_mul_posDefInvSqrt_cancel 1

/-- Least-squares adjustment formulation `d - 2 tr(Φ) + tr(V)` of ZCA optimality:
uniquely minimized over whitening matrices `W` of `S` at `W = posDefInvSqrt S`. -/
theorem PosDef.zcaLeastSquaresObj_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S W : Matrix ι ι ℝ} (hS : S.PosDef) (hW : IsWhiteningMatrix S W) :
    (Fintype.card ι : ℝ) - 2 * (whitenCrossCov S (posDefInvSqrt S)).trace + (varDiag S).trace ≤
      (Fintype.card ι : ℝ) - 2 * (whitenCrossCov S W).trace + (varDiag S).trace ∧
    ((Fintype.card ι : ℝ) - 2 * (whitenCrossCov S W).trace + (varDiag S).trace =
      (Fintype.card ι : ℝ) - 2 * (whitenCrossCov S (posDefInvSqrt S)).trace + (varDiag S).trace ↔
        W = posDefInvSqrt S) := by
  refine ⟨by linarith [hS.whitenCrossCov_trace_le hW], ?_⟩
  constructor
  · intro heq
    exact (hS.whitenCrossCov_trace_eq_max_iff hW).mp (by linarith)
  · rintro rfl
    rfl

/-! ### Unique cross-correlation trace optimality of ZCA-cor whitening -/

/-- The cross-correlation trace objective `g₂(Q₂) = tr(Q₂ * P^{1/2})`. -/
noncomputable def zcaCorrTraceObj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S Q₂ : Matrix ι ι ℝ) : ℝ :=
  (Q₂ * covSqrt (covToCorr S)).trace

theorem zcaCorrTraceObj_def {ι : Type*} [Fintype ι] [DecidableEq ι] (S Q₂ : Matrix ι ι ℝ) :
    zcaCorrTraceObj S Q₂ = (Q₂ * covSqrt (covToCorr S)).trace :=
  rfl

@[simp, grind =]
theorem zcaCorrTraceObj_one {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    zcaCorrTraceObj S 1 = (covSqrt (covToCorr S)).trace := by
  simp [zcaCorrTraceObj]

/-- Correlation identity `zcaCorrTraceObj S (whitenRotCorr S W) = (whitenCrossCorr S W).trace`. -/
theorem PosDef.zcaCorrTraceObj_whitenRotCorr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (W : Matrix ι ι ℝ) :
    zcaCorrTraceObj S (whitenRotCorr S W) = (whitenCrossCorr S W).trace := by
  rw [zcaCorrTraceObj, ← hS.whitenCrossCorr_eq_whitenRotCorr_mul_sqrt_covToCorr W]

/-- Orthogonal trace bound for the correlation ZCA-cor objective:
`zcaCorrTraceObj S Q₂ ≤ zcaCorrTraceObj S 1` for every orthogonal `Q₂`. -/
theorem PosDef.zcaCorrTraceObj_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S Q₂ : Matrix ι ι ℝ} (hS : S.PosDef) (hQ₂ : Q₂ ∈ orthogonalGroup ι ℝ) :
    zcaCorrTraceObj S Q₂ ≤ zcaCorrTraceObj S 1 := by
  rw [zcaCorrTraceObj, zcaCorrTraceObj_one]
  exact hS.posDef_covToCorr.posDef_covSqrt.trace_orthogonal_mul_le hQ₂

/-- Equality characterization for the correlation ZCA-cor objective: on `orthogonalGroup ι ℝ`,
`zcaCorrTraceObj S Q₂ = zcaCorrTraceObj S 1` holds if and only if `Q₂ = 1`. -/
theorem PosDef.zcaCorrTraceObj_eq_iff_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S Q₂ : Matrix ι ι ℝ} (hS : S.PosDef) (hQ₂ : Q₂ ∈ orthogonalGroup ι ℝ) :
    zcaCorrTraceObj S Q₂ = zcaCorrTraceObj S 1 ↔ Q₂ = 1 := by
  rw [zcaCorrTraceObj, zcaCorrTraceObj_one]
  exact hS.posDef_covToCorr.posDef_covSqrt.trace_orthogonal_mul_eq_iff_eq_one hQ₂

/-- Cross-correlation trace upper bound: for every whitening matrix `W` of positive-definite `S`,
`tr(whitenCrossCorr S W) ≤ tr(whitenCrossCorr S (P^{-1/2} * V^{-1/2})) = tr(P^{1/2})`. -/
theorem PosDef.whitenCrossCorr_trace_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S W : Matrix ι ι ℝ} (hS : S.PosDef) (hW : IsWhiteningMatrix S W) :
    (whitenCrossCorr S W).trace ≤
      (whitenCrossCorr S (posDefInvSqrt (covToCorr S) * varDiagInvSqrt S)).trace := by
  have hQ₂ : whitenRotCorr S W ∈ orthogonalGroup ι ℝ := hS.whitenRotCorr_mem_orthogonalGroup hW
  have hzcacor : whitenCrossCorr S (posDefInvSqrt (covToCorr S) * varDiagInvSqrt S) =
      covSqrt (covToCorr S) := by
    have hQ2 : whitenRotCorr S (posDefInvSqrt (covToCorr S) * varDiagInvSqrt S) = 1 := by
      simpa using hS.whitenRotCorr_cancel 1
    rw [hS.whitenCrossCorr_eq_whitenRotCorr_mul_sqrt_covToCorr, hQ2, one_mul]
  rw [← hS.zcaCorrTraceObj_whitenRotCorr W, hzcacor, ← zcaCorrTraceObj_one]
  exact hS.zcaCorrTraceObj_le hQ₂

/-- Unique cross-correlation trace optimality of ZCA-cor whitening: among whitening matrices `W`
of positive-definite `S`, the
cross-correlation trace `tr(whitenCrossCorr S W)` attains its maximum `tr(covSqrt (covToCorr S))`
if and only if `W = posDefInvSqrt (covToCorr S) * varDiagInvSqrt S` (`W^{ZCA-cor}`). -/
theorem PosDef.whitenCrossCorr_trace_eq_max_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S W : Matrix ι ι ℝ} (hS : S.PosDef) (hW : IsWhiteningMatrix S W) :
    (whitenCrossCorr S W).trace =
        (whitenCrossCorr S (posDefInvSqrt (covToCorr S) * varDiagInvSqrt S)).trace ↔
      W = posDefInvSqrt (covToCorr S) * varDiagInvSqrt S := by
  have hQ₂ : whitenRotCorr S W ∈ orthogonalGroup ι ℝ := hS.whitenRotCorr_mem_orthogonalGroup hW
  have hzcacor : whitenCrossCorr S (posDefInvSqrt (covToCorr S) * varDiagInvSqrt S) =
      covSqrt (covToCorr S) := by
    have hQ2 : whitenRotCorr S (posDefInvSqrt (covToCorr S) * varDiagInvSqrt S) = 1 := by
      simpa using hS.whitenRotCorr_cancel 1
    rw [hS.whitenCrossCorr_eq_whitenRotCorr_mul_sqrt_covToCorr, hQ2, one_mul]
  rw [← hS.zcaCorrTraceObj_whitenRotCorr W, hzcacor, ← zcaCorrTraceObj_one,
    hS.zcaCorrTraceObj_eq_iff_eq_one hQ₂]
  refine ⟨fun h1 ↦ ?_, fun hW1 ↦ ?_⟩
  · simpa [h1] using hS.eq_whitenRotCorr_mul_corr_invSqrt W
  · subst hW1
    simpa using hS.whitenRotCorr_cancel 1

/-- Scale-invariant least-squares adjustment formulation `2d - 2 tr(Ψ)` of ZCA-cor optimality:
uniquely minimized over whitening matrices `W` of `S` at `W = P^{-1/2} * V^{-1/2}`. -/
theorem PosDef.zcaCorrLeastSquaresObj_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S W : Matrix ι ι ℝ} (hS : S.PosDef) (hW : IsWhiteningMatrix S W) :
    2 * (Fintype.card ι : ℝ) -
        2 * (whitenCrossCorr S (posDefInvSqrt (covToCorr S) * varDiagInvSqrt S)).trace ≤
      2 * (Fintype.card ι : ℝ) - 2 * (whitenCrossCorr S W).trace ∧
    (2 * (Fintype.card ι : ℝ) - 2 * (whitenCrossCorr S W).trace =
      2 * (Fintype.card ι : ℝ) -
        2 * (whitenCrossCorr S (posDefInvSqrt (covToCorr S) * varDiagInvSqrt S)).trace ↔
      W = posDefInvSqrt (covToCorr S) * varDiagInvSqrt S) := by
  refine ⟨by linarith [hS.whitenCrossCorr_trace_le hW], ?_⟩
  constructor
  · intro heq
    exact (hS.whitenCrossCorr_trace_eq_max_iff hW).mp (by linarith)
  · rintro rfl
    rfl

end PropositionsOneAndTwo

section NontrivialSeparationWitness

/-- `[Nontrivial]` witness on `Matrix (Fin 2) (Fin 2) ℝ`: for the anisotropic correlated covariance
matrix `S = Matrix.of ![![4, 2], ![2, 2]]`, ZCA whitening and ZCA-cor whitening are distinct
(`W^{ZCA-cor}` is
asymmetric while `W^{ZCA}` is symmetric), so ZCA strictly dominates ZCA-cor in `tr(Φ)` while ZCA-cor
strictly dominates ZCA in `tr(Ψ)`. -/
theorem exists_nontrivial_zca_and_zcaCorr_strict_opt_witness :
    ∃ S : Matrix (Fin 2) (Fin 2) ℝ,
      S.PosDef ∧
      posDefInvSqrt S ≠ posDefInvSqrt (covToCorr S) * varDiagInvSqrt S ∧
      ¬ (posDefInvSqrt (covToCorr S) * varDiagInvSqrt S).IsSymm ∧
      (whitenCrossCov S (posDefInvSqrt (covToCorr S) * varDiagInvSqrt S)).trace <
        (whitenCrossCov S (posDefInvSqrt S)).trace ∧
      (whitenCrossCorr S (posDefInvSqrt S)).trace <
        (whitenCrossCorr S (posDefInvSqrt (covToCorr S) * varDiagInvSqrt S)).trace := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 2], ![2, 2]]
  have hSsym : S.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hS : S.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hSsym fun x hx ↦ ?_
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i <;> simp [h]
    have hquad : star x ⬝ᵥ (S *ᵥ x) = (2 * x 0 + x 1) ^ 2 + (x 1) ^ 2 := by
      simp [S, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    rcases hx_ne with h0 | h1
    · by_cases h1' : x 1 = 0
      · have hsq : 0 < (2 * x 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero two_ne_zero h0)
        simpa [h1'] using hsq
      · have hsq : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1'
        nlinarith [sq_nonneg (2 * x 0 + x 1)]
    · have hsq : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (2 * x 0 + x 1)]
  let Wzca := posDefInvSqrt S
  let Wzcacor := posDefInvSqrt (covToCorr S) * varDiagInvSqrt S
  have hWzca : IsWhiteningMatrix S Wzca := (hS.isWhiteningMatrix_and_posDef_iff.mpr rfl).1
  have hWzcacor : IsWhiteningMatrix S Wzcacor :=
    (hS.isWhiteningMatrix_and_posDef_whitenCrossCorr_iff.mpr rfl).1
  have hnotSymm : ¬ Wzcacor.IsSymm := by
    intro hsym
    have hcomm : posDefInvSqrt (covToCorr S) * varDiagInvSqrt S =
        varDiagInvSqrt S * posDefInvSqrt (covToCorr S) := by
      have h := hsym.eq
      rwa [transpose_mul, (isSymm_varDiagInvSqrt S).eq,
        hS.posDef_covToCorr.isSymm_posDefInvSqrt.eq, eq_comm] at h
    have hcomm_inv : (covToCorr S)⁻¹ * varDiagInvSqrt S =
        varDiagInvSqrt S * (covToCorr S)⁻¹ := by
      calc (covToCorr S)⁻¹ * varDiagInvSqrt S
        _ = posDefInvSqrt (covToCorr S) * (posDefInvSqrt (covToCorr S) * varDiagInvSqrt S) := by
          rw [← hS.posDef_covToCorr.posDefInvSqrt_mul_self, Matrix.mul_assoc]
        _ = posDefInvSqrt (covToCorr S) * (varDiagInvSqrt S * posDefInvSqrt (covToCorr S)) := by
          conv_lhs => enter [2]; rw [hcomm]
        _ = varDiagInvSqrt S * (covToCorr S)⁻¹ := by
          rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc,
            hS.posDef_covToCorr.posDefInvSqrt_mul_self]
    have hPcomm : varDiagInvSqrt S * covToCorr S = covToCorr S * varDiagInvSqrt S := by
      have hPdet : IsUnit (covToCorr S).det :=
        isUnit_iff_ne_zero.mpr hS.posDef_covToCorr.det_pos.ne'
      calc varDiagInvSqrt S * covToCorr S
        _ = (covToCorr S * (covToCorr S)⁻¹) * varDiagInvSqrt S * covToCorr S := by
          rw [mul_nonsing_inv _ hPdet, one_mul]
        _ = covToCorr S * ((covToCorr S)⁻¹ * varDiagInvSqrt S) * covToCorr S := by
          simp [Matrix.mul_assoc]
        _ = covToCorr S * varDiagInvSqrt S * ((covToCorr S)⁻¹ * covToCorr S) := by
          rw [hcomm_inv]; simp [Matrix.mul_assoc]
        _ = covToCorr S * varDiagInvSqrt S := by rw [nonsing_inv_mul _ hPdet, mul_one]
    have h01 := congrArg (fun M ↦ M 0 1) hPcomm
    have hS01 : S 0 1 = 2 := rfl
    have hS00 : S 0 0 = 4 := rfl
    have hS11 : S 1 1 = 2 := rfl
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
    have hsqrt2_ne2 : Real.sqrt 2 ≠ 2 := by
      intro h2
      have hsq := congrArg (fun t ↦ t ^ 2) h2
      norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    have hlhs : (varDiagInvSqrt S * covToCorr S) 0 1 =
        (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * 2 * (Real.sqrt 2)⁻¹) := by
      rw [varDiagInvSqrt_def, Matrix.diagonal_mul]
      simp only [covToCorr_apply, hS00, hS01, hS11, hsqrt4]
    have hrhs : (covToCorr S * varDiagInvSqrt S) 0 1 =
        ((2 : ℝ)⁻¹ * 2 * (Real.sqrt 2)⁻¹) * (Real.sqrt 2)⁻¹ := by
      rw [varDiagInvSqrt_def, Matrix.mul_diagonal]
      simp only [covToCorr_apply, hS00, hS01, hS11, hsqrt4]
    rw [hlhs, hrhs] at h01
    field_simp [hsqrt2_ne] at h01
    exact hsqrt2_ne2 (by linarith)
  have hne : Wzca ≠ Wzcacor := fun h ↦ hnotSymm (h ▸ hS.isSymm_posDefInvSqrt)
  have hlt1 : (whitenCrossCov S Wzcacor).trace < (whitenCrossCov S Wzca).trace :=
    lt_of_le_of_ne (hS.whitenCrossCov_trace_le hWzcacor)
      (fun heq ↦ hne ((hS.whitenCrossCov_trace_eq_max_iff hWzcacor).mp heq).symm)
  have hlt2 : (whitenCrossCorr S Wzca).trace < (whitenCrossCorr S Wzcacor).trace :=
    lt_of_le_of_ne (hS.whitenCrossCorr_trace_le hWzca)
      (fun heq ↦ hne ((hS.whitenCrossCorr_trace_eq_max_iff hWzca).mp heq))
  exact ⟨S, hS, hne, hnotSymm, hlt1, hlt2⟩

end NontrivialSeparationWitness

end Matrix
