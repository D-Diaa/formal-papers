module

public import PaperLib.LinearAlgebra.TensorProduct.TensorSpikiness
public import PaperLib.LinearAlgebra.TensorProduct.Hosvd
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.SubspaceIncoherence
public import PaperLib.Analysis.Matrix.UnitaryProcrustes.FactorDistance

import PaperLib.LinearAlgebra.Multilinear.MultilinearMetric
import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Tucker Procrustes Alignment and Core–Factor Error Bounds

General perturbation theory for orthogonal Tucker tensor decompositions in `namespace Matrix`:

1. **Matrix Procrustes alignment bounds**:
   `Matrix.frobenius_norm_transpose_mul_sub_le_of_posSemidef`,
   `Matrix.frobenius_norm_sub_sq_le_two_mul_proj_of_posSemidef`,
   `Matrix.frobenius_norm_one_sub_proj_mul_le`, and `Matrix.exists_orthogonal_procrustes_alignment`.
2. **Tucker gauge rotation and core–factor error lower bound**: `Matrix.tuckerRotate`,
   `Matrix.tuckerRotate_def`, `Matrix.tuckerRotate_core`, `Matrix.tuckerRotate_factors`,
   `Matrix.eval_tuckerRotate`, `Matrix.isOrthogonal_tuckerRotate`,
   `Matrix.tuckerRotate_core_factor_sq_le_of_posSemidef`, and
   `Matrix.exists_tuckerRotate_core_factor_sq_le`.
3. **Concrete `Fin 2 × Fin 2` alignment and rotation witnesses**:
   `Matrix.tuckerRotate_neg_one_fin_two_witness` and
   `Matrix.exists_tuckerAlignment_witness_fin_two`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Matrix

/-! ### Private Helpers -/

section PrivateHelpers

private lemma orth_mul_transpose {r : ℕ} {R : Matrix (Fin r) (Fin r) ℝ}
    (hR : R ∈ orthogonalGroup (Fin r) ℝ) : R * Rᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff.mp hR

private lemma transpose_mul_orth {r : ℕ} {R : Matrix (Fin r) (Fin r) ℝ}
    (hR : R ∈ orthogonalGroup (Fin r) ℝ) : Rᵀ * R = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff'.mp hR

private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private lemma frobenius_norm_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]; simp [Matrix.trace, Matrix.mul_apply, sq]

private lemma sum_rowL2Norm_sq_eq_frobenius_norm_sq {m r : Type*} [Fintype m] [Fintype r]
    (A : Matrix m r ℝ) : ∑ i : m, A.rowL2Norm i ^ 2 = ‖A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq]; exact Finset.sum_congr rfl fun i _ ↦ A.rowL2Norm_sq i

private lemma posSemidef_orth_diag {k : Type*} [Fintype k] [DecidableEq k] {P : Matrix k k ℝ}
    (hP : P.PosSemidef) : ∃ (Qm : Matrix k k ℝ) (d : k → ℝ),
      Qmᵀ * Qm = 1 ∧ Qm * Qmᵀ = 1 ∧ (∀ i, 0 ≤ d i) ∧ P = Qm * diagonal d * Qmᵀ := by
  let U := hP.isHermitian.eigenvectorUnitary
  refine ⟨U, hP.isHermitian.eigenvalues,
    by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp U.property,
    by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff.mp U.property,
    hP.eigenvalues_nonneg,
    by simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.mul_assoc] using hP.isHermitian.spectral_theorem⟩

private lemma frobeniusNorm_modeUnfold {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (A : ((j : Fin d) → Fin (n j)) → ℝ) : ‖modeUnfold k A‖ = frobeniusNorm A :=
  (sq_eq_sq₀ (norm_nonneg _) (frobeniusNorm_nonneg A)).mp
    (by rw [frobenius_norm_sq_eq_sum_sq, sq_frobeniusNorm_modeUnfold])

private lemma frobeniusNorm_multilinearContract_le_of_one_mode {d : ℕ} {r : Fin d → ℕ}
    (k : Fin d) (M : (j : Fin d) → Matrix (Fin (r j)) (Fin (r j)) ℝ)
    (hM : ∀ j : Fin d, j ≠ k → spectralNorm (M j) ≤ 1) (C : ((j : Fin d) → Fin (r j)) → ℝ) :
    frobeniusNorm (multilinearContract M C) ≤ ‖M k‖ * frobeniusNorm C := by
  refine (PaperLib.Matrix.frobeniusNorm_multilinearContract_le M C).trans
    (mul_le_mul_of_nonneg_right ?_ (frobeniusNorm_nonneg C))
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  refine (mul_le_mul
    ((PaperLib.Matrix.maxSingularValue_le_frobNorm (M k)).trans_eq
      (PaperLib.Matrix.frobNorm_eq_frobenius_norm (M k)))
    (Finset.prod_le_one₀ (fun j _ ↦ PaperLib.Matrix.maxSingularValue_nonneg _)
      fun j hj ↦ ?_)
    (Finset.prod_nonneg fun j _ ↦ PaperLib.Matrix.maxSingularValue_nonneg _)
    (norm_nonneg _)).trans_eq (mul_one _)
  rw [PaperLib.Matrix.maxSingularValue_eq_l2OpNorm, ← spectralNorm_eq_l2OpNorm]
  exact hM j (Finset.mem_erase.mp hj).1

private lemma frobeniusNorm_multilinearContract_le_of_two_modes {d : ℕ} {r : Fin d → ℕ}
    {k l : Fin d} (hkl : k ≠ l) (M : (j : Fin d) → Matrix (Fin (r j)) (Fin (r j)) ℝ)
    (hM : ∀ j : Fin d, j ≠ k → j ≠ l → spectralNorm (M j) ≤ 1)
    (C : ((j : Fin d) → Fin (r j)) → ℝ) :
    frobeniusNorm (multilinearContract M C) ≤ ‖M k‖ * ‖M l‖ * frobeniusNorm C := by
  refine (PaperLib.Matrix.frobeniusNorm_multilinearContract_le M C).trans
    (mul_le_mul_of_nonneg_right ?_ (frobeniusNorm_nonneg C))
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ l⟩), ← mul_assoc]
  refine (mul_le_mul (mul_le_mul
    ((PaperLib.Matrix.maxSingularValue_le_frobNorm (M k)).trans_eq
      (PaperLib.Matrix.frobNorm_eq_frobenius_norm (M k)))
    ((PaperLib.Matrix.maxSingularValue_le_frobNorm (M l)).trans_eq
      (PaperLib.Matrix.frobNorm_eq_frobenius_norm (M l)))
    (PaperLib.Matrix.maxSingularValue_nonneg _) (norm_nonneg _))
    (Finset.prod_le_one₀ (fun j _ ↦ PaperLib.Matrix.maxSingularValue_nonneg _)
      fun j hj ↦ ?_)
    (Finset.prod_nonneg fun j _ ↦ PaperLib.Matrix.maxSingularValue_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (mul_one _)
  rw [PaperLib.Matrix.maxSingularValue_eq_l2OpNorm, ← spectralNorm_eq_l2OpNorm]
  exact hM j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1

private def hybridFactors {d : ℕ} {n r : Fin d → ℕ}
    (U_hat V_star : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ) (s : ℕ) (k : Fin d) :
    Matrix (Fin (n k)) (Fin (r k)) ℝ :=
  if k.1 < s then V_star k else U_hat k

private lemma multilinearContract_sub_multilinearContract {d : ℕ} {n r : Fin d → ℕ}
    (U_hat V_star : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (C_star : ((k : Fin d) → Fin (r k)) → ℝ) :
    multilinearContract U_hat C_star - multilinearContract V_star C_star =
      ∑ k : Fin d, multilinearContract
        (Function.update (hybridFactors U_hat V_star k.1) k (U_hat k - V_star k)) C_star := by
  have hsub (F : (j : Fin d) → Matrix (Fin (n j)) (Fin (r j)) ℝ) (k : Fin d)
      (A B : Matrix (Fin (n k)) (Fin (r k)) ℝ) :
      multilinearContract (Function.update F k (A - B)) C_star =
        multilinearContract (Function.update F k A) C_star -
          multilinearContract (Function.update F k B) C_star := by
    ext ω; simp only [Pi.sub_apply, multilinearContract_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    have hsp (X : Matrix (Fin (n k)) (Fin (r k)) ℝ) :
        (∏ j : Fin d, Function.update F k X j (ω j) (θ j)) =
          X (ω k) (θ k) * ∏ j ∈ Finset.univ.erase k, F j (ω j) (θ j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
      exact congrArg (X (ω k) (θ k) * ·) (Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
    rw [hsp (A - B), hsp A, hsp B, Matrix.sub_apply]; ring
  have h0 : hybridFactors U_hat V_star 0 = U_hat := funext fun k ↦ by simp [hybridFactors]
  have hd : hybridFactors U_hat V_star d = V_star := funext fun k ↦ by simp [hybridFactors, k.2]
  have htele : multilinearContract U_hat C_star - multilinearContract V_star C_star =
      multilinearContract (hybridFactors U_hat V_star 0) C_star -
        multilinearContract (hybridFactors U_hat V_star d) C_star := by rw [h0, hd]
  rw [htele,
    ← Finset.sum_range_sub' (fun s ↦ multilinearContract (hybridFactors U_hat V_star s) C_star) d,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hL : Function.update (hybridFactors U_hat V_star k.1) k (U_hat k) =
      hybridFactors U_hat V_star k.1 := funext fun j ↦ by
    by_cases hjk : j = k <;> [subst hjk; skip] <;> simp_all [hybridFactors]
  have hR : Function.update (hybridFactors U_hat V_star k.1) k (V_star k) =
      hybridFactors U_hat V_star (k.1 + 1) := funext fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; simp [hybridFactors]
    · have hne : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
      simp [Function.update_of_ne hjk, hybridFactors, show (j.1 < k.1 + 1) ↔ (j.1 < k.1) by omega]
  rw [hsub, hL, hR]

private lemma isOrthonormalCols_hybridFactors {d : ℕ} {n r : Fin d → ℕ}
    {U_hat V_star : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ}
    (hU_hat : ∀ k, (U_hat k).IsOrthonormalCols)
    (hV_star : ∀ k, (V_star k).IsOrthonormalCols) (s : ℕ) (k : Fin d) :
    (hybridFactors U_hat V_star s k).IsOrthonormalCols := by
  dsimp only [hybridFactors]; split_ifs; exacts [hV_star k, hU_hat k]

private lemma frobeniusNorm_le_sqrt_rank_mul_singularValue_zero {d : ℕ} {n : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ) {r : ℕ} (k : Fin d)
    (hrank : (modeUnfold k A).rank ≤ r) :
    frobeniusNorm A ≤ Real.sqrt (r : ℝ) * (modeUnfold k A).singularValue 0 := by
  let M := modeUnfold k A
  obtain ⟨Z, hZ⟩ := exists_isTopLeftSingularBasis M (Nat.zero_le (Fintype.card (Fin (n k))))
  have hZ0 : Z * Zᵀ = 0 := by ext a b; simp [Matrix.mul_apply]
  have hres := hZ.frobenius_norm_one_sub_mul_transpose_mul_sq
  rw [hZ0, sub_zero, Matrix.one_mul] at hres
  set S := Finset.Ico 0 (min (Fintype.card (Fin (n k)))
    (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j))))
  have hfilter : ∑ j ∈ S, M.singularValue j ^ 2 =
      ∑ j ∈ S.filter (· < r), M.singularValue j ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not S (· < r)]
    have hzero : ∑ j ∈ S.filter (fun j ↦ ¬ j < r), M.singularValue j ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [singularValue_eq_zero_of_rank_le
          (hrank.trans (Nat.le_of_not_lt (Finset.mem_filter.mp hj).2)), zero_pow two_ne_zero]
    rw [hzero, add_zero]
  have hterm : ∑ j ∈ S.filter (· < r), M.singularValue j ^ 2 ≤ (r : ℝ) * M.singularValue 0 ^ 2 := by
    have hsub : S.filter (· < r) ⊆ Finset.Ico 0 r :=
      fun j hj ↦ Finset.mem_Ico.mpr ⟨Nat.zero_le j, (Finset.mem_filter.mp hj).2⟩
    have hcard : ((S.filter (· < r)).card : ℝ) ≤ r :=
      Nat.cast_le.mpr ((Finset.card_le_card hsub).trans_eq (by simp))
    refine (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (M.singularValue_nonneg j)
      (M.singularValue_antitone (Nat.zero_le j)) 2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  exact (sq_le_sq₀ (frobeniusNorm_nonneg A)
    (mul_nonneg (Real.sqrt_nonneg _) (M.singularValue_nonneg 0))).mp
    (by rw [← frobeniusNorm_modeUnfold k A, hres, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      hfilter]; exact hterm)

end PrivateHelpers

/-! ### 1. Matrix Procrustes Alignment Bounds -/

section ProcrustesAlignment

private lemma one_sub_diag_eq {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℝ) (hQr : Q * Qᵀ = 1)
    (f : Fin r → ℝ) :
    (1 : Matrix (Fin r) (Fin r) ℝ) - Q * diagonal f * Qᵀ =
      Q * diagonal (fun a ↦ 1 - f a) * Qᵀ := by
  calc (1 : Matrix (Fin r) (Fin r) ℝ) - Q * diagonal f * Qᵀ
      = Q * (1 : Matrix (Fin r) (Fin r) ℝ) * Qᵀ - Q * diagonal f * Qᵀ := by
          rw [Matrix.mul_one, hQr]
    _ = Q * ((1 : Matrix (Fin r) (Fin r) ℝ) - diagonal f) * Qᵀ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
    _ = Q * diagonal (fun a ↦ 1 - f a) * Qᵀ := by
          congr 2; ext a b; by_cases hab : a = b
          · subst hab; simp
          · simp [hab]

private lemma align_eigenvalue_le_one {m r : ℕ} {U V_star : Matrix (Fin m) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V_star.IsOrthonormalCols)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQl : Qᵀ * Q = 1) {lam : Fin r → ℝ}
    (hS_eq : V_starᵀ * U = Q * diagonal lam * Qᵀ) (a : Fin r) :
    lam a ≤ 1 := by
  by_contra hgt; push Not at hgt; let q : Fin r → ℝ := fun b ↦ Q b a
  have hq_norm : q ⬝ᵥ q = 1 := by
    simpa [dotProduct, q, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hQl a) a
  have hQTq : Qᵀ *ᵥ q = Pi.single a 1 := by
    ext c; simpa [Matrix.mulVec, dotProduct, q, Matrix.mul_apply, Matrix.one_apply,
      Pi.single_apply, eq_comm] using congrFun (congrFun hQl c) a
  have hSq : (V_starᵀ * U) *ᵥ q = lam a • q := by
    rw [hS_eq, ← mulVec_mulVec, ← mulVec_mulVec, hQTq]; ext b
    simp [Matrix.mulVec, dotProduct, q, Matrix.diagonal_apply, Pi.single_apply, mul_comm]
  have hU_norm : (U *ᵥ q) ⬝ᵥ (U *ᵥ q) = 1 := by
    rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul,
      isOrthonormalCols_iff.mp hU, vecMul_one, hq_norm]
  have hV_norm : (V_star *ᵥ q) ⬝ᵥ (V_star *ᵥ q) = 1 := by
    rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul,
      isOrthonormalCols_iff.mp hV, vecMul_one, hq_norm]
  have hUV_dot : (V_star *ᵥ q) ⬝ᵥ (U *ᵥ q) = lam a := by
    calc (V_star *ᵥ q) ⬝ᵥ (U *ᵥ q) = (q ᵥ* V_starᵀ) ⬝ᵥ (U *ᵥ q) := by rw [vecMul_transpose]
      _ = q ⬝ᵥ (V_starᵀ *ᵥ (U *ᵥ q)) := (dotProduct_mulVec q V_starᵀ (U *ᵥ q)).symm
      _ = q ⬝ᵥ ((V_starᵀ * U) *ᵥ q) := by rw [← mulVec_mulVec]
      _ = q ⬝ᵥ (lam a • q) := by rw [hSq]
      _ = lam a := by rw [dotProduct_smul, smul_eq_mul, hq_norm, mul_one]
  have hdiff_vec : ((U - V_star) *ᵥ q) ⬝ᵥ ((U - V_star) *ᵥ q) = 2 * (1 - lam a) := by
    rw [sub_mulVec, dotProduct_sub, sub_dotProduct, sub_dotProduct, hU_norm, hV_norm, hUV_dot,
      dotProduct_comm (U *ᵥ q) (V_star *ᵥ q), hUV_dot]; ring
  linarith [show 0 ≤ ((U - V_star) *ᵥ q) ⬝ᵥ ((U - V_star) *ᵥ q) from
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _]

private lemma posSemidef_align_spectral_data {m r : ℕ} {U V_star : Matrix (Fin m) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V_star.IsOrthonormalCols)
    (hpsd : (V_starᵀ * U).PosSemidef) :
    ∃ (Q : Matrix (Fin r) (Fin r) ℝ) (lam : Fin r → ℝ),
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i ≤ 1) ∧
      V_starᵀ * U = Q * diagonal lam * Qᵀ ∧
      (1 : Matrix (Fin r) (Fin r) ℝ) - V_starᵀ * U = Q * diagonal (fun a ↦ 1 - lam a) * Qᵀ ∧
      ‖U - V_star‖ ^ 2 = 2 * ∑ a : Fin r, (1 - lam a) := by
  have hS_symm : (V_starᵀ * U)ᵀ = V_starᵀ * U := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hpsd.isHermitian
  obtain ⟨Q, lam, hQl, hQr, hlam_nn, hS_eq⟩ := posSemidef_orth_diag hpsd
  have h1S : (1 : Matrix (Fin r) (Fin r) ℝ) - V_starᵀ * U =
      Q * diagonal (fun a ↦ 1 - lam a) * Qᵀ := by rw [hS_eq, one_sub_diag_eq Q hQr lam]
  have hUV : Uᵀ * V_star = V_starᵀ * U := by
    rw [← transpose_transpose V_star, ← transpose_mul, transpose_transpose]; exact hS_symm
  have htr : ‖U - V_star‖ ^ 2 = 2 * ((1 : Matrix (Fin r) (Fin r) ℝ) - V_starᵀ * U).trace := by
    rw [frobenius_norm_sq_eq_trace, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      isOrthonormalCols_iff.mp hU, isOrthonormalCols_iff.mp hV, hUV]
    simp [Matrix.trace, two_mul]; ring
  rw [h1S, Matrix.trace_mul_cycle, hQl, Matrix.one_mul, Matrix.trace_diagonal] at htr
  exact ⟨Q, lam, hQl, hQr, hlam_nn, align_eigenvalue_le_one hU hV hQl hS_eq, hS_eq, h1S, htr⟩

/-- For orthonormal-column matrices `U, V_star : Matrix (Fin m) (Fin r) ℝ` with
`(V_starᵀ * U).PosSemidef`, both `‖Uᵀ * (U - V_star)‖_F` and `‖(U - V_star)ᵀ * V_star‖_F` are
bounded by `(1 / 2) * ‖U - V_star‖_F ^ 2`. -/
theorem frobenius_norm_transpose_mul_sub_le_of_posSemidef
    {m r : ℕ} {U V_star : Matrix (Fin m) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V_star.IsOrthonormalCols)
    (hpsd : (V_starᵀ * U).PosSemidef) :
    ‖Uᵀ * (U - V_star)‖ ≤ (1 / 2 : ℝ) * ‖U - V_star‖ ^ 2 ∧
      ‖(U - V_star)ᵀ * V_star‖ ≤ (1 / 2 : ℝ) * ‖U - V_star‖ ^ 2 := by
  obtain ⟨Q, lam, hQl, _, _, hlam_le, _, h1S, hdiff_sq⟩ := posSemidef_align_spectral_data hU hV hpsd
  have hQ_orth : Q.IsOrthonormalCols := isOrthonormalCols_iff.mpr hQl
  have hnorm_1S_sq : ‖(1 : Matrix (Fin r) (Fin r) ℝ) - V_starᵀ * U‖ ^ 2 =
      ∑ a : Fin r, (1 - lam a) ^ 2 := by
    rw [h1S, hQ_orth.frobenius_norm_mul_transpose_right, hQ_orth.frobenius_norm_mul_left_eq,
      frobenius_norm_sq_eq_sum_sq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [Matrix.diagonal_apply_ne _ hba.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ a)))]; simp
  have htr_nn : 0 ≤ ∑ a : Fin r, (1 - lam a) := by have := sq_nonneg ‖U - V_star‖; linarith
  have h1S_le : ‖(1 : Matrix (Fin r) (Fin r) ℝ) - V_starᵀ * U‖ ≤
      (1 / 2 : ℝ) * ‖U - V_star‖ ^ 2 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [hnorm_1S_sq, hdiff_sq,
      show (1 / 2 : ℝ) * (2 * ∑ a : Fin r, (1 - lam a)) = ∑ a : Fin r, (1 - lam a) by ring]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun a _ ↦ sub_nonneg.mpr (hlam_le a)
  have hUV : Uᵀ * V_star = V_starᵀ * U := by
    rw [← transpose_transpose V_star, ← transpose_mul, transpose_transpose]
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hpsd.isHermitian
  exact ⟨by rwa [show Uᵀ * (U - V_star) = 1 - V_starᵀ * U by
      rw [Matrix.mul_sub, isOrthonormalCols_iff.mp hU, hUV]],
    by rwa [show (U - V_star)ᵀ * V_star = -(1 - V_starᵀ * U) by
      rw [transpose_sub, Matrix.sub_mul, isOrthonormalCols_iff.mp hV, hUV]; abel, norm_neg]⟩

/-- Subspace projection upper bound on Procrustes alignment distance: when
`R ∈ orthogonalGroup (Fin r) ℝ` makes `((U_star * R)ᵀ * U).PosSemidef`,
`‖U - U_star * R‖_F ^ 2 ≤ 2 * ‖(1 - U_star * U_starᵀ) * U‖_F ^ 2`. -/
theorem frobenius_norm_sub_sq_le_two_mul_proj_of_posSemidef
    {m r : ℕ} {U U_star : Matrix (Fin m) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hUstar : U_star.IsOrthonormalCols)
    {R : Matrix (Fin r) (Fin r) ℝ} (hR : R ∈ orthogonalGroup (Fin r) ℝ)
    (hpsd : ((U_star * R)ᵀ * U).PosSemidef) :
    ‖U - U_star * R‖ ^ 2 ≤ 2 * ‖(1 - U_star * U_starᵀ) * U‖ ^ 2 := by
  let V_star := U_star * R
  have hV : V_star.IsOrthonormalCols :=
    hUstar.mul (isOrthonormalCols_iff.mpr (transpose_mul_orth hR))
  obtain ⟨Q, lam, hQl, hQr, hlam_nn, hlam_le, hS_eq, _, hdiff_sq⟩ :=
    posSemidef_align_spectral_data hU hV hpsd
  have hS_symm : (V_starᵀ * U)ᵀ = V_starᵀ * U := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hpsd.isHermitian
  have hVV : V_star * V_starᵀ = U_star * U_starᵀ := by
    rw [transpose_mul, Matrix.mul_assoc U_star, ← Matrix.mul_assoc R, orth_mul_transpose hR,
      Matrix.one_mul]
  have hproj_sq : ‖(1 - U_star * U_starᵀ) * U‖ ^ 2 = ∑ a : Fin r, (1 - lam a ^ 2) := by
    rw [frobenius_norm_sq_eq_trace]
    have hP_symm : (1 - U_star * U_starᵀ)ᵀ = 1 - U_star * U_starᵀ := by
      simp [transpose_sub, transpose_mul]
    have hP_sq : (1 - U_star * U_starᵀ) * (1 - U_star * U_starᵀ) = 1 - U_star * U_starᵀ := by
      have hU4 : (U_star * U_starᵀ) * (U_star * U_starᵀ) = U_star * U_starᵀ :=
        (Matrix.mul_assoc _ _ _).trans (by
          rw [← Matrix.mul_assoc U_starᵀ, isOrthonormalCols_iff.mp hUstar, Matrix.one_mul])
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      simp only [Matrix.one_mul, Matrix.mul_one, hU4, sub_self, sub_zero]
    have hidem : ((1 - U_star * U_starᵀ) * U)ᵀ * ((1 - U_star * U_starᵀ) * U) =
        1 - (V_starᵀ * U)ᵀ * (V_starᵀ * U) := by
      rw [transpose_mul, Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc (1 - U_star * U_starᵀ)ᵀ,
        hP_symm, hP_sq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
        isOrthonormalCols_iff.mp hU, ← hVV]
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    have hSS_diag : (V_starᵀ * U)ᵀ * (V_starᵀ * U) = Q * diagonal (fun a ↦ lam a ^ 2) * Qᵀ := by
      rw [hS_symm, hS_eq, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, ← Matrix.mul_assoc Qᵀ, hQl,
        Matrix.one_mul, Matrix.mul_assoc Q, ← Matrix.mul_assoc (diagonal lam),
        diagonal_mul_diagonal, ← Matrix.mul_assoc]
      congr 2; ext a b; simp [Matrix.diagonal_apply, sq]
    rw [hidem, hSS_diag, one_sub_diag_eq Q hQr (fun a ↦ lam a ^ 2), Matrix.trace_mul_cycle,
      hQl, Matrix.one_mul, Matrix.trace_diagonal]
  rw [hdiff_sq, hproj_sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun a _ ↦ by nlinarith [hlam_nn a, hlam_le a]) zero_le_two

private lemma singularValue_min_mul_frobenius_le {m r : ℕ} {q : Type*} [Fintype q] [DecidableEq q]
    (hr : 1 ≤ r) (D : Matrix (Fin m) (Fin r) ℝ) (Y : Matrix (Fin r) q ℝ) :
    Y.singularValue (r - 1) * ‖D‖ ≤ ‖D * Y‖ := by
  refine (sq_le_sq₀ (mul_nonneg (singularValue_nonneg _ _) (norm_nonneg D)) (norm_nonneg _)).mp ?_
  rw [mul_pow, ← sum_rowL2Norm_sq_eq_frobenius_norm_sq D,
    ← sum_rowL2Norm_sq_eq_frobenius_norm_sq (D * Y), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let x : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (D i)
  have hmul : Yᵀ.toEuclideanLin x = WithLp.toLp 2 ((D * Y) i) := by
    ext j; simp [x, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
  have h1 := singularValue_min_mul_norm_le_norm_apply hr Yᵀ x
  rw [singularValue_transpose, (D.rowL2Norm_eq_norm_toLp i).symm, hmul,
    ← (D * Y).rowL2Norm_eq_norm_toLp i] at h1
  exact (mul_pow _ _ 2).symm.trans_le
    (pow_le_pow_left₀ (mul_nonneg (singularValue_nonneg _ _) (D.rowL2Norm_nonneg i)) h1 2)

/-- Wedin-type projection residual bound for orthonormal-column bases `U, U_star` of `A_hat, A`:
if `U_star * U_starᵀ * A = A`, `U * Uᵀ * A_hat = A_hat`, `σ_min ≤ A.singularValue (r - 1)`, and
`spectralNorm (A_hat - A) < σ_min`, then
`‖(1 - U_star * U_starᵀ) * U‖_F ≤ ‖A_hat - A‖_F / (σ_min - spectralNorm (A_hat - A))`. -/
theorem frobenius_norm_one_sub_proj_mul_le
    {m r : ℕ} {q : Type*} [Fintype q] [DecidableEq q]
    {U U_star : Matrix (Fin m) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hUstar : U_star.IsOrthonormalCols)
    {A A_hat : Matrix (Fin m) q ℝ}
    (hA : U_star * U_starᵀ * A = A) (hA_hat : U * Uᵀ * A_hat = A_hat)
    {σ_min : ℝ} (hmin : σ_min ≤ A.singularValue (r - 1))
    (hpert : spectralNorm (A_hat - A) < σ_min) :
    ‖(1 - U_star * U_starᵀ) * U‖ ≤ ‖A_hat - A‖ / (σ_min - spectralNorm (A_hat - A)) := by
  have hden_pos : 0 < σ_min - spectralNorm (A_hat - A) := sub_pos.mpr hpert
  by_cases hr0 : r = 0
  · subst hr0
    rw [show ‖(1 - U_star * U_starᵀ) * U‖ = 0 from
      sq_eq_zero_iff.mp (by rw [frobenius_norm_sq_eq_sum_sq]; simp)]
    exact div_nonneg (norm_nonneg _) hden_pos.le
  · have hprod_eq : (1 - U_star * U_starᵀ) * (A_hat - A) =
        ((1 - U_star * U_starᵀ) * U) * (Uᵀ * A_hat) := by
      calc (1 - U_star * U_starᵀ) * (A_hat - A)
          = (1 - U_star * U_starᵀ) * A_hat - (1 - U_star * U_starᵀ) * A := Matrix.mul_sub _ _ _
        _ = (1 - U_star * U_starᵀ) * (U * (Uᵀ * A_hat)) - (A - U_star * U_starᵀ * A) := by
            rw [← Matrix.mul_assoc U, hA_hat,
              Matrix.sub_mul (1 : Matrix (Fin m) (Fin m) ℝ) (U_star * U_starᵀ) A, Matrix.one_mul]
        _ = ((1 - U_star * U_starᵀ) * U) * (Uᵀ * A_hat) := by
            rw [hA, sub_self, sub_zero, Matrix.mul_assoc]
    have hsv_ge : σ_min - spectralNorm (A_hat - A) ≤ (Uᵀ * A_hat).singularValue (r - 1) := by
      rw [← hU.singularValue_mul_transpose_mul A_hat (r - 1), hA_hat]
      have hweyl := abs_singularValue_sub_le A A_hat (r - 1)
      rw [spectralNorm_sub_rev] at hweyl; linarith [(abs_le.mp hweyl).2]
    have hmul_le := singularValue_min_mul_frobenius_le (Nat.pos_of_ne_zero hr0)
      ((1 - U_star * U_starᵀ) * U) (Uᵀ * A_hat)
    rw [← hprod_eq] at hmul_le
    have hres_le : ‖(1 - U_star * U_starᵀ) * (A_hat - A)‖ ≤ ‖A_hat - A‖ :=
      (frobenius_norm_mul_le_spectralNorm_mul _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _)
          hUstar.spectralNorm_one_sub_mul_transpose_self_le_one)
    refine (le_div_iff₀ hden_pos).mpr ?_; rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hsv_ge (norm_nonneg _)).trans (hmul_le.trans hres_le)

/-- Existence of an orthogonal Procrustes alignment `R ∈ orthogonalGroup (Fin r) ℝ` for
orthonormal-column matrices `U, U_star : Matrix (Fin m) (Fin r) ℝ`. -/
theorem exists_orthogonal_procrustes_alignment
    {m r : ℕ} {U U_star : Matrix (Fin m) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hUstar : U_star.IsOrthonormalCols) :
    ∃ R ∈ orthogonalGroup (Fin r) ℝ,
      (U_star * R).IsOrthonormalCols ∧
      ((U_star * R)ᵀ * U).PosSemidef ∧
      ((U_star * R)ᵀ * U).IsSymm ∧
      ‖Uᵀ * (U - U_star * R)‖ ≤ (1 / 2 : ℝ) * ‖U - U_star * R‖ ^ 2 ∧
      ‖(U - U_star * R)ᵀ * (U_star * R)‖ ≤ (1 / 2 : ℝ) * ‖U - U_star * R‖ ^ 2 ∧
      ‖U - U_star * R‖ ^ 2 ≤ 2 * ‖(1 - U_star * U_starᵀ) * U‖ ^ 2 := by
  obtain ⟨R_u, hpsd_u, _⟩ :=
    PaperLib.Matrix.exists_unitary_posSemidef_conjTranspose_mul U U_star
  let R : Matrix (Fin r) (Fin r) ℝ := R_u; have hR : R ∈ orthogonalGroup (Fin r) ℝ := R_u.property
  have hV : (U_star * R).IsOrthonormalCols :=
    hUstar.mul (isOrthonormalCols_iff.mpr (transpose_mul_orth hR))
  have hpsd : ((U_star * R)ᵀ * U).PosSemidef := by
    simpa only [R, conjTranspose_eq_transpose_of_trivial] using hpsd_u
  have hsymm : ((U_star * R)ᵀ * U).IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      hpsd.isHermitian
  obtain ⟨h1, h2⟩ := frobenius_norm_transpose_mul_sub_le_of_posSemidef hU hV hpsd
  exact ⟨R, hR, hV, hpsd, hsymm, h1, h2,
    frobenius_norm_sub_sq_le_two_mul_proj_of_posSemidef hU hUstar hR hpsd⟩

end ProcrustesAlignment

/-! ### 2. Tucker Gauge Rotation and Core–Factor Error Lower Bound -/

section TuckerGaugeAndLowerBound

/-- Orthogonal gauge rotation of a Tucker decomposition `T` by mode-wise matrices `R k`:
rotates the core by `fun k ↦ (R k)ᵀ` and right-multiplies each mode factor by `R k`. -/
def tuckerRotate {d : ℕ} {n r : Fin d → ℕ} (T : TuckerDecomp d n r ℝ)
    (R : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ) : TuckerDecomp d n r ℝ :=
  ⟨multilinearContract (fun k ↦ (R k)ᵀ) T.core, fun k ↦ T.factors k * R k⟩

/-- Definitional expansion of `Matrix.tuckerRotate`. -/
theorem tuckerRotate_def {d : ℕ} {n r : Fin d → ℕ} (T : TuckerDecomp d n r ℝ)
    (R : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ) :
    tuckerRotate T R =
      ⟨multilinearContract (fun k ↦ (R k)ᵀ) T.core, fun k ↦ T.factors k * R k⟩ := by rfl

/-- Core tensor of `Matrix.tuckerRotate`. -/
@[simp, grind =]
theorem tuckerRotate_core {d : ℕ} {n r : Fin d → ℕ} (T : TuckerDecomp d n r ℝ)
    (R : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ) :
    (tuckerRotate T R).core = multilinearContract (fun k ↦ (R k)ᵀ) T.core := by rfl

/-- Mode factors of `Matrix.tuckerRotate`. -/
@[simp, grind =]
theorem tuckerRotate_factors {d : ℕ} {n r : Fin d → ℕ} (T : TuckerDecomp d n r ℝ)
    (R : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ) (k : Fin d) :
    (tuckerRotate T R).factors k = T.factors k * R k := by rfl

/-- Gauge invariance of `TuckerDecomp.eval` under mode-wise orthogonal group rotations. -/
theorem eval_tuckerRotate {d : ℕ} {n r : Fin d → ℕ} (T : TuckerDecomp d n r ℝ)
    {R : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ}
    (hR : ∀ k : Fin d, R k ∈ orthogonalGroup (Fin (r k)) ℝ) :
    (tuckerRotate T R).eval = T.eval := by
  rw [TuckerDecomp.eval_def, tuckerRotate_core, multilinearContract_multilinearContract,
    TuckerDecomp.eval_def]
  congr 1; funext k
  rw [tuckerRotate_factors, Matrix.mul_assoc, orth_mul_transpose (hR k), Matrix.mul_one]

/-- Orthogonality preservation of `Matrix.tuckerRotate` under orthogonal group rotations. -/
theorem isOrthogonal_tuckerRotate {d : ℕ} {n r : Fin d → ℕ} {T : TuckerDecomp d n r ℝ}
    (hT : T.IsOrthogonal) {R : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ}
    (hR : ∀ k : Fin d, R k ∈ orthogonalGroup (Fin (r k)) ℝ) :
    (tuckerRotate T R).IsOrthogonal := fun k ↦
  (hT k).mul (isOrthonormalCols_iff.mpr (transpose_mul_orth (hR k)))

private lemma pos_rank_of_singularValue_pos {d : ℕ} {n r : Fin d → ℕ}
    {T_star : TuckerDecomp d n r ℝ} {σ_min : ℝ} (hσmin : 0 < σ_min)
    (hmin : ∀ k : Fin d, σ_min ≤ (modeUnfold k T_star.eval).singularValue (r k - 1)) :
    ∀ k : Fin d, 0 < r k := fun k ↦ by
  by_contra hk0; have hr0 : r k = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp hk0)
  have hempty : IsEmpty ((j : Fin d) → Fin (r j)) := ⟨fun idx ↦ Fin.elim0 (hr0 ▸ idx k)⟩
  have heval0 : T_star.eval = 0 := funext fun ω ↦ by
    rw [TuckerDecomp.eval_apply]; exact Finset.sum_eq_zero fun idx _ ↦ False.elim (hempty.false idx)
  have hunfold0 : modeUnfold k T_star.eval = 0 := by ext i rest; simp [modeUnfold_apply, heval0]
  have hsv := hmin k; rw [hunfold0, singularValue_zero] at hsv; linarith

private lemma singularValue_modeUnfold_core_eq {d : ℕ} {n r : Fin d → ℕ}
    {T : TuckerDecomp d n r ℝ} (hT : T.IsOrthogonal) (k : Fin d) (m : ℕ) :
    (modeUnfold k T.core).singularValue m = (modeUnfold k T.eval).singularValue m := by
  rw [TuckerDecomp.eval_def, modeUnfold_multilinearContract,
    (IsOrthonormalCols.modeKronOp fun j : {j : Fin d // j ≠ k} ↦
      hT j.1).singularValue_mul_transpose_right,
    (hT k).singularValue_mul_left]

private lemma frobeniusNorm_core_le_sqrt_sup_mul {d : ℕ} (hd : 0 < d) {n r : Fin d → ℕ}
    {T : TuckerDecomp d n r ℝ} (hT : T.IsOrthogonal) {σ_max : ℝ}
    (hmax : ∀ k : Fin d, (modeUnfold k T.eval).singularValue 0 ≤ σ_max) :
    frobeniusNorm T.core ≤ Real.sqrt ((Finset.univ.sup r : ℕ) : ℝ) * σ_max := by
  let k₀ : Fin d := ⟨0, hd⟩
  have h1 := frobeniusNorm_le_sqrt_rank_mul_singularValue_zero T.eval k₀
    (T.rank_modeUnfold_eval_le k₀)
  rw [T.frobeniusNorm_eval_eq_frobeniusNorm_core hT] at h1
  exact h1.trans (mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr
    (Finset.le_sup (f := r) (Finset.mem_univ k₀)))) (hmax k₀)
    (singularValue_nonneg _ _) (Real.sqrt_nonneg _))

private lemma tucker_factor_diff_norm_sq_le {d : ℕ} {n r : Fin d → ℕ}
    {T_hat T_star : TuckerDecomp d n r ℝ}
    (hT_hat : T_hat.IsOrthogonal) (hT_star : T_star.IsOrthogonal)
    {R : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ}
    (hR : ∀ k : Fin d, R k ∈ orthogonalGroup (Fin (r k)) ℝ)
    (hpsd : ∀ k : Fin d, ((T_star.factors k * R k)ᵀ * T_hat.factors k).PosSemidef)
    {σ_min : ℝ} (hσmin : 0 < σ_min)
    (hmin : ∀ k : Fin d, σ_min ≤ (modeUnfold k T_star.eval).singularValue (r k - 1))
    (hclose_half : frobeniusNorm (T_hat.eval - T_star.eval) ≤ σ_min / 2) (k : Fin d) :
    ‖T_hat.factors k - T_star.factors k * R k‖ ^ 2 ≤
      8 * frobeniusNorm (T_hat.eval - T_star.eval) ^ 2 / σ_min ^ 2 := by
  have hpro := frobenius_norm_sub_sq_le_two_mul_proj_of_posSemidef
    (hT_hat k) (hT_star k) (hR k) (hpsd k)
  have hproj_id (T : TuckerDecomp d n r ℝ) (hT : T.IsOrthogonal) :
      T.factors k * (T.factors k)ᵀ * modeUnfold k T.eval = modeUnfold k T.eval := by
    rw [TuckerDecomp.eval_def, modeUnfold_multilinearContract, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.mul_assoc (T.factors k),
      isOrthonormalCols_iff.mp (hT k), Matrix.mul_one]
  have hdiff : modeUnfold k T_hat.eval - modeUnfold k T_star.eval =
      modeUnfold k (T_hat.eval - T_star.eval) := by
    ext i rest; simp only [Matrix.sub_apply, modeUnfold_apply, Pi.sub_apply]
  have hspec_le : spectralNorm (modeUnfold k T_hat.eval - modeUnfold k T_star.eval) ≤
      frobeniusNorm (T_hat.eval - T_star.eval) := by
    rw [hdiff]; exact (spectralNorm_le_frobenius_norm _).trans_eq (frobeniusNorm_modeUnfold k _)
  have hden_ge : σ_min / 2 ≤
      σ_min - spectralNorm (modeUnfold k T_hat.eval - modeUnfold k T_star.eval) := by
    linarith [hspec_le.trans hclose_half]
  have hproj := frobenius_norm_one_sub_proj_mul_le (hT_hat k) (hT_star k)
    (hproj_id T_star hT_star) (hproj_id T_hat hT_hat)
    (hmin k) (hspec_le.trans_lt (hclose_half.trans_lt (half_lt_self hσmin)))
  have hproj_le : ‖(1 - T_star.factors k * (T_star.factors k)ᵀ) * T_hat.factors k‖ ≤
      2 * frobeniusNorm (T_hat.eval - T_star.eval) / σ_min := by
    refine hproj.trans ?_; rw [hdiff, frobeniusNorm_modeUnfold k]
    exact (div_le_div_of_nonneg_left (frobeniusNorm_nonneg _) (half_pos hσmin) hden_ge).trans_eq
      (by ring)
  calc ‖T_hat.factors k - T_star.factors k * R k‖ ^ 2
      ≤ 2 * ‖(1 - T_star.factors k * (T_star.factors k)ᵀ) * T_hat.factors k‖ ^ 2 := hpro
    _ ≤ 2 * (2 * frobeniusNorm (T_hat.eval - T_star.eval) / σ_min) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hproj_le 2) zero_le_two
    _ = 8 * frobeniusNorm (T_hat.eval - T_star.eval) ^ 2 / σ_min ^ 2 := by ring

private lemma tucker_mode_diff_norm_sq_ge {d : ℕ} {n r : Fin d → ℕ}
    {U_hat V_star : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ}
    (hU_hat : ∀ k, (U_hat k).IsOrthonormalCols) (hV_star : ∀ k, (V_star k).IsOrthonormalCols)
    (C_star : ((k : Fin d) → Fin (r k)) → ℝ) {σ_min : ℝ} (hσmin : 0 < σ_min)
    (hmin : ∀ k : Fin d, σ_min ≤ (modeUnfold k C_star).singularValue (r k - 1)) (k : Fin d) :
    σ_min ^ 2 * ‖U_hat k - V_star k‖ ^ 2 ≤
      frobeniusNorm (multilinearContract
        (Function.update (hybridFactors U_hat V_star k.1) k (U_hat k - V_star k)) C_star) ^ 2 := by
  have hQ_orth : (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦
      hybridFactors U_hat V_star k.1 j.1)).IsOrthonormalCols :=
    IsOrthonormalCols.modeKronOp fun j ↦ isOrthonormalCols_hybridFactors hU_hat hV_star k.1 j.1
  have hunfold : modeUnfold k (multilinearContract
      (Function.update (hybridFactors U_hat V_star k.1) k (U_hat k - V_star k)) C_star) =
      ((U_hat k - V_star k) * modeUnfold k C_star) *
        (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ hybridFactors U_hat V_star k.1 j.1))ᵀ := by
    rw [modeUnfold_multilinearContract, Function.update_self]
    refine congrArg (fun M ↦ ((U_hat k - V_star k) * modeUnfold k C_star) * Mᵀ) ?_
    ext a b; simp only [modeKronOp_apply]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Function.update_of_ne j.2]
  have hnorm : frobeniusNorm (multilinearContract
      (Function.update (hybridFactors U_hat V_star k.1) k (U_hat k - V_star k)) C_star) ^ 2 =
      ‖(U_hat k - V_star k) * modeUnfold k C_star‖ ^ 2 := by
    rw [← frobeniusNorm_modeUnfold k, hunfold, hQ_orth.frobenius_norm_mul_transpose_right]
  by_cases hr0 : r k = 0
  · have h0 : U_hat k - V_star k = 0 := by ext i j; exact Fin.elim0 (hr0 ▸ j)
    rw [h0, norm_zero, show σ_min ^ 2 * 0 ^ 2 = 0 by ring]; exact sq_nonneg _
  · have h1 := singularValue_min_mul_frobenius_le (Nat.pos_of_ne_zero hr0)
      (U_hat k - V_star k) (modeUnfold k C_star)
    have h2 := (mul_le_mul_of_nonneg_right (hmin k) (norm_nonneg _)).trans h1
    exact (mul_pow _ _ 2).symm.trans_le
      ((pow_le_pow_left₀ (mul_nonneg hσmin.le (norm_nonneg _)) h2 2).trans_eq hnorm.symm)

private lemma sq_frobeniusNorm_add_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : ι → Type*} [∀ k, Fintype (Θ k)] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (E₀ : ((k : ι) → Θ k) → ℝ) (E : κ → ((k : ι) → Θ k) → ℝ) :
    frobeniusNorm (E₀ + ∑ k : κ, E k) ^ 2 =
      frobeniusNorm E₀ ^ 2 + ∑ k : κ, frobeniusNorm (E k) ^ 2 +
        2 * ∑ k : κ, frobeniusInner E₀ (E k) +
        ∑ k : κ, ∑ l ∈ Finset.univ.erase k, frobeniusInner (E k) (E l) := by
  rw [sq_frobeniusNorm, frobeniusInner_add_left, frobeniusInner_add_right,
    frobeniusInner_add_right, frobeniusInner_sum_right, ← sq_frobeniusNorm]
  simp_rw [frobeniusInner_sum_left Finset.univ E, frobeniusInner_comm (E _) E₀]
  have hdiag : ∑ k : κ, frobeniusInner (E k) (∑ l : κ, E l) =
      ∑ k : κ, frobeniusNorm (E k) ^ 2 +
        ∑ k : κ, ∑ l ∈ Finset.univ.erase k, frobeniusInner (E k) (E l) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [frobeniusInner_sum_right, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      sq_frobeniusNorm]
  rw [hdiag]; ring

private lemma tucker_cross_core_factor_le {d : ℕ} {n r : Fin d → ℕ}
    {U_hat V_star : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ}
    (hU_hat : ∀ k, (U_hat k).IsOrthonormalCols) (hV_star : ∀ k, (V_star k).IsOrthonormalCols)
    (hpsd : ∀ k : Fin d, ((V_star k)ᵀ * U_hat k).PosSemidef)
    (ΔC C_star : ((k : Fin d) → Fin (r k)) → ℝ) {M_star : ℝ}
    (hC_star : frobeniusNorm C_star ≤ M_star) (k : Fin d) :
    |frobeniusInner (multilinearContract U_hat ΔC)
        (multilinearContract
          (Function.update (hybridFactors U_hat V_star k.1) k (U_hat k - V_star k)) C_star)| ≤
      (1 / 2 : ℝ) * frobeniusNorm ΔC * ‖U_hat k - V_star k‖ ^ 2 * M_star := by
  have hinner : frobeniusInner (multilinearContract U_hat ΔC)
      (multilinearContract
        (Function.update (hybridFactors U_hat V_star k.1) k (U_hat k - V_star k)) C_star) =
      frobeniusInner ΔC (multilinearContract
        (fun j ↦ (U_hat j)ᵀ *
          Function.update (hybridFactors U_hat V_star k.1) k (U_hat k - V_star k) j) C_star) := by
    rw [frobeniusInner_multilinearContract_left, multilinearContract_multilinearContract]
  have hM_spec : ∀ j : Fin d, j ≠ k → spectralNorm ((U_hat j)ᵀ *
      Function.update (hybridFactors U_hat V_star k.1) k (U_hat k - V_star k) j) ≤ 1 :=
    fun j hjk ↦ by
      rw [Function.update_of_ne hjk]
      refine (spectralNorm_mul_le _ _).trans ?_; rw [spectralNorm_transpose]
      exact (mul_le_mul (hU_hat j).spectralNorm_le_one
        (isOrthonormalCols_hybridFactors hU_hat hV_star k.1 j).spectralNorm_le_one
        (spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hcon := frobeniusNorm_multilinearContract_le_of_one_mode k _ hM_spec C_star
  simp only [Function.update_self] at hcon
  have hpro := (frobenius_norm_transpose_mul_sub_le_of_posSemidef (hU_hat k) (hV_star k) (hpsd k)).1
  rw [hinner]
  exact (abs_frobeniusInner_le_mul_frobeniusNorm _ _).trans
    ((mul_le_mul_of_nonneg_left hcon (frobeniusNorm_nonneg ΔC)).trans
      ((mul_le_mul_of_nonneg_left
        (mul_le_mul hpro hC_star (frobeniusNorm_nonneg _) (by positivity))
        (frobeniusNorm_nonneg ΔC)).trans_eq (by ring)))

private lemma tucker_cross_factor_factor_le {d : ℕ} {n r : Fin d → ℕ}
    {U_hat V_star : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ}
    (hU_hat : ∀ k, (U_hat k).IsOrthonormalCols) (hV_star : ∀ k, (V_star k).IsOrthonormalCols)
    (hpsd : ∀ k : Fin d, ((V_star k)ᵀ * U_hat k).PosSemidef)
    (C_star : ((k : Fin d) → Fin (r k)) → ℝ) {M_star : ℝ} (hM_pos : 0 < M_star)
    (hC_star : frobeniusNorm C_star ≤ M_star) {k l : Fin d} (hne : k ≠ l) :
    |frobeniusInner
        (multilinearContract
          (Function.update (hybridFactors U_hat V_star k.1) k (U_hat k - V_star k)) C_star)
        (multilinearContract
          (Function.update (hybridFactors U_hat V_star l.1) l (U_hat l - V_star l)) C_star)| ≤
      (1 / 4 : ℝ) * M_star ^ 2 * ‖U_hat k - V_star k‖ ^ 2 * ‖U_hat l - V_star l‖ ^ 2 := by
  suffices hlt : ∀ {a b : Fin d}, a < b →
      |frobeniusInner
          (multilinearContract
            (Function.update (hybridFactors U_hat V_star a.1) a (U_hat a - V_star a)) C_star)
          (multilinearContract
            (Function.update (hybridFactors U_hat V_star b.1) b (U_hat b - V_star b)) C_star)| ≤
        (1 / 4 : ℝ) * M_star ^ 2 * ‖U_hat a - V_star a‖ ^ 2 * ‖U_hat b - V_star b‖ ^ 2 by
    rcases lt_trichotomy k l with h | h | h
    · exact hlt h
    · exact False.elim (hne h)
    · rw [frobeniusInner_comm]; exact (hlt h).trans_eq (by ring)
  intro a b hab
  have hinner : frobeniusInner
      (multilinearContract
        (Function.update (hybridFactors U_hat V_star a.1) a (U_hat a - V_star a)) C_star)
      (multilinearContract
        (Function.update (hybridFactors U_hat V_star b.1) b (U_hat b - V_star b)) C_star) =
      frobeniusInner C_star (multilinearContract
        (fun j ↦ (Function.update (hybridFactors U_hat V_star a.1) a (U_hat a - V_star a) j)ᵀ *
          Function.update (hybridFactors U_hat V_star b.1) b (U_hat b - V_star b) j) C_star) := by
    rw [frobeniusInner_multilinearContract_left, multilinearContract_multilinearContract]
  have hM_spec : ∀ j : Fin d, j ≠ a → j ≠ b → spectralNorm
      ((Function.update (hybridFactors U_hat V_star a.1) a (U_hat a - V_star a) j)ᵀ *
        Function.update (hybridFactors U_hat V_star b.1) b (U_hat b - V_star b) j) ≤ 1 :=
    fun j hja hjb ↦ by
      rw [Function.update_of_ne hja, Function.update_of_ne hjb]
      refine (spectralNorm_mul_le _ _).trans ?_; rw [spectralNorm_transpose]
      exact (mul_le_mul (isOrthonormalCols_hybridFactors hU_hat hV_star a.1 j).spectralNorm_le_one
        (isOrthonormalCols_hybridFactors hU_hat hV_star b.1 j).spectralNorm_le_one
        (spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hcon := frobeniusNorm_multilinearContract_le_of_two_modes hab.ne _ hM_spec C_star
  have ha_eq : (Function.update (hybridFactors U_hat V_star a.1) a (U_hat a - V_star a) a)ᵀ *
      Function.update (hybridFactors U_hat V_star b.1) b (U_hat b - V_star b) a =
      (U_hat a - V_star a)ᵀ * V_star a := by
    rw [Function.update_self, Function.update_of_ne hab.ne]; simp [hybridFactors, hab]
  have hb_eq : (Function.update (hybridFactors U_hat V_star a.1) a (U_hat a - V_star a) b)ᵀ *
      Function.update (hybridFactors U_hat V_star b.1) b (U_hat b - V_star b) b =
      (U_hat b)ᵀ * (U_hat b - V_star b) := by
    rw [Function.update_of_ne hab.ne.symm, Function.update_self]
    simp [hybridFactors, Nat.not_lt.mpr hab.le]
  rw [ha_eq, hb_eq] at hcon
  have hpa := (frobenius_norm_transpose_mul_sub_le_of_posSemidef (hU_hat a) (hV_star a) (hpsd a)).2
  have hpb := (frobenius_norm_transpose_mul_sub_le_of_posSemidef (hU_hat b) (hV_star b) (hpsd b)).1
  rw [hinner]
  exact (abs_frobeniusInner_le_mul_frobeniusNorm _ _).trans
    ((mul_le_mul_of_nonneg_left hcon (frobeniusNorm_nonneg C_star)).trans
      ((mul_le_mul hC_star (mul_le_mul (mul_le_mul hpa hpb (norm_nonneg _) (by positivity))
        hC_star (frobeniusNorm_nonneg _) (by positivity))
        (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (frobeniusNorm_nonneg C_star))
        hM_pos.le).trans_eq (by ring)))

/-- Explicit-rotation core and factor error lower bound: when `R k ∈ orthogonalGroup (Fin (r k)) ℝ`
aligns `V_star k := T_star.factors k * R k` with `T_hat.factors k` so that
`((V_star k)ᵀ * T_hat.factors k).PosSemidef`,
`(1 / 2) * ‖T_hat.core - (tuckerRotate T_star R).core‖_F ^ 2 +
  (1 / 2) * σ_min ^ 2 * ∑ k, ‖T_hat.factors k - (tuckerRotate T_star R).factors k‖_F ^ 2 ≤
  ‖T_hat.eval - T_star.eval‖_F ^ 2`. -/
theorem tuckerRotate_core_factor_sq_le_of_posSemidef
    {d : ℕ} (hd : 0 < d) {n r : Fin d → ℕ}
    {T_hat T_star : TuckerDecomp d n r ℝ}
    (hT_hat : T_hat.IsOrthogonal) (hT_star : T_star.IsOrthogonal)
    {R : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ}
    (hR : ∀ k : Fin d, R k ∈ orthogonalGroup (Fin (r k)) ℝ)
    (hpsd : ∀ k : Fin d, ((T_star.factors k * R k)ᵀ * T_hat.factors k).PosSemidef)
    {σ_min σ_max : ℝ} (hσmin : 0 < σ_min)
    (hmin : ∀ k : Fin d, σ_min ≤ (modeUnfold k T_star.eval).singularValue (r k - 1))
    (hmax : ∀ k : Fin d, (modeUnfold k T_star.eval).singularValue 0 ≤ σ_max)
    (hclose : frobeniusNorm (T_hat.eval - T_star.eval) ≤
      σ_min / (16 * (d : ℝ) * Real.sqrt ((Finset.univ.sup r : ℕ) : ℝ) * (σ_max / σ_min))) :
    (1 / 2 : ℝ) * frobeniusNorm (T_hat.core - (tuckerRotate T_star R).core) ^ 2 +
      (1 / 2 : ℝ) * σ_min ^ 2 *
        ∑ k : Fin d, ‖T_hat.factors k - (tuckerRotate T_star R).factors k‖ ^ 2 ≤
      frobeniusNorm (T_hat.eval - T_star.eval) ^ 2 := by
  let T_rot := tuckerRotate T_star R
  have hT_rot : T_rot.IsOrthogonal := isOrthogonal_tuckerRotate hT_star hR
  have heval_rot : T_rot.eval = T_star.eval := eval_tuckerRotate T_star hR
  let U_hat := T_hat.factors; let V_star := T_rot.factors; let ΔC := T_hat.core - T_rot.core
  let ΔU : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ := fun k ↦ U_hat k - V_star k
  have hr_pos := pos_rank_of_singularValue_pos hσmin hmin
  have hσ_le : σ_min ≤ σ_max :=
    (hmin ⟨0, hd⟩).trans ((singularValue_antitone _ (Nat.zero_le _)).trans (hmax ⟨0, hd⟩))
  have hσmax_pos : 0 < σ_max := lt_of_lt_of_le hσmin hσ_le
  have hRmax_ge : (1 : ℝ) ≤ Real.sqrt ((Finset.univ.sup r : ℕ) : ℝ) :=
    Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (lt_of_lt_of_le (hr_pos ⟨0, hd⟩)
      (Finset.le_sup (f := r) (Finset.mem_univ (⟨0, hd⟩ : Fin d)))))
  let M_star := Real.sqrt ((Finset.univ.sup r : ℕ) : ℝ) * σ_max
  have hM_star_pos : 0 < M_star := mul_pos (lt_of_lt_of_le zero_lt_one hRmax_ge) hσmax_pos
  have hC_star_norm : frobeniusNorm T_rot.core ≤ M_star :=
    frobeniusNorm_core_le_sqrt_sup_mul hd hT_rot (fun k ↦ by simpa only [heval_rot] using hmax k)
  let e := frobeniusNorm (T_hat.eval - T_star.eval)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hRmax_pos : 0 < Real.sqrt ((Finset.univ.sup r : ℕ) : ℝ) :=
    lt_of_lt_of_le zero_lt_one hRmax_ge
  have he_le_M : e ≤ σ_min ^ 2 / (16 * (d : ℝ) * M_star) := by
    refine hclose.trans_eq ?_; dsimp only [M_star]
    field_simp [hσmin.ne', hσmax_pos.ne', hd_pos.ne', hRmax_pos.ne']
  have he_half : e ≤ σ_min / 2 := by
    have h1 : σ_min ≤ M_star :=
      (one_mul σ_min).symm.trans_le (mul_le_mul hRmax_ge hσ_le hσmin.le (Real.sqrt_nonneg _))
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    exact he_le_M.trans ((div_le_div_of_nonneg_left (sq_nonneg σ_min) (by positivity)
      (show 2 * σ_min ≤ 16 * (d : ℝ) * M_star by nlinarith)).trans_eq
      (by field_simp [hσmin.ne']))
  let E₀ : ((k : Fin d) → Fin (n k)) → ℝ := multilinearContract U_hat ΔC
  let E : Fin d → ((k : Fin d) → Fin (n k)) → ℝ := fun k ↦
    multilinearContract (Function.update (hybridFactors U_hat V_star k.1) k (ΔU k)) T_rot.core
  have hsplit_eval : T_hat.eval - T_star.eval = E₀ + ∑ k : Fin d, E k := by
    rw [← heval_rot, TuckerDecomp.eval_def, TuckerDecomp.eval_def,
      show multilinearContract U_hat T_hat.core - multilinearContract V_star T_rot.core =
        (multilinearContract U_hat T_hat.core - multilinearContract U_hat T_rot.core) +
          (multilinearContract U_hat T_rot.core - multilinearContract V_star T_rot.core) by abel,
      ← multilinearContract_sub, multilinearContract_sub_multilinearContract]
  have hE₀_norm : frobeniusNorm E₀ ^ 2 = frobeniusNorm ΔC ^ 2 :=
    congrArg (· ^ 2) (frobeniusNorm_multilinearContract_of_isOrthonormalCols hT_hat ΔC)
  have hEk_lb : ∀ k : Fin d, σ_min ^ 2 * ‖ΔU k‖ ^ 2 ≤ frobeniusNorm (E k) ^ 2 := fun k ↦
    tucker_mode_diff_norm_sq_ge hT_hat hT_rot T_rot.core hσmin
      (fun j ↦ by rw [singularValue_modeUnfold_core_eq hT_rot j, heval_rot]; exact hmin j) k
  let S_U := ∑ k : Fin d, ‖ΔU k‖ ^ 2
  have hS_U_nn : 0 ≤ S_U := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hMS_le : M_star ^ 2 * S_U ≤ (1 / 4 : ℝ) * σ_min ^ 2 := by
    have hsum_le : S_U ≤ (d : ℝ) * (8 * e ^ 2 / σ_min ^ 2) :=
      (Finset.sum_le_sum fun k _ ↦ tucker_factor_diff_norm_sq_le hT_hat hT_star hR hpsd
        hσmin hmin he_half k).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hMe : M_star * e ≤ σ_min ^ 2 / (16 * (d : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      calc (M_star * e) * (16 * (d : ℝ)) = e * (16 * (d : ℝ) * M_star) := by ring
        _ ≤ σ_min ^ 2 := (le_div_iff₀ (by positivity)).mp he_le_M
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    have h1 : (1 / (32 * (d : ℝ))) ≤ (1 / 4 : ℝ) := by gcongr; linarith [hd1]
    calc M_star ^ 2 * S_U ≤ M_star ^ 2 * ((d : ℝ) * (8 * e ^ 2 / σ_min ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg M_star)
      _ = 8 * (d : ℝ) * (M_star * e) ^ 2 / σ_min ^ 2 := by ring
      _ ≤ 8 * (d : ℝ) * (σ_min ^ 2 / (16 * (d : ℝ))) ^ 2 / σ_min ^ 2 := by
          have he_nn : 0 ≤ e := frobeniusNorm_nonneg _
          gcongr
      _ = (1 / (32 * (d : ℝ))) * σ_min ^ 2 := by field_simp [hd_pos.ne', hσmin.ne']; norm_num
      _ ≤ (1 / 4 : ℝ) * σ_min ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg σ_min)
  have hS_U_sq : M_star ^ 2 * S_U ^ 2 ≤ (1 / 4 : ℝ) * σ_min ^ 2 * S_U :=
    (show M_star ^ 2 * S_U ^ 2 = (M_star ^ 2 * S_U) * S_U by ring).trans_le
      ((mul_le_mul_of_nonneg_right hMS_le hS_U_nn).trans_eq (by ring))
  have hsum_cross0 : -((1 / 2 : ℝ) * frobeniusNorm ΔC ^ 2 + (1 / 8 : ℝ) * σ_min ^ 2 * S_U) ≤
      2 * ∑ k : Fin d, frobeniusInner E₀ (E k) := by
    have habs : |∑ k : Fin d, frobeniusInner E₀ (E k)| ≤
        (1 / 2 : ℝ) * frobeniusNorm ΔC * M_star * S_U :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦
        tucker_cross_core_factor_le hT_hat hT_rot hpsd ΔC T_rot.core hC_star_norm k).trans_eq
        (by rw [← Finset.sum_mul, ← Finset.mul_sum]; ring))
    have hlow := (abs_le.mp habs).1; have hsq : 0 ≤ (frobeniusNorm ΔC - M_star * S_U) ^ 2 :=
      sq_nonneg _
    nlinarith
  have hsum_cross_kl : -((1 / 8 : ℝ) * σ_min ^ 2 * S_U) ≤
      ∑ k : Fin d, ∑ l ∈ Finset.univ.erase k, frobeniusInner (E k) (E l) := by
    have hsum_eq : ∑ k : Fin d, ∑ l : Fin d,
        (1 / 4 : ℝ) * M_star ^ 2 * ‖ΔU k‖ ^ 2 * ‖ΔU l‖ ^ 2 =
        (1 / 4 : ℝ) * M_star ^ 2 * S_U ^ 2 := by
      simp_rw [mul_assoc ((1 / 4 : ℝ) * M_star ^ 2), ← Finset.mul_sum, ← Finset.sum_mul]
      dsimp only [S_U]; ring
    have habs : |∑ k : Fin d, ∑ l ∈ Finset.univ.erase k, frobeniusInner (E k) (E l)| ≤
        (1 / 4 : ℝ) * M_star ^ 2 * S_U ^ 2 :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l hl ↦
            tucker_cross_factor_factor_le hT_hat hT_rot hpsd T_rot.core hM_star_pos hC_star_norm
              (Finset.mem_erase.mp hl).1.symm).trans
            ((Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.erase_subset k Finset.univ) fun _ _ _ ↦ by positivity).trans_eq hsum_eq)))
    have hquarter : (1 / 4 : ℝ) * M_star ^ 2 * S_U ^ 2 ≤ (1 / 8 : ℝ) * σ_min ^ 2 * S_U :=
      (show (1 / 4 : ℝ) * M_star ^ 2 * S_U ^ 2 =
          (1 / 4 : ℝ) * (M_star ^ 2 * S_U ^ 2) by ring).trans_le
        ((mul_le_mul_of_nonneg_left hS_U_sq (by positivity)).trans
          (by linarith [mul_nonneg (sq_nonneg σ_min) hS_U_nn]))
    exact (neg_le_neg hquarter).trans (abs_le.mp habs).1
  have hexpand := congrArg (· ^ 2) (congrArg frobeniusNorm hsplit_eval)
  rw [sq_frobeniusNorm_add_sum, hE₀_norm] at hexpand
  have hsum_Ek_lb : σ_min ^ 2 * S_U ≤ ∑ k : Fin d, frobeniusNorm (E k) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hEk_lb k
  calc (1 / 2 : ℝ) * frobeniusNorm ΔC ^ 2 + (1 / 2 : ℝ) * σ_min ^ 2 * S_U
      ≤ frobeniusNorm ΔC ^ 2 + σ_min ^ 2 * S_U +
          (-((1 / 2 : ℝ) * frobeniusNorm ΔC ^ 2 + (1 / 8 : ℝ) * σ_min ^ 2 * S_U)) +
          (-((1 / 8 : ℝ) * σ_min ^ 2 * S_U)) := by
        ring_nf; linarith [mul_nonneg (sq_nonneg σ_min) hS_U_nn]
    _ ≤ frobeniusNorm ΔC ^ 2 + ∑ k : Fin d, frobeniusNorm (E k) ^ 2 +
          2 * ∑ k : Fin d, frobeniusInner E₀ (E k) +
          ∑ k : Fin d, ∑ l ∈ Finset.univ.erase k, frobeniusInner (E k) (E l) :=
        add_le_add (add_le_add (add_le_add le_rfl hsum_Ek_lb) hsum_cross0) hsum_cross_kl
    _ = frobeniusNorm (T_hat.eval - T_star.eval) ^ 2 := hexpand.symm

/-- **Tucker Procrustes alignment and core–factor error lower bound**: for orthogonal Tucker
decompositions `T_hat, T_star` with mode-unfolding singular values in `[σ_min, σ_max]` (`0 < σ_min`)
and `‖T_hat.eval - T_star.eval‖_F ≤ σ_min / (16 * d * √(sup r) * (σ_max / σ_min))`, there exists
`R : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ` with `∀ k, R k ∈ orthogonalGroup (Fin (r k)) ℝ`
such that `tuckerRotate T_star R` preserves `eval` and orthogonality and satisfies
`(1 / 2) * ‖T_hat.core - (tuckerRotate T_star R).core‖_F ^ 2 +
  (1 / 2) * σ_min ^ 2 * ∑ k, ‖T_hat.factors k - (tuckerRotate T_star R).factors k‖_F ^ 2 ≤
  ‖T_hat.eval - T_star.eval‖_F ^ 2`. -/
theorem exists_tuckerRotate_core_factor_sq_le
    {d : ℕ} (hd : 0 < d) {n r : Fin d → ℕ} {T_hat T_star : TuckerDecomp d n r ℝ}
    (hT_hat : T_hat.IsOrthogonal) (hT_star : T_star.IsOrthogonal)
    {σ_min σ_max : ℝ} (hσmin : 0 < σ_min)
    (hmin : ∀ k : Fin d, σ_min ≤ (modeUnfold k T_star.eval).singularValue (r k - 1))
    (hmax : ∀ k : Fin d, (modeUnfold k T_star.eval).singularValue 0 ≤ σ_max)
    (hclose : frobeniusNorm (T_hat.eval - T_star.eval) ≤
      σ_min / (16 * (d : ℝ) * Real.sqrt ((Finset.univ.sup r : ℕ) : ℝ) * (σ_max / σ_min))) :
    ∃ R : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ,
      (∀ k, R k ∈ orthogonalGroup (Fin (r k)) ℝ) ∧
      (tuckerRotate T_star R).eval = T_star.eval ∧
      (tuckerRotate T_star R).IsOrthogonal ∧
      (1 / 2 : ℝ) * frobeniusNorm (T_hat.core - (tuckerRotate T_star R).core) ^ 2 +
        (1 / 2 : ℝ) * σ_min ^ 2 *
          ∑ k : Fin d, ‖T_hat.factors k - (tuckerRotate T_star R).factors k‖ ^ 2 ≤
        frobeniusNorm (T_hat.eval - T_star.eval) ^ 2 := by
  choose R hR _ hpsd _ using fun k : Fin d ↦
    exists_orthogonal_procrustes_alignment (hT_hat k) (hT_star k)
  exact ⟨R, hR, eval_tuckerRotate T_star hR, isOrthogonal_tuckerRotate hT_star hR,
    tuckerRotate_core_factor_sq_le_of_posSemidef hd hT_hat hT_star hR hpsd hσmin hmin hmax hclose⟩

end TuckerGaugeAndLowerBound

/-! ### 3. Concrete `Fin 2 × Fin 2` Witnesses -/

section Witnesses

/-- Positive witness for `Matrix.tuckerRotate`: sign-flipping both mode factors by `-1` on a
`2 × 2` rank-`(1, 1)` orthogonal Tucker decomposition preserves `eval` and orthogonality while
changing the factors. -/
theorem tuckerRotate_neg_one_fin_two_witness :
    let n : Fin 2 → ℕ := ![2, 2]
    let r : Fin 2 → ℕ := ![1, 1]
    let U : (k : Fin 2) → Matrix (Fin (n k)) (Fin (r k)) ℝ := fun k ↦
      (constUnitColMatrix (n k)).submatrix id (Fin.cast (by fin_cases k <;> rfl))
    let T : TuckerDecomp 2 n r ℝ := ⟨fun _ ↦ 2, U⟩
    let R : (k : Fin 2) → Matrix (Fin (r k)) (Fin (r k)) ℝ := fun _ ↦ -1
    (∀ k, R k ∈ orthogonalGroup (Fin (r k)) ℝ) ∧
      (tuckerRotate T R).eval = T.eval ∧
      (tuckerRotate T R).IsOrthogonal ∧
      (tuckerRotate T R).factors 0 ≠ T.factors 0 := by
  intro n r U T R
  have hR : ∀ k, R k ∈ orthogonalGroup (Fin (r k)) ℝ :=
    fun k ↦ by rw [mem_unitaryGroup_iff]; simp [R]
  have hT : T.IsOrthogonal :=
    fun k ↦ by fin_cases k <;> exact isOrthonormalCols_constUnitColMatrix (by decide)
  have hne : (tuckerRotate T R).factors 0 ≠ T.factors 0 := fun h ↦ by
    have h00 := congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩
    have huniv0 : (Finset.univ : Finset (Fin (r 0))) = {⟨0, by decide⟩} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun j _ ↦ Fin.eq_zero j⟩
    rw [tuckerRotate_factors, Matrix.mul_apply, huniv0, Finset.sum_singleton] at h00
    simp only [T, R, U, n, submatrix_apply, constUnitColMatrix_apply, Matrix.neg_apply,
      Matrix.one_apply, ↓reduceIte, mul_neg, mul_one, Matrix.cons_val_zero, Nat.cast_ofNat] at h00
    have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    linarith
  exact ⟨hR, eval_tuckerRotate T hR, isOrthogonal_tuckerRotate hT hR, hne⟩

/-- Non-vacuous joint-hypothesis witness for `Matrix.exists_tuckerRotate_core_factor_sq_le` on
`2 × 2` rank-`(1, 1)` tensors: `T_star` has core scalar `1`, `T_hat` has core scalar
`1 + 1 / 100`, and both share constant orthonormal factors. -/
theorem exists_tuckerAlignment_witness_fin_two :
    let n : Fin 2 → ℕ := ![2, 2]
    let r : Fin 2 → ℕ := ![1, 1]
    let U : (k : Fin 2) → Matrix (Fin (n k)) (Fin (r k)) ℝ := fun k ↦
      (constUnitColMatrix (n k)).submatrix id (Fin.cast (by fin_cases k <;> rfl))
    let T_star : TuckerDecomp 2 n r ℝ := ⟨fun _ ↦ 1, U⟩
    let T_hat : TuckerDecomp 2 n r ℝ := ⟨fun _ ↦ 1 + 1 / 100, U⟩
    T_hat ≠ T_star ∧ T_hat.eval ≠ T_star.eval ∧ T_star.eval ≠ 0 ∧
      T_hat.IsOrthogonal ∧ T_star.IsOrthogonal ∧
      (∀ k : Fin 2, 1 ≤ (modeUnfold k T_star.eval).singularValue (r k - 1)) ∧
      (∀ k : Fin 2, (modeUnfold k T_star.eval).singularValue 0 ≤ 1) ∧
      frobeniusNorm (T_hat.eval - T_star.eval) ≤
        (1 : ℝ) / (16 * (2 : ℝ) * Real.sqrt ((Finset.univ.sup r : ℕ) : ℝ) * ((1 : ℝ) / 1)) ∧
      ∃ R : (k : Fin 2) → Matrix (Fin (r k)) (Fin (r k)) ℝ,
        (∀ k, R k ∈ orthogonalGroup (Fin (r k)) ℝ) ∧
        (tuckerRotate T_star R).eval = T_star.eval ∧
        (tuckerRotate T_star R).IsOrthogonal ∧
        (1 / 2 : ℝ) * frobeniusNorm (T_hat.core - (tuckerRotate T_star R).core) ^ 2 +
          (1 / 2 : ℝ) * (1 : ℝ) ^ 2 *
            ∑ k : Fin 2, ‖T_hat.factors k - (tuckerRotate T_star R).factors k‖ ^ 2 ≤
          frobeniusNorm (T_hat.eval - T_star.eval) ^ 2 := by
  intro n r U T_star T_hat
  have hT_star : T_star.IsOrthogonal :=
    fun k ↦ by fin_cases k <;> exact isOrthonormalCols_constUnitColMatrix (by decide)
  have hT_hat : T_hat.IsOrthogonal := hT_star
  have huniq : (Finset.univ : Finset ((k : Fin 2) → Fin (r k))) =
      {fun k ↦ ⟨0, by fin_cases k <;> decide⟩} := by
    ext idx; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext k
    fin_cases k
    · exact Fin.eq_zero (idx 0)
    · exact Fin.eq_zero (idx 1)
  let idx₀ : (k : Fin 2) → Fin (r k) := fun k ↦ ⟨0, by fin_cases k <;> decide⟩
  have hcore_star : frobeniusNorm T_star.core = 1 := by
    rw [frobeniusNorm_def, frobeniusInner_def, huniq, Finset.sum_singleton]
    have h1 : T_star.core idx₀ = 1 := rfl
    rw [h1]; norm_num
  have heval_star : T_star.eval = fun _ ↦ 1 / 2 := by
    ext ω; rw [TuckerDecomp.eval_apply, huniq, Finset.sum_singleton, Fin.prod_univ_two]
    simp only [T_star, U, n, submatrix_apply, constUnitColMatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hstar_ne : T_star.eval ≠ 0 := fun h ↦ by
    have h0 := congrFun h (fun k ↦ ⟨0, by fin_cases k <;> decide⟩)
    rw [heval_star] at h0; norm_num at h0
  have hdiff_core : frobeniusNorm (T_hat.core - T_star.core) = 1 / 100 := by
    rw [frobeniusNorm_def, frobeniusInner_def, huniq, Finset.sum_singleton]
    have h1 : (T_hat.core - T_star.core) idx₀ = 1 / 100 := by
      change (1 + 1 / 100 : ℝ) - 1 = 1 / 100; ring
    rw [h1, show (1 / 100 : ℝ) * (1 / 100) = (1 / 100) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  have hdiff_eval : frobeniusNorm (T_hat.eval - T_star.eval) = 1 / 100 := by
    have heq : T_hat.eval - T_star.eval = multilinearContract U (T_hat.core - T_star.core) := by
      rw [TuckerDecomp.eval_def, TuckerDecomp.eval_def, multilinearContract_sub]
    rw [heq, frobeniusNorm_multilinearContract_of_isOrthonormalCols hT_star, hdiff_core]
  have heval_ne : T_hat.eval ≠ T_star.eval := fun h ↦ by
    rw [h, sub_self, frobeniusNorm_zero] at hdiff_eval; norm_num at hdiff_eval
  have hdecomp_ne : T_hat ≠ T_star := fun h ↦ heval_ne (congrArg TuckerDecomp.eval h)
  have hcore_sv0 : ∀ k : Fin 2, (modeUnfold k T_star.core).singularValue 0 = 1 := fun k ↦ by
    have hM_norm : ‖modeUnfold k T_star.core‖ = 1 :=
      (frobeniusNorm_modeUnfold k T_star.core).trans hcore_star
    refine le_antisymm ((singularValue_zero_eq_spectralNorm _).trans_le
      ((spectralNorm_le_frobenius_norm _).trans_eq hM_norm)) ?_
    have hrk1 : Fintype.card (Fin (r k)) = 1 := by fin_cases k <;> rfl
    have h1 := frobeniusNorm_le_sqrt_rank_mul_singularValue_zero T_star.core k
      ((rank_le_card_height (modeUnfold k T_star.core)).trans_eq hrk1)
    rwa [← frobeniusNorm_modeUnfold k T_star.core, hM_norm, Nat.cast_one, Real.sqrt_one,
      one_mul] at h1
  have hmin : ∀ k : Fin 2, 1 ≤ (modeUnfold k T_star.eval).singularValue (r k - 1) := fun k ↦ by
    have hrk : r k - 1 = 0 := by fin_cases k <;> rfl
    rw [hrk, ← singularValue_modeUnfold_core_eq hT_star k 0, hcore_sv0 k]
  have hmax : ∀ k : Fin 2, (modeUnfold k T_star.eval).singularValue 0 ≤ 1 := fun k ↦ by
    rw [← singularValue_modeUnfold_core_eq hT_star k 0, hcore_sv0 k]
  have hsup_r : Finset.univ.sup r = 1 := by
    refine le_antisymm (Finset.sup_le fun k _ ↦ by fin_cases k <;> rfl) ?_
    exact Finset.le_sup (f := r) (Finset.mem_univ (0 : Fin 2))
  have hclose : frobeniusNorm (T_hat.eval - T_star.eval) ≤
      (1 : ℝ) / (16 * (2 : ℝ) * Real.sqrt ((Finset.univ.sup r : ℕ) : ℝ) * ((1 : ℝ) / 1)) := by
    rw [hdiff_eval, hsup_r]; norm_num
  exact ⟨hdecomp_ne, heval_ne, hstar_ne, hT_hat, hT_star, hmin, hmax, hclose,
    exists_tuckerRotate_core_factor_sq_le (by decide : 0 < 2) hT_hat hT_star one_pos
      hmin hmax hclose⟩

end Witnesses

end Matrix
