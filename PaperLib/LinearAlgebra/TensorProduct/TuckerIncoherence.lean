module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.SubspaceIncoherence
public import PaperLib.LinearAlgebra.TensorProduct.TensorSpikiness
public import PaperLib.LinearAlgebra.TensorProduct.TuckerPerturbation

import PaperLib.LinearAlgebra.TensorProduct.Hosvd
import PaperLib.LinearAlgebra.TensorProduct.TuckerAlignment

/-!
# Singular-Basis Row Bounds, Trimmed HOSVD Incoherence, and Entrywise Error

Incoherence and entrywise/slice-restricted perturbation theory for orthogonal Tucker tensor
decompositions over `ℝ`:

1. **Singular-basis row-norm bound**:
   `PaperLib.Matrix.singularValue_mul_rowL2Norm_le_of_isTopLeftSingularBasis` proves the
   multiplicative rowwise bound `A.singularValue (r - 1) * U.rowL2Norm i ≤ A.rowL2Norm i` for any
   top-`r` left singular basis `U` of `A` (with compatibility alias
   `Matrix.rowL2Norm_le_div_singularValue_of_isTopLeftSingularBasis`).
2. **Spikiness-to-Tucker-incoherence realization**:
   `Matrix.exists_tuckerDecomp_hasTuckerIncoherence_of_tensorSpikiness` constructs an orthogonal
   rank-`r` Tucker decomposition of any spikiness-bounded tensor via HOSVD with incoherence at most
   `(μ₁ * (σ_max / σ_min)) ^ 2`.
3. **Trimmed HOSVD incoherence and error**:
   `PaperLib.Matrix.exists_tuckerDecomp_tensorTrim_subspaceIncoherence_le`,
   `PaperLib.Matrix.exists_tuckerDecomp_tensorTrim_hasTuckerIncoherence_of_coordSupNorm_le`, and
   `PaperLib.Matrix.frobeniusNorm_tensorTrim_sub_le_of_coordSupNorm_le` establish general
   threshold (`2 * coordSupNorm T_star ≤ ζ`) incoherence and second-order perturbation bounds for
   entrywise-trimmed HOSVD, with spikiness-based corollaries
   `Matrix.exists_tuckerDecomp_tensorTrim_hasTuckerIncoherence` and
   `Matrix.frobeniusNorm_tensorTrim_sub_le`.
4. **Entrywise and slice-sparse perturbation bounds**:
   `PaperLib.Matrix.sq_abs_sub_le_of_hasTuckerIncoherence_aligned`,
   `PaperLib.Matrix.sq_abs_sub_le_of_hasTuckerIncoherence_of_close`,
   `PaperLib.Matrix.sum_sq_abs_sub_le_of_hasTuckerIncoherence_aligned`, and
   `PaperLib.Matrix.sum_sq_abs_sub_le_of_hasTuckerIncoherence_of_close` establish sharp entrywise
   and mode-slice-sparse bounds for arbitrary Tucker incoherence `μ`, with specialized corollaries
   `Matrix.sq_abs_sub_le_of_hasTuckerIncoherence` and
   `Matrix.sq_frobeniusNorm_coordRestrict_sub_le_of_hasTuckerIncoherence`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
open PaperLib.Matrix

namespace Matrix

/-! ### 1. Singular-Basis Row-Norm Bound -/

section SingularBasisRowBound

private lemma toEuclideanLin_transpose_single
    {m n : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (i : m) :
    Aᵀ.toEuclideanLin (EuclideanSpace.single i (1 : ℝ)) = WithLp.toLp 2 (A i) := by
  ext j
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, PiLp.single_apply, WithLp.ofLp_toLp,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma mul_toEuclideanLin_eq_self
    {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma inner_toEuclideanLin_left_transpose
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- Rowwise Euclidean norm bound for a top-`r` left singular basis: when `1 ≤ r` and `U` is a
top-`r` left singular basis of `A : Matrix m n ℝ`, every row `i` satisfies
`A.singularValue (r - 1) * U.rowL2Norm i ≤ A.rowL2Norm i`. -/
theorem rowL2Norm_le_div_singularValue_of_isTopLeftSingularBasis
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {r : ℕ} (hr : 1 ≤ r)
    {U : Matrix m (Fin r) ℝ} (hU : IsTopLeftSingularBasis A r U) (i : m) :
    A.singularValue (r - 1) * U.rowL2Norm i ≤ A.rowL2Norm i := by
  let e_i : EuclideanSpace ℝ m := EuclideanSpace.single i (1 : ℝ)
  let x : EuclideanSpace ℝ m := (U * Uᵀ).toEuclideanLin e_i
  let y : EuclideanSpace ℝ m := (1 - U * Uᵀ).toEuclideanLin e_i
  have hx_eq : x = U.toEuclideanLin (Uᵀ.toEuclideanLin e_i) :=
    mul_toEuclideanLin_eq_self U Uᵀ e_i
  have hx_mem : x ∈ LinearMap.range U.toEuclideanLin := ⟨Uᵀ.toEuclideanLin e_i, hx_eq.symm⟩
  have hy_eq : y = (LinearMap.range U.toEuclideanLin)ᗮ.starProjection e_i :=
    ContinuousLinearMap.ext_iff.mp hU.1.toEuclideanLin_one_sub_mul_transpose_eq_starProjection e_i
  have hy_mem : y ∈ (LinearMap.range U.toEuclideanLin)ᗮ := by
    rw [hy_eq, Submodule.starProjection_apply]
    exact Submodule.coe_mem _
  have hxy : x + y = e_i := by
    have hsum : (U * Uᵀ) + (1 - U * Uᵀ) = (1 : Matrix m m ℝ) := add_sub_cancel _ _
    change (U * Uᵀ).toEuclideanLin e_i + (1 - U * Uᵀ).toEuclideanLin e_i = e_i
    rw [← LinearMap.add_apply, ← map_add, hsum]
    ext j
    simp [Matrix.toEuclideanLin]
  have hx_norm : ‖x‖ = U.rowL2Norm i := by
    rw [hx_eq, hU.1.norm_toEuclideanLin, toEuclideanLin_transpose_single, U.rowL2Norm_eq_norm_toLp]
  have hAe_norm : ‖Aᵀ.toEuclideanLin e_i‖ = A.rowL2Norm i := by
    rw [toEuclideanLin_transpose_single, A.rowL2Norm_eq_norm_toLp]
  have horth : ⟪Aᵀ.toEuclideanLin x, Aᵀ.toEuclideanLin y⟫_ℝ = 0 := by
    have hgram : ⟪Aᵀ.toEuclideanLin x, Aᵀ.toEuclideanLin y⟫_ℝ =
        ⟪(A * Aᵀ).toEuclideanLin x, y⟫_ℝ := by
      rw [mul_toEuclideanLin_eq_self, ← inner_toEuclideanLin_left_transpose A]
    rw [hgram]
    exact hy_mem ((A * Aᵀ).toEuclideanLin x) (hU.2.1 x hx_mem)
  have hnorm_sq : ‖Aᵀ.toEuclideanLin x‖ ^ 2 ≤ A.rowL2Norm i ^ 2 := by
    have hpyth : ‖Aᵀ.toEuclideanLin x + Aᵀ.toEuclideanLin y‖ ^ 2 =
        ‖Aᵀ.toEuclideanLin x‖ ^ 2 + ‖Aᵀ.toEuclideanLin y‖ ^ 2 := by
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    rw [← map_add, hxy, hAe_norm] at hpyth
    linarith [sq_nonneg ‖Aᵀ.toEuclideanLin y‖]
  have hnorm_le : ‖Aᵀ.toEuclideanLin x‖ ≤ A.rowL2Norm i :=
    (sq_le_sq₀ (norm_nonneg _) (A.rowL2Norm_nonneg i)).mp hnorm_sq
  have hlow := hU.2.2.1 x hx_mem
  have hr0 : r ≠ 0 := Nat.ne_of_gt hr
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hr0 h)), hx_norm] at hlow
  exact hlow.trans hnorm_le

end SingularBasisRowBound

/-! ### 2. Spikiness-to-Incoherence Realization and Trimmed HOSVD Bounds -/

section SpikinessAndTrimming

private lemma rank_eq_and_le_dim_of_sv_pos
    {d : ℕ} {n r : Fin d → ℕ} {T : ((k : Fin d) → Fin (n k)) → ℝ}
    {σ_min : ℝ} (hσmin : 0 < σ_min)
    (hr : ∀ k : Fin d, 0 < r k)
    (h_rank : ∀ k : Fin d, (modeUnfold k T).rank ≤ r k)
    (h_sv_min : ∀ k : Fin d, σ_min ≤ (modeUnfold k T).singularValue (r k - 1))
    (k : Fin d) :
    (modeUnfold k T).rank = r k ∧ r k ≤ n k := by
  have hsv_pos : 0 < (modeUnfold k T).singularValue (r k - 1) := lt_of_lt_of_le hσmin (h_sv_min k)
  have hlt : r k - 1 < (modeUnfold k T).rank := (singularValue_pos_iff _ _).mp hsv_pos
  have hrk_eq : (modeUnfold k T).rank = r k := by have := hr k; have := h_rank k; omega
  have hcard : (modeUnfold k T).rank ≤ Fintype.card (Fin (n k)) :=
    Matrix.rank_le_card_height (modeUnfold k T)
  rw [hrk_eq, Fintype.card_fin] at hcard
  exact ⟨hrk_eq, hcard⟩

private def castMinTuckerDecomp {d : ℕ} {n r : Fin d → ℕ}
    (hle : ∀ k : Fin d, r k ≤ n k)
    (T : TuckerDecomp d n (fun k ↦ min (r k) (n k)) ℝ) : TuckerDecomp d n r ℝ where
  core := castDimTensor (funext fun k ↦ Nat.min_eq_left (hle k)) T.core
  factors k := (T.factors k).submatrix id (Fin.cast (Nat.min_eq_left (hle k)).symm)

private lemma eval_castMinTuckerDecomp {d : ℕ} {n r : Fin d → ℕ}
    (hle : ∀ k : Fin d, r k ≤ n k)
    (T : TuckerDecomp d n (fun k ↦ min (r k) (n k)) ℝ) :
    (castMinTuckerDecomp hle T).eval = T.eval := by
  let e : ((k : Fin d) → Fin (r k)) ≃ ((k : Fin d) → Fin (min (r k) (n k))) :=
    Equiv.piCongrRight fun k ↦ finCongr (Nat.min_eq_left (hle k)).symm
  ext ω
  simp only [TuckerDecomp.eval_apply, castMinTuckerDecomp, Matrix.submatrix_apply, id_eq]
  refine Fintype.sum_equiv e _ _ fun idx ↦ ?_
  have hcore : castDimTensor (funext fun k ↦ Nat.min_eq_left (hle k)) T.core idx =
      T.core (e idx) := by
    rw [castDimTensor_apply]
    exact congrArg T.core (funext fun k ↦ rfl)
  rw [hcore]
  rfl

private lemma isOrthogonal_castMinTuckerDecomp {d : ℕ} {n r : Fin d → ℕ}
    (hle : ∀ k : Fin d, r k ≤ n k)
    {T : TuckerDecomp d n (fun k ↦ min (r k) (n k)) ℝ} (hT : T.IsOrthogonal) :
    (castMinTuckerDecomp hle T).IsOrthogonal := fun k ↦ by
  rw [isOrthonormalCols_iff]
  ext a b
  have hmul := congrFun (congrFun (isOrthonormalCols_iff.mp (hT k))
    (Fin.cast (Nat.min_eq_left (hle k)).symm a))
    (Fin.cast (Nat.min_eq_left (hle k)).symm b)
  simpa [castMinTuckerDecomp, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    using hmul

private lemma isTopLeftSingularBasis_submatrix_min_cast
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {r₁ r₂ : ℕ} (h : r₁ = r₂)
    {U : Matrix m (Fin r₁) ℝ} (hU : IsTopLeftSingularBasis A r₁ U) :
    IsTopLeftSingularBasis A r₂ (U.submatrix id (Fin.cast h.symm)) := by
  subst h
  simpa using hU

private lemma hosvd_eval_eq_of_rank_le {d : ℕ} {n r : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (h_rank : ∀ k : Fin d, (modeUnfold k A).rank ≤ r k) :
    (hosvd A r).eval = A := by
  have hsq := sq_frobeniusNorm_sub_hosvd_eval_le_mul_of_rank_le A h_rank
  rw [sub_self, frobeniusNorm_zero, zero_pow two_ne_zero, mul_zero] at hsq
  have hzero : frobeniusNorm (A - (hosvd A r).eval) = 0 :=
    le_antisymm (by nlinarith [frobeniusNorm_nonneg (A - (hosvd A r).eval)])
      (frobeniusNorm_nonneg _)
  exact (sub_eq_zero.mp ((frobeniusNorm_eq_zero _).mp hzero)).symm

/-- **Spikiness-to-incoherence realization**: any tensor `T_star` with mode-unfolding ranks
at most `r k` (`0 < r k`), singular values in `[σ_min, σ_max]` (`0 < σ_min`), and spikiness at
most `μ₁` admits an orthogonal rank-`r` Tucker decomposition `T` with `T.eval = T_star` and
Tucker mode incoherence at most `(μ₁ * (σ_max / σ_min)) ^ 2`. -/
theorem exists_tuckerDecomp_hasTuckerIncoherence_of_tensorSpikiness
    {d : ℕ} {n r : Fin d → ℕ} (hr : ∀ k : Fin d, 0 < r k)
    {T_star : ((k : Fin d) → Fin (n k)) → ℝ} {σ_min σ_max μ₁ : ℝ}
    (hσmin : 0 < σ_min)
    (h_rank : ∀ k : Fin d, (modeUnfold k T_star).rank ≤ r k)
    (h_sv_min : ∀ k : Fin d, σ_min ≤ (modeUnfold k T_star).singularValue (r k - 1))
    (h_sv_max : ∀ k : Fin d, (modeUnfold k T_star).singularValue 0 ≤ σ_max)
    (h_spiki : tensorSpikiness T_star ≤ μ₁) :
    ∃ T : TuckerDecomp d n r ℝ,
      T.eval = T_star ∧ HasTuckerIncoherence T ((μ₁ * (σ_max / σ_min)) ^ 2) := by
  have hle : ∀ k : Fin d, r k ≤ n k :=
    fun k ↦ (rank_eq_and_le_dim_of_sv_pos hσmin hr h_rank h_sv_min k).2
  let T : TuckerDecomp d n r ℝ := castMinTuckerDecomp hle (hosvd T_star r)
  have heval : T.eval = T_star :=
    (eval_castMinTuckerDecomp hle (hosvd T_star r)).trans
      (hosvd_eval_eq_of_rank_le T_star h_rank)
  have hT_orth : T.IsOrthogonal :=
    isOrthogonal_castMinTuckerDecomp hle (isOrthogonal_hosvd T_star r)
  refine ⟨T, heval, ?_⟩
  refine hasTuckerIncoherence_of_tensorSpikiness_le hT_orth hr hσmin ?_ ?_ ?_
  · simpa only [heval] using h_sv_min
  · simpa only [heval] using h_sv_max
  · simpa only [heval] using h_spiki

private lemma frobeniusNorm_modeUnfold_eq {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (A : ((j : Fin d) → Fin (n j)) → ℝ) :
    ‖modeUnfold k A‖ = frobeniusNorm A := by
  refine (sq_eq_sq₀ (norm_nonneg _) (frobeniusNorm_nonneg A)).mp ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    ← sq_frobeniusNorm_modeUnfold k A]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun rest _ ↦ (sq _).symm

private lemma sigma_min_le_frobeniusNorm
    {d : ℕ} (hd : 0 < d) {n r : Fin d → ℕ}
    {T_star : ((k : Fin d) → Fin (n k)) → ℝ} {σ_min : ℝ}
    (h_sv_min : ∀ k : Fin d, σ_min ≤ (modeUnfold k T_star).singularValue (r k - 1)) :
    σ_min ≤ frobeniusNorm T_star := by
  let k₀ : Fin d := ⟨0, hd⟩
  have h1 : σ_min ≤ (modeUnfold k₀ T_star).singularValue 0 :=
    (h_sv_min k₀).trans ((modeUnfold k₀ T_star).singularValue_antitone (Nat.zero_le _))
  rw [singularValue_zero_eq_spectralNorm] at h1
  exact h1.trans ((spectralNorm_le_frobenius_norm _).trans_eq
    (frobeniusNorm_modeUnfold_eq k₀ T_star))

private lemma trim_truncation_setup
    {d : ℕ} (hd : 0 < d) {n r : Fin d → ℕ}
    {T_star : ((k : Fin d) → Fin (n k)) → ℝ} {σ_min μ₁ : ℝ}
    (hσmin : 0 < σ_min)
    (h_sv_min : ∀ k : Fin d, σ_min ≤ (modeUnfold k T_star).singularValue (r k - 1))
    (h_spiki : tensorSpikiness T_star ≤ μ₁)
    {W : ((k : Fin d) → Fin (n k)) → ℝ}
    (hW : frobeniusNorm (W - T_star) ≤ σ_min / 8) :
    let ζ : ℝ :=
      (16 / 7 : ℝ) * μ₁ * frobeniusNorm W /
        Real.sqrt (Fintype.card ((k : Fin d) → Fin (n k)) : ℝ)
    T_star ≠ 0 ∧
      0 ≤ ζ ∧
      frobeniusNorm T_star ≤ (8 / 7 : ℝ) * frobeniusNorm W ∧
      frobeniusNorm W ≤ (9 / 8 : ℝ) * frobeniusNorm T_star ∧
      coordSupNorm T_star ≤ ζ / 2 ∧
      frobeniusNorm (tensorTrunc (ζ / 2) W - T_star) ≤ frobeniusNorm (W - T_star) := by
  intro ζ
  have hsig_le : σ_min ≤ frobeniusNorm T_star := sigma_min_le_frobeniusNorm hd h_sv_min
  have hfrob_pos : 0 < frobeniusNorm T_star := lt_of_lt_of_le hσmin hsig_le
  have hT_ne : T_star ≠ 0 := fun h0 ↦ by
    rw [h0, frobeniusNorm_zero] at hfrob_pos
    exact lt_irrefl 0 hfrob_pos
  have _hWT_le : frobeniusNorm (W - T_star) ≤ frobeniusNorm T_star / 8 :=
    hW.trans (div_le_div_of_nonneg_right hsig_le (by norm_num))
  have hrev : frobeniusNorm T_star - frobeniusNorm W ≤ frobeniusNorm (W - T_star) := by
    have htri := frobeniusNorm_add_le W (T_star - W)
    rw [add_sub_cancel, ← frobeniusNorm_neg (T_star - W), neg_sub] at htri
    linarith
  have hT_le_W : frobeniusNorm T_star ≤ (8 / 7 : ℝ) * frobeniusNorm W := by linarith
  have hW_le_T : frobeniusNorm W ≤ (9 / 8 : ℝ) * frobeniusNorm T_star := by
    have htri := frobeniusNorm_add_le T_star (W - T_star)
    rw [add_sub_cancel] at htri
    linarith
  have hμ_nn : 0 ≤ μ₁ := (tensorSpikiness_nonneg T_star).trans h_spiki
  have hζ_nn : 0 ≤ ζ :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hμ_nn) (frobeniusNorm_nonneg W))
      (Real.sqrt_nonneg _)
  have hsup_le : coordSupNorm T_star ≤ ζ / 2 := by
    have _hcard_pos : 0 < Fintype.card ((k : Fin d) → Fin (n k)) := by
      rw [Fintype.card_pos_iff]
      by_contra hne
      rw [not_nonempty_iff] at hne
      exact hT_ne (funext fun ω ↦ False.elim (hne.false ω))
    have hsqrt_nn : 0 ≤ Real.sqrt (Fintype.card ((k : Fin d) → Fin (n k)) : ℝ) :=
      Real.sqrt_nonneg _
    have h1 : coordSupNorm T_star ≤
        μ₁ * frobeniusNorm T_star / Real.sqrt (Fintype.card ((k : Fin d) → Fin (n k)) : ℝ) := by
      rw [coordSupNorm_le_iff (div_nonneg (mul_nonneg hμ_nn hfrob_pos.le) hsqrt_nn)]
      intro ω
      exact (abs_apply_le_tensorSpikiness_mul hT_ne ω).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h_spiki hfrob_pos.le) hsqrt_nn)
    have h2 : μ₁ * frobeniusNorm T_star /
          Real.sqrt (Fintype.card ((k : Fin d) → Fin (n k)) : ℝ) ≤ ζ / 2 := by
      have hmul : μ₁ * frobeniusNorm T_star ≤ μ₁ * ((8 / 7 : ℝ) * frobeniusNorm W) :=
        mul_le_mul_of_nonneg_left hT_le_W hμ_nn
      refine (div_le_div_of_nonneg_right hmul hsqrt_nn).trans_eq ?_
      dsimp only [ζ]
      ring
    exact h1.trans h2
  have htrunc := frobeniusNorm_tensorTrunc_sub_le (div_nonneg hζ_nn zero_le_two) W hsup_le
  exact ⟨hT_ne, hζ_nn, hT_le_W, hW_le_T, hsup_le, htrunc⟩

private lemma frobeniusNorm_eval_le_sqrt_mul_sv0
    {d : ℕ} {n : Fin d → ℕ}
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
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  exact (sq_le_sq₀ (frobeniusNorm_nonneg A)
    (mul_nonneg (Real.sqrt_nonneg _) (M.singularValue_nonneg 0))).mp
    (by rw [← frobeniusNorm_modeUnfold_eq k A, hres, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      hfilter]; exact hterm)

/-- **Trimmed HOSVD Tucker incoherence**: if `T_star` has mode-`k` unfolding ranks at most
`r k` (`0 < r k`), singular values in `[σ_min, σ_max]` (`0 < σ_min`), spikiness at most `μ₁`,
and `frobeniusNorm (W - T_star) ≤ σ_min / 8`, then with truncation level
`ζ = (16 / 7) * μ₁ * frobeniusNorm W / √(∏ k, n k)`, the rank-`r` trimmed HOSVD admits an
orthogonal Tucker realization with mode incoherence at most `(2 * μ₁ * (σ_max / σ_min)) ^ 2`. -/
theorem exists_tuckerDecomp_tensorTrim_hasTuckerIncoherence
    {d : ℕ} (hd : 0 < d) {n r : Fin d → ℕ} (hr : ∀ k : Fin d, 0 < r k)
    {T_star : ((k : Fin d) → Fin (n k)) → ℝ} {σ_min σ_max μ₁ : ℝ}
    (hσmin : 0 < σ_min)
    (h_rank : ∀ k : Fin d, (modeUnfold k T_star).rank ≤ r k)
    (h_sv_min : ∀ k : Fin d, σ_min ≤ (modeUnfold k T_star).singularValue (r k - 1))
    (h_sv_max : ∀ k : Fin d, (modeUnfold k T_star).singularValue 0 ≤ σ_max)
    (h_spiki : tensorSpikiness T_star ≤ μ₁)
    {W : ((k : Fin d) → Fin (n k)) → ℝ}
    (hW : frobeniusNorm (W - T_star) ≤ σ_min / 8) :
    let ζ : ℝ :=
      (16 / 7 : ℝ) * μ₁ * frobeniusNorm W /
        Real.sqrt (Fintype.card ((k : Fin d) → Fin (n k)) : ℝ)
    ∃ T_trim : TuckerDecomp d n r ℝ,
      T_trim.eval = tensorTrim ζ r W ∧
        HasTuckerIncoherence T_trim ((2 * μ₁ * (σ_max / σ_min)) ^ 2) := by
  intro ζ
  obtain ⟨hT_ne, hζ_nn, _, hW_le_T, _, htrunc⟩ :=
    trim_truncation_setup hd hσmin h_sv_min h_spiki hW
  let W_tr : ((k : Fin d) → Fin (n k)) → ℝ := tensorTrunc (ζ / 2) W
  have hle : ∀ k : Fin d, r k ≤ n k :=
    fun k ↦ (rank_eq_and_le_dim_of_sv_pos hσmin hr h_rank h_sv_min k).2
  let T_trim : TuckerDecomp d n r ℝ := castMinTuckerDecomp hle (hosvd W_tr r)
  have heval : T_trim.eval = tensorTrim ζ r W :=
    (eval_castMinTuckerDecomp hle (hosvd W_tr r)).trans (tensorTrim_def ζ r W).symm
  have hT_orth : T_trim.IsOrthogonal :=
    isOrthogonal_castMinTuckerDecomp hle (isOrthogonal_hosvd _ r)
  have hμ_nn : 0 ≤ μ₁ := (tensorSpikiness_nonneg T_star).trans h_spiki
  have hσmax_nn : 0 ≤ σ_max := ((modeUnfold ⟨0, hd⟩ T_star).singularValue_nonneg 0).trans
    (h_sv_max ⟨0, hd⟩)
  refine ⟨T_trim, heval, hasTuckerIncoherence_iff.mpr ⟨hT_orth, fun k ↦ ?_⟩⟩
  let M_tr := modeUnfold k W_tr
  let M_star := modeUnfold k T_star
  let U_k := T_trim.factors k
  have hU_basis : IsTopLeftSingularBasis M_tr (r k) U_k :=
    isTopLeftSingularBasis_submatrix_min_cast (Nat.min_eq_left (hle k))
      (isTopLeftSingularBasis_hosvdFactor W_tr r k)
  have hM_diff_norm : ‖M_tr - M_star‖ ≤ σ_min / 8 := by
    have hsub : M_tr - M_star = modeUnfold k (W_tr - T_star) := by ext i rest; simp [M_tr, M_star]
    rw [hsub, frobeniusNorm_modeUnfold_eq k]
    exact htrunc.trans hW
  have hsv_low : (7 / 8 : ℝ) * σ_min ≤ M_tr.singularValue (r k - 1) := by
    have hweyl := abs_singularValue_sub_le_frobenius_norm M_tr M_star (r k - 1)
    have h1 := (abs_le.mp (hweyl.trans hM_diff_norm)).1
    linarith [h_sv_min k]
  let d_minus : ℕ := Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j))
  have hcard_eq : Fintype.card ((j : Fin d) → Fin (n j)) = n k * d_minus := by
    simpa [d_minus, Fintype.card_fin] using Fintype.card_congr (modeSplitEquiv n k)
  have hcard_pos : 0 < Fintype.card ((j : Fin d) → Fin (n j)) := by
    rw [Fintype.card_pos_iff]
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hT_ne (funext fun ω ↦ False.elim (hne.false ω))
  have hd_minus_pos : 0 < d_minus := Nat.pos_of_mul_pos_left (hcard_eq ▸ hcard_pos)
  have hn_pos : 0 < n k := Nat.lt_of_lt_of_le (hr k) (hle k)
  have hr_pos : (0 : ℝ) < r k := Nat.cast_pos.mpr (hr k)
  have hn_real : (0 : ℝ) < n k := Nat.cast_pos.mpr hn_pos
  have hsqrt_minus_pos : 0 < Real.sqrt (d_minus : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_minus_pos)
  have hrow_M (i : Fin (n k)) : M_tr.rowL2Norm i ≤ Real.sqrt (d_minus : ℝ) * (ζ / 2) := by
    refine (sq_le_sq₀ (M_tr.rowL2Norm_nonneg i)
      (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hζ_nn zero_le_two))).mp ?_
    rw [M_tr.rowL2Norm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    refine (Finset.sum_le_sum fun rest _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    rw [← sq_abs (M_tr i rest)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_tensorTrunc_le (div_nonneg hζ_nn zero_le_two) W _) 2
  have hfrob_star : frobeniusNorm T_star ≤ Real.sqrt (r k : ℝ) * σ_max :=
    (frobeniusNorm_eval_le_sqrt_mul_sv0 T_star k (h_rank k)).trans
      (mul_le_mul_of_nonneg_left (h_sv_max k) (Real.sqrt_nonneg _))
  have hrow_M_bound (i : Fin (n k)) :
      M_tr.rowL2Norm i ≤ (9 / 7 : ℝ) * μ₁ * σ_max * Real.sqrt ((r k : ℝ) / (n k : ℝ)) := by
    have hsqrt_eq : Real.sqrt (d_minus : ℝ) /
        Real.sqrt (Fintype.card ((j : Fin d) → Fin (n j)) : ℝ) =
        1 / Real.sqrt (n k : ℝ) := by
      rw [hcard_eq, Nat.cast_mul, Real.sqrt_mul hn_real.le]
      field_simp [hsqrt_minus_pos.ne', (Real.sqrt_pos.mpr hn_real).ne']
    have h1 : Real.sqrt (d_minus : ℝ) * (ζ / 2) =
        (8 / 7 : ℝ) * μ₁ * frobeniusNorm W / Real.sqrt (n k : ℝ) := by
      dsimp only [ζ]
      calc Real.sqrt (d_minus : ℝ) *
            ((16 / 7 : ℝ) * μ₁ * frobeniusNorm W /
              Real.sqrt (Fintype.card ((j : Fin d) → Fin (n j)) : ℝ) / 2)
          = (8 / 7 : ℝ) * μ₁ * frobeniusNorm W *
              (Real.sqrt (d_minus : ℝ) /
                Real.sqrt (Fintype.card ((j : Fin d) → Fin (n j)) : ℝ)) := by ring
        _ = (8 / 7 : ℝ) * μ₁ * frobeniusNorm W * (1 / Real.sqrt (n k : ℝ)) := by rw [hsqrt_eq]
        _ = (8 / 7 : ℝ) * μ₁ * frobeniusNorm W / Real.sqrt (n k : ℝ) := by ring
    have hW_bound : frobeniusNorm W ≤ (9 / 8 : ℝ) * (Real.sqrt (r k : ℝ) * σ_max) :=
      hW_le_T.trans (mul_le_mul_of_nonneg_left hfrob_star (by norm_num))
    calc M_tr.rowL2Norm i ≤ Real.sqrt (d_minus : ℝ) * (ζ / 2) := hrow_M i
      _ = (8 / 7 : ℝ) * μ₁ * frobeniusNorm W / Real.sqrt (n k : ℝ) := h1
      _ ≤ (8 / 7 : ℝ) * μ₁ * ((9 / 8 : ℝ) * (Real.sqrt (r k : ℝ) * σ_max)) /
            Real.sqrt (n k : ℝ) := by
          gcongr
      _ = (9 / 7 : ℝ) * μ₁ * σ_max * Real.sqrt ((r k : ℝ) / (n k : ℝ)) := by
          rw [Real.sqrt_div (Nat.cast_nonneg _)]; ring
  have hrow_U (i : Fin (n k)) :
      U_k.rowL2Norm i ≤ (2 * μ₁ * (σ_max / σ_min)) * Real.sqrt ((r k : ℝ) / (n k : ℝ)) := by
    have hbasis := rowL2Norm_le_div_singularValue_of_isTopLeftSingularBasis (hr k) hU_basis i
    have h78 : (7 / 8 : ℝ) * σ_min * U_k.rowL2Norm i ≤ M_tr.rowL2Norm i :=
      (mul_le_mul_of_nonneg_right hsv_low (U_k.rowL2Norm_nonneg i)).trans hbasis
    have h72 : (7 / 8 : ℝ) * σ_min * U_k.rowL2Norm i ≤
        (9 / 7 : ℝ) * μ₁ * σ_max * Real.sqrt ((r k : ℝ) / (n k : ℝ)) :=
      h78.trans (hrow_M_bound i)
    have h78_pos : 0 < (7 / 8 : ℝ) * σ_min := by positivity
    have hdiv := (le_div_iff₀' h78_pos).mpr h72
    refine hdiv.trans ?_
    have hfrac : (9 / 7 : ℝ) * μ₁ * σ_max * Real.sqrt ((r k : ℝ) / (n k : ℝ)) /
        ((7 / 8 : ℝ) * σ_min) =
        (72 / 49 : ℝ) * (μ₁ * (σ_max / σ_min) * Real.sqrt ((r k : ℝ) / (n k : ℝ))) := by
      field_simp [hσmin.ne']; ring
    rw [hfrac]
    have hcoeff : (72 / 49 : ℝ) ≤ 2 := by norm_num
    have hnonneg : 0 ≤ μ₁ * (σ_max / σ_min) * Real.sqrt ((r k : ℝ) / (n k : ℝ)) := by positivity
    exact (mul_le_mul_of_nonneg_right hcoeff hnonneg).trans_eq (by ring)
  have hmax_U : U_k.maxRowEuclideanNorm ≤
      (2 * μ₁ * (σ_max / σ_min)) * Real.sqrt ((r k : ℝ) / (n k : ℝ)) :=
    (U_k.maxRowEuclideanNorm_le_iff_rowL2Norm (by positivity)).mpr hrow_U
  have hsq_U : U_k.maxRowEuclideanNorm ^ 2 ≤
      (2 * μ₁ * (σ_max / σ_min)) ^ 2 * ((r k : ℝ) / (n k : ℝ)) :=
    (pow_le_pow_left₀ (maxRowEuclideanNorm_nonneg U_k) hmax_U 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (div_nonneg hr_pos.le hn_real.le)])
  rw [subspaceIncoherence_def, Fintype.card_fin, Fintype.card_fin]
  calc ((n k : ℝ) / (r k : ℝ)) * U_k.maxRowEuclideanNorm ^ 2
      ≤ ((n k : ℝ) / (r k : ℝ)) *
          ((2 * μ₁ * (σ_max / σ_min)) ^ 2 * ((r k : ℝ) / (n k : ℝ))) :=
        mul_le_mul_of_nonneg_left hsq_U (div_nonneg hn_real.le hr_pos.le)
    _ = (2 * μ₁ * (σ_max / σ_min)) ^ 2 := by field_simp [hn_real.ne', hr_pos.ne']

/-- **Trimmed HOSVD perturbation bound**: for `0 < d`, if `T_star` has mode-`k` unfolding
ranks at most `r k`, singular values `σ_{r k}((T_star)_(k)) ≥ σ_min > 0`, spikiness at most `μ₁`,
and `frobeniusNorm (W - T_star) ≤ σ_min / 8`, then the trimmed HOSVD approximation satisfies
`frobeniusNorm (tensorTrim ζ r W - T_star) ≤ frobeniusNorm (W - T_star) +
  hosvdPerturbConst d * √(sup r) * frobeniusNorm (W - T_star) ^ 2 / σ_min`. -/
theorem frobeniusNorm_tensorTrim_sub_le
    {d : ℕ} (hd : 0 < d) {n r : Fin d → ℕ}
    {T_star : ((k : Fin d) → Fin (n k)) → ℝ} {σ_min μ₁ : ℝ}
    (hσmin : 0 < σ_min)
    (h_rank : ∀ k : Fin d, (modeUnfold k T_star).rank ≤ r k)
    (h_sv_min : ∀ k : Fin d, σ_min ≤ (modeUnfold k T_star).singularValue (r k - 1))
    (h_spiki : tensorSpikiness T_star ≤ μ₁)
    {W : ((k : Fin d) → Fin (n k)) → ℝ}
    (hW : frobeniusNorm (W - T_star) ≤ σ_min / 8) :
    let ζ : ℝ :=
      (16 / 7 : ℝ) * μ₁ * frobeniusNorm W /
        Real.sqrt (Fintype.card ((k : Fin d) → Fin (n k)) : ℝ)
    frobeniusNorm (tensorTrim ζ r W - T_star) ≤
      frobeniusNorm (W - T_star) +
        hosvdPerturbConst d * Real.sqrt ((Finset.univ.sup r : ℕ) : ℝ) *
          frobeniusNorm (W - T_star) ^ 2 / σ_min := by
  intro ζ
  obtain ⟨_, _, _, _, _, htrunc⟩ := trim_truncation_setup hd hσmin h_sv_min h_spiki hW
  let D : ((k : Fin d) → Fin (n k)) → ℝ := tensorTrunc (ζ / 2) W - T_star
  have hD_frob : frobeniusNorm D ≤ frobeniusNorm (W - T_star) := htrunc
  have hD_spec : ∀ k : Fin d, 8 * spectralNorm (modeUnfold k D) ≤ σ_min := fun k ↦ by
    have h1 : spectralNorm (modeUnfold k D) ≤ frobeniusNorm D :=
      (spectralNorm_le_frobenius_norm _).trans_eq (frobeniusNorm_modeUnfold_eq k D)
    linarith [h1.trans (hD_frob.trans hW)]
  have hhosvd := frobeniusNorm_hosvd_add_sub_le hσmin h_rank h_sv_min hD_spec
  rw [add_sub_cancel, ← tensorTrim_def ζ r W] at hhosvd
  have hconst_nn : 0 ≤ hosvdPerturbConst d := by
    rw [hosvdPerturbConst_apply]
    positivity
  have hD_nn : 0 ≤ frobeniusNorm D := frobeniusNorm_nonneg D
  have _hWT_nn : 0 ≤ frobeniusNorm (W - T_star) := frobeniusNorm_nonneg _
  refine hhosvd.trans (add_le_add hD_frob ?_)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD_nn hD_frob 2)
      (mul_nonneg hconst_nn (Real.sqrt_nonneg _))) hσmin.le

end SpikinessAndTrimming

/-! ### 3. Entrywise and Slice-Sparse Perturbation Bounds from Tucker Incoherence -/

section EntrywiseAndSliceBounds

private def hybridTuckerFactors {d : ℕ} {n r : Fin d → ℕ}
    (U_hat V_star : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ) (s : ℕ) (k : Fin d) :
    Matrix (Fin (n k)) (Fin (r k)) ℝ :=
  if k.1 < s then V_star k else U_hat k

private lemma multilinearContract_sub_factors
    {d : ℕ} {n r : Fin d → ℕ}
    (U_hat V_star : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (C_star : ((k : Fin d) → Fin (r k)) → ℝ) :
    multilinearContract U_hat C_star - multilinearContract V_star C_star =
      ∑ k : Fin d, multilinearContract
        (Function.update (hybridTuckerFactors U_hat V_star k.1) k (U_hat k - V_star k))
        C_star := by
  have hsub (F : (j : Fin d) → Matrix (Fin (n j)) (Fin (r j)) ℝ) (k : Fin d)
      (A B : Matrix (Fin (n k)) (Fin (r k)) ℝ) :
      multilinearContract (Function.update F k (A - B)) C_star =
        multilinearContract (Function.update F k A) C_star -
          multilinearContract (Function.update F k B) C_star := by
    ext ω
    simp only [Pi.sub_apply, multilinearContract_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    have hsp (X : Matrix (Fin (n k)) (Fin (r k)) ℝ) :
        (∏ j : Fin d, Function.update F k X j (ω j) (θ j)) =
          X (ω k) (θ k) * ∏ j ∈ Finset.univ.erase k, F j (ω j) (θ j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
      exact congrArg (X (ω k) (θ k) * ·) (Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
    rw [hsp (A - B), hsp A, hsp B, Matrix.sub_apply]
    ring
  have h0 : hybridTuckerFactors U_hat V_star 0 = U_hat := funext fun k ↦ by
    simp [hybridTuckerFactors]
  have hd : hybridTuckerFactors U_hat V_star d = V_star := funext fun k ↦ by
    simp [hybridTuckerFactors, k.2]
  have htele : multilinearContract U_hat C_star - multilinearContract V_star C_star =
      multilinearContract (hybridTuckerFactors U_hat V_star 0) C_star -
        multilinearContract (hybridTuckerFactors U_hat V_star d) C_star := by rw [h0, hd]
  rw [htele,
    ← Finset.sum_range_sub'
      (fun s ↦ multilinearContract (hybridTuckerFactors U_hat V_star s) C_star) d,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hL : Function.update (hybridTuckerFactors U_hat V_star k.1) k (U_hat k) =
      hybridTuckerFactors U_hat V_star k.1 := funext fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; simp [hybridTuckerFactors]
    · simp [Function.update_of_ne hjk]
  have hR : Function.update (hybridTuckerFactors U_hat V_star k.1) k (V_star k) =
      hybridTuckerFactors U_hat V_star (k.1 + 1) := funext fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; simp [hybridTuckerFactors]
    · have hne : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
      simp [Function.update_of_ne hjk, hybridTuckerFactors,
        show (j.1 < k.1 + 1) ↔ (j.1 < k.1) by omega]
  rw [hsub, hL, hR]

private lemma sq_abs_multilinearContract_le_prod_rowL2Norm_sq
    {d : ℕ} {n r : Fin d → ℕ}
    (F : (j : Fin d) → Matrix (Fin (n j)) (Fin (r j)) ℝ)
    (C : ((j : Fin d) → Fin (r j)) → ℝ)
    (ω : (j : Fin d) → Fin (n j)) :
    |multilinearContract F C ω| ^ 2 ≤
      frobeniusNorm C ^ 2 * ∏ j : Fin d, (F j).rowL2Norm (ω j) ^ 2 := by
  let u : (j : Fin d) → Fin (r j) → ℝ := fun j a ↦ F j (ω j) a
  have heval : multilinearContract F C ω = frobeniusInner (outerProd u) C := by
    rw [multilinearContract_apply, frobeniusInner_def]
    exact Finset.sum_congr rfl fun idx _ ↦ by simp [u, outerProd_apply]
  have hnorm_u : frobeniusNorm (outerProd u) = ∏ j : Fin d, (F j).rowL2Norm (ω j) := by
    rw [frobeniusNorm_outerProd]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [rowL2Norm_def]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by simp [u, sq]
  have habs : |multilinearContract F C ω| ≤
      frobeniusNorm C * ∏ j : Fin d, (F j).rowL2Norm (ω j) := by
    rw [heval]
    exact (abs_frobeniusInner_le_mul_frobeniusNorm _ _).trans_eq (by rw [hnorm_u, mul_comm])
  have hprod_sq : (∏ j : Fin d, (F j).rowL2Norm (ω j)) ^ 2 =
      ∏ j : Fin d, (F j).rowL2Norm (ω j) ^ 2 := by
    rw [Finset.prod_pow]
  have hle_sq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rwa [mul_pow, hprod_sq] at hle_sq

private lemma sum_rowL2Norm_sq_eq_frob_sq
    {m r : Type*} [Fintype m] [Fintype r] (A : Matrix m r ℝ) :
    ∑ i : m, A.rowL2Norm i ^ 2 = ‖A‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [A.rowL2Norm_sq]
  exact Finset.sum_congr rfl fun j _ ↦ sq _

private lemma sq_add_sum_le_mul_sq_add_sum_sq
    {d : ℕ} (a₀ : ℝ) (a : Fin d → ℝ) :
    (a₀ + ∑ k : Fin d, a k) ^ 2 ≤ ((d : ℝ) + 1) * (a₀ ^ 2 + ∑ k : Fin d, a k ^ 2) := by
  let f : Fin (d + 1) → ℝ := Fin.cases a₀ a
  have hsum : ∑ i : Fin (d + 1), f i = a₀ + ∑ k : Fin d, a k := by
    rw [Fin.sum_univ_succ]; simp [f]
  have hsq : ∑ i : Fin (d + 1), f i ^ 2 = a₀ ^ 2 + ∑ k : Fin d, a k ^ 2 := by
    rw [Fin.sum_univ_succ]; simp [f]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (d + 1)))) (f := f)
  rw [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one, hsum, hsq] at hcs
  exact hcs

private lemma tucker_incoherence_common_setup
    {d : ℕ} (hd : 0 < d) {n r : Fin d → ℕ} (hr : ∀ k : Fin d, 0 < r k)
    {T_hat T_star : TuckerDecomp d n r ℝ} {σ_min σ_max μ₁ : ℝ}
    (hT_hat : HasTuckerIncoherence T_hat ((2 * μ₁ * (σ_max / σ_min)) ^ 2))
    (hT_star : T_star.IsOrthogonal)
    (hσmin : 0 < σ_min)
    (h_sv_min : ∀ k : Fin d, σ_min ≤ (modeUnfold k T_star.eval).singularValue (r k - 1))
    (h_sv_max : ∀ k : Fin d, (modeUnfold k T_star.eval).singularValue 0 ≤ σ_max)
    (h_spiki : tensorSpikiness T_star.eval ≤ μ₁)
    (hclose : frobeniusNorm (T_hat.eval - T_star.eval) ≤
      σ_min / (16 * (d : ℝ) * Real.sqrt ((Finset.univ.sup r : ℕ) : ℝ) * (σ_max / σ_min))) :
    1 ≤ μ₁ ∧
      1 ≤ σ_max / σ_min ∧
      (∀ k : Fin d, 0 < n k) ∧
      ∃ R : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ,
        (∀ k, R k ∈ orthogonalGroup (Fin (r k)) ℝ) ∧
        (tuckerRotate T_star R).eval = T_star.eval ∧
        (tuckerRotate T_star R).IsOrthogonal ∧
        HasTuckerIncoherence (tuckerRotate T_star R) ((2 * μ₁ * (σ_max / σ_min)) ^ 2) ∧
        frobeniusNorm (tuckerRotate T_star R).core ^ 2 ≤
          ((Finset.univ.sup r : ℕ) : ℝ) * (σ_max / σ_min) ^ 2 * σ_min ^ 2 ∧
        frobeniusNorm (T_hat.core - (tuckerRotate T_star R).core) ^ 2 +
          σ_min ^ 2 * ∑ k : Fin d, ‖T_hat.factors k - (tuckerRotate T_star R).factors k‖ ^ 2 ≤
          2 * frobeniusNorm (T_hat.eval - T_star.eval) ^ 2 := by
  let k₀ : Fin d := ⟨0, hd⟩
  have hσ_le : σ_min ≤ σ_max :=
    (h_sv_min k₀).trans ((singularValue_antitone _ (Nat.zero_le _)).trans (h_sv_max k₀))
  have hκ_ge : 1 ≤ σ_max / σ_min := (one_le_div hσmin).mpr hσ_le
  have hn_pos : ∀ k : Fin d, 0 < n k := fun k ↦ Nat.lt_of_lt_of_le (hr k) (hT_star k).le_of_fin
  have hT_ne : T_star.eval ≠ 0 := fun h0 ↦ by
    have hsv := h_sv_min k₀
    have hM0 : modeUnfold k₀ T_star.eval = 0 := by ext i rest; simp [modeUnfold_apply, h0]
    rw [hM0, singularValue_zero] at hsv
    linarith
  have hμ₁_ge : 1 ≤ μ₁ := (one_le_tensorSpikiness hT_ne).trans h_spiki
  obtain ⟨R, hR, heval_rot, hT_rot, halign⟩ :=
    exists_tuckerRotate_core_factor_sq_le hd (hasTuckerIncoherence_iff.mp hT_hat).1
      hT_star hσmin h_sv_min h_sv_max hclose
  have hinc_star : HasTuckerIncoherence T_star ((μ₁ * (σ_max / σ_min)) ^ 2) :=
    hasTuckerIncoherence_of_tensorSpikiness_le hT_star hr hσmin h_sv_min h_sv_max h_spiki
  have hinc_rot :
      HasTuckerIncoherence (tuckerRotate T_star R) ((2 * μ₁ * (σ_max / σ_min)) ^ 2) := by
    refine hasTuckerIncoherence_iff.mpr ⟨hT_rot, fun k ↦ ?_⟩
    rw [tuckerRotate_factors, subspaceIncoherence_mul_orthogonal (hR k)]
    refine ((hasTuckerIncoherence_iff.mp hinc_star).2 k).trans ?_
    have h1 : μ₁ * (σ_max / σ_min) ≤ 2 * μ₁ * (σ_max / σ_min) := by
      have : 0 ≤ μ₁ * (σ_max / σ_min) := by positivity
      linarith
    exact pow_le_pow_left₀ (by positivity) h1 2
  have hcore_sq : frobeniusNorm (tuckerRotate T_star R).core ^ 2 ≤
      ((Finset.univ.sup r : ℕ) : ℝ) * (σ_max / σ_min) ^ 2 * σ_min ^ 2 := by
    have h1 := frobeniusNorm_eval_le_sqrt_mul_sv0 (tuckerRotate T_star R).eval k₀
      ((tuckerRotate T_star R).rank_modeUnfold_eval_le k₀)
    rw [(tuckerRotate T_star R).frobeniusNorm_eval_eq_frobeniusNorm_core hT_rot, heval_rot] at h1
    have h2 : frobeniusNorm (tuckerRotate T_star R).core ≤
        Real.sqrt ((Finset.univ.sup r : ℕ) : ℝ) * σ_max :=
      h1.trans (mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr
        (Finset.le_sup (f := r) (Finset.mem_univ k₀)))) (h_sv_max k₀)
        (singularValue_nonneg _ _) (Real.sqrt_nonneg _))
    have hsq := pow_le_pow_left₀ (frobeniusNorm_nonneg _) h2 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    refine hsq.trans_eq ?_
    field_simp [hσmin.ne']
  refine ⟨hμ₁_ge, hκ_ge, hn_pos, R, hR, heval_rot, hT_rot, hinc_rot, hcore_sq, ?_⟩
  linarith

private lemma rowL2Norm_sq_hybrid_le
    {d : ℕ} {n r : Fin d → ℕ} {T_hat T_rot : TuckerDecomp d n r ℝ} {μ₀ : ℝ}
    (h_hat : HasTuckerIncoherence T_hat μ₀)
    (h_rot : HasTuckerIncoherence T_rot μ₀)
    (hn : ∀ j : Fin d, 0 < n j) (hr : ∀ j : Fin d, 0 < r j)
    (k j : Fin d) (i : Fin (n j)) :
    (hybridTuckerFactors T_hat.factors T_rot.factors k.1 j).rowL2Norm i ^ 2 ≤
      μ₀ * (r j : ℝ) / (n j : ℝ) := by
  dsimp only [hybridTuckerFactors]
  split_ifs
  · have h := h_rot.rowL2Norm_le j (hn j) (hr j) i
    have hμ : 0 ≤ μ₀ :=
      (subspaceIncoherence_nonneg _).trans ((hasTuckerIncoherence_iff.mp h_rot).2 j)
    exact (pow_le_pow_left₀ (rowL2Norm_nonneg _ _) h 2).trans_eq (Real.sq_sqrt (by positivity))
  · have h := h_hat.rowL2Norm_le j (hn j) (hr j) i
    have hμ : 0 ≤ μ₀ :=
      (subspaceIncoherence_nonneg _).trans ((hasTuckerIncoherence_iff.mp h_hat).2 j)
    exact (pow_le_pow_left₀ (rowL2Norm_nonneg _ _) h 2).trans_eq (Real.sq_sqrt (by positivity))

private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma incoherence_factor_power_bounds
    {d : ℕ} (hd : 0 < d) {μ₁ κ₀ : ℝ} (hμ₁ : 1 ≤ μ₁) (hκ : 1 ≤ κ₀) :
    let μ₀ : ℝ := (2 * μ₁ * κ₀) ^ 2
    μ₀ ^ d ≤ (2 : ℝ) ^ (4 * d) * (μ₁ * κ₀) ^ (4 * d) ∧
      κ₀ ^ 2 * μ₀ ^ (d - 1) ≤ (2 : ℝ) ^ (4 * d) * (μ₁ * κ₀) ^ (4 * d) := by
  intro μ₀
  have hμκ_ge : 1 ≤ μ₁ * κ₀ := one_le_mul_of_one_le_of_one_le hμ₁ hκ
  have hpow2 : (2 : ℝ) ^ (2 * d) ≤ (2 : ℝ) ^ (4 * d) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow_μκ : (μ₁ * κ₀) ^ (2 * d) ≤ (μ₁ * κ₀) ^ (4 * d) :=
    pow_le_pow_right₀ hμκ_ge (by omega)
  have h1 : μ₀ ^ d ≤ (2 : ℝ) ^ (4 * d) * (μ₁ * κ₀) ^ (4 * d) := by
    have heq : μ₀ ^ d = (2 : ℝ) ^ (2 * d) * (μ₁ * κ₀) ^ (2 * d) := by
      dsimp only [μ₀]
      calc ((2 * μ₁ * κ₀) ^ 2) ^ d = (2 * (μ₁ * κ₀)) ^ (2 * d) := by
            rw [← pow_mul]; ring_nf
        _ = (2 : ℝ) ^ (2 * d) * (μ₁ * κ₀) ^ (2 * d) := mul_pow 2 (μ₁ * κ₀) (2 * d)
    rw [heq]
    exact mul_le_mul hpow2 hpow_μκ (by positivity) (by positivity)
  have h2 : κ₀ ^ 2 * μ₀ ^ (d - 1) ≤ (2 : ℝ) ^ (4 * d) * (μ₁ * κ₀) ^ (4 * d) := by
    have hκ_le : κ₀ ^ 2 ≤ (μ₁ * κ₀) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hμ₁) 2
    have hpow_sub : (2 : ℝ) ^ (2 * (d - 1)) ≤ (2 : ℝ) ^ (4 * d) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hprod_μκ : (μ₁ * κ₀) ^ 2 * (μ₁ * κ₀) ^ (2 * (d - 1)) = (μ₁ * κ₀) ^ (2 * d) := by
      rw [← pow_add]; congr 1; omega
    have hμ₀_sub : μ₀ ^ (d - 1) = (2 : ℝ) ^ (2 * (d - 1)) * (μ₁ * κ₀) ^ (2 * (d - 1)) := by
      dsimp only [μ₀]
      calc ((2 * μ₁ * κ₀) ^ 2) ^ (d - 1) = (2 * (μ₁ * κ₀)) ^ (2 * (d - 1)) := by
            rw [← pow_mul]; ring_nf
        _ = (2 : ℝ) ^ (2 * (d - 1)) * (μ₁ * κ₀) ^ (2 * (d - 1)) :=
            mul_pow 2 (μ₁ * κ₀) (2 * (d - 1))
    rw [hμ₀_sub]
    calc κ₀ ^ 2 * ((2 : ℝ) ^ (2 * (d - 1)) * (μ₁ * κ₀) ^ (2 * (d - 1)))
        = (2 : ℝ) ^ (2 * (d - 1)) * (κ₀ ^ 2 * (μ₁ * κ₀) ^ (2 * (d - 1))) := by ring
      _ ≤ (2 : ℝ) ^ (2 * (d - 1)) * ((μ₁ * κ₀) ^ 2 * (μ₁ * κ₀) ^ (2 * (d - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ_le (by positivity))
            (by positivity)
      _ = (2 : ℝ) ^ (2 * (d - 1)) * (μ₁ * κ₀) ^ (2 * d) := by rw [hprod_μκ]
      _ ≤ (2 : ℝ) ^ (4 * d) * (μ₁ * κ₀) ^ (4 * d) :=
          mul_le_mul hpow_sub hpow_μκ (by positivity) (by positivity)
  exact ⟨h1, h2⟩

/-- **Entrywise error bound from Tucker incoherence**: if `T_hat` is `(2 * μ₁ * κ₀)^2`-incoherent
and `T_star` is an orthogonal Tucker decomposition with singular values in `[σ_min, σ_max]`,
spikiness at most `μ₁`, and
`frobeniusNorm (T_hat.eval - T_star.eval) ≤ σ_min / (16 * d * √r_max * κ₀)`, then every entry
satisfies
`|T_hat.eval ω - T_star.eval ω| ^ 2 ≤
  (2 ^ (4 * d + 1) * (d + 1)) * (r_max ^ d / d_min ^ (d - 1)) * (μ₁ * κ₀) ^ (4 * d) *
    frobeniusNorm (T_hat.eval - T_star.eval) ^ 2`. -/
theorem sq_abs_sub_le_of_hasTuckerIncoherence
    {d : ℕ} (hd : 0 < d) {n r : Fin d → ℕ} (hr : ∀ k : Fin d, 0 < r k)
    {T_hat T_star : TuckerDecomp d n r ℝ} {σ_min σ_max μ₁ : ℝ}
    (hT_hat : HasTuckerIncoherence T_hat ((2 * μ₁ * (σ_max / σ_min)) ^ 2))
    (hT_star : T_star.IsOrthogonal)
    (hσmin : 0 < σ_min)
    (h_sv_min : ∀ k : Fin d, σ_min ≤ (modeUnfold k T_star.eval).singularValue (r k - 1))
    (h_sv_max : ∀ k : Fin d, (modeUnfold k T_star.eval).singularValue 0 ≤ σ_max)
    (h_spiki : tensorSpikiness T_star.eval ≤ μ₁)
    (hclose : frobeniusNorm (T_hat.eval - T_star.eval) ≤
      σ_min / (16 * (d : ℝ) * Real.sqrt ((Finset.univ.sup r : ℕ) : ℝ) * (σ_max / σ_min))) :
    let r_max : ℕ := Finset.univ.sup r
    let d_min : ℕ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) n
    let κ₀ : ℝ := σ_max / σ_min
    ∀ ω : (k : Fin d) → Fin (n k),
      |T_hat.eval ω - T_star.eval ω| ^ 2 ≤
        ((2 : ℝ) ^ (4 * d + 1) * ((d : ℝ) + 1)) *
          ((r_max : ℝ) ^ d / (d_min : ℝ) ^ (d - 1)) * (μ₁ * κ₀) ^ (4 * d) *
          frobeniusNorm (T_hat.eval - T_star.eval) ^ 2 := by
  intro r_max d_min κ₀ ω
  obtain ⟨hμ₁_ge, hκ_ge, hn_pos, R, _, heval_rot, _, hinc_rot, hcore_sq, halign⟩ :=
    tucker_incoherence_common_setup hd hr hT_hat hT_star hσmin h_sv_min h_sv_max h_spiki hclose
  let T_rot := tuckerRotate T_star R
  let μ₀ : ℝ := (2 * μ₁ * κ₀) ^ 2
  have hd_min_pos : (0 : ℝ) < d_min := by
    obtain ⟨k_min, _, hk_min⟩ := Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) n
    rw [show d_min = n k_min from hk_min]
    exact Nat.cast_pos.mpr (hn_pos k_min)
  have hd_min_ge_one : (1 : ℝ) ≤ d_min := by
    obtain ⟨k_min, _, hk_min⟩ := Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) n
    rw [show d_min = n k_min from hk_min]
    exact Nat.one_le_cast.mpr (hn_pos k_min)
  have hd_min_le : ∀ j : Fin d, (d_min : ℝ) ≤ n j := fun j ↦
    Nat.cast_le.mpr (Finset.inf'_le n (Finset.mem_univ j))
  have hr_max_le : ∀ j : Fin d, (r j : ℝ) ≤ r_max := fun j ↦
    Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ j))
  have hmode_bound (j : Fin d) : μ₀ * (r j : ℝ) / (n j : ℝ) ≤ μ₀ * (r_max : ℝ) / (d_min : ℝ) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hr_max_le j) (by positivity))
      hd_min_pos (hd_min_le j)
  let ΔC := T_hat.core - T_rot.core
  let ΔU : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ :=
    fun k ↦ T_hat.factors k - T_rot.factors k
  let E₀ : ((k : Fin d) → Fin (n k)) → ℝ := multilinearContract T_hat.factors ΔC
  let E : Fin d → ((k : Fin d) → Fin (n k)) → ℝ := fun k ↦
    multilinearContract
      (Function.update (hybridTuckerFactors T_hat.factors T_rot.factors k.1) k (ΔU k))
      T_rot.core
  have hsplit : T_hat.eval - T_star.eval = E₀ + ∑ k : Fin d, E k := by
    rw [← heval_rot, TuckerDecomp.eval_def, TuckerDecomp.eval_def,
      show multilinearContract T_hat.factors T_hat.core -
          multilinearContract T_rot.factors T_rot.core =
        (multilinearContract T_hat.factors T_hat.core -
          multilinearContract T_hat.factors T_rot.core) +
        (multilinearContract T_hat.factors T_rot.core -
          multilinearContract T_rot.factors T_rot.core) by abel,
      ← multilinearContract_sub, multilinearContract_sub_factors]
  obtain ⟨hμ₀_d, hκ_μ₀⟩ := incoherence_factor_power_bounds hd hμ₁_ge hκ_ge
  let C : ℝ :=
    (2 : ℝ) ^ (4 * d) * ((r_max : ℝ) ^ d / (d_min : ℝ) ^ (d - 1)) * (μ₁ * κ₀) ^ (4 * d)
  have hE₀_sq : |E₀ ω| ^ 2 ≤ C * frobeniusNorm ΔC ^ 2 := by
    have h1 := sq_abs_multilinearContract_le_prod_rowL2Norm_sq T_hat.factors ΔC ω
    have hprod : ∏ j : Fin d, (T_hat.factors j).rowL2Norm (ω j) ^ 2 ≤
        (μ₀ * (r_max : ℝ) / (d_min : ℝ)) ^ d := by
      calc ∏ j : Fin d, (T_hat.factors j).rowL2Norm (ω j) ^ 2
          ≤ ∏ j : Fin d, (μ₀ * (r j : ℝ) / (n j : ℝ)) :=
            prod_le_prod_nonneg (fun j _ ↦ sq_nonneg _) fun j _ ↦ by
              have h := hT_hat.rowL2Norm_le j (hn_pos j) (hr j) (ω j)
              exact (pow_le_pow_left₀ (rowL2Norm_nonneg _ _) h 2).trans_eq
                (Real.sq_sqrt (by positivity))
        _ ≤ ∏ _j : Fin d, (μ₀ * (r_max : ℝ) / (d_min : ℝ)) :=
            prod_le_prod_nonneg (fun j _ ↦ by positivity) fun j _ ↦ hmode_bound j
        _ = (μ₀ * (r_max : ℝ) / (d_min : ℝ)) ^ d := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hd_pow_le : (d_min : ℝ) ^ (d - 1) ≤ (d_min : ℝ) ^ d :=
      pow_le_pow_right₀ hd_min_ge_one (Nat.sub_le d 1)
    have hpow_le : (μ₀ * (r_max : ℝ) / (d_min : ℝ)) ^ d ≤ C := by
      rw [div_pow, mul_pow]
      have hdiv : μ₀ ^ d * (r_max : ℝ) ^ d / (d_min : ℝ) ^ d ≤
          μ₀ ^ d * (r_max : ℝ) ^ d / (d_min : ℝ) ^ (d - 1) :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hd_min_pos _) hd_pow_le
      refine hdiv.trans ?_
      have hmul : μ₀ ^ d * ((r_max : ℝ) ^ d / (d_min : ℝ) ^ (d - 1)) ≤
          ((2 : ℝ) ^ (4 * d) * (μ₁ * κ₀) ^ (4 * d)) *
            ((r_max : ℝ) ^ d / (d_min : ℝ) ^ (d - 1)) :=
        mul_le_mul_of_nonneg_right hμ₀_d (by positivity)
      calc μ₀ ^ d * (r_max : ℝ) ^ d / (d_min : ℝ) ^ (d - 1)
          = μ₀ ^ d * ((r_max : ℝ) ^ d / (d_min : ℝ) ^ (d - 1)) := by ring
        _ ≤ ((2 : ℝ) ^ (4 * d) * (μ₁ * κ₀) ^ (4 * d)) *
              ((r_max : ℝ) ^ d / (d_min : ℝ) ^ (d - 1)) := hmul
        _ = C := by dsimp only [C]; ring
    calc |E₀ ω| ^ 2
        ≤ frobeniusNorm ΔC ^ 2 * ∏ j : Fin d, (T_hat.factors j).rowL2Norm (ω j) ^ 2 := h1
      _ ≤ frobeniusNorm ΔC ^ 2 * (μ₀ * (r_max : ℝ) / (d_min : ℝ)) ^ d :=
          mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
      _ ≤ frobeniusNorm ΔC ^ 2 * C := mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
      _ = C * frobeniusNorm ΔC ^ 2 := mul_comm _ _
  have hEk_sq (k : Fin d) : |E k ω| ^ 2 ≤ C * (σ_min ^ 2 * ‖ΔU k‖ ^ 2) := by
    let F := Function.update (hybridTuckerFactors T_hat.factors T_rot.factors k.1) k (ΔU k)
    have h1 := sq_abs_multilinearContract_le_prod_rowL2Norm_sq F T_rot.core ω
    have hprod_split : ∏ j : Fin d, (F j).rowL2Norm (ω j) ^ 2 =
        (ΔU k).rowL2Norm (ω k) ^ 2 *
          ∏ j ∈ Finset.univ.erase k,
            (hybridTuckerFactors T_hat.factors T_rot.factors k.1 j).rowL2Norm (ω j) ^ 2 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [F, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have hrow_le_frob : (ΔU k).rowL2Norm (ω k) ^ 2 ≤ ‖ΔU k‖ ^ 2 := by
      rw [← sum_rowL2Norm_sq_eq_frob_sq (ΔU k)]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (ω k))
    have hrest_le :
        ∏ j ∈ Finset.univ.erase k,
          (hybridTuckerFactors T_hat.factors T_rot.factors k.1 j).rowL2Norm (ω j) ^ 2 ≤
          (μ₀ * (r_max : ℝ) / (d_min : ℝ)) ^ (d - 1) := by
      calc ∏ j ∈ Finset.univ.erase k,
            (hybridTuckerFactors T_hat.factors T_rot.factors k.1 j).rowL2Norm (ω j) ^ 2
          ≤ ∏ j ∈ Finset.univ.erase k, (μ₀ * (r j : ℝ) / (n j : ℝ)) :=
            prod_le_prod_nonneg (fun j _ ↦ sq_nonneg _) fun j _ ↦
              rowL2Norm_sq_hybrid_le hT_hat hinc_rot hn_pos hr k j (ω j)
        _ ≤ ∏ _j ∈ Finset.univ.erase k, (μ₀ * (r_max : ℝ) / (d_min : ℝ)) :=
            prod_le_prod_nonneg (fun j _ ↦ by positivity) fun j _ ↦ hmode_bound j
        _ = (μ₀ * (r_max : ℝ) / (d_min : ℝ)) ^ (d - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
              Fintype.card_fin]
    have hr_pow : (r_max : ℝ) * (r_max : ℝ) ^ (d - 1) = (r_max : ℝ) ^ d := by
      conv_rhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    have hC_bound : ((r_max : ℝ) * κ₀ ^ 2 * σ_min ^ 2) *
        (μ₀ * (r_max : ℝ) / (d_min : ℝ)) ^ (d - 1) ≤ C * σ_min ^ 2 := by
      rw [div_pow (μ₀ * (r_max : ℝ)), mul_pow μ₀]
      calc ((r_max : ℝ) * κ₀ ^ 2 * σ_min ^ 2) *
            (μ₀ ^ (d - 1) * (r_max : ℝ) ^ (d - 1) / (d_min : ℝ) ^ (d - 1))
          = (κ₀ ^ 2 * μ₀ ^ (d - 1)) *
              (((r_max : ℝ) * (r_max : ℝ) ^ (d - 1)) / (d_min : ℝ) ^ (d - 1)) * σ_min ^ 2 := by
            ring
        _ = (κ₀ ^ 2 * μ₀ ^ (d - 1)) * ((r_max : ℝ) ^ d / (d_min : ℝ) ^ (d - 1)) * σ_min ^ 2 := by
            rw [hr_pow]
        _ ≤ ((2 : ℝ) ^ (4 * d) * (μ₁ * κ₀) ^ (4 * d)) *
              ((r_max : ℝ) ^ d / (d_min : ℝ) ^ (d - 1)) * σ_min ^ 2 := by
            gcongr
        _ = C * σ_min ^ 2 := by dsimp only [C]; ring
    calc |E k ω| ^ 2
        ≤ frobeniusNorm T_rot.core ^ 2 * ∏ j : Fin d, (F j).rowL2Norm (ω j) ^ 2 := h1
      _ = frobeniusNorm T_rot.core ^ 2 *
            ((ΔU k).rowL2Norm (ω k) ^ 2 *
              ∏ j ∈ Finset.univ.erase k,
                (hybridTuckerFactors T_hat.factors T_rot.factors k.1 j).rowL2Norm (ω j) ^ 2) := by
            rw [hprod_split]
      _ ≤ ((r_max : ℝ) * κ₀ ^ 2 * σ_min ^ 2) *
            (‖ΔU k‖ ^ 2 * (μ₀ * (r_max : ℝ) / (d_min : ℝ)) ^ (d - 1)) :=
          mul_le_mul hcore_sq (mul_le_mul hrow_le_frob hrest_le (by positivity) (sq_nonneg _))
            (by positivity) (by positivity)
      _ = (((r_max : ℝ) * κ₀ ^ 2 * σ_min ^ 2) *
            (μ₀ * (r_max : ℝ) / (d_min : ℝ)) ^ (d - 1)) * ‖ΔU k‖ ^ 2 := by ring
      _ ≤ (C * σ_min ^ 2) * ‖ΔU k‖ ^ 2 := mul_le_mul_of_nonneg_right hC_bound (sq_nonneg _)
      _ = C * (σ_min ^ 2 * ‖ΔU k‖ ^ 2) := by ring
  have hpt : |T_hat.eval ω - T_star.eval ω| ^ 2 ≤
      ((d : ℝ) + 1) * (|E₀ ω| ^ 2 + ∑ k : Fin d, |E k ω| ^ 2) := by
    have heq : T_hat.eval ω - T_star.eval ω = E₀ ω + ∑ k : Fin d, E k ω := by
      have := congrFun hsplit ω
      simpa only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply] using this
    rw [heq, sq_abs]
    have hcs := sq_add_sum_le_mul_sq_add_sum_sq (E₀ ω) (fun k ↦ E k ω)
    simpa only [sq_abs] using hcs
  have hsum_terms : |E₀ ω| ^ 2 + ∑ k : Fin d, |E k ω| ^ 2 ≤
      C * (frobeniusNorm ΔC ^ 2 + σ_min ^ 2 * ∑ k : Fin d, ‖ΔU k‖ ^ 2) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add hE₀_sq (Finset.sum_le_sum fun k _ ↦ ?_)
    exact (hEk_sq k).trans_eq (by ring)
  calc |T_hat.eval ω - T_star.eval ω| ^ 2
      ≤ ((d : ℝ) + 1) * (|E₀ ω| ^ 2 + ∑ k : Fin d, |E k ω| ^ 2) := hpt
    _ ≤ ((d : ℝ) + 1) * (C * (frobeniusNorm ΔC ^ 2 + σ_min ^ 2 * ∑ k : Fin d, ‖ΔU k‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_terms (by positivity)
    _ ≤ ((d : ℝ) + 1) * (C * (2 * frobeniusNorm (T_hat.eval - T_star.eval) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left halign (by positivity)) (by positivity)
    _ = ((2 : ℝ) ^ (4 * d + 1) * ((d : ℝ) + 1)) *
          ((r_max : ℝ) ^ d / (d_min : ℝ) ^ (d - 1)) * (μ₁ * κ₀) ^ (4 * d) *
          frobeniusNorm (T_hat.eval - T_star.eval) ^ 2 := by
        dsimp only [C]
        rw [pow_succ]
        ring

/-- **Slice-sparse error bound from Tucker incoherence**: under the hypotheses of
`Matrix.sq_abs_sub_le_of_hasTuckerIncoherence`, for any mode-slice `α`-sparse coordinate finset
`Ω`, restricting `T_hat.eval - T_star.eval` to `Ω` satisfies
`frobeniusNorm (coordRestrict Ω (T_hat.eval - T_star.eval)) ^ 2 ≤
  (2 ^ (4 * d + 1) * (d + 1)) * (μ₁ * κ₀) ^ (4 * d) * r_max ^ d * α *
    frobeniusNorm (T_hat.eval - T_star.eval) ^ 2`. -/
theorem sq_frobeniusNorm_coordRestrict_sub_le_of_hasTuckerIncoherence
    {d : ℕ} (hd : 0 < d) {n r : Fin d → ℕ} (hr : ∀ k : Fin d, 0 < r k)
    {T_hat T_star : TuckerDecomp d n r ℝ} {σ_min σ_max μ₁ : ℝ}
    (hT_hat : HasTuckerIncoherence T_hat ((2 * μ₁ * (σ_max / σ_min)) ^ 2))
    (hT_star : T_star.IsOrthogonal)
    (hσmin : 0 < σ_min)
    (h_sv_min : ∀ k : Fin d, σ_min ≤ (modeUnfold k T_star.eval).singularValue (r k - 1))
    (h_sv_max : ∀ k : Fin d, (modeUnfold k T_star.eval).singularValue 0 ≤ σ_max)
    (h_spiki : tensorSpikiness T_star.eval ≤ μ₁)
    (hclose : frobeniusNorm (T_hat.eval - T_star.eval) ≤
      σ_min / (16 * (d : ℝ) * Real.sqrt ((Finset.univ.sup r : ℕ) : ℝ) * (σ_max / σ_min)))
    {α : ℝ} (hα : 0 ≤ α)
    {Ω : Finset ((k : Fin d) → Fin (n k))} (hΩ : IsSliceSparseFinset α Ω) :
    let r_max : ℕ := Finset.univ.sup r
    let κ₀ : ℝ := σ_max / σ_min
    frobeniusNorm (coordRestrict Ω (T_hat.eval - T_star.eval)) ^ 2 ≤
      ((2 : ℝ) ^ (4 * d + 1) * ((d : ℝ) + 1)) * (μ₁ * κ₀) ^ (4 * d) * (r_max : ℝ) ^ d * α *
        frobeniusNorm (T_hat.eval - T_star.eval) ^ 2 := by
  intro r_max κ₀
  obtain ⟨hμ₁_ge, hκ_ge, hn_pos, R, _, heval_rot, _, hinc_rot, hcore_sq, halign⟩ :=
    tucker_incoherence_common_setup hd hr hT_hat hT_star hσmin h_sv_min h_sv_max h_spiki hclose
  let T_rot := tuckerRotate T_star R
  let μ₀ : ℝ := (2 * μ₁ * κ₀) ^ 2
  have hr_max_le : ∀ j : Fin d, (r j : ℝ) ≤ r_max := fun j ↦
    Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ j))
  let ΔC := T_hat.core - T_rot.core
  let ΔU : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ :=
    fun k ↦ T_hat.factors k - T_rot.factors k
  let E₀ : ((k : Fin d) → Fin (n k)) → ℝ := multilinearContract T_hat.factors ΔC
  let E : Fin d → ((k : Fin d) → Fin (n k)) → ℝ := fun k ↦
    multilinearContract
      (Function.update (hybridTuckerFactors T_hat.factors T_rot.factors k.1) k (ΔU k))
      T_rot.core
  have hsplit : T_hat.eval - T_star.eval = E₀ + ∑ k : Fin d, E k := by
    rw [← heval_rot, TuckerDecomp.eval_def, TuckerDecomp.eval_def,
      show multilinearContract T_hat.factors T_hat.core -
          multilinearContract T_rot.factors T_rot.core =
        (multilinearContract T_hat.factors T_hat.core -
          multilinearContract T_hat.factors T_rot.core) +
        (multilinearContract T_hat.factors T_rot.core -
          multilinearContract T_rot.factors T_rot.core) by abel,
      ← multilinearContract_sub, multilinearContract_sub_factors]
  obtain ⟨hμ₀_d, hκ_μ₀⟩ := incoherence_factor_power_bounds hd hμ₁_ge hκ_ge
  let C : ℝ := (2 : ℝ) ^ (4 * d) * (μ₁ * κ₀) ^ (4 * d) * (r_max : ℝ) ^ d * α
  have hE₀_sum : ∑ ω ∈ Ω, |E₀ ω| ^ 2 ≤ C * frobeniusNorm ΔC ^ 2 := by
    have hpt (ω : (k : Fin d) → Fin (n k)) :
        |E₀ ω| ^ 2 ≤ frobeniusNorm ΔC ^ 2 * ∏ j : Fin d, (μ₀ * (r j : ℝ) / (n j : ℝ)) := by
      refine (sq_abs_multilinearContract_le_prod_rowL2Norm_sq T_hat.factors ΔC ω).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact prod_le_prod_nonneg (fun j _ ↦ sq_nonneg _) fun j _ ↦ by
        have h := hT_hat.rowL2Norm_le j (hn_pos j) (hr j) (ω j)
        exact (pow_le_pow_left₀ (rowL2Norm_nonneg _ _) h 2).trans_eq (Real.sq_sqrt (by positivity))
    have hsum_le : ∑ ω ∈ Ω, |E₀ ω| ^ 2 ≤
        (Ω.card : ℝ) * (frobeniusNorm ΔC ^ 2 * ∏ j : Fin d, (μ₀ * (r j : ℝ) / (n j : ℝ))) :=
      (Finset.sum_le_sum fun ω _ ↦ hpt ω).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hcard_prod : (Fintype.card ((j : Fin d) → Fin (n j)) : ℝ) =
        ∏ j : Fin d, (n j : ℝ) := by
      simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
    have hΩ_card : (Ω.card : ℝ) ≤ α * ∏ j : Fin d, (n j : ℝ) :=
      (card_le_of_isSliceSparseFinset hd hΩ).trans_eq (by rw [hcard_prod])
    have hcancel : (∏ j : Fin d, (n j : ℝ)) * ∏ j : Fin d, (μ₀ * (r j : ℝ) / (n j : ℝ)) =
        ∏ j : Fin d, (μ₀ * (r j : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hn_ne : (n j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn_pos j).ne'
      field_simp [hn_ne]
    have hprod_max : ∏ j : Fin d, (μ₀ * (r j : ℝ)) ≤ (μ₀ * (r_max : ℝ)) ^ d := by
      calc ∏ j : Fin d, (μ₀ * (r j : ℝ))
          ≤ ∏ _j : Fin d, (μ₀ * (r_max : ℝ)) :=
            prod_le_prod_nonneg (fun j _ ↦ by positivity) fun j _ ↦
              mul_le_mul_of_nonneg_left (hr_max_le j) (by positivity)
        _ = (μ₀ * (r_max : ℝ)) ^ d := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hC_bound : α * (μ₀ * (r_max : ℝ)) ^ d ≤ C := by
      rw [mul_pow]
      calc α * (μ₀ ^ d * (r_max : ℝ) ^ d)
          = μ₀ ^ d * ((r_max : ℝ) ^ d * α) := by ring
        _ ≤ ((2 : ℝ) ^ (4 * d) * (μ₁ * κ₀) ^ (4 * d)) * ((r_max : ℝ) ^ d * α) :=
            mul_le_mul_of_nonneg_right hμ₀_d (by positivity)
        _ = C := by dsimp only [C]; ring
    calc ∑ ω ∈ Ω, |E₀ ω| ^ 2
        ≤ (Ω.card : ℝ) * (frobeniusNorm ΔC ^ 2 * ∏ j : Fin d, (μ₀ * (r j : ℝ) / (n j : ℝ))) :=
          hsum_le
      _ ≤ (α * ∏ j : Fin d, (n j : ℝ)) *
            (frobeniusNorm ΔC ^ 2 * ∏ j : Fin d, (μ₀ * (r j : ℝ) / (n j : ℝ))) :=
          mul_le_mul_of_nonneg_right hΩ_card (by positivity)
      _ = α * ((∏ j : Fin d, (n j : ℝ)) * ∏ j : Fin d, (μ₀ * (r j : ℝ) / (n j : ℝ))) *
            frobeniusNorm ΔC ^ 2 := by ring
      _ = α * (∏ j : Fin d, (μ₀ * (r j : ℝ))) * frobeniusNorm ΔC ^ 2 := by rw [hcancel]
      _ ≤ (α * (μ₀ * (r_max : ℝ)) ^ d) * frobeniusNorm ΔC ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_max hα) (sq_nonneg _)
      _ ≤ C * frobeniusNorm ΔC ^ 2 := mul_le_mul_of_nonneg_right hC_bound (sq_nonneg _)
  have hEk_sum (k : Fin d) : ∑ ω ∈ Ω, |E k ω| ^ 2 ≤ C * (σ_min ^ 2 * ‖ΔU k‖ ^ 2) := by
    let F := Function.update (hybridTuckerFactors T_hat.factors T_rot.factors k.1) k (ΔU k)
    let restProd : ℝ := ∏ j ∈ Finset.univ.erase k, (μ₀ * (r j : ℝ) / (n j : ℝ))
    have hpt (ω : (j : Fin d) → Fin (n j)) :
        |E k ω| ^ 2 ≤ (frobeniusNorm T_rot.core ^ 2 * restProd) * (ΔU k).rowL2Norm (ω k) ^ 2 := by
      have h1 := sq_abs_multilinearContract_le_prod_rowL2Norm_sq F T_rot.core ω
      have hprod_split : ∏ j : Fin d, (F j).rowL2Norm (ω j) ^ 2 =
          (ΔU k).rowL2Norm (ω k) ^ 2 *
            ∏ j ∈ Finset.univ.erase k,
              (hybridTuckerFactors T_hat.factors T_rot.factors k.1 j).rowL2Norm (ω j) ^ 2 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [F, Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have hrest :
          ∏ j ∈ Finset.univ.erase k,
            (hybridTuckerFactors T_hat.factors T_rot.factors k.1 j).rowL2Norm (ω j) ^ 2 ≤
            restProd :=
        prod_le_prod_nonneg (fun j _ ↦ sq_nonneg _) fun j _ ↦
          rowL2Norm_sq_hybrid_le hT_hat hinc_rot hn_pos hr k j (ω j)
      calc |E k ω| ^ 2
          ≤ frobeniusNorm T_rot.core ^ 2 * ∏ j : Fin d, (F j).rowL2Norm (ω j) ^ 2 := h1
        _ = frobeniusNorm T_rot.core ^ 2 * ((ΔU k).rowL2Norm (ω k) ^ 2 *
              ∏ j ∈ Finset.univ.erase k,
                (hybridTuckerFactors T_hat.factors T_rot.factors k.1 j).rowL2Norm (ω j) ^ 2) := by
              rw [hprod_split]
        _ ≤ frobeniusNorm T_rot.core ^ 2 * ((ΔU k).rowL2Norm (ω k) ^ 2 * restProd) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrest (sq_nonneg _)) (sq_nonneg _)
        _ = (frobeniusNorm T_rot.core ^ 2 * restProd) * (ΔU k).rowL2Norm (ω k) ^ 2 := by ring
    have hsum1 : ∑ ω ∈ Ω, |E k ω| ^ 2 ≤
        (frobeniusNorm T_rot.core ^ 2 * restProd) * ∑ ω ∈ Ω, (ΔU k).rowL2Norm (ω k) ^ 2 :=
      (Finset.sum_le_sum fun ω _ ↦ hpt ω).trans_eq (Finset.mul_sum Ω _ _).symm
    have hslice := sum_comp_le_of_isSliceSparseFinset hΩ k
      (f := fun i ↦ (ΔU k).rowL2Norm i ^ 2) fun _ ↦ sq_nonneg _
    rw [sum_rowL2Norm_sq_eq_frob_sq (ΔU k)] at hslice
    have hrest_card : (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ) =
        ∏ j ∈ Finset.univ.erase k, (n j : ℝ) := by
      simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
      refine Finset.prod_bij (fun (j : {j : Fin d // j ≠ k}) _ ↦ j.1)
        (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
        (fun a _ b _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
        fun _ _ ↦ rfl
    have hcancel_rest : (∏ j ∈ Finset.univ.erase k, (n j : ℝ)) * restProd =
        ∏ j ∈ Finset.univ.erase k, (μ₀ * (r j : ℝ)) := by
      dsimp only [restProd]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hn_ne : (n j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn_pos j).ne'
      field_simp [hn_ne]
    have hprod_rest_max :
        ∏ j ∈ Finset.univ.erase k, (μ₀ * (r j : ℝ)) ≤ (μ₀ * (r_max : ℝ)) ^ (d - 1) := by
      calc ∏ j ∈ Finset.univ.erase k, (μ₀ * (r j : ℝ))
          ≤ ∏ _j ∈ Finset.univ.erase k, (μ₀ * (r_max : ℝ)) :=
            prod_le_prod_nonneg (fun j _ ↦ by positivity) fun j _ ↦
              mul_le_mul_of_nonneg_left (hr_max_le j) (by positivity)
        _ = (μ₀ * (r_max : ℝ)) ^ (d - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
              Fintype.card_fin]
    have hr_pow : (r_max : ℝ) * (r_max : ℝ) ^ (d - 1) = (r_max : ℝ) ^ d := by
      conv_rhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    have hC_bound : ((r_max : ℝ) * κ₀ ^ 2 * σ_min ^ 2) *
        (α * (μ₀ * (r_max : ℝ)) ^ (d - 1)) ≤ C * σ_min ^ 2 := by
      rw [mul_pow μ₀]
      calc ((r_max : ℝ) * κ₀ ^ 2 * σ_min ^ 2) * (α * (μ₀ ^ (d - 1) * (r_max : ℝ) ^ (d - 1)))
          = (κ₀ ^ 2 * μ₀ ^ (d - 1)) * ((r_max : ℝ) * (r_max : ℝ) ^ (d - 1)) * α * σ_min ^ 2 := by
            ring
        _ = (κ₀ ^ 2 * μ₀ ^ (d - 1)) * (r_max : ℝ) ^ d * α * σ_min ^ 2 := by rw [hr_pow]
        _ ≤ ((2 : ℝ) ^ (4 * d) * (μ₁ * κ₀) ^ (4 * d)) * (r_max : ℝ) ^ d * α * σ_min ^ 2 := by
            gcongr
        _ = C * σ_min ^ 2 := rfl
    calc ∑ ω ∈ Ω, |E k ω| ^ 2
        ≤ (frobeniusNorm T_rot.core ^ 2 * restProd) * ∑ ω ∈ Ω, (ΔU k).rowL2Norm (ω k) ^ 2 :=
          hsum1
      _ ≤ (frobeniusNorm T_rot.core ^ 2 * restProd) *
            (α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ) * ‖ΔU k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hslice (by positivity)
      _ = frobeniusNorm T_rot.core ^ 2 *
            (α * ((∏ j ∈ Finset.univ.erase k, (n j : ℝ)) * restProd)) * ‖ΔU k‖ ^ 2 := by
            rw [hrest_card]; ring
      _ = frobeniusNorm T_rot.core ^ 2 *
            (α * ∏ j ∈ Finset.univ.erase k, (μ₀ * (r j : ℝ))) * ‖ΔU k‖ ^ 2 := by
            rw [hcancel_rest]
      _ ≤ ((r_max : ℝ) * κ₀ ^ 2 * σ_min ^ 2) *
            (α * (μ₀ * (r_max : ℝ)) ^ (d - 1)) * ‖ΔU k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hcore_sq (mul_le_mul_of_nonneg_left hprod_rest_max hα)
              (by positivity) (by positivity))
            (sq_nonneg _)
      _ ≤ (C * σ_min ^ 2) * ‖ΔU k‖ ^ 2 := mul_le_mul_of_nonneg_right hC_bound (sq_nonneg _)
      _ = C * (σ_min ^ 2 * ‖ΔU k‖ ^ 2) := by ring
  have hcoord_sq : frobeniusNorm (coordRestrict Ω (T_hat.eval - T_star.eval)) ^ 2 ≤
      ((d : ℝ) + 1) * ((∑ ω ∈ Ω, |E₀ ω| ^ 2) + ∑ k : Fin d, ∑ ω ∈ Ω, |E k ω| ^ 2) := by
    rw [sq_frobeniusNorm_coordRestrict]
    have hpt (ω : (k : Fin d) → Fin (n k)) :
        (T_hat.eval ω - T_star.eval ω) ^ 2 ≤
          ((d : ℝ) + 1) * (|E₀ ω| ^ 2 + ∑ k : Fin d, |E k ω| ^ 2) := by
      have heq : T_hat.eval ω - T_star.eval ω = E₀ ω + ∑ k : Fin d, E k ω := by
        have := congrFun hsplit ω
        simpa only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply] using this
      rw [heq]
      have hcs := sq_add_sum_le_mul_sq_add_sum_sq (E₀ ω) (fun k ↦ E k ω)
      simpa only [sq_abs] using hcs
    calc ∑ ω ∈ Ω, (T_hat.eval ω - T_star.eval ω) ^ 2
        ≤ ∑ ω ∈ Ω, ((d : ℝ) + 1) * (|E₀ ω| ^ 2 + ∑ k : Fin d, |E k ω| ^ 2) :=
          Finset.sum_le_sum fun ω _ ↦ hpt ω
      _ = ((d : ℝ) + 1) * ∑ ω ∈ Ω, (|E₀ ω| ^ 2 + ∑ k : Fin d, |E k ω| ^ 2) :=
          (Finset.mul_sum Ω _ _).symm
      _ = ((d : ℝ) + 1) * ((∑ ω ∈ Ω, |E₀ ω| ^ 2) + ∑ k : Fin d, ∑ ω ∈ Ω, |E k ω| ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hsum_terms : (∑ ω ∈ Ω, |E₀ ω| ^ 2) + ∑ k : Fin d, ∑ ω ∈ Ω, |E k ω| ^ 2 ≤
      C * (frobeniusNorm ΔC ^ 2 + σ_min ^ 2 * ∑ k : Fin d, ‖ΔU k‖ ^ 2) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add hE₀_sum (Finset.sum_le_sum fun k _ ↦ ?_)
    exact (hEk_sum k).trans_eq (by ring)
  calc frobeniusNorm (coordRestrict Ω (T_hat.eval - T_star.eval)) ^ 2
      ≤ ((d : ℝ) + 1) * ((∑ ω ∈ Ω, |E₀ ω| ^ 2) + ∑ k : Fin d, ∑ ω ∈ Ω, |E k ω| ^ 2) := hcoord_sq
    _ ≤ ((d : ℝ) + 1) * (C * (frobeniusNorm ΔC ^ 2 + σ_min ^ 2 * ∑ k : Fin d, ‖ΔU k‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_terms (by positivity)
    _ ≤ ((d : ℝ) + 1) * (C * (2 * frobeniusNorm (T_hat.eval - T_star.eval) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left halign (by positivity)) (by positivity)
    _ = ((2 : ℝ) ^ (4 * d + 1) * ((d : ℝ) + 1)) *
          (μ₁ * κ₀) ^ (4 * d) * (r_max : ℝ) ^ d * α *
          frobeniusNorm (T_hat.eval - T_star.eval) ^ 2 := by
        dsimp only [C]
        rw [pow_succ]
        ring

end EntrywiseAndSliceBounds

/-! ### 4. Concrete `Fin 2 × Fin 2` Non-Vacuity Witnesses -/

section Witnesses

private def finTwoPairEquiv : ((k : Fin 2) → Fin (![2, 2] k)) ≃ Fin 2 × Fin 2 where
  toFun ω := (ω 0, ω 1)
  invFun p k := match k with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
  left_inv ω := funext fun k ↦ by fin_cases k <;> rfl
  right_inv _ := rfl

private lemma sum_finTwoPair (f : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ) :
    ∑ ω, f ω = (f (finTwoPairEquiv.symm (0, 0)) + f (finTwoPairEquiv.symm (0, 1))) +
      (f (finTwoPairEquiv.symm (1, 0)) + f (finTwoPairEquiv.symm (1, 1))) := by
  rw [← Fintype.sum_equiv finTwoPairEquiv.symm (fun p ↦ f (finTwoPairEquiv.symm p)) _
    fun _ ↦ rfl]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma fin_two_const_tucker_data :
    let n : Fin 2 → ℕ := ![2, 2]
    let r : Fin 2 → ℕ := ![1, 1]
    let U : (k : Fin 2) → Matrix (Fin (n k)) (Fin (r k)) ℝ := fun k ↦
      (constUnitColMatrix (n k)).submatrix id (Fin.cast (by fin_cases k <;> rfl))
    let T_star : TuckerDecomp 2 n r ℝ := ⟨fun _ ↦ 2, U⟩
    T_star.eval = (fun _ ↦ 1) ∧
      T_star.IsOrthogonal ∧
      frobeniusNorm T_star.eval = 2 ∧
      tensorSpikiness T_star.eval ≤ 1 ∧
      (∀ k : Fin 2, (modeUnfold k T_star.eval).rank ≤ r k) ∧
      (∀ k : Fin 2, 2 ≤ (modeUnfold k T_star.eval).singularValue (r k - 1)) ∧
      (∀ k : Fin 2, (modeUnfold k T_star.eval).singularValue 0 ≤ 2) := by
  intro n r U T_star
  have hT : T_star.IsOrthogonal := fun k ↦ by
    fin_cases k <;> exact isOrthonormalCols_constUnitColMatrix (by decide)
  have huniq : (Finset.univ : Finset ((k : Fin 2) → Fin (r k))) =
      {fun k ↦ ⟨0, by fin_cases k <;> decide⟩} := by
    ext idx
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext k
    exact Fin.ext (by have hk := (idx k).2; fin_cases k <;> simp_all [r])
  have heval_one : T_star.eval = fun _ ↦ 1 := by
    ext ω
    rw [TuckerDecomp.eval_apply, huniq, Finset.sum_singleton, Fin.prod_univ_two]
    simp only [T_star, U, n, submatrix_apply, constUnitColMatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hcore_frob : frobeniusNorm T_star.core = 2 := by
    rw [frobeniusNorm_def, frobeniusInner_def, huniq, Finset.sum_singleton]
    have h1 : T_star.core (fun k ↦ ⟨0, by fin_cases k <;> decide⟩) = 2 := rfl
    rw [h1, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hfrob : frobeniusNorm T_star.eval = 2 :=
    (T_star.frobeniusNorm_eval_eq_frobeniusNorm_core hT).trans hcore_frob
  have hspiki : tensorSpikiness T_star.eval ≤ 1 := by
    rw [tensorSpikiness_def, hfrob]
    have hsup : coordSupNorm T_star.eval ≤ 1 :=
      (coordSupNorm_le_iff zero_le_one).mpr fun ω ↦ by rw [heval_one]; norm_num
    rw [show Fintype.card ((k : Fin 2) → Fin (n k)) = 4 by decide,
      show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    linarith
  have hcore_sv0 : ∀ k : Fin 2, (modeUnfold k T_star.core).singularValue 0 = 2 := fun k ↦ by
    have hM_norm : ‖modeUnfold k T_star.core‖ = 2 :=
      (frobeniusNorm_modeUnfold_eq k T_star.core).trans hcore_frob
    refine le_antisymm ((singularValue_zero_eq_spectralNorm _).trans_le
      ((spectralNorm_le_frobenius_norm _).trans_eq hM_norm)) ?_
    have hrk1 : (modeUnfold k T_star.core).rank ≤ 1 := by
      have hcard := Matrix.rank_le_card_height (modeUnfold k T_star.core)
      have hr1 : Fintype.card (Fin (r k)) = 1 := by fin_cases k <;> rfl
      rwa [hr1] at hcard
    have h1 := frobeniusNorm_eval_le_sqrt_mul_sv0 T_star.core k hrk1
    rwa [hcore_frob, Nat.cast_one, Real.sqrt_one, one_mul] at h1
  have hsv_eq : ∀ (k : Fin 2) (m : ℕ),
      (modeUnfold k T_star.core).singularValue m = (modeUnfold k T_star.eval).singularValue m :=
    fun k m ↦ by
      rw [TuckerDecomp.eval_def, modeUnfold_multilinearContract,
        (IsOrthonormalCols.modeKronOp fun j : {j : Fin 2 // j ≠ k} ↦
          hT j.1).singularValue_mul_transpose_right,
        (hT k).singularValue_mul_left]
  have hmin : ∀ k : Fin 2, 2 ≤ (modeUnfold k T_star.eval).singularValue (r k - 1) := fun k ↦ by
    have hrk : r k - 1 = 0 := by fin_cases k <;> rfl
    rw [hrk, ← hsv_eq k 0, hcore_sv0 k]
  have hmax : ∀ k : Fin 2, (modeUnfold k T_star.eval).singularValue 0 ≤ 2 := fun k ↦ by
    rw [← hsv_eq k 0, hcore_sv0 k]
  exact ⟨heval_one, hT, hfrob, hspiki, fun k ↦ T_star.rank_modeUnfold_eval_le k, hmin, hmax⟩

/-- Non-vacuity witness for `Matrix.exists_tuckerDecomp_tensorTrim_hasTuckerIncoherence` and
`Matrix.frobeniusNorm_tensorTrim_sub_le` on a nontrivial `2 × 2` rank-`(1, 1)` tensor
`T_star = 1` with nonzero perturbation `W ≠ T_star` at Frobenius distance `1 / 16 ≤ 2 / 8`. -/
theorem exists_tensorTrim_incoherence_bound_fin_two :
    ∃ (T_star W : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ),
      T_star ≠ 0 ∧
      W ≠ T_star ∧
      (∀ k : Fin 2, (modeUnfold k T_star).rank ≤ ![1, 1] k) ∧
      (∀ k : Fin 2, (2 : ℝ) ≤ (modeUnfold k T_star).singularValue (![1, 1] k - 1)) ∧
      (∀ k : Fin 2, (modeUnfold k T_star).singularValue 0 ≤ 2) ∧
      tensorSpikiness T_star ≤ 1 ∧
      frobeniusNorm (W - T_star) = 1 / 16 ∧
      frobeniusNorm (W - T_star) ≤ (2 : ℝ) / 8 ∧
      (let ζ : ℝ := (16 / 7 : ℝ) * 1 * frobeniusNorm W /
          Real.sqrt (Fintype.card ((k : Fin 2) → Fin (![2, 2] k)) : ℝ);
        (∃ T_trim : TuckerDecomp 2 ![2, 2] ![1, 1] ℝ,
          T_trim.eval = tensorTrim ζ ![1, 1] W ∧
            HasTuckerIncoherence T_trim ((2 * 1 * (2 / 2 : ℝ)) ^ 2)) ∧
        frobeniusNorm (tensorTrim ζ ![1, 1] W - T_star) ≤
          frobeniusNorm (W - T_star) +
            hosvdPerturbConst 2 * Real.sqrt ((Finset.univ.sup (![1, 1] : Fin 2 → ℕ) : ℕ) : ℝ) *
              frobeniusNorm (W - T_star) ^ 2 / 2) := by
  obtain ⟨heval_one, _, _, hspiki, hrank, hmin, hmax⟩ := fin_two_const_tucker_data
  let U : (k : Fin 2) → Matrix (Fin (![2, 2] k)) (Fin (![1, 1] k)) ℝ := fun k ↦
    (constUnitColMatrix (![2, 2] k)).submatrix id (Fin.cast (by fin_cases k <;> rfl))
  let T_base : TuckerDecomp 2 ![2, 2] ![1, 1] ℝ := ⟨fun _ ↦ 2, U⟩
  let T_star : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ := T_base.eval
  let W : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ := fun ω ↦
    if (ω 0 : ℕ) = 0 ∧ (ω 1 : ℕ) = 0 then (17 / 16 : ℝ) else 1
  have hT_ne : T_star ≠ 0 := fun h ↦ by
    have h0 := congrFun h (finTwoPairEquiv.symm (0, 0))
    rw [show T_star = T_base.eval from rfl, heval_one] at h0
    norm_num at h0
  have hfrob_diff : frobeniusNorm (W - T_star) = 1 / 16 := by
    rw [show T_star = fun _ ↦ 1 from heval_one,
      frobeniusNorm_def, frobeniusInner_def, sum_finTwoPair]
    simp only [Pi.sub_apply, W, finTwoPairEquiv, Equiv.coe_fn_symm_mk,
      Fin.val_zero, Fin.val_one]
    norm_num
    rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hW_ne : W ≠ T_star := fun h ↦ by
    rw [h, sub_self, frobeniusNorm_zero] at hfrob_diff
    norm_num at hfrob_diff
  have hW_bound : frobeniusNorm (W - T_star) ≤ (2 : ℝ) / 8 := by rw [hfrob_diff]; norm_num
  have hr_pos : ∀ k : Fin 2, 0 < (![1, 1] : Fin 2 → ℕ) k := fun k ↦ by fin_cases k <;> decide
  exact ⟨T_star, W, hT_ne, hW_ne, hrank, hmin, hmax, hspiki, hfrob_diff, hW_bound,
    exists_tuckerDecomp_tensorTrim_hasTuckerIncoherence zero_lt_two hr_pos (by norm_num)
      hrank hmin hmax hspiki hW_bound,
    frobeniusNorm_tensorTrim_sub_le zero_lt_two (by norm_num) hrank hmin hspiki hW_bound⟩

private lemma fin_two_perturbed_tucker_data :
    let n : Fin 2 → ℕ := ![2, 2]
    let r : Fin 2 → ℕ := ![1, 1]
    let U : (k : Fin 2) → Matrix (Fin (n k)) (Fin (r k)) ℝ := fun k ↦
      (constUnitColMatrix (n k)).submatrix id (Fin.cast (by fin_cases k <;> rfl))
    let T_star : TuckerDecomp 2 n r ℝ := ⟨fun _ ↦ 2, U⟩
    let T_hat : TuckerDecomp 2 n r ℝ := ⟨fun _ ↦ 2 + 1 / 16, U⟩
    T_star.eval ≠ 0 ∧
      T_hat.eval ≠ T_star.eval ∧
      (∀ ω : (k : Fin 2) → Fin (n k), T_hat.eval ω - T_star.eval ω = 1 / 32) ∧
      HasTuckerIncoherence T_hat ((2 * 1 * (2 / 2 : ℝ)) ^ 2) ∧
      T_star.IsOrthogonal ∧
      (∀ k : Fin 2, (2 : ℝ) ≤ (modeUnfold k T_star.eval).singularValue (r k - 1)) ∧
      (∀ k : Fin 2, (modeUnfold k T_star.eval).singularValue 0 ≤ 2) ∧
      tensorSpikiness T_star.eval ≤ 1 ∧
      frobeniusNorm (T_hat.eval - T_star.eval) ≤
        (2 : ℝ) / (16 * (2 : ℝ) * Real.sqrt ((Finset.univ.sup r : ℕ) : ℝ) * (2 / 2 : ℝ)) := by
  intro n r U T_star T_hat
  obtain ⟨heval_one, hT_star, hfrob_star, hspiki, _, hmin, hmax⟩ := fin_two_const_tucker_data
  have hT_star_ne : T_star.eval ≠ 0 := fun h ↦ by
    have h0 := congrFun h (finTwoPairEquiv.symm (0, 0))
    rw [show T_star.eval = (fun _ ↦ 1) from heval_one] at h0
    norm_num at h0
  have hdiff_eval : T_hat.eval - T_star.eval = ((1 / 16 : ℝ) / 2) • T_star.eval := by
    rw [TuckerDecomp.eval_def, TuckerDecomp.eval_def, ← multilinearContract_sub,
      show T_hat.core - T_star.core = ((1 / 16 : ℝ) / 2) • T_star.core by
        ext _; simp [T_hat, T_star],
      multilinearContract_smul]
  have hpt : ∀ ω : (k : Fin 2) → Fin (n k), T_hat.eval ω - T_star.eval ω = 1 / 32 := fun ω ↦ by
    have h0 := congrFun hdiff_eval ω
    have hstar : T_star.eval ω = 1 := congrFun heval_one ω
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hstar] at h0
    linarith
  have hfrob_diff : frobeniusNorm (T_hat.eval - T_star.eval) = 1 / 16 := by
    rw [hdiff_eval, frobeniusNorm_smul, abs_of_nonneg (by norm_num), hfrob_star]
    norm_num
  have hne : T_hat.eval ≠ T_star.eval := fun h ↦ by
    rw [h, sub_self, frobeniusNorm_zero] at hfrob_diff
    norm_num at hfrob_diff
  have hclose : frobeniusNorm (T_hat.eval - T_star.eval) ≤
      (2 : ℝ) / (16 * (2 : ℝ) * Real.sqrt ((Finset.univ.sup r : ℕ) : ℝ) * (2 / 2 : ℝ)) := by
    have hsup : (Finset.univ.sup r : ℕ) = 1 := by decide
    rw [hfrob_diff, hsup]
    norm_num
  have hinc_hat : HasTuckerIncoherence T_hat ((2 * 1 * (2 / 2 : ℝ)) ^ 2) := by
    refine hasTuckerIncoherence_iff.mpr ⟨hT_star, fun k ↦ ?_⟩
    have hinc1 := hasTuckerIncoherence_of_tensorSpikiness_le hT_star
      (fun j ↦ by fin_cases j <;> decide) (by norm_num) hmin hmax hspiki
    refine ((hasTuckerIncoherence_iff.mp hinc1).2 k).trans ?_
    norm_num
  exact ⟨hT_star_ne, hne, hpt, hinc_hat, hT_star, hmin, hmax, hspiki, hclose⟩

/-- Non-vacuity witness for `Matrix.sq_abs_sub_le_of_hasTuckerIncoherence` on distinct `2 × 2`
rank-`(1, 1)` orthogonal Tucker decompositions `T_hat` and `T_star` at closeness boundary
`frobeniusNorm (T_hat.eval - T_star.eval) = 1 / 16`. -/
theorem exists_sq_abs_sub_of_hasTuckerIncoherence_fin_two :
    ∃ (T_hat T_star : TuckerDecomp 2 ![2, 2] ![1, 1] ℝ),
      T_star.eval ≠ 0 ∧
      T_hat.eval ≠ T_star.eval ∧
      HasTuckerIncoherence T_hat ((2 * 1 * (2 / 2 : ℝ)) ^ 2) ∧
      T_star.IsOrthogonal ∧
      (∀ k : Fin 2, (2 : ℝ) ≤ (modeUnfold k T_star.eval).singularValue (![1, 1] k - 1)) ∧
      (∀ k : Fin 2, (modeUnfold k T_star.eval).singularValue 0 ≤ 2) ∧
      tensorSpikiness T_star.eval ≤ 1 ∧
      frobeniusNorm (T_hat.eval - T_star.eval) ≤
        (2 : ℝ) / (16 * (2 : ℝ) * Real.sqrt ((Finset.univ.sup (![1, 1] : Fin 2 → ℕ) : ℕ) : ℝ) *
          (2 / 2 : ℝ)) ∧
      ∀ ω : (k : Fin 2) → Fin (![2, 2] k),
        |T_hat.eval ω - T_star.eval ω| ^ 2 ≤
          ((2 : ℝ) ^ (4 * 2 + 1) * ((2 : ℝ) + 1)) *
            (((Finset.univ.sup (![1, 1] : Fin 2 → ℕ) : ℕ) : ℝ) ^ 2 /
              ((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, zero_lt_two⟩⟩)
                ![2, 2] : ℕ) : ℝ) ^ (2 - 1)) *
            (1 * (2 / 2 : ℝ)) ^ (4 * 2) * frobeniusNorm (T_hat.eval - T_star.eval) ^ 2 := by
  let U : (k : Fin 2) → Matrix (Fin (![2, 2] k)) (Fin (![1, 1] k)) ℝ := fun k ↦
    (constUnitColMatrix (![2, 2] k)).submatrix id (Fin.cast (by fin_cases k <;> rfl))
  let T_star : TuckerDecomp 2 ![2, 2] ![1, 1] ℝ := ⟨fun _ ↦ 2, U⟩
  let T_hat : TuckerDecomp 2 ![2, 2] ![1, 1] ℝ := ⟨fun _ ↦ 2 + 1 / 16, U⟩
  obtain ⟨hT_star_ne, hne, _, hinc_hat, hT_star, hmin, hmax, hspiki, hclose⟩ :=
    fin_two_perturbed_tucker_data
  have hr_pos : ∀ k : Fin 2, 0 < (![1, 1] : Fin 2 → ℕ) k := fun k ↦ by fin_cases k <;> decide
  exact ⟨T_hat, T_star, hT_star_ne, hne, hinc_hat, hT_star, hmin, hmax, hspiki, hclose,
    sq_abs_sub_le_of_hasTuckerIncoherence zero_lt_two hr_pos hinc_hat hT_star (by norm_num)
      hmin hmax hspiki hclose⟩

/-- Non-vacuity witness for `Matrix.sq_frobeniusNorm_coordRestrict_sub_le_of_hasTuckerIncoherence`
on the diagonal slice-sparse finset `Ω = tensorSupport idTensorFinTwo` (`α = 1 / 2`) with
`0 < frobeniusNorm (coordRestrict Ω (T_hat.eval - T_star.eval))`. -/
theorem exists_sq_frobeniusNorm_coordRestrict_fin_two :
    ∃ (T_hat T_star : TuckerDecomp 2 ![2, 2] ![1, 1] ℝ)
      (Ω : Finset ((k : Fin 2) → Fin (![2, 2] k))),
      T_hat.eval ≠ T_star.eval ∧
      IsSliceSparseFinset (1 / 2 : ℝ) Ω ∧
      0 < frobeniusNorm (coordRestrict Ω (T_hat.eval - T_star.eval)) ∧
      frobeniusNorm (coordRestrict Ω (T_hat.eval - T_star.eval)) ^ 2 ≤
        ((2 : ℝ) ^ (4 * 2 + 1) * ((2 : ℝ) + 1)) * (1 * (2 / 2 : ℝ)) ^ (4 * 2) *
          ((Finset.univ.sup (![1, 1] : Fin 2 → ℕ) : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) *
          frobeniusNorm (T_hat.eval - T_star.eval) ^ 2 := by
  let U : (k : Fin 2) → Matrix (Fin (![2, 2] k)) (Fin (![1, 1] k)) ℝ := fun k ↦
    (constUnitColMatrix (![2, 2] k)).submatrix id (Fin.cast (by fin_cases k <;> rfl))
  let T_star : TuckerDecomp 2 ![2, 2] ![1, 1] ℝ := ⟨fun _ ↦ 2, U⟩
  let T_hat : TuckerDecomp 2 ![2, 2] ![1, 1] ℝ := ⟨fun _ ↦ 2 + 1 / 16, U⟩
  obtain ⟨_, hne, hpt, hinc_hat, hT_star, hmin, hmax, hspiki, hclose⟩ :=
    fin_two_perturbed_tucker_data
  let Ω : Finset ((k : Fin 2) → Fin (![2, 2] k)) := tensorSupport idTensorFinTwo
  have hΩ : IsSliceSparseFinset (1 / 2 : ℝ) Ω :=
    (isSliceSparseFinset_tensorSupport_iff idTensorFinTwo).mpr idTensorFinTwo_mem_sliceSparseSet.2.2
  have hpos_rest : 0 < frobeniusNorm (coordRestrict Ω (T_hat.eval - T_star.eval)) := by
    by_contra hle
    have h0 : frobeniusNorm (coordRestrict Ω (T_hat.eval - T_star.eval)) = 0 :=
      le_antisymm (not_lt.mp hle) (frobeniusNorm_nonneg _)
    have hfun0 : coordRestrict Ω (T_hat.eval - T_star.eval) = 0 :=
      (frobeniusNorm_eq_zero _).mp h0
    have hmem : finTwoPairEquiv.symm (0, 0) ∈ Ω := by
      simp [Ω, mem_tensorSupport_iff, idTensorFinTwo_apply, finTwoPairEquiv]
    have hval0 : (T_hat.eval - T_star.eval) (finTwoPairEquiv.symm (0, 0)) = 0 := by
      have h1 := congrFun hfun0 (finTwoPairEquiv.symm (0, 0))
      simpa [coordRestrict_apply_of_mem hmem] using h1
    have h32 := hpt (finTwoPairEquiv.symm (0, 0))
    change T_hat.eval (finTwoPairEquiv.symm (0, 0)) -
      T_star.eval (finTwoPairEquiv.symm (0, 0)) = 1 / 32 at h32
    rw [Pi.sub_apply] at hval0
    linarith
  have hr_pos : ∀ k : Fin 2, 0 < (![1, 1] : Fin 2 → ℕ) k := fun k ↦ by fin_cases k <;> decide
  exact ⟨T_hat, T_star, Ω, hne, hΩ, hpos_rest,
    sq_frobeniusNorm_coordRestrict_sub_le_of_hasTuckerIncoherence zero_lt_two hr_pos
      hinc_hat hT_star (by norm_num) hmin hmax hspiki hclose (by norm_num) hΩ⟩

end Witnesses

end Matrix
