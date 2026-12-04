module

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.OrthogonalSVD

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Tensor-Train Truncation, Adaptive Quasi-Optimality, and Additive Quantum-Number Sectors

Rank-prescribed and tolerance-prescribed sequential TT-SVD truncation on uniform-mode real tensors
`X : (Fin d → Fin n) → ℝ`, Euclidean and operator-weighted quasi-optimality, simultaneous per-bond
adaptive rank optimality, and block-diagonal truncation preserving additive `U(1)` sectors.

## Main declarations

- `TensorTrain.tensorEuclideanEquiv`, `TensorTrain.ttRankVec`, `TensorTrain.suffixMat`,
  `TensorTrain.unfolding_eval_eq_prefixMat_mul_suffixMat`, `TensorTrain.maxTTRank`.
- `TensorTrain.InQuantumSector`, `TensorTrain.IsSectorGradedTT`, `TensorTrain.sectorTTTruncRanks`,
  `TensorTrain.sectorTTTruncTol`, `TensorTrain.isSectorGradedTT_sectorTTTruncRanksTT`,
  `TensorTrain.norm_sub_sectorTTTruncRanks_le`, `TensorTrain.norm_sub_sectorTTTruncTol_le`,
  `TensorTrain.ttRankVec_sectorTTTruncTol_le_of_dist_le`.
- `TensorTrain.ttTruncRanksTT`, `TensorTrain.ttTruncRanks`,
  `TensorTrain.sq_norm_sub_ttTruncRanks_le_sum_singularValues`,
  `TensorTrain.norm_sub_ttTruncRanks_le`, `TensorTrain.ttTruncRanks_eq_self_of_ttRankVec_le`,
  `TensorTrain.exists_leftOrthogonal_eval_eq_and_rank_eq`,
  `TensorTrain.sqrt_inner_sub_ttTruncRanks_le`.
- `TensorTrain.ttTruncTolTT`, `TensorTrain.ttTruncTol`, `TensorTrain.norm_sub_ttTruncTol_le`,
  `TensorTrain.ttRankVec_ttTruncTol_le_of_dist_le`,
  `TensorTrain.maxTTRank_ttTruncTol_le_of_dist_le`.
- `TensorTrain.ghzWeighted3`, `TensorTrain.norm_sub_ttTruncRanks_one_ghzWeighted3_bounds`,
  `TensorTrain.wState3`, `TensorTrain.maxTTRank_wState3`,
  `TensorTrain.sectorTTTruncRanks_one_wState3_spec`.
-/

public section

open scoped InnerProductSpace Kronecker Matrix

namespace TensorTrain

/-! ### 1. Euclidean `L²` bridge, unfolding rank vector, suffix contractions, and max TT rank -/

section RankProfile

/-- Canonical `ℝ`-linear equivalence identifying `(Fin d → Fin n) → ℝ` with
`EuclideanSpace ℝ (Fin d → Fin n)`. -/
def tensorEuclideanEquiv (d n : ℕ) :
    ((Fin d → Fin n) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d → Fin n) :=
  (WithLp.linearEquiv 2 ℝ ((Fin d → Fin n) → ℝ)).symm
/-- Definitional expansion of `TensorTrain.tensorEuclideanEquiv`. -/
theorem tensorEuclideanEquiv_def (d n : ℕ) :
    tensorEuclideanEquiv d n = (WithLp.linearEquiv 2 ℝ ((Fin d → Fin n) → ℝ)).symm := by rfl
@[simp, grind =] theorem ofLp_tensorEuclideanEquiv (d n : ℕ) (X : (Fin d → Fin n) → ℝ)
    (α : Fin d → Fin n) : (tensorEuclideanEquiv d n X).ofLp α = X α := by rfl
@[simp, grind =] theorem tensorEuclideanEquiv_symm_apply (d n : ℕ)
    (z : EuclideanSpace ℝ (Fin d → Fin n)) (α : Fin d → Fin n) :
    (tensorEuclideanEquiv d n).symm z α = z.ofLp α := by rfl
@[simp, grind =] theorem inner_tensorEuclideanEquiv (d n : ℕ) (X Y : (Fin d → Fin n) → ℝ) :
    ⟪tensorEuclideanEquiv d n X, tensorEuclideanEquiv d n Y⟫_ℝ = Matrix.frobeniusInner X Y := by
  rw [PiLp.inner_apply, Matrix.frobeniusInner_def]
  exact Finset.sum_congr rfl fun α _ ↦ by simp [mul_comm]
@[simp, grind =] theorem norm_tensorEuclideanEquiv (d n : ℕ) (X : (Fin d → Fin n) → ℝ) :
    ‖tensorEuclideanEquiv d n X‖ = Matrix.frobeniusNorm X := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Matrix.frobeniusNorm_nonneg X)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def]
  exact Finset.sum_congr rfl fun α _ ↦ by simp [Real.norm_eq_abs, sq]
variable {d n : ℕ}
/-- Euclidean norm of `X` equals the Frobenius norm of `unfolding k hk X` (`k ≤ d`). -/
theorem norm_tensorEuclideanEquiv_eq_frobNorm_unfolding (k : ℕ) (hk : k ≤ d)
    (X : (Fin d → Fin n) → ℝ) :
    ‖tensorEuclideanEquiv d n X‖ = PaperLib.Matrix.frobNorm (unfolding k hk X) := by
  rw [norm_tensorEuclideanEquiv, frobNorm_unfolding]
/-- Squared Euclidean norm of `X` equals the squared Frobenius norm of `unfolding k hk X`. -/
theorem sq_norm_tensorEuclideanEquiv_eq_frobNorm_sq_unfolding (k : ℕ) (hk : k ≤ d)
    (X : (Fin d → Fin n) → ℝ) :
    ‖tensorEuclideanEquiv d n X‖ ^ 2 = PaperLib.Matrix.frobNorm (unfolding k hk X) ^ 2 := by
  rw [norm_tensorEuclideanEquiv_eq_frobNorm_unfolding k hk X]
/-- Interior **TT unfolding rank vector** `k ↦ (unfolding (k.1 + 1) _ X).rank` of `X`. -/
noncomputable def ttRankVec (X : (Fin d → Fin n) → ℝ) : Fin (d - 1) → ℕ :=
  fun k ↦ (unfolding (k.1 + 1) (by omega) X).rank
/-- Definitional expansion of `TensorTrain.ttRankVec`. -/
theorem ttRankVec_def (X : (Fin d → Fin n) → ℝ) :
    ttRankVec X = fun k : Fin (d - 1) ↦ (unfolding (k.1 + 1) (by omega) X).rank := by rfl
@[simp, grind =] theorem ttRankVec_apply (X : (Fin d → Fin n) → ℝ) (k : Fin (d - 1)) :
    ttRankVec X k = (unfolding (k.1 + 1) (by omega) X).rank := by rfl
/-- The TT unfolding rank vector of `0` is `0`. -/
@[simp] theorem ttRankVec_zero : ttRankVec (0 : (Fin d → Fin n) → ℝ) = 0 := by ext k; simp
/-- Nonzero scalar multiplication preserves `TensorTrain.ttRankVec`. -/
theorem ttRankVec_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (X : (Fin d → Fin n) → ℝ) :
    ttRankVec (c • X) = ttRankVec X := by
  ext k; rw [ttRankVec_apply, ttRankVec_apply, unfolding_smul,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)]
/-- Subadditivity of `TensorTrain.ttRankVec` under tensor addition. -/
theorem ttRankVec_add_le (X Y : (Fin d → Fin n) → ℝ) (k : Fin (d - 1)) :
    ttRankVec (X + Y) k ≤ ttRankVec X k + ttRankVec Y k := by
  rw [ttRankVec_apply, ttRankVec_apply, ttRankVec_apply, unfolding_add, Matrix.rank, Matrix.rank,
    Matrix.rank, Matrix.mulVecLin_add]
  have hle := Submodule.finrank_mono (LinearMap.range_add_le
    (unfolding (k.1 + 1) (by omega) X).mulVecLin (unfolding (k.1 + 1) (by omega) Y).mulVecLin)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (unfolding (k.1 + 1) (by omega) X).mulVecLin)
    (LinearMap.range (unfolding (k.1 + 1) (by omega) Y).mulVecLin)
  omega
/-- Recursive suffix contraction matrix `G.suffixMat m hm` of `G : TensorTrain d n` (`m ≤ d`). -/
def suffixMat (G : TensorTrain d n) (m : ℕ) (hm : m ≤ d) :
    Matrix (Fin (G.rank ⟨m, Nat.lt_succ_of_le hm⟩)) (Fin (d - m) → Fin n) ℝ :=
  if hlt : m < d then
    Matrix.of fun α c ↦
      let xb := (finSuffixStepEquiv d m hlt).symm c
      ∑ β : Fin (G.rank ⟨m + 1, Nat.lt_succ_of_le hlt⟩),
        G.core ⟨m, hlt⟩ (α, xb.1) β * G.suffixMat (m + 1) hlt β xb.2
  else Matrix.of fun _ _ ↦ 1
termination_by d - m
decreasing_by omega
private lemma suffix_induction {d : ℕ} (P : (m : ℕ) → m ≤ d → Prop) (hd : P d le_rfl)
    (hstep : ∀ m (hlt : m < d), P (m + 1) hlt → P m hlt.le) (m : ℕ) (hm : m ≤ d) : P m hm := by
  generalize hk : d - m = k
  induction k generalizing m with
  | zero => have hmd : m = d := by omega
            subst hmd; exact hd
  | succ k ih => have hlt : m < d := by omega
                 exact hstep m hlt (ih (m + 1) hlt (by omega))
/-- **Prefix–suffix unfolding factorization**: `unfolding m hm G.eval = G.prefixMat m hm *
G.suffixMat m hm` for every `m ≤ d`. -/
theorem unfolding_eval_eq_prefixMat_mul_suffixMat (G : TensorTrain d n) (m : ℕ) (hm : m ≤ d) :
    unfolding m hm G.eval = G.prefixMat m hm * G.suffixMat m hm := by
  refine suffix_induction (fun m hm ↦ unfolding m hm G.eval = G.prefixMat m hm * G.suffixMat m hm)
    ?_ ?_ m hm
  · have hsuf : G.suffixMat d le_rfl = Matrix.of fun _ _ ↦ 1 := by rw [suffixMat]; simp
    ext a b; rw [unfolding_apply, eval_eq_prefixMat_last, Matrix.mul_apply, hsuf]
    have hsplit : (finSplitEquiv d d le_rfl).symm (a, b) = a :=
      funext fun t ↦ by simp [finSplitEquiv_symm_apply, t.2]
    rw [hsplit]; symm
    let idx0 : Fin (G.rank ⟨d, Nat.lt_succ_self d⟩) := G.lastRankIdx
    refine (Finset.sum_eq_single idx0 ?_ ?_).trans (by simp [idx0])
    · intro α _ hα
      have hr : G.rank (Fin.last d) = 1 := G.rank_last
      have h1 : α.1 < G.rank (Fin.last d) := α.2
      have h2 : idx0.1 < G.rank (Fin.last d) := idx0.2
      exact False.elim (hα (Fin.ext (by omega)))
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro m hlt ih
    have hsuf : G.suffixMat m hlt.le = Matrix.of fun α c ↦
        let xb := (finSuffixStepEquiv d m hlt).symm c
        ∑ β : Fin (G.rank ⟨m + 1, Nat.lt_succ_of_le hlt⟩),
          G.core ⟨m, hlt⟩ (α, xb.1) β * G.suffixMat (m + 1) hlt β xb.2 := by
      rw [suffixMat]; simp [hlt]
    ext a c; let xb := (finSuffixStepEquiv d m hlt).symm c
    conv_lhs => rw [← (finSuffixStepEquiv d m hlt).apply_symm_apply c,
      ← unfolding_succ_prefixStep m hlt G.eval a xb.1 xb.2]
    rw [ih, Matrix.mul_apply, Matrix.mul_apply, hsuf]; simp only [Matrix.of_apply]
    have hpref : ∀ β, G.prefixMat (m + 1) hlt (finPrefixStepEquiv m (a, xb.1)) β =
        ∑ α : Fin (G.rank ⟨m, Nat.lt_succ_of_le hlt.le⟩),
          G.prefixMat m hlt.le a α * G.core ⟨m, hlt⟩ (α, xb.1) β := fun β ↦ by
      rw [prefixMat_succ_apply]
      have ha : (fun i : Fin m ↦ finPrefixStepEquiv m (a, xb.1) i.castSucc) = a :=
        funext fun i ↦ by simp [finPrefixStepEquiv_apply, i.2]
      rw [ha, show finPrefixStepEquiv m (a, xb.1) (Fin.last m) = xb.1 by
        simp [finPrefixStepEquiv_apply]]
    simp_rw [hpref, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
/-- Every interior unfolding rank `ttRankVec T.eval k` is bounded by `T.rank ⟨k.1 + 1, _⟩`. -/
theorem ttRankVec_eval_le (T : TensorTrain d n) (k : Fin (d - 1)) :
    ttRankVec T.eval k ≤ T.rank ⟨k.1 + 1, by omega⟩ := by
  have hk : k.1 + 1 ≤ d := by omega
  rw [ttRankVec_apply, T.unfolding_eval_eq_prefixMat_mul_suffixMat (k.1 + 1) hk]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin _))
/-- **Maximum TT rank** `sup_k ttRankVec X k` of `X : (Fin d → Fin n) → ℝ` (`0` when `d ≤ 1`). -/
noncomputable def maxTTRank (X : (Fin d → Fin n) → ℝ) : ℕ := Finset.univ.sup (ttRankVec X)
/-- Definitional expansion of `TensorTrain.maxTTRank`. -/
theorem maxTTRank_def (X : (Fin d → Fin n) → ℝ) :
    maxTTRank X = Finset.univ.sup (ttRankVec X) := by rfl
/-- Each interior unfolding rank is bounded by `maxTTRank X`. -/
theorem ttRankVec_le_maxTTRank (X : (Fin d → Fin n) → ℝ) (k : Fin (d - 1)) :
    ttRankVec X k ≤ maxTTRank X := Finset.le_sup (Finset.mem_univ k)
@[simp, grind =] theorem maxTTRank_le_iff {X : (Fin d → Fin n) → ℝ} {r : ℕ} :
    maxTTRank X ≤ r ↔ ∀ k : Fin (d - 1), ttRankVec X k ≤ r := by simp [maxTTRank]
/-- The maximum TT rank of `0` is `0`. -/
@[simp] theorem maxTTRank_zero : maxTTRank (0 : (Fin d → Fin n) → ℝ) = 0 := by simp [maxTTRank]

end RankProfile

/-! ### Private Engine: Graded Fiber Singular Basis and Sequential TT-SVD Sweep -/

section GradedEngine
private lemma adjoint_comp_toEuclideanLin_transpose {γ δ : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype δ] (A : Matrix γ δ ℝ) :
    LinearMap.adjoint (Matrix.toEuclideanLin Aᵀ) ∘ₗ Matrix.toEuclideanLin Aᵀ =
      Matrix.toEuclideanLin (A * Aᵀ) := by
  classical
  have hct : (Aᵀ)ᴴ = A := by ext r c; simp [Matrix.conjTranspose_apply]
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hct]; ext x a; simp [Matrix.toEuclideanLin]

section FiberSVD
variable {α β : Type*} [Fintype α] [Fintype β]
private abbrev FiberIdx (qRow : α → ℕ) : Type _ :=
  Σ q : Set.range qRow, Fin (Module.finrank ℝ (EuclideanSpace ℝ {a : α // qRow a = q.1}))
private lemma card_fiberIdx (qRow : α → ℕ) : Fintype.card (FiberIdx qRow) = Fintype.card α := by
  classical
  let eqv : (Σ q : Set.range qRow, {a : α // qRow a = q.1}) ≃ α :=
    { toFun := fun p ↦ p.2.1, invFun := fun a ↦ ⟨⟨qRow a, ⟨a, rfl⟩⟩, ⟨a, rfl⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, ha⟩⟩ ↦ by dsimp at ha ⊢; subst ha; rfl
      right_inv := fun _ ↦ rfl }
  refine Fintype.card_sigma.trans ((Finset.sum_congr rfl fun q _ ↦ ?_).trans
    (Fintype.card_sigma.symm.trans (Fintype.card_congr eqv)))
  rw [Fintype.card_fin, finrank_euclideanSpace]
private noncomputable def fiberBlock (qRow : α → ℕ) (M : Matrix α β ℝ) (q : Set.range qRow) :
    Matrix {a : α // qRow a = q.1} β ℝ := Matrix.of fun a b ↦ M a.1 b
variable [DecidableEq α]
private noncomputable def fiberVec (qRow : α → ℕ) (M : Matrix α β ℝ) (p : FiberIdx qRow) :
    EuclideanSpace ℝ α :=
  WithLp.toLp 2 fun a ↦ if h : qRow a = p.1.1 then
    ((Matrix.toEuclideanLin (fiberBlock qRow M p.1)ᵀ).rightSingularBasis p.2).ofLp ⟨a, h⟩ else 0
private noncomputable def fiberEigval (qRow : α → ℕ) (M : Matrix α β ℝ) (p : FiberIdx qRow) : ℝ :=
  ((Matrix.toEuclideanLin (fiberBlock qRow M p.1)ᵀ).singularValues p.2) ^ 2
private lemma orthonormal_fiberVec (qRow : α → ℕ) (M : Matrix α β ℝ) :
    Orthonormal ℝ (fiberVec qRow M) := by
  classical
  refine orthonormal_iff_ite.mpr fun ⟨q₁, i₁⟩ ⟨q₂, i₂⟩ ↦ ?_
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  by_cases hq : q₁ = q₂
  · subst hq
    let v := (Matrix.toEuclideanLin (fiberBlock qRow M q₁)ᵀ).rightSingularBasis
    have hv := orthonormal_iff_ite.mp v.orthonormal i₁ i₂
    rw [PiLp.inner_apply] at hv; simp only [RCLike.inner_apply, conj_trivial] at hv
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun a : α ↦ qRow a = q₁.1))]
    · rw [Finset.sum_subtype (p := fun a : α ↦ qRow a = q₁.1) _ (fun _ ↦ by simp)]
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (by simpa [Sigma.mk.inj_iff] using hv)
      simp [fiberVec, x.2, v]
    · intro a _ ha; simp [fiberVec, show qRow a ≠ q₁.1 by simpa using ha]
  · refine (Finset.sum_eq_zero fun a _ ↦ ?_).trans (by simp [hq])
    by_cases ha₁ : qRow a = q₁.1
    · simp [fiberVec, show qRow a ≠ q₂.1 from fun h₂ ↦ hq (Subtype.ext (ha₁.symm.trans h₂))]
    · simp [fiberVec, ha₁]
private lemma adjoint_comp_self_fiberVec {qRow : α → ℕ} {M : Matrix α β ℝ}
    (hblock : ∀ a₁ a₂ : α, qRow a₁ ≠ qRow a₂ → (M * Mᵀ) a₁ a₂ = 0) (p : FiberIdx qRow) :
    (LinearMap.adjoint (Matrix.toEuclideanLin Mᵀ) ∘ₗ Matrix.toEuclideanLin Mᵀ)
        (fiberVec qRow M p) = fiberEigval qRow M p • fiberVec qRow M p := by
  classical
  rcases p with ⟨q, i⟩
  let Lq := Matrix.toEuclideanLin (fiberBlock qRow M q)ᵀ
  have hv := Lq.adjoint_comp_self_rightSingularBasis i
  rw [adjoint_comp_toEuclideanLin_transpose (fiberBlock qRow M q)] at hv
  rw [adjoint_comp_toEuclideanLin_transpose M]; ext a
  change ((M * Mᵀ) *ᵥ (fiberVec qRow M ⟨q, i⟩).ofLp) a =
    fiberEigval qRow M ⟨q, i⟩ * (fiberVec qRow M ⟨q, i⟩).ofLp a
  rw [Matrix.mulVec, dotProduct]
  by_cases ha : qRow a = q.1
  · have hcoord := congr_arg (fun z : EuclideanSpace ℝ {a : α // qRow a = q.1} ↦ z.ofLp ⟨a, ha⟩) hv
    change ((fiberBlock qRow M q * (fiberBlock qRow M q)ᵀ) *ᵥ
        (Lq.rightSingularBasis i).ofLp) ⟨a, ha⟩ =
      (Lq.singularValues i ^ 2) * (Lq.rightSingularBasis i).ofLp ⟨a, ha⟩ at hcoord
    rw [Matrix.mulVec, dotProduct] at hcoord
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun a₂ : α ↦ qRow a₂ = q.1))]
    · rw [Finset.sum_subtype (p := fun a₂ : α ↦ qRow a₂ = q.1) _ (fun _ ↦ by simp)]
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (hcoord.trans ?_)
      · have hMM : (M * Mᵀ) a x.1 = (fiberBlock qRow M q * (fiberBlock qRow M q)ᵀ) ⟨a, ha⟩ x := by
          simp [fiberBlock, Matrix.mul_apply]
        simp [fiberVec, x.2, Lq, hMM]
      · simp [fiberVec, fiberEigval, ha, Lq]
    · intro a₂ _ ha₂; simp [fiberVec, show qRow a₂ ≠ q.1 by simpa using ha₂]
  · simp only [fiberVec, ha, ↓reduceDIte, mul_zero]; refine Finset.sum_eq_zero fun a₂ _ ↦ ?_
    by_cases ha₂ : qRow a₂ = q.1
    · rw [hblock a a₂ (fun h ↦ ha (h.trans ha₂)), zero_mul]
    · simp [ha₂]
private noncomputable def sortedFiberEquiv (qRow : α → ℕ) (M : Matrix α β ℝ) :
    Fin (Fintype.card α) ≃ FiberIdx qRow :=
  let e₀ := (finCongr (card_fiberIdx qRow).symm).trans (Fintype.equivFin (FiberIdx qRow)).symm
  (Tuple.sortDesc (fun k : Fin (Fintype.card α) ↦ fiberEigval qRow M (e₀ k))).trans e₀
private noncomputable def sortedFiberBasis (qRow : α → ℕ) (M : Matrix α β ℝ) :
    OrthonormalBasis (Fin (Fintype.card α)) ℝ (EuclideanSpace ℝ α) :=
  let v := fun k ↦ fiberVec qRow M (sortedFiberEquiv qRow M k)
  have hon := (orthonormal_fiberVec qRow M).comp _ (sortedFiberEquiv qRow M).injective
  OrthonormalBasis.mk hon <| (Submodule.eq_top_of_finrank_eq <| by
    rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin, finrank_euclideanSpace]).ge
private noncomputable def sectorLeftSingularCols (qRow : α → ℕ) (M : Matrix α β ℝ) (s : ℕ) :
    Matrix α (Fin (min s (Fintype.card α))) ℝ :=
  Matrix.of fun a j ↦
    (sortedFiberBasis qRow M (Fin.castLE (min_le_right s (Fintype.card α)) j)).ofLp a
private noncomputable def sectorLeftSingularLabel (qRow : α → ℕ) (M : Matrix α β ℝ) (s : ℕ) :
    Fin (min s (Fintype.card α)) → ℕ :=
  fun j ↦ (sortedFiberEquiv qRow M (Fin.castLE (min_le_right s (Fintype.card α)) j)).1.1
private lemma isOrthonormalCols_sectorLeftSingularCols (qRow : α → ℕ) (M : Matrix α β ℝ) (s : ℕ) :
    (sectorLeftSingularCols qRow M s).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext j₁ j₂
  let b := sortedFiberBasis qRow M
  have hb := orthonormal_iff_ite.mp b.orthonormal
    (Fin.castLE (min_le_right s (Fintype.card α)) j₁)
    (Fin.castLE (min_le_right s (Fintype.card α)) j₂)
  rw [PiLp.inner_apply] at hb; simp only [RCLike.inner_apply, conj_trivial] at hb
  rw [Matrix.mul_apply, Matrix.one_apply]
  refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans (by simpa [Fin.castLE_inj] using hb)
  simp [sectorLeftSingularCols, b, mul_comm]
private lemma sector_eq_of_sectorLeftSingularCols_ne_zero (qRow : α → ℕ) (M : Matrix α β ℝ)
    (s : ℕ) (a : α) (j : Fin (min s (Fintype.card α)))
    (hne : sectorLeftSingularCols qRow M s a j ≠ 0) :
    qRow a = sectorLeftSingularLabel qRow M s j := by
  by_contra hne_q
  dsimp only [sectorLeftSingularLabel] at hne_q
  apply hne
  simp [sectorLeftSingularCols, sortedFiberBasis, fiberVec, hne_q]
end FiberSVD

section TailAndProjectors
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
private noncomputable def svdTailSq (M : Matrix α β ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (min (Fintype.card β) (Fintype.card α)) ↦ r ≤ (j : ℕ)),
    ((Matrix.toEuclideanLin M).singularValues j) ^ 2
private lemma svdTailSq_eq_sum_range_left (M : Matrix α β ℝ) (r : ℕ) :
    svdTailSq M r = ∑ i ∈ Finset.range (Fintype.card α),
      if r ≤ i then ((Matrix.toEuclideanLin M).singularValues i) ^ 2 else 0 := by
  dsimp [svdTailSq]
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    if r ≤ i then ((Matrix.toEuclideanLin M).singularValues i) ^ 2 else 0)]
  refine Finset.sum_subset (Finset.range_mono (Nat.min_le_right _ _)) fun i hi hni ↦ ?_
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ β) ≤ i := by
    rw [finrank_euclideanSpace]; rw [Finset.mem_range] at hi hni; omega
  rw [(Matrix.toEuclideanLin M).singularValues_of_finrank_le hfin]; split_ifs <;> norm_num
private lemma svdTailSq_eq_sum_range_right (M : Matrix α β ℝ) (r : ℕ) :
    svdTailSq M r = ∑ i ∈ Finset.range (Fintype.card β),
      if r ≤ i then ((Matrix.toEuclideanLin M).singularValues i) ^ 2 else 0 := by
  dsimp [svdTailSq]
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    if r ≤ i then ((Matrix.toEuclideanLin M).singularValues i) ^ 2 else 0)]
  refine Finset.sum_subset (Finset.range_mono (Nat.min_le_left _ _)) fun i hi hni ↦ ?_
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ α) ≤ i := by
    rw [finrank_euclideanSpace]; rw [Finset.mem_range] at hi hni; omega
  rw [(Matrix.toEuclideanLin M).singularValues_of_finrank_le_right hfin]; split_ifs <;> norm_num
private lemma frobNorm_sq_sectorLeftSingularCols_sub_eq [DecidableEq α] {qRow : α → ℕ}
    {M : Matrix α β ℝ} (hblock : ∀ a₁ a₂ : α, qRow a₁ ≠ qRow a₂ → (M * Mᵀ) a₁ a₂ = 0) (s : ℕ) :
    PaperLib.Matrix.frobNorm (sectorLeftSingularCols qRow M s *
        (sectorLeftSingularCols qRow M s)ᵀ * M - M) ^ 2 = svdTailSq M s := by
  let b := sortedFiberBasis qRow M
  let μ : Fin (Fintype.card α) → ℝ := fun k ↦ fiberEigval qRow M (sortedFiberEquiv qRow M k)
  let W := sectorLeftSingularCols qRow M s
  have hμ_anti : Antitone μ := by
    let e₀ := (finCongr (card_fiberIdx qRow).symm).trans (Fintype.equivFin (FiberIdx qRow)).symm
    exact Tuple.antitone_sortDesc (fun k : Fin (Fintype.card α) ↦ fiberEigval qRow M (e₀ k))
  have heig : ∀ k : Fin (Fintype.card α),
      (LinearMap.adjoint (Matrix.toEuclideanLin Mᵀ) ∘ₗ Matrix.toEuclideanLin Mᵀ) (b k) =
        μ k • b k := fun k ↦ by
    simp only [b, sortedFiberBasis, OrthonormalBasis.coe_mk, μ]
    exact adjoint_comp_self_fiberVec hblock _
  have hσ := (Matrix.toEuclideanLin Mᵀ).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    b hμ_anti heig
  have hMt_norm : ∀ k : Fin (Fintype.card α), ‖Matrix.toEuclideanLin Mᵀ (b k)‖ ^ 2 = μ k :=
    fun k ↦ by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
        heig k, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]
  have hWW_apply : ∀ k : Fin (Fintype.card α),
      Matrix.toEuclideanLin (1 - W * Wᵀ) (b k) = if (k : ℕ) < s then 0 else b k := fun k ↦ by
    have hWT : ∀ j : Fin (min s (Fintype.card α)),
        (Matrix.toEuclideanLin Wᵀ (b k)).ofLp j = if (j : ℕ) = (k : ℕ) then 1 else 0 := fun j ↦ by
      have hb_ij := orthonormal_iff_ite.mp b.orthonormal
        (Fin.castLE (min_le_right s (Fintype.card α)) j) k
      rw [PiLp.inner_apply] at hb_ij; simp only [RCLike.inner_apply, conj_trivial] at hb_ij
      change (Wᵀ *ᵥ (b k).ofLp) j = _; rw [Matrix.mulVec, dotProduct]
      refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans (by simpa [Fin.ext_iff] using hb_ij)
      simp [W, sectorLeftSingularCols, b, mul_comm]
    rw [map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    by_cases hks : (k : ℕ) < s
    · let j₀ : Fin (min s (Fintype.card α)) := ⟨k.1, Nat.lt_min.mpr ⟨hks, k.2⟩⟩
      have hWbk : Matrix.toLpLin 2 2 W (Matrix.toLpLin 2 2 Wᵀ (b k)) = b k := by
        ext a; change (W *ᵥ (Matrix.toEuclideanLin Wᵀ (b k)).ofLp) a = (b k).ofLp a
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j₀]
        · rw [hWT j₀]; simp [j₀, W, sectorLeftSingularCols, b]
        · intro j _ hj; rw [hWT j]; simp [show (j : ℕ) ≠ (k : ℕ) from fun h ↦ hj (Fin.ext h)]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hWbk, sub_self, ite_eq_left hks]
    · have hWbk : Matrix.toEuclideanLin Wᵀ (b k) = 0 := by
        ext j; change (Matrix.toEuclideanLin Wᵀ (b k)).ofLp j = 0
        rw [hWT j, ite_eq_right (by have := j.2; omega)]
      change b k - Matrix.toLpLin 2 2 W (Matrix.toEuclideanLin Wᵀ (b k)) = _
      rw [hWbk, map_zero, sub_zero, ite_eq_right hks]
  have hres : (W * Wᵀ * M - M)ᵀ = (-1 : ℝ) • (Mᵀ * (1 - W * Wᵀ)) := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_sub, Matrix.mul_one]; ext i j; simp
  have htr_sv : (Matrix.toEuclideanLin Mᵀ).singularValues =
      (Matrix.toEuclideanLin M).singularValues := by
    have hconj : Mᵀ = Mᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  rw [← PaperLib.Matrix.frobNorm_transpose, hres, PaperLib.Matrix.frobNorm_smul, abs_neg,
    abs_one, one_mul, PaperLib.Matrix.frobNorm_eq_unitarilyInvariant_frobenius,
    TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b, svdTailSq_eq_sum_range_left,
    ← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
      if s ≤ i then ((Matrix.toEuclideanLin M).singularValues i) ^ 2 else 0)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcomp : Matrix.toEuclideanLin (Mᵀ * (1 - W * Wᵀ)) (b k) =
      Matrix.toEuclideanLin Mᵀ (Matrix.toEuclideanLin (1 - W * Wᵀ) (b k)) := by
    simp [Matrix.toEuclideanLin]
  rw [hcomp, hWW_apply k]
  by_cases hks : (k : ℕ) < s
  · simp [hks, not_le_of_gt hks]
  · have hle : s ≤ (k : ℕ) := Nat.le_of_not_lt hks
    rw [ite_eq_right hks, ite_eq_left hle, hMt_norm k, ← hσ k, htr_sv]
attribute [irreducible] sectorLeftSingularCols sectorLeftSingularLabel
private lemma frobNorm_mul_of_isOrthonormalCols {q : Type*} [Fintype q] {V : Matrix α β ℝ}
    (hV : V.IsOrthonormalCols) (B : Matrix β q ℝ) :
    PaperLib.Matrix.frobNorm (V * B) ^ 2 = PaperLib.Matrix.frobNorm B ^ 2 := by
  rw [PaperLib.Matrix.frobNorm_sq_eq_sum_sq, PaperLib.Matrix.frobNorm_sq_eq_sum_sq,
    Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset β))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h1 : ∑ i : α, ((V * B) i c) ^ 2 = ((V * B)ᵀ * (V * B)) c c := by
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.transpose_apply, sq]
  have h2 : ((V * B)ᵀ * (V * B)) c c = (Bᵀ * B) c c := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ,
      Matrix.isOrthonormalCols_iff.mp hV, Matrix.one_mul]
  have h3 : (Bᵀ * B) c c = ∑ j : β, (B j c) ^ 2 := by
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.transpose_apply, sq]
  rw [h1, h2, h3]
private lemma frobNorm_proj_mul_le {q : Type*} [Fintype q] {V : Matrix α β ℝ}
    (hV : V.IsOrthonormalCols) (Z : Matrix α q ℝ) :
    PaperLib.Matrix.frobNorm ((V * Vᵀ) * Z) ^ 2 ≤ PaperLib.Matrix.frobNorm Z ^ 2 := by
  let Q := V * Vᵀ
  have horth : (Q * Z)ᵀ * (Z - Q * Z) = 0 := by
    have hQ : Qᵀ = Q ∧ Q * Q = Q := ⟨by simp [Q, Matrix.transpose_mul], by
      simp only [Q, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᵀ, Matrix.isOrthonormalCols_iff.mp hV, Matrix.one_mul]⟩
    calc (Q * Z)ᵀ * (Z - Q * Z) = Zᵀ * (Qᵀ - Qᵀ * Q) * Z := by
          simp only [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hQ.1, hQ.2, sub_self, Matrix.mul_zero, Matrix.zero_mul]
  have hpyth : PaperLib.Matrix.frobNorm Z ^ 2 =
      PaperLib.Matrix.frobNorm (Q * Z) ^ 2 + PaperLib.Matrix.frobNorm (Z - Q * Z) ^ 2 := by
    conv_lhs => rw [show Z = Q * Z + (Z - Q * Z) by abel]
    exact frobNorm_add_sq_of_transpose_mul_eq_zero horth
  linarith [sq_nonneg (PaperLib.Matrix.frobNorm (Z - Q * Z))]
private lemma norm_toEuclideanLin_of_isOrthonormalCols {V : Matrix α β ℝ}
    (hV : V.IsOrthonormalCols) (z : EuclideanSpace ℝ β) : ‖Matrix.toEuclideanLin V z‖ = ‖z‖ := by
  classical
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hconj : Vᴴ = Vᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hconj]
  have hmul : Matrix.toEuclideanLin Vᵀ (Matrix.toEuclideanLin V z) =
      Matrix.toEuclideanLin (Vᵀ * V) z := by simp [Matrix.toEuclideanLin]
  rw [hmul, Matrix.isOrthonormalCols_iff.mp hV, ← real_inner_self_eq_norm_sq]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
private lemma norm_transpose_toEuclideanLin_le_of_isOrthonormalCols [DecidableEq α]
    {V : Matrix α β ℝ} (hV : V.IsOrthonormalCols) (y : EuclideanSpace ℝ α) :
    ‖Matrix.toEuclideanLin Vᵀ y‖ ≤ 1 * ‖y‖ := by
  rw [one_mul]
  by_cases h0 : ‖Matrix.toEuclideanLin Vᵀ y‖ = 0
  · rw [h0]; exact norm_nonneg y
  · have hpos : 0 < ‖Matrix.toEuclideanLin Vᵀ y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hconj : Vᴴ = Vᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
    have hsq : ‖Matrix.toEuclideanLin Vᵀ y‖ ^ 2 ≤ ‖Matrix.toEuclideanLin Vᵀ y‖ * ‖y‖ := by
      calc ‖Matrix.toEuclideanLin Vᵀ y‖ ^ 2
          = ⟪Matrix.toEuclideanLin Vᵀ y, Matrix.toEuclideanLin Vᵀ y⟫_ℝ :=
            (real_inner_self_eq_norm_sq _).symm
        _ = ⟪Matrix.toEuclideanLin V (Matrix.toEuclideanLin Vᵀ y), y⟫_ℝ := by
            rw [← hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              LinearMap.adjoint_inner_left, real_inner_comm]
        _ ≤ ‖Matrix.toEuclideanLin V (Matrix.toEuclideanLin Vᵀ y)‖ * ‖y‖ := real_inner_le_norm _ _
        _ = ‖Matrix.toEuclideanLin Vᵀ y‖ * ‖y‖ := by
            rw [norm_toEuclideanLin_of_isOrthonormalCols hV]
    nlinarith
private lemma singularValues_proj_mul_eq {q : Type*} [Fintype q] [DecidableEq q]
    {V : Matrix α β ℝ} (hV : V.IsOrthonormalCols) (A : Matrix α q ℝ) :
    (Matrix.toEuclideanLin ((V * Vᵀ) * A)).singularValues =
      (Matrix.toEuclideanLin (Vᵀ * A)).singularValues :=
  LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ by
    have hcomp : Matrix.toEuclideanLin ((V * Vᵀ) * A) x =
        Matrix.toEuclideanLin V (Matrix.toEuclideanLin (Vᵀ * A) x) := by
      simp [Matrix.toEuclideanLin, Matrix.mul_assoc]
    rw [hcomp, norm_toEuclideanLin_of_isOrthonormalCols hV]
private lemma svdTailSq_card_eq_zero (M : Matrix α β ℝ) : svdTailSq M (Fintype.card α) = 0 := by
  dsimp [svdTailSq]; refine Finset.sum_eq_zero fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; have := j.2; omega
private noncomputable def adaptiveStepRank (τ : ℝ) (M : Matrix α β ℝ) : ℕ := by
  classical
  exact if hτ : 0 ≤ τ then
    Nat.find (⟨Fintype.card α, (svdTailSq_card_eq_zero M).trans_le hτ⟩ : ∃ r, svdTailSq M r ≤ τ)
  else Fintype.card α
private lemma svdTailSq_adaptiveStepRank_le {τ : ℝ} (hτ : 0 ≤ τ) (M : Matrix α β ℝ) :
    svdTailSq M (adaptiveStepRank τ M) ≤ τ := by
  classical
  dsimp [adaptiveStepRank]; rw [dite_eq_left hτ]
  exact Nat.find_spec (⟨Fintype.card α, (svdTailSq_card_eq_zero M).trans_le hτ⟩ :
    ∃ r, svdTailSq M r ≤ τ)
private lemma adaptiveStepRank_le_of_svdTailSq_le {τ : ℝ} (hτ : 0 ≤ τ) {M : Matrix α β ℝ}
    {s : ℕ} (hs : svdTailSq M s ≤ τ) : adaptiveStepRank τ M ≤ s := by
  classical
  dsimp [adaptiveStepRank]; rw [dite_eq_left hτ]; exact Nat.find_min' _ hs
end TailAndProjectors

section Sweep
private abbrev RankPolicy (d n : ℕ) :=
  ∀ (k : Fin (d - 1)) {rPrev : ℕ}, Matrix (Fin rPrev × Fin n) (Fin (d - (k.1 + 1)) → Fin n) ℝ → ℕ
private structure SweepState (n k : ℕ) where
  r : ℕ
  U : Matrix (Fin k → Fin n) (Fin r) ℝ
  q : Fin r → ℕ
private noncomputable def sweepStepMat {n k r : ℕ} (U : Matrix (Fin k → Fin n) (Fin r) ℝ) :
    Matrix (Fin (k + 1) → Fin n) (Fin r × Fin n) ℝ :=
  (U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix (finPrefixStepEquiv k).symm id
variable {d n : ℕ}
private noncomputable def ttSweepState (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) : (k : ℕ) → k < d → SweepState n k
  | 0, _ => ⟨1, Matrix.of fun _ _ ↦ 1, fun _ ↦ 0⟩
  | k + 1, hk =>
      let prev := ttSweepState w chooseRank X k (Nat.lt_of_succ_lt hk)
      let M := (sweepStepMat prev.U)ᵀ * unfolding (k + 1) (Nat.le_of_lt hk) X
      let qRow : Fin prev.r × Fin n → ℕ := fun p ↦ prev.q p.1 + w p.2
      let sk := chooseRank ⟨k, by omega⟩ M
      ⟨min sk (Fintype.card (Fin prev.r × Fin n)),
       sweepStepMat prev.U * sectorLeftSingularCols qRow M sk, sectorLeftSingularLabel qRow M sk⟩
private noncomputable def ttSVDSweep (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) : TensorTrain d n where
  rank j := if hj : j.1 < d then (ttSweepState w chooseRank X j.1 hj).r else 1
  rank_zero := by by_cases hd : 0 < d <;> simp [hd, ttSweepState]
  rank_last := by simp
  core k := Matrix.of fun p β ↦
    let st := ttSweepState w chooseRank X k.1 k.2
    have hrk : (if hj : k.castSucc.1 < d then (ttSweepState w chooseRank X k.castSucc.1 hj).r
        else 1) = st.r := dite_eq_left k.2
    if hk1 : k.1 + 1 < d then
      let M := (sweepStepMat st.U)ᵀ * unfolding (k.1 + 1) (Nat.le_of_lt hk1) X
      let qRow : Fin st.r × Fin n → ℕ := fun p ↦ st.q p.1 + w p.2
      let sk := chooseRank ⟨k.1, by omega⟩ M
      have hrk1 : (if hj : k.succ.1 < d then (ttSweepState w chooseRank X k.succ.1 hj).r
          else 1) = min sk (Fintype.card (Fin st.r × Fin n)) := dite_eq_left hk1
      sectorLeftSingularCols qRow M sk (finCongr hrk p.1, p.2) (finCongr hrk1 β)
    else (st.Uᵀ * unfolding k.1 (Nat.le_of_lt k.2) X) (finCongr hrk p.1) (fun _ ↦ p.2)
private lemma rank_ttSVDSweep_of_lt (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (j : Fin (d + 1)) (hj : j.1 < d) :
    (ttSVDSweep w chooseRank X).rank j = (ttSweepState w chooseRank X j.1 hj).r := dite_eq_left hj
private lemma rank_ttSVDSweep_succ_of_lt (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (k : Fin d) (hk1 : k.1 + 1 < d) :
    let st := ttSweepState w chooseRank X k.1 k.2
    let M := (sweepStepMat st.U)ᵀ * unfolding (k.1 + 1) (Nat.le_of_lt hk1) X
    (ttSVDSweep w chooseRank X).rank k.succ =
      min (chooseRank ⟨k.1, by omega⟩ M) (Fintype.card (Fin st.r × Fin n)) := dite_eq_left hk1
private noncomputable def ttSVDBond (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (N : ℕ) (j : Fin (d + 1))
    (α : Fin ((ttSVDSweep w chooseRank X).rank j)) : ℕ :=
  if hj : j.1 < d then
    (ttSweepState w chooseRank X j.1 hj).q (finCongr (rank_ttSVDSweep_of_lt w chooseRank X j hj) α)
  else N
private lemma ttSVDBond_of_lt (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (N : ℕ) (j : Fin (d + 1)) (hj : j.1 < d)
    (α : Fin ((ttSVDSweep w chooseRank X).rank j)) :
    ttSVDBond w chooseRank X N j α = (ttSweepState w chooseRank X j.1 hj).q
      (finCongr (rank_ttSVDSweep_of_lt w chooseRank X j hj) α) := dite_eq_left hj
private lemma ttSVDBond_succ_of_lt (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (N : ℕ) (k : Fin d) (hk1 : k.1 + 1 < d)
    (α : Fin ((ttSVDSweep w chooseRank X).rank k.succ)) :
    let st := ttSweepState w chooseRank X k.1 k.2
    let M := (sweepStepMat st.U)ᵀ * unfolding (k.1 + 1) (Nat.le_of_lt hk1) X
    ttSVDBond w chooseRank X N k.succ α =
      sectorLeftSingularLabel (fun q : Fin st.r × Fin n ↦ st.q q.1 + w q.2) M
        (chooseRank ⟨k.1, by omega⟩ M)
        (finCongr (rank_ttSVDSweep_succ_of_lt w chooseRank X k hk1) α) := dite_eq_left hk1
private lemma ttSVDBond_of_not_lt (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (N : ℕ) (j : Fin (d + 1)) (hj : ¬ j.1 < d)
    (α : Fin ((ttSVDSweep w chooseRank X).rank j)) :
    ttSVDBond w chooseRank X N j α = N := dite_eq_right hj
private lemma core_ttSVDSweep_of_lt_apply (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (k : Fin d) (hk1 : k.1 + 1 < d)
    (p : Fin ((ttSVDSweep w chooseRank X).rank k.castSucc) × Fin n)
    (β : Fin ((ttSVDSweep w chooseRank X).rank k.succ)) :
    let st := ttSweepState w chooseRank X k.1 k.2
    let M := (sweepStepMat st.U)ᵀ * unfolding (k.1 + 1) (Nat.le_of_lt hk1) X
    let sk := chooseRank ⟨k.1, by omega⟩ M
    (ttSVDSweep w chooseRank X).core k p β =
      sectorLeftSingularCols (fun q : Fin st.r × Fin n ↦ st.q q.1 + w q.2) M sk
        (finCongr (rank_ttSVDSweep_of_lt w chooseRank X k.castSucc k.2) p.1, p.2)
        (finCongr (rank_ttSVDSweep_succ_of_lt w chooseRank X k hk1) β) := by
  change (if h : k.1 + 1 < d then _ else _) = _; rw [dite_eq_left hk1]; rfl
private lemma core_ttSVDSweep_of_not_lt_apply (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (k : Fin d) (hk1 : ¬ k.1 + 1 < d)
    (p : Fin ((ttSVDSweep w chooseRank X).rank k.castSucc) × Fin n)
    (β : Fin ((ttSVDSweep w chooseRank X).rank k.succ)) :
    (ttSVDSweep w chooseRank X).core k p β =
      ((ttSweepState w chooseRank X k.1 k.2).Uᵀ * unfolding k.1 (Nat.le_of_lt k.2) X)
        (finCongr (rank_ttSVDSweep_of_lt w chooseRank X k.castSucc k.2) p.1) (fun _ ↦ p.2) := by
  change (if h : k.1 + 1 < d then _ else _) = _; rw [dite_eq_right hk1]; rfl
private lemma isLeftOrthogonal_ttSVDSweep (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) : (ttSVDSweep w chooseRank X).IsLeftOrthogonal := by
  rw [isLeftOrthogonal_def]; intro k hk1; rw [Matrix.isOrthonormalCols_iff]
  let st := ttSweepState w chooseRank X k.1 k.2
  let M := (sweepStepMat st.U)ᵀ * unfolding (k.1 + 1) (Nat.le_of_lt hk1) X
  let qRow : Fin st.r × Fin n → ℕ := fun p ↦ st.q p.1 + w p.2
  let sk := chooseRank ⟨k.1, by omega⟩ M
  let C := sectorLeftSingularCols qRow M sk
  have hC := Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_sectorLeftSingularCols qRow M sk)
  let eL := Equiv.prodCongr (finCongr (rank_ttSVDSweep_of_lt w chooseRank X k.castSucc k.2))
    (Equiv.refl (Fin n))
  let eR := finCongr (rank_ttSVDSweep_succ_of_lt w chooseRank X k hk1)
  ext β₁ β₂; have hentry := congr_fun (congr_fun hC (eR β₁)) (eR β₂)
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry; simp only [Matrix.transpose_apply] at hentry
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [Matrix.transpose_apply, core_ttSVDSweep_of_lt_apply w chooseRank X k hk1]
  refine (eL.sum_comp (fun q ↦ C q (eR β₁) * C q (eR β₂))).trans (hentry.trans ?_); simp [eR]
private lemma rank_ttSVDSweep_eq (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (k : Fin (d - 1)) :
    let st := ttSweepState w chooseRank X k.1 (by have hk : k.1 < d - 1 := k.2; omega)
    let M := (sweepStepMat st.U)ᵀ * unfolding (k.1 + 1) (by have hk : k.1 < d - 1 := k.2; omega) X
    (ttSVDSweep w chooseRank X).rank ⟨k.1 + 1, by have hk : k.1 < d - 1 := k.2; omega⟩ =
      min (chooseRank k M) (Fintype.card (Fin st.r × Fin n)) := by
  have hk1 : k.1 + 1 < d := by have hk : k.1 < d - 1 := k.2; omega
  exact rank_ttSVDSweep_succ_of_lt w chooseRank X ⟨k.1, Nat.lt_of_succ_lt hk1⟩ hk1
private lemma prefixMat_ttSVDSweep_apply (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (m : ℕ) (hm : m < d) (f : Fin m → Fin n)
    (β : Fin ((ttSVDSweep w chooseRank X).rank ⟨m, Nat.lt_succ_of_lt hm⟩)) :
    (ttSVDSweep w chooseRank X).prefixMat m (Nat.le_of_lt hm) f β =
      (ttSweepState w chooseRank X m hm).U f
        (finCongr (rank_ttSVDSweep_of_lt w chooseRank X ⟨m, Nat.lt_succ_of_lt hm⟩ hm) β) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm' : m < d := Nat.lt_of_succ_lt hm
    rw [prefixMat_succ_apply]
    simp_rw [ih hm' (fun i ↦ f i.castSucc), core_ttSVDSweep_of_lt_apply w chooseRank X ⟨m, hm'⟩ hm]
    let st := ttSweepState w chooseRank X m hm'
    let M := (sweepStepMat st.U)ᵀ * unfolding (m + 1) (Nat.le_of_lt hm) X
    let qRow : Fin st.r × Fin n → ℕ := fun p ↦ st.q p.1 + w p.2
    let sm := chooseRank ⟨m, by omega⟩ M
    let C := sectorLeftSingularCols qRow M sm
    let em := finCongr (rank_ttSVDSweep_of_lt w chooseRank X ⟨m, Nat.lt_succ_of_lt hm'⟩ hm')
    let em1 := finCongr (rank_ttSVDSweep_succ_of_lt w chooseRank X ⟨m, hm'⟩ hm)
    have hrhs : (ttSweepState w chooseRank X (m + 1) hm).U f
        ((finCongr (rank_ttSVDSweep_of_lt w chooseRank X ⟨m + 1, Nat.lt_succ_of_lt hm⟩ hm)) β) =
        ∑ p : Fin st.r × Fin n, sweepStepMat st.U f p * C p (em1 β) := Matrix.mul_apply
    refine (em.sum_comp (fun i ↦ st.U (fun t ↦ f t.castSucc) i *
      C (i, f (Fin.last m)) (em1 β))).trans (Eq.trans ?_ hrhs.symm)
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (f (Fin.last m))]
    · simp [sweepStepMat, Matrix.kroneckerMap_apply]
    · intro x _ hx; simp [sweepStepMat, Matrix.kroneckerMap_apply, Ne.symm hx]
    · intro h; exact False.elim (h (Finset.mem_univ _))
private lemma prefixProj_ttSVDSweep (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (m : ℕ) (hm : m < d) :
    (ttSVDSweep w chooseRank X).prefixProj m (Nat.le_of_lt hm) =
      (ttSweepState w chooseRank X m hm).U * (ttSweepState w chooseRank X m hm).Uᵀ := by
  let e := finCongr (rank_ttSVDSweep_of_lt w chooseRank X ⟨m, Nat.lt_succ_of_lt hm⟩ hm)
  ext a₁ a₂; rw [prefixProj_def, Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, prefixMat_ttSVDSweep_apply w chooseRank X m hm]
  exact e.sum_comp fun i ↦
    (ttSweepState w chooseRank X m hm).U a₁ i * (ttSweepState w chooseRank X m hm).U a₂ i
private lemma stepProj_ttSVDSweep (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (k : ℕ) (hk : k + 1 < d) :
    let V := sweepStepMat (ttSweepState w chooseRank X k (Nat.lt_of_succ_lt hk)).U
    (ttSVDSweep w chooseRank X).stepProj k (Nat.le_of_lt hk) = V * Vᵀ := by
  intro V; have hk_lt : k < d := Nat.lt_of_succ_lt hk
  let eMid := Equiv.prodCongr
    (finCongr (rank_ttSVDSweep_of_lt w chooseRank X ⟨k, Nat.lt_succ_of_lt hk_lt⟩ hk_lt))
    (Equiv.refl (Fin n))
  ext f₁ f₂; rw [stepProj_def, Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, stepMat_def, Matrix.submatrix_apply, id_eq,
    Matrix.kroneckerMap_apply, prefixMat_ttSVDSweep_apply w chooseRank X k hk_lt]
  exact eMid.sum_comp fun p ↦ V f₁ p * V f₂ p
private lemma isOrthonormalCols_sweepStepMat_ttSweepState (w : Fin n → ℕ)
    (chooseRank : RankPolicy d n) (X : (Fin d → Fin n) → ℝ) (k : ℕ) (hk : k + 1 < d) :
    (sweepStepMat (ttSweepState w chooseRank X k (Nat.lt_of_succ_lt hk)).U).IsOrthonormalCols := by
  have hk_lt : k < d := Nat.lt_of_succ_lt hk
  have hS := Matrix.isOrthonormalCols_iff.mp <|
    isOrthonormalCols_stepMat (isLeftOrthogonal_ttSVDSweep w chooseRank X) k (Nat.le_of_lt hk)
  let eMid := Equiv.prodCongr
    (finCongr (rank_ttSVDSweep_of_lt w chooseRank X ⟨k, Nat.lt_succ_of_lt hk_lt⟩ hk_lt))
    (Equiv.refl (Fin n))
  rw [Matrix.isOrthonormalCols_iff]; ext ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
  have hentry := congr_fun (congr_fun hS (eMid.symm (i₁, x₁))) (eMid.symm (i₂, x₂))
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry; rw [Matrix.mul_apply, Matrix.one_apply]
  refine (Finset.sum_congr rfl fun f _ ↦ ?_).trans (by simpa using hentry)
  simp [stepMat_def, sweepStepMat, eMid, Matrix.kroneckerMap_apply,
    prefixMat_ttSVDSweep_apply w chooseRank X k hk_lt]
private lemma prefix_sector_ttSweepState (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (m : ℕ) (hm : m < d)
    (a : Fin m → Fin n) (i : Fin (ttSweepState w chooseRank X m hm).r)
    (hne : (ttSweepState w chooseRank X m hm).U a i ≠ 0) :
    (∑ t : Fin m, w (a t)) = (ttSweepState w chooseRank X m hm).q i := by
  induction m with
  | zero => simp [ttSweepState]
  | succ m ih =>
    have hm' : m < d := Nat.lt_of_succ_lt hm
    let prev := ttSweepState w chooseRank X m hm'
    let V := sweepStepMat prev.U
    let M := Vᵀ * unfolding (m + 1) (Nat.le_of_lt hm) X
    let qRow : Fin prev.r × Fin n → ℕ := fun p ↦ prev.q p.1 + w p.2
    let sm := chooseRank ⟨m, by omega⟩ M
    have hmul : (V * sectorLeftSingularCols qRow M sm) a (Fin.cast rfl i) ≠ 0 := hne
    rw [Matrix.mul_apply] at hmul; obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmul
    have hVp : V a p ≠ 0 := left_ne_zero_of_mul hp
    have hqC : qRow p = (ttSweepState w chooseRank X (m + 1) hm).q i :=
      sector_eq_of_sectorLeftSingularCols_ne_zero qRow M sm p (Fin.cast rfl i)
        (right_ne_zero_of_mul hp)
    simp only [V, sweepStepMat, Matrix.submatrix_apply, finPrefixStepEquiv_symm_apply, id_eq,
      Matrix.kroneckerMap_apply, Matrix.one_apply] at hVp
    have hx : a (Fin.last m) = p.2 := by by_contra hnx; simp [hnx] at hVp
    have hU : prev.U (fun t : Fin m ↦ a t.castSucc) p.1 ≠ 0 := fun h0 ↦ by simp [h0] at hVp
    rw [Fin.sum_univ_castSucc, ih hm' (fun t : Fin m ↦ a t.castSucc) p.1 hU, hx, ← hqC]
private lemma sum_w_finSplitEquiv_symm (w : Fin n → ℕ) (k : ℕ) (hk : k ≤ d)
    (a : Fin k → Fin n) (b : Fin (d - k) → Fin n) :
    (∑ q : Fin d, w ((finSplitEquiv d k hk).symm (a, b) q)) =
      (∑ t : Fin k, w (a t)) + ∑ u : Fin (d - k), w (b u) := by
  let e : Fin k ⊕ Fin (d - k) ≃ Fin d := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  rw [← e.sum_comp, Fintype.sum_sum_type]; congr 1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hlt : (e (Sum.inl t)).1 < k := by simp [e, t.2]
    simp only [finSplitEquiv_symm_apply, hlt, ↓reduceDIte]
    exact congrArg w (congrArg a (Fin.ext (by simp [e])))
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hnot : ¬ ((e (Sum.inr u)).1 < k) := by simp [e]
    simp only [finSplitEquiv_symm_apply, hnot, ↓reduceDIte]
    exact congrArg w (congrArg b (Fin.ext (by simp [e])))
private lemma stepMat_gram_block_zero (w : Fin n → ℕ) (chooseRank : RankPolicy d n) (N : ℕ)
    {X : (Fin d → Fin n) → ℝ} (hX : ∀ α : Fin d → Fin n, (∑ q : Fin d, w (α q)) ≠ N → X α = 0)
    (k : ℕ) (hk : k + 1 < d) :
    let st := ttSweepState w chooseRank X k (Nat.lt_of_succ_lt hk)
    let M := (sweepStepMat st.U)ᵀ * unfolding (k + 1) (Nat.le_of_lt hk) X
    ∀ p₁ p₂ : Fin st.r × Fin n,
      st.q p₁.1 + w p₁.2 ≠ st.q p₂.1 + w p₂.2 → (M * Mᵀ) p₁ p₂ = 0 := by
  intro st M p₁ p₂ hne
  have hM_sector : ∀ (p : Fin st.r × Fin n) (b : Fin (d - (k + 1)) → Fin n),
      M p b ≠ 0 → (st.q p.1 + w p.2) + ∑ u : Fin (d - (k + 1)), w (b u) = N := by
    intro p b hMne; dsimp only [M] at hMne
    rw [Matrix.mul_apply, ← (finPrefixStepEquiv k).sum_comp, Fintype.sum_prod_type] at hMne
    obtain ⟨a, _, ha_sum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hMne
    obtain ⟨x, _, hx_mul⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha_sum
    simp only [Matrix.transpose_apply, sweepStepMat, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      id_eq, Matrix.kroneckerMap_apply, Matrix.one_apply, unfolding_apply] at hx_mul
    have hxp : x = p.2 := by by_contra hnx; simp [hnx] at hx_mul
    subst hxp
    have hU : st.U a p.1 ≠ 0 := fun h0 ↦ by simp [h0] at hx_mul
    have htot : ∑ q : Fin d, w ((finSplitEquiv d (k + 1) (Nat.le_of_lt hk)).symm
        (finPrefixStepEquiv k (a, p.2), b) q) = N := by
      by_contra hneN; exact right_ne_zero_of_mul hx_mul (hX _ hneN)
    rw [sum_w_finSplitEquiv_symm, Fin.sum_univ_castSucc] at htot
    have hcongr : (∑ t : Fin k, w (finPrefixStepEquiv k (a, p.2) t.castSucc)) =
        ∑ t : Fin k, w (a t) :=
      Finset.sum_congr rfl fun t _ ↦ by simp [finPrefixStepEquiv_apply, t.2]
    have hlast : finPrefixStepEquiv k (a, p.2) (Fin.last k) = p.2 := by
      simp [finPrefixStepEquiv_apply]
    rw [hcongr, prefix_sector_ttSweepState w chooseRank X k (Nat.lt_of_succ_lt hk) a p.1 hU,
      hlast] at htot
    exact htot
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases h1 : M p₁ b = 0
  · simp [h1]
  · by_cases h2 : M p₂ b = 0
    · simp [h2]
    · have := hM_sector p₁ b h1; have := hM_sector p₂ b h2; omega
private lemma sq_norm_sub_ttSVDSweep_eq_sum (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (hd : 1 ≤ d) (N : ℕ) {X : (Fin d → Fin n) → ℝ}
    (hX : ∀ α : Fin d → Fin n, (∑ q : Fin d, w (α q)) ≠ N → X α = 0) :
    ‖tensorEuclideanEquiv d n (X - (ttSVDSweep w chooseRank X).eval)‖ ^ 2 =
      ∑ k : Fin (d - 1),
        let st := ttSweepState w chooseRank X k.1 (by omega)
        let M := (sweepStepMat st.U)ᵀ * unfolding (k.1 + 1) (by omega) X
        svdTailSq M (chooseRank k M) := by
  let G := ttSVDSweep w chooseRank X
  have hG : G.IsLeftOrthogonal := isLeftOrthogonal_ttSVDSweep w chooseRank X
  have hd_lt : d - 1 < d := by omega
  have hlast : ∀ (α : Fin (G.rank (⟨d - 1, hd_lt⟩ : Fin d).castSucc)) (x : Fin n)
      (β : Fin (G.rank (⟨d - 1, hd_lt⟩ : Fin d).succ)),
      G.core ⟨d - 1, hd_lt⟩ (α, x) β =
        ((G.prefixMat (d - 1) (Nat.sub_le d 1))ᵀ *
          unfolding (d - 1) (Nat.sub_le d 1) X) α (fun _ ↦ x) := fun α x β ↦ by
    have hnot : ¬ ((d - 1) + 1 < d) := by omega
    rw [core_ttSVDSweep_of_not_lt_apply w chooseRank X ⟨d - 1, hd_lt⟩ hnot (α, x) β,
      Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.transpose_apply,
      prefixMat_ttSVDSweep_apply w chooseRank X (d - 1) hd_lt a α]
  have heval : unfolding (d - 1) (Nat.sub_le d 1) G.eval =
      G.prefixProj (d - 1) (Nat.sub_le d 1) * unfolding (d - 1) (Nat.sub_le d 1) X := by
    rw [prefixProj_def]; exact unfolding_eval_last_eq hd G X hlast
  have herr := frobNormSq_sub_eval_eq_add hd hG X X heval
  rw [sub_self, Matrix.mul_zero, PaperLib.Matrix.frobNorm_zero, zero_pow two_ne_zero,
    add_zero] at herr
  have hneg_frob : PaperLib.Matrix.frobNorm (unfolding (d - 1) (Nat.sub_le d 1) X -
      G.prefixProj (d - 1) (Nat.sub_le d 1) * unfolding (d - 1) (Nat.sub_le d 1) X) ^ 2 =
      PaperLib.Matrix.frobNorm (G.prefixProj (d - 1) (Nat.sub_le d 1) *
        unfolding (d - 1) (Nat.sub_le d 1) X - unfolding (d - 1) (Nat.sub_le d 1) X) ^ 2 := by
    have hneg : unfolding (d - 1) (Nat.sub_le d 1) X -
        G.prefixProj (d - 1) (Nat.sub_le d 1) * unfolding (d - 1) (Nat.sub_le d 1) X =
        (-1 : ℝ) • (G.prefixProj (d - 1) (Nat.sub_le d 1) *
          unfolding (d - 1) (Nat.sub_le d 1) X - unfolding (d - 1) (Nat.sub_le d 1) X) := by
      ext i j; simp
    rw [hneg, PaperLib.Matrix.frobNorm_smul, abs_neg, abs_one, one_mul]
  rw [norm_tensorEuclideanEquiv, herr, hneg_frob,
    frobNormSq_prefixProj_sub_eq_sum hG (d - 1) hd_lt X]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk1 : k.1 + 1 < d := by omega
  let st := ttSweepState w chooseRank X k.1 (Nat.lt_of_succ_lt hk1)
  let V := sweepStepMat st.U
  let Xk := unfolding (k.1 + 1) (Nat.le_of_lt hk1) X
  let M := Vᵀ * Xk
  let C := sectorLeftSingularCols (fun p : Fin st.r × Fin n ↦ st.q p.1 + w p.2) M (chooseRank k M)
  have hdiff : G.prefixProj (k.1 + 1) (Nat.le_of_lt hk1) * Xk -
      G.stepProj k.1 (Nat.le_of_lt hk1) * Xk = V * (C * Cᵀ * M - M) := by
    rw [prefixProj_ttSVDSweep w chooseRank X (k.1 + 1) hk1,
      stepProj_ttSVDSweep w chooseRank X k.1 hk1]
    change (V * C) * (V * C)ᵀ * Xk - (V * Vᵀ) * Xk = V * (C * Cᵀ * M - M)
    simp only [M, Matrix.transpose_mul, Matrix.mul_sub, Matrix.mul_assoc]
  change PaperLib.Matrix.frobNorm (G.prefixProj (k.1 + 1) (Nat.le_of_lt hk1) * Xk -
      G.stepProj k.1 (Nat.le_of_lt hk1) * Xk) ^ 2 = svdTailSq M (chooseRank k M)
  rw [hdiff, frobNorm_mul_of_isOrthonormalCols
    (isOrthonormalCols_sweepStepMat_ttSweepState w chooseRank X k.1 hk1)]
  exact frobNorm_sq_sectorLeftSingularCols_sub_eq
    (stepMat_gram_block_zero w chooseRank N hX k.1 hk1) (chooseRank k M)
private lemma svdTailSq_unfolding_eq (X : (Fin d → Fin n) → ℝ) (k : Fin (d - 1)) (s : ℕ) :
    svdTailSq (unfolding (k.1 + 1) (by omega) X) s =
      ∑ j : {j : Fin (min (n ^ (k.1 + 1)) (n ^ (d - (k.1 + 1)))) // s ≤ (j.1 : ℕ)},
        ((Matrix.toEuclideanLin (unfolding (k.1 + 1) (by omega) X)).singularValues j.1) ^ 2 := by
  have hcast : min (n ^ (k.1 + 1)) (n ^ (d - (k.1 + 1))) =
      min (Fintype.card (Fin (d - (k.1 + 1)) → Fin n))
        (Fintype.card (Fin (k.1 + 1) → Fin n)) := by simp [Nat.min_comm]
  symm; refine Finset.sum_bij (fun j _ ↦ Fin.cast hcast j.1) ?_ ?_ ?_ ?_
  · intro j _; simp [j.2]
  · intro j₁ _ j₂ _ h; exact Subtype.ext (Fin.ext (by simpa [Fin.ext_iff] using h))
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact ⟨⟨Fin.cast hcast.symm m, hm⟩, Finset.mem_univ _, by simp⟩
  · intro _ _; rfl
private lemma svdTailSq_step_le_unfolding (w : Fin n → ℕ) (chooseRank : RankPolicy d n)
    (X : (Fin d → Fin n) → ℝ) (k : Fin (d - 1)) (s : ℕ) :
    let st := ttSweepState w chooseRank X k.1 (by omega)
    let M := (sweepStepMat st.U)ᵀ * unfolding (k.1 + 1) (by omega) X
    svdTailSq M s ≤
      ∑ j : {j : Fin (min (n ^ (k.1 + 1)) (n ^ (d - (k.1 + 1)))) // s ≤ (j.1 : ℕ)},
        ((Matrix.toEuclideanLin (unfolding (k.1 + 1) (by omega) X)).singularValues j.1) ^ 2 := by
  intro st M; have hk1 : k.1 + 1 < d := by omega
  rw [← svdTailSq_unfolding_eq X k s, svdTailSq_eq_sum_range_right, svdTailSq_eq_sum_range_right]
  have hV_orth := isOrthonormalCols_sweepStepMat_ttSweepState w chooseRank X k.1 hk1
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hsi
  · refine pow_le_pow_left₀ ((Matrix.toEuclideanLin M).singularValues_nonneg i) ?_ 2
    have hcomp : Matrix.toEuclideanLin M =
        Matrix.toEuclideanLin (sweepStepMat st.U)ᵀ ∘ₗ
          Matrix.toEuclideanLin (unfolding (k.1 + 1) (by omega) X) := by
      ext x; simp [M, Matrix.toEuclideanLin]
    rw [hcomp]; simpa only [one_mul] using LinearMap.singularValues_comp_le _ _
      (norm_transpose_toEuclideanLin_le_of_isOrthonormalCols hV_orth) i
  · exact le_rfl
private lemma unfolding_singularValues_tail_le_frobNorm_sub
    (X Y : (Fin d → Fin n) → ℝ) (k : Fin (d - 1)) {s : ℕ} (hY : ttRankVec Y k ≤ s) :
    (∑ j : {j : Fin (min (n ^ (k.1 + 1)) (n ^ (d - (k.1 + 1)))) // s ≤ (j.1 : ℕ)},
      ((Matrix.toEuclideanLin (unfolding (k.1 + 1) (by omega) X)).singularValues j.1) ^ 2) ≤
      ‖tensorEuclideanEquiv d n (X - Y)‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [← svdTailSq_unfolding_eq X k s]
  refine (Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le
    (unfolding (k.1 + 1) (by omega) X) hY).trans_eq ?_
  rw [← PaperLib.Matrix.frobNorm_eq_frobenius_norm, ← unfolding_sub,
    ← sq_norm_tensorEuclideanEquiv_eq_frobNorm_sq_unfolding (k.1 + 1) (by omega) (X - Y)]
end Sweep
end GradedEngine

/-! ### 2. Additive Quantum-Number Sectors and Block-Diagonal TT-SVD -/

section QuantumSector
variable {d n : ℕ}
/-- Predicate asserting that `X` is supported on the additive quantum-number sector `N`. -/
def InQuantumSector (w : Fin n → ℕ) (N : ℕ) (X : (Fin d → Fin n) → ℝ) : Prop :=
  ∀ α : Fin d → Fin n, (∑ q : Fin d, w (α q)) ≠ N → X α = 0
/-- Definitional expansion of `TensorTrain.InQuantumSector`. -/
theorem inQuantumSector_def (w : Fin n → ℕ) (N : ℕ) (X : (Fin d → Fin n) → ℝ) :
    InQuantumSector w N X ↔ ∀ α : Fin d → Fin n, (∑ q : Fin d, w (α q)) ≠ N → X α = 0 := by rfl
@[simp, grind =] theorem inQuantumSector_iff {w : Fin n → ℕ} {N : ℕ} {X : (Fin d → Fin n) → ℝ} :
    InQuantumSector w N X ↔ ∀ α : Fin d → Fin n, (∑ q : Fin d, w (α q)) ≠ N → X α = 0 := by rfl
/-- The zero tensor belongs to every quantum-number sector. -/
theorem inQuantumSector_zero (w : Fin n → ℕ) (N : ℕ) :
    InQuantumSector w N (0 : (Fin d → Fin n) → ℝ) := fun _ _ ↦ rfl
/-- Under zero mode weights `w = 0`, every tensor lies in the `N = 0` sector. -/
theorem inQuantumSector_zero_weights (X : (Fin d → Fin n) → ℝ) :
    InQuantumSector (0 : Fin n → ℕ) 0 X := fun _ hne ↦ by simp at hne
/-- Predicate asserting that `(T, qBond)` is **sector-graded** with respect to `w` and `N`. -/
def IsSectorGradedTT (w : Fin n → ℕ) (N : ℕ) (T : TensorTrain d n)
    (qBond : (k : Fin (d + 1)) → Fin (T.rank k) → ℕ) : Prop :=
  qBond 0 ⟨0, by rw [T.rank_zero]; exact Nat.zero_lt_one⟩ = 0 ∧
    qBond (Fin.last d) T.lastRankIdx = N ∧
    ∀ (k : Fin d) (i : Fin (T.rank k.castSucc)) (x : Fin n) (j : Fin (T.rank k.succ)),
      T.core k (i, x) j ≠ 0 → qBond k.castSucc i + w x = qBond k.succ j
/-- Definitional expansion of `TensorTrain.IsSectorGradedTT`. -/
theorem isSectorGradedTT_def (w : Fin n → ℕ) (N : ℕ) (T : TensorTrain d n)
    (qBond : (k : Fin (d + 1)) → Fin (T.rank k) → ℕ) :
    IsSectorGradedTT w N T qBond ↔
      qBond 0 ⟨0, by rw [T.rank_zero]; exact Nat.zero_lt_one⟩ = 0 ∧
        qBond (Fin.last d) T.lastRankIdx = N ∧
        ∀ (k : Fin d) (i : Fin (T.rank k.castSucc)) (x : Fin n) (j : Fin (T.rank k.succ)),
          T.core k (i, x) j ≠ 0 → qBond k.castSucc i + w x = qBond k.succ j := by rfl
@[simp, grind =] theorem isSectorGradedTT_iff {w : Fin n → ℕ} {N : ℕ} {T : TensorTrain d n}
    {qBond : (k : Fin (d + 1)) → Fin (T.rank k) → ℕ} :
    IsSectorGradedTT w N T qBond ↔
      qBond 0 ⟨0, by rw [T.rank_zero]; exact Nat.zero_lt_one⟩ = 0 ∧
        qBond (Fin.last d) T.lastRankIdx = N ∧
        ∀ (k : Fin d) (i : Fin (T.rank k.castSucc)) (x : Fin n) (j : Fin (T.rank k.succ)),
          T.core k (i, x) j ≠ 0 → qBond k.castSucc i + w x = qBond k.succ j := by rfl
/-- Every sector-graded tensor train evaluates to a tensor in `InQuantumSector w N`. -/
theorem inQuantumSector_eval_of_isSectorGradedTT {w : Fin n → ℕ} {N : ℕ}
    {T : TensorTrain d n} {qBond : (k : Fin (d + 1)) → Fin (T.rank k) → ℕ}
    (hT : IsSectorGradedTT w N T qBond) : InQuantumSector w N T.eval := by
  obtain ⟨hq0, hqd, hcore⟩ := hT
  have hq0_all : ∀ β : Fin (T.rank 0), qBond 0 β = 0 := fun β ↦ by
    suffices h : β = ⟨0, by rw [T.rank_zero]; exact Nat.zero_lt_one⟩ by rw [h, hq0]
    have hr0 : T.rank 0 = 1 := T.rank_zero; have hlt : β.1 < T.rank 0 := β.2
    exact Fin.ext (by dsimp; omega)
  have hpref : ∀ (α : Fin d → Fin n) (k : ℕ) (hk : k ≤ d)
      (β : Fin (T.rank ⟨k, Nat.lt_succ_of_le hk⟩)), T.contractPrefix α k hk β ≠ 0 →
        (∑ t : Fin k, w (α ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩)) =
          qBond ⟨k, Nat.lt_succ_of_le hk⟩ β := fun α k ↦ by
    induction k with
    | zero => intro _ β _; exact (hq0_all β).symm
    | succ k ih =>
      intro hk β hne; rw [contractPrefix_succ] at hne
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Fin.sum_univ_castSucc]
      exact (congrArg (· + w (α ⟨k, hk⟩)) (ih (Nat.le_of_succ_le hk) i
        (left_ne_zero_of_mul hi))).trans (hcore ⟨k, hk⟩ i (α ⟨k, hk⟩) β (right_ne_zero_of_mul hi))
  intro α hneN; by_contra heval; rw [eval_def] at heval
  exact hneN ((hpref α d le_rfl T.lastRankIdx heval).trans hqd)
private lemma isSectorGradedTT_ttSVDSweep (hd : 1 ≤ d) (w : Fin n → ℕ) (N : ℕ)
    (chooseRank : RankPolicy d n) {X : (Fin d → Fin n) → ℝ} (hX : InQuantumSector w N X) :
    IsSectorGradedTT w N (ttSVDSweep w chooseRank X) (ttSVDBond w chooseRank X N) := by
  have h0lt : (0 : Fin (d + 1)).1 < d := by simp; omega
  have hnot_last : ¬ (Fin.last d).1 < d := by simp
  refine ⟨by rw [ttSVDBond_of_lt w chooseRank X N 0 h0lt]; rfl,
    ttSVDBond_of_not_lt w chooseRank X N (Fin.last d) hnot_last _, fun k i x j hne ↦ ?_⟩
  rw [ttSVDBond_of_lt w chooseRank X N k.castSucc k.2 i]
  by_cases hk1 : k.1 + 1 < d
  · rw [ttSVDBond_succ_of_lt w chooseRank X N k hk1 j]
    rw [core_ttSVDSweep_of_lt_apply w chooseRank X k hk1] at hne
    exact sector_eq_of_sectorLeftSingularCols_ne_zero _ _ _ _ _ hne
  · have hnot_succ : ¬ k.succ.1 < d := by simp; omega
    rw [ttSVDBond_of_not_lt w chooseRank X N k.succ hnot_succ j]
    rw [core_ttSVDSweep_of_not_lt_apply w chooseRank X k hk1 (i, x) j, Matrix.mul_apply] at hne
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have htot : ∑ q : Fin d,
        w ((finSplitEquiv d k.1 (Nat.le_of_lt k.2)).symm (a, fun _ ↦ x) q) = N := by
      by_contra hneN; exact right_ne_zero_of_mul ha (hX _ hneN)
    rw [sum_w_finSplitEquiv_symm,
      prefix_sector_ttSweepState w chooseRank X k.1 k.2 a _ (left_ne_zero_of_mul ha)] at htot
    have hsuf : (∑ _ : Fin (d - k.1), w x) = w x := by simp [show d - k.1 = 1 by omega]
    rwa [hsuf] at htot
/-- **Sector-adapted rank-prescribed TT-SVD tensor train**. -/
noncomputable def sectorTTTruncRanksTT (w : Fin n → ℕ) (s : Fin (d - 1) → ℕ)
    (X : (Fin d → Fin n) → ℝ) : TensorTrain d n := ttSVDSweep w (fun k _ _ ↦ s k) X
/-- Evaluated tensor of `TensorTrain.sectorTTTruncRanksTT`. -/
noncomputable def sectorTTTruncRanks (w : Fin n → ℕ) (s : Fin (d - 1) → ℕ)
    (X : (Fin d → Fin n) → ℝ) : (Fin d → Fin n) → ℝ := (sectorTTTruncRanksTT w s X).eval
/-- Definitional expansion of `TensorTrain.sectorTTTruncRanks`. -/
theorem sectorTTTruncRanks_def (w : Fin n → ℕ) (s : Fin (d - 1) → ℕ) (X : (Fin d → Fin n) → ℝ) :
    sectorTTTruncRanks w s X = (sectorTTTruncRanksTT w s X).eval := by rfl
@[simp, grind =] theorem sectorTTTruncRanks_apply (w : Fin n → ℕ) (s : Fin (d - 1) → ℕ)
    (X : (Fin d → Fin n) → ℝ) (α : Fin d → Fin n) :
    sectorTTTruncRanks w s X α = (sectorTTTruncRanksTT w s X).eval α := by rfl
/-- Bond quantum-number labels associated with `TensorTrain.sectorTTTruncRanksTT`. -/
noncomputable def sectorTTTruncRanksBond (w : Fin n → ℕ) (N : ℕ) (s : Fin (d - 1) → ℕ)
    (X : (Fin d → Fin n) → ℝ) (j : Fin (d + 1)) :
    Fin ((sectorTTTruncRanksTT w s X).rank j) → ℕ := ttSVDBond w (fun k _ _ ↦ s k) X N j
/-- `sectorTTTruncRanksTT w s X` is unconditionally left-orthogonal. -/
theorem isLeftOrthogonal_sectorTTTruncRanksTT (w : Fin n → ℕ) (s : Fin (d - 1) → ℕ)
    (X : (Fin d → Fin n) → ℝ) : (sectorTTTruncRanksTT w s X).IsLeftOrthogonal :=
  isLeftOrthogonal_ttSVDSweep w (fun k _ _ ↦ s k) X
/-- Every interior bond rank of `sectorTTTruncRanksTT w s X` is at most `s k`. -/
theorem rank_sectorTTTruncRanksTT_le (w : Fin n → ℕ) (s : Fin (d - 1) → ℕ)
    (X : (Fin d → Fin n) → ℝ) (k : Fin (d - 1)) :
    (sectorTTTruncRanksTT w s X).rank ⟨k.1 + 1, by omega⟩ ≤ s k := by
  dsimp [sectorTTTruncRanksTT]; rw [rank_ttSVDSweep_eq]; exact Nat.min_le_left _ _
/-- Every interior unfolding rank of `sectorTTTruncRanks w s X` is at most `s k`. -/
theorem ttRankVec_sectorTTTruncRanks_le (w : Fin n → ℕ) (s : Fin (d - 1) → ℕ)
    (X : (Fin d → Fin n) → ℝ) (k : Fin (d - 1)) :
    ttRankVec (sectorTTTruncRanks w s X) k ≤ s k :=
  (ttRankVec_eval_le _ k).trans (rank_sectorTTTruncRanksTT_le w s X k)
/-- If `1 ≤ d` and `InQuantumSector w N X`, `sectorTTTruncRanksTT w s X` is `(w, N)`-sector graded.
-/
theorem isSectorGradedTT_sectorTTTruncRanksTT (hd : 1 ≤ d) {w : Fin n → ℕ} {N : ℕ}
    (s : Fin (d - 1) → ℕ) {X : (Fin d → Fin n) → ℝ} (hX : InQuantumSector w N X) :
    IsSectorGradedTT w N (sectorTTTruncRanksTT w s X) (sectorTTTruncRanksBond w N s X) :=
  isSectorGradedTT_ttSVDSweep hd w N (fun k _ _ ↦ s k) hX
/-- If `1 ≤ d` and `InQuantumSector w N X`, `sectorTTTruncRanks w s X` lies in the `N`-sector. -/
theorem inQuantumSector_sectorTTTruncRanks (hd : 1 ≤ d) {w : Fin n → ℕ} {N : ℕ}
    (s : Fin (d - 1) → ℕ) {X : (Fin d → Fin n) → ℝ} (hX : InQuantumSector w N X) :
    InQuantumSector w N (sectorTTTruncRanks w s X) :=
  inQuantumSector_eval_of_isSectorGradedTT (isSectorGradedTT_sectorTTTruncRanksTT hd s hX)
/-- **Global unfolding singular-value tail bound for sector-adapted TT-SVD**. -/
theorem sq_norm_sub_sectorTTTruncRanks_le_sum_singularValues (hd : 1 ≤ d)
    {w : Fin n → ℕ} {N : ℕ} (s : Fin (d - 1) → ℕ) {X : (Fin d → Fin n) → ℝ}
    (hX : InQuantumSector w N X) :
    ‖tensorEuclideanEquiv d n (X - sectorTTTruncRanks w s X)‖ ^ 2 ≤
      ∑ k : Fin (d - 1),
        ∑ j : {j : Fin (min (n ^ (k.1 + 1)) (n ^ (d - (k.1 + 1)))) // s k ≤ (j.1 : ℕ)},
          ((Matrix.toEuclideanLin (unfolding (k.1 + 1) (by omega) X)).singularValues j.1) ^ 2 := by
  dsimp [sectorTTTruncRanks, sectorTTTruncRanksTT]
  rw [sq_norm_sub_ttSVDSweep_eq_sum w (fun k _ _ ↦ s k) hd N hX]
  exact Finset.sum_le_sum fun k _ ↦ svdTailSq_step_le_unfolding w (fun k _ _ ↦ s k) X k (s k)
/-- **Euclidean `√(d - 1)` quasi-optimality for sector-adapted TT-SVD**. -/
theorem norm_sub_sectorTTTruncRanks_le (hd : 1 ≤ d) {w : Fin n → ℕ} {N : ℕ}
    {s : Fin (d - 1) → ℕ} {X Y : (Fin d → Fin n) → ℝ} (hX : InQuantumSector w N X)
    (hY : ∀ k : Fin (d - 1), ttRankVec Y k ≤ s k) :
    ‖tensorEuclideanEquiv d n (X - sectorTTTruncRanks w s X)‖ ≤
      Real.sqrt (d - 1 : ℝ) * ‖tensorEuclideanEquiv d n (X - Y)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr (by exact_mod_cast hd))]
  calc ‖tensorEuclideanEquiv d n (X - sectorTTTruncRanks w s X)‖ ^ 2
      ≤ ∑ k : Fin (d - 1),
          ∑ j : {j : Fin (min (n ^ (k.1 + 1)) (n ^ (d - (k.1 + 1)))) // s k ≤ (j.1 : ℕ)},
            ((Matrix.toEuclideanLin (unfolding (k.1 + 1) (by omega) X)).singularValues j.1) ^ 2 :=
        sq_norm_sub_sectorTTTruncRanks_le_sum_singularValues hd s hX
    _ ≤ ∑ _k : Fin (d - 1), ‖tensorEuclideanEquiv d n (X - Y)‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ unfolding_singularValues_tail_le_frobNorm_sub X Y k (hY k)
    _ = ((d : ℝ) - 1) * ‖tensorEuclideanEquiv d n (X - Y)‖ ^ 2 := by simp [Nat.cast_sub hd]
/-- **Operator-weighted energy-norm quasi-optimality for sector-adapted TT-SVD**. -/
theorem sqrt_inner_sub_sectorTTTruncRanks_le (hd : 1 ≤ d) {w : Fin n → ℕ} {N : ℕ}
    {s : Fin (d - 1) → ℕ} {X Y : (Fin d → Fin n) → ℝ} (hX : InQuantumSector w N X)
    (hY : ∀ k : Fin (d - 1), ttRankVec Y k ≤ s k)
    {A : EuclideanSpace ℝ (Fin d → Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d → Fin n)}
    {c_low c_high : ℝ} (hclow : 0 < c_low) (hchigh : 0 ≤ c_high)
    (hlow : ∀ z, c_low * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ) (hhigh : ∀ z, ⟪A z, z⟫_ℝ ≤ c_high * ‖z‖ ^ 2) :
    Real.sqrt ⟪A (tensorEuclideanEquiv d n (X - sectorTTTruncRanks w s X)),
        tensorEuclideanEquiv d n (X - sectorTTTruncRanks w s X)⟫_ℝ ≤
      Real.sqrt (c_high / c_low) * Real.sqrt (d - 1 : ℝ) *
        Real.sqrt ⟪A (tensorEuclideanEquiv d n (X - Y)),
          tensorEuclideanEquiv d n (X - Y)⟫_ℝ := by
  let et := tensorEuclideanEquiv d n (X - sectorTTTruncRanks w s X)
  let eY := tensorEuclideanEquiv d n (X - Y)
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
  have hnorm_sq : ‖et‖ ^ 2 ≤ ((d : ℝ) - 1) * ‖eY‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg et) (norm_sub_sectorTTTruncRanks_le hd hX hY) 2
    rwa [mul_pow, Real.sq_sqrt hd_nn] at hsq
  have heY_bound : ‖eY‖ ^ 2 ≤ ⟪A eY, eY⟫_ℝ / c_low :=
    (le_div_iff₀ hclow).mpr (by linarith [hlow eY])
  have hquad : ⟪A et, et⟫_ℝ ≤ (c_high / c_low) * ((d : ℝ) - 1) * ⟪A eY, eY⟫_ℝ :=
    (hhigh et).trans <| (mul_le_mul_of_nonneg_left hnorm_sq hchigh).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heY_bound hd_nn) hchigh).trans_eq
        (by ring)
  exact (Real.sqrt_le_sqrt hquad).trans_eq <| by
    rw [Real.sqrt_mul (mul_nonneg (div_nonneg hchigh hclow.le) hd_nn),
      Real.sqrt_mul (div_nonneg hchigh hclow.le)]
/-- **Sector-adapted tolerance-prescribed adaptive TT-SVD tensor train**. -/
noncomputable def sectorTTTruncTolTT (w : Fin n → ℕ) (ε : ℝ)
    (X : (Fin d → Fin n) → ℝ) : TensorTrain d n :=
  ttSVDSweep w (fun _ _ M ↦ adaptiveStepRank (ε ^ 2 / (d - 1 : ℝ)) M) X
/-- Evaluated tensor of `TensorTrain.sectorTTTruncTolTT`. -/
noncomputable def sectorTTTruncTol (w : Fin n → ℕ) (ε : ℝ)
    (X : (Fin d → Fin n) → ℝ) : (Fin d → Fin n) → ℝ := (sectorTTTruncTolTT w ε X).eval
/-- Definitional expansion of `TensorTrain.sectorTTTruncTol`. -/
theorem sectorTTTruncTol_def (w : Fin n → ℕ) (ε : ℝ) (X : (Fin d → Fin n) → ℝ) :
    sectorTTTruncTol w ε X = (sectorTTTruncTolTT w ε X).eval := by rfl
@[simp, grind =] theorem sectorTTTruncTol_apply (w : Fin n → ℕ) (ε : ℝ) (X : (Fin d → Fin n) → ℝ)
    (α : Fin d → Fin n) : sectorTTTruncTol w ε X α = (sectorTTTruncTolTT w ε X).eval α := by rfl
/-- Bond quantum-number labels associated with `TensorTrain.sectorTTTruncTolTT`. -/
noncomputable def sectorTTTruncTolBond (w : Fin n → ℕ) (N : ℕ) (ε : ℝ)
    (X : (Fin d → Fin n) → ℝ) (j : Fin (d + 1)) :
    Fin ((sectorTTTruncTolTT w ε X).rank j) → ℕ :=
  ttSVDBond w (fun _ _ M ↦ adaptiveStepRank (ε ^ 2 / (d - 1 : ℝ)) M) X N j
/-- `sectorTTTruncTolTT w ε X` is unconditionally left-orthogonal. -/
theorem isLeftOrthogonal_sectorTTTruncTolTT (w : Fin n → ℕ) (ε : ℝ) (X : (Fin d → Fin n) → ℝ) :
    (sectorTTTruncTolTT w ε X).IsLeftOrthogonal :=
  isLeftOrthogonal_ttSVDSweep w (fun _ _ M ↦ adaptiveStepRank (ε ^ 2 / (d - 1 : ℝ)) M) X
/-- If `1 ≤ d` and `InQuantumSector w N X`, `sectorTTTruncTolTT w ε X` is `(w, N)`-sector graded.
-/
theorem isSectorGradedTT_sectorTTTruncTolTT (hd : 1 ≤ d) {w : Fin n → ℕ} {N : ℕ} (ε : ℝ)
    {X : (Fin d → Fin n) → ℝ} (hX : InQuantumSector w N X) :
    IsSectorGradedTT w N (sectorTTTruncTolTT w ε X) (sectorTTTruncTolBond w N ε X) :=
  isSectorGradedTT_ttSVDSweep hd w N (fun _ _ M ↦ adaptiveStepRank (ε ^ 2 / (d - 1 : ℝ)) M) hX
/-- If `1 ≤ d` and `InQuantumSector w N X`, `sectorTTTruncTol w ε X` lies in the `N`-sector. -/
theorem inQuantumSector_sectorTTTruncTol (hd : 1 ≤ d) {w : Fin n → ℕ} {N : ℕ} (ε : ℝ)
    {X : (Fin d → Fin n) → ℝ} (hX : InQuantumSector w N X) :
    InQuantumSector w N (sectorTTTruncTol w ε X) :=
  inQuantumSector_eval_of_isSectorGradedTT (isSectorGradedTT_sectorTTTruncTolTT hd ε hX)
/-- **Tolerance accuracy for sector-adapted adaptive TT-SVD**. -/
theorem norm_sub_sectorTTTruncTol_le (hd : 1 ≤ d) {w : Fin n → ℕ} {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {X : (Fin d → Fin n) → ℝ} (hX : InQuantumSector w N X) :
    ‖tensorEuclideanEquiv d n (X - sectorTTTruncTol w ε X)‖ ≤ ε := by
  refine (sq_le_sq₀ (norm_nonneg _) hε).mp ?_; dsimp [sectorTTTruncTol, sectorTTTruncTolTT]
  rw [sq_norm_sub_ttSVDSweep_eq_sum w
    (fun _ _ M ↦ adaptiveStepRank (ε ^ 2 / (d - 1 : ℝ)) M) hd N hX]
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp [sq_nonneg ε]
  · have hd_pos : (0 : ℝ) < (d : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hd2)
    have hτ : 0 ≤ ε ^ 2 / ((d : ℝ) - 1) := div_nonneg (sq_nonneg ε) hd_pos.le
    refine (Finset.sum_le_sum fun _ _ ↦ svdTailSq_adaptiveStepRank_le hτ _).trans ?_
    simp [Nat.cast_sub hd, mul_div_cancel₀ _ hd_pos.ne']
/-- **Simultaneous per-bond rank optimality for sector-adapted adaptive TT-SVD**. -/
theorem rank_sectorTTTruncTolTT_le_of_dist_le (w : Fin n → ℕ) {ε : ℝ}
    {s : Fin (d - 1) → ℕ} {X Y : (Fin d → Fin n) → ℝ}
    (hY : ∀ k : Fin (d - 1), ttRankVec Y k ≤ s k)
    (hdist : Real.sqrt (d - 1 : ℝ) * ‖tensorEuclideanEquiv d n (X - Y)‖ ≤ ε) (k : Fin (d - 1)) :
    (sectorTTTruncTolTT w ε X).rank ⟨k.1 + 1, by omega⟩ ≤ s k := by
  have hd2 : 2 ≤ d := by have := k.2; omega
  have hd_pos : (0 : ℝ) < (d : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hd2)
  have hτ : 0 ≤ ε ^ 2 / ((d : ℝ) - 1) := div_nonneg (sq_nonneg _) hd_pos.le
  have hdist_sq : ‖tensorEuclideanEquiv d n (X - Y)‖ ^ 2 ≤ ε ^ 2 / ((d : ℝ) - 1) := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hdist 2
    rw [mul_pow, Real.sq_sqrt hd_pos.le] at hsq; exact (le_div_iff₀ hd_pos).mpr (by linarith)
  dsimp [sectorTTTruncTolTT]; rw [rank_ttSVDSweep_eq]
  refine (Nat.min_le_left _ _).trans (adaptiveStepRank_le_of_svdTailSq_le hτ ?_)
  open scoped Matrix.Norms.Frobenius in
  have hk1 : k.1 + 1 < d := by omega
  let policy : RankPolicy d n := fun _ _ M ↦ adaptiveStepRank (ε ^ 2 / ((d : ℝ) - 1)) M
  let V := sweepStepMat (ttSweepState w policy X k.1 (Nat.lt_of_succ_lt hk1)).U
  let Q := V * Vᵀ; let Xk := unfolding (k.1 + 1) (Nat.le_of_lt hk1) X
  let Yk := unfolding (k.1 + 1) (Nat.le_of_lt hk1) Y
  have hV_orth := isOrthonormalCols_sweepStepMat_ttSweepState w policy X k.1 hk1
  have htail_eq : svdTailSq (Vᵀ * Xk) (s k) = svdTailSq (Q * Xk) (s k) := by
    rw [svdTailSq_eq_sum_range_right, svdTailSq_eq_sum_range_right,
      singularValues_proj_mul_eq hV_orth Xk]
  calc svdTailSq (Vᵀ * Xk) (s k) = svdTailSq (Q * Xk) (s k) := htail_eq
    _ ≤ ‖Q * Xk - Q * Yk‖ ^ 2 := Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le
        (Q * Xk) ((Matrix.rank_mul_le_right Q Yk).trans (hY k))
    _ = PaperLib.Matrix.frobNorm (Q * (Xk - Yk)) ^ 2 := by
        rw [← Matrix.mul_sub, PaperLib.Matrix.frobNorm_eq_frobenius_norm]
    _ ≤ PaperLib.Matrix.frobNorm (Xk - Yk) ^ 2 := frobNorm_proj_mul_le hV_orth (Xk - Yk)
    _ = ‖tensorEuclideanEquiv d n (X - Y)‖ ^ 2 := by
        rw [← unfolding_sub, sq_norm_tensorEuclideanEquiv_eq_frobNorm_sq_unfolding]
    _ ≤ ε ^ 2 / ((d : ℝ) - 1) := hdist_sq
/-- Unfolding rank corollary of `rank_sectorTTTruncTolTT_le_of_dist_le`. -/
theorem ttRankVec_sectorTTTruncTol_le_of_dist_le (w : Fin n → ℕ) {ε : ℝ}
    {s : Fin (d - 1) → ℕ} {X Y : (Fin d → Fin n) → ℝ}
    (hY : ∀ k : Fin (d - 1), ttRankVec Y k ≤ s k)
    (hdist : Real.sqrt (d - 1 : ℝ) * ‖tensorEuclideanEquiv d n (X - Y)‖ ≤ ε) (k : Fin (d - 1)) :
    ttRankVec (sectorTTTruncTol w ε X) k ≤ s k :=
  (ttRankVec_eval_le _ k).trans (rank_sectorTTTruncTolTT_le_of_dist_le w hY hdist k)
/-- Maximum TT-rank optimality for `sectorTTTruncTol`. -/
theorem maxTTRank_sectorTTTruncTol_le_of_dist_le (w : Fin n → ℕ) {ε : ℝ}
    {X Y : (Fin d → Fin n) → ℝ}
    (hdist : Real.sqrt (d - 1 : ℝ) * ‖tensorEuclideanEquiv d n (X - Y)‖ ≤ ε) :
    maxTTRank (sectorTTTruncTol w ε X) ≤ maxTTRank Y :=
  maxTTRank_le_iff.mpr fun k ↦
    ttRankVec_sectorTTTruncTol_le_of_dist_le w (fun j ↦ ttRankVec_le_maxTTRank Y j) hdist k
end QuantumSector

/-! ### 3. Rank-Prescribed TT-SVD Truncation (`ttTruncRanksTT`, `ttTruncRanks`) -/
section RankPrescribed
variable {d n : ℕ}
/-- **Sequential rank-prescribed TT-SVD tensor train** `ttTruncRanksTT s X`. -/
noncomputable def ttTruncRanksTT (s : Fin (d - 1) → ℕ) (X : (Fin d → Fin n) → ℝ) :
    TensorTrain d n := sectorTTTruncRanksTT 0 s X
/-- Definitional expansion of `TensorTrain.ttTruncRanksTT`. -/
theorem ttTruncRanksTT_def (s : Fin (d - 1) → ℕ) (X : (Fin d → Fin n) → ℝ) :
    ttTruncRanksTT s X = sectorTTTruncRanksTT 0 s X := by rfl
/-- **Rank-prescribed TT-SVD truncation** `ttTruncRanks s X := (ttTruncRanksTT s X).eval`. -/
noncomputable def ttTruncRanks (s : Fin (d - 1) → ℕ) (X : (Fin d → Fin n) → ℝ) :
    (Fin d → Fin n) → ℝ := (ttTruncRanksTT s X).eval
/-- Definitional expansion of `TensorTrain.ttTruncRanks`. -/
theorem ttTruncRanks_def (s : Fin (d - 1) → ℕ) (X : (Fin d → Fin n) → ℝ) :
    ttTruncRanks s X = (ttTruncRanksTT s X).eval := by rfl
@[simp, grind =] theorem ttTruncRanks_apply (s : Fin (d - 1) → ℕ) (X : (Fin d → Fin n) → ℝ)
    (α : Fin d → Fin n) : ttTruncRanks s X α = (ttTruncRanksTT s X).eval α := by rfl
/-- `ttTruncRanksTT s X` is unconditionally left-orthogonal. -/
theorem isLeftOrthogonal_ttTruncRanksTT (s : Fin (d - 1) → ℕ) (X : (Fin d → Fin n) → ℝ) :
    (ttTruncRanksTT s X).IsLeftOrthogonal := isLeftOrthogonal_sectorTTTruncRanksTT 0 s X
/-- Every interior bond rank of `ttTruncRanksTT s X` is at most `s k`. -/
theorem rank_ttTruncRanksTT_le (s : Fin (d - 1) → ℕ) (X : (Fin d → Fin n) → ℝ) (k : Fin (d - 1)) :
    (ttTruncRanksTT s X).rank ⟨k.1 + 1, by omega⟩ ≤ s k := rank_sectorTTTruncRanksTT_le 0 s X k
/-- Every interior unfolding rank of `ttTruncRanks s X` is at most `s k`. -/
theorem ttRankVec_ttTruncRanks_le (s : Fin (d - 1) → ℕ) (X : (Fin d → Fin n) → ℝ)
    (k : Fin (d - 1)) : ttRankVec (ttTruncRanks s X) k ≤ s k :=
  ttRankVec_sectorTTTruncRanks_le 0 s X k
/-- **Global unfolding singular-value tail bound** for `ttTruncRanks s X` (`1 ≤ d`). -/
theorem sq_norm_sub_ttTruncRanks_le_sum_singularValues (hd : 1 ≤ d) (s : Fin (d - 1) → ℕ)
    (X : (Fin d → Fin n) → ℝ) :
    ‖tensorEuclideanEquiv d n (X - ttTruncRanks s X)‖ ^ 2 ≤
      ∑ k : Fin (d - 1),
        ∑ j : {j : Fin (min (n ^ (k.1 + 1)) (n ^ (d - (k.1 + 1)))) // s k ≤ (j.1 : ℕ)},
          ((Matrix.toEuclideanLin (unfolding (k.1 + 1) (by omega) X)).singularValues j.1) ^ 2 :=
  sq_norm_sub_sectorTTTruncRanks_le_sum_singularValues hd s (inQuantumSector_zero_weights X)
/-- **Euclidean `√(d - 1)` quasi-optimality of TT-SVD**. -/
theorem norm_sub_ttTruncRanks_le (hd : 1 ≤ d) {s : Fin (d - 1) → ℕ}
    {X Y : (Fin d → Fin n) → ℝ} (hY : ∀ k : Fin (d - 1), ttRankVec Y k ≤ s k) :
    ‖tensorEuclideanEquiv d n (X - ttTruncRanks s X)‖ ≤
      Real.sqrt (d - 1 : ℝ) * ‖tensorEuclideanEquiv d n (X - Y)‖ :=
  norm_sub_sectorTTTruncRanks_le hd (inQuantumSector_zero_weights X) hY
/-- **Exact reconstruction**: if `1 ≤ d` and `∀ k, ttRankVec X k ≤ s k`, `ttTruncRanks s X = X`. -/
theorem ttTruncRanks_eq_self_of_ttRankVec_le (hd : 1 ≤ d) {s : Fin (d - 1) → ℕ}
    {X : (Fin d → Fin n) → ℝ} (hX : ∀ k : Fin (d - 1), ttRankVec X k ≤ s k) :
    ttTruncRanks s X = X := by
  have hle := norm_sub_ttTruncRanks_le hd (X := X) hX
  rw [sub_self, map_zero, norm_zero, mul_zero] at hle
  exact (sub_eq_zero.mp ((tensorEuclideanEquiv d n).map_eq_zero_iff.mp
    (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))))).symm
/-- **Left-orthogonal TT realization of bounded TT ranks** (`1 ≤ d`). -/
theorem exists_leftOrthogonal_eval_eq_of_ttRankVec_le (hd : 1 ≤ d) {s : Fin (d - 1) → ℕ}
    {X : (Fin d → Fin n) → ℝ} (hX : ∀ k : Fin (d - 1), ttRankVec X k ≤ s k) :
    ∃ T : TensorTrain d n, T.IsLeftOrthogonal ∧
      (∀ k : Fin (d - 1), T.rank ⟨k.1 + 1, by omega⟩ ≤ s k) ∧ T.eval = X :=
  ⟨ttTruncRanksTT s X, isLeftOrthogonal_ttTruncRanksTT s X, rank_ttTruncRanksTT_le s X,
    ttTruncRanks_eq_self_of_ttRankVec_le hd hX⟩
/-- **Exact left-orthogonal TT realization** with interior bond ranks `ttRankVec X` (`1 ≤ d`). -/
theorem exists_leftOrthogonal_eval_eq_and_rank_eq (hd : 1 ≤ d) (X : (Fin d → Fin n) → ℝ) :
    ∃ T : TensorTrain d n, T.IsLeftOrthogonal ∧
      (∀ k : Fin (d - 1), T.rank ⟨k.1 + 1, by omega⟩ = ttRankVec X k) ∧ T.eval = X := by
  obtain ⟨T, horth, hle, heval⟩ :=
    exists_leftOrthogonal_eval_eq_of_ttRankVec_le hd (s := ttRankVec X) (fun _ ↦ le_rfl)
  exact ⟨T, horth, fun k ↦ le_antisymm (hle k) (heval ▸ ttRankVec_eval_le T k), heval⟩
/-- **Operator-weighted energy-norm quasi-optimality of TT-SVD**. -/
theorem sqrt_inner_sub_ttTruncRanks_le (hd : 1 ≤ d) {s : Fin (d - 1) → ℕ}
    {X Y : (Fin d → Fin n) → ℝ} (hY : ∀ k : Fin (d - 1), ttRankVec Y k ≤ s k)
    {A : EuclideanSpace ℝ (Fin d → Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d → Fin n)}
    {c_low c_high : ℝ} (hclow : 0 < c_low) (hchigh : 0 ≤ c_high)
    (hlow : ∀ z, c_low * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ) (hhigh : ∀ z, ⟪A z, z⟫_ℝ ≤ c_high * ‖z‖ ^ 2) :
    Real.sqrt ⟪A (tensorEuclideanEquiv d n (X - ttTruncRanks s X)),
        tensorEuclideanEquiv d n (X - ttTruncRanks s X)⟫_ℝ ≤
      Real.sqrt (c_high / c_low) * Real.sqrt (d - 1 : ℝ) *
        Real.sqrt ⟪A (tensorEuclideanEquiv d n (X - Y)),
          tensorEuclideanEquiv d n (X - Y)⟫_ℝ :=
  sqrt_inner_sub_sectorTTTruncRanks_le hd (inQuantumSector_zero_weights X) hY hclow hchigh hlow
    hhigh
end RankPrescribed

/-! ### 4. Tolerance-Prescribed Adaptive TT-SVD Truncation (`ttTruncTolTT`, `ttTruncTol`) -/
section TolerancePrescribed
variable {d n : ℕ}
/-- **Tolerance-prescribed adaptive TT-SVD tensor train** `ttTruncTolTT ε X`. -/
noncomputable def ttTruncTolTT (ε : ℝ) (X : (Fin d → Fin n) → ℝ) : TensorTrain d n :=
  sectorTTTruncTolTT 0 ε X
/-- Definitional expansion of `TensorTrain.ttTruncTolTT`. -/
theorem ttTruncTolTT_def (ε : ℝ) (X : (Fin d → Fin n) → ℝ) :
    ttTruncTolTT ε X = sectorTTTruncTolTT 0 ε X := by rfl
/-- **Tolerance-prescribed adaptive TT-SVD truncation** `ttTruncTol ε X := (ttTruncTolTT ε X).eval`.
-/
noncomputable def ttTruncTol (ε : ℝ) (X : (Fin d → Fin n) → ℝ) : (Fin d → Fin n) → ℝ :=
  (ttTruncTolTT ε X).eval
/-- Definitional expansion of `TensorTrain.ttTruncTol`. -/
theorem ttTruncTol_def (ε : ℝ) (X : (Fin d → Fin n) → ℝ) :
    ttTruncTol ε X = (ttTruncTolTT ε X).eval := by rfl
@[simp, grind =] theorem ttTruncTol_apply (ε : ℝ) (X : (Fin d → Fin n) → ℝ) (α : Fin d → Fin n) :
    ttTruncTol ε X α = (ttTruncTolTT ε X).eval α := by rfl
/-- `ttTruncTolTT ε X` is unconditionally left-orthogonal. -/
theorem isLeftOrthogonal_ttTruncTolTT (ε : ℝ) (X : (Fin d → Fin n) → ℝ) :
    (ttTruncTolTT ε X).IsLeftOrthogonal := isLeftOrthogonal_sectorTTTruncTolTT 0 ε X
/-- **Prescribed Euclidean accuracy**: `‖tensorEuclideanEquiv d n (X - ttTruncTol ε X)‖ ≤ ε`. -/
theorem norm_sub_ttTruncTol_le (hd : 1 ≤ d) {ε : ℝ} (hε : 0 ≤ ε) (X : (Fin d → Fin n) → ℝ) :
    ‖tensorEuclideanEquiv d n (X - ttTruncTol ε X)‖ ≤ ε :=
  norm_sub_sectorTTTruncTol_le hd hε (inQuantumSector_zero_weights X)
/-- **Simultaneous bond-rank optimality of adaptive TT-SVD**. -/
theorem rank_ttTruncTolTT_le_of_dist_le {ε : ℝ} {s : Fin (d - 1) → ℕ}
    {X Y : (Fin d → Fin n) → ℝ} (hY : ∀ k : Fin (d - 1), ttRankVec Y k ≤ s k)
    (hdist : Real.sqrt (d - 1 : ℝ) * ‖tensorEuclideanEquiv d n (X - Y)‖ ≤ ε) (k : Fin (d - 1)) :
    (ttTruncTolTT ε X).rank ⟨k.1 + 1, by omega⟩ ≤ s k :=
  rank_sectorTTTruncTolTT_le_of_dist_le 0 hY hdist k
/-- **Simultaneous unfolding-rank optimality of adaptive TT-SVD**. -/
theorem ttRankVec_ttTruncTol_le_of_dist_le {ε : ℝ} {s : Fin (d - 1) → ℕ}
    {X Y : (Fin d → Fin n) → ℝ} (hY : ∀ k : Fin (d - 1), ttRankVec Y k ≤ s k)
    (hdist : Real.sqrt (d - 1 : ℝ) * ‖tensorEuclideanEquiv d n (X - Y)‖ ≤ ε) (k : Fin (d - 1)) :
    ttRankVec (ttTruncTol ε X) k ≤ s k := ttRankVec_sectorTTTruncTol_le_of_dist_le 0 hY hdist k
/-- **Maximum TT-rank optimality of adaptive TT-SVD**. -/
theorem maxTTRank_ttTruncTol_le_of_dist_le {ε : ℝ} {X Y : (Fin d → Fin n) → ℝ}
    (hdist : Real.sqrt (d - 1 : ℝ) * ‖tensorEuclideanEquiv d n (X - Y)‖ ≤ ε) :
    maxTTRank (ttTruncTol ε X) ≤ maxTTRank Y := maxTTRank_sectorTTTruncTol_le_of_dist_le 0 hdist
end TolerancePrescribed

/-! ### 5. Concrete `d = 3, n = 2` Compression and Single-Particle W-State Witnesses -/
section Witnesses
private lemma rank_eq_two_of_submatrix {m q : Type*} [Fintype q] {A : Matrix m q ℝ}
    (hle : A.rank ≤ 2) (rIdx : Fin 2 → m) (cIdx : Fin 2 → q)
    (hdet : (A.submatrix rIdx cIdx).det ≠ 0) : A.rank = 2 :=
  le_antisymm hle <| calc
    2 = Fintype.card (Fin 2) := rfl
    _ = (A.submatrix rIdx cIdx).rank := (Matrix.rank_of_det_ne_zero hdet).symm
    _ ≤ A.rank := Matrix.rank_submatrix_le _ _ _
private lemma finSplit3_1 (r : Fin 1 → Fin 2) (c : Fin 2 → Fin 2) :
    (finSplitEquiv 3 1 (by decide)).symm (r, c) = ![r 0, c 0, c 1] := by
  funext q; fin_cases q <;> rfl
private lemma finSplit3_2 (r : Fin 2 → Fin 2) (c : Fin 1 → Fin 2) :
    (finSplitEquiv 3 2 (by decide)).symm (r, c) = ![r 0, r 1, c 0] := by
  funext q; fin_cases q <;> rfl
private lemma sum_finThree_finTwo (f : (Fin 3 → Fin 2) → ℝ) :
    (∑ α : Fin 3 → Fin 2, f α) = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, f ![a, b, c] := by
  let e : Fin 2 × Fin 2 × Fin 2 ≃ (Fin 3 → Fin 2) :=
    { toFun := fun ⟨a, b, c⟩ ↦ ![a, b, c], invFun := fun α ↦ (α 0, α 1, α 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun α ↦ funext fun q ↦ by fin_cases q <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ ↦
    Fintype.sum_prod_type (fun bc : Fin 2 × Fin 2 ↦ f ![a, bc.1, bc.2])
/-- Weighted three-qubit GHZ tensor `4 • |000⟩ + 3 • |111⟩` on `(Fin 3 → Fin 2) → ℝ`. -/
def ghzWeighted3 (α : Fin 3 → Fin 2) : ℝ :=
  if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then 4
  else if α 0 = 1 ∧ α 1 = 1 ∧ α 2 = 1 then 3 else 0
/-- Exact interior TT unfolding rank vector `![2, 2]` of `ghzWeighted3`. -/
theorem ttRankVec_ghzWeighted3 : ttRankVec ghzWeighted3 = ![2, 2] := by
  ext k; fin_cases k
  · refine rank_eq_two_of_submatrix ((Matrix.rank_le_card_height _).trans (by simp))
      (fun i _ ↦ i) (fun j _ ↦ j) ?_
    have hsub : (unfolding 1 (by decide) ghzWeighted3).submatrix (fun i _ ↦ i) (fun j _ ↦ j) =
        Matrix.diagonal ![4, 3] := by
      ext i j; simp only [Matrix.submatrix_apply, unfolding_apply, finSplit3_1]
      fin_cases i <;> fin_cases j <;> simp [ghzWeighted3]
    rw [hsub, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  · refine rank_eq_two_of_submatrix ((Matrix.rank_le_card_width _).trans (by simp))
      (fun i _ ↦ i) (fun j _ ↦ j) ?_
    have hsub : (unfolding 2 (by decide) ghzWeighted3).submatrix (fun i _ ↦ i) (fun j _ ↦ j) =
        Matrix.diagonal ![4, 3] := by
      ext i j; simp only [Matrix.submatrix_apply, unfolding_apply, finSplit3_2]
      fin_cases i <;> fin_cases j <;> simp [ghzWeighted3]
    rw [hsub, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
/-- `ghzWeighted3` has maximum TT rank `2`. -/
theorem maxTTRank_ghzWeighted3 : maxTTRank ghzWeighted3 = 2 := by
  rw [maxTTRank_def, ttRankVec_ghzWeighted3]; decide
/-- Truncating `ghzWeighted3` to bond ranks `(1, 1)` yields a tensor of `maxTTRank ≤ 1`. -/
theorem maxTTRank_ttTruncRanks_one_ghzWeighted3_le :
    maxTTRank (ttTruncRanks (fun _ ↦ 1) ghzWeighted3) ≤ 1 :=
  maxTTRank_le_iff.mpr (ttRankVec_ttTruncRanks_le (fun _ ↦ 1) ghzWeighted3)
/-- Concrete positive compression witness on `d = 3, n = 2`: truncating `ghzWeighted3` to bond ranks
`(1, 1)` attains nontrivial error bounded between `3` and `3 * √2`. -/
theorem norm_sub_ttTruncRanks_one_ghzWeighted3_bounds :
    3 ≤ ‖tensorEuclideanEquiv 3 2 (ghzWeighted3 - ttTruncRanks (fun _ ↦ 1) ghzWeighted3)‖ ∧
      ‖tensorEuclideanEquiv 3 2 (ghzWeighted3 - ttTruncRanks (fun _ ↦ 1) ghzWeighted3)‖ ≤
        3 * Real.sqrt 2 := by
  let Ystar := ttTruncRanks (fun _ ↦ 1) ghzWeighted3
  refine ⟨?_, ?_⟩
  · let B : Matrix (Fin 2) (Fin 2) ℝ :=
      (unfolding 1 (by decide) Ystar).submatrix (fun i _ ↦ i) (fun j _ ↦ j)
    have hB_rank : B.rank ≤ 1 :=
      (Matrix.rank_submatrix_le _ _ _).trans (ttRankVec_ttTruncRanks_le (fun _ ↦ 1) ghzWeighted3 0)
    have hdet : B.det = 0 := by
      by_contra hne; have hr := Matrix.rank_of_det_ne_zero hne; simp at hr; omega
    rw [Matrix.det_fin_two] at hdet
    simp only [B, Matrix.submatrix_apply, unfolding_apply, finSplit3_1] at hdet
    have hsq : (3 : ℝ) ^ 2 ≤ ‖tensorEuclideanEquiv 3 2 (ghzWeighted3 - Ystar)‖ ^ 2 := by
      rw [norm_tensorEuclideanEquiv, Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def,
        sum_finThree_finTwo]
      simp only [Fin.sum_univ_two, Pi.sub_apply, ghzWeighted3]; norm_num
      rcases le_or_gt (Ystar ![1, 1, 1]) 0 with hy | hy
      · nlinarith [sq_nonneg (4 - Ystar ![0, 0, 0]), sq_nonneg (Ystar ![0, 0, 1]),
          sq_nonneg (Ystar ![0, 1, 0]), sq_nonneg (Ystar ![0, 1, 1]),
          sq_nonneg (Ystar ![1, 0, 0]), sq_nonneg (Ystar ![1, 0, 1]),
          sq_nonneg (Ystar ![1, 1, 0])]
      · nlinarith [sq_nonneg (Ystar ![0, 0, 0] + Ystar ![1, 1, 1] - 4),
          sq_nonneg (Ystar ![0, 1, 1] - Ystar ![1, 0, 0]), hdet,
          sq_nonneg (Ystar ![0, 0, 1]), sq_nonneg (Ystar ![0, 1, 0]),
          sq_nonneg (Ystar ![1, 0, 1]), sq_nonneg (Ystar ![1, 1, 0])]
    exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp hsq
  · let u : Fin 3 → Fin 2 → ℝ := fun q x ↦
      if q = 0 then (if x = 0 then 4 else 0) else (if x = 0 then 1 else 0)
    let Y₀ : (Fin 3 → Fin 2) → ℝ := Matrix.outerProd u
    have hY₀_rank : ∀ k : Fin 2, ttRankVec Y₀ k ≤ 1 := fun k ↦ by
      rw [ttRankVec_apply]; dsimp [Y₀]; rw [unfolding_outerProd]; exact Matrix.rank_vecMulVec_le _ _
    have hnorm_Y₀ : ‖tensorEuclideanEquiv 3 2 (ghzWeighted3 - Y₀)‖ = 3 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [norm_tensorEuclideanEquiv, Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def,
        sum_finThree_finTwo]
      simp [Fin.sum_univ_two, Fin.prod_univ_three, ghzWeighted3, Y₀, u, Matrix.outerProd_apply]
      norm_num
    have hq := norm_sub_ttTruncRanks_le (by decide : 1 ≤ 3) hY₀_rank (X := ghzWeighted3)
    rw [hnorm_Y₀] at hq; exact hq.trans_eq (by norm_num; ring)
/-- Three-qubit single-excitation **W-state** `|100⟩ + |010⟩ + |001⟩` on `(Fin 3 → Fin 2) → ℝ`. -/
def wState3 (α : Fin 3 → Fin 2) : ℝ := if (∑ q : Fin 3, (α q).1) = 1 then 1 else 0
/-- `wState3` belongs to the `N = 1` single-particle sector under `w x = x.1`. -/
theorem inQuantumSector_wState3 : InQuantumSector (fun x : Fin 2 ↦ x.1) 1 wState3 :=
  fun α hne ↦ by simp [wState3, hne]
/-- `wState3` has Euclidean norm `√3`. -/
theorem norm_wState3 : ‖tensorEuclideanEquiv 3 2 wState3‖ = Real.sqrt 3 := by
  rw [norm_tensorEuclideanEquiv, Matrix.frobeniusNorm_def, Matrix.frobeniusInner_def,
    sum_finThree_finTwo]
  congr 1; simp [Fin.sum_univ_two, Fin.sum_univ_three, wState3]; norm_num
/-- Exact interior TT unfolding rank vector `![2, 2]` of `wState3`. -/
theorem ttRankVec_wState3 : ttRankVec wState3 = ![2, 2] := by
  ext k; fin_cases k
  · let rIdx : Fin 2 → (Fin 1 → Fin 2) := fun i _ ↦ if i = 0 then 1 else 0
    let cIdx : Fin 2 → (Fin 2 → Fin 2) := fun j q ↦
      if j = 0 then 0 else if q = 0 then 1 else 0
    refine rank_eq_two_of_submatrix ((Matrix.rank_le_card_height _).trans (by simp)) rIdx cIdx ?_
    have hsub : (unfolding 1 (by decide) wState3).submatrix rIdx cIdx = 1 := by
      ext i j; simp only [Matrix.submatrix_apply, unfolding_apply, finSplit3_1]
      fin_cases i <;> fin_cases j <;> simp [rIdx, cIdx, wState3, Fin.sum_univ_three]
    rw [hsub, Matrix.det_one]; exact one_ne_zero
  · let rIdx : Fin 2 → (Fin 2 → Fin 2) := fun i q ↦
      if i = 0 then 0 else if q = 0 then 1 else 0
    let cIdx : Fin 2 → (Fin 1 → Fin 2) := fun j _ ↦ if j = 0 then 1 else 0
    refine rank_eq_two_of_submatrix ((Matrix.rank_le_card_width _).trans (by simp)) rIdx cIdx ?_
    have hsub : (unfolding 2 (by decide) wState3).submatrix rIdx cIdx = 1 := by
      ext i j; simp only [Matrix.submatrix_apply, unfolding_apply, finSplit3_2]
      fin_cases i <;> fin_cases j <;> simp [rIdx, cIdx, wState3, Fin.sum_univ_three]
    rw [hsub, Matrix.det_one]; exact one_ne_zero
/-- Sharpness witness: `wState3` lies in the `N = 1` sector yet has `maxTTRank wState3 = 2 > 1`. -/
theorem maxTTRank_wState3 : maxTTRank wState3 = 2 := by
  rw [maxTTRank_def, ttRankVec_wState3]; decide
/-- Sector-preserving rank-`(1, 1)` truncation of `wState3` stays inside the `N = 1` sector, has
`maxTTRank ≤ 1`, and achieves strictly positive error bounded above by `2`. -/
theorem sectorTTTruncRanks_one_wState3_spec :
    let Z := sectorTTTruncRanks (fun x : Fin 2 ↦ x.1) (fun _ ↦ 1) wState3
    InQuantumSector (fun x : Fin 2 ↦ x.1) 1 Z ∧ maxTTRank Z ≤ 1 ∧
      0 < ‖tensorEuclideanEquiv 3 2 (wState3 - Z)‖ ∧
      ‖tensorEuclideanEquiv 3 2 (wState3 - Z)‖ ≤ 2 := by
  intro Z
  have hsec :=
    inQuantumSector_sectorTTTruncRanks (by decide : 1 ≤ 3) (fun _ ↦ 1) inQuantumSector_wState3
  have hrank : maxTTRank Z ≤ 1 := maxTTRank_le_iff.mpr
    (ttRankVec_sectorTTTruncRanks_le (fun x : Fin 2 ↦ x.1) (fun _ ↦ 1) wState3)
  have hpos : 0 < ‖tensorEuclideanEquiv 3 2 (wState3 - Z)‖ := norm_pos_iff.mpr fun hzero ↦ by
    have heq : wState3 = Z := sub_eq_zero.mp ((tensorEuclideanEquiv 3 2).map_eq_zero_iff.mp hzero)
    rw [← heq, maxTTRank_wState3] at hrank; omega
  let u : Fin 3 → Fin 2 → ℝ := fun q x ↦
    if q = 0 then (if x = 1 then 1 else 0) else (if x = 0 then 1 else 0)
  let Y₁ : (Fin 3 → Fin 2) → ℝ := Matrix.outerProd u
  have hY₁_rank : ∀ k : Fin 2, ttRankVec Y₁ k ≤ 1 := fun k ↦ by
    rw [ttRankVec_apply]; dsimp [Y₁]; rw [unfolding_outerProd]; exact Matrix.rank_vecMulVec_le _ _
  have hnorm_Y₁ : ‖tensorEuclideanEquiv 3 2 (wState3 - Y₁)‖ = Real.sqrt 2 := by
    rw [norm_tensorEuclideanEquiv, Matrix.frobeniusNorm_def, Matrix.frobeniusInner_def,
      sum_finThree_finTwo]
    congr 1; simp [Fin.sum_univ_two, Fin.sum_univ_three, Fin.prod_univ_three, wState3, Y₁, u,
      Matrix.outerProd_apply]; norm_num
  have hle : ‖tensorEuclideanEquiv 3 2 (wState3 - Z)‖ ≤ 2 := by
    have hq := norm_sub_sectorTTTruncRanks_le (by decide : 1 ≤ 3) inQuantumSector_wState3 hY₁_rank
    rw [hnorm_Y₁] at hq
    refine hq.trans_eq ?_
    have h31 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
    rw [h31]; exact Real.mul_self_sqrt (by norm_num)
  exact ⟨hsec, hrank, hpos, hle⟩
end Witnesses

end TensorTrain
