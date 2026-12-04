module

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Rank
public import PaperLib.LinearAlgebra.TensorProduct.TtSvd

import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tensor-Train Orthogonalization, Minimal Unfolding Ranks, and TT-SVD Bounds

Bundled unit-boundary tensor-train (TT) core representations `TensorTrainCore` on heterogeneous
multiway arrays `((k : Fin d) → Fin (n k)) → R`, left- and right-orthogonality of TT cores with
exact real orthogonalization sweeps via column-space orthonormal factorization, the exact
prefix-unfolding rank characterization of minimal TT ranks over arbitrary fields, and the
equivalence bridge between `TensorTrain.AdmitsTTWithRanks` and `Matrix.HasTTRankAtMost` /
`Matrix.ttSvdApprox` with Frobenius error and `√d`-quasi-optimality bounds.

## Main definitions

* `PaperLib.NumericalAnalysis.TensorMethod.TensorTrainCore`,
  `PaperLib.NumericalAnalysis.TensorMethod.TensorTrainCore.cores`,
  `PaperLib.NumericalAnalysis.TensorMethod.TensorTrainCore.eval`,
  `PaperLib.NumericalAnalysis.TensorMethod.TensorTrainCore.storageCount`,
  `PaperLib.NumericalAnalysis.TensorMethod.TensorTrainCore.reverse`,
  `PaperLib.NumericalAnalysis.TensorMethod.TensorTrainCore.ofOuterProd`.
* `PaperLib.NumericalAnalysis.TensorMethod.TensorTrainCore.IsLeftOrthogonal`,
  `PaperLib.NumericalAnalysis.TensorMethod.TensorTrainCore.IsRightOrthogonal`.
* `PaperLib.NumericalAnalysis.TensorMethod.ttExtendRanks`.

## Main results

* `PaperLib.NumericalAnalysis.TensorMethod.admitsTTWithRanks_iff_exists_ttCore`,
  `PaperLib.NumericalAnalysis.TensorMethod.TensorTrainCore.admitsTTWithRanks_eval`,
  `PaperLib.NumericalAnalysis.TensorMethod.TensorTrainCore.storageCount_le_mul_sq`,
  `PaperLib.NumericalAnalysis.TensorMethod.TensorTrainCore.eval_reverse`,
  `PaperLib.NumericalAnalysis.TensorMethod.TensorTrainCore.storageCount_reverse`,
  `PaperLib.NumericalAnalysis.TensorMethod.TensorTrainCore.eval_ofOuterProd`.
* `PaperLib.NumericalAnalysis.TensorMethod.isRightOrthogonal_iff_reverse_isLeftOrthogonal`,
  `PaperLib.NumericalAnalysis.TensorMethod.isLeftOrthogonal_reverse_iff`,
  `PaperLib.NumericalAnalysis.TensorMethod.isRightOrthogonal_reverse_iff`,
  `PaperLib.NumericalAnalysis.TensorMethod.exists_leftOrthogonal_ttCore`,
  `PaperLib.NumericalAnalysis.TensorMethod.exists_rightOrthogonal_ttCore`.
* `PaperLib.NumericalAnalysis.TensorMethod.admitsTTWithRanks_iff_rank_prefixUnfolding_le`,
  `PaperLib.NumericalAnalysis.TensorMethod.exists_minimal_ttCore_of_ne_zero`,
  `PaperLib.NumericalAnalysis.TensorMethod.rank_prefixUnfolding_le_of_ttCore`,
  `PaperLib.NumericalAnalysis.TensorMethod.admitsTTWithRanks_of_hasTTRank`,
  `PaperLib.NumericalAnalysis.TensorMethod.exists_ttCore_of_hasTTRank`.
* `PaperLib.NumericalAnalysis.TensorMethod.rank_prefixUnfolding_eq_rank_bipartitionUnfold`,
  `PaperLib.NumericalAnalysis.TensorMethod.hasTTRankAtMost_iff_admitsTTWithRanks`,
  `PaperLib.NumericalAnalysis.TensorMethod.admitsTTWithRanks_ttSvdApprox`,
  `PaperLib.NumericalAnalysis.TensorMethod.exists_ttCore_ttSvdApprox`,
  `PaperLib.NumericalAnalysis.TensorMethod.ttSvd_frobenius_error_le`,
  `PaperLib.NumericalAnalysis.TensorMethod.ttSvd_quasiOptimality_sqrt`,
  `PaperLib.NumericalAnalysis.TensorMethod.ttSvd_quasiOptimality_sqrt_ttCore`,
  `PaperLib.NumericalAnalysis.TensorMethod.ttSvdApprox_eq_self_of_admitsTTWithRanks`.

## References

* I. V. Oseledets, *Tensor-Train Decomposition*,
  SIAM J. Sci. Comput. (2011), `doi:10.1137/090752286`.
* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*,
  Springer (2012), `doi:10.1007/978-3-642-28027-6`.
* T. G. Kolda and B. W. Bader, *Tensor Decompositions and Applications*,
  SIAM Rev. (2009), `doi:10.1137/07070111x`.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*,
  Johns Hopkins University Press (2013), `doi:10.56021/9781421407944`.
-/

public section

namespace PaperLib.NumericalAnalysis.TensorMethod

open scoped Matrix

/-! ### 1. Bundled unit-boundary tensor-train core representations -/

/-- A `d`-mode tensor-train representation with mode dimensions `n : Fin d → ℕ`, bond-rank
profile `r : Fin (d + 1) → ℕ` satisfying unit boundary ranks `r 0 = 1` and `r (Fin.last d) = 1`,
and entries in `R`. -/
@[ext]
structure TensorTrainCore (d : ℕ) (n : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (R : Type*) where
  /-- Underlying `TensorTrain.TTDecomposition` storing the `d` three-way cores. -/
  toTT : TensorTrain.TTDecomposition d n r R
  /-- Unit left boundary bond rank `r 0 = 1`. -/
  rank_zero : r 0 = 1
  /-- Unit right boundary bond rank `r d = 1`. -/
  rank_last : r (Fin.last d) = 1

namespace TensorTrainCore

section Basic
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}

/-- The `k`-th three-way tensor-train core of `T`, of shape `r k × n k × r (k + 1)`. -/
@[expose] def cores (T : TensorTrainCore d n r R) (k : Fin d) :
    Fin (r k.castSucc) → Fin (n k) → Fin (r k.succ) → R :=
  T.toTT.cores k

/-- Definitional expansion of `TensorTrainCore.cores`. -/
theorem cores_def (T : TensorTrainCore d n r R) (k : Fin d) :
    T.cores k = T.toTT.cores k := rfl

/-- Evaluation of `TensorTrainCore.cores` at mode `k` and indices `α`, `s`, `β`. -/
@[simp, grind =] theorem cores_apply (T : TensorTrainCore d n r R) (k : Fin d)
    (α : Fin (r k.castSucc)) (s : Fin (n k)) (β : Fin (r k.succ)) :
    T.cores k α s β = T.toTT.cores k α s β := rfl

/-- Left boundary rank of a `TensorTrainCore` is nonzero. -/
theorem neZero_rank_zero (T : TensorTrainCore d n r R) : NeZero (r 0) :=
  ⟨by rw [T.rank_zero]; exact Nat.one_ne_zero⟩

/-- Right boundary rank of a `TensorTrainCore` is nonzero. -/
theorem neZero_rank_last (T : TensorTrainCore d n r R) : NeZero (r (Fin.last d)) :=
  ⟨by rw [T.rank_last]; exact Nat.one_ne_zero⟩

/-- Canonical evaluation of a bundled tensor-train core representation `T` at multi-index `i`. -/
@[expose] def eval [Semiring R] (T : TensorTrainCore d n r R)
    (i : (k : Fin d) → Fin (n k)) : R :=
  T.toTT.prefixMat d le_rfl i
    ⟨0, T.rank_zero.symm ▸ Nat.zero_lt_one⟩ ⟨0, T.rank_last.symm ▸ Nat.zero_lt_one⟩

/-- Definitional expansion of `TensorTrainCore.eval`. -/
theorem eval_def [Semiring R] (T : TensorTrainCore d n r R) (i : (k : Fin d) → Fin (n k)) :
    T.eval i = T.toTT.prefixMat d le_rfl i
      ⟨0, T.rank_zero.symm ▸ Nat.zero_lt_one⟩ ⟨0, T.rank_last.symm ▸ Nat.zero_lt_one⟩ := rfl

/-- Agreement of `TensorTrainCore.eval` with `TensorTrain.TTDecomposition.eval`. -/
@[simp, grind =] theorem eval_eq_toTT_eval [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TensorTrainCore d n r R) : T.eval = T.toTT.eval :=
  funext fun i ↦ by rw [TensorTrain.TTDecomposition.eval_def]; rfl

/-- Every `TensorTrainCore` witnesses `TensorTrain.AdmitsTTWithRanks r T.eval`. -/
theorem admitsTTWithRanks_eval [Semiring R] (T : TensorTrainCore d n r R) :
    TensorTrain.AdmitsTTWithRanks r T.eval :=
  (TensorTrain.admitsTTWithRanks_def r T.eval).mpr ⟨T.rank_zero, T.rank_last, T.toTT, fun _ ↦ rfl⟩

/-- Total scalar parameter count of a bundled tensor-train representation. -/
@[expose] def storageCount (_T : TensorTrainCore d n r R) : ℕ :=
  TensorTrain.storageCount d n r

/-- Definitional expansion of `TensorTrainCore.storageCount`. -/
theorem storageCount_def (T : TensorTrainCore d n r R) :
    T.storageCount = TensorTrain.storageCount d n r := rfl

/-- Formula for `TensorTrainCore.storageCount` as a sum over modes. -/
@[simp, grind =] theorem storageCount_eq (T : TensorTrainCore d n r R) :
    T.storageCount = ∑ k : Fin d, r k.castSucc * n k * r k.succ :=
  TensorTrain.storageCount_def d n r

/-- Quadratic rank upper bound on `TensorTrainCore.storageCount`. -/
theorem storageCount_le_mul_sq (T : TensorTrainCore d n r R) {N Rmax : ℕ}
    (hn : ∀ k : Fin d, n k ≤ N) (hr : ∀ k : Fin (d + 1), r k ≤ Rmax) :
    T.storageCount ≤ d * N * Rmax ^ 2 :=
  TensorTrain.storageCount_le_mul_sq hn hr

/-- Mode-order reversal of a bundled tensor-train representation, reversing `n` and `r` via
`Fin.rev` and transposing every core slice. -/
@[expose] def reverse (T : TensorTrainCore d n r R) :
    TensorTrainCore d (n ∘ Fin.rev) (r ∘ Fin.rev) R where
  toTT := T.toTT.reverse
  rank_zero := by simpa [Function.comp_apply, Fin.rev_zero] using T.rank_last
  rank_last := by simpa [Function.comp_apply, Fin.rev_last] using T.rank_zero

/-- Underlying decomposition of `TensorTrainCore.reverse`. -/
@[simp, grind =] theorem toTT_reverse (T : TensorTrainCore d n r R) :
    T.reverse.toTT = T.toTT.reverse := rfl

/-- Core entry formula for `TensorTrainCore.reverse`. -/
@[grind =] theorem cores_reverse (T : TensorTrainCore d n r R) (k : Fin d)
    (α : Fin ((r ∘ Fin.rev) k.castSucc)) (s : Fin ((n ∘ Fin.rev) k))
    (β : Fin ((r ∘ Fin.rev) k.succ)) :
    T.reverse.cores k α s β =
      T.cores k.rev (Fin.cast (congr_arg r (Fin.rev_succ k)) β) s
        (Fin.cast (congr_arg r (Fin.rev_castSucc k)) α) :=
  T.toTT.cores_reverse k α s β

/-- Evaluating `T.reverse` at the reversed multi-index recovers `T.eval`. -/
@[simp] theorem eval_reverse [CommSemiring R] (T : TensorTrainCore d n r R)
    (i : (k : Fin d) → Fin (n k)) :
    T.reverse.eval (fun k ↦ i k.rev) = T.eval i := by
  have : NeZero (r 0) := T.neZero_rank_zero
  have : NeZero (r (Fin.last d)) := T.neZero_rank_last
  have : NeZero ((r ∘ Fin.rev) 0) := T.reverse.neZero_rank_zero
  have : NeZero ((r ∘ Fin.rev) (Fin.last d)) := T.reverse.neZero_rank_last
  simpa [eval_eq_toTT_eval] using T.toTT.eval_reverse i

/-- Reversing a `TensorTrainCore` preserves its total storage count. -/
theorem storageCount_reverse (T : TensorTrainCore d n r R) :
    T.reverse.storageCount = T.storageCount := by
  rw [storageCount_eq, storageCount_eq]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
  simp only [Fin.revPerm_apply, Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
  ring

/-- Rank-one bundled tensor-train representation of an outer product `Matrix.outerProd u`. -/
@[expose] def ofOuterProd (u : (k : Fin d) → Fin (n k) → R) :
    TensorTrainCore d n (fun _ ↦ 1) R where
  toTT := TensorTrain.TTDecomposition.ofOuterProd u
  rank_zero := rfl
  rank_last := rfl

/-- Evaluating `TensorTrainCore.ofOuterProd u` recovers `Matrix.outerProd u`. -/
theorem eval_ofOuterProd [CommSemiring R] (u : (k : Fin d) → Fin (n k) → R) :
    (ofOuterProd u).eval = Matrix.outerProd u := by
  simpa [eval_eq_toTT_eval, ofOuterProd] using TensorTrain.TTDecomposition.eval_ofOuterProd u

end Basic

end TensorTrainCore

/-- `TensorTrain.AdmitsTTWithRanks r X` is equivalent to the existence of a bundled
`TensorTrainCore d n r R` evaluating to `X`. -/
theorem admitsTTWithRanks_iff_exists_ttCore {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {R : Type*} [Semiring R] (X : ((k : Fin d) → Fin (n k)) → R) :
    TensorTrain.AdmitsTTWithRanks r X ↔ ∃ T : TensorTrainCore d n r R, T.eval = X := by
  rw [TensorTrain.admitsTTWithRanks_def]
  constructor
  · rintro ⟨hr0, hrd, T, hT⟩
    exact ⟨⟨T, hr0, hrd⟩, funext hT⟩
  · rintro ⟨T, rfl⟩
    exact ⟨T.rank_zero, T.rank_last, T.toTT, fun _ ↦ rfl⟩

/-! ### 2. Left- and right-orthogonality of tensor-train cores and orthogonalization sweeps -/

section Orthogonality

private lemma isOrthonormalCols_relabel {m₁ n₁ m₂ n₂ R : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq n₁] [DecidableEq n₂] [Semiring R]
    {Q₁ : Matrix m₁ n₁ R} {Q₂ : Matrix m₂ n₂ R} (em : m₁ ≃ m₂) (en : n₁ ≃ n₂)
    (h : ∀ i j, Q₂ (em i) (en j) = Q₁ i j) (hQ₁ : Q₁.IsOrthonormalCols) :
    Q₂.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hQ₁ ⊢
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      ∑ k : m₂, Q₂ᵀ a k * Q₂ k b =
        ∑ i : m₁, Q₁ᵀ (en.symm a) i * Q₁ i (en.symm b) := by
    refine (Fintype.sum_equiv em _ _ fun i ↦ ?_).symm
    simp only [Matrix.transpose_apply]
    have ha := h i (en.symm a)
    have hb := h i (en.symm b)
    rw [en.apply_symm_apply] at ha hb
    rw [ha, hb]
  rw [hsum, ← Matrix.mul_apply, hQ₁, Matrix.one_apply]
  exact if_congr (en.symm.injective.eq_iff) rfl rfl

namespace TensorTrainCore

variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}

/-- A tensor-train core representation is *left-orthogonal* if the left unfolding
`TensorTrain.coreLeftMat (T.cores k)` has orthonormal columns for every non-final mode
`k.1 + 1 < d`. -/
@[expose] def IsLeftOrthogonal [Semiring R] (T : TensorTrainCore d n r R) : Prop :=
  ∀ k : Fin d, k.1 + 1 < d → (TensorTrain.coreLeftMat (T.cores k)).IsOrthonormalCols

/-- Definitional expansion of `TensorTrainCore.IsLeftOrthogonal`. -/
theorem isLeftOrthogonal_def [Semiring R] (T : TensorTrainCore d n r R) :
    T.IsLeftOrthogonal ↔
      ∀ k : Fin d, k.1 + 1 < d → (TensorTrain.coreLeftMat (T.cores k)).IsOrthonormalCols :=
  Iff.rfl

/-- A tensor-train core representation is *right-orthogonal* if the transpose of the right unfolding
`(TensorTrain.coreRightMat (T.cores k))ᵀ` has orthonormal columns for every non-initial mode
`0 < k.1`. -/
@[expose] def IsRightOrthogonal [Semiring R] (T : TensorTrainCore d n r R) : Prop :=
  ∀ k : Fin d, 0 < k.1 → ((TensorTrain.coreRightMat (T.cores k))ᵀ).IsOrthonormalCols

/-- Definitional expansion of `TensorTrainCore.IsRightOrthogonal`. -/
theorem isRightOrthogonal_def [Semiring R] (T : TensorTrainCore d n r R) :
    T.IsRightOrthogonal ↔
      ∀ k : Fin d, 0 < k.1 → ((TensorTrain.coreRightMat (T.cores k))ᵀ).IsOrthonormalCols :=
  Iff.rfl

end TensorTrainCore

private lemma coreLeftMat_reverse_isOrthonormalCols_iff {d : ℕ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R] (T : TensorTrainCore d n r R) (k : Fin d) :
    (TensorTrain.coreLeftMat (T.reverse.cores k)).IsOrthonormalCols ↔
      ((TensorTrain.coreRightMat (T.cores k.rev))ᵀ).IsOrthonormalCols := by
  let em : (Fin ((r ∘ Fin.rev) k.castSucc) × Fin ((n ∘ Fin.rev) k)) ≃
      (Fin (n k.rev) × Fin (r k.rev.succ)) :=
    (Equiv.prodComm _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (finCongr (congr_arg r (Fin.rev_castSucc k))))
  let en : Fin ((r ∘ Fin.rev) k.succ) ≃ Fin (r k.rev.castSucc) :=
    finCongr (congr_arg r (Fin.rev_succ k))
  have hentry : ∀ (p : Fin ((r ∘ Fin.rev) k.castSucc) × Fin ((n ∘ Fin.rev) k))
      (β : Fin ((r ∘ Fin.rev) k.succ)),
      (TensorTrain.coreRightMat (T.cores k.rev))ᵀ (em p) (en β) =
        TensorTrain.coreLeftMat (T.reverse.cores k) p β := by
    rintro ⟨α, s⟩ β
    simp [em, en]
  refine ⟨fun h ↦ isOrthonormalCols_relabel em en hentry h, fun h ↦ ?_⟩
  refine isOrthonormalCols_relabel em.symm en.symm (fun q γ ↦ ?_) h
  have := hentry (em.symm q) (en.symm γ)
  simpa using this.symm

/-- Right-orthogonality of `T` is equivalent to left-orthogonality of `T.reverse`. -/
theorem isRightOrthogonal_iff_reverse_isLeftOrthogonal {d : ℕ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R] (T : TensorTrainCore d n r R) :
    T.IsRightOrthogonal ↔ T.reverse.IsLeftOrthogonal := by
  constructor
  · intro h k hk
    have hrev : 0 < k.rev.1 := by simp only [Fin.val_rev]; omega
    exact (coreLeftMat_reverse_isOrthonormalCols_iff T k).mpr (h k.rev hrev)
  · intro h k hk
    have hrev : k.rev.1 + 1 < d := by simp only [Fin.val_rev]; omega
    have h' := (coreLeftMat_reverse_isOrthonormalCols_iff T k.rev).mp (h k.rev hrev)
    have hcongr : ∀ {k₁ k₂ : Fin d}, k₁ = k₂ →
        ((TensorTrain.coreRightMat (T.cores k₁))ᵀ).IsOrthonormalCols →
        ((TensorTrain.coreRightMat (T.cores k₂))ᵀ).IsOrthonormalCols := by
      rintro k₁ _ rfl h₁; exact h₁
    exact hcongr (Fin.rev_rev k) h'

/-- Left-orthogonality of `T.reverse` is equivalent to right-orthogonality of `T`. -/
@[simp] theorem isLeftOrthogonal_reverse_iff {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {R : Type*} [Semiring R] (T : TensorTrainCore d n r R) :
    T.reverse.IsLeftOrthogonal ↔ T.IsRightOrthogonal :=
  (isRightOrthogonal_iff_reverse_isLeftOrthogonal T).symm

/-- Right-orthogonality of `T.reverse` is equivalent to left-orthogonality of `T`. -/
@[simp] theorem isRightOrthogonal_reverse_iff {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {R : Type*} [Semiring R] (T : TensorTrainCore d n r R) :
    T.reverse.IsRightOrthogonal ↔ T.IsLeftOrthogonal := by
  rw [isRightOrthogonal_iff_reverse_isLeftOrthogonal]
  constructor
  · intro h k hk
    have hk' : (TensorTrain.coreLeftMat (T.reverse.reverse.cores k)).IsOrthonormalCols := h k hk
    let em : (Fin ((r ∘ Fin.rev ∘ Fin.rev) k.castSucc) × Fin ((n ∘ Fin.rev ∘ Fin.rev) k)) ≃
        (Fin (r k.castSucc) × Fin (n k)) :=
      Equiv.prodCongr (finCongr (congr_arg r (Fin.rev_rev k.castSucc)))
        (finCongr (congr_arg n (Fin.rev_rev k)))
    let en : Fin ((r ∘ Fin.rev ∘ Fin.rev) k.succ) ≃ Fin (r k.succ) :=
      finCongr (congr_arg r (Fin.rev_rev k.succ))
    refine isOrthonormalCols_relabel em en (fun ⟨α, s⟩ β ↦ ?_) hk'
    simpa [em, en, TensorTrainCore.cores] using (T.toTT.reverse_reverse k α s β).symm
  · intro h k hk
    have hk' := h k hk
    let em : (Fin (r k.castSucc) × Fin (n k)) ≃
        (Fin ((r ∘ Fin.rev ∘ Fin.rev) k.castSucc) × Fin ((n ∘ Fin.rev ∘ Fin.rev) k)) :=
      Equiv.prodCongr (finCongr (congr_arg r (Fin.rev_rev k.castSucc).symm))
        (finCongr (congr_arg n (Fin.rev_rev k).symm))
    let en : Fin (r k.succ) ≃ Fin ((r ∘ Fin.rev ∘ Fin.rev) k.succ) :=
      finCongr (congr_arg r (Fin.rev_rev k.succ).symm)
    refine isOrthonormalCols_relabel em en (fun ⟨α, s⟩ β ↦ ?_) hk'
    have hrr := T.toTT.reverse_reverse k (finCongr (congr_arg r (Fin.rev_rev k.castSucc).symm) α)
      (finCongr (congr_arg n (Fin.rev_rev k).symm) s)
      (finCongr (congr_arg r (Fin.rev_rev k.succ).symm) β)
    simpa [em, en, TensorTrainCore.cores] using hrr

private lemma tt_prefixMat_congr {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ}
    (T₁ : TensorTrain.TTDecomposition d n r₁ ℝ) (T₂ : TensorTrain.TTDecomposition d n r₂ ℝ)
    (k : ℕ) (hk : k ≤ d)
    (hr : ∀ j : Fin (d + 1), j.1 ≤ k → r₁ j = r₂ j)
    (hcore : ∀ p : Fin d, (hp : p.1 < k) → ∀ (α : Fin (r₁ p.castSucc)) (s : Fin (n p))
      (β : Fin (r₁ p.succ)),
      T₂.cores p (Fin.cast (hr p.castSucc (by simp; omega)) α) s
        (Fin.cast (hr p.succ (by simp; omega)) β) = T₁.cores p α s β)
    (i : (p : Fin d) → Fin (n p))
    (α : Fin (r₁ ⟨0, Nat.zero_lt_succ d⟩)) (β : Fin (r₁ ⟨k, Nat.lt_succ_of_le hk⟩)) :
    T₂.prefixMat k hk i
      (Fin.cast (hr ⟨0, Nat.zero_lt_succ d⟩ (Nat.zero_le k)) α)
      (Fin.cast (hr ⟨k, Nat.lt_succ_of_le hk⟩ le_rfl) β) =
      T₁.prefixMat k hk i α β := by
  induction k with
  | zero =>
    simp only [TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_apply, Fin.ext_iff,
      Fin.val_cast]
  | succ k ih =>
    rw [TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_succ,
      Matrix.mul_apply, Matrix.mul_apply]
    refine (Fintype.sum_equiv (finCongr (hr ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩
      (Nat.le_succ k))) _ _ fun γ ↦ ?_).symm
    have h1 := ih (Nat.le_of_succ_le hk)
      (fun j hj ↦ hr j (hj.trans (Nat.le_succ k)))
      (fun p hp ↦ hcore p (Nat.lt_succ_of_lt hp)) γ
    have h2 := hcore ⟨k, hk⟩ (Nat.lt_succ_self k) γ (i ⟨k, hk⟩) β
    rw [TensorTrain.TTDecomposition.slice_apply, TensorTrain.TTDecomposition.slice_apply]
    exact congr_arg₂ (· * ·) h1.symm h2.symm

private lemma tt_suffixMat_congr {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ}
    (T₁ : TensorTrain.TTDecomposition d n r₁ ℝ) (T₂ : TensorTrain.TTDecomposition d n r₂ ℝ)
    (k : ℕ) (hk : k ≤ d)
    (hr : ∀ j : Fin (d + 1), k ≤ j.1 → r₁ j = r₂ j)
    (hcore : ∀ p : Fin d, (hp : k ≤ p.1) → ∀ (α : Fin (r₁ p.castSucc)) (s : Fin (n p))
      (β : Fin (r₁ p.succ)),
      T₂.cores p (Fin.cast (hr p.castSucc (by simp; omega)) α) s
        (Fin.cast (hr p.succ (by simp; omega)) β) = T₁.cores p α s β)
    (i : (p : Fin d) → Fin (n p))
    (α : Fin (r₁ ⟨k, Nat.lt_succ_of_le hk⟩)) (β : Fin (r₁ ⟨d, Nat.lt_succ_self d⟩)) :
    T₂.suffixMat k hk i
      (Fin.cast (hr ⟨k, Nat.lt_succ_of_le hk⟩ le_rfl) α)
      (Fin.cast (hr ⟨d, Nat.lt_succ_self d⟩ hk) β) =
      T₁.suffixMat k hk i α β := by
  generalize hm : d - k = m
  induction m generalizing k α with
  | zero =>
    have hkd : k = d := by omega
    subst hkd
    simp only [TensorTrain.TTDecomposition.suffixMat_last, Matrix.one_apply, Fin.ext_iff,
      Fin.val_cast]
  | succ m ih =>
    have hlt : k < d := by omega
    rw [T₂.suffixMat_eq_slice_mul k hlt i, T₁.suffixMat_eq_slice_mul k hlt i,
      Matrix.mul_apply, Matrix.mul_apply]
    refine (Fintype.sum_equiv (finCongr (hr ⟨k + 1, Nat.succ_lt_succ hlt⟩
      (Nat.le_succ k))) _ _ fun γ ↦ ?_).symm
    have h1 := hcore ⟨k, hlt⟩ le_rfl α (i ⟨k, hlt⟩) γ
    have h2 := ih (k + 1) hlt (fun j hj ↦ hr j ((Nat.le_succ k).trans hj))
      (fun p hp ↦ hcore p ((Nat.le_succ k).trans hp)) γ (by omega)
    rw [TensorTrain.TTDecomposition.slice_apply, TensorTrain.TTDecomposition.slice_apply]
    exact congr_arg₂ (· * ·) h1.symm h2.symm

private lemma exists_leftOrthogonal_step {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrainCore d n r ℝ) (m : ℕ) (hm : m + 1 < d) :
    ∃ (r' : Fin (d + 1) → ℕ) (T' : TensorTrainCore d n r' ℝ),
      T'.eval = T.eval ∧
      (∀ k : Fin (d + 1), r' k ≤ r k) ∧
      (∀ k : Fin d, k.1 < m → (TensorTrain.coreLeftMat (T.cores k)).IsOrthonormalCols →
        (TensorTrain.coreLeftMat (T'.cores k)).IsOrthonormalCols) ∧
      (TensorTrain.coreLeftMat (T'.cores ⟨m, by omega⟩)).IsOrthonormalCols := by
  let k₀ : Fin d := ⟨m, by omega⟩
  let k₁ : Fin d := ⟨m + 1, hm⟩
  let bnd : Fin (d + 1) := ⟨m + 1, by omega⟩
  have hk₀_succ : k₀.succ = bnd := Fin.ext rfl
  have hk₁_cast : k₁.castSucc = bnd := Fin.ext rfl
  let M : Matrix (Fin (r k₀.castSucc) × Fin (n k₀)) (Fin (r k₀.succ)) ℝ :=
    TensorTrain.coreLeftMat (T.cores k₀)
  let e : Fin (r k₀.castSucc) × Fin (n k₀) ≃ Fin (r k₀.castSucc * n k₀) := finProdFinEquiv
  let A : Matrix (Fin (r k₀.castSucc * n k₀)) (Fin (r k₀.succ)) ℝ := M.submatrix e.symm id
  obtain ⟨Q, Rmat, hQ, hAQR⟩ := Matrix.exists_real_colSpace_factor A
  have hArank_le : A.rank ≤ r bnd := by
    have hle : A.rank ≤ Fintype.card (Fin (r k₀.succ)) := Matrix.rank_le_card_width A
    simpa [hk₀_succ] using hle
  let Q' : Matrix (Fin (r k₀.castSucc) × Fin (n k₀)) (Fin A.rank) ℝ := Q.submatrix e id
  have hQ'_orth : Q'.IsOrthonormalCols :=
    isOrthonormalCols_relabel e.symm (Equiv.refl _) (fun i j ↦ by simp [Q']) hQ
  have hMQR : M = Q' * Rmat := by
    ext p β
    rw [Matrix.mul_apply]
    have hentry := congr_fun (congr_fun hAQR (e p)) β
    simpa [A, Q', Matrix.mul_apply] using hentry
  let r' : Fin (d + 1) → ℕ := Function.update r bnd A.rank
  have hr'_ne : ∀ j : Fin (d + 1), j ≠ bnd → r' j = r j :=
    fun j hj ↦ Function.update_of_ne hj A.rank r
  have hr'_eq : r' bnd = A.rank := Function.update_self bnd A.rank r
  have hr'_zero : r' 0 = 1 := by
    rw [hr'_ne 0 (by intro h; have := congr_arg Fin.val h; simp [bnd] at this), T.rank_zero]
  have hr'_last : r' (Fin.last d) = 1 := by
    rw [hr'_ne (Fin.last d) (by intro h; have := congr_arg Fin.val h; simp [bnd] at this; omega),
      T.rank_last]
  have hr'_le : ∀ j : Fin (d + 1), r' j ≤ r j := fun j ↦ by
    by_cases hj : j = bnd
    · subst hj; simpa [hr'_eq] using hArank_le
    · rw [hr'_ne j hj]
  have hk₀_cast_ne : k₀.castSucc ≠ bnd := by
    intro h; have := congr_arg Fin.val h; simp [k₀, bnd] at this
  have hk₁_succ_ne : k₁.succ ≠ bnd := by
    intro h; have := congr_arg Fin.val h; simp [k₁, bnd] at this
  have hr_k₀c : r' k₀.castSucc = r k₀.castSucc := hr'_ne k₀.castSucc hk₀_cast_ne
  have hr_k₁s : r' k₁.succ = r k₁.succ := hr'_ne k₁.succ hk₁_succ_ne
  have hr_k₀s : r' k₀.succ = A.rank := (congr_arg r' hk₀_succ).trans hr'_eq
  have hr_k₁c : r' k₁.castSucc = A.rank := (congr_arg r' hk₁_cast).trans hr'_eq
  let cores' : (p : Fin d) → Fin (r' p.castSucc) → Fin (n p) → Fin (r' p.succ) → ℝ :=
    fun p α s β ↦
    if hp0 : p = k₀ then
      let α₀ : Fin (r k₀.castSucc) := Fin.cast (by rw [hp0, hr_k₀c]) α
      let β₀ : Fin A.rank := Fin.cast (by rw [hp0]; exact hr_k₀s) β
      Q' (α₀, Fin.cast (congr_arg n hp0) s) β₀
    else if hp1 : p = k₁ then
      let α₁ : Fin A.rank := Fin.cast (by rw [hp1]; exact hr_k₁c) α
      let β₁ : Fin (r k₁.succ) := Fin.cast (by rw [hp1, hr_k₁s]) β
      ∑ γ : Fin (r k₀.succ), Rmat α₁ γ *
        T.cores k₁ (Fin.cast (congr_arg r (hk₀_succ.trans hk₁_cast.symm)) γ)
          (Fin.cast (congr_arg n hp1) s) β₁
    else
      let hpc : p.castSucc ≠ bnd := by
        intro h; apply hp1; ext
        have hv := congr_arg Fin.val h; simp only [Fin.val_castSucc, k₁, bnd] at hv ⊢; exact hv
      let hps : p.succ ≠ bnd := by
        intro h; apply hp0; ext
        have hv := congr_arg Fin.val h; simp [k₀, bnd] at hv ⊢; omega
      T.cores p (Fin.cast (hr'_ne p.castSucc hpc) α) s (Fin.cast (hr'_ne p.succ hps) β)
  let T' : TensorTrainCore d n r' ℝ := ⟨⟨cores'⟩, hr'_zero, hr'_last⟩
  have hlt_c : ∀ p : Fin d, p.1 < m → p.castSucc ≠ bnd := fun p hp h ↦ by
    have hv := congr_arg Fin.val h; simp [bnd] at hv; omega
  have hlt_s : ∀ p : Fin d, p.1 < m → p.succ ≠ bnd := fun p hp h ↦ by
    have hv := congr_arg Fin.val h; simp [bnd] at hv; omega
  have hgt_c : ∀ p : Fin d, m + 2 ≤ p.1 → p.castSucc ≠ bnd := fun p hp h ↦ by
    have hv := congr_arg Fin.val h; simp [bnd] at hv; omega
  have hgt_s : ∀ p : Fin d, m + 2 ≤ p.1 → p.succ ≠ bnd := fun p hp h ↦ by
    have hv := congr_arg Fin.val h; simp [bnd] at hv; omega
  have hcore_eq_lt : ∀ p : Fin d, (hp : p.1 < m) → ∀ (α : Fin (r p.castSucc)) (s : Fin (n p))
      (β : Fin (r p.succ)),
      T'.toTT.cores p (Fin.cast (hr'_ne p.castSucc (hlt_c p hp)).symm α) s
        (Fin.cast (hr'_ne p.succ (hlt_s p hp)).symm β) = T.toTT.cores p α s β := by
    intro p hp α s β
    have hp0 : p ≠ k₀ := by intro h; subst h; simp [k₀] at hp
    have hp1 : p ≠ k₁ := by intro h; subst h; simp [k₁] at hp
    simp [T', cores', hp0, hp1, TensorTrainCore.cores]
  have hcore_eq_gt : ∀ p : Fin d, (hp : m + 2 ≤ p.1) → ∀ (α : Fin (r p.castSucc)) (s : Fin (n p))
      (β : Fin (r p.succ)),
      T'.toTT.cores p (Fin.cast (hr'_ne p.castSucc (hgt_c p hp)).symm α) s
        (Fin.cast (hr'_ne p.succ (hgt_s p hp)).symm β) = T.toTT.cores p α s β := by
    intro p hp α s β
    have hp0 : p ≠ k₀ := by intro h; subst h; simp [k₀] at hp
    have hp1 : p ≠ k₁ := by intro h; subst h; simp [k₁] at hp
    simp [T', cores', hp0, hp1, TensorTrainCore.cores]
  have hslice_prod : ∀ (i : (p : Fin d) → Fin (n p))
      (α : Fin (r k₀.castSucc)) (β : Fin (r k₁.succ)),
      (T'.toTT.slice k₀ (i k₀) * T'.toTT.slice k₁ (i k₁))
        (Fin.cast hr_k₀c.symm α) (Fin.cast hr_k₁s.symm β) =
      (T.toTT.slice k₀ (i k₀) * T.toTT.slice k₁ (i k₁)) α β := by
    intro i α β
    have hk10 : k₁ ≠ k₀ := by intro h; have := congr_arg Fin.val h; simp [k₀, k₁] at this
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [TensorTrain.TTDecomposition.slice_apply]
    trans (∑ δ : Fin A.rank, Q' (α, i k₀) δ *
        ∑ γ : Fin (r k₀.succ), Rmat δ γ *
          T.cores k₁ (Fin.cast (congr_arg r (hk₀_succ.trans hk₁_cast.symm)) γ) (i k₁) β)
    · exact Fintype.sum_equiv (finCongr hr_k₀s) _ _ fun δ ↦ by
        change cores' k₀ _ (i k₀) δ * cores' k₁ _ (i k₁) _ = _
        simp [cores', hk10]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    have hMQ := congr_fun (congr_fun hMQR (α, i k₀)) γ
    rw [Matrix.mul_apply] at hMQ
    simp only [M, TensorTrain.coreLeftMat_apply, TensorTrainCore.cores_apply] at hMQ
    rw [← hMQ]
    rfl
  have heval : T'.eval = T.eval := by
    funext i
    rw [TensorTrainCore.eval_def, TensorTrainCore.eval_def]
    rw [← T'.toTT.prefixMat_mul_suffixMat (m + 2) hm i,
      ← T.toTT.prefixMat_mul_suffixMat (m + 2) hm i]
    have hr_le_m : ∀ j : Fin (d + 1), j.1 ≤ m → r j = r' j := fun j hj ↦
      (hr'_ne j (by intro h; subst h; simp [bnd] at hj)).symm
    have hr_ge_m2 : ∀ j : Fin (d + 1), m + 2 ≤ j.1 → r j = r' j := fun j hj ↦
      (hr'_ne j (by intro h; subst h; simp [bnd] at hj)).symm
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine (Fintype.sum_equiv (finCongr (hr_ge_m2 ⟨m + 2, Nat.lt_succ_of_le hm⟩ le_rfl)) _ _
      fun γ ↦ ?_).symm
    have hsuf := tt_suffixMat_congr T.toTT T'.toTT (m + 2) hm hr_ge_m2
      (fun p hp α s β ↦ hcore_eq_gt p hp α s β) i γ ⟨0, T.rank_last.symm ▸ Nat.zero_lt_one⟩
    have hpref2 :
        T'.toTT.prefixMat (m + 2) hm i
          ⟨0, T'.rank_zero.symm ▸ Nat.zero_lt_one⟩
          (Fin.cast (hr_ge_m2 ⟨m + 2, Nat.lt_succ_of_le hm⟩ le_rfl) γ) =
        T.toTT.prefixMat (m + 2) hm i
          ⟨0, T.rank_zero.symm ▸ Nat.zero_lt_one⟩ γ := by
      rw [TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_succ,
        TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_succ,
        Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
      refine (Fintype.sum_equiv (finCongr (hr_le_m ⟨m, by omega⟩ le_rfl)) _ _ fun α ↦ ?_).symm
      have hp_m := tt_prefixMat_congr T.toTT T'.toTT m (by omega) hr_le_m
        (fun p hp a s b ↦ hcore_eq_lt p hp a s b) i ⟨0, T.rank_zero.symm ▸ Nat.zero_lt_one⟩ α
      have hsp := hslice_prod i α γ
      exact congr_arg₂ (· * ·) hp_m.symm hsp.symm
    exact congr_arg₂ (· * ·) hpref2.symm hsuf.symm
  refine ⟨r', T', heval, hr'_le, ?_, ?_⟩
  · intro k hk hkort
    have hkc : k.castSucc ≠ bnd := by
      intro h; have := congr_arg Fin.val h; simp [bnd] at this; omega
    have hks : k.succ ≠ bnd := by
      intro h; have := congr_arg Fin.val h; simp [bnd] at this; omega
    let em : (Fin (r k.castSucc) × Fin (n k)) ≃ (Fin (r' k.castSucc) × Fin (n k)) :=
      Equiv.prodCongr (finCongr (hr'_ne k.castSucc hkc).symm) (Equiv.refl _)
    let en : Fin (r k.succ) ≃ Fin (r' k.succ) := finCongr (hr'_ne k.succ hks).symm
    refine isOrthonormalCols_relabel em en (fun ⟨α, s⟩ β ↦ ?_) hkort
    simpa [em, en, TensorTrainCore.cores] using hcore_eq_lt k hk α s β
  · let em : (Fin (r k₀.castSucc) × Fin (n k₀)) ≃ (Fin (r' k₀.castSucc) × Fin (n k₀)) :=
      Equiv.prodCongr (finCongr hr_k₀c.symm) (Equiv.refl _)
    let en : Fin A.rank ≃ Fin (r' k₀.succ) := finCongr hr_k₀s.symm
    refine isOrthonormalCols_relabel em en (fun ⟨α, s⟩ β ↦ ?_) hQ'_orth
    simp [em, en, T', cores', TensorTrainCore.cores, k₀]

/-- **Left-orthogonalization sweep**: every real tensor-train representation `T` admits a
left-orthogonal representation `T_L` evaluating to the same tensor with bond ranks `r' k ≤ r k`. -/
theorem exists_leftOrthogonal_ttCore {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrainCore d n r ℝ) :
    ∃ (r' : Fin (d + 1) → ℕ) (T_L : TensorTrainCore d n r' ℝ),
      T_L.IsLeftOrthogonal ∧ T_L.eval = T.eval ∧ ∀ k : Fin (d + 1), r' k ≤ r k := by
  have hprefix : ∀ (m : ℕ), m ≤ d →
      ∃ (r' : Fin (d + 1) → ℕ) (T' : TensorTrainCore d n r' ℝ),
        T'.eval = T.eval ∧ (∀ k : Fin (d + 1), r' k ≤ r k) ∧
        ∀ k : Fin d, k.1 < m → k.1 + 1 < d →
          (TensorTrain.coreLeftMat (T'.cores k)).IsOrthonormalCols := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨r, T, rfl, fun _ ↦ le_rfl, fun k hk ↦ (Nat.not_lt_zero _ hk).elim⟩
    | succ m ih =>
      obtain ⟨r₀, T₀, hev₀, hle₀, horth₀⟩ := ih (Nat.le_of_succ_le hm)
      by_cases hlt : m + 1 < d
      · obtain ⟨r₁, T₁, hev₁, hle₁, hpres, hnew⟩ := exists_leftOrthogonal_step T₀ m hlt
        refine ⟨r₁, T₁, hev₁.trans hev₀, fun k ↦ (hle₁ k).trans (hle₀ k), fun k hk hkd ↦ ?_⟩
        by_cases hkm : k.1 < m
        · exact hpres k hkm (horth₀ k hkm hkd)
        · have hkeq : k = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hkeq]; exact hnew
      · refine ⟨r₀, T₀, hev₀, hle₀, fun k _ hkd ↦ horth₀ k (by omega) hkd⟩
  obtain ⟨r', T_L, hev, hle, horth⟩ := hprefix d le_rfl
  exact ⟨r', T_L, fun k hkd ↦ horth k k.2 hkd, hev, hle⟩

/-- **Right-orthogonalization sweep**: every real tensor-train representation `T` admits a
right-orthogonal representation `T_R` evaluating to the same tensor with bond ranks `r' k ≤ r k`. -/
theorem exists_rightOrthogonal_ttCore {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrainCore d n r ℝ) :
    ∃ (r' : Fin (d + 1) → ℕ) (T_R : TensorTrainCore d n r' ℝ),
      T_R.IsRightOrthogonal ∧ T_R.eval = T.eval ∧ ∀ k : Fin (d + 1), r' k ≤ r k := by
  obtain ⟨r₁, T₁, hL₁, hev₁, hle₁⟩ := exists_leftOrthogonal_ttCore T.reverse
  let r' : Fin (d + 1) → ℕ := r₁ ∘ Fin.rev
  let T_R : TensorTrainCore d n r' ℝ :=
    { toTT :=
        { cores := fun k α s β ↦
            T₁.reverse.cores k α (Fin.cast (congr_arg n (Fin.rev_rev k).symm) s) β }
      rank_zero := T₁.reverse.rank_zero
      rank_last := T₁.reverse.rank_last }
  have heval_rev : ∀ i : (k : Fin d) → Fin (n k),
      T_R.eval i = T₁.reverse.eval (fun k ↦ Fin.cast (congr_arg n (Fin.rev_rev k).symm) (i k)) := by
    intro i
    rw [TensorTrainCore.eval_def, TensorTrainCore.eval_def]
    have hpref : ∀ (m : ℕ) (hm : m ≤ d),
        T_R.toTT.prefixMat m hm i =
          T₁.reverse.toTT.prefixMat m hm
            (fun k ↦ Fin.cast (congr_arg n (Fin.rev_rev k).symm) (i k)) := by
      intro m hm
      induction m with
      | zero =>
        rw [TensorTrain.TTDecomposition.prefixMat_zero, TensorTrain.TTDecomposition.prefixMat_zero]
      | succ m ih =>
        rw [TensorTrain.TTDecomposition.prefixMat_succ,
          TensorTrain.TTDecomposition.prefixMat_succ, ih (Nat.le_of_succ_le hm)]
        congr 1; ext a b
        rw [TensorTrain.TTDecomposition.slice_apply, TensorTrain.TTDecomposition.slice_apply]
        rfl
    rw [hpref d le_rfl]
  have heval : T_R.eval = T.eval := by
    funext i
    rw [heval_rev i]
    let j : (k : Fin d) → Fin ((n ∘ Fin.rev) k) := fun k ↦ i k.rev
    have hcast : ∀ {a b : Fin d} (h : a = b), Fin.cast (congr_arg n h) (i a) = i b := by
      rintro a _ rfl; rfl
    have hidx : (fun k : Fin d ↦ Fin.cast (congr_arg n (Fin.rev_rev k).symm) (i k)) =
        (fun k : Fin d ↦ j k.rev) := funext fun k ↦ hcast (Fin.rev_rev k).symm
    rw [hidx, T₁.eval_reverse, hev₁, T.eval_reverse]
  have hR : T_R.IsRightOrthogonal := by
    have hR₁ : T₁.reverse.IsRightOrthogonal := (isRightOrthogonal_reverse_iff T₁).mpr hL₁
    intro k hk
    let em : (Fin ((n ∘ Fin.rev ∘ Fin.rev) k) × Fin (r' k.succ)) ≃ (Fin (n k) × Fin (r' k.succ)) :=
      Equiv.prodCongr (finCongr (congr_arg n (Fin.rev_rev k))) (Equiv.refl _)
    refine isOrthonormalCols_relabel em (Equiv.refl _) (fun ⟨s, β⟩ α ↦ ?_) (hR₁ k hk)
    rw [Matrix.transpose_apply, Matrix.transpose_apply,
      TensorTrain.coreRightMat_apply, TensorTrain.coreRightMat_apply]
    change T₁.reverse.cores k α (Fin.cast (congr_arg n (Fin.rev_rev k).symm)
        (Fin.cast (congr_arg n (Fin.rev_rev k)) s)) β = T₁.reverse.cores k α s β
    rw [Fin.cast_cast, Fin.cast_refl]; rfl
  refine ⟨r', T_R, hR, heval, fun k ↦ ?_⟩
  simpa [r', Function.comp_apply, Fin.rev_rev] using hle₁ k.rev

end Orthogonality

/-! ### 3. Exact unfolding-rank characterization of minimal TT ranks -/

section MinimalRank

private lemma exists_factor_with_left_proj {m n K : Type*} [Fintype m] [Fintype n]
    [Field K] (M : Matrix m n K) {r : ℕ} (hr : M.rank ≤ r) :
    ∃ (L : Matrix m (Fin r) K) (P : Matrix (Fin r) m K), L * (P * M) = M := by
  classical
  let s : ℕ := M.rank
  let S : Submodule K (m → K) := LinearMap.range M.mulVecLin
  have hfin : Module.finrank K S = s := rfl
  let b : Module.Basis (Fin s) K S := Module.finBasisOfFinrankEq K S hfin
  let f : (Fin s → K) →ₗ[K] (m → K) := S.subtype.comp b.equivFun.symm.toLinearMap
  have hf_inj : Function.Injective f :=
    S.injective_subtype.comp b.equivFun.symm.injective
  obtain ⟨g, hgf⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf_inj)
  let L₀ : Matrix m (Fin s) K := LinearMap.toMatrix' f
  let P₀ : Matrix (Fin s) m K := LinearMap.toMatrix' g
  have hL₀P₀M : L₀ * (P₀ * M) = M := by
    ext i j
    have hcol : M.mulVecLin (Pi.single j 1) ∈ S := ⟨Pi.single j 1, rfl⟩
    let y : Fin s → K := b.equivFun ⟨M.mulVecLin (Pi.single j 1), hcol⟩
    have hfy : f y = M.mulVecLin (Pi.single j 1) := by simp [f, y]
    have hmul : (L₀ * (P₀ * M)).mulVecLin (Pi.single j 1) = M.mulVecLin (Pi.single j 1) := by
      rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply, LinearMap.comp_apply]
      change Matrix.toLin' L₀ (Matrix.toLin' P₀ (M.mulVecLin (Pi.single j 1))) = _
      rw [Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', ← hfy]
      have hgf_y := LinearMap.congr_fun hgf y
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hgf_y
      rw [hgf_y]
    have h1 : ((L₀ * (P₀ * M)).mulVecLin (Pi.single j 1)) i = (L₀ * (P₀ * M)) i j := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, mul_one,
        Matrix.col_apply]
    have h2 : (M.mulVecLin (Pi.single j 1)) i = M i j := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, mul_one,
        Matrix.col_apply]
    rw [← h1, ← h2, hmul]
  let L : Matrix m (Fin r) K := Matrix.of fun i γ ↦ if h : γ.1 < s then L₀ i ⟨γ.1, h⟩ else 0
  let P : Matrix (Fin r) m K := Matrix.of fun γ i ↦ if h : γ.1 < s then P₀ ⟨γ.1, h⟩ i else 0
  refine ⟨L, P, ?_⟩
  ext i j
  conv_rhs => rw [← hL₀P₀M]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun γ : Fin r ↦ γ.1 < s)]
  have hzero :
      ∑ γ ∈ Finset.univ.filter (fun γ : Fin r ↦ ¬ γ.1 < s), L i γ * (P * M) γ j = 0 := by
    refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    have hnot : ¬ γ.1 < s := (Finset.mem_filter.mp hγ).2
    simp [L, hnot]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_nbij (fun γ : Fin s ↦ (⟨γ.1, lt_of_lt_of_le γ.2 hr⟩ : Fin r)) ?_ ?_ ?_ ?_
  · intro γ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, γ.2⟩
  · intro a _ b _ hab; dsimp only at hab; exact Fin.ext (Fin.mk.inj hab)
  · intro γ hγ
    have hlt : γ.1 < s := (Finset.mem_filter.mp hγ).2
    exact ⟨⟨γ.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro γ _
    simp only [L, P, Matrix.of_apply, γ.2, dite_true, Matrix.mul_apply]

private def unfoldWithBonds {d : ℕ} {n : Fin d → ℕ} {K : Type*} {r₀ rLast : ℕ}
    (Y : Fin r₀ → ((q : Fin d) → Fin (n q)) → Fin rLast → K) (k : ℕ) :
    Matrix (Fin r₀ × ((q : {q : Fin d // q.1 < k}) → Fin (n q.1)))
      (((q : {q : Fin d // k ≤ q.1}) → Fin (n q.1)) × Fin rLast) K :=
  Matrix.of fun ⟨α, u⟩ ⟨v, β⟩ ↦ Y α (TensorTrain.spliceIdx k u v) β

private lemma rank_submatrix_equiv {m₁ n₁ m₂ n₂ K : Type*} [Fintype n₁]
    [Fintype n₂] [CommRing K] [StrongRankCondition K]
    (A : Matrix m₁ n₁ K) (em : m₂ ≃ m₁) (en : n₂ ≃ n₁) :
    (A.submatrix em en).rank = A.rank := by
  refine le_antisymm (Matrix.rank_submatrix_le A em en) ?_
  have hback : A = (A.submatrix em en).submatrix em.symm en.symm := by
    ext i j; simp
  conv_lhs => rw [hback]
  exact Matrix.rank_submatrix_le _ em.symm en.symm

private lemma exists_ttDecomp_of_unfoldWithBonds_rank_le {K : Type*} [Field K] :
    ∀ (m : ℕ) {n : Fin (m + 1) → ℕ} {r : Fin (m + 2) → ℕ}
      (Y : Fin (r 0) → ((q : Fin (m + 1)) → Fin (n q)) → Fin (r (Fin.last (m + 1))) → K),
      (∀ k : Fin (m + 2), 0 < k.1 → k.1 < m + 1 → (unfoldWithBonds Y k.1).rank ≤ r k) →
      ∃ T : TensorTrain.TTDecomposition (m + 1) n r K,
        ∀ (i : (q : Fin (m + 1)) → Fin (n q)) (α : Fin (r 0)) (β : Fin (r (Fin.last (m + 1)))),
          T.prefixMat (m + 1) le_rfl i α β = Y α i β
  | 0, n, r, Y, _ => by
    let T : TensorTrain.TTDecomposition 1 n r K :=
      ⟨fun p α s β ↦
        Y (Fin.cast (congr_arg r (by rw [Fin.eq_zero p]; rfl)) α)
          (fun q ↦ Fin.cast (congr_arg n (Fin.eq_zero q).symm)
            (Fin.cast (congr_arg n (Fin.eq_zero p)) s))
          (Fin.cast (congr_arg r (by rw [Fin.eq_zero p]; rfl)) β)⟩
    refine ⟨T, fun i α β ↦ ?_⟩
    rw [TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_zero,
      Matrix.one_mul, TensorTrain.TTDecomposition.slice_apply]
    change Y _ _ _ = Y α i β
    congr 1
    funext q; have hq : q = 0 := Fin.eq_zero q; subst hq; rfl
  | m + 1, n, r, Y, hrank => by
    let eHead : (Fin (r 0) × Fin (n 0)) ≃
        (Fin (r 0) × ((q : {q : Fin (m + 2) // q.1 < 1}) → Fin (n q.1))) :=
      Equiv.prodCongr (Equiv.refl _)
        { toFun := fun s q ↦
            Fin.cast (congr_arg n (Fin.ext (Nat.lt_one_iff.mp q.2)).symm) s
          invFun := fun u ↦ u ⟨0, Nat.zero_lt_one⟩
          left_inv := fun s ↦ rfl
          right_inv := fun u ↦ funext fun ⟨q, hq⟩ ↦ by
            have hq0 : q = 0 := Fin.ext (Nat.lt_one_iff.mp hq)
            subst hq0; rfl }
    let eTail : (((q : Fin (m + 1)) → Fin (n q.succ)) × Fin (r (Fin.last (m + 2)))) ≃
        (((q : {q : Fin (m + 2) // 1 ≤ q.1}) → Fin (n q.1)) × Fin (r (Fin.last (m + 2)))) :=
      Equiv.prodCongr
        { toFun := fun t ⟨q, hq⟩ ↦
            Fin.cases (motive := fun x ↦ 1 ≤ x.1 → Fin (n x))
              (fun h ↦ (Nat.not_succ_le_zero 0 h).elim) (fun j _ ↦ t j) q hq
          invFun := fun v q ↦ v ⟨q.succ, Nat.succ_le_succ (Nat.zero_le _)⟩
          left_inv := fun _ ↦ funext fun _ ↦ rfl
          right_inv := fun _ ↦ funext fun ⟨q, hq⟩ ↦ by
            cases q using Fin.cases with
            | zero => exact (Nat.not_succ_le_zero 0 hq).elim
            | succ _ => rfl }
        (Equiv.refl _)
    let M : Matrix (Fin (r 0) × Fin (n 0))
        (((q : Fin (m + 1)) → Fin (n q.succ)) × Fin (r (Fin.last (m + 2)))) K :=
      (unfoldWithBonds Y 1).submatrix eHead eTail
    have hM_apply : ∀ (α : Fin (r 0)) (s : Fin (n 0))
        (t : (q : Fin (m + 1)) → Fin (n q.succ)) (β : Fin (r (Fin.last (m + 2)))),
        M (α, s) (t, β) = Y α (Fin.cons s t) β := by
      intro α s t β
      simp only [M, Matrix.submatrix_apply, unfoldWithBonds, Matrix.of_apply]
      congr 1; funext q
      cases q using Fin.cases with
      | zero =>
        rw [TensorTrain.spliceIdx_of_lt _ _ Nat.zero_lt_one]
        rfl
      | succ q' =>
        rw [TensorTrain.spliceIdx_of_ge _ _ (Nat.succ_le_succ (Nat.zero_le _))]
        rfl
    have hMrank : M.rank ≤ r 1 := by
      rw [rank_submatrix_equiv]
      exact hrank ⟨1, by omega⟩ Nat.zero_lt_one (by simp)
    obtain ⟨L, P, hLPM⟩ := exists_factor_with_left_proj M hMrank
    let Rmat := P * M
    let Ytail : Fin ((r ∘ Fin.succ) 0) →
        ((q : Fin (m + 1)) → Fin ((n ∘ Fin.succ) q)) →
        Fin ((r ∘ Fin.succ) (Fin.last (m + 1))) → K :=
      fun γ t β ↦ Rmat γ (t, β)
    have hYtail_rank : ∀ k : Fin (m + 2), 0 < k.1 → k.1 < m + 1 →
        (unfoldWithBonds Ytail k.1).rank ≤ (r ∘ Fin.succ) k := by
      intro k _ hkm
      let splitPref : (Fin (n 0) × ((q : {q : Fin (m + 1) // q.1 < k.1}) →
            Fin ((n ∘ Fin.succ) q.1))) ≃
          ((q : {q : Fin (m + 2) // q.1 < k.1 + 1}) → Fin (n q.1)) :=
        { toFun := fun ⟨s, u⟩ q ↦
            match q with
            | ⟨q', hq'⟩ =>
              Fin.cases (motive := fun x ↦ x.1 < k.1 + 1 → Fin (n x))
                (fun _ ↦ s) (fun j hj ↦ u ⟨j, Nat.lt_of_succ_lt_succ hj⟩) q' hq'
          invFun := fun u ↦ (u ⟨0, Nat.zero_lt_succ _⟩,
            fun j ↦ u ⟨j.1.succ, Nat.succ_lt_succ j.2⟩)
          left_inv := fun ⟨s, u⟩ ↦ Prod.ext rfl (funext fun ⟨j, hj⟩ ↦ rfl)
          right_inv := fun u ↦ funext fun ⟨q', hq'⟩ ↦ by
            cases q' using Fin.cases with
            | zero => rfl
            | succ j => rfl }
      let eSuf : ((q : {q : Fin (m + 1) // k.1 ≤ q.1}) → Fin ((n ∘ Fin.succ) q.1)) ≃
          ((q : {q : Fin (m + 2) // k.1 + 1 ≤ q.1}) → Fin (n q.1)) :=
        { toFun := fun v ⟨q', hq'⟩ ↦
            Fin.cases (motive := fun x ↦ k.1 + 1 ≤ x.1 → Fin (n x))
              (fun h ↦ (Nat.not_succ_le_zero _ h).elim)
              (fun j hj ↦ v ⟨j, Nat.le_of_succ_le_succ hj⟩) q' hq'
          invFun := fun v ⟨j, hj⟩ ↦ v ⟨j.succ, Nat.succ_le_succ hj⟩
          left_inv := fun v ↦ funext fun ⟨j, hj⟩ ↦ rfl
          right_inv := fun v ↦ funext fun ⟨q', hq'⟩ ↦ by
            cases q' using Fin.cases with
            | zero => exact (Nat.not_succ_le_zero _ hq').elim
            | succ j => rfl }
      let Qk : Matrix
          (Fin ((r ∘ Fin.succ) 0) ×
            ((q : {q : Fin (m + 1) // q.1 < k.1}) → Fin ((n ∘ Fin.succ) q.1)))
          (Fin (r 0) × ((q : {q : Fin (m + 2) // q.1 < k.1 + 1}) → Fin (n q.1))) K :=
        Matrix.of fun ⟨γ, u⟩ ⟨α, ufull⟩ ↦
          if (splitPref.symm ufull).2 = u then P γ (α, (splitPref.symm ufull).1) else 0
      have hfac : unfoldWithBonds Ytail k.1 =
          Qk * (unfoldWithBonds Y (k.1 + 1)).submatrix id
            (Equiv.prodCongr eSuf (Equiv.refl _)) := by
        ext ⟨γ, u⟩ ⟨v, β⟩
        rw [Matrix.mul_apply]
        have hsum :
            ∑ x : Fin (r 0) × ((q : {q : Fin (m + 2) // q.1 < k.1 + 1}) → Fin (n q.1)),
              Qk (γ, u) x *
                (unfoldWithBonds Y (k.1 + 1)).submatrix id
                  (Equiv.prodCongr eSuf (Equiv.refl _)) x (v, β) =
            ∑ p : Fin (r 0) × Fin (n 0),
              P γ p * Y p.1 (Fin.cons p.2 (TensorTrain.spliceIdx k.1 u v)) β := by
          trans (∑ x : Fin (r 0) × (Fin (n 0) ×
              ((q : {q : Fin (m + 1) // q.1 < k.1}) → Fin ((n ∘ Fin.succ) q.1))),
            Qk (γ, u) (x.1, splitPref x.2) *
              (unfoldWithBonds Y (k.1 + 1)).submatrix id
                (Equiv.prodCongr eSuf (Equiv.refl _)) (x.1, splitPref x.2) (v, β))
          · exact (Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) splitPref) _ _
              (fun _ ↦ rfl)).symm
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_eq_single u]
          · simp only [Qk, Matrix.of_apply, Equiv.prodCongr_apply,
              Equiv.symm_apply_apply, ↓reduceIte, Matrix.submatrix_apply, id_eq, unfoldWithBonds]
            congr 2; funext q
            cases q using Fin.cases with
            | zero =>
              rw [TensorTrain.spliceIdx_of_lt _ _ (Nat.zero_lt_succ _)]
              rfl
            | succ j =>
              by_cases hj : j.1 < k.1
              · rw [TensorTrain.spliceIdx_of_lt _ _ (Nat.succ_lt_succ hj),
                  Fin.cons_succ, TensorTrain.spliceIdx_of_lt _ _ hj]
                rfl
              · have hj' : k.1 ≤ j.1 := Nat.le_of_not_lt hj
                rw [TensorTrain.spliceIdx_of_ge _ _ (Nat.succ_le_succ hj'),
                  Fin.cons_succ, TensorTrain.spliceIdx_of_ge _ _ hj']
                rfl
          · intro u' _ hu'
            simp only [Qk, Matrix.of_apply, Equiv.symm_apply_apply, hu', ↓reduceIte, zero_mul]
          · intro hu; exact (hu (Finset.mem_univ u)).elim
        rw [hsum]
        simp only [unfoldWithBonds, Matrix.of_apply, Ytail, Rmat]
        exact (Matrix.mul_apply (M := P) (N := M) (i := γ)
            (k := (TensorTrain.spliceIdx k.1 u v, β))).trans
          (Finset.sum_congr rfl fun ⟨α, s⟩ _ ↦ by dsimp only; rw [hM_apply])
      calc (unfoldWithBonds Ytail k.1).rank
          = (Qk * (unfoldWithBonds Y (k.1 + 1)).submatrix id
              (Equiv.prodCongr eSuf (Equiv.refl _))).rank := congr_arg Matrix.rank hfac
        _ ≤ ((unfoldWithBonds Y (k.1 + 1)).submatrix id
              (Equiv.prodCongr eSuf (Equiv.refl _))).rank := Matrix.rank_mul_le_right _ _
        _ = (unfoldWithBonds Y (k.1 + 1)).rank :=
              rank_submatrix_equiv _ (Equiv.refl _) (Equiv.prodCongr eSuf (Equiv.refl _))
        _ ≤ r k.succ := hrank k.succ (Nat.succ_pos _) (Nat.succ_lt_succ hkm)
    obtain ⟨Ttail, hTtail⟩ := exists_ttDecomp_of_unfoldWithBonds_rank_le m Ytail hYtail_rank
    let T : TensorTrain.TTDecomposition (m + 2) n r K :=
      ⟨fun p ↦ Fin.cases (motive := fun x : Fin (m + 2) ↦
          Fin (r x.castSucc) → Fin (n x) → Fin (r x.succ) → K)
        (fun α s γ ↦ L (α, s) γ) (fun j ↦ Ttail.cores j) p⟩
    refine ⟨T, fun i α β ↦ ?_⟩
    have hsuf_eq : ∀ (j : ℕ) (hj : j ≤ m + 1),
        T.suffixMat (j + 1) (Nat.succ_le_succ hj) i =
          Ttail.suffixMat j hj (fun q ↦ i q.succ) := by
      intro j hj
      generalize hrem : (m + 1) - j = rem
      induction rem generalizing j with
      | zero =>
        have hjd : j = m + 1 := by omega
        subst hjd
        simp [TensorTrain.TTDecomposition.suffixMat_last]
      | succ rem ih =>
        have hjlt : j < m + 1 := by omega
        rw [T.suffixMat_eq_slice_mul (j + 1) (Nat.succ_lt_succ hjlt) i,
          Ttail.suffixMat_eq_slice_mul j hjlt (fun q ↦ i q.succ),
          ih (j + 1) hjlt (by omega)]
        congr 1
        ext a b
        rw [TensorTrain.TTDecomposition.slice_apply, TensorTrain.TTDecomposition.slice_apply]
        change Fin.cases (motive := fun x : Fin (m + 2) ↦
            Fin (r x.castSucc) → Fin (n x) → Fin (r x.succ) → K)
          (fun α s γ ↦ L (α, s) γ) (fun j ↦ Ttail.cores j)
          (⟨j, hjlt⟩ : Fin (m + 1)).succ a (i (⟨j, hjlt⟩ : Fin (m + 1)).succ) b = _
        rw [Fin.cases_succ]
    rw [← T.prefixMat_mul_suffixMat 1 (Nat.succ_le_succ (Nat.zero_le _)) i,
      TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_zero,
      Matrix.one_mul]
    have htail_full : Ttail.suffixMat 0 (Nat.zero_le _) (fun q ↦ i q.succ) =
        Ttail.prefixMat (m + 1) le_rfl (fun q ↦ i q.succ) := by
      rw [← Ttail.prefixMat_mul_suffixMat 0 (Nat.zero_le _) (fun q ↦ i q.succ),
        TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_mul]
    have hmul_step :
        (T.slice ⟨0, Nat.zero_lt_succ _⟩ (i ⟨0, Nat.zero_lt_succ _⟩) *
          T.suffixMat 1 (Nat.succ_le_succ (Nat.zero_le _)) i)
            ⟨α.1, α.2⟩ ⟨β.1, β.2⟩ =
        ∑ γ : Fin (r 1), T.slice ⟨0, Nat.zero_lt_succ _⟩ (i ⟨0, Nat.zero_lt_succ _⟩) α γ *
            T.suffixMat 1 (Nat.succ_le_succ (Nat.zero_le _)) i γ β :=
      Matrix.mul_apply
    have hentry :
        ∑ γ : Fin (r 1), T.slice ⟨0, Nat.zero_lt_succ _⟩ (i ⟨0, Nat.zero_lt_succ _⟩) α γ *
            T.suffixMat 1 (Nat.succ_le_succ (Nat.zero_le _)) i γ β =
        (L * Rmat) (α, i 0) (fun q ↦ i q.succ, β) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [hsuf_eq 0 (Nat.zero_le _), htail_full, hTtail (fun q ↦ i q.succ) γ β]
      congr 1
      exact TensorTrain.TTDecomposition.slice_apply T 0 (i 0) α γ
    exact hmul_step.trans (hentry.trans (by
      rw [hLPM, hM_apply]
      congr 1; funext q
      cases q using Fin.cases with
      | zero => rfl
      | succ j => rfl))

/-- **Exact unfolding-rank characterization of TT rank profiles**: for `0 < d` over any field `K`,
a tensor `X` admits a TT decomposition with bond ranks `r` if and only if `r 0 = 1`,
`r (Fin.last d) = 1`, and every `k`-th prefix unfolding of `X` has matrix rank at most `r k`. -/
theorem admitsTTWithRanks_iff_rank_prefixUnfolding_le {d : ℕ} {n : Fin d → ℕ} {K : Type*}
    [Field K] (hd : 0 < d) (r : Fin (d + 1) → ℕ) (X : ((k : Fin d) → Fin (n k)) → K) :
    TensorTrain.AdmitsTTWithRanks r X ↔
      r 0 = 1 ∧ r (Fin.last d) = 1 ∧
        ∀ k : Fin (d + 1), (TensorTrain.prefixUnfolding X k.1).rank ≤ r k := by
  constructor
  · intro hX
    obtain ⟨hr0, hrd, _, _⟩ := (TensorTrain.admitsTTWithRanks_def r X).mp hX
    exact ⟨hr0, hrd, fun k ↦ TensorTrain.rank_prefixUnfolding_le_of_admitsTTWithRanks hX k⟩
  · rintro ⟨hr0, hrd, hrank⟩
    cases d with
    | zero => exact (Nat.lt_irrefl 0 hd).elim
    | succ m =>
      let Y : Fin (r 0) → ((q : Fin (m + 1)) → Fin (n q)) → Fin (r (Fin.last (m + 1))) → K :=
        fun _ i _ ↦ X i
      have hYrank : ∀ k : Fin (m + 2), 0 < k.1 → k.1 < m + 1 →
          (unfoldWithBonds Y k.1).rank ≤ r k := by
        intro k _ _
        have : Unique (Fin (r 0)) :=
          { default := ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩
            uniq := fun a ↦ Fin.ext (by have := a.2; omega) }
        have : Unique (Fin (r (Fin.last (m + 1)))) :=
          { default := ⟨0, hrd.symm ▸ Nat.zero_lt_one⟩
            uniq := fun a ↦ Fin.ext (by have := a.2; omega) }
        let em : (Fin (r 0) × ((q : {q : Fin (m + 1) // q.1 < k.1}) → Fin (n q.1))) ≃
            ((q : {q : Fin (m + 1) // q.1 < k.1}) → Fin (n q.1)) :=
          Equiv.uniqueProd _ _
        let en : (((q : {q : Fin (m + 1) // k.1 ≤ q.1}) → Fin (n q.1)) ×
            Fin (r (Fin.last (m + 1)))) ≃
            ((q : {q : Fin (m + 1) // k.1 ≤ q.1}) → Fin (n q.1)) :=
          Equiv.prodUnique _ _
        have hsub : unfoldWithBonds Y k.1 =
          (TensorTrain.prefixUnfolding X k.1).submatrix em en := by
          ext ⟨α, u⟩ ⟨v, β⟩; rfl
        rw [hsub, rank_submatrix_equiv]
        exact hrank k
      obtain ⟨T, hT⟩ := exists_ttDecomp_of_unfoldWithBonds_rank_le m Y hYrank
      exact (TensorTrain.admitsTTWithRanks_def r X).mpr
        ⟨hr0, hrd, T, fun i ↦ hT i ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ ⟨0, hrd.symm ▸ Nat.zero_lt_one⟩⟩

/-- Every `k`-th prefix unfolding of `T.eval` has rank at most `r k`. -/
theorem rank_prefixUnfolding_le_of_ttCore {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {R : Type*} [CommSemiring R] [StrongRankCondition R] (T : TensorTrainCore d n r R)
    (k : Fin (d + 1)) : (TensorTrain.prefixUnfolding T.eval k.1).rank ≤ r k :=
  TensorTrain.rank_prefixUnfolding_le_of_admitsTTWithRanks T.admitsTTWithRanks_eval k

/-- **Existence of exact minimal-rank TT cores**: for `0 < d`, every nonzero tensor `X` over a
field `K` admits a bundled `TensorTrainCore` whose bond dimensions equal the exact prefix
unfolding ranks `(TensorTrain.prefixUnfolding X k.1).rank`. -/
theorem exists_minimal_ttCore_of_ne_zero {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]
    (hd : 0 < d) {X : ((k : Fin d) → Fin (n k)) → K} (hX : X ≠ 0) :
    ∃ T : TensorTrainCore d n (fun k ↦ (TensorTrain.prefixUnfolding X k.1).rank) K,
      T.eval = X := by
  rw [← admitsTTWithRanks_iff_exists_ttCore,
    admitsTTWithRanks_iff_rank_prefixUnfolding_le hd]
  exact ⟨TensorTrain.rank_prefixUnfolding_zero_of_ne_zero hX,
    TensorTrain.rank_prefixUnfolding_last_of_ne_zero hX, fun _ ↦ le_rfl⟩

/-- Every tensor satisfying `TensorTrain.HasTTRank r X` with `0 < d` admits a TT decomposition
with bond-rank profile `r`. -/
theorem admitsTTWithRanks_of_hasTTRank {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]
    (hd : 0 < d) {r : Fin (d + 1) → ℕ} {X : ((k : Fin d) → Fin (n k)) → K}
    (hX : TensorTrain.HasTTRank r X) : TensorTrain.AdmitsTTWithRanks r X := by
  obtain ⟨hr0, hrd, hreq⟩ := (TensorTrain.hasTTRank_def r X).mp hX
  exact (admitsTTWithRanks_iff_rank_prefixUnfolding_le hd r X).mpr
    ⟨hr0, hrd, fun k ↦ (hreq k).le⟩

/-- Every tensor satisfying `TensorTrain.HasTTRank r X` with `0 < d` admits a bundled
`TensorTrainCore d n r K` evaluating to `X`. -/
theorem exists_ttCore_of_hasTTRank {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]
    (hd : 0 < d) {r : Fin (d + 1) → ℕ} {X : ((k : Fin d) → Fin (n k)) → K}
    (hX : TensorTrain.HasTTRank r X) : ∃ T : TensorTrainCore d n r K, T.eval = X :=
  (admitsTTWithRanks_iff_exists_ttCore X).mp (admitsTTWithRanks_of_hasTTRank hd hX)

end MinimalRank

/-! ### 4. Bridge to `Matrix.HasTTRankAtMost` and `Matrix.ttSvdApprox` -/

section TtSvdBridge

/-- Extends an interior bond-rank profile `r : Fin d → ℕ` on an order-`(d + 1)` tensor to a full
TT bond-rank profile `Fin (d + 2) → ℕ` by prepending and appending unit boundary ranks `1`. -/
@[expose] def ttExtendRanks {d : ℕ} (r : Fin d → ℕ) : Fin (d + 2) → ℕ :=
  Fin.cons 1 (Fin.snoc r 1)

/-- Definitional expansion of `ttExtendRanks`. -/
theorem ttExtendRanks_def {d : ℕ} (r : Fin d → ℕ) :
    ttExtendRanks r = Fin.cons 1 (Fin.snoc r 1) := rfl

/-- Left boundary rank of `ttExtendRanks r` is `1`. -/
@[simp, grind =] theorem ttExtendRanks_zero {d : ℕ} (r : Fin d → ℕ) :
    ttExtendRanks r 0 = 1 := rfl

/-- Right boundary rank of `ttExtendRanks r` is `1`. -/
@[simp, grind =] theorem ttExtendRanks_last {d : ℕ} (r : Fin d → ℕ) :
    ttExtendRanks r (Fin.last (d + 1)) = 1 := by
  have hlast : Fin.last (d + 1) = (Fin.last d).succ := rfl
  rw [hlast, ttExtendRanks, Fin.cons_succ, Fin.snoc_last]

/-- Interior entry of `ttExtendRanks r` at `m.castSucc.succ` equals `r m`. -/
@[simp, grind =] theorem ttExtendRanks_castSucc_succ {d : ℕ} (r : Fin d → ℕ) (m : Fin d) :
    ttExtendRanks r m.castSucc.succ = r m := by
  simp [ttExtendRanks, Fin.cons_succ, Fin.snoc_castSucc]

/-- Interior entry of `ttExtendRanks r` at `m.succ.castSucc` equals `r m`. -/
@[grind =] theorem ttExtendRanks_succ_castSucc {d : ℕ} (r : Fin d → ℕ) (m : Fin d) :
    ttExtendRanks r m.succ.castSucc = r m := by
  rw [← Fin.succ_castSucc, ttExtendRanks_castSucc_succ]

/-- For an order-`(d + 1)` tensor `B` and bond index `m : Fin d`, the `(m + 1)`-th prefix
unfolding has the same matrix rank as the prefix bipartition unfolding at cut `k ≤ m`. -/
theorem rank_prefixUnfolding_eq_rank_bipartitionUnfold {d : ℕ} {n : Fin (d + 1) → ℕ}
    {K : Type*} [CommRing K] [StrongRankCondition K]
    (B : ((k : Fin (d + 1)) → Fin (n k)) → K) (m : Fin d) :
    (TensorTrain.prefixUnfolding B (m.1 + 1)).rank =
      (Matrix.bipartitionUnfold (fun k : Fin (d + 1) ↦ k.1 ≤ m.1) B).rank := by
  let eRow : ((q : {q : Fin (d + 1) // q.1 < m.1 + 1}) → Fin (n q.1)) ≃
      ((q : {q : Fin (d + 1) // q.1 ≤ m.1}) → Fin (n q.1)) :=
    { toFun := fun u ⟨q, hq⟩ ↦ u ⟨q, Nat.lt_succ_of_le hq⟩
      invFun := fun u ⟨q, hq⟩ ↦ u ⟨q, Nat.le_of_lt_succ hq⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eCol : ((q : {q : Fin (d + 1) // m.1 + 1 ≤ q.1}) → Fin (n q.1)) ≃
      ((q : {q : Fin (d + 1) // ¬ q.1 ≤ m.1}) → Fin (n q.1)) :=
    { toFun := fun v ⟨q, hq⟩ ↦ v ⟨q, Nat.succ_le_of_lt (Nat.lt_of_not_ge hq)⟩
      invFun := fun v ⟨q, hq⟩ ↦ v ⟨q, Nat.not_le_of_gt (Nat.lt_of_succ_le hq)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub : TensorTrain.prefixUnfolding B (m.1 + 1) =
      (Matrix.bipartitionUnfold (fun k : Fin (d + 1) ↦ k.1 ≤ m.1) B).submatrix eRow eCol := by
    ext u v
    simp only [TensorTrain.prefixUnfolding_apply, Matrix.submatrix_apply,
      Matrix.bipartitionUnfold_apply]
    congr 1; funext q
    by_cases hq : q.1 ≤ m.1
    · rw [dite_eq_left hq, TensorTrain.spliceIdx_of_lt _ _ (Nat.lt_succ_of_le hq)]; rfl
    · rw [dite_eq_right hq,
        TensorTrain.spliceIdx_of_ge _ _ (Nat.succ_le_of_lt (Nat.lt_of_not_ge hq))]; rfl
  rw [hsub, rank_submatrix_equiv]

/-- Equivalence between `Matrix.HasTTRankAtMost B r` (prefix bipartition unfolding rank bounds)
and `TensorTrain.AdmitsTTWithRanks (ttExtendRanks r) B` (constructive TT core representation). -/
theorem hasTTRankAtMost_iff_admitsTTWithRanks {d : ℕ} {n : Fin (d + 1) → ℕ}
    (B : ((k : Fin (d + 1)) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    Matrix.HasTTRankAtMost B r ↔ TensorTrain.AdmitsTTWithRanks (ttExtendRanks r) B := by
  rw [Matrix.hasTTRankAtMost_iff,
    admitsTTWithRanks_iff_rank_prefixUnfolding_le (Nat.succ_pos d)]
  constructor
  · intro hB
    refine ⟨ttExtendRanks_zero r, ttExtendRanks_last r, fun k ↦ ?_⟩
    by_cases hk0 : k.1 = 0
    · have hk : k = 0 := Fin.ext hk0
      subst hk
      have : IsEmpty {q : Fin (d + 1) // q.1 < 0} := ⟨fun ⟨_, h⟩ ↦ Nat.not_lt_zero _ h⟩
      rw [ttExtendRanks_zero]
      exact (Matrix.rank_le_card_height (TensorTrain.prefixUnfolding B 0)).trans_eq
        Fintype.card_unique
    · by_cases hkl : k.1 = d + 1
      · have hk : k = Fin.last (d + 1) := Fin.ext hkl
        subst hk
        have : IsEmpty {q : Fin (d + 1) // d + 1 ≤ q.1} :=
          ⟨fun ⟨q, h⟩ ↦ Nat.not_lt_of_ge h q.2⟩
        rw [ttExtendRanks_last]
        exact (Matrix.rank_le_card_width (TensorTrain.prefixUnfolding B (d + 1))).trans_eq
          Fintype.card_unique
      · let m : Fin d := ⟨k.1 - 1, by omega⟩
        have hkm : k = m.succ.castSucc := Fin.ext (by simp [m]; omega)
        rw [hkm, ttExtendRanks_succ_castSucc]
        simpa [rank_prefixUnfolding_eq_rank_bipartitionUnfold] using hB m
  · rintro ⟨_, _, hrank⟩ m
    have hm := hrank m.succ.castSucc
    simpa [rank_prefixUnfolding_eq_rank_bipartitionUnfold] using hm

/-- The TT-SVD approximation `Matrix.ttSvdApprox A r` admits a constructive TT decomposition with
bond-rank profile `ttExtendRanks r`. -/
theorem admitsTTWithRanks_ttSvdApprox {d : ℕ} {n : Fin (d + 1) → ℕ}
    (A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    TensorTrain.AdmitsTTWithRanks (ttExtendRanks r) (Matrix.ttSvdApprox A r) :=
  (hasTTRankAtMost_iff_admitsTTWithRanks _ _).mp (Matrix.hasTTRankAtMost_ttSvdApprox A r)

/-- The TT-SVD approximation `Matrix.ttSvdApprox A r` admits a bundled `TensorTrainCore`
representation with bond-rank profile `ttExtendRanks r`. -/
theorem exists_ttCore_ttSvdApprox {d : ℕ} {n : Fin (d + 1) → ℕ}
    (A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    ∃ T : TensorTrainCore (d + 1) n (ttExtendRanks r) ℝ, T.eval = Matrix.ttSvdApprox A r :=
  (admitsTTWithRanks_iff_exists_ttCore _).mp (admitsTTWithRanks_ttSvdApprox A r)

/-- **TT-SVD Frobenius error bound**: if each step truncation tail squared is bounded by `ε k ^ 2`,
then the Frobenius approximation error is bounded by `√(∑ k, ε k ^ 2)`. -/
theorem ttSvd_frobenius_error_le {d : ℕ} {n : Fin (d + 1) → ℕ}
    (A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ) (r : Fin d → ℕ) (ε : Fin d → ℝ)
    (hε : ∀ k : Fin d, Matrix.ttSvdStepTailSq A r k ≤ ε k ^ 2) :
    Matrix.frobeniusNorm (A - Matrix.ttSvdApprox A r) ≤ Real.sqrt (∑ k : Fin d, ε k ^ 2) := by
  rw [Matrix.frobeniusNorm_sub_ttSvdApprox_eq_sqrt_sum]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ hε k)

/-- **TT-SVD `√d`-quasi-optimality** over tensors admitting a TT decomposition with extended rank
profile `ttExtendRanks r`. -/
theorem ttSvd_quasiOptimality_sqrt {d : ℕ} {n : Fin (d + 1) → ℕ}
    {A B : ((k : Fin (d + 1)) → Fin (n k)) → ℝ} {r : Fin d → ℕ}
    (hB : TensorTrain.AdmitsTTWithRanks (ttExtendRanks r) B) :
    Matrix.frobeniusNorm (A - Matrix.ttSvdApprox A r) ≤
      Real.sqrt d * Matrix.frobeniusNorm (A - B) :=
  Matrix.frobeniusNorm_sub_ttSvdApprox_le_sqrt_mul
    ((hasTTRankAtMost_iff_admitsTTWithRanks B r).mpr hB)

/-- **TT-SVD `√d`-quasi-optimality** directly against any bundled `TensorTrainCore` competitor. -/
theorem ttSvd_quasiOptimality_sqrt_ttCore {d : ℕ} {n : Fin (d + 1) → ℕ}
    (A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ) {r : Fin d → ℕ}
    (T : TensorTrainCore (d + 1) n (ttExtendRanks r) ℝ) :
    Matrix.frobeniusNorm (A - Matrix.ttSvdApprox A r) ≤
      Real.sqrt d * Matrix.frobeniusNorm (A - T.eval) :=
  ttSvd_quasiOptimality_sqrt T.admitsTTWithRanks_eval

/-- Exact recovery: if `A` admits a TT decomposition with extended rank profile `ttExtendRanks r`,
then `Matrix.ttSvdApprox A r = A`. -/
theorem ttSvdApprox_eq_self_of_admitsTTWithRanks {d : ℕ} {n : Fin (d + 1) → ℕ}
    {A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ} {r : Fin d → ℕ}
    (hA : TensorTrain.AdmitsTTWithRanks (ttExtendRanks r) A) :
    Matrix.ttSvdApprox A r = A :=
  Matrix.ttSvdApprox_eq_self_of_hasTTRankAtMost ((hasTTRankAtMost_iff_admitsTTWithRanks A r).mpr hA)

end TtSvdBridge

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness: there exists a nonzero order-`2` tensor-train representation with
internal bond rank `2` that is simultaneously left-orthogonal and right-orthogonal and realizes
exact prefix unfolding rank `2`. -/
private theorem exists_leftAndRightOrthogonal_ttCore_witness :
    ∃ T : TensorTrainCore 2 (fun _ ↦ 2) ![1, 2, 1] ℝ,
      T.IsLeftOrthogonal ∧ T.IsRightOrthogonal ∧ T.eval ≠ 0 ∧
        (TensorTrain.prefixUnfolding T.eval 1).rank = 2 := by
  let cores : (k : Fin 2) → Fin ((![1, 2, 1] : Fin 3 → ℕ) k.castSucc) → Fin 2 →
      Fin ((![1, 2, 1] : Fin 3 → ℕ) k.succ) → ℝ := fun k α s β ↦
    if k = 0 then (if s.1 = β.1 then 1 else 0) else (if α.1 = s.1 then 1 else 0)
  let T : TensorTrainCore 2 (fun _ ↦ 2) ![1, 2, 1] ℝ := ⟨⟨cores⟩, rfl, rfl⟩
  have hL : T.IsLeftOrthogonal := by
    intro k hk
    have hk0 : k = 0 := Fin.ext (by omega)
    subst hk0
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    change (∑ α : Fin 1, ∑ s : Fin 2,
      (TensorTrain.coreLeftMat (T.cores 0))ᵀ a (α, s) *
        TensorTrain.coreLeftMat (T.cores 0) (α, s) b) = _
    fin_cases a <;> fin_cases b <;>
      simp [T, cores, TensorTrainCore.cores, Fin.sum_univ_two]
  have hR : T.IsRightOrthogonal := by
    intro k hk
    have hk1 : k = 1 := Fin.ext (by have := k.2; omega)
    subst hk1
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    change (∑ s : Fin 2, ∑ β : Fin 1,
      ((TensorTrain.coreRightMat (T.cores 1))ᵀ)ᵀ a (s, β) *
        (TensorTrain.coreRightMat (T.cores 1))ᵀ (s, β) b) = _
    fin_cases a <;> fin_cases b <;>
      simp [T, cores, TensorTrainCore.cores, Fin.sum_univ_two]
  have heval : T.eval = fun i : Fin 2 → Fin 2 ↦ if i 0 = i 1 then (1 : ℝ) else 0 := by
    funext i
    rw [TensorTrainCore.eval_def, TensorTrain.TTDecomposition.prefixMat_succ,
      TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_zero,
      Matrix.one_mul, Matrix.mul_apply]
    simp only [TensorTrain.TTDecomposition.slice_apply]
    trans (∑ j : Fin 2, (if (i 0).1 = j.1 then (1 : ℝ) else 0) *
      (if j.1 = (i 1).1 then 1 else 0))
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [T, cores]
    rw [Fin.sum_univ_two]
    generalize ha : i 0 = a
    generalize hb : i 1 = b
    fin_cases a <;> fin_cases b <;> simp
  have hne : T.eval ≠ 0 := by
    intro h
    have h0 := congr_fun h (fun _ ↦ 0)
    simp [heval] at h0
  have hrank : (TensorTrain.prefixUnfolding T.eval 1).rank = 2 := by
    have hmem := TensorTrain.mem_lowRankTTManifold_identity_fin_two
    rw [TensorTrain.mem_lowRankTTManifold_iff, TensorTrain.hasTTRank_def] at hmem
    simpa [heval] using hmem.2.2 1
  exact ⟨T, hL, hR, hne, hrank⟩

/-- Negative witness: there exists a nonzero order-`2` tensor-train representation that is neither
left-orthogonal nor right-orthogonal. -/
private theorem exists_not_leftOrRightOrthogonal_ttCore_witness :
    ∃ T : TensorTrainCore 2 (fun _ ↦ 2) (fun _ ↦ 1) ℝ,
      ¬ T.IsLeftOrthogonal ∧ ¬ T.IsRightOrthogonal ∧ T.eval ≠ 0 := by
  let T : TensorTrainCore 2 (fun _ ↦ 2) (fun _ ↦ 1) ℝ :=
    TensorTrainCore.ofOuterProd (fun _ _ ↦ (1 : ℝ))
  have hnotL : ¬ T.IsLeftOrthogonal := by
    intro hL
    have h0 := Matrix.isOrthonormalCols_iff.mp (hL 0 (by omega))
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [T, TensorTrainCore.ofOuterProd, TensorTrainCore.cores, Matrix.mul_apply,
      Fintype.sum_prod_type] at h00
  have hnotR : ¬ T.IsRightOrthogonal := by
    intro hR
    have h1 := Matrix.isOrthonormalCols_iff.mp (hR 1 (by omega))
    have h00 := congr_fun (congr_fun h1 0) 0
    simp [T, TensorTrainCore.ofOuterProd, TensorTrainCore.cores, Matrix.mul_apply,
      Fintype.sum_prod_type] at h00
  have hne : T.eval ≠ 0 := by
    intro h
    have h0 := congr_fun h (fun _ ↦ 0)
    rw [TensorTrainCore.eval_ofOuterProd] at h0
    simp [Matrix.outerProd_apply] at h0
  exact ⟨T, hnotL, hnotR, hne⟩

/-- Sharpness witness for the TT-SVD error bound and TT-rank bridge: the `2 × 2 × 2` GHZ tensor
admits TT rank `![1, 2, 2, 1]`, does not admit TT rank `![1, 1, 1, 1]`, is recovered exactly by
`Matrix.ttSvdApprox` at rank `![2, 2]`, and attains strict positivity and exact equality in the
root-sum-of-squares TT-SVD truncation error bound at rank `![1, 1]`. -/
private theorem exists_ttSvd_error_sharp_witness :
    ∃ (A : (Fin 3 → Fin 2) → ℝ) (ε : Fin 2 → ℝ),
      TensorTrain.AdmitsTTWithRanks (ttExtendRanks ![2, 2]) A ∧
      ¬ TensorTrain.AdmitsTTWithRanks (ttExtendRanks ![1, 1]) A ∧
      Matrix.ttSvdApprox A ![2, 2] = A ∧
      (∀ k : Fin 2, Matrix.ttSvdStepTailSq A ![1, 1] k = ε k ^ 2) ∧
      0 < Matrix.frobeniusNorm (A - Matrix.ttSvdApprox A ![1, 1]) ∧
      Matrix.frobeniusNorm (A - Matrix.ttSvdApprox A ![1, 1]) =
        Real.sqrt (∑ k : Fin 2, ε k ^ 2) := by
  let A : (Fin 3 → Fin 2) → ℝ := Matrix.ghzTensor222
  let ε : Fin 2 → ℝ := fun k ↦ Real.sqrt (Matrix.ttSvdStepTailSq A ![1, 1] k)
  have hsq : ∀ k : Fin 2, Matrix.ttSvdStepTailSq A ![1, 1] k = ε k ^ 2 := fun k ↦
    (Real.sq_sqrt (Matrix.ttSvdStepTailSq_nonneg A ![1, 1] k)).symm
  refine ⟨A, ε,
    (hasTTRankAtMost_iff_admitsTTWithRanks A ![2, 2]).mp Matrix.hasTTRankAtMost_ghzTensor222,
    fun h ↦ Matrix.not_hasTTRankAtMost_ghzTensor222_one
      ((hasTTRankAtMost_iff_admitsTTWithRanks A ![1, 1]).mpr h),
    Matrix.ttSvdApprox_eq_self_of_hasTTRankAtMost Matrix.hasTTRankAtMost_ghzTensor222,
    hsq,
    Matrix.frobeniusNorm_sub_ttSvdApprox_ghzTensor222_pos, ?_⟩
  rw [Matrix.frobeniusNorm_sub_ttSvdApprox_eq_sqrt_sum]
  exact congr_arg Real.sqrt (Finset.sum_congr rfl fun k _ ↦ hsq k)

end Witnesses

end PaperLib.NumericalAnalysis.TensorMethod
