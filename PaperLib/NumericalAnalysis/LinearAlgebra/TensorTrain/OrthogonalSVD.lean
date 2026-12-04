module

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral

/-!
# Tensor Trains, Uniform-Mode Unfoldings, and TT-SVD Orthogonal Decompositions

This module develops the finite-dimensional tensor-train (TT) format and its orthogonal
projection geometry on uniform-mode real tensors `T : (Fin d → Fin n) → ℝ`, compatible with
`PaperLib.LinearAlgebra.TensorProduct.OuterProduct`,
`PaperLib.LinearAlgebra.TensorProduct.ModeProduct`, and
`PaperLib.LinearAlgebra.Matrix.MatrixSpectral`:

1. **Canonical index splittings and `k`-th unfoldings**:
   `TensorTrain.finSplitEquiv`, `TensorTrain.finPrefixStepEquiv`,
   `TensorTrain.finSuffixStepEquiv`, and `TensorTrain.unfolding`, together with Frobenius-norm
   preservation (`TensorTrain.frobNormSq_unfolding`, `TensorTrain.frobNorm_unfolding`),
   linearity (`unfolding_add`, `unfolding_sub`, `unfolding_smul`), and rank-one outer-product
   factorization (`unfolding_outerProd`).
2. **Tensor Train representation and prefix contractions**:
   `TensorTrain`, `TensorTrain.eval`, `TensorTrain.prefixMat`, `TensorTrain.stepMat`,
   `TensorTrain.prefixProj`, `TensorTrain.stepProj`, Kronecker step recurrence
   (`TensorTrain.prefixMat_succ_eq_kronecker_mul`), full-prefix evaluation
   (`TensorTrain.eval_eq_prefixMat_last`), and projected last-core reconstruction
   (`TensorTrain.unfolding_eval_last_eq`).
3. **Left-orthogonality and TT-SVD Pythagorean error decompositions**:
   `TensorTrain.IsLeftOrthogonal`, preservation of orthonormal columns across all prefix matrices
   (`TensorTrain.isOrthonormalCols_prefixMat`), the single-step Kronecker-projector isometry and
   Pythagorean recursion (`TensorTrain.frobNormSq_stepProj_sub_eq`,
   `TensorTrain.frobNormSq_proj_sub_eq_add`, `TensorTrain.frobNormSq_prefixProj_sub_eq_sum`), and
   the final-core perturbation decomposition (`TensorTrain.frobNormSq_sub_eval_eq_add`).

## Main declarations

- `TensorTrain.finSplitEquiv`, `TensorTrain.finPrefixStepEquiv`,
  `TensorTrain.finSuffixStepEquiv`, `TensorTrain.unfolding`, `TensorTrain.frobNormSq_unfolding`,
  `TensorTrain.frobNorm_unfolding`, `TensorTrain.unfolding_outerProd`.
- `TensorTrain`, `TensorTrain.eval`, `TensorTrain.prefixMat`, `TensorTrain.stepMat`,
  `TensorTrain.prefixProj`, `TensorTrain.stepProj`, `TensorTrain.prefixMat_succ_eq_kronecker_mul`,
  `TensorTrain.eval_eq_prefixMat_last`, `TensorTrain.unfolding_eval_last_eq`.
- `TensorTrain.IsLeftOrthogonal`, `TensorTrain.isOrthonormalCols_prefixMat`,
  `TensorTrain.frobNormSq_stepProj_sub_eq`, `TensorTrain.frobNormSq_proj_sub_eq_add`,
  `TensorTrain.frobNormSq_prefixProj_sub_eq_sum`, `TensorTrain.frobNormSq_sub_eval_eq_add`.
- `TensorTrain.witnessLeftOrthogonalFinTwo`, `TensorTrain.witnessNonOrthogonalFinTwo`.
-/

@[expose] public section

open scoped Kronecker Matrix

/-- A real order-`d` **tensor train** (TT) with uniform physical mode size `n`, TT-ranks
`rank : Fin (d + 1) → ℕ` satisfying boundary conditions `rank 0 = 1` and `rank (Fin.last d) = 1`,
and matricized core tensors
`core k : Matrix (Fin (rank k.castSucc) × Fin n) (Fin (rank k.succ)) ℝ`. -/
structure TensorTrain (d n : ℕ) where
  /-- TT-ranks `r_0, r_1, …, r_d` along the `d + 1` bonds. -/
  rank : Fin (d + 1) → ℕ
  /-- Left boundary rank condition `r_0 = 1`. -/
  rank_zero : rank 0 = 1
  /-- Right boundary rank condition `r_d = 1`. -/
  rank_last : rank (Fin.last d) = 1
  /-- Left-unfolded `k`-th TT-core of shape `(r_k ⋅ n) × r_{k+1}`. -/
  core : (k : Fin d) → Matrix (Fin (rank k.castSucc) × Fin n) (Fin (rank k.succ)) ℝ

namespace TensorTrain

open PaperLib.Matrix

/-! ### 1. Canonical index bijections and `k`-th tensor unfoldings -/

section IndexBijections

/-- Canonical bijection splitting a `d`-tuple `Fin d → α` into its prefix of length `k` and
suffix of length `d - k` for any `k ≤ d`. -/
def finSplitEquiv {α : Type*} (d k : ℕ) (hk : k ≤ d) :
    (Fin d → α) ≃ (Fin k → α) × (Fin (d - k) → α) where
  toFun idx :=
    (fun i ↦ idx ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩,
     fun j ↦ idx ⟨k + j.1, by omega⟩)
  invFun p t :=
    if h : t.1 < k then p.1 ⟨t.1, h⟩ else p.2 ⟨t.1 - k, by omega⟩
  left_inv idx := by
    funext t; by_cases h : t.1 < k
    · simp [h]
    · simp only [h, ↓reduceDIte]; exact congrArg idx (Fin.ext (by dsimp; omega))
  right_inv p := by
    refine Prod.ext (funext fun i ↦ by simp [i.2]) (funext fun j ↦ ?_)
    have hnot : ¬ (k + j.1 < k) := by omega
    simp only [hnot, ↓reduceDIte]; exact congrArg p.2 (Fin.ext (by dsimp; omega))

/-- Evaluation of the left component of `TensorTrain.finSplitEquiv`. -/
@[simp, grind =] theorem finSplitEquiv_apply_fst {α : Type*} (d k : ℕ) (hk : k ≤ d)
    (idx : Fin d → α) (i : Fin k) :
    (finSplitEquiv d k hk idx).1 i = idx ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ := rfl

/-- Evaluation of the right component of `TensorTrain.finSplitEquiv`. -/
@[simp, grind =] theorem finSplitEquiv_apply_snd {α : Type*} (d k : ℕ) (hk : k ≤ d)
    (idx : Fin d → α) (j : Fin (d - k)) :
    (finSplitEquiv d k hk idx).2 j = idx ⟨k + j.1, by omega⟩ := rfl

/-- Evaluation of `(TensorTrain.finSplitEquiv d k hk).symm` at an index `t : Fin d`. -/
theorem finSplitEquiv_symm_apply {α : Type*} (d k : ℕ) (hk : k ≤ d)
    (p : (Fin k → α) × (Fin (d - k) → α)) (t : Fin d) :
    (finSplitEquiv d k hk).symm p t =
      if h : t.1 < k then p.1 ⟨t.1, h⟩ else p.2 ⟨t.1 - k, by omega⟩ := rfl

/-- Canonical prefix-step bijection appending one coordinate to a `k`-tuple to form a
`(k + 1)`-tuple. -/
def finPrefixStepEquiv {α : Type*} (k : ℕ) : (Fin k → α) × α ≃ (Fin (k + 1) → α) where
  toFun p t := if h : t.1 < k then p.1 ⟨t.1, h⟩ else p.2
  invFun f := (fun i ↦ f i.castSucc, f (Fin.last k))
  left_inv p := Prod.ext (funext fun i ↦ by simp [i.2]) (by simp)
  right_inv f := by
    funext t; by_cases h : t.1 < k
    · simp [h]
    · simp only [h, ↓reduceDIte]; exact congrArg f (Fin.ext (by simp; omega))

/-- Evaluation of `TensorTrain.finPrefixStepEquiv` at an index `t : Fin (k + 1)`. -/
theorem finPrefixStepEquiv_apply {α : Type*} (k : ℕ) (p : (Fin k → α) × α) (t : Fin (k + 1)) :
    finPrefixStepEquiv k p t = if h : t.1 < k then p.1 ⟨t.1, h⟩ else p.2 := rfl

/-- Evaluation of `(TensorTrain.finPrefixStepEquiv k).symm` on `f : Fin (k + 1) → α`. -/
@[simp, grind =] theorem finPrefixStepEquiv_symm_apply {α : Type*} (k : ℕ)
    (f : Fin (k + 1) → α) :
    (finPrefixStepEquiv k).symm f = (fun i : Fin k ↦ f i.castSucc, f (Fin.last k)) := rfl

/-- Canonical suffix-step bijection prepending one coordinate to a `(d - (k + 1))`-tuple to form a
`(d - k)`-tuple for `k + 1 ≤ d`. -/
def finSuffixStepEquiv {α : Type*} (d k : ℕ) (hk : k + 1 ≤ d) :
    α × (Fin (d - (k + 1)) → α) ≃ (Fin (d - k) → α) where
  toFun p t := if h : t.1 = 0 then p.1 else p.2 ⟨t.1 - 1, by omega⟩
  invFun g := (g ⟨0, by omega⟩, fun j ↦ g ⟨j.1 + 1, by omega⟩)
  left_inv p := by
    refine Prod.ext (by simp) (funext fun j ↦ ?_)
    have hne : j.1 + 1 ≠ 0 := Nat.succ_ne_zero j.1
    simp only [hne, ↓reduceDIte]; exact congrArg p.2 (Fin.ext rfl)
  right_inv g := by
    funext t; by_cases h : t.1 = 0
    · simp only [h, ↓reduceDIte]; exact congrArg g (Fin.ext (by dsimp; omega))
    · simp only [h, ↓reduceDIte]; exact congrArg g (Fin.ext (by dsimp; omega))

/-- Evaluation of `TensorTrain.finSuffixStepEquiv` at `t : Fin (d - k)`. -/
theorem finSuffixStepEquiv_apply {α : Type*} (d k : ℕ) (hk : k + 1 ≤ d)
    (p : α × (Fin (d - (k + 1)) → α)) (t : Fin (d - k)) :
    finSuffixStepEquiv d k hk p t = if h : t.1 = 0 then p.1 else p.2 ⟨t.1 - 1, by omega⟩ := rfl

/-- Compatibility between `finSplitEquiv` at `k + 1` and `k` via `finPrefixStepEquiv` and
`finSuffixStepEquiv`: shifting mode `k` from the prefix to the suffix leaves the assembled
`d`-tuple unchanged. -/
theorem finSplitEquiv_symm_prefixStep {α : Type*} (d k : ℕ) (hk : k + 1 ≤ d)
    (a : Fin k → α) (x : α) (b : Fin (d - (k + 1)) → α) :
    (finSplitEquiv d (k + 1) hk).symm (finPrefixStepEquiv k (a, x), b) =
      (finSplitEquiv d k (Nat.le_of_succ_le hk)).symm
        (a, finSuffixStepEquiv d k hk (x, b)) := by
  funext t
  rw [finSplitEquiv_symm_apply, finSplitEquiv_symm_apply]
  by_cases hlt : t.1 < k
  · have hlt1 : t.1 < k + 1 := Nat.lt_succ_of_lt hlt
    simp [hlt, hlt1, finPrefixStepEquiv_apply]
  · by_cases heq : t.1 = k
    · have hlt1 : t.1 < k + 1 := by omega
      have hsub : t.1 - k = 0 := by omega
      simp [hlt, hlt1, hsub, finPrefixStepEquiv_apply, finSuffixStepEquiv_apply]
    · have hnot1 : ¬ (t.1 < k + 1) := by omega
      have hsub : t.1 - k ≠ 0 := by omega
      simp only [hlt, hnot1, ↓reduceDIte, finSuffixStepEquiv_apply, hsub]
      exact congrArg b (Fin.ext (by dsimp; omega))

end IndexBijections

section Unfolding

/-- The canonical **`k`-th unfolding** (matricization) of a `d`-mode tensor
`T : (Fin d → Fin n) → R` for `k ≤ d`, with rows indexed by the prefix `Fin k → Fin n` and
columns indexed by the suffix `Fin (d - k) → Fin n`. -/
def unfolding {d n : ℕ} {R : Type*} (k : ℕ) (hk : k ≤ d) (T : (Fin d → Fin n) → R) :
    Matrix (Fin k → Fin n) (Fin (d - k) → Fin n) R :=
  Matrix.of fun i j ↦ T ((finSplitEquiv d k hk).symm (i, j))

/-- Definitional expansion of `TensorTrain.unfolding`. -/
theorem unfolding_def {d n : ℕ} {R : Type*} (k : ℕ) (hk : k ≤ d) (T : (Fin d → Fin n) → R) :
    unfolding k hk T = Matrix.of fun i j ↦ T ((finSplitEquiv d k hk).symm (i, j)) := rfl

/-- Entrywise evaluation of `TensorTrain.unfolding`. -/
@[simp, grind =] theorem unfolding_apply {d n : ℕ} {R : Type*} (k : ℕ) (hk : k ≤ d)
    (T : (Fin d → Fin n) → R) (i : Fin k → Fin n) (j : Fin (d - k) → Fin n) :
    unfolding k hk T i j = T ((finSplitEquiv d k hk).symm (i, j)) := rfl

/-- Unfolding the zero tensor yields the zero matrix. -/
@[simp, grind =] theorem unfolding_zero {d n : ℕ} {R : Type*} [Zero R] (k : ℕ) (hk : k ≤ d) :
    unfolding k hk (0 : (Fin d → Fin n) → R) = 0 := rfl

/-- `TensorTrain.unfolding` is additive. -/
theorem unfolding_add {d n : ℕ} {R : Type*} [Add R] (k : ℕ) (hk : k ≤ d)
    (T₁ T₂ : (Fin d → Fin n) → R) :
    unfolding k hk (T₁ + T₂) = unfolding k hk T₁ + unfolding k hk T₂ := rfl

/-- `TensorTrain.unfolding` preserves subtraction. -/
theorem unfolding_sub {d n : ℕ} {R : Type*} [Sub R] (k : ℕ) (hk : k ≤ d)
    (T₁ T₂ : (Fin d → Fin n) → R) :
    unfolding k hk (T₁ - T₂) = unfolding k hk T₁ - unfolding k hk T₂ := rfl

/-- `TensorTrain.unfolding` commutes with scalar multiplication. -/
theorem unfolding_smul {d n : ℕ} {α R : Type*} [SMul α R] (k : ℕ) (hk : k ≤ d) (c : α)
    (T : (Fin d → Fin n) → R) :
    unfolding k hk (c • T) = c • unfolding k hk T := rfl

/-- Step-shift compatibility between the `(k + 1)`-th and `k`-th unfoldings. -/
theorem unfolding_succ_prefixStep {d n : ℕ} {R : Type*} (k : ℕ) (hk : k + 1 ≤ d)
    (T : (Fin d → Fin n) → R) (a : Fin k → Fin n) (x : Fin n) (b : Fin (d - (k + 1)) → Fin n) :
    unfolding (k + 1) hk T (finPrefixStepEquiv k (a, x)) b =
      unfolding k (Nat.le_of_succ_le hk) T a (finSuffixStepEquiv d k hk (x, b)) := by
  simp only [unfolding_apply, finSplitEquiv_symm_prefixStep]

/-- The `k`-th unfolding of a rank-one outer product `Matrix.outerProd u` factors as the outer
product `Matrix.vecMulVec` of its prefix and suffix outer products. -/
theorem unfolding_outerProd {d n : ℕ} {R : Type*} [CommSemiring R]
    (k : ℕ) (hk : k ≤ d) (u : Fin d → Fin n → R) :
    unfolding k hk (Matrix.outerProd u) =
      Matrix.vecMulVec
        (Matrix.outerProd fun i : Fin k ↦ u ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)
        (Matrix.outerProd fun j : Fin (d - k) ↦ u ⟨k + j.1, by omega⟩) := by
  ext a b
  simp only [unfolding_apply, Matrix.outerProd_apply, Matrix.vecMulVec_apply]
  let e : Fin k ⊕ Fin (d - k) ≃ Fin d := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  rw [← e.prod_comp, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hlt : (e (Sum.inl i)).1 < k := by simp [e, i.2]
    simp only [finSplitEquiv_symm_apply, hlt, ↓reduceDIte]
    exact congrArg₂ u (Fin.ext (by simp [e])) (congrArg a (Fin.ext (by simp [e])))
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hnot : ¬ ((e (Sum.inr j)).1 < k) := by simp [e]
    simp only [finSplitEquiv_symm_apply, hnot, ↓reduceDIte]
    exact congrArg₂ u (Fin.ext (by simp [e])) (congrArg b (Fin.ext (by simp [e])))

/-- Squared Frobenius norm invariance under `TensorTrain.unfolding`:
`∑ i, ∑ j, (unfolding k hk T i j) ^ 2 = ∑ idx, (T idx) ^ 2`. -/
theorem frobNormSq_unfolding {d n : ℕ} (k : ℕ) (hk : k ≤ d) (T : (Fin d → Fin n) → ℝ) :
    ∑ i : Fin k → Fin n, ∑ j : Fin (d - k) → Fin n, (unfolding k hk T i j) ^ 2 =
      ∑ idx : Fin d → Fin n, (T idx) ^ 2 := by
  rw [← Fintype.sum_prod_type']
  exact (finSplitEquiv d k hk).symm.sum_comp fun idx ↦ (T idx) ^ 2

/-- Matrix Frobenius norm `PaperLib.Matrix.frobNorm` of `unfolding k hk T` equals the tensor
Frobenius norm `Matrix.frobeniusNorm T`. -/
theorem frobNorm_unfolding {d n : ℕ} (k : ℕ) (hk : k ≤ d) (T : (Fin d → Fin n) → ℝ) :
    frobNorm (unfolding k hk T) = Matrix.frobeniusNorm T := by
  rw [frobNorm_def, Matrix.frobeniusNorm_def, Matrix.frobeniusInner_def,
    frobNormSq_unfolding]
  congr 1
  exact Finset.sum_congr rfl fun idx _ ↦ sq (T idx)

/-- Squared matrix Frobenius norm of `unfolding k hk T` equals `Matrix.frobeniusNorm T ^ 2`. -/
theorem frobNorm_sq_unfolding {d n : ℕ} (k : ℕ) (hk : k ≤ d) (T : (Fin d → Fin n) → ℝ) :
    frobNorm (unfolding k hk T) ^ 2 = Matrix.frobeniusNorm T ^ 2 := by
  rw [frobNorm_unfolding]

end Unfolding

/-! ### 2. Tensor Train evaluation, prefix matrices, and projectors -/

section CoreAndPrefix

variable {d n : ℕ}

/-- The unique bond index `0 : Fin (G.rank (Fin.last d))` at the right boundary (where
`G.rank (Fin.last d) = 1`). -/
def lastRankIdx (G : TensorTrain d n) : Fin (G.rank (Fin.last d)) :=
  ⟨0, G.rank_last.symm ▸ Nat.zero_lt_one⟩

/-- The `k`-th core `G.core ⟨k, hk⟩` with bond indices indexed directly by
`⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩` and `⟨k + 1, Nat.lt_succ_of_le hk⟩`. -/
def coreAt (G : TensorTrain d n) (k : ℕ) (hk : k + 1 ≤ d) :
    Matrix (Fin (G.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) × Fin n)
      (Fin (G.rank ⟨k + 1, Nat.lt_succ_of_le hk⟩)) ℝ :=
  G.core ⟨k, hk⟩

/-- Definitional expansion of `TensorTrain.coreAt`. -/
theorem coreAt_def (G : TensorTrain d n) (k : ℕ) (hk : k + 1 ≤ d) :
    G.coreAt k hk = G.core ⟨k, hk⟩ := rfl

/-- Entrywise evaluation of `TensorTrain.coreAt`. -/
@[simp, grind =] theorem coreAt_apply (G : TensorTrain d n) (k : ℕ) (hk : k + 1 ≤ d)
    (p : Fin (G.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) × Fin n)
    (β : Fin (G.rank ⟨k + 1, Nat.lt_succ_of_le hk⟩)) :
    G.coreAt k hk p β = G.core ⟨k, hk⟩ p β := rfl

/-- Recursive prefix contraction vector along modes `0, …, k - 1` at a multi-index
`idx : Fin d → Fin n`. -/
def contractPrefix (G : TensorTrain d n) (idx : Fin d → Fin n) :
    (k : ℕ) → (hk : k ≤ d) → Fin (G.rank ⟨k, Nat.lt_succ_of_le hk⟩) → ℝ
  | 0, _ => fun _ ↦ 1
  | k + 1, hk => fun β ↦
      ∑ α : Fin (G.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
        G.contractPrefix idx k (Nat.le_of_succ_le hk) α * G.core ⟨k, hk⟩ (α, idx ⟨k, hk⟩) β

/-- Base case `k = 0` of `TensorTrain.contractPrefix`. -/
@[simp, grind =] theorem contractPrefix_zero (G : TensorTrain d n) (idx : Fin d → Fin n)
    (h₀ : 0 ≤ d) (β : Fin (G.rank 0)) :
    G.contractPrefix idx 0 h₀ β = 1 := rfl

/-- Step equation `k + 1` of `TensorTrain.contractPrefix`. -/
@[simp, grind =] theorem contractPrefix_succ (G : TensorTrain d n) (idx : Fin d → Fin n)
    (k : ℕ) (hk : k + 1 ≤ d) (β : Fin (G.rank ⟨k + 1, Nat.lt_succ_of_le hk⟩)) :
    G.contractPrefix idx (k + 1) hk β =
      ∑ α : Fin (G.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
        G.contractPrefix idx k (Nat.le_of_succ_le hk) α * G.core ⟨k, hk⟩ (α, idx ⟨k, hk⟩) β := rfl

/-- Evaluation `G.eval idx` of a tensor train `G : TensorTrain d n` at a multi-index
`idx : Fin d → Fin n`, defined by contracting all `d` core slices sequentially. -/
def eval (G : TensorTrain d n) (idx : Fin d → Fin n) : ℝ :=
  G.contractPrefix idx d le_rfl G.lastRankIdx

/-- Definitional expansion of `TensorTrain.eval`. -/
theorem eval_def (G : TensorTrain d n) (idx : Fin d → Fin n) :
    G.eval idx = G.contractPrefix idx d le_rfl G.lastRankIdx := rfl

/-- Recursive prefix contraction matrix
`G.prefixMat k hk : Matrix (Fin k → Fin n) (Fin (G.rank ⟨k, _⟩)) ℝ`, built from the `1 × 1`
identity at `k = 0` by contracting `(prefixMat k ⊗ₖ 1)` with `G.core k` along
`finPrefixStepEquiv k`. -/
def prefixMat (G : TensorTrain d n) :
    (k : ℕ) → (hk : k ≤ d) →
      Matrix (Fin k → Fin n) (Fin (G.rank ⟨k, Nat.lt_succ_of_le hk⟩)) ℝ
  | 0, _ => Matrix.of fun _ _ ↦ 1
  | k + 1, hk =>
      ((G.prefixMat k (Nat.le_of_succ_le hk) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
        G.coreAt k hk).submatrix (finPrefixStepEquiv k).symm id

/-- Base case `k = 0` of `TensorTrain.prefixMat`. -/
@[simp, grind =] theorem prefixMat_zero (G : TensorTrain d n) (h₀ : 0 ≤ d) :
    G.prefixMat 0 h₀ = Matrix.of fun _ _ ↦ 1 := rfl

/-- The Kronecker-lifted step matrix `(prefixMat k ⊗ₖ 1)` reindexed to rows `Fin (k + 1) → Fin n`
via `(finPrefixStepEquiv k).symm`. -/
def stepMat (G : TensorTrain d n) (k : ℕ) (hk : k + 1 ≤ d) :
    Matrix (Fin (k + 1) → Fin n)
      (Fin (G.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) × Fin n) ℝ :=
  (G.prefixMat k (Nat.le_of_succ_le hk) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix
    (finPrefixStepEquiv k).symm id

/-- Definitional expansion of `TensorTrain.stepMat`. -/
theorem stepMat_def (G : TensorTrain d n) (k : ℕ) (hk : k + 1 ≤ d) :
    G.stepMat k hk =
      (G.prefixMat k (Nat.le_of_succ_le hk) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix
        (finPrefixStepEquiv k).symm id := rfl

/-- Step factorization `prefixMat (k + 1) = stepMat k * coreAt k`. -/
theorem prefixMat_succ_eq_stepMat_mul (G : TensorTrain d n) (k : ℕ) (hk : k + 1 ≤ d) :
    G.prefixMat (k + 1) hk = G.stepMat k hk * G.coreAt k hk := by
  ext f β
  simp [prefixMat, stepMat, Matrix.mul_apply]

/-- Reindexing `prefixMat (k + 1)` by `finPrefixStepEquiv k` recovers the Kronecker contraction
`(prefixMat k ⊗ₖ 1) * coreAt k`. -/
theorem prefixMat_succ_eq_kronecker_mul (G : TensorTrain d n) (k : ℕ) (hk : k + 1 ≤ d) :
    (G.prefixMat (k + 1) hk).submatrix (finPrefixStepEquiv k) id =
      (G.prefixMat k (Nat.le_of_succ_le hk) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
        G.coreAt k hk := by
  ext p β
  simp [prefixMat]

/-- Entrywise step recurrence for `TensorTrain.prefixMat`. -/
theorem prefixMat_succ_apply (G : TensorTrain d n) (k : ℕ) (hk : k + 1 ≤ d)
    (f : Fin (k + 1) → Fin n) (β : Fin (G.rank ⟨k + 1, Nat.lt_succ_of_le hk⟩)) :
    G.prefixMat (k + 1) hk f β =
      ∑ α : Fin (G.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
        G.prefixMat k (Nat.le_of_succ_le hk) (fun i ↦ f i.castSucc) α *
          G.core ⟨k, hk⟩ (α, f (Fin.last k)) β := by
  simp only [prefixMat, Matrix.submatrix_apply, finPrefixStepEquiv_symm_apply, id_eq,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    coreAt_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single (f (Fin.last k))]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- `TensorTrain.contractPrefix` coincides with evaluating `TensorTrain.prefixMat` on the length-`k`
prefix of `idx`. -/
theorem contractPrefix_eq_prefixMat (G : TensorTrain d n) (idx : Fin d → Fin n)
    (k : ℕ) (hk : k ≤ d) (β : Fin (G.rank ⟨k, Nat.lt_succ_of_le hk⟩)) :
    G.contractPrefix idx k hk β =
      G.prefixMat k hk (fun i : Fin k ↦ idx ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) β := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [contractPrefix_succ, prefixMat_succ_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [ih (Nat.le_of_succ_le hk)]
    rfl

/-- Full tensor-train evaluation equals the unique column of the final prefix matrix `prefixMat d`.
-/
theorem eval_eq_prefixMat_last (G : TensorTrain d n) (idx : Fin d → Fin n) :
    G.eval idx = G.prefixMat d le_rfl idx G.lastRankIdx := by
  simpa [eval_def] using G.contractPrefix_eq_prefixMat idx d le_rfl G.lastRankIdx

/-- The prefix Gram projector `P_k = prefixMat k * (prefixMat k)ᵀ`. -/
def prefixProj (G : TensorTrain d n) (k : ℕ) (hk : k ≤ d) :
    Matrix (Fin k → Fin n) (Fin k → Fin n) ℝ :=
  G.prefixMat k hk * (G.prefixMat k hk)ᵀ

/-- Definitional expansion of `TensorTrain.prefixProj`. -/
theorem prefixProj_def (G : TensorTrain d n) (k : ℕ) (hk : k ≤ d) :
    G.prefixProj k hk = G.prefixMat k hk * (G.prefixMat k hk)ᵀ := rfl

/-- At `k = 0`, `G.prefixProj 0 h₀ = 1` (using `G.rank_zero : G.rank 0 = 1`). -/
@[simp] theorem prefixProj_zero (G : TensorTrain d n) (h₀ : 0 ≤ d) :
    G.prefixProj 0 h₀ = 1 := by
  ext f g
  have hfg : f = g := Subsingleton.elim f g
  subst hfg
  have h0 : G.rank ⟨0, Nat.lt_succ_of_le h₀⟩ = 1 := G.rank_zero
  rw [prefixProj_def, Matrix.mul_apply, Matrix.one_apply_eq]
  change ∑ _ : Fin (G.rank ⟨0, Nat.lt_succ_of_le h₀⟩), (1 : ℝ) * 1 = 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, h0]
  simp

/-- The step Kronecker projector `Q_k = stepMat k * (stepMat k)ᵀ` on `Fin (k + 1) → Fin n`. -/
def stepProj (G : TensorTrain d n) (k : ℕ) (hk : k + 1 ≤ d) :
    Matrix (Fin (k + 1) → Fin n) (Fin (k + 1) → Fin n) ℝ :=
  G.stepMat k hk * (G.stepMat k hk)ᵀ

/-- Definitional expansion of `TensorTrain.stepProj`. -/
theorem stepProj_def (G : TensorTrain d n) (k : ℕ) (hk : k + 1 ≤ d) :
    G.stepProj k hk = G.stepMat k hk * (G.stepMat k hk)ᵀ := rfl

/-- Reindexing `G.stepProj k hk` by `finPrefixStepEquiv k` yields `G.prefixProj k _ ⊗ₖ 1`. -/
theorem stepProj_submatrix (G : TensorTrain d n) (k : ℕ) (hk : k + 1 ≤ d) :
    (G.stepProj k hk).submatrix (finPrefixStepEquiv k) (finPrefixStepEquiv k) =
      G.prefixProj k (Nat.le_of_succ_le hk) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
  simp only [Matrix.submatrix_apply, stepProj_def, stepMat_def, prefixProj_def, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Equiv.symm_apply_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single x₁]
  · by_cases hx : x₁ = x₂
    · subst hx; simp
    · have hx' : x₂ ≠ x₁ := Ne.symm hx
      simp [hx, hx']
  · intro y _ hy
    simp [Ne.symm hy]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- **Projected last-core reconstruction**: when `1 ≤ d` and the last TT-core is given by
`G.core (d - 1) = (prefixMat (d - 1))ᵀ * C^{(d - 1)}` (identifying `Fin 1 → Fin n` with `Fin n`),
the `(d - 1)`-th unfolding of `G.eval` equals
`prefixMat (d - 1) * (prefixMat (d - 1))ᵀ * unfolding (d - 1) C`. -/
theorem unfolding_eval_last_eq (hd : 1 ≤ d) (G : TensorTrain d n)
    (C : (Fin d → Fin n) → ℝ)
    (hlast : ∀ (α : Fin (G.rank (⟨d - 1, by omega⟩ : Fin d).castSucc)) (x : Fin n)
      (β : Fin (G.rank (⟨d - 1, by omega⟩ : Fin d).succ)),
      G.core ⟨d - 1, by omega⟩ (α, x) β =
        ((G.prefixMat (d - 1) (Nat.sub_le d 1))ᵀ *
          unfolding (d - 1) (Nat.sub_le d 1) C) α (fun _ ↦ x)) :
    unfolding (d - 1) (Nat.sub_le d 1) G.eval =
      G.prefixMat (d - 1) (Nat.sub_le d 1) * (G.prefixMat (d - 1) (Nat.sub_le d 1))ᵀ *
        unfolding (d - 1) (Nat.sub_le d 1) C := by
  cases d with
  | zero => omega
  | succ m =>
    rw [Matrix.mul_assoc]
    ext a b
    simp only [unfolding_apply, eval_eq_prefixMat_last, prefixMat_succ_apply, Matrix.mul_apply]
    have hpref : (fun i : Fin m ↦
        (finSplitEquiv (m + 1) (m + 1 - 1) (Nat.sub_le (m + 1) 1)).symm (a, b) i.castSucc) = a := by
      funext i
      have hi : (i.castSucc : Fin (m + 1)).1 < m + 1 - 1 := by simp [i.2]
      simp only [finSplitEquiv_symm_apply, hi, ↓reduceDIte]
      exact congrArg a (Fin.ext rfl)
    have hlast_idx :
        (finSplitEquiv (m + 1) (m + 1 - 1) (Nat.sub_le (m + 1) 1)).symm (a, b) (Fin.last m) =
          b ⟨0, by omega⟩ := by
      have hnot : ¬ ((Fin.last m : Fin (m + 1)).1 < m + 1 - 1) := by simp
      simp only [finSplitEquiv_symm_apply, hnot, ↓reduceDIte]
      exact congrArg b (Fin.ext (by simp))
    have hb : (fun _ : Fin (m + 1 - (m + 1 - 1)) ↦ b ⟨0, by omega⟩) = b := by
      funext t
      exact congrArg b (Fin.ext (by omega))
    rw [hpref, hlast_idx]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hl := hlast α (b ⟨0, by omega⟩) G.lastRankIdx
    rw [hb] at hl
    exact congrArg (G.prefixMat m (Nat.le_succ m) a α * ·) (hl.trans Matrix.mul_apply)

end CoreAndPrefix

/-! ### 3. Left-orthogonality and TT-SVD orthogonal decompositions -/

section LeftOrthogonal

variable {d n : ℕ}

/-- A tensor train `G : TensorTrain d n` is **left-orthogonal** if every non-terminal core
`G.core k` (`k + 1 < d`) has orthonormal columns (`(G.core k)ᵀ * G.core k = 1`). -/
def IsLeftOrthogonal (G : TensorTrain d n) : Prop :=
  ∀ k : Fin d, k.1 + 1 < d → (G.core k).IsOrthonormalCols

/-- Definitional expansion of `TensorTrain.IsLeftOrthogonal`. -/
theorem isLeftOrthogonal_def (G : TensorTrain d n) :
    G.IsLeftOrthogonal ↔ ∀ k : Fin d, k.1 + 1 < d → (G.core k).IsOrthonormalCols := Iff.rfl

/-- Characterization of `TensorTrain.IsLeftOrthogonal`. -/
@[grind =] theorem isLeftOrthogonal_iff {G : TensorTrain d n} :
    G.IsLeftOrthogonal ↔ ∀ k : Fin d, k.1 + 1 < d → (G.core k).IsOrthonormalCols := Iff.rfl

private lemma isOrthonormalCols_kronecker {m₁ n₁ m₂ n₂ R : Type*}
    [Fintype m₁] [Fintype m₂] [DecidableEq n₁] [DecidableEq n₂] [CommSemiring R]
    {Q₁ : Matrix m₁ n₁ R} {Q₂ : Matrix m₂ n₂ R}
    (h₁ : Q₁.IsOrthonormalCols) (h₂ : Q₂.IsOrthonormalCols) :
    (Q₁ ⊗ₖ Q₂).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at h₁ h₂ ⊢
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  have h1 := congr_fun (congr_fun h₁ a₁) b₁
  have h2 := congr_fun (congr_fun h₂ a₂) b₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h1 h2
  have hfac :
      (∑ x : m₁, ∑ y : m₂, Q₁ x a₁ * Q₂ y a₂ * (Q₁ x b₁ * Q₂ y b₂)) =
        (∑ x : m₁, Q₁ x a₁ * Q₁ x b₁) * (∑ y : m₂, Q₂ y a₂ * Q₂ y b₂) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [hfac, h1, h2]
  by_cases ha : a₁ = b₁ <;> by_cases hb : a₂ = b₂ <;> simp [ha, hb]

private lemma isOrthonormalCols_submatrix_equiv_left {m m' p R : Type*}
    [Fintype m] [Fintype m'] [DecidableEq p] [Semiring R]
    (e : m' ≃ m) {Q : Matrix m p R} (hQ : Q.IsOrthonormalCols) :
    (Q.submatrix e id).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hQ ⊢
  ext a b
  have h := congr_fun (congr_fun hQ a) b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq] at h ⊢
  rw [e.sum_comp (fun j ↦ Q j a * Q j b)]
  exact h

/-- The base prefix matrix `prefixMat 0` always has orthonormal columns. -/
theorem isOrthonormalCols_prefixMat_zero (G : TensorTrain d n) (h₀ : 0 ≤ d) :
    (G.prefixMat 0 h₀).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext a b
  have h0 : G.rank ⟨0, Nat.lt_succ_of_le h₀⟩ = 1 := G.rank_zero
  have hab : a = b := Fin.ext (by have := a.2; have := b.2; omega)
  subst hab
  rw [Matrix.mul_apply, Matrix.one_apply_eq]
  change ∑ _ : Fin 0 → Fin n, (1 : ℝ) * 1 = 1
  simp

/-- **Left-orthogonality of prefix matrices**: if `G` is left-orthogonal, then every prefix matrix
`G.prefixMat k` with `k < d` has orthonormal columns. -/
theorem isOrthonormalCols_prefixMat {G : TensorTrain d n} (hG : G.IsLeftOrthogonal)
    (k : ℕ) (hk : k < d) :
    (G.prefixMat k (Nat.le_of_lt hk)).IsOrthonormalCols := by
  induction k with
  | zero => exact G.isOrthonormalCols_prefixMat_zero (Nat.zero_le d)
  | succ k ih =>
    have hk' : k < d := Nat.lt_of_succ_lt hk
    have hstep : (G.stepMat k (Nat.le_of_lt hk)).IsOrthonormalCols :=
      isOrthonormalCols_submatrix_equiv_left (finPrefixStepEquiv k).symm
        (isOrthonormalCols_kronecker (ih hk') Matrix.isOrthonormalCols_one)
    rw [prefixMat_succ_eq_stepMat_mul]
    exact hstep.mul (hG ⟨k, hk'⟩ hk)

/-- The Kronecker step matrix `G.stepMat k` has orthonormal columns whenever `G.prefixMat k` does
(in particular for every `k + 1 ≤ d` when `G.IsLeftOrthogonal`). -/
theorem isOrthonormalCols_stepMat {G : TensorTrain d n} (hG : G.IsLeftOrthogonal)
    (k : ℕ) (hk : k + 1 ≤ d) :
    (G.stepMat k hk).IsOrthonormalCols :=
  isOrthonormalCols_submatrix_equiv_left (finPrefixStepEquiv k).symm
    (isOrthonormalCols_kronecker (isOrthonormalCols_prefixMat hG k hk) Matrix.isOrthonormalCols_one)

/-- General matrix Frobenius Pythagorean identity: if `Aᵀ * B = 0`, then
`‖A + B‖_F^2 = ‖A‖_F^2 + ‖B‖_F^2`. -/
theorem frobNorm_add_sq_of_transpose_mul_eq_zero {m q : Type*} [Fintype m] [Fintype q]
    {A B : Matrix m q ℝ} (h : Aᵀ * B = 0) :
    frobNorm (A + B) ^ 2 = frobNorm A ^ 2 + frobNorm B ^ 2 := by
  rw [frobNorm_sq_eq_sum_sq, frobNorm_sq_eq_sum_sq, frobNorm_sq_eq_sum_sq]
  have hcross : ∑ i : m, ∑ j : q, A i j * B i j = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := congr_fun (congr_fun h j) j
    rw [Matrix.mul_apply, Matrix.zero_apply] at hj
    exact hj
  have hadd : ∑ i : m, ∑ j : q, ((A + B) i j) ^ 2 =
      ∑ i : m, ∑ j : q, ((A i j) ^ 2 + (B i j) ^ 2 + 2 * (A i j * B i j)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.add_apply]; ring
  rw [hadd]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcross]
  ring

private lemma proj_symm_idemp {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) :
    (U * Uᵀ)ᵀ = U * Uᵀ ∧ (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
  refine ⟨by rw [Matrix.transpose_mul, Matrix.transpose_transpose], ?_⟩
  calc (U * Uᵀ) * (U * Uᵀ)
      = U * (Uᵀ * U) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (1 : Matrix r r ℝ) * Uᵀ := by rw [Matrix.isOrthonormalCols_iff.mp hU]
    _ = U * Uᵀ := by rw [Matrix.mul_one]

/-- **Step Kronecker-projection Frobenius identity**: for any tensor `C : (Fin d → Fin n) → ℝ`
and `k + 1 ≤ d`, the residual of `C^{(k + 1)}` under `Q_k = G.stepProj k` has the same squared
Frobenius norm as the residual of `C^{(k)}` under `P_k = G.prefixProj k`. -/
theorem frobNormSq_stepProj_sub_eq (G : TensorTrain d n) (k : ℕ) (hk : k + 1 ≤ d)
    (C : (Fin d → Fin n) → ℝ) :
    frobNorm (G.stepProj k hk * unfolding (k + 1) hk C - unfolding (k + 1) hk C) ^ 2 =
      frobNorm (G.prefixProj k (Nat.le_of_succ_le hk) *
        unfolding k (Nat.le_of_succ_le hk) C - unfolding k (Nat.le_of_succ_le hk) C) ^ 2 := by
  rw [frobNorm_sq_eq_sum_sq, frobNorm_sq_eq_sum_sq]
  have hentry : ∀ (a : Fin k → Fin n) (x : Fin n) (b : Fin (d - (k + 1)) → Fin n),
      (G.stepProj k hk * unfolding (k + 1) hk C) (finPrefixStepEquiv k (a, x)) b =
        (G.prefixProj k (Nat.le_of_succ_le hk) * unfolding k (Nat.le_of_succ_le hk) C)
          a (finSuffixStepEquiv d k hk (x, b)) := by
    intro a x b
    rw [Matrix.mul_apply, ← (finPrefixStepEquiv k).sum_comp, Fintype.sum_prod_type]
    have hsub : ∀ a' x',
        G.stepProj k hk (finPrefixStepEquiv k (a, x)) (finPrefixStepEquiv k (a', x')) =
          (G.prefixProj k (Nat.le_of_succ_le hk) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
            (a, x) (a', x') := fun a' x' ↦ by
      simpa using congr_fun (congr_fun (G.stepProj_submatrix k hk) (a, x)) (a', x')
    simp_rw [hsub, Matrix.kroneckerMap_apply, Matrix.one_apply, unfolding_succ_prefixStep]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'
      simp [Ne.symm hx']
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [← (finPrefixStepEquiv k).sum_comp, Fintype.sum_prod_type]
  have hrew :
      (∑ a : Fin k → Fin n, ∑ x : Fin n, ∑ b : Fin (d - (k + 1)) → Fin n,
        ((G.stepProj k hk * unfolding (k + 1) hk C - unfolding (k + 1) hk C)
          (finPrefixStepEquiv k (a, x)) b) ^ 2) =
      ∑ a : Fin k → Fin n, ∑ p : Fin n × (Fin (d - (k + 1)) → Fin n),
        ((G.prefixProj k (Nat.le_of_succ_le hk) * unfolding k (Nat.le_of_succ_le hk) C -
          unfolding k (Nat.le_of_succ_le hk) C) a (finSuffixStepEquiv d k hk p)) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.sub_apply, hentry a x b, unfolding_succ_prefixStep]
  rw [hrew]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact (finSuffixStepEquiv d k hk).sum_comp fun c ↦
    ((G.prefixProj k (Nat.le_of_succ_le hk) * unfolding k (Nat.le_of_succ_le hk) C -
      unfolding k (Nat.le_of_succ_le hk) C) a c) ^ 2

/-- **TT-SVD single-step Pythagorean recursion**: for a left-orthogonal tensor train `G`,
any `k + 1 < d`, and any tensor `C : (Fin d → Fin n) → ℝ`,
`‖P_{k+1} C^{(k+1)} - C^{(k+1)}‖_F^2 = ‖P_{k+1} C^{(k+1)} - Q_k C^{(k+1)}‖_F^2 +
‖P_k C^{(k)} - C^{(k)}‖_F^2`. -/
theorem frobNormSq_proj_sub_eq_add {G : TensorTrain d n} (hG : G.IsLeftOrthogonal)
    (k : ℕ) (hk : k + 1 < d) (C : (Fin d → Fin n) → ℝ) :
    frobNorm
        (G.prefixProj (k + 1) (Nat.le_of_lt hk) * unfolding (k + 1) (Nat.le_of_lt hk) C -
          unfolding (k + 1) (Nat.le_of_lt hk) C) ^ 2 =
      frobNorm
        (G.prefixProj (k + 1) (Nat.le_of_lt hk) * unfolding (k + 1) (Nat.le_of_lt hk) C -
          G.stepProj k (Nat.le_of_lt hk) * unfolding (k + 1) (Nat.le_of_lt hk) C) ^ 2 +
      frobNorm
        (G.prefixProj k (Nat.le_of_succ_le (Nat.le_of_lt hk)) *
          unfolding k (Nat.le_of_succ_le (Nat.le_of_lt hk)) C -
          unfolding k (Nat.le_of_succ_le (Nat.le_of_lt hk)) C) ^ 2 := by
  have hk_le : k + 1 ≤ d := Nat.le_of_lt hk
  let P := G.prefixProj (k + 1) hk_le
  let Q := G.stepProj k hk_le
  let M := unfolding (k + 1) hk_le C
  have hQ_orth : (G.stepMat k hk_le).IsOrthonormalCols := isOrthonormalCols_stepMat hG k hk_le
  have hP_orth : (G.prefixMat (k + 1) hk_le).IsOrthonormalCols :=
    isOrthonormalCols_prefixMat hG (k + 1) hk
  have hQ_symm : Qᵀ = Q := (proj_symm_idemp hQ_orth).1
  have hQ_idemp : Q * Q = Q := (proj_symm_idemp hQ_orth).2
  have hP_symm : Pᵀ = P := (proj_symm_idemp hP_orth).1
  have hPQ : P * Q = P := by
    let V := G.stepMat k hk_le
    let W := G.coreAt k hk_le
    have hU : G.prefixMat (k + 1) hk_le = V * W := prefixMat_succ_eq_stepMat_mul G k hk_le
    calc P * Q = (V * W) * (V * W)ᵀ * (V * Vᵀ) := by
          simp only [P, Q, prefixProj_def, stepProj_def, hU, V]
      _ = V * W * Wᵀ * (Vᵀ * V) * Vᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = V * W * Wᵀ * Vᵀ := by rw [Matrix.isOrthonormalCols_iff.mp hQ_orth, Matrix.mul_one]
      _ = P := by simp only [P, prefixProj_def, hU, Matrix.transpose_mul, Matrix.mul_assoc]
  have horth : (P * M - Q * M)ᵀ * (Q * M - M) = 0 := by
    calc (P * M - Q * M)ᵀ * (Q * M - M)
        = (Mᵀ * Pᵀ - Mᵀ * Qᵀ) * (Q * M - M) := by
          rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
      _ = Mᵀ * (P - Q) * (Q * M - M) := by rw [hP_symm, hQ_symm, ← Matrix.mul_sub]
      _ = Mᵀ * ((P * Q - Q * Q) * M - (P - Q) * M) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hPQ, hQ_idemp, sub_self, Matrix.mul_zero]
  have hsplit : P * M - M = (P * M - Q * M) + (Q * M - M) := by abel
  rw [show frobNorm (P * M - M) ^ 2 =
      frobNorm (P * M - Q * M) ^ 2 + frobNorm (Q * M - M) ^ 2 from by
    rw [hsplit]; exact frobNorm_add_sq_of_transpose_mul_eq_zero horth]
  rw [frobNormSq_stepProj_sub_eq G k hk_le C]

/-- **Telescoped TT-SVD orthogonal error decomposition**: for a left-orthogonal tensor train `G`,
any `m < d`, and any tensor `C : (Fin d → Fin n) → ℝ`,
`‖P_m C^{(m)} - C^{(m)}‖_F^2 = ∑_{k < m} ‖P_{k+1} C^{(k+1)} - Q_k C^{(k+1)}‖_F^2`. -/
theorem frobNormSq_prefixProj_sub_eq_sum {G : TensorTrain d n} (hG : G.IsLeftOrthogonal)
    (m : ℕ) (hm : m < d) (C : (Fin d → Fin n) → ℝ) :
    frobNorm (G.prefixProj m (Nat.le_of_lt hm) * unfolding m (Nat.le_of_lt hm) C -
      unfolding m (Nat.le_of_lt hm) C) ^ 2 =
      ∑ k : Fin m,
        frobNorm
          (G.prefixProj (k.1 + 1) (Nat.le_of_lt (Nat.lt_of_le_of_lt k.2 hm)) *
              unfolding (k.1 + 1) (Nat.le_of_lt (Nat.lt_of_le_of_lt k.2 hm)) C -
            G.stepProj k.1 (Nat.le_of_lt (Nat.lt_of_le_of_lt k.2 hm)) *
              unfolding (k.1 + 1) (Nat.le_of_lt (Nat.lt_of_le_of_lt k.2 hm)) C) ^ 2 := by
  induction m with
  | zero => simp [prefixProj_zero]
  | succ m ih =>
    rw [frobNormSq_proj_sub_eq_add hG m hm C, Fin.sum_univ_castSucc, add_comm]
    congr 1; exact ih (Nat.lt_of_succ_lt hm)

/-- **Final-core perturbation Pythagorean decomposition**: if `1 ≤ d`, `G` is left-orthogonal,
and `unfolding (d - 1) _ G.eval = P_{d - 1} * Chat^{(d - 1)}`, then for every target tensor
`Cstar : (Fin d → Fin n) → ℝ`,
`‖Cstar - G.eval‖_F^2 = ‖Cstar^{(d-1)} - P_{d-1} Cstar^{(d-1)}‖_F^2 +
‖P_{d-1} (Cstar^{(d-1)} - Chat^{(d-1)})‖_F^2`. -/
theorem frobNormSq_sub_eval_eq_add {G : TensorTrain d n} (hd : 1 ≤ d) (hG : G.IsLeftOrthogonal)
    (Cstar Chat : (Fin d → Fin n) → ℝ)
    (heval : unfolding (d - 1) (Nat.sub_le d 1) G.eval =
      G.prefixProj (d - 1) (Nat.sub_le d 1) * unfolding (d - 1) (Nat.sub_le d 1) Chat) :
    Matrix.frobeniusNorm (Cstar - G.eval) ^ 2 =
      frobNorm (unfolding (d - 1) (Nat.sub_le d 1) Cstar -
        G.prefixProj (d - 1) (Nat.sub_le d 1) * unfolding (d - 1) (Nat.sub_le d 1) Cstar) ^ 2 +
      frobNorm (G.prefixProj (d - 1) (Nat.sub_le d 1) *
        (unfolding (d - 1) (Nat.sub_le d 1) Cstar -
          unfolding (d - 1) (Nat.sub_le d 1) Chat)) ^ 2 := by
  have hd_lt : d - 1 < d := by omega
  let P := G.prefixProj (d - 1) (Nat.sub_le d 1)
  let X := unfolding (d - 1) (Nat.sub_le d 1) Cstar
  let Y := unfolding (d - 1) (Nat.sub_le d 1) Chat
  have hP_orth : (G.prefixMat (d - 1) (Nat.sub_le d 1)).IsOrthonormalCols :=
    isOrthonormalCols_prefixMat hG (d - 1) hd_lt
  have hP_symm : Pᵀ = P := (proj_symm_idemp hP_orth).1
  have hP_idemp : P * P = P := (proj_symm_idemp hP_orth).2
  have horth : (X - P * X)ᵀ * (P * (X - Y)) = 0 := by
    calc (X - P * X)ᵀ * (P * (X - Y))
        = (Xᵀ - Xᵀ * Pᵀ) * (P * (X - Y)) := by rw [Matrix.transpose_sub, Matrix.transpose_mul]
      _ = Xᵀ * (P - P * P) * (X - Y) := by
          rw [hP_symm]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      _ = 0 := by rw [hP_idemp, sub_self, Matrix.mul_zero, Matrix.zero_mul]
  have hsplit : X - P * Y = (X - P * X) + P * (X - Y) := by rw [Matrix.mul_sub]; abel
  rw [← frobNorm_sq_unfolding (d - 1) (Nat.sub_le d 1), unfolding_sub, heval]
  change frobNorm (X - P * Y) ^ 2 =
    frobNorm (X - P * X) ^ 2 + frobNorm (P * (X - Y)) ^ 2
  rw [hsplit]
  exact frobNorm_add_sq_of_transpose_mul_eq_zero horth

end LeftOrthogonal

/-! ### 4. Concrete `d = 2, n = 2` non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Concrete left-orthogonal rank-1 tensor train on `d = 2, n = 2` with first core column
`(3/5, 4/5)ᵀ` and second core column `(1, 0)ᵀ`. -/
noncomputable def witnessLeftOrthogonalFinTwo : TensorTrain 2 2 where
  rank := fun _ ↦ 1
  rank_zero := rfl
  rank_last := rfl
  core k :=
    if k = 0 then Matrix.of fun p _ ↦ if p.2 = 0 then (3 : ℝ) / 5 else 4 / 5
    else Matrix.of fun p _ ↦ if p.2 = 0 then (1 : ℝ) else 0

/-- `witnessLeftOrthogonalFinTwo` is left-orthogonal. -/
theorem isLeftOrthogonal_witnessLeftOrthogonalFinTwo :
    witnessLeftOrthogonalFinTwo.IsLeftOrthogonal := by
  intro k hk
  have hk0 : k = 0 := Fin.ext (by omega)
  subst hk0
  rw [Matrix.isOrthonormalCols_iff]
  ext a b
  have hab : a = b := Fin.ext (by
    have := a.2; have := b.2; dsimp [witnessLeftOrthogonalFinTwo] at *; omega)
  subst hab
  rw [Matrix.mul_apply, Matrix.one_apply_eq]
  change ∑ j : Fin 1 × Fin 2,
    (if j.2 = 0 then (3 : ℝ) / 5 else 4 / 5) * (if j.2 = 0 then 3 / 5 else 4 / 5) = 1
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two]
  norm_num

/-- `witnessLeftOrthogonalFinTwo` evaluates to `3 / 5 ≠ 0` at `(0, 0)`. -/
theorem eval_witnessLeftOrthogonalFinTwo_ne_zero :
    witnessLeftOrthogonalFinTwo.eval (fun _ ↦ 0) ≠ 0 := by
  simp [eval_def, contractPrefix, witnessLeftOrthogonalFinTwo, lastRankIdx]

/-- Concrete non-left-orthogonal tensor train on `d = 2, n = 2` with identically zero cores. -/
def witnessNonOrthogonalFinTwo : TensorTrain 2 2 where
  rank := fun _ ↦ 1
  rank_zero := rfl
  rank_last := rfl
  core _ := 0

/-- `witnessNonOrthogonalFinTwo` fails to be left-orthogonal. -/
theorem not_isLeftOrthogonal_witnessNonOrthogonalFinTwo :
    ¬ witnessNonOrthogonalFinTwo.IsLeftOrthogonal := by
  intro h
  have h0 := h 0 (by decide)
  have : Nonempty (Fin (witnessNonOrthogonalFinTwo.rank (Fin.succ 0))) :=
    ⟨⟨0, by simp [witnessNonOrthogonalFinTwo]⟩⟩
  exact Matrix.not_isOrthonormalCols_zero h0

end Witnesses

end TensorTrain
