module

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Rank
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Tensor-Train Contractions, Hadamard Products, and Single-Core Frame Projections

Contraction, Hadamard-product, and single-core Galerkin-frame algebra for finite tensor-train
(`TTDecomposition`) representations on multiway arrays `((p : Fin d) → Fin (n p)) → R`:

* Unimodal sum contraction (`modeSumSlice`, `prefixSumMat`, `sumEval`, `sum_eval`) collapsing an
  exponential multi-index sum `∑ i, T.eval i` into a chain of `r_p × r_{p+1}` matrix products;
* Hadamard product of tensor trains (`hadamardRank`, `hadamard`, `eval_hadamard`, `sum_eval_mul`)
  and inner-product contraction `∑ i, T₁.eval i * T₂.eval i`;
* Single-core linear frame matrices (`coreVec`, `frameMatrix`, `eval_eq_frameMatrix_mulVec`) and
  Galerkin variational optimality for alternating linear schemes (`frameMatrix_galerkin_eq`,
  `frameMatrix_galerkin_optimality`).

## Main declarations

* `TensorTrain.TTDecomposition.modeSumSlice`, `TensorTrain.TTDecomposition.prefixSumMat`,
  `TensorTrain.TTDecomposition.sumEval`, `TensorTrain.TTDecomposition.sum_eval`,
  `TensorTrain.TTDecomposition.sum_mul_outerProd`.
* `TensorTrain.TTDecomposition.hadamardRank`, `TensorTrain.TTDecomposition.hadamard`,
  `TensorTrain.TTDecomposition.eval_hadamard`, `TensorTrain.admitsTTWithRanks_mul`,
  `TensorTrain.TTDecomposition.sum_eval_mul`.
* `TensorTrain.TTDecomposition.coreVec`, `TensorTrain.TTDecomposition.frameMatrix`,
  `TensorTrain.TTDecomposition.eval_eq_frameMatrix_mulVec`,
  `TensorTrain.TTDecomposition.frameMatrix_galerkin_eq`,
  `TensorTrain.TTDecomposition.frameMatrix_galerkin_optimality`.
* `TensorTrain.exists_sumEval_rank_two_fin_two`,
  `TensorTrain.exists_rank_two_sumEval_ne_prod_entry_fin_two`.
-/

public section

namespace TensorTrain

open Matrix
open scoped Kronecker

private lemma finProdFinEquiv_symm_zero {a b : ℕ} [NeZero a] [NeZero b] :
    finProdFinEquiv.symm ⟨0, Nat.mul_pos (NeZero.pos a) (NeZero.pos b)⟩ =
      (⟨0, NeZero.pos a⟩, ⟨0, NeZero.pos b⟩) := by
  ext <;> simp [finProdFinEquiv]

namespace TTDecomposition

/-! ### 1. Unimodal slice sums and full multi-index contraction -/

section SumContraction
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}

/-- Sum of lateral slices `∑ s, T.slice p s` across the `p`-th physical mode. -/
def modeSumSlice [AddCommMonoid R] (T : TTDecomposition d n r R) (p : Fin d) :
    Matrix (Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩))
      (Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) R :=
  ∑ s : Fin (n p), T.slice p s

/-- Definitional expansion of `TensorTrain.TTDecomposition.modeSumSlice`. -/
theorem modeSumSlice_def [AddCommMonoid R] (T : TTDecomposition d n r R) (p : Fin d) :
    T.modeSumSlice p = ∑ s : Fin (n p), T.slice p s := by rfl

/-- Entrywise evaluation of `TensorTrain.TTDecomposition.modeSumSlice`. -/
@[simp, grind =] theorem modeSumSlice_apply [AddCommMonoid R] (T : TTDecomposition d n r R)
    (p : Fin d) (α : Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩))
    (β : Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) :
    T.modeSumSlice p α β = ∑ s : Fin (n p), T.cores p α s β := by
  simp [modeSumSlice, Matrix.sum_apply]

/-- Sequential matrix product of unimodal slice sums `∏_{p < k} T.modeSumSlice p`. -/
def prefixSumMat [Semiring R] (T : TTDecomposition d n r R) :
    (k : ℕ) → (hk : k ≤ d) →
      Matrix (Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) R
  | 0, _ => 1
  | k + 1, hk => T.prefixSumMat k (Nat.le_of_succ_le hk) * T.modeSumSlice ⟨k, hk⟩

/-- Base case `k = 0` of `TensorTrain.TTDecomposition.prefixSumMat`. -/
@[simp, grind =] theorem prefixSumMat_zero [Semiring R] (T : TTDecomposition d n r R)
    (h₀ : 0 ≤ d) : T.prefixSumMat 0 h₀ = 1 := by rfl

/-- Inductive step `k + 1` of `TensorTrain.TTDecomposition.prefixSumMat`. -/
@[simp, grind =] theorem prefixSumMat_succ [Semiring R] (T : TTDecomposition d n r R)
    (k : ℕ) (hk : k + 1 ≤ d) :
    T.prefixSumMat (k + 1) hk =
      T.prefixSumMat k (Nat.le_of_succ_le hk) * T.modeSumSlice ⟨k, hk⟩ := by rfl

private def prefixExtend {k : ℕ} (hk : k + 1 ≤ d)
    (u : (q : {q : Fin d // q.1 < k}) → Fin (n q.1)) (s : Fin (n ⟨k, hk⟩))
    (q : {q : Fin d // q.1 < k + 1}) : Fin (n q.1) :=
  if hq : q.1.1 < k then u ⟨q.1, hq⟩
  else
    have hq_eq : q.1 = ⟨k, hk⟩ := Fin.ext (by
      have hq1 : q.1.1 < k + 1 := q.2
      have hqk : k ≤ q.1.1 := Nat.le_of_not_lt hq
      change q.1.1 = k
      omega)
    Fin.cast (congr_arg n hq_eq.symm) s

private def prefixStepEquiv {k : ℕ} (hk : k + 1 ≤ d) :
    (((q : {q : Fin d // q.1 < k}) → Fin (n q.1)) × Fin (n ⟨k, hk⟩)) ≃
      ((q : {q : Fin d // q.1 < k + 1}) → Fin (n q.1)) where
  toFun p := prefixExtend hk p.1 p.2
  invFun v := (fun q ↦ v ⟨q.1, Nat.lt_succ_of_lt q.2⟩, v ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩)
  left_inv := fun ⟨u, s⟩ ↦ Prod.ext
    (funext fun ⟨q, hq⟩ ↦ by simp [prefixExtend, hq])
    (by simp [prefixExtend])
  right_inv v := funext fun ⟨q, hq⟩ ↦ by
    by_cases hqk : q.1 < k
    · simp [prefixExtend, hqk]
    · have hqlt : q.1 < k + 1 := hq
      have hqk' : k ≤ q.1 := Nat.le_of_not_lt hqk
      have hqeq : q = ⟨k, hk⟩ := Fin.ext (by change q.1 = k; omega)
      subst hqeq
      simp [prefixExtend]

/-- Contracting the first `k` physical modes of `T.prefixMat k` equals `T.prefixSumMat k`. -/
theorem sum_prefixMat [Semiring R] (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d)
    (v₀ : (q : {q : Fin d // k ≤ q.1}) → Fin (n q.1)) :
    ∑ u : (q : {q : Fin d // q.1 < k}) → Fin (n q.1),
        T.prefixMat k hk (spliceIdx k u v₀) = T.prefixSumMat k hk := by
  induction k with
  | zero =>
    let _ : Unique ((q : {q : Fin d // q.1 < 0}) → Fin (n q.1)) :=
      ⟨⟨fun q ↦ False.elim (Nat.not_lt_zero _ q.2)⟩, fun u ↦ funext fun q ↦
        False.elim (Nat.not_lt_zero _ q.2)⟩
    rw [Fintype.sum_unique, prefixMat_zero, prefixSumMat_zero]
  | succ k ih =>
    by_cases hn : 0 < n ⟨k, hk⟩
    · let s₀ : Fin (n ⟨k, hk⟩) := ⟨0, hn⟩
      let v₀' : (q : {q : Fin d // k ≤ q.1}) → Fin (n q.1) := fun q ↦
        if hq : q.1.1 = k then
          Fin.cast (congr_arg n (Fin.ext (by change k = q.1.1; exact hq.symm))) s₀
        else v₀ ⟨q.1, by have hqk := q.2; omega⟩
      rw [← (prefixStepEquiv hk).sum_comp, Fintype.sum_prod_type, prefixSumMat_succ]
      have hsplit : ∀ (u : (q : {q : Fin d // q.1 < k}) → Fin (n q.1)) (s : Fin (n ⟨k, hk⟩)),
          T.prefixMat (k + 1) hk (spliceIdx (k + 1) (prefixStepEquiv hk (u, s)) v₀) =
            T.prefixMat k (Nat.le_of_succ_le hk) (spliceIdx k u v₀') * T.slice ⟨k, hk⟩ s := by
        intro u s
        rw [prefixMat_succ]
        congr 1
        · refine T.prefixMat_eq_of_eq_lt k (Nat.le_of_succ_le hk) fun q hq ↦ ?_
          rw [spliceIdx_of_lt _ _ (Nat.lt_succ_of_lt hq), spliceIdx_of_lt _ _ hq]
          simp [prefixStepEquiv, prefixExtend, hq]
        · rw [spliceIdx_of_lt _ _ (Nat.lt_succ_self k)]
          simp [prefixStepEquiv, prefixExtend]
      simp_rw [hsplit, ← Matrix.mul_sum, ← Matrix.sum_mul, ih (Nat.le_of_succ_le hk) v₀']
      rfl
    · have hne : IsEmpty (Fin (n ⟨k, hk⟩)) := ⟨fun s ↦ hn (Fin.pos s)⟩
      have hneU : IsEmpty ((q : {q : Fin d // q.1 < k + 1}) → Fin (n q.1)) :=
        ⟨fun u ↦ hne.false (u ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩)⟩
      have hmode0 : T.modeSumSlice ⟨k, hk⟩ = 0 := by simp [modeSumSlice]
      rw [Fintype.sum_empty, prefixSumMat_succ, hmode0, Matrix.mul_zero]

/-- Total contraction scalar `(T.prefixSumMat d le_rfl) 0 0` computing `∑ i, T.eval i`. -/
def sumEval [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) : R :=
  T.prefixSumMat d le_rfl ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩

/-- Definitional expansion of `TensorTrain.TTDecomposition.sumEval`. -/
theorem sumEval_def [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) :
    T.sumEval =
      T.prefixSumMat d le_rfl ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩ := by rfl

/-- Total multi-index sum of a tensor-train equals its sequential unimodal contraction `T.sumEval`.
-/
theorem sum_eval [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) :
    ∑ i : (p : Fin d) → Fin (n p), T.eval i = T.sumEval := by
  let equivFull : ((q : {q : Fin d // q.1 < d}) → Fin (n q.1)) ≃ ((p : Fin d) → Fin (n p)) :=
    { toFun := fun u p ↦ u ⟨p, p.2⟩
      invFun := fun i q ↦ i q.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let v₀ : (q : {q : Fin d // d ≤ q.1}) → Fin (n q.1) :=
    fun q ↦ False.elim (Nat.not_lt_of_ge q.2 q.1.2)
  have hsum := T.sum_prefixMat d le_rfl v₀
  have hsplice : ∀ u, spliceIdx d u v₀ = equivFull u := fun u ↦ funext fun p ↦ by
    simp [equivFull, p.2]
  simp_rw [hsplice, equivFull.sum_comp] at hsum
  have hentry := congr_fun (congr_fun hsum ⟨0, NeZero.pos (r 0)⟩)
    ⟨0, NeZero.pos (r (Fin.last d))⟩
  rw [Matrix.sum_apply] at hentry
  simpa [eval_def, sumEval_def] using hentry

/-- Modewise scaling of each tensor-train core `p` by a vector `w p : Fin (n p) → R`. -/
def scaleModes [Mul R] (w : (p : Fin d) → Fin (n p) → R)
    (T : TTDecomposition d n r R) : TTDecomposition d n r R where
  cores p α s β := w p s * T.cores p α s β

/-- Core entry formula for `TensorTrain.TTDecomposition.scaleModes`. -/
@[simp, grind =] theorem cores_scaleModes [Mul R] (w : (p : Fin d) → Fin (n p) → R)
    (T : TTDecomposition d n r R) (p : Fin d) (α : Fin (r p.castSucc))
    (s : Fin (n p)) (β : Fin (r p.succ)) :
    (T.scaleModes w).cores p α s β = w p s * T.cores p α s β := by rfl

/-- Evaluating `T.scaleModes w` yields `Matrix.outerProd w i * T.eval i`. -/
theorem eval_scaleModes [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (w : (p : Fin d) → Fin (n p) → R) (T : TTDecomposition d n r R)
    (i : (p : Fin d) → Fin (n p)) :
    (T.scaleModes w).eval i = Matrix.outerProd w i * T.eval i := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ d),
      (T.scaleModes w).prefixMat k hk i =
        (∏ p ∈ Finset.univ.filter (fun p : Fin d ↦ p.1 < k), w p (i p)) •
          T.prefixMat k hk i := by
    intro k hk; induction k with
    | zero =>
      rw [prefixMat_zero, prefixMat_zero]
      have hempty : Finset.univ.filter (fun p : Fin d ↦ p.1 < 0) = ∅ := by ext p; simp
      rw [hempty, Finset.prod_empty, one_smul]
    | succ k ih =>
      have hfilt : Finset.univ.filter (fun p : Fin d ↦ p.1 < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun p : Fin d ↦ p.1 < k)) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨k, hk⟩ : Fin d) ∉ Finset.univ.filter (fun p : Fin d ↦ p.1 < k) := by simp
      have hslice : (T.scaleModes w).slice ⟨k, hk⟩ (i ⟨k, hk⟩) =
          w ⟨k, hk⟩ (i ⟨k, hk⟩) • T.slice ⟨k, hk⟩ (i ⟨k, hk⟩) := by
        ext α β; simp [slice_apply]
      rw [prefixMat_succ, prefixMat_succ, ih (Nat.le_of_succ_le hk), hslice,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hfilt, Finset.prod_insert hnot, mul_comm]
  rw [eval_def, eval_def, hpref d le_rfl, Matrix.smul_apply, smul_eq_mul,
    Matrix.outerProd_apply, show Finset.univ.filter (fun p : Fin d ↦ p.1 < d) = Finset.univ by
      ext p; simp]

/-- Contraction of a tensor train against a rank-one outer product via `scaleModes` and `sumEval`.
-/
theorem sum_mul_outerProd [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (w : (p : Fin d) → Fin (n p) → R) (T : TTDecomposition d n r R) :
    ∑ i : (p : Fin d) → Fin (n p), Matrix.outerProd w i * T.eval i =
      (T.scaleModes w).sumEval := by
  simp_rw [← eval_scaleModes w T]
  exact (T.scaleModes w).sum_eval

end SumContraction

/-! ### 2. Hadamard product and inner-product contraction -/

section Hadamard
variable {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ} {R : Type*}

/-- Bond-rank profile `r₁ k * r₂ k` for the Hadamard product of two tensor trains. -/
abbrev hadamardRank (r₁ r₂ : Fin (d + 1) → ℕ) (k : Fin (d + 1)) : ℕ := r₁ k * r₂ k

/-- Definitional expansion of `TensorTrain.TTDecomposition.hadamardRank`. -/
theorem hadamardRank_def (r₁ r₂ : Fin (d + 1) → ℕ) (k : Fin (d + 1)) :
    hadamardRank r₁ r₂ k = r₁ k * r₂ k := by rfl

/-- Boundary `NeZero` instance for `hadamardRank r₁ r₂ 0`. -/
instance instNeZeroHadamardRankZero [NeZero (r₁ 0)] [NeZero (r₂ 0)] :
    NeZero (hadamardRank r₁ r₂ 0) :=
  ⟨Nat.mul_ne_zero (NeZero.ne (r₁ 0)) (NeZero.ne (r₂ 0))⟩

/-- Boundary `NeZero` instance for `hadamardRank r₁ r₂ (Fin.last d)`. -/
instance instNeZeroHadamardRankLast [NeZero (r₁ (Fin.last d))] [NeZero (r₂ (Fin.last d))] :
    NeZero (hadamardRank r₁ r₂ (Fin.last d)) :=
  ⟨Nat.mul_ne_zero (NeZero.ne (r₁ (Fin.last d))) (NeZero.ne (r₂ (Fin.last d)))⟩

/-- Entrywise (Hadamard) product of two tensor-train decompositions via Kronecker-product slices.
-/
def hadamard [Mul R] (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R) :
    TTDecomposition d n (hadamardRank r₁ r₂) R where
  cores p α s β :=
    T₁.cores p (finProdFinEquiv.symm α).1 s (finProdFinEquiv.symm β).1 *
      T₂.cores p (finProdFinEquiv.symm α).2 s (finProdFinEquiv.symm β).2

/-- Core entry formula for `TensorTrain.TTDecomposition.hadamard`. -/
@[simp, grind =] theorem cores_hadamard [Mul R] (T₁ : TTDecomposition d n r₁ R)
    (T₂ : TTDecomposition d n r₂ R) (p : Fin d) (α : Fin (hadamardRank r₁ r₂ p.castSucc))
    (s : Fin (n p)) (β : Fin (hadamardRank r₁ r₂ p.succ)) :
    (T₁.hadamard T₂).cores p α s β =
      T₁.cores p (finProdFinEquiv.symm α).1 s (finProdFinEquiv.symm β).1 *
        T₂.cores p (finProdFinEquiv.symm α).2 s (finProdFinEquiv.symm β).2 := by rfl

/-- Slice factorization of `T₁.hadamard T₂` as a reindexed Kronecker product of slices. -/
theorem slice_hadamard [Mul R] (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R)
    (p : Fin d) (s : Fin (n p)) :
    (T₁.hadamard T₂).slice p s =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (T₁.slice p s ⊗ₖ T₂.slice p s) := by
  ext α β
  simp [Matrix.reindex_apply, Matrix.kroneckerMap_apply]

/-- Prefix matrix chain of `T₁.hadamard T₂` factors entrywise as `T₁.prefixMat * T₂.prefixMat`.
-/
theorem prefixMat_hadamard [CommSemiring R]
    (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R)
    (k : ℕ) (hk : k ≤ d) (i : (p : Fin d) → Fin (n p))
    (α : Fin (r₁ ⟨0, Nat.zero_lt_succ d⟩)) (γ : Fin (r₂ ⟨0, Nat.zero_lt_succ d⟩))
    (β : Fin (hadamardRank r₁ r₂ ⟨k, Nat.lt_succ_of_le hk⟩)) :
    (T₁.hadamard T₂).prefixMat k hk i (finProdFinEquiv (α, γ)) β =
      T₁.prefixMat k hk i α (finProdFinEquiv.symm β).1 *
        T₂.prefixMat k hk i γ (finProdFinEquiv.symm β).2 := by
  induction k with
  | zero =>
    rw [prefixMat_zero, prefixMat_zero, prefixMat_zero]
    simp only [Matrix.one_apply]
    have hiff : finProdFinEquiv (α, γ) = β ↔
        α = (finProdFinEquiv.symm β).1 ∧ γ = (finProdFinEquiv.symm β).2 := by
      rw [← finProdFinEquiv.eq_symm_apply, Prod.ext_iff]
    by_cases h1 : α = (finProdFinEquiv.symm β).1 <;>
      by_cases h2 : γ = (finProdFinEquiv.symm β).2
    · have h : finProdFinEquiv (α, γ) = β := hiff.mpr ⟨h1, h2⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_left_of_eq_true _ _ (eq_true h2), mul_one]
    · have h : finProdFinEquiv (α, γ) ≠ β := fun hc ↦ h2 (hiff.mp hc).2
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
    · have h : finProdFinEquiv (α, γ) ≠ β := fun hc ↦ h1 (hiff.mp hc).1
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h1),
        zero_mul]
    · have h : finProdFinEquiv (α, γ) ≠ β := fun hc ↦ h1 (hiff.mp hc).1
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h1),
        zero_mul]
  | succ k ih =>
    rw [prefixMat_succ, Matrix.mul_apply,
      ← (finProdFinEquiv (n := r₂ ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩)).sum_comp,
      Fintype.sum_prod_type]
    have hstep : ∀ (a : Fin (r₁ ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩))
        (b : Fin (r₂ ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩)),
        (T₁.hadamard T₂).prefixMat k (Nat.le_of_succ_le hk) i
            (finProdFinEquiv (α, γ)) (finProdFinEquiv (a, b)) *
          (T₁.hadamard T₂).slice ⟨k, hk⟩ (i ⟨k, hk⟩) (finProdFinEquiv (a, b)) β =
        (T₁.prefixMat k (Nat.le_of_succ_le hk) i α a *
          T₁.slice ⟨k, hk⟩ (i ⟨k, hk⟩) a (finProdFinEquiv.symm β).1) *
        (T₂.prefixMat k (Nat.le_of_succ_le hk) i γ b *
          T₂.slice ⟨k, hk⟩ (i ⟨k, hk⟩) b (finProdFinEquiv.symm β).2) := by
      intro a b
      rw [ih (Nat.le_of_succ_le hk) (finProdFinEquiv (a, b)), Equiv.symm_apply_apply]
      simp only [slice_apply, cores_hadamard, Equiv.symm_apply_apply]
      ring
    simp_rw [hstep, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [prefixMat_succ (T := T₁), Matrix.mul_apply, prefixMat_succ (T := T₂), Matrix.mul_apply]

/-- Evaluating the Hadamard product `T₁.hadamard T₂` yields `T₁.eval i * T₂.eval i`. -/
theorem eval_hadamard [CommSemiring R] [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))]
    [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d))]
    (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R)
    (i : (p : Fin d) → Fin (n p)) :
    (T₁.hadamard T₂).eval i = T₁.eval i * T₂.eval i := by
  rw [eval_def, eval_def, eval_def]
  have h := prefixMat_hadamard T₁ T₂ d le_rfl i ⟨0, NeZero.pos (r₁ 0)⟩ ⟨0, NeZero.pos (r₂ 0)⟩
    ⟨0, NeZero.pos (hadamardRank r₁ r₂ (Fin.last d))⟩
  have h0 : (finProdFinEquiv (⟨0, NeZero.pos (r₁ 0)⟩, ⟨0, NeZero.pos (r₂ 0)⟩) :
      Fin (hadamardRank r₁ r₂ ⟨0, Nat.zero_lt_succ d⟩)) =
      ⟨0, NeZero.pos (hadamardRank r₁ r₂ 0)⟩ := by
    rfl
  have h1 : (finProdFinEquiv.symm (⟨0, NeZero.pos (hadamardRank r₁ r₂ (Fin.last d))⟩ :
      Fin (hadamardRank r₁ r₂ ⟨d, Nat.lt_succ_self d⟩))).1 =
      ⟨0, NeZero.pos (r₁ (Fin.last d))⟩ := by
    ext; simp [finProdFinEquiv, Fin.divNat]
  have h2 : (finProdFinEquiv.symm (⟨0, NeZero.pos (hadamardRank r₁ r₂ (Fin.last d))⟩ :
      Fin (hadamardRank r₁ r₂ ⟨d, Nat.lt_succ_self d⟩))).2 =
      ⟨0, NeZero.pos (r₂ (Fin.last d))⟩ := by
    ext; simp [finProdFinEquiv, Fin.modNat]
  rw [← h0, h, h1, h2]

/-- Inner product of two tensor trains computed via contraction of their Hadamard product. -/
theorem sum_eval_mul [CommSemiring R] [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))]
    [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d))]
    (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R) :
    ∑ i : (p : Fin d) → Fin (n p), T₁.eval i * T₂.eval i = (T₁.hadamard T₂).sumEval := by
  simp_rw [← eval_hadamard T₁ T₂]
  exact (T₁.hadamard T₂).sum_eval

end Hadamard

end TTDecomposition

/-- Entrywise multiplication preserves `TensorTrain.AdmitsTTWithRanks` with product bond ranks. -/
theorem admitsTTWithRanks_mul {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ} {R : Type*}
    [CommSemiring R] {X₁ X₂ : ((p : Fin d) → Fin (n p)) → R}
    (hX₁ : AdmitsTTWithRanks r₁ X₁) (hX₂ : AdmitsTTWithRanks r₂ X₂) :
    AdmitsTTWithRanks (TTDecomposition.hadamardRank r₁ r₂) (fun i ↦ X₁ i * X₂ i) := by
  obtain ⟨hr10, hr1d, T₁, hT₁⟩ := (admitsTTWithRanks_def r₁ X₁).mp hX₁
  obtain ⟨hr20, hr2d, T₂, hT₂⟩ := (admitsTTWithRanks_def r₂ X₂).mp hX₂
  have : NeZero (r₁ 0) := ⟨by omega⟩
  have : NeZero (r₁ (Fin.last d)) := ⟨by omega⟩
  have : NeZero (r₂ 0) := ⟨by omega⟩
  have : NeZero (r₂ (Fin.last d)) := ⟨by omega⟩
  have hr0 : TTDecomposition.hadamardRank r₁ r₂ 0 = 1 := by
    simp [TTDecomposition.hadamardRank, hr10, hr20]
  have hrd : TTDecomposition.hadamardRank r₁ r₂ (Fin.last d) = 1 := by
    simp [TTDecomposition.hadamardRank, hr1d, hr2d]
  refine (admitsTTWithRanks_def _ _).mpr ⟨hr0, hrd, T₁.hadamard T₂, fun i ↦ ?_⟩
  have he := TTDecomposition.eval_hadamard T₁ T₂ i
  have he1 : T₁.eval i = X₁ i := by simpa [TTDecomposition.eval_def] using hT₁ i
  have he2 : T₂.eval i = X₂ i := by simpa [TTDecomposition.eval_def] using hT₂ i
  rw [← TTDecomposition.eval_def, he, he1, he2]

namespace TTDecomposition

/-! ### 3. Single-core frame matrix and Galerkin variational projection -/

section FrameMatrix
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}

/-- Vectorization `vec(G_p)` of the `p`-th tensor-train core `T.cores p`. -/
def coreVec (T : TTDecomposition d n r R) (p : Fin d) :
    (Fin (r p.castSucc) × Fin (n p) × Fin (r p.succ)) → R :=
  fun x ↦ T.cores p x.1 x.2.1 x.2.2

/-- Definitional expansion of `TensorTrain.TTDecomposition.coreVec`. -/
theorem coreVec_def (T : TTDecomposition d n r R) (p : Fin d) :
    T.coreVec p = fun x ↦ T.cores p x.1 x.2.1 x.2.2 := by rfl

/-- Entrywise evaluation of `TensorTrain.TTDecomposition.coreVec`. -/
@[simp, grind =] theorem coreVec_apply (T : TTDecomposition d n r R) (p : Fin d)
    (α : Fin (r p.castSucc)) (s : Fin (n p)) (β : Fin (r p.succ)) :
    T.coreVec p (α, s, β) = T.cores p α s β := by rfl

/-- Single-core tensor-train frame matrix `P_{≠ p}` expressing `T.eval` linearly in `T.coreVec p`.
-/
def frameMatrix [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (p : Fin d) :
    Matrix ((q : Fin d) → Fin (n q)) (Fin (r p.castSucc) × Fin (n p) × Fin (r p.succ)) R :=
  Matrix.of fun i x ↦
    if i p = x.2.1 then
      T.prefixMat p.1 p.2.le i ⟨0, NeZero.pos (r 0)⟩ x.1 *
        T.suffixMat (p.1 + 1) p.2 i x.2.2 ⟨0, NeZero.pos (r (Fin.last d))⟩
    else 0

/-- Definitional expansion of `TensorTrain.TTDecomposition.frameMatrix`. -/
theorem frameMatrix_def [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (p : Fin d) :
    T.frameMatrix p = Matrix.of fun i x ↦
      if i p = x.2.1 then
        T.prefixMat p.1 p.2.le i ⟨0, NeZero.pos (r 0)⟩ x.1 *
          T.suffixMat (p.1 + 1) p.2 i x.2.2 ⟨0, NeZero.pos (r (Fin.last d))⟩
      else 0 := by rfl

/-- Entrywise evaluation of `TensorTrain.TTDecomposition.frameMatrix`. -/
@[simp, grind =] theorem frameMatrix_apply [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (p : Fin d) (i : (q : Fin d) → Fin (n q))
    (α : Fin (r p.castSucc)) (s : Fin (n p)) (β : Fin (r p.succ)) :
    T.frameMatrix p i (α, s, β) =
      if i p = s then
        T.prefixMat p.1 p.2.le i ⟨0, NeZero.pos (r 0)⟩ α *
          T.suffixMat (p.1 + 1) p.2 i β ⟨0, NeZero.pos (r (Fin.last d))⟩
      else 0 := by rfl

/-- Fundamental single-core linear parameterization `T.eval = (T.frameMatrix p) *ᵥ (T.coreVec p)`.
-/
theorem eval_eq_frameMatrix_mulVec [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (p : Fin d) :
    T.eval = (T.frameMatrix p) *ᵥ (T.coreVec p) := by
  ext i
  rw [T.eval_eq_sum_prefix_slice_suffix p i, Matrix.mulVec, dotProduct]
  simp only [Fintype.sum_prod_type, frameMatrix_apply, coreVec_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.sum_eq_single (i p) (fun s _ hsi ↦ by simp [Ne.symm hsi]) (by simp)]
  simp only [↓reduceIte]; ring

/-- Galerkin projection of `A *ᵥ (P *ᵥ v) = f` onto `range (T.frameMatrix p)`. -/
theorem frameMatrix_galerkin_eq [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (p : Fin d)
    (A : Matrix ((q : Fin d) → Fin (n q)) ((q : Fin d) → Fin (n q)) R)
    (v : (Fin (r p.castSucc) × Fin (n p) × Fin (r p.succ)) → R)
    (f : ((q : Fin d) → Fin (n q)) → R)
    (hsol : A *ᵥ ((T.frameMatrix p) *ᵥ v) = f) :
    ((T.frameMatrix p)ᵀ * A * T.frameMatrix p) *ᵥ v = (T.frameMatrix p)ᵀ *ᵥ f := by
  calc ((T.frameMatrix p)ᵀ * A * T.frameMatrix p) *ᵥ v
      = (T.frameMatrix p)ᵀ *ᵥ (A *ᵥ ((T.frameMatrix p) *ᵥ v)) := by
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (T.frameMatrix p)ᵀ *ᵥ f := by rw [hsol]

/-- Variational optimality of the local Galerkin system for symmetric positive semidefinite `A`:
a local core vector `v` solves `((Pᵀ * A * P) *ᵥ v = Pᵀ *ᵥ f)` if and only if `P *ᵥ v` minimizes
the quadratic energy `q(u) = u ⬝ᵥ (A *ᵥ u) - 2 * (u ⬝ᵥ f)` over `range P`. -/
theorem frameMatrix_galerkin_optimality [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r ℝ) (p : Fin d)
    (A : Matrix ((q : Fin d) → Fin (n q)) ((q : Fin d) → Fin (n q)) ℝ)
    (hAsym : Aᵀ = A) (hApsd : ∀ u, 0 ≤ u ⬝ᵥ (A *ᵥ u))
    (f : ((q : Fin d) → Fin (n q)) → ℝ)
    (v : (Fin (r p.castSucc) × Fin (n p) × Fin (r p.succ)) → ℝ) :
    ((T.frameMatrix p)ᵀ * A * T.frameMatrix p) *ᵥ v = (T.frameMatrix p)ᵀ *ᵥ f ↔
      ∀ w : (Fin (r p.castSucc) × Fin (n p) × Fin (r p.succ)) → ℝ,
        ((T.frameMatrix p) *ᵥ v) ⬝ᵥ (A *ᵥ ((T.frameMatrix p) *ᵥ v)) -
            2 * (((T.frameMatrix p) *ᵥ v) ⬝ᵥ f) ≤
          ((T.frameMatrix p) *ᵥ w) ⬝ᵥ (A *ᵥ ((T.frameMatrix p) *ᵥ w)) -
            2 * (((T.frameMatrix p) *ᵥ w) ⬝ᵥ f) := by
  let P := T.frameMatrix p
  have hsym : ∀ x y, x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := fun x y ↦ by
    calc x ⬝ᵥ (A *ᵥ y) = (x ᵥ* A) ⬝ᵥ y := Matrix.dotProduct_mulVec x A y
      _ = (Aᵀ *ᵥ x) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
      _ = y ⬝ᵥ (A *ᵥ x) := by rw [hAsym, dotProduct_comm]
  have hquad : ∀ u w,
      (P *ᵥ (u + w)) ⬝ᵥ (A *ᵥ (P *ᵥ (u + w))) - 2 * ((P *ᵥ (u + w)) ⬝ᵥ f) -
        ((P *ᵥ u) ⬝ᵥ (A *ᵥ (P *ᵥ u)) - 2 * ((P *ᵥ u) ⬝ᵥ f)) =
      (P *ᵥ w) ⬝ᵥ (A *ᵥ (P *ᵥ w)) +
        2 * (w ⬝ᵥ ((Pᵀ * A * P) *ᵥ u - Pᵀ *ᵥ f)) := fun u w ↦ by
    have hdot : w ⬝ᵥ ((Pᵀ * A * P) *ᵥ u - Pᵀ *ᵥ f) =
        (P *ᵥ w) ⬝ᵥ (A *ᵥ (P *ᵥ u)) - (P *ᵥ w) ⬝ᵥ f := by
      have h1 : w ⬝ᵥ (Pᵀ *ᵥ f) = (P *ᵥ w) ⬝ᵥ f := by
        calc w ⬝ᵥ (Pᵀ *ᵥ f) = (w ᵥ* Pᵀ) ⬝ᵥ f := Matrix.dotProduct_mulVec w Pᵀ f
          _ = (P *ᵥ w) ⬝ᵥ f := by rw [Matrix.vecMul_transpose]
      have h2 : w ⬝ᵥ ((Pᵀ * A * P) *ᵥ u) = (P *ᵥ w) ⬝ᵥ (A *ᵥ (P *ᵥ u)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
      rw [dotProduct_sub, h1, h2]
    rw [hdot]
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hsym (P *ᵥ w) (P *ᵥ u)]
    ring
  constructor
  · intro hgal w
    have hdiff := hquad v (w - v)
    rw [add_sub_cancel, hgal, sub_self, dotProduct_zero, mul_zero, add_zero] at hdiff
    have hnn := hApsd (P *ᵥ (w - v))
    linarith
  · intro hmin
    have hlin : ∀ w, 0 ≤ 2 * (w ⬝ᵥ ((Pᵀ * A * P) *ᵥ v - Pᵀ *ᵥ f)) := by
      intro w
      by_contra hlt
      push Not at hlt
      set g := (Pᵀ * A * P) *ᵥ v - Pᵀ *ᵥ f
      have hwg : w ⬝ᵥ g < 0 := by linarith
      set a := (P *ᵥ w) ⬝ᵥ (A *ᵥ (P *ᵥ w))
      have ha : 0 ≤ a := hApsd (P *ᵥ w)
      by_cases ha0 : a = 0
      · have h1 := hmin (v + w)
        have h2 := hquad v w
        rw [show a = (P *ᵥ w) ⬝ᵥ (A *ᵥ (P *ᵥ w)) from rfl] at ha0
        linarith
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        set t : ℝ := -(w ⬝ᵥ g) / a
        have ht : 0 < t := div_pos (neg_pos.mpr hwg) hapos
        have h1 := hmin (v + t • w)
        have h2 := hquad v (t • w)
        have hscale1 : (P *ᵥ (t • w)) ⬝ᵥ (A *ᵥ (P *ᵥ (t • w))) = t ^ 2 * a := by
          simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, a]
          ring
        have hscale2 : (t • w) ⬝ᵥ g = t * (w ⬝ᵥ g) := by
          simp [smul_dotProduct, smul_eq_mul]
        have heq : t ^ 2 * a + 2 * (t * (w ⬝ᵥ g)) = -((w ⬝ᵥ g) ^ 2 / a) := by
          dsimp [t]; field_simp [ha0]; ring
        have hneg : -((w ⬝ᵥ g) ^ 2 / a) < 0 :=
          neg_neg_of_pos (div_pos (sq_pos_of_neg hwg) hapos)
        linarith
    ext x
    have hp := hlin (Pi.single x 1)
    have hm := hlin (Pi.single x (-1))
    simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, neg_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hp hm
    have hx0 : ((Pᵀ * A * P) *ᵥ v - Pᵀ *ᵥ f) x = 0 := by linarith
    exact sub_eq_zero.mp hx0

end FrameMatrix

end TTDecomposition

/-! ### 4. Non-vacuity and sharpness witnesses -/

private def witnessRankTwoProfile (k : Fin 3) : ℕ :=
  if k.1 = 0 ∨ k.1 = 2 then 1 else 2

private instance : NeZero (witnessRankTwoProfile 0) := ⟨by simp [witnessRankTwoProfile]⟩

private instance : NeZero (witnessRankTwoProfile (Fin.last 2)) :=
  ⟨by simp [witnessRankTwoProfile]⟩

private instance (k : Fin 3) : NeZero (witnessRankTwoProfile k) :=
  ⟨by fin_cases k <;> simp [witnessRankTwoProfile]⟩

private def witnessRankTwoTT : TTDecomposition 2 (fun _ ↦ 2) witnessRankTwoProfile ℝ where
  cores p α s β :=
    if p.1 = 0 then
      if s.1 = 0 then (if β.1 = 0 then 1 else 0) else (if β.1 = 0 then 1 else 2)
    else
      if s.1 = 0 then (if α.1 = 0 then 1 else 1) else (if α.1 = 0 then 2 else 1)

private def finTwoFunEquiv (α : Type*) : (Fin 2 → α) ≃ α × α where
  toFun f := (f 0, f 1)
  invFun p := Fin.cons p.1 (Fin.cons p.2 finZeroElim)
  left_inv f := funext fun k ↦ by fin_cases k <;> rfl
  right_inv _ := rfl

private lemma sum_finTwo_fun {R : Type*} [AddCommMonoid R] (f : (Fin 2 → Fin 2) → R) :
    ∑ i : Fin 2 → Fin 2, f i =
      f (Fin.cons 0 (Fin.cons 0 finZeroElim)) +
      f (Fin.cons 0 (Fin.cons 1 finZeroElim)) +
      f (Fin.cons 1 (Fin.cons 0 finZeroElim)) +
      f (Fin.cons 1 (Fin.cons 1 finZeroElim)) := by
  rw [← (finTwoFunEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [finTwoFunEquiv]
  abel

private lemma witnessRankTwoTT_eval (a b : Fin 2) :
    witnessRankTwoTT.eval (Fin.cons a (Fin.cons b finZeroElim)) =
      ∑ γ : Fin 2,
        witnessRankTwoTT.cores 0 ⟨0, by decide⟩ a γ *
          witnessRankTwoTT.cores 1 γ b ⟨0, by decide⟩ := by
  rw [TTDecomposition.eval_def, TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
    TTDecomposition.prefixMat_zero, Matrix.one_mul, Matrix.mul_apply]
  refine Fintype.sum_equiv (finCongr (show witnessRankTwoProfile 1 = 2 from rfl)) _ _ fun γ ↦ ?_
  simp only [TTDecomposition.slice_apply, finCongr_apply]
  rfl

/-- Positive non-vacuity witness: a genuine rank-2 TT decomposition on `(Fin 2 → Fin 2) → ℝ`
verifying `sumEval`, `sum_eval_mul` (Hadamard inner product), and `eval_eq_frameMatrix_mulVec`. -/
theorem exists_sumEval_rank_two_fin_two :
    ∃ (r : Fin 3 → ℕ) (_ : NeZero (r 0)) (_ : NeZero (r (Fin.last 2)))
      (T : TTDecomposition 2 (fun _ ↦ 2) r ℝ),
      r 1 = 2 ∧ T.eval ≠ 0 ∧ T.sumEval = 10 ∧ (T.hadamard T).sumEval = 30 ∧
      T.eval = (T.frameMatrix 0) *ᵥ (T.coreVec 0) := by
  refine ⟨witnessRankTwoProfile, inferInstance, inferInstance, witnessRankTwoTT, rfl, ?_, ?_, ?_,
    witnessRankTwoTT.eval_eq_frameMatrix_mulVec 0⟩
  · intro h
    have h0 := congr_fun h (Fin.cons 0 (Fin.cons 0 finZeroElim))
    rw [witnessRankTwoTT_eval, Fin.sum_univ_two] at h0
    simp only [witnessRankTwoTT] at h0
    norm_num at h0
  · rw [← witnessRankTwoTT.sum_eval, sum_finTwo_fun,
      witnessRankTwoTT_eval, witnessRankTwoTT_eval, witnessRankTwoTT_eval, witnessRankTwoTT_eval]
    simp only [Fin.sum_univ_two, witnessRankTwoTT]
    norm_num
  · rw [← TTDecomposition.sum_eval_mul, sum_finTwo_fun,
      witnessRankTwoTT_eval, witnessRankTwoTT_eval, witnessRankTwoTT_eval, witnessRankTwoTT_eval]
    simp only [Fin.sum_univ_two, witnessRankTwoTT]
    norm_num

/-- Negative sharpness witness: for a rank-2 tensor train, contracting only the `(0, 0)` slice
entries (`(modeSumSlice 0 0 0) * (modeSumSlice 1 0 0)`) disagrees with the true sum `sumEval`.
-/
theorem exists_rank_two_sumEval_ne_prod_entry_fin_two :
    ∃ (r : Fin 3 → ℕ) (_ : ∀ k, NeZero (r k))
      (T : TTDecomposition 2 (fun _ ↦ 2) r ℝ),
      r 1 = 2 ∧ T.sumEval ≠
        T.modeSumSlice 0 ⟨0, NeZero.pos _⟩ ⟨0, NeZero.pos _⟩ *
          T.modeSumSlice 1 ⟨0, NeZero.pos _⟩ ⟨0, NeZero.pos _⟩ := by
  refine ⟨witnessRankTwoProfile, inferInstance, witnessRankTwoTT, rfl, ?_⟩
  rw [← witnessRankTwoTT.sum_eval, sum_finTwo_fun,
    witnessRankTwoTT_eval, witnessRankTwoTT_eval, witnessRankTwoTT_eval, witnessRankTwoTT_eval]
  simp only [TTDecomposition.modeSumSlice_apply, Fin.sum_univ_two, witnessRankTwoTT]
  norm_num

end TensorTrain
