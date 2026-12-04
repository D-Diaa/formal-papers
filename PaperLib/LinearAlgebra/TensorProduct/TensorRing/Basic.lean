module

public import PaperLib.LinearAlgebra.TensorProduct.TensorTrain
public import PaperLib.LinearAlgebra.TensorProduct.Rank

/-!
# Tensor Ring Decompositions, Cyclic Trace Representation, and Polyadic Embeddings

This module develops general order-`d` Tensor Ring (TR) decompositions, cyclic matrix-product
trace representations, constructive rank-`R_terms` canonical polyadic (CPD) embeddings into TR,
Tensor-Train (TT), and diagonal Tucker / MLSVD formats, polyadic outer-product expansions, and
explicit nontrivial `2 × 2 × 2` TR witnesses inside `namespace PaperLib.Matrix`.

## Main declarations

* `PaperLib.Matrix.TRCore`, `PaperLib.Matrix.TRCore.nextIdx`, `PaperLib.Matrix.trReconstruct`,
  `PaperLib.Matrix.trCoreSlice`: order-`d` Tensor Ring core families `TRCore R n r` with cyclic
  bond dimensions `r : Fin d → ℕ`, cyclic neighbor index `nextIdx`, trace-sum reconstruction
  `trReconstruct`, and mode slices `trCoreSlice`.
* `PaperLib.Matrix.trChainPrefix`, `PaperLib.Matrix.trReconstruct_eq_trace`: sequential
  matrix-product prefix along the ring and cyclic matrix-product trace representation of
  `trReconstruct` for `0 < d`.
* `PaperLib.Matrix.trCoreOfCPD`, `PaperLib.Matrix.trReconstruct_trCoreOfCPD`,
  `PaperLib.Matrix.trCoreOfCPD_nonneg`, `PaperLib.Matrix.ttCoreOfCPD`,
  `PaperLib.Matrix.ttReconstruct_ttCoreOfCPD`, `PaperLib.Matrix.ttCoreOfCPD_nonneg`,
  `PaperLib.Matrix.tuckerDiagOfCPD`, `PaperLib.Matrix.tuckerDiagOfCPD_eval`,
  `PaperLib.Matrix.tuckerDiagOfCPD_core_nonneg`, `PaperLib.Matrix.tuckerDiagOfCPD_factors_nonneg`:
  constructive embeddings of rank-`R_terms` CPD factor matrices into TR cores of bond ranks
  `R_terms`, TT cores of boundary-1 interior-`R_terms` ranks, and diagonal Tucker decompositions
  of multilinear ranks `R_terms`, preserving nonnegativity.
* `PaperLib.Matrix.exists_mlsvd_of_cpd`, `PaperLib.Matrix.exists_minRank_mlsvd_of_cpd`:
  constructive orthogonal Tucker (MLSVD) decompositions of multilinear ranks `(A k).rank` and
  `min (n k) R_terms` matching a rank-`R_terms` CPD.
* `PaperLib.Matrix.tuckerDecomp_eval_eq_sum_outerProd`,
  `PaperLib.Matrix.ttReconstruct_eq_sum_outerProd`,
  `PaperLib.Matrix.trReconstruct_eq_sum_outerProd`: polyadic outer-product sum expansions for
  Tucker, TT, and TR decompositions.
* `PaperLib.Matrix.trWitness222`, `PaperLib.Matrix.exists_trReconstruct_ne_zero`: explicit
  nontrivial `2 × 2 × 2` TR core witness with rank-2 cyclic bonds and nonzero reconstructed tensor.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Order-`d` Tensor Ring cores and cyclic trace representation -/

section TRCoreDefs

variable {R : Type*} {d : ℕ} {n r : Fin d → ℕ}

/-- A `d`-mode Tensor Ring (TR) core family with mode dimensions `n : Fin d → ℕ` and cyclic bond
ranks `r : Fin d → ℕ`, where core `k` has shape `r k × n k × r ((k + 1) mod d)`. -/
@[ext]
structure TRCore (R : Type*) {d : ℕ} (n r : Fin d → ℕ) where
  /-- The `k`-th third-order TR-core of shape `r k × n k × r ((k + 1) mod d)`. -/
  core : (k : Fin d) → Fin (r k) → Fin (n k) →
    Fin (r ⟨(k.1 + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)⟩) → R

/-- Cyclic successor mode index `(k + 1) mod d` on `Fin d`. -/
@[expose, reducible] def TRCore.nextIdx {d : ℕ} (k : Fin d) : Fin d :=
  ⟨(k.1 + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)⟩

/-- Definitional expansion of `PaperLib.Matrix.TRCore.nextIdx`. -/
theorem TRCore.nextIdx_def {d : ℕ} (k : Fin d) :
    TRCore.nextIdx k = ⟨(k.1 + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)⟩ := rfl

/-- Underlying natural-number index `(k.1 + 1) % d` of `PaperLib.Matrix.TRCore.nextIdx k`. -/
@[simp, grind =] theorem TRCore.nextIdx_val {d : ℕ} (k : Fin d) :
    (TRCore.nextIdx k : ℕ) = (k.1 + 1) % d := rfl

/-- Explicit cyclic rank-sum Tensor Ring reconstruction:
`trReconstruct T I = ∑ α, ∏ k : Fin d, T.core k (α k) (I k) (α (TRCore.nextIdx k))`. -/
def trReconstruct [CommSemiring R] (T : TRCore R n r) (I : (k : Fin d) → Fin (n k)) : R :=
  ∑ α : (k : Fin d) → Fin (r k),
    ∏ k : Fin d, T.core k (α k) (I k) (α (TRCore.nextIdx k))

/-- Definitional expansion of `PaperLib.Matrix.trReconstruct`. -/
theorem trReconstruct_def [CommSemiring R] (T : TRCore R n r) (I : (k : Fin d) → Fin (n k)) :
    trReconstruct T I = ∑ α : (k : Fin d) → Fin (r k),
      ∏ k : Fin d, T.core k (α k) (I k) (α (TRCore.nextIdx k)) := by rfl

/-- Coordinate evaluation of `PaperLib.Matrix.trReconstruct T I`. -/
@[simp, grind =] theorem trReconstruct_apply [CommSemiring R] (T : TRCore R n r)
    (I : (k : Fin d) → Fin (n k)) :
    trReconstruct T I = ∑ α : (k : Fin d) → Fin (r k),
      ∏ k : Fin d, T.core k (α k) (I k) (α (TRCore.nextIdx k)) := by rfl

/-- Lateral `r k × r (nextIdx k)` matrix slice `G^{(k)}(i)` of a TR-core at physical index `i`. -/
def trCoreSlice (T : TRCore R n r) (k : Fin d) (i : Fin (n k)) :
    Matrix (Fin (r k)) (Fin (r (TRCore.nextIdx k))) R :=
  Matrix.of fun a b ↦ T.core k a i b

/-- Definitional expansion of `PaperLib.Matrix.trCoreSlice`. -/
theorem trCoreSlice_def (T : TRCore R n r) (k : Fin d) (i : Fin (n k)) :
    trCoreSlice T k i = Matrix.of fun a b ↦ T.core k a i b := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.trCoreSlice T k i`. -/
@[simp, grind =] theorem trCoreSlice_apply (T : TRCore R n r) (k : Fin d) (i : Fin (n k))
    (a : Fin (r k)) (b : Fin (r (TRCore.nextIdx k))) :
    trCoreSlice T k i a b = T.core k a i b := by rfl

end TRCoreDefs

section CyclicTrace

variable {R : Type*} {d : ℕ} {n r : Fin d → ℕ}

/-- Sequential matrix-product prefix `∏_{j < m} G^{(j)}(I_j)` along a Tensor Ring of order
`d > 0` for `m ≤ d`. -/
def trChainPrefix [Semiring R] (T : TRCore R n r) (hd : 0 < d)
    (I : (k : Fin d) → Fin (n k)) : (m : ℕ) → m ≤ d →
    Matrix (Fin (r ⟨0, hd⟩)) (Fin (r ⟨m % d, Nat.mod_lt m hd⟩)) R
  | 0, _ => (1 : Matrix (Fin (r ⟨0, hd⟩)) (Fin (r ⟨0, hd⟩)) R).submatrix id
      (Fin.cast (congrArg r (Fin.ext (Nat.zero_mod d).symm)))
  | m + 1, hm =>
      (trChainPrefix T hd I m (Nat.le_of_succ_le hm)).submatrix id
        (Fin.cast (congrArg r (Fin.ext (Nat.mod_eq_of_lt hm).symm))) *
      trCoreSlice T ⟨m, hm⟩ (I ⟨m, hm⟩)

/-- Base case `m = 0` of `PaperLib.Matrix.trChainPrefix`. -/
@[simp, grind =] theorem trChainPrefix_zero [Semiring R] (T : TRCore R n r) (hd : 0 < d)
    (I : (k : Fin d) → Fin (n k)) (h₀ : 0 ≤ d) :
    trChainPrefix T hd I 0 h₀ =
      (1 : Matrix (Fin (r ⟨0, hd⟩)) (Fin (r ⟨0, hd⟩)) R).submatrix id
        (Fin.cast (congrArg r (Fin.ext (Nat.zero_mod d).symm))) := by rfl

/-- Step equation `m + 1` of `PaperLib.Matrix.trChainPrefix`. -/
@[simp, grind =] theorem trChainPrefix_succ [Semiring R] (T : TRCore R n r) (hd : 0 < d)
    (I : (k : Fin d) → Fin (n k)) (m : ℕ) (hm : m + 1 ≤ d) :
    trChainPrefix T hd I (m + 1) hm =
      (trChainPrefix T hd I m (Nat.le_of_succ_le hm)).submatrix id
        (Fin.cast (congrArg r (Fin.ext (Nat.mod_eq_of_lt hm).symm))) *
      trCoreSlice T ⟨m, hm⟩ (I ⟨m, hm⟩) := by rfl

private lemma fin_dep_val_eq' {α : Type*} {m : α → ℕ} {a b : α} (f : (x : α) → Fin (m x))
    (h : a = b) : (f a : ℕ) = f b := by subst h; rfl

private def trPrefixCoreFactor {k : ℕ} {n r : Fin (k + 1) → ℕ}
    (T : TRCore R n r) (I : (j : Fin (k + 1)) → Fin (n j)) (m : ℕ) (hm : m + 1 ≤ k + 1)
    (a₀ : Fin (r ⟨0, Nat.zero_lt_succ k⟩))
    (α : (j : Fin m) → Fin (r ⟨j.1 + 1, by omega⟩))
    (a_m : Fin (r ⟨(m + 1) % (k + 1), Nat.mod_lt (m + 1) (Nat.zero_lt_succ k)⟩))
    (j : Fin (m + 1)) : R :=
  T.core ⟨j.1, by omega⟩
    (if hj : j.1 = 0 then Fin.cast (congrArg r (Fin.ext (by simp [hj]))) a₀
      else Fin.cast (congrArg r (Fin.ext (by dsimp; omega))) (α ⟨j.1 - 1, by omega⟩))
    (I ⟨j.1, by omega⟩)
    (if hj : j.1 < m then
      Fin.cast (congrArg r (Fin.ext (by
        simp [Nat.mod_eq_of_lt (by omega : j.1 + 1 < k + 1)]))) (α ⟨j.1, hj⟩)
      else Fin.cast (congrArg r (Fin.ext (by
        have hjm : j.1 = m := by omega
        simp [hjm]))) a_m)

private lemma trChainPrefix_succ_apply [CommSemiring R] {k : ℕ} {n r : Fin (k + 1) → ℕ}
    (T : TRCore R n r) (I : (j : Fin (k + 1)) → Fin (n j)) :
    ∀ (m : ℕ) (hm : m + 1 ≤ k + 1)
      (a₀ : Fin (r ⟨0, Nat.zero_lt_succ k⟩))
      (a_m : Fin (r ⟨(m + 1) % (k + 1), Nat.mod_lt (m + 1) (Nat.zero_lt_succ k)⟩)),
      trChainPrefix T (Nat.zero_lt_succ k) I (m + 1) hm a₀ a_m =
        ∑ α : (j : Fin m) → Fin (r ⟨j.1 + 1, by omega⟩),
          ∏ j : Fin (m + 1), trPrefixCoreFactor T I m hm a₀ α a_m j := by
  intro m; induction m with
  | zero =>
    intro hm a₀ a₀'
    rw [trChainPrefix_succ, trChainPrefix_zero, Matrix.mul_apply]
    simp only [submatrix_apply, id_eq, Matrix.one_apply, trCoreSlice_apply]
    let x₀ : Fin (r ⟨0, hm⟩) := Fin.cast (congrArg r (Fin.ext rfl)) a₀
    rw [Finset.sum_eq_single x₀]
    · split_ifs with h
      · rw [one_mul, Fintype.sum_unique, Fin.prod_univ_one]
        rfl
      · exfalso; apply h; apply Fin.ext
        rw [Fin.val_cast, Fin.val_cast]
        rfl
    · intro x _ hx
      split_ifs with h
      · exfalso; apply hx; apply Fin.ext
        have hv := congrArg Fin.val h.symm
        rw [Fin.val_cast, Fin.val_cast] at hv
        exact hv
      · exact zero_mul _
    · intro hmem
      exact absurd (Finset.mem_univ x₀) hmem
  | succ m ih =>
    intro hm a₀ a_m
    rw [trChainPrefix_succ, Matrix.mul_apply]
    let e : (Fin (r ⟨m + 1, hm⟩) × ((j : Fin m) → Fin (r ⟨j.1 + 1, by omega⟩))) ≃
        ((j : Fin (m + 1)) → Fin (r ⟨j.1 + 1, by omega⟩)) :=
      { toFun := fun p j ↦ if hj : j.1 < m then Fin.cast (congrArg r (Fin.ext rfl)) (p.2 ⟨j.1, hj⟩)
          else Fin.cast (congrArg r (Fin.ext (show m + 1 = j.1 + 1 by have := j.2; omega))) p.1
        invFun := fun β ↦ (β (Fin.last m), fun j ↦ β j.castSucc)
        left_inv := fun ⟨s, α⟩ ↦ Prod.ext (Fin.ext (by simp)) (funext fun j ↦ by simp [j.2])
        right_inv := fun β ↦ by
          funext j; by_cases hj : j.1 < m
          · simp only [hj, ↓reduceDIte]; rfl
          · simp only [hj, ↓reduceDIte]; apply Fin.ext; rw [Fin.val_cast]
            exact fin_dep_val_eq' β (Fin.ext (show m = j.1 by have := j.2; omega)) }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [submatrix_apply, id_eq, trCoreSlice_apply]
    rw [ih (Nat.le_of_succ_le hm) a₀
      (Fin.cast (congrArg r (Fin.ext (Nat.mod_eq_of_lt hm).symm)) s), Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    conv_rhs => rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [trPrefixCoreFactor]
      congr 1
      · by_cases hj0 : j.1 = 0
        · simp [hj0]
        · split_ifs with h1
          · exact absurd h1 hj0
          · apply Fin.ext
            simp [e, show j.1 - 1 < m by omega]
      · by_cases hjm : j.1 < m
        · have hjm1 : j.castSucc.1 < m + 1 := Nat.lt_succ_of_lt hjm
          simp only [hjm, hjm1, ↓reduceDIte]; apply Fin.ext; simp [e, hjm]
        · have hjm1 : j.castSucc.1 < m + 1 := j.2
          simp only [hjm, hjm1, ↓reduceDIte]; apply Fin.ext; simp [e, hjm]
    · simp only [trPrefixCoreFactor]
      have hnot0 : ¬ ((Fin.last (m + 1)).1 = 0) := by simp
      have hnotlt : ¬ ((Fin.last (m + 1)).1 < m + 1) := by simp
      simp only [hnot0, hnotlt, ↓reduceDIte]
      congr 1
      apply Fin.ext; simp [e]

/-- **Cyclic matrix-product trace representation**: for `0 < d`, `trReconstruct T I` equals the
matrix trace of the cyclic product of the `d` lateral core slices `trCoreSlice T k (I k)`. -/
theorem trReconstruct_eq_trace [CommSemiring R] (T : TRCore R n r) (hd : 0 < d)
    (I : (k : Fin d) → Fin (n k)) :
    trReconstruct T I =
      Matrix.trace ((trChainPrefix T hd I d le_rfl).submatrix id
        (Fin.cast (congrArg r (Fin.ext (Nat.mod_self d).symm)))) := by
  rcases d with _ | k
  · omega
  rw [trReconstruct_def, Matrix.trace]
  simp only [Matrix.diag_apply, submatrix_apply, id_eq]
  let e : (Fin (r ⟨0, Nat.zero_lt_succ k⟩) × ((j : Fin k) → Fin (r ⟨j.1 + 1, by omega⟩))) ≃
      ((j : Fin (k + 1)) → Fin (r j)) :=
    { toFun := fun p j ↦ if hj : j.1 = 0 then Fin.cast (congrArg r (Fin.ext hj.symm)) p.1
        else Fin.cast (congrArg r (Fin.ext (by dsimp; omega))) (p.2 ⟨j.1 - 1, by omega⟩)
      invFun := fun α ↦ (α ⟨0, Nat.zero_lt_succ k⟩, fun j ↦ α j.succ)
      left_inv := fun ⟨a₀, α⟩ ↦ Prod.ext
        (by apply Fin.ext; dsimp only; rw [dite_eq_left rfl, Fin.val_cast])
        (funext fun j ↦ by
          apply Fin.ext
          have hj : ¬ ((j.succ : Fin (k + 1)).1 = 0) := by simp
          dsimp only
          simp only [hj, ↓reduceDIte, Fin.val_cast]
          exact fin_dep_val_eq' α (Fin.ext (by simp)))
      right_inv := fun α ↦ by
        funext j; by_cases hj : j.1 = 0
        · simp only [hj, ↓reduceDIte]; apply Fin.ext; rw [Fin.val_cast]
          exact fin_dep_val_eq' α (Fin.ext hj.symm)
        · simp only [hj, ↓reduceDIte]; apply Fin.ext; rw [Fin.val_cast]
          exact fin_dep_val_eq' α (Fin.ext (by dsimp; omega)) }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
  rw [trChainPrefix_succ_apply T I k le_rfl a₀ _]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [trPrefixCoreFactor]; congr 1
  by_cases hjk : j.1 < k
  · have hnext : (TRCore.nextIdx j).1 = j.1 + 1 := by
      rw [TRCore.nextIdx_val]
      exact Nat.mod_eq_of_lt (Nat.succ_lt_succ hjk)
    have hne0 : (TRCore.nextIdx j).1 ≠ 0 := by omega
    rw [dite_eq_left hjk]
    dsimp only [e, Equiv.coe_fn_mk]
    rw [dite_eq_right hne0]
    apply Fin.ext
    rw [Fin.val_cast]
    exact fin_dep_val_eq' α (Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : j.1 + 1 < k + 1)]))
  · have hjk' : j.1 = k := by have := j.2; omega
    have hnext : (TRCore.nextIdx j).1 = 0 := by
      rw [TRCore.nextIdx_val, hjk', Nat.mod_self]
    rw [dite_eq_right hjk]
    dsimp only [e, Equiv.coe_fn_mk]
    rw [dite_eq_left hnext]
    apply Fin.ext
    rfl

end CyclicTrace

/-! ### 2. Constructive CPD embeddings into TR, TT, Tucker, and MLSVD formats -/

section CPDEmbeddings

private lemma forall_eq_const_of_forall_eq_nextIdx {d : ℕ} {α : Type*} (hd : 0 < d)
    (f : Fin d → α) (h : ∀ k : Fin d, f k = f (TRCore.nextIdx k)) :
    ∀ k : Fin d, f k = f ⟨0, hd⟩ := by
  have hstep : ∀ (m : ℕ) (hm : m < d), f ⟨m, hm⟩ = f ⟨0, hd⟩ := by
    intro m; induction m with
    | zero => intro hm; rfl
    | succ m ih =>
      intro hm
      have hm' : m < d := Nat.lt_of_succ_lt hm
      have hnext : TRCore.nextIdx ⟨m, hm'⟩ = ⟨m + 1, hm⟩ := by
        ext; simp [Nat.mod_eq_of_lt hm]
      rw [← hnext, ← h ⟨m, hm'⟩, ih hm']
  intro k; exact hstep k.1 k.2

/-- Constructive embedding of a rank-`R_terms` CPD `(c, A)` into a `d`-mode Tensor Ring core
family with uniform cyclic bond ranks `R_terms`. -/
def trCoreOfCPD {R : Type*} [CommSemiring R] {d R_terms : ℕ} {n : Fin d → ℕ}
    (c : Fin R_terms → R) (A : (k : Fin d) → Matrix (Fin (n k)) (Fin R_terms) R) :
    TRCore R n (fun _ ↦ R_terms) where
  core k a i b := if a = b then (if k.1 = 0 then c a * A k i a else A k i a) else 0

/-- Definitional expansion of `PaperLib.Matrix.trCoreOfCPD`. -/
theorem trCoreOfCPD_def {R : Type*} [CommSemiring R] {d R_terms : ℕ} {n : Fin d → ℕ}
    (c : Fin R_terms → R) (A : (k : Fin d) → Matrix (Fin (n k)) (Fin R_terms) R) :
    trCoreOfCPD c A =
      ⟨fun k a i b ↦ if a = b then (if k.1 = 0 then c a * A k i a else A k i a) else 0⟩ := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.trCoreOfCPD`. -/
@[simp, grind =] theorem trCoreOfCPD_apply {R : Type*} [CommSemiring R] {d R_terms : ℕ}
    {n : Fin d → ℕ} (c : Fin R_terms → R)
    (A : (k : Fin d) → Matrix (Fin (n k)) (Fin R_terms) R)
    (k : Fin d) (a : Fin R_terms) (i : Fin (n k)) (b : Fin R_terms) :
    (trCoreOfCPD c A).core k a i b =
      if a = b then (if k.1 = 0 then c a * A k i a else A k i a) else 0 := by rfl

/-- **CPD-to-TR reconstruction theorem**: for `0 < d`, `trReconstruct (trCoreOfCPD c A) I`
equals the rank-`R_terms` CPD sum `∑ t, c t * ∏ k, A k (I k) t`. -/
theorem trReconstruct_trCoreOfCPD {R : Type*} [CommSemiring R] {d R_terms : ℕ} (hd : 0 < d)
    {n : Fin d → ℕ} (c : Fin R_terms → R)
    (A : (k : Fin d) → Matrix (Fin (n k)) (Fin R_terms) R)
    (I : (k : Fin d) → Fin (n k)) :
    trReconstruct (trCoreOfCPD c A) I =
      ∑ t : Fin R_terms, c t * ∏ k : Fin d, A k (I k) t := by
  rw [trReconstruct_def]
  let constIdx : Fin R_terms → (Fin d → Fin R_terms) := fun t _ ↦ t
  have hinj : Function.Injective constIdx := fun t₁ t₂ h ↦ congr_fun h ⟨0, hd⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image constIdx))]
  · rw [Finset.sum_image fun t₁ _ t₂ _ h ↦ hinj h]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [constIdx, trCoreOfCPD_apply, ↓reduceIte]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hd⟩),
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ A k (I k) t) (Finset.mem_univ ⟨0, hd⟩)]
    simp only [↓reduceIte, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk0 : k.1 ≠ 0 := fun h0 ↦ Finset.ne_of_mem_erase hk (Fin.ext h0)
    simp [hk0]
  · intro α _ hnot
    have hex : ∃ k : Fin d, α k ≠ α (TRCore.nextIdx k) := by
      by_contra! hall
      apply hnot
      refine Finset.mem_image.mpr ⟨α ⟨0, hd⟩, Finset.mem_univ _, funext fun k ↦ ?_⟩
      exact (forall_eq_const_of_forall_eq_nextIdx hd α hall k).symm
    obtain ⟨k, hk⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [trCoreOfCPD_apply, hk])

/-- Nonnegativity preservation for `PaperLib.Matrix.trCoreOfCPD`. -/
theorem trCoreOfCPD_nonneg {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {d R_terms : ℕ} {n : Fin d → ℕ} {c : Fin R_terms → R}
    {A : (k : Fin d) → Matrix (Fin (n k)) (Fin R_terms) R}
    (hc : ∀ t, 0 ≤ c t) (hA : ∀ k i t, 0 ≤ A k i t)
    (k : Fin d) (a : Fin R_terms) (i : Fin (n k)) (b : Fin R_terms) :
    0 ≤ (trCoreOfCPD c A).core k a i b := by
  rw [trCoreOfCPD_apply]
  split_ifs
  · exact mul_nonneg (hc a) (hA k i a)
  · exact hA k i a
  · exact le_rfl

/-- Constructive embedding of a rank-`R_terms` CPD `(c, A)` into a `d`-mode Tensor-Train core
family with boundary ranks `1` and interior bond ranks `R_terms`. -/
def ttCoreOfCPD {R : Type*} [CommSemiring R] {d R_terms : ℕ} {n : Fin d → ℕ}
    (c : Fin R_terms → R) (A : (k : Fin d) → Matrix (Fin (n k)) (Fin R_terms) R) :
    TTCore R n (fun k ↦ if k.1 = 0 ∨ k.1 = d then 1 else R_terms) where
  core k a i b :=
    if hk0 : k.1 = 0 then
      if hkd : k.1 + 1 = d then
        ∑ t : Fin R_terms, c t * A k i t
      else
        c (Fin.cast (by simp [hkd]) b) * A k i (Fin.cast (by simp [hkd]) b)
    else
      if hkd : k.1 + 1 = d then
        A k i (Fin.cast (by have := k.2; simp [hk0, show k.1 ≠ d by omega]) a)
      else
        if (Fin.cast (by have := k.2; simp [hk0, show k.1 ≠ d by omega]) a : Fin R_terms) =
            Fin.cast (by simp [hkd]) b then
          A k i (Fin.cast (by have := k.2; simp [hk0, show k.1 ≠ d by omega]) a)
        else 0
  rank_zero := by simp
  rank_last := by simp

/-- Definitional expansion of `PaperLib.Matrix.ttCoreOfCPD`. -/
theorem ttCoreOfCPD_def {R : Type*} [CommSemiring R] {d R_terms : ℕ} {n : Fin d → ℕ}
    (c : Fin R_terms → R) (A : (k : Fin d) → Matrix (Fin (n k)) (Fin R_terms) R) :
    ttCoreOfCPD c A =
      { core := fun k a i b ↦
          if hk0 : k.1 = 0 then
            if hkd : k.1 + 1 = d then ∑ t : Fin R_terms, c t * A k i t
            else c (Fin.cast (by simp [hkd]) b) * A k i (Fin.cast (by simp [hkd]) b)
          else
            if hkd : k.1 + 1 = d then
              A k i (Fin.cast (by have := k.2; simp [hk0, show k.1 ≠ d by omega]) a)
            else
              if (Fin.cast (by have := k.2; simp [hk0, show k.1 ≠ d by omega]) a : Fin R_terms) =
                  Fin.cast (by simp [hkd]) b then
                A k i (Fin.cast (by have := k.2; simp [hk0, show k.1 ≠ d by omega]) a)
              else 0
        rank_zero := by simp
        rank_last := by simp } := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.ttCoreOfCPD`. -/
@[simp, grind =] theorem ttCoreOfCPD_apply {R : Type*} [CommSemiring R] {d R_terms : ℕ}
    {n : Fin d → ℕ} (c : Fin R_terms → R)
    (A : (k : Fin d) → Matrix (Fin (n k)) (Fin R_terms) R) (k : Fin d)
    (a : Fin ((fun j : Fin (d + 1) ↦ if j.1 = 0 ∨ j.1 = d then 1 else R_terms)
      ⟨k.1, Nat.lt_succ_of_lt k.2⟩))
    (i : Fin (n k))
    (b : Fin ((fun j : Fin (d + 1) ↦ if j.1 = 0 ∨ j.1 = d then 1 else R_terms)
      ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)) :
    (ttCoreOfCPD c A).core k a i b =
      if hk0 : k.1 = 0 then
        if hkd : k.1 + 1 = d then ∑ t : Fin R_terms, c t * A k i t
        else c (Fin.cast (by simp [hkd]) b) * A k i (Fin.cast (by simp [hkd]) b)
      else
        if hkd : k.1 + 1 = d then
          A k i (Fin.cast (by have := k.2; simp [hk0, show k.1 ≠ d by omega]) a)
        else
          if (Fin.cast (by have := k.2; simp [hk0, show k.1 ≠ d by omega]) a : Fin R_terms) =
              Fin.cast (by simp [hkd]) b then
            A k i (Fin.cast (by have := k.2; simp [hk0, show k.1 ≠ d by omega]) a)
          else 0 := by rfl

private def ttCPDMap (m R_terms : ℕ) (β : Fin (m + 1) → Fin R_terms) (j : Fin (m + 2 + 1)) :
    Fin ((fun i : Fin (m + 2 + 1) ↦ if i.1 = 0 ∨ i.1 = m + 2 then 1 else R_terms) j) :=
  if hj0 : j.1 = 0 then ⟨0, by simp [hj0]⟩
  else if hjd : j.1 = m + 2 then ⟨0, by simp [hjd]⟩
  else Fin.cast (by simp [hj0, hjd]) (β ⟨j.1 - 1, by omega⟩)

private lemma ttCPDMap_val_mid (m R_terms : ℕ) (β : Fin (m + 1) → Fin R_terms)
    (j : Fin (m + 2 + 1)) (hj0 : j.1 ≠ 0) (hjd : j.1 ≠ m + 2) :
    (ttCPDMap m R_terms β j : ℕ) = β ⟨j.1 - 1, by omega⟩ := by
  simp [ttCPDMap, hj0, hjd]

private lemma ttMid_rank_eq (m R_terms i : ℕ) (hi0 : i ≠ 0) (him : i ≠ m + 2)
    (hlt : i < m + 2 + 1) :
    (if (⟨i, hlt⟩ : Fin (m + 2 + 1)).1 = 0 ∨ (⟨i, hlt⟩ : Fin (m + 2 + 1)).1 = m + 2 then 1
      else R_terms) = R_terms :=
  ite_eq_right (by simp [hi0, him])

/-- **CPD-to-TT reconstruction theorem**: for `0 < d`, `ttReconstruct (ttCoreOfCPD c A) I`
equals the rank-`R_terms` CPD sum `∑ t, c t * ∏ k, A k (I k) t`. -/
theorem ttReconstruct_ttCoreOfCPD {R : Type*} [CommSemiring R] {d R_terms : ℕ} (hd : 0 < d)
    {n : Fin d → ℕ} (c : Fin R_terms → R)
    (A : (k : Fin d) → Matrix (Fin (n k)) (Fin R_terms) R)
    (I : (k : Fin d) → Fin (n k)) :
    ttReconstruct (ttCoreOfCPD c A) I =
      ∑ t : Fin R_terms, c t * ∏ k : Fin d, A k (I k) t := by
  rw [ttReconstruct_def]
  rcases d with _ | k
  · omega
  rcases k with _ | m
  · let α₀ : (j : Fin (0 + 1 + 1)) →
        Fin (if j.1 = 0 ∨ j.1 = 0 + 1 then 1 else R_terms) :=
      fun j ↦ ⟨0, by
        rcases j with ⟨_ | _ | _, hj⟩
        · exact Nat.zero_lt_one
        · exact Nat.zero_lt_one
        · omega⟩
    have huniq : ∀ α : (j : Fin (0 + 1 + 1)) →
        Fin (if j.1 = 0 ∨ j.1 = 0 + 1 then 1 else R_terms),
        α = α₀ := fun α ↦ funext fun j ↦ Fin.ext (by
      rcases j with ⟨_ | _ | _, hj⟩
      · have hα : (α ⟨0, hj⟩).1 < 1 := by simp
        simp [α₀]
      · have hα : (α ⟨1, hj⟩).1 < 1 := by simp
        simp [α₀]
      · omega)
    rw [Finset.sum_eq_single α₀ (fun α _ hne ↦ absurd (huniq α) hne)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [ttCoreOfCPD, α₀]
  · let e : (Fin (m + 1) → Fin R_terms) ≃
        ((j : Fin (m + 2 + 1)) →
          Fin ((fun i : Fin (m + 2 + 1) ↦ if i.1 = 0 ∨ i.1 = m + 2 then 1 else R_terms) j)) :=
      { toFun := ttCPDMap m R_terms
        invFun := fun α j ↦
          Fin.cast (ttMid_rank_eq m R_terms (j.1 + 1) (by omega) (by omega) (by omega))
            (α ⟨j.1 + 1, by omega⟩)
        left_inv := fun β ↦ funext fun j ↦ by
          apply Fin.ext
          rw [Fin.val_cast, ttCPDMap_val_mid m R_terms β ⟨j.1 + 1, by omega⟩
            (by simp) (by dsimp only; have hj := j.2; omega)]
          rfl
        right_inv := fun α ↦ funext fun j ↦ by
          by_cases hj0 : j.1 = 0
          · apply Fin.ext
            have hα : (α j).1 < 1 := by simpa [hj0] using (α j).2
            simp [ttCPDMap, hj0]; omega
          · by_cases hjd : j.1 = m + 2
            · apply Fin.ext
              have hα : (α j).1 < 1 := by simpa [hjd] using (α j).2
              simp [ttCPDMap, hjd]; omega
            · apply Fin.ext; rw [ttCPDMap_val_mid m R_terms _ j hj0 hjd, Fin.val_cast]
              exact fin_dep_val_eq' α (Fin.ext (by dsimp; omega)) }
    rw [← e.sum_comp]
    let constIdx : Fin R_terms → (Fin (m + 1) → Fin R_terms) := fun t _ ↦ t
    have hinj : Function.Injective constIdx := fun t₁ t₂ h ↦ congr_fun h 0
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image constIdx))]
    · rw [Finset.sum_image fun t₁ _ t₂ _ h ↦ hinj h]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
      have h0 : (ttCoreOfCPD c A).core 0 (e (constIdx t) ⟨(0 : Fin (m + 2)).1, by omega⟩)
          (I 0) (e (constIdx t) ⟨(0 : Fin (m + 2)).1 + 1, by omega⟩) = c t * A 0 (I 0) t := by
        dsimp only [ttCoreOfCPD]
        have h00 : (0 : Fin (m + 2)).1 = 0 := rfl
        have h01 : (0 : Fin (m + 2)).1 + 1 ≠ m + 2 := by simp
        rw [dite_eq_left h00, dite_eq_right h01]
        have hb' : Fin.cast (ttMid_rank_eq m R_terms ((0 : Fin (m + 2)).1 + 1)
            (by omega) h01 (by omega))
            (e (constIdx t) ⟨(0 : Fin (m + 2)).1 + 1, by omega⟩) = t := by
          apply Fin.ext; rw [Fin.val_cast]
          exact (ttCPDMap_val_mid m R_terms (constIdx t) ⟨(0 : Fin (m + 2)).1 + 1, by omega⟩
            (by simp) (by simp)).trans rfl
        rw [hb']
      have hlast : (ttCoreOfCPD c A).core (Fin.last m).succ
          (e (constIdx t) ⟨(Fin.last m).succ.1, by omega⟩) (I (Fin.last m).succ)
          (e (constIdx t) ⟨(Fin.last m).succ.1 + 1, by omega⟩) =
          A (Fin.last m).succ (I (Fin.last m).succ) t := by
        dsimp only [ttCoreOfCPD]
        have hne0 : (Fin.last m).succ.1 ≠ 0 := by simp
        have heqd : (Fin.last m).succ.1 + 1 = m + 2 := by simp
        rw [dite_eq_right hne0, dite_eq_left heqd]
        have ha' : Fin.cast (ttMid_rank_eq m R_terms (Fin.last m).succ.1
            hne0 (by omega) (by omega))
            (e (constIdx t) ⟨(Fin.last m).succ.1, by omega⟩) = t := by
          apply Fin.ext; rw [Fin.val_cast]
          exact (ttCPDMap_val_mid m R_terms (constIdx t) ⟨(Fin.last m).succ.1, by omega⟩
            (by simp) (by simp)).trans rfl
        rw [ha']
      have hmid : (∏ x : Fin m, (ttCoreOfCPD c A).core x.castSucc.succ
          (e (constIdx t) ⟨x.castSucc.succ.1, by omega⟩) (I x.castSucc.succ)
          (e (constIdx t) ⟨x.castSucc.succ.1 + 1, by omega⟩)) =
          ∏ x : Fin m, A x.castSucc.succ (I x.castSucc.succ) t := by
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        dsimp only [ttCoreOfCPD]
        have hx0 : (x.castSucc.succ : Fin (m + 2)).1 ≠ 0 := by simp
        have hxd : (x.castSucc.succ : Fin (m + 2)).1 + 1 ≠ m + 2 := by simp; omega
        have hxnd : (x.castSucc.succ : Fin (m + 2)).1 ≠ m + 2 := by simp; omega
        have ha : Fin.cast (ttMid_rank_eq m R_terms (x.castSucc.succ : Fin (m + 2)).1
            hx0 hxnd (by omega)) (e (constIdx t) ⟨x.castSucc.succ.1, by omega⟩) = t := by
          apply Fin.ext; rw [Fin.val_cast]
          exact (ttCPDMap_val_mid m R_terms (constIdx t) ⟨x.castSucc.succ.1, by omega⟩
            hx0 hxnd).trans rfl
        have hb : Fin.cast (ttMid_rank_eq m R_terms ((x.castSucc.succ : Fin (m + 2)).1 + 1)
            (Nat.succ_ne_zero _) hxd (by omega))
            (e (constIdx t) ⟨x.castSucc.succ.1 + 1, by omega⟩) = t := by
          apply Fin.ext; rw [Fin.val_cast]
          exact (ttCPDMap_val_mid m R_terms (constIdx t) ⟨x.castSucc.succ.1 + 1, by omega⟩
            (Nat.succ_ne_zero _) hxd).trans rfl
        rw [dite_eq_right hx0, dite_eq_right hxd, ha, hb, ite_eq_left rfl]
      rw [h0, hlast, hmid]
      calc (c t * A 0 (I 0) t) *
              ((∏ x : Fin m, A x.castSucc.succ (I x.castSucc.succ) t) *
                A (Fin.last m).succ (I (Fin.last m).succ) t)
          = c t * (A 0 (I 0) t *
              ((∏ x : Fin m, A x.castSucc.succ (I x.castSucc.succ) t) *
                A (Fin.last m).succ (I (Fin.last m).succ) t)) := by ring
        _ = c t * ∏ k : Fin (m + 2), A k (I k) t := by
              rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    · intro β _ hnot
      have hex : ∃ x : Fin m, β x.castSucc ≠ β x.succ := by
        by_contra! hall
        have hconst : ∀ j : Fin (m + 1), β j = β 0 := by
          intro j; induction j using Fin.induction with
          | zero => rfl
          | succ x ih => exact (hall x).symm.trans ih
        exact hnot (Finset.mem_image.mpr ⟨β 0, Finset.mem_univ _, funext fun j ↦ (hconst j).symm⟩)
      obtain ⟨x, hx⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ x.castSucc.succ) ?_
      dsimp only [ttCoreOfCPD]
      have hx0 : (x.castSucc.succ : Fin (m + 2)).1 ≠ 0 := by simp
      have hxd : (x.castSucc.succ : Fin (m + 2)).1 + 1 ≠ m + 2 := by simp; omega
      have hxnd : (x.castSucc.succ : Fin (m + 2)).1 ≠ m + 2 := by simp; omega
      have ha : Fin.cast (ttMid_rank_eq m R_terms (x.castSucc.succ : Fin (m + 2)).1
          hx0 hxnd (by omega))
          (e β ⟨x.castSucc.succ.1, Nat.lt_succ_of_lt x.castSucc.succ.2⟩) =
          β x.castSucc := by
        apply Fin.ext; rw [Fin.val_cast]
        exact (ttCPDMap_val_mid m R_terms β ⟨x.castSucc.succ.1, by omega⟩ hx0 hxnd).trans rfl
      have hb : Fin.cast (ttMid_rank_eq m R_terms ((x.castSucc.succ : Fin (m + 2)).1 + 1)
          (Nat.succ_ne_zero _) hxd (by omega))
          (e β ⟨x.castSucc.succ.1 + 1, Nat.succ_lt_succ x.castSucc.succ.2⟩) = β x.succ := by
        apply Fin.ext; rw [Fin.val_cast]
        exact (ttCPDMap_val_mid m R_terms β ⟨x.castSucc.succ.1 + 1, by omega⟩
          (Nat.succ_ne_zero _) hxd).trans rfl
      rw [dite_eq_right hx0, dite_eq_right hxd, ha, hb, ite_eq_right hx]

private lemma ite_nonneg {R : Type*} [Zero R] [Preorder R] (P : Prop) [Decidable P]
    {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ if P then a else b := by
  by_cases h : P <;> simp [h, ha, hb]

/-- Nonnegativity preservation for `PaperLib.Matrix.ttCoreOfCPD`. -/
theorem ttCoreOfCPD_nonneg {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {d R_terms : ℕ} {n : Fin d → ℕ} {c : Fin R_terms → R}
    {A : (k : Fin d) → Matrix (Fin (n k)) (Fin R_terms) R}
    (hc : ∀ t, 0 ≤ c t) (hA : ∀ k i t, 0 ≤ A k i t)
    (k : Fin d)
    (a : Fin ((fun j : Fin (d + 1) ↦ if j.1 = 0 ∨ j.1 = d then 1 else R_terms)
      ⟨k.1, Nat.lt_succ_of_lt k.2⟩))
    (i : Fin (n k))
    (b : Fin ((fun j : Fin (d + 1) ↦ if j.1 = 0 ∨ j.1 = d then 1 else R_terms)
      ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)) :
    0 ≤ (ttCoreOfCPD c A).core k a i b := by
  dsimp only [ttCoreOfCPD]
  by_cases hk0 : k.1 = 0 <;> by_cases hkd : k.1 + 1 = d
  · rw [dite_eq_left hk0, dite_eq_left hkd]
    exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (hc t) (hA k i t)
  · rw [dite_eq_left hk0, dite_eq_right hkd]
    exact mul_nonneg (hc _) (hA k i _)
  · rw [dite_eq_right hk0, dite_eq_left hkd]
    exact hA k i _
  · rw [dite_eq_right hk0, dite_eq_right hkd]
    exact ite_nonneg _ (hA k i _) le_rfl

/-- Constructive embedding of a rank-`R_terms` CPD `(c, A)` into a diagonal `TuckerDecomp`
of multilinear ranks `fun _ ↦ R_terms`. -/
def tuckerDiagOfCPD {R : Type*} [CommSemiring R] {d R_terms : ℕ} {n : Fin d → ℕ}
    (c : Fin R_terms → R) (A : (k : Fin d) → Matrix (Fin (n k)) (Fin R_terms) R) :
    TuckerDecomp d n (fun _ ↦ R_terms) R where
  core idx := ∑ t : Fin R_terms, if idx = (fun _ ↦ t) then c t else 0
  factors := A

/-- Definitional expansion of `PaperLib.Matrix.tuckerDiagOfCPD`. -/
theorem tuckerDiagOfCPD_def {R : Type*} [CommSemiring R] {d R_terms : ℕ} {n : Fin d → ℕ}
    (c : Fin R_terms → R) (A : (k : Fin d) → Matrix (Fin (n k)) (Fin R_terms) R) :
    tuckerDiagOfCPD c A =
      { core := fun idx ↦ ∑ t : Fin R_terms, if idx = (fun _ ↦ t) then c t else 0
        factors := A } := by rfl

/-- Core evaluation of `PaperLib.Matrix.tuckerDiagOfCPD`. -/
@[simp, grind =] theorem tuckerDiagOfCPD_core {R : Type*} [CommSemiring R] {d R_terms : ℕ}
    {n : Fin d → ℕ} (c : Fin R_terms → R)
    (A : (k : Fin d) → Matrix (Fin (n k)) (Fin R_terms) R) (idx : Fin d → Fin R_terms) :
    (tuckerDiagOfCPD c A).core idx =
      ∑ t : Fin R_terms, if idx = (fun _ ↦ t) then c t else 0 := by rfl

/-- Factor matrix evaluation of `PaperLib.Matrix.tuckerDiagOfCPD`. -/
@[simp, grind =] theorem tuckerDiagOfCPD_factors {R : Type*} [CommSemiring R] {d R_terms : ℕ}
    {n : Fin d → ℕ} (c : Fin R_terms → R)
    (A : (k : Fin d) → Matrix (Fin (n k)) (Fin R_terms) R) (k : Fin d) :
    (tuckerDiagOfCPD c A).factors k = A k := by rfl

/-- **CPD-to-Tucker evaluation identity** (valid for all `d : ℕ`, including `d = 0`):
`(tuckerDiagOfCPD c A).eval I = ∑ t, c t * ∏ k, A k (I k) t`. -/
theorem tuckerDiagOfCPD_eval {R : Type*} [CommSemiring R] {d R_terms : ℕ} {n : Fin d → ℕ}
    (c : Fin R_terms → R) (A : (k : Fin d) → Matrix (Fin (n k)) (Fin R_terms) R)
    (I : (k : Fin d) → Fin (n k)) :
    (tuckerDiagOfCPD c A).eval I =
      ∑ t : Fin R_terms, c t * ∏ k : Fin d, A k (I k) t := by
  rw [TuckerDecomp.eval_apply]
  simp_rw [tuckerDiagOfCPD_core, tuckerDiagOfCPD_factors, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_ite_eq' Finset.univ (fun _ : Fin d ↦ t)]
  simp [mul_comm]

/-- Core nonnegativity preservation for `PaperLib.Matrix.tuckerDiagOfCPD`. -/
theorem tuckerDiagOfCPD_core_nonneg {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {d R_terms : ℕ} {n : Fin d → ℕ} {c : Fin R_terms → R}
    (A : (k : Fin d) → Matrix (Fin (n k)) (Fin R_terms) R)
    (hc : ∀ t, 0 ≤ c t) (idx : Fin d → Fin R_terms) :
    0 ≤ (tuckerDiagOfCPD c A).core idx := by
  rw [tuckerDiagOfCPD_core]
  refine Finset.sum_nonneg fun t _ ↦ ?_
  split_ifs
  · exact hc t
  · exact le_rfl

/-- Factor nonnegativity preservation for `PaperLib.Matrix.tuckerDiagOfCPD`. -/
theorem tuckerDiagOfCPD_factors_nonneg {R : Type*} [CommSemiring R] [PartialOrder R]
    {d R_terms : ℕ} {n : Fin d → ℕ} (c : Fin R_terms → R)
    {A : (k : Fin d) → Matrix (Fin (n k)) (Fin R_terms) R}
    (hA : ∀ k i t, 0 ≤ A k i t) (k : Fin d) (i : Fin (n k)) (t : Fin R_terms) :
    0 ≤ (tuckerDiagOfCPD c A).factors k i t :=
  hA k i t

/-- **Constructive exact-rank MLSVD of a real CPD**: every real rank-`R_terms` CPD `(c, A)`
admits an orthogonal Tucker decomposition (`T.IsOrthogonal`) of multilinear ranks
`fun k ↦ (A k).rank` matching `∑ t, c t * ∏ k, A k (I k) t`. -/
theorem exists_mlsvd_of_cpd {d R_terms : ℕ} {n : Fin d → ℕ} (c : Fin R_terms → ℝ)
    (A : (k : Fin d) → Matrix (Fin (n k)) (Fin R_terms) ℝ) :
    ∃ T : TuckerDecomp d n (fun k ↦ (A k).rank) ℝ,
      T.IsOrthogonal ∧
      ∀ I : (k : Fin d) → Fin (n k),
        T.eval I = ∑ t : Fin R_terms, c t * ∏ k : Fin d, A k (I k) t := by
  let u : Fin R_terms → (k : Fin d) → Fin (n k) → ℝ := fun t k i ↦ A k i t
  have hstack : ∀ k : Fin d, stackedModeMatrix u k = A k := fun k ↦ by
    ext i t; simp [stackedModeMatrix_apply, u]
  obtain ⟨T₀, horth, heval⟩ := exists_rankOrthogonalTucker_of_sum_outerProd c u
  let rMap : (k : Fin d) → (stackedModeMatrix u k).rank = (A k).rank :=
    fun k ↦ congrArg Matrix.rank (hstack k)
  let T : TuckerDecomp d n (fun k ↦ (A k).rank) ℝ :=
    { core := fun idx ↦ T₀.core (fun k ↦ Fin.cast (rMap k).symm (idx k))
      factors := fun k ↦ (T₀.factors k).submatrix id (Fin.cast (rMap k).symm) }
  have hTorth : T.IsOrthogonal := fun k ↦ by
    rw [isOrthonormalCols_iff]; ext a b
    have h0 := congr_fun (congr_fun (isOrthonormalCols_iff.mp (horth k))
      (Fin.cast (rMap k).symm a)) (Fin.cast (rMap k).symm b)
    simpa [T, Matrix.mul_apply, transpose_apply, submatrix_apply, Matrix.one_apply,
      Fin.cast_inj] using h0
  refine ⟨T, hTorth, fun I ↦ ?_⟩
  have hI := congr_fun heval I
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, outerProd_apply, u] at hI
  rw [← hI, TuckerDecomp.eval_apply, TuckerDecomp.eval_apply]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun k ↦ finCongr (rMap k).symm) _ _
    fun idx ↦ ?_
  simp only [T, submatrix_apply, id_eq]
  rfl

/-- **Constructive economy-rank MLSVD of a real CPD**: every real rank-`R_terms` CPD `(c, A)`
admits an orthogonal Tucker decomposition (`T.IsOrthogonal`) of multilinear ranks
`fun k ↦ min (n k) R_terms` with upper-trapezoidal core sparsity matching
`∑ t, c t * ∏ k, A k (I k) t`. -/
theorem exists_minRank_mlsvd_of_cpd {d R_terms : ℕ} {n : Fin d → ℕ} (c : Fin R_terms → ℝ)
    (A : (k : Fin d) → Matrix (Fin (n k)) (Fin R_terms) ℝ) :
    ∃ T : TuckerDecomp d n (fun k ↦ min (n k) R_terms) ℝ,
      T.IsOrthogonal ∧
      (∀ I : (k : Fin d) → Fin (n k),
        T.eval I = ∑ t : Fin R_terms, c t * ∏ k : Fin d, A k (I k) t) ∧
      ∀ idx, T.core idx ≠ 0 → ∃ t : Fin R_terms, c t ≠ 0 ∧ ∀ k : Fin d, (idx k : ℕ) ≤ t.1 := by
  let u : Fin R_terms → (k : Fin d) → Fin (n k) → ℝ := fun t k i ↦ A k i t
  obtain ⟨T, horth, heval, hsparse⟩ := exists_orthogonalTucker_of_sum_outerProd c u
  refine ⟨T, horth, fun I ↦ ?_, hsparse⟩
  have hI := congr_fun heval I
  simpa [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, outerProd_apply] using hI

end CPDEmbeddings

/-! ### 3. Polyadic outer-product expansions and `2 × 2 × 2` TR witness -/

section PolyadicExpansionsAndWitness

/-- **Polyadic outer-product expansion of a Tucker decomposition**. -/
theorem tuckerDecomp_eval_eq_sum_outerProd {R : Type*} [CommSemiring R] {d : ℕ}
    {n r : Fin d → ℕ} (T : TuckerDecomp d n r R) :
    T.eval = ∑ idx : (k : Fin d) → Fin (r k),
      T.core idx • outerProd (fun k i ↦ T.factors k i (idx k)) := by
  ext I
  simp [TuckerDecomp.eval_apply, Finset.sum_apply, outerProd_apply, mul_comm]

/-- **Polyadic outer-product expansion of a Tensor-Train decomposition**. -/
theorem ttReconstruct_eq_sum_outerProd {R : Type*} [CommSemiring R] {d : ℕ}
    {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} (T : TTCore R n r) :
    ttReconstruct T = ∑ α : (j : Fin (d + 1)) → Fin (r j),
      outerProd (fun k i ↦
        T.core k (α ⟨k.1, Nat.lt_succ_of_lt k.2⟩) i (α ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)) := by
  ext I
  simp [ttReconstruct_def, Finset.sum_apply, outerProd_apply]

/-- **Polyadic outer-product expansion of a Tensor Ring decomposition**. -/
theorem trReconstruct_eq_sum_outerProd {R : Type*} [CommSemiring R] {d : ℕ}
    {n r : Fin d → ℕ} (T : TRCore R n r) :
    trReconstruct T = ∑ α : (k : Fin d) → Fin (r k),
      outerProd (fun k i ↦ T.core k (α k) i (α (TRCore.nextIdx k))) := by
  ext I
  simp [Finset.sum_apply, outerProd_apply]

/-- Explicit nontrivial `2 × 2 × 2` real Tensor Ring core family with cyclic bond ranks
`(2, 2, 2)` built from `Matrix.givensFinTwo` at slice `0` and the `2 × 2` identity at slice `1`. -/
noncomputable def trWitness222 : TRCore ℝ (fun _ : Fin 3 ↦ 2) (fun _ : Fin 3 ↦ 2) where
  core _ a i b := if i.1 = 0 then givensFinTwo a b else (if a.1 = b.1 then 1 else 0)

/-- Evaluation of `PaperLib.Matrix.trWitness222` at `(1, 1, 1)` equals the trace `2` of the `2 × 2`
identity matrix. -/
theorem trReconstruct_trWitness222_one :
    trReconstruct trWitness222 (fun _ ↦ 1) = 2 := by
  rw [trReconstruct_eq_trace trWitness222 (by decide)]
  simp only [trChainPrefix, trCoreSlice, trWitness222, Matrix.trace, Matrix.diag_apply,
    submatrix_apply, id_eq, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  norm_num

/-- Evaluation of `PaperLib.Matrix.trWitness222` at `(0, 0, 0)` equals `-234 / 125`. -/
theorem trReconstruct_trWitness222_zero :
    trReconstruct trWitness222 (fun _ ↦ 0) = -(234 : ℝ) / 125 := by
  rw [trReconstruct_eq_trace trWitness222 (by decide)]
  simp only [trChainPrefix, trCoreSlice, trWitness222, Matrix.trace, Matrix.diag_apply,
    submatrix_apply, id_eq, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
    givensFinTwo_def, of_apply]
  norm_num

/-- Non-vacuity witness: there exists a `2 × 2 × 2` real TR core family with cyclic bond ranks
`(2, 2, 2)` whose reconstructed tensor is nonzero. -/
theorem exists_trReconstruct_ne_zero :
    ∃ T : TRCore ℝ (fun _ : Fin 3 ↦ 2) (fun _ : Fin 3 ↦ 2), trReconstruct T ≠ 0 :=
  ⟨trWitness222, fun h ↦ by
    have h1 := congr_fun h (fun _ ↦ 1)
    rw [trReconstruct_trWitness222_one] at h1
    norm_num at h1⟩

end PolyadicExpansionsAndWitness

end PaperLib.Matrix
