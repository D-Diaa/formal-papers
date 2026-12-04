module

public import PaperLib.Algebra.Tropical.Semiring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Tropical Shortest-Path Matrices, Kleene Stabilization, and Tropical Eigenvalues

This module develops tropical matrix powers, metric-closure stabilization, tropical eigenvalues
and eigenvectors, and the tropical shortest-path matrix of a finite simple graph over the extended
min-plus semiring `MinTropical (WithTop K)`:

1. **Tropical Weight Matrices and Kleene Stabilization** (`Matrix.toMinTropical`,
   `Matrix.IsZeroDiagNonneg`, `Matrix.toMinTropical_pow_eq_pow_card_sub_one`):
   For a square weight matrix `W : Matrix V V (WithTop K)` with zero diagonal and nonnegative
   entries over an ordered additive commutative monoid `K`, the tropical matrix powers
   `W.toMinTropical ^ m` are entrywise antitone in `m`, preserve unit diagonal entries, and
   stabilize at `m = Fintype.card V - 1` (`P = W.toMinTropical ^ (Fintype.card V - 1)`), yielding
   `W.toMinTropical * P = P`, `P * W.toMinTropical = P`, `P * P = P`, and the triangle inequality
   on `MinTropical.untrop (P i j)`.
2. **Tropical Eigenvectors and Unique Eigenvalue Zero** (`Matrix.IsMinTropicalEigenvector`,
   `Matrix.IsMinTropicalEigenvalue`, `Matrix.isMinTropicalEigenvector_toMinTropical_col`,
   `Matrix.isMinTropicalEigenvalue_pow_card_sub_one_iff`):
   Every column of the metric closure `P = W.toMinTropical ^ (Fintype.card V - 1)` is a tropical
   eigenvector with eigenvalue `0` for both `P` and `W.toMinTropical`. When `V` is nonempty, `K`
   is a linearly ordered additive commutative group, and `P` has finite entries everywhere
   (`∀ i j, P i j ≠ 0`), `0` is the unique tropical eigenvalue of `P`.
3. **Simple-Graph Unit-Weight Tropical Adjacency Matrices** (`SimpleGraph.unitWeightMatrix`,
   `SimpleGraph.tropicalAdjMatrix`, `SimpleGraph.tropicalAdjMatrix_pow_apply`,
   `SimpleGraph.Connected.tropicalAdjMatrix_pow_card_sub_one_apply`,
   `SimpleGraph.Connected.isMinTropicalEigenvalue_pow_card_sub_one_iff`):
   The `m`-th tropical power of `G.tropicalAdjMatrix K` records truncated graph distances
   `G.dist i j` up to `m`, so for any finite connected graph `G`, `(G.tropicalAdjMatrix K) ^
   (Fintype.card V - 1)` recovers all pairwise graph distances `G.dist i j` and has unique
   tropical eigenvalue `0`.

## Main declarations

* `Matrix.toMinTropical`, `Matrix.IsZeroDiagNonneg`, `Matrix.toMinTropical_pow_succ_le`,
  `Matrix.toMinTropical_pow_eq_pow_card_sub_one`, `Matrix.mul_toMinTropical_pow_card_sub_one`,
  `Matrix.toMinTropical_pow_card_sub_one_mul`, `Matrix.toMinTropical_pow_card_sub_one_mul_self`,
  `Matrix.untrop_toMinTropical_pow_card_sub_one_le_add`
* `Matrix.IsMinTropicalEigenvector`, `Matrix.IsMinTropicalEigenvalue`,
  `Matrix.isMinTropicalEigenvector_pow_card_sub_one_col`,
  `Matrix.isMinTropicalEigenvector_toMinTropical_col`,
  `Matrix.isMinTropicalEigenvalue_pow_card_sub_one_iff`,
  `Matrix.isMinTropicalEigenvalue_const_iff`
* `SimpleGraph.unitWeightMatrix`, `SimpleGraph.tropicalAdjMatrix`,
  `SimpleGraph.tropicalAdjMatrix_pow_apply`, `SimpleGraph.Connected.dist_le_card_sub_one`,
  `SimpleGraph.Connected.tropicalAdjMatrix_pow_card_sub_one_apply`,
  `SimpleGraph.Connected.isMinTropicalEigenvalue_pow_card_sub_one_iff`,
  `SimpleGraph.isMinTropicalEigenvector_tropicalAdjMatrix_col`,
  `SimpleGraph.tropicalAdjMatrix_bot_fin_two_apply_zero_one`
-/

public section

namespace Matrix

section WeightMatrixDefs

variable {V K : Type*}

/-- Entrywise lift of an extended weight matrix `W : Matrix V V (WithTop K)` into the min-tropical
semiring carrier `Matrix V V (MinTropical (WithTop K))`. -/
def toMinTropical (W : Matrix V V (WithTop K)) : Matrix V V (MinTropical (WithTop K)) :=
  of fun i j ↦ MinTropical.trop (W i j)

/-- Definitional unfolding of `Matrix.toMinTropical`. -/
theorem toMinTropical_def (W : Matrix V V (WithTop K)) :
    W.toMinTropical = of fun i j ↦ MinTropical.trop (W i j) := by
  unfold toMinTropical
  rfl

/-- Entrywise evaluation of `Matrix.toMinTropical`. -/
@[simp, grind =]
theorem toMinTropical_apply (W : Matrix V V (WithTop K)) (i j : V) :
    W.toMinTropical i j = MinTropical.trop (W i j) := by
  unfold toMinTropical
  rfl

/-- Unwrapping an entry of `W.toMinTropical` recovers `W i j`. -/
@[grind =]
theorem untrop_toMinTropical_apply (W : Matrix V V (WithTop K)) (i j : V) :
    MinTropical.untrop (W.toMinTropical i j) = W i j := by
  rw [toMinTropical_apply, MinTropical.untrop_trop]

/-- An extended weight matrix `W : Matrix V V (WithTop K)` has zero diagonal and nonnegative
entries when `W i i = 0` for all `i` and `0 ≤ W i j` for all `i, j`. -/
def IsZeroDiagNonneg [Zero K] [LE K] (W : Matrix V V (WithTop K)) : Prop :=
  (∀ i, W i i = 0) ∧ ∀ i j, 0 ≤ W i j

/-- Definitional unfolding of `Matrix.IsZeroDiagNonneg`. -/
theorem isZeroDiagNonneg_def [Zero K] [LE K] (W : Matrix V V (WithTop K)) :
    W.IsZeroDiagNonneg = ((∀ i, W i i = 0) ∧ ∀ i j, 0 ≤ W i j) := by
  unfold IsZeroDiagNonneg
  rfl

/-- Logical characterization of `Matrix.IsZeroDiagNonneg`. -/
theorem isZeroDiagNonneg_iff [Zero K] [LE K] {W : Matrix V V (WithTop K)} :
    W.IsZeroDiagNonneg ↔ (∀ i, W i i = 0) ∧ ∀ i j, 0 ≤ W i j := by
  rw [isZeroDiagNonneg_def]

/-- Under `IsZeroDiagNonneg`, diagonal entries of `W.toMinTropical` equal the tropical unit `1`. -/
theorem IsZeroDiagNonneg.toMinTropical_diag [Zero K] [LE K] {W : Matrix V V (WithTop K)}
    (hW : W.IsZeroDiagNonneg) (i : V) : W.toMinTropical i i = 1 := by
  rw [toMinTropical_apply, hW.1 i, MinTropical.trop_zero]

/-- Under `IsZeroDiagNonneg`, every entry of `W.toMinTropical` is bounded below by `1`. -/
theorem IsZeroDiagNonneg.one_le_toMinTropical [Zero K] [Preorder K] {W : Matrix V V (WithTop K)}
    (hW : W.IsZeroDiagNonneg) (i j : V) : 1 ≤ W.toMinTropical i j :=
  hW.2 i j

end WeightMatrixDefs

section KleeneStabilization

variable {V K : Type*} [Fintype V] [DecidableEq V]
  [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- Diagonal entries of the zeroth tropical matrix power equal `1` (`MinTropical.trop 0`). -/
theorem toMinTropical_pow_zero_diag (W : Matrix V V (WithTop K)) (i : V) :
    (W.toMinTropical ^ 0) i i = 1 := by
  simp

/-- When `W` has zero diagonal, tropical matrix powers are entrywise antitone under `m ↦ m + 1`. -/
theorem toMinTropical_pow_succ_le {W : Matrix V V (WithTop K)} (hdiag : ∀ i, W i i = 0)
    (m : ℕ) (i j : V) :
    (W.toMinTropical ^ (m + 1)) i j ≤ (W.toMinTropical ^ m) i j := by
  rw [pow_succ, Matrix.mul_apply]
  have hj : W.toMinTropical j j = 1 := by
    rw [toMinTropical_apply, hdiag j, MinTropical.trop_zero]
  calc
    ∑ k : V, (W.toMinTropical ^ m) i k * W.toMinTropical k j
      ≤ (W.toMinTropical ^ m) i j * W.toMinTropical j j :=
        IdempotentSemiring.tsum_le_of_mem (Finset.mem_univ j)
    _ = (W.toMinTropical ^ m) i j := by rw [hj, mul_one]

/-- When `W` has zero diagonal, `m₁ ≤ m₂` implies `(A ^ m₂) i j ≤ (A ^ m₁) i j`. -/
theorem toMinTropical_pow_le_of_le {W : Matrix V V (WithTop K)} (hdiag : ∀ i, W i i = 0)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (i j : V) :
    (W.toMinTropical ^ m₂) i j ≤ (W.toMinTropical ^ m₁) i j := by
  induction hm with
  | refl => exact le_rfl
  | @step r _ ih => exact (toMinTropical_pow_succ_le hdiag r i j).trans ih

/-- Every tropical matrix power of a zero-diagonal nonnegative matrix has entries `≥ 1`. -/
theorem IsZeroDiagNonneg.one_le_toMinTropical_pow {W : Matrix V V (WithTop K)}
    (hW : W.IsZeroDiagNonneg) (m : ℕ) (i j : V) :
    1 ≤ (W.toMinTropical ^ m) i j := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact le_rfl
    · exact IdempotentSemiring.le_zero 1
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine IdempotentSemiring.le_tsum_iff.mpr fun k _ ↦ ?_
    simpa only [one_mul] using
      IdempotentSemiring.mul_le_mul_of_le (ih k) (hW.one_le_toMinTropical k j)

/-- Unwrapping `untrop`, every entry of `W.toMinTropical ^ m` is nonnegative in `WithTop K`. -/
theorem IsZeroDiagNonneg.zero_le_untrop_toMinTropical_pow {W : Matrix V V (WithTop K)}
    (hW : W.IsZeroDiagNonneg) (m : ℕ) (i j : V) :
    0 ≤ MinTropical.untrop ((W.toMinTropical ^ m) i j) :=
  hW.one_le_toMinTropical_pow m i j

/-- Diagonal entries of every tropical power `W.toMinTropical ^ m` remain equal to `1`. -/
theorem IsZeroDiagNonneg.toMinTropical_pow_diag {W : Matrix V V (WithTop K)}
    (hW : W.IsZeroDiagNonneg) (m : ℕ) (i : V) :
    (W.toMinTropical ^ m) i i = 1 :=
  le_antisymm
    ((toMinTropical_pow_le_of_le hW.1 (Nat.zero_le m) i i).trans
      (toMinTropical_pow_zero_diag W i).le)
    (hW.one_le_toMinTropical_pow m i i)

/-- Unwrapping `untrop`, diagonal entries of `W.toMinTropical ^ m` vanish for all `m`. -/
theorem IsZeroDiagNonneg.untrop_toMinTropical_pow_diag {W : Matrix V V (WithTop K)}
    (hW : W.IsZeroDiagNonneg) (m : ℕ) (i : V) :
    MinTropical.untrop ((W.toMinTropical ^ m) i i) = 0 := by
  rw [hW.toMinTropical_pow_diag, MinTropical.untrop_one]

private theorem exists_mem_sum_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (g : ι → MinTropical (WithTop K)) :
    ∃ x ∈ s, ∑ i ∈ s, g i = g x := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, Finset.sum_singleton g a⟩
  | cons a s has _ ih =>
    obtain ⟨b, hb, hsum⟩ := ih
    rw [Finset.sum_cons, hsum]
    rcases le_total (g a) (g b) with hab | hba
    · exact ⟨a, Finset.mem_cons_self a s, IdempotentSemiring.add_eq_left hab⟩
    · exact ⟨b, Finset.mem_cons_of_mem hb, IdempotentSemiring.add_eq_right hba⟩

private theorem pow_apply_le_prod_seq (A : Matrix V V (MinTropical (WithTop K))) :
    ∀ (m : ℕ) {i j : V} (f : Fin (m + 1) → V),
      f 0 = i → f (Fin.last m) = j →
      (A ^ m) i j ≤ ∏ t : Fin m, A (f t.castSucc) (f t.succ)
  | 0, i, j, f, hf0, hfl => by
    have hij : i = j := hf0.symm.trans hfl
    subst hij
    simp
  | m + 1, i, j, f, hf0, hfl => by
    rw [pow_succ, Matrix.mul_apply, Fin.prod_univ_castSucc]
    let k : V := f (Fin.last m).castSucc
    have hk : (A ^ m) i k ≤
        ∏ t : Fin m, A (f t.castSucc.castSucc) (f t.succ.castSucc) :=
      pow_apply_le_prod_seq A m (fun s ↦ f s.castSucc) hf0 rfl
    calc
      ∑ x : V, (A ^ m) i x * A x j
        ≤ (A ^ m) i k * A k j := IdempotentSemiring.tsum_le_of_mem (Finset.mem_univ k)
      _ ≤ (∏ t : Fin m, A (f t.castSucc.castSucc) (f t.succ.castSucc)) *
            A (f (Fin.last m).castSucc) (f (Fin.last m).succ) := by
          rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl, hfl]
          exact IdempotentSemiring.mul_mono_left hk (A k j)

private theorem exists_seq_pow_apply_eq [Nonempty V] (A : Matrix V V (MinTropical (WithTop K))) :
    ∀ (m : ℕ) {i j : V}, (A ^ m) i j ≠ 0 →
      ∃ f : Fin (m + 1) → V,
        f 0 = i ∧ f (Fin.last m) = j ∧
        (A ^ m) i j = ∏ t : Fin m, A (f t.castSucc) (f t.succ)
  | 0, i, j, hne => by
    rw [pow_zero, Matrix.one_apply] at hne
    by_cases hij : i = j
    · subst hij
      exact ⟨fun _ ↦ i, rfl, rfl, by simp⟩
    · exact absurd (ite_eq_right hij) hne
  | m + 1, i, j, hne => by
    rw [pow_succ, Matrix.mul_apply] at hne ⊢
    obtain ⟨k, _, hk⟩ :=
      exists_mem_sum_eq Finset.univ_nonempty (fun x : V ↦ (A ^ m) i x * A x j)
    rw [hk] at hne ⊢
    have hne_left : (A ^ m) i k ≠ 0 := fun h0 ↦ hne (by rw [h0, zero_mul])
    obtain ⟨g, hg0, hgl, hgeq⟩ := exists_seq_pow_apply_eq A m hne_left
    let f' : Fin (m + 1 + 1) → V := Fin.snoc g j
    have hf'_cs : ∀ s : Fin (m + 1), f' s.castSucc = g s := fun s ↦ by simp [f']
    have hf'_last : f' (Fin.last (m + 1)) = j := by simp [f']
    refine ⟨f', ?_, hf'_last, ?_⟩
    · simpa [f', Fin.snoc] using hg0
    · rw [Fin.prod_univ_castSucc]
      have hprod : (∏ t : Fin m, A (f' t.castSucc.castSucc) (f' t.castSucc.succ)) =
          ∏ t : Fin m, A (g t.castSucc) (g t.succ) :=
        Finset.prod_congr rfl fun t _ ↦ by
          have h1 : f' t.castSucc.castSucc = g t.castSucc := hf'_cs t.castSucc
          have h2 : f' t.castSucc.succ = g t.succ := hf'_cs t.succ
          rw [h1, h2]
      have hlast : A (f' (Fin.last m).castSucc) (f' (Fin.last m).succ) = A k j := by
        have h3 : f' (Fin.last m).castSucc = g (Fin.last m) := hf'_cs (Fin.last m)
        have h4 : f' (Fin.last m).succ = j := hf'_last
        rw [h3, h4, hgl]
      rw [hprod, hlast, hgeq]

private theorem prod_comp_le_prod_of_one_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ↪ κ) (h : κ → MinTropical (WithTop K)) (hone : ∀ x, 1 ≤ h x) :
    (∏ i : ι, h (e i)) ≤ ∏ x : κ, h x := by
  classical
  rw [← Finset.prod_map Finset.univ e h]
  exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _) fun x _ _ ↦ hone x

private theorem pow_card_sub_one_le_pow_card [Nonempty V] {W : Matrix V V (WithTop K)}
    (hW : W.IsZeroDiagNonneg) (i j : V) :
    (W.toMinTropical ^ (Fintype.card V - 1)) i j ≤
      (W.toMinTropical ^ Fintype.card V) i j := by
  let A := W.toMinTropical
  let n := Fintype.card V
  by_cases hzero : (A ^ n) i j = 0
  · rw [hzero]
    exact IdempotentSemiring.le_zero _
  · obtain ⟨f, hf0, hfl, hfeq⟩ := exists_seq_pow_apply_eq A n hzero
    have hcard : Fintype.card V < Fintype.card (Fin (n + 1)) := by simp [n]
    obtain ⟨x, y, hxy, hfxy⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    obtain ⟨a, b, hab, hfab⟩ : ∃ a b : Fin (n + 1), a < b ∧ f a = f b := by
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨x, y, hlt, hfxy⟩
      · exact ⟨y, x, hgt, hfxy.symm⟩
    have hab_val : a.val < b.val := hab
    have hb_lt : b.val < n + 1 := b.isLt
    let d : ℕ := b.val - a.val
    let m' : ℕ := n - d
    have hd_def : d = b.val - a.val := rfl
    have hm'_def : m' = n - d := rfl
    have hd_pos : 1 ≤ d := by omega
    have hm'_eq : m' + d = n := by omega
    have hm'_le : m' ≤ n - 1 := by omega
    let g : Fin (m' + 1) → V := fun s ↦
      if s.val ≤ a.val then
        f ⟨s.val, by omega⟩
      else
        f ⟨s.val + d, by have := s.isLt; omega⟩
    have hg0 : g 0 = i := by
      have h0 : (0 : Fin (m' + 1)).val ≤ a.val := Nat.zero_le _
      simpa [g, h0] using hf0
    have hgl : g (Fin.last m') = j := by
      dsimp only [g]
      split_ifs with hlast
      · rw [Fin.val_last] at hlast
        have hb_eq : b = Fin.last n := by
          ext
          rw [Fin.val_last]
          omega
        have ha_eq : (⟨(Fin.last m').val, by omega⟩ : Fin (n + 1)) = a := by
          ext
          simp only [Fin.val_last]
          omega
        rw [ha_eq, hfab, hb_eq, hfl]
      · have hidx : (⟨(Fin.last m').val + d, by simp only [Fin.val_last]; omega⟩ :
            Fin (n + 1)) = Fin.last n := by
          ext
          simp only [Fin.val_last]
          exact hm'_eq
        rw [hidx, hfl]
    let embFun : Fin m' → Fin n := fun t ↦
      if t.val < a.val then
        ⟨t.val, by omega⟩
      else
        ⟨t.val + d, by have := t.isLt; omega⟩
    let emb : Fin m' ↪ Fin n :=
      { toFun := embFun
        inj' := fun t₁ t₂ heq ↦ by
          have hv := congrArg Fin.val heq
          dsimp only [embFun] at hv
          ext
          by_cases h1 : t₁.val < a.val <;> by_cases h2 : t₂.val < a.val <;>
            simp only [h1, h2, ↓reduceIte] at hv <;> omega }
    have hemb : ∀ t : Fin m', emb t = embFun t := fun _ ↦ rfl
    have hstep : ∀ t : Fin m',
        A (g t.castSucc) (g t.succ) = A (f (emb t).castSucc) (f (emb t).succ) := fun t ↦ by
      rw [hemb t]
      have hcs : g t.castSucc = f (embFun t).castSucc := by
        dsimp only [g, embFun]
        by_cases ht : t.val < a.val
        · have hle : t.castSucc.val ≤ a.val := ht.le
          rw [ite_eq_left hle, ite_eq_left ht]
          rfl
        · by_cases hta : t.val = a.val
          · have hle : t.castSucc.val ≤ a.val := hta.le
            rw [ite_eq_left hle, ite_eq_right ht]
            have ha_fin : (⟨t.castSucc.val, by omega⟩ : Fin (n + 1)) = a := Fin.ext hta
            have hb_fin : ((⟨t.val + d, by have := t.isLt; omega⟩ : Fin n).castSucc) = b := by
              ext
              simp only [Fin.val_castSucc]
              omega
            rw [ha_fin, hb_fin, hfab]
          · have hnle : ¬ t.castSucc.val ≤ a.val := by
              rw [Fin.val_castSucc]
              omega
            rw [ite_eq_right hnle, ite_eq_right ht]
            rfl
      have hs : g t.succ = f (embFun t).succ := by
        dsimp only [g, embFun]
        by_cases ht : t.val < a.val
        · have hle : t.succ.val ≤ a.val := ht
          rw [ite_eq_left hle, ite_eq_left ht]
          rfl
        · have hnle : ¬ t.succ.val ≤ a.val := by
            rw [Fin.val_succ]
            omega
          rw [ite_eq_right hnle, ite_eq_right ht]
          congr 1
          ext
          simp only [Fin.val_succ]
          omega
      rw [hcs, hs]
    calc
      (A ^ (n - 1)) i j ≤ (A ^ m') i j := toMinTropical_pow_le_of_le hW.1 hm'_le i j
      _ ≤ ∏ t : Fin m', A (g t.castSucc) (g t.succ) := pow_apply_le_prod_seq A m' g hg0 hgl
      _ = ∏ t : Fin m', A (f (emb t).castSucc) (f (emb t).succ) :=
          Finset.prod_congr rfl fun t _ ↦ hstep t
      _ ≤ ∏ x : Fin n, A (f x.castSucc) (f x.succ) :=
          prod_comp_le_prod_of_one_le emb _ fun x ↦
            hW.one_le_toMinTropical (f x.castSucc) (f x.succ)
      _ = (A ^ n) i j := hfeq.symm

/-- Kleene stabilization of tropical matrix powers: for a zero-diagonal nonnegative matrix `W`,
`W.toMinTropical ^ m = W.toMinTropical ^ (Fintype.card V - 1)` for all
`m ≥ Fintype.card V - 1`. -/
theorem toMinTropical_pow_eq_pow_card_sub_one {W : Matrix V V (WithTop K)}
    (hW : W.IsZeroDiagNonneg) {m : ℕ} (hm : Fintype.card V - 1 ≤ m) :
    W.toMinTropical ^ m = W.toMinTropical ^ (Fintype.card V - 1) := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · ext i
    exact IsEmpty.elim hE i
  · have hn : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel Fintype.card_pos
    have hbase_step : W.toMinTropical ^ Fintype.card V =
        W.toMinTropical ^ (Fintype.card V - 1) := by
      ext i j
      refine le_antisymm ?_ (pow_card_sub_one_le_pow_card hW i j)
      rw [← hn]
      exact toMinTropical_pow_succ_le hW.1 (Fintype.card V - 1) i j
    induction hm with
    | refl => rfl
    | @step r _ ih => rw [pow_succ, ih, ← pow_succ, hn, hbase_step]

/-- Left tropical multiplication by `W.toMinTropical` fixes the metric closure
`W.toMinTropical ^ (Fintype.card V - 1)`. -/
theorem mul_toMinTropical_pow_card_sub_one {W : Matrix V V (WithTop K)}
    (hW : W.IsZeroDiagNonneg) :
    W.toMinTropical * W.toMinTropical ^ (Fintype.card V - 1) =
      W.toMinTropical ^ (Fintype.card V - 1) := by
  rw [← pow_succ']
  exact toMinTropical_pow_eq_pow_card_sub_one hW (Nat.le_succ _)

/-- Right tropical multiplication by `W.toMinTropical` fixes the metric closure
`W.toMinTropical ^ (Fintype.card V - 1)`. -/
theorem toMinTropical_pow_card_sub_one_mul {W : Matrix V V (WithTop K)}
    (hW : W.IsZeroDiagNonneg) :
    W.toMinTropical ^ (Fintype.card V - 1) * W.toMinTropical =
      W.toMinTropical ^ (Fintype.card V - 1) := by
  rw [← pow_succ]
  exact toMinTropical_pow_eq_pow_card_sub_one hW (Nat.le_succ _)

/-- Tropical idempotence (`P * P = P`) of the metric closure
`P = W.toMinTropical ^ (Fintype.card V - 1)`. -/
theorem toMinTropical_pow_card_sub_one_mul_self {W : Matrix V V (WithTop K)}
    (hW : W.IsZeroDiagNonneg) :
    W.toMinTropical ^ (Fintype.card V - 1) * W.toMinTropical ^ (Fintype.card V - 1) =
      W.toMinTropical ^ (Fintype.card V - 1) := by
  rw [← pow_add]
  exact toMinTropical_pow_eq_pow_card_sub_one hW (Nat.le_add_left _ _)

/-- Tropical multiplicative triangle inequality for entries of
`P = W.toMinTropical ^ (Fintype.card V - 1)`. -/
theorem toMinTropical_pow_card_sub_one_le_mul {W : Matrix V V (WithTop K)}
    (hW : W.IsZeroDiagNonneg) (i k j : V) :
    (W.toMinTropical ^ (Fintype.card V - 1)) i j ≤
      (W.toMinTropical ^ (Fintype.card V - 1)) i k *
        (W.toMinTropical ^ (Fintype.card V - 1)) k j := by
  let P := W.toMinTropical ^ (Fintype.card V - 1)
  have hPP : P * P = P := toMinTropical_pow_card_sub_one_mul_self hW
  calc
    P i j = (P * P) i j := by rw [hPP]
    _ = ∑ x : V, P i x * P x j := Matrix.mul_apply
    _ ≤ P i k * P k j := IdempotentSemiring.tsum_le_of_mem (Finset.mem_univ k)

/-- Additive triangle inequality in `WithTop K` for unwrapped entries of the shortest-path matrix
`P = W.toMinTropical ^ (Fintype.card V - 1)`. -/
theorem untrop_toMinTropical_pow_card_sub_one_le_add {W : Matrix V V (WithTop K)}
    (hW : W.IsZeroDiagNonneg) (i k j : V) :
    MinTropical.untrop ((W.toMinTropical ^ (Fintype.card V - 1)) i j) ≤
      MinTropical.untrop ((W.toMinTropical ^ (Fintype.card V - 1)) i k) +
        MinTropical.untrop ((W.toMinTropical ^ (Fintype.card V - 1)) k j) :=
  toMinTropical_pow_card_sub_one_le_mul hW i k j

end KleeneStabilization

section TropicalEigenvalues

/-- A vector `v : V → MinTropical (WithTop K)` with at least one finite entry (`v i ≠ 0`) is a
min-tropical eigenvector of `M` with eigenvalue `μ : K` when
`M.mulVec v = MinTropical.trop (μ : WithTop K) • v`. -/
def IsMinTropicalEigenvector {V K : Type*} [Fintype V] [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] (M : Matrix V V (MinTropical (WithTop K))) (μ : K)
    (v : V → MinTropical (WithTop K)) : Prop :=
  (∃ i, v i ≠ 0) ∧ M.mulVec v = MinTropical.trop (μ : WithTop K) • v

/-- Definitional unfolding of `Matrix.IsMinTropicalEigenvector`. -/
theorem isMinTropicalEigenvector_def {V K : Type*} [Fintype V] [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] (M : Matrix V V (MinTropical (WithTop K))) (μ : K)
    (v : V → MinTropical (WithTop K)) :
    M.IsMinTropicalEigenvector μ v =
      ((∃ i, v i ≠ 0) ∧ M.mulVec v = MinTropical.trop (μ : WithTop K) • v) := by
  unfold IsMinTropicalEigenvector
  rfl

/-- Logical characterization of `Matrix.IsMinTropicalEigenvector`. -/
theorem isMinTropicalEigenvector_iff {V K : Type*} [Fintype V] [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] {M : Matrix V V (MinTropical (WithTop K))} {μ : K}
    {v : V → MinTropical (WithTop K)} :
    M.IsMinTropicalEigenvector μ v ↔
      (∃ i, v i ≠ 0) ∧ M.mulVec v = MinTropical.trop (μ : WithTop K) • v := by
  rw [isMinTropicalEigenvector_def]

/-- Scalar `μ : K` is a min-tropical eigenvalue of `M` when `M` admits a min-tropical eigenvector
with eigenvalue `μ`. -/
def IsMinTropicalEigenvalue {V K : Type*} [Fintype V] [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] (M : Matrix V V (MinTropical (WithTop K))) (μ : K) : Prop :=
  ∃ v, M.IsMinTropicalEigenvector μ v

/-- Definitional unfolding of `Matrix.IsMinTropicalEigenvalue`. -/
theorem isMinTropicalEigenvalue_def {V K : Type*} [Fintype V] [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] (M : Matrix V V (MinTropical (WithTop K))) (μ : K) :
    M.IsMinTropicalEigenvalue μ = ∃ v, M.IsMinTropicalEigenvector μ v := by
  unfold IsMinTropicalEigenvalue
  rfl

/-- Logical characterization of `Matrix.IsMinTropicalEigenvalue`. -/
theorem isMinTropicalEigenvalue_iff {V K : Type*} [Fintype V] [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] {M : Matrix V V (MinTropical (WithTop K))} {μ : K} :
    M.IsMinTropicalEigenvalue μ ↔ ∃ v, M.IsMinTropicalEigenvector μ v := by
  rw [isMinTropicalEigenvalue_def]

private theorem minTropical_one_ne_zero {K : Type*} [Zero K] :
    (1 : MinTropical (WithTop K)) ≠ 0 := by
  intro h
  have := congrArg MinTropical.untrop h
  exact WithTop.coe_ne_top this

/-- Every column of `P = W.toMinTropical ^ (Fintype.card V - 1)` is a min-tropical eigenvector of
`P` with eigenvalue `0`. -/
theorem isMinTropicalEigenvector_pow_card_sub_one_col {V K : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K] {W : Matrix V V (WithTop K)}
    (hW : W.IsZeroDiagNonneg) (k : V) :
    (W.toMinTropical ^ (Fintype.card V - 1)).IsMinTropicalEigenvector 0
      (fun i ↦ (W.toMinTropical ^ (Fintype.card V - 1)) i k) := by
  let P := W.toMinTropical ^ (Fintype.card V - 1)
  refine ⟨⟨k, ?_⟩, ?_⟩
  · dsimp only
    rw [hW.toMinTropical_pow_diag (Fintype.card V - 1) k]
    exact minTropical_one_ne_zero
  · ext i
    have hPP : P * P = P := toMinTropical_pow_card_sub_one_mul_self hW
    calc
      (P.mulVec fun x ↦ P x k) i = (P * P) i k := rfl
      _ = P i k := by rw [hPP]
      _ = (MinTropical.trop ((0 : K) : WithTop K) • fun x ↦ P x k) i := by
          simp [Pi.smul_apply]

/-- Every column of the shortest-path matrix `P = W.toMinTropical ^ (Fintype.card V - 1)` is a
min-tropical eigenvector of `W.toMinTropical` with eigenvalue `0`. -/
theorem isMinTropicalEigenvector_toMinTropical_col {V K : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K] {W : Matrix V V (WithTop K)}
    (hW : W.IsZeroDiagNonneg) (k : V) :
    W.toMinTropical.IsMinTropicalEigenvector 0
      (fun i ↦ (W.toMinTropical ^ (Fintype.card V - 1)) i k) := by
  let P := W.toMinTropical ^ (Fintype.card V - 1)
  refine ⟨⟨k, ?_⟩, ?_⟩
  · dsimp only
    rw [hW.toMinTropical_pow_diag (Fintype.card V - 1) k]
    exact minTropical_one_ne_zero
  · ext i
    have hAP : W.toMinTropical * P = P := mul_toMinTropical_pow_card_sub_one hW
    calc
      (W.toMinTropical.mulVec fun x ↦ P x k) i = (W.toMinTropical * P) i k := rfl
      _ = P i k := by rw [hAP]
      _ = (MinTropical.trop ((0 : K) : WithTop K) • fun x ↦ P x k) i := by
          simp [Pi.smul_apply]

/-- On a nonempty finite vertex set, any zero-diagonal nonnegative matrix admits `0` as a
min-tropical eigenvalue. -/
theorem isMinTropicalEigenvalue_zero_toMinTropical {V K : Type*} [Fintype V]
    [Nonempty V] [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    {W : Matrix V V (WithTop K)} (hW : W.IsZeroDiagNonneg) :
    W.toMinTropical.IsMinTropicalEigenvalue 0 := by
  classical
  obtain ⟨k⟩ := ‹Nonempty V›
  exact ⟨_, isMinTropicalEigenvector_toMinTropical_col hW k⟩

/-- When `V` is nonempty, `K` is a linearly ordered additive commutative group, `W` has zero
diagonal and nonnegative entries, and `P = W.toMinTropical ^ (Fintype.card V - 1)` has finite
entries everywhere (`∀ i j, P i j ≠ 0`), `0` is the unique min-tropical eigenvalue of `P`. -/
theorem isMinTropicalEigenvalue_pow_card_sub_one_iff {V K : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {W : Matrix V V (WithTop K)} (hW : W.IsZeroDiagNonneg)
    (hconn : ∀ i j, (W.toMinTropical ^ (Fintype.card V - 1)) i j ≠ 0) {μ : K} :
    (W.toMinTropical ^ (Fintype.card V - 1)).IsMinTropicalEigenvalue μ ↔ μ = 0 := by
  let P := W.toMinTropical ^ (Fintype.card V - 1)
  constructor
  · rintro ⟨v, ⟨i₀, hi₀⟩, hv⟩
    have hv_ne : ∀ i : V, v i ≠ 0 := fun i hv0 ↦ by
      have hmul : (P.mulVec v) i = 0 := by
        rw [congrFun hv i, Pi.smul_apply, smul_eq_mul, hv0, mul_zero]
      have hle : (P.mulVec v) i ≤ P i i₀ * v i₀ :=
        IdempotentSemiring.tsum_le_of_mem (Finset.mem_univ i₀)
      rw [hmul, IdempotentSemiring.zero_le_iff] at hle
      have hp_ne : MinTropical.untrop (P i i₀) ≠ ⊤ := fun htop ↦
        hconn i i₀ (MinTropical.untrop_injective htop)
      have hv_ne₀ : MinTropical.untrop (v i₀) ≠ ⊤ := fun htop ↦
        hi₀ (MinTropical.untrop_injective htop)
      exact WithTop.add_ne_top.mpr ⟨hp_ne, hv_ne₀⟩ (congrArg MinTropical.untrop hle)
    have hu_ex : ∀ i : V, ∃ a : K, v i = MinTropical.trop (a : WithTop K) := fun i ↦ by
      rcases h : MinTropical.untrop (v i) with _ | a
      · exact absurd (MinTropical.untrop_injective h) (hv_ne i)
      · exact ⟨a, MinTropical.untrop_injective h⟩
    choose u hu using hu_ex
    have hp_ex : ∀ i j : V, ∃ a : K, P i j = MinTropical.trop (a : WithTop K) := fun i j ↦ by
      rcases h : MinTropical.untrop (P i j) with _ | a
      · exact absurd (MinTropical.untrop_injective h) (hconn i j)
      · exact ⟨a, MinTropical.untrop_injective h⟩
    choose p hp using hp_ex
    obtain ⟨i₁⟩ := ‹Nonempty V›
    have hμ_le : μ ≤ 0 := by
      have hdiag : P i₁ i₁ = 1 := hW.toMinTropical_pow_diag (Fintype.card V - 1) i₁
      have h1 : MinTropical.trop ((μ + u i₁ : K) : WithTop K) ≤
          MinTropical.trop (u i₁ : WithTop K) := by
        calc
          MinTropical.trop ((μ + u i₁ : K) : WithTop K)
            = MinTropical.trop (μ : WithTop K) * v i₁ := by
                rw [hu i₁, ← MinTropical.trop_add, WithTop.coe_add]
          _ = (P.mulVec v) i₁ := by rw [congrFun hv i₁, Pi.smul_apply, smul_eq_mul]
          _ ≤ P i₁ i₁ * v i₁ := IdempotentSemiring.tsum_le_of_mem (Finset.mem_univ i₁)
          _ = MinTropical.trop (u i₁ : WithTop K) := by
                rw [hdiag, one_mul, hu i₁]
      have h2 : μ + u i₁ ≤ u i₁ := WithTop.coe_le_coe.mp h1
      simpa using add_le_add_right h2 (-u i₁)
    obtain ⟨istar, _, histar⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
    have h0_le : 0 ≤ μ := by
      have hall : MinTropical.trop (u istar : WithTop K) ≤ (P.mulVec v) istar := by
        refine IdempotentSemiring.le_tsum_iff.mpr fun j _ ↦ ?_
        have hp_nonneg : 0 ≤ p istar j := by
          have h0 : (0 : WithTop K) ≤ MinTropical.untrop (P istar j) :=
            hW.zero_le_untrop_toMinTropical_pow (Fintype.card V - 1) istar j
          rw [hp istar j, MinTropical.untrop_trop] at h0
          exact WithTop.coe_le_coe.mp h0
        have hsum_le : u istar ≤ p istar j + u j := by
          simpa only [zero_add] using add_le_add hp_nonneg (histar j (Finset.mem_univ j))
        calc
          MinTropical.trop (u istar : WithTop K)
            ≤ MinTropical.trop ((p istar j + u j : K) : WithTop K) :=
              WithTop.coe_le_coe.mpr hsum_le
          _ = P istar j * v j := by
              rw [hp istar j, hu j, ← MinTropical.trop_add, WithTop.coe_add]
      have hrhs : (P.mulVec v) istar = MinTropical.trop ((μ + u istar : K) : WithTop K) := by
        rw [congrFun hv istar, Pi.smul_apply, smul_eq_mul, hu istar, ← MinTropical.trop_add,
          WithTop.coe_add]
      rw [hrhs] at hall
      have h2 : u istar ≤ μ + u istar := WithTop.coe_le_coe.mp hall
      simpa using add_le_add_right h2 (-u istar)
    exact le_antisymm hμ_le h0_le
  · rintro rfl
    obtain ⟨k⟩ := ‹Nonempty V›
    exact ⟨_, isMinTropicalEigenvector_pow_card_sub_one_col hW k⟩

/-- Sharpness of the zero-diagonal hypothesis: the constant matrix on a nonempty finite index set
`V` with every entry equal to `MinTropical.trop (c : WithTop K)` has unique min-tropical eigenvalue
`c`. -/
theorem isMinTropicalEigenvalue_const_iff {V K : Type*} [Fintype V] [Nonempty V]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K] (c μ : K) :
    (of fun (_ _ : V) ↦ MinTropical.trop (c : WithTop K)).IsMinTropicalEigenvalue μ ↔
      μ = c := by
  let M : Matrix V V (MinTropical (WithTop K)) :=
    of fun _ _ ↦ MinTropical.trop (c : WithTop K)
  constructor
  · rintro ⟨v, ⟨i₀, hi₀⟩, hv⟩
    have hmin_ne : (∑ j : V, v j) ≠ 0 := fun h0 ↦ by
      have := (IdempotentSemiring.tsum_eq_zero_iff.mp h0) i₀ (Finset.mem_univ i₀)
      exact hi₀ this
    rcases hsum : MinTropical.untrop (∑ j : V, v j) with _ | s
    · exact absurd (MinTropical.untrop_injective hsum) hmin_ne
    · have hs : ∑ j : V, v j = MinTropical.trop (s : WithTop K) :=
        MinTropical.untrop_injective hsum
      have hrow : ∀ i : V, (M.mulVec v) i = MinTropical.trop ((c + s : K) : WithTop K) :=
        fun i ↦ by
          calc
            (M.mulVec v) i = ∑ j : V, MinTropical.trop (c : WithTop K) * v j := rfl
            _ = MinTropical.trop (c : WithTop K) * ∑ j : V, v j := (Finset.mul_sum ..).symm
            _ = MinTropical.trop ((c + s : K) : WithTop K) := by
                rw [hs, ← MinTropical.trop_add, WithTop.coe_add]
      have hvi : ∀ i : V, MinTropical.trop (μ : WithTop K) * v i =
          MinTropical.trop ((c + s : K) : WithTop K) := fun i ↦ by
        rw [← hrow i, congrFun hv i, Pi.smul_apply, smul_eq_mul]
      have hsum_mul : MinTropical.trop (μ : WithTop K) * ∑ j : V, v j =
          ∑ j : V, MinTropical.trop ((c + s : K) : WithTop K) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ hvi j
      obtain ⟨x, _, hx⟩ := exists_mem_sum_eq Finset.univ_nonempty
        (fun _ : V ↦ MinTropical.trop ((c + s : K) : WithTop K))
      rw [hx, hs, ← MinTropical.trop_add, WithTop.coe_add] at hsum_mul
      have heq : μ + s = c + s :=
        WithTop.coe_inj.mp (congrArg MinTropical.untrop hsum_mul)
      exact add_right_cancel heq
  · rintro rfl
    obtain ⟨i₀⟩ := ‹Nonempty V›
    refine ⟨fun _ ↦ 1, ⟨i₀, minTropical_one_ne_zero⟩, ?_⟩
    ext i
    obtain ⟨x, _, hx⟩ := exists_mem_sum_eq Finset.univ_nonempty
      (fun _ : V ↦ MinTropical.trop (μ : WithTop K) * 1)
    change (∑ j : V, MinTropical.trop (μ : WithTop K) * 1) = _
    rw [hx]
    simp [Pi.smul_apply]

/-- Concrete witness on `Fin 2` over `ℝ` of a matrix with negative diagonal entries whose unique
min-tropical eigenvalue is `-1 ≠ 0`. -/
theorem exists_isMinTropicalEigenvalue_ne_zero :
    ∃ M : Matrix (Fin 2) (Fin 2) (MinTropical (WithTop ℝ)),
      M.IsMinTropicalEigenvalue (-1) ∧ ¬ M.IsMinTropicalEigenvalue 0 := by
  refine ⟨of fun _ _ ↦ MinTropical.trop ((-1 : ℝ) : WithTop ℝ), ?_, ?_⟩
  · rw [isMinTropicalEigenvalue_const_iff]
  · rw [isMinTropicalEigenvalue_const_iff]
    norm_num

end TropicalEigenvalues

end Matrix

namespace SimpleGraph

section UnitWeightDefs

/-- Unit-weight extended matrix of a simple graph `G`: diagonal entries are `0`, adjacent off-
diagonal entries are `1`, and non-adjacent distinct entries are `⊤`. -/
noncomputable def unitWeightMatrix {V : Type*} (G : SimpleGraph V) (K : Type*) [Zero K] [One K] :
    Matrix V V (WithTop K) := by
  classical
  exact Matrix.of fun i j ↦ if i = j then 0 else if G.Adj i j then 1 else ⊤

/-- Matrix characterization of `SimpleGraph.unitWeightMatrix` with explicit decidability
instances. -/
theorem unitWeightMatrix_def {V : Type*} (G : SimpleGraph V) (K : Type*) [Zero K] [One K]
    [DecidableEq V] [DecidableRel G.Adj] :
    G.unitWeightMatrix K =
      Matrix.of fun i j ↦ if i = j then 0 else if G.Adj i j then 1 else ⊤ := by
  unfold unitWeightMatrix
  ext i j
  simp only [Matrix.of_apply]
  by_cases hij : i = j <;> by_cases hadj : G.Adj i j <;> simp [hij, hadj]

end UnitWeightDefs

section UnitWeightAPI

variable {V : Type*} (G : SimpleGraph V) (K : Type*)

/-- Entrywise evaluation of `SimpleGraph.unitWeightMatrix` with explicit decidability instances. -/
theorem unitWeightMatrix_apply [Zero K] [One K] [DecidableEq V] [DecidableRel G.Adj] (i j : V) :
    G.unitWeightMatrix K i j = if i = j then 0 else if G.Adj i j then 1 else ⊤ := by
  rw [unitWeightMatrix_def, Matrix.of_apply]

/-- Diagonal entries of `G.unitWeightMatrix K` vanish. -/
@[simp, grind =]
theorem unitWeightMatrix_self [Zero K] [One K] (i : V) :
    G.unitWeightMatrix K i i = 0 := by
  classical
  simp [unitWeightMatrix_apply]

/-- Adjacent vertices have unit weight `1` in `G.unitWeightMatrix K`. -/
theorem unitWeightMatrix_of_adj [Zero K] [One K] {i j : V} (h : G.Adj i j) :
    G.unitWeightMatrix K i j = 1 := by
  classical
  simp [unitWeightMatrix_apply, h, h.ne]

/-- Distinct non-adjacent vertices have infinite weight `⊤` in `G.unitWeightMatrix K`. -/
theorem unitWeightMatrix_of_ne_of_not_adj [Zero K] [One K] {i j : V} (hne : i ≠ j)
    (hnadj : ¬ G.Adj i j) :
    G.unitWeightMatrix K i j = ⊤ := by
  classical
  simp [unitWeightMatrix_apply, hne, hnadj]

/-- Whenever `0 ≤ (1 : K)`, the unit-weight matrix `G.unitWeightMatrix K` has zero diagonal and
nonnegative entries. -/
theorem isZeroDiagNonneg_unitWeightMatrix [Zero K] [One K] [Preorder K] [ZeroLEOneClass K] :
    (G.unitWeightMatrix K).IsZeroDiagNonneg := by
  classical
  refine ⟨G.unitWeightMatrix_self K, fun i j ↦ ?_⟩
  rw [unitWeightMatrix_apply]
  split_ifs
  · exact le_rfl
  · exact WithTop.coe_le_coe.mpr zero_le_one
  · exact le_top

/-- Min-tropical adjacency matrix of a simple graph `G`, obtained by applying
`Matrix.toMinTropical` to `G.unitWeightMatrix K`. -/
noncomputable def tropicalAdjMatrix [Zero K] [One K] : Matrix V V (MinTropical (WithTop K)) :=
  (G.unitWeightMatrix K).toMinTropical

/-- Definitional unfolding of `SimpleGraph.tropicalAdjMatrix`. -/
theorem tropicalAdjMatrix_def [Zero K] [One K] :
    G.tropicalAdjMatrix K = (G.unitWeightMatrix K).toMinTropical := by
  unfold tropicalAdjMatrix
  rfl

/-- Entrywise evaluation of `SimpleGraph.tropicalAdjMatrix`. -/
@[simp, grind =]
theorem tropicalAdjMatrix_apply [Zero K] [One K] (i j : V) :
    G.tropicalAdjMatrix K i j = MinTropical.trop (G.unitWeightMatrix K i j) := by
  rw [tropicalAdjMatrix_def, Matrix.toMinTropical_apply]

/-- Diagonal entries of `G.tropicalAdjMatrix K` equal the tropical multiplicative unit `1`. -/
@[grind =]
theorem tropicalAdjMatrix_self [Zero K] [One K] (i : V) :
    G.tropicalAdjMatrix K i i = 1 := by
  simp [tropicalAdjMatrix_apply]

/-- Adjacent vertices have entry `MinTropical.trop 1` in `G.tropicalAdjMatrix K`. -/
theorem tropicalAdjMatrix_of_adj [Zero K] [One K] {i j : V} (h : G.Adj i j) :
    G.tropicalAdjMatrix K i j = MinTropical.trop 1 := by
  rw [tropicalAdjMatrix_apply, G.unitWeightMatrix_of_adj K h]

/-- Distinct non-adjacent vertices have tropical zero entry `0` (`MinTropical.trop ⊤`) in
`G.tropicalAdjMatrix K`. -/
theorem tropicalAdjMatrix_of_ne_of_not_adj [Zero K] [One K] {i j : V} (hne : i ≠ j)
    (hnadj : ¬ G.Adj i j) :
    G.tropicalAdjMatrix K i j = 0 := by
  rw [tropicalAdjMatrix_apply, G.unitWeightMatrix_of_ne_of_not_adj K hne hnadj,
    MinTropical.trop_top]

end UnitWeightAPI

section GraphMetricPowers

/-- For every `m : ℕ`, the `(i, j)`-entry of `(G.tropicalAdjMatrix K) ^ m` equals
`MinTropical.trop (G.dist i j : K)` when `G.edist i j ≤ m`, and `0` (`MinTropical.trop ⊤`) when
`m < G.edist i j`. -/
theorem tropicalAdjMatrix_pow_apply {V K : Type*} [Fintype V] [DecidableEq V]
    [Semiring K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : SimpleGraph V) (m : ℕ) (i j : V) :
    ((G.tropicalAdjMatrix K) ^ m) i j =
      if G.edist i j ≤ m then MinTropical.trop ((G.dist i j : K) : WithTop K) else 0 := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  | succ m ih =>
    refine le_antisymm ?_ ?_
    · split_ifs with hle
      · by_cases hle_m : G.edist i j ≤ m
        · have hstep := Matrix.toMinTropical_pow_succ_le (G.unitWeightMatrix_self K) m i j
          rw [← G.tropicalAdjMatrix_def K] at hstep
          exact hstep.trans (by rw [ih j, ite_eq_left hle_m])
        · have heq : G.edist i j = (m + 1 : ℕ) := by
            have hne_top : G.edist i j ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
            obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hne_top
            rw [← hd] at hle hle_m ⊢
            norm_cast at hle hle_m ⊢
            omega
          have hdist_ij : G.dist i j = m + 1 := by
            rw [dist, heq]
            rfl
          obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe (by exact_mod_cast heq)
          have hrev_len : p.reverse.length = m + 1 := by rw [Walk.length_reverse, hp]
          cases hrev : p.reverse with
          | nil =>
            rw [hrev] at hrev_len
            simp at hrev_len
          | @cons _ k _ hadj q =>
            rw [hrev, Walk.length_cons] at hrev_len
            have hq_len : q.reverse.length = m := by
              rw [Walk.length_reverse]
              omega
            have hed_ik : G.edist i k ≤ m := by
              calc
                G.edist i k ≤ q.reverse.length := edist_le q.reverse
                _ = m := by exact_mod_cast hq_len
            have hdist_ik : G.dist i k ≤ m := by
              calc
                G.dist i k ≤ q.reverse.length := dist_le q.reverse
                _ = m := hq_len
            rw [pow_succ, Matrix.mul_apply]
            calc
              ∑ x : V, ((G.tropicalAdjMatrix K) ^ m) i x * G.tropicalAdjMatrix K x j
                ≤ ((G.tropicalAdjMatrix K) ^ m) i k * G.tropicalAdjMatrix K k j :=
                  IdempotentSemiring.tsum_le_of_mem (Finset.mem_univ k)
              _ = MinTropical.trop ((G.dist i k : K) : WithTop K) *
                    MinTropical.trop (1 : WithTop K) := by
                  rw [ih k, ite_eq_left hed_ik, G.tropicalAdjMatrix_of_adj K hadj.symm]
              _ = MinTropical.trop (((G.dist i k + 1 : ℕ) : K) : WithTop K) := by
                  rw [← MinTropical.trop_add]
                  simp only [Nat.cast_add, Nat.cast_one, WithTop.coe_add, WithTop.coe_one]
              _ ≤ MinTropical.trop ((G.dist i j : K) : WithTop K) := by
                  refine WithTop.coe_le_coe.mpr ?_
                  exact_mod_cast (by omega : G.dist i k + 1 ≤ G.dist i j)
      · exact IdempotentSemiring.le_zero _
    · rw [pow_succ, Matrix.mul_apply]
      refine IdempotentSemiring.le_tsum_iff.mpr fun k _ ↦ ?_
      rw [ih k]
      by_cases hed_ik : G.edist i k ≤ m
      · rw [ite_eq_left hed_ik]
        have hreach_ik : G.Reachable i k :=
          reachable_of_edist_ne_top (ne_top_of_le_ne_top (by simp) hed_ik)
        by_cases hkj : k = j
        · subst hkj
          have hed_ij : G.edist i k ≤ (m + 1 : ℕ) :=
            hed_ik.trans (by exact_mod_cast Nat.le_succ m)
          rw [ite_eq_left hed_ij, G.tropicalAdjMatrix_self K, mul_one]
        · by_cases hadj : G.Adj k j
          · have hed_ij : G.edist i j ≤ (m + 1 : ℕ) := by
              calc
                G.edist i j ≤ G.edist i k + G.edist k j := SimpleGraph.edist_triangle
                _ ≤ (m : ℕ∞) + 1 := by
                    rw [edist_eq_one_iff_adj.mpr hadj]
                    exact add_le_add hed_ik le_rfl
                _ = ((m + 1 : ℕ) : ℕ∞) := by norm_cast
            have htri : G.dist i j ≤ G.dist i k + 1 := by
              simpa [dist_eq_one_iff_adj.mpr hadj] using hreach_ik.dist_triangle_left j
            rw [ite_eq_left hed_ij, G.tropicalAdjMatrix_of_adj K hadj, ← MinTropical.trop_add]
            change MinTropical.trop ((G.dist i j : K) : WithTop K) ≤
              MinTropical.trop (((G.dist i k : K) + 1 : K) : WithTop K)
            refine WithTop.coe_le_coe.mpr ?_
            exact_mod_cast htri
          · rw [G.tropicalAdjMatrix_of_ne_of_not_adj K hkj hadj, mul_zero]
            exact IdempotentSemiring.le_zero _
      · rw [ite_eq_right hed_ik, zero_mul]
        exact IdempotentSemiring.le_zero _

/-- In any finite connected simple graph `G`, pairwise distances satisfy
`G.dist i j ≤ Fintype.card V - 1`. -/
theorem Connected.dist_le_card_sub_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (i j : V) :
    G.dist i j ≤ Fintype.card V - 1 := by
  obtain ⟨p, hp, hlen⟩ := hG.exists_path_of_dist i j
  have hlt : p.length < Fintype.card V := hp.length_lt
  omega

/-- For a finite connected simple graph `G`, the `(Fintype.card V - 1)`-th tropical power of
`G.tropicalAdjMatrix K` computes exact shortest-path graph distances `G.dist i j`. -/
theorem Connected.tropicalAdjMatrix_pow_card_sub_one_apply {V K : Type*} [Fintype V]
    [DecidableEq V] [Semiring K] [LinearOrder K] [IsStrictOrderedRing K]
    {G : SimpleGraph V} (hG : G.Connected) (i j : V) :
    ((G.tropicalAdjMatrix K) ^ (Fintype.card V - 1)) i j =
      MinTropical.trop ((G.dist i j : K) : WithTop K) := by
  rw [G.tropicalAdjMatrix_pow_apply (Fintype.card V - 1) i j]
  have hed : G.edist i j ≤ (Fintype.card V - 1 : ℕ) := by
    rw [← (hG i j).coe_dist_eq_edist]
    exact_mod_cast hG.dist_le_card_sub_one i j
  exact ite_eq_left hed

/-- Every column of `(G.tropicalAdjMatrix K) ^ (Fintype.card V - 1)` is a min-tropical eigenvector
of `G.tropicalAdjMatrix K` with eigenvalue `0`. -/
theorem isMinTropicalEigenvector_tropicalAdjMatrix_col {V K : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K] [One K] [ZeroLEOneClass K]
    (G : SimpleGraph V) (k : V) :
    (G.tropicalAdjMatrix K).IsMinTropicalEigenvector 0
      (fun i ↦ ((G.tropicalAdjMatrix K) ^ (Fintype.card V - 1)) i k) :=
  Matrix.isMinTropicalEigenvector_toMinTropical_col (G.isZeroDiagNonneg_unitWeightMatrix K) k

/-- For any finite connected simple graph `G` over a linearly ordered ring `K`, `0` is the unique
min-tropical eigenvalue of `(G.tropicalAdjMatrix K) ^ (Fintype.card V - 1)`. -/
theorem Connected.isMinTropicalEigenvalue_pow_card_sub_one_iff {V K : Type*} [Fintype V]
    [DecidableEq V] [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    {G : SimpleGraph V} (hG : G.Connected) {μ : K} :
    ((G.tropicalAdjMatrix K) ^ (Fintype.card V - 1)).IsMinTropicalEigenvalue μ ↔ μ = 0 := by
  have := hG.nonempty
  refine Matrix.isMinTropicalEigenvalue_pow_card_sub_one_iff
    (G.isZeroDiagNonneg_unitWeightMatrix K) (fun i j ↦ ?_)
  rw [← G.tropicalAdjMatrix_def K, hG.tropicalAdjMatrix_pow_card_sub_one_apply i j]
  intro h
  exact WithTop.coe_ne_top (congrArg MinTropical.untrop h)

/-- On the empty graph `⊥ : SimpleGraph V`, off-diagonal entries of every tropical power
`((⊥ : SimpleGraph V).tropicalAdjMatrix K) ^ m` equal tropical zero `0` (`MinTropical.trop ⊤`). -/
theorem tropicalAdjMatrix_bot_pow_apply_of_ne {V K : Type*} [Fintype V] [DecidableEq V]
    [Semiring K] [LinearOrder K] [IsStrictOrderedRing K] {i j : V} (hne : i ≠ j) (m : ℕ) :
    (((⊥ : SimpleGraph V).tropicalAdjMatrix K) ^ m) i j = 0 := by
  rw [(⊥ : SimpleGraph V).tropicalAdjMatrix_pow_apply m i j, edist_bot_of_ne hne]
  have hnot : ¬ (⊤ : ℕ∞) ≤ (m : ℕ∞) := by simp
  exact ite_eq_right hnot

/-- Sharpness of connectedness on `Fin 2`: for the disconnected graph `⊥ : SimpleGraph (Fin 2)`,
the off-diagonal entry of the metric closure at `(0, 1)` equals `0` (`MinTropical.trop ⊤`). -/
theorem tropicalAdjMatrix_bot_fin_two_apply_zero_one :
    (((⊥ : SimpleGraph (Fin 2)).tropicalAdjMatrix ℝ) ^ (Fintype.card (Fin 2) - 1)) 0 1 = 0 :=
  tropicalAdjMatrix_bot_pow_apply_of_ne (by decide) _

end GraphMetricPowers

end SimpleGraph
