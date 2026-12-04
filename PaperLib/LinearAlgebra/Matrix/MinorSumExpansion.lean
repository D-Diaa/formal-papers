module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Minor Sum Expansion, Adjugate Expansions, and Jacobi's Formula

This module develops square matrix minors indexed by strictly increasing embeddings
`Fin m ↪o Fin n`, complementary strictly increasing embeddings, and determinant and adjugate
expansions for matrix sums and matrix perturbations of the form `A + B` and `A + B * C`.

All algebraic identities hold over an arbitrary commutative ring `R`, and the differential
identities (Jacobi's derivative formula) hold over any nontrivially normed field `𝕜`. All proofs
rely exclusively on standard Lean axioms.

## Main definitions

* `Matrix.minor`: the minor `(A.submatrix q p).det` of `A : Matrix (Fin n) (Fin n) R` on strictly
  increasing row indices `q` and column indices `p`.
* `Matrix.orderEmbCompl`: the unique strictly increasing embedding `Fin (n - m) ↪o Fin n` whose
  range is the complement of `Set.range p`.
* `Matrix.orderEmbSum`: the sum `∑ i : Fin m, (p i : ℕ)` of 0-based indices of `p`.
* `Matrix.orderEmbSubCompl`: for `k : Fin (n + 1)` not in `Set.range q`, the unique strictly
  increasing embedding `Fin (n - m) ↪o Fin (n + 1)` whose range is `(Set.range q ∪ {k})ᶜ`.
* `Matrix.orderEmbShiftedSum`: the sum of 0-based positions of `q : Fin m ↪o Fin (n + 1)` inside
  the image of `Fin.succAbove k`.

## Main results

* `Matrix.minor_mul`: Cauchy–Binet formula for minors of a matrix product.
* `Matrix.det_add_eq_sum_minor_all`, `Matrix.det_add_eq_sum_minor`: expansion of `(A + B).det` as a
  signed sum of products of complementary minors of `A` and `B`.
* `Matrix.det_add_mul_eq_sum_minor`: expansion of `(A + B * C).det` combining the sum expansion
  with Cauchy–Binet.
* `Matrix.adjugate_add_apply_succAbove`, `Matrix.adjugate_add_apply`,
  `Matrix.adjugate_add_mul_apply_succAbove`, `Matrix.adjugate_add_mul_apply`: cofactor (adjugate
  entry) expansions of `A + B` and `A + B * C`.
* `Matrix.adjugate_mul_mul`, `Matrix.adjugate_mul_mul_eq_det_smul`: adjugate of a triple product.
* `Matrix.hasDerivAt_det_trace_adjugate`, `Matrix.hasDerivAt_det_sum_adjugate`,
  `Matrix.hasDerivAt_det_of_hasDerivAt`, `Matrix.deriv_det_eq_trace_adjugate`,
  `Matrix.deriv_det_eq_sum_adjugate`: Jacobi's derivative formula for the determinant of a
  differentiable one-parameter family of matrices.
-/

public section

namespace Matrix

section OrderEmbHelpers

private lemma orderEmb_le {m n : ℕ} (p : Fin m ↪o Fin n) : m ≤ n := by
  simpa using Fintype.card_le_of_injective p p.injective

/-- The complement of the image of `p : Fin m ↪o Fin n` in `Fin n` has cardinality `n - m`. -/
theorem card_compl_image_orderEmb {m n : ℕ} (p : Fin m ↪o Fin n) :
    ((Finset.univ.image p)ᶜ : Finset (Fin n)).card = n - m := by
  rw [Finset.card_compl, Finset.card_image_of_injective _ p.injective, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]

/-- For `k : Fin (n + 1)` outside `Set.range q`, the complement of `insert k (univ.image q)` in
`Fin (n + 1)` has cardinality `n - m`. -/
theorem card_compl_insert_image_orderEmb {m n : ℕ} (k : Fin (n + 1))
    (q : Fin m ↪o Fin (n + 1)) (hq : k ∉ Set.range q) :
    ((insert k (Finset.univ.image q))ᶜ : Finset (Fin (n + 1))).card = n - m := by
  have hk : k ∉ Finset.univ.image q := by simpa [Set.mem_range] using hq
  rw [Finset.card_compl, Finset.card_insert_of_notMem hk,
    Finset.card_image_of_injective _ q.injective, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]
  omega

/-- The unique strictly increasing embedding `Fin (n - m) ↪o Fin n` whose range is the complement
of `Set.range p`. -/
def orderEmbCompl {m n : ℕ} (p : Fin m ↪o Fin n) : Fin (n - m) ↪o Fin n :=
  ((Finset.univ.image p)ᶜ : Finset (Fin n)).orderEmbOfFin (card_compl_image_orderEmb p)

/-- Definitional equation for `Matrix.orderEmbCompl`. -/
theorem orderEmbCompl_def {m n : ℕ} (p : Fin m ↪o Fin n) :
    orderEmbCompl p =
      ((Finset.univ.image p)ᶜ : Finset (Fin n)).orderEmbOfFin (card_compl_image_orderEmb p) := by
  rfl

/-- Evaluation equation for `Matrix.orderEmbCompl`. -/
@[simp]
theorem orderEmbCompl_apply {m n : ℕ} (p : Fin m ↪o Fin n) (i : Fin (n - m)) :
    orderEmbCompl p i =
      ((Finset.univ.image p)ᶜ : Finset (Fin n)).orderEmbOfFin (card_compl_image_orderEmb p) i := by
  rfl

/-- The range of `orderEmbCompl p` is the complement of `Set.range p`. -/
@[simp]
theorem range_orderEmbCompl {m n : ℕ} (p : Fin m ↪o Fin n) :
    Set.range (orderEmbCompl p) = (Set.range p)ᶜ := by
  rw [orderEmbCompl_def, Finset.range_orderEmbOfFin]
  ext x
  simp [Set.mem_range]

/-- An index lies in the range of `orderEmbCompl p` if and only if it is not in `Set.range p`. -/
theorem mem_range_orderEmbCompl {m n : ℕ} (p : Fin m ↪o Fin n) {x : Fin n} :
    x ∈ Set.range (orderEmbCompl p) ↔ x ∉ Set.range p := by
  rw [range_orderEmbCompl, Set.mem_compl_iff]

/-- The image finset of `orderEmbCompl p` is the complement of the image finset of `p`. -/
@[simp]
theorem image_orderEmbCompl {m n : ℕ} (p : Fin m ↪o Fin n) :
    Finset.univ.image (orderEmbCompl p) = (Finset.univ.image p)ᶜ := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_compl]
  simpa only [Set.mem_range] using mem_range_orderEmbCompl p (x := x)

/-- The complement of the empty order embedding `Fin 0 ↪o Fin n` is the identity embedding. -/
theorem orderEmbCompl_zero {n : ℕ} (p : Fin 0 ↪o Fin n) :
    orderEmbCompl p = (OrderIso.refl (Fin n)).toOrderEmbedding := by
  have hmem : ∀ x : Fin n,
      (OrderIso.refl (Fin n)).toOrderEmbedding x ∈ (Finset.univ.image p)ᶜ := fun x ↦ by simp
  rw [orderEmbCompl_def]
  exact (Finset.orderEmbOfFin_unique' (card_compl_image_orderEmb p) hmem).symm

/-- The complement of any full order embedding `Fin n ↪o Fin n` has empty range. -/
theorem orderEmbCompl_self_range {n : ℕ} (p : Fin n ↪o Fin n) :
    Set.range (orderEmbCompl p) = ∅ := by
  rw [range_orderEmbCompl, Set.compl_empty_iff]
  exact (Finite.injective_iff_surjective.mp p.injective).range_eq

/-- The complement of the identity order embedding on `Fin n` has empty range. -/
theorem orderEmbCompl_refl_range {n : ℕ} :
    Set.range (orderEmbCompl (OrderIso.refl (Fin n)).toOrderEmbedding) = ∅ :=
  orderEmbCompl_self_range _

/-- Taking the complement twice recovers the original embedding up to `Fin.cast`. -/
theorem orderEmbCompl_orderEmbCompl {m n : ℕ} (p : Fin m ↪o Fin n) (i : Fin (n - (n - m))) :
    orderEmbCompl (orderEmbCompl p) i =
      p (Fin.cast (Nat.sub_sub_self (by simpa using Fintype.card_le_of_injective p p.injective))
        i) := by
  let q : Fin (n - (n - m)) ↪o Fin n :=
    (Fin.castOrderIso (Nat.sub_sub_self (orderEmb_le p))).toOrderEmbedding.trans p
  have hmem : ∀ x : Fin (n - (n - m)), q x ∈ (Finset.univ.image (orderEmbCompl p))ᶜ := by
    intro x
    rw [image_orderEmbCompl, compl_compl]
    exact Finset.mem_image_of_mem p (Finset.mem_univ _)
  have hq : q = orderEmbCompl (orderEmbCompl p) := by
    rw [orderEmbCompl_def]
    exact Finset.orderEmbOfFin_unique' (card_compl_image_orderEmb (orderEmbCompl p)) hmem
  exact (DFunLike.congr_fun hq i).symm

/-- The sum of the 0-based indices in the range of a strictly increasing embedding. -/
def orderEmbSum {m n : ℕ} (p : Fin m ↪o Fin n) : ℕ :=
  ∑ i : Fin m, (p i : ℕ)

/-- Definitional equation for `Matrix.orderEmbSum`. -/
@[simp]
theorem orderEmbSum_def {m n : ℕ} (p : Fin m ↪o Fin n) :
    orderEmbSum p = ∑ i : Fin m, (p i : ℕ) := by
  rfl

/-- For `k : Fin (n + 1)` outside `Set.range q`, the unique strictly increasing embedding
`Fin (n - m) ↪o Fin (n + 1)` whose range is `(Set.range q ∪ {k})ᶜ`. -/
def orderEmbSubCompl {m n : ℕ} (k : Fin (n + 1)) (q : Fin m ↪o Fin (n + 1))
    (hq : k ∉ Set.range q) : Fin (n - m) ↪o Fin (n + 1) :=
  ((insert k (Finset.univ.image q))ᶜ : Finset (Fin (n + 1))).orderEmbOfFin
    (card_compl_insert_image_orderEmb k q hq)

/-- Definitional equation for `Matrix.orderEmbSubCompl`. -/
theorem orderEmbSubCompl_def {m n : ℕ} (k : Fin (n + 1)) (q : Fin m ↪o Fin (n + 1))
    (hq : k ∉ Set.range q) :
    orderEmbSubCompl k q hq =
      ((insert k (Finset.univ.image q))ᶜ : Finset (Fin (n + 1))).orderEmbOfFin
        (card_compl_insert_image_orderEmb k q hq) := by
  rfl

/-- Evaluation equation for `Matrix.orderEmbSubCompl`. -/
@[simp]
theorem orderEmbSubCompl_apply {m n : ℕ} (k : Fin (n + 1)) (q : Fin m ↪o Fin (n + 1))
    (hq : k ∉ Set.range q) (i : Fin (n - m)) :
    orderEmbSubCompl k q hq i =
      ((insert k (Finset.univ.image q))ᶜ : Finset (Fin (n + 1))).orderEmbOfFin
        (card_compl_insert_image_orderEmb k q hq) i := by
  rfl

/-- The range of `orderEmbSubCompl k q hq` is `(Set.range q ∪ {k})ᶜ`. -/
@[simp]
theorem range_orderEmbSubCompl {m n : ℕ} (k : Fin (n + 1)) (q : Fin m ↪o Fin (n + 1))
    (hq : k ∉ Set.range q) :
    Set.range (orderEmbSubCompl k q hq) = (Set.range q ∪ {k})ᶜ := by
  rw [orderEmbSubCompl_def, Finset.range_orderEmbOfFin]
  ext x
  simp only [Finset.mem_coe, Finset.mem_compl, Finset.mem_insert, Finset.mem_image,
    Finset.mem_univ, true_and, Set.mem_compl_iff, Set.mem_union, Set.mem_range,
    Set.mem_singleton_iff]
  tauto

/-- The sum of the 0-based positions of `q : Fin m ↪o Fin (n + 1)` inside the image of
`Fin.succAbove k`. -/
def orderEmbShiftedSum {m n : ℕ} (k : Fin (n + 1)) (q : Fin m ↪o Fin (n + 1)) : ℕ :=
  ∑ i : Fin m, ((q i : ℕ) - if k < q i then 1 else 0)

/-- Definitional equation for `Matrix.orderEmbShiftedSum`. -/
@[simp]
theorem orderEmbShiftedSum_def {m n : ℕ} (k : Fin (n + 1)) (q : Fin m ↪o Fin (n + 1)) :
    orderEmbShiftedSum k q = ∑ i : Fin m, ((q i : ℕ) - if k < q i then 1 else 0) := by
  rfl

/-- Composing a strictly increasing embedding `q' : Fin m ↪o Fin n` with `Fin.succAboveOrderEmb k`
avoids `k`. -/
theorem notMem_range_trans_succAboveOrderEmb {m n : ℕ} (k : Fin (n + 1)) (q' : Fin m ↪o Fin n) :
    k ∉ Set.range (q'.trans (Fin.succAboveOrderEmb k)) := by
  rintro ⟨i, hi⟩
  exact Fin.succAbove_ne k (q' i) hi

/-- `orderEmbSubCompl` of a `succAbove`-lifted embedding is the `succAbove`-lift of
`orderEmbCompl`. -/
theorem orderEmbSubCompl_trans_succAbove {m n : ℕ} (k : Fin (n + 1)) (q' : Fin m ↪o Fin n) :
    orderEmbSubCompl k (q'.trans (Fin.succAboveOrderEmb k))
        (notMem_range_trans_succAboveOrderEmb k q') =
      (orderEmbCompl q').trans (Fin.succAboveOrderEmb k) := by
  have hmem : ∀ i : Fin (n - m),
      ((orderEmbCompl q').trans (Fin.succAboveOrderEmb k)) i ∈
        (insert k (Finset.univ.image (q'.trans (Fin.succAboveOrderEmb k))))ᶜ := by
    intro i
    simp only [RelEmbedding.trans_apply, Fin.succAboveOrderEmb_apply, Finset.mem_compl,
      Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨Fin.succAbove_ne k _, fun j hj ↦ ?_⟩
    exact ((mem_range_orderEmbCompl q').mp ⟨i, rfl⟩) ⟨j, Fin.succAbove_right_injective hj⟩
  rw [orderEmbSubCompl_def]
  exact (Finset.orderEmbOfFin_unique'
    (card_compl_insert_image_orderEmb k _ (notMem_range_trans_succAboveOrderEmb k q')) hmem).symm

/-- The shifted sum of `q'.trans (Fin.succAboveOrderEmb k)` equals `orderEmbSum q'`. -/
theorem orderEmbShiftedSum_trans_succAbove {m n : ℕ} (k : Fin (n + 1)) (q' : Fin m ↪o Fin n) :
    orderEmbShiftedSum k (q'.trans (Fin.succAboveOrderEmb k)) = orderEmbSum q' := by
  simp only [orderEmbShiftedSum_def, orderEmbSum_def, RelEmbedding.trans_apply,
    Fin.succAboveOrderEmb_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : (q' i).castSucc < k
  · rw [Fin.succAbove_of_castSucc_lt k (q' i) h,
      ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt_of_gt h))]
    simp
  · have hle : k ≤ (q' i).castSucc := not_lt.mp h
    have hlt : k < (q' i).succ := lt_of_le_of_lt hle (Fin.castSucc_lt_succ (i := q' i))
    rw [Fin.succAbove_of_le_castSucc k (q' i) hle,
      ite_eq_left_iff.mpr (fun hnot ↦ absurd hlt hnot)]
    simp

end OrderEmbHelpers

section Minors

variable {R : Type*} [CommRing R]

/-- The `m × m` minor of `A : Matrix (Fin n) (Fin n) R` selected by strictly increasing row
indices `q` and column indices `p`. -/
def minor {m n : ℕ} (A : Matrix (Fin n) (Fin n) R) (q p : Fin m ↪o Fin n) : R :=
  (A.submatrix q p).det

/-- Definitional equation for `Matrix.minor`. -/
@[simp]
theorem minor_def {m n : ℕ} (A : Matrix (Fin n) (Fin n) R) (q p : Fin m ↪o Fin n) :
    A.minor q p = (A.submatrix q p).det := by
  rfl

/-- Every `0 × 0` minor of a square matrix equals `1`. -/
theorem minor_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (q p : Fin 0 ↪o Fin n) :
    A.minor q p = 1 := by
  simp

/-- The full `n × n` minor indexed by the identity embedding is the determinant. -/
theorem minor_id {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    A.minor (OrderIso.refl (Fin n)).toOrderEmbedding (OrderIso.refl (Fin n)).toOrderEmbedding =
      A.det := by
  rw [minor_def]
  have hsub : A.submatrix ((OrderIso.refl (Fin n)).toOrderEmbedding)
      ((OrderIso.refl (Fin n)).toOrderEmbedding) = A := by ext i j; rfl
  rw [hsub]

/-- A principal minor of a diagonal matrix is the product of the selected diagonal entries. -/
theorem minor_diagonal {m n : ℕ} (d : Fin n → R) (p : Fin m ↪o Fin n) :
    (diagonal d).minor p p = ∏ i : Fin m, d (p i) := by
  rw [minor_def]
  have hsub : (diagonal d).submatrix p p = diagonal (d ∘ p) := by
    ext i j
    simp [diagonal_apply, p.injective.eq_iff]
  rw [hsub, det_diagonal]
  rfl

/-- Taking the transpose swaps row and column index embeddings of a minor. -/
theorem minor_transpose {m n : ℕ} (A : Matrix (Fin n) (Fin n) R) (q p : Fin m ↪o Fin n) :
    Aᵀ.minor q p = A.minor p q := by
  rw [minor_def, minor_def, ← transpose_submatrix, det_transpose]

/-- Scaling a matrix by `c` scales every `m × m` minor by `c ^ m`. -/
theorem minor_smul {m n : ℕ} (c : R) (A : Matrix (Fin n) (Fin n) R) (q p : Fin m ↪o Fin n) :
    (c • A).minor q p = c ^ m * A.minor q p := by
  rw [minor_def, minor_def]
  have hsub : (c • A).submatrix q p = c • A.submatrix q p := by ext i j; simp
  rw [hsub, det_smul, Fintype.card_fin]

/-- A minor of a `succAbove` submatrix is a minor of the original matrix along composed
order embeddings. -/
theorem minor_submatrix_succAbove {m n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (k j : Fin (n + 1)) (q' p' : Fin m ↪o Fin n) :
    (A.submatrix k.succAbove j.succAbove).minor q' p' =
      A.minor (q'.trans (Fin.succAboveOrderEmb k)) (p'.trans (Fin.succAboveOrderEmb j)) := by
  simp only [minor_def, submatrix_submatrix]
  rfl

/-- **Cauchy–Binet formula for minors.** Every `m × m` minor of a product `B * C` expands as the
sum over all `m`-element increasing index sets `r` of `B.minor q r * C.minor r p`. -/
theorem minor_mul {m n : ℕ} (B C : Matrix (Fin n) (Fin n) R) (q p : Fin m ↪o Fin n) :
    (B * C).minor q p = ∑ r : Fin m ↪o Fin n, B.minor q r * C.minor r p := by
  have hsub : (B * C).submatrix q p = B.submatrix q id * C.submatrix id p := by
    ext i j
    simp [Matrix.mul_apply]
  rw [minor_def, hsub, Matrix.det_mul_eq_sum_fin_orderEmb]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [minor_def, submatrix_submatrix]

end Minors

section DetAddExpansion

private lemma orderEmb_val_le {m n : ℕ} (p : Fin m ↪o Fin n) (i : Fin m) :
    (i : ℕ) ≤ (p i : ℕ) := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk' : k < m := Nat.lt_of_succ_lt hk
    exact Nat.succ_le_of_lt
      (lt_of_le_of_lt (ih hk') (p.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))))

private noncomputable def orderEmbSplitEquiv {m n : ℕ} (p : Fin m ↪o Fin n) :
    Fin m ⊕ Fin (n - m) ≃ Fin n :=
  Equiv.ofBijective (Sum.elim p (orderEmbCompl p))
    ⟨by
      rintro (i | i) (j | j) h
      · exact congrArg Sum.inl (p.injective h)
      · exact False.elim (((mem_range_orderEmbCompl p).mp ⟨j, rfl⟩) ⟨i, h⟩)
      · exact False.elim (((mem_range_orderEmbCompl p).mp ⟨i, rfl⟩) ⟨j, h.symm⟩)
      · exact congrArg Sum.inr ((orderEmbCompl p).injective h),
     fun x ↦ by
      by_cases hx : x ∈ Set.range p
      · rcases hx with ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩
      · rcases (mem_range_orderEmbCompl p).mpr hx with ⟨j, rfl⟩; exact ⟨Sum.inr j, rfl⟩⟩

private noncomputable def orderEmbPerm {m n : ℕ} (p : Fin m ↪o Fin n) : Equiv.Perm (Fin n) :=
  (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (orderEmb_le p)))).symm.trans
    (orderEmbSplitEquiv p)

private lemma card_orderEmbCompl_lt {m n : ℕ} (p : Fin m ↪o Fin n) (i : Fin m) :
    (Finset.univ.filter (fun j : Fin (n - m) ↦ orderEmbCompl p j < p i)).card =
      (p i : ℕ) - (i : ℕ) := by
  have hdisj : Disjoint ((Finset.Iio i).image p)
      ((Finset.univ.filter (fun j : Fin (n - m) ↦ orderEmbCompl p j < p i)).image
        (orderEmbCompl p)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, hb⟩
    exact ((mem_range_orderEmbCompl p).mp ⟨b, hb⟩) ⟨a, rfl⟩
  have hunion : ((Finset.Iio i).image p) ∪
        ((Finset.univ.filter (fun j : Fin (n - m) ↦ orderEmbCompl p j < p i)).image
          (orderEmbCompl p)) = Finset.Iio (p i) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Iio, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact p.strictMono ha
      · exact hb
    · intro hx
      by_cases hmem : x ∈ Set.range p
      · rcases hmem with ⟨a, rfl⟩; exact Or.inl ⟨a, p.lt_iff_lt.mp hx, rfl⟩
      · rcases (mem_range_orderEmbCompl p).mpr hmem with ⟨b, rfl⟩; exact Or.inr ⟨b, hx, rfl⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ p.injective,
    Finset.card_image_of_injective _ (orderEmbCompl p).injective,
    Fin.card_Iio, Fin.card_Iio] at hcard
  omega

private lemma sign_orderEmbPerm {m n : ℕ} (p : Fin m ↪o Fin n) :
    Equiv.Perm.sign (orderEmbPerm p) =
      (-1 : ℤˣ) ^ (∑ i : Fin m, ((p i : ℕ) - (i : ℕ))) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (orderEmb_le p)))
  have hperm_inl : ∀ i : Fin m, orderEmbPerm p (e (Sum.inl i)) = p i := fun i ↦ by
    change orderEmbSplitEquiv p (e.symm (e (Sum.inl i))) = p i
    rw [e.symm_apply_apply]; rfl
  have hperm_inr : ∀ j : Fin (n - m), orderEmbPerm p (e (Sum.inr j)) = orderEmbCompl p j :=
    fun j ↦ by
      change orderEmbSplitEquiv p (e.symm (e (Sum.inr j))) = orderEmbCompl p j
      rw [e.symm_apply_apply]; rfl
  have he_lt : ∀ x y : Fin m ⊕ Fin (n - m),
      e x < e y ↔ match x, y with
        | Sum.inl i, Sum.inl j => i < j
        | Sum.inl _, Sum.inr _ => True
        | Sum.inr _, Sum.inl _ => False
        | Sum.inr i, Sum.inr j => i < j := by
    rintro (i | i) (j | j)
    · rfl
    · exact iff_true_intro (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m _))
    · exact iff_false_intro
        (not_lt_of_ge (Nat.le_trans (Nat.le_of_lt j.isLt) (Nat.le_add_right _ _)))
    · exact Nat.add_lt_add_iff_left
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
  have hright : ∏ j : Fin (n - m),
      ∏ y ∈ Finset.Ioi (e (Sum.inr j)),
        (if orderEmbPerm p (e (Sum.inr j)) < orderEmbPerm p y then (1 : ℤˣ) else -1) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ Finset.prod_eq_one fun y hy ↦ ?_
    obtain ⟨z, rfl⟩ := e.surjective y
    have hlt : e (Sum.inr j) < e z := Finset.mem_Ioi.mp hy
    cases z with
    | inl i => rw [he_lt] at hlt; exact False.elim hlt
    | inr k =>
      rw [he_lt] at hlt
      rw [hperm_inr, hperm_inr,
        ite_eq_left_iff.mpr (fun h ↦ absurd ((orderEmbCompl p).strictMono hlt) h)]
  rw [hright, mul_one, ← Finset.prod_pow_eq_pow_sum (s := (Finset.univ : Finset (Fin m)))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hIoi :
      (Finset.Ioi (e (Sum.inl i))).map ⟨e.symm, e.symm.injective⟩ =
        (Finset.Ioi i).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext z
    simp only [Finset.mem_map, Finset.mem_Ioi, Function.Embedding.coeFn_mk, Finset.mem_union,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hlt : e (Sum.inl i) < e (e.symm y) := by simpa using hy
      cases hzs : e.symm y with
      | inl a => rw [hzs, he_lt] at hlt; exact Or.inl ⟨a, hlt, rfl⟩
      | inr b => exact Or.inr ⟨b, rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨e (Sum.inl a), (he_lt _ _).mpr ha, e.symm_apply_apply _⟩
      · exact ⟨e (Sum.inr b), (he_lt _ _).mpr trivial, e.symm_apply_apply _⟩
  have hprod :
      ∏ y ∈ Finset.Ioi (e (Sum.inl i)),
          (if orderEmbPerm p (e (Sum.inl i)) < orderEmbPerm p y then (1 : ℤˣ) else -1) =
        ∏ z ∈ (Finset.Ioi (e (Sum.inl i))).map ⟨e.symm, e.symm.injective⟩,
          (if orderEmbPerm p (e (Sum.inl i)) < orderEmbPerm p (e z) then (1 : ℤˣ) else -1) := by
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun y _ ↦ by simp
  have hdisj : Disjoint ((Finset.Ioi i).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((Finset.univ : Finset (Fin (n - m))).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_map.mp hz1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hz2 with ⟨_, _, h⟩
    cases h
  rw [hprod, hIoi, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
  simp only [Function.Embedding.coeFn_mk]
  have hinl :
      ∏ a ∈ Finset.Ioi i,
        (if orderEmbPerm p (e (Sum.inl i)) < orderEmbPerm p (e (Sum.inl a))
          then (1 : ℤˣ) else -1) = 1 := by
    refine Finset.prod_eq_one fun a ha ↦ ?_
    rw [hperm_inl, hperm_inl,
      ite_eq_left_iff.mpr (fun h ↦ absurd (p.strictMono (Finset.mem_Ioi.mp ha)) h)]
  rw [hinl, one_mul]
  have hinr :
      ∏ b : Fin (n - m),
        (if orderEmbPerm p (e (Sum.inl i)) < orderEmbPerm p (e (Sum.inr b))
          then (1 : ℤˣ) else -1) =
      ∏ b : Fin (n - m), (if orderEmbCompl p b < p i then (-1 : ℤˣ) else 1) := by
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [hperm_inl, hperm_inr]
    have hne : p i ≠ orderEmbCompl p b := fun h ↦
      ((mem_range_orderEmbCompl p).mp ⟨b, rfl⟩) ⟨i, h⟩
    by_cases hlt : orderEmbCompl p b < p i
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hlt))]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
        ite_eq_left_iff.mpr (fun h ↦ absurd (lt_of_le_of_ne (not_lt.mp hlt) hne) h)]
  rw [hinr, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    card_orderEmbCompl_lt]

private lemma sign_orderEmbPerm_mul {m n : ℕ} (p q : Fin m ↪o Fin n) :
    Equiv.Perm.sign (orderEmbPerm p) * Equiv.Perm.sign (orderEmbPerm q) =
      (-1 : ℤˣ) ^ (orderEmbSum p + orderEmbSum q) := by
  rw [sign_orderEmbPerm, sign_orderEmbPerm, ← pow_add]
  have hsum :
      (∑ i : Fin m, ((p i : ℕ) - (i : ℕ))) + (∑ i : Fin m, ((q i : ℕ) - (i : ℕ))) +
          2 * (∑ i : Fin m, (i : ℕ)) = orderEmbSum p + orderEmbSum q := by
    rw [orderEmbSum_def, orderEmbSum_def, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hp := orderEmb_val_le p i
    have hq := orderEmb_val_le q i
    omega
  rw [← hsum, pow_add _ _ (2 * _), pow_mul]
  simp

private def orderEmbEquivPowersetCard (m n : ℕ) :
    (Fin m ↪o Fin n) ≃ {s : Finset (Fin n) // s.card = m} where
  toFun p := ⟨Finset.univ.image p, by
    rw [Finset.card_image_of_injective _ p.injective, Finset.card_univ, Fintype.card_fin]⟩
  invFun s := s.1.orderEmbOfFin s.2
  left_inv p := (Finset.orderEmbOfFin_unique' _ fun i ↦
    Finset.mem_image_of_mem p (Finset.mem_univ i)).symm
  right_inv s := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem s.1 s.2 i
    · intro hx
      have hrange : x ∈ Set.range (s.1.orderEmbOfFin s.2) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      exact hrange

private lemma det_add_fixed_subset {m n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) (p : Fin m ↪o Fin n) :
    ∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ •
          ((∏ i ∈ Finset.univ.image p, B (σ i) i) *
            (∏ i ∈ (Finset.univ.image p)ᶜ, A (σ i) i)) =
      ∑ q : Fin m ↪o Fin n,
        (-1 : R) ^ (orderEmbSum p + orderEmbSum q) *
          A.minor (orderEmbCompl q) (orderEmbCompl p) * B.minor q p := by
  classical
  let S : Finset (Fin n) := Finset.univ.image p
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injective _ p.injective, Finset.card_univ, Fintype.card_fin]
  let tgt : Equiv.Perm (Fin n) → Fin m ↪o Fin n := fun σ ↦
    (S.image σ).orderEmbOfFin (by rw [Finset.card_image_of_injective _ σ.injective, hS_card])
  rw [← Finset.sum_fiberwise_of_maps_to (g := tgt) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (orderEmb_le p)))
  let Φ : Equiv.Perm (Fin m) × Equiv.Perm (Fin (n - m)) → Equiv.Perm (Fin n) :=
    fun τ ↦ (orderEmbPerm p).symm.trans
      ((e.symm.trans ((Equiv.Perm.sumCongr τ.1 τ.2).trans e)).trans (orderEmbPerm q))
  have hΦ_apply_inl : ∀ τ (i : Fin m), Φ τ (p i) = q (τ.1 i) := by
    intro τ i
    have hp_symm : (orderEmbPerm p).symm (p i) = e (Sum.inl i) := by
      apply (orderEmbPerm p).injective
      rw [(orderEmbPerm p).apply_symm_apply]
      change p i = orderEmbSplitEquiv p (e.symm (e (Sum.inl i)))
      rw [e.symm_apply_apply]; rfl
    change orderEmbPerm q (e (Equiv.Perm.sumCongr τ.1 τ.2 (e.symm ((orderEmbPerm p).symm (p i))))) =
      q (τ.1 i)
    rw [hp_symm, e.symm_apply_apply]
    change orderEmbSplitEquiv q (e.symm (e (Sum.inl (τ.1 i)))) = q (τ.1 i)
    rw [e.symm_apply_apply]; rfl
  have hΦ_apply_inr : ∀ τ (j : Fin (n - m)),
      Φ τ (orderEmbCompl p j) = orderEmbCompl q (τ.2 j) := by
    intro τ j
    have hp_symm : (orderEmbPerm p).symm (orderEmbCompl p j) = e (Sum.inr j) := by
      apply (orderEmbPerm p).injective
      rw [(orderEmbPerm p).apply_symm_apply]
      change orderEmbCompl p j = orderEmbSplitEquiv p (e.symm (e (Sum.inr j)))
      rw [e.symm_apply_apply]; rfl
    change orderEmbPerm q
        (e (Equiv.Perm.sumCongr τ.1 τ.2 (e.symm ((orderEmbPerm p).symm (orderEmbCompl p j))))) =
      orderEmbCompl q (τ.2 j)
    rw [hp_symm, e.symm_apply_apply]
    change orderEmbSplitEquiv q (e.symm (e (Sum.inr (τ.2 j)))) = orderEmbCompl q (τ.2 j)
    rw [e.symm_apply_apply]; rfl
  have hΦ_tgt : ∀ τ, tgt (Φ τ) = q := by
    intro τ
    have himg : S.image (Φ τ) = Finset.univ.image q := by
      ext y
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨τ.1 i, (hΦ_apply_inl τ i).symm⟩
      · rintro ⟨k, rfl⟩
        exact ⟨p (τ.1.symm k), ⟨τ.1.symm k, rfl⟩, by rw [hΦ_apply_inl, Equiv.apply_symm_apply]⟩
    refine (Finset.orderEmbOfFin_unique' _ fun i ↦ ?_).symm
    rw [himg]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hΦ_inj : Function.Injective Φ := by
    intro τ₁ τ₂ h
    exact Prod.ext
      (Equiv.ext fun i ↦ q.injective (by rw [← hΦ_apply_inl τ₁ i, ← hΦ_apply_inl τ₂ i, h]))
      (Equiv.ext fun j ↦
        (orderEmbCompl q).injective (by rw [← hΦ_apply_inr τ₁ j, ← hΦ_apply_inr τ₂ j, h]))
  have hΦ_surj : ∀ σ ∈ Finset.univ.filter (fun σ ↦ tgt σ = q), ∃ τ, Φ τ = σ := by
    intro σ hσ
    have htgt : tgt σ = q := (Finset.mem_filter.mp hσ).2
    have himg : S.image σ = Finset.univ.image q := by
      have h1 : Set.range (tgt σ) = (S.image σ : Set (Fin n)) := Finset.range_orderEmbOfFin _ _
      rw [htgt] at h1
      ext y
      have h2 : y ∈ (S.image σ : Set (Fin n)) ↔ y ∈ Set.range q := by rw [← h1]
      simpa only [Finset.mem_coe, Set.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
        using h2
    let ψ : Equiv.Perm (Fin m ⊕ Fin (n - m)) :=
      (orderEmbSplitEquiv p).trans (σ.trans (orderEmbSplitEquiv q).symm)
    have hψ_inl : ∀ i : Fin m, ∃ k : Fin m, ψ (Sum.inl i) = Sum.inl k := by
      intro i
      have hmem : σ (p i) ∈ Finset.univ.image q := by
        rw [← himg]
        exact Finset.mem_image_of_mem σ (Finset.mem_image_of_mem p (Finset.mem_univ i))
      rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
      refine ⟨k, (orderEmbSplitEquiv q).injective ?_⟩
      simp only [ψ, Equiv.trans_apply, Equiv.apply_symm_apply]
      exact hk.symm
    have hψ_inr : ∀ j : Fin (n - m), ∃ l : Fin (n - m), ψ (Sum.inr j) = Sum.inr l := by
      intro j
      have hnot : σ (orderEmbCompl p j) ∉ Finset.univ.image q := by
        rw [← himg]
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨x, hx, hEq⟩
        rw [σ.injective hEq] at hx
        rcases Finset.mem_image.mp hx with ⟨i, _, hi⟩
        exact ((mem_range_orderEmbCompl p).mp ⟨j, rfl⟩) ⟨i, hi⟩
      rcases (mem_range_orderEmbCompl q).mpr (by simpa [Set.mem_range] using hnot) with ⟨l, hl⟩
      refine ⟨l, (orderEmbSplitEquiv q).injective ?_⟩
      simp only [ψ, Equiv.trans_apply, Equiv.apply_symm_apply]
      exact hl.symm
    let f₁ : Fin m → Fin m := fun i ↦ (hψ_inl i).choose
    let f₂ : Fin (n - m) → Fin (n - m) := fun j ↦ (hψ_inr j).choose
    have hf₁_spec : ∀ i, ψ (Sum.inl i) = Sum.inl (f₁ i) := fun i ↦ (hψ_inl i).choose_spec
    have hf₂_spec : ∀ j, ψ (Sum.inr j) = Sum.inr (f₂ j) := fun j ↦ (hψ_inr j).choose_spec
    have hf₁_inj : Function.Injective f₁ := fun a b h ↦
      Sum.inl_injective (ψ.injective (by rw [hf₁_spec, hf₁_spec, h]))
    have hf₂_inj : Function.Injective f₂ := fun a b h ↦
      Sum.inr_injective (ψ.injective (by rw [hf₂_spec, hf₂_spec, h]))
    let τ₁ : Equiv.Perm (Fin m) := Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp hf₁_inj)
    let τ₂ : Equiv.Perm (Fin (n - m)) :=
      Equiv.ofBijective f₂ (Finite.injective_iff_bijective.mp hf₂_inj)
    refine ⟨(τ₁, τ₂), Equiv.ext fun x ↦ ?_⟩
    by_cases hx : x ∈ Set.range p
    · rcases hx with ⟨i, rfl⟩
      rw [hΦ_apply_inl]
      have h1 : orderEmbSplitEquiv q (ψ (Sum.inl i)) = σ (p i) := by
        simp only [ψ, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl
      rw [hf₁_spec] at h1
      exact h1
    · rcases (mem_range_orderEmbCompl p).mpr hx with ⟨j, rfl⟩
      rw [hΦ_apply_inr]
      have h1 : orderEmbSplitEquiv q (ψ (Sum.inr j)) = σ (orderEmbCompl p j) := by
        simp only [ψ, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl
      rw [hf₂_spec] at h1
      exact h1
  have hsum_eq :
      ∑ σ ∈ Finset.univ.filter (fun σ ↦ tgt σ = q),
          Equiv.Perm.sign σ • ((∏ i ∈ S, B (σ i) i) * (∏ i ∈ Sᶜ, A (σ i) i)) =
        ∑ τ : Equiv.Perm (Fin m) × Equiv.Perm (Fin (n - m)),
          Equiv.Perm.sign (Φ τ) • ((∏ i ∈ S, B (Φ τ i) i) * (∏ i ∈ Sᶜ, A (Φ τ i) i)) := by
    symm
    refine Finset.sum_nbij (fun τ ↦ Φ τ)
      (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΦ_tgt τ⟩)
      (fun _ _ _ _ h ↦ hΦ_inj h)
      (fun σ hσ ↦ by rcases hΦ_surj σ hσ with ⟨τ, rfl⟩; exact ⟨τ, Finset.mem_univ τ, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_eq]
  have hΦ_sign : ∀ τ : Equiv.Perm (Fin m) × Equiv.Perm (Fin (n - m)),
      Equiv.Perm.sign (Φ τ) =
        (-1 : ℤˣ) ^ (orderEmbSum p + orderEmbSum q) *
          Equiv.Perm.sign τ.1 * Equiv.Perm.sign τ.2 := by
    intro τ
    have hcomp : Φ τ = (orderEmbPerm q) *
        (e.symm.trans ((Equiv.Perm.sumCongr τ.1 τ.2).trans e)) * (orderEmbPerm p)⁻¹ :=
      Equiv.ext fun _ ↦ rfl
    have hconj : Equiv.Perm.sign (e.symm.trans ((Equiv.Perm.sumCongr τ.1 τ.2).trans e)) =
        Equiv.Perm.sign (Equiv.Perm.sumCongr τ.1 τ.2) :=
      (Equiv.Perm.sign_eq_sign_of_equiv _ _ e fun z ↦ by simp).symm
    rw [hcomp, map_mul, map_mul, map_inv, hconj, Equiv.Perm.sign_sumCongr,
      Int.units_inv_eq_self, ← sign_orderEmbPerm_mul p q]
    ac_rfl
  have hterm : ∀ τ : Equiv.Perm (Fin m) × Equiv.Perm (Fin (n - m)),
      Equiv.Perm.sign (Φ τ) • ((∏ i ∈ S, B (Φ τ i) i) * (∏ i ∈ Sᶜ, A (Φ τ i) i)) =
        (-1 : R) ^ (orderEmbSum p + orderEmbSum q) *
          (Equiv.Perm.sign τ.2 •
            ∏ j : Fin (n - m), A (orderEmbCompl q (τ.2 j)) (orderEmbCompl p j)) *
          (Equiv.Perm.sign τ.1 • ∏ i : Fin m, B (q (τ.1 i)) (p i)) := by
    intro τ
    have hB : ∏ i ∈ S, B (Φ τ i) i = ∏ i : Fin m, B (q (τ.1 i)) (p i) := by
      rw [Finset.prod_image (fun a _ b _ h ↦ p.injective h)]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [hΦ_apply_inl]
    have hA : ∏ i ∈ Sᶜ, A (Φ τ i) i =
        ∏ j : Fin (n - m), A (orderEmbCompl q (τ.2 j)) (orderEmbCompl p j) := by
      rw [← image_orderEmbCompl p,
        Finset.prod_image (fun a _ b _ h ↦ (orderEmbCompl p).injective h)]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [hΦ_apply_inr]
    rw [hB, hA, hΦ_sign]
    simp only [Units.smul_def, zsmul_eq_mul, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    ring
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  simp_rw [minor_def, det_apply, submatrix_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]

/-- **Determinant of a sum of matrices (full minor expansion).** For
`A B : Matrix (Fin n) (Fin n) R` over a commutative ring, `(A + B).det` expands over all orders
`m ≤ n` and strictly increasing row and column index embeddings `q p : Fin m ↪o Fin n` as the
signed sum of complementary minors of `A` and `B`. -/
theorem det_add_eq_sum_minor_all {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) :
    (A + B).det =
      ∑ m : Fin (n + 1),
        ∑ q : Fin m.1 ↪o Fin n,
          ∑ p : Fin m.1 ↪o Fin n,
            (-1 : R) ^ (orderEmbSum p + orderEmbSum q) *
              A.minor (orderEmbCompl q) (orderEmbCompl p) * B.minor q p := by
  rw [det_apply]
  have hexpand : ∀ σ : Equiv.Perm (Fin n),
      ∏ i : Fin n, (A + B) (σ i) i =
        ∑ S : Finset (Fin n),
          (∏ i ∈ S, B (σ i) i) * (∏ i ∈ Sᶜ, A (σ i) i) := by
    intro σ
    have h1 : ∏ i : Fin n, (A + B) (σ i) i =
        ∏ i ∈ (Finset.univ : Finset (Fin n)), (B (σ i) i + A (σ i) i) :=
      Finset.prod_congr rfl fun i _ ↦ by simp [add_comm]
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter]
  simp_rw [hexpand, Finset.smul_sum]
  rw [Finset.sum_comm]
  let cardFin : Finset (Fin n) → Fin (n + 1) :=
    fun S ↦ ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := cardFin) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hfiber :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ cardFin S = m),
          ∑ σ : Equiv.Perm (Fin n),
            Equiv.Perm.sign σ • ((∏ i ∈ S, B (σ i) i) * (∏ i ∈ Sᶜ, A (σ i) i)) =
        ∑ p : Fin m.1 ↪o Fin n,
          ∑ σ : Equiv.Perm (Fin n),
            Equiv.Perm.sign σ •
              ((∏ i ∈ Finset.univ.image p, B (σ i) i) *
                (∏ i ∈ (Finset.univ.image p)ᶜ, A (σ i) i)) := by
    symm
    refine Finset.sum_nbij (fun p : Fin m.1 ↪o Fin n ↦ Finset.univ.image p) ?_ ?_ ?_
      (fun _ _ ↦ rfl)
    · intro p _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
      simp [cardFin, Finset.card_image_of_injective _ p.injective]
    · intro p₁ _ p₂ _ h
      exact (orderEmbEquivPowersetCard m.1 n).injective (Subtype.ext h)
    · intro S hS
      have hcard : S.card = m.1 := congrArg Fin.val (Finset.mem_filter.mp hS).2
      refine ⟨(orderEmbEquivPowersetCard m.1 n).symm ⟨S, hcard⟩, Finset.mem_univ _, ?_⟩
      exact congrArg Subtype.val ((orderEmbEquivPowersetCard m.1 n).apply_symm_apply ⟨S, hcard⟩)
  rw [hfiber]
  simp_rw [det_add_fixed_subset]
  rw [Finset.sum_comm]

/-- **Determinant of a sum of matrices (separated `m = 0` term).** -/
theorem det_add_eq_sum_minor {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) :
    (A + B).det = A.det +
      ∑ m : Fin n,
        ∑ q : Fin (m.1 + 1) ↪o Fin n,
          ∑ p : Fin (m.1 + 1) ↪o Fin n,
            (-1 : R) ^ (orderEmbSum p + orderEmbSum q) *
              A.minor (orderEmbCompl q) (orderEmbCompl p) * B.minor q p := by
  rw [det_add_eq_sum_minor_all, Fin.sum_univ_succ]
  congr 1
  let e0 : Fin 0 ↪o Fin n := ⟨⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩, fun {a} ↦ Fin.elim0 a⟩
  have huniq : Unique (Fin 0 ↪o Fin n) :=
    ⟨⟨e0⟩, fun e ↦ DFunLike.ext _ _ fun i ↦ Fin.elim0 i⟩
  rw [Fin.val_zero, Fintype.sum_unique, Fintype.sum_unique]
  simp only [orderEmbSum_def, Finset.univ_eq_empty, Finset.sum_empty, add_zero, pow_zero, one_mul,
    orderEmbCompl_zero, minor_zero, mul_one]
  exact minor_id A

/-- **Determinant of `A + B * C`.** Combines `det_add_eq_sum_minor` with Cauchy–Binet
`minor_mul`. -/
theorem det_add_mul_eq_sum_minor {n : ℕ} {R : Type*} [CommRing R]
    (A B C : Matrix (Fin n) (Fin n) R) :
    (A + B * C).det = A.det +
      ∑ m : Fin n,
        ∑ q : Fin (m.1 + 1) ↪o Fin n,
          ∑ p : Fin (m.1 + 1) ↪o Fin n,
            ∑ r : Fin (m.1 + 1) ↪o Fin n,
              (-1 : R) ^ (orderEmbSum p + orderEmbSum q) *
                A.minor (orderEmbCompl q) (orderEmbCompl p) *
                B.minor q r * C.minor r p := by
  rw [det_add_eq_sum_minor]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun p _ ↦ ?_
  rw [minor_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

end DetAddExpansion

section AdjugateExpansion

private noncomputable def orderEmbAvoidEquiv (m n : ℕ) (k : Fin (n + 1)) :
    (Fin m ↪o Fin n) ≃ {q : Fin m ↪o Fin (n + 1) // k ∉ Set.range q} :=
  Equiv.ofBijective
    (fun q' ↦ ⟨q'.trans (Fin.succAboveOrderEmb k), notMem_range_trans_succAboveOrderEmb k q'⟩)
    ⟨fun q₁ q₂ h ↦ DFunLike.ext _ _ fun i ↦
      Fin.succAbove_right_injective (DFunLike.congr_fun (congrArg Subtype.val h) i),
     fun ⟨q, hq⟩ ↦ by
      have hex : ∀ i : Fin m, ∃ a : Fin n, k.succAbove a = q i := fun i ↦ by
        have hmem : q i ∈ Set.range (Fin.succAboveOrderEmb k) := by
          rw [Fin.range_succAboveOrderEmb]
          exact fun h ↦ hq ⟨i, h⟩
        exact hmem
      let f : Fin m → Fin n := fun i ↦ (hex i).choose
      have hf : ∀ i : Fin m, k.succAbove (f i) = q i := fun i ↦ (hex i).choose_spec
      have hmap : ∀ {a b : Fin m}, f a ≤ f b ↔ a ≤ b := fun {a b} ↦ by
        rw [← (Fin.succAboveOrderEmb k).le_iff_le, Fin.succAboveOrderEmb_apply,
          Fin.succAboveOrderEmb_apply, hf, hf, q.le_iff_le]
      have hinj : Function.Injective f := fun a b hab ↦
        le_antisymm (hmap.mp (le_of_eq hab)) (hmap.mp (le_of_eq hab.symm))
      exact ⟨⟨⟨f, hinj⟩, hmap⟩, Subtype.ext (DFunLike.ext _ _ fun i ↦ hf i)⟩⟩

/-- **Cofactor (adjugate entry) expansion of `A + B` (`Fin n`-indexed form).** -/
theorem adjugate_add_apply_succAbove {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j k : Fin (n + 1)) :
    (A + B).adjugate j k = A.adjugate j k +
      (-1 : R) ^ ((k : ℕ) + (j : ℕ)) *
        ∑ m : Fin n,
          ∑ q' : Fin (m.1 + 1) ↪o Fin n,
            ∑ p' : Fin (m.1 + 1) ↪o Fin n,
              (-1 : R) ^ (orderEmbSum p' + orderEmbSum q') *
                A.minor ((orderEmbCompl q').trans (Fin.succAboveOrderEmb k))
                  ((orderEmbCompl p').trans (Fin.succAboveOrderEmb j)) *
                B.minor (q'.trans (Fin.succAboveOrderEmb k))
                  (p'.trans (Fin.succAboveOrderEmb j)) := by
  rw [adjugate_fin_succ_eq_det_submatrix (A + B), adjugate_fin_succ_eq_det_submatrix A]
  have hsub : (A + B).submatrix k.succAbove j.succAbove =
      A.submatrix k.succAbove j.succAbove + B.submatrix k.succAbove j.succAbove := by ext a b; rfl
  rw [hsub, det_add_eq_sum_minor, mul_add]
  congr 2

/-- **Cofactor (adjugate entry) expansion of `A + B` (filtered `Fin (n + 1)`-indexed form).** -/
theorem adjugate_add_apply {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j k : Fin (n + 1)) :
    (A + B).adjugate j k = A.adjugate j k +
      (-1 : R) ^ ((k : ℕ) + (j : ℕ)) *
        ∑ m : Fin n,
          ∑ q : {q : Fin (m.1 + 1) ↪o Fin (n + 1) // k ∉ Set.range q},
            ∑ p : {p : Fin (m.1 + 1) ↪o Fin (n + 1) // j ∉ Set.range p},
              (-1 : R) ^ (orderEmbShiftedSum j p.1 + orderEmbShiftedSum k q.1) *
                A.minor (orderEmbSubCompl k q.1 q.2) (orderEmbSubCompl j p.1 p.2) *
                B.minor q.1 p.1 := by
  rw [adjugate_add_apply_succAbove]
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Equiv.sum_comp (orderEmbAvoidEquiv (m.1 + 1) n k)]
  refine Finset.sum_congr rfl fun q' _ ↦ ?_
  rw [← Equiv.sum_comp (orderEmbAvoidEquiv (m.1 + 1) n j)]
  refine Finset.sum_congr rfl fun p' _ ↦ ?_
  change (-1 : R) ^ (orderEmbSum p' + orderEmbSum q') *
      A.minor ((orderEmbCompl q').trans (Fin.succAboveOrderEmb k))
        ((orderEmbCompl p').trans (Fin.succAboveOrderEmb j)) *
      B.minor (q'.trans (Fin.succAboveOrderEmb k)) (p'.trans (Fin.succAboveOrderEmb j)) =
    (-1 : R) ^
      (orderEmbShiftedSum j (p'.trans (Fin.succAboveOrderEmb j)) +
        orderEmbShiftedSum k (q'.trans (Fin.succAboveOrderEmb k))) *
      A.minor
        (orderEmbSubCompl k (q'.trans (Fin.succAboveOrderEmb k))
          (notMem_range_trans_succAboveOrderEmb k q'))
        (orderEmbSubCompl j (p'.trans (Fin.succAboveOrderEmb j))
          (notMem_range_trans_succAboveOrderEmb j p')) *
      B.minor (q'.trans (Fin.succAboveOrderEmb k)) (p'.trans (Fin.succAboveOrderEmb j))
  rw [orderEmbShiftedSum_trans_succAbove, orderEmbShiftedSum_trans_succAbove,
    orderEmbSubCompl_trans_succAbove, orderEmbSubCompl_trans_succAbove]

/-- **Cofactor (adjugate entry) expansion of `A + B * C` (`Fin n`-indexed form).** -/
theorem adjugate_add_mul_apply_succAbove {n : ℕ} {R : Type*} [CommRing R]
    (A B C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j k : Fin (n + 1)) :
    (A + B * C).adjugate j k = A.adjugate j k +
      (-1 : R) ^ ((k : ℕ) + (j : ℕ)) *
        ∑ m : Fin n,
          ∑ q' : Fin (m.1 + 1) ↪o Fin n,
            ∑ p' : Fin (m.1 + 1) ↪o Fin n,
              ∑ r : Fin (m.1 + 1) ↪o Fin (n + 1),
                (-1 : R) ^ (orderEmbSum p' + orderEmbSum q') *
                  A.minor ((orderEmbCompl q').trans (Fin.succAboveOrderEmb k))
                    ((orderEmbCompl p').trans (Fin.succAboveOrderEmb j)) *
                  B.minor (q'.trans (Fin.succAboveOrderEmb k)) r *
                  C.minor r (p'.trans (Fin.succAboveOrderEmb j)) := by
  rw [adjugate_add_apply_succAbove]
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun q' _ ↦
      Finset.sum_congr rfl fun p' _ ↦ ?_
  rw [minor_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- **Cofactor (adjugate entry) expansion of `A + B * C` (filtered `Fin (n + 1)`-indexed form).** -/
theorem adjugate_add_mul_apply {n : ℕ} {R : Type*} [CommRing R]
    (A B C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j k : Fin (n + 1)) :
    (A + B * C).adjugate j k = A.adjugate j k +
      (-1 : R) ^ ((k : ℕ) + (j : ℕ)) *
        ∑ m : Fin n,
          ∑ q : {q : Fin (m.1 + 1) ↪o Fin (n + 1) // k ∉ Set.range q},
            ∑ p : {p : Fin (m.1 + 1) ↪o Fin (n + 1) // j ∉ Set.range p},
              ∑ r : Fin (m.1 + 1) ↪o Fin (n + 1),
                (-1 : R) ^ (orderEmbShiftedSum j p.1 + orderEmbShiftedSum k q.1) *
                  A.minor (orderEmbSubCompl k q.1 q.2) (orderEmbSubCompl j p.1 p.2) *
                  B.minor q.1 r * C.minor r p.1 := by
  rw [adjugate_add_apply]
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun p _ ↦ ?_
  rw [minor_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

end AdjugateExpansion

section AdjugateTripleProduct

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- The adjugate of a triple product `A₁ * A * A₂` reverses the order of factors. -/
theorem adjugate_mul_mul (A₁ A A₂ : Matrix n n R) :
    (A₁ * A * A₂).adjugate = A₂.adjugate * A.adjugate * A₁.adjugate := by
  rw [adjugate_mul_distrib, adjugate_mul_distrib, Matrix.mul_assoc]

/-- For invertible outer factors `A₁` and `A₂`, the adjugate of `A₁ * A * A₂` equals
`(A₁ * A₂).det • (A₂⁻¹ * A.adjugate * A₁⁻¹)`. -/
theorem adjugate_mul_mul_eq_det_smul (A₁ A A₂ : Matrix n n R)
    (h₁ : IsUnit A₁.det) (h₂ : IsUnit A₂.det) :
    (A₁ * A * A₂).adjugate = (A₁ * A₂).det • (A₂⁻¹ * A.adjugate * A₁⁻¹) := by
  have hA₁ : A₁.adjugate = A₁.det • A₁⁻¹ :=
    adjugate_eq_det_smul_of_mul_eq_one (mul_nonsing_inv A₁ h₁)
  have hA₂ : A₂.adjugate = A₂.det • A₂⁻¹ :=
    adjugate_eq_det_smul_of_mul_eq_one (mul_nonsing_inv A₂ h₂)
  rw [adjugate_mul_mul, hA₁, hA₂, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
    det_mul, mul_comm]

end AdjugateTripleProduct

section JacobiDerivative

open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- **Jacobi's derivative formula (matrix-valued derivative form).** If `A : 𝕜 → Matrix n n 𝕜`
has derivative `A'` at `t₀` (in the operator norm), then `s ↦ (A s).det` has derivative
`trace ((A t₀).adjugate * A')` at `t₀`. -/
theorem hasDerivAt_det_of_hasDerivAt {A : 𝕜 → Matrix n n 𝕜} {A' : Matrix n n 𝕜} {t₀ : 𝕜}
    (hA : HasDerivAt A A' t₀) :
    HasDerivAt (fun s ↦ (A s).det) (Matrix.trace ((A t₀).adjugate * A')) t₀ := by
  have hdet : HasFDerivAt (det : Matrix n n 𝕜 → 𝕜) (fderiv 𝕜 det (A t₀)) (A t₀) :=
    (Matrix.differentiable_det (A t₀)).hasFDerivAt
  rw [← Matrix.fderiv_det_apply_adjugate (A t₀) A']
  exact hdet.comp_hasDerivAt t₀ hA

/-- **Jacobi's derivative formula (entrywise form).** If each entry `s ↦ A s i j` has derivative
`A' i j` at `t₀`, then `s ↦ (A s).det` has derivative `trace ((A t₀).adjugate * A')` at `t₀`. -/
theorem hasDerivAt_det_trace_adjugate {A : 𝕜 → Matrix n n 𝕜} {A' : Matrix n n 𝕜} {t₀ : 𝕜}
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t₀) :
    HasDerivAt (fun s ↦ (A s).det) (Matrix.trace ((A t₀).adjugate * A')) t₀ := by
  have hpi : HasDerivAt (fun s ↦ (fun i j ↦ A s i j)) (fun i j ↦ A' i j) t₀ :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hA i j
  let L : (n → n → 𝕜) →L[𝕜] Matrix n n 𝕜 :=
    { (Matrix.ofLinearEquiv 𝕜).toLinearMap with cont := continuous_id }
  exact hasDerivAt_det_of_hasDerivAt (L.hasFDerivAt.comp_hasDerivAt t₀ hpi)

/-- **Jacobi's derivative formula (explicit double-sum form).** -/
theorem hasDerivAt_det_sum_adjugate {A : 𝕜 → Matrix n n 𝕜} {A' : Matrix n n 𝕜} {t₀ : 𝕜}
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t₀) :
    HasDerivAt (fun s ↦ (A s).det) (∑ j, ∑ k, (A t₀).adjugate j k * A' k j) t₀ := by
  simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply] using hasDerivAt_det_trace_adjugate hA

/-- **Jacobi's derivative formula for `deriv` (trace form).** -/
theorem deriv_det_eq_trace_adjugate {A : 𝕜 → Matrix n n 𝕜} {A' : Matrix n n 𝕜} {t₀ : 𝕜}
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t₀) :
    deriv (fun s ↦ (A s).det) t₀ = Matrix.trace ((A t₀).adjugate * A') :=
  (hasDerivAt_det_trace_adjugate hA).deriv

/-- **Jacobi's derivative formula for `deriv` (explicit double-sum form).** -/
theorem deriv_det_eq_sum_adjugate {A : 𝕜 → Matrix n n 𝕜} {A' : Matrix n n 𝕜} {t₀ : 𝕜}
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t₀) :
    deriv (fun s ↦ (A s).det) t₀ = ∑ j, ∑ k, (A t₀).adjugate j k * A' k j :=
  (hasDerivAt_det_sum_adjugate hA).deriv

end JacobiDerivative

section ConcreteExamples

/-- Concrete 2×2 verification of `det_add_eq_sum_minor`: for two integer 2×2 matrices with
nontrivial off-diagonal entries, `(A + B).det` equals both the direct determinant and the minor
sum expansion. -/
theorem det_add_eq_sum_minor_fin_two_example :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 3, 5]
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![1, 4; -2, 3]
    (A + B).det = 19 ∧
      A.det +
        ∑ m : Fin 2,
          ∑ q : Fin (m.1 + 1) ↪o Fin 2,
            ∑ p : Fin (m.1 + 1) ↪o Fin 2,
              (-1 : ℤ) ^ (orderEmbSum p + orderEmbSum q) *
                A.minor (orderEmbCompl q) (orderEmbCompl p) * B.minor q p = 19 := by
  intro A B
  have hdet : (A + B).det = 19 := by
    simp [A, B, Matrix.det_fin_two]
  exact ⟨hdet, (det_add_eq_sum_minor A B).symm.trans hdet⟩

/-- Concrete 3×3 verification of `adjugate_add_mul_apply` on explicit integer matrices. -/
theorem adjugate_add_mul_fin_three_example :
    let A : Matrix (Fin 3) (Fin 3) ℤ := !![1, 2, 0; 0, 1, 3; 2, 0, 1]
    let B : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 1; 2, 1, 0; 0, 1, 1]
    let C : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 2; 1, 0, 1; 2, 1, 0]
    (A + B * C).adjugate 0 1 =
      A.adjugate 0 1 +
        (-1 : ℤ) ^ ((1 : ℕ) + (0 : ℕ)) *
          ∑ m : Fin 2,
            ∑ q : {q : Fin (m.1 + 1) ↪o Fin 3 // (1 : Fin 3) ∉ Set.range q},
              ∑ p : {p : Fin (m.1 + 1) ↪o Fin 3 // (0 : Fin 3) ∉ Set.range p},
                ∑ r : Fin (m.1 + 1) ↪o Fin 3,
                  (-1 : ℤ) ^ (orderEmbShiftedSum (0 : Fin 3) p.1 +
                      orderEmbShiftedSum (1 : Fin 3) q.1) *
                    A.minor (orderEmbSubCompl (1 : Fin 3) q.1 q.2)
                      (orderEmbSubCompl (0 : Fin 3) p.1 p.2) *
                    B.minor q.1 r * C.minor r p.1 := by
  intro A B C
  exact adjugate_add_mul_apply A B C 0 1

/-- Concrete verification of `adjugate_mul_mul_eq_det_smul` on 2×2 rational matrices with
invertible outer factors. -/
theorem adjugate_mul_mul_fin_two_example :
    let A₁ : Matrix (Fin 2) (Fin 2) ℚ := !![2, 1; 1, 1]
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![3, 2; 1, 4]
    let A₂ : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 0, 3]
    (A₁ * A * A₂).adjugate = (A₁ * A₂).det • (A₂⁻¹ * A.adjugate * A₁⁻¹) := by
  intro A₁ A A₂
  have h₁ : IsUnit A₁.det := by
    simp [A₁, Matrix.det_fin_two]
    norm_num
  have h₂ : IsUnit A₂.det := by
    simp [A₂, Matrix.det_fin_two]
  exact adjugate_mul_mul_eq_det_smul A₁ A A₂ h₁ h₂

/-- Concrete 2×2 verification of Jacobi's derivative formula `deriv_det_eq_trace_adjugate` over
any nontrivially normed field. -/
theorem deriv_det_fin_two_example {𝕜 : Type*} [NontriviallyNormedField 𝕜] (t₀ : 𝕜) :
    let A : 𝕜 → Matrix (Fin 2) (Fin 2) 𝕜 := fun s ↦ !![s + 1, 2; s, 3]
    let A' : Matrix (Fin 2) (Fin 2) 𝕜 := !![1, 0; 1, 0]
    deriv (fun s ↦ (A s).det) t₀ = Matrix.trace ((A t₀).adjugate * A') ∧
      Matrix.trace ((A t₀).adjugate * A') = 1 := by
  intro A A'
  have hA : ∀ i j : Fin 2, HasDerivAt (fun s ↦ A s i j) (A' i j) t₀ := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact (hasDerivAt_id' t₀).add_const (1 : 𝕜)
    · exact hasDerivAt_const t₀ (2 : 𝕜)
    · exact hasDerivAt_id' t₀
    · exact hasDerivAt_const t₀ (3 : 𝕜)
  refine ⟨deriv_det_eq_trace_adjugate hA, ?_⟩
  simp [A, A', Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.adjugate_fin_two]
  ring

end ConcreteExamples

end Matrix
