module

public import PaperLib.LinearAlgebra.TensorProduct.Hosvd
public import PaperLib.LinearAlgebra.TensorProduct.OverlappedTraceNorm
public import PaperLib.Analysis.Matrix.SubspaceIncoherence
public import PaperLib.Optimization.Nonconvex.SparseRecovery.Basic
public import Mathlib.Basic.Real.Sign

import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator

/-!
# Tensor Support, Mode-Slice Sparsity, Spikiness, and Entrywise Trimming

Foundational theory for sparse and low-rank tensor estimation inside `namespace Matrix`:
1. **Tensor support and coordinate restriction** (`Matrix.tensorSupport`,
   `PaperLib.Matrix.coordRestrict`).
2. **Mode-slice `α`-fraction sparsity** (`Matrix.IsSliceSparseFinset`, `Matrix.sliceSparseSet`).
3. **Tensor spikiness and Tucker mode incoherence** (`Matrix.tensorSpikiness`,
   `Matrix.HasTuckerIncoherence`, `Matrix.hasTuckerIncoherence_of_tensorSpikiness_le`).
4. **Entrywise truncation and trimmed HOSVD** (`Matrix.tensorTrunc`, `Matrix.tensorTrim`,
   `Matrix.frobeniusNorm_sub_tensorTrim_le`).
5. **Concrete `Fin 2 × Fin 2` witnesses**.

## Main declarations

* Support & restriction: `Matrix.tensorSupport`, `Matrix.card_tensorSupport_eq_l0Card`,
  `Matrix.sq_frobeniusNorm_coordRestrict_add_compl`, `Matrix.frobeniusNorm_coordRestrict_le`.
* Slice sparsity: `Matrix.IsSliceSparseFinset`, `Matrix.sum_comp_le_of_isSliceSparseFinset`,
  `Matrix.card_le_of_isSliceSparseFinset`, `Matrix.sliceSparseSet`,
  `Matrix.l0Card_le_of_mem_sliceSparseSet`.
* Spikiness & incoherence: `Matrix.tensorSpikiness`, `Matrix.one_le_tensorSpikiness`,
  `Matrix.HasTuckerIncoherence`, `Matrix.HasTuckerIncoherence.abs_eval_le`,
  `Matrix.hasTuckerIncoherence_of_tensorSpikiness_le`.
* Truncation & trimming: `Matrix.tensorTrunc`, `Matrix.coordSupNorm_tensorTrunc_le`,
  `Matrix.frobeniusNorm_tensorTrunc_sub_le`, `Matrix.tensorTrim`,
  `Matrix.rank_modeUnfold_tensorTrim_le`, `Matrix.frobeniusNorm_sub_tensorTrim_le`.
-/

public section

open scoped InnerProductSpace Matrix
open PaperLib.Matrix

namespace Matrix

/-! ### 1. Tensor Support and Coordinate Restriction Frobenius Laws -/

section TensorSupport

/-- The finite support `{ω | A ω ≠ 0}` of a multiway coordinate tensor `A`. -/
noncomputable def tensorSupport {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Zero R]
    (A : ((k : Fin d) → Fin (n k)) → R) : Finset ((k : Fin d) → Fin (n k)) := by
  classical
  exact Finset.univ.filter fun ω ↦ A ω ≠ 0

/-- Definitional expansion of `Matrix.tensorSupport` when entry nonvanishing is decidable. -/
theorem tensorSupport_def {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Zero R]
    (A : ((k : Fin d) → Fin (n k)) → R) [DecidablePred fun ω ↦ A ω ≠ 0] :
    tensorSupport A = Finset.univ.filter fun ω ↦ A ω ≠ 0 := by
  classical
  ext ω; simp [tensorSupport]

/-- Entry membership in `Matrix.tensorSupport`: `ω ∈ tensorSupport A ↔ A ω ≠ 0`. -/
@[simp, grind =]
theorem mem_tensorSupport_iff {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Zero R]
    (A : ((k : Fin d) → Fin (n k)) → R) (ω : (k : Fin d) → Fin (n k)) :
    ω ∈ tensorSupport A ↔ A ω ≠ 0 := by
  classical
  simp [tensorSupport]

/-- The cardinality of `Matrix.tensorSupport A` equals `PaperLib.Matrix.l0Card A` for real
tensors. -/
theorem card_tensorSupport_eq_l0Card {d : ℕ} {n : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ) : (tensorSupport A).card = l0Card A := by
  classical
  rw [l0Card_def]
  exact congrArg Finset.card (Finset.ext fun ω ↦ by simp [mem_tensorSupport_iff])

/-- The zero tensor has empty support. -/
@[simp, grind =]
theorem tensorSupport_zero {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Zero R] :
    tensorSupport (0 : ((k : Fin d) → Fin (n k)) → R) = ∅ := by ext ω; simp

/-- Negation preserves `Matrix.tensorSupport`. -/
@[simp, grind =]
theorem tensorSupport_neg {d : ℕ} {n : Fin d → ℕ} {R : Type*} [AddGroup R]
    (A : ((k : Fin d) → Fin (n k)) → R) : tensorSupport (-A) = tensorSupport A := by ext ω; simp

/-- Scaling by a nonzero scalar preserves `Matrix.tensorSupport`. -/
theorem tensorSupport_smul {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R] [NoZeroDivisors R]
    {c : R} (hc : c ≠ 0) (A : ((k : Fin d) → Fin (n k)) → R) :
    tensorSupport (c • A) = tensorSupport A := by ext ω; simp [hc]

end TensorSupport

section CoordRestrictFrobenius

variable {ι : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ k, Fintype (Θ k)]
  [DecidableEq ((k : ι) → Θ k)]

/-- Frobenius inner product with `PaperLib.Matrix.coordRestrict Ω A` on the left sums
`A ω * B ω` over `Ω`. -/
theorem frobeniusInner_coordRestrict_left (Ω : Finset ((k : ι) → Θ k))
    (A B : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner (coordRestrict Ω A) B = ∑ ω ∈ Ω, A ω * B ω := by
  rw [frobeniusInner_def]
  refine (Finset.sum_subset (Finset.subset_univ Ω) fun ω _ hω ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun ω hω ↦ by rw [coordRestrict_apply_of_mem hω])
  rw [coordRestrict_apply_of_notMem hω, zero_mul]

/-- Frobenius inner product with `PaperLib.Matrix.coordRestrict Ω B` on the right sums
`A ω * B ω` over `Ω`. -/
theorem frobeniusInner_coordRestrict_right (Ω : Finset ((k : ι) → Θ k))
    (A B : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner A (coordRestrict Ω B) = ∑ ω ∈ Ω, A ω * B ω := by
  rw [frobeniusInner_comm, frobeniusInner_coordRestrict_left]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Squared Frobenius norm of `PaperLib.Matrix.coordRestrict Ω A` equals `∑ ω ∈ Ω, A ω ^ 2`. -/
theorem sq_frobeniusNorm_coordRestrict (Ω : Finset ((k : ι) → Θ k))
    (A : ((k : ι) → Θ k) → ℝ) :
    frobeniusNorm (coordRestrict Ω A) ^ 2 = ∑ ω ∈ Ω, A ω ^ 2 := by
  rw [sq_frobeniusNorm, frobeniusInner_coordRestrict_left]
  exact Finset.sum_congr rfl fun ω hω ↦ by rw [coordRestrict_apply_of_mem hω, sq]

/-- Pythagorean decomposition of `frobeniusNorm A ^ 2` across `Ω` and `Ωᶜ`. -/
theorem sq_frobeniusNorm_coordRestrict_add_compl (Ω : Finset ((k : ι) → Θ k))
    (A : ((k : ι) → Θ k) → ℝ) :
    frobeniusNorm (coordRestrict Ω A) ^ 2 + frobeniusNorm (coordRestrict Ωᶜ A) ^ 2 =
      frobeniusNorm A ^ 2 := by
  rw [sq_frobeniusNorm_coordRestrict, sq_frobeniusNorm_coordRestrict, Finset.sum_add_sum_compl,
    sq_frobeniusNorm, frobeniusInner_def]; simp_rw [sq]

/-- Restricting a tensor to any coordinate finset `Ω` does not increase its Frobenius norm. -/
theorem frobeniusNorm_coordRestrict_le (Ω : Finset ((k : ι) → Θ k))
    (A : ((k : ι) → Θ k) → ℝ) :
    frobeniusNorm (coordRestrict Ω A) ≤ frobeniusNorm A :=
  (sq_le_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp (by
    linarith [sq_frobeniusNorm_coordRestrict_add_compl Ω A,
      sq_nonneg (frobeniusNorm (coordRestrict Ωᶜ A))])

end CoordRestrictFrobenius

/-! ### 2. Mode-Slice `α`-Fraction Sets and Mode-Slice Sparse Tensors -/

section SliceSparsity

variable {d : ℕ} {n : Fin d → ℕ}

/-- A coordinate finset `Ω` is mode-slice `α`-sparse if every mode-`k` hyperplane `ω k = i`
contains at most `α * d_k⁻` elements of `Ω`. -/
def IsSliceSparseFinset (α : ℝ) (Ω : Finset ((k : Fin d) → Fin (n k))) : Prop :=
  ∀ (k : Fin d) (i : Fin (n k)),
    ((Ω.filter fun ω ↦ ω k = i).card : ℝ) ≤
      α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ)

/-- Definitional expansion of `Matrix.IsSliceSparseFinset`. -/
theorem isSliceSparseFinset_def (α : ℝ) (Ω : Finset ((k : Fin d) → Fin (n k))) :
    IsSliceSparseFinset α Ω ↔
      ∀ (k : Fin d) (i : Fin (n k)),
        ((Ω.filter fun ω ↦ ω k = i).card : ℝ) ≤
          α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ) := Iff.rfl

/-- Characterization of `Matrix.IsSliceSparseFinset`. -/
@[simp, grind =]
theorem isSliceSparseFinset_iff {α : ℝ} {Ω : Finset ((k : Fin d) → Fin (n k))} :
    IsSliceSparseFinset α Ω ↔
      ∀ (k : Fin d) (i : Fin (n k)),
        ((Ω.filter fun ω ↦ ω k = i).card : ℝ) ≤
          α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ) := Iff.rfl

/-- Monotonicity of `Matrix.IsSliceSparseFinset` in the slice-fraction bound `α`. -/
theorem IsSliceSparseFinset.mono {α₁ α₂ : ℝ} {Ω : Finset ((k : Fin d) → Fin (n k))}
    (hα : α₁ ≤ α₂) (h : IsSliceSparseFinset α₁ Ω) : IsSliceSparseFinset α₂ Ω := fun k i ↦
  (h k i).trans (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _))

/-- The empty finset is mode-slice `α`-sparse for any `0 ≤ α`. -/
theorem isSliceSparseFinset_empty {α : ℝ} (hα : 0 ≤ α) :
    IsSliceSparseFinset (d := d) (n := n) α ∅ := fun _ _ ↦ by
  simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]; positivity

/-- Passing to a subset preserves `Matrix.IsSliceSparseFinset`. -/
theorem IsSliceSparseFinset.subset {α : ℝ} {Ω₁ Ω₂ : Finset ((k : Fin d) → Fin (n k))}
    (hsub : Ω₁ ⊆ Ω₂) (h : IsSliceSparseFinset α Ω₂) : IsSliceSparseFinset α Ω₁ := fun k i ↦
  (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hsub))).trans (h k i)

/-- Mode-slice sum inequality: if `Ω` is mode-slice `α`-sparse and `f : Fin (n k) → ℝ` is
nonnegative, then `∑ ω ∈ Ω, f (ω k) ≤ α * d_k⁻ * ∑ i, f i`. -/
theorem sum_comp_le_of_isSliceSparseFinset {α : ℝ} {Ω : Finset ((k : Fin d) → Fin (n k))}
    (hΩ : IsSliceSparseFinset α Ω) (k : Fin d) {f : Fin (n k) → ℝ}
    (hf : ∀ i : Fin (n k), 0 ≤ f i) :
    ∑ ω ∈ Ω, f (ω k) ≤
      α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ) *
        ∑ i : Fin (n k), f i := by
  have hfib : ∑ ω ∈ Ω, f (ω k) = ∑ i : Fin (n k), ∑ _ω ∈ Ω.filter (fun ω ↦ ω k = i), f i := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Ω) (t := (Finset.univ : Finset (Fin (n k))))
      (g := fun ω ↦ ω k) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ω hω ↦ by
      rw [(Finset.mem_filter.mp hω).2]
  rw [hfib, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hΩ k i) (hf i)

/-- Total support cardinality bound: for positive tensor order `0 < d`, any mode-slice `α`-sparse
finset `Ω` has cardinality at most `α * ∏ j, n j`. -/
theorem card_le_of_isSliceSparseFinset (hd : 0 < d) {α : ℝ}
    {Ω : Finset ((k : Fin d) → Fin (n k))} (hΩ : IsSliceSparseFinset α Ω) :
    (Ω.card : ℝ) ≤ α * (Fintype.card ((j : Fin d) → Fin (n j)) : ℝ) := by
  let k : Fin d := ⟨0, hd⟩
  have hsum := sum_comp_le_of_isSliceSparseFinset hΩ k (f := fun _ ↦ (1 : ℝ)) fun _ ↦ zero_le_one
  have hcard_eq : Fintype.card ((j : Fin d) → Fin (n j)) =
      n k * Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) := by
    simpa [Fintype.card_fin] using Fintype.card_congr (modeSplitEquiv n k)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  rw [hcard_eq, Nat.cast_mul]; linarith

/-- The set of real tensors whose every mode-`k` slice has at most `α * d_k⁻` nonzero entries. -/
noncomputable def sliceSparseSet (α : ℝ) : Set (((k : Fin d) → Fin (n k)) → ℝ) :=
  { S | ∀ (k : Fin d) (i : Fin (n k)),
    (l0Card (modeUnfold k S i) : ℝ) ≤
      α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ) }

/-- Definitional expansion of `Matrix.sliceSparseSet`. -/
theorem sliceSparseSet_def (α : ℝ) :
    sliceSparseSet (d := d) (n := n) α =
      { S | ∀ (k : Fin d) (i : Fin (n k)),
        (l0Card (modeUnfold k S i) : ℝ) ≤
          α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ) } := by rfl

/-- Membership characterization for `Matrix.sliceSparseSet`. -/
@[simp, grind =]
theorem mem_sliceSparseSet_iff {α : ℝ} {S : ((k : Fin d) → Fin (n k)) → ℝ} :
    S ∈ sliceSparseSet α ↔
      ∀ (k : Fin d) (i : Fin (n k)),
        (l0Card (modeUnfold k S i) : ℝ) ≤
          α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ) := by rfl

private lemma card_filter_tensorSupport_eq_l0Card (S : ((k : Fin d) → Fin (n k)) → ℝ)
    (k : Fin d) (i : Fin (n k)) :
    ((tensorSupport S).filter fun ω ↦ ω k = i).card = l0Card (modeUnfold k S i) := by
  classical
  rw [l0Card_def]
  refine Finset.card_bij (fun ω _ j ↦ ω j.1) (fun ω hω ↦ ?_) (fun ω₁ h₁ ω₂ h₂ heq ↦ ?_)
    (fun rest hrest ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_tensorSupport_iff] at hω ⊢
    have hsplit : (fun j ↦ if h : j = k then h ▸ i else ω j) = ω := funext fun j ↦ by
      split_ifs with h; exacts [h ▸ hω.2.symm, rfl]
    simpa [modeUnfold_apply, hsplit] using hω.1
  · simp only [Finset.mem_filter] at h₁ h₂
    exact funext fun j ↦ if hj : j = k then hj ▸ h₁.2.trans h₂.2.symm else congrFun heq ⟨j, hj⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrest
    have hsymm : (modeSplitEquiv n k).symm (i, rest) =
        fun j ↦ if h : j = k then h ▸ i else rest ⟨j, h⟩ :=
      funext (modeSplitEquiv_symm_apply n k i rest)
    refine ⟨(modeSplitEquiv n k).symm (i, rest), ?_, funext fun j ↦ by simp [j.2]⟩
    simp only [Finset.mem_filter, mem_tensorSupport_iff, hsymm]
    exact ⟨by simpa [modeUnfold_apply] using hrest, by simp⟩

/-- A tensor `S` belongs to `Matrix.sliceSparseSet α` if and only if its support
`Matrix.tensorSupport S` is mode-slice `α`-sparse. -/
theorem isSliceSparseFinset_tensorSupport_iff {α : ℝ} (S : ((k : Fin d) → Fin (n k)) → ℝ) :
    IsSliceSparseFinset α (tensorSupport S) ↔ S ∈ sliceSparseSet α := by
  simp only [isSliceSparseFinset_iff, mem_sliceSparseSet_iff, card_filter_tensorSupport_eq_l0Card]

/-- The zero tensor belongs to `Matrix.sliceSparseSet α` for all `0 ≤ α`. -/
theorem zero_mem_sliceSparseSet {α : ℝ} (hα : 0 ≤ α) :
    (0 : ((k : Fin d) → Fin (n k)) → ℝ) ∈ sliceSparseSet α := by
  rw [← isSliceSparseFinset_tensorSupport_iff, tensorSupport_zero]
  exact isSliceSparseFinset_empty hα

/-- Negation preserves membership in `Matrix.sliceSparseSet α`. -/
theorem neg_mem_sliceSparseSet {α : ℝ} {S : ((k : Fin d) → Fin (n k)) → ℝ}
    (hS : S ∈ sliceSparseSet α) : -S ∈ sliceSparseSet α := by
  rw [← isSliceSparseFinset_tensorSupport_iff, tensorSupport_neg,
    isSliceSparseFinset_tensorSupport_iff]; exact hS

/-- Scalar multiplication preserves membership in `Matrix.sliceSparseSet α`. -/
theorem smul_mem_sliceSparseSet {α : ℝ} (c : ℝ) {S : ((k : Fin d) → Fin (n k)) → ℝ}
    (hS : S ∈ sliceSparseSet α) : (c • S) ∈ sliceSparseSet α := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, mem_sliceSparseSet_iff]; intro k i
    have h0 : modeUnfold k (0 : ((k : Fin d) → Fin (n k)) → ℝ) i = 0 := by
      funext _; simp [modeUnfold_apply]
    rw [h0, l0Card_zero, Nat.cast_zero]; exact (Nat.cast_nonneg _).trans (hS k i)
  · rw [← isSliceSparseFinset_tensorSupport_iff, tensorSupport_smul hc,
      isSliceSparseFinset_tensorSupport_iff]; exact hS

/-- Monotonicity of `Matrix.sliceSparseSet` in `α`. -/
theorem sliceSparseSet_mono {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    sliceSparseSet (d := d) (n := n) α₁ ⊆ sliceSparseSet α₂ := fun _ hS ↦
  (isSliceSparseFinset_tensorSupport_iff _).mp
    (((isSliceSparseFinset_tensorSupport_iff _).mpr hS).mono hα)

/-- Total `ℓ₀`-cardinality bound for mode-slice sparse tensors of positive order `0 < d`. -/
theorem l0Card_le_of_mem_sliceSparseSet (hd : 0 < d) {α : ℝ}
    {S : ((k : Fin d) → Fin (n k)) → ℝ} (hS : S ∈ sliceSparseSet α) :
    (l0Card S : ℝ) ≤ α * (Fintype.card ((j : Fin d) → Fin (n j)) : ℝ) := by
  rw [← card_tensorSupport_eq_l0Card]
  exact card_le_of_isSliceSparseFinset hd ((isSliceSparseFinset_tensorSupport_iff S).mpr hS)

end SliceSparsity

/-! ### 3. Tensor Spikiness and Tucker Mode Incoherence -/

section SpikinessAndIncoherence

private lemma coordSupNorm_smul {ι : Type*} [Fintype ι] (c : ℝ) (A : ι → ℝ) :
    coordSupNorm (c • A) = |c| * coordSupNorm A := by
  refine le_antisymm ?_ ?_
  · rw [coordSupNorm_le_iff (mul_nonneg (abs_nonneg c) (coordSupNorm_nonneg A))]
    intro ω; rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_coordSupNorm A ω) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hcpos, coordSupNorm_le_iff (div_nonneg (coordSupNorm_nonneg _) hcpos.le)]
      intro ω; rw [le_div_iff₀' hcpos, ← abs_mul]
      simpa [Pi.smul_apply, smul_eq_mul] using abs_le_coordSupNorm (c • A) ω

private lemma card_pos_of_fun_ne_zero {ι R : Type*} [Fintype ι] [Zero R] {A : ι → R}
    (hA : A ≠ 0) : 0 < Fintype.card ι := by
  rw [Fintype.card_pos_iff]; by_contra hne; rw [not_nonempty_iff] at hne
  exact hA (funext fun ω ↦ False.elim (hne.false ω))

section Spikiness

variable {d : ℕ} {n : Fin d → ℕ}

/-- The tensor spikiness ratio `α_sp(A) = √(∏ j, n j) * coordSupNorm A / frobeniusNorm A`
(totalized to `0` when `A = 0`). -/
noncomputable def tensorSpikiness (A : ((k : Fin d) → Fin (n k)) → ℝ) : ℝ :=
  Real.sqrt (Fintype.card ((k : Fin d) → Fin (n k)) : ℝ) * coordSupNorm A / frobeniusNorm A

/-- Definitional expansion of `Matrix.tensorSpikiness`. -/
theorem tensorSpikiness_def (A : ((k : Fin d) → Fin (n k)) → ℝ) :
    tensorSpikiness A =
      Real.sqrt (Fintype.card ((k : Fin d) → Fin (n k)) : ℝ) * coordSupNorm A /
        frobeniusNorm A := by rfl

/-- `Matrix.tensorSpikiness` is always nonnegative. -/
theorem tensorSpikiness_nonneg (A : ((k : Fin d) → Fin (n k)) → ℝ) : 0 ≤ tensorSpikiness A := by
  rw [tensorSpikiness_def]
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (coordSupNorm_nonneg A))
    (frobeniusNorm_nonneg A)

/-- The spikiness of the zero tensor is `0`. -/
@[simp, grind =]
theorem tensorSpikiness_zero :
    tensorSpikiness (0 : ((k : Fin d) → Fin (n k)) → ℝ) = 0 := by simp [tensorSpikiness_def]

/-- Negation preserves `Matrix.tensorSpikiness`. -/
@[simp, grind =]
theorem tensorSpikiness_neg (A : ((k : Fin d) → Fin (n k)) → ℝ) :
    tensorSpikiness (-A) = tensorSpikiness A := by simp [tensorSpikiness_def]

/-- Nonzero scalar multiplication preserves `Matrix.tensorSpikiness`. -/
theorem tensorSpikiness_smul {c : ℝ} (hc : c ≠ 0) (A : ((k : Fin d) → Fin (n k)) → ℝ) :
    tensorSpikiness (c • A) = tensorSpikiness A := by
  rw [tensorSpikiness_def, tensorSpikiness_def, coordSupNorm_smul, frobeniusNorm_smul,
    ← mul_assoc, mul_comm (Real.sqrt _), mul_assoc, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

/-- Every nonzero tensor has spikiness at least `1`. -/
theorem one_le_tensorSpikiness {A : ((k : Fin d) → Fin (n k)) → ℝ} (hA : A ≠ 0) :
    1 ≤ tensorSpikiness A := by
  have hfrob_pos : 0 < frobeniusNorm A :=
    lt_of_le_of_ne (frobeniusNorm_nonneg A) (Ne.symm (mt (frobeniusNorm_eq_zero A).mp hA))
  have hsq : frobeniusNorm A ^ 2 ≤
      (Real.sqrt (Fintype.card ((k : Fin d) → Fin (n k)) : ℝ) * coordSupNorm A) ^ 2 := by
    rw [sq_frobeniusNorm, frobeniusInner_def, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ ω, A ω * A ω = ∑ ω, |A ω| ^ 2 := Finset.sum_congr rfl fun ω _ ↦ by rw [sq_abs, sq]
      _ ≤ ∑ _ω, coordSupNorm A ^ 2 := Finset.sum_le_sum fun ω _ ↦
          pow_le_pow_left₀ (abs_nonneg _) (abs_le_coordSupNorm A ω) 2
      _ = (Fintype.card ((k : Fin d) → Fin (n k)) : ℝ) * coordSupNorm A ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hle := (sq_le_sq₀ (frobeniusNorm_nonneg A)
    (mul_nonneg (Real.sqrt_nonneg _) (coordSupNorm_nonneg A))).mp hsq
  rwa [tensorSpikiness_def, one_le_div hfrob_pos]

private theorem coordSupNorm_eq_tensorSpikiness_mul {A : ((k : Fin d) → Fin (n k)) → ℝ}
    (hA : A ≠ 0) :
    coordSupNorm A =
      tensorSpikiness A * frobeniusNorm A /
        Real.sqrt (Fintype.card ((k : Fin d) → Fin (n k)) : ℝ) := by
  have hsqrt_pos := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (card_pos_of_fun_ne_zero hA))
  rw [tensorSpikiness_def, div_mul_cancel₀ _ (mt (frobeniusNorm_eq_zero A).mp hA),
    mul_div_cancel_left₀ _ hsqrt_pos.ne']

/-- Entrywise spikiness bound: for any nonzero tensor `A`,
`|A ω| ≤ tensorSpikiness A * frobeniusNorm A / √(∏ j, n j)`. -/
theorem abs_apply_le_tensorSpikiness_mul {A : ((k : Fin d) → Fin (n k)) → ℝ} (hA : A ≠ 0)
    (ω : (k : Fin d) → Fin (n k)) :
    |A ω| ≤
      tensorSpikiness A * frobeniusNorm A /
        Real.sqrt (Fintype.card ((k : Fin d) → Fin (n k)) : ℝ) :=
  (abs_le_coordSupNorm A ω).trans_eq (coordSupNorm_eq_tensorSpikiness_mul hA)

end Spikiness

section TuckerIncoherence

variable {d : ℕ} {n r : Fin d → ℕ}

/-- A Tucker decomposition `T : TuckerDecomp d n r ℝ` has mode incoherence at most `μ₀` if it is
orthogonal and every mode factor satisfies `(T.factors k).subspaceIncoherence ≤ μ₀`. -/
def HasTuckerIncoherence (T : TuckerDecomp d n r ℝ) (μ₀ : ℝ) : Prop :=
  T.IsOrthogonal ∧ ∀ k : Fin d, (T.factors k).subspaceIncoherence ≤ μ₀

/-- Definitional expansion of `Matrix.HasTuckerIncoherence`. -/
theorem hasTuckerIncoherence_def (T : TuckerDecomp d n r ℝ) (μ₀ : ℝ) :
    HasTuckerIncoherence T μ₀ ↔
      T.IsOrthogonal ∧ ∀ k : Fin d, (T.factors k).subspaceIncoherence ≤ μ₀ := Iff.rfl

/-- Characterization of `Matrix.HasTuckerIncoherence`. -/
@[simp, grind =]
theorem hasTuckerIncoherence_iff {T : TuckerDecomp d n r ℝ} {μ₀ : ℝ} :
    HasTuckerIncoherence T μ₀ ↔
      T.IsOrthogonal ∧ ∀ k : Fin d, (T.factors k).subspaceIncoherence ≤ μ₀ := Iff.rfl

/-- Monotonicity of `Matrix.HasTuckerIncoherence` in the incoherence bound `μ₀`. -/
theorem HasTuckerIncoherence.mono {T : TuckerDecomp d n r ℝ} {μ₀ μ₁ : ℝ} (hμ : μ₀ ≤ μ₁)
    (h : HasTuckerIncoherence T μ₀) : HasTuckerIncoherence T μ₁ := ⟨h.1, fun k ↦ (h.2 k).trans hμ⟩

/-- Rowwise Euclidean norm bound from Tucker mode incoherence: when `0 < n k` and `0 < r k`,
every row of `T.factors k` has Euclidean norm at most `√(μ₀ * r k / n k)`. -/
theorem HasTuckerIncoherence.rowL2Norm_le {T : TuckerDecomp d n r ℝ} {μ₀ : ℝ}
    (h : HasTuckerIncoherence T μ₀) (k : Fin d) (hn : 0 < n k) (hr : 0 < r k) (i : Fin (n k)) :
    (T.factors k).rowL2Norm i ≤ Real.sqrt (μ₀ * (r k : ℝ) / (n k : ℝ)) := by
  have : Nonempty (Fin (n k)) := ⟨⟨0, hn⟩⟩; have : Nonempty (Fin (r k)) := ⟨⟨0, hr⟩⟩
  have hle := (T.factors k).rowL2Norm_le_maxRowEuclideanNorm i
  rw [maxRowEuclideanNorm_eq_sqrt_subspaceIncoherence] at hle; simp only [Fintype.card_fin] at hle
  exact hle.trans (Real.sqrt_le_sqrt (by gcongr; exact h.2 k))

/-- Entrywise envelope bound from Tucker mode incoherence: when `∀ k, 0 < n k`,
`|T.eval ω| ≤ frobeniusNorm T.core * ∏ k, √(μ₀ * r k / n k)`. -/
theorem HasTuckerIncoherence.abs_eval_le {T : TuckerDecomp d n r ℝ} {μ₀ : ℝ}
    (h : HasTuckerIncoherence T μ₀) (hn : ∀ k : Fin d, 0 < n k) (ω : (k : Fin d) → Fin (n k)) :
    |T.eval ω| ≤
      frobeniusNorm T.core * ∏ k : Fin d, Real.sqrt (μ₀ * (r k : ℝ) / (n k : ℝ)) := by
  by_cases hr : ∀ k : Fin d, 0 < r k
  · let u : (k : Fin d) → Fin (r k) → ℝ := fun k j ↦ T.factors k (ω k) j
    have heval : T.eval ω = frobeniusInner (outerProd u) T.core := by
      rw [TuckerDecomp.eval_apply, frobeniusInner_def]
      exact Finset.sum_congr rfl fun idx _ ↦ by simp [u, outerProd_apply]
    have hnorm_u : frobeniusNorm (outerProd u) = ∏ k : Fin d, (T.factors k).rowL2Norm (ω k) := by
      rw [frobeniusNorm_outerProd]; refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [rowL2Norm_def]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [u, sq]
    have hprod := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun k _ ↦ rowL2Norm_nonneg _ _) (fun k _ ↦ h.rowL2Norm_le k (hn k) (hr k) (ω k))
    calc |T.eval ω| = |frobeniusInner (outerProd u) T.core| := by rw [heval]
      _ ≤ frobeniusNorm (outerProd u) * frobeniusNorm T.core :=
          abs_frobeniusInner_le_mul_frobeniusNorm _ _
      _ = frobeniusNorm T.core * ∏ k : Fin d, (T.factors k).rowL2Norm (ω k) := by
          rw [hnorm_u, mul_comm]
      _ ≤ frobeniusNorm T.core * ∏ k : Fin d, Real.sqrt (μ₀ * (r k : ℝ) / (n k : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod (frobeniusNorm_nonneg T.core)
  · push Not at hr; obtain ⟨k₀, hk₀⟩ := hr
    have hempty : IsEmpty ((k : Fin d) → Fin (r k)) :=
      ⟨fun idx ↦ Fin.elim0 (Nat.eq_zero_of_le_zero hk₀ ▸ idx k₀)⟩
    have heval0 : T.eval ω = 0 := by
      rw [TuckerDecomp.eval_apply]
      exact Finset.sum_eq_zero fun idx _ ↦ False.elim (hempty.false idx)
    rw [heval0, abs_zero]
    exact mul_nonneg (frobeniusNorm_nonneg T.core)
      (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)

private lemma rowL2Norm_mul_ge_singularValue_mul {m r : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hr : 1 ≤ r) (U : Matrix (Fin m) (Fin r) ℝ) (N : Matrix (Fin r) κ ℝ) (i : Fin m) :
    N.singularValue (r - 1) * U.rowL2Norm i ≤ (U * N).rowL2Norm i := by
  let x : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (U i)
  have hmul : Nᵀ.toEuclideanLin x = WithLp.toLp 2 ((U * N) i) := by
    ext col; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.mul_apply, x, WithLp.ofLp_toLp]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hsv := singularValue_min_mul_norm_le_norm_apply hr Nᵀ x
  rwa [singularValue_transpose, (U.rowL2Norm_eq_norm_toLp i).symm, hmul,
    ← (U * N).rowL2Norm_eq_norm_toLp i] at hsv

private lemma frobeniusNorm_eval_le_sqrt_mul_singularValue_zero {T : TuckerDecomp d n r ℝ}
    (k : Fin d) :
    frobeniusNorm T.eval ≤ Real.sqrt (r k : ℝ) * (modeUnfold k T.eval).singularValue 0 := by
  open scoped Matrix.Norms.Frobenius in
  let M := modeUnfold k T.eval
  obtain ⟨Z, hZ⟩ := exists_isTopLeftSingularBasis M (Nat.zero_le (Fintype.card (Fin (n k))))
  have hZ0 : Z * Zᵀ = 0 := by ext a b; simp [Matrix.mul_apply]
  have hres := hZ.frobenius_norm_one_sub_mul_transpose_mul_sq
  rw [hZ0, sub_zero, Matrix.one_mul] at hres
  have hfrob_sq : frobeniusNorm T.eval ^ 2 = ‖M‖ ^ 2 := by
    rw [← sq_frobeniusNorm_modeUnfold k T.eval, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    dsimp only [M]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ sq _
  set S := Finset.Ico 0 (min (Fintype.card (Fin (n k)))
    (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j))))
  have hfilter : ∑ j ∈ S, M.singularValue j ^ 2 =
      ∑ j ∈ S.filter (· < r k), M.singularValue j ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not S (· < r k)]
    have hzero : ∑ j ∈ S.filter (fun j ↦ ¬ j < r k), M.singularValue j ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hge := (T.rank_modeUnfold_eval_le k).trans
          (Nat.le_of_not_lt (Finset.mem_filter.mp hj).2)
        rw [singularValue_eq_zero_of_rank_le hge, zero_pow two_ne_zero]
    rw [hzero, add_zero]
  have hterm : ∑ j ∈ S.filter (· < r k), M.singularValue j ^ 2 ≤
      (r k : ℝ) * M.singularValue 0 ^ 2 := by
    have hsub : S.filter (· < r k) ⊆ Finset.Ico 0 (r k) := fun j hj ↦
      Finset.mem_Ico.mpr ⟨Nat.zero_le j, (Finset.mem_filter.mp hj).2⟩
    have hcard : ((S.filter (· < r k)).card : ℝ) ≤ r k :=
      Nat.cast_le.mpr ((Finset.card_le_card hsub).trans_eq (by simp))
    refine (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (M.singularValue_nonneg j)
      (M.singularValue_antitone (Nat.zero_le j)) 2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have hsq_le : frobeniusNorm T.eval ^ 2 ≤ (Real.sqrt (r k : ℝ) * M.singularValue 0) ^ 2 := by
    rw [hfrob_sq, hres, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hfilter]; exact hterm
  exact (sq_le_sq₀ (frobeniusNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (M.singularValue_nonneg 0))).mp hsq_le

/-- **Spikiness-to-incoherence bridge**: for any orthogonal Tucker decomposition `T` with positive
core ranks `∀ k, 0 < r k`, if every mode unfolding satisfies `σ_min ≤ σ_{r_k - 1}` (`0 < σ_min`)
and `σ_0 ≤ σ_max`, and `tensorSpikiness T.eval ≤ μ₁`, then `T` has Tucker mode incoherence at
most `(μ₁ * (σ_max / σ_min)) ^ 2`. -/
theorem hasTuckerIncoherence_of_tensorSpikiness_le {T : TuckerDecomp d n r ℝ}
    (hT : T.IsOrthogonal) (hr : ∀ k : Fin d, 0 < r k) {σ_min σ_max μ₁ : ℝ}
    (hσmin : 0 < σ_min)
    (hmin : ∀ k : Fin d, σ_min ≤ (modeUnfold k T.eval).singularValue (r k - 1))
    (hmax : ∀ k : Fin d, (modeUnfold k T.eval).singularValue 0 ≤ σ_max)
    (hμ : tensorSpikiness T.eval ≤ μ₁) :
    HasTuckerIncoherence T ((μ₁ * (σ_max / σ_min)) ^ 2) := by
  refine ⟨hT, fun k ↦ ?_⟩
  let M := modeUnfold k T.eval; let U := T.factors k
  let N := modeUnfold k T.core * (modeKronOp fun j : {j : Fin d // j ≠ k} ↦ T.factors j.1)ᵀ
  have hr_pos : (0 : ℝ) < r k := Nat.cast_pos.mpr (hr k)
  have hn_real : (0 : ℝ) < n k := Nat.cast_pos.mpr (lt_of_lt_of_le (hr k) (hT k).le_of_fin)
  have hM_eq : M = U * N := by
    dsimp only [M, U, N]
    rw [TuckerDecomp.eval_def, modeUnfold_multilinearContract, Matrix.mul_assoc]
  have hN_sv : N.singularValue (r k - 1) = M.singularValue (r k - 1) := by
    rw [hM_eq, (hT k).singularValue_mul_left]
  have hM_ne : M ≠ 0 := fun h0 ↦ by
    have hsv0 := hmin k; rw [show M = modeUnfold k T.eval from rfl] at h0
    rw [h0, singularValue_zero] at hsv0; linarith
  have hTeval_ne : T.eval ≠ 0 := fun h0 ↦ hM_ne (by ext i rest; simp [M, modeUnfold_apply, h0])
  have hμ_nn : 0 ≤ μ₁ := (tensorSpikiness_nonneg T.eval).trans hμ
  have hσmax_nn : 0 ≤ σ_max := (M.singularValue_nonneg 0).trans (hmax k)
  let d_minus := Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j))
  have hcard_eq : Fintype.card ((j : Fin d) → Fin (n j)) = n k * d_minus := by
    simpa [d_minus, Fintype.card_fin] using Fintype.card_congr (modeSplitEquiv n k)
  have hd_minus_pos : 0 < d_minus :=
    Nat.pos_of_mul_pos_left (hcard_eq ▸ card_pos_of_fun_ne_zero hTeval_ne)
  have hsqrt_minus_pos := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_minus_pos)
  have hrow_M (i : Fin (n k)) :
      M.rowL2Norm i ≤ Real.sqrt (d_minus : ℝ) * coordSupNorm T.eval := by
    refine (sq_le_sq₀ (M.rowL2Norm_nonneg i)
      (mul_nonneg (Real.sqrt_nonneg _) (coordSupNorm_nonneg _))).mp ?_
    rw [M.rowL2Norm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    refine (Finset.sum_le_sum fun rest _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    rw [← sq_abs (M i rest)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_coordSupNorm T.eval _) 2
  have hsup_eq : Real.sqrt (d_minus : ℝ) * coordSupNorm T.eval =
      tensorSpikiness T.eval * frobeniusNorm T.eval / Real.sqrt (n k : ℝ) := by
    rw [coordSupNorm_eq_tensorSpikiness_mul hTeval_ne, hcard_eq, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _)]; field_simp [hsqrt_minus_pos.ne']
  have hfrob_le : frobeniusNorm T.eval ≤ Real.sqrt (r k : ℝ) * σ_max :=
    (frobeniusNorm_eval_le_sqrt_mul_singularValue_zero k).trans
      (mul_le_mul_of_nonneg_left (hmax k) (Real.sqrt_nonneg _))
  have hrow_U (i : Fin (n k)) :
      U.rowL2Norm i ≤ (μ₁ * (σ_max / σ_min)) * Real.sqrt ((r k : ℝ) / (n k : ℝ)) := by
    have h1 : σ_min * U.rowL2Norm i ≤ M.rowL2Norm i := by
      have h := rowL2Norm_mul_ge_singularValue_mul (hr k) U N i
      rw [← hM_eq, hN_sv] at h
      exact (mul_le_mul_of_nonneg_right (hmin k) (U.rowL2Norm_nonneg i)).trans h
    have h2 : M.rowL2Norm i ≤ μ₁ * (Real.sqrt (r k : ℝ) * σ_max) / Real.sqrt (n k : ℝ) :=
      ((hrow_M i).trans_eq hsup_eq).trans (div_le_div_of_nonneg_right
        (mul_le_mul hμ hfrob_le (frobeniusNorm_nonneg _) hμ_nn) (Real.sqrt_nonneg _))
    refine ((le_div_iff₀' hσmin).mpr (h1.trans h2)).trans_eq ?_
    rw [Real.sqrt_div (Nat.cast_nonneg _)]; ring
  have hmax_U : U.maxRowEuclideanNorm ≤
      (μ₁ * (σ_max / σ_min)) * Real.sqrt ((r k : ℝ) / (n k : ℝ)) :=
    (U.maxRowEuclideanNorm_le_iff_rowL2Norm
      (mul_nonneg (mul_nonneg hμ_nn (div_nonneg hσmax_nn hσmin.le))
        (Real.sqrt_nonneg _))).mpr hrow_U
  have hsq_U : U.maxRowEuclideanNorm ^ 2 ≤
      (μ₁ * (σ_max / σ_min)) ^ 2 * ((r k : ℝ) / (n k : ℝ)) :=
    (pow_le_pow_left₀ (maxRowEuclideanNorm_nonneg U) hmax_U 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (div_nonneg hr_pos.le hn_real.le)])
  rw [subspaceIncoherence_def, Fintype.card_fin, Fintype.card_fin]
  calc ((n k : ℝ) / (r k : ℝ)) * U.maxRowEuclideanNorm ^ 2
      ≤ ((n k : ℝ) / (r k : ℝ)) * ((μ₁ * (σ_max / σ_min)) ^ 2 * ((r k : ℝ) / (n k : ℝ))) :=
        mul_le_mul_of_nonneg_left hsq_U (div_nonneg hn_real.le hr_pos.le)
    _ = (μ₁ * (σ_max / σ_min)) ^ 2 := by field_simp [hn_real.ne', hr_pos.ne']

end TuckerIncoherence

end SpikinessAndIncoherence

/-! ### 4. Entrywise Truncation and Trimmed HOSVD -/

section TruncationAndTrimming

section Truncation

/-- Entrywise amplitude truncation clipping every entry `W ω` with `τ < |W ω|` to
`τ * Real.sign (W ω)`. -/
noncomputable def tensorTrunc {ι : Type*} (τ : ℝ) (W : ι → ℝ) : ι → ℝ :=
  fun ω ↦ if τ < |W ω| then τ * Real.sign (W ω) else W ω

/-- Definitional expansion of `Matrix.tensorTrunc`. -/
theorem tensorTrunc_def {ι : Type*} (τ : ℝ) (W : ι → ℝ) :
    tensorTrunc τ W = fun ω ↦ if τ < |W ω| then τ * Real.sign (W ω) else W ω := by rfl

/-- Entrywise evaluation of `Matrix.tensorTrunc`. -/
@[simp, grind =]
theorem tensorTrunc_apply {ι : Type*} (τ : ℝ) (W : ι → ℝ) (ω : ι) :
    tensorTrunc τ W ω = if τ < |W ω| then τ * Real.sign (W ω) else W ω := by rfl

/-- Entrywise truncation commutes with negation. -/
@[simp, grind =]
theorem tensorTrunc_neg {ι : Type*} (τ : ℝ) (W : ι → ℝ) :
    tensorTrunc τ (-W) = -tensorTrunc τ W := by
  ext ω; simp only [tensorTrunc_apply, Pi.neg_apply, abs_neg, Real.sign_neg]; split_ifs <;> ring

private lemma abs_real_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

/-- Every entry of `Matrix.tensorTrunc τ W` has absolute value at most `τ` when `0 ≤ τ`. -/
theorem abs_tensorTrunc_le {ι : Type*} {τ : ℝ} (hτ : 0 ≤ τ) (W : ι → ℝ) (ω : ι) :
    |tensorTrunc τ W ω| ≤ τ := by
  rw [tensorTrunc_apply]; split_ifs with h
  · rw [abs_mul, abs_of_nonneg hτ]; exact mul_le_of_le_one_right hτ (abs_real_sign_le_one (W ω))
  · exact not_lt.mp h

/-- On a finite index type, `coordSupNorm (tensorTrunc τ W) ≤ τ` whenever `0 ≤ τ`. -/
theorem coordSupNorm_tensorTrunc_le {ι : Type*} [Fintype ι] {τ : ℝ} (hτ : 0 ≤ τ) (W : ι → ℝ) :
    coordSupNorm (tensorTrunc τ W) ≤ τ :=
  (coordSupNorm_le_iff hτ).mpr (abs_tensorTrunc_le hτ W)

/-- Entrywise contraction: if `|T ω| ≤ τ` and `0 ≤ τ`, then clipping `W ω` to `[-τ, τ]`
does not increase `|· - T ω|`. -/
theorem abs_tensorTrunc_sub_le {ι : Type*} {τ : ℝ} (hτ : 0 ≤ τ) {W T : ι → ℝ} {ω : ι}
    (hT : |T ω| ≤ τ) : |tensorTrunc τ W ω - T ω| ≤ |W ω - T ω| := by
  rw [tensorTrunc_apply]; split_ifs with h
  · have hT_bounds : -τ ≤ T ω ∧ T ω ≤ τ := abs_le.mp hT
    rcases lt_trichotomy (W ω) 0 with hneg | hzero | hpos
    · rw [Real.sign_of_neg hneg, mul_neg_one]; have hW : W ω < -τ := by linarith [abs_of_neg hneg]
      rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)]; linarith
    · rw [hzero, abs_zero] at h; linarith
    · rw [Real.sign_of_pos hpos, mul_one]; have hW : τ < W ω := by linarith [abs_of_pos hpos]
      rw [abs_of_nonneg (by linarith), abs_of_pos (by linarith)]; linarith
  · exact le_rfl

/-- Frobenius contraction: if `0 ≤ τ` and `coordSupNorm T ≤ τ`, then entrywise `τ`-truncation
does not increase the Frobenius distance to `T`. -/
theorem frobeniusNorm_tensorTrunc_sub_le {ι : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ k, Fintype (Θ k)] {τ : ℝ} (hτ : 0 ≤ τ) (W : ((k : ι) → Θ k) → ℝ)
    {T : ((k : ι) → Θ k) → ℝ} (hT : coordSupNorm T ≤ τ) :
    frobeniusNorm (tensorTrunc τ W - T) ≤ frobeniusNorm (W - T) := by
  refine (sq_le_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp ?_
  rw [sq_frobeniusNorm, sq_frobeniusNorm, frobeniusInner_def, frobeniusInner_def]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  simp only [Pi.sub_apply]
  rw [← sq, ← sq, ← sq_abs (tensorTrunc τ W ω - T ω), ← sq_abs (W ω - T ω)]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_tensorTrunc_sub_le hτ ((abs_le_coordSupNorm T ω).trans hT)) 2

end Truncation

section Trimming

variable {d : ℕ} {n : Fin d → ℕ}

/-- Entrywise trimmed HOSVD: truncate entries of `W` at threshold `ζ / 2` before computing the
rank-`r` truncated HOSVD evaluation. -/
noncomputable def tensorTrim (ζ : ℝ) (r : Fin d → ℕ)
    (W : ((k : Fin d) → Fin (n k)) → ℝ) : ((k : Fin d) → Fin (n k)) → ℝ :=
  (hosvd (tensorTrunc (ζ / 2) W) r).eval

/-- Definitional expansion of `Matrix.tensorTrim`. -/
theorem tensorTrim_def (ζ : ℝ) (r : Fin d → ℕ) (W : ((k : Fin d) → Fin (n k)) → ℝ) :
    tensorTrim ζ r W = (hosvd (tensorTrunc (ζ / 2) W) r).eval := by rfl

/-- Entrywise evaluation of `Matrix.tensorTrim`. -/
@[simp, grind =]
theorem tensorTrim_apply (ζ : ℝ) (r : Fin d → ℕ) (W : ((k : Fin d) → Fin (n k)) → ℝ)
    (ω : (k : Fin d) → Fin (n k)) :
    tensorTrim ζ r W ω = (hosvd (tensorTrunc (ζ / 2) W) r).eval ω := by rfl

/-- Every mode-`k` unfolding of `Matrix.tensorTrim ζ r W` has rank at most `r k`. -/
theorem rank_modeUnfold_tensorTrim_le (ζ : ℝ) (r : Fin d → ℕ)
    (W : ((k : Fin d) → Fin (n k)) → ℝ) (k : Fin d) :
    (modeUnfold k (tensorTrim ζ r W)).rank ≤ r k := by
  rw [tensorTrim_def]
  exact ((hosvd (tensorTrunc (ζ / 2) W) r).rank_modeUnfold_eval_le k).trans (min_le_left _ _)

/-- **Trimmed HOSVD quasi-optimality**: if `0 ≤ ζ`, `coordSupNorm T ≤ ζ / 2`, and
`∀ k, (modeUnfold k T).rank ≤ r k`, then
`frobeniusNorm (tensorTrim ζ r W - T) ≤ (√d + 1) * frobeniusNorm (W - T)`. -/
theorem frobeniusNorm_sub_tensorTrim_le {ζ : ℝ} (hζ : 0 ≤ ζ) {r : Fin d → ℕ}
    (W : ((k : Fin d) → Fin (n k)) → ℝ) {T : ((k : Fin d) → Fin (n k)) → ℝ}
    (hT_sup : coordSupNorm T ≤ ζ / 2) (hT_rank : ∀ k : Fin d, (modeUnfold k T).rank ≤ r k) :
    frobeniusNorm (tensorTrim ζ r W - T) ≤ (Real.sqrt d + 1) * frobeniusNorm (W - T) := by
  set W_tr := tensorTrunc (ζ / 2) W
  have htri : frobeniusNorm (tensorTrim ζ r W - T) ≤
      frobeniusNorm (tensorTrim ζ r W - W_tr) + frobeniusNorm (W_tr - T) := by
    rw [show tensorTrim ζ r W - T = (tensorTrim ζ r W - W_tr) + (W_tr - T) by abel]
    exact frobeniusNorm_add_le _ _
  have hhosvd :
      frobeniusNorm (tensorTrim ζ r W - W_tr) ≤ Real.sqrt d * frobeniusNorm (W_tr - T) := by
    rw [← frobeniusNorm_neg, neg_sub, tensorTrim_def]
    exact frobeniusNorm_sub_hosvd_eval_le_sqrt_mul_of_rank_le W_tr hT_rank
  have htrunc := frobeniusNorm_tensorTrunc_sub_le (div_nonneg hζ zero_le_two) W hT_sup
  calc frobeniusNorm (tensorTrim ζ r W - T)
      ≤ Real.sqrt d * frobeniusNorm (W_tr - T) + frobeniusNorm (W_tr - T) := by linarith
    _ = (Real.sqrt d + 1) * frobeniusNorm (W_tr - T) := by ring
    _ ≤ (Real.sqrt d + 1) * frobeniusNorm (W - T) :=
        mul_le_mul_of_nonneg_left htrunc (by positivity)

end Trimming

end TruncationAndTrimming

/-! ### 5. Concrete `Fin 2 × Fin 2` Witnesses -/

section Witnesses

private def finTwoPairEquiv : ((k : Fin 2) → Fin (![2, 2] k)) ≃ Fin 2 × Fin 2 where
  toFun ω := (ω 0, ω 1)
  invFun p k := match k with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
  left_inv ω := funext fun k ↦ by fin_cases k <;> rfl
  right_inv _ := rfl

private def finTwoRestZeroEquiv :
    ((j : {j : Fin 2 // j ≠ (0 : Fin 2)}) → Fin (![2, 2] j)) ≃ Fin 2 where
  toFun rest := rest ⟨1, by decide⟩
  invFun a j := match j with | ⟨⟨0, _⟩, hj⟩ => absurd rfl hj | ⟨⟨1, _⟩, _⟩ => a
  left_inv rest := funext fun ⟨⟨j, hlt⟩, hj⟩ ↦
    match j, hlt, hj with | 0, _, hj => absurd rfl hj | 1, _, _ => rfl
  right_inv _ := rfl

private def finTwoRestOneEquiv :
    ((j : {j : Fin 2 // j ≠ (1 : Fin 2)}) → Fin (![2, 2] j)) ≃ Fin 2 where
  toFun rest := rest ⟨0, by decide⟩
  invFun a j := match j with | ⟨⟨0, _⟩, _⟩ => a | ⟨⟨1, _⟩, hj⟩ => absurd rfl hj
  left_inv rest := funext fun ⟨⟨j, hlt⟩, hj⟩ ↦
    match j, hlt, hj with | 0, _, _ => rfl | 1, _, hj => absurd rfl hj
  right_inv _ := rfl

private lemma fin_two_cases (k : Fin 2) : k = 0 ∨ k = 1 :=
  match k with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma sum_finTwoPair (f : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ) :
    ∑ ω, f ω = (f (finTwoPairEquiv.symm (0, 0)) + f (finTwoPairEquiv.symm (0, 1))) +
      (f (finTwoPairEquiv.symm (1, 0)) + f (finTwoPairEquiv.symm (1, 1))) := by
  rw [← Fintype.sum_equiv finTwoPairEquiv.symm (fun p ↦ f (finTwoPairEquiv.symm p)) _
    fun _ ↦ rfl]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Positive slice-sparse witness: `idTensorFinTwo` is nonzero with `ℓ₀`-cardinality `2` and
belongs to `sliceSparseSet (1 / 2)` on `2 × 2` grids. -/
theorem idTensorFinTwo_mem_sliceSparseSet :
    idTensorFinTwo ≠ 0 ∧ l0Card idTensorFinTwo = 2 ∧ idTensorFinTwo ∈ sliceSparseSet (1 / 2) := by
  have hne : idTensorFinTwo ≠ 0 := fun h ↦ by
    have h0 := congrFun h (finTwoPairEquiv.symm (0, 0))
    simp [finTwoPairEquiv, idTensorFinTwo_apply] at h0
  have hl0 : l0Card idTensorFinTwo = 2 := by
    classical
    rw [l0Card_def, Finset.card_filter, Fintype.sum_equiv finTwoPairEquiv _
      (fun p : Fin 2 × Fin 2 ↦ if p.1.1 = p.2.1 then 1 else 0) fun ω ↦ by
        by_cases h : (ω 0 : ℕ) = (ω 1 : ℕ) <;> simp [finTwoPairEquiv, idTensorFinTwo_apply, h]]
    decide
  refine ⟨hne, hl0, fun k i ↦ ?_⟩
  classical
  rcases fin_two_cases k with rfl | rfl
  · have hcard := (Fintype.card_congr finTwoRestZeroEquiv).trans (Fintype.card_fin 2)
    have hl0s : l0Card (modeUnfold 0 idTensorFinTwo i) = 1 := by
      rw [l0Card_def, Finset.card_filter, Fintype.sum_equiv finTwoRestZeroEquiv _
        (fun a : Fin 2 ↦ if i.1 = a.1 then 1 else 0) fun rest ↦ by
          rw [show finTwoRestZeroEquiv rest = rest ⟨1, by decide⟩ from rfl]
          by_cases h : (i : ℕ) = (rest ⟨1, by decide⟩ : ℕ) <;>
            simp [modeUnfold_apply, idTensorFinTwo_apply, show (1 : Fin 2) ≠ 0 by decide, h]]
      rw [Fin.sum_univ_two]; rcases fin_two_cases i with rfl | rfl <;> simp
    rw [hl0s, hcard]; norm_num
  · have hcard := (Fintype.card_congr finTwoRestOneEquiv).trans (Fintype.card_fin 2)
    have hl0s : l0Card (modeUnfold 1 idTensorFinTwo i) = 1 := by
      rw [l0Card_def, Finset.card_filter, Fintype.sum_equiv finTwoRestOneEquiv _
        (fun a : Fin 2 ↦ if a.1 = i.1 then 1 else 0) fun rest ↦ by
          rw [show finTwoRestOneEquiv rest = rest ⟨0, by decide⟩ from rfl]
          by_cases h : (rest ⟨0, by decide⟩ : ℕ) = (i : ℕ) <;>
            simp [modeUnfold_apply, idTensorFinTwo_apply, show (0 : Fin 2) ≠ 1 by decide, h]]
      rw [Fin.sum_univ_two]; rcases fin_two_cases i with rfl | rfl <;> simp
    rw [hl0s, hcard]; norm_num

/-- Negative slice-sparsity witness and minimal spikiness witness: the `2 × 2` all-ones matrix
fails `sliceSparseSet (1 / 2)` and attains the minimal spikiness `tensorSpikiness = 1`. -/
theorem allOnesFinTwo_notMem_sliceSparseSet :
    let J : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ := fun _ ↦ 1
    J ∉ sliceSparseSet (1 / 2) ∧ tensorSpikiness J = 1 := by
  intro J
  have hcard_rest : Fintype.card ((j : {j : Fin 2 // j ≠ 0}) → Fin (![2, 2] j)) = 2 :=
    (Fintype.card_congr finTwoRestZeroEquiv).trans (Fintype.card_fin 2)
  refine ⟨fun hmem ↦ ?_, ?_⟩
  · have h0 := hmem 0 ⟨0, by decide⟩
    have hl0 : l0Card (modeUnfold 0 J ⟨0, by decide⟩) = 2 := by
      classical
      rw [l0Card_def, Finset.card_filter, Fintype.sum_equiv finTwoRestZeroEquiv _
        (fun _ : Fin 2 ↦ 1) fun _ ↦ by rw [modeUnfold_apply]; simp [J]]; simp
    rw [hl0, hcard_rest] at h0; norm_num at h0
  · have hcard : Fintype.card ((k : Fin 2) → Fin (![2, 2] k)) = 4 :=
      (Fintype.card_congr finTwoPairEquiv).trans (by decide)
    have hsup : coordSupNorm J = 1 :=
      le_antisymm ((coordSupNorm_le_iff zero_le_one).mpr fun _ ↦ by simp [J])
        (by simpa [J] using abs_le_coordSupNorm J (finTwoPairEquiv.symm (0, 0)))
    have hfrob : frobeniusNorm J = 2 := by
      rw [frobeniusNorm_def, frobeniusInner_def,
        show ∑ ω : (k : Fin 2) → Fin (![2, 2] k), J ω * J ω = ((4 : ℕ) : ℝ) by
          simp [J, Finset.card_univ, hcard],
        show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [tensorSpikiness_def, hcard, hsup, hfrob,
      show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; norm_num

/-- Concrete `2 × 2` spikiness witness strictly exceeding `1`:
`tensorSpikiness idTensorFinTwo = √2`. -/
theorem exists_tensorSpikiness_gt_one_fin_two :
    tensorSpikiness idTensorFinTwo = Real.sqrt 2 ∧ 1 < tensorSpikiness idTensorFinTwo := by
  have hcard : Fintype.card ((k : Fin 2) → Fin (![2, 2] k)) = 4 :=
    (Fintype.card_congr finTwoPairEquiv).trans (by decide)
  have hsup : coordSupNorm idTensorFinTwo = 1 :=
    le_antisymm ((coordSupNorm_le_iff zero_le_one).mpr fun ω ↦ by
        simp only [idTensorFinTwo_apply]; split_ifs <;> norm_num)
      (by simpa [finTwoPairEquiv, idTensorFinTwo_apply] using
        abs_le_coordSupNorm idTensorFinTwo (finTwoPairEquiv.symm (0, 0)))
  have hfrob : frobeniusNorm idTensorFinTwo = Real.sqrt 2 := by
    rw [frobeniusNorm_def, frobeniusInner_def, sum_finTwoPair]
    simp [finTwoPairEquiv, idTensorFinTwo_apply]; norm_num
  have hsp : tensorSpikiness idTensorFinTwo = Real.sqrt 2 := by
    rw [tensorSpikiness_def, hcard, hsup, hfrob, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two, mul_one, div_eq_iff (Real.sqrt_pos.mpr zero_lt_two).ne',
      Real.mul_self_sqrt zero_le_two]
  exact ⟨hsp, by rw [hsp, Real.lt_sqrt (by norm_num)]; norm_num⟩

/-- Non-vacuity witness for `Matrix.HasTuckerIncoherence`: the flat `2 × 2` rank-`(1, 1)` Tucker
decomposition with `Matrix.constUnitColMatrix 2` factors has minimal incoherence `μ₀ = 1`. -/
theorem exists_tuckerIncoherence_fin_two :
    ∃ T : TuckerDecomp 2 ![2, 2] ![1, 1] ℝ,
      HasTuckerIncoherence T 1 ∧ T.eval = fun _ ↦ 1 := by
  let G : (k : Fin 2) → Matrix (Fin (![2, 2] k)) (Fin (![1, 1] k)) ℝ
    | ⟨0, _⟩ => constUnitColMatrix 2 | ⟨1, _⟩ => constUnitColMatrix 2
  let T : TuckerDecomp 2 ![2, 2] ![1, 1] ℝ := ⟨fun _ ↦ 2, G⟩
  refine ⟨T, ⟨fun k ↦ by fin_cases k <;> exact isOrthonormalCols_constUnitColMatrix zero_lt_two,
    fun k ↦ by
      fin_cases k <;> exact (subspaceIncoherence_constUnitColMatrix zero_lt_two).le⟩, ?_⟩
  ext ω
  rw [TuckerDecomp.eval_apply, Finset.sum_eq_single (fun k ↦ ⟨0, by fin_cases k <;> decide⟩)]
  · simp only [T, Fin.prod_univ_two]
    rw [show G 0 (ω 0) ⟨0, by decide⟩ = 1 / Real.sqrt 2 from constUnitColMatrix_apply 2 _ _,
      show G 1 (ω 1) ⟨0, by decide⟩ = 1 / Real.sqrt 2 from constUnitColMatrix_apply 2 _ _]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; rw [Real.sq_sqrt zero_le_two]
  · intro idx _ hne
    exact absurd (funext fun k ↦ by
      rcases fin_two_cases k with rfl | rfl <;>
        exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (idx _).2))) hne
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Concrete `2 × 2` strict contraction witness for `Matrix.tensorTrunc`: clipping a spike at
`(0,0)` strictly reduces the Frobenius distance to `idTensorFinTwo` (`1 < √5`). -/
theorem exists_tensorTrunc_strict_contraction_fin_two :
    let W : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ :=
      fun ω ↦ if (ω 0 : ℕ) = 0 ∧ (ω 1 : ℕ) = 0 then 3 else 0
    coordSupNorm (tensorTrunc 1 W) ≤ 1 ∧
      frobeniusNorm (tensorTrunc 1 W - idTensorFinTwo) = 1 ∧
      frobeniusNorm (W - idTensorFinTwo) = Real.sqrt 5 ∧
      frobeniusNorm (tensorTrunc 1 W - idTensorFinTwo) < frobeniusNorm (W - idTensorFinTwo) := by
  intro W
  have hfrob_tr : frobeniusNorm (tensorTrunc 1 W - idTensorFinTwo) = 1 := by
    rw [frobeniusNorm_def, frobeniusInner_def, sum_finTwoPair]
    simp only [Pi.sub_apply, tensorTrunc_apply, W, idTensorFinTwo_apply, finTwoPairEquiv,
      Equiv.coe_fn_symm_mk, Fin.val_zero, Fin.val_one]
    norm_num [Real.sign_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hfrob_W : frobeniusNorm (W - idTensorFinTwo) = Real.sqrt 5 := by
    rw [frobeniusNorm_def, frobeniusInner_def, sum_finTwoPair]
    simp only [Pi.sub_apply, W, idTensorFinTwo_apply, finTwoPairEquiv, Equiv.coe_fn_symm_mk,
      Fin.val_zero, Fin.val_one]; norm_num
  refine ⟨coordSupNorm_tensorTrunc_le zero_le_one W, hfrob_tr, hfrob_W, ?_⟩
  rw [hfrob_tr, hfrob_W, Real.lt_sqrt (by norm_num)]; norm_num

end Witnesses

end Matrix
