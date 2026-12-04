/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.CircularUnitary.SubsetConvolution
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Algebraic Borodin–Okounkov Identity in the Subset Convolution Algebra

This module develops the $\ell^1$-norm and componentwise infinite-sum calculus on the finite
subset convolution algebra `ProbabilityTheory.SubsetAlgebra S`, proves finite-dimensional
matrix identities (Jacobi's complementary minor formula, the Woodbury matrix identity, and
nilpotent matrix inversion over `SubsetAlgebra S`), and establishes the algebraic
Borodin–Okounkov identity expressing the determinant of an $N \times N$ Toeplitz matrix over
`SubsetAlgebra S` with a finite-rank Wiener–Hopf symbol as the product of its strong Szegő
limit and a finite-rank Fredholm determinant.

All results are proved under standard Lean axioms.

## Main declarations

* **Matrix identities**: `PaperLib.Matrix.det_submatrix_topLeft_eq_det_mul_det_inv_bottomRight`,
  `PaperLib.Matrix.woodbury_one_sub_mul`.
* **$\ell^1$-norm and infinite sums on `SubsetAlgebra S`**:
  `PaperLib.ProbabilityTheory.SubsetAlgebra` declarations `subsetNorm`, `subsetNorm_def`,
  `subsetNorm_nonneg`, `norm_eval_le_subsetNorm`, `subsetNorm_zero`, `subsetNorm_one`,
  `subsetNorm_add_le`, `subsetNorm_neg`, `subsetNorm_sub_le`, `subsetNorm_smul`,
  `subsetNorm_sum_le`, `subsetNorm_mul_le`, `subsetTsum`, `subsetTsum_def`,
  `eval_subsetTsum_of_subset`, `eval_subsetTsum`, `summable_eval_of_summable_subsetNorm`,
  `summable_subsetNorm_iff`, `subsetNorm_subsetTsum_le`, `subsetTsum_eq_finset_sum`,
  `subsetTsum_sub_finset_range`, `tendsto_eval_subsetTsum_tail`, `subsetTsum_mul_left`,
  `subsetTsum_mul_right`, `subsetTsum_add`, `subsetTsum_smul`, `subsetTsum_comm`.
* **Nilpotent matrix inversion**: `PaperLib.ProbabilityTheory.matrix_pow_succ_card_eq_zero`,
  `matrix_one_sub_mul_geom_sum`, `matrix_geom_sum_mul_one_sub`, `matrix_one_add_mul_alt_geom_sum`,
  `matrix_alt_geom_sum_mul_one_add`.
* **Borodin–Okounkov identity**: `PaperLib.ProbabilityTheory.subsetTsum_toeplitz_mul_assoc`,
  `PaperLib.ProbabilityTheory.det_toeplitz_eq_szego_mul_det_one_sub_hankel`.

## Formalization notes

None.
-/

open scoped BigOperators

public section

/-! ## Finite-Dimensional Matrix Identities -/

namespace PaperLib.Matrix

/-- **Jacobi's complementary minor identity** for square matrices over a commutative ring:
if `A * B = 1`, then the leading `N × N` principal minor of `A` equals `det A` times the
trailing `(M - N) × (M - N)` principal minor of `B`. -/
theorem det_submatrix_topLeft_eq_det_mul_det_inv_bottomRight
    {R : Type*} [CommRing R] {M N : ℕ} (hNM : N ≤ M)
    (A B : Matrix (Fin M) (Fin M) R) (hAB : A * B = 1) :
    (A.submatrix (fun i : Fin N ↦ ⟨i.1, lt_of_lt_of_le i.2 hNM⟩)
      (fun i : Fin N ↦ ⟨i.1, lt_of_lt_of_le i.2 hNM⟩)).det =
    A.det * (B.submatrix (fun i : Fin (M - N) ↦ ⟨N + i.1, by omega⟩)
      (fun i : Fin (M - N) ↦ ⟨N + i.1, by omega⟩)).det := by
  let e : Fin N ⊕ Fin (M - N) ≃ Fin M := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNM))
  let A' : Matrix (Fin N ⊕ Fin (M - N)) (Fin N ⊕ Fin (M - N)) R := A.submatrix e e
  let B' : Matrix (Fin N ⊕ Fin (M - N)) (Fin N ⊕ Fin (M - N)) R := B.submatrix e e
  have hAB' : A' * B' = 1 := by
    change A.submatrix e e * B.submatrix e e = 1
    rw [Matrix.submatrix_mul_equiv A B e e e, hAB, Matrix.submatrix_one_equiv]
  have hmul : Matrix.fromBlocks A'.toBlocks₁₁ A'.toBlocks₁₂ A'.toBlocks₂₁ A'.toBlocks₂₂ *
      Matrix.fromBlocks B'.toBlocks₁₁ B'.toBlocks₁₂ B'.toBlocks₂₁ B'.toBlocks₂₂ =
      Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) R) 0 0 1 := by
    rw [Matrix.fromBlocks_toBlocks, Matrix.fromBlocks_toBlocks, hAB', Matrix.fromBlocks_one]
  rw [Matrix.fromBlocks_multiply] at hmul
  have h12 : A'.toBlocks₁₁ * B'.toBlocks₁₂ + A'.toBlocks₁₂ * B'.toBlocks₂₂ = 0 := by
    simpa only [Matrix.toBlocks_fromBlocks₁₂] using congrArg Matrix.toBlocks₁₂ hmul
  have h22 : A'.toBlocks₂₁ * B'.toBlocks₁₂ + A'.toBlocks₂₂ * B'.toBlocks₂₂ = 1 := by
    simpa only [Matrix.toBlocks_fromBlocks₂₂] using congrArg Matrix.toBlocks₂₂ hmul
  have hkey : A' * Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) R) B'.toBlocks₁₂ 0 B'.toBlocks₂₂ =
      Matrix.fromBlocks A'.toBlocks₁₁ 0 A'.toBlocks₂₁ 1 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks A']
    rw [Matrix.fromBlocks_multiply]; simp [h12, h22]
  have hdet := congrArg Matrix.det hkey
  simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul, mul_one] at hdet
  have hA11 : A'.toBlocks₁₁ = A.submatrix (fun i : Fin N ↦ ⟨i.1, lt_of_lt_of_le i.2 hNM⟩)
      (fun i : Fin N ↦ ⟨i.1, lt_of_lt_of_le i.2 hNM⟩) :=
    Matrix.ext fun i j ↦ by simp [A', Matrix.toBlocks₁₁, e, finSumFinEquiv_apply_left]; rfl
  have hB22 : B'.toBlocks₂₂ = B.submatrix (fun i : Fin (M - N) ↦ ⟨N + i.1, by omega⟩)
      (fun i : Fin (M - N) ↦ ⟨N + i.1, by omega⟩) :=
    Matrix.ext fun i j ↦ by simp [B', Matrix.toBlocks₂₂, e, finSumFinEquiv_apply_right]; rfl
  rw [hA11, hB22, show A'.det = A.det from Matrix.det_submatrix_equiv_self e A] at hdet
  exact hdet.symm

/-- **Woodbury matrix identity** in multiplicative form: if `(1 - V * U) * W = 1`, then
`(1 - U * V) * (1 + U * W * V) = 1`. -/
theorem woodbury_one_sub_mul
    {R : Type*} [Ring R] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (U : Matrix m n R) (V : Matrix n m R) (W : Matrix n n R) (hW : (1 - V * U) * W = 1) :
    (1 - U * V) * (1 + U * W * V) = 1 := by
  have hVU : V * U * W = W - 1 := by
    have h1 : W - V * U * W = 1 := by simpa [sub_mul, one_mul, Matrix.mul_assoc] using hW
    calc V * U * W = W - (W - V * U * W) := by abel
      _ = W - 1 := by rw [h1]
  calc (1 - U * V) * (1 + U * W * V)
      = (1 - U * V) + (1 - U * V) * (U * W * V) := by rw [mul_add, mul_one]
    _ = (1 - U * V) + (U * W * V - U * (V * U * W) * V) := by
          rw [sub_mul, one_mul]; simp only [Matrix.mul_assoc]
    _ = (1 - U * V) + (U * W * V - U * (W - 1) * V) := by rw [hVU]
    _ = (1 - U * V) + (U * W * V - (U * W * V - U * V)) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    _ = 1 := by abel

end PaperLib.Matrix

/-! ## $\ell^1$-Norm and Componentwise Infinite Sums on `SubsetAlgebra` -/

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

namespace SubsetAlgebra

open _root_.ProbabilityTheory.SubsetAlgebra

/-- The $\ell^1$-norm of an element `a ∈ SubsetAlgebra S`, defined as the sum of `‖a.eval J‖`
over all subsets `J ⊆ S`. -/
noncomputable def subsetNorm {α : Type*} {S : Finset α} (a : SubsetAlgebra S) : ℝ :=
  ∑ J ∈ S.powerset, ‖a.eval J‖

/-- Definitional unfolding of `SubsetAlgebra.subsetNorm`. -/
theorem subsetNorm_def {α : Type*} {S : Finset α} (a : SubsetAlgebra S) :
    subsetNorm a = ∑ J ∈ S.powerset, ‖a.eval J‖ := by rfl

/-- The $\ell^1$-norm on `SubsetAlgebra S` is nonnegative. -/
theorem subsetNorm_nonneg {α : Type*} {S : Finset α} (a : SubsetAlgebra S) :
    0 ≤ subsetNorm a := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Every subset component of `a` is bounded in norm by `subsetNorm a`. -/
theorem norm_eval_le_subsetNorm {α : Type*} {S : Finset α} (a : SubsetAlgebra S) (J : Finset α) :
    ‖a.eval J‖ ≤ subsetNorm a := by
  classical
  by_cases hJ : J ⊆ S
  · exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_powerset.mpr hJ)
  · rw [eval_eq_zero_of_not_subset a hJ, norm_zero]; exact subsetNorm_nonneg a

/-- The $\ell^1$-norm of `0` in `SubsetAlgebra S` is `0`. -/
@[simp] theorem subsetNorm_zero {α : Type*} {S : Finset α} :
    subsetNorm (0 : SubsetAlgebra S) = 0 := by simp [subsetNorm_def]

/-- The $\ell^1$-norm of `1` in `SubsetAlgebra S` is `1`. -/
@[simp] theorem subsetNorm_one {α : Type*} {S : Finset α} :
    subsetNorm (1 : SubsetAlgebra S) = 1 := by
  classical
  rw [subsetNorm_def, Finset.sum_eq_single (∅ : Finset α)]
  · simp
  · intro J _ hJne; simp [eval_one_of_ne_empty hJne]
  · exact fun h ↦ absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h

/-- Triangle inequality for `subsetNorm`. -/
theorem subsetNorm_add_le {α : Type*} {S : Finset α} (a b : SubsetAlgebra S) :
    subsetNorm (a + b) ≤ subsetNorm a + subsetNorm b := by
  rw [subsetNorm_def, subsetNorm_def, subsetNorm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun J _ ↦ by rw [eval_add]; exact norm_add_le _ _

/-- Negation preserves `subsetNorm`. -/
@[simp] theorem subsetNorm_neg {α : Type*} {S : Finset α} (a : SubsetAlgebra S) :
    subsetNorm (-a) = subsetNorm a := by simp [subsetNorm_def]

/-- Triangle inequality for subtraction under `subsetNorm`. -/
theorem subsetNorm_sub_le {α : Type*} {S : Finset α} (a b : SubsetAlgebra S) :
    subsetNorm (a - b) ≤ subsetNorm a + subsetNorm b := by
  rw [sub_eq_add_neg]; simpa [subsetNorm_neg] using subsetNorm_add_le a (-b)

/-- Scalar homogeneity of `subsetNorm`. -/
@[simp] theorem subsetNorm_smul {α : Type*} {S : Finset α} (c : ℂ) (a : SubsetAlgebra S) :
    subsetNorm (c • a) = ‖c‖ * subsetNorm a := by simp [subsetNorm_def, Finset.mul_sum]

/-- Finite-sum triangle inequality for `subsetNorm`. -/
theorem subsetNorm_sum_le {α ι : Type*} {S : Finset α} (t : Finset ι) (f : ι → SubsetAlgebra S) :
    subsetNorm (∑ i ∈ t, f i) ≤ ∑ i ∈ t, subsetNorm (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (subsetNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Submultiplicativity of `subsetNorm` on `SubsetAlgebra S`. -/
theorem subsetNorm_mul_le {α : Type*} {S : Finset α} (a b : SubsetAlgebra S) :
    subsetNorm (a * b) ≤ subsetNorm a * subsetNorm b := by
  classical
  have h1 : subsetNorm (a * b) ≤
      ∑ I ∈ S.powerset, ∑ J ∈ I.powerset, ‖a.eval J‖ * ‖b.eval (I \ J)‖ := by
    rw [subsetNorm_def]
    exact Finset.sum_le_sum fun I _ ↦ by rw [eval_mul]; exact (norm_sum_le _ _).trans (by simp)
  refine h1.trans ?_
  let φ : (Σ _ : Finset α, Finset α) → Finset α × Finset α := fun p ↦ (p.2, p.1 \ p.2)
  have hinj : Set.InjOn φ
      (S.powerset.sigma Finset.powerset : Set (Σ _ : Finset α, Finset α)) := by
    intro ⟨I₁, J₁⟩ hp ⟨I₂, J₂⟩ hq hpq
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_powerset] at hp hq
    have h2 : J₁ = J₂ := congrArg Prod.fst hpq
    have hdiff : I₁ \ J₁ = I₂ \ J₂ := congrArg Prod.snd hpq
    have h1eq : I₁ = I₂ := by
      rw [← Finset.union_sdiff_of_subset hp.2, ← Finset.union_sdiff_of_subset hq.2, hdiff, h2]
    subst h1eq; subst h2; rfl
  have hsub : (S.powerset.sigma Finset.powerset).image φ ⊆ S.powerset ×ˢ S.powerset := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product, φ] at hp ⊢
    exact ⟨hp.2.trans hp.1, Finset.sdiff_subset.trans hp.1⟩
  calc ∑ I ∈ S.powerset, ∑ J ∈ I.powerset, ‖a.eval J‖ * ‖b.eval (I \ J)‖
      = ∑ p ∈ S.powerset.sigma Finset.powerset, ‖a.eval p.2‖ * ‖b.eval (p.1 \ p.2)‖ :=
        Finset.sum_sigma' S.powerset Finset.powerset (fun I J ↦ ‖a.eval J‖ * ‖b.eval (I \ J)‖)
    _ = ∑ x ∈ (S.powerset.sigma Finset.powerset).image φ, ‖a.eval x.1‖ * ‖b.eval x.2‖ := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ x ∈ S.powerset ×ˢ S.powerset, ‖a.eval x.1‖ * ‖b.eval x.2‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          mul_nonneg (norm_nonneg _) (norm_nonneg _)
    _ = subsetNorm a * subsetNorm b := by
        rw [subsetNorm_def, subsetNorm_def, Finset.sum_mul_sum, Finset.sum_product]

/-- Componentwise infinite sum in `SubsetAlgebra S`, defined on each subset `J ⊆ S` by
summing `(f i).eval J` in `ℂ`. -/
noncomputable def subsetTsum {α ι : Type*} {S : Finset α}
    (f : ι → SubsetAlgebra S) : SubsetAlgebra S :=
  SubsetAlgebra.ofFun S fun J ↦ ∑' i, (f i).eval J

/-- Definitional unfolding of `SubsetAlgebra.subsetTsum`. -/
theorem subsetTsum_def {α ι : Type*} {S : Finset α} (f : ι → SubsetAlgebra S) :
    subsetTsum f = SubsetAlgebra.ofFun S (fun J ↦ ∑' i, (f i).eval J) := by rfl

/-- Evaluation of `subsetTsum f` at a subset `J ⊆ S`. -/
theorem eval_subsetTsum_of_subset {α ι : Type*} {S : Finset α}
    (f : ι → SubsetAlgebra S) {J : Finset α} (hJ : J ⊆ S) :
    (subsetTsum f).eval J = ∑' i, (f i).eval J := eval_ofFun _ hJ

/-- Evaluation of `subsetTsum f` at any finite set `J`. -/
@[simp] theorem eval_subsetTsum {α ι : Type*} {S : Finset α}
    (f : ι → SubsetAlgebra S) (J : Finset α) :
    (subsetTsum f).eval J = ∑' i, (f i).eval J := by
  by_cases hJ : J ⊆ S
  · exact eval_subsetTsum_of_subset f hJ
  · rw [eval_eq_zero_of_not_subset _ hJ]; simp_rw [eval_eq_zero_of_not_subset _ hJ, tsum_zero]

/-- Summability of `subsetNorm (f i)` implies summability of each component `(f i).eval J`. -/
theorem summable_eval_of_summable_subsetNorm {α ι : Type*} {S : Finset α}
    {f : ι → SubsetAlgebra S} (hf : Summable fun i ↦ subsetNorm (f i)) :
    ∀ J ⊆ S, Summable fun i ↦ (f i).eval J :=
  fun J _ ↦ Summable.of_norm_bounded hf fun i ↦ norm_eval_le_subsetNorm (f i) J

/-- Summability of `subsetNorm (f i)` is equivalent to componentwise absolute summability of
`(f i).eval J` for every subset `J ⊆ S`. -/
theorem summable_subsetNorm_iff {α ι : Type*} {S : Finset α} {f : ι → SubsetAlgebra S} :
    Summable (fun i ↦ subsetNorm (f i)) ↔ ∀ J ⊆ S, Summable (fun i ↦ ‖(f i).eval J‖) :=
  ⟨fun hf J _ ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun i ↦ norm_eval_le_subsetNorm (f i) J) hf,
    fun h ↦ by
      simp_rw [subsetNorm_def]
      exact summable_sum fun J hJ ↦ h J (Finset.mem_powerset.mp hJ)⟩

/-- Infinite triangle inequality for `subsetNorm` and `subsetTsum`. -/
theorem subsetNorm_subsetTsum_le {α ι : Type*} {S : Finset α}
    {f : ι → SubsetAlgebra S} (hf : Summable fun i ↦ subsetNorm (f i)) :
    subsetNorm (subsetTsum f) ≤ ∑' i, subsetNorm (f i) := by
  rw [subsetNorm_def]
  have hsum_norm : ∀ J ∈ S.powerset, Summable fun i ↦ ‖(f i).eval J‖ := fun J _ ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ norm_eval_le_subsetNorm (f i) J) hf
  calc ∑ J ∈ S.powerset, ‖(subsetTsum f).eval J‖
      = ∑ J ∈ S.powerset, ‖∑' i, (f i).eval J‖ := by simp
    _ ≤ ∑ J ∈ S.powerset, ∑' i, ‖(f i).eval J‖ :=
        Finset.sum_le_sum fun J hJ ↦ norm_tsum_le_tsum_norm (hsum_norm J hJ)
    _ = ∑' i, ∑ J ∈ S.powerset, ‖(f i).eval J‖ := (Summable.tsum_finsetSum hsum_norm).symm
    _ = ∑' i, subsetNorm (f i) := by simp [subsetNorm_def]

/-- If `f` vanishes outside a finite set `s`, then `subsetTsum f` equals the finite sum over `s`. -/
theorem subsetTsum_eq_finset_sum {α ι : Type*} {S : Finset α}
    {f : ι → SubsetAlgebra S} {s : Finset ι} (h : ∀ i ∉ s, f i = 0) :
    subsetTsum f = ∑ i ∈ s, f i :=
  ext_eval fun J hJ ↦ by
    rw [eval_subsetTsum_of_subset _ hJ, eval_sum]
    exact tsum_eq_sum fun i hi ↦ by rw [h i hi, eval_zero]

/-- Subtracting the leading `N` partial sum from a `ℕ`-indexed `subsetTsum` leaves the shifted
tail sum. -/
theorem subsetTsum_sub_finset_range {α : Type*} {S : Finset α}
    {f : ℕ → SubsetAlgebra S} (hf : Summable fun k ↦ subsetNorm (f k)) (N : ℕ) :
    subsetTsum f - ∑ k ∈ Finset.range N, f k = subsetTsum fun k ↦ f (N + k) := by
  refine ext_eval fun J hJ ↦ ?_
  rw [eval_sub, eval_subsetTsum_of_subset _ hJ, eval_sum, eval_subsetTsum_of_subset _ hJ]
  have hsplit := (summable_eval_of_summable_subsetNorm hf J hJ).sum_add_tsum_nat_add N
  rw [show (∑' k : ℕ, (f (k + N)).eval J) = ∑' k : ℕ, (f (N + k)).eval J by
    congr 1; funext k; rw [Nat.add_comm]] at hsplit
  exact sub_eq_of_eq_add' hsplit.symm

/-- The tail of a `subsetNorm`-summable `ℕ`-indexed series converges to `0` at every subset
`J ⊆ S`. -/
theorem tendsto_eval_subsetTsum_tail {α : Type*} {S : Finset α}
    {f : ℕ → SubsetAlgebra S} (hf : Summable fun k ↦ subsetNorm (f k)) :
    ∀ J ⊆ S, Filter.Tendsto (fun M ↦ (subsetTsum fun k ↦ f (M + k)).eval J)
      Filter.atTop (nhds 0) := fun J hJ ↦ by
  have hsub := (tendsto_const_nhds (x := ∑' k : ℕ, (f k).eval J)).sub
    (summable_eval_of_summable_subsetNorm hf J hJ).hasSum.tendsto_sum_nat
  rw [sub_self] at hsub
  refine hsub.congr fun M ↦ ?_
  simpa [eval_sub, eval_sum, eval_subsetTsum_of_subset _ hJ] using
    congrArg (fun a : SubsetAlgebra S ↦ a.eval J) (subsetTsum_sub_finset_range hf M)

/-- Left multiplication distributes over an $\ell^1$-summable `subsetTsum`. -/
theorem subsetTsum_mul_left {α ι : Type*} {S : Finset α}
    (a : SubsetAlgebra S) {f : ι → SubsetAlgebra S}
    (hf : Summable fun i ↦ subsetNorm (f i)) :
    a * subsetTsum f = subsetTsum fun i ↦ a * f i := by
  classical
  refine ext_eval fun I hI ↦ ?_
  rw [eval_mul, eval_subsetTsum_of_subset _ hI]
  have hsumm : ∀ J ∈ I.powerset, Summable fun i ↦ a.eval J * (f i).eval (I \ J) := fun J _ ↦
    (summable_eval_of_summable_subsetNorm hf (I \ J) (Finset.sdiff_subset.trans hI)).mul_left _
  calc ∑ J ∈ I.powerset, a.eval J * (subsetTsum f).eval (I \ J)
      = ∑ J ∈ I.powerset, ∑' i, a.eval J * (f i).eval (I \ J) :=
        Finset.sum_congr rfl fun J _ ↦ by rw [eval_subsetTsum, tsum_mul_left]
    _ = ∑' i, ∑ J ∈ I.powerset, a.eval J * (f i).eval (I \ J) :=
        (Summable.tsum_finsetSum hsumm).symm
    _ = ∑' i, (a * f i).eval I := by simp [eval_mul]

/-- Right multiplication distributes over an $\ell^1$-summable `subsetTsum`. -/
theorem subsetTsum_mul_right {α ι : Type*} {S : Finset α}
    {f : ι → SubsetAlgebra S} (a : SubsetAlgebra S) (hf : Summable fun i ↦ subsetNorm (f i)) :
    subsetTsum f * a = subsetTsum fun i ↦ f i * a := by
  rw [mul_comm, subsetTsum_mul_left a hf]; congr 1; funext i; exact mul_comm a (f i)

/-- Additivity of `subsetTsum` for $\ell^1$-summable families. -/
theorem subsetTsum_add {α ι : Type*} {S : Finset α}
    {f g : ι → SubsetAlgebra S} (hf : Summable fun i ↦ subsetNorm (f i))
    (hg : Summable fun i ↦ subsetNorm (g i)) :
    subsetTsum (fun i ↦ f i + g i) = subsetTsum f + subsetTsum g :=
  ext_eval fun I hI ↦ by
    simp only [eval_subsetTsum_of_subset _ hI, eval_add]
    exact (summable_eval_of_summable_subsetNorm hf I hI).tsum_add
      (summable_eval_of_summable_subsetNorm hg I hI)

/-- Scalar multiplication commutes with `subsetTsum`. -/
theorem subsetTsum_smul {α ι : Type*} {S : Finset α} (c : ℂ) (f : ι → SubsetAlgebra S) :
    subsetTsum (fun i ↦ c • f i) = c • subsetTsum f :=
  ext_eval fun I hI ↦ by simp [eval_subsetTsum_of_subset _ hI, eval_smul, tsum_mul_left]

/-- Fubini interchange of iterated `subsetTsum` for jointly $\ell^1$-summable families. -/
theorem subsetTsum_comm {α ι κ : Type*} {S : Finset α}
    {f : ι → κ → SubsetAlgebra S} (hf : Summable fun p : ι × κ ↦ subsetNorm (f p.1 p.2)) :
    subsetTsum (fun i ↦ subsetTsum fun j ↦ f i j) =
      subsetTsum (fun j ↦ subsetTsum fun i ↦ f i j) := by
  refine ext_eval fun I hI ↦ ?_
  simp_rw [eval_subsetTsum_of_subset _ hI]
  let f' : ι → κ → ℂ := fun i j ↦ (f i j).eval I
  exact (Summable.tsum_comm (f := f')
    (Summable.of_norm_bounded hf fun ⟨i, j⟩ ↦ norm_eval_le_subsetNorm (f i j) I)).symm

end SubsetAlgebra

/-! ## Nilpotent Matrix Invertibility over `SubsetAlgebra S` -/

private theorem eval_matrix_pow_eq_zero_of_lt {α m : Type*} [Fintype m] [DecidableEq m]
    {S : Finset α} {A : Matrix m m (SubsetAlgebra S)} (hA : ∀ r s, (A r s).eval ∅ = 0) :
    ∀ k : ℕ, ∀ r s : m, ∀ I : Finset α, I.card < k → ((A ^ k) r s).eval I = 0
  | 0, _, _, _, hI => absurd hI (Nat.not_lt_zero _)
  | k + 1, r, s, I, hI => by
    classical
    rw [pow_succ, Matrix.mul_apply, SubsetAlgebra.eval_sum]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [SubsetAlgebra.eval_mul]
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    by_cases hIJ : I \ J = ∅
    · rw [hIJ, hA t s, mul_zero]
    · have hssub : J ⊂ I := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.mem_powerset.mp hJ, fun heq ↦ by subst heq; exact hIJ (Finset.sdiff_self J)⟩
      rw [eval_matrix_pow_eq_zero_of_lt hA k r t J
        (Nat.lt_of_lt_of_le (Finset.card_lt_card hssub) (Nat.le_of_lt_succ hI)), zero_mul]

/-- Any square matrix over `SubsetAlgebra S` whose entries vanish at `∅` is nilpotent of index
at most `S.card + 1`. -/
theorem matrix_pow_succ_card_eq_zero {α m : Type*} [Fintype m] [DecidableEq m]
    {S : Finset α} {A : Matrix m m (SubsetAlgebra S)} (hA : ∀ r s, (A r s).eval ∅ = 0) :
    A ^ (S.card + 1) = 0 :=
  Matrix.ext fun r s ↦ SubsetAlgebra.ext_eval fun I hI ↦ by
    rw [Matrix.zero_apply, SubsetAlgebra.eval_zero]
    exact eval_matrix_pow_eq_zero_of_lt hA _ r s I (Nat.lt_succ_of_le (Finset.card_le_card hI))

/-- Explicit Neumann-series right inverse of `1 - A` when every entry of `A` vanishes at `∅`. -/
theorem matrix_one_sub_mul_geom_sum {α m : Type*} [Fintype m] [DecidableEq m]
    {S : Finset α} {A : Matrix m m (SubsetAlgebra S)} (hA : ∀ r s, (A r s).eval ∅ = 0) :
    (1 - A) * (∑ d ∈ Finset.range (S.card + 1), A ^ d) = 1 := by
  have hcomm : (1 - A) * (∑ d ∈ Finset.range (S.card + 1), A ^ d) =
      (∑ d ∈ Finset.range (S.card + 1), A ^ d) * (1 - A) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_sub_distrib, ← pow_succ, ← pow_succ']
  rw [hcomm, geom_sum_mul_neg, matrix_pow_succ_card_eq_zero hA, sub_zero]

/-- Explicit Neumann-series left inverse of `1 - A` when every entry of `A` vanishes at `∅`. -/
theorem matrix_geom_sum_mul_one_sub {α m : Type*} [Fintype m] [DecidableEq m]
    {S : Finset α} {A : Matrix m m (SubsetAlgebra S)} (hA : ∀ r s, (A r s).eval ∅ = 0) :
    (∑ d ∈ Finset.range (S.card + 1), A ^ d) * (1 - A) = 1 := by
  rw [geom_sum_mul_neg, matrix_pow_succ_card_eq_zero hA, sub_zero]

/-- Explicit alternating Neumann-series right inverse of `1 + A` when every entry of `A`
vanishes at `∅`. -/
theorem matrix_one_add_mul_alt_geom_sum {α m : Type*} [Fintype m] [DecidableEq m]
    {S : Finset α} {A : Matrix m m (SubsetAlgebra S)} (hA : ∀ r s, (A r s).eval ∅ = 0) :
    (1 + A) * (∑ d ∈ Finset.range (S.card + 1), ((-1 : ℂ) ^ d) • A ^ d) = 1 := by
  have h := matrix_one_sub_mul_geom_sum (A := -A) fun r s ↦ by simp [hA r s]
  simpa [sub_neg_eq_add, show (∑ d ∈ Finset.range (S.card + 1), (-A) ^ d) =
    ∑ d ∈ Finset.range (S.card + 1), ((-1 : ℂ) ^ d) • A ^ d from
    Finset.sum_congr rfl fun d _ ↦ by rw [← neg_one_smul ℂ A, smul_pow]] using h

/-- Explicit alternating Neumann-series left inverse of `1 + A` when every entry of `A`
vanishes at `∅`. -/
theorem matrix_alt_geom_sum_mul_one_add {α m : Type*} [Fintype m] [DecidableEq m]
    {S : Finset α} {A : Matrix m m (SubsetAlgebra S)} (hA : ∀ r s, (A r s).eval ∅ = 0) :
    (∑ d ∈ Finset.range (S.card + 1), ((-1 : ℂ) ^ d) • A ^ d) * (1 + A) = 1 := by
  have h := matrix_geom_sum_mul_one_sub (A := -A) fun r s ↦ by simp [hA r s]
  simpa [sub_neg_eq_add, show (∑ d ∈ Finset.range (S.card + 1), (-A) ^ d) =
    ∑ d ∈ Finset.range (S.card + 1), ((-1 : ℂ) ^ d) • A ^ d from
    Finset.sum_congr rfl fun d _ ↦ by rw [← neg_one_smul ℂ A, smul_pow]] using h

/-! ## Half-Line Toeplitz Associativity and the Algebraic Borodin–Okounkov Identity -/

private theorem summable_subsetNorm_mul_left_of_bound {α ι : Type*} {S : Finset α}
    {f g : ι → SubsetAlgebra S} (hf : Summable fun i ↦ SubsetAlgebra.subsetNorm (f i))
    {C : ℝ} (hg : ∀ i, SubsetAlgebra.subsetNorm (g i) ≤ C) :
    Summable fun i ↦ SubsetAlgebra.subsetNorm (f i * g i) :=
  Summable.of_nonneg_of_le (fun _ ↦ SubsetAlgebra.subsetNorm_nonneg _)
    (fun i ↦ (SubsetAlgebra.subsetNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hg i) (SubsetAlgebra.subsetNorm_nonneg _))) (hf.mul_right C)

private theorem summable_subsetNorm_mul_right_of_bound {α ι : Type*} {S : Finset α}
    {f g : ι → SubsetAlgebra S} (hg : Summable fun i ↦ SubsetAlgebra.subsetNorm (g i))
    {C : ℝ} (hf : ∀ i, SubsetAlgebra.subsetNorm (f i) ≤ C) :
    Summable fun i ↦ SubsetAlgebra.subsetNorm (f i * g i) :=
  Summable.of_nonneg_of_le (fun _ ↦ SubsetAlgebra.subsetNorm_nonneg _)
    (fun i ↦ (SubsetAlgebra.subsetNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hf i) (SubsetAlgebra.subsetNorm_nonneg _))) (hg.mul_left C)

private theorem subsetNorm_le_tsum_of_summable {α ι : Type*} {S : Finset α}
    {f : ι → SubsetAlgebra S} (hf : Summable fun i ↦ SubsetAlgebra.subsetNorm (f i)) (i : ι) :
    SubsetAlgebra.subsetNorm (f i) ≤ ∑' j, SubsetAlgebra.subsetNorm (f j) :=
  hf.le_tsum i fun _ _ ↦ SubsetAlgebra.subsetNorm_nonneg _

private theorem summable_toeplitz_shift {α : Type*} {S : Finset α}
    {f : ℤ → SubsetAlgebra S} (hf : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (f n)) (r : ℕ) :
    Summable fun k : ℕ ↦ SubsetAlgebra.subsetNorm (f ((r : ℤ) - (k : ℤ))) :=
  hf.comp_injective (i := fun k : ℕ ↦ (r : ℤ) - (k : ℤ)) fun _ _ h ↦ by dsimp at h; omega

private theorem summable_toeplitz_shift_right {α : Type*} {S : Finset α}
    {f : ℤ → SubsetAlgebra S} (hf : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (f n)) (s : ℕ) :
    Summable fun k : ℕ ↦ SubsetAlgebra.subsetNorm (f ((k : ℤ) - (s : ℤ))) :=
  hf.comp_injective (i := fun k : ℕ ↦ (k : ℤ) - (s : ℤ)) fun _ _ h ↦ by dsimp at h; omega

private theorem summable_toeplitz_mul {α : Type*} {S : Finset α} {f g : ℤ → SubsetAlgebra S}
    (hf : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (f n))
    (hg : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (g n)) (r s : ℕ) :
    Summable fun k : ℕ ↦
      SubsetAlgebra.subsetNorm (f ((r : ℤ) - (k : ℤ)) * g ((k : ℤ) - (s : ℤ))) :=
  summable_subsetNorm_mul_left_of_bound (summable_toeplitz_shift hf r)
    fun k ↦ subsetNorm_le_tsum_of_summable hg ((k : ℤ) - (s : ℤ))

private theorem summable_prod_triple {α : Type*} {S : Finset α}
    {a c : ℕ → SubsetAlgebra S} {b : ℕ → ℕ → SubsetAlgebra S}
    (ha : Summable fun k ↦ SubsetAlgebra.subsetNorm (a k))
    (hc : Summable fun m ↦ SubsetAlgebra.subsetNorm (c m))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ k m, SubsetAlgebra.subsetNorm (b k m) ≤ C) :
    Summable fun p : ℕ × ℕ ↦ SubsetAlgebra.subsetNorm (a p.1 * b p.1 p.2 * c p.2) :=
  Summable.of_nonneg_of_le (fun _ ↦ SubsetAlgebra.subsetNorm_nonneg _)
    (fun p ↦ (SubsetAlgebra.subsetNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((SubsetAlgebra.subsetNorm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (hb p.1 p.2) (SubsetAlgebra.subsetNorm_nonneg _)))
      (SubsetAlgebra.subsetNorm_nonneg _)))
    (Summable.mul_of_nonneg (ha.mul_right C) hc
      (fun _ ↦ mul_nonneg (SubsetAlgebra.subsetNorm_nonneg _) hC)
      (fun _ ↦ SubsetAlgebra.subsetNorm_nonneg _))

private theorem subsetTsum_prod_assoc {α : Type*} {S : Finset α}
    {a c : ℕ → SubsetAlgebra S} {b : ℕ → ℕ → SubsetAlgebra S}
    (ha : Summable fun k ↦ SubsetAlgebra.subsetNorm (a k))
    (hc : Summable fun m ↦ SubsetAlgebra.subsetNorm (c m))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ k m, SubsetAlgebra.subsetNorm (b k m) ≤ C) :
    SubsetAlgebra.subsetTsum (fun k : ℕ ↦
      a k * SubsetAlgebra.subsetTsum fun m : ℕ ↦ b k m * c m) =
    SubsetAlgebra.subsetTsum (fun m : ℕ ↦
      (SubsetAlgebra.subsetTsum fun k : ℕ ↦ a k * b k m) * c m) := by
  have h1 : (fun k : ℕ ↦ a k * SubsetAlgebra.subsetTsum fun m : ℕ ↦ b k m * c m) =
      fun k : ℕ ↦ SubsetAlgebra.subsetTsum fun m : ℕ ↦ a k * b k m * c m := funext fun k ↦ by
    rw [SubsetAlgebra.subsetTsum_mul_left (a k) (summable_subsetNorm_mul_right_of_bound hc (hb k))]
    congr 1; funext m; exact (mul_assoc _ _ _).symm
  have h2 : (fun m : ℕ ↦ (SubsetAlgebra.subsetTsum fun k : ℕ ↦ a k * b k m) * c m) =
      fun m : ℕ ↦ SubsetAlgebra.subsetTsum fun k : ℕ ↦ a k * b k m * c m := funext fun m ↦
    SubsetAlgebra.subsetTsum_mul_right (c m)
      (summable_subsetNorm_mul_left_of_bound ha fun k ↦ hb k m)
  rw [h1, h2]
  exact SubsetAlgebra.subsetTsum_comm (f := fun k m ↦ a k * b k m * c m)
    (summable_prod_triple ha hc hC hb)

/-- Fubini associativity for the triple product of half-line Toeplitz operators over
`SubsetAlgebra S` with $\ell^1$-summable symbols. -/
theorem subsetTsum_toeplitz_mul_assoc {α : Type*} {S : Finset α}
    {f₁ f₂ f₃ : ℤ → SubsetAlgebra S}
    (hf₁ : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (f₁ n))
    (hf₂ : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (f₂ n))
    (hf₃ : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (f₃ n)) (r s : ℕ) :
    SubsetAlgebra.subsetTsum (fun k₂ : ℕ ↦
      (SubsetAlgebra.subsetTsum (fun k₁ : ℕ ↦
        f₁ ((r : ℤ) - (k₁ : ℤ)) * f₂ ((k₁ : ℤ) - (k₂ : ℤ)))) * f₃ ((k₂ : ℤ) - (s : ℤ))) =
    SubsetAlgebra.subsetTsum (fun k₁ : ℕ ↦
      f₁ ((r : ℤ) - (k₁ : ℤ)) *
        SubsetAlgebra.subsetTsum (fun k₂ : ℕ ↦
          f₂ ((k₁ : ℤ) - (k₂ : ℤ)) * f₃ ((k₂ : ℤ) - (s : ℤ)))) :=
  (subsetTsum_prod_assoc (summable_toeplitz_shift hf₁ r) (summable_toeplitz_shift_right hf₃ s)
    (tsum_nonneg fun _ ↦ SubsetAlgebra.subsetNorm_nonneg _)
    (fun k₁ k₂ ↦ subsetNorm_le_tsum_of_summable hf₂ ((k₁ : ℤ) - (k₂ : ℤ)))).symm

private theorem subsetTsum_int_split_nat {α : Type*} {S : Finset α}
    {g : ℤ → SubsetAlgebra S} (hg : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (g n)) :
    SubsetAlgebra.subsetTsum g =
      SubsetAlgebra.subsetTsum (fun k : ℕ ↦ g (k : ℤ)) +
      SubsetAlgebra.subsetTsum (fun m : ℕ ↦ g (-((m : ℤ) + 1))) :=
  SubsetAlgebra.ext_eval fun J hJ ↦ by
    simp only [SubsetAlgebra.eval_subsetTsum_of_subset _ hJ, SubsetAlgebra.eval_add]
    let g' : ℤ → ℂ := fun n ↦ (g n).eval J
    let e : ℕ ⊕ ℕ ≃ ℤ := Equiv.intEquivNatSumNat.symm
    have hsum_e : Summable (g' ∘ e) :=
      (Equiv.summable_iff e).mpr (SubsetAlgebra.summable_eval_of_summable_subsetNorm hg J hJ)
    change (∑' n : ℤ, g' n) = (∑' k : ℕ, g' (k : ℤ)) + ∑' m : ℕ, g' (-((m : ℤ) + 1))
    rw [(Equiv.tsum_eq e g').symm, Summable.tsum_sum (f := fun x ↦ g' (e x))
      (hsum_e.comp_injective Sum.inl_injective) (hsum_e.comp_injective Sum.inr_injective),
      show (fun m : ℕ ↦ g' (e (Sum.inr m))) = fun m : ℕ ↦ g' (-((m : ℤ) + 1)) from
        funext fun m ↦ by change g' (Int.negSucc m) = _; rw [Int.negSucc_eq]]; rfl

private theorem summable_int_conv {α : Type*} {S : Finset α} {f g : ℤ → SubsetAlgebra S}
    (hf : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (f n))
    (hg : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (g n)) (r s : ℕ) :
    Summable fun k : ℤ ↦ SubsetAlgebra.subsetNorm (f ((r : ℤ) - k) * g (k - (s : ℤ))) :=
  summable_subsetNorm_mul_right_of_bound
    (hg.comp_injective (i := fun k : ℤ ↦ k - (s : ℤ)) fun _ _ h ↦ by dsimp at h; omega)
    fun k ↦ subsetNorm_le_tsum_of_summable hf ((r : ℤ) - k)

private theorem subsetTsum_int_conv_shift {α : Type*} {S : Finset α}
    (f g : ℤ → SubsetAlgebra S) (r s : ℕ) :
    SubsetAlgebra.subsetTsum (fun k : ℤ ↦ f ((r : ℤ) - k) * g (k - (s : ℤ))) =
      SubsetAlgebra.subsetTsum (fun k : ℤ ↦ f (((r : ℤ) - (s : ℤ)) - k) * g k) :=
  SubsetAlgebra.ext_eval fun J hJ ↦ by
    rw [SubsetAlgebra.eval_subsetTsum_of_subset _ hJ, SubsetAlgebra.eval_subsetTsum_of_subset _ hJ,
      ← Equiv.tsum_eq (Equiv.addRight (s : ℤ))
        (fun k : ℤ ↦ (f ((r : ℤ) - k) * g (k - (s : ℤ))).eval J)]
    congr 1; funext k; simp only [Equiv.coe_addRight]
    rw [show (r : ℤ) - (k + (s : ℤ)) = (r : ℤ) - (s : ℤ) - k by ring,
      show k + (s : ℤ) - (s : ℤ) = k by ring]

private theorem subsetTsum_toeplitz_eq_conv {α : Type*} {S : Finset α} {f g : ℤ → SubsetAlgebra S}
    (hf : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (f n))
    (hg : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (g n)) (r s : ℕ)
    (hvan : ∀ m : ℕ, f ((r : ℤ) - (-((m : ℤ) + 1))) * g (-((m : ℤ) + 1) - (s : ℤ)) = 0) :
    SubsetAlgebra.subsetTsum (fun k : ℕ ↦ f ((r : ℤ) - (k : ℤ)) * g ((k : ℤ) - (s : ℤ))) =
      SubsetAlgebra.subsetTsum (fun k : ℤ ↦ f (((r : ℤ) - (s : ℤ)) - k) * g k) := by
  have hsplit := subsetTsum_int_split_nat (summable_int_conv hf hg r s)
  rw [show SubsetAlgebra.subsetTsum (fun m : ℕ ↦
      f ((r : ℤ) - (-((m : ℤ) + 1))) * g (-((m : ℤ) + 1) - (s : ℤ))) = 0 by
    simp_rw [hvan]; exact SubsetAlgebra.ext_eval fun J _ ↦ by simp, add_zero] at hsplit
  rw [← hsplit, subsetTsum_int_conv_shift]

private theorem tendsto_complex_finset_sum {κ : Type*} (t : Finset κ) {a : κ → ℕ → ℂ} {a₀ : κ → ℂ}
    (ha : ∀ x ∈ t, Filter.Tendsto (a x) Filter.atTop (nhds (a₀ x))) :
    Filter.Tendsto (fun M ↦ ∑ x ∈ t, a x M) Filter.atTop (nhds (∑ x ∈ t, a₀ x)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    simp_rw [Finset.sum_insert hxs]
    exact (ha x (Finset.mem_insert_self x s)).add (ih fun y hy ↦ ha y (Finset.mem_insert_of_mem hy))

private theorem tendsto_eval_mul {α : Type*} {S : Finset α}
    {a b : ℕ → SubsetAlgebra S} {a₀ b₀ : SubsetAlgebra S}
    (ha : ∀ J ⊆ S, Filter.Tendsto (fun M ↦ (a M).eval J) Filter.atTop (nhds (a₀.eval J)))
    (hb : ∀ J ⊆ S, Filter.Tendsto (fun M ↦ (b M).eval J) Filter.atTop (nhds (b₀.eval J))) :
    ∀ I ⊆ S, Filter.Tendsto (fun M ↦ (a M * b M).eval I)
      Filter.atTop (nhds ((a₀ * b₀).eval I)) := fun I hI ↦ by
  classical
  simp_rw [SubsetAlgebra.eval_mul]
  exact tendsto_complex_finset_sum I.powerset fun J hJ ↦
    (ha J ((Finset.mem_powerset.mp hJ).trans hI)).mul (hb (I \ J) (Finset.sdiff_subset.trans hI))

private theorem tendsto_eval_finset_prod {α κ : Type*} {S : Finset α}
    (t : Finset κ) {a : κ → ℕ → SubsetAlgebra S} {a₀ : κ → SubsetAlgebra S}
    (ha : ∀ x ∈ t, ∀ J ⊆ S,
      Filter.Tendsto (fun M ↦ (a x M).eval J) Filter.atTop (nhds ((a₀ x).eval J))) :
    ∀ I ⊆ S, Filter.Tendsto (fun M ↦ (∏ x ∈ t, a x M).eval I)
      Filter.atTop (nhds ((∏ x ∈ t, a₀ x).eval I)) := by
  classical
  induction t using Finset.induction_on with
  | empty => intro _ _; simp
  | insert x s hxs ih =>
    intro I hI
    simpa only [Finset.prod_insert hxs] using tendsto_eval_mul
      (ha x (Finset.mem_insert_self x s)) (ih fun y hy ↦ ha y (Finset.mem_insert_of_mem hy)) I hI

private theorem tendsto_eval_det {α ι : Type*} [Fintype ι] [DecidableEq ι] {S : Finset α}
    {K : ℕ → Matrix ι ι (SubsetAlgebra S)} {K₀ : Matrix ι ι (SubsetAlgebra S)}
    (hK : ∀ i j : ι, ∀ J ⊆ S,
      Filter.Tendsto (fun M ↦ (K M i j).eval J) Filter.atTop (nhds ((K₀ i j).eval J))) :
    ∀ I ⊆ S, Filter.Tendsto (fun M ↦ (K M).det.eval I) Filter.atTop (nhds (K₀.det.eval I)) :=
  fun I hI ↦ by
    simp_rw [Matrix.det_apply', SubsetAlgebra.eval_sum]
    exact tendsto_complex_finset_sum Finset.univ fun σ _ ↦ tendsto_eval_mul
      (fun _ _ ↦ tendsto_const_nhds)
      (tendsto_eval_finset_prod Finset.univ fun i _ ↦ hK (σ i) i) I hI

private theorem summable_toeplitz_conv_row {α : Type*} {S : Finset α} {f g : ℤ → SubsetAlgebra S}
    (hf : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (f n))
    (hg : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (g n)) (k₁ : ℕ) :
    Summable fun s : ℕ ↦ SubsetAlgebra.subsetNorm
      (SubsetAlgebra.subsetTsum fun k₂ : ℕ ↦ f ((k₁ : ℤ) - (k₂ : ℤ)) * g ((k₂ : ℤ) - (s : ℤ))) := by
  let a : ℕ → ℝ := fun k₂ ↦ SubsetAlgebra.subsetNorm (f ((k₁ : ℤ) - (k₂ : ℤ)))
  let b : ℤ → ℝ := fun n ↦ SubsetAlgebra.subsetNorm (g n)
  have ha : Summable a := summable_toeplitz_shift hf k₁
  have hle : ∀ s : ℕ, SubsetAlgebra.subsetNorm
      (SubsetAlgebra.subsetTsum fun k₂ : ℕ ↦ f ((k₁ : ℤ) - (k₂ : ℤ)) * g ((k₂ : ℤ) - (s : ℤ))) ≤
      ∑' k₂ : ℕ, a k₂ * b ((k₂ : ℤ) - (s : ℤ)) := fun s ↦
    (SubsetAlgebra.subsetNorm_subsetTsum_le (summable_toeplitz_mul hf hg k₁ s)).trans <|
      Summable.tsum_le_tsum (fun k₂ ↦ SubsetAlgebra.subsetNorm_mul_le _ _)
        (summable_toeplitz_mul hf hg k₁ s)
        (Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (SubsetAlgebra.subsetNorm_nonneg _)
          (SubsetAlgebra.subsetNorm_nonneg _)) (fun k₂ ↦ mul_le_mul_of_nonneg_left
          (subsetNorm_le_tsum_of_summable hg _) (SubsetAlgebra.subsetNorm_nonneg _))
          (ha.mul_right (∑' n : ℤ, b n)))
  exact Summable.of_nonneg_of_le (fun _ ↦ SubsetAlgebra.subsetNorm_nonneg _) hle
    (((Summable.mul_of_nonneg ha hg (fun _ ↦ SubsetAlgebra.subsetNorm_nonneg _)
      (fun _ ↦ SubsetAlgebra.subsetNorm_nonneg _)).comp_injective
      (i := fun p : ℕ × ℕ ↦ (p.2, (p.2 : ℤ) - (p.1 : ℤ)))
      fun _ _ h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.1)).prod

private theorem subsetNorm_toeplitz_prod_le {α : Type*} {S : Finset α} {f g : ℤ → SubsetAlgebra S}
    (hf : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (f n))
    (hg : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (g n)) (r s : ℕ) :
    SubsetAlgebra.subsetNorm
      (SubsetAlgebra.subsetTsum fun k : ℕ ↦ f ((r : ℤ) - (k : ℤ)) * g ((k : ℤ) - (s : ℤ))) ≤
      (∑' n : ℤ, SubsetAlgebra.subsetNorm (f n)) * (∑' n : ℤ, SubsetAlgebra.subsetNorm (g n)) := by
  refine (SubsetAlgebra.subsetNorm_subsetTsum_le (summable_toeplitz_mul hf hg r s)).trans <|
    (Summable.tsum_le_tsum (fun k ↦ (SubsetAlgebra.subsetNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (subsetNorm_le_tsum_of_summable hg _)
        (SubsetAlgebra.subsetNorm_nonneg _))) (summable_toeplitz_mul hf hg r s)
      ((summable_toeplitz_shift hf r).mul_right (∑' n, SubsetAlgebra.subsetNorm (g n)))).trans ?_
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (Summable.tsum_le_tsum_of_inj (fun k : ℕ ↦ (r : ℤ) - (k : ℤ))
    (fun _ _ h ↦ by dsimp at h; omega) (fun _ _ ↦ SubsetAlgebra.subsetNorm_nonneg _)
    (fun _ ↦ le_rfl) (summable_toeplitz_shift hf r) hf)
    (tsum_nonneg fun _ ↦ SubsetAlgebra.subsetNorm_nonneg _)

private theorem subsetTsum_finset_sum_comm {α ι κ : Type*} {S : Finset α}
    (t : Finset κ) {f : κ → ι → SubsetAlgebra S}
    (hf : ∀ x ∈ t, Summable fun i ↦ SubsetAlgebra.subsetNorm (f x i)) :
    SubsetAlgebra.subsetTsum (fun i ↦ ∑ x ∈ t, f x i) =
      ∑ x ∈ t, SubsetAlgebra.subsetTsum (fun i ↦ f x i) :=
  SubsetAlgebra.ext_eval fun J hJ ↦ by
    simp_rw [SubsetAlgebra.eval_subsetTsum_of_subset _ hJ, SubsetAlgebra.eval_sum,
      SubsetAlgebra.eval_subsetTsum_of_subset _ hJ]
    exact Summable.tsum_finsetSum fun x hx ↦
      SubsetAlgebra.summable_eval_of_summable_subsetNorm (hf x hx) J hJ

private theorem subsetTsum_sub {α ι : Type*} {S : Finset α} {f g : ι → SubsetAlgebra S}
    (hf : Summable fun i ↦ SubsetAlgebra.subsetNorm (f i))
    (hg : Summable fun i ↦ SubsetAlgebra.subsetNorm (g i)) :
    SubsetAlgebra.subsetTsum (fun i ↦ f i - g i) =
      SubsetAlgebra.subsetTsum f - SubsetAlgebra.subsetTsum g :=
  SubsetAlgebra.ext_eval fun J hJ ↦ by
    simp only [SubsetAlgebra.eval_subsetTsum_of_subset _ hJ, SubsetAlgebra.eval_sub]
    exact (SubsetAlgebra.summable_eval_of_summable_subsetNorm hf J hJ).tsum_sub
      (SubsetAlgebra.summable_eval_of_summable_subsetNorm hg J hJ)

private theorem eval_empty_mul_eq_zero_of_right {α : Type*} {S : Finset α}
    (a b : SubsetAlgebra S) (hb : b.eval ∅ = 0) : (a * b).eval ∅ = 0 := by
  classical
  rw [SubsetAlgebra.eval_mul]; simp [hb]

private theorem bo_step_A_eq_I_add_HV {α ι : Type*} [Fintype ι] {S : Finset α}
    {A_inf : ℕ → ℕ → SubsetAlgebra S} {U : ℕ → ι → SubsetAlgebra S} {V : ι → ℕ → SubsetAlgebra S}
    (hA_row_sum : ∀ r : ℕ, Summable fun s : ℕ ↦ SubsetAlgebra.subsetNorm (A_inf r s))
    (hU_sum : ∀ i : ι, Summable fun k : ℕ ↦ SubsetAlgebra.subsetNorm (U k i))
    (hA_B : ∀ r s : ℕ, SubsetAlgebra.subsetTsum (fun k : ℕ ↦
        A_inf r k * ((if k = s then (1 : SubsetAlgebra S) else 0) - ∑ i : ι, U k i * V i s)) =
      if r = s then 1 else 0) (r s : ℕ) :
    A_inf r s = (if r = s then 1 else 0) +
      ∑ i : ι, (SubsetAlgebra.subsetTsum fun k : ℕ ↦ A_inf r k * U k i) * V i s := by
  have hAU : ∀ i : ι, Summable fun k : ℕ ↦ SubsetAlgebra.subsetNorm (A_inf r k * U k i) := fun i ↦
    summable_subsetNorm_mul_left_of_bound (hA_row_sum r)
      fun k ↦ subsetNorm_le_tsum_of_summable (hU_sum i) k
  have h1 : Summable fun k : ℕ ↦
      SubsetAlgebra.subsetNorm (A_inf r k * (if k = s then (1 : SubsetAlgebra S) else 0)) :=
    Summable.of_nonneg_of_le (fun _ ↦ SubsetAlgebra.subsetNorm_nonneg _)
      (fun k ↦ by split_ifs <;> simp [SubsetAlgebra.subsetNorm_nonneg]) (hA_row_sum r)
  have h2_term : ∀ i ∈ (Finset.univ : Finset ι),
      Summable fun k : ℕ ↦ SubsetAlgebra.subsetNorm (A_inf r k * (U k i * V i s)) := fun i _ ↦ by
    simpa only [← mul_assoc] using summable_subsetNorm_mul_left_of_bound (hAU i)
      (C := SubsetAlgebra.subsetNorm (V i s)) fun _ ↦ le_rfl
  have h2 : Summable fun k : ℕ ↦ SubsetAlgebra.subsetNorm (A_inf r k * ∑ i : ι, U k i * V i s) :=
    Summable.of_nonneg_of_le (fun _ ↦ SubsetAlgebra.subsetNorm_nonneg _)
      (fun k ↦ by rw [Finset.mul_sum]; exact SubsetAlgebra.subsetNorm_sum_le _ _)
      (summable_sum h2_term)
  have hAB_s := hA_B r s
  rw [show (fun k : ℕ ↦ A_inf r k * ((if k = s then (1 : SubsetAlgebra S) else 0) -
        ∑ i : ι, U k i * V i s)) = fun k : ℕ ↦
        A_inf r k * (if k = s then (1 : SubsetAlgebra S) else 0) -
        A_inf r k * ∑ i : ι, U k i * V i s from funext fun _ ↦ mul_sub _ _ _,
    subsetTsum_sub h1 h2] at hAB_s
  have hdelta : SubsetAlgebra.subsetTsum (fun k : ℕ ↦
      A_inf r k * (if k = s then (1 : SubsetAlgebra S) else 0)) = A_inf r s := by
    rw [SubsetAlgebra.subsetTsum_eq_finset_sum (s := {s})
      (fun k hk ↦ by simp [Finset.notMem_singleton.mp hk])]; simp
  have hHV : SubsetAlgebra.subsetTsum (fun k : ℕ ↦ A_inf r k * ∑ i : ι, U k i * V i s) =
      ∑ i : ι, (SubsetAlgebra.subsetTsum fun k : ℕ ↦ A_inf r k * U k i) * V i s := by
    simp_rw [Finset.mul_sum]; rw [subsetTsum_finset_sum_comm Finset.univ h2_term]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [SubsetAlgebra.subsetTsum_mul_right (V i s) (hAU i)]
      congr 1; funext k; exact (mul_assoc _ _ _).symm
  rw [hdelta, hHV] at hAB_s; exact eq_add_of_sub_eq hAB_s

private theorem bo_step_H_eq_UW {α ι : Type*} [Fintype ι] [DecidableEq ι] {S : Finset α}
    {A_inf : ℕ → ℕ → SubsetAlgebra S} {U : ℕ → ι → SubsetAlgebra S} {V : ι → ℕ → SubsetAlgebra S}
    (G W : Matrix ι ι (SubsetAlgebra S))
    (hG : ∀ i j, G i j = SubsetAlgebra.subsetTsum fun k : ℕ ↦ V i k * U k j)
    (hGW_left : (1 - G) * W = 1)
    (hU_sum : ∀ i : ι, Summable fun k : ℕ ↦ SubsetAlgebra.subsetNorm (U k i))
    (hVU_sum : ∀ i j : ι, Summable fun k : ℕ ↦ SubsetAlgebra.subsetNorm (V i k * U k j))
    (hA_eq : ∀ r s : ℕ, A_inf r s = (if r = s then 1 else 0) +
      ∑ i : ι, (SubsetAlgebra.subsetTsum fun k : ℕ ↦ A_inf r k * U k i) * V i s) (r : ℕ) (i : ι) :
    (SubsetAlgebra.subsetTsum fun k : ℕ ↦ A_inf r k * U k i) = ∑ j : ι, U r j * W j i := by
  let H : ℕ → ι → SubsetAlgebra S := fun r' i' ↦
    SubsetAlgebra.subsetTsum fun k : ℕ ↦ A_inf r' k * U k i'
  have hH_eq_H_G : ∀ j : ι, H r j = U r j + ∑ i' : ι, H r i' * G i' j := fun j ↦ by
    have h1 : Summable fun s : ℕ ↦
        SubsetAlgebra.subsetNorm ((if r = s then (1 : SubsetAlgebra S) else 0) * U s j) :=
      Summable.of_nonneg_of_le (fun _ ↦ SubsetAlgebra.subsetNorm_nonneg _)
        (fun s ↦ by split_ifs <;> simp [SubsetAlgebra.subsetNorm_nonneg]) (hU_sum j)
    have h2_term : ∀ i' ∈ (Finset.univ : Finset ι),
        Summable fun s : ℕ ↦ SubsetAlgebra.subsetNorm (H r i' * V i' s * U s j) := fun i' _ ↦ by
      simpa only [mul_assoc] using summable_subsetNorm_mul_right_of_bound (hVU_sum i' j)
        (C := SubsetAlgebra.subsetNorm (H r i')) fun _ ↦ le_rfl
    have h2 : Summable fun s : ℕ ↦
        SubsetAlgebra.subsetNorm ((∑ i' : ι, H r i' * V i' s) * U s j) :=
      Summable.of_nonneg_of_le (fun _ ↦ SubsetAlgebra.subsetNorm_nonneg _)
        (fun s ↦ by rw [Finset.sum_mul]; exact SubsetAlgebra.subsetNorm_sum_le _ _)
        (summable_sum h2_term)
    change SubsetAlgebra.subsetTsum (fun s : ℕ ↦ A_inf r s * U s j) = _
    rw [show (fun s : ℕ ↦ A_inf r s * U s j) = fun s : ℕ ↦
          (if r = s then (1 : SubsetAlgebra S) else 0) * U s j +
            (∑ i' : ι, H r i' * V i' s) * U s j from funext fun s ↦ by rw [hA_eq r s, add_mul],
      SubsetAlgebra.subsetTsum_add h1 h2]
    congr 1
    · rw [SubsetAlgebra.subsetTsum_eq_finset_sum (s := {r})
        (fun s hs ↦ by simp [(Finset.notMem_singleton.mp hs).symm])]; simp
    · simp_rw [Finset.sum_mul]; rw [subsetTsum_finset_sum_comm Finset.univ h2_term]
      exact Finset.sum_congr rfl fun i' _ ↦ by
        rw [hG i' j, SubsetAlgebra.subsetTsum_mul_left (H r i') (hVU_sum i' j)]
        congr 1; funext s; exact mul_assoc _ _ _
  have hH_one_sub : ∀ k : ι, ∑ j : ι, H r j * (1 - G) j k = U r k := fun k ↦ by
    rw [show ∑ j : ι, H r j * (1 - G) j k = H r k - ∑ j : ι, H r j * G j k by
      simp [Matrix.sub_apply, Matrix.one_apply, mul_sub, Finset.sum_sub_distrib],
      hH_eq_H_G k, add_sub_cancel_right]
  calc H r i = ∑ j : ι, H r j * (1 : Matrix ι ι (SubsetAlgebra S)) j i := by simp [Matrix.one_apply]
    _ = ∑ j : ι, H r j * ((1 - G) * W) j i := by rw [hGW_left]
    _ = ∑ j : ι, ∑ k : ι, H r j * ((1 - G) j k * W k i) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_apply, Finset.mul_sum]
    _ = ∑ k : ι, (∑ j : ι, H r j * (1 - G) j k) * W k i := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
    _ = ∑ k : ι, U r k * W k i := Finset.sum_congr rfl fun k _ ↦ by rw [hH_one_sub k]

private theorem bo_step_szego_limit {α ι : Type*} [Fintype ι] [DecidableEq ι] {S : Finset α}
    {d : ℕ → SubsetAlgebra S} {Z c : SubsetAlgebra S}
    {U : ℕ → ι → SubsetAlgebra S} {V : ι → ℕ → SubsetAlgebra S}
    (hVU_sum : ∀ i j : ι, Summable fun k : ℕ ↦ SubsetAlgebra.subsetNorm (V i k * U k j))
    (hd : ∀ J ⊆ S, Filter.Tendsto (fun M ↦ (d M).eval J) Filter.atTop (nhds (Z.eval J)))
    (hmaster : ∀ M : ℕ, d M * c =
      (1 - Matrix.of fun i j : ι ↦
        SubsetAlgebra.subsetTsum fun k : ℕ ↦ V i (M + k) * U (M + k) j).det) :
    Z * c = 1 := by
  let K : ℕ → Matrix ι ι (SubsetAlgebra S) := fun M ↦
    Matrix.of fun i j : ι ↦ SubsetAlgebra.subsetTsum fun k : ℕ ↦ V i (M + k) * U (M + k) j
  have hK_tend : ∀ i j : ι, ∀ J ⊆ S,
      Filter.Tendsto (fun M ↦ ((1 - K M) i j).eval J) Filter.atTop
        (nhds (((1 : Matrix ι ι (SubsetAlgebra S)) i j).eval J)) := fun i j J hJ ↦ by
    have hsub := (tendsto_const_nhds (x := ((1 : Matrix ι ι (SubsetAlgebra S)) i j).eval J)).sub
      (SubsetAlgebra.tendsto_eval_subsetTsum_tail (hVU_sum i j) J hJ)
    rw [sub_zero] at hsub
    exact hsub.congr fun M ↦ by simp [K, Matrix.sub_apply, SubsetAlgebra.eval_sub]
  exact SubsetAlgebra.ext_eval fun I hI ↦ tendsto_nhds_unique
    ((tendsto_eval_mul hd (fun _ _ ↦ tendsto_const_nhds) I hI).congr fun M ↦
      congrArg (fun a : SubsetAlgebra S ↦ a.eval I) (hmaster M))
    (by simpa [Matrix.det_one] using tendsto_eval_det hK_tend I hI)

private theorem bo_step_sylvester_aux {R : Type*} [CommRing R] {m ι : Type*}
    [Fintype m] [Fintype ι] [DecidableEq m] [DecidableEq ι]
    (A : Matrix m m R) (U_M : Matrix m ι R) (V_M : Matrix ι m R) (G W K : Matrix ι ι R)
    (hA : A = 1 + (U_M * W) * V_M) (hGW_right : W * (1 - G) = 1) (hK : G - V_M * U_M = K) :
    A.det * (1 - G).det = (1 - K).det := by
  rw [hA, Matrix.det_one_add_mul_comm (U_M * W) V_M, ← Matrix.mul_assoc, ← Matrix.det_mul, ← hK,
    add_mul, one_mul, Matrix.mul_assoc, hGW_right, mul_one, sub_sub_eq_add_sub,
    add_comm (1 - G), ← add_sub_assoc, add_comm]

private theorem bo_step_sylvester {α ι : Type*} [Fintype ι] [DecidableEq ι] {S : Finset α}
    {A_inf : ℕ → ℕ → SubsetAlgebra S} {U : ℕ → ι → SubsetAlgebra S}
    {V : ι → ℕ → SubsetAlgebra S} {d : ℕ → SubsetAlgebra S}
    (G W : Matrix ι ι (SubsetAlgebra S))
    (hG : ∀ i j, G i j = SubsetAlgebra.subsetTsum fun k : ℕ ↦ V i k * U k j)
    (hGW_left : (1 - G) * W = 1) (hGW_right : W * (1 - G) = 1)
    (hVU_sum : ∀ i j : ι, Summable fun k : ℕ ↦ SubsetAlgebra.subsetNorm (V i k * U k j))
    (hdet_A : ∀ M : ℕ, (Matrix.of fun r s : Fin M ↦ A_inf r.1 s.1).det = d M)
    (hA_eq : ∀ r s : ℕ, A_inf r s = (if r = s then 1 else 0) +
      ∑ i : ι, (SubsetAlgebra.subsetTsum fun k : ℕ ↦ A_inf r k * U k i) * V i s)
    (hU_sum : ∀ i : ι, Summable fun k : ℕ ↦ SubsetAlgebra.subsetNorm (U k i)) (M : ℕ) :
    d M * (1 - G).det = (1 - Matrix.of fun i j : ι ↦
        SubsetAlgebra.subsetTsum fun k : ℕ ↦ V i (M + k) * U (M + k) j).det := by
  have hH_eq_UW := bo_step_H_eq_UW G W hG hGW_left hU_sum hVU_sum hA_eq
  let U_M : Matrix (Fin M) ι (SubsetAlgebra S) := Matrix.of fun r i ↦ U r.1 i
  let V_M : Matrix ι (Fin M) (SubsetAlgebra S) := Matrix.of fun i s ↦ V i s.1
  have hA_M : (Matrix.of fun r s : Fin M ↦ A_inf r.1 s.1) = 1 + (U_M * W) * V_M :=
    Matrix.ext fun r s ↦ by
      change A_inf r.1 s.1 =
        (1 : Matrix (Fin M) (Fin M) (SubsetAlgebra S)) r s + ((U_M * W) * V_M) r s
      rw [hA_eq r.1 s.1, Matrix.one_apply, Matrix.mul_apply]
      congr 1
      · simp [Fin.ext_iff]
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [hH_eq_UW r.1 i, Matrix.mul_apply]; rfl
  have hG_sub_VU : G - V_M * U_M = Matrix.of fun i j : ι ↦
      SubsetAlgebra.subsetTsum fun k : ℕ ↦ V i (M + k) * U (M + k) j := Matrix.ext fun i j ↦ by
    rw [Matrix.sub_apply, hG i j, Matrix.mul_apply, Matrix.of_apply]
    change (SubsetAlgebra.subsetTsum fun k : ℕ ↦ V i k * U k j) -
      ∑ r : Fin M, V i r.1 * U r.1 j = _
    rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ V i r * U r j) M]
    exact SubsetAlgebra.subsetTsum_sub_finset_range (hVU_sum i j) M
  rw [← hdet_A M]; exact bo_step_sylvester_aux _ U_M V_M G W _ hA_M hGW_right hG_sub_VU

/-- **Algebraic Borodin–Okounkov identity** in `SubsetAlgebra S`: for an $\ell^1$-summable symbol
`f` admitting a Wiener–Hopf factorization `f = φm * φp` with reciprocals `φmInv`, `φpInv` and
quotient `b = φm * φpInv`, `bInv = φp * φmInv` whose Hankel operator factors through a finite
index type `ι` with nilpotent factor `U`, the `N × N` Toeplitz determinant equals the strong
Szegő limit `Z` multiplied by the finite-rank Fredholm determinant `det (1 - K_N)`. -/
theorem det_toeplitz_eq_szego_mul_det_one_sub_hankel
    {α ι : Type*} [Fintype ι] [DecidableEq ι] {S : Finset α}
    {f φm φmInv φp φpInv b bInv : ℤ → SubsetAlgebra S}
    {U : ℕ → ι → SubsetAlgebra S} {V : ι → ℕ → SubsetAlgebra S} {Z : SubsetAlgebra S}
    (hf_sum : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (f n))
    (hφm_sum : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (φm n))
    (hφmInv_sum : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (φmInv n))
    (hφp_sum : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (φp n))
    (hφpInv_sum : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (φpInv n))
    (hb_sum : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (b n))
    (hbInv_sum : Summable fun n : ℤ ↦ SubsetAlgebra.subsetNorm (bInv n))
    (hφm_pos : ∀ n : ℤ, 0 < n → φm n = 0)
    (hφmInv_pos : ∀ n : ℤ, 0 < n → φmInv n = 0) (hφmInv_zero : φmInv 0 = 1)
    (hφp_neg : ∀ n : ℤ, n < 0 → φp n = 0)
    (hφpInv_neg : ∀ n : ℤ, n < 0 → φpInv n = 0) (hφpInv_zero : φpInv 0 = 1)
    (hconv_mInv_b : ∀ n : ℤ,
      SubsetAlgebra.subsetTsum (fun k : ℤ ↦ φmInv (n - k) * b k) = φpInv n)
    (hconv_f_pInv : ∀ n : ℤ,
      SubsetAlgebra.subsetTsum (fun k : ℤ ↦ f (n - k) * φpInv k) = φm n)
    (hconv_m_bInv : ∀ n : ℤ,
      SubsetAlgebra.subsetTsum (fun k : ℤ ↦ φm (n - k) * bInv k) = φp n)
    (hconv_pInv_p : ∀ n : ℤ,
      SubsetAlgebra.subsetTsum (fun k : ℤ ↦ φpInv (n - k) * φp k) = if n = 0 then 1 else 0)
    (hconv_b_bInv : ∀ n : ℤ,
      SubsetAlgebra.subsetTsum (fun k : ℤ ↦ b (n - k) * bInv k) = if n = 0 then 1 else 0)
    (hU_sum : ∀ i : ι, Summable fun k : ℕ ↦ SubsetAlgebra.subsetNorm (U k i))
    (hV_sum : ∀ i : ι, Summable fun k : ℕ ↦ SubsetAlgebra.subsetNorm (V i k))
    (hU_empty : ∀ r : ℕ, ∀ i : ι, (U r i).eval ∅ = 0)
    (hHankel : ∀ r s : ℕ,
      SubsetAlgebra.subsetTsum (fun m : ℕ ↦
        b ((r : ℤ) + (m : ℤ) + 1) * bInv (-((m : ℤ) + 1) - (s : ℤ))) =
        ∑ i : ι, U r i * V i s)
    (hSzego : ∀ J ⊆ S, Filter.Tendsto
      (fun M : ℕ ↦ ((Matrix.of fun r s : Fin M ↦ f ((r : ℤ) - (s : ℤ))).det).eval J)
      Filter.atTop (nhds (Z.eval J))) (N : ℕ) :
    (Matrix.of fun r s : Fin N ↦ f ((r : ℤ) - (s : ℤ))).det =
      Z * (1 - Matrix.of fun i j : ι ↦
        SubsetAlgebra.subsetTsum fun k : ℕ ↦ V i (N + k) * U (N + k) j).det := by
  let T : (ℤ → SubsetAlgebra S) → (M : ℕ) → Matrix (Fin M) (Fin M) (SubsetAlgebra S) :=
    fun g M ↦ Matrix.of fun r s : Fin M ↦ g ((r : ℤ) - (s : ℤ))
  let A_inf : ℕ → ℕ → SubsetAlgebra S := fun r s ↦
    SubsetAlgebra.subsetTsum fun k₂ : ℕ ↦
      (SubsetAlgebra.subsetTsum fun k₁ : ℕ ↦
        φpInv ((r : ℤ) - (k₁ : ℤ)) * f ((k₁ : ℤ) - (k₂ : ℤ))) * φmInv ((k₂ : ℤ) - (s : ℤ))
  have hdet_A : ∀ M : ℕ, (Matrix.of fun r s : Fin M ↦ A_inf r.1 s.1).det = (T f M).det :=
    fun M ↦ by
      have hmat : (Matrix.of fun r s : Fin M ↦ A_inf r.1 s.1) = T φpInv M * T f M * T φmInv M :=
        Matrix.ext fun r s ↦ by
          change SubsetAlgebra.subsetTsum (fun k₂ : ℕ ↦ (SubsetAlgebra.subsetTsum fun k₁ : ℕ ↦
            φpInv ((r.1 : ℤ) - (k₁ : ℤ)) * f ((k₁ : ℤ) - (k₂ : ℤ))) *
            φmInv ((k₂ : ℤ) - (s.1 : ℤ))) = _
          rw [SubsetAlgebra.subsetTsum_eq_finset_sum (s := Finset.range M) fun k₂ hk₂ ↦ by
            have := Finset.mem_range.not.mp hk₂; rw [hφmInv_pos _ (by omega), mul_zero]]
          simp_rw [show ∀ k₂ : ℕ, SubsetAlgebra.subsetTsum (fun k₁ : ℕ ↦
              φpInv ((r.1 : ℤ) - (k₁ : ℤ)) * f ((k₁ : ℤ) - (k₂ : ℤ))) =
              ∑ k₁ ∈ Finset.range M, φpInv ((r.1 : ℤ) - (k₁ : ℤ)) * f ((k₁ : ℤ) - (k₂ : ℤ)) from
            fun _ ↦ SubsetAlgebra.subsetTsum_eq_finset_sum fun k₁ hk₁ ↦ by
              have := Finset.mem_range.not.mp hk₁; rw [hφpInv_neg _ (by omega), zero_mul]]
          rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun k₂ _ ↦ by
            rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]; rfl
      have hLtri : (T φpInv M).IsLowerTriangular := fun i j (hij : i < j) ↦
        hφpInv_neg _ (by have := hij; omega)
      have hUtri : (T φmInv M).IsUpperTriangular := fun i j (hij : j < i) ↦
        hφmInv_pos _ (by have := hij; omega)
      rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_of_isLowerTriangular (T φpInv M) hLtri,
        Matrix.det_of_isUpperTriangular hUtri,
        Finset.prod_eq_one fun i _ ↦ by simp [T, hφpInv_zero],
        Finset.prod_eq_one fun i _ ↦ by simp [T, hφmInv_zero], one_mul, mul_one]
  let M_fb : ℕ → ℕ → SubsetAlgebra S := fun r s ↦
    SubsetAlgebra.subsetTsum fun k : ℕ ↦ f ((r : ℤ) - (k : ℤ)) * φmInv ((k : ℤ) - (s : ℤ))
  have hA_fin : ∀ r s : ℕ, A_inf r s =
      ∑ k₁ ∈ Finset.range (r + 1), φpInv ((r : ℤ) - (k₁ : ℤ)) * M_fb k₁ s := fun r s ↦ by
    dsimp only [A_inf, M_fb]; rw [subsetTsum_toeplitz_mul_assoc hφpInv_sum hf_sum hφmInv_sum r s]
    exact SubsetAlgebra.subsetTsum_eq_finset_sum fun k₁ hk₁ ↦ by
      have := Finset.mem_range.not.mp hk₁; rw [hφpInv_neg _ (by omega), zero_mul]
  have hA_row_sum : ∀ r : ℕ, Summable fun s : ℕ ↦ SubsetAlgebra.subsetNorm (A_inf r s) := fun r ↦
    Summable.of_nonneg_of_le (fun _ ↦ SubsetAlgebra.subsetNorm_nonneg _)
      (fun s ↦ by
        rw [hA_fin r s]
        exact (SubsetAlgebra.subsetNorm_sum_le _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ SubsetAlgebra.subsetNorm_mul_le _ _))
      (summable_sum (s := Finset.range (r + 1)) fun k₁ _ ↦
        (summable_toeplitz_conv_row hf_sum hφmInv_sum k₁).mul_left _)
  let B_inf : ℕ → ℕ → SubsetAlgebra S := fun r s ↦
    SubsetAlgebra.subsetTsum fun k : ℕ ↦ b ((r : ℤ) - (k : ℤ)) * bInv ((k : ℤ) - (s : ℤ))
  have hB_eq : ∀ r s : ℕ, B_inf r s = (if r = s then 1 else 0) - ∑ i : ι, U r i * V i s :=
    fun r s ↦ by
      have hsplit := subsetTsum_int_split_nat (summable_int_conv hb_sum hbInv_sum r s)
      rw [subsetTsum_int_conv_shift, hconv_b_bInv,
        show (if (r : ℤ) - (s : ℤ) = 0 then (1 : SubsetAlgebra S) else 0) =
          if r = s then 1 else 0 by simp [show ((r : ℤ) - (s : ℤ) = 0) ↔ r = s by omega],
        show (fun m : ℕ ↦ b ((r : ℤ) - (-((m : ℤ) + 1))) * bInv (-((m : ℤ) + 1) - (s : ℤ))) =
          fun m : ℕ ↦ b ((r : ℤ) + (m : ℤ) + 1) * bInv (-((m : ℤ) + 1) - (s : ℤ)) from
          funext fun m ↦ by rw [show (r : ℤ) - (-((m : ℤ) + 1)) = (r : ℤ) + (m : ℤ) + 1 by ring],
        hHankel r s] at hsplit
      exact eq_sub_of_add_eq hsplit.symm
  have hA_b : ∀ r s : ℕ,
      SubsetAlgebra.subsetTsum (fun k : ℕ ↦ A_inf r k * b ((k : ℤ) - (s : ℤ))) =
      SubsetAlgebra.subsetTsum fun k₁ : ℕ ↦
        φpInv ((r : ℤ) - (k₁ : ℤ)) * φm ((k₁ : ℤ) - (s : ℤ)) := fun r s ↦ by
    have hterm_sum : ∀ k₁ : ℕ, Summable fun k : ℕ ↦
        SubsetAlgebra.subsetNorm (M_fb k₁ k * b ((k : ℤ) - (s : ℤ))) := fun k₁ ↦
      summable_subsetNorm_mul_right_of_bound (summable_toeplitz_shift_right hb_sum s)
        fun k ↦ subsetNorm_toeplitz_prod_le hf_sum hφmInv_sum k₁ k
    rw [SubsetAlgebra.subsetTsum_eq_finset_sum
          (f := fun k₁ : ℕ ↦ φpInv ((r : ℤ) - (k₁ : ℤ)) * φm ((k₁ : ℤ) - (s : ℤ)))
          (s := Finset.range (r + 1)) (fun k₁ hk₁ ↦ by
            have := Finset.mem_range.not.mp hk₁; rw [hφpInv_neg _ (by omega), zero_mul]),
      show (fun k : ℕ ↦ A_inf r k * b ((k : ℤ) - (s : ℤ))) = fun k : ℕ ↦
          ∑ k₁ ∈ Finset.range (r + 1),
            φpInv ((r : ℤ) - (k₁ : ℤ)) * (M_fb k₁ k * b ((k : ℤ) - (s : ℤ))) from funext fun k ↦ by
        rw [hA_fin r k, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _,
      subsetTsum_finset_sum_comm (Finset.range (r + 1)) fun k₁ _ ↦
        summable_subsetNorm_mul_right_of_bound (hterm_sum k₁)
          (C := SubsetAlgebra.subsetNorm (φpInv ((r : ℤ) - (k₁ : ℤ)))) fun _ ↦ le_rfl]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [← SubsetAlgebra.subsetTsum_mul_left _ (hterm_sum k₁),
      subsetTsum_toeplitz_mul_assoc hf_sum hφmInv_sum hb_sum k₁ s]
    simp_rw [show ∀ k₂ : ℕ, SubsetAlgebra.subsetTsum (fun k : ℕ ↦
        φmInv ((k₂ : ℤ) - (k : ℤ)) * b ((k : ℤ) - (s : ℤ))) = φpInv ((k₂ : ℤ) - (s : ℤ)) from
      fun k₂ ↦ by rw [subsetTsum_toeplitz_eq_conv hφmInv_sum hb_sum k₂ s
        (fun m ↦ by rw [hφmInv_pos _ (by omega), zero_mul]), hconv_mInv_b]]
    rw [subsetTsum_toeplitz_eq_conv hf_sum hφpInv_sum k₁ s
      (fun m ↦ by rw [hφpInv_neg _ (by omega), mul_zero]), hconv_f_pInv]
  have hA_B : ∀ r s : ℕ,
      SubsetAlgebra.subsetTsum (fun k : ℕ ↦ A_inf r k * B_inf k s) = if r = s then 1 else 0 :=
    fun r s ↦ by
      rw [subsetTsum_prod_assoc (hA_row_sum r) (summable_toeplitz_shift_right hbInv_sum s)
        (tsum_nonneg fun _ ↦ SubsetAlgebra.subsetNorm_nonneg _)
        (fun k m ↦ subsetNorm_le_tsum_of_summable hb_sum ((k : ℤ) - (m : ℤ)))]
      simp_rw [hA_b]; rw [subsetTsum_toeplitz_mul_assoc hφpInv_sum hφm_sum hbInv_sum r s]
      simp_rw [show ∀ k₁ : ℕ, SubsetAlgebra.subsetTsum (fun k₂ : ℕ ↦
          φm ((k₁ : ℤ) - (k₂ : ℤ)) * bInv ((k₂ : ℤ) - (s : ℤ))) = φp ((k₁ : ℤ) - (s : ℤ)) from
        fun k₁ ↦ by rw [subsetTsum_toeplitz_eq_conv hφm_sum hbInv_sum k₁ s
          (fun m ↦ by rw [hφm_pos _ (by omega), zero_mul]), hconv_m_bInv]]
      rw [subsetTsum_toeplitz_eq_conv hφpInv_sum hφp_sum r s
        (fun m ↦ by rw [hφp_neg _ (by omega), mul_zero]), hconv_pInv_p]
      simp [show ((r : ℤ) - (s : ℤ) = 0) ↔ r = s by omega]
  have hA_eq_I_add_HV := bo_step_A_eq_I_add_HV hA_row_sum hU_sum fun r s ↦ by
    rw [show (fun k : ℕ ↦ A_inf r k *
        ((if k = s then (1 : SubsetAlgebra S) else 0) - ∑ i : ι, U k i * V i s)) =
        fun k : ℕ ↦ A_inf r k * B_inf k s from funext fun k ↦ by rw [hB_eq k s]]; exact hA_B r s
  have hVU_sum : ∀ i j : ι, Summable fun k : ℕ ↦ SubsetAlgebra.subsetNorm (V i k * U k j) :=
    fun i j ↦ summable_subsetNorm_mul_right_of_bound (hU_sum j)
      fun k ↦ subsetNorm_le_tsum_of_summable (hV_sum i) k
  let G : Matrix ι ι (SubsetAlgebra S) := Matrix.of fun i j ↦
    SubsetAlgebra.subsetTsum fun k : ℕ ↦ V i k * U k j
  have hG_empty : ∀ i j : ι, (G i j).eval ∅ = 0 := fun i j ↦ by
    dsimp only [G, Matrix.of_apply]
    rw [SubsetAlgebra.eval_subsetTsum_of_subset _ (Finset.empty_subset S),
      show (fun k : ℕ ↦ (V i k * U k j).eval ∅) = fun _ ↦ (0 : ℂ) from
        funext fun k ↦ eval_empty_mul_eq_zero_of_right _ _ (hU_empty k j), tsum_zero]
  have hmaster := bo_step_sylvester G (∑ d ∈ Finset.range (S.card + 1), G ^ d) (fun _ _ ↦ rfl)
    (matrix_one_sub_mul_geom_sum hG_empty) (matrix_geom_sum_mul_one_sub hG_empty)
    hVU_sum hdet_A hA_eq_I_add_HV hU_sum
  have hZ_det := bo_step_szego_limit hVU_sum hSzego hmaster
  calc (T f N).det = 1 * (T f N).det := (one_mul _).symm
    _ = (Z * (1 - G).det) * (T f N).det := by rw [hZ_det]
    _ = Z * ((T f N).det * (1 - G).det) := by ring
    _ = Z * (1 - Matrix.of fun i j : ι ↦
          SubsetAlgebra.subsetTsum fun k : ℕ ↦ V i (N + k) * U (N + k) j).det := by rw [hmaster N]

end PaperLib.ProbabilityTheory

end
