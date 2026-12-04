/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Data.Fintype.OrderStatistic
public import PaperLib.LinearAlgebra.TensorProduct.OverlappedTraceNorm
public import PaperLib.Optimization.Nonconvex.SparseRecovery.Basic

import Mathlib.Topology.Order.Compact

/-!
# Descending Order Statistics, Level-$\alpha$ Active Indices, and Interval Gradient Pruning

This module develops three reusable primitives for sparse recovery and nonconvex structured
optimization inside `namespace PaperLib.Matrix`:

1. **Descending order statistics** (`PaperLib.Matrix.descOrderStat`): `0`-indexed descending
   order statistics of finite families into a linear order, built canonically from
   `Fintype.orderStatistic`, together with counting characterizations (`le_descOrderStat_iff`,
   `lt_descOrderStat_iff`, `descOrderStat_le_iff`), monotonicity, extremal identifications, the
   support-shift perturbation inequality (`descOrderStat_le_of_card_ne_le`), the pigeonhole
   squared-sum bound (`sq_descOrderStat_abs_le_sum_sq_div`), and sup-norm perturbation bounds
   (`descOrderStat_abs_add_le`).
2. **1-indexed magnitude thresholds and level-$\alpha$ active index sets**
   (`PaperLib.Matrix.nthLargestAbs`, `PaperLib.Matrix.levelAlphaActiveIdx`): extended real
   threshold in `WithTop ℝ` for the `m`-th largest entry magnitude of a slice and the tensor
   active index set whose entries exceed the `⌊α * d_k⁻⌋₊`-th largest magnitude along every
   mode-$k$ slice, with sparse support containment (`mem_levelAlphaActiveIdx_of_l0Card_le`),
   rejection bounds (`abs_lt_descOrderStat_of_notMem_levelAlphaActiveIdx`), and tie-bounded
   cardinality bounds (`card_levelAlphaActiveIdx_le_of_sliceCard`).
3. **1D interval gradient-pruning optimality** (`exists_isMinOn_abs_comp_add_Icc`,
   `mem_Icc_neg_sub_sub_iff_abs_add_le`): existence of minimizers of $|g(t + s)|$ subject to
   $|t + s| \le \kappa$.
4. **Concrete `Fin 2 × Fin 2` witnesses**: sparse active-set containment and a tie-inflation
   witness showing necessity of the slice-cardinality hypothesis (proved as `private` theorems).

## Main definitions

* `PaperLib.Matrix.descOrderStat`: `0`-indexed descending order statistic of a finite family.
* `PaperLib.Matrix.nthLargestAbs`: `1`-indexed `m`-th largest entry magnitude in `WithTop ℝ`.
* `PaperLib.Matrix.levelAlphaActiveIdx`: mode-wise level-`α` active index set of a tensor.

## Main results

* `PaperLib.Matrix.descOrderStat_def`, `PaperLib.Matrix.descOrderStat_eq_orderStatistic`,
  `PaperLib.Matrix.le_descOrderStat_iff`, `PaperLib.Matrix.lt_descOrderStat_iff`,
  `PaperLib.Matrix.descOrderStat_le_iff`, `PaperLib.Matrix.descOrderStat_lt_iff`,
  `PaperLib.Matrix.descOrderStat_eq_iff`, `PaperLib.Matrix.card_filter_descOrderStat_le`,
  `PaperLib.Matrix.card_filter_lt_descOrderStat_le`, `PaperLib.Matrix.exists_eq_descOrderStat`,
  `PaperLib.Matrix.descOrderStat_anti`, `PaperLib.Matrix.descOrderStat_mono_fun`,
  `PaperLib.Matrix.descOrderStat_const`, `PaperLib.Matrix.descOrderStat_add_const`,
  `PaperLib.Matrix.descOrderStat_zero_eq_sup'`, `PaperLib.Matrix.descOrderStat_last_eq_inf'`,
  `PaperLib.Matrix.descOrderStat_le_of_card_ne_le`,
  `PaperLib.Matrix.sq_descOrderStat_abs_le_sum_sq_div`,
  `PaperLib.Matrix.descOrderStat_abs_add_le`.
* `PaperLib.Matrix.nthLargestAbs_def`, `PaperLib.Matrix.nthLargestAbs_zero`,
  `PaperLib.Matrix.nthLargestAbs_of_isEmpty`, `PaperLib.Matrix.nthLargestAbs_eq_coe`,
  `PaperLib.Matrix.nthLargestAbs_antitone`, `PaperLib.Matrix.levelAlphaActiveIdx_def`,
  `PaperLib.Matrix.mem_levelAlphaActiveIdx_iff`, `PaperLib.Matrix.notMem_levelAlphaActiveIdx_iff`,
  `PaperLib.Matrix.mem_levelAlphaActiveIdx_of_l0Card_le`,
  `PaperLib.Matrix.abs_lt_descOrderStat_of_notMem_levelAlphaActiveIdx`,
  `PaperLib.Matrix.card_levelAlphaActiveIdx_le_of_sliceCard`.
* `PaperLib.Matrix.mem_Icc_neg_sub_sub_iff_abs_add_le`,
  `PaperLib.Matrix.exists_isMinOn_abs_comp_add_Icc`.
* Concrete `Fin 2 × Fin 2` witnesses for sparse active-set containment and necessity of the
  slice-cardinality hypothesis are proved as `private` theorems.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser, 2013,
  DOI: `10.1007/978-0-8176-4948-7`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  DOI: `10.1017/cbo9781139020411`.
* E. J. Candès and T. Tao, *Decoding by Linear Programming*, IEEE Trans. Inform. Theory 51
  (2005), 4203–4215, DOI: `10.1109/tit.2005.858979`.
* R. Chartrand, *Exact Reconstruction of Sparse Signals via Nonconvex Minimization*, IEEE Signal
  Process. Lett. 14 (2007), 707–710, DOI: `10.1109/lsp.2007.898300`.
* A. Beck and M. Teboulle, *A Fast Iterative Shrinkage-Thresholding Algorithm for Linear Inverse
  Problems*, SIAM J. Imaging Sci. (2009), DOI: `10.1137/080716542`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Descending order statistics on finite types -/

section DescOrderStat

variable {ι α : Type*} [Fintype ι] [LinearOrder α]

/-- The `0`-indexed `k`-th largest value (`descOrderStat k f`) of a function `f : ι → α` on a
finite type `ι` with values in a linear order `α`, defined canonically via
`Fintype.orderStatistic`. -/
noncomputable def descOrderStat (k : Fin (Fintype.card ι)) (f : ι → α) : α :=
  Fintype.orderStatistic ⟨Fintype.card ι - 1 - k.1, by have := k.2; omega⟩ f

/-- Definitional unfolding of `PaperLib.Matrix.descOrderStat` as a function. -/
theorem descOrderStat_def :
    (descOrderStat : Fin (Fintype.card ι) → (ι → α) → α) =
      fun k f ↦ Fintype.orderStatistic ⟨Fintype.card ι - 1 - k.1, by have := k.2; omega⟩ f := by
  rfl

/-- Applied identity expressing `PaperLib.Matrix.descOrderStat` in terms of
`Fintype.orderStatistic`. -/
theorem descOrderStat_eq_orderStatistic (k : Fin (Fintype.card ι)) (f : ι → α) :
    descOrderStat k f =
      Fintype.orderStatistic ⟨Fintype.card ι - 1 - k.1, by have := k.2; omega⟩ f := by
  rfl

private lemma card_filter_lt_add_card_filter_le (f : ι → α) (t : α) :
    (Finset.univ.filter fun i ↦ f i < t).card +
      (Finset.univ.filter fun i ↦ t ≤ f i).card = Fintype.card ι := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (fun i ↦ t ≤ f i)
  simp only [not_le, Finset.card_univ] at hsum
  omega

private lemma card_filter_le_add_card_filter_lt (f : ι → α) (t : α) :
    (Finset.univ.filter fun i ↦ f i ≤ t).card +
      (Finset.univ.filter fun i ↦ t < f i).card = Fintype.card ι := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (fun i ↦ f i ≤ t)
  simp only [not_le, Finset.card_univ] at hsum
  exact hsum

/-- **Lower-bound counting characterization of `PaperLib.Matrix.descOrderStat`**:
`t ≤ descOrderStat k f` if and only if strictly more than `k` elements `i : ι` satisfy
`t ≤ f i`. -/
@[simp]
theorem le_descOrderStat_iff (k : Fin (Fintype.card ι)) (f : ι → α) (t : α) :
    t ≤ descOrderStat k f ↔ (k : ℕ) < (Finset.univ.filter fun i ↦ t ≤ f i).card := by
  rw [descOrderStat_eq_orderStatistic, ← not_lt, Fintype.orderStatistic_lt_iff]
  have hsum := card_filter_lt_add_card_filter_le f t
  have hk := k.2
  dsimp only
  omega

/-- **Strict lower-bound counting characterization of `PaperLib.Matrix.descOrderStat`**:
`t < descOrderStat k f` if and only if strictly more than `k` elements `i : ι` satisfy
`t < f i`. -/
@[simp]
theorem lt_descOrderStat_iff (k : Fin (Fintype.card ι)) (f : ι → α) (t : α) :
    t < descOrderStat k f ↔ (k : ℕ) < (Finset.univ.filter fun i ↦ t < f i).card := by
  rw [descOrderStat_eq_orderStatistic, ← not_le, Fintype.orderStatistic_le_iff]
  have hsum := card_filter_le_add_card_filter_lt f t
  have hk := k.2
  dsimp only
  omega

/-- **Upper-bound counting characterization of `PaperLib.Matrix.descOrderStat`**:
`descOrderStat k f ≤ t` if and only if at most `k` elements `i : ι` satisfy `t < f i`. -/
theorem descOrderStat_le_iff (k : Fin (Fintype.card ι)) (f : ι → α) (t : α) :
    descOrderStat k f ≤ t ↔ (Finset.univ.filter fun i ↦ t < f i).card ≤ (k : ℕ) := by
  rw [← not_lt, lt_descOrderStat_iff, not_lt]

/-- **Strict upper-bound counting characterization of `PaperLib.Matrix.descOrderStat`**:
`descOrderStat k f < t` if and only if at most `k` elements `i : ι` satisfy `t ≤ f i`. -/
theorem descOrderStat_lt_iff (k : Fin (Fintype.card ι)) (f : ι → α) (t : α) :
    descOrderStat k f < t ↔ (Finset.univ.filter fun i ↦ t ≤ f i).card ≤ (k : ℕ) := by
  rw [← not_le, le_descOrderStat_iff, not_lt]

/-- **Equality characterization of `PaperLib.Matrix.descOrderStat`**: `descOrderStat k f = t` if
and only if strictly more than `k` elements satisfy `t ≤ f i` and at most `k` elements satisfy
`t < f i`. -/
theorem descOrderStat_eq_iff (k : Fin (Fintype.card ι)) (f : ι → α) (t : α) :
    descOrderStat k f = t ↔
      (k : ℕ) < (Finset.univ.filter fun i ↦ t ≤ f i).card ∧
        (Finset.univ.filter fun i ↦ t < f i).card ≤ (k : ℕ) := by
  rw [eq_comm, le_antisymm_iff, le_descOrderStat_iff, descOrderStat_le_iff]

/-- At least `k + 1` elements of `ι` take value at least `PaperLib.Matrix.descOrderStat k f`. -/
theorem card_filter_descOrderStat_le (k : Fin (Fintype.card ι)) (f : ι → α) :
    (k : ℕ) + 1 ≤ (Finset.univ.filter fun i ↦ descOrderStat k f ≤ f i).card :=
  Nat.succ_le_of_lt ((le_descOrderStat_iff k f (descOrderStat k f)).mp le_rfl)

/-- At most `k` elements of `ι` take value strictly greater than
`PaperLib.Matrix.descOrderStat k f`. -/
theorem card_filter_lt_descOrderStat_le (k : Fin (Fintype.card ι)) (f : ι → α) :
    (Finset.univ.filter fun i ↦ descOrderStat k f < f i).card ≤ (k : ℕ) :=
  (descOrderStat_le_iff k f (descOrderStat k f)).mp le_rfl

/-- Every descending order statistic `PaperLib.Matrix.descOrderStat k f` is attained as `f i` for
some `i : ι`. -/
theorem exists_eq_descOrderStat (k : Fin (Fintype.card ι)) (f : ι → α) :
    ∃ i : ι, f i = descOrderStat k f := by
  rw [descOrderStat_eq_orderStatistic]
  exact Fintype.exists_eq_orderStatistic _ f

/-- Descending order statistics are antitone (nonincreasing) in the rank index `k`. -/
theorem descOrderStat_anti (f : ι → α) : Antitone (fun k ↦ descOrderStat k f) := by
  intro k₁ k₂ hle
  dsimp only
  rw [descOrderStat_eq_orderStatistic, descOrderStat_eq_orderStatistic]
  refine Fintype.orderStatistic_mono f ?_
  change Fintype.card ι - 1 - k₂.1 ≤ Fintype.card ι - 1 - k₁.1
  omega

/-- Descending order statistics are monotone in the function argument `f`. -/
theorem descOrderStat_mono_fun (k : Fin (Fintype.card ι)) {f g : ι → α}
    (h : ∀ i : ι, f i ≤ g i) : descOrderStat k f ≤ descOrderStat k g := by
  rw [le_descOrderStat_iff]
  refine lt_of_lt_of_le (Nat.lt_of_succ_le (card_filter_descOrderStat_le k f)) ?_
  exact Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.trans (h i)⟩

/-- Every descending order statistic of a constant function equals that constant. -/
@[simp]
theorem descOrderStat_const (k : Fin (Fintype.card ι)) (a : α) :
    descOrderStat k (fun _ : ι ↦ a) = a := by
  rw [descOrderStat_eq_orderStatistic, Fintype.orderStatistic_const]

/-- Adding a constant on the right commutes with `PaperLib.Matrix.descOrderStat` whenever right
addition is monotone (`AddRightMono`). -/
theorem descOrderStat_add_const [Add α] [AddRightMono α] (k : Fin (Fintype.card ι))
    (f : ι → α) (c : α) :
    descOrderStat k (fun i ↦ f i + c) = descOrderStat k f + c := by
  rw [descOrderStat_eq_orderStatistic, descOrderStat_eq_orderStatistic,
    Fintype.orderStatistic_add_const]

/-- On a nonempty finite type, the `0`-th descending order statistic equals the maximum value of
`f`. -/
@[simp]
theorem descOrderStat_zero_eq_sup' [Nonempty ι] (f : ι → α) :
    descOrderStat (0 : Fin (Fintype.card ι)) f = Finset.univ.sup' Finset.univ_nonempty f := by
  rw [descOrderStat_eq_orderStatistic]
  have hidx :
      (⟨Fintype.card ι - 1 - (0 : Fin (Fintype.card ι)).1, by omega⟩ : Fin (Fintype.card ι)) =
      ⟨Fintype.card ι - 1, Nat.pred_lt Fintype.card_ne_zero⟩ := by
    ext; simp
  rw [hidx, Fintype.orderStatistic_last]

/-- On a nonempty finite type, the `(Fintype.card ι - 1)`-th descending order statistic equals the
minimum value of `f`. -/
@[simp]
theorem descOrderStat_last_eq_inf' [Nonempty ι] (f : ι → α) :
    descOrderStat ⟨Fintype.card ι - 1, Nat.pred_lt Fintype.card_ne_zero⟩ f =
      Finset.univ.inf' Finset.univ_nonempty f := by
  rw [descOrderStat_eq_orderStatistic]
  have hidx :
      (⟨Fintype.card ι - 1 - (⟨Fintype.card ι - 1, Nat.pred_lt Fintype.card_ne_zero⟩ :
        Fin (Fintype.card ι)).1, by omega⟩ : Fin (Fintype.card ι)) = 0 := by
    ext; simp
  rw [hidx, Fintype.orderStatistic_zero]

/-- **Support-shift inequality for descending order statistics**: if `f` and `g` differ in at
most `s` coordinates and `s ≤ k`, then `descOrderStat k f ≤ descOrderStat (k - s) g`. -/
theorem descOrderStat_le_of_card_ne_le {k : Fin (Fintype.card ι)} {s : ℕ} {f g : ι → α}
    (hcard : (Finset.univ.filter fun i ↦ f i ≠ g i).card ≤ s) (hsk : s ≤ (k : ℕ)) :
    descOrderStat k f ≤ descOrderStat ⟨(k : ℕ) - s, by have := k.2; omega⟩ g := by
  rw [le_descOrderStat_iff]
  change (k : ℕ) - s < (Finset.univ.filter fun i ↦ descOrderStat k f ≤ g i).card
  let A : Finset ι := Finset.univ.filter fun i ↦ descOrderStat k f ≤ f i
  let B : Finset ι := Finset.univ.filter fun i ↦ f i ≠ g i
  let C : Finset ι := Finset.univ.filter fun i ↦ descOrderStat k f ≤ g i
  have hA : (k : ℕ) + 1 ≤ A.card := card_filter_descOrderStat_le k f
  have hB : B.card ≤ s := hcard
  have hle : A.card ≤ C.card + B.card := by
    classical
    have hsub : A ⊆ C ∪ B := by
      intro i hi
      rw [Finset.mem_union]
      by_cases hfg : f i = g i
      · left
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfg ▸ (Finset.mem_filter.mp hi).2⟩
      · right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfg⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le C B)
  change (k : ℕ) - s < C.card
  omega

end DescOrderStat

section DescOrderStatReal

variable {ι : Type*} [Fintype ι]

/-- **Pigeonhole squared-sum bound**: for any real vector `v : ι → ℝ` and index
`k : Fin (Fintype.card ι)`, the squared `k`-th largest magnitude satisfies
`(descOrderStat k |v|)² ≤ (∑ i, v i ^ 2) / (k + 1)`. -/
theorem sq_descOrderStat_abs_le_sum_sq_div
    (k : Fin (Fintype.card ι)) (v : ι → ℝ) :
    descOrderStat k (fun i ↦ |v i|) ^ 2 ≤ (∑ i : ι, v i ^ 2) / ((k : ℕ) + 1 : ℝ) := by
  let d : ℝ := descOrderStat k (fun i ↦ |v i|)
  let S : Finset ι := Finset.univ.filter fun i ↦ d ≤ |v i|
  have hd_nonneg : 0 ≤ d := by
    obtain ⟨i, hi⟩ := exists_eq_descOrderStat k (fun i ↦ |v i|)
    dsimp only [d]
    rw [← hi]
    exact abs_nonneg (v i)
  have hcard : ((k : ℕ) + 1 : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast card_filter_descOrderStat_le k (fun i ↦ |v i|)
  have hk_pos : (0 : ℝ) < (k : ℕ) + 1 := by positivity
  have hsum : ((k : ℕ) + 1 : ℝ) * d ^ 2 ≤ ∑ i : ι, v i ^ 2 := by
    calc ((k : ℕ) + 1 : ℝ) * d ^ 2
        ≤ (S.card : ℝ) * d ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg d)
      _ = ∑ _i ∈ S, d ^ 2 := by simp
      _ ≤ ∑ i ∈ S, v i ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hdi : d ≤ |v i| := (Finset.mem_filter.mp hi).2
          rw [← sq_abs (v i)]
          exact sq_le_sq' (by linarith) hdi
      _ ≤ ∑ i : ι, v i ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦ sq_nonneg (v i)
  exact (le_div_iff₀ hk_pos).mpr (by linarith)

/-- **Triangle + sup-norm perturbation bound**:
`descOrderStat k (fun i ↦ |u i + v i|) ≤ descOrderStat k (fun i ↦ |u i|) + coordSupNorm v`. -/
theorem descOrderStat_abs_add_le
    (k : Fin (Fintype.card ι)) (u v : ι → ℝ) :
    descOrderStat k (fun i ↦ |u i + v i|) ≤
      descOrderStat k (fun i ↦ |u i|) + coordSupNorm v := by
  calc descOrderStat k (fun i ↦ |u i + v i|)
      ≤ descOrderStat k (fun i ↦ |u i| + coordSupNorm v) :=
        descOrderStat_mono_fun k fun i ↦
          (abs_add_le (u i) (v i)).trans (add_le_add_right (abs_le_coordSupNorm v i) |u i|)
    _ = descOrderStat k (fun i ↦ |u i|) + coordSupNorm v :=
        descOrderStat_add_const k (fun i ↦ |u i|) (coordSupNorm v)

end DescOrderStatReal

/-! ### 2. 1-indexed magnitude thresholds and level-$\alpha$ active index sets -/

section ActiveIndex

/-- The `1`-indexed `m`-th largest entry magnitude of a real vector `v : ι → ℝ` in `WithTop ℝ`,
returning `⊤` when `m = 0` or `Fintype.card ι = 0` and clamping `m` to `Fintype.card ι` otherwise.
-/
noncomputable def nthLargestAbs {ι : Type*} [Fintype ι] (m : ℕ) (v : ι → ℝ) : WithTop ℝ :=
  if h : 1 ≤ m ∧ 0 < Fintype.card ι then
    ↑(descOrderStat ⟨min m (Fintype.card ι) - 1, by omega⟩ (fun x ↦ |v x|))
  else
    ⊤

/-- Definitional unfolding of `PaperLib.Matrix.nthLargestAbs` as a function. -/
theorem nthLargestAbs_def {ι : Type*} [Fintype ι] :
    (nthLargestAbs (ι := ι)) = fun m v ↦
      if h : 1 ≤ m ∧ 0 < Fintype.card ι then
        ↑(descOrderStat ⟨min m (Fintype.card ι) - 1, by omega⟩ (fun x ↦ |v x|))
      else
        ⊤ := by
  rfl

/-- At `m = 0`, `PaperLib.Matrix.nthLargestAbs` evaluates to `⊤`. -/
@[simp, grind =]
theorem nthLargestAbs_zero {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    nthLargestAbs 0 v = ⊤ := by
  simp [nthLargestAbs_def]

/-- On an empty index type, `PaperLib.Matrix.nthLargestAbs` evaluates to `⊤`. -/
@[simp, grind =]
theorem nthLargestAbs_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (m : ℕ) (v : ι → ℝ) :
    nthLargestAbs m v = ⊤ := by
  simp [nthLargestAbs_def]

/-- For `1 ≤ m` and `0 < Fintype.card ι`, `PaperLib.Matrix.nthLargestAbs m v` coerces from the
`(min m (Fintype.card ι) - 1)`-th descending order statistic of `fun x ↦ |v x|`. -/
@[simp, grind =]
theorem nthLargestAbs_eq_coe {ι : Type*} [Fintype ι] {m : ℕ} (hm : 1 ≤ m)
    (hcard : 0 < Fintype.card ι) (v : ι → ℝ) :
    nthLargestAbs m v =
      ↑(descOrderStat ⟨min m (Fintype.card ι) - 1, by omega⟩ (fun x ↦ |v x|)) := by
  rw [nthLargestAbs_def]
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd ⟨hm, hcard⟩ h

/-- `PaperLib.Matrix.nthLargestAbs` is antitone (nonincreasing) in the `1`-based rank `m : ℕ`. -/
theorem nthLargestAbs_antitone {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Antitone (fun m ↦ nthLargestAbs m v) := by
  intro m₁ m₂ hm
  dsimp only
  by_cases hm₁ : 1 ≤ m₁
  · have hm₂ : 1 ≤ m₂ := hm₁.trans hm
    by_cases hcard : 0 < Fintype.card ι
    · rw [nthLargestAbs_eq_coe hm₁ hcard, nthLargestAbs_eq_coe hm₂ hcard, WithTop.coe_le_coe]
      refine descOrderStat_anti (fun x ↦ |v x|) ?_
      change min m₁ (Fintype.card ι) - 1 ≤ min m₂ (Fintype.card ι) - 1
      omega
    · have htop : ∀ m : ℕ, nthLargestAbs m v = ⊤ := fun m ↦ by
        rw [nthLargestAbs_def]
        dsimp only
        rw [dite_eq_right_iff]
        exact fun h ↦ absurd h.2 hcard
      rw [htop m₁, htop m₂]
  · have hm₁0 : m₁ = 0 := by omega
    subst hm₁0
    simp

/-- The **level-`α` active index set** of a real `d`-way tensor
`G : ((k : Fin d) → Fin (n k)) → ℝ`: all multi-indices `ω` whose entry magnitude `|G ω|` is at
least `nthLargestAbs ⌊α * d_k⁻⌋₊ (modeUnfold k G (ω k))` along every mode-$k$ slice. -/
noncomputable def levelAlphaActiveIdx {d : ℕ} {n : Fin d → ℕ} (α : ℝ)
    (G : ((k : Fin d) → Fin (n k)) → ℝ) : Finset ((k : Fin d) → Fin (n k)) := by
  classical
  exact Finset.univ.filter fun ω ↦
    ∀ k : Fin d,
      nthLargestAbs
        ⌊α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ)⌋₊
        (modeUnfold k G (ω k)) ≤ ((|G ω| : ℝ) : WithTop ℝ)

/-- Definitional unfolding of `PaperLib.Matrix.levelAlphaActiveIdx`. -/
theorem levelAlphaActiveIdx_def {d : ℕ} {n : Fin d → ℕ} (α : ℝ)
    (G : ((k : Fin d) → Fin (n k)) → ℝ) :
    levelAlphaActiveIdx α G = by
      classical
      exact Finset.univ.filter fun ω ↦
        ∀ k : Fin d,
          nthLargestAbs
            ⌊α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ)⌋₊
            (modeUnfold k G (ω k)) ≤ ((|G ω| : ℝ) : WithTop ℝ) := by
  classical
  unfold levelAlphaActiveIdx
  congr

/-- Membership characterization for `PaperLib.Matrix.levelAlphaActiveIdx`. -/
@[grind =]
theorem mem_levelAlphaActiveIdx_iff {d : ℕ} {n : Fin d → ℕ} {α : ℝ}
    {G : ((k : Fin d) → Fin (n k)) → ℝ} {ω : (k : Fin d) → Fin (n k)} :
    ω ∈ levelAlphaActiveIdx α G ↔
      ∀ k : Fin d,
        nthLargestAbs
          ⌊α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ)⌋₊
          (modeUnfold k G (ω k)) ≤ ((|G ω| : ℝ) : WithTop ℝ) := by
  classical
  rw [levelAlphaActiveIdx_def]
  simp

/-- Non-membership characterization for `PaperLib.Matrix.levelAlphaActiveIdx`. -/
theorem notMem_levelAlphaActiveIdx_iff {d : ℕ} {n : Fin d → ℕ} {α : ℝ}
    {G : ((k : Fin d) → Fin (n k)) → ℝ} {ω : (k : Fin d) → Fin (n k)} :
    ω ∉ levelAlphaActiveIdx α G ↔
      ∃ k : Fin d,
        ((|G ω| : ℝ) : WithTop ℝ) <
          nthLargestAbs
            ⌊α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ)⌋₊
            (modeUnfold k G (ω k)) := by
  simp [mem_levelAlphaActiveIdx_iff]

/-- **Core active-set containment for slice-sparse tensors**: if `0 ≤ α` and every mode-$k$
slice of `S` has `l0Card` at most `α * d_k⁻`, then every nonzero coordinate `S ω ≠ 0` lies in
`PaperLib.Matrix.levelAlphaActiveIdx α S`. -/
theorem mem_levelAlphaActiveIdx_of_l0Card_le {d : ℕ} {n : Fin d → ℕ} {α : ℝ} (hα : 0 ≤ α)
    {S : ((k : Fin d) → Fin (n k)) → ℝ}
    (hl0 : ∀ (k : Fin d) (i : Fin (n k)),
      (l0Card (modeUnfold k S i) : ℝ) ≤
        α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ))
    {ω : (k : Fin d) → Fin (n k)} (hS : S ω ≠ 0) :
    ω ∈ levelAlphaActiveIdx α S := by
  classical
  rw [mem_levelAlphaActiveIdx_iff]
  intro k
  let N : ℕ := Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j))
  let m : ℕ := ⌊α * (N : ℝ)⌋₊
  let v : ((j : {j : Fin d // j ≠ k}) → Fin (n j)) → ℝ := modeUnfold k S (ω k)
  let rest₀ : (j : {j : Fin d // j ≠ k}) → Fin (n j) := fun j ↦ ω j.1
  have hv_rest₀ : v rest₀ = S ω := by
    change modeUnfold k S (ω k) rest₀ = S ω
    rw [modeUnfold_apply]
    congr 1
    funext j
    split_ifs with h
    · subst h; rfl
    · rfl
  have hN_pos : 0 < N := Fintype.card_pos_iff.mpr ⟨rest₀⟩
  have hv_ne : v rest₀ ≠ 0 := by rw [hv_rest₀]; exact hS
  have hmem_supp : rest₀ ∈ Finset.univ.filter fun r ↦ v r ≠ 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ rest₀, hv_ne⟩
  have hl0_pos : 1 ≤ l0Card v := by
    rw [l0Card_def]
    exact Finset.card_pos.mpr ⟨rest₀, hmem_supp⟩
  have hl0_le_m : l0Card v ≤ m :=
    (Nat.le_floor_iff (mul_nonneg hα (Nat.cast_nonneg N))).mpr (hl0 k (ω k))
  have hm_pos : 1 ≤ m := hl0_pos.trans hl0_le_m
  have hl0_le_N : l0Card v ≤ N := l0Card_le_card v
  rw [nthLargestAbs_eq_coe hm_pos hN_pos, WithTop.coe_le_coe, ← hv_rest₀, descOrderStat_le_iff]
  have hsub :
      (Finset.univ.filter fun r ↦ |v rest₀| < |v r|) ⊆
        (Finset.univ.filter fun r ↦ v r ≠ 0).erase rest₀ := by
    intro r hr
    have hlt : |v rest₀| < |v r| := (Finset.mem_filter.mp hr).2
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩⟩
    · rintro rfl
      exact lt_irrefl _ hlt
    · have hpos : 0 < |v r| := lt_of_le_of_lt (abs_nonneg _) hlt
      exact abs_pos.mp hpos
  have hcard_erase :
      ((Finset.univ.filter fun r ↦ v r ≠ 0).erase rest₀).card = l0Card v - 1 := by
    rw [Finset.card_erase_of_mem hmem_supp, l0Card_def]
  have hle_sub := (Finset.card_le_card hsub).trans_eq hcard_erase
  change (Finset.univ.filter fun r ↦ |v rest₀| < |v r|).card ≤ min m N - 1
  omega

/-- **Rejection magnitude bound**: if `ω ∉ PaperLib.Matrix.levelAlphaActiveIdx α G`, then there
exists a mode `k : Fin d` such that whenever `1 ≤ ⌊α * d_k⁻⌋₊`, `|G ω|` is strictly bounded above
by the `min ⌊α * d_k⁻⌋₊ d_k⁻`-th largest entry magnitude of the `(ω k)`-th mode-$k$ slice. -/
theorem abs_lt_descOrderStat_of_notMem_levelAlphaActiveIdx {d : ℕ} {n : Fin d → ℕ} {α : ℝ}
    {G : ((k : Fin d) → Fin (n k)) → ℝ} {ω : (k : Fin d) → Fin (n k)}
    (hω : ω ∉ levelAlphaActiveIdx α G) :
    ∃ k : Fin d,
      1 ≤ ⌊α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ)⌋₊ →
        |G ω| < descOrderStat
          ⟨min ⌊α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ)⌋₊
            (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j))) - 1,
            by
              have hpos : 0 < Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) :=
                Fintype.card_pos_iff.mpr ⟨fun j ↦ ω j.1⟩
              omega⟩
          (fun rest ↦ |modeUnfold k G (ω k) rest|) := by
  obtain ⟨k, hk⟩ := notMem_levelAlphaActiveIdx_iff.mp hω
  refine ⟨k, fun hm ↦ ?_⟩
  have hpos : 0 < Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) :=
    Fintype.card_pos_iff.mpr ⟨fun j ↦ ω j.1⟩
  rw [nthLargestAbs_eq_coe hm hpos, WithTop.coe_lt_coe] at hk
  exact hk

/-- **Tie-bounded active-set cardinality bound**: for `0 ≤ α` and any mode `k : Fin d`, if each
mode-$k$ slice `i : Fin (n k)` has at most `⌊α * d_k⁻⌋₊` complementary entries at or above its
`nthLargestAbs` threshold, then `(levelAlphaActiveIdx α G).card ≤ α * ∏ j, n j`. -/
theorem card_levelAlphaActiveIdx_le_of_sliceCard {d : ℕ} {n : Fin d → ℕ} {α : ℝ} (hα : 0 ≤ α)
    (G : ((j : Fin d) → Fin (n j)) → ℝ) (k : Fin d)
    (hslice : ∀ i : Fin (n k),
      (Finset.univ.filter fun rest : (j : {j : Fin d // j ≠ k}) → Fin (n j) ↦
        nthLargestAbs
          ⌊α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ)⌋₊
          (modeUnfold k G i) ≤ ((|modeUnfold k G i rest| : ℝ) : WithTop ℝ)).card ≤
        ⌊α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ)⌋₊) :
    ((levelAlphaActiveIdx α G).card : ℝ) ≤
      α * (Fintype.card ((j : Fin d) → Fin (n j)) : ℝ) := by
  classical
  let e := modeSplitEquiv n k
  let S : Fin (n k) → Finset ((j : {j : Fin d // j ≠ k}) → Fin (n j)) := fun i ↦
    Finset.univ.filter fun rest ↦
      nthLargestAbs
        ⌊α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ)⌋₊
        (modeUnfold k G i) ≤ ((|modeUnfold k G i rest| : ℝ) : WithTop ℝ)
  have hsub :
      levelAlphaActiveIdx α G ⊆
        (Finset.univ : Finset (Fin (n k))).biUnion fun i ↦
          (S i).image fun rest ↦ e.symm (i, rest) := by
    intro ω hω
    refine Finset.mem_biUnion.mpr ⟨ω k, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨fun j ↦ ω j.1, ?_, ?_⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hval : modeUnfold k G (ω k) (fun j ↦ ω j.1) = G ω := by
        rw [modeUnfold_apply]
        congr 1
        funext j
        split_ifs with h
        · subst h; rfl
        · rfl
      rw [hval]
      exact (mem_levelAlphaActiveIdx_iff.mp hω) k
    · exact e.left_inv ω
  have hcard_nat :
      (levelAlphaActiveIdx α G).card ≤
        n k * ⌊α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ)⌋₊ := by
    calc (levelAlphaActiveIdx α G).card
        ≤ ((Finset.univ : Finset (Fin (n k))).biUnion fun i ↦
            (S i).image fun rest ↦ e.symm (i, rest)).card := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin (n k), ((S i).image fun rest ↦ e.symm (i, rest)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i : Fin (n k), (S i).card :=
          Finset.sum_le_sum fun i _ ↦ Finset.card_image_le
      _ ≤ ∑ _i : Fin (n k),
          ⌊α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ)⌋₊ :=
          Finset.sum_le_sum fun i _ ↦ hslice i
      _ = n k * ⌊α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ)⌋₊ := by
          simp
  have hcard_prod :
      Fintype.card ((j : Fin d) → Fin (n j)) =
        n k * Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
  have hle_real :
      ((levelAlphaActiveIdx α G).card : ℝ) ≤
        (n k : ℝ) * (⌊α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ)⌋₊ : ℝ) := by
    exact_mod_cast hcard_nat
  calc ((levelAlphaActiveIdx α G).card : ℝ)
      ≤ (n k : ℝ) *
          (⌊α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ)⌋₊ : ℝ) :=
        hle_real
    _ ≤ (n k : ℝ) *
          (α * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Nat.floor_le (mul_nonneg hα (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
    _ = α * ((n k : ℝ) * (Fintype.card ((j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ)) := by
        ring
    _ = α * (Fintype.card ((j : Fin d) → Fin (n j)) : ℝ) := by
        rw [hcard_prod]
        push_cast
        rfl

end ActiveIndex

/-! ### 3. Interval gradient-pruning optimality -/

section IntervalGradientPruning

/-- Equivalent interval characterization of the scalar box constraint `|t + s| ≤ κ`:
`s ∈ Set.Icc (-κ - t) (κ - t) ↔ |t + s| ≤ κ`. -/
theorem mem_Icc_neg_sub_sub_iff_abs_add_le (t κ s : ℝ) :
    s ∈ Set.Icc (-κ - t) (κ - t) ↔ |t + s| ≤ κ := by
  rw [Set.mem_Icc, abs_le]
  constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- **1D interval gradient-pruning optimality**: for any continuous function `g : ℝ → ℝ`, shift
`t : ℝ`, and radius `κ ≥ 0`, there exists a minimizer `s ∈ Set.Icc (-κ - t) (κ - t)` of
`s' ↦ |g (t + s')|` on `Set.Icc (-κ - t) (κ - t)`. -/
theorem exists_isMinOn_abs_comp_add_Icc {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ s ∈ Set.Icc (-κ - t) (κ - t),
      IsMinOn (fun s' ↦ |g (t + s')|) (Set.Icc (-κ - t) (κ - t)) s := by
  have hne : (Set.Icc (-κ - t) (κ - t)).Nonempty :=
    ⟨-t, Set.mem_Icc.mpr ⟨by linarith, by linarith⟩⟩
  have hcont : Continuous (fun s' : ℝ ↦ |g (t + s')|) :=
    continuous_abs.comp (hg.comp (continuous_const.add continuous_id))
  exact isCompact_Icc.exists_isMinOn hne hcont.continuousOn

end IntervalGradientPruning

/-! ### 4. Concrete `Fin 2 × Fin 2` witnesses -/

section Witnesses

private lemma card_compl_fin2 (k : Fin 2) :
    Fintype.card ((j : {j : Fin 2 // j ≠ k}) → Fin 2) = 2 := by
  fin_cases k
  · dsimp only
    change Fintype.card ((j : {j : Fin 2 // j ≠ (0 : Fin 2)}) → Fin 2) = 2
    let e : ((j : {j : Fin 2 // j ≠ (0 : Fin 2)}) → Fin 2) ≃ Fin 2 :=
      { toFun := fun r ↦ r ⟨1, by decide⟩
        invFun := fun a j ↦ match j with
          | ⟨⟨0, _⟩, hj⟩ => absurd rfl hj
          | ⟨⟨1, _⟩, _⟩ => a
        left_inv := fun r ↦ funext fun ⟨⟨j, hj_lt⟩, hj⟩ ↦
          match j, hj_lt, hj with
          | 0, _, hj => absurd rfl hj
          | 1, _, _ => rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  · dsimp only
    change Fintype.card ((j : {j : Fin 2 // j ≠ (1 : Fin 2)}) → Fin 2) = 2
    let e : ((j : {j : Fin 2 // j ≠ (1 : Fin 2)}) → Fin 2) ≃ Fin 2 :=
      { toFun := fun r ↦ r ⟨0, by decide⟩
        invFun := fun a j ↦ match j with
          | ⟨⟨0, _⟩, _⟩ => a
          | ⟨⟨1, _⟩, hj⟩ => absurd rfl hj
        left_inv := fun r ↦ funext fun ⟨⟨j, hj_lt⟩, hj⟩ ↦
          match j, hj_lt, hj with
          | 0, _, _ => rfl
          | 1, _, hj => absurd rfl hj
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]

/-- Concrete `Fin 2 × Fin 2` sparse witness: for the `2 × 2` identity tensor
`S ω = if ω 0 = ω 1 then 1 else 0` and `α = 1 / 2`, every mode slice has `l0Card ≤ α * 2`, so the
diagonal entry `ω₀ = 0` belongs to `PaperLib.Matrix.levelAlphaActiveIdx (1 / 2) S`. -/
private theorem mem_levelAlphaActiveIdx_fin2_sparse_witness :
    let n : Fin 2 → ℕ := fun _ ↦ 2
    let S : ((j : Fin 2) → Fin (n j)) → ℝ := fun ω ↦ if ω 0 = ω 1 then 1 else 0
    let ω₀ : (j : Fin 2) → Fin (n j) := fun _ ↦ 0
    (∀ (k : Fin 2) (i : Fin (n k)),
      (l0Card (modeUnfold k S i) : ℝ) ≤
        (1 / 2 : ℝ) * (Fintype.card ((j : {j : Fin 2 // j ≠ k}) → Fin (n j)) : ℝ)) ∧
      S ω₀ ≠ 0 ∧
      ω₀ ∈ levelAlphaActiveIdx (1 / 2) S := by
  intro n S ω₀
  have hl0 :
      ∀ (k : Fin 2) (i : Fin (n k)),
        (l0Card (modeUnfold k S i) : ℝ) ≤
          (1 / 2 : ℝ) * (Fintype.card ((j : {j : Fin 2 // j ≠ k}) → Fin (n j)) : ℝ) := by
    intro k i
    have hN : (Fintype.card ((j : {j : Fin 2 // j ≠ k}) → Fin (n j)) : ℝ) = 2 := by
      exact_mod_cast card_compl_fin2 k
    rw [hN]
    norm_num
    have hcard_le : l0Card (modeUnfold k S i) ≤ 1 := by
      rw [l0Card_def]
      fin_cases k
      · have hsub :
            (Finset.univ.filter fun r : (j : {j : Fin 2 // j ≠ 0}) → Fin 2 ↦
              modeUnfold 0 S i r ≠ 0) ⊆ {fun _ ↦ i} := by
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, modeUnfold_apply, S] at hr
          simp only [Finset.mem_singleton]
          funext ⟨⟨j, hj_lt⟩, hj⟩
          have hj_ne : j ≠ 0 := fun h ↦ hj (Fin.ext (by simpa using h))
          have hj1 : j = 1 := by omega
          subst hj1
          have h01 : ¬ ((1 : Fin 2) = (0 : Fin 2)) := by decide
          have heq : i = r ⟨1, h01⟩ := by
            by_contra hne
            apply hr
            simp [hne]
          exact heq.symm
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hsub :
            (Finset.univ.filter fun r : (j : {j : Fin 2 // j ≠ 1}) → Fin 2 ↦
              modeUnfold 1 S i r ≠ 0) ⊆ {fun _ ↦ i} := by
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, modeUnfold_apply, S] at hr
          simp only [Finset.mem_singleton]
          funext ⟨⟨j, hj_lt⟩, hj⟩
          have hj_ne : j ≠ 1 := fun h ↦ hj (Fin.ext (by simpa using h))
          have hj0 : j = 0 := by omega
          subst hj0
          have h01 : ¬ ((0 : Fin 2) = (1 : Fin 2)) := by decide
          have heq : r ⟨0, h01⟩ = i := by
            by_contra hne
            apply hr
            simp [hne]
          exact heq
        exact (Finset.card_le_card hsub).trans (by simp)
    exact_mod_cast hcard_le
  have hS : S ω₀ ≠ 0 := by simp [S, ω₀]
  exact ⟨hl0, hS, mem_levelAlphaActiveIdx_of_l0Card_le (by norm_num) hl0 hS⟩

/-- Concrete `Fin 2 × Fin 2` tie-inflation witness: for the non-constant `2 × 2` tensor
`G ω = if ω 0 = 0 ∧ ω 1 = 0 then 0 else 1` and `α = 1 / 2`, ties at the threshold `1` force
`3` active indices even though `α * card = 2`, while rejecting `(0, 0)` (showing the slice-card
hypothesis in `PaperLib.Matrix.card_levelAlphaActiveIdx_le_of_sliceCard` is strictly necessary).
-/
private theorem card_levelAlphaActiveIdx_gt_of_ties_fin2_witness :
    let n : Fin 2 → ℕ := fun _ ↦ 2
    let G : ((j : Fin 2) → Fin (n j)) → ℝ := fun ω ↦ if ω 0 = 0 ∧ ω 1 = 0 then 0 else 1
    let ω₀ : (j : Fin 2) → Fin (n j) := fun _ ↦ 0
    ω₀ ∉ levelAlphaActiveIdx (1 / 2) G ∧
      (1 / 2 : ℝ) * (Fintype.card ((j : Fin 2) → Fin (n j)) : ℝ) <
        ((levelAlphaActiveIdx (1 / 2) G).card : ℝ) := by
  intro n G ω₀
  have hm_eq :
      ∀ k : Fin 2,
        ⌊(1 / 2 : ℝ) * (Fintype.card ((j : {j : Fin 2 // j ≠ k}) → Fin (n j)) : ℝ)⌋₊ = 1 := by
    intro k
    have hN : Fintype.card ((j : {j : Fin 2 // j ≠ k}) → Fin (n j)) = 2 := card_compl_fin2 k
    rw [hN]
    norm_num
  have hcard_pos : ∀ k : Fin 2, 0 < Fintype.card ((j : {j : Fin 2 // j ≠ k}) → Fin (n j)) := by
    intro k
    rw [card_compl_fin2 k]
    decide
  have hnot : ω₀ ∉ levelAlphaActiveIdx (1 / 2) G := by
    rw [notMem_levelAlphaActiveIdx_iff]
    refine ⟨0, ?_⟩
    rw [hm_eq 0, nthLargestAbs_eq_coe (Nat.le_refl 1) (hcard_pos 0), WithTop.coe_lt_coe]
    have hG0 : |G ω₀| = 0 := by simp [G, ω₀]
    rw [hG0, lt_descOrderStat_iff]
    have hmem :
        (fun _ : {j : Fin 2 // j ≠ 0} ↦ (1 : Fin 2)) ∈
          Finset.univ.filter fun r : {j : Fin 2 // j ≠ 0} → Fin 2 ↦
            (0 : ℝ) < |modeUnfold 0 G (ω₀ 0) r| := by
      simp [modeUnfold_apply, G]
    have hpos_card :
        0 < (Finset.univ.filter fun r : {j : Fin 2 // j ≠ 0} → Fin 2 ↦
          (0 : ℝ) < |modeUnfold 0 G (ω₀ 0) r|).card :=
      Finset.card_pos.mpr ⟨_, hmem⟩
    dsimp only
    rw [card_compl_fin2 0]
    simpa using hpos_card
  have hmem_of_ne :
      ∀ ω : (j : Fin 2) → Fin (n j), ω ≠ ω₀ → ω ∈ levelAlphaActiveIdx (1 / 2) G := by
    intro ω hω
    have hG1 : |G ω| = 1 := by
      have hnot0 : ¬ (ω 0 = 0 ∧ ω 1 = 0) := by
        intro ⟨h0, h1⟩
        apply hω
        funext j
        fin_cases j <;> assumption
      simp [G, hnot0]
    rw [mem_levelAlphaActiveIdx_iff]
    intro k
    rw [hm_eq k, nthLargestAbs_eq_coe (Nat.le_refl 1) (hcard_pos k), WithTop.coe_le_coe, hG1]
    rw [descOrderStat_le_iff]
    have hempty :
        (Finset.univ.filter fun r : (j : {j : Fin 2 // j ≠ k}) → Fin (n j) ↦
          (1 : ℝ) < |modeUnfold k G (ω k) r|) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _
      rw [modeUnfold_apply, not_lt]
      dsimp only [G]
      split_ifs <;> norm_num
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  have hsub : (Finset.univ.erase ω₀ : Finset ((j : Fin 2) → Fin (n j))) ⊆
      levelAlphaActiveIdx (1 / 2) G := by
    intro ω hω
    exact hmem_of_ne ω (Finset.mem_erase.mp hω).1
  have hcard_ge : 3 ≤ (levelAlphaActiveIdx (1 / 2) G).card := by
    have huniv : Fintype.card ((j : Fin 2) → Fin (n j)) = 4 := by simp [n]
    have herase : (Finset.univ.erase ω₀ : Finset ((j : Fin 2) → Fin (n j))).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ ω₀), Finset.card_univ, huniv]
    exact herase ▸ Finset.card_le_card hsub
  have hcard_all : (Fintype.card ((j : Fin 2) → Fin (n j)) : ℝ) = 4 := by
    have huniv : Fintype.card ((j : Fin 2) → Fin (n j)) = 4 := by simp [n]
    exact_mod_cast huniv
  have hge_real : (3 : ℝ) ≤ ((levelAlphaActiveIdx (1 / 2) G).card : ℝ) := by
    exact_mod_cast hcard_ge
  refine ⟨hnot, ?_⟩
  rw [hcard_all]
  linarith

end Witnesses

end PaperLib.Matrix
