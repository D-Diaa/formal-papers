/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Optimization.Combinatorial.OrderedMedian
public import PaperLib.Optimization.Combinatorial.OrderedMedian.Basic

import TauCeti.Data.Fin.Tuple.Sort

/-!
# The $k$-Sum Functional, Ordered-Median Identities, and Linear Programming Dualities

This module develops the reusable $k$-sum optimization toolkit for finite real vectors
`v : Fin n → ℝ`:

1. **The $k$-sum functional (`PaperLib.Optimization.kSum`)**: sum of the $k$ largest coordinates
   defined via `TauCeti.prefixSum` and `TauCeti.decSort`, permutation invariance, nonnegativity,
   monotonicity, subset-sum domination, attainment on a $k$-element subset, and bridge to
   `PaperLib.Optimization.orderedWeightedSum` and `PaperLib.Optimization.kCentrumWeights`.
2. **Ordered-median pairwise-difference identities**: exact representation of the upper-triangular
   pairwise difference sum $\sum_{i < k} |u_i - u_k|$ with weights $m - 2(k + 1) + 1$ on full
   tuples (`PaperLib.Optimization.sum_lt_abs_sub_eq_orderedMedian`) and zero-padded subset fibers
   (`PaperLib.Optimization.sum_lt_abs_sub_filter_eq_orderedMedian`).
3. **$k$-sum summation-by-parts identities**: truncated and full $k$-sum identities rewriting the
   ordered-median functional on a zero-padded fiber
   (`PaperLib.Optimization.orderedMedian_eq_truncated_kSum`,
   `PaperLib.Optimization.orderedMedian_eq_full_kSum`,
   `PaperLib.Optimization.sum_lt_abs_sub_filter_eq_full_kSum`).
4. **Linear programming dualities for $k$-sums**: weak and strong duality (`IsLeast` and `sInf`)
   for both the Ogryczak–Tamir LP (`PaperLib.Optimization.IsOgryczakTamirFeasible`,
   `PaperLib.Optimization.ogryczakTamirObj`, `PaperLib.Optimization.isLeast_ogryczakTamir`) and
   the bipartite $k$-sum LP with upper-triangular constraints $\ell \le k$
   (`PaperLib.Optimization.IsBipartiteKSumFeasible`, `PaperLib.Optimization.bipartiteKSumObj`,
   `PaperLib.Optimization.isLeast_bipartiteKSum`), plus the unrestricted-index characterization
   (`PaperLib.Optimization.isLeast_bipartiteKSum_unrestricted`).

## Main definitions

- `PaperLib.Optimization.kSum`: sum of the `k` largest coordinates of `v : Fin n → ℝ`.
- `PaperLib.Optimization.IsOgryczakTamirFeasible`, `PaperLib.Optimization.ogryczakTamirObj`,
  `PaperLib.Optimization.ogryczakTamirOptWitness`: feasibility, objective, and optimal witness
  for the Ogryczak–Tamir $k$-sum linear program.
- `PaperLib.Optimization.IsBipartiteKSumFeasible`, `PaperLib.Optimization.bipartiteKSumObj`,
  `PaperLib.Optimization.bipartiteKSumOptWitness`: feasibility, objective, and optimal witness
  for the bipartite $(k + 1)$-sum linear program.

## Main results

- `PaperLib.Optimization.kSum_zero`, `PaperLib.Optimization.kSum_of_le`,
  `PaperLib.Optimization.kSum_succ`, `PaperLib.Optimization.kSum_comp_perm`,
  `PaperLib.Optimization.kSum_nonneg`, `PaperLib.Optimization.kSum_mono`,
  `PaperLib.Optimization.sum_le_kSum`, `PaperLib.Optimization.exists_finset_card_sum_eq_kSum`:
  algebraic properties and subset-sum characterization of `PaperLib.Optimization.kSum`.
- `PaperLib.Optimization.kSum_eq_orderedMedian`,
  `PaperLib.Optimization.sum_lt_abs_sub_eq_optimization_orderedMedian`: bridge identities
  relating `PaperLib.Optimization.kSum` and pairwise absolute differences to
  `Optimization.orderedMedian`.
- `PaperLib.Optimization.sum_lt_abs_sub_eq_orderedMedian`,
  `PaperLib.Optimization.sum_lt_abs_sub_filter_eq_orderedMedian`,
  `PaperLib.Optimization.orderedMedian_eq_truncated_kSum`,
  `PaperLib.Optimization.orderedMedian_eq_full_kSum`,
  `PaperLib.Optimization.sum_lt_abs_sub_filter_eq_full_kSum`: pairwise-difference and
  summation-by-parts $k$-sum identities on full and zero-padded tuples.
- `PaperLib.Optimization.isLeast_ogryczakTamir`,
  `PaperLib.Optimization.csInf_ogryczakTamir_eq_kSum`,
  `PaperLib.Optimization.isLeast_bipartiteKSum`,
  `PaperLib.Optimization.csInf_bipartiteKSum_eq_kSum`,
  `PaperLib.Optimization.isLeast_bipartiteKSum_unrestricted`: strong linear programming dualities
  and the unrestricted-index collapse theorem.

## References

- D. G. Luenberger and Y. Ye, *Linear and Nonlinear Programming*, 3rd ed., Springer, 2008,
  `doi:10.1007/978-0-387-74503-9`.
- R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series, Princeton University Press,
  1970, `doi:10.1515/9781400873173`.
- B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, Springer, 2012,
  `doi:10.1007/978-3-642-24488-9`.
- J. Puerto and A. Tamir, *Locating tree-shaped facilities using the ordered median objective*,
  Mathematical Programming **102** (2005), no. 2, 313–338, `doi:10.1007/s10107-004-0547-2`.
- J. Puerto, A. M. Rodríguez-Chía, and A. Tamir, *Minimax regret single-facility ordered median
  location problems on networks*, INFORMS Journal on Computing **21** (2009), no. 1, 77–87,
  `doi:10.1287/ijoc.1080.0280`.
-/

public section

open Optimization (orderedMedian orderedMedian_def)

namespace PaperLib.Optimization

open Finset Function

/-! ### 1. The $k$-sum functional $S_k(v)$ -/

section KSumBasic

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    #(s.filter p) + #(s.filter fun x ↦ ¬ p x) = #s := by
  simpa using sum_filter_add_sum_filter_not s p (fun _ ↦ (1 : ℕ))

private lemma card_finset_le {n : ℕ} (S : Finset (Fin n)) : S.card ≤ n := by
  simpa using S.card_le_univ

private lemma card_filter_val_lt {n k : ℕ} (hk : k ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k) = k := by
  have hmap : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k) =
      Finset.univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hmap, card_map, card_fin]

private lemma decSort_nonneg {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (j : Fin n) :
    0 ≤ TauCeti.decSort v j := by
  rw [TauCeti.decSort_eq_comp_sortDesc]
  exact hv _

/-- The `k`-sum functional $S_k(v) = \sum_{\ell=1}^k v_{(\ell)}$, summing the `k` largest
coordinates of `v : Fin n → ℝ` (and summing all coordinates when `n ≤ k`). -/
noncomputable def kSum {n : ℕ} (k : ℕ) (v : Fin n → ℝ) : ℝ :=
  TauCeti.prefixSum k (TauCeti.decSort v)

/-- Defining unfolding of `kSum` in terms of `TauCeti.prefixSum` and `TauCeti.decSort`. -/
theorem kSum_def {n : ℕ} (k : ℕ) (v : Fin n → ℝ) :
    kSum k v = TauCeti.prefixSum k (TauCeti.decSort v) := by
  rw [kSum]

/-- At `k = 0`, the `0`-sum `kSum 0 v` vanishes. -/
@[simp, grind =]
theorem kSum_zero {n : ℕ} (v : Fin n → ℝ) : kSum 0 v = 0 := by
  rw [kSum_def, TauCeti.prefixSum_zero]

/-- When `n ≤ k`, `kSum k v` equals the total sum $\sum_i v_i$. -/
theorem kSum_of_le {n k : ℕ} (hk : n ≤ k) (v : Fin n → ℝ) :
    kSum k v = ∑ i : Fin n, v i := by
  rw [kSum_def, TauCeti.prefixSum_of_le hk, TauCeti.sum_decSort]

/-- Step recurrence for `kSum`: for `k < n`, adding one more coordinate adds the `(k + 1)`-th
largest entry `TauCeti.decSort v ⟨k, hk⟩`. -/
theorem kSum_succ {n k : ℕ} (hk : k < n) (v : Fin n → ℝ) :
    kSum (k + 1) v = kSum k v + TauCeti.decSort v ⟨k, hk⟩ := by
  rw [kSum_def, kSum_def, TauCeti.prefixSum_succ hk]

/-- Permutation invariance of `kSum`: composing `v` with a permutation preserves `kSum k v`. -/
@[simp, grind =]
theorem kSum_comp_perm {n : ℕ} (k : ℕ) (v : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    kSum k (v ∘ σ) = kSum k v := by
  rw [kSum_def, kSum_def, TauCeti.decSort_comp_perm]

/-- For a coordinatewise nonnegative tuple `v`, every `k`-sum `kSum k v` is nonnegative. -/
theorem kSum_nonneg {n : ℕ} {k : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) :
    0 ≤ kSum k v := by
  rw [kSum_def, TauCeti.prefixSum_def]
  exact Finset.sum_nonneg fun j _ ↦ decSort_nonneg hv j

/-- Coordinatewise monotonicity of the `k`-sum functional: if `u ≤ v`, then
`kSum k u ≤ kSum k v`. -/
theorem kSum_mono {n : ℕ} (k : ℕ) {u v : Fin n → ℝ} (h : u ≤ v) :
    kSum k u ≤ kSum k v := by
  rw [kSum_def, kSum_def]
  exact TauCeti.prefixSum_mono k (TauCeti.decSort_mono h)

/-- The sum of `v` over any subset `s` is at most the `s.card`-sum `kSum s.card v`. -/
theorem sum_le_kSum {n : ℕ} (v : Fin n → ℝ) (s : Finset (Fin n)) :
    ∑ i ∈ s, v i ≤ kSum s.card v := by
  rw [kSum_def]
  exact TauCeti.sum_le_prefixSum_decSort v s

/-- For `k ≤ n`, `kSum k v` is attained as the sum of `v` over a `k`-element subset of `Fin n`. -/
theorem exists_finset_card_sum_eq_kSum {n k : ℕ} (hk : k ≤ n) (v : Fin n → ℝ) :
    ∃ s : Finset (Fin n), s.card = k ∧ ∑ i ∈ s, v i = kSum k v := by
  refine ⟨(Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k).map (Tuple.sortDesc v).toEmbedding,
    by rw [card_map, card_filter_val_lt hk], ?_⟩
  rw [kSum_def, TauCeti.prefixSum_def, sum_map]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.decSort_eq_comp_sortDesc]
  rfl

end KSumBasic

/-! ### 2. Ordered-median pairwise-difference identities -/

section PairwiseOrderedMedian

private lemma two_mul_sum_lt_abs_sub_eq_sum_product {ι : Type*} [LinearOrder ι] (S : Finset ι)
    (f : ι → ℝ) :
    2 * ∑ i ∈ S, ∑ k ∈ S.filter (fun k ↦ i < k), |f i - f k| =
      ∑ i ∈ S, ∑ k ∈ S, |f i - f k| := by
  have hsplit : ∀ i ∈ S,
      ∑ k ∈ S, |f i - f k| =
        (∑ k ∈ S.filter (fun k ↦ i < k), |f i - f k|) +
          ∑ k ∈ S.filter (fun k ↦ k < i), |f i - f k| := by
    intro i _
    rw [← sum_filter_add_sum_filter_not S (fun k ↦ i < k)]
    congr 1
    refine (sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)).symm
    · simp only [mem_filter] at hk ⊢
      exact ⟨hk.1, not_lt.mpr hk.2.le⟩
    · simp only [mem_filter, not_lt] at hk hnot
      have heq : k = i := le_antisymm hk.2 (not_lt.mp fun hlt ↦ hnot ⟨hk.1, hlt⟩)
      simp [heq]
  have hswap :
      ∑ i ∈ S, ∑ k ∈ S.filter (fun k ↦ k < i), |f i - f k| =
        ∑ i ∈ S, ∑ k ∈ S.filter (fun k ↦ i < k), |f i - f k| := by
    simp only [sum_filter]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · exact abs_sub_comm (f k) (f i)
    · rfl
  calc
    2 * ∑ i ∈ S, ∑ k ∈ S.filter (fun k ↦ i < k), |f i - f k|
      = (∑ i ∈ S, ∑ k ∈ S.filter (fun k ↦ i < k), |f i - f k|) +
          ∑ i ∈ S, ∑ k ∈ S.filter (fun k ↦ k < i), |f i - f k| := by
        rw [hswap]; ring
    _ = ∑ i ∈ S, ((∑ k ∈ S.filter (fun k ↦ i < k), |f i - f k|) +
          ∑ k ∈ S.filter (fun k ↦ k < i), |f i - f k|) := sum_add_distrib.symm
    _ = ∑ i ∈ S, ∑ k ∈ S, |f i - f k| :=
        sum_congr rfl fun i hi ↦ (hsplit i hi).symm

private lemma card_filter_gt {m : ℕ} (i : Fin m) :
    #(Finset.univ.filter fun k : Fin m ↦ i < k) = m - ((i : ℕ) + 1) := by
  have hpart := card_filter_add_card_filter_not (Finset.univ : Finset (Fin m))
    (fun k : Fin m ↦ (k : ℕ) < (i : ℕ) + 1)
  rw [card_filter_val_lt (Nat.succ_le_of_lt i.isLt), card_fin] at hpart
  have heq : (Finset.univ.filter fun k : Fin m ↦ ¬ (k : ℕ) < (i : ℕ) + 1) =
      Finset.univ.filter (fun k : Fin m ↦ i < k) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, Fin.lt_def]
    omega
  rw [heq] at hpart
  omega

/-- Ordered-median representation of pairwise absolute differences on a full tuple `u : Fin m → ℝ`:
$\sum_{i < k} |u_i - u_k| = \sum_{k=0}^{m-1} (m - 2(k+1) + 1) u_{(k+1)}$. -/
theorem sum_lt_abs_sub_eq_orderedMedian {m : ℕ} (u : Fin m → ℝ) :
    ∑ i : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i < k), |u i - u k| =
      ∑ k : Fin m, ((m : ℝ) - 2 * ((k : ℕ) + 1 : ℝ) + 1) * TauCeti.decSort u k := by
  set d := TauCeti.decSort u
  have hperm :
      ∑ i : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i < k), |u i - u k| =
        ∑ i : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i < k), |d i - d k| := by
    have h1 := two_mul_sum_lt_abs_sub_eq_sum_product Finset.univ u
    have h2 := two_mul_sum_lt_abs_sub_eq_sum_product Finset.univ d
    have hprod : ∑ i : Fin m, ∑ k : Fin m, |d i - d k| =
        ∑ i : Fin m, ∑ k : Fin m, |u i - u k| := by
      have hd : d = u ∘ Tuple.sortDesc u := TauCeti.decSort_eq_comp_sortDesc u
      rw [hd]
      simp only [Function.comp_apply]
      rw [Equiv.sum_comp (Tuple.sortDesc u) (fun i ↦ ∑ k : Fin m, |u i - u (Tuple.sortDesc u k)|)]
      exact sum_congr rfl fun i _ ↦ Equiv.sum_comp (Tuple.sortDesc u) (fun k ↦ |u i - u k|)
    linarith
  rw [hperm]
  have hant : Antitone d := TauCeti.decSort_antitone u
  have habs :
      ∑ i : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i < k), |d i - d k| =
        ∑ i : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i < k), (d i - d k) :=
    sum_congr rfl fun i _ ↦ sum_congr rfl fun k hk ↦ by
      have hik : i < k := (mem_filter.mp hk).2
      exact abs_of_nonneg (sub_nonneg.mpr (hant hik.le))
  rw [habs]
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hleft :
      ∑ i : Fin m, (#(Finset.univ.filter fun k : Fin m ↦ i < k) : ℝ) * d i =
        ∑ k : Fin m, ((m : ℝ) - ((k : ℕ) + 1 : ℝ)) * d k := by
    refine sum_congr rfl fun k _ ↦ ?_
    have hk_le : (k : ℕ) + 1 ≤ m := k.isLt
    rw [card_filter_gt k, Nat.cast_sub hk_le, Nat.cast_add, Nat.cast_one]
  have hright :
      ∑ i : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i < k), d k =
        ∑ k : Fin m, ((k : ℕ) : ℝ) * d k := by
    simp only [sum_filter]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hlt : (Finset.univ.filter fun i : Fin m ↦ i < k) =
        Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < (k : ℕ)) := by
      ext i; simp
    rw [hlt, card_filter_val_lt k.isLt.le]
  rw [hleft, hright, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  ring

/-- If `v : Fin n → ℝ` is nonnegative on `S` and vanishes outside `S`, then all coordinates of
`TauCeti.decSort v` from index `S.card` onward vanish. -/
theorem decSort_eq_zero_of_card_le {n : ℕ} {S : Finset (Fin n)} {v : Fin n → ℝ}
    (hv : ∀ i ∈ S, 0 ≤ v i) (hzero : ∀ i, i ∉ S → v i = 0)
    (k : Fin n) (hk : S.card ≤ (k : ℕ)) :
    TauCeti.decSort v k = 0 := by
  have hv_all : ∀ i, 0 ≤ v i := fun i ↦
    if hi : i ∈ S then hv i hi else by rw [hzero i hi]
  have hnonneg : 0 ≤ TauCeti.decSort v k := decSort_nonneg hv_all k
  by_contra hne
  have hpos : 0 < TauCeti.decSort v k := lt_of_le_of_ne hnonneg (Ne.symm hne)
  set T : Finset (Fin n) := (Finset.Iic k).map (Tuple.sortDesc v).toEmbedding
  have hT_sub : T ⊆ S := by
    intro i hi
    rcases mem_map.mp hi with ⟨j, hj, rfl⟩
    by_contra hiS
    have hzj : TauCeti.decSort v j = 0 := by
      rw [TauCeti.decSort_eq_comp_sortDesc]
      exact hzero _ hiS
    have hge : TauCeti.decSort v k ≤ TauCeti.decSort v j :=
      TauCeti.decSort_antitone v (mem_Iic.mp hj)
    linarith
  have hT_card : T.card = (k : ℕ) + 1 := by
    rw [card_map, Fin.card_Iic]
  have hle : T.card ≤ S.card := card_le_card hT_sub
  omega

/-- If `v : Fin n → ℝ` is nonnegative on `S` and vanishes outside `S`, then for every `k ≥ S.card`,
`kSum k v` equals the total sum $\sum_i v_i$. -/
theorem kSum_eq_sum_of_card_le {n : ℕ} {S : Finset (Fin n)} {v : Fin n → ℝ}
    (hv : ∀ i ∈ S, 0 ≤ v i) (hzero : ∀ i, i ∉ S → v i = 0)
    {k : ℕ} (hk : S.card ≤ k) :
    kSum k v = ∑ i : Fin n, v i := by
  rw [kSum_def, TauCeti.prefixSum_def, ← TauCeti.sum_decSort v]
  refine sum_subset (filter_subset _ _) fun j _ hj ↦ ?_
  have hjk : k ≤ (j : ℕ) := by
    simpa only [mem_filter, mem_univ, true_and, not_lt] using hj
  exact decSort_eq_zero_of_card_le hv hzero j (hk.trans hjk)

private lemma decSort_eq_zeroPad {n : ℕ} {S : Finset (Fin n)} {v : Fin n → ℝ}
    (hv : ∀ i ∈ S, 0 ≤ v i) (hzero : ∀ i, i ∉ S → v i = 0) :
    TauCeti.decSort v = fun k : Fin n ↦
      if hk : (k : ℕ) < S.card then
        TauCeti.decSort (fun a : Fin S.card ↦ v (S.equivFin.symm a)) ⟨k, hk⟩
      else 0 := by
  classical
  set e : Fin S.card ≃ S := S.equivFin.symm
  set u : Fin S.card → ℝ := fun a ↦ v (e a)
  set w : Fin n → ℝ := fun k ↦ if hk : (k : ℕ) < S.card then TauCeti.decSort u ⟨k, hk⟩ else 0
  have hm : S.card ≤ n := card_finset_le S
  have hu_nonneg : ∀ a : Fin S.card, 0 ≤ u a := fun a ↦ hv (e a) (e a).2
  have hw_anti : Antitone w := by
    intro j k hjk
    simp only [w]
    split_ifs with hk hj hj
    · exact TauCeti.decSort_antitone u (Fin.le_def.mpr (Fin.le_def.mp hjk))
    · exfalso; exact hj (lt_of_le_of_lt (Fin.le_def.mp hjk) hk)
    · exact decSort_nonneg hu_nonneg ⟨j, hj⟩
    · exact le_rfl
  refine Antitone.eq_of_card_filter_eq (TauCeti.decSort_antitone v) hw_anti fun c ↦ ?_
  have hleft_perm : #{k : Fin n | TauCeti.decSort v k = c} = #{i : Fin n | v i = c} :=
    card_equiv (Tuple.sortDesc v) fun k ↦ by simp [TauCeti.decSort_eq_comp_sortDesc]
  have hleft_split :
      #{i : Fin n | v i = c} =
        #(S.filter fun i ↦ v i = c) + #(Sᶜ.filter fun i ↦ v i = c) := by
    have h := card_filter_add_card_filter_not
      (Finset.univ.filter fun i : Fin n ↦ v i = c) (fun i ↦ i ∈ S)
    have h1 : ((Finset.univ.filter fun i : Fin n ↦ v i = c).filter fun i ↦ i ∈ S) =
        S.filter fun i ↦ v i = c := by ext i; simp [and_comm]
    have h2 : ((Finset.univ.filter fun i : Fin n ↦ v i = c).filter fun i ↦ i ∉ S) =
        Sᶜ.filter fun i ↦ v i = c := by ext i; simp [and_comm]
    rw [h1, h2] at h
    exact h.symm
  have hS_card : #(S.filter fun i ↦ v i = c) = #{a : Fin S.card | TauCeti.decSort u a = c} := by
    have he1 : #{a : Fin S.card | u a = c} = #(S.filter fun i ↦ v i = c) := by
      refine card_bij (fun a _ ↦ (e a : Fin n))
        (fun a ha ↦ by simp only [mem_filter] at ha ⊢; exact ⟨(e a).2, ha.2⟩)
        (fun a₁ _ a₂ _ h ↦ e.injective (Subtype.ext h))
        (fun i hi ↦ ?_)
      rcases mem_filter.mp hi with ⟨hiS, hic⟩
      refine ⟨e.symm ⟨i, hiS⟩, ?_, by simp⟩
      simp [u, hic]
    have he2 : #{a : Fin S.card | TauCeti.decSort u a = c} = #{a : Fin S.card | u a = c} :=
      card_equiv (Tuple.sortDesc u) fun a ↦ by simp [TauCeti.decSort_eq_comp_sortDesc]
    rw [he2, he1]
  have hSc_card : #(Sᶜ.filter fun i ↦ v i = c) = if 0 = c then n - S.card else 0 := by
    have hcongr : Sᶜ.filter (fun i ↦ v i = c) = Sᶜ.filter (fun _ ↦ (0 : ℝ) = c) := by
      refine filter_congr fun i hi ↦ ?_
      rw [hzero i (mem_compl.mp hi)]
    rw [hcongr]
    split_ifs with hc
    · rw [filter_true_of_mem fun _ _ ↦ hc, card_compl, Fintype.card_fin]
    · rw [filter_false_of_mem fun _ _ ↦ hc, card_empty]
  have hright_split :
      #{k : Fin n | w k = c} =
        #((Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < S.card).filter fun k ↦ w k = c) +
          #((Finset.univ.filter fun k : Fin n ↦ ¬ (k : ℕ) < S.card).filter fun k ↦ w k = c) := by
    have h := card_filter_add_card_filter_not
      (Finset.univ.filter fun k : Fin n ↦ w k = c) (fun k : Fin n ↦ (k : ℕ) < S.card)
    have h1 : ((Finset.univ.filter fun k : Fin n ↦ w k = c).filter
        fun k : Fin n ↦ (k : ℕ) < S.card) =
        (Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < S.card).filter fun k ↦ w k = c := by
      ext k; simp [and_comm]
    have h2 : ((Finset.univ.filter fun k : Fin n ↦ w k = c).filter
        fun k : Fin n ↦ ¬ (k : ℕ) < S.card) =
        (Finset.univ.filter fun k : Fin n ↦ ¬ (k : ℕ) < S.card).filter fun k ↦ w k = c := by
      ext k; simp [and_comm]
    rw [h1, h2] at h
    exact h.symm
  have hw_lt :
      #((Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < S.card).filter fun k ↦ w k = c) =
        #{a : Fin S.card | TauCeti.decSort u a = c} := by
    refine (card_bij (fun (a : Fin S.card) _ ↦ Fin.castLE hm a)
      (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ (Fin.castLEEmb hm).injective h)
      (fun k hk ↦ ?_)).symm
    · simp only [mem_filter, mem_univ, true_and] at ha ⊢
      refine ⟨a.isLt, ?_⟩
      simpa [w, a.isLt] using ha
    · simp only [mem_filter, mem_univ, true_and] at hk
      refine ⟨⟨k, hk.1⟩, ?_, rfl⟩
      simpa [w, hk.1] using hk.2
  have hw_ge :
      #((Finset.univ.filter fun k : Fin n ↦ ¬ (k : ℕ) < S.card).filter fun k ↦ w k = c) =
        if 0 = c then n - S.card else 0 := by
    have hcongr :
        ((Finset.univ.filter fun k : Fin n ↦ ¬ (k : ℕ) < S.card).filter fun k ↦ w k = c) =
          (Finset.univ.filter fun k : Fin n ↦ ¬ (k : ℕ) < S.card).filter fun _ ↦ (0 : ℝ) = c := by
      refine filter_congr fun k hk ↦ ?_
      have hnk : ¬ (k : ℕ) < S.card := (mem_filter.mp hk).2
      simp [w, hnk]
    rw [hcongr]
    split_ifs with hc
    · rw [filter_true_of_mem fun _ _ ↦ hc]
      have hpart := card_filter_add_card_filter_not
        (Finset.univ : Finset (Fin n)) (fun k : Fin n ↦ (k : ℕ) < S.card)
      rw [card_filter_val_lt hm, card_fin] at hpart
      omega
    · rw [filter_false_of_mem fun _ _ ↦ hc, card_empty]
  rw [hleft_perm, hleft_split, hS_card, hSc_card, hright_split, hw_lt, hw_ge]

/-- Zero-padded fiber ordered-median identity: if `v : Fin n → ℝ` is nonnegative on `S` and
vanishes outside `S`, then the pairwise absolute differences within `S` equal the full `Fin n`
ordered-median sum with weights $|S| - 2(k+1) + 1$. -/
theorem sum_lt_abs_sub_filter_eq_orderedMedian {n : ℕ} {S : Finset (Fin n)} {v : Fin n → ℝ}
    (hv : ∀ i ∈ S, 0 ≤ v i) (hzero : ∀ i, i ∉ S → v i = 0) :
    ∑ i ∈ S, ∑ k ∈ S.filter (fun k ↦ i < k), |v i - v k| =
      ∑ k : Fin n, ((S.card : ℝ) - 2 * ((k : ℕ) + 1 : ℝ) + 1) * TauCeti.decSort v k := by
  set e : Fin S.card ≃ S := S.equivFin.symm
  set u : Fin S.card → ℝ := fun a ↦ v (e a)
  have hm : S.card ≤ n := card_finset_le S
  have hlhs :
      ∑ i ∈ S, ∑ k ∈ S.filter (fun k ↦ i < k), |v i - v k| =
        ∑ a : Fin S.card, ∑ b ∈ Finset.univ.filter (fun b : Fin S.card ↦ a < b), |u a - u b| := by
    have h1 := two_mul_sum_lt_abs_sub_eq_sum_product S v
    have h2 := two_mul_sum_lt_abs_sub_eq_sum_product Finset.univ u
    have hprod : ∑ i ∈ S, ∑ k ∈ S, |v i - v k| =
        ∑ a : Fin S.card, ∑ b : Fin S.card, |u a - u b| := by
      rw [← sum_attach S]
      conv_lhs =>
        arg 2; ext x
        rw [← sum_attach S]
      simp only [attach_eq_univ]
      rw [← Equiv.sum_comp e (fun x : S ↦ ∑ y : S, |v x - v y|)]
      exact sum_congr rfl fun a _ ↦
        (Equiv.sum_comp e (fun y : S ↦ |v (e a) - v y|)).symm
    linarith
  rw [hlhs, sum_lt_abs_sub_eq_orderedMedian u]
  have hpad := decSort_eq_zeroPad hv hzero
  rw [← sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ (k : ℕ) < S.card)
    (fun k : Fin n ↦ ((S.card : ℝ) - 2 * ((k : ℕ) + 1 : ℝ) + 1) * TauCeti.decSort v k)]
  have htail :
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ (k : ℕ) < S.card),
          ((S.card : ℝ) - 2 * ((k : ℕ) + 1 : ℝ) + 1) * TauCeti.decSort v k = 0 := by
    refine sum_eq_zero fun k hk ↦ ?_
    have hge : S.card ≤ (k : ℕ) := not_lt.mp (mem_filter.mp hk).2
    rw [decSort_eq_zero_of_card_le hv hzero k hge, mul_zero]
  rw [htail, add_zero]
  have hmap : (Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < S.card) =
      Finset.univ.map (Fin.castLEEmb hm) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hk ↦ ⟨⟨k, hk⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩
  rw [hmap, sum_map]
  refine sum_congr rfl fun a _ ↦ ?_
  have hval : TauCeti.decSort v (Fin.castLE hm a) = TauCeti.decSort u a := by
    have hk := congr_fun hpad (Fin.castLE hm a)
    simpa [u, e, a.isLt] using hk
  simp only [Fin.castLEEmb_apply, Fin.val_castLE, hval]

/-- Bridge theorem identifying `kSum k v` for `k ≤ n` with `Optimization.orderedMedian`
evaluated at the `k`-centrum weight vector `PaperLib.Optimization.kCentrumWeights n k`. -/
theorem kSum_eq_orderedMedian {n k : ℕ} (hk : k ≤ n) (v : Fin n → ℝ) :
    kSum k v = orderedMedian (kCentrumWeights n k) v := by
  rw [kSum_def, TauCeti.prefixSum_def, sum_filter, orderedMedian_def]
  have hrev :
      ∑ j : Fin n, (if (j : ℕ) < k then TauCeti.decSort v j else 0) =
        ∑ ℓ : Fin n, (if (ℓ.rev : ℕ) < k then TauCeti.decSort v ℓ.rev else 0) :=
    (Equiv.sum_comp Fin.revPerm
      (fun j : Fin n ↦ if (j : ℕ) < k then TauCeti.decSort v j else 0)).symm
  rw [hrev]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  have hdec : TauCeti.decSort v ℓ.rev = v (Tuple.sort v ℓ) := by
    rw [TauCeti.decSort_eq_incSort_rev, Function.comp_apply, Fin.rev_rev, TauCeti.incSort_def,
      Function.comp_apply]
  have hcond : ((ℓ.rev : ℕ) < k) ↔ (n - k ≤ (ℓ : ℕ)) := by
    have hlt : (ℓ : ℕ) < n := ℓ.isLt
    rw [Fin.val_rev]
    omega
  rw [hdec, kCentrumWeights_apply]
  by_cases h : n - k ≤ (ℓ : ℕ)
  · have h' : (ℓ.rev : ℕ) < k := hcond.mpr h
    simp only [h, h', ↓reduceIte, one_mul]
  · have h' : ¬ (ℓ.rev : ℕ) < k := fun hlt ↦ h (hcond.mp hlt)
    simp only [h, h', ↓reduceIte, zero_mul]

/-- Bridge theorem expressing the pairwise absolute-difference identity
`sum_lt_abs_sub_eq_orderedMedian` in terms of `Optimization.orderedMedian`. -/
theorem sum_lt_abs_sub_eq_optimization_orderedMedian {m : ℕ} (u : Fin m → ℝ) :
    ∑ i : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i < k), |u i - u k| =
      orderedMedian (fun k : Fin m ↦ 2 * ((k : ℕ) + 1 : ℝ) - (m : ℝ) - 1) u := by
  rw [sum_lt_abs_sub_eq_orderedMedian u, orderedMedian_def]
  have hrev :
      ∑ j : Fin m, ((m : ℝ) - 2 * ((j : ℕ) + 1 : ℝ) + 1) * TauCeti.decSort u j =
        ∑ k : Fin m, ((m : ℝ) - 2 * ((k.rev : ℕ) + 1 : ℝ) + 1) * TauCeti.decSort u k.rev :=
    (Equiv.sum_comp Fin.revPerm
      (fun j : Fin m ↦ ((m : ℝ) - 2 * ((j : ℕ) + 1 : ℝ) + 1) * TauCeti.decSort u j)).symm
  rw [hrev]
  refine sum_congr rfl fun k _ ↦ ?_
  have hdec : TauCeti.decSort u k.rev = u (Tuple.sort u k) := by
    rw [TauCeti.decSort_eq_incSort_rev, Function.comp_apply, Fin.rev_rev, TauCeti.incSort_def,
      Function.comp_apply]
  have hk_lt : (k : ℕ) + 1 ≤ m := k.isLt
  have hval : ((k.rev : ℕ) : ℝ) = (m : ℝ) - 1 - (k : ℝ) := by
    rw [Fin.val_rev, Nat.cast_sub hk_lt, Nat.cast_add, Nat.cast_one]
    ring
  rw [hdec, hval]
  ring

end PairwiseOrderedMedian

section KSumReformulation

private lemma card_filter_Ico_fin {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    #(Finset.univ.filter fun k : Fin n ↦ a ≤ (k : ℕ) ∧ (k : ℕ) < b) = b - a := by
  have hpart := card_filter_add_card_filter_not
    (Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < b) (fun k : Fin n ↦ (k : ℕ) < a)
  have h1 : ((Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < b).filter
      fun k : Fin n ↦ (k : ℕ) < a) =
      Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < a := by
    ext k; simp only [mem_filter, mem_univ, true_and]; omega
  have h2 : ((Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < b).filter
      fun k : Fin n ↦ ¬ (k : ℕ) < a) =
      Finset.univ.filter fun k : Fin n ↦ a ≤ (k : ℕ) ∧ (k : ℕ) < b := by
    ext k; simp only [mem_filter, mem_univ, true_and]; omega
  rw [h1, h2, card_filter_val_lt hbn, card_filter_val_lt (hab.trans hbn)] at hpart
  omega

/-- Truncated `k`-sum reformulation of the ordered-median sum on a zero-padded fiber `S`:
$\sum_{k=0}^{n-1} (|S| - 2(k+1) + 1) v_{(k+1)} =
2 \sum_{k+1 < |S|} S_{k+1}(v) + (1 - |S|) \sum_i v_i$. -/
theorem orderedMedian_eq_truncated_kSum {n : ℕ} {S : Finset (Fin n)} {v : Fin n → ℝ}
    (hv : ∀ i ∈ S, 0 ≤ v i) (hzero : ∀ i, i ∉ S → v i = 0) :
    ∑ k : Fin n, ((S.card : ℝ) - 2 * ((k : ℕ) + 1 : ℝ) + 1) * TauCeti.decSort v k =
      2 * ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) + 1 < S.card),
            kSum ((k : ℕ) + 1) v +
        (1 - (S.card : ℝ)) * ∑ i : Fin n, v i := by
  set m := S.card
  set d := TauCeti.decSort v
  have hm : m ≤ n := card_finset_le S
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · have hd0 : ∀ k : Fin n, d k = 0 := fun k ↦
      decSort_eq_zero_of_card_le hv hzero k (by omega)
    have hv0 : ∑ i : Fin n, v i = 0 := by
      rw [← TauCeti.sum_decSort v]
      exact sum_eq_zero fun k _ ↦ hd0 k
    have hfilt0 : (Finset.univ.filter fun k : Fin n ↦ (k : ℕ) + 1 < m) = ∅ := by
      ext k; simp [hm0]
    rw [hfilt0, sum_empty, hv0, sum_eq_zero fun k _ ↦ by rw [hd0 k, mul_zero]]
    ring
  · have hlhs :
        ∑ ℓ : Fin n, ((m : ℝ) - 2 * ((ℓ : ℕ) + 1 : ℝ) + 1) * d ℓ =
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ (ℓ : ℕ) < m),
            ((m : ℝ) - 2 * ((ℓ : ℕ) + 1 : ℝ) + 1) * d ℓ := by
      refine (sum_subset (filter_subset _ _) fun ℓ _ hℓ ↦ ?_).symm
      have hge : m ≤ (ℓ : ℕ) := by simpa using hℓ
      have hz : d ℓ = 0 := decSort_eq_zero_of_card_le hv hzero ℓ hge
      rw [hz, mul_zero]
    have hsumv :
        ∑ i : Fin n, v i =
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ (ℓ : ℕ) < m), d ℓ := by
      rw [← TauCeti.sum_decSort v]
      refine (sum_subset (filter_subset _ _) fun ℓ _ hℓ ↦ ?_).symm
      have hge : m ≤ (ℓ : ℕ) := by simpa using hℓ
      exact decSort_eq_zero_of_card_le hv hzero ℓ hge
    have htrunc :
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) + 1 < m), kSum ((k : ℕ) + 1) v =
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ (ℓ : ℕ) < m),
            (((m - 1 : ℕ) : ℝ) - ((ℓ : ℕ) : ℝ)) * d ℓ := by
      simp_rw [kSum_def, TauCeti.prefixSum_def]
      have hswap :
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) + 1 < m),
              ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ (ℓ : ℕ) < (k : ℕ) + 1), d ℓ =
            ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ (ℓ : ℕ) < m),
              ∑ _k ∈ Finset.univ.filter (fun k : Fin n ↦ (ℓ : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < m - 1),
                d ℓ := by
        have hpull (p : Prop) [Decidable p] (f : Fin n → ℝ) :
            (if p then ∑ x : Fin n, f x else 0) = ∑ x : Fin n, if p then f x else 0 := by
          split_ifs <;> simp
        have hite (p q : Prop) [Decidable p] [Decidable q] (x : ℝ) :
            (if p then if q then x else 0 else 0) = if p ∧ q then x else 0 := by
          by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
        simp only [sum_filter, hpull]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun ℓ _ ↦ sum_congr rfl fun k _ ↦ ?_
        rw [hite, hite]
        exact if_congr (by omega) rfl rfl
      rw [hswap]
      refine sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓm : (ℓ : ℕ) < m := (mem_filter.mp hℓ).2
      have hle : (ℓ : ℕ) ≤ m - 1 := by omega
      rw [sum_const, nsmul_eq_mul, card_filter_Ico_fin hle (by omega), Nat.cast_sub hle]
    rw [hlhs, htrunc, hsumv, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun ℓ _ ↦ ?_
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hmpos, Nat.cast_one]
    rw [hm1]
    ring

/-- Full `k`-sum reformulation of the ordered-median sum on a zero-padded fiber `S`:
$\sum_{k=0}^{n-1} (|S| - 2(k+1) + 1) v_{(k+1)} =
2 \sum_{k=0}^{n-1} S_{k+1}(v) - (2n + 1 - |S|) \sum_i v_i$. -/
theorem orderedMedian_eq_full_kSum {n : ℕ} {S : Finset (Fin n)} {v : Fin n → ℝ}
    (hv : ∀ i ∈ S, 0 ≤ v i) (hzero : ∀ i, i ∉ S → v i = 0) :
    ∑ k : Fin n, ((S.card : ℝ) - 2 * ((k : ℕ) + 1 : ℝ) + 1) * TauCeti.decSort v k =
      2 * ∑ k : Fin n, kSum ((k : ℕ) + 1) v -
        (2 * (n : ℝ) + 1 - (S.card : ℝ)) * ∑ i : Fin n, v i := by
  rw [orderedMedian_eq_truncated_kSum hv hzero]
  rcases Nat.eq_zero_or_pos S.card with hm0 | hmpos
  · have hv0 : ∑ i : Fin n, v i = 0 := by
      rw [← TauCeti.sum_decSort v]
      exact sum_eq_zero fun k _ ↦ decSort_eq_zero_of_card_le hv hzero k (hm0 ▸ Nat.zero_le _)
    have hks0 : ∀ k : Fin n, kSum ((k : ℕ) + 1) v = 0 := fun k ↦ by
      rw [kSum_eq_sum_of_card_le hv hzero (hm0 ▸ Nat.zero_le _), hv0]
    have hfilt0 : (Finset.univ.filter fun k : Fin n ↦ (k : ℕ) + 1 < S.card) = ∅ := by
      ext k; simp [hm0]
    rw [hfilt0, sum_empty, hv0, sum_eq_zero fun k _ ↦ hks0 k]
    ring
  · have hm : S.card ≤ n := card_finset_le S
    rw [← sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ (k : ℕ) + 1 < S.card)
      (fun k : Fin n ↦ kSum ((k : ℕ) + 1) v)]
    have htail :
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ (k : ℕ) + 1 < S.card),
            kSum ((k : ℕ) + 1) v =
          ((n : ℝ) + 1 - (S.card : ℝ)) * ∑ i : Fin n, v i := by
      have hconst :
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ (k : ℕ) + 1 < S.card),
              kSum ((k : ℕ) + 1) v =
            ∑ _k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ (k : ℕ) + 1 < S.card),
              ∑ i : Fin n, v i := by
        refine sum_congr rfl fun k hk ↦ ?_
        have hge : S.card ≤ (k : ℕ) + 1 := not_lt.mp (mem_filter.mp hk).2
        exact kSum_eq_sum_of_card_le hv hzero hge
      rw [hconst, sum_const, nsmul_eq_mul]
      have hlt_eq : (Finset.univ.filter fun k : Fin n ↦ (k : ℕ) + 1 < S.card) =
          Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < S.card - 1) := by
        ext k; simp only [mem_filter, mem_univ, true_and]; omega
      have hpart := card_filter_add_card_filter_not
        (Finset.univ : Finset (Fin n)) (fun k : Fin n ↦ (k : ℕ) + 1 < S.card)
      rw [hlt_eq, card_filter_val_lt (by omega), card_fin] at hpart
      have hcard : #(Finset.univ.filter fun k : Fin n ↦ ¬ (k : ℕ) + 1 < S.card) =
          n + 1 - S.card := by omega
      rw [hcard, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [htail]
    ring

/-- Direct identity equating the pairwise absolute differences on a zero-padded fiber `S` to
$2 \sum_{k=0}^{n-1} S_{k+1}(v) - (2n + 1 - |S|) \sum_i v_i$. -/
theorem sum_lt_abs_sub_filter_eq_full_kSum {n : ℕ} {S : Finset (Fin n)} {v : Fin n → ℝ}
    (hv : ∀ i ∈ S, 0 ≤ v i) (hzero : ∀ i, i ∉ S → v i = 0) :
    ∑ i ∈ S, ∑ k ∈ S.filter (fun k ↦ i < k), |v i - v k| =
      2 * ∑ k : Fin n, kSum ((k : ℕ) + 1) v -
        (2 * (n : ℝ) + 1 - (S.card : ℝ)) * ∑ i : Fin n, v i :=
  (sum_lt_abs_sub_filter_eq_orderedMedian hv hzero).trans
    (orderedMedian_eq_full_kSum hv hzero)

end KSumReformulation

/-! ### 4. Linear programming dualities for $k$-sums -/

section OgryczakTamirLP

/-- Feasibility predicate for the Ogryczak–Tamir linear programming representation of `kSum k v`:
$t \ge 0$, $w_i \ge 0$ for all $i$, and $v_i \le t + w_i$ for all $i$. -/
def IsOgryczakTamirFeasible {n : ℕ} (v : Fin n → ℝ) (tw : ℝ × (Fin n → ℝ)) : Prop :=
  0 ≤ tw.1 ∧ (∀ i, 0 ≤ tw.2 i) ∧ ∀ i : Fin n, v i ≤ tw.1 + tw.2 i

/-- Definitional unfolding of `PaperLib.Optimization.IsOgryczakTamirFeasible`. -/
theorem isOgryczakTamirFeasible_def {n : ℕ} (v : Fin n → ℝ) (tw : ℝ × (Fin n → ℝ)) :
    IsOgryczakTamirFeasible v tw ↔
      0 ≤ tw.1 ∧ (∀ i, 0 ≤ tw.2 i) ∧ ∀ i : Fin n, v i ≤ tw.1 + tw.2 i := by
  rw [IsOgryczakTamirFeasible]

/-- Characterization of `IsOgryczakTamirFeasible` as nonnegativity and dominance bounds. -/
@[grind =]
theorem isOgryczakTamirFeasible_iff {n : ℕ} (v : Fin n → ℝ) (tw : ℝ × (Fin n → ℝ)) :
    IsOgryczakTamirFeasible v tw ↔
      0 ≤ tw.1 ∧ (∀ i, 0 ≤ tw.2 i) ∧ ∀ i : Fin n, v i ≤ tw.1 + tw.2 i :=
  isOgryczakTamirFeasible_def v tw

/-- Objective value $k t + \sum_{i=1}^n w_i$ of the Ogryczak–Tamir linear program. -/
def ogryczakTamirObj {n : ℕ} (k : ℕ) (tw : ℝ × (Fin n → ℝ)) : ℝ :=
  (k : ℝ) * tw.1 + ∑ i : Fin n, tw.2 i

/-- Definitional unfolding of `PaperLib.Optimization.ogryczakTamirObj`. -/
theorem ogryczakTamirObj_def {n : ℕ} (k : ℕ) (tw : ℝ × (Fin n → ℝ)) :
    ogryczakTamirObj k tw = (k : ℝ) * tw.1 + ∑ i : Fin n, tw.2 i := by
  rw [ogryczakTamirObj]

/-- Evaluation formula for `ogryczakTamirObj k tw`. -/
@[grind =]
theorem ogryczakTamirObj_apply {n : ℕ} (k : ℕ) (tw : ℝ × (Fin n → ℝ)) :
    ogryczakTamirObj k tw = (k : ℝ) * tw.1 + ∑ i : Fin n, tw.2 i :=
  ogryczakTamirObj_def k tw

/-- Weak duality for the Ogryczak–Tamir linear program: for `k ≤ n`, every feasible pair `(t, w)`
has objective value at least `kSum k v`. -/
theorem kSum_le_ogryczakTamirObj {n k : ℕ} (hk : k ≤ n) {v : Fin n → ℝ}
    {tw : ℝ × (Fin n → ℝ)} (hfeas : IsOgryczakTamirFeasible v tw) :
    kSum k v ≤ ogryczakTamirObj k tw := by
  rcases hfeas with ⟨_, hw_nonneg, hbound⟩
  obtain ⟨s, hs_card, hs_sum⟩ := exists_finset_card_sum_eq_kSum hk v
  calc
    kSum k v = ∑ i ∈ s, v i := hs_sum.symm
    _ ≤ ∑ i ∈ s, (tw.1 + tw.2 i) := sum_le_sum fun i _ ↦ hbound i
    _ = (k : ℝ) * tw.1 + ∑ i ∈ s, tw.2 i := by
        rw [sum_add_distrib, sum_const, hs_card, nsmul_eq_mul]
    _ ≤ (k : ℝ) * tw.1 + ∑ i : Fin n, tw.2 i := by
        linarith [sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ ↦ hw_nonneg i]
    _ = ogryczakTamirObj k tw := (ogryczakTamirObj_def k tw).symm

/-- Explicit primal-dual optimal witness `(t, w)` for the Ogryczak–Tamir linear program, setting
$t = v_{(k)}$ for $1 \le k \le n$ (and $t = v_{(1)}$ for $k = 0$ when $n > 0$) and
$w_i = \max(v_i - t, 0)$. -/
noncomputable def ogryczakTamirOptWitness {n : ℕ} (k : ℕ) (v : Fin n → ℝ) :
    ℝ × (Fin n → ℝ) :=
  let t : ℝ :=
    if hk0 : k = 0 then
      if hn : 0 < n then TauCeti.decSort v ⟨0, hn⟩ else 0
    else
      if hkn : k ≤ n then TauCeti.decSort v ⟨k - 1, by omega⟩ else 0
  (t, fun i ↦ max (v i - t) 0)

/-- For a coordinatewise nonnegative tuple `v` and `k ≤ n`, `ogryczakTamirOptWitness k v` is
feasible for `IsOgryczakTamirFeasible v` and achieves objective value `kSum k v`. -/
theorem ogryczakTamirOptWitness_spec {n k : ℕ} (hk : k ≤ n) {v : Fin n → ℝ}
    (hv : ∀ i, 0 ≤ v i) :
    IsOgryczakTamirFeasible v (ogryczakTamirOptWitness k v) ∧
      ogryczakTamirObj k (ogryczakTamirOptWitness k v) = kSum k v := by
  have hfeas : IsOgryczakTamirFeasible v (ogryczakTamirOptWitness k v) := by
    refine ⟨?_, fun _ ↦ le_max_right _ _, fun i ↦ ?_⟩
    · dsimp only [ogryczakTamirOptWitness]
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceDIte]
        by_cases hn : 0 < n
        · simp only [hn, ↓reduceDIte]
          exact decSort_nonneg hv ⟨0, hn⟩
        · simp [hn]
      · simp only [hk0, ↓reduceDIte, hk]
        exact decSort_nonneg hv ⟨k - 1, by omega⟩
    · set t := (ogryczakTamirOptWitness k v).1
      change v i ≤ t + max (v i - t) 0
      linarith [le_max_left (v i - t) 0]
  refine ⟨hfeas, ?_⟩
  rw [ogryczakTamirObj_def]
  dsimp only [ogryczakTamirOptWitness]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [↓reduceDIte, Nat.cast_zero, zero_mul, zero_add, kSum_zero]
    split_ifs with hn
    · refine sum_eq_zero fun i _ ↦ max_eq_right ?_
      linarith [TauCeti.le_decSort_zero v hn i]
    · have hn0 : n = 0 := by omega
      subst hn0
      simp
  · simp only [hk0, ↓reduceDIte, hk]
    set t := TauCeti.decSort v ⟨k - 1, by omega⟩
    have hperm :
        ∑ i : Fin n, max (v i - t) 0 =
          ∑ j : Fin n, max (TauCeti.decSort v j - t) 0 := by
      have hd := TauCeti.decSort_eq_comp_sortDesc v
      conv_rhs =>
        arg 2; ext j
        rw [hd]
      exact (Equiv.sum_comp (Tuple.sortDesc v) (fun i ↦ max (v i - t) 0)).symm
    rw [hperm, ← sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ (j : ℕ) < k)]
    have hhead :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k),
            max (TauCeti.decSort v j - t) 0 =
          kSum k v - (k : ℝ) * t := by
      have hcongr :
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k),
              max (TauCeti.decSort v j - t) 0 =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k),
              (TauCeti.decSort v j - t) := by
        refine sum_congr rfl fun j hj ↦ max_eq_left ?_
        have hjk : (j : ℕ) < k := (mem_filter.mp hj).2
        have hge : t ≤ TauCeti.decSort v j :=
          TauCeti.decSort_antitone v (by simp only [Fin.le_def]; omega)
        linarith
      rw [hcongr, sum_sub_distrib, sum_const, card_filter_val_lt hk, nsmul_eq_mul,
        ← TauCeti.prefixSum_def, ← kSum_def]
    have htail :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ (j : ℕ) < k),
            max (TauCeti.decSort v j - t) 0 = 0 := by
      refine sum_eq_zero fun j hj ↦ max_eq_right ?_
      have hjk : ¬ (j : ℕ) < k := (mem_filter.mp hj).2
      have hle : TauCeti.decSort v j ≤ t :=
        TauCeti.decSort_antitone v (by simp only [Fin.le_def]; omega)
      linarith
    rw [hhead, htail, add_zero]
    ring

/-- Strong duality (`IsLeast`) for the Ogryczak–Tamir linear program: for `k ≤ n` and
coordinatewise nonnegative `v`, `kSum k v` is the minimum objective value over all feasible pairs
`(t, w)`. -/
theorem isLeast_ogryczakTamir {n k : ℕ} (hk : k ≤ n) {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) :
    IsLeast (ogryczakTamirObj k '' {tw | IsOgryczakTamirFeasible v tw}) (kSum k v) := by
  refine ⟨⟨ogryczakTamirOptWitness k v, (ogryczakTamirOptWitness_spec hk hv).1,
    (ogryczakTamirOptWitness_spec hk hv).2⟩, ?_⟩
  rintro _ ⟨tw, htw, rfl⟩
  exact kSum_le_ogryczakTamirObj hk htw

/-- Infimum formulation of the Ogryczak–Tamir linear programming duality: for `k ≤ n` and
coordinatewise nonnegative `v`, the infimum of `ogryczakTamirObj k` over feasible pairs equals
`kSum k v`. -/
theorem csInf_ogryczakTamir_eq_kSum {n k : ℕ} (hk : k ≤ n) {v : Fin n → ℝ}
    (hv : ∀ i, 0 ≤ v i) :
    sInf (ogryczakTamirObj k '' {tw | IsOgryczakTamirFeasible v tw}) = kSum k v :=
  (isLeast_ogryczakTamir hk hv).csInf_eq

end OgryczakTamirLP

section BipartiteKSumLP

/-- Feasibility predicate for the bipartite `(k + 1)`-sum linear program (`k : Fin n`):
$u_\ell \ge 0$, $w_i \ge 0$, and $v_i \le u_\ell + w_i$ whenever $\ell \le k$. -/
def IsBipartiteKSumFeasible {n : ℕ} (k : Fin n) (v : Fin n → ℝ)
    (uv : (Fin n → ℝ) × (Fin n → ℝ)) : Prop :=
  (∀ ℓ, 0 ≤ uv.1 ℓ) ∧ (∀ i, 0 ≤ uv.2 i) ∧
    ∀ (i ℓ : Fin n), ℓ ≤ k → v i ≤ uv.1 ℓ + uv.2 i

/-- Definitional unfolding of `PaperLib.Optimization.IsBipartiteKSumFeasible`. -/
theorem isBipartiteKSumFeasible_def {n : ℕ} (k : Fin n) (v : Fin n → ℝ)
    (uv : (Fin n → ℝ) × (Fin n → ℝ)) :
    IsBipartiteKSumFeasible k v uv ↔
      (∀ ℓ, 0 ≤ uv.1 ℓ) ∧ (∀ i, 0 ≤ uv.2 i) ∧
        ∀ (i ℓ : Fin n), ℓ ≤ k → v i ≤ uv.1 ℓ + uv.2 i := by
  rw [IsBipartiteKSumFeasible]

/-- Characterization of `IsBipartiteKSumFeasible` as nonnegativity and upper-triangular bounds. -/
@[grind =]
theorem isBipartiteKSumFeasible_iff {n : ℕ} (k : Fin n) (v : Fin n → ℝ)
    (uv : (Fin n → ℝ) × (Fin n → ℝ)) :
    IsBipartiteKSumFeasible k v uv ↔
      (∀ ℓ, 0 ≤ uv.1 ℓ) ∧ (∀ i, 0 ≤ uv.2 i) ∧
        ∀ (i ℓ : Fin n), ℓ ≤ k → v i ≤ uv.1 ℓ + uv.2 i :=
  isBipartiteKSumFeasible_def k v uv

/-- Objective value $\sum_{\ell=1}^n u_\ell + \sum_{i=1}^n w_i$ of the bipartite `k`-sum linear
program. -/
def bipartiteKSumObj {n : ℕ} (uv : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  (∑ ℓ : Fin n, uv.1 ℓ) + ∑ i : Fin n, uv.2 i

/-- Definitional unfolding of `PaperLib.Optimization.bipartiteKSumObj`. -/
theorem bipartiteKSumObj_def {n : ℕ} (uv : (Fin n → ℝ) × (Fin n → ℝ)) :
    bipartiteKSumObj uv = (∑ ℓ : Fin n, uv.1 ℓ) + ∑ i : Fin n, uv.2 i := by
  rw [bipartiteKSumObj]

/-- Evaluation formula for `bipartiteKSumObj uv`. -/
@[grind =]
theorem bipartiteKSumObj_apply {n : ℕ} (uv : (Fin n → ℝ) × (Fin n → ℝ)) :
    bipartiteKSumObj uv = (∑ ℓ : Fin n, uv.1 ℓ) + ∑ i : Fin n, uv.2 i :=
  bipartiteKSumObj_def uv

/-- Weak duality for the bipartite `k`-sum linear program: every feasible pair `(u, w)` has
objective value at least `kSum ((k : ℕ) + 1) v`. -/
theorem kSum_le_bipartiteKSumObj {n : ℕ} {k : Fin n} {v : Fin n → ℝ}
    {uv : (Fin n → ℝ) × (Fin n → ℝ)} (hfeas : IsBipartiteKSumFeasible k v uv) :
    kSum ((k : ℕ) + 1) v ≤ bipartiteKSumObj uv := by
  rcases hfeas with ⟨hu_nonneg, hw_nonneg, hbound⟩
  set σ := Tuple.sortDesc v
  have hprefix :
      kSum ((k : ℕ) + 1) v = ∑ ℓ ∈ Finset.Iic k, TauCeti.decSort v ℓ := by
    rw [kSum_def, TauCeti.prefixSum_def]
    congr 1
    ext ℓ
    simp only [mem_filter, mem_univ, true_and, mem_Iic, Fin.le_def]
    omega
  have hmatch :
      ∑ ℓ ∈ Finset.Iic k, TauCeti.decSort v ℓ ≤
        ∑ ℓ ∈ Finset.Iic k, (uv.1 ℓ + uv.2 (σ ℓ)) := by
    refine sum_le_sum fun ℓ hℓ ↦ ?_
    rw [TauCeti.decSort_eq_comp_sortDesc]
    exact hbound (σ ℓ) ℓ (mem_Iic.mp hℓ)
  have hu_le : ∑ ℓ ∈ Finset.Iic k, uv.1 ℓ ≤ ∑ ℓ : Fin n, uv.1 ℓ :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ℓ _ _ ↦ hu_nonneg ℓ
  have hw_le : ∑ ℓ ∈ Finset.Iic k, uv.2 (σ ℓ) ≤ ∑ i : Fin n, uv.2 i := by
    have hmap : ∑ ℓ ∈ Finset.Iic k, uv.2 (σ ℓ) =
        ∑ i ∈ (Finset.Iic k).map σ.toEmbedding, uv.2 i := by simp
    rw [hmap]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ hw_nonneg i
  rw [hprefix, bipartiteKSumObj_def]
  rw [sum_add_distrib] at hmatch
  linarith

/-- Explicit primal-dual optimal witness `(u, w)` for the bipartite `k`-sum linear program, setting
$u_\ell = v_{(k+1)}$ for $\ell \le k$, $u_\ell = 0$ for $\ell > k$, and
$w_i = \max(v_i - v_{(k+1)}, 0)$. -/
noncomputable def bipartiteKSumOptWitness {n : ℕ} (k : Fin n) (v : Fin n → ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  let t := TauCeti.decSort v k
  (fun ℓ ↦ if ℓ ≤ k then t else 0, fun i ↦ max (v i - t) 0)

/-- For a coordinatewise nonnegative tuple `v`, `bipartiteKSumOptWitness k v` satisfies
`IsBipartiteKSumFeasible k v` and attains objective value `kSum ((k : ℕ) + 1) v`. -/
theorem bipartiteKSumOptWitness_spec {n : ℕ} (k : Fin n) {v : Fin n → ℝ}
    (hv : ∀ i, 0 ≤ v i) :
    IsBipartiteKSumFeasible k v (bipartiteKSumOptWitness k v) ∧
      bipartiteKSumObj (bipartiteKSumOptWitness k v) = kSum ((k : ℕ) + 1) v := by
  set t := TauCeti.decSort v k
  have hfeas : IsBipartiteKSumFeasible k v (bipartiteKSumOptWitness k v) := by
    refine ⟨fun ℓ ↦ ?_, fun _ ↦ le_max_right _ _, fun i ℓ hℓk ↦ ?_⟩
    · dsimp only [bipartiteKSumOptWitness]
      split_ifs
      · exact decSort_nonneg hv k
      · exact le_rfl
    · dsimp only [bipartiteKSumOptWitness]
      simp only [hℓk, ↓reduceIte]
      linarith [le_max_left (v i - t) 0]
  refine ⟨hfeas, ?_⟩
  have hkn : (k : ℕ) + 1 ≤ n := Nat.succ_le_of_lt k.isLt
  have hot := (ogryczakTamirOptWitness_spec hkn hv).2
  rw [ogryczakTamirObj_def] at hot
  have hot_fst : (ogryczakTamirOptWitness ((k : ℕ) + 1) v).1 = t := by
    dsimp only [ogryczakTamirOptWitness, t]
    simp [hkn]
  have hot_snd : (ogryczakTamirOptWitness ((k : ℕ) + 1) v).2 = fun i ↦ max (v i - t) 0 := by
    ext i
    dsimp only [ogryczakTamirOptWitness]
    simp [hkn, t]
  rw [hot_fst, hot_snd] at hot
  rw [bipartiteKSumObj_def]
  dsimp only [bipartiteKSumOptWitness]
  have hu_sum : (∑ ℓ : Fin n, if ℓ ≤ k then t else 0) = (((k : ℕ) + 1 : ℕ) : ℝ) * t := by
    have hIic : (Finset.univ.filter fun ℓ : Fin n ↦ ℓ ≤ k) = Finset.Iic k := by
      ext ℓ; simp
    rw [← sum_filter, hIic, sum_const, Fin.card_Iic, nsmul_eq_mul]
  rw [hu_sum, ← hot]

/-- Strong duality (`IsLeast`) for the bipartite `k`-sum linear program: for coordinatewise
nonnegative `v`, `kSum ((k : ℕ) + 1) v` is the minimum objective value over all feasible pairs
`(u, w)`. -/
theorem isLeast_bipartiteKSum {n : ℕ} (k : Fin n) {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) :
    IsLeast (bipartiteKSumObj '' {uv | IsBipartiteKSumFeasible k v uv})
      (kSum ((k : ℕ) + 1) v) := by
  refine ⟨⟨bipartiteKSumOptWitness k v, (bipartiteKSumOptWitness_spec k hv).1,
    (bipartiteKSumOptWitness_spec k hv).2⟩, ?_⟩
  rintro _ ⟨uv, huv, rfl⟩
  exact kSum_le_bipartiteKSumObj huv

/-- Infimum formulation of the bipartite `k`-sum linear programming duality: for coordinatewise
nonnegative `v`, the infimum of `bipartiteKSumObj` over feasible pairs equals
`kSum ((k : ℕ) + 1) v`. -/
theorem csInf_bipartiteKSum_eq_kSum {n : ℕ} (k : Fin n) {v : Fin n → ℝ}
    (hv : ∀ i, 0 ≤ v i) :
    sInf (bipartiteKSumObj '' {uv | IsBipartiteKSumFeasible k v uv}) =
      kSum ((k : ℕ) + 1) v :=
  (isLeast_bipartiteKSum k hv).csInf_eq

/-- If the index condition $\ell \le k$ is omitted from `IsBipartiteKSumFeasible` so that
$v_i \le u_\ell + w_i$ is imposed for all $i, \ell \in \mathrm{Fin}\, n$, then for every
coordinatewise nonnegative `v`, the minimum of `bipartiteKSumObj` equals the full sum
$\sum_i v_i$. -/
theorem isLeast_bipartiteKSum_unrestricted {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) :
    IsLeast
      (bipartiteKSumObj ''
        {uv : (Fin n → ℝ) × (Fin n → ℝ) |
          (∀ ℓ, 0 ≤ uv.1 ℓ) ∧ (∀ i, 0 ≤ uv.2 i) ∧ ∀ i ℓ : Fin n, v i ≤ uv.1 ℓ + uv.2 i})
      (∑ i : Fin n, v i) := by
  refine ⟨⟨(0, v), ⟨fun _ ↦ le_rfl, hv, fun i _ ↦ by simp⟩,
    by simp [bipartiteKSumObj_apply]⟩, ?_⟩
  rintro _ ⟨uv, ⟨_, _, hbound⟩, rfl⟩
  calc
    ∑ i : Fin n, v i ≤ ∑ i : Fin n, (uv.1 i + uv.2 i) := sum_le_sum fun i _ ↦ hbound i i
    _ = bipartiteKSumObj uv := by rw [sum_add_distrib, bipartiteKSumObj_def]

/-- Concrete witness certifying both LP dualities and the necessity of $\ell \le k$ on
$v = (10, 4, 1)$ at $k = 1$ ($S_2(v) = 14$ vs. unrestricted collapse $15$). -/
private theorem kSum_lp_duality_witnesses :
    let v : Fin 3 → ℝ := ![(10 : ℝ), 4, 1]
    IsLeast (ogryczakTamirObj 2 '' {tw | IsOgryczakTamirFeasible v tw}) 14 ∧
    IsLeast (bipartiteKSumObj '' {uv | IsBipartiteKSumFeasible (1 : Fin 3) v uv}) 14 ∧
    IsLeast (bipartiteKSumObj ''
      {uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
        (∀ ℓ, 0 ≤ uv.1 ℓ) ∧ (∀ i, 0 ≤ uv.2 i) ∧ ∀ i ℓ : Fin 3, v i ≤ uv.1 ℓ + uv.2 i}) 15 ∧
    (14 : ℝ) < 15 := by
  intro v
  have hv : ∀ i : Fin 3, 0 ≤ v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hant : Antitone v := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [v]
  have hks2 : kSum 2 v = 14 := by
    rw [kSum_def, TauCeti.decSort_eq_self_of_antitone hant, TauCeti.prefixSum_def,
      sum_filter, Fin.sum_univ_three]
    norm_num [v]
  have hsum : ∑ i : Fin 3, v i = 15 := by rw [Fin.sum_univ_three]; norm_num [v]
  refine ⟨hks2 ▸ isLeast_ogryczakTamir (by decide) hv, ?_,
    hsum ▸ isLeast_bipartiteKSum_unrestricted hv, by norm_num⟩
  have hks1 : kSum (((1 : Fin 3) : ℕ) + 1) v = 14 := by simpa using hks2
  exact hks1 ▸ isLeast_bipartiteKSum (1 : Fin 3) hv

end BipartiteKSumLP

end PaperLib.Optimization
