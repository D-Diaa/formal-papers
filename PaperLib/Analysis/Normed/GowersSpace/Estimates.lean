module

public import PaperLib.Analysis.Normed.GowersSpace.Blocking

/-!
# Pairing Decompositions, Interval Combinatorics, and Abstract Block-Induction Engine

This module establishes the structural pairing decompositions, interval-hull overlap bounds, and
the abstract block-induction engine on `GowersSpace 𝕜` (Gowers 1994, Lemma 5 framework):

1. **Pairing decompositions and interval combinatorics** (`pairFunc_avg`, `pairFunc_special`,
   `bipartite_hullIcc_overlap_card_le`, `split_blocks_against_children`): exact expansion of
   `pairFunc` on valid averages and special functionals, the linear bound `≤ k₁ + k₂` on
   overlapping interval hulls between two block-ordered families, and interior-vs-straddling block
   splitting against child hulls.
2. **Abstract block-induction engine** (`abstract_block_pairFunc_le`): structural induction on
   `IsValidFunc Ψ` bounding `pairFunc Ψ (∑ r ∈ I, coordProj S (w r))` for any block sequence `w`
   satisfying norm bound `A`, single-block average bound, large-average bound, and large-special
   bound.

## Main results

- `PaperLib.GowersTight.pairFunc_avg`, `PaperLib.GowersTight.pairFunc_special`: exact pairing
  expansions for average and special functionals.
- `PaperLib.GowersTight.bipartite_hullIcc_overlap_card_le`,
  `PaperLib.GowersTight.split_blocks_against_children`: interval-hull overlap bound and
  interior-versus-straddling block splitting.
- `PaperLib.GowersTight.abstract_block_pairFunc_le`: abstract structural induction engine bounding
  `pairFunc Ψ (∑ r ∈ I, coordProj S (w r))`.

## References

* W. T. Gowers, *A solution to Banach's hyperplane problem*, Bull. London Math. Soc. **26**
  (1994), 523–530, doi:10.1112/blms/26.6.523.
-/

public section

noncomputable section

open Finset Function Set
open scoped BigOperators

namespace PaperLib.GowersTight

section EstimatesAPI

/-! ### Section 1: `pairFunc` Decompositions and Disjoint-Support Vanishing -/

/-- Projection onto `Set.univ` is the identity on `GowersSpace 𝕜`. -/
@[simp]
theorem coordProj_univ {𝕜 : Type*} [RCLike 𝕜] (x : GowersSpace 𝕜) :
    coordProj Set.univ x = x := by
  ext n
  rw [seqVal_coordProj, seqRestrict_apply]
  simp

/-- Positive Schlumprecht weight `0 < f(n)` implies `1 ≤ n`. -/
theorem one_le_of_schlumprechtWeight_pos {n : ℕ} (h : 0 < schlumprechtWeight n) : 1 ≤ n := by
  by_contra h0
  have heq : n = 0 := by omega
  rw [heq, schlumprechtWeight_zero] at h
  exact lt_irrefl 0 h

/-- If `f(m) < (1 / 2) * f(n)`, then `(m : ℝ) ≤ √(n + 1)`. -/
theorem le_sqrt_of_lt_half_schlumprechtWeight {m n : ℕ}
    (h : schlumprechtWeight m < (1 / 2 : ℝ) * schlumprechtWeight n) :
    (m : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := by
  rw [schlumprechtWeight_def, schlumprechtWeight_def] at h
  have hf_lt : Real.logb 2 ((m : ℝ) + 1) < Real.logb 2 (Real.sqrt ((n : ℝ) + 1)) := by
    rw [Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
    exact h
  have hlt := ((Real.strictMonoOn_logb one_lt_two).lt_iff_lt
    (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))).mp hf_lt
  linarith

/-- Pairing with `PreFunc.zero` is identically `0`. -/
@[simp]
theorem pairFunc_zero {𝕜 : Type*} [RCLike 𝕜] (x : GowersSpace 𝕜) : pairFunc .zero x = 0 := by
  rw [pairFunc_def]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [evalFunc_zero, zero_mul]

/-- Pairing with `PreFunc.basis i` evaluates `‖seqVal x i‖`. -/
@[simp]
theorem pairFunc_basis {𝕜 : Type*} [RCLike 𝕜] (i : ℕ) (x : GowersSpace 𝕜) :
    pairFunc (.basis i) x = ‖seqVal x i‖ := by
  rw [pairFunc_def]
  have hsupp : suppFunc (.basis i) = {i} := by
    ext n
    simp only [mem_suppFunc_iff, evalFunc_basis, Finset.mem_singleton]
    by_cases hni : n = i
    · simp [hni]
    · simp [hni]
  rw [hsupp, Finset.sum_singleton, evalFunc_basis_self, one_mul]

/-- If `suppFunc φ` is disjoint from `S` and `x` vanishes outside `S`, `pairFunc φ x = 0`. -/
theorem pairFunc_eq_zero_of_disjoint {𝕜 : Type*} [RCLike 𝕜] {φ : PreFunc} {S : Finset ℕ}
    (hdisj : Disjoint (suppFunc φ) S) {x : GowersSpace 𝕜}
    (hx : ∀ n, n ∉ S → seqVal x n = 0) : pairFunc φ x = 0 := by
  rw [pairFunc_def]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rw [hx n (Finset.disjoint_left.mp hdisj hn), norm_zero, mul_zero]

/-- Finite-sum subadditivity of `pairFunc φ`. -/
theorem pairFunc_finset_sum_le {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} (s : Finset ι) (φ : PreFunc)
    (f : ι → GowersSpace 𝕜) : pairFunc φ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, pairFunc φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, pairFunc_def]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (pairFunc_add_le φ (f a) (∑ i ∈ s, f i)).trans (add_le_add le_rfl ih)

private theorem pairFunc_linear_comb {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (cs : Fin m → PreFunc)
    {c : ℝ} (hc : 0 < c) {φ : PreFunc}
    (heval : ∀ n, evalFunc φ n = c * ∑ i : Fin m, evalFunc (cs i) n) (x : GowersSpace 𝕜) :
    pairFunc φ x = c * ∑ i : Fin m, pairFunc (cs i) x := by
  have hchild : ∀ i : Fin m,
      pairFunc (cs i) x = ∑ n ∈ suppFunc φ, evalFunc (cs i) n * ‖seqVal x n‖ := by
    intro i
    rw [pairFunc_def]
    have hsub : suppFunc (cs i) ⊆ suppFunc φ := by
      intro n hn
      rw [mem_suppFunc_iff] at hn ⊢
      rw [heval n]
      have hpos : 0 < evalFunc (cs i) n :=
        lt_of_le_of_ne (evalFunc_nonneg (cs i) n) (Ne.symm hn)
      have hsum_pos : 0 < ∑ j : Fin m, evalFunc (cs j) n :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ ↦ evalFunc_nonneg (cs j) n)
          (Finset.mem_univ i))
      exact mul_ne_zero hc.ne' hsum_pos.ne'
    refine Finset.sum_subset hsub fun n _ hnot ↦ ?_
    have hz : evalFunc (cs i) n = 0 := by
      rwa [mem_suppFunc_iff, not_not] at hnot
    rw [hz, zero_mul]
  calc pairFunc φ x
      = ∑ n ∈ suppFunc φ, (c * ∑ i : Fin m, evalFunc (cs i) n) * ‖seqVal x n‖ := by
        rw [pairFunc_def]
        exact Finset.sum_congr rfl fun n _ ↦ by rw [heval n]
    _ = c * ∑ i : Fin m, ∑ n ∈ suppFunc φ, evalFunc (cs i) n * ‖seqVal x n‖ := by
        rw [← Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [mul_assoc, Finset.sum_mul]
    _ = c * ∑ i : Fin m, pairFunc (cs i) x := by
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ (hchild i).symm

/-- Exact expansion of `pairFunc (.avg m cs) x` for `1 ≤ m`. -/
theorem pairFunc_avg {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (hm : 1 ≤ m) (cs : Fin m → PreFunc)
    (x : GowersSpace 𝕜) :
    pairFunc (.avg m cs) x = (1 / schlumprechtWeight m) * ∑ i : Fin m, pairFunc (cs i) x :=
  pairFunc_linear_comb cs (one_div_pos.mpr (schlumprechtWeight_pos hm))
    (fun n ↦ evalFunc_avg m cs n) x

/-- Exact expansion of `pairFunc (.special k cs) x` for `k ∈ KSet`. -/
theorem pairFunc_special {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : k ∈ KSet) (cs : Fin k → PreFunc)
    (x : GowersSpace 𝕜) :
    pairFunc (.special k cs) x =
      (1 / Real.sqrt (schlumprechtWeight k)) * ∑ i : Fin k, pairFunc (cs i) x :=
  pairFunc_linear_comb cs
    (one_div_pos.mpr (lt_trans (by norm_num) (ten_lt_sqrt_schlumprechtWeight_of_mem_kSet hk)))
    (fun n ↦ evalFunc_special k cs n) x

/-! ### Section 2: Interval Overlap and Block-Splitting Combinatorics -/

/-- Two strictly ordered families of `k₁` and `k₂` finite subsets of `ℕ` have at most `k₁ + k₂`
pairs `(i, j)` with overlapping interval hulls `hullIcc`. -/
theorem bipartite_hullIcc_overlap_card_le {k₁ k₂ : ℕ}
    (F₁ : Fin k₁ → Finset ℕ)
    (hF₁ : ∀ ⦃i₁ i₂ : Fin k₁⦄, i₁ < i₂ → ∀ a ∈ F₁ i₁, ∀ b ∈ F₁ i₂, a < b)
    (F₂ : Fin k₂ → Finset ℕ)
    (hF₂ : ∀ ⦃j₁ j₂ : Fin k₂⦄, j₁ < j₂ → ∀ a ∈ F₂ j₁, ∀ b ∈ F₂ j₂, a < b) :
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k₁ × Fin k₂ ↦
      (hullIcc (F₁ p.1) ∩ hullIcc (F₂ p.2)).Nonempty).card ≤ k₁ + k₂ := by
  classical
  let H₁ : Fin k₁ → Finset ℕ := fun i ↦ hullIcc (F₁ i)
  let H₂ : Fin k₂ → Finset ℕ := fun j ↦ hullIcc (F₂ j)
  have hH₁_disj : ∀ {i₁ i₂ : Fin k₁}, i₁ ≠ i₂ → Disjoint (H₁ i₁) (H₁ i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hullIcc_lt_of_lt (hF₁ hlt) x hx1 x hx2).ne rfl
    · exact (hullIcc_lt_of_lt (hF₁ hgt) x hx2 x hx1).ne rfl
  have hH₂_disj : ∀ {j₁ j₂ : Fin k₂}, j₁ ≠ j₂ → Disjoint (H₂ j₁) (H₂ j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hullIcc_lt_of_lt (hF₂ hlt) x hx1 x hx2).ne rfl
    · exact (hullIcc_lt_of_lt (hF₂ hgt) x hx2 x hx1).ne rfl
  let LeftHit : Finset (Fin k₁ × Fin k₂) := Finset.univ.biUnion fun i : Fin k₁ ↦
    if hi : (F₁ i).Nonempty then
      (Finset.univ.filter fun j : Fin k₂ ↦ (F₁ i).min' hi ∈ H₂ j).map
        ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    else ∅
  let RightHit : Finset (Fin k₁ × Fin k₂) := Finset.univ.biUnion fun j : Fin k₂ ↦
    if hj : (F₂ j).Nonempty then
      (Finset.univ.filter fun i : Fin k₁ ↦ (F₂ j).min' hj ∈ H₁ i).map
        ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    else ∅
  have hsub : ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k₁ × Fin k₂ ↦
      (H₁ p.1 ∩ H₂ p.2).Nonempty) ⊆ LeftHit ∪ RightHit := by
    rintro ⟨i, j⟩ hp
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hp).2
    have hx1 : x ∈ H₁ i := (Finset.mem_inter.mp hx).1
    have hx2 : x ∈ H₂ j := (Finset.mem_inter.mp hx).2
    have hi : (F₁ i).Nonempty := by
      by_contra hnot
      have hem : H₁ i = ∅ := hullIcc_of_not_nonempty hnot
      rw [hem] at hx1
      exact Finset.notMem_empty x hx1
    have hj : (F₂ j).Nonempty := by
      by_contra hnot
      have hem : H₂ j = ∅ := hullIcc_of_not_nonempty hnot
      rw [hem] at hx2
      exact Finset.notMem_empty x hx2
    have hH₁_eq : H₁ i = Finset.Icc ((F₁ i).min' hi) ((F₁ i).max' hi) := hullIcc_of_nonempty hi
    have hH₂_eq : H₂ j = Finset.Icc ((F₂ j).min' hj) ((F₂ j).max' hj) := hullIcc_of_nonempty hj
    have hx1' := Finset.mem_Icc.mp (hH₁_eq ▸ hx1)
    have hx2' := Finset.mem_Icc.mp (hH₂_eq ▸ hx2)
    by_cases hle : (F₂ j).min' hj ≤ (F₁ i).min' hi
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩)
      simp only [hi, ↓reduceDIte, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, hH₂_eq.symm ▸ Finset.mem_Icc.mpr ⟨hle, hx1'.1.trans hx2'.2⟩, rfl⟩
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩)
      simp only [hj, ↓reduceDIte, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, hH₁_eq.symm ▸ Finset.mem_Icc.mpr ⟨by omega, hx2'.1.trans hx1'.2⟩, rfl⟩
  have hLeft_le : LeftHit.card ≤ k₁ := by
    refine Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum (g := fun _ ↦ 1) fun i _ ↦ ?_).trans (by simp))
    split_ifs with hi
    · rw [Finset.card_map]
      refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
      by_contra hne
      exact Finset.disjoint_left.mp (hH₂_disj hne)
        (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2
    · simp
  have hRight_le : RightHit.card ≤ k₂ := by
    refine Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum (g := fun _ ↦ 1) fun j _ ↦ ?_).trans (by simp))
    split_ifs with hj
    · rw [Finset.card_map]
      refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
      by_contra hne
      exact Finset.disjoint_left.mp (hH₁_disj hne)
        (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
    · simp
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hLeft_le hRight_le))

/-- Splits an index set `I` of blocks `[p r, q r]` against the interval hulls of block-ordered
children `cs : Fin m → PreFunc` into disjoint interior groups `I_in i` and at most `2 * m`
endpoint-straddling indices `I_hit`. -/
theorem split_blocks_against_children {𝕜 : Type*} [RCLike 𝕜] {M m : ℕ}
    (p q : Fin M → ℕ) (hpq : ∀ r : Fin M, p r ≤ q r)
    (hsucc : ∀ ⦃r₁ r₂ : Fin M⦄, r₁ < r₂ → q r₁ < p r₂)
    (w : Fin M → GowersSpace 𝕜)
    (hsupp : ∀ (r : Fin M) (n : ℕ), n ∉ Finset.Icc (p r) (q r) → seqVal (w r) n = 0)
    (cs : Fin m → PreFunc) (hblk : PairwiseBlockLt cs)
    (S : Set ℕ) (I : Finset (Fin M)) :
    ∃ (I_in : Fin m → Finset (Fin M)) (I_hit : Finset (Fin M)),
      (∑ i : Fin m, (I_in i).card ≤ I.card) ∧
      I_hit.card ≤ 2 * m ∧
      ∀ i : Fin m,
        pairFunc (cs i) (∑ r ∈ I, coordProj S (w r)) ≤
          pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r)) +
            ∑ r ∈ I_hit, pairFunc (cs i) (coordProj S (w r)) := by
  classical
  let H : Fin m → Finset ℕ := fun i ↦ hullIcc (suppFunc (cs i))
  have hH_disj : ∀ {i₁ i₂ : Fin m}, i₁ ≠ i₂ → Disjoint (H i₁) (H i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hullIcc_lt_of_lt (pairwiseBlockLt_iff.mp hblk hlt) x hx1 x hx2).ne rfl
    · exact (hullIcc_lt_of_lt (pairwiseBlockLt_iff.mp hblk hgt) x hx2 x hx1).ne rfl
  have hw_disj : ∀ {r₁ r₂ : Fin M}, r₁ ≠ r₂ →
      Disjoint (Finset.Icc (p r₁) (q r₁)) (Finset.Icc (p r₂) (q r₂)) := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := Finset.mem_Icc.mp hx1
    have h2 := Finset.mem_Icc.mp hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' := hsucc hlt
      omega
    · have hgt' := hsucc hgt
      omega
  let I_in : Fin m → Finset (Fin M) := fun i ↦
    I.filter fun r ↦ Finset.Icc (p r) (q r) ⊆ H i
  let I_hit : Finset (Fin M) := I.filter fun r ↦
    (∃ i : Fin m, (Finset.Icc (p r) (q r) ∩ H i).Nonempty) ∧
      ∀ i : Fin m, ¬ Finset.Icc (p r) (q r) ⊆ H i
  have hI_in_disj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint I_in := by
    intro i₁ _ i₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro r hr1 hr2
    have hp_mem : p r ∈ Finset.Icc (p r) (q r) := Finset.mem_Icc.mpr ⟨le_rfl, hpq r⟩
    exact Finset.disjoint_left.mp (hH_disj hne)
      ((Finset.mem_filter.mp hr1).2 hp_mem) ((Finset.mem_filter.mp hr2).2 hp_mem)
  have hcard_in : ∑ i : Fin m, (I_in i).card ≤ I.card := by
    rw [← Finset.card_biUnion hI_in_disj]
    refine Finset.card_le_card fun r hr ↦ ?_
    obtain ⟨i, _, hri⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.mem_filter.mp hri).1
  let Cover : ℕ → Finset (Fin M) := fun n ↦
    Finset.univ.filter fun r : Fin M ↦ n ∈ Finset.Icc (p r) (q r)
  have hCover_le : ∀ n : ℕ, (Cover n).card ≤ 1 := by
    intro n
    refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦ ?_
    by_contra hne
    exact Finset.disjoint_left.mp (hw_disj hne)
      (Finset.mem_filter.mp hr₁).2 (Finset.mem_filter.mp hr₂).2
  have hcard_hit : I_hit.card ≤ 2 * m := by
    let EndCover : Fin m → Finset (Fin M) := fun i ↦
      if hi : (suppFunc (cs i)).Nonempty then
        Cover ((suppFunc (cs i)).min' hi) ∪ Cover ((suppFunc (cs i)).max' hi)
      else ∅
    have hsub : I_hit ⊆ Finset.univ.biUnion EndCover := by
      intro r hr
      obtain ⟨_, ⟨i, x, hx⟩, hnot_sub⟩ := Finset.mem_filter.mp hr
      have hi : (suppFunc (cs i)).Nonempty := by
        by_contra hnot
        have hem : H i = ∅ := hullIcc_of_not_nonempty hnot
        rw [hem] at hx
        exact Finset.notMem_empty x (Finset.mem_inter.mp hx).2
      have hHi_eq : H i = Finset.Icc ((suppFunc (cs i)).min' hi) ((suppFunc (cs i)).max' hi) :=
        hullIcc_of_nonempty hi
      have hx1 := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).1
      have hx2 := Finset.mem_Icc.mp (hHi_eq ▸ (Finset.mem_inter.mp hx).2)
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
      simp only [EndCover, hi, ↓reduceDIte]
      by_contra hnot_cov
      rw [Finset.mem_union, not_or] at hnot_cov
      have hmin_not : ¬ (p r ≤ (suppFunc (cs i)).min' hi ∧ (suppFunc (cs i)).min' hi ≤ q r) :=
        fun hm ↦ hnot_cov.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ r, Finset.mem_Icc.mpr hm⟩)
      have hmax_not : ¬ (p r ≤ (suppFunc (cs i)).max' hi ∧ (suppFunc (cs i)).max' hi ≤ q r) :=
        fun hm ↦ hnot_cov.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ r, Finset.mem_Icc.mpr hm⟩)
      refine hnot_sub i fun y hy ↦ ?_
      have hy1 := Finset.mem_Icc.mp hy
      exact hHi_eq.symm ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc I_hit.card ≤ (Finset.univ.biUnion EndCover).card := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin m, (EndCover i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin m, 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          dsimp [EndCover]
          split_ifs with hi
          · calc (Cover ((suppFunc (cs i)).min' hi) ∪ Cover ((suppFunc (cs i)).max' hi)).card
                ≤ (Cover ((suppFunc (cs i)).min' hi)).card +
                    (Cover ((suppFunc (cs i)).max' hi)).card := Finset.card_union_le _ _
              _ ≤ 1 + 1 := Nat.add_le_add (hCover_le _) (hCover_le _)
          · simp
      _ = 2 * m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring
  refine ⟨I_in, I_hit, hcard_in, hcard_hit, fun i ↦ ?_⟩
  have hdisj_in_hit : Disjoint (I_in i) I_hit := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    exact (Finset.mem_filter.mp hr2).2.2 i (Finset.mem_filter.mp hr1).2
  have hunion_sub : I_in i ∪ I_hit ⊆ I :=
    Finset.union_subset (Finset.filter_subset _ I) (Finset.filter_subset _ I)
  have heq_on_supp : pairFunc (cs i) (∑ r ∈ I, coordProj S (w r)) =
      pairFunc (cs i) ((∑ r ∈ I_in i, coordProj S (w r)) + ∑ r ∈ I_hit, coordProj S (w r)) := by
    rw [← Finset.sum_union hdisj_in_hit, pairFunc_def, pairFunc_def]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    congr 2
    rw [seqVal_finset_sum, seqVal_finset_sum]
    symm
    refine Finset.sum_subset hunion_sub fun r hrI hnot_u ↦ ?_
    rw [Finset.mem_union, not_or] at hnot_u
    have hn_H : n ∈ H i := subset_hullIcc (suppFunc (cs i)) hn
    have hn_not_r : n ∉ Finset.Icc (p r) (q r) := by
      intro hnr
      have hne_inter : (Finset.Icc (p r) (q r) ∩ H i).Nonempty :=
        ⟨n, Finset.mem_inter.mpr ⟨hnr, hn_H⟩⟩
      by_cases hall_not : ∀ j : Fin m, ¬ Finset.Icc (p r) (q r) ⊆ H j
      · exact hnot_u.2 (Finset.mem_filter.mpr ⟨hrI, ⟨i, hne_inter⟩, hall_not⟩)
      · push Not at hall_not
        obtain ⟨j, hrj⟩ := hall_not
        have hij : j = i := by
          by_contra hji
          exact Finset.disjoint_left.mp (hH_disj hji) (hrj hnr) hn_H
        subst hij
        exact hnot_u.1 (Finset.mem_filter.mpr ⟨hrI, hrj⟩)
    rw [seqVal_coordProj, seqRestrict_apply]
    split_ifs
    · exact hsupp r n hn_not_r
    · rfl
  rw [heq_on_supp]
  exact (pairFunc_add_le (cs i) _ _).trans
    (add_le_add le_rfl (pairFunc_finset_sum_le I_hit (cs i) _))

/-! ### Section 3: Abstract Block-Induction Engine -/

/-- Structural induction engine on `IsValidFunc Ψ` bounding
`pairFunc Ψ (∑ r ∈ I, coordProj S (w r))` for any block sequence `w : Fin M → GowersSpace 𝕜`. -/
theorem abstract_block_pairFunc_le {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (p q : Fin M → ℕ) (hpq : ∀ r : Fin M, p r ≤ q r)
    (hsucc : ∀ ⦃r₁ r₂ : Fin M⦄, r₁ < r₂ → q r₁ < p r₂)
    (w : Fin M → GowersSpace 𝕜)
    (hsupp : ∀ (r : Fin M) (n : ℕ), n ∉ Finset.Icc (p r) (q r) → seqVal (w r) n = 0)
    {A : ℝ} (hA : 1 ≤ A) (hnorm : ∀ r : Fin M, ‖w r‖ ≤ A) (k₀ : ℕ)
    (h_avg_single : ∀ (S : Set ℕ) (r : Fin M) (m : ℕ), 2 ≤ m → m ≤ M →
      ∀ cs : Fin m → PreFunc, (∀ i, IsValidFunc (cs i)) → PairwiseBlockLt cs →
        pairFunc (.avg m cs) (coordProj S (w r)) ≤ 6 * A / schlumprechtWeight m)
    (h_avg_gt : ∀ (S : Set ℕ) (I : Finset (Fin M)), 2 ^ (224 * (k₀ + 1)) < I.card →
      ∀ m : ℕ, I.card < m → ∀ cs : Fin m → PreFunc, (∀ i, IsValidFunc (cs i)) →
        PairwiseBlockLt cs →
        pairFunc (.avg m cs) (∑ r ∈ I, coordProj S (w r)) ≤
          8 * A * ((I.card : ℝ) / schlumprechtWeight I.card))
    (h_special_gt : ∀ k' : ℕ, k' ∈ KSet → k₀ < k' → ∀ cs : Fin k' → PreFunc,
      IsValidFunc (.special k' cs) →
      (∀ (i : Fin k') (S' : Set ℕ) (I' : Finset (Fin M)), 1 ≤ I'.card →
        pairFunc (cs i) (∑ r ∈ I', coordProj S' (w r)) ≤
          300 * A * ((I'.card : ℝ) / schlumprechtWeight I'.card) +
            A * (schlumprechtWeight (2 ^ (224 * (k₀ + 1)))) ^ (2 : ℕ) *
              (I'.card : ℝ) / (schlumprechtWeight I'.card) ^ (2 : ℕ)) →
      ∀ (S : Set ℕ) (I : Finset (Fin M)), 2 ^ (224 * (k₀ + 1)) < I.card →
        pairFunc (.special k' cs) (∑ r ∈ I, coordProj S (w r)) ≤
          300 * A * ((I.card : ℝ) / schlumprechtWeight I.card) +
            A * (schlumprechtWeight (2 ^ (224 * (k₀ + 1)))) ^ (2 : ℕ) *
              (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ))
    {Ψ : PreFunc} (hΨ : IsValidFunc Ψ) (S : Set ℕ) (I : Finset (Fin M)) (hI : 1 ≤ I.card) :
    pairFunc Ψ (∑ r ∈ I, coordProj S (w r)) ≤
      300 * A * ((I.card : ℝ) / schlumprechtWeight I.card) +
        A * (schlumprechtWeight (2 ^ (224 * (k₀ + 1)))) ^ (2 : ℕ) *
          (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ) := by
  classical
  let N₀ : ℕ := 2 ^ (224 * (k₀ + 1))
  let B : ℝ := A * (schlumprechtWeight N₀) ^ (2 : ℕ)
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hB_nn : 0 ≤ B := by positivity
  have htriv : ∀ (φ : PreFunc), IsValidFunc φ → ∀ (S' : Set ℕ) (J : Finset (Fin M)),
      pairFunc φ (∑ r ∈ J, coordProj S' (w r)) ≤ A * (J.card : ℝ) := by
    intro φ hφ S' J
    calc pairFunc φ (∑ r ∈ J, coordProj S' (w r))
        ≤ ‖∑ r ∈ J, coordProj S' (w r)‖ := pairFunc_le_norm hφ _
      _ ≤ ∑ r ∈ J, ‖coordProj S' (w r)‖ := norm_sum_le J _
      _ ≤ ∑ _r ∈ J, A := Finset.sum_le_sum fun r _ ↦ (norm_coordProj_le S' (w r)).trans (hnorm r)
      _ = A * (J.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsmall : ∀ (φ : PreFunc), IsValidFunc φ → ∀ (S' : Set ℕ) (J : Finset (Fin M)),
      1 ≤ J.card → J.card ≤ N₀ →
      pairFunc φ (∑ r ∈ J, coordProj S' (w r)) ≤
        300 * A * ((J.card : ℝ) / schlumprechtWeight J.card) +
          B * (J.card : ℝ) / (schlumprechtWeight J.card) ^ (2 : ℕ) := by
    intro φ hφ S' J hJ1 hJN
    have hfn_pos : 0 < schlumprechtWeight J.card := schlumprechtWeight_pos hJ1
    have hfn_le : schlumprechtWeight J.card ≤ schlumprechtWeight N₀ :=
      schlumprechtWeight_mono hJN
    have hsq_le : (schlumprechtWeight J.card) ^ (2 : ℕ) ≤
        (schlumprechtWeight N₀) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hfn_pos.le hfn_le 2
    have h1 : A * (J.card : ℝ) ≤ B * (J.card : ℝ) / (schlumprechtWeight J.card) ^ (2 : ℕ) := by
      rw [le_div_iff₀ (pow_pos hfn_pos 2)]
      dsimp [B]
      calc A * (J.card : ℝ) * (schlumprechtWeight J.card) ^ (2 : ℕ)
          = A * (schlumprechtWeight J.card) ^ (2 : ℕ) * (J.card : ℝ) := by ring
        _ ≤ A * (schlumprechtWeight N₀) ^ (2 : ℕ) * (J.card : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq_le hA_pos.le) (Nat.cast_nonneg _)
    have hnonneg_first : 0 ≤ 300 * A * ((J.card : ℝ) / schlumprechtWeight J.card) := by
      have hdiv_nn : 0 ≤ (J.card : ℝ) / schlumprechtWeight J.card :=
        div_nonneg (Nat.cast_nonneg _) hfn_pos.le
      positivity
    exact (htriv φ hφ S' J).trans (by linarith)
  induction hΨ generalizing S I with
  | zero =>
    rw [pairFunc_zero]
    have hfn_pos : 0 < schlumprechtWeight I.card := schlumprechtWeight_pos hI
    positivity
  | basis b =>
    by_cases hleN : I.card ≤ N₀
    · exact hsmall (.basis b) (isValidFunc_basis b) S I hI hleN
    · push Not at hleN
      rw [pairFunc_basis, seqVal_finset_sum]
      have hcoord_le : ‖∑ r ∈ I, seqVal (coordProj S (w r)) b‖ ≤ A := by
        by_cases hex : ∃ r₀ ∈ I, b ∈ Finset.Icc (p r₀) (q r₀)
        · obtain ⟨r₀, hr₀I, hbr₀⟩ := hex
          rw [Finset.sum_eq_single r₀]
          · exact (coord_norm_le_norm _ b).trans ((norm_coordProj_le S (w r₀)).trans (hnorm r₀))
          · intro r _ hne
            have hnot : b ∉ Finset.Icc (p r) (q r) := by
              intro hbr
              have h1 := Finset.mem_Icc.mp hbr₀
              have h2 := Finset.mem_Icc.mp hbr
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have := hsucc hlt
                omega
              · have := hsucc hgt
                omega
            rw [seqVal_coordProj, seqRestrict_apply]
            split_ifs
            · exact hsupp r b hnot
            · rfl
          · intro hnot
            exact absurd hr₀I hnot
        · push Not at hex
          rw [Finset.sum_eq_zero]
          · rw [norm_zero]
            exact hA_pos.le
          · intro r hrI
            rw [seqVal_coordProj, seqRestrict_apply]
            split_ifs
            · exact hsupp r b (hex r hrI)
            · rfl
      have hdiv1 : 1 ≤ (I.card : ℝ) / schlumprechtWeight I.card :=
        one_le_div_schlumprechtWeight hI
      have hfn_pos : 0 < schlumprechtWeight I.card := schlumprechtWeight_pos hI
      have hB_term : 0 ≤ B * (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ) := by
        positivity
      have h300 : A ≤ 300 * A * ((I.card : ℝ) / schlumprechtWeight I.card) := by
        calc A = 1 * A * 1 := by ring
          _ ≤ (300 * A) * ((I.card : ℝ) / schlumprechtWeight I.card) :=
              mul_le_mul (by linarith) hdiv1 zero_le_one (by positivity)
      exact hcoord_le.trans (le_add_of_le_of_nonneg h300 hB_term)
  | restrict T φ hφ ih =>
    have heq : coordProj (T : Set ℕ) (∑ r ∈ I, coordProj S (w r)) =
        ∑ r ∈ I, coordProj ((T : Set ℕ) ∩ S) (w r) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun r _ ↦ coordProj_coordProj (T : Set ℕ) S (w r)
    rw [pairFunc_restrict, heq]
    exact ih ((T : Set ℕ) ∩ S) I hI
  | avg m cs hm hval hblk ih =>
    by_cases hleN : I.card ≤ N₀
    · exact hsmall (.avg m cs) (IsValidFunc.avg m cs hm hval hblk) S I hI hleN
    · push Not at hleN
      by_cases hgt : I.card < m
      · have h1 := h_avg_gt S I hleN m hgt cs hval hblk
        have hfn_pos : 0 < schlumprechtWeight I.card := schlumprechtWeight_pos hI
        have hdiv_nn : 0 ≤ (I.card : ℝ) / schlumprechtWeight I.card :=
          div_nonneg (Nat.cast_nonneg _) hfn_pos.le
        have hB_term : 0 ≤ B * (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ) := by
          positivity
        exact h1.trans (le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_right (by linarith) hdiv_nn) hB_term)
      · have hm_le_n : m ≤ I.card := not_lt.mp hgt
        have hn_le_M : I.card ≤ M := by
          calc I.card ≤ (Finset.univ : Finset (Fin M)).card :=
                Finset.card_le_card (Finset.subset_univ I)
            _ = M := Fintype.card_fin M
        obtain ⟨I_in, I_hit, hcard_in, hcard_hit, hsplit⟩ :=
          split_blocks_against_children p q hpq hsucc w hsupp cs hblk S I
        have hfm_pos : 0 < schlumprechtWeight m := schlumprechtWeight_pos (by omega)
        have hfn_pos : 0 < schlumprechtWeight I.card := schlumprechtWeight_pos hI
        have hexp : pairFunc (.avg m cs) (∑ r ∈ I, coordProj S (w r)) ≤
            (1 / schlumprechtWeight m) *
              (∑ i : Fin m, pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r))) +
            ∑ r ∈ I_hit, pairFunc (.avg m cs) (coordProj S (w r)) := by
          rw [pairFunc_avg (by omega)]
          calc (1 / schlumprechtWeight m) *
                ∑ i : Fin m, pairFunc (cs i) (∑ r ∈ I, coordProj S (w r))
              ≤ (1 / schlumprechtWeight m) *
                  ∑ i : Fin m, (pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r)) +
                    ∑ r ∈ I_hit, pairFunc (cs i) (coordProj S (w r))) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsplit i)
                  (one_div_nonneg.mpr hfm_pos.le)
            _ = (1 / schlumprechtWeight m) *
                  (∑ i : Fin m, pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r))) +
                ∑ r ∈ I_hit, pairFunc (.avg m cs) (coordProj S (w r)) := by
                rw [Finset.sum_add_distrib, mul_add]
                congr 1
                rw [Finset.sum_comm, Finset.mul_sum]
                exact Finset.sum_congr rfl fun r _ ↦ (pairFunc_avg (by omega) cs _).symm
        have hhit_bound : ∑ r ∈ I_hit, pairFunc (.avg m cs) (coordProj S (w r)) ≤
            12 * A * ((I.card : ℝ) / schlumprechtWeight I.card) := by
          calc ∑ r ∈ I_hit, pairFunc (.avg m cs) (coordProj S (w r))
              ≤ ∑ _r ∈ I_hit, (6 * A / schlumprechtWeight m) :=
                Finset.sum_le_sum fun r _ ↦
                  h_avg_single S r m hm (hm_le_n.trans hn_le_M) cs hval hblk
            _ = (I_hit.card : ℝ) * (6 * A / schlumprechtWeight m) := by simp
            _ ≤ (2 * (m : ℝ)) * (6 * A / schlumprechtWeight m) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast hcard_hit
            _ = 12 * A * ((m : ℝ) / schlumprechtWeight m) := by ring
            _ ≤ 12 * A * ((I.card : ℝ) / schlumprechtWeight I.card) :=
                mul_le_mul_of_nonneg_left (div_schlumprechtWeight_mono (by omega) hm_le_n)
                  (by positivity)
        let Large : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦
          (7 / 8 : ℝ) * schlumprechtWeight I.card ≤ schlumprechtWeight (I_in i).card
        let Small : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦
          ¬ (7 / 8 : ℝ) * schlumprechtWeight I.card ≤ schlumprechtWeight (I_in i).card
        have hpart : (∑ i : Fin m, pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r))) =
            (∑ i ∈ Large, pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r))) +
            (∑ i ∈ Small, pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r))) :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun i : Fin m ↦
              (7 / 8 : ℝ) * schlumprechtWeight I.card ≤ schlumprechtWeight (I_in i).card) _).symm
        have hLarge_bound : (1 / schlumprechtWeight m) *
            (∑ i ∈ Large, pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r))) ≤
            (1600 / 7 : ℝ) * A * ((I.card : ℝ) / schlumprechtWeight I.card) +
              (128 / 147 : ℝ) * B * (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ) := by
          have hfm_ge : (3 / 2 : ℝ) < schlumprechtWeight m :=
            lt_of_lt_of_le three_halves_lt_schlumprechtWeight_two (schlumprechtWeight_mono hm)
          have hinv_fm : 1 / schlumprechtWeight m ≤ (2 / 3 : ℝ) := by
            rw [div_le_div_iff₀ hfm_pos (by norm_num)]
            linarith
          have hterm : ∀ i ∈ Large,
              pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r)) ≤
                ((2400 / 7 : ℝ) * A / schlumprechtWeight I.card +
                  (64 / 49 : ℝ) * B / (schlumprechtWeight I.card) ^ (2 : ℕ)) *
                  ((I_in i).card : ℝ) := by
            intro i hi
            have hf_ge : (7 / 8 : ℝ) * schlumprechtWeight I.card ≤
                schlumprechtWeight (I_in i).card := (Finset.mem_filter.mp hi).2
            have hf_pos : 0 < schlumprechtWeight (I_in i).card :=
              lt_of_lt_of_le (by positivity) hf_ge
            have hni_ge1 : 1 ≤ (I_in i).card := one_le_of_schlumprechtWeight_pos hf_pos
            have hih := ih i S (I_in i) hni_ge1
            have hinv1 : 1 / schlumprechtWeight (I_in i).card ≤
                (8 / 7 : ℝ) / schlumprechtWeight I.card := by
              rw [div_le_div_iff₀ hf_pos hfn_pos]
              linarith
            have hinv2 : 1 / (schlumprechtWeight (I_in i).card) ^ (2 : ℕ) ≤
                (64 / 49 : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ) := by
              rw [div_le_div_iff₀ (pow_pos hf_pos 2) (pow_pos hfn_pos 2)]
              have hsq : ((7 / 8 : ℝ) * schlumprechtWeight I.card) ^ (2 : ℕ) ≤
                  (schlumprechtWeight (I_in i).card) ^ (2 : ℕ) :=
                pow_le_pow_left₀ (by positivity) hf_ge 2
              linarith
            calc pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r))
                ≤ 300 * A * ((I_in i).card : ℝ) * (1 / schlumprechtWeight (I_in i).card) +
                    B * ((I_in i).card : ℝ) *
                      (1 / (schlumprechtWeight (I_in i).card) ^ (2 : ℕ)) := by
                  refine hih.trans_eq ?_
                  ring
              _ ≤ 300 * A * ((I_in i).card : ℝ) * ((8 / 7 : ℝ) / schlumprechtWeight I.card) +
                    B * ((I_in i).card : ℝ) *
                      ((64 / 49 : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ)) :=
                  add_le_add
                    (mul_le_mul_of_nonneg_left hinv1 (by positivity))
                    (mul_le_mul_of_nonneg_left hinv2 (by positivity))
              _ = ((2400 / 7 : ℝ) * A / schlumprechtWeight I.card +
                    (64 / 49 : ℝ) * B / (schlumprechtWeight I.card) ^ (2 : ℕ)) *
                    ((I_in i).card : ℝ) := by ring
          have hsum_L : ∑ i ∈ Large, ((I_in i).card : ℝ) ≤ (I.card : ℝ) := by
            calc ∑ i ∈ Large, ((I_in i).card : ℝ)
                ≤ ∑ i : Fin m, ((I_in i).card : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    fun _ _ _ ↦ Nat.cast_nonneg _
              _ ≤ (I.card : ℝ) := by
                  rw [← Nat.cast_sum]
                  exact Nat.cast_le.mpr hcard_in
          let C_L : ℝ := (2400 / 7 : ℝ) * A / schlumprechtWeight I.card +
            (64 / 49 : ℝ) * B / (schlumprechtWeight I.card) ^ (2 : ℕ)
          have hCL_nn : 0 ≤ C_L := by positivity
          calc (1 / schlumprechtWeight m) *
                (∑ i ∈ Large, pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r)))
              ≤ (2 / 3 : ℝ) * ∑ i ∈ Large, C_L * ((I_in i).card : ℝ) :=
                mul_le_mul hinv_fm (Finset.sum_le_sum hterm)
                  (Finset.sum_nonneg fun i _ ↦ pairFunc_nonneg _ _) (by norm_num)
            _ = (2 / 3 : ℝ) * C_L * ∑ i ∈ Large, ((I_in i).card : ℝ) := by
                rw [← Finset.mul_sum, mul_assoc]
            _ ≤ (2 / 3 : ℝ) * C_L * (I.card : ℝ) :=
                mul_le_mul_of_nonneg_left hsum_L (by positivity)
            _ = (1600 / 7 : ℝ) * A * ((I.card : ℝ) / schlumprechtWeight I.card) +
                  (128 / 147 : ℝ) * B * (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ) := by
                dsimp [C_L]
                ring
        have hSmall_bound : (1 / schlumprechtWeight m) *
            (∑ i ∈ Small, pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r))) ≤
            16 * A * ((I.card : ℝ) / schlumprechtWeight I.card) := by
          have hsum_triv : ∑ i ∈ Small, pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r)) ≤
              A * ∑ i ∈ Small, ((I_in i).card : ℝ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ ↦ htriv (cs i) (hval i) S (I_in i)
          by_cases hfm_big : (1 / 16 : ℝ) * schlumprechtWeight I.card ≤ schlumprechtWeight m
          · have hinv_m : 1 / schlumprechtWeight m ≤ 16 / schlumprechtWeight I.card := by
              rw [div_le_div_iff₀ hfm_pos hfn_pos]
              linarith
            have hsum_S : ∑ i ∈ Small, ((I_in i).card : ℝ) ≤ (I.card : ℝ) := by
              calc ∑ i ∈ Small, ((I_in i).card : ℝ)
                  ≤ ∑ i : Fin m, ((I_in i).card : ℝ) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                      fun _ _ _ ↦ Nat.cast_nonneg _
                _ ≤ (I.card : ℝ) := by
                    rw [← Nat.cast_sum]
                    exact Nat.cast_le.mpr hcard_in
            calc (1 / schlumprechtWeight m) *
                  (∑ i ∈ Small, pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r)))
                ≤ (16 / schlumprechtWeight I.card) * (A * (I.card : ℝ)) :=
                  mul_le_mul hinv_m
                    (hsum_triv.trans (mul_le_mul_of_nonneg_left hsum_S hA_pos.le))
                    (Finset.sum_nonneg fun i _ ↦ pairFunc_nonneg _ _) (by positivity)
              _ = 16 * A * ((I.card : ℝ) / schlumprechtWeight I.card) := by ring
          · push Not at hfm_big
            have hn224 : 2 ^ 224 ≤ I.card :=
              le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hleN.le
            have hcard_S : Small.card ≤ m :=
              (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin m)
            have hpow_sum := sum_lt_pow_le_div_schlumprechtWeight hn224 hfm_big Small hcard_S
              (fun i ↦ (I_in i).card) (fun i hi ↦ not_le.mp (Finset.mem_filter.mp hi).2)
            have hinv_le1 : 1 / schlumprechtWeight m ≤ 1 :=
              (div_le_one hfm_pos).mpr (one_le_schlumprechtWeight (by omega))
            have hdiv_nn : 0 ≤ (I.card : ℝ) / schlumprechtWeight I.card :=
              div_nonneg (Nat.cast_nonneg _) hfn_pos.le
            calc (1 / schlumprechtWeight m) *
                  (∑ i ∈ Small, pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r)))
                ≤ 1 * (A * ((I.card : ℝ) / schlumprechtWeight I.card)) :=
                  mul_le_mul hinv_le1
                    (hsum_triv.trans (mul_le_mul_of_nonneg_left hpow_sum hA_pos.le))
                    (Finset.sum_nonneg fun i _ ↦ pairFunc_nonneg _ _) zero_le_one
              _ = A * ((I.card : ℝ) / schlumprechtWeight I.card) := one_mul _
              _ ≤ 16 * A * ((I.card : ℝ) / schlumprechtWeight I.card) :=
                  mul_le_mul_of_nonneg_right (by linarith) hdiv_nn
        rw [hpart, mul_add] at hexp
        have hdiv_nn : 0 ≤ A * ((I.card : ℝ) / schlumprechtWeight I.card) :=
          mul_nonneg hA_pos.le (div_nonneg (Nat.cast_nonneg _) hfn_pos.le)
        have hB_div_nn : 0 ≤ B * (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ) := by
          positivity
        calc pairFunc (.avg m cs) (∑ r ∈ I, coordProj S (w r))
            ≤ ((1600 / 7 : ℝ) * A * ((I.card : ℝ) / schlumprechtWeight I.card) +
                (128 / 147 : ℝ) * B * (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ)) +
              16 * A * ((I.card : ℝ) / schlumprechtWeight I.card) +
              12 * A * ((I.card : ℝ) / schlumprechtWeight I.card) :=
              hexp.trans (add_le_add (add_le_add hLarge_bound hSmall_bound) hhit_bound)
          _ = (1796 / 7 : ℝ) * (A * ((I.card : ℝ) / schlumprechtWeight I.card)) +
              (128 / 147 : ℝ) * (B * (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ)) := by
              ring
          _ ≤ 300 * (A * ((I.card : ℝ) / schlumprechtWeight I.card)) +
              1 * (B * (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ)) :=
              add_le_add (mul_le_mul_of_nonneg_right (by norm_num) hdiv_nn)
                (mul_le_mul_of_nonneg_right (by norm_num) hB_div_nn)
          _ = 300 * A * ((I.card : ℝ) / schlumprechtWeight I.card) +
              A * (schlumprechtWeight (2 ^ (224 * (k₀ + 1)))) ^ (2 : ℕ) *
                (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ) := by
              dsimp only [B, N₀]
              ring
  | special k' cs hk' hval h0 hstep hblk ih =>
    by_cases hleN : I.card ≤ N₀
    · exact hsmall (.special k' cs) (IsValidFunc.special k' cs hk' hval h0 hstep hblk) S I hI hleN
    · push Not at hleN
      by_cases hgt : k₀ < k'
      · exact h_special_gt k' hk' hgt cs
          (IsValidFunc.special k' cs hk' hval h0 hstep hblk) ih S I hleN
      · have hk'_le : k' ≤ k₀ := not_lt.mp hgt
        obtain ⟨I_in, I_hit, hcard_in, hcard_hit, hsplit⟩ :=
          split_blocks_against_children p q hpq hsucc w hsupp cs hblk S I
        have hsqrt_gt10 : 10 < Real.sqrt (schlumprechtWeight k') :=
          ten_lt_sqrt_schlumprechtWeight_of_mem_kSet hk'
        have hsqrt_pos : 0 < Real.sqrt (schlumprechtWeight k') :=
          lt_trans (by norm_num) hsqrt_gt10
        have hfn_pos : 0 < schlumprechtWeight I.card := schlumprechtWeight_pos hI
        have hmul_sqrt := mul_sqrt_le_div_schlumprechtWeight hleN.le
        have hexp : pairFunc (.special k' cs) (∑ r ∈ I, coordProj S (w r)) ≤
            (1 / Real.sqrt (schlumprechtWeight k')) *
              (∑ i : Fin k', pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r))) +
            ∑ r ∈ I_hit, pairFunc (.special k' cs) (coordProj S (w r)) := by
          rw [pairFunc_special hk']
          calc (1 / Real.sqrt (schlumprechtWeight k')) *
                ∑ i : Fin k', pairFunc (cs i) (∑ r ∈ I, coordProj S (w r))
              ≤ (1 / Real.sqrt (schlumprechtWeight k')) *
                  ∑ i : Fin k', (pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r)) +
                    ∑ r ∈ I_hit, pairFunc (cs i) (coordProj S (w r))) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsplit i)
                  (one_div_nonneg.mpr hsqrt_pos.le)
            _ = (1 / Real.sqrt (schlumprechtWeight k')) *
                  (∑ i : Fin k', pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r))) +
                ∑ r ∈ I_hit, pairFunc (.special k' cs) (coordProj S (w r)) := by
                rw [Finset.sum_add_distrib, mul_add]
                congr 1
                rw [Finset.sum_comm, Finset.mul_sum]
                exact Finset.sum_congr rfl fun r _ ↦ (pairFunc_special hk' cs _).symm
        have hhit_bound : ∑ r ∈ I_hit, pairFunc (.special k' cs) (coordProj S (w r)) ≤
            A * ((I.card : ℝ) / schlumprechtWeight I.card) := by
          have hsqrt_ge1 : 1 ≤ Real.sqrt ((I.card : ℝ) + 1) := by
            rw [Real.le_sqrt zero_le_one (by positivity)]
            have : (0 : ℝ) ≤ (I.card : ℝ) := Nat.cast_nonneg _
            linarith
          have hk'_le_2k0 : (I_hit.card : ℝ) ≤
              2 * ((k₀ : ℝ) + 1) * Real.sqrt ((I.card : ℝ) + 1) := by
            have hc1 : (I_hit.card : ℝ) ≤ 2 * (k' : ℝ) := by exact_mod_cast hcard_hit
            have hc2 : (k' : ℝ) ≤ (k₀ : ℝ) := Nat.cast_le.mpr hk'_le
            have hc3 : (I_hit.card : ℝ) ≤ 2 * ((k₀ : ℝ) + 1) := by linarith
            calc (I_hit.card : ℝ) = (I_hit.card : ℝ) * 1 := (mul_one _).symm
              _ ≤ (2 * ((k₀ : ℝ) + 1)) * Real.sqrt ((I.card : ℝ) + 1) :=
                  mul_le_mul hc3 hsqrt_ge1 zero_le_one (by positivity)
          calc ∑ r ∈ I_hit, pairFunc (.special k' cs) (coordProj S (w r))
              ≤ ∑ r ∈ I_hit, A := Finset.sum_le_sum fun r _ ↦
                (pairFunc_le_norm (IsValidFunc.special k' cs hk' hval h0 hstep hblk) _).trans
                  ((norm_coordProj_le S (w r)).trans (hnorm r))
            _ = (I_hit.card : ℝ) * A := by simp
            _ ≤ (2 * ((k₀ : ℝ) + 1) * Real.sqrt ((I.card : ℝ) + 1)) * A :=
                mul_le_mul_of_nonneg_right hk'_le_2k0 hA_pos.le
            _ ≤ ((I.card : ℝ) / schlumprechtWeight I.card) * A :=
                mul_le_mul_of_nonneg_right hmul_sqrt hA_pos.le
            _ = A * ((I.card : ℝ) / schlumprechtWeight I.card) := mul_comm _ _
        let Large : Finset (Fin k') := Finset.univ.filter fun i : Fin k' ↦
          (1 / 2 : ℝ) * schlumprechtWeight I.card ≤ schlumprechtWeight (I_in i).card
        let Small : Finset (Fin k') := Finset.univ.filter fun i : Fin k' ↦
          ¬ (1 / 2 : ℝ) * schlumprechtWeight I.card ≤ schlumprechtWeight (I_in i).card
        have hpart : (∑ i : Fin k', pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r))) =
            (∑ i ∈ Large, pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r))) +
            (∑ i ∈ Small, pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r))) :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun i : Fin k' ↦
              (1 / 2 : ℝ) * schlumprechtWeight I.card ≤ schlumprechtWeight (I_in i).card) _).symm
        have hLarge_bound : (1 / Real.sqrt (schlumprechtWeight k')) *
            (∑ i ∈ Large, pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r))) ≤
            60 * A * ((I.card : ℝ) / schlumprechtWeight I.card) +
              (2 / 5 : ℝ) * B * (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ) := by
          have hinv_sq : 1 / Real.sqrt (schlumprechtWeight k') ≤ (1 / 10 : ℝ) := by
            rw [div_le_div_iff₀ hsqrt_pos (by norm_num)]
            linarith
          have hterm : ∀ i ∈ Large,
              pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r)) ≤
                (600 * A / schlumprechtWeight I.card +
                  4 * B / (schlumprechtWeight I.card) ^ (2 : ℕ)) * ((I_in i).card : ℝ) := by
            intro i hi
            have hf_ge : (1 / 2 : ℝ) * schlumprechtWeight I.card ≤
                schlumprechtWeight (I_in i).card := (Finset.mem_filter.mp hi).2
            have hf_pos : 0 < schlumprechtWeight (I_in i).card :=
              lt_of_lt_of_le (by positivity) hf_ge
            have hni_ge1 : 1 ≤ (I_in i).card := one_le_of_schlumprechtWeight_pos hf_pos
            have hih := ih i S (I_in i) hni_ge1
            have hinv1 : 1 / schlumprechtWeight (I_in i).card ≤
                2 / schlumprechtWeight I.card := by
              rw [div_le_div_iff₀ hf_pos hfn_pos]
              linarith
            have hinv2 : 1 / (schlumprechtWeight (I_in i).card) ^ (2 : ℕ) ≤
                4 / (schlumprechtWeight I.card) ^ (2 : ℕ) := by
              rw [div_le_div_iff₀ (pow_pos hf_pos 2) (pow_pos hfn_pos 2)]
              have hsq : ((1 / 2 : ℝ) * schlumprechtWeight I.card) ^ (2 : ℕ) ≤
                  (schlumprechtWeight (I_in i).card) ^ (2 : ℕ) :=
                pow_le_pow_left₀ (by positivity) hf_ge 2
              linarith
            calc pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r))
                ≤ 300 * A * ((I_in i).card : ℝ) * (1 / schlumprechtWeight (I_in i).card) +
                    B * ((I_in i).card : ℝ) *
                      (1 / (schlumprechtWeight (I_in i).card) ^ (2 : ℕ)) := by
                  refine hih.trans_eq ?_
                  ring
              _ ≤ 300 * A * ((I_in i).card : ℝ) * (2 / schlumprechtWeight I.card) +
                    B * ((I_in i).card : ℝ) * (4 / (schlumprechtWeight I.card) ^ (2 : ℕ)) :=
                  add_le_add
                    (mul_le_mul_of_nonneg_left hinv1 (by positivity))
                    (mul_le_mul_of_nonneg_left hinv2 (by positivity))
              _ = (600 * A / schlumprechtWeight I.card +
                    4 * B / (schlumprechtWeight I.card) ^ (2 : ℕ)) *
                    ((I_in i).card : ℝ) := by ring
          have hsum_L : ∑ i ∈ Large, ((I_in i).card : ℝ) ≤ (I.card : ℝ) := by
            calc ∑ i ∈ Large, ((I_in i).card : ℝ)
                ≤ ∑ i : Fin k', ((I_in i).card : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    fun _ _ _ ↦ Nat.cast_nonneg _
              _ ≤ (I.card : ℝ) := by
                  rw [← Nat.cast_sum]
                  exact Nat.cast_le.mpr hcard_in
          let C_L : ℝ := 600 * A / schlumprechtWeight I.card +
            4 * B / (schlumprechtWeight I.card) ^ (2 : ℕ)
          have hCL_nn : 0 ≤ C_L := by positivity
          calc (1 / Real.sqrt (schlumprechtWeight k')) *
                (∑ i ∈ Large, pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r)))
              ≤ (1 / 10 : ℝ) * ∑ i ∈ Large, C_L * ((I_in i).card : ℝ) :=
                mul_le_mul hinv_sq (Finset.sum_le_sum hterm)
                  (Finset.sum_nonneg fun i _ ↦ pairFunc_nonneg _ _) (by norm_num)
            _ = (1 / 10 : ℝ) * C_L * ∑ i ∈ Large, ((I_in i).card : ℝ) := by
                rw [← Finset.mul_sum, mul_assoc]
            _ ≤ (1 / 10 : ℝ) * C_L * (I.card : ℝ) :=
                mul_le_mul_of_nonneg_left hsum_L (by positivity)
            _ = 60 * A * ((I.card : ℝ) / schlumprechtWeight I.card) +
                  (2 / 5 : ℝ) * B * (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ) := by
                dsimp [C_L]
                ring
        have hSmall_bound : (1 / Real.sqrt (schlumprechtWeight k')) *
            (∑ i ∈ Small, pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r))) ≤
            A * ((I.card : ℝ) / schlumprechtWeight I.card) := by
          have hcard_le_sqrt : ∀ i ∈ Small,
              ((I_in i).card : ℝ) ≤ Real.sqrt ((I.card : ℝ) + 1) :=
            fun i hi ↦ le_sqrt_of_lt_half_schlumprechtWeight
              (not_le.mp (Finset.mem_filter.mp hi).2)
          have hsum_S : ∑ i ∈ Small, pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r)) ≤
              A * ((I.card : ℝ) / schlumprechtWeight I.card) := by
            have hcard_Small : (Small.card : ℝ) ≤ 2 * ((k₀ : ℝ) + 1) := by
              have h1 : Small.card ≤ k' :=
                (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin k')
              have h2 : (Small.card : ℝ) ≤ (k₀ : ℝ) := Nat.cast_le.mpr (h1.trans hk'_le)
              have : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
              linarith
            calc ∑ i ∈ Small, pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r))
                ≤ ∑ i ∈ Small, A * ((I_in i).card : ℝ) :=
                  Finset.sum_le_sum fun i _ ↦ htriv (cs i) (hval i) S (I_in i)
              _ ≤ ∑ _i ∈ Small, A * Real.sqrt ((I.card : ℝ) + 1) :=
                  Finset.sum_le_sum fun i hi ↦
                    mul_le_mul_of_nonneg_left (hcard_le_sqrt i hi) hA_pos.le
              _ = A * ((Small.card : ℝ) * Real.sqrt ((I.card : ℝ) + 1)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  ring
              _ ≤ A * (2 * ((k₀ : ℝ) + 1) * Real.sqrt ((I.card : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hcard_Small (Real.sqrt_nonneg _)) hA_pos.le
              _ ≤ A * ((I.card : ℝ) / schlumprechtWeight I.card) :=
                  mul_le_mul_of_nonneg_left hmul_sqrt hA_pos.le
          have hinv_le1 : 1 / Real.sqrt (schlumprechtWeight k') ≤ 1 :=
            (div_le_one hsqrt_pos).mpr (by linarith)
          calc (1 / Real.sqrt (schlumprechtWeight k')) *
                (∑ i ∈ Small, pairFunc (cs i) (∑ r ∈ I_in i, coordProj S (w r)))
              ≤ 1 * (A * ((I.card : ℝ) / schlumprechtWeight I.card)) :=
                mul_le_mul hinv_le1 hsum_S
                  (Finset.sum_nonneg fun i _ ↦ pairFunc_nonneg _ _) zero_le_one
            _ = A * ((I.card : ℝ) / schlumprechtWeight I.card) := one_mul _
        rw [hpart, mul_add] at hexp
        have hdiv_nn : 0 ≤ A * ((I.card : ℝ) / schlumprechtWeight I.card) :=
          mul_nonneg hA_pos.le (div_nonneg (Nat.cast_nonneg _) hfn_pos.le)
        have hB_div_nn : 0 ≤ B * (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ) := by
          positivity
        calc pairFunc (.special k' cs) (∑ r ∈ I, coordProj S (w r))
            ≤ (60 * A * ((I.card : ℝ) / schlumprechtWeight I.card) +
                (2 / 5 : ℝ) * B * (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ)) +
              A * ((I.card : ℝ) / schlumprechtWeight I.card) +
              A * ((I.card : ℝ) / schlumprechtWeight I.card) :=
              hexp.trans (add_le_add (add_le_add hLarge_bound hSmall_bound) hhit_bound)
          _ = 62 * (A * ((I.card : ℝ) / schlumprechtWeight I.card)) +
              (2 / 5 : ℝ) * (B * (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ)) := by
              ring
          _ ≤ 300 * (A * ((I.card : ℝ) / schlumprechtWeight I.card)) +
              1 * (B * (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ)) :=
              add_le_add (mul_le_mul_of_nonneg_right (by norm_num) hdiv_nn)
                (mul_le_mul_of_nonneg_right (by norm_num) hB_div_nn)
          _ = 300 * A * ((I.card : ℝ) / schlumprechtWeight I.card) +
              A * (schlumprechtWeight (2 ^ (224 * (k₀ + 1)))) ^ (2 : ℕ) *
                (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ) := by
              dsimp only [B, N₀]
              ring

end EstimatesAPI

end PaperLib.GowersTight
