module

public import PaperLib.Statistics.Nonparametric.SignedRank

/-!
# Up-Ranks, Two-Sample Wilcoxon Rank-Sum Statistics, and Tie-Block Variance

This module develops 1-based up-ranks `ProbabilityTheory.upRank` for finite samples in arbitrary
linear orders, the two-sample Wilcoxon rank-sum statistic `ProbabilityTheory.wrsStat` with its
shift-comparison decomposition, shift antitonicity, and exact plateau bounds, and the exact
tie-block variance identity for tie-averaged sample ranks `ProbabilityTheory.sampleRank`.

## Main declarations

- `ProbabilityTheory.upRank`, `ProbabilityTheory.upRank_def`, `ProbabilityTheory.upRank_apply`,
  `ProbabilityTheory.upRank_const`, `ProbabilityTheory.upRank_comp_equiv`,
  `ProbabilityTheory.upRank_strictMono_comp`, `ProbabilityTheory.one_le_upRank`,
  `ProbabilityTheory.upRank_le_card`, `ProbabilityTheory.upRank_mono`,
  `ProbabilityTheory.upRank_lt_of_lt`, `ProbabilityTheory.upRank_eq_of_eq`,
  `ProbabilityTheory.two_mul_sum_upRank_eq`, `ProbabilityTheory.sum_upRank_ge`,
  `ProbabilityTheory.sum_upRank_eq_iff_injective`,
  `ProbabilityTheory.sum_upRank_eq_of_injective`, `ProbabilityTheory.upRank_eq_sampleRank_add`,
  `ProbabilityTheory.sampleRank_le_upRank`, `ProbabilityTheory.upRank_eq_sampleRank_of_injective`,
  `ProbabilityTheory.measurable_upRank`: 1-based up-ranks, tie-adjusted rank-sum identities,
  comparison with midranks, and Borel measurability.
- `ProbabilityTheory.wrsStat`, `ProbabilityTheory.wrsStat_def`, `ProbabilityTheory.wrsStat_apply`,
  `ProbabilityTheory.wrsStat_zero_left`, `ProbabilityTheory.wrsStat_add_left`,
  `ProbabilityTheory.wrsStat_smul_left`, `ProbabilityTheory.wrsStat_comp_equiv`,
  `ProbabilityTheory.measurable_wrsStat`, `ProbabilityTheory.wrsStat_sub_smul_eq`,
  `ProbabilityTheory.antitone_wrsStat_sub_smul`, `ProbabilityTheory.wrsStat_sub_smul_le_and_ge`,
  `ProbabilityTheory.exists_tau_wrsStat_sub_smul_eq`, `ProbabilityTheory.wrsStat_sub_smul_bounds`,
  `ProbabilityTheory.nonempty_setOf_lt_wrsStat_sub_smul`,
  `ProbabilityTheory.bddAbove_setOf_lt_wrsStat_sub_smul`,
  `ProbabilityTheory.nonempty_setOf_wrsStat_sub_smul_lt`,
  `ProbabilityTheory.bddBelow_setOf_wrsStat_sub_smul_lt`,
  `ProbabilityTheory.sum_treated_pairs_eq_of_injOn`,
  `ProbabilityTheory.wrsStat_sub_smul_null_mean_mem_Ioo_of_injOn`: two-sample Wilcoxon rank-sum
  statistic, shift-comparison decomposition, shift antitonicity, and level-set bounds.
- `ProbabilityTheory.sum_sq_sub_mean_sampleRank_eq`,
  `ProbabilityTheory.sum_sq_sub_mean_sampleRank_eq_of_injective`,
  `ProbabilityTheory.sum_sq_sub_mean_sampleRank_ge_of_forall_le`,
  `ProbabilityTheory.sum_sq_sub_mean_sampleRank_le_and_ge`: exact tie-block variance identity for
  tie-averaged ranks and two-sided bounds in terms of the maximum tie-block size.
-/

public section

noncomputable section

open Finset

namespace ProbabilityTheory

/-! ### Up-Ranks -/

section UpRank

/-- The 1-based up-rank of entry `j` in a finite sample `x : ι → α` in a linear order, defined
as the number of sample entries `i` satisfying `x i ≤ x j`. -/
def upRank {ι : Type*} [Fintype ι] {α : Type*} [LinearOrder α] (x : ι → α) (j : ι) : ℝ :=
  (#{i : ι | x i ≤ x j} : ℝ)

/-- Unapplied unfolding identity for `ProbabilityTheory.upRank`. -/
lemma upRank_def {ι : Type*} [Fintype ι] {α : Type*} [LinearOrder α] (x : ι → α) :
    upRank x = fun j ↦ (#{i : ι | x i ≤ x j} : ℝ) := by
  rfl

/-- Pointwise evaluation identity for `ProbabilityTheory.upRank`. -/
@[simp]
lemma upRank_apply {ι : Type*} [Fintype ι] {α : Type*} [LinearOrder α] (x : ι → α) (j : ι) :
    upRank x j = (#{i : ι | x i ≤ x j} : ℝ) := by
  rfl

/-- Every coordinate of a constant sample has up-rank equal to the sample size. -/
theorem upRank_const {ι : Type*} [Fintype ι] {α : Type*} [LinearOrder α] (c : α) (j : ι) :
    upRank (fun _ : ι ↦ c) j = (Fintype.card ι : ℝ) := by
  simp [upRank_apply]

/-- Reindexing a sample by an equivalence `e : ι' ≃ ι` transforms up-ranks equivariantly. -/
theorem upRank_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] {α : Type*} [LinearOrder α]
    (e : ι' ≃ ι) (x : ι → α) (j : ι') :
    upRank (x ∘ e) j = upRank x (e j) := by
  have hcard : #{i : ι' | (x ∘ e) i ≤ (x ∘ e) j} = #{i : ι | x i ≤ x (e j)} :=
    Finset.card_equiv e (by simp)
  rw [upRank_apply, upRank_apply, hcard]

/-- Composing a sample with a strictly monotone map preserves all up-ranks. -/
theorem upRank_strictMono_comp {ι : Type*} [Fintype ι] {α β : Type*} [LinearOrder α]
    [LinearOrder β] {f : α → β} (hf : StrictMono f) (x : ι → α) (j : ι) :
    upRank (f ∘ x) j = upRank x j := by
  have hcard : #{i : ι | (f ∘ x) i ≤ (f ∘ x) j} = #{i : ι | x i ≤ x j} := by
    congr 1; ext i; simp [hf.le_iff_le]
  rw [upRank_apply, upRank_apply, hcard]

/-- Every up-rank is at least `1`. -/
theorem one_le_upRank {ι : Type*} [Fintype ι] {α : Type*} [LinearOrder α]
    (x : ι → α) (j : ι) :
    1 ≤ upRank x j := by
  have hmem : j ∈ Finset.univ.filter (fun i : ι ↦ x i ≤ x j) := by simp
  have hle : 1 ≤ #{i : ι | x i ≤ x j} := Finset.one_le_card.mpr ⟨j, hmem⟩
  rw [upRank_apply]
  exact_mod_cast hle

/-- Every up-rank is at most the sample size `Fintype.card ι`. -/
theorem upRank_le_card {ι : Type*} [Fintype ι] {α : Type*} [LinearOrder α]
    (x : ι → α) (j : ι) :
    upRank x j ≤ (Fintype.card ι : ℝ) := by
  have hle : #{i : ι | x i ≤ x j} ≤ Fintype.card ι :=
    (Finset.card_le_univ _).trans_eq Finset.card_univ
  rw [upRank_apply]
  exact_mod_cast hle

/-- Up-ranks are monotone with respect to observation values. -/
theorem upRank_mono {ι : Type*} [Fintype ι] {α : Type*} [LinearOrder α]
    {x : ι → α} {i j : ι} (h : x i ≤ x j) :
    upRank x i ≤ upRank x j := by
  have hsub :
      Finset.univ.filter (fun k : ι ↦ x k ≤ x i) ⊆
        Finset.univ.filter (fun k : ι ↦ x k ≤ x j) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.trans h
  rw [upRank_apply, upRank_apply]
  exact_mod_cast Finset.card_le_card hsub

/-- Strictly smaller sample entries have strictly smaller up-ranks. -/
theorem upRank_lt_of_lt {ι : Type*} [Fintype ι] {α : Type*} [LinearOrder α]
    {x : ι → α} {i j : ι} (h : x i < x j) :
    upRank x i < upRank x j := by
  have hssub :
      Finset.univ.filter (fun k : ι ↦ x k ≤ x i) ⊂
        Finset.univ.filter (fun k : ι ↦ x k ≤ x j) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨j, by simp, by simp [h.not_ge]⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.trans h.le
  rw [upRank_apply, upRank_apply]
  exact_mod_cast Finset.card_lt_card hssub

/-- Equal sample entries have equal up-ranks. -/
theorem upRank_eq_of_eq {ι : Type*} [Fintype ι] {α : Type*} [LinearOrder α]
    {x : ι → α} {i j : ι} (h : x i = x j) :
    upRank x i = upRank x j := by
  simp only [upRank_apply, h]

/-- Twice the sum of all up-ranks equals `|ι| * (|ι| + 1)` plus the number of ordered
off-diagonal tied pairs `(i, j)` with `i ≠ j` and `x i = x j`. -/
theorem two_mul_sum_upRank_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [LinearOrder α] (x : ι → α) :
    2 * ∑ j : ι, upRank x j =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) +
        (#{p : ι × ι | p.1 ≠ p.2 ∧ x p.1 = x p.2} : ℝ) := by
  have hnat :
      2 * ∑ j : ι, #{i : ι | x i ≤ x j} =
        Fintype.card ι * (Fintype.card ι + 1) +
          #{p : ι × ι | p.1 ≠ p.2 ∧ x p.1 = x p.2} := by
    have hsum1 :
        2 * ∑ j : ι, #{i : ι | x i ≤ x j} =
          ∑ p : ι × ι,
            ((if x p.1 ≤ x p.2 then 1 else 0) + (if x p.2 ≤ x p.1 then 1 else 0)) := by
      have hl :
          ∑ j : ι, #{i : ι | x i ≤ x j} = ∑ p : ι × ι, if x p.1 ≤ x p.2 then 1 else 0 := by
        simp_rw [Finset.card_filter, Fintype.sum_prod_type]
        exact Finset.sum_comm
      have hr :
          ∑ j : ι, #{i : ι | x i ≤ x j} = ∑ p : ι × ι, if x p.2 ≤ x p.1 then 1 else 0 := by
        simp_rw [Finset.card_filter, Fintype.sum_prod_type]
      rw [two_mul]
      nth_rw 1 [hl]
      rw [hr, ← Finset.sum_add_distrib]
    have hpoint :
        ∀ p : ι × ι,
          (if x p.1 ≤ x p.2 then (1 : ℕ) else 0) + (if x p.2 ≤ x p.1 then 1 else 0) =
            1 + (if p.1 = p.2 then 1 else 0) +
              (if p.1 ≠ p.2 ∧ x p.1 = x p.2 then 1 else 0) := by
      intro p
      by_cases hp : p.1 = p.2
      · simp [hp]
      · rcases lt_trichotomy (x p.1) (x p.2) with h | h | h
        · simp [hp, h.le, h.not_ge, h.ne]
        · simp [hp, h]
        · simp [hp, h.le, h.not_ge, h.ne']
    rw [hsum1, Finset.sum_congr rfl fun p _ ↦ hpoint p, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have hcard_univ : (∑ _p : ι × ι, (1 : ℕ)) = Fintype.card ι * Fintype.card ι := by
      simp [Fintype.card_prod]
    have hcard_diag : (∑ p : ι × ι, if p.1 = p.2 then (1 : ℕ) else 0) = Fintype.card ι := by
      rw [Fintype.sum_prod_type]
      simp
    have hcard_tie :
        (∑ p : ι × ι, if p.1 ≠ p.2 ∧ x p.1 = x p.2 then (1 : ℕ) else 0) =
          #{p : ι × ι | p.1 ≠ p.2 ∧ x p.1 = x p.2} := by
      rw [Finset.card_filter]
    rw [hcard_univ, hcard_diag, hcard_tie]
    ring
  have hcast :
      (2 : ℝ) * ∑ j : ι, upRank x j =
        (↑(2 * ∑ j : ι, #{i : ι | x i ≤ x j}) : ℝ) := by
    simp [upRank_apply, Nat.cast_sum]
  rw [hcast, hnat]
  push_cast
  ring

/-- The sum of all up-ranks is at least `|ι| * (|ι| + 1) / 2`. -/
theorem sum_upRank_ge {ι : Type*} [Fintype ι] {α : Type*} [LinearOrder α] (x : ι → α) :
    (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2 ≤ ∑ j : ι, upRank x j := by
  classical
  have h := two_mul_sum_upRank_eq x
  have hnonneg : (0 : ℝ) ≤ (#{p : ι × ι | p.1 ≠ p.2 ∧ x p.1 = x p.2} : ℝ) := Nat.cast_nonneg _
  linarith

/-- The sum of up-ranks achieves its lower bound `|ι| * (|ι| + 1) / 2` if and only if the
sample `x` is injective (tie-free). -/
theorem sum_upRank_eq_iff_injective {ι : Type*} [Fintype ι] {α : Type*} [LinearOrder α]
    (x : ι → α) :
    ∑ j : ι, upRank x j = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2 ↔
      Function.Injective x := by
  classical
  have h := two_mul_sum_upRank_eq x
  constructor
  · intro hsum i j hij
    by_contra hne
    have hpos : (0 : ℝ) < (#{p : ι × ι | p.1 ≠ p.2 ∧ x p.1 = x p.2} : ℝ) := by
      have hcard : 0 < #{p : ι × ι | p.1 ≠ p.2 ∧ x p.1 = x p.2} :=
        Finset.card_pos.mpr ⟨(i, j), by simp [hne, hij]⟩
      exact_mod_cast hcard
    linarith
  · intro hx
    have hempty : Finset.univ.filter (fun p : ι × ι ↦ p.1 ≠ p.2 ∧ x p.1 = x p.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ hp
      exact hp.1 (hx hp.2)
    rw [hempty, Finset.card_empty, Nat.cast_zero, add_zero] at h
    linarith

/-- For an injective sample `x`, the sum of up-ranks equals `|ι| * (|ι| + 1) / 2`. -/
theorem sum_upRank_eq_of_injective {ι : Type*} [Fintype ι] {α : Type*} [LinearOrder α]
    {x : ι → α} (hx : Function.Injective x) :
    ∑ j : ι, upRank x j = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2 :=
  (sum_upRank_eq_iff_injective x).mpr hx

/-- Comparison between 1-based up-rank and tie-averaged sample rank on `Fin n → ℝ`:
`upRank x i = sampleRank x i + (#{j | x j = x i} - 1) / 2`. -/
theorem upRank_eq_sampleRank_add {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    upRank x i = sampleRank x i + ((#{j : Fin n | x j = x i} : ℝ) - 1) / 2 := by
  have hdisj :
      Disjoint (Finset.univ.filter (fun j : Fin n ↦ x j < x i))
        (Finset.univ.filter (fun j : Fin n ↦ x j = x i)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    exact hj1.ne hj2
  have hunion :
      Finset.univ.filter (fun j : Fin n ↦ x j ≤ x i) =
        Finset.univ.filter (fun j : Fin n ↦ x j < x i) ∪
          Finset.univ.filter (fun j : Fin n ↦ x j = x i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]
    exact le_iff_lt_or_eq
  have hcard :
      (#{j : Fin n | x j ≤ x i} : ℝ) =
        (#{j : Fin n | x j < x i} : ℝ) + (#{j : Fin n | x j = x i} : ℝ) := by
    have hn :
        #{j : Fin n | x j ≤ x i} =
          #{j : Fin n | x j < x i} + #{j : Fin n | x j = x i} := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    exact_mod_cast hn
  rw [upRank_apply, hcard, sampleRank_def]
  ring

/-- Every tie-averaged sample rank is at most the corresponding up-rank. -/
theorem sampleRank_le_upRank {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    sampleRank x i ≤ upRank x i := by
  have hcard : (1 : ℝ) ≤ (#{j : Fin n | x j = x i} : ℝ) := by
    have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ x j = x i) := by simp
    exact_mod_cast Finset.one_le_card.mpr ⟨i, hmem⟩
  rw [upRank_eq_sampleRank_add]
  linarith

/-- On an injective sample `x : Fin n → ℝ`, up-ranks coincide with tie-averaged sample ranks. -/
theorem upRank_eq_sampleRank_of_injective {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (i : Fin n) :
    upRank x i = sampleRank x i := by
  have heq : Finset.univ.filter (fun j : Fin n ↦ x j = x i) = {i} := by
    ext j; simp [hx.eq_iff]
  rw [upRank_eq_sampleRank_add, heq, Finset.card_singleton]
  norm_num

/-- For every coordinate `i : ι`, `x ↦ upRank x i` is Borel measurable on `ι → ℝ`. -/
theorem measurable_upRank {ι : Type*} [Fintype ι] (i : ι) :
    Measurable (fun x : ι → ℝ ↦ upRank x i) := by
  have hsum :
      (fun x : ι → ℝ ↦ upRank x i) =
        fun x ↦ ∑ j : ι, if x j ≤ x i then (1 : ℝ) else 0 := by
    ext x
    rw [upRank_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [hsum]
  exact Finset.measurable_sum _ fun j _ ↦
    Measurable.ite (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i))
      measurable_const measurable_const

end UpRank

/-! ### Two-Sample Wilcoxon Rank-Sum Statistic and Shift Antitonicity -/

section WilcoxonRankSum

/-- The two-sample Wilcoxon rank-sum statistic `∑ j, z j * upRank v j` weighting the up-ranks of
`v : ι → α` by indicator or weight vector `z : ι → ℝ`. -/
def wrsStat {ι : Type*} [Fintype ι] {α : Type*} [LinearOrder α]
    (z : ι → ℝ) (v : ι → α) : ℝ :=
  ∑ j : ι, z j * upRank v j

/-- Unapplied unfolding identity for `ProbabilityTheory.wrsStat`. -/
lemma wrsStat_def {ι : Type*} [Fintype ι] {α : Type*} [LinearOrder α] (z : ι → ℝ) :
    wrsStat (α := α) z = fun v ↦ ∑ j : ι, z j * upRank v j := by
  rfl

/-- Pointwise evaluation identity for `ProbabilityTheory.wrsStat`. -/
@[simp]
lemma wrsStat_apply {ι : Type*} [Fintype ι] {α : Type*} [LinearOrder α]
    (z : ι → ℝ) (v : ι → α) :
    wrsStat z v = ∑ j : ι, z j * upRank v j := by
  rfl

/-- The Wilcoxon rank-sum statistic vanishes for zero weights. -/
theorem wrsStat_zero_left {ι : Type*} [Fintype ι] {α : Type*} [LinearOrder α] (v : ι → α) :
    wrsStat (0 : ι → ℝ) v = 0 := by
  simp [wrsStat_apply]

/-- Additivity of `ProbabilityTheory.wrsStat` in the weight vector. -/
theorem wrsStat_add_left {ι : Type*} [Fintype ι] {α : Type*} [LinearOrder α]
    (z₁ z₂ : ι → ℝ) (v : ι → α) :
    wrsStat (z₁ + z₂) v = wrsStat z₁ v + wrsStat z₂ v := by
  simp [wrsStat_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `ProbabilityTheory.wrsStat` in the weight vector. -/
theorem wrsStat_smul_left {ι : Type*} [Fintype ι] {α : Type*} [LinearOrder α]
    (c : ℝ) (z : ι → ℝ) (v : ι → α) :
    wrsStat (c • z) v = c * wrsStat z v := by
  simp [wrsStat_apply, mul_assoc, Finset.mul_sum]

/-- Reindexing both weights and observations by an equivalence `e : ι' ≃ ι` preserves
`ProbabilityTheory.wrsStat`. -/
theorem wrsStat_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] {α : Type*} [LinearOrder α]
    (e : ι' ≃ ι) (z : ι → ℝ) (v : ι → α) :
    wrsStat (z ∘ e) (v ∘ e) = wrsStat z v := by
  simp_rw [wrsStat_apply, Function.comp_apply, upRank_comp_equiv]
  exact e.sum_comp (fun j ↦ z j * upRank v j)

/-- For any fixed weight vector `z : ι → ℝ`, `v ↦ wrsStat z v` is Borel measurable on
`ι → ℝ`. -/
theorem measurable_wrsStat {ι : Type*} [Fintype ι] (z : ι → ℝ) :
    Measurable (fun v : ι → ℝ ↦ wrsStat z v) := by
  simp_rw [wrsStat_apply]
  exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_upRank j)

/-- Shift-comparison decomposition of the two-sample Wilcoxon rank-sum statistic for a binary
indicator `z : ι → ℝ` (`∀ i, z i = 0 ∨ z i = 1`): shifting treated entries by `-τ` splits
`wrsStat z (fun i ↦ v i - τ * z i)` into the constant within-treated comparison count and the
antitone cross-group comparison count `τ ≤ v j - v i`. -/
theorem wrsStat_sub_smul_eq {ι : Type*} [Fintype ι] {z : ι → ℝ} (v : ι → ℝ)
    (hz : ∀ i, z i = 0 ∨ z i = 1) (τ : ℝ) :
    wrsStat z (fun i ↦ v i - τ * z i) =
      (∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 1 ∧ v i ≤ v j then (1 : ℝ) else 0) +
        (∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 0 ∧ τ ≤ v j - v i then (1 : ℝ) else 0) := by
  classical
  rw [wrsStat_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [upRank_apply, Finset.card_filter, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hz j with hj | hj <;> rcases hz i with hi | hi
  · simp [hj]
  · simp [hj]
  · simp only [hj, hi, one_mul, mul_zero, sub_zero, mul_one, true_and, le_sub_comm]
    split_ifs <;> norm_num at *
  · simp only [hj, hi, one_mul, mul_one, sub_le_sub_iff_right, true_and]
    split_ifs <;> norm_num at *

/-- When `z` is `{0, 1}`-valued, `τ ↦ wrsStat z (fun i ↦ v i - τ * z i)` is antitone on `ℝ`. -/
theorem antitone_wrsStat_sub_smul {ι : Type*} [Fintype ι] {z : ι → ℝ} (v : ι → ℝ)
    (hz : ∀ i, z i = 0 ∨ z i = 1) :
    Antitone (fun τ : ℝ ↦ wrsStat z (fun i ↦ v i - τ * z i)) := by
  classical
  intro τ₁ τ₂ hτ
  dsimp only
  rw [wrsStat_sub_smul_eq v hz τ₁, wrsStat_sub_smul_eq v hz τ₂]
  refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_) _
  by_cases hj : z j = 1
  · by_cases hi : z i = 0
    · by_cases h2 : τ₂ ≤ v j - v i
      · have h1 : τ₁ ≤ v j - v i := hτ.trans h2
        simp [hj, hi, h1, h2]
      · simp only [hj, hi, h2, and_false, ↓reduceIte, true_and]
        split_ifs <;> norm_num
    · simp [hj, hi]
  · simp [hj]

/-- Global upper and lower range bounds on `wrsStat z (fun i ↦ v i - τ * z i)` for a
`{0, 1}`-valued indicator `z : ι → ℝ`. -/
theorem wrsStat_sub_smul_le_and_ge {ι : Type*} [Fintype ι] {z : ι → ℝ} (v : ι → ℝ)
    (hz : ∀ i, z i = 0 ∨ z i = 1) (τ : ℝ) :
    (∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 1 ∧ v i ≤ v j then (1 : ℝ) else 0) ≤
        wrsStat z (fun i ↦ v i - τ * z i) ∧
      wrsStat z (fun i ↦ v i - τ * z i) ≤
        (#{j : ι | z j = 1} : ℝ) * (#{i : ι | z i = 0} : ℝ) +
          (∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 1 ∧ v i ≤ v j then (1 : ℝ) else 0) := by
  classical
  rw [wrsStat_sub_smul_eq v hz τ]
  have hnonneg :
      0 ≤ ∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 0 ∧ τ ≤ v j - v i then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hle :
      (∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 0 ∧ τ ≤ v j - v i then (1 : ℝ) else 0) ≤
        (#{j : ι | z j = 1} : ℝ) * (#{i : ι | z i = 0} : ℝ) := by
    have hprod :
        (#{j : ι | z j = 1} : ℝ) * (#{i : ι | z i = 0} : ℝ) =
          ∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 0 then (1 : ℝ) else 0 := by
      simp_rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hj : z j = 1 <;> by_cases hi : z i = 0 <;> simp [hj, hi]
    rw [hprod]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hj : z j = 1 <;> by_cases hi : z i = 0 <;> simp [hj, hi]
    split_ifs <;> norm_num
  constructor <;> linarith

/-- Existence of lower and upper shift plateaus on which `τ ↦ wrsStat z (fun i ↦ v i - τ * z i)`
equals its maximum and minimum values respectively. -/
theorem exists_tau_wrsStat_sub_smul_eq {ι : Type*} [Fintype ι] {z : ι → ℝ} (v : ι → ℝ)
    (hz : ∀ i, z i = 0 ∨ z i = 1) :
    (∃ τ₁ : ℝ, ∀ τ ≤ τ₁,
        wrsStat z (fun i ↦ v i - τ * z i) =
          (#{j : ι | z j = 1} : ℝ) * (#{i : ι | z i = 0} : ℝ) +
            (∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 1 ∧ v i ≤ v j then (1 : ℝ) else 0)) ∧
      (∃ τ₂ : ℝ, ∀ τ, τ₂ ≤ τ →
        wrsStat z (fun i ↦ v i - τ * z i) =
          (∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 1 ∧ v i ≤ v j then (1 : ℝ) else 0)) := by
  classical
  have hprod :
      (#{j : ι | z j = 1} : ℝ) * (#{i : ι | z i = 0} : ℝ) =
        ∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 0 then (1 : ℝ) else 0 := by
    simp_rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hj : z j = 1 <;> by_cases hi : z i = 0 <;> simp [hj, hi]
  by_cases hne : (Finset.univ : Finset (ι × ι)).Nonempty
  · let f : ι × ι → ℝ := fun p ↦ v p.1 - v p.2
    refine ⟨⟨(Finset.univ : Finset (ι × ι)).inf' hne f, fun τ hτ ↦ ?_⟩,
      ⟨(Finset.univ : Finset (ι × ι)).sup' hne f + 1, fun τ hτ ↦ ?_⟩⟩
    · rw [wrsStat_sub_smul_eq v hz τ, hprod, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hmin : (Finset.univ : Finset (ι × ι)).inf' hne f ≤ f (j, i) :=
        Finset.inf'_le f (Finset.mem_univ (j, i))
      have hle : τ ≤ v j - v i := hτ.trans hmin
      simp [hle]
    · rw [wrsStat_sub_smul_eq v hz τ]
      have hzero :
          (∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 0 ∧ τ ≤ v j - v i then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
        have hmax : f (j, i) ≤ (Finset.univ : Finset (ι × ι)).sup' hne f :=
          Finset.le_sup' f (Finset.mem_univ (j, i))
        have hnot : ¬ τ ≤ v j - v i := not_le.mpr (by dsimp [f] at hmax; linarith)
        simp [hnot]
      rw [hzero, add_zero]
  · have h_empty_prod : IsEmpty (ι × ι) := Finset.not_nonempty_iff_eq_empty.mp hne |> fun he ↦
      ⟨fun p ↦ by simpa [he] using Finset.mem_univ p⟩
    have : IsEmpty ι := ⟨fun i ↦ h_empty_prod.false (i, i)⟩
    refine ⟨⟨0, fun τ _ ↦ ?_⟩, ⟨0, fun τ _ ↦ ?_⟩⟩ <;> simp

private lemma card_filter_eq_one_and_zero_of_sum {ι : Type*} [Fintype ι] {z : ι → ℝ} {m : ℕ}
    (hz : ∀ i, z i = 0 ∨ z i = 1) (hsum : ∑ i : ι, z i = (m : ℝ)) :
    (#{i : ι | z i = 1} : ℝ) = (m : ℝ) ∧
      (#{i : ι | z i = 0} : ℝ) = (Fintype.card ι : ℝ) - (m : ℝ) := by
  classical
  have hz_ind : ∀ i : ι, z i = if z i = 1 then (1 : ℝ) else 0 := by
    intro i
    rcases hz i with h | h <;> simp [h]
  have hm_eq : (#{i : ι | z i = 1} : ℝ) = (m : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hs : (∑ i : ι, if z i = 1 then (1 : ℝ) else 0) = ∑ i : ι, z i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hz_ind i]
    rw [hs, hsum]
  have hpart : #{i : ι | z i = 1} + #{i : ι | z i = 0} = Fintype.card ι := by
    have hcompl :
        Finset.univ.filter (fun i : ι ↦ z i = 0) =
          Finset.univ.filter (fun i : ι ↦ ¬ z i = 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz i with h | h <;> simp [h]
    rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hpart_real : (#{i : ι | z i = 1} : ℝ) + (#{i : ι | z i = 0} : ℝ) = (Fintype.card ι : ℝ) := by
    exact_mod_cast hpart
  exact ⟨hm_eq, by linarith⟩

/-- Exact range bounds and plateau witnesses for `wrsStat z (fun i ↦ v i - τ * z i)` when `z` is
a `{0, 1}`-valued indicator with `0 < m < |ι|` treated entries. -/
theorem wrsStat_sub_smul_bounds {ι : Type*} [Fintype ι] {z : ι → ℝ} (v : ι → ℝ) {m : ℕ}
    (hz : ∀ i, z i = 0 ∨ z i = 1) (hsum : ∑ i : ι, z i = (m : ℝ))
    (hm0 : 0 < m) (hmN : m < Fintype.card ι) :
    let W : ℝ := ∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 1 ∧ v i ≤ v j then (1 : ℝ) else 0
    W < (m : ℝ) * ((Fintype.card ι : ℝ) - m) + W ∧
      (∀ τ : ℝ, W ≤ wrsStat z (fun i ↦ v i - τ * z i) ∧
        wrsStat z (fun i ↦ v i - τ * z i) ≤ (m : ℝ) * ((Fintype.card ι : ℝ) - m) + W) ∧
      (∃ τ₁ : ℝ, ∀ τ ≤ τ₁,
        wrsStat z (fun i ↦ v i - τ * z i) = (m : ℝ) * ((Fintype.card ι : ℝ) - m) + W) ∧
      (∃ τ₂ : ℝ, ∀ τ, τ₂ ≤ τ → wrsStat z (fun i ↦ v i - τ * z i) = W) := by
  classical
  dsimp only
  obtain ⟨hm1, hm0'⟩ := card_filter_eq_one_and_zero_of_sum hz hsum
  have hpos : (0 : ℝ) < (m : ℝ) * ((Fintype.card ι : ℝ) - m) := by
    have h1 : (0 : ℝ) < m := by exact_mod_cast hm0
    have h2 : (m : ℝ) < Fintype.card ι := by exact_mod_cast hmN
    exact mul_pos h1 (sub_pos.mpr h2)
  obtain ⟨h1, h2⟩ := exists_tau_wrsStat_sub_smul_eq v hz
  refine ⟨lt_add_of_pos_left _ hpos, fun τ ↦ ?_, ?_, h2⟩
  · have hb := wrsStat_sub_smul_le_and_ge v hz τ
    rw [hm1, hm0'] at hb
    exact hb
  · rcases h1 with ⟨τ₁, hτ₁⟩
    refine ⟨τ₁, fun τ hτ ↦ ?_⟩
    have h := hτ₁ τ hτ
    rwa [hm1, hm0'] at h

/-- Upper level-set nonemptiness: `{τ | μ < wrsStat z (v - τ z)}` is nonempty whenever `μ` lies
strictly below the upper plateau `(m : ℝ) * ((Fintype.card ι : ℝ) - m) + W`. -/
theorem nonempty_setOf_lt_wrsStat_sub_smul {ι : Type*} [Fintype ι] {z : ι → ℝ} (v : ι → ℝ)
    {m : ℕ} (hz : ∀ i, z i = 0 ∨ z i = 1) (hsum : ∑ i : ι, z i = (m : ℝ)) {μ : ℝ}
    (hμ : μ < (m : ℝ) * ((Fintype.card ι : ℝ) - m) +
      ∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 1 ∧ v i ≤ v j then (1 : ℝ) else 0) :
    {τ : ℝ | μ < wrsStat z (fun i ↦ v i - τ * z i)}.Nonempty := by
  classical
  obtain ⟨hm1, hm0'⟩ := card_filter_eq_one_and_zero_of_sum hz hsum
  obtain ⟨⟨τ₁, hτ₁⟩, _⟩ := exists_tau_wrsStat_sub_smul_eq v hz
  refine ⟨τ₁, ?_⟩
  rw [Set.mem_ofPred_eq, hτ₁ τ₁ le_rfl, hm1, hm0']
  exact hμ

/-- Upper level-set boundedness above: `{τ | μ < wrsStat z (v - τ z)}` is bounded above whenever
`μ` lies strictly above the lower plateau `W`. -/
theorem bddAbove_setOf_lt_wrsStat_sub_smul {ι : Type*} [Fintype ι] {z : ι → ℝ} (v : ι → ℝ)
    (hz : ∀ i, z i = 0 ∨ z i = 1) {μ : ℝ}
    (hμ : (∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 1 ∧ v i ≤ v j then (1 : ℝ) else 0) < μ) :
    BddAbove {τ : ℝ | μ < wrsStat z (fun i ↦ v i - τ * z i)} := by
  classical
  obtain ⟨_, ⟨τ₂, hτ₂⟩⟩ := exists_tau_wrsStat_sub_smul_eq v hz
  refine ⟨τ₂, fun τ hτ ↦ ?_⟩
  by_contra hlt
  have hle : τ₂ ≤ τ := le_of_not_ge hlt
  have heq := hτ₂ τ hle
  rw [Set.mem_ofPred_eq, heq] at hτ
  linarith

/-- Lower level-set nonemptiness: `{τ | wrsStat z (v - τ z) < μ}` is nonempty whenever `μ` lies
strictly above the lower plateau `W`. -/
theorem nonempty_setOf_wrsStat_sub_smul_lt {ι : Type*} [Fintype ι] {z : ι → ℝ} (v : ι → ℝ)
    (hz : ∀ i, z i = 0 ∨ z i = 1) {μ : ℝ}
    (hμ : (∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 1 ∧ v i ≤ v j then (1 : ℝ) else 0) < μ) :
    {τ : ℝ | wrsStat z (fun i ↦ v i - τ * z i) < μ}.Nonempty := by
  classical
  obtain ⟨_, ⟨τ₂, hτ₂⟩⟩ := exists_tau_wrsStat_sub_smul_eq v hz
  refine ⟨τ₂, ?_⟩
  rw [Set.mem_ofPred_eq, hτ₂ τ₂ le_rfl]
  exact hμ

/-- Lower level-set boundedness below: `{τ | wrsStat z (v - τ z) < μ}` is bounded below whenever
`μ` lies strictly below the upper plateau `(m : ℝ) * ((Fintype.card ι : ℝ) - m) + W`. -/
theorem bddBelow_setOf_wrsStat_sub_smul_lt {ι : Type*} [Fintype ι] {z : ι → ℝ} (v : ι → ℝ)
    {m : ℕ} (hz : ∀ i, z i = 0 ∨ z i = 1) (hsum : ∑ i : ι, z i = (m : ℝ)) {μ : ℝ}
    (hμ : μ < (m : ℝ) * ((Fintype.card ι : ℝ) - m) +
      ∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 1 ∧ v i ≤ v j then (1 : ℝ) else 0) :
    BddBelow {τ : ℝ | wrsStat z (fun i ↦ v i - τ * z i) < μ} := by
  classical
  obtain ⟨hm1, hm0'⟩ := card_filter_eq_one_and_zero_of_sum hz hsum
  obtain ⟨⟨τ₁, hτ₁⟩, _⟩ := exists_tau_wrsStat_sub_smul_eq v hz
  refine ⟨τ₁, fun τ hτ ↦ ?_⟩
  by_contra hlt
  have hle : τ ≤ τ₁ := le_of_not_ge hlt
  have heq := hτ₁ τ hle
  rw [Set.mem_ofPred_eq, heq, hm1, hm0'] at hτ
  linarith

/-- When the treated observations (`z i = 1`) are pairwise distinct, the within-treated comparison
sum equals `m * (m + 1) / 2`. -/
theorem sum_treated_pairs_eq_of_injOn {ι : Type*} [Fintype ι] {z : ι → ℝ} {v : ι → ℝ} {m : ℕ}
    (hz : ∀ i, z i = 0 ∨ z i = 1) (hsum : ∑ i : ι, z i = (m : ℝ))
    (hinj : Set.InjOn v {i : ι | z i = 1}) :
    (∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 1 ∧ v i ≤ v j then (1 : ℝ) else 0) =
      (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  classical
  let T : Finset ι := Finset.univ.filter (fun i : ι ↦ z i = 1)
  have hTcard : (T.card : ℝ) = (m : ℝ) := (card_filter_eq_one_and_zero_of_sum hz hsum).1
  let e : ↥T → ℝ := fun i ↦ v i.1
  have he_inj : Function.Injective e := by
    intro a b hab
    have ha : a.1 ∈ {i : ι | z i = 1} := (Finset.mem_filter.mp a.2).2
    have hb : b.1 ∈ {i : ι | z i = 1} := (Finset.mem_filter.mp b.2).2
    exact Subtype.ext (hinj ha hb hab)
  have hsum_up :
      (∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 1 ∧ v i ≤ v j then (1 : ℝ) else 0) =
        ∑ j : ↥T, upRank e j := by
    have hl :
        (∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 1 ∧ v i ≤ v j then (1 : ℝ) else 0) =
          ∑ j ∈ T, ∑ i ∈ T, if v i ≤ v j then (1 : ℝ) else 0 := by
      simp_rw [T, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : z j = 1
      · simp only [hj, ↓reduceIte, true_and]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : z i = 1 <;> simp [hi]
      · simp [hj]
    have hr :
        (∑ j : ↥T, upRank e j) =
          ∑ j ∈ T, ∑ i ∈ T, if v i ≤ v j then (1 : ℝ) else 0 := by
      simp_rw [upRank_apply, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
      rw [← Finset.sum_coe_sort T]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_coe_sort T]
    rw [hl, hr]
  have hcard_sub : (Fintype.card ↥T : ℝ) = (m : ℝ) := by
    rw [Fintype.card_coe, hTcard]
  rw [hsum_up, sum_upRank_eq_of_injective he_inj, hcard_sub]

/-- When `0 < m < |ι|` and the treated observations are pairwise distinct, the null expectation
`μ = m * (|ι| + 1) / 2` lies strictly between the lower and upper plateaus of
`τ ↦ wrsStat z (fun i ↦ v i - τ * z i)`, yielding nonemptiness and boundedness of both level
sets `{τ | μ < wrsStat ...}` and `{τ | wrsStat ... < μ}`. -/
theorem wrsStat_sub_smul_null_mean_mem_Ioo_of_injOn {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (v : ι → ℝ) {m : ℕ} (hz : ∀ i, z i = 0 ∨ z i = 1) (hsum : ∑ i : ι, z i = (m : ℝ))
    (hm0 : 0 < m) (hmN : m < Fintype.card ι) (hinj : Set.InjOn v {i : ι | z i = 1}) :
    let W : ℝ := ∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 1 ∧ v i ≤ v j then (1 : ℝ) else 0
    let μ : ℝ := (m : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2
    W < μ ∧ μ < (m : ℝ) * ((Fintype.card ι : ℝ) - m) + W ∧
      {τ : ℝ | μ < wrsStat z (fun i ↦ v i - τ * z i)}.Nonempty ∧
      BddAbove {τ : ℝ | μ < wrsStat z (fun i ↦ v i - τ * z i)} ∧
      {τ : ℝ | wrsStat z (fun i ↦ v i - τ * z i) < μ}.Nonempty ∧
      BddBelow {τ : ℝ | wrsStat z (fun i ↦ v i - τ * z i) < μ} := by
  classical
  dsimp only
  have hW :
      (∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 1 ∧ v i ≤ v j then (1 : ℝ) else 0) =
        (m : ℝ) * ((m : ℝ) + 1) / 2 :=
    sum_treated_pairs_eq_of_injOn hz hsum hinj
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hdiff_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - m := by
    have hmN' : (m : ℝ) < Fintype.card ι := by exact_mod_cast hmN
    linarith
  have hprod_pos : (0 : ℝ) < (m : ℝ) * ((Fintype.card ι : ℝ) - m) := mul_pos hm_pos hdiff_pos
  have hlt1 :
      (∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 1 ∧ v i ≤ v j then (1 : ℝ) else 0) <
        (m : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2 := by
    rw [hW]
    nlinarith
  have hlt2 :
      (m : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2 <
        (m : ℝ) * ((Fintype.card ι : ℝ) - m) +
          ∑ j : ι, ∑ i : ι, if z j = 1 ∧ z i = 1 ∧ v i ≤ v j then (1 : ℝ) else 0 := by
    rw [hW]
    nlinarith
  exact ⟨hlt1, hlt2,
    nonempty_setOf_lt_wrsStat_sub_smul v hz hsum hlt2,
    bddAbove_setOf_lt_wrsStat_sub_smul v hz hlt1,
    nonempty_setOf_wrsStat_sub_smul_lt v hz hlt1,
    bddBelow_setOf_wrsStat_sub_smul_lt v hz hsum hlt2⟩

end WilcoxonRankSum

/-! ### Tie-Block Variance Identity for Tie-Averaged Ranks -/

section TieBlockVariance

private lemma sum_range_cast_real (t : ℕ) :
    ∑ k ∈ Finset.range t, (k : ℝ) = (t : ℝ) * ((t : ℝ) - 1) / 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_sq_cast_real (t : ℕ) :
    ∑ k ∈ Finset.range t, (k : ℝ) ^ 2 =
      (t : ℝ) * ((t : ℝ) - 1) * (2 * (t : ℝ) - 1) / 6 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_Ico_sq_sub_mean (s t : ℕ) (μ : ℝ) :
    ∑ r ∈ Finset.Ico s (s + t), ((r : ℝ) + 1 - μ) ^ 2 =
      (t : ℝ) * ((t : ℝ) ^ 2 - 1) / 12 +
        (t : ℝ) * ((s : ℝ) + (1 + (t : ℝ)) / 2 - μ) ^ 2 := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hexp :
      ∀ k : ℕ, (((s + k : ℕ) : ℝ) + 1 - μ) ^ 2 =
        ((s : ℝ) + 1 - μ) ^ 2 + 2 * ((s : ℝ) + 1 - μ) * (k : ℝ) + (k : ℝ) ^ 2 := by
    intro k
    push_cast
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, sum_range_cast_real, sum_range_sq_cast_real]
  ring

/-- Exact tie-block variance identity for tie-averaged sample ranks:
`∑ i, (sampleRank x i - (n + 1) / 2)^2 = n (n^2 - 1) / 12 - ∑ v ∈ image x, t_v (t_v^2 - 1) / 12`
where `t_v = #{i | x i = v}` is the multiplicity of distinct value `v`. -/
theorem sum_sq_sub_mean_sampleRank_eq {n : ℕ} (x : Fin n → ℝ) :
    ∑ i : Fin n, (sampleRank x i - ((n : ℝ) + 1) / 2) ^ 2 =
      (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 -
        ∑ v ∈ Finset.univ.image x,
          ((#{i : Fin n | x i = v} : ℝ) * ((#{i : Fin n | x i = v} : ℝ) ^ 2 - 1) / 12) := by
  classical
  let S : Finset ℝ := Finset.univ.image x
  let s : ℝ → ℕ := fun v ↦ #{j : Fin n | x j < v}
  let t : ℝ → ℕ := fun v ↦ #{j : Fin n | x j = v}
  let P : ℝ → Finset ℕ := fun v ↦ Finset.Ico (s v) (s v + t v)
  let μ : ℝ := ((n : ℝ) + 1) / 2
  have hsub_range : ∀ v ∈ S, P v ⊆ Finset.range n := by
    intro v _ r hr
    rw [Finset.mem_Ico] at hr
    rw [Finset.mem_range]
    have hdisj :
        Disjoint (Finset.univ.filter (fun j : Fin n ↦ x j < v))
          (Finset.univ.filter (fun j : Fin n ↦ x j = v)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      exact hj1.ne hj2
    have hle : s v + t v ≤ n := by
      dsimp [s, t]
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    exact lt_of_lt_of_le hr.2 hle
  have hpair_disj : (S : Set ℝ).PairwiseDisjoint P := by
    intro v₁ _ v₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    rw [Finset.mem_Ico] at hr₁ hr₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : s v₁ + t v₁ ≤ s v₂ := by
        have hdisj :
            Disjoint (Finset.univ.filter (fun j : Fin n ↦ x j < v₁))
              (Finset.univ.filter (fun j : Fin n ↦ x j = v₁)) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          exact hj1.ne hj2
        have hsub :
            Finset.univ.filter (fun j : Fin n ↦ x j < v₁) ∪
              Finset.univ.filter (fun j : Fin n ↦ x j = v₁) ⊆
              Finset.univ.filter (fun j : Fin n ↦ x j < v₂) := by
          intro j hj
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rcases hj with hj | hj
          · exact hj.trans hlt
          · exact hj.trans_lt hlt
        dsimp [s, t]
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hsub
      omega
    · have hle : s v₂ + t v₂ ≤ s v₁ := by
        have hdisj :
            Disjoint (Finset.univ.filter (fun j : Fin n ↦ x j < v₂))
              (Finset.univ.filter (fun j : Fin n ↦ x j = v₂)) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          exact hj1.ne hj2
        have hsub :
            Finset.univ.filter (fun j : Fin n ↦ x j < v₂) ∪
              Finset.univ.filter (fun j : Fin n ↦ x j = v₂) ⊆
              Finset.univ.filter (fun j : Fin n ↦ x j < v₁) := by
          intro j hj
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rcases hj with hj | hj
          · exact hj.trans hlt
          · exact hj.trans_lt hlt
        dsimp [s, t]
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hsub
      omega
  have hbiUnion_eq : S.biUnion P = Finset.range n := by
    refine Finset.eq_of_subset_of_card_le (Finset.biUnion_subset.mpr hsub_range) ?_
    rw [Finset.card_biUnion hpair_disj, Finset.card_range]
    have hfib :
        ∑ v ∈ S, (P v).card = ∑ v ∈ S, #{i ∈ (Finset.univ : Finset (Fin n)) | x i = v} := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [P, Nat.card_Ico, t]
    rw [hfib, ← Finset.card_eq_sum_card_fiberwise (f := x) (s := Finset.univ) (t := S)
      (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i)), Finset.card_fin]
  have hrange_sum :
      ∑ v ∈ S, ∑ r ∈ P v, ((r : ℝ) + 1 - μ) ^ 2 = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
    rw [← Finset.sum_biUnion hpair_disj, hbiUnion_eq]
    have h0 := sum_Ico_sq_sub_mean 0 n μ
    simp only [Nat.cast_zero, zero_add] at h0
    rw [Nat.Ico_zero_eq_range] at h0
    rw [h0]
    simp only [μ]
    ring
  have hsplit_sum :
      ∑ v ∈ S, ∑ r ∈ P v, ((r : ℝ) + 1 - μ) ^ 2 =
        (∑ v ∈ S, (t v : ℝ) * ((t v : ℝ) ^ 2 - 1) / 12) +
          ∑ v ∈ S, (t v : ℝ) * ((s v : ℝ) + (1 + (t v : ℝ)) / 2 - μ) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ sum_Ico_sq_sub_mean (s v) (t v) μ
  have hsample_sum :
      ∑ i : Fin n, (sampleRank x i - μ) ^ 2 =
        ∑ v ∈ S, (t v : ℝ) * ((s v : ℝ) + (1 + (t v : ℝ)) / 2 - μ) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := x) (s := Finset.univ) (t := S)
      (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i))
      (fun i ↦ (sampleRank x i - μ) ^ 2)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hconst :
        ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i = v),
          (sampleRank x i - μ) ^ 2 = ((s v : ℝ) + (1 + (t v : ℝ)) / 2 - μ) ^ 2 := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [sampleRank_def, hi]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hrange_sum] at hsplit_sum
  rw [← hsample_sum] at hsplit_sum
  change ∑ i : Fin n, (sampleRank x i - μ) ^ 2 =
    (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 - ∑ v ∈ S, (t v : ℝ) * ((t v : ℝ) ^ 2 - 1) / 12
  linarith

/-- For an injective sample `x : Fin n → ℝ`, the sum of squared centered midranks equals
`n * (n^2 - 1) / 12`. -/
theorem sum_sq_sub_mean_sampleRank_eq_of_injective {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) :
    ∑ i : Fin n, (sampleRank x i - ((n : ℝ) + 1) / 2) ^ 2 =
      (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
  rw [sum_sq_sub_mean_sampleRank_eq]
  have hzero :
      (∑ v ∈ Finset.univ.image x,
        ((#{i : Fin n | x i = v} : ℝ) * ((#{i : Fin n | x i = v} : ℝ) ^ 2 - 1) / 12)) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    have heq : Finset.univ.filter (fun i : Fin n ↦ x i = x j) = {j} := by
      ext i; simp [hx.eq_iff]
    rw [heq, Finset.card_singleton]
    norm_num
  rw [hzero, sub_zero]

/-- Lower bound on the sum of squared centered midranks in terms of any uniform bound `M` on the
tie-block sizes `#{i | x i = v}`. -/
theorem sum_sq_sub_mean_sampleRank_ge_of_forall_le {n M : ℕ} (x : Fin n → ℝ)
    (hM : ∀ v ∈ Finset.univ.image x, #{i : Fin n | x i = v} ≤ M) :
    (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 - (n : ℝ) * (M : ℝ) ^ 2 / 12 ≤
      ∑ i : Fin n, (sampleRank x i - ((n : ℝ) + 1) / 2) ^ 2 := by
  rw [sum_sq_sub_mean_sampleRank_eq]
  have hsum_le :
      (∑ v ∈ Finset.univ.image x,
        ((#{i : Fin n | x i = v} : ℝ) * ((#{i : Fin n | x i = v} : ℝ) ^ 2 - 1) / 12)) ≤
        (n : ℝ) * (M : ℝ) ^ 2 / 12 := by
    have hterm :
        ∀ v ∈ Finset.univ.image x,
          (#{i : Fin n | x i = v} : ℝ) * ((#{i : Fin n | x i = v} : ℝ) ^ 2 - 1) / 12 ≤
            (#{i : Fin n | x i = v} : ℝ) * (M : ℝ) ^ 2 / 12 := by
      intro v hv
      have htv : (#{i : Fin n | x i = v} : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM v hv
      have hnonneg : (0 : ℝ) ≤ (#{i : Fin n | x i = v} : ℝ) := Nat.cast_nonneg _
      have hsq : (#{i : Fin n | x i = v} : ℝ) ^ 2 - 1 ≤ (M : ℝ) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hnonneg) (by norm_num)
    have hcard_sum :
        (∑ v ∈ Finset.univ.image x, (#{i : Fin n | x i = v} : ℝ)) = (n : ℝ) := by
      have hnat : ∑ v ∈ Finset.univ.image x, #{i : Fin n | x i = v} = n := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := x) (s := Finset.univ)
          (t := Finset.univ.image x) (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i)),
          Finset.card_fin]
      exact_mod_cast hnat
    calc
      (∑ v ∈ Finset.univ.image x,
          ((#{i : Fin n | x i = v} : ℝ) * ((#{i : Fin n | x i = v} : ℝ) ^ 2 - 1) / 12))
        ≤ ∑ v ∈ Finset.univ.image x, ((#{i : Fin n | x i = v} : ℝ) * (M : ℝ) ^ 2 / 12) :=
          Finset.sum_le_sum hterm
      _ = (∑ v ∈ Finset.univ.image x, (#{i : Fin n | x i = v} : ℝ)) * (M : ℝ) ^ 2 / 12 := by
          simp_rw [← Finset.sum_div, ← Finset.sum_mul]
      _ = (n : ℝ) * (M : ℝ) ^ 2 / 12 := by rw [hcard_sum]
  linarith

/-- Two-sided tie-block variance bounds for a nonempty sample `x : Fin n → ℝ` (`0 < n`) in
terms of the maximum tie-block size `M`. -/
theorem sum_sq_sub_mean_sampleRank_le_and_ge {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    let M : ℕ :=
      Finset.sup' (Finset.univ.image x)
        (Finset.image_nonempty.mpr ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
        (fun v ↦ #{i : Fin n | x i = v})
    (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 - (n : ℝ) * (M : ℝ) ^ 2 / 12 ≤
        ∑ i : Fin n, (sampleRank x i - ((n : ℝ) + 1) / 2) ^ 2 ∧
      ∑ i : Fin n, (sampleRank x i - ((n : ℝ) + 1) / 2) ^ 2 ≤
        (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
  dsimp only
  refine ⟨sum_sq_sub_mean_sampleRank_ge_of_forall_le x fun v hv ↦
    Finset.le_sup' (fun v ↦ #{i : Fin n | x i = v}) hv, ?_⟩
  rw [sum_sq_sub_mean_sampleRank_eq]
  have hnonneg :
      0 ≤ ∑ v ∈ Finset.univ.image x,
        ((#{i : Fin n | x i = v} : ℝ) * ((#{i : Fin n | x i = v} : ℝ) ^ 2 - 1) / 12) := by
    refine Finset.sum_nonneg fun v hv ↦ ?_
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    have hcard : (1 : ℝ) ≤ (#{i : Fin n | x i = x j} : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr ⟨j, by simp⟩
    have hsq : 0 ≤ (#{i : Fin n | x i = x j} : ℝ) ^ 2 - 1 := by nlinarith
    exact div_nonneg (mul_nonneg (by linarith) hsq) (by norm_num)
  linarith

end TieBlockVariance

end ProbabilityTheory
