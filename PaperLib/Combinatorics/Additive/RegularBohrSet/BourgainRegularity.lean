module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Topology.Order.OrderClosed

/-!
# One-Dimensional Vitali Selection and Bourgain's Regular Scale Existence Theorem

This module develops the unconditional one-dimensional analytic selection machinery
underlying Bourgain's regular Bohr set theory (J. Bourgain, *Geom. Funct. Anal.* 9 (1999),
968--984) and the exposition in T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge
University Press (2006), Chapter 4, Definition 4.24 and Lemma 4.25.

All proofs proceed from elementary order topology, Heine--Borel compactness of closed real
intervals, finite greedy Vitali selection, and elementary logarithmic and exponential
estimates under standard Lean axioms, without measure theory or differentiability
assumptions on the monotone growth profile.

## Main declarations

* `disjoint_Ioo_iff_le`: endpoint separation criterion for disjoint nonempty open intervals.
* `sub_le_sum_sub_of_Icc_subset_biUnion_Ioo`: elementary finite open-cover length inequality
  on `ℝ`.
* `exists_vitali_three_subcollection`: finite one-dimensional greedy `3`-Vitali disjoint
  subcollection theorem.
* `sum_monotone_sub_le_of_pairwiseDisjoint_Ioo`: monotone increment sum bound over pairwise
  disjoint open intervals in `[a, b]`.
* `exists_lipschitz_point_of_monotone`: Hardy--Littlewood / Vitali local Lipschitz point
  existence theorem for arbitrary monotone functions `g : ℝ → ℝ`.
* `IsRegularScale`: Bourgain's two-sided multiplicative regularity predicate at scale `ρ`.
* `exists_isRegularScale_of_four_pow_doubling`: Bourgain's doubling-to-regularity theorem
  producing a regular scale `ρ ∈ [ρ₀ / 2, ρ₀]` with parameters `(100 * d, 1 / (100 * d))`
  from `V ρ₀ ≤ 4 ^ d * V (ρ₀ / 2)`.
* `exists_isRegularScale_of_mul_doubling`: general `M`-doubling regular scale theorem.
* `not_isRegularScale_stepGrowthProfile_one`: jump-discontinuity sharpness showing that a
  monotone staircase profile fails regularity at its jump scale `ρ = 1` for every `C > 0`
  and `δ > 0`.

## Source correspondence

* J. Bourgain (1999), *Geom. Funct. Anal.* 9, 968--984.
* T. Tao and V. H. Vu (2006), *Additive Combinatorics*, Cambridge University Press, Chapter 4,
  Definition 4.24 and Lemma 4.25.
-/

@[expose] public section

namespace RegularBohrSet.BourgainRegularity

/-!
## 1. Elementary Open-Cover Length, 3-Vitali Selection, and Monotone Disjoint Sums
-/

/-- Characterization of disjointness of two nonempty open intervals `(c₁, d₁)` and `(c₂, d₂)`
in terms of endpoint separation `d₁ ≤ c₂ ∨ d₂ ≤ c₁`. -/
theorem disjoint_Ioo_iff_le {c₁ d₁ c₂ d₂ : ℝ} (h₁ : c₁ < d₁) (h₂ : c₂ < d₂) :
    Disjoint (Set.Ioo c₁ d₁) (Set.Ioo c₂ d₂) ↔ d₁ ≤ c₂ ∨ d₂ ≤ c₁ := by
  constructor
  · intro hdisj
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hc₂d₁, hc₁d₂⟩
    let m : ℝ := (max c₁ c₂ + min d₁ d₂) / 2
    have hmax_lt_min : max c₁ c₂ < min d₁ d₂ := by
      rw [max_lt_iff]
      constructor
      · exact lt_min h₁ hc₁d₂
      · exact lt_min hc₂d₁ h₂
    have hm₁ : m ∈ Set.Ioo c₁ d₁ := by
      have hc₁_le : c₁ ≤ max c₁ c₂ := le_max_left c₁ c₂
      have hmin_le : min d₁ d₂ ≤ d₁ := min_le_left d₁ d₂
      constructor
      · dsimp [m]
        linarith
      · dsimp [m]
        linarith
    have hm₂ : m ∈ Set.Ioo c₂ d₂ := by
      have hc₂_le : c₂ ≤ max c₁ c₂ := le_max_right c₁ c₂
      have hmin_le : min d₁ d₂ ≤ d₂ := min_le_right d₁ d₂
      constructor
      · dsimp [m]
        linarith
      · dsimp [m]
        linarith
    exact Set.disjoint_left.mp hdisj hm₁ hm₂
  · intro hsep
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases hx₁ with ⟨hx₁_lo, hx₁_hi⟩
    rcases hx₂ with ⟨hx₂_lo, hx₂_hi⟩
    rcases hsep with hleft | hright
    · linarith
    · linarith

/-- Disjointness criterion for symmetric open intervals `(u₁ - r₁, u₁ + r₁)` and
`(u₂ - r₂, u₂ + r₂)` of positive radii. -/
theorem disjoint_symm_Ioo_iff_le {u₁ r₁ u₂ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Disjoint (Set.Ioo (u₁ - r₁) (u₁ + r₁)) (Set.Ioo (u₂ - r₂) (u₂ + r₂)) ↔
      u₁ + r₁ ≤ u₂ - r₂ ∨ u₂ + r₂ ≤ u₁ - r₁ := by
  have h₁ : u₁ - r₁ < u₁ + r₁ := by linarith
  have h₂ : u₂ - r₂ < u₂ + r₂ := by linarith
  exact disjoint_Ioo_iff_le h₁ h₂

/-- Concentric `3`-fold dilation inclusion: if a symmetric interval `(u₁ - r₁, u₁ + r₁)`
is not separated from `(u₂ - r₂, u₂ + r₂)` and `r₁ ≤ r₂`, then even its closure
`[u₁ - r₁, u₁ + r₁]` lies inside `(u₂ - 3 * r₂, u₂ + 3 * r₂)`. -/
theorem Icc_subset_three_mul_Ioo_of_not_sep {u₁ r₁ u₂ r₂ : ℝ}
    (hle : r₁ ≤ r₂)
    (hinter : ¬ (u₂ + r₂ ≤ u₁ - r₁ ∨ u₁ + r₁ ≤ u₂ - r₂)) :
    Set.Icc (u₁ - r₁) (u₁ + r₁) ⊆ Set.Ioo (u₂ - 3 * r₂) (u₂ + 3 * r₂) := by
  push Not at hinter
  rcases hinter with ⟨hlo, hhi⟩
  intro x hx
  rcases hx with ⟨hx_lo, hx_hi⟩
  constructor
  · linarith
  · linarith

/-- Open-interval `3`-fold dilation inclusion: if `(u₁ - r₁, u₁ + r₁)` is not separated from
`(u₂ - r₂, u₂ + r₂)` and `r₁ ≤ r₂`, then `(u₁ - r₁, u₁ + r₁)` is contained in
`(u₂ - 3 * r₂, u₂ + 3 * r₂)`. -/
theorem Ioo_subset_three_mul_Ioo_of_not_sep {u₁ r₁ u₂ r₂ : ℝ}
    (hle : r₁ ≤ r₂)
    (hinter : ¬ (u₂ + r₂ ≤ u₁ - r₁ ∨ u₁ + r₁ ≤ u₂ - r₂)) :
    Set.Ioo (u₁ - r₁) (u₁ + r₁) ⊆ Set.Ioo (u₂ - 3 * r₂) (u₂ + 3 * r₂) := by
  intro x hx
  exact Icc_subset_three_mul_Ioo_of_not_sep hle hinter (Set.Ioo_subset_Icc_self hx)

private lemma sub_le_sum_sub_of_Icc_subset_biUnion_Ioo_aux {ι : Type*}
    (n : ℕ)
    (T : Finset ι)
    (α β : ι → ℝ)
    (p q : ℝ)
    (hcard : T.card = n)
    (hpq : p ≤ q)
    (hαβ : ∀ i ∈ T, α i ≤ β i)
    (hcov : Set.Icc p q ⊆ ⋃ i ∈ T, Set.Ioo (α i) (β i)) :
    q - p ≤ ∑ i ∈ T, (β i - α i) := by
  classical
  induction n generalizing T p with
  | zero =>
    have hT : T = ∅ := Finset.card_eq_zero.mp hcard
    subst hT
    have hp_mem : p ∈ Set.Icc p q := ⟨le_rfl, hpq⟩
    have hp_cov : p ∈ ⋃ i ∈ (∅ : Finset ι), Set.Ioo (α i) (β i) := hcov hp_mem
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      Set.mem_empty_iff_false] at hp_cov
  | succ m ih =>
    have hp_mem : p ∈ Set.Icc p q := ⟨le_rfl, hpq⟩
    have hp_cov : p ∈ ⋃ i ∈ T, Set.Ioo (α i) (β i) := hcov hp_mem
    rw [Set.mem_iUnion₂] at hp_cov
    rcases hp_cov with ⟨k, hkT, hp_k⟩
    rcases hp_k with ⟨hαk_lt_p, hp_lt_βk⟩
    have hcard_erase : (T.erase k).card = m := by
      have hsub : (T.erase k).card = T.card - 1 := Finset.card_erase_of_mem hkT
      omega
    have hαβ_erase : ∀ i ∈ T.erase k, α i ≤ β i := by
      intro i hi
      exact hαβ i (Finset.mem_of_mem_erase hi)
    have hsum_split :
        (β k - α k) + ∑ i ∈ T.erase k, (β i - α i) = ∑ i ∈ T, (β i - α i) :=
      Finset.add_sum_erase T (fun i ↦ β i - α i) hkT
    by_cases hq_le : q ≤ β k
    · have hrest_nonneg : 0 ≤ ∑ i ∈ T.erase k, (β i - α i) := by
        apply Finset.sum_nonneg
        intro i hi
        have hle : α i ≤ β i := hαβ_erase i hi
        linarith
      linarith
    · push Not at hq_le
      have hβk_le_q : β k ≤ q := le_of_lt hq_le
      have hcov_erase : Set.Icc (β k) q ⊆ ⋃ i ∈ T.erase k, Set.Ioo (α i) (β i) := by
        intro x hx
        rcases hx with ⟨hβk_le_x, hx_le_q⟩
        have hx_in_pq : x ∈ Set.Icc p q := by
          constructor
          · linarith
          · exact hx_le_q
        have hx_cov : x ∈ ⋃ i ∈ T, Set.Ioo (α i) (β i) := hcov hx_in_pq
        rw [Set.mem_iUnion₂] at hx_cov
        rcases hx_cov with ⟨i, hiT, hx_i⟩
        have hne : i ≠ k := by
          intro heq
          subst heq
          rcases hx_i with ⟨_, hx_lt_βi⟩
          linarith
        rw [Set.mem_iUnion₂]
        exact ⟨i, Finset.mem_erase.mpr ⟨hne, hiT⟩, hx_i⟩
      have hrec : q - β k ≤ ∑ i ∈ T.erase k, (β i - α i) :=
        ih (T.erase k) (β k) hcard_erase hβk_le_q hαβ_erase hcov_erase
      linarith

/-- Elementary finite one-dimensional open-cover length inequality: if a closed interval
`[p, q]` (`p ≤ q`) is covered by a finite family of open intervals `(α i, β i)` with
`α i ≤ β i`, then `q - p ≤ ∑ i ∈ T, (β i - α i)`. -/
theorem sub_le_sum_sub_of_Icc_subset_biUnion_Ioo {ι : Type*}
    (T : Finset ι)
    (α β : ι → ℝ)
    {p q : ℝ}
    (hpq : p ≤ q)
    (hαβ : ∀ i ∈ T, α i ≤ β i)
    (hcov : Set.Icc p q ⊆ ⋃ i ∈ T, Set.Ioo (α i) (β i)) :
    q - p ≤ ∑ i ∈ T, (β i - α i) :=
  sub_le_sum_sub_of_Icc_subset_biUnion_Ioo_aux T.card T α β p q rfl hpq hαβ hcov

/-- Symmetric-radius open-cover length inequality: if `[p, q]` (`p ≤ q`) is covered by open
intervals `(u i - r i, u i + r i)` with `0 ≤ r i`, then `q - p ≤ ∑ i ∈ T, 2 * r i`. -/
theorem sub_le_sum_two_mul_of_Icc_subset_biUnion_Ioo {ι : Type*}
    (T : Finset ι)
    (u r : ι → ℝ)
    {p q : ℝ}
    (hpq : p ≤ q)
    (hr : ∀ i ∈ T, 0 ≤ r i)
    (hcov : Set.Icc p q ⊆ ⋃ i ∈ T, Set.Ioo (u i - r i) (u i + r i)) :
    q - p ≤ ∑ i ∈ T, 2 * r i := by
  have hαβ : ∀ i ∈ T, u i - r i ≤ u i + r i := by
    intro i hi
    have hri : 0 ≤ r i := hr i hi
    linarith
  have hlen := sub_le_sum_sub_of_Icc_subset_biUnion_Ioo T
    (fun i ↦ u i - r i) (fun i ↦ u i + r i) hpq hαβ hcov
  have hsum_eq : ∑ i ∈ T, ((u i + r i) - (u i - r i)) = ∑ i ∈ T, 2 * r i := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

private lemma exists_vitali_three_subcollection_aux {ι : Type*}
    (n : ℕ)
    (T : Finset ι)
    (u r : ι → ℝ)
    (hcard : T.card ≤ n)
    (hr : ∀ i ∈ T, 0 < r i) :
    ∃ S : Finset ι,
      S ⊆ T ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → u i + r i ≤ u j - r j ∨ u j + r j ≤ u i - r i) ∧
      (S : Set ι).PairwiseDisjoint (fun i ↦ Set.Ioo (u i - r i) (u i + r i)) ∧
      (∀ k ∈ T, ∃ i ∈ S,
        Set.Ioo (u k - r k) (u k + r k) ⊆ Set.Ioo (u i - 3 * r i) (u i + 3 * r i)) := by
  classical
  induction n generalizing T with
  | zero =>
    have hT : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hT
    refine ⟨∅, Finset.Subset.refl ∅, ?_, ?_, ?_⟩
    · intro i hi
      exact False.elim (Finset.notMem_empty i hi)
    · simp only [Finset.coe_empty, Set.pairwiseDisjoint_empty]
    · intro k hk
      exact False.elim (Finset.notMem_empty k hk)
  | succ m ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨i₀, hi₀T, hmax⟩ := Finset.exists_max_image T r hT
      let sepPred : ι → Prop :=
        fun k ↦ u i₀ + r i₀ ≤ u k - r k ∨ u k + r k ≤ u i₀ - r i₀
      let T' : Finset ι := T.filter sepPred
      have hT'_sub : T' ⊆ T := Finset.filter_subset sepPred T
      have hi₀_pos : 0 < r i₀ := hr i₀ hi₀T
      have hi₀_not_mem : i₀ ∉ T' := by
        intro hmem
        have hsep : sepPred i₀ := (Finset.mem_filter.mp hmem).2
        rcases hsep with hleft | hright
        · linarith
        · linarith
      have hT'_ssub : T' ⊂ T :=
        Finset.ssubset_iff_of_subset hT'_sub |>.mpr ⟨i₀, hi₀T, hi₀_not_mem⟩
      have hT'_card_lt : T'.card < T.card := Finset.card_lt_card hT'_ssub
      have hT'_card_le : T'.card ≤ m := by
        omega
      have hr' : ∀ k ∈ T', 0 < r k := by
        intro k hk
        exact hr k (hT'_sub hk)
      obtain ⟨S', hS'_sub, hS'_sep, _, hS'_cov⟩ := ih T' hT'_card_le hr'
      let S : Finset ι := insert i₀ S'
      have hS_sub : S ⊆ T := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hkS'
        · exact hi₀T
        · exact hT'_sub (hS'_sub hkS')
      have hS_sep :
          ∀ i ∈ S, ∀ j ∈ S, i ≠ j → u i + r i ≤ u j - r j ∨ u j + r j ≤ u i - r i := by
        intro i hi j hj hne
        rcases Finset.mem_insert.mp hi with rfl | hiS'
        · rcases Finset.mem_insert.mp hj with rfl | hjS'
          · exact False.elim (hne rfl)
          · exact (Finset.mem_filter.mp (hS'_sub hjS')).2
        · rcases Finset.mem_insert.mp hj with rfl | hjS'
          · have hsep_i : sepPred i := (Finset.mem_filter.mp (hS'_sub hiS')).2
            exact Or.symm hsep_i
          · exact hS'_sep i hiS' j hjS' hne
      have hS_disj :
          (S : Set ι).PairwiseDisjoint (fun i ↦ Set.Ioo (u i - r i) (u i + r i)) := by
        intro i hi j hj hne
        have hiS : i ∈ S := Finset.mem_coe.mp hi
        have hjS : j ∈ S := Finset.mem_coe.mp hj
        exact (disjoint_symm_Ioo_iff_le (hr i (hS_sub hiS)) (hr j (hS_sub hjS))).mpr
          (hS_sep i hiS j hjS hne)
      have hS_cov :
          ∀ k ∈ T, ∃ i ∈ S,
            Set.Ioo (u k - r k) (u k + r k) ⊆
              Set.Ioo (u i - 3 * r i) (u i + 3 * r i) := by
        intro k hkT
        by_cases hsep : sepPred k
        · have hkT' : k ∈ T' := Finset.mem_filter.mpr ⟨hkT, hsep⟩
          obtain ⟨i, hiS', hsub_k⟩ := hS'_cov k hkT'
          exact ⟨i, Finset.mem_insert_of_mem hiS', hsub_k⟩
        · refine ⟨i₀, Finset.mem_insert_self i₀ S', ?_⟩
          exact Ioo_subset_three_mul_Ioo_of_not_sep (hmax k hkT) hsep
      exact ⟨S, hS_sub, hS_sep, hS_disj, hS_cov⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      refine ⟨∅, Finset.Subset.refl ∅, ?_, ?_, ?_⟩
      · intro i hi
        exact False.elim (Finset.notMem_empty i hi)
      · simp only [Finset.coe_empty, Set.pairwiseDisjoint_empty]
      · intro k hk
        exact False.elim (Finset.notMem_empty k hk)

/-- Finite one-dimensional `3`-Vitali greedy disjoint subcollection lemma: for any finite
family of symmetric open intervals `(u i - r i, u i + r i)` with `0 < r i`, there exists a
pairwise disjoint subcollection `S ⊆ T` whose concentric `3`-fold dilations cover every
interval in `T`. -/
theorem exists_vitali_three_subcollection {ι : Type*}
    (T : Finset ι)
    (u r : ι → ℝ)
    (hr : ∀ i ∈ T, 0 < r i) :
    ∃ S : Finset ι,
      S ⊆ T ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → u i + r i ≤ u j - r j ∨ u j + r j ≤ u i - r i) ∧
      (S : Set ι).PairwiseDisjoint (fun i ↦ Set.Ioo (u i - r i) (u i + r i)) ∧
      (∀ k ∈ T, ∃ i ∈ S,
        Set.Ioo (u k - r k) (u k + r k) ⊆ Set.Ioo (u i - 3 * r i) (u i + 3 * r i)) :=
  exists_vitali_three_subcollection_aux T.card T u r le_rfl hr

/-- Combined finite `3`-Vitali covering and radius-sum lower bound on a closed interval
`[p, q]`: if `[p, q]` is covered by symmetric open intervals `(u k - r k, u k + r k)` of
positive radii, then there exists a pairwise disjoint subcollection `S ⊆ T` whose `3`-fold
dilations cover `[p, q]` and whose radii satisfy `q - p ≤ 6 * ∑ i ∈ S, r i`. -/
theorem exists_vitali_three_cover_of_Icc {ι : Type*}
    (T : Finset ι)
    (u r : ι → ℝ)
    {p q : ℝ}
    (hpq : p ≤ q)
    (hr : ∀ i ∈ T, 0 < r i)
    (hcov : Set.Icc p q ⊆ ⋃ k ∈ T, Set.Ioo (u k - r k) (u k + r k)) :
    ∃ S : Finset ι,
      S ⊆ T ∧
      (S : Set ι).PairwiseDisjoint (fun i ↦ Set.Ioo (u i - r i) (u i + r i)) ∧
      Set.Icc p q ⊆ ⋃ i ∈ S, Set.Ioo (u i - 3 * r i) (u i + 3 * r i) ∧
      q - p ≤ 6 * ∑ i ∈ S, r i := by
  obtain ⟨S, hS_sub, _, hS_disj, hS_cov⟩ := exists_vitali_three_subcollection T u r hr
  have hcov_S : Set.Icc p q ⊆ ⋃ i ∈ S, Set.Ioo (u i - 3 * r i) (u i + 3 * r i) := by
    intro x hx
    have hxT : x ∈ ⋃ k ∈ T, Set.Ioo (u k - r k) (u k + r k) := hcov hx
    rw [Set.mem_iUnion₂] at hxT
    rcases hxT with ⟨k, hkT, hxk⟩
    obtain ⟨i, hiS, hsub_k⟩ := hS_cov k hkT
    rw [Set.mem_iUnion₂]
    exact ⟨i, hiS, hsub_k hxk⟩
  have hr3_nonneg : ∀ i ∈ S, 0 ≤ 3 * r i := by
    intro i hiS
    have hri : 0 < r i := hr i (hS_sub hiS)
    linarith
  have hlen := sub_le_sum_two_mul_of_Icc_subset_biUnion_Ioo S u (fun i ↦ 3 * r i)
    hpq hr3_nonneg hcov_S
  have hsum_eq : ∑ i ∈ S, 2 * (3 * r i) = 6 * ∑ i ∈ S, r i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨S, hS_sub, hS_disj, hcov_S, ?_⟩
  linarith

private lemma sum_monotone_sub_le_of_sep_aux {ι : Type*}
    (n : ℕ)
    {g : ℝ → ℝ}
    (hg : Monotone g)
    (S : Finset ι)
    (c d : ι → ℝ)
    (a b : ℝ)
    (hcard : S.card = n)
    (hab : a ≤ b)
    (hac : ∀ i ∈ S, a ≤ c i)
    (hcd : ∀ i ∈ S, c i < d i)
    (hdb : ∀ i ∈ S, d i ≤ b)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d i ≤ c j ∨ d j ≤ c i) :
    ∑ i ∈ S, (g (d i) - g (c i)) ≤ g b - g a := by
  classical
  induction n generalizing S b with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    have hga_le_gb : g a ≤ g b := hg hab
    simp only [Finset.sum_empty]
    linarith
  | succ m ih =>
    have hS_pos : 0 < S.card := by
      omega
    have hS_ne : S.Nonempty := Finset.card_pos.mp hS_pos
    obtain ⟨i₀, hi₀S, hmax⟩ := Finset.exists_max_image S d hS_ne
    let S' : Finset ι := S.erase i₀
    have hcard' : S'.card = m := by
      have hsub : S'.card = S.card - 1 := Finset.card_erase_of_mem hi₀S
      omega
    have hab' : a ≤ c i₀ := hac i₀ hi₀S
    have hac' : ∀ j ∈ S', a ≤ c j := by
      intro j hj
      exact hac j (Finset.mem_of_mem_erase hj)
    have hcd' : ∀ j ∈ S', c j < d j := by
      intro j hj
      exact hcd j (Finset.mem_of_mem_erase hj)
    have hdb' : ∀ j ∈ S', d j ≤ c i₀ := by
      intro j hj
      have hjS : j ∈ S := Finset.mem_of_mem_erase hj
      have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      have hsep_j := hsep j hjS i₀ hi₀S hne
      rcases hsep_j with hleft | hright
      · exact hleft
      · have hcj_lt_dj : c j < d j := hcd j hjS
        have hdj_le_di₀ : d j ≤ d i₀ := hmax j hjS
        linarith
    have hsep' : ∀ i ∈ S', ∀ j ∈ S', i ≠ j → d i ≤ c j ∨ d j ≤ c i := by
      intro i hi j hj hne
      exact hsep i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hne
    have hrec : ∑ j ∈ S', (g (d j) - g (c j)) ≤ g (c i₀) - g a :=
      ih S' (c i₀) hcard' hab' hac' hcd' hdb' hsep'
    have hsplit :
        (g (d i₀) - g (c i₀)) + ∑ j ∈ S', (g (d j) - g (c j)) =
          ∑ j ∈ S, (g (d j) - g (c j)) :=
      Finset.add_sum_erase S (fun j ↦ g (d j) - g (c j)) hi₀S
    have hg_di₀_le : g (d i₀) ≤ g b := hg (hdb i₀ hi₀S)
    linarith

/-- Monotone disjoint increment sum bound (endpoint separation form): if `g : ℝ → ℝ` is
monotone and `(c i, d i)` (`i ∈ S`) are pairwise separated subintervals of `[a, b]` with
`a ≤ b` and `c i < d i`, then `∑ i ∈ S, (g (d i) - g (c i)) ≤ g b - g a`. -/
theorem sum_monotone_sub_le_of_sep {ι : Type*}
    {g : ℝ → ℝ}
    (hg : Monotone g)
    (S : Finset ι)
    (c d : ι → ℝ)
    {a b : ℝ}
    (hab : a ≤ b)
    (hac : ∀ i ∈ S, a ≤ c i)
    (hcd : ∀ i ∈ S, c i < d i)
    (hdb : ∀ i ∈ S, d i ≤ b)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d i ≤ c j ∨ d j ≤ c i) :
    ∑ i ∈ S, (g (d i) - g (c i)) ≤ g b - g a :=
  sum_monotone_sub_le_of_sep_aux S.card hg S c d a b rfl hab hac hcd hdb hsep

/-- Monotone disjoint increment sum bound: if `g : ℝ → ℝ` is monotone and the open intervals
`(c i, d i)` (`i ∈ S`) inside `[a, b]` (`a ≤ b`, `c i < d i`) are pairwise disjoint, then
`∑ i ∈ S, (g (d i) - g (c i)) ≤ g b - g a`. -/
theorem sum_monotone_sub_le_of_pairwiseDisjoint_Ioo {ι : Type*}
    {g : ℝ → ℝ}
    (hg : Monotone g)
    (S : Finset ι)
    (c d : ι → ℝ)
    {a b : ℝ}
    (hab : a ≤ b)
    (hac : ∀ i ∈ S, a ≤ c i)
    (hcd : ∀ i ∈ S, c i < d i)
    (hdb : ∀ i ∈ S, d i ≤ b)
    (hdisj : (S : Set ι).PairwiseDisjoint (fun i ↦ Set.Ioo (c i) (d i))) :
    ∑ i ∈ S, (g (d i) - g (c i)) ≤ g b - g a := by
  apply sum_monotone_sub_le_of_sep hg S c d hab hac hcd hdb
  intro i hi j hj hne
  have hi_coe : i ∈ (S : Set ι) := Finset.mem_coe.mpr hi
  have hj_coe : j ∈ (S : Set ι) := Finset.mem_coe.mpr hj
  exact (disjoint_Ioo_iff_le (hcd i hi) (hcd j hj)).mp (hdisj hi_coe hj_coe hne)

/-!
## 2. Hardy--Littlewood / Vitali Local Lipschitz Point Existence for Monotone Functions
-/

/-- Symmetric increment domination for monotone functions: whenever `|h| ≤ r`, the absolute
difference `|g (u + h) - g u|` is bounded by `g (u + r) - g (u - r)`. -/
theorem abs_monotone_shift_sub_le_symm_sub {g : ℝ → ℝ}
    (hg : Monotone g)
    {u h r : ℝ}
    (hhr : |h| ≤ r) :
    |g (u + h) - g u| ≤ g (u + r) - g (u - r) := by
  have hr_nonneg : 0 ≤ r := le_trans (abs_nonneg h) hhr
  have hh_bounds : -r ≤ h ∧ h ≤ r := abs_le.mp hhr
  rcases hh_bounds with ⟨hh_lo, hh_hi⟩
  have huh_lo : u - r ≤ u + h := by
    linarith
  have huh_hi : u + h ≤ u + r := by
    linarith
  have hu_lo : u - r ≤ u := by
    linarith
  have hu_hi : u ≤ u + r := by
    linarith
  have hguh_lo : g (u - r) ≤ g (u + h) := hg huh_lo
  have hguh_hi : g (u + h) ≤ g (u + r) := hg huh_hi
  have hgu_lo : g (u - r) ≤ g u := hg hu_lo
  have hgu_hi : g u ≤ g (u + r) := hg hu_hi
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-- Hardy--Littlewood / Vitali local Lipschitz point existence theorem for monotone functions:
for every monotone function `g : ℝ → ℝ` and every nondegenerate interval `[a, b]` (`a < b`),
there exists an interior point `u ∈ [a + (b - a) / 4, b - (b - a) / 4]` at which all shifts
`h` with `|h| ≤ (b - a) / 4` obey `|g (u + h) - g u| ≤ (12 * (g b - g a) / (b - a)) * |h|`. -/
theorem exists_lipschitz_point_of_monotone {g : ℝ → ℝ}
    (hg : Monotone g)
    {a b : ℝ}
    (hab : a < b) :
    ∃ u ∈ Set.Icc (a + (b - a) / 4) (b - (b - a) / 4),
      ∀ h : ℝ, |h| ≤ (b - a) / 4 →
        |g (u + h) - g u| ≤ (12 * (g b - g a) / (b - a)) * |h| := by
  let L : ℝ := b - a
  have hL_pos : 0 < L := sub_pos.mpr hab
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  let p : ℝ := a + L / 4
  let q : ℝ := b - L / 4
  have hpq : p ≤ q := by
    dsimp [p, q, L]
    linarith
  by_contra h_contra
  push Not at h_contra
  let K : Set ℝ := Set.Icc p q
  let hChoice : K → ℝ := fun x ↦ Classical.choose (h_contra x.1 x.2)
  have hh_spec :
      ∀ x : K,
        |hChoice x| ≤ L / 4 ∧
          (12 * (g b - g a) / L) * |hChoice x| < |g (x.1 + hChoice x) - g x.1| :=
    fun x ↦ Classical.choose_spec (h_contra x.1 x.2)
  let uFn : K → ℝ := fun x ↦ x.1
  let rFn : K → ℝ := fun x ↦ |hChoice x|
  have hr_pos : ∀ x : K, 0 < rFn x := by
    intro x
    by_contra hr_le
    push Not at hr_le
    have hr_nonneg : 0 ≤ rFn x := abs_nonneg (hChoice x)
    have hr_zero : |hChoice x| = 0 := le_antisymm hr_le hr_nonneg
    have hh_zero : hChoice x = 0 := abs_eq_zero.mp hr_zero
    have hlt := (hh_spec x).2
    rw [hh_zero, abs_zero, mul_zero, add_zero, sub_self, abs_zero] at hlt
    exact lt_irrefl 0 hlt
  have hinc_gt :
      ∀ x : K,
        (12 * (g b - g a) / L) * rFn x < g (uFn x + rFn x) - g (uFn x - rFn x) := by
    intro x
    have hsymm :
        |g (uFn x + hChoice x) - g (uFn x)| ≤ g (uFn x + rFn x) - g (uFn x - rFn x) :=
      abs_monotone_shift_sub_le_symm_sub hg (le_refl (rFn x))
    exact lt_of_lt_of_le (hh_spec x).2 hsymm
  have hK_open : ∀ x : K, IsOpen (Set.Ioo (uFn x - rFn x) (uFn x + rFn x)) :=
    fun _ ↦ isOpen_Ioo
  have hK_cov : K ⊆ ⋃ x : K, Set.Ioo (uFn x - rFn x) (uFn x + rFn x) := by
    intro y hy
    rw [Set.mem_iUnion]
    refine ⟨⟨y, hy⟩, ?_⟩
    have hry : 0 < rFn ⟨y, hy⟩ := hr_pos ⟨y, hy⟩
    dsimp [uFn]
    constructor
    · linarith
    · linarith
  obtain ⟨T, hT_cov⟩ :=
    isCompact_Icc.elim_finite_subcover
      (fun x : K ↦ Set.Ioo (uFn x - rFn x) (uFn x + rFn x))
      hK_open
      hK_cov
  obtain ⟨S, _, hS_disj, _, hlen_S⟩ :=
    exists_vitali_three_cover_of_Icc T uFn rFn hpq (fun x _ ↦ hr_pos x) hT_cov
  have hqp_eq : q - p = L / 2 := by
    dsimp [p, q, L]
    ring
  have hsum_r_ge : L / 12 ≤ ∑ i ∈ S, rFn i := by
    linarith
  have hS_ne : S.Nonempty := by
    by_contra hS_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
    rw [hS_empty, Finset.sum_empty] at hsum_r_ge
    linarith
  have hsum_lt :
      ∑ i ∈ S, ((12 * (g b - g a) / L) * rFn i) <
        ∑ i ∈ S, (g (uFn i + rFn i) - g (uFn i - rFn i)) := by
    apply Finset.sum_lt_sum_of_nonempty hS_ne
    intro i _
    exact hinc_gt i
  have hsum_factor :
      ∑ i ∈ S, ((12 * (g b - g a) / L) * rFn i) =
        (12 * (g b - g a) / L) * ∑ i ∈ S, rFn i :=
    (Finset.mul_sum S rFn (12 * (g b - g a) / L)).symm
  have hg_nonneg : 0 ≤ g b - g a := sub_nonneg.mpr (hg (le_of_lt hab))
  have hslope_nonneg : 0 ≤ 12 * (g b - g a) / L := by
    apply div_nonneg
    · linarith
    · exact le_of_lt hL_pos
  have hlhs_ge :
      (12 * (g b - g a) / L) * (L / 12) ≤
        (12 * (g b - g a) / L) * ∑ i ∈ S, rFn i :=
    mul_le_mul_of_nonneg_left hsum_r_ge hslope_nonneg
  have hlhs_cancel : (12 * (g b - g a) / L) * (L / 12) = g b - g a := by
    field_simp [hL_ne]
  have hac_S : ∀ i ∈ S, a ≤ uFn i - rFn i := by
    intro i _
    have hui_lo : a + L / 4 ≤ uFn i := i.2.1
    have hri_le : rFn i ≤ L / 4 := (hh_spec i).1
    linarith
  have hcd_S : ∀ i ∈ S, uFn i - rFn i < uFn i + rFn i := by
    intro i _
    have hri_pos : 0 < rFn i := hr_pos i
    linarith
  have hdb_S : ∀ i ∈ S, uFn i + rFn i ≤ b := by
    intro i _
    have hui_hi : uFn i ≤ b - L / 4 := i.2.2
    have hri_le : rFn i ≤ L / 4 := (hh_spec i).1
    linarith
  have hrhs_le :
      ∑ i ∈ S, (g (uFn i + rFn i) - g (uFn i - rFn i)) ≤ g b - g a :=
    sum_monotone_sub_le_of_pairwiseDisjoint_Ioo hg S
      (fun i ↦ uFn i - rFn i)
      (fun i ↦ uFn i + rFn i)
      (le_of_lt hab)
      hac_S
      hcd_S
      hdb_S
      hS_disj
  linarith

/-- Slope-bounded form of the Vitali local Lipschitz point existence theorem: if `g` is
monotone on `[a, b]` (`a < b`) with total increment `g b - g a ≤ M * (b - a)`, then there
exists `u ∈ [a + (b - a) / 4, b - (b - a) / 4]` with local Lipschitz constant `12 * M` at all
displacements `|h| ≤ (b - a) / 4`. -/
theorem exists_lipschitz_point_of_monotone_le {g : ℝ → ℝ}
    (hg : Monotone g)
    {a b M : ℝ}
    (hab : a < b)
    (hslope : g b - g a ≤ M * (b - a)) :
    ∃ u ∈ Set.Icc (a + (b - a) / 4) (b - (b - a) / 4),
      ∀ h : ℝ, |h| ≤ (b - a) / 4 →
        |g (u + h) - g u| ≤ 12 * M * |h| := by
  obtain ⟨u, hu_mem, hu_lip⟩ := exists_lipschitz_point_of_monotone hg hab
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hquot_le : 12 * (g b - g a) / (b - a) ≤ 12 * M := by
    rw [div_le_iff₀ hba_pos]
    linarith
  refine ⟨u, hu_mem, ?_⟩
  intro h hh
  have hstep := hu_lip h hh
  have hmul :
      (12 * (g b - g a) / (b - a)) * |h| ≤ (12 * M) * |h| :=
    mul_le_mul_of_nonneg_right hquot_le (abs_nonneg h)
  linarith

/-!
## 3. Bourgain's Multiplicative Regular-Scale Existence Theorem
-/

/-- Bourgain's multiplicative regular-scale predicate (Tao--Vu, Definition 4.24): a positive
scale `ρ > 0` is `(C, δ)`-regular for a growth profile `V : ℝ → ℝ` if `δ > 0` and every
relative perturbation `κ` with `|κ| ≤ δ` satisfies `|V ((1 + κ) * ρ) - V ρ| ≤ C * |κ| * V ρ`. -/
def IsRegularScale (V : ℝ → ℝ) (C δ ρ : ℝ) : Prop :=
  0 < ρ ∧ 0 < δ ∧ ∀ κ : ℝ, |κ| ≤ δ → |V ((1 + κ) * ρ) - V ρ| ≤ C * |κ| * V ρ

/-- Definitional unfolding equivalence for `IsRegularScale`. -/
@[scoped simp]
theorem isRegularScale_iff {V : ℝ → ℝ} {C δ ρ : ℝ} :
    IsRegularScale V C δ ρ ↔
      0 < ρ ∧ 0 < δ ∧ ∀ κ : ℝ, |κ| ≤ δ → |V ((1 + κ) * ρ) - V ρ| ≤ C * |κ| * V ρ :=
  Iff.rfl

/-- Positivity of a regular scale `ρ`. -/
theorem IsRegularScale.rho_pos {V : ℝ → ℝ} {C δ ρ : ℝ}
    (hreg : IsRegularScale V C δ ρ) :
    0 < ρ :=
  hreg.1

/-- Positivity of the relative perturbation window `δ` in `IsRegularScale`. -/
theorem IsRegularScale.delta_pos {V : ℝ → ℝ} {C δ ρ : ℝ}
    (hreg : IsRegularScale V C δ ρ) :
    0 < δ :=
  hreg.2.1

/-- Direct projection of the two-sided relative deviation bound from `IsRegularScale`. -/
theorem IsRegularScale.abs_sub_le {V : ℝ → ℝ} {C δ ρ κ : ℝ}
    (hreg : IsRegularScale V C δ ρ)
    (hκ : |κ| ≤ δ) :
    |V ((1 + κ) * ρ) - V ρ| ≤ C * |κ| * V ρ :=
  hreg.2.2 κ hκ

/-- Monotonicity of `IsRegularScale` under enlarging the Lipschitz constant `C` and shrinking
the positive window `δ`, when `0 ≤ V ρ`. -/
theorem IsRegularScale.mono {V : ℝ → ℝ} {C C' δ δ' ρ : ℝ}
    (hreg : IsRegularScale V C δ ρ)
    (hVρ : 0 ≤ V ρ)
    (hC : C ≤ C')
    (hδ'_pos : 0 < δ')
    (hδ' : δ' ≤ δ) :
    IsRegularScale V C' δ' ρ := by
  refine ⟨hreg.1, hδ'_pos, ?_⟩
  intro κ hκ
  have hstep : |V ((1 + κ) * ρ) - V ρ| ≤ C * |κ| * V ρ :=
    hreg.2.2 κ (le_trans hκ hδ')
  have hCκ : C * |κ| ≤ C' * |κ| :=
    mul_le_mul_of_nonneg_right hC (abs_nonneg κ)
  have hrhs : C * |κ| * V ρ ≤ C' * |κ| * V ρ :=
    mul_le_mul_of_nonneg_right hCκ hVρ
  exact le_trans hstep hrhs

/-- Positive vertical rescaling invariance of `IsRegularScale`: multiplying a profile `V` by a
positive constant `c > 0` preserves `(C, δ)`-regularity at `ρ`. -/
theorem IsRegularScale.const_mul {V : ℝ → ℝ} {C δ ρ c : ℝ}
    (hreg : IsRegularScale V C δ ρ)
    (hc : 0 < c) :
    IsRegularScale (fun r ↦ c * V r) C δ ρ := by
  refine ⟨hreg.1, hreg.2.1, ?_⟩
  intro κ hκ
  have hstep := hreg.2.2 κ hκ
  have hsub : c * V ((1 + κ) * ρ) - c * V ρ = c * (V ((1 + κ) * ρ) - V ρ) := by
    ring
  rw [hsub, abs_mul, abs_of_pos hc]
  have hmul : c * |V ((1 + κ) * ρ) - V ρ| ≤ c * (C * |κ| * V ρ) :=
    mul_le_mul_of_nonneg_left hstep (le_of_lt hc)
  linarith

/-- Outer annulus / upper shell increment bound: if `ρ` is `(C, δ)`-regular for `V` and
`0 ≤ κ ≤ δ`, then `V ((1 + κ) * ρ) - V ρ ≤ C * κ * V ρ`. -/
theorem IsRegularScale.sub_le_of_nonneg {V : ℝ → ℝ} {C δ ρ κ : ℝ}
    (hreg : IsRegularScale V C δ ρ)
    (hκ0 : 0 ≤ κ)
    (hκδ : κ ≤ δ) :
    V ((1 + κ) * ρ) - V ρ ≤ C * κ * V ρ := by
  have habs_κ : |κ| = κ := abs_of_nonneg hκ0
  have hκ_abs_le : |κ| ≤ δ := by
    rw [habs_κ]
    exact hκδ
  have hstep := hreg.2.2 κ hκ_abs_le
  rw [habs_κ] at hstep
  exact le_trans (le_abs_self (V ((1 + κ) * ρ) - V ρ)) hstep

/-- Inner annulus / lower shell increment bound: if `ρ` is `(C, δ)`-regular for `V` and
`0 ≤ κ ≤ δ`, then `V ρ - V ((1 - κ) * ρ) ≤ C * κ * V ρ`. -/
theorem IsRegularScale.self_sub_le_of_nonneg {V : ℝ → ℝ} {C δ ρ κ : ℝ}
    (hreg : IsRegularScale V C δ ρ)
    (hκ0 : 0 ≤ κ)
    (hκδ : κ ≤ δ) :
    V ρ - V ((1 - κ) * ρ) ≤ C * κ * V ρ := by
  have habs_neg : |-κ| = κ := by
    rw [abs_neg]
    exact abs_of_nonneg hκ0
  have hneg_le : |-κ| ≤ δ := by
    rw [habs_neg]
    exact hκδ
  have hstep := hreg.2.2 (-κ) hneg_le
  have harg : (1 + -κ) * ρ = (1 - κ) * ρ := by
    ring
  rw [harg, habs_neg] at hstep
  have hneg_self : V ρ - V ((1 - κ) * ρ) ≤ |V ((1 - κ) * ρ) - V ρ| := by
    have h1 := neg_le_abs (V ((1 - κ) * ρ) - V ρ)
    linarith
  exact le_trans hneg_self hstep

/-- Full two-sided symmetric shell bound: if `ρ` is `(C, δ)`-regular for `V` and `0 ≤ κ ≤ δ`,
then `V ((1 + κ) * ρ) - V ((1 - κ) * ρ) ≤ 2 * C * κ * V ρ`. -/
theorem IsRegularScale.shell_sub_le {V : ℝ → ℝ} {C δ ρ κ : ℝ}
    (hreg : IsRegularScale V C δ ρ)
    (hκ0 : 0 ≤ κ)
    (hκδ : κ ≤ δ) :
    V ((1 + κ) * ρ) - V ((1 - κ) * ρ) ≤ 2 * C * κ * V ρ := by
  have houter := hreg.sub_le_of_nonneg hκ0 hκδ
  have hinner := hreg.self_sub_le_of_nonneg hκ0 hκδ
  linarith

/-- Elementary quadratic-free logarithmic perturbation bound around `1`: for every `x : ℝ`
with `0 < x` and `|x - 1| ≤ 1 / 16`, one has `|Real.log x| ≤ 2 * |x - 1|`. -/
theorem abs_log_le_two_mul_abs_sub_one {x : ℝ}
    (hx_pos : 0 < x)
    (hx : |x - 1| ≤ 1 / 16) :
    |Real.log x| ≤ 2 * |x - 1| := by
  have hx_bounds : -(1 / 16) ≤ x - 1 ∧ x - 1 ≤ 1 / 16 := abs_le.mp hx
  rcases hx_bounds with ⟨hx_lo, _⟩
  have hx_half : (1 : ℝ) / 2 ≤ x := by
    linarith
  have habs_nonneg : 0 ≤ |x - 1| := abs_nonneg (x - 1)
  have hsub_le_abs : x - 1 ≤ |x - 1| := le_abs_self (x - 1)
  have hneg_le_abs : -(x - 1) ≤ |x - 1| := neg_le_abs (x - 1)
  have hupper : Real.log x ≤ 2 * |x - 1| := by
    have hlog1 : Real.log x ≤ x - 1 :=
      Real.log_le_sub_one_of_pos hx_pos
    linarith
  have hlower : -(2 * |x - 1|) ≤ Real.log x := by
    have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx_pos
    have hlog_inv : Real.log x⁻¹ ≤ x⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at hlog_inv
    have hmul_ge : |x - 1| ≤ (2 * |x - 1|) * x := by
      have hstep := mul_le_mul_of_nonneg_left hx_half (by positivity : 0 ≤ 2 * |x - 1|)
      linarith
    have hprod_ge_one : 1 ≤ (1 + 2 * |x - 1|) * x := by
      have hexpand : (1 + 2 * |x - 1|) * x = 1 + (x - 1) + (2 * |x - 1|) * x := by
        ring
      linarith
    have hinv_le : x⁻¹ ≤ 1 + 2 * |x - 1| := by
      rw [inv_eq_one_div, div_le_iff₀ hx_pos]
      exact hprod_ge_one
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

private lemma abs_log_one_add_le_two_mul_abs {κ : ℝ} (hκ : |κ| ≤ 1 / 16) :
    |Real.log (1 + κ)| ≤ 2 * |κ| := by
  have hκ_lo : -(1 / 16) ≤ κ := (abs_le.mp hκ).1
  have hpos : 0 < 1 + κ := by
    linarith
  have hsub : (1 + κ) - 1 = κ := by
    ring
  have hbound : |(1 + κ) - 1| ≤ 1 / 16 := by
    rw [hsub]
    exact hκ
  have hres := abs_log_le_two_mul_abs_sub_one hpos hbound
  rw [hsub] at hres
  exact hres

/-- Numerical comparison `(1 : ℝ) / 8 < Real.log 2 / 4` ensuring that logarithmic
perturbations from small multiplicative windows fit inside the Vitali quarter-radius
`Real.log 2 / 4`. -/
theorem one_eighth_lt_log_two_div_four : (1 : ℝ) / 8 < Real.log 2 / 4 := by
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  linarith

/-- Lower exponential convexity bound in difference form: `1 - Real.exp (-x) ≤ x` for all
`x : ℝ`. -/
theorem one_sub_exp_neg_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  have hexp : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
  linarith

/-- Absolute lower exponential deviation bound for nonnegative arguments: if `0 ≤ x`, then
`|Real.exp (-x) - 1| ≤ x`. -/
theorem abs_exp_neg_sub_one_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - 1| ≤ x := by
  have hexp_le_one : Real.exp (-x) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have habs_eq : |Real.exp (-x) - 1| = 1 - Real.exp (-x) := by
    rw [abs_of_nonpos]
    · ring
    · linarith
  rw [habs_eq]
  exact one_sub_exp_neg_le x

/-- Upper exponential linear bound on `[0, 1 / 2]`: if `0 ≤ x` and `x ≤ 1 / 2`, then
`Real.exp x - 1 ≤ 2 * x`. -/
theorem exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hexp_ge_one : 1 ≤ Real.exp x := Real.one_le_exp hx0
  have hneg : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at hneg
  have hmul : (-x + 1) * Real.exp x ≤ (Real.exp x)⁻¹ * Real.exp x :=
    mul_le_mul_of_nonneg_right hneg (le_of_lt hexp_pos)
  rw [inv_mul_cancel₀ (ne_of_gt hexp_pos)] at hmul
  have hprod_le : (1 - x) * (Real.exp x - 1) ≤ x := by
    linarith
  have hhalf_le : (1 : ℝ) / 2 ≤ 1 - x := by
    linarith
  have hsub_nonneg : 0 ≤ Real.exp x - 1 := by
    linarith
  have hhalf_mul : (1 / 2) * (Real.exp x - 1) ≤ (1 - x) * (Real.exp x - 1) :=
    mul_le_mul_of_nonneg_right hhalf_le hsub_nonneg
  linarith

/-- Two-sided exponential deviation bound on `[-1 / 2, 1 / 2]`: if `|x| ≤ 1 / 2`, then
`|Real.exp x - 1| ≤ 2 * |x|`. -/
theorem abs_exp_sub_one_le_two_mul_abs {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  rcases le_or_gt 0 x with hx_nonneg | hx_neg
  · have habs_x : |x| = x := abs_of_nonneg hx_nonneg
    rw [habs_x] at hx ⊢
    have hexp_ge_one : 1 ≤ Real.exp x := Real.one_le_exp hx_nonneg
    have habs_exp : |Real.exp x - 1| = Real.exp x - 1 :=
      abs_of_nonneg (sub_nonneg.mpr hexp_ge_one)
    rw [habs_exp]
    exact exp_sub_one_le_two_mul hx_nonneg hx
  · have hneg_pos : 0 < -x := neg_pos.mpr hx_neg
    have habs_x : |x| = -x := abs_of_neg hx_neg
    have hstep : |Real.exp (-(-x)) - 1| ≤ -x :=
      abs_exp_neg_sub_one_le (le_of_lt hneg_pos)
    rw [neg_neg] at hstep
    rw [habs_x]
    linarith

private lemma exists_isRegularScale_of_log_ratio_le {V : ℝ → ℝ}
    (hV : Monotone V)
    {ρ₀ B : ℝ}
    (hρ₀ : 0 < ρ₀)
    (hB : 1 ≤ B)
    (hV_pos : 0 < V (ρ₀ / 2))
    (hdoub : Real.log (V ρ₀) - Real.log (V (ρ₀ / 2)) ≤ B * Real.log 2) :
    ∃ ρ ∈ Set.Icc (ρ₀ / 2) ρ₀, IsRegularScale V (50 * B) (1 / (50 * B)) ρ := by
  let g : ℝ → ℝ := fun t ↦ Real.log (max (V (ρ₀ * Real.exp t)) (V (ρ₀ / 2)))
  have hg_mono : Monotone g := by
    intro t₁ t₂ ht
    dsimp [g]
    apply Real.log_le_log
    · exact lt_of_lt_of_le hV_pos (le_max_right (V (ρ₀ * Real.exp t₁)) (V (ρ₀ / 2)))
    · apply max_le_max_right (V (ρ₀ / 2))
      apply hV
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (le_of_lt hρ₀)
  have hlog2_pos : 0 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hab : -Real.log 2 < (0 : ℝ) := by
    linarith
  have hexp_neg_log2 : ρ₀ * Real.exp (-Real.log 2) = ρ₀ / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring
  have hg_left : g (-Real.log 2) = Real.log (V (ρ₀ / 2)) := by
    dsimp [g]
    rw [hexp_neg_log2, max_self]
  have hhalf_le_ρ₀ : ρ₀ / 2 ≤ ρ₀ := by
    linarith
  have hg_right : g 0 = Real.log (V ρ₀) := by
    dsimp [g]
    rw [Real.exp_zero, mul_one, max_eq_left (hV hhalf_le_ρ₀)]
  have hg_slope : g 0 - g (-Real.log 2) ≤ B * ((0 : ℝ) - (-Real.log 2)) := by
    rw [hg_right, hg_left]
    linarith
  obtain ⟨u, hu_mem, hu_lip⟩ := exists_lipschitz_point_of_monotone_le hg_mono hab hg_slope
  rcases hu_mem with ⟨hu_lo, hu_hi⟩
  let ρ : ℝ := ρ₀ * Real.exp u
  have hu_ge_neg_log2 : -Real.log 2 ≤ u := by
    linarith
  have hu_le_zero : u ≤ 0 := by
    linarith
  have hρ_lo : ρ₀ / 2 ≤ ρ := by
    dsimp [ρ]
    rw [← hexp_neg_log2]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu_ge_neg_log2) (le_of_lt hρ₀)
  have hρ_hi : ρ ≤ ρ₀ := by
    dsimp [ρ]
    have hexp_u_le : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu_le_zero
    have hstep := mul_le_mul_of_nonneg_left hexp_u_le (le_of_lt hρ₀)
    linarith
  have hρ_pos : 0 < ρ := by
    linarith
  have hVρ_ge : V (ρ₀ / 2) ≤ V ρ := hV hρ_lo
  have hVρ_pos : 0 < V ρ := lt_of_lt_of_le hV_pos hVρ_ge
  have hg_u : g u = Real.log (V ρ) := by
    dsimp [g, ρ]
    rw [max_eq_left hVρ_ge]
  have hB_pos : 0 < B := by
    linarith
  have hδ_pos : 0 < 1 / (50 * B) := by
    positivity
  refine ⟨ρ, ⟨hρ_lo, hρ_hi⟩, hρ_pos, hδ_pos, ?_⟩
  intro κ hκ
  have h50_le : (50 : ℝ) ≤ 50 * B := by
    linarith
  have hδ_le_50 : 1 / (50 * B) ≤ 1 / 50 :=
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 50) h50_le
  have hκ_le_50 : |κ| ≤ 1 / 50 := le_trans hκ hδ_le_50
  have hκ_le_16 : |κ| ≤ 1 / 16 := by
    linarith
  have hκ_bounds : -(1 / 50) ≤ κ ∧ κ ≤ 1 / 50 := abs_le.mp hκ_le_50
  have h1κ_pos : 0 < 1 + κ := by
    linarith [hκ_bounds.1]
  let h : ℝ := Real.log (1 + κ)
  have hh_le_two_κ : |h| ≤ 2 * |κ| := abs_log_one_add_le_two_mul_abs hκ_le_16
  have hh_le_quarter_log2 : |h| ≤ ((0 : ℝ) - (-Real.log 2)) / 4 := by
    have hlog2_eighth := one_eighth_lt_log_two_div_four
    linarith
  have hlip_h : |g (u + h) - g u| ≤ 12 * B * |h| := hu_lip h hh_le_quarter_log2
  have huh_ge : -Real.log 2 ≤ u + h := by
    have hneg_h : -(|h|) ≤ h := neg_abs_le h
    linarith
  have hexp_uh : ρ₀ * Real.exp (u + h) = (1 + κ) * ρ := by
    dsimp [ρ, h]
    rw [Real.exp_add, Real.exp_log h1κ_pos]
    ring
  have h1κρ_ge : ρ₀ / 2 ≤ (1 + κ) * ρ := by
    rw [← hexp_uh, ← hexp_neg_log2]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr huh_ge) (le_of_lt hρ₀)
  have hV_1κρ_ge : V (ρ₀ / 2) ≤ V ((1 + κ) * ρ) := hV h1κρ_ge
  have hV_1κρ_pos : 0 < V ((1 + κ) * ρ) := lt_of_lt_of_le hV_pos hV_1κρ_ge
  have hg_uh : g (u + h) = Real.log (V ((1 + κ) * ρ)) := by
    dsimp [g]
    rw [hexp_uh, max_eq_left hV_1κρ_ge]
  let y : ℝ := Real.log (V ((1 + κ) * ρ)) - Real.log (V ρ)
  have hy_bound : |y| ≤ 24 * B * |κ| := by
    have heq_y : y = g (u + h) - g u := by
      dsimp [y]
      rw [hg_uh, hg_u]
    rw [heq_y]
    have h12 : 12 * B * |h| ≤ 12 * B * (2 * |κ|) :=
      mul_le_mul_of_nonneg_left hh_le_two_κ (by positivity : 0 ≤ 12 * B)
    linarith
  have hBκ_le : B * |κ| ≤ 1 / 50 := by
    have hmul := mul_le_mul_of_nonneg_left hκ (le_of_lt hB_pos)
    have hrhs_eq : B * (1 / (50 * B)) = 1 / 50 := by
      have hB_ne : B ≠ 0 := ne_of_gt hB_pos
      field_simp [hB_ne]
    linarith
  have hy_half : |y| ≤ 1 / 2 := by
    linarith
  have hexp_y : Real.exp y = V ((1 + κ) * ρ) / V ρ := by
    dsimp [y]
    rw [← Real.log_div (ne_of_gt hV_1κρ_pos) (ne_of_gt hVρ_pos)]
    exact Real.exp_log (div_pos hV_1κρ_pos hVρ_pos)
  have hexp_dev : |V ((1 + κ) * ρ) / V ρ - 1| ≤ 2 * |y| := by
    rw [← hexp_y]
    exact abs_exp_sub_one_le_two_mul_abs hy_half
  have hquot_dev : |V ((1 + κ) * ρ) / V ρ - 1| ≤ 50 * B * |κ| := by
    have habs_nonneg : 0 ≤ B * |κ| := mul_nonneg (le_of_lt hB_pos) (abs_nonneg κ)
    linarith
  have hmul_Vρ :
      |V ((1 + κ) * ρ) / V ρ - 1| * V ρ ≤ (50 * B * |κ|) * V ρ :=
    mul_le_mul_of_nonneg_right hquot_dev (le_of_lt hVρ_pos)
  have hlhs_eq : |V ((1 + κ) * ρ) - V ρ| = |V ((1 + κ) * ρ) / V ρ - 1| * V ρ := by
    have hsub_eq : V ((1 + κ) * ρ) - V ρ = (V ((1 + κ) * ρ) / V ρ - 1) * V ρ := by
      have hVρ_ne : V ρ ≠ 0 := ne_of_gt hVρ_pos
      field_simp [hVρ_ne]
    rw [hsub_eq, abs_mul, abs_of_pos hVρ_pos]
  linarith

/-- Bourgain's doubling-to-regularity theorem (Bourgain 1999, Tao--Vu, Lemma 4.25): let
`V : ℝ → ℝ` be any monotone growth profile, let `0 < ρ₀`, let `d : ℕ` satisfy `1 ≤ d`, and
assume `0 < V (ρ₀ / 2)` and `V ρ₀ ≤ 4 ^ d * V (ρ₀ / 2)`. Then there exists a regular scale
`ρ ∈ [ρ₀ / 2, ρ₀]` satisfying `IsRegularScale V (100 * d) (1 / (100 * d)) ρ`. -/
theorem exists_isRegularScale_of_four_pow_doubling {V : ℝ → ℝ}
    (hV : Monotone V)
    {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀)
    {d : ℕ}
    (hd : 1 ≤ d)
    (hV_pos : 0 < V (ρ₀ / 2))
    (hdoub : V ρ₀ ≤ (4 : ℝ) ^ d * V (ρ₀ / 2)) :
    ∃ ρ ∈ Set.Icc (ρ₀ / 2) ρ₀,
      IsRegularScale V (100 * (d : ℝ)) (1 / (100 * (d : ℝ))) ρ := by
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hB : (1 : ℝ) ≤ 2 * (d : ℝ) := by
    linarith
  have hhalf_le : ρ₀ / 2 ≤ ρ₀ := by
    linarith
  have hVρ₀_pos : 0 < V ρ₀ := lt_of_lt_of_le hV_pos (hV hhalf_le)
  have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ d := by
    positivity
  have hlog_le :
      Real.log (V ρ₀) ≤ Real.log ((4 : ℝ) ^ d * V (ρ₀ / 2)) :=
    Real.log_le_log hVρ₀_pos hdoub
  rw [Real.log_mul (ne_of_gt hpow_pos) (ne_of_gt hV_pos), Real.log_pow] at hlog_le
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by
      norm_num
    rw [h4, Real.log_pow]
    norm_num
  rw [hlog4] at hlog_le
  have hratio :
      Real.log (V ρ₀) - Real.log (V (ρ₀ / 2)) ≤ (2 * (d : ℝ)) * Real.log 2 := by
    linarith
  obtain ⟨ρ, hρ_mem, hρ_reg⟩ :=
    exists_isRegularScale_of_log_ratio_le hV hρ₀ hB hV_pos hratio
  have hC_eq : 50 * (2 * (d : ℝ)) = 100 * (d : ℝ) := by
    ring
  rw [hC_eq] at hρ_reg
  exact ⟨ρ, hρ_mem, hρ_reg⟩

/-- General `M`-doubling regular-scale corollary: if `V : ℝ → ℝ` is monotone, `0 < ρ₀`,
`1 ≤ M`, `0 < V (ρ₀ / 2)`, and `V ρ₀ ≤ M * V (ρ₀ / 2)`, then there exists a scale
`ρ ∈ [ρ₀ / 2, ρ₀]` which is `(50 * (1 + 2 * Real.log M), 1 / (100 * M))`-regular for `V`. -/
theorem exists_isRegularScale_of_mul_doubling {V : ℝ → ℝ}
    (hV : Monotone V)
    {ρ₀ M : ℝ}
    (hρ₀ : 0 < ρ₀)
    (hM : 1 ≤ M)
    (hV_pos : 0 < V (ρ₀ / 2))
    (hdoub : V ρ₀ ≤ M * V (ρ₀ / 2)) :
    ∃ ρ ∈ Set.Icc (ρ₀ / 2) ρ₀,
      IsRegularScale V
        (50 * (1 + 2 * Real.log M))
        (1 / (100 * M))
        ρ := by
  have hlog2_gt_half : (1 : ℝ) / 2 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hlogM_nonneg : 0 ≤ Real.log M := Real.log_nonneg hM
  let B : ℝ := 1 + 2 * Real.log M
  have hB : 1 ≤ B := by
    dsimp [B]
    linarith
  have hhalf_le : ρ₀ / 2 ≤ ρ₀ := by
    linarith
  have hVρ₀_pos : 0 < V ρ₀ := lt_of_lt_of_le hV_pos (hV hhalf_le)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hlog_le : Real.log (V ρ₀) ≤ Real.log (M * V (ρ₀ / 2)) :=
    Real.log_le_log hVρ₀_pos hdoub
  rw [Real.log_mul (ne_of_gt hM_pos) (ne_of_gt hV_pos)] at hlog_le
  have htwo_log2 : 1 ≤ 2 * Real.log 2 := by
    linarith
  have hlogM_le : Real.log M ≤ (2 * Real.log M) * Real.log 2 := by
    have hmul := mul_le_mul_of_nonneg_left htwo_log2 hlogM_nonneg
    linarith
  have hratio : Real.log (V ρ₀) - Real.log (V (ρ₀ / 2)) ≤ B * Real.log 2 := by
    dsimp [B]
    linarith
  obtain ⟨ρ, hρ_mem, hρ_reg⟩ :=
    exists_isRegularScale_of_log_ratio_le hV hρ₀ hB hV_pos hratio
  have hVρ_nonneg : 0 ≤ V ρ := le_of_lt (lt_of_lt_of_le hV_pos (hV hρ_mem.1))
  have hlogM_sub : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos hM_pos
  have h50B_pos : 0 < 50 * B := by
    positivity
  have h50B_le : 50 * B ≤ 100 * M := by
    dsimp [B]
    linarith
  have hδ'_pos : 0 < 1 / (100 * M) := by
    positivity
  have hδ'_le : 1 / (100 * M) ≤ 1 / (50 * B) :=
    one_div_le_one_div_of_le h50B_pos h50B_le
  exact ⟨ρ, hρ_mem, hρ_reg.mono hVρ_nonneg le_rfl hδ'_pos hδ'_le⟩

/-!
## 4. Concrete Growth Producers, Witnesses, and Jump-Discontinuity Sharpness
-/

/-- Clipped linear growth profile `r ↦ max r 1`, modeling one-dimensional volume growth with a
unit floor at small scales. -/
def clippedLinearProfile (r : ℝ) : ℝ :=
  max r 1

/-- Monotonicity of `clippedLinearProfile`. -/
theorem monotone_clippedLinearProfile : Monotone clippedLinearProfile := by
  intro r₁ r₂ hr
  exact max_le_max_right 1 hr

/-- Explicit `(1, 1 / 2)`-regularity of `clippedLinearProfile` at scale `ρ = 2`. -/
theorem isRegularScale_clippedLinearProfile_two :
    IsRegularScale clippedLinearProfile 1 (1 / 2) 2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro κ hκ
  have hκ_lo : -(1 / 2) ≤ κ := (abs_le.mp hκ).1
  have harg_ge : 1 ≤ (1 + κ) * 2 := by linarith
  have hval_pert : clippedLinearProfile ((1 + κ) * 2) = (1 + κ) * 2 :=
    max_eq_left harg_ge
  have hval_base : clippedLinearProfile 2 = 2 :=
    max_eq_left (by norm_num : (1 : ℝ) ≤ 2)
  rw [hval_pert, hval_base]
  have hdiff : (1 + κ) * 2 - 2 = κ * 2 := by ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Unconditional Bourgain regular-scale witness for `clippedLinearProfile` across its kink
point `1 ∈ [3 / 4, 3 / 2]`. -/
theorem exists_isRegularScale_clippedLinearProfile :
    ∃ ρ ∈ Set.Icc ((3 : ℝ) / 4) (3 / 2),
      IsRegularScale clippedLinearProfile 100 (1 / 100) ρ := by
  have hρ₀ : (0 : ℝ) < 3 / 2 := by norm_num
  have hhalf_eq : ((3 : ℝ) / 2) / 2 = 3 / 4 := by norm_num
  have hV_pos : 0 < clippedLinearProfile (((3 : ℝ) / 2) / 2) := by
    rw [hhalf_eq]
    dsimp [clippedLinearProfile]
    have hmax : max ((3 : ℝ) / 4) 1 = 1 := max_eq_right (by norm_num)
    linarith
  have hdoub :
      clippedLinearProfile (3 / 2) ≤
        (4 : ℝ) ^ (1 : ℕ) * clippedLinearProfile (((3 : ℝ) / 2) / 2) := by
    rw [hhalf_eq]
    dsimp [clippedLinearProfile]
    have hmax_lo : max ((3 : ℝ) / 4) 1 = 1 := max_eq_right (by norm_num)
    have hmax_hi : max ((3 : ℝ) / 2) 1 = 3 / 2 := max_eq_left (by norm_num)
    rw [hmax_lo, hmax_hi]
    norm_num
  obtain ⟨ρ, hρ_mem, hρ_reg⟩ :=
    exists_isRegularScale_of_four_pow_doubling
      monotone_clippedLinearProfile hρ₀ (le_refl 1) hV_pos hdoub
  rw [hhalf_eq] at hρ_mem
  have hC1 : (100 : ℝ) * ((1 : ℕ) : ℝ) = 100 := by norm_num
  rw [hC1] at hρ_reg
  exact ⟨ρ, hρ_mem, hρ_reg⟩

/-- Clipped rank-`d` polynomial growth profile `r ↦ (max r (1 / 2)) ^ d`, modeling Euclidean
or Bohr-type `d`-dimensional ball growth bounded away from zero at small scales. -/
noncomputable def clippedPowerProfile (d : ℕ) (r : ℝ) : ℝ :=
  (max r (1 / 2)) ^ d

/-- Monotonicity of `clippedPowerProfile d` for every dimension `d : ℕ`. -/
theorem monotone_clippedPowerProfile (d : ℕ) : Monotone (clippedPowerProfile d) := by
  intro r₁ r₂ hr
  dsimp [clippedPowerProfile]
  have hbase_nonneg : (0 : ℝ) ≤ max r₁ (1 / 2) :=
    le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_max_right r₁ (1 / 2))
  exact pow_le_pow_left₀ hbase_nonneg (max_le_max_right (1 / 2) hr) d

/-- Exact `4 ^ d` doubling bound for `clippedPowerProfile d` between `1 / 2` and `1`. -/
theorem clippedPowerProfile_doubling (d : ℕ) :
    clippedPowerProfile d 1 ≤ (4 : ℝ) ^ d * clippedPowerProfile d (1 / 2) := by
  dsimp [clippedPowerProfile]
  have hmax1 : max (1 : ℝ) (1 / 2) = 1 := max_eq_left (by norm_num)
  rw [hmax1, max_self, one_pow, ← mul_pow]
  have hprod : (4 : ℝ) * (1 / 2) = 2 := by norm_num
  rw [hprod]
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

/-- Regular-scale producer for `clippedPowerProfile d` on `[1 / 2, 1]` for every positive
dimension `1 ≤ d`. -/
theorem exists_isRegularScale_clippedPowerProfile {d : ℕ} (hd : 1 ≤ d) :
    ∃ ρ ∈ Set.Icc ((1 : ℝ) / 2) 1,
      IsRegularScale (clippedPowerProfile d) (100 * (d : ℝ)) (1 / (100 * (d : ℝ))) ρ := by
  have hV_pos : 0 < clippedPowerProfile d ((1 : ℝ) / 2) := by
    dsimp [clippedPowerProfile]
    rw [max_self]
    positivity
  exact exists_isRegularScale_of_four_pow_doubling
    (monotone_clippedPowerProfile d) zero_lt_one hd hV_pos (clippedPowerProfile_doubling d)

/-- Concrete rank-`3` regular-scale witness for `clippedPowerProfile 3` on `[1 / 2, 1]`. -/
theorem exists_isRegularScale_clippedPowerProfile_three :
    ∃ ρ ∈ Set.Icc ((1 : ℝ) / 2) 1,
      IsRegularScale (clippedPowerProfile 3) 300 (1 / 300) ρ := by
  obtain ⟨ρ, hρ_mem, hρ_reg⟩ :=
    exists_isRegularScale_clippedPowerProfile (by norm_num : 1 ≤ 3)
  have hC3 : (100 : ℝ) * ((3 : ℕ) : ℝ) = 300 := by norm_num
  rw [hC3] at hρ_reg
  exact ⟨ρ, hρ_mem, hρ_reg⟩

/-- Discontinuous integer-valued monotone staircase profile jumping from `1` to `3` at `r = 1`,
modeling discrete cardinality jumps of finite Bohr sets `|B(S, r)|`. -/
noncomputable def stepGrowthProfile (r : ℝ) : ℝ :=
  if r < 1 then 1 else 3

/-- Monotonicity of the discontinuous staircase profile `stepGrowthProfile`. -/
theorem monotone_stepGrowthProfile : Monotone stepGrowthProfile := by
  intro r₁ r₂ hr
  dsimp [stepGrowthProfile]
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · norm_num
  · exfalso
    linarith
  · exact le_rfl

/-- Rank-`1` doubling inequality `stepGrowthProfile (3 / 2) ≤ 4 ^ 1 * stepGrowthProfile (3 / 4)`
across the jump discontinuity at `r = 1`. -/
theorem stepGrowthProfile_doubling :
    stepGrowthProfile (3 / 2) ≤
      (4 : ℝ) ^ (1 : ℕ) * stepGrowthProfile (((3 : ℝ) / 2) / 2) := by
  dsimp [stepGrowthProfile]
  split_ifs with hhi hlo hlo
  · norm_num at hhi
  · norm_num at hhi
  · norm_num
  · norm_num at hlo

/-- Unconditional existence of a Bourgain regular scale in `[3 / 4, 3 / 2]` for the
discontinuous staircase profile `stepGrowthProfile`. -/
theorem exists_isRegularScale_stepGrowthProfile :
    ∃ ρ ∈ Set.Icc ((3 : ℝ) / 4) (3 / 2),
      IsRegularScale stepGrowthProfile 100 (1 / 100) ρ := by
  have hρ₀ : (0 : ℝ) < 3 / 2 := by norm_num
  have hV_pos : 0 < stepGrowthProfile (((3 : ℝ) / 2) / 2) := by
    dsimp [stepGrowthProfile]
    split_ifs with hlt
    · norm_num
    · norm_num at hlt
  obtain ⟨ρ, hρ_mem, hρ_reg⟩ :=
    exists_isRegularScale_of_four_pow_doubling
      monotone_stepGrowthProfile hρ₀ (le_refl 1) hV_pos stepGrowthProfile_doubling
  have hhalf_eq : ((3 : ℝ) / 2) / 2 = 3 / 4 := by norm_num
  have hC1 : (100 : ℝ) * ((1 : ℕ) : ℝ) = 100 := by norm_num
  rw [hhalf_eq] at hρ_mem
  rw [hC1] at hρ_reg
  exact ⟨ρ, hρ_mem, hρ_reg⟩

/-- Explicit regular scale `ρ = 3 / 2` away from the jump discontinuity `r = 1` of
`stepGrowthProfile`. -/
theorem isRegularScale_stepGrowthProfile_three_halves :
    IsRegularScale stepGrowthProfile 1 (1 / 4) (3 / 2) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro κ hκ
  have hκ_lo : -(1 / 4) ≤ κ := (abs_le.mp hκ).1
  have hnot_lt_pert : ¬ ((1 + κ) * (3 / 2) < 1) := by linarith
  dsimp [stepGrowthProfile]
  split_ifs with hbase
  · norm_num at hbase
  · rw [sub_self, abs_zero]
    positivity

/-- Jump-discontinuity sharpness of Bourgain's regular scale theorem: although
`stepGrowthProfile` is monotone and satisfies
`stepGrowthProfile (3 / 2) ≤ 4 * stepGrowthProfile (3 / 4)`, its jump point `ρ = 1` fails
`(C, δ)`-regularity for every `C > 0` and every `δ > 0`. Thus selecting a regular scale
`ρ ∈ [ρ₀ / 2, ρ₀]` buffered away from large jumps is indispensable. -/
theorem not_isRegularScale_stepGrowthProfile_one {C δ : ℝ}
    (hC : 0 < C)
    (hδ : 0 < δ) :
    ¬ IsRegularScale stepGrowthProfile C δ 1 := by
  intro hreg
  let ε : ℝ := min (δ / 2) (1 / (2 * C + 2))
  have hdenom_pos : 0 < 2 * C + 2 := by linarith
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (one_div_pos.mpr hdenom_pos)
  have hε_le_half_δ : ε ≤ δ / 2 := min_le_left (δ / 2) (1 / (2 * C + 2))
  have hε_le_δ : ε ≤ δ := by linarith
  have hε_le_inv : ε ≤ 1 / (2 * C + 2) := min_le_right (δ / 2) (1 / (2 * C + 2))
  let κ : ℝ := -ε
  have habs_κ : |κ| = ε := by
    dsimp [κ]
    rw [abs_neg, abs_of_pos hε_pos]
  have hκ_le_δ : |κ| ≤ δ := by
    rw [habs_κ]
    exact hε_le_δ
  have hbound := hreg.2.2 κ hκ_le_δ
  have hpert_lt_one : (1 + κ) * 1 < 1 := by
    dsimp [κ]
    linarith
  have hval_pert : stepGrowthProfile ((1 + κ) * 1) = 1 := by
    dsimp [stepGrowthProfile]
    split_ifs
    rfl
  have hval_one : stepGrowthProfile 1 = 3 := by
    dsimp [stepGrowthProfile]
    split_ifs with hlt
    · exact False.elim (lt_irrefl 1 hlt)
    · rfl
  rw [hval_pert, hval_one, habs_κ] at hbound
  have habs_two : |(1 : ℝ) - 3| = 2 := by norm_num
  rw [habs_two] at hbound
  have hmul_inv : (3 * C) * ε ≤ (3 * C) * (1 / (2 * C + 2)) :=
    mul_le_mul_of_nonneg_left hε_le_inv (by positivity : 0 ≤ 3 * C)
  have hrhs_lt_two : (3 * C) * (1 / (2 * C + 2)) < 2 := by
    rw [mul_one_div, div_lt_iff₀ hdenom_pos]
    linarith
  linarith

end RegularBohrSet.BourgainRegularity
